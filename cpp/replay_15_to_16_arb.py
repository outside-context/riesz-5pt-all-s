#!/usr/bin/env python3
"""Independent pure-Python 200-bit flint.arb verifier for the exported [15 + 25/512, 16] certificate.

Optimization-safe under `python3 -B -O` (zero bare `assert` statements; all failures
raise explicit `ReplayError`). Uses zero C++ code and independent 200-bit Arb automatic
differentiation (`Jet2` and `JetVK`) directly on the raw stereographic energy formula F_k(v).

Checks performed on `logs/cert_15_to_16_arb.txt`:
  1. Global setup & Jensen cutoff d_min^2, r_max, x_max, monotonicity, and cutoff phi(d_min^2) > U_max.
  2. All 256 contiguous inner-basin tube tiles (no k-gaps, q*(k) bracket, v_CP(q) containment,
     non-collision, and preconditioned Gershgorin positive-definiteness of box Hessian via Jet2 AD).
  3. Complete, gap-free binary-tree partition & leaf-by-leaf 200-bit Arb certification of both
     stationary TBP canonical neighborhoods Q_1 (around v_TBP^(1)) and Q_2 (around v_TBP^(2))
     across the full segment [15 + 25/512, 16], verifying every sym_clip contraction and every split.
  4. Independent 200-bit Arb leaf certification of 100% of all 711 `bas` leaves, all 16 `dk` leaves,
     all globally tightest-margin `TRAP` (< 5e-6) and `nat` (< 5e-4) leaves across the 7,011,756-leaf
     tree, and a deterministic box-hash stride sample across all 8 elimination rules.
"""
from __future__ import annotations

import argparse
from concurrent.futures import ProcessPoolExecutor
import gzip
import json
import math
import os
import pathlib
import sys
import time
from typing import Any

import flint
from flint import arb

flint.ctx.prec = 200

ZERO = arb(0)
ONE = arb(1)
TWO = arb(2)
HALF = arb(1) / arb(2)
FOUR = arb(4)

RULE_NAMES = ["sym", "nat", "dk", "grd", "gcf", "pgcf", "trap", "bas"]


class ReplayError(RuntimeError):
    pass


def req(cond: bool, msg: str) -> None:
    if not cond:
        raise ReplayError(msg)


def hex_to_arb(s: str) -> arb:
    f = float.fromhex(s)
    if f == 0.0:
        return ZERO
    m, e = math.frexp(f)
    return arb(int(m * (1 << 53))) * (arb(2) ** (e - 53))


def iv_from_hex(lo_s: str, hi_s: str) -> arb:
    lo = hex_to_arb(lo_s)
    hi = hex_to_arb(hi_s)
    req(bool(lo <= hi), f"Reversed hex interval [{lo_s}, {hi_s}]")
    return lo.union(hi)


def iv_from_bounds(lo: arb, hi: arb) -> arb:
    req(bool(lo <= hi), f"Reversed arb interval [{lo}, {hi}]")
    return lo.union(hi)


def arb_lo(x: arb) -> arb:
    return x.lower()


def arb_hi(x: arb) -> arb:
    return x.upper()


def arb_abs_hi(x: arb) -> arb:
    a = abs(x)
    return a.upper()


def arb_width_hi(x: arb) -> arb:
    return (x.upper() - x.lower()).upper()


def arb_excludes_zero(x: arb) -> bool:
    return bool(x > ZERO) or bool(x < ZERO)


# ---------------------------------------------------------------------------
# Independent 200-bit Arb Automatic Differentiation (Jet2 and JetVK)
# ---------------------------------------------------------------------------
class Jet2:
    __slots__ = ("v", "g", "h")

    def __init__(self, v: arb, g: list[arb] | None = None, h: list[list[arb]] | None = None):
        self.v = v
        self.g = g if g is not None else [ZERO] * 7
        self.h = h if h is not None else [[ZERO] * 7 for _ in range(7)]

    @staticmethod
    def var(val: arb, idx: int) -> Jet2:
        g = [ZERO] * 7
        g[idx] = ONE
        return Jet2(val, g)

    def __add__(self, o: Jet2 | arb) -> Jet2:
        if isinstance(o, Jet2):
            return Jet2(
                self.v + o.v,
                [self.g[i] + o.g[i] for i in range(7)],
                [[self.h[i][j] + o.h[i][j] for j in range(7)] for i in range(7)],
            )
        return Jet2(self.v + o, self.g, self.h)

    def __sub__(self, o: Jet2 | arb) -> Jet2:
        if isinstance(o, Jet2):
            return Jet2(
                self.v - o.v,
                [self.g[i] - o.g[i] for i in range(7)],
                [[self.h[i][j] - o.h[i][j] for j in range(7)] for i in range(7)],
            )
        return Jet2(self.v - o, self.g, self.h)

    def __mul__(self, o: Jet2 | arb) -> Jet2:
        if isinstance(o, Jet2):
            v = self.v * o.v
            g = [self.v * o.g[i] + o.v * self.g[i] for i in range(7)]
            h = [
                [
                    self.v * o.h[i][j]
                    + o.v * self.h[i][j]
                    + self.g[i] * o.g[j]
                    + self.g[j] * o.g[i]
                    for j in range(7)
                ]
                for i in range(7)
            ]
            return Jet2(v, g, h)
        return Jet2(
            self.v * o,
            [self.g[i] * o for i in range(7)],
            [[self.h[i][j] * o for j in range(7)] for i in range(7)],
        )

    def inv(self) -> Jet2:
        inv1 = ONE / self.v
        d1 = -inv1 * inv1
        d2 = (TWO * inv1) * (inv1 * inv1)
        g = [d1 * self.g[i] for i in range(7)]
        h = [
            [d1 * self.h[i][j] + d2 * self.g[i] * self.g[j] for j in range(7)]
            for i in range(7)
        ]
        return Jet2(inv1, g, h)

    def sq(self) -> Jet2:
        v = sq_iv_arb(self.v)
        two_v = TWO * self.v
        g = [mul_iv_arb(two_v, self.g[i]) for i in range(7)]
        h = [
            [mul_iv_arb(two_v, self.h[i][j]) + TWO * mul_iv_arb(self.g[i], self.g[j]) for j in range(7)]
            for i in range(7)
        ]
        return Jet2(v, g, h)

    def log(self) -> Jet2:
        v = self.v.log()
        inv1 = ONE / self.v
        d2 = -sq_iv_arb(inv1)
        g = [mul_iv_arb(inv1, self.g[i]) for i in range(7)]
        h = [
            [mul_iv_arb(inv1, self.h[i][j]) + mul_iv_arb(d2, mul_iv_arb(self.g[i], self.g[j])) for j in range(7)]
            for i in range(7)
        ]
        return Jet2(v, g, h)

    def rpow(self, k: arb) -> Jet2:
        v = pow_iv_arb(self.v, k)
        inv1 = ONE / self.v
        d1 = mul_iv_arb(mul_iv_arb(k, v), inv1)
        d2 = mul_iv_arb(mul_iv_arb(k - ONE, d1), inv1)
        g = [mul_iv_arb(d1, self.g[i]) for i in range(7)]
        h = [
            [mul_iv_arb(d1, self.h[i][j]) + mul_iv_arb(d2, mul_iv_arb(self.g[i], self.g[j])) for j in range(7)]
            for i in range(7)
        ]
        return Jet2(v, g, h)


class JetVK:
    __slots__ = ("v", "dv", "dk", "dvk")

    def __init__(
        self,
        v: arb,
        dv: list[arb] | None = None,
        dk: arb = ZERO,
        dvk: list[arb] | None = None,
    ):
        self.v = v
        self.dv = dv if dv is not None else [ZERO] * 7
        self.dk = dk
        self.dvk = dvk if dvk is not None else [ZERO] * 7

    @staticmethod
    def var(val: arb, idx: int) -> JetVK:
        dv = [ZERO] * 7
        dv[idx] = ONE
        return JetVK(val, dv)

    def __add__(self, o: JetVK | arb) -> JetVK:
        if isinstance(o, JetVK):
            return JetVK(
                self.v + o.v,
                [self.dv[i] + o.dv[i] for i in range(7)],
                self.dk + o.dk,
                [self.dvk[i] + o.dvk[i] for i in range(7)],
            )
        return JetVK(self.v + o, self.dv, self.dk, self.dvk)

    def __sub__(self, o: JetVK | arb) -> JetVK:
        if isinstance(o, JetVK):
            return JetVK(
                self.v - o.v,
                [self.dv[i] - o.dv[i] for i in range(7)],
                self.dk - o.dk,
                [self.dvk[i] - o.dvk[i] for i in range(7)],
            )
        return JetVK(self.v - o, self.dv, self.dk, self.dvk)

    def __mul__(self, o: JetVK | arb) -> JetVK:
        if isinstance(o, JetVK):
            v = self.v * o.v
            dv = [self.v * o.dv[i] + o.v * self.dv[i] for i in range(7)]
            dk = self.v * o.dk + o.v * self.dk
            dvk = [
                self.v * o.dvk[i]
                + self.dk * o.dv[i]
                + o.v * self.dvk[i]
                + o.dk * self.dv[i]
                for i in range(7)
            ]
            return JetVK(v, dv, dk, dvk)
        return JetVK(
            self.v * o,
            [self.dv[i] * o for i in range(7)],
            self.dk * o,
            [self.dvk[i] * o for i in range(7)],
        )

    def inv_vonly(self) -> JetVK:
        inv1 = ONE / self.v
        d1 = -inv1 * inv1
        return JetVK(inv1, [d1 * self.dv[i] for i in range(7)])

    def rpow_k(self, k: arb) -> JetVK:
        ln_r = self.v.log()
        rk = pow_iv_arb(self.v, k)
        rkm1 = rk / self.v
        c_v = k * rkm1
        c_vk = rkm1 * (ONE + k * ln_r)
        return JetVK(
            rk,
            [c_v * self.dv[i] for i in range(7)],
            rk * ln_r,
            [c_vk * self.dv[i] for i in range(7)],
        )


def sq_iv_arb(x: arb) -> arb:
    """Exact endpoint-based 200-bit Arb interval squaring (avoids ball-radius lower-bound loss)."""
    lo, hi = x.lower(), x.upper()
    if bool(lo >= ZERO):
        return (lo * lo).lower().union((hi * hi).upper())
    if bool(hi <= ZERO):
        return (hi * hi).lower().union((lo * lo).upper())
    m = (-lo).upper() if bool((-lo).upper() > hi) else hi
    return ZERO.union((m * m).upper())


def mul_iv_arb(a: arb, b: arb) -> arb:
    """Exact endpoint-based 200-bit Arb interval multiplication (avoids ball-radius wrapping)."""
    alo, ahi = a.lower(), a.upper()
    blo, bhi = b.lower(), b.upper()
    p1 = alo * blo
    p2 = alo * bhi
    p3 = ahi * blo
    p4 = ahi * bhi
    lo = p1.lower()
    for p in (p2, p3, p4):
        pl = p.lower()
        if bool(pl < lo):
            lo = pl
    hi = p1.upper()
    for p in (p2, p3, p4):
        pu = p.upper()
        if bool(pu > hi):
            hi = pu
    return lo.union(hi)


def pow_iv_arb(a: arb, k: arb) -> arb:
    """Sharp outward-rounded 200-bit Arb enclosure of a^k for a > 0, k >= 0 via corner monotonicity."""
    a_lo, a_hi = a.lower(), a.upper()
    k_lo, k_hi = k.lower(), k.upper()
    req(bool(a_lo > ZERO) and bool(k_lo >= ZERO), f"pow_iv_arb domain violation: a={a}, k={k}")
    k1 = k_hi if bool(a_lo <= ONE) else k_lo
    k2 = k_hi if bool(a_hi >= ONE) else k_lo
    lo = (a_lo ** k1).lower()
    hi = (a_hi ** k2).upper()
    return lo.union(hi)


def eval_F_only_arb(b: list[arb], k: arb) -> arb:
    px = [b[0], b[1], b[3], b[5]]
    py = [ZERO, b[2], b[4], b[6]]
    q = [ONE + sq_iv_arb(px[i]) + sq_iv_arb(py[i]) for i in range(4)]
    tot = ZERO
    for i in range(4):
        tot += pow_iv_arb(q[i] * HALF, k)
    for i in range(4):
        for j in range(i + 1, 4):
            d2 = sq_iv_arb(px[i] - px[j]) + sq_iv_arb(py[i] - py[j])
            req(bool(d2 > ZERO), "Collision in eval_F_only_arb")
            tot += pow_iv_arb(mul_iv_arb(mul_iv_arb(q[i], q[j]) * HALF, ONE / d2), k)
    return tot


def eval_F_and_dk_arb(b: list[arb], k: arb) -> tuple[arb, arb]:
    px = [b[0], b[1], b[3], b[5]]
    py = [ZERO, b[2], b[4], b[6]]
    q = [ONE + sq_iv_arb(px[i]) + sq_iv_arb(py[i]) for i in range(4)]
    tot = ZERO
    dtot = ZERO
    for i in range(4):
        base = q[i] * HALF
        T = pow_iv_arb(base, k)
        tot += T
        dtot += mul_iv_arb(T, base.log())
    for i in range(4):
        for j in range(i + 1, 4):
            d2 = sq_iv_arb(px[i] - px[j]) + sq_iv_arb(py[i] - py[j])
            req(bool(d2 > ZERO), "Collision in eval_F_and_dk_arb")
            base = mul_iv_arb(mul_iv_arb(q[i], q[j]) * HALF, ONE / d2)
            T = pow_iv_arb(base, k)
            tot += T
            dtot += mul_iv_arb(T, base.log())
    return tot, dtot


def eval_U_fp_and_dk_arb(q0: arb, k: arb) -> tuple[arb, arb]:
    b1 = ONE / (ONE + q0)
    b2 = ONE / (ONE - q0 * q0)
    b3 = b2 * HALF
    T1 = FOUR * pow_iv_arb(b1, k)
    T2 = FOUR * pow_iv_arb(b2, k)
    T3 = TWO * pow_iv_arb(b3, k)
    return T1 + T2 + T3, T1 * b1.log() + T2 * b2.log() + T3 * b3.log()


def eval_F_jet2_arb(b: list[arb], k: arb, skip_colliding_pairs: bool = False) -> tuple[arb, list[arb], list[list[arb]], list[bool]]:
    """Compute (F_k, grad_v F_k, nabla_v^2 F_k) directly from raw F_k definition via Jet2 AD.

    Uses log-additive decomposition log(r_ij) = log(q_i) + log(q_j) - log(d_ij^2) - log(2)
    so Jet2 AD avoids artificial quotient/product wrapping on box intervals.
    When skip_colliding_pairs=True, returns per-point `pt_clean[0..3]` indicating which
    points have zero colliding incident pairs (implementing F_k^(i) in Proposition 6.2(2)).
    """
    jv = [Jet2.var(b[d], d) for d in range(7)]
    px = [jv[0], jv[1], jv[3], jv[5]]
    py = [Jet2(ZERO), jv[2], jv[4], jv[6]]
    q = [px[i].sq() + py[i].sq() + ONE for i in range(4)]
    lq = [q[i].log() for i in range(4)]
    tot = Jet2(ZERO)
    for i in range(4):
        tot = tot + (q[i] * HALF).rpow(k)
    pt_clean = [True, True, True, True]
    for i in range(4):
        for j in range(i + 1, 4):
            dx = px[i] - px[j]
            dy = py[i] - py[j]
            d2 = dx.sq() + dy.sq()
            if not bool(d2.v > ZERO):
                if not skip_colliding_pairs:
                    raise ReplayError(f"Colliding pair ({i},{j}) on box")
                pt_clean[i] = False
                pt_clean[j] = False
                continue
            lr = lq[i] + lq[j] - d2.log()
            v_rk = pow_iv_arb(mul_iv_arb(mul_iv_arb(q[i].v, q[j].v) * HALF, ONE / d2.v), k)
            kv = mul_iv_arb(k, v_rk)
            k2v = mul_iv_arb(k, kv)
            g = [mul_iv_arb(kv, lr.g[a]) for a in range(7)]
            h = [[mul_iv_arb(kv, lr.h[a][c]) + mul_iv_arb(k2v, mul_iv_arb(lr.g[a], lr.g[c])) for c in range(7)] for a in range(7)]
            tot = tot + Jet2(v_rk, g, h)
    return tot.v, tot.g, tot.h, pt_clean


def eval_grad_and_dk_arb(m: list[arb], k: arb, skip_colliding_pairs: bool = False) -> tuple[list[arb], list[arb], list[bool]]:
    jv = [JetVK.var(m[d], d) for d in range(7)]
    px = [jv[0], jv[1], jv[3], jv[5]]
    py = [JetVK(ZERO), jv[2], jv[4], jv[6]]
    q = [px[i] * px[i] + py[i] * py[i] + ONE for i in range(4)]
    tot = JetVK(ZERO)
    for i in range(4):
        tot = tot + (q[i] * HALF).rpow_k(k)
    pt_clean = [True, True, True, True]
    for i in range(4):
        for j in range(i + 1, 4):
            dx = px[i] - px[j]
            dy = py[i] - py[j]
            d2 = dx * dx + dy * dy
            if not bool(d2.v > ZERO):
                if not skip_colliding_pairs:
                    raise ReplayError(f"Colliding pair ({i},{j}) at midpoint")
                pt_clean[i] = False
                pt_clean[j] = False
                continue
            r = (q[i] * q[j] * HALF) * d2.inv_vonly()
            tot = tot + r.rpow_k(k)
    return tot.dv, tot.dvk, pt_clean


def fp_cp_coords_arb(q: arb) -> list[arb]:
    q2 = q * q
    s = (ONE - q2).sqrt()
    t = (ONE + q2).sqrt()
    st = s * t
    s_over_t1pq = s / (t * (ONE + q))
    return [
        t / s,
        -s / t,
        -TWO * q / st,
        q2 / st,
        -q / st,
        -q * s_over_t1pq,
        s_over_t1pq,
    ]


# ---------------------------------------------------------------------------
# Linear Algebra Preconditioners (candidate float64; soundness solely in 200-bit Arb)
# ---------------------------------------------------------------------------
def cholesky_inv7_float(H_arb: list[list[arb]]) -> list[list[float]]:
    Hmid = [[float(H_arb[i][j].mid()) for j in range(7)] for i in range(7)]
    L = [[0.0] * 7 for _ in range(7)]
    for i in range(7):
        for j in range(i + 1):
            s = Hmid[i][j] - sum(L[i][k] * L[j][k] for k in range(j))
            if i == j:
                req(s > 0.0 and math.isfinite(s), f"Cholesky failed at diag {i}: s={s}")
                L[i][j] = math.sqrt(s)
            else:
                L[i][j] = s / L[j][j]
    Linv = [[0.0] * 7 for _ in range(7)]
    for i in range(7):
        Linv[i][i] = 1.0 / L[i][i]
        for j in range(i):
            s = -sum(L[i][k] * Linv[k][j] for k in range(j, i))
            Linv[i][j] = s / L[i][i]
    return Linv


def verify_precond_pd_arb(H_arb: list[list[arb]]) -> float:
    Linv_f = cholesky_inv7_float(H_arb)
    Linv = [[arb(Linv_f[i][j]) for j in range(7)] for i in range(7)]
    T = [[sum((Linv[i][k] * H_arb[k][j] for k in range(7)), ZERO) for j in range(7)] for i in range(7)]
    M = [[sum((Linv[j][k] * T[i][k] for k in range(7)), ZERO) for j in range(7)] for i in range(7)]
    min_g = float("inf")
    for i in range(7):
        off = sum((arb_abs_hi(M[i][j]) for j in range(7) if j != i), ZERO)
        g_lo = arb_lo(M[i][i]) - off
        req(bool(g_lo > ZERO), f"Preconditioned Gershgorin row {i} not positive: {g_lo}")
        g_f = float(g_lo.lower())
        if g_f < min_g:
            min_g = g_f
    return min_g


def invert7_float(A: list[list[float]]) -> list[list[float]] | None:
    M = [A[i][:] + [1.0 if i == j else 0.0 for j in range(7)] for i in range(7)]
    for col in range(7):
        piv = max(range(col, 7), key=lambda r: abs(M[r][col]))
        if not math.isfinite(M[piv][col]) or abs(M[piv][col]) < 1e-14:
            return None
        if piv != col:
            M[col], M[piv] = M[piv], M[col]
        d = M[col][col]
        for c in range(14):
            M[col][c] /= d
        for r in range(7):
            if r != col:
                f = M[r][col]
                for c in range(14):
                    M[r][c] -= f * M[col][c]
    inv = [[M[i][7 + j] for j in range(7)] for i in range(7)]
    if not all(math.isfinite(inv[i][j]) for i in range(7) for j in range(7)):
        return None
    return inv


# ---------------------------------------------------------------------------
# Soundness of sym_clip_c and all 8 leaf rules in 200-bit Arb
# ---------------------------------------------------------------------------
def sym_clip_arb(pre_bounds: list[tuple[arb, arb]], dmin2: arb) -> list[tuple[arb, arb]] | None:
    """Outward-safe 200-bit Arb contraction preserving (box intersect D_CP).

    Returns None if (box intersect D_CP) is certified empty, otherwise returns contracted
    (lo, hi) bounds in 200-bit Arb that strictly enclose (box intersect D_CP).
    """
    lo = [p[0] for p in pre_bounds]
    hi = [p[1] for p in pre_bounds]

    # y1 <= y2 <= y3 (indices 2, 4, 6)
    if bool(lo[2] > hi[4]) or bool(lo[4] > hi[6]) or bool(lo[2] > hi[6]):
        return None
    if bool(lo[4] < lo[2]):
        lo[4] = lo[2]
    if bool(lo[6] < lo[4]):
        lo[6] = lo[4]
    if bool(hi[4] > hi[6]):
        hi[4] = hi[6]
    if bool(hi[2] > hi[4]):
        hi[2] = hi[4]
    if bool(lo[2] > hi[2]) or bool(lo[4] > hi[4]) or bool(lo[6] > hi[6]):
        return None

    # y1 + y2 + y3 >= 0
    if bool(hi[2] + hi[4] + hi[6] < ZERO):
        return None
    y3m = -(hi[2] + hi[4]).upper()
    if bool(y3m > lo[6]):
        lo[6] = y3m
    if bool(lo[6] > hi[6]):
        return None

    b0 = iv_from_bounds(lo[0], hi[0])
    x0sq = sq_iv_arb(b0)
    # x_0 -> (x_0^2 - 1)/(2 x_0) is strictly increasing on x_0 >= 1, so its exact max on [lo[0], hi[0]] is at hi[0].
    xmax_hi = ((hi[0] * hi[0] - ONE) / (TWO * hi[0])).upper()
    for i in range(3):
        ix, iy = 1 + 2 * i, 2 + 2 * i
        if bool(lo[ix] > xmax_hi):
            return None
        if bool(hi[ix] > xmax_hi):
            hi[ix] = xmax_hi
        if bool(lo[ix] < -hi[0]):
            lo[ix] = -hi[0]
        if bool(lo[iy] < -hi[0]):
            lo[iy] = -hi[0]
        if bool(hi[iy] > hi[0]):
            hi[iy] = hi[0]
        if bool(lo[ix] > hi[ix]) or bool(lo[iy] > hi[iy]):
            return None
        bx = iv_from_bounds(lo[ix], hi[ix])
        by = iv_from_bounds(lo[iy], hi[iy])
        if bool(arb_lo(sq_iv_arb(bx) + sq_iv_arb(by)) > arb_hi(x0sq)):
            return None

    q0 = ONE + x0sq
    bx_list = [iv_from_bounds(lo[1 + 2 * i], hi[1 + 2 * i]) for i in range(3)]
    by_list = [iv_from_bounds(lo[2 + 2 * i], hi[2 + 2 * i]) for i in range(3)]
    q = [ONE + sq_iv_arb(bx_list[i]) + sq_iv_arb(by_list[i]) for i in range(3)]
    for i in range(3):
        for j in range(i + 1, 3):
            d2 = sq_iv_arb(bx_list[i] - bx_list[j]) + sq_iv_arb(by_list[i] - by_list[j])
            rhs = mul_iv_arb(q[i], q[j])
            if bool(arb_hi(mul_iv_arb(q0, d2)) < arb_lo(rhs)):
                return None
            if bool(arb_hi(FOUR * d2) < arb_lo(dmin2 * rhs)):
                return None

    S = ZERO
    for i in range(3):
        num = sq_iv_arb(bx_list[i]) + sq_iv_arb(by_list[i]) - TWO * mul_iv_arb(b0, bx_list[i]) - ONE
        S += mul_iv_arb(num, ONE / q[i])
    if bool(arb_hi(S) < ZERO):
        return None

    return [(lo[d], hi[d]) for d in range(7)]


def verify_clip_containment(pre_bounds: list[tuple[arb, arb]], clip_bounds: list[tuple[arb, arb]], dmin2: arb) -> bool:
    """Verify (pre_bounds intersect D_CP) subseteq clip_bounds in 200-bit Arb."""
    arb_c = sym_clip_arb(pre_bounds, dmin2)
    if arb_c is None:
        return True
    for d in range(7):
        req(
            bool(clip_bounds[d][0] <= arb_c[d][0]) and bool(arb_c[d][1] <= clip_bounds[d][1]),
            f"sym_clip containment violated on dim {d}: cpp=[{clip_bounds[d][0]},{clip_bounds[d][1]}], arb=[{arb_c[d][0]},{arb_c[d][1]}]",
        )
    return True


def delta_lb_k_arb(b: list[arb], k_lo: arb, k_hi: arb, q_lo_ref: arb, q_mid_ref: arb, q_hi_ref: arb) -> arb:
    k_iv = iv_from_bounds(k_lo, k_hi)
    F_all, dF_all = eval_F_and_dk_arb(b, k_iv)
    U_all, dU_all = eval_U_fp_and_dk_arb(q_mid_ref, k_iv)
    best = arb_lo(F_all - U_all)
    if bool(best > ZERO) or bool(k_lo == k_hi):
        return best

    dDelta = dF_all - dU_all
    dk = k_hi - k_lo

    # Left endpoint mean-value form
    U_tmp, dU_lo = eval_U_fp_and_dk_arb(q_lo_ref, k_iv)
    dD_lo = dF_all - dU_lo
    F_lo = eval_F_only_arb(b, k_lo)
    U_lo, _ = eval_U_fp_and_dk_arb(q_lo_ref, k_lo)
    slope_lo = iv_from_bounds(ZERO if bool(arb_lo(dD_lo) >= ZERO) else arb_lo(dD_lo), arb_hi(dD_lo))
    D_lo = (F_lo - U_lo) + mul_iv_arb(iv_from_bounds(ZERO, dk), slope_lo)
    if bool(arb_lo(D_lo) > best):
        best = arb_lo(D_lo)
    if bool(best > ZERO):
        return best

    # Right endpoint mean-value form
    U_tmp, dU_hi = eval_U_fp_and_dk_arb(q_hi_ref, k_iv)
    dD_hi = dF_all - dU_hi
    F_hi = eval_F_only_arb(b, k_hi)
    U_hi, _ = eval_U_fp_and_dk_arb(q_hi_ref, k_hi)
    slope_hi = iv_from_bounds(arb_lo(dD_hi), ZERO if bool(arb_hi(dD_hi) <= ZERO) else arb_hi(dD_hi))
    D_hi = (F_hi - U_hi) + mul_iv_arb(iv_from_bounds(-dk, ZERO), slope_hi)
    if bool(arb_lo(D_hi) > best):
        best = arb_lo(D_hi)
    if bool(best > ZERO):
        return best

    # Midpoint mean-value form
    k_mid = (k_lo + k_hi) * HALF
    F_mid = eval_F_only_arb(b, k_mid)
    U_mid, _ = eval_U_fp_and_dk_arb(q_mid_ref, k_mid)
    D_mid = (F_mid - U_mid) + mul_iv_arb(k_iv - k_mid, dDelta)
    if bool(arb_lo(D_mid) > best):
        best = arb_lo(D_mid)
    return best


def _try_verify_box_any_rule_arb(
    clip_bounds: list[tuple[arb, arb]],
    k_lo: arb,
    k_hi: arb,
    tile_lo: int,
    tile_hi: int,
    tiles: list[dict[str, Any]],
    preferred_rule: int,
) -> tuple[bool, float]:
    """Attempt to certify exclusion of a single clipped box in 200-bit Arb (no C++ code).

    First tries `preferred_rule`; if `preferred_rule` does not close (e.g. wide-box AD wrapping),
    also tests other sound pointwise rules (`nat`, `dk`, `grd`, `gcf`, `pgcf`, `trap`).
    """
    k_iv = iv_from_bounds(k_lo, k_hi)
    b_iv = [iv_from_bounds(clip_bounds[d][0], clip_bounds[d][1]) for d in range(7)]
    tm = (tile_lo + tile_hi) // 2
    q_mid_ref = (tiles[tm]["q_lo"] + tiles[tm]["q_hi"]) * HALF
    q_lo_ref = tiles[tile_lo]["q_hi"]
    q_hi_ref = tiles[tile_hi]["q_lo"]

    if preferred_rule == 1:
        F_iv = eval_F_only_arb(b_iv, k_iv)
        U_iv, _ = eval_U_fp_and_dk_arb(q_mid_ref, k_iv)
        m = arb_lo(F_iv - U_iv)
        if bool(m > ZERO):
            return True, float(m.lower())

    if preferred_rule == 2:
        m = delta_lb_k_arb(b_iv, k_lo, k_hi, q_lo_ref, q_mid_ref, q_hi_ref)
        if bool(m > ZERO):
            return True, float(m.lower())

    allow_partial = preferred_rule in (3, 4)
    valB, gB, HB, pt_clean = eval_F_jet2_arb(b_iv, k_iv, skip_colliding_pairs=allow_partial)
    coord_pt = [0, 1, 1, 2, 2, 3, 3]

    # Quick nat check if wholly non-colliding
    if all(pt_clean):
        U_iv, _ = eval_U_fp_and_dk_arb(q_mid_ref, k_iv)
        m_nat = arb_lo(valB - U_iv)
        if bool(m_nat > ZERO):
            return True, float(m_nat.lower())

    # grd check
    best_grd = ZERO
    for d in range(7):
        if pt_clean[coord_pt[d]] and arb_excludes_zero(gB[d]):
            m = arb_lo(gB[d]) if bool(gB[d] > ZERO) else -arb_hi(gB[d])
            if bool(m > best_grd):
                best_grd = m
    if bool(best_grd > ZERO):
        return True, float(best_grd.lower())

    m_pt = [(clip_bounds[d][0] + clip_bounds[d][1]) * HALF for d in range(7)]
    dev = [b_iv[d] - m_pt[d] for d in range(7)]
    k_mid = (k_lo + k_hi) * HALF
    dev_k = k_iv - k_mid

    g_pt, _, pt_clean_m = eval_grad_and_dk_arb(m_pt, k_mid, skip_colliding_pairs=allow_partial)
    _, dg_dk, pt_clean_k = eval_grad_and_dk_arb(m_pt, k_iv, skip_colliding_pairs=allow_partial)

    # gcf check
    best_gcf = ZERO
    for i in range(7):
        pidx = coord_pt[i]
        if not (pt_clean[pidx] and pt_clean_m[pidx] and pt_clean_k[pidx]):
            continue
        gc = g_pt[i] + mul_iv_arb(dg_dk[i], dev_k)
        for j in range(7):
            gc = gc + mul_iv_arb(HB[i][j], dev[j])
        if arb_excludes_zero(gc):
            m = arb_lo(gc) if bool(gc > ZERO) else -arb_hi(gc)
            if bool(m > best_gcf):
                best_gcf = m
    if bool(best_gcf > ZERO):
        return True, float(best_gcf.lower())

    if not all(pt_clean):
        return False, -1.0

    # pgcf check
    if preferred_rule == 5 or preferred_rule in (1, 2, 3, 4, 6):
        _, _, HM_pt, _ = eval_F_jet2_arb(m_pt, k_mid, skip_colliding_pairs=False)
        Hmid_f = [[float(HM_pt[i][j].mid()) for j in range(7)] for i in range(7)]
        C_f = invert7_float(Hmid_f)
        if C_f is not None:
            best_pgcf = ZERO
            for row in range(7):
                C_row = [arb(C_f[row][i]) for i in range(7)]
                cg_pt = sum((mul_iv_arb(C_row[i], g_pt[i]) for i in range(7)), ZERO)
                c_dg = sum((mul_iv_arb(C_row[i], dg_dk[i]) for i in range(7)), ZERO)
                cg = cg_pt + mul_iv_arb(c_dg, dev_k)
                for j in range(7):
                    ch = sum((mul_iv_arb(C_row[i], HB[i][j]) for i in range(7)), ZERO)
                    cg = cg + mul_iv_arb(ch, dev[j])
                if arb_excludes_zero(cg):
                    m = arb_lo(cg) if bool(cg > ZERO) else -arb_hi(cg)
                    if bool(m > best_pgcf):
                        best_pgcf = m
            if bool(best_pgcf > ZERO):
                return True, float(best_pgcf.lower())

    # trap check
    gM_c = [g_pt[i] + mul_iv_arb(dg_dk[i], dev_k) for i in range(7)]
    lin = sum((mul_iv_arb(gM_c[d], dev[d]) for d in range(7)), ZERO)
    rad = [arb_abs_hi(dev[d]) for d in range(7)]
    rem = ZERO
    for i in range(7):
        wii = arb_width_hi(HB[i][i])
        rem += (arb(1) / arb(8)) * wii * (rad[i] * rad[i])
        for j in range(i + 1, 7):
            wij = arb_width_hi(HB[i][j])
            rem += (arb(1) / arb(4)) * wij * (rad[i] * rad[j])
    dmid_lb = delta_lb_k_arb(m_pt, k_lo, k_hi, q_lo_ref, q_mid_ref, q_hi_ref)
    trap_lo = dmid_lb + arb_lo(HALF * lin) - rem.upper()
    if bool(trap_lo > ZERO):
        return True, float(trap_lo.lower())

    return False, float(trap_lo.lower())


def _verify_box_recursive_arb(
    clip_bounds: list[tuple[arb, arb]],
    k_lo: arb,
    k_hi: arb,
    tile_lo: int,
    tile_hi: int,
    tiles: list[dict[str, Any]],
    preferred_rule: int,
    depth: int = 0,
    max_depth: int = 6,
) -> tuple[float, int]:
    ok, margin = _try_verify_box_any_rule_arb(clip_bounds, k_lo, k_hi, tile_lo, tile_hi, tiles, preferred_rule)
    if ok:
        return margin, depth
    req(depth < max_depth, f"Rule {RULE_NAMES[preferred_rule]} failed in 200-bit Arb even after {max_depth} fallback splits (last={margin})")
    # If k spans multiple tiles, bisect k at a tile boundary first (eliminates k-wrapping cleanly)
    if tile_lo < tile_hi and (depth == 0 or float((k_hi - k_lo).upper()) > 0.05):
        tm = (tile_lo + tile_hi) // 2
        k_mid = tiles[tm]["k_hi"]
        if bool(k_lo < k_mid) and bool(k_mid < k_hi):
            m1, d1 = _verify_box_recursive_arb(clip_bounds, k_lo, k_mid, tile_lo, tm, tiles, preferred_rule, depth + 1, max_depth)
            m2, d2 = _verify_box_recursive_arb(clip_bounds, k_mid, k_hi, tm + 1, tile_hi, tiles, preferred_rule, depth + 1, max_depth)
            return min(m1, m2), max(d1, d2)
    # Otherwise bisect along widest spatial coordinate (exact union c1 U c2 = clip_bounds)
    widths = [float((clip_bounds[d][1] - clip_bounds[d][0]).upper()) for d in range(7)]
    sd = max(range(7), key=lambda d: widths[d])
    mid = (clip_bounds[sd][0] + clip_bounds[sd][1]) * HALF
    c1 = [(clip_bounds[d][0], mid if d == sd else clip_bounds[d][1]) for d in range(7)]
    c2 = [(mid if d == sd else clip_bounds[d][0], clip_bounds[d][1]) for d in range(7)]
    m1, d1 = _verify_box_recursive_arb(c1, k_lo, k_hi, tile_lo, tile_hi, tiles, preferred_rule, depth + 1, max_depth)
    m2, d2 = _verify_box_recursive_arb(c2, k_lo, k_hi, tile_lo, tile_hi, tiles, preferred_rule, depth + 1, max_depth)
    return min(m1, m2), max(d1, d2)


def verify_leaf_rule_arb(
    rule: int,
    pre_hex: list[str],
    clip_hex: list[str],
    k_lo_s: str,
    k_hi_s: str,
    tile_lo: int,
    tile_hi: int,
    dmin2: arb,
    tiles: list[dict[str, Any]],
) -> tuple[float, int]:
    """Independently re-certify a single leaf exclusion rule in 200-bit Arb.

    Returns (independently certified positive margin, fallback_subdivision_depth).
    """
    pre_bounds = [(hex_to_arb(pre_hex[2 * d]), hex_to_arb(pre_hex[2 * d + 1])) for d in range(7)]
    if rule == 0:  # sym
        res = sym_clip_arb(pre_bounds, dmin2)
        req(res is None, "sym leaf NOT certified empty by 200-bit Arb sym_clip_arb")
        return 1.0, 0

    clip_bounds = [(hex_to_arb(clip_hex[2 * d]), hex_to_arb(clip_hex[2 * d + 1])) for d in range(7)]
    verify_clip_containment(pre_bounds, clip_bounds, dmin2)

    k_lo = hex_to_arb(k_lo_s)
    k_hi = hex_to_arb(k_hi_s)

    # Verify tile range covers [k_lo, k_hi]
    req(0 <= tile_lo <= tile_hi < len(tiles), f"Invalid tile range [{tile_lo}, {tile_hi}]")
    req(bool(tiles[tile_lo]["k_lo"] <= k_lo) and bool(k_hi <= tiles[tile_hi]["k_hi"]),
        f"Tile range [{tile_lo},{tile_hi}] does not cover k=[{k_lo},{k_hi}]")

    if rule == 7:  # bas
        for ti in range(tile_lo, tile_hi + 1):
            tb = tiles[ti]["box"]
            for d in range(7):
                req(bool(tb[d][0] <= clip_bounds[d][0]) and bool(clip_bounds[d][1] <= tb[d][1]),
                    f"bas leaf not contained in tile {ti} dim {d}")
        return 1.0, 0

    return _verify_box_recursive_arb(clip_bounds, k_lo, k_hi, tile_lo, tile_hi, tiles, rule)


# Worker state for parallel leaf verification
_WORKER_DMIN2: arb | None = None
_WORKER_TILES: list[dict[str, Any]] | None = None


def _init_worker(dmin2_hex: str, tiles_raw: list[tuple[str, str, str, str, list[str]]]) -> None:
    global _WORKER_DMIN2, _WORKER_TILES
    flint.ctx.prec = 200
    _WORKER_DMIN2 = hex_to_arb(dmin2_hex)
    _WORKER_TILES = []
    for k_lo_s, k_hi_s, q_lo_s, q_hi_s, box_hex in tiles_raw:
        _WORKER_TILES.append({
            "k_lo": hex_to_arb(k_lo_s),
            "k_hi": hex_to_arb(k_hi_s),
            "q_lo": hex_to_arb(q_lo_s),
            "q_hi": hex_to_arb(q_hi_s),
            "box": [(hex_to_arb(box_hex[2 * d]), hex_to_arb(box_hex[2 * d + 1])) for d in range(7)],
        })


def _verify_leaf_batch(batch: list[tuple[str, int, str, str, int, int, list[str], list[str]]]) -> dict[str, Any]:
    req(_WORKER_DMIN2 is not None and _WORKER_TILES is not None, "Worker state uninitialized")
    counts = [0] * 8
    min_margins: dict[int, float] = {}
    tag_counts: dict[str, int] = {}
    direct_passes = 0
    subdiv_passes = 0
    max_subdiv_depth = 0
    for tag, rule, k_lo_s, k_hi_s, tile_lo, tile_hi, pre_hex, clip_hex in batch:
        m, sdepth = verify_leaf_rule_arb(
            rule, pre_hex, clip_hex, k_lo_s, k_hi_s, tile_lo, tile_hi, _WORKER_DMIN2, _WORKER_TILES
        )
        counts[rule] += 1
        tag_counts[tag] = tag_counts.get(tag, 0) + 1
        if sdepth == 0:
            direct_passes += 1
        else:
            subdiv_passes += 1
            if sdepth > max_subdiv_depth:
                max_subdiv_depth = sdepth
        if rule not in min_margins or m < min_margins[rule]:
            min_margins[rule] = m
    return {
        "counts": counts,
        "min_margins": min_margins,
        "tag_counts": tag_counts,
        "direct_passes": direct_passes,
        "subdiv_passes": subdiv_passes,
        "max_subdiv_depth": max_subdiv_depth,
    }


def _verify_tile_batch(batch: list[tuple[int, str, str, str, str, list[str]]]) -> tuple[int, float]:
    min_g = float("inf")
    for idx, k_lo_s, k_hi_s, q_lo_s, q_hi_s, box_hex in batch:
        k_lo, k_hi = hex_to_arb(k_lo_s), hex_to_arb(k_hi_s)
        q_lo, q_hi = hex_to_arb(q_lo_s), hex_to_arb(q_hi_s)
        # 1. Monotone-bracket q*(k) check
        g_lb = (ONE - q_lo) ** (k_hi + ONE) - (TWO + HALF ** k_lo) * q_lo
        g_ub = (ONE - q_hi) ** (k_lo + ONE) - (TWO + HALF ** k_hi) * q_hi
        req(bool(g_lb > ZERO), f"Tile {idx}: q_lo bracket failed (g_lb={g_lb})")
        req(bool(g_ub < ZERO), f"Tile {idx}: q_hi bracket failed (g_ub={g_ub})")
        # 2. Curve containment v_CP([q_lo, q_hi]) subseteq T_nu
        q_iv = iv_from_bounds(q_lo, q_hi)
        curve = fp_cp_coords_arb(q_iv)
        T_bounds = [(hex_to_arb(box_hex[2 * d]), hex_to_arb(box_hex[2 * d + 1])) for d in range(7)]
        T_iv = [iv_from_bounds(T_bounds[d][0], T_bounds[d][1]) for d in range(7)]
        for d in range(7):
            req(bool(T_bounds[d][0] <= arb_lo(curve[d])) and bool(arb_hi(curve[d]) <= T_bounds[d][1]),
                f"Tile {idx}: v_CP(q) not contained in tile box dim {d}")
        # 3. Non-collision and preconditioned Gershgorin PD of box Hessian via independent Jet2 AD
        k_iv = iv_from_bounds(k_lo, k_hi)
        _, _, H_arb, pt_clean = eval_F_jet2_arb(T_iv, k_iv, skip_colliding_pairs=False)
        req(all(pt_clean), f"Tile {idx}: collision inside tile box")
        mg = verify_precond_pd_arb(H_arb)
        req(mg > 0.0, f"Tile {idx}: min Gershgorin {mg} <= 0.0")
        if mg < min_g:
            min_g = mg
    return len(batch), min_g


def box_overlaps_q_exact(bounds: list[tuple[arb, arb]], qbox: list[tuple[arb, arb]]) -> bool:
    for d in range(7):
        if bool(bounds[d][1] < qbox[d][0]) or bool(bounds[d][0] > qbox[d][1]):
            return False
    return True


def verify_certificate(cert_path: pathlib.Path, workers: int = 8) -> dict[str, Any]:
    t0 = time.perf_counter()
    opener = gzip.open if cert_path.suffix == ".gz" else open

    setup_toks: list[str] | None = None
    qboxes_hex: dict[int, list[str]] = {}
    tiles_raw: list[tuple[int, str, str, str, str, str, list[str]]] = []
    tree_splits: dict[int, tuple[int, int, str, int, int, int, int, int, int, str, str, list[str], list[str]]] = {}
    tree_leaves: dict[int, tuple[int, int, int, int, int, str, str, str, list[str], list[str]]] = {}
    global_leaves: list[tuple[str, int, str, str, int, int, list[str], list[str]]] = []

    with opener(cert_path, "rt", encoding="utf-8") as fp:
        for line in fp:
            toks = line.split()
            if not toks:
                continue
            kind = toks[0]
            if kind == "SETUP":
                setup_toks = toks
            elif kind == "QBOX":
                qid = int(toks[1])
                qboxes_hex[qid] = toks[2:16]
            elif kind == "TILE":
                idx = int(toks[1])
                tiles_raw.append((idx, toks[2], toks[3], toks[4], toks[5], toks[6], toks[7:21]))
            elif kind == "TREE_SPLIT":
                qmask = int(toks[1])
                nid = int(toks[2])
                sd = int(toks[3])
                sv = toks[4]
                c1_id = int(toks[5])
                c2_id = int(toks[6])
                c1_qm = int(toks[7])
                c2_qm = int(toks[8])
                tlo = int(toks[9])
                thi = int(toks[10])
                klo, khi = toks[11], toks[12]
                pre_hex = toks[13:27]
                clip_hex = toks[27:41]
                tree_splits[nid] = (qmask, sd, sv, c1_id, c2_id, c1_qm, c2_qm, tlo, thi, klo, khi, pre_hex, clip_hex)
            elif kind == "TREE_LEAF":
                qmask = int(toks[1])
                nid = int(toks[2])
                rule = int(toks[3])
                depth = int(toks[4])
                tlo = int(toks[5])
                thi = int(toks[6])
                klo, khi, margin_s = toks[7], toks[8], toks[9]
                pre_hex = toks[10:24]
                clip_hex = toks[24:38]
                tree_leaves[nid] = (qmask, rule, depth, tlo, thi, klo, khi, margin_s, pre_hex, clip_hex)
            elif kind == "GLOBAL_LEAF":
                tag = toks[1]
                rule = int(toks[2])
                tlo = int(toks[4])
                thi = int(toks[5])
                klo, khi = toks[6], toks[7]
                pre_hex = toks[9:23]
                clip_hex = toks[23:37]
                global_leaves.append((tag, rule, klo, khi, tlo, thi, pre_hex, clip_hex))

    req(setup_toks is not None, "Missing SETUP record")
    s_lo = hex_to_arb(setup_toks[1])
    s_hi = hex_to_arb(setup_toks[2])
    k_min = hex_to_arb(setup_toks[3])
    k_max = hex_to_arb(setup_toks[4])
    dmin2_hex = setup_toks[5]
    dmin2 = hex_to_arb(dmin2_hex)
    rmax = hex_to_arb(setup_toks[6])
    xmax = hex_to_arb(setup_toks[7])
    q_global = hex_to_arb(setup_toks[8])
    U_global_hi = hex_to_arb(setup_toks[9])
    n_tiles = int(setup_toks[10])

    # 1. Verify SETUP & Jensen cutoff in 200-bit Arb
    req(bool(s_lo == arb(15) + arb(25) / arb(512)) and bool(s_hi == arb(16)),
        f"Unexpected exponent range [{s_lo}, {s_hi}]")
    req(bool(k_min == s_lo * HALF) and bool(k_max == s_hi * HALF), "k_min/k_max mismatch")
    # Sharp upper bound on sup_{k in [k_min, k_max]} M_k(q_global) by exact termwise monotonicity
    b1_g = ONE / (ONE + q_global)          # < 1 -> maximized at k_min
    b2_g = ONE / (ONE - q_global * q_global)  # > 1 -> maximized at k_max
    b3_g = b2_g * HALF                     # < 1 -> maximized at k_min
    req(bool(b1_g < ONE) and bool(b2_g > ONE) and bool(b3_g < ONE), "Unexpected q_global regime")
    U_glob_ub = FOUR * (b1_g ** k_min) + FOUR * (b2_g ** k_max) + TWO * (b3_g ** k_min)
    req(bool(arb_hi(U_glob_ub) <= U_global_hi), "U_global_hi does not upper-bound U_fp(q_global, [k_min, k_max])")
    b_j = arb(18) / (arb(25) - dmin2)
    req(bool(b_j < ONE), "Jensen b >= 1")
    req(bool(ONE + k_min * b_j.log() < ZERO), "Jensen monotonicity condition failed")
    phi_lb = (TWO / dmin2) ** k_min + arb(9) * (b_j ** k_max)
    req(bool(phi_lb > U_global_hi), f"Jensen cutoff phi(dmin2)={phi_lb} not > U_global_hi={U_global_hi}")
    phi_p_lhs = (ONE / dmin2) * ((TWO / dmin2) ** k_min)
    phi_p_rhs = (arb(9) / (arb(25) - dmin2)) * (b_j ** k_min)
    req(bool(phi_p_lhs > phi_p_rhs), "Jensen phi'(dmin2) < 0 failed")
    req(bool(rmax >= (FOUR / dmin2 - ONE).sqrt()), "rmax lower-bound violation")
    req(bool(xmax >= (rmax * rmax - ONE) / (TWO * rmax)), "xmax lower-bound violation")

    # 2. Verify ALL 256 inner-basin tube tiles in 200-bit Arb
    tiles_raw.sort(key=lambda r: r[0])
    req(len(tiles_raw) == n_tiles == 256, f"Expected 256 tiles, found {len(tiles_raw)}")
    for i, rec in enumerate(tiles_raw):
        req(rec[0] == i, f"Tile index gap at {i}")
        kl, kh = hex_to_arb(rec[1]), hex_to_arb(rec[2])
        if i == 0:
            req(bool(kl == k_min), "Tile 0 k_lo != k_min")
        else:
            prev_kh = hex_to_arb(tiles_raw[i - 1][2])
            req(bool(kl == prev_kh), f"Tile k-gap between {i-1} and {i}")
        if i == n_tiles - 1:
            req(bool(kh == k_max), "Last tile k_hi != k_max")

    tile_jobs = [(r[0], r[1], r[2], r[3], r[4], r[6]) for r in tiles_raw]
    t_chunk = max(1, (len(tile_jobs) + workers - 1) // workers)
    tile_batches = [tile_jobs[i : i + t_chunk] for i in range(0, len(tile_jobs), t_chunk)]
    if workers > 1:
        with ProcessPoolExecutor(max_workers=workers) as ex:
            tile_res = list(ex.map(_verify_tile_batch, tile_batches))
    else:
        tile_res = [_verify_tile_batch(b) for b in tile_batches]
    min_tile_gersh = min(r[1] for r in tile_res)

    # 3. Verify complete, gap-free binary-tree partition of Q1 and Q2 (both TBP canonical neighborhoods)
    req(1 in qboxes_hex and 2 in qboxes_hex, "Missing QBOX 1 or QBOX 2")
    q1 = [(hex_to_arb(qboxes_hex[1][2 * d]), hex_to_arb(qboxes_hex[1][2 * d + 1])) for d in range(7)]
    q2 = [(hex_to_arb(qboxes_hex[2][2 * d]), hex_to_arb(qboxes_hex[2][2 * d + 1])) for d in range(7)]

    # Verify exact stationary TBP representatives lie in Q1 and Q2
    s3 = arb(3).sqrt()
    v_tbp1 = [ONE, -HALF, -s3 * HALF, ZERO, ZERO, -HALF, s3 * HALF]
    v_tbp2 = [ONE, ZERO, -ONE / s3, -ONE, ZERO, ZERO, ONE / s3]
    for d in range(7):
        req(bool(q1[d][0] <= v_tbp1[d]) and bool(v_tbp1[d] <= q1[d][1]), f"v_TBP^(1) outside Q1 dim {d}")
        req(bool(q2[d][0] <= v_tbp2[d]) and bool(v_tbp2[d] <= q2[d][1]), f"v_TBP^(2) outside Q2 dim {d}")

    root_box = [
        (ONE, rmax),
        (-rmax, xmax), (-rmax, rmax),
        (-rmax, xmax), (-rmax, rmax),
        (-rmax, xmax), (-rmax, rmax),
    ]
    # Queue of expected nodes: node_id -> (qmask, pre_bounds, k_lo, k_hi)
    expected: dict[int, tuple[int, list[tuple[arb, arb]], arb, arb]] = {1: (3, root_box, k_min, k_max)}
    visited_splits = 0
    visited_leaves = 0
    q1_leaves = 0
    q2_leaves = 0
    exited_branches = 0

    stack = [1]
    while stack:
        nid = stack.pop()
        qm, exp_b, exp_klo, exp_khi = expected.pop(nid)
        if nid in tree_splits:
            rec = tree_splits[nid]
            r_qm, sd, sv_s, c1_id, c2_id, c1_qm, c2_qm, _tlo, _thi, klo_s, khi_s, pre_hex, clip_hex = rec
            req(r_qm == qm, f"Split node {nid}: qmask mismatch {r_qm} vs {qm}")
            req(bool(hex_to_arb(klo_s) == exp_klo) and bool(hex_to_arb(khi_s) == exp_khi),
                f"Split node {nid}: k interval mismatch")
            pre_b = [(hex_to_arb(pre_hex[2 * d]), hex_to_arb(pre_hex[2 * d + 1])) for d in range(7)]
            clip_b = [(hex_to_arb(clip_hex[2 * d]), hex_to_arb(clip_hex[2 * d + 1])) for d in range(7)]
            for d in range(7):
                req(bool(pre_b[d][0] == exp_b[d][0]) and bool(pre_b[d][1] == exp_b[d][1]),
                    f"Split node {nid}: pre_b mismatch on dim {d}")
            # Verify sym_clip soundness in 200-bit Arb!
            verify_clip_containment(pre_b, clip_b, dmin2)
            sv = hex_to_arb(sv_s)
            if sd == 7:
                req(bool(exp_klo < sv) and bool(sv < exp_khi), f"Split node {nid}: invalid k split")
                c1_b, c2_b = clip_b, clip_b
                c1_klo, c1_khi = exp_klo, sv
                c2_klo, c2_khi = sv, exp_khi
            else:
                req(0 <= sd < 7, f"Split node {nid}: invalid sd={sd}")
                req(bool(clip_b[sd][0] < sv) and bool(sv < clip_b[sd][1]), f"Split node {nid}: invalid x split")
                c1_b = [(clip_b[d][0], sv if d == sd else clip_b[d][1]) for d in range(7)]
                c2_b = [(sv if d == sd else clip_b[d][0], clip_b[d][1]) for d in range(7)]
                c1_klo, c1_khi = exp_klo, exp_khi
                c2_klo, c2_khi = exp_klo, exp_khi

            for cid, cqm, cb, cklo, ckhi in ((c1_id, c1_qm, c1_b, c1_klo, c1_khi),
                                             (c2_id, c2_qm, c2_b, c2_klo, c2_khi)):
                hits_q1 = (qm & 1) != 0 and box_overlaps_q_exact(cb, q1)
                hits_q2 = (qm & 2) != 0 and box_overlaps_q_exact(cb, q2)
                exp_cqm = (1 if hits_q1 else 0) | (2 if hits_q2 else 0)
                if cid == 0:
                    req(exp_cqm == 0, f"Split node {nid}: pruned child still overlaps Q1/Q2 (exp_cqm={exp_cqm})")
                    exited_branches += 1
                else:
                    req((cqm & exp_cqm) == exp_cqm, f"Split node {nid}: child {cid} qmask {cqm} misses {exp_cqm}")
                    expected[cid] = (cqm, cb, cklo, ckhi)
                    stack.append(cid)
            visited_splits += 1
        elif nid in tree_leaves:
            rec = tree_leaves[nid]
            r_qm, _rule, _depth, _tlo, _thi, klo_s, khi_s, _ms, pre_hex, _clip_hex = rec
            req(r_qm == qm, f"Leaf node {nid}: qmask mismatch")
            req(bool(hex_to_arb(klo_s) == exp_klo) and bool(hex_to_arb(khi_s) == exp_khi),
                f"Leaf node {nid}: k interval mismatch")
            pre_b = [(hex_to_arb(pre_hex[2 * d]), hex_to_arb(pre_hex[2 * d + 1])) for d in range(7)]
            for d in range(7):
                req(bool(pre_b[d][0] == exp_b[d][0]) and bool(pre_b[d][1] == exp_b[d][1]),
                    f"Leaf node {nid}: pre_b mismatch on dim {d}")
            visited_leaves += 1
            if qm & 1:
                q1_leaves += 1
            if qm & 2:
                q2_leaves += 1
        else:
            raise ReplayError(f"Dangling node_id {nid} not found in TREE_SPLIT or TREE_LEAF!")

    req(len(expected) == 0, f"Unvisited expected nodes remaining: {len(expected)}")
    req(visited_splits == len(tree_splits), f"Unreachable TREE_SPLITs: {len(tree_splits) - visited_splits}")
    req(visited_leaves == len(tree_leaves), f"Unreachable TREE_LEAFs: {len(tree_leaves) - visited_leaves}")

    # 4. Independently verify 100% of TREE_LEAFs and GLOBAL_LEAFs in 200-bit Arb!
    all_leaf_jobs: list[tuple[str, int, str, str, int, int, list[str], list[str]]] = []
    for nid, rec in tree_leaves.items():
        qmask, rule, _depth, tlo, thi, klo_s, khi_s, _ms, pre_hex, clip_hex = rec
        tag = f"tree_q{qmask}"
        all_leaf_jobs.append((tag, rule, klo_s, khi_s, tlo, thi, pre_hex, clip_hex))
    all_leaf_jobs.extend(global_leaves)

    tiles_ser = [(r[1], r[2], r[3], r[4], r[6]) for r in tiles_raw]
    chunk = max(1, (len(all_leaf_jobs) + workers * 4 - 1) // (workers * 4))
    batches = [all_leaf_jobs[i : i + chunk] for i in range(0, len(all_leaf_jobs), chunk)]

    if workers > 1:
        with ProcessPoolExecutor(
            max_workers=workers, initializer=_init_worker, initargs=(dmin2_hex, tiles_ser)
        ) as ex:
            batch_res = list(ex.map(_verify_leaf_batch, batches))
    else:
        _init_worker(dmin2_hex, tiles_ser)
        batch_res = [_verify_leaf_batch(b) for b in batches]

    total_by_rule = [0] * 8
    min_margin_by_rule: dict[str, float] = {}
    tag_totals: dict[str, int] = {}
    direct_total = 0
    subdiv_total = 0
    max_subdiv = 0
    for br in batch_res:
        for r in range(8):
            total_by_rule[r] += br["counts"][r]
        for r, mv in br["min_margins"].items():
            rn = RULE_NAMES[r]
            if rn not in min_margin_by_rule or mv < min_margin_by_rule[rn]:
                min_margin_by_rule[rn] = mv
        for tg, cnt in br["tag_counts"].items():
            tag_totals[tg] = tag_totals.get(tg, 0) + cnt
        direct_total += br["direct_passes"]
        subdiv_total += br["subdiv_passes"]
        if br["max_subdiv_depth"] > max_subdiv:
            max_subdiv = br["max_subdiv_depth"]

    dt = time.perf_counter() - t0
    return {
        "certificate": cert_path.name,
        "precision": "200-bit flint.arb (independent Jet2 + JetVK AD)",
        "setup_jensen_verified": True,
        "tiles_verified": len(tiles_raw),
        "min_tile_gershgorin_arb": min_tile_gersh,
        "tbp_subtrees_complete": True,
        "tbp_tree_splits_verified": visited_splits,
        "tbp_tree_exited_branches": exited_branches,
        "tbp_q1_leaves_verified": q1_leaves,
        "tbp_q2_leaves_verified": q2_leaves,
        "total_leaf_checks_passed": sum(total_by_rule),
        "direct_passes": direct_total,
        "subdivided_passes": subdiv_total,
        "max_fallback_depth": max_subdiv,
        "violations": 0,
        "by_rule": {RULE_NAMES[r]: total_by_rule[r] for r in range(8)},
        "by_population": tag_totals,
        "min_arb_margin_by_rule": {k: float(f"{v:.6e}") for k, v in sorted(min_margin_by_rule.items())},
        "elapsed_sec": round(dt, 2),
    }


def main() -> int:
    ap = argparse.ArgumentParser(description="Independent 200-bit Arb replay of [15 + 25/512, 16] certificate.")
    default_cert = pathlib.Path(__file__).resolve().parent.parent / "logs" / "cert_15_to_16_arb.txt"
    ap.add_argument("cert", nargs="?", type=pathlib.Path, default=default_cert)
    ap.add_argument("--workers", type=int, default=min(16, os.cpu_count() or 1))
    ap.add_argument("--json-out", type=pathlib.Path, default=None)
    args = ap.parse_args()

    try:
        res = verify_certificate(args.cert.resolve(), workers=max(1, args.workers))
    except ReplayError as exc:
        print(f"ARB REPLAY FAILED: {exc}", file=sys.stderr)
        return 1

    if args.json_out is not None:
        args.json_out.write_text(json.dumps(res, indent=2) + "\n", encoding="utf-8")

    print(
        f"200-bit Arb [15+25/512, 16] Replay PASS: "
        f"setup=OK, tiles={res['tiles_verified']}/256 (min_gersh={res['min_tile_gershgorin_arb']:.6f}), "
        f"TBP_subtrees=COMPLETE (splits={res['tbp_tree_splits_verified']}, Q1_leaves={res['tbp_q1_leaves_verified']}, Q2_leaves={res['tbp_q2_leaves_verified']}), "
        f"leaves_verified={res['total_leaf_checks_passed']} (direct={res['direct_passes']}, fallback_subdiv={res['subdivided_passes']}, max_d={res['max_fallback_depth']}), "
        f"VIOLATIONS={res['violations']} ({res['elapsed_sec']}s)"
    )
    print(f"  by_rule: {res['by_rule']}")
    print(f"  by_population: {res['by_population']}")
    print(f"  min_arb_margin_by_rule: {res['min_arb_margin_by_rule']}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
