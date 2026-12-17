#!/usr/bin/env python3
"""200-bit python-flint Arb cross-checker for interval Hessians, d/dk grad_v F_k,
k-centered gradients, and U_fp enclosures using independent 200-bit automatic differentiation.

Rather than duplicating the hand-derived C++ derivative formulas, this script propagates
exact 2nd-order truncated Taylor jets (Jet2) and mixed (v, k) dual jets (JetVK) directly
through the raw definition of F_k(v) in 200-bit Arb arithmetic.
"""
from __future__ import annotations

import math
import os
import sys
import flint
from flint import arb

flint.ctx.prec = 200

ZERO = arb(0)
ONE = arb(1)
HALF = arb(1) / arb(2)


def hex_to_arb(s: str) -> arb:
    f = float.fromhex(s)
    if f == 0.0:
        return ZERO
    m, e = math.frexp(f)
    return arb(int(m * (1 << 53))) * (arb(2) ** (e - 53))


# ---------------------------------------------------------------------------
# Independent 200-bit Arb 2nd-order AD jet (value, 7D gradient, 7x7 Hessian)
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
        # f(x) = x^{-1}, f' = -x^{-2}, f'' = 2 x^{-3}
        inv1 = ONE / self.v
        d1 = -inv1 * inv1
        d2 = (arb(2) * inv1) * (inv1 * inv1)
        g = [d1 * self.g[i] for i in range(7)]
        h = [
            [d1 * self.h[i][j] + d2 * self.g[i] * self.g[j] for j in range(7)]
            for i in range(7)
        ]
        return Jet2(inv1, g, h)

    def rpow(self, k: arb) -> Jet2:
        # f(x) = x^k, f' = k x^{k-1}, f'' = k(k-1) x^{k-2}
        v = self.v ** k
        inv1 = ONE / self.v
        d1 = k * v * inv1
        d2 = (k - ONE) * d1 * inv1
        g = [d1 * self.g[i] for i in range(7)]
        h = [
            [d1 * self.h[i][j] + d2 * self.g[i] * self.g[j] for j in range(7)]
            for i in range(7)
        ]
        return Jet2(v, g, h)


def eval_F_jet2_arb(pt: list[arb], k: arb) -> tuple[arb, list[arb], list[list[arb]]]:
    """Compute exact (F_k, grad_v F_k, nabla_v^2 F_k) directly from the raw energy definition."""
    jv = [Jet2.var(pt[d], d) for d in range(7)]
    px = [jv[0], jv[1], jv[3], jv[5]]
    py = [Jet2(ZERO), jv[2], jv[4], jv[6]]
    q = [px[i] * px[i] + py[i] * py[i] + ONE for i in range(4)]
    tot = Jet2(ZERO)
    for i in range(4):
        tot = tot + (q[i] * HALF).rpow(k)
    for i in range(4):
        for j in range(i + 1, 4):
            dx = px[i] - px[j]
            dy = py[i] - py[j]
            d2 = dx * dx + dy * dy
            r = (q[i] * q[j] * HALF) * d2.inv()
            tot = tot + r.rpow(k)
    return tot.v, tot.g, tot.h


# ---------------------------------------------------------------------------
# Independent 200-bit Arb mixed (v, k) jet for grad_v F_k and d/dk grad_v F_k
# ---------------------------------------------------------------------------
class JetVK:
    """First-order jet in v with exact k-sensitivity for r^k terms:
       stores (val, dv[0..6], dk, dvk[0..6])."""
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
        # Used for purely spatial quantities (dk = 0, dvk = 0)
        inv1 = ONE / self.v
        d1 = -inv1 * inv1
        return JetVK(inv1, [d1 * self.dv[i] for i in range(7)])

    def rpow_k(self, k: arb) -> JetVK:
        # For spatial base r(v) (with dk = 0):
        #   val = r^k
        #   dv  = k * r^{k-1} * r_v
        #   dk  = r^k * ln(r)
        #   dvk = d/dk (k * r^{k-1}) * r_v = r^{k-1} * (1 + k * ln(r)) * r_v
        ln_r = self.v.log()
        rk = self.v ** k
        rkm1 = rk / self.v
        c_v = k * rkm1
        c_vk = rkm1 * (ONE + k * ln_r)
        return JetVK(
            rk,
            [c_v * self.dv[i] for i in range(7)],
            rk * ln_r,
            [c_vk * self.dv[i] for i in range(7)],
        )


def eval_grad_and_dk_arb(m: list[arb], k: arb) -> tuple[list[arb], list[arb]]:
    """Compute exact (grad_v F_k(m), d/dk grad_v F_k(m)) directly from raw F_k definition."""
    jv = [JetVK.var(m[d], d) for d in range(7)]
    px = [jv[0], jv[1], jv[3], jv[5]]
    py = [JetVK(ZERO), jv[2], jv[4], jv[6]]
    q = [px[i] * px[i] + py[i] * py[i] + ONE for i in range(4)]
    tot = JetVK(ZERO)
    for i in range(4):
        tot = tot + (q[i] * HALF).rpow_k(k)
    for i in range(4):
        for j in range(i + 1, 4):
            dx = px[i] - px[j]
            dy = py[i] - py[j]
            d2 = dx * dx + dy * dy
            r = (q[i] * q[j] * HALF) * d2.inv_vonly()
            tot = tot + r.rpow_k(k)
    return tot.dv, tot.dvk


def U_fp_and_dk_arb(q0: arb, k: arb) -> tuple[arb, arb]:
    b1 = ONE / (ONE + q0)
    b2 = ONE / (ONE - q0 * q0)
    b3 = b2 * HALF
    T1, T2, T3 = 4 * (b1 ** k), 4 * (b2 ** k), 2 * (b3 ** k)
    return T1 + T2 + T3, T1 * b1.log() + T2 * b2.log() + T3 * b3.log()


def main() -> int:
    base = sys.argv[1] if len(sys.argv) > 1 else "."
    path = os.path.join(base, "arb_check_v4_derivs.txt")
    n = 0
    bad_box_fg = 0
    bad_box_hess = 0
    bad_dgdk = 0
    bad_genc = 0
    bad_mid_hess = 0
    bad_u = 0

    with open(path, encoding="utf-8") as fp:
        for line in fp:
            toks = line.split()
            if len(toks) != 177:
                print(f"FORMAT ERROR line {n}: expected 177 tokens, got {len(toks)}", file=sys.stderr)
                return 1
            m = [hex_to_arb(toks[d]) for d in range(7)]
            pt = [hex_to_arb(toks[7 + d]) for d in range(7)]
            k_mid = hex_to_arb(toks[14])
            k_pt = hex_to_arb(toks[15])
            q0 = hex_to_arb(toks[16])

            pos = 17

            def next_iv() -> tuple[arb, arb]:
                nonlocal pos
                lo = hex_to_arb(toks[pos])
                hi = hex_to_arb(toks[pos + 1])
                pos += 2
                return lo, hi

            # 1. Check box eval_vgh_c at sampled interior (pt, k_pt)
            F_ex, gB_ex, HB_ex = eval_F_jet2_arb(pt, k_pt)
            lo, hi = next_iv()
            if not (lo <= F_ex and F_ex <= hi):
                print(f"BOX F VIOLATION line {n}")
                bad_box_fg += 1
            for d in range(7):
                lo, hi = next_iv()
                if not (lo <= gB_ex[d] and gB_ex[d] <= hi):
                    print(f"BOX GRAD VIOLATION line {n} dim {d}")
                    bad_box_fg += 1
            for r in range(7):
                for c in range(r, 7):
                    lo, hi = next_iv()
                    if not (lo <= HB_ex[r][c] and HB_ex[r][c] <= hi):
                        print(f"BOX HESSIAN VIOLATION line {n} ({r},{c})")
                        bad_box_hess += 1

            # 2. Check midpoint dg_dk(m, k_pt) and k-centered g_enc(m, k_pt)
            g_ex, dgdk_ex = eval_grad_and_dk_arb(m, k_pt)
            for d in range(7):
                lo, hi = next_iv()
                if not (lo <= dgdk_ex[d] and dgdk_ex[d] <= hi):
                    print(f"d/dk GRAD VIOLATION line {n} dim {d}")
                    bad_dgdk += 1
            for d in range(7):
                lo, hi = next_iv()
                if not (lo <= g_ex[d] and g_ex[d] <= hi):
                    print(f"K-CENTERED GRAD VIOLATION line {n} dim {d}")
                    bad_genc += 1

            # 3. Check midpoint Hessian HM_pt(m, k_mid)
            _, _, HM_ex = eval_F_jet2_arb(m, k_mid)
            for r in range(7):
                for c in range(r, 7):
                    lo, hi = next_iv()
                    if not (lo <= HM_ex[r][c] and HM_ex[r][c] <= hi):
                        print(f"MID HESSIAN VIOLATION line {n} ({r},{c})")
                        bad_mid_hess += 1

            # 4. Check U_fp(q0, k_pt) and dU_fp/dk(q0, k_pt)
            U_ex, dU_ex = U_fp_and_dk_arb(q0, k_pt)
            Ulo, Uhi = next_iv()
            dlo, dhi = next_iv()
            if not (Ulo <= U_ex and U_ex <= Uhi):
                print(f"U VIOLATION line {n}")
                bad_u += 1
            if not (dlo <= dU_ex and dU_ex <= dhi):
                print(f"dU VIOLATION line {n}")
                bad_u += 1

            n += 1

    bad = bad_box_fg + bad_box_hess + bad_dgdk + bad_genc + bad_mid_hess + bad_u
    print(
        f"v4 box Hessian + d/dk grad + k-centered grad + U_fp Arb 200-bit AD check: "
        f"{n} x 80 = {80 * n} scalar checks (0 skipped), VIOLATIONS={bad} "
        f"[box_FG={bad_box_fg}, box_H={bad_box_hess}, dg_dk={bad_dgdk}, "
        f"g_enc={bad_genc}, mid_H={bad_mid_hess}, U_fp={bad_u}]"
    )
    if n != 2000 or bad != 0:
        print(f"FAILED: n={n}, bad={bad}", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
