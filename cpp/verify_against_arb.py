#!/usr/bin/env python3
"""200-bit python-flint Arb cross-checker for rigorous_iv.hpp enclosures."""
import math
import os
import sys
import flint
from flint import arb

flint.ctx.prec = 200


def hex_to_arb(s: str) -> arb:
    f = float.fromhex(s)
    if f == 0.0:
        return arb(0)
    m, e = math.frexp(f)
    mi = int(m * (1 << 53))
    return arb(mi) * (arb(2) ** (e - 53))


def check_elem(path: str) -> tuple[int, int, dict[str, int]]:
    n = 0
    bad = 0
    max_ulps = {"log": 0, "exp": 0, "pow": 0, "sqrt": 0}
    with open(path, encoding="utf-8") as fp:
        for line in fp:
            parts = [p.strip().split() for p in line.split("|")]
            b = hex_to_arb(parts[0][0])
            x = hex_to_arb(parts[0][1])
            k = hex_to_arb(parts[0][2])

            cases = [
                ("log", b.log(), parts[1]),
                ("exp", x.exp(), parts[2]),
                ("pow", b ** k, parts[3]),
                ("sqrt", b.sqrt(), parts[4]),
            ]
            for name, exact, (slo, shi) in cases:
                lo = hex_to_arb(slo)
                hi = hex_to_arb(shi)
                if not (lo <= exact and exact <= hi):
                    print(f"VIOLATION {name} line {n}: exact={exact}, cpp=[{slo}, {shi}]")
                    bad += 1
                flo, fhi = float.fromhex(slo), float.fromhex(shi)
                if math.isfinite(flo) and math.isfinite(fhi) and fhi > flo:
                    ulp = math.ulp(max(abs(flo), abs(fhi)))
                    if ulp > 0:
                        u = int(round((fhi - flo) / ulp))
                        if u > max_ulps[name]:
                            max_ulps[name] = u
            n += 1
    print(f"Elementary Arb 200-bit check: {n} x 4 = {4 * n} tests, VIOLATIONS={bad}, max_width_ulps={max_ulps}")
    return 4 * n, bad, max_ulps


def eval_F_and_dk_arb(pt: list[arb], k: arb) -> tuple[arb, arb]:
    px = [pt[0], pt[1], pt[3], pt[5]]
    py = [arb(0), pt[2], pt[4], pt[6]]
    q = [arb(1) + px[i] * px[i] + py[i] * py[i] for i in range(4)]
    tot = arb(0)
    dtot = arb(0)
    for i in range(4):
        base = q[i] / 2
        T = base ** k
        tot += T
        dtot += T * base.log()
    for i in range(4):
        for j in range(i + 1, 4):
            d2 = (px[i] - px[j]) ** 2 + (py[i] - py[j]) ** 2
            base = (q[i] * q[j]) / (2 * d2)
            T = base ** k
            tot += T
            dtot += T * base.log()
    return tot, dtot


def check_8d(path: str) -> tuple[int, int, int]:
    checked = 0
    bad = 0
    skipped = 0
    with open(path, encoding="utf-8") as fp:
        for idx, line in enumerate(fp):
            parts = [p.strip().split() for p in line.split("|")]
            pt = [hex_to_arb(s) for s in parts[0][:7]]
            k = hex_to_arb(parts[0][7])
            flo_s, fhi_s = parts[1]
            dlo_s, dhi_s = parts[2]
            if "nan" in flo_s or "nan" in fhi_s or "inf" in fhi_s or "nan" in dlo_s or "nan" in dhi_s or "inf" in dhi_s:
                skipped += 1
                continue
            F_ex, dF_ex = eval_F_and_dk_arb(pt, k)
            Flo, Fhi = hex_to_arb(flo_s), hex_to_arb(fhi_s)
            dlo, dhi = hex_to_arb(dlo_s), hex_to_arb(dhi_s)
            if not (Flo <= F_ex and F_ex <= Fhi):
                print(f"8D F VIOLATION line {idx}: exact={F_ex}, cpp=[{flo_s}, {fhi_s}]")
                bad += 1
            if not (dlo <= dF_ex and dF_ex <= dhi):
                print(f"8D dF VIOLATION line {idx}: exact={dF_ex}, cpp=[{dlo_s}, {dhi_s}]")
                bad += 1
            checked += 1
    print(f"8D Box Arb 200-bit check: {checked} boxes x 2 = {2 * checked} scalar checks ({skipped} skipped), VIOLATIONS={bad}")
    return checked, skipped, bad


def main() -> int:
    base = sys.argv[1] if len(sys.argv) > 1 else "."
    n_elem, bad_elem, _ = check_elem(os.path.join(base, "arb_check_elem.txt"))
    n_8d, skipped_8d, bad_8d = check_8d(os.path.join(base, "arb_check_8d.txt"))
    if n_elem != 40000 or n_8d != 10000 or skipped_8d != 0 or bad_elem != 0 or bad_8d != 0:
        print(
            f"FAILED: n_elem={n_elem}, n_8d={n_8d}, skipped_8d={skipped_8d}, bad_elem={bad_elem}, bad_8d={bad_8d}",
            file=sys.stderr,
        )
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
