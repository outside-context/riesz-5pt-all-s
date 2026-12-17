#pragma once
/*
 * rigorous_iv.hpp — Outward-rounded IEEE-754 FE_UPWARD interval arithmetic
 * without reliance on standard-library transcendental enclosures or heuristic padding.
 *
 * Required compiler flags: -frounding-math -fno-fast-math -ffp-contract=off
 * Calling invariant: caller holds FE_UPWARD rounding mode (verified via fesetround/fegetround)
 * under standard gradual-underflow binary64 arithmetic (no flush-to-zero / denormals-are-zero).
 *
 * Every interval transcendental enclosure is computed from IEEE-754 +, -, *, /, sqrt, frexp, ldexp,
 * and nearbyint:
 *   - iv_sqrt_pos: u = RN_up(sqrt(a_hi)); l = 0 if a_lo == 0, +inf if a_lo == +inf, else
 *                  -RN_up((-a_lo) / RN_up(sqrt(a_lo))) <= sqrt(a_lo).
 *   - iv_log_pt:   exact binary reduction x = m * 2^e, m in [0.7071067811865475, 1.4142135623730951],
 *                  atanh transformation t = (m-1)/(m+1) (|t| < 0.1716, u = t^2 < 0.03),
 *                  degree-21 odd Taylor sum 2*t * sum_{n=0}^{10} t^{2n}/(2n+1) with Arb-verified
 *                  hex interval coefficients + geometric tail bound |R_11(t)| <= (2/23)*|t|*u^11/(1-u)
 *                  + Cody-Waite e * ln(2) interval (|e| <= 1075, 32-bit LN2_CW_HI -> bit-exact).
 *   - iv_exp_pt:   Cody-Waite range reduction x = n*LN2_CW_HI + (x - n*LN2_CW_HI) = n*ln(2) + r
 *                  with integer n (|n| <= 1075, so n * LN2_CW_HI is exact in binary64);
 *                  under FE_UPWARD, std::nearbyint rounds upward so |r| <= ln(2) + eps, and
 *                  iv_exp_reduced performs exact power-of-two halving exp(r) = exp(r/2)^2 whenever
 *                  |r| > 0.5 before applying the degree-15 Taylor sum + Lagrange remainder
 *                  |R_16(r)| <= (2/16!) * |r|^16 (valid since exp(0.5) < 2) and outward scaling by 2^n.
 *   - iv_pow_iv:   two-corner monotonicity on b > 0, k >= 0 using iv_exp_iv(k * iv_log_pt(b)).
 *
 * Contract: callers hold FE_UPWARD on every executing thread. Invalid intervals (NaN endpoints or
 * reversed endpoints lo > hi) are rejected by iv_invalid(). NaN-propagating helpers iv_fmax_nan and
 * iv_fmin_nan replace std::fmax/std::fmin so no NaN can ever be silently discarded. Proof-critical
 * elimination checks accept only valid (non-NaN, lo <= hi) enclosures (permitting conservative
 * extended-real infinite overflow bounds such as [1e307, +inf] from iv_exp_pt, which remain sound
 * in one-sided inequality tests), while iv_valid_finite additionally enforces finite endpoints for
 * tile containment and Hessian preconditioning.
 */

#include <cfenv>
#include <cmath>
#include <cstdint>
#include <algorithm>

#pragma STDC FENV_ACCESS ON

struct Iv {
  double lo, hi;
};

static inline bool iv_isnan(Iv a) {
  return std::isnan(a.lo) || std::isnan(a.hi);
}

static inline bool iv_invalid(Iv a) {
  return std::isnan(a.lo) || std::isnan(a.hi) || a.lo > a.hi;
}

static inline bool iv_valid_finite(Iv a) {
  return std::isfinite(a.lo) && std::isfinite(a.hi) && a.lo <= a.hi;
}

/* Strictly NaN-propagating max/min (unlike IEEE-754 std::fmax/std::fmin, which discard NaNs). */
static inline double iv_fmax_nan(double a, double b) {
  if (std::isnan(a) || std::isnan(b)) return NAN;
  return (a > b) ? a : b;
}

static inline double iv_fmin_nan(double a, double b) {
  if (std::isnan(a) || std::isnan(b)) return NAN;
  return (a < b) ? a : b;
}

static inline Iv iv_c(double v) { return {v, v}; }

static inline Iv iv_add(Iv a, Iv b) {
  if (iv_invalid(a) || iv_invalid(b)) return {NAN, NAN};
  double lo = -((-a.lo) + (-b.lo));
  double hi = a.hi + b.hi;
  if (std::isnan(lo) || std::isnan(hi)) return {NAN, NAN};
  return {lo, hi};
}

static inline Iv iv_sub(Iv a, Iv b) {
  if (iv_invalid(a) || iv_invalid(b)) return {NAN, NAN};
  double lo = -((-a.lo) + b.hi);
  double hi = a.hi + (-b.lo);
  if (std::isnan(lo) || std::isnan(hi)) return {NAN, NAN};
  return {lo, hi};
}

static inline Iv iv_neg(Iv a) {
  if (iv_invalid(a)) return {NAN, NAN};
  return {-a.hi, -a.lo};
}

static inline Iv iv_scale(double k, Iv a) {
  if (std::isnan(k) || iv_invalid(a)) return {NAN, NAN};
  double lo, hi;
  if (k >= 0.0) {
    lo = -((-k) * a.lo);
    hi = k * a.hi;
  } else {
    lo = -((-k) * a.hi);
    hi = k * a.lo;
  }
  if (std::isnan(lo) || std::isnan(hi)) return {NAN, NAN};
  return {lo, hi};
}

static inline Iv iv_mul(Iv a, Iv b) {
  if (iv_invalid(a) || iv_invalid(b)) return {NAN, NAN};
  double l1 = -((-a.lo) * b.lo);
  double l2 = -((-a.lo) * b.hi);
  double l3 = -((-a.hi) * b.lo);
  double l4 = -((-a.hi) * b.hi);
  double u1 = a.lo * b.lo;
  double u2 = a.lo * b.hi;
  double u3 = a.hi * b.lo;
  double u4 = a.hi * b.hi;
  if (std::isnan(l1) || std::isnan(l2) || std::isnan(l3) || std::isnan(l4) ||
      std::isnan(u1) || std::isnan(u2) || std::isnan(u3) || std::isnan(u4)) {
    return {NAN, NAN};
  }
  double lo = l1;
  if (l2 < lo) lo = l2;
  if (l3 < lo) lo = l3;
  if (l4 < lo) lo = l4;
  double hi = u1;
  if (u2 > hi) hi = u2;
  if (u3 > hi) hi = u3;
  if (u4 > hi) hi = u4;
  return {lo, hi};
}

static inline Iv iv_sq(Iv a) {
  if (iv_invalid(a)) return {NAN, NAN};
  double lo;
  if (a.hi < 0.0) lo = -((-a.hi) * a.hi);
  else if (a.lo > 0.0) lo = -((-a.lo) * a.lo);
  else lo = 0.0;
  double u1 = a.lo * a.lo;
  double u2 = a.hi * a.hi;
  double hi = (u1 > u2) ? u1 : u2;
  return {lo, hi};
}

static inline Iv iv_inv_pos(Iv a) {
  if (iv_invalid(a) || a.lo <= 0.0) return {NAN, NAN};
  return {-((-1.0) / a.hi), 1.0 / a.lo};
}

/* Rigorous FE_UPWARD square root for a >= 0:
 *   If a.lo == 0: lo = 0.
 *   If a.lo == +inf: lo = +inf.
 *   If 0 < a.lo < +inf: in FE_UPWARD, u0 = sqrt(a.lo) >= exact_sqrt(a.lo),
 *     hence exact_sqrt(a.lo) >= a.lo / u0 >= -((-a.lo) / u0).
 *   And hi = sqrt(a.hi) >= exact_sqrt(a.hi) in FE_UPWARD (0 if a.hi == 0). */
static inline Iv iv_sqrt_pos(Iv a) {
  if (iv_invalid(a) || a.lo < 0.0) return {NAN, NAN};
  double lo = 0.0;
  if (a.lo > 0.0) {
    if (std::isinf(a.lo)) {
      lo = INFINITY;
    } else {
      double u0 = std::sqrt(a.lo);
      lo = -((-a.lo) / u0);
      if (lo < 0.0) lo = 0.0;
    }
  }
  double hi = (a.hi > 0.0) ? std::sqrt(a.hi) : 0.0;
  return {lo, hi};
}

/* Exact 256-bit Arb-verified IEEE-754 double interval constants */
static constexpr double LN2_CW_HI = 0x1.62e42fee00000p-1; /* 32 exact leading bits */
static constexpr Iv LN2_CW_LO_IV = {0x1.a39ef35793c76p-33, 0x1.a39ef35793c77p-33};

static constexpr Iv ATANH_C[11] = {
  {0x1.0000000000000p+0, 0x1.0000000000000p+0}, /* 1/1  */
  {0x1.5555555555555p-2, 0x1.5555555555556p-2}, /* 1/3  */
  {0x1.9999999999999p-3, 0x1.999999999999ap-3}, /* 1/5  */
  {0x1.2492492492492p-3, 0x1.2492492492493p-3}, /* 1/7  */
  {0x1.c71c71c71c71cp-4, 0x1.c71c71c71c71dp-4}, /* 1/9  */
  {0x1.745d1745d1745p-4, 0x1.745d1745d1746p-4}, /* 1/11 */
  {0x1.3b13b13b13b13p-4, 0x1.3b13b13b13b14p-4}, /* 1/13 */
  {0x1.1111111111111p-4, 0x1.1111111111112p-4}, /* 1/15 */
  {0x1.e1e1e1e1e1e1ep-5, 0x1.e1e1e1e1e1e1fp-5}, /* 1/17 */
  {0x1.af286bca1af28p-5, 0x1.af286bca1af29p-5}, /* 1/19 */
  {0x1.8618618618618p-5, 0x1.8618618618619p-5}, /* 1/21 */
};

static constexpr Iv EXP_INV_FACT[16] = {
  {0x1.0000000000000p+0, 0x1.0000000000000p+0},   /* 1/0!  */
  {0x1.0000000000000p+0, 0x1.0000000000000p+0},   /* 1/1!  */
  {0x1.0000000000000p-1, 0x1.0000000000000p-1},   /* 1/2!  */
  {0x1.5555555555555p-3, 0x1.5555555555556p-3},   /* 1/3!  */
  {0x1.5555555555555p-5, 0x1.5555555555556p-5},   /* 1/4!  */
  {0x1.1111111111111p-7, 0x1.1111111111112p-7},   /* 1/5!  */
  {0x1.6c16c16c16c16p-10, 0x1.6c16c16c16c17p-10}, /* 1/6!  */
  {0x1.a01a01a01a01ap-13, 0x1.a01a01a01a01bp-13}, /* 1/7!  */
  {0x1.a01a01a01a01ap-16, 0x1.a01a01a01a01bp-16}, /* 1/8!  */
  {0x1.71de3a556c733p-19, 0x1.71de3a556c734p-19}, /* 1/9!  */
  {0x1.27e4fb7789f5cp-22, 0x1.27e4fb7789f5dp-22}, /* 1/10! */
  {0x1.ae64567f544e3p-26, 0x1.ae64567f544e4p-26}, /* 1/11! */
  {0x1.1eed8eff8d897p-29, 0x1.1eed8eff8d898p-29}, /* 1/12! */
  {0x1.6124613a86d09p-33, 0x1.6124613a86d0ap-33}, /* 1/13! */
  {0x1.93974a8c07c9dp-37, 0x1.93974a8c07c9ep-37}, /* 1/14! */
  {0x1.ae7f3e733b81fp-41, 0x1.ae7f3e733b820p-41}, /* 1/15! */
};

static constexpr double EXP_REM16_C = 0x1.ae7f3e733b820p-44; /* >= 2 / 16! */
static constexpr double LOG_REM11_C = 0x1.642c8590b2165p-4;  /* >= 2 / 23  */

/* Rigorous FE_UPWARD enclosure of ln(x) for finite x > 0. */
static inline Iv iv_log_pt(double x) {
  if (!(x > 0.0) || !std::isfinite(x)) return {NAN, NAN};
  int e = 0;
  double m = std::frexp(x, &e); /* exact: x = m * 2^e, m in [0.5, 1.0) */
  if (m < 0.7071067811865475) {
    m = m * 2.0; /* exact power-of-2 scaling */
    e -= 1;
  }
  /* Now x = m * 2^e EXACTLY, with m in [0.7071067811865475, 1.4142135623730951]. */
  Iv m_iv = iv_c(m);
  Iv num = iv_sub(m_iv, iv_c(1.0));
  Iv den = iv_add(m_iv, iv_c(1.0));
  Iv t = iv_mul(num, iv_inv_pos(den));
  Iv u = iv_sq(t); /* u = t^2, guaranteed 0 <= u.lo <= u.hi < 0.03 */

  /* Horner evaluation of sum_{n=0}^{10} u^n / (2n + 1) */
  Iv p = ATANH_C[10];
  for (int n = 9; n >= 0; n--) {
    p = iv_add(ATANH_C[n], iv_mul(u, p));
  }
  Iv main_term = iv_scale(2.0, iv_mul(t, p));

  /* Rigorous remainder: |R_11(t)| <= (2/23) * |t| * u^11 / (1 - u) */
  double t_abs = iv_fmax_nan(std::fabs(t.lo), std::fabs(t.hi));
  double uh = u.hi;
  double u2 = uh * uh;
  double u4 = u2 * u2;
  double u8 = u4 * u4;
  double u11 = u8 * u2 * uh; /* FE_UPWARD upper bound on u^11 */
  double one_minus_u_lo = -((-1.0) + uh); /* FE_UPWARD lower bound on 1 - u */
  if (!(one_minus_u_lo > 0.0)) return {NAN, NAN};
  double rem = (LOG_REM11_C * t_abs * u11) / one_minus_u_lo;
  Iv ln_m = iv_add(main_term, {-rem, rem});

  if (e == 0) return ln_m;
  /* Cody-Waite exact split: e * ln(2) = e * LN2_CW_HI + e * LN2_CW_LO_IV */
  double de = (double)e;
  Iv e_ln2 = iv_add(iv_c(de * LN2_CW_HI), iv_scale(de, LN2_CW_LO_IV));
  return iv_add(ln_m, e_ln2);
}

/* Rigorous FE_UPWARD enclosure of ln([a.lo, a.hi]) for a.lo > 0. */
static inline Iv iv_log_pos(Iv a) {
  if (iv_invalid(a) || a.lo <= 0.0) return {NAN, NAN};
  if (a.lo == a.hi) return iv_log_pt(a.lo);
  Iv l0 = iv_log_pt(a.lo);
  Iv l1 = iv_log_pt(a.hi);
  if (iv_invalid(l0) || iv_invalid(l1)) return {NAN, NAN};
  return {l0.lo, l1.hi};
}

/* Rigorous FE_UPWARD enclosure of exp(r) for |r| <= 0.5 via degree-15 Taylor + Lagrange remainder. */
static inline Iv iv_exp_reduced(Iv r) {
  if (iv_invalid(r)) return {NAN, NAN};
  double R = iv_fmax_nan(std::fabs(r.lo), std::fabs(r.hi));
  if (!std::isfinite(R)) return {0.0, INFINITY};
  if (R > 0.5) {
    /* Fallback halving: exp(r) = exp(r/2)^2 — exact power-of-2 division */
    Iv half = iv_exp_reduced(iv_scale(0.5, r));
    return iv_sq(half);
  }
  /* Horner evaluation of sum_{j=0}^{15} r^j / j! */
  Iv p = EXP_INV_FACT[15];
  for (int j = 14; j >= 0; j--) {
    p = iv_add(EXP_INV_FACT[j], iv_mul(r, p));
  }
  /* Lagrange remainder: for |r| <= R <= 0.5, exp(R) < 1.65 < 2.0, so |R_16| <= (2/16!) * R^16 */
  double R2 = R * R;
  double R4 = R2 * R2;
  double R8 = R4 * R4;
  double R16 = R8 * R8;
  double rem = EXP_REM16_C * R16;
  Iv res = iv_add(p, {-rem, rem});
  if (iv_invalid(res)) return {NAN, NAN};
  if (res.lo < 0.0) res.lo = 0.0;
  return res;
}

/* Rigorous FE_UPWARD enclosure of exp(x) for any finite x (and conservative +/-inf). */
static inline Iv iv_exp_pt(double x) {
  if (std::isnan(x)) return {NAN, NAN};
  if (x > 709.0) return {1.0e307, INFINITY};
  if (x < -745.0) return {0.0, 1.0e-322};
  /* Integer n via nearbyint (under FE_UPWARD rounds upward; exact integer, no trust needed).
   * For x in [-745, 709], |n| <= 1075 (< 2^11), and LN2_CW_HI has 32 leading bits,
   * so (double)n * LN2_CW_HI uses <= 43 significand bits and is bit-exact in binary64.
   * When |r| > 0.5, iv_exp_reduced performs exact halving exp(r) = exp(r/2)^2. */
  double n_d = std::nearbyint(x * 1.4426950408889634);
  int n = (int)n_d;
  Iv r = iv_sub(iv_sub(iv_c(x), iv_c((double)n * LN2_CW_HI)), iv_scale((double)n, LN2_CW_LO_IV));
  Iv er = iv_exp_reduced(r);
  /* Outward-rounded scaling by 2^n in FE_UPWARD (exact in the normal range; two-stage
   * split when |n| > 1000 preserves outward containment across subnormal/overflow boundaries) */
  if (n >= -1000 && n <= 1000) {
    double s2 = std::ldexp(1.0, n);
    return iv_scale(s2, er);
  } else {
    int n1 = n / 2, n2 = n - n1;
    Iv t = iv_scale(std::ldexp(1.0, n1), er);
    return iv_scale(std::ldexp(1.0, n2), t);
  }
}

/* Rigorous FE_UPWARD enclosure of exp([a.lo, a.hi]). */
static inline Iv iv_exp_iv(Iv a) {
  if (iv_invalid(a)) return {NAN, NAN};
  if (a.lo == a.hi) return iv_exp_pt(a.lo);
  Iv e0 = iv_exp_pt(a.lo);
  Iv e1 = iv_exp_pt(a.hi);
  if (iv_invalid(e0) || iv_invalid(e1)) return {NAN, NAN};
  return {e0.lo, e1.hi};
}

/* Rigorous FE_UPWARD enclosure of b^k for point b > 0, point k. */
static inline Iv iv_pow_pt(double b, double k) {
  if (!(b > 0.0) || !std::isfinite(b) || !std::isfinite(k)) return {NAN, NAN};
  if (b == 1.0 || k == 0.0) return {1.0, 1.0};
  Iv lnb = iv_log_pt(b);
  Iv k_lnb = iv_scale(k, lnb);
  return iv_exp_iv(k_lnb);
}

/* Rigorous FE_UPWARD enclosure of b^k for intervals b > 0, k >= 0.
 * Uses exact corner monotonicity:
 *   For fixed k >= 0, b -> b^k is non-decreasing on b > 0.
 *   For fixed b > 0, k -> b^k is non-decreasing if b >= 1, non-increasing if b <= 1.
 * Therefore:
 *   min_{b in [b.lo,b.hi], k in [k.lo,k.hi]} b^k = b.lo^(b.lo <= 1 ? k.hi : k.lo)
 *   max_{b in [b.lo,b.hi], k in [k.lo,k.hi]} b^k = b.hi^(b.hi >= 1 ? k.hi : k.lo)
 */
static inline Iv iv_pow_iv(Iv b, Iv k) {
  if (iv_invalid(b) || !iv_valid_finite(k) || b.lo <= 0.0) return {NAN, NAN};
  if (k.lo < 0.0) {
    /* General case allowing negative k via exp(k * ln(b)) */
    return iv_exp_iv(iv_mul(k, iv_log_pos(b)));
  }
  double k_for_lo = (b.lo <= 1.0) ? k.hi : k.lo;
  double k_for_hi = (b.hi >= 1.0) ? k.hi : k.lo;
  double lo = 0.0;
  if (std::isfinite(b.lo)) {
    Iv plo = iv_pow_pt(b.lo, k_for_lo);
    if (iv_invalid(plo)) return {NAN, NAN};
    lo = (plo.lo > 0.0) ? plo.lo : 0.0;
  } else {
    /* (+inf)^0 is indeterminate; return NaN conservatively */
    if (!(k_for_lo > 0.0)) return {NAN, NAN};
    lo = INFINITY;
  }
  double hi = INFINITY;
  if (std::isfinite(b.hi)) {
    Iv phi = iv_pow_pt(b.hi, k_for_hi);
    if (iv_invalid(phi)) return {NAN, NAN};
    hi = phi.hi;
  } else if (!(k_for_hi > 0.0)) {
    return {NAN, NAN};
  }
  return {lo, hi};
}

static inline double pick_mid(Iv a) {
  if (!iv_valid_finite(a)) return NAN;
  double m = 0.5 * (a.lo + a.hi);
  if (m < a.lo) m = a.lo;
  if (m > a.hi) m = a.hi;
  return m;
}

/* Outward-rounded enclosure of a - m. */
static inline Iv iv_dev(Iv a, double m) {
  return iv_sub(a, iv_c(m));
}
