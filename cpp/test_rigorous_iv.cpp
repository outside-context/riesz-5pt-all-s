#include "riesz_eval.hpp"
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <random>

static uint64_t dbl_bits(double x) {
  uint64_t u = 0;
  std::memcpy(&u, &x, sizeof(u));
  return u;
}

static void check_edge(bool cond, const char *name) {
  if (!cond) {
    std::fprintf(stderr, "EDGE-CASE GUARD FAILED: %s\n", name);
    std::exit(1);
  }
}

static void run_ulp_rounding_tests() {
  /* Explicit 1-ULP outward-rounding + runtime fesetround(FE_UPWARD) barrier tests.
   * Volatile inputs prevent compile-time constant folding across the fesetround barrier. */
  volatile double one = 1.0;
  volatile double tiny = 1.0e-20;
  volatile double p1 = 1.0 + 0x1.0p-52; /* 1 + eps; (1+eps)^2 = 1 + 2eps + eps^2 (inexact) */
  volatile double three = 3.0;
  volatile double two = 2.0;

  Iv r_add = iv_add(iv_c(one), iv_c(tiny));
  check_edge(!iv_invalid(r_add) && r_add.lo == 1.0 && (dbl_bits(r_add.hi) - dbl_bits(r_add.lo) == 1ULL),
             "1-ULP iv_add(1, 1e-20)");

  Iv r_sub = iv_sub(iv_c(one), iv_c(tiny));
  check_edge(!iv_invalid(r_sub) && r_sub.hi == 1.0 && (dbl_bits(r_sub.hi) - dbl_bits(r_sub.lo) == 1ULL),
             "1-ULP iv_sub(1, 1e-20)");

  Iv r_mul = iv_mul(iv_c(p1), iv_c(p1));
  check_edge(!iv_invalid(r_mul) && r_mul.lo < r_mul.hi && (dbl_bits(r_mul.hi) - dbl_bits(r_mul.lo) == 1ULL),
             "1-ULP iv_mul(1+eps, 1+eps)");

  Iv r_inv = iv_inv_pos(iv_c(three));
  check_edge(!iv_invalid(r_inv) && r_inv.lo < r_inv.hi && (dbl_bits(r_inv.hi) - dbl_bits(r_inv.lo) == 1ULL) &&
             3.0 * r_inv.lo <= 1.0 && 3.0 * r_inv.hi >= 1.0,
             "1-ULP iv_inv_pos(3)");

  Iv r_sqrt = iv_sqrt_pos(iv_c(two));
  check_edge(!iv_invalid(r_sqrt) && r_sqrt.lo < r_sqrt.hi && (dbl_bits(r_sqrt.hi) - dbl_bits(r_sqrt.lo) == 1ULL) &&
             r_sqrt.lo * r_sqrt.lo <= 2.0 && r_sqrt.hi * r_sqrt.hi >= 2.0,
             "1-ULP iv_sqrt_pos(2)");

  Iv r_exp = iv_exp_pt(one);
  check_edge(!iv_invalid(r_exp) && r_exp.lo < r_exp.hi &&
             r_exp.lo <= 0x1.5bf0a8b145769p+1 && r_exp.hi >= 0x1.5bf0a8b14576ap+1 &&
             (dbl_bits(r_exp.hi) - dbl_bits(r_exp.lo) <= 16ULL),
             "outward iv_exp_pt(1)");

  Iv r_log2 = iv_log_pt(two);
  check_edge(!iv_invalid(r_log2) && r_log2.lo < r_log2.hi &&
             r_log2.lo <= 0x1.62e42fefa39efp-1 && r_log2.hi >= 0x1.62e42fefa39f0p-1 &&
             (dbl_bits(r_log2.hi) - dbl_bits(r_log2.lo) <= 2ULL),
             "outward iv_log_pt(2)");

  Iv r_log3 = iv_log_pt(three);
  check_edge(!iv_invalid(r_log3) && r_log3.lo < r_log3.hi &&
             r_log3.lo <= 0x1.193ea7aad030ap+0 && r_log3.hi >= 0x1.193ea7aad030bp+0 &&
             (dbl_bits(r_log3.hi) - dbl_bits(r_log3.lo) <= 16ULL),
             "outward iv_log_pt(3)");

  std::printf("1-ULP outward-rounding & fesetround barrier guards (+, -, *, /, sqrt, exp, log): PASS (8/8)\n");
}

static void run_edge_case_tests() {
  /* Verify zero, infinity, negative, 0*inf, reversed-endpoint, and NaN-propagating guards */
  Iv s0 = iv_sqrt_pos({0.0, 0.0});
  check_edge(!iv_invalid(s0) && s0.lo == 0.0 && s0.hi == 0.0, "iv_sqrt_pos({0,0})");
  Iv s04 = iv_sqrt_pos({0.0, 4.0});
  check_edge(!iv_invalid(s04) && s04.lo == 0.0 && s04.hi >= 2.0, "iv_sqrt_pos({0,4})");
  Iv sinf = iv_sqrt_pos({INFINITY, INFINITY});
  check_edge(!iv_invalid(sinf) && std::isinf(sinf.lo) && std::isinf(sinf.hi), "iv_sqrt_pos({inf,inf})");
  check_edge(iv_invalid(iv_sqrt_pos({-1e-12, 1.0})), "iv_sqrt_pos(neg)");
  check_edge(iv_invalid(iv_sqrt_pos({2.0, 1.0})), "iv_sqrt_pos(reversed)");

  check_edge(iv_invalid(iv_mul({0.0, 0.0}, {1.0, INFINITY})), "iv_mul(0*inf)");
  check_edge(iv_invalid(iv_scale(0.0, {1.0, INFINITY})), "iv_scale(0*inf)");
  check_edge(iv_invalid(iv_add({INFINITY, INFINITY}, {-INFINITY, -INFINITY})), "iv_add(inf-inf)");
  check_edge(iv_invalid(iv_sub({INFINITY, INFINITY}, {INFINITY, INFINITY})), "iv_sub(inf-inf)");
  check_edge(iv_invalid(iv_inv_pos({0.0, 1.0})), "iv_inv_pos(0)");
  check_edge(iv_invalid(iv_inv_pos({2.0, 1.0})), "iv_inv_pos(reversed)");
  check_edge(iv_invalid(iv_log_pos({0.0, 2.0})), "iv_log_pos(0)");
  check_edge(iv_invalid(iv_pow_iv({0.5, 2.0}, {1.0, INFINITY})), "iv_pow_iv(k=inf)");
  check_edge(iv_invalid(iv_pow_iv({0.5, 2.0}, {-INFINITY, 1.0})), "iv_pow_iv(k=-inf)");
  check_edge(iv_invalid(iv_pow_iv({INFINITY, INFINITY}, {0.0, 0.0})), "iv_pow_iv(inf^0)");
  check_edge(iv_invalid(iv_pow_iv({2.0, 1.0}, {7.5, 8.0})), "iv_pow_iv(reversed)");

  check_edge(std::isnan(iv_fmax_nan(NAN, 1.0)) && std::isnan(iv_fmax_nan(1.0, NAN)), "iv_fmax_nan");
  check_edge(std::isnan(iv_fmin_nan(NAN, 1.0)) && std::isnan(iv_fmin_nan(1.0, NAN)), "iv_fmin_nan");
  check_edge(iv_invalid({2.0, 1.0}) && !iv_valid_finite({2.0, 1.0}), "iv_invalid(reversed)");
  check_edge(std::isnan(pick_mid({-INFINITY, INFINITY})) && std::isnan(pick_mid({-INFINITY, 1.0})), "pick_mid(nonfinite)");
  std::printf("Edge-case guards (sqrt(0), inf, 0*inf, inf-inf, inf^0, pick_mid, NaN fmin/fmax, reversed): PASS (20/20)\n");
}

int main(int argc, char **argv) {
  const char *out_dir = (argc > 1) ? argv[1] : ".";
  char p1[512], p2[512];
  std::snprintf(p1, sizeof(p1), "%s/arb_check_elem.txt", out_dir);
  std::snprintf(p2, sizeof(p2), "%s/arb_check_8d.txt", out_dir);
  if (std::fesetround(FE_UPWARD) != 0 || std::fegetround() != FE_UPWARD) {
    std::fprintf(stderr, "FATAL: FE_UPWARD unavailable\n");
    return 1;
  }

  run_edge_case_tests();
  run_ulp_rounding_tests();

  std::mt19937_64 rng(20261215ULL);
  std::uniform_real_distribution<double> u01(0.0, 1.0);

  FILE *f1 = std::fopen(p1, "w");
  if (!f1) { std::fprintf(stderr, "Cannot open %s\n", p1); return 1; }
  /* 1) 10,000 random elementary ops: log, exp, pow, sqrt */
  for (int i = 0; i < 10000; i++) {
    double b = std::exp(-5.0 + 10.0 * u01(rng));
    double x = -30.0 + 60.0 * u01(rng);
    double k = 0.1 + 30.0 * u01(rng);
    Iv lb = iv_log_pt(b);
    Iv ex = iv_exp_pt(x);
    Iv pw = iv_pow_pt(b, k);
    Iv sq = iv_sqrt_pos(iv_c(b));
    std::fprintf(f1, "%a %a %a | %a %a | %a %a | %a %a | %a %a\n",
                 b, x, k, lb.lo, lb.hi, ex.lo, ex.hi, pw.lo, pw.hi, sq.lo, sq.hi);
  }
  std::fclose(f1);

  /* 2) 10,000 random 8D boxes (x0..x6, k) with random corner/interior sample points */
  FILE *f2 = std::fopen(p2, "w");
  if (!f2) { std::fprintf(stderr, "Cannot open %s\n", p2); return 1; }
  double base_fp[7] = {1.01843, -0.98190, -0.27024, 0.01826, -0.13512, -0.11690, 0.86510};
  for (int i = 0; i < 10000; i++) {
    Iv v[7];
    double pt[7];
    double rad = std::exp(-12.0 + 9.0 * u01(rng)); /* 6e-6 to 0.05 */
    for (int d = 0; d < 7; d++) {
      double c = base_fp[d] + 0.15 * (2.0 * u01(rng) - 1.0);
      if (d == 0 && c < 1.01) c = 1.01;
      v[d] = {-((-c) + rad), c + rad};
      pt[d] = v[d].lo + u01(rng) * (v[d].hi - v[d].lo);
      if (pt[d] < v[d].lo) pt[d] = v[d].lo;
      if (pt[d] > v[d].hi) pt[d] = v[d].hi;
    }
    double k_c = 7.524 + 4.5 * u01(rng);
    double k_r = std::exp(-12.0 + 10.0 * u01(rng)); /* up to 0.135 */
    Iv k_iv = {-((-k_c) + k_r), k_c + k_r};
    double k_pt = k_iv.lo + u01(rng) * (k_iv.hi - k_iv.lo);
    if (k_pt < k_iv.lo) k_pt = k_iv.lo;
    if (k_pt > k_iv.hi) k_pt = k_iv.hi;

    Iv F_iv, dF_iv;
    eval_F_and_dk(v, k_iv, F_iv, dF_iv);
    std::fprintf(f2, "%a %a %a %a %a %a %a %a | %a %a | %a %a\n",
                 pt[0], pt[1], pt[2], pt[3], pt[4], pt[5], pt[6], k_pt,
                 F_iv.lo, F_iv.hi, dF_iv.lo, dF_iv.hi);
  }
  std::fclose(f2);
  std::printf("Generated 10,000 elementary tests + 10,000 8D box tests.\n");
  return 0;
}
