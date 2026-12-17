#include "riesz_eval.hpp"
#include <cstdio>
#include <random>

/* Generates 2,000 randomized 8D box + midpoint records exercising the EXACT evaluators
 * eval_vgh_c (F_k, grad_v F_k, and full 7x7 symmetric interval Hessian nabla_v^2 F_k),
 * eval_mid_vgh_dk (grad_v F at k_mid, full 7-vector d/dk grad_v F, k-centered grad_v F,
 * and midpoint Hessian nabla_v^2 F at k_mid), and eval_U_fp_and_dk (U_FP and dU_FP/dk)
 * across both square-pyramid and triangular-bipyramid neighborhoods for s in [15+25/512, 40].
 */
int main(int argc, char **argv) {
  const char *out_dir = (argc > 1) ? argv[1] : ".";
  char p1[512];
  std::snprintf(p1, sizeof(p1), "%s/arb_check_v4_derivs.txt", out_dir);
  if (std::fesetround(FE_UPWARD) != 0 || std::fegetround() != FE_UPWARD) {
    std::fprintf(stderr, "FATAL: FE_UPWARD unavailable\n");
    return 1;
  }

  std::mt19937_64 rng(999123ULL);
  std::uniform_real_distribution<double> u01(0.0, 1.0);
  double base_fp[7]  = {1.01843, -0.98190, -0.27024, 0.01826, -0.13512, -0.11690, 0.86510};
  double base_tbp[7] = {1.02000, -0.50000, -0.86603, 0.00000,  0.00000, -0.50000, 0.86603};

  FILE *fp = std::fopen(p1, "w");
  if (!fp) { std::fprintf(stderr, "Cannot open %s\n", p1); return 1; }

  for (int i = 0; i < 2000; i++) {
    const double *center_ref = (i < 1000) ? base_fp : base_tbp;
    double rad = std::exp(-11.0 + 7.5 * u01(rng)); /* ~1.7e-5 to 0.030 */
    Iv box[7], mid[7];
    double m[7], pt[7];
    for (int d = 0; d < 7; d++) {
      double c = center_ref[d] + 0.10 * (2.0 * u01(rng) - 1.0);
      if (d == 0 && c < 1.02) c = 1.02;
      box[d] = {-((-c) + rad), c + rad};
      m[d] = pick_mid(box[d]);
      mid[d] = iv_c(m[d]);
      pt[d] = box[d].lo + u01(rng) * (box[d].hi - box[d].lo);
      if (pt[d] < box[d].lo) pt[d] = box[d].lo;
      if (pt[d] > box[d].hi) pt[d] = box[d].hi;
    }

    double k_c = 7.5245 + 12.45 * u01(rng); /* s in [15.049, 39.95] */
    double k_r = 1e-4 + 0.05 * u01(rng);
    Iv k_iv = {-((-k_c) + k_r), k_c + k_r};
    double k_mid = pick_mid(k_iv);
    double k_pt = k_iv.lo + u01(rng) * (k_iv.hi - k_iv.lo);
    if (k_pt < k_iv.lo) k_pt = k_iv.lo;
    if (k_pt > k_iv.hi) k_pt = k_iv.hi;

    /* 1. Box evaluator: F_k, grad_v F_k, and full 7x7 interval Hessian H_B */
    Iv valB, gB[7], HB[7][7];
    eval_vgh_c(box, k_iv, valB, gB, HB);

    /* 2. Midpoint evaluator: g_pt(m, k_mid), HM_pt(m, k_mid), dg_dk(m, k_iv), k-centered g_enc */
    Iv g_pt[7], HM_pt[7][7], dg_dk[7];
    eval_mid_vgh_dk(mid, k_iv, k_mid, g_pt, HM_pt, dg_dk);
    Iv dev_k = iv_dev(k_iv, k_mid);
    Iv g_enc[7];
    for (int d = 0; d < 7; d++) g_enc[d] = iv_add(g_pt[d], iv_mul(dg_dk[d], dev_k));

    /* 3. Reference square-pyramid U_FP(q0, k_iv) and dU_FP/dk */
    double q0 = 0.08 + 0.07 * u01(rng);
    Iv U_iv, dU_iv;
    eval_U_fp_and_dk(q0, k_iv, U_iv, dU_iv);

    /* Output format (hex exact binary64):
     *   [0..6]   m[0..6]
     *   [7..13]  pt[0..6]
     *   [14..16] k_mid, k_pt, q0
     *   Then pairs (lo, hi) for:
     *     valB (1), gB (7), HB upper-tri (28)         -> 36 intervals
     *     dg_dk (7), g_enc (7), HM_pt upper-tri (28)  -> 42 intervals
     *     U_iv (1), dU_iv (1)                         ->  2 intervals
     *   Total = 80 intervals = 160 hex doubles + 17 header doubles = 177 tokens/line.
     */
    for (int d = 0; d < 7; d++) std::fprintf(fp, "%s%a", d == 0 ? "" : " ", m[d]);
    for (int d = 0; d < 7; d++) std::fprintf(fp, " %a", pt[d]);
    std::fprintf(fp, " %a %a %a", k_mid, k_pt, q0);

    std::fprintf(fp, " %a %a", valB.lo, valB.hi);
    for (int d = 0; d < 7; d++) std::fprintf(fp, " %a %a", gB[d].lo, gB[d].hi);
    for (int r = 0; r < 7; r++)
      for (int c = r; c < 7; c++)
        std::fprintf(fp, " %a %a", HB[r][c].lo, HB[r][c].hi);

    for (int d = 0; d < 7; d++) std::fprintf(fp, " %a %a", dg_dk[d].lo, dg_dk[d].hi);
    for (int d = 0; d < 7; d++) std::fprintf(fp, " %a %a", g_enc[d].lo, g_enc[d].hi);
    for (int r = 0; r < 7; r++)
      for (int c = r; c < 7; c++)
        std::fprintf(fp, " %a %a", HM_pt[r][c].lo, HM_pt[r][c].hi);

    std::fprintf(fp, " %a %a %a %a\n", U_iv.lo, U_iv.hi, dU_iv.lo, dU_iv.hi);
  }
  std::fclose(fp);
  std::printf("Generated 2,000 v4 box Hessian + midpoint dg/dk + U_fp Arb check records (160,000 scalar checks).\n");
  return 0;
}
