#pragma once
/*
 * riesz_eval.hpp — Shared exact interval evaluators for the 5-point Riesz s-energy,
 * gradient, Hessian, dF/dk, d(grad F)/dk, and square-pyramid energy U_FP(q0, k).
 *
 * Included by both joint8d_riesz.cpp (the branch-and-bound prover) and the 200-bit Arb
 * containment harnesses (test_rigorous_iv.cpp, test_v4_derivs_arb.cpp), guaranteeing that
 * the Arb tests exercise the exact same compiled evaluators used by the prover.
 */

#include "rigorous_iv.hpp"

static const int VAR_IDX[4][2] = {{0, -1}, {1, 2}, {3, 4}, {5, 6}};

static inline void eval_F_only(const Iv v[7], Iv k_iv, Iv &F_out) {
  Iv px[4] = {v[0], v[1], v[3], v[5]};
  Iv py[4] = {iv_c(0.0), v[2], v[4], v[6]};
  Iv q[4];
  Iv tot = iv_c(0.0);
  for (int i = 0; i < 4; i++) {
    q[i] = iv_add(iv_c(1.0), iv_add(iv_sq(px[i]), iv_sq(py[i])));
    tot = iv_add(tot, iv_pow_iv(iv_scale(0.5, q[i]), k_iv));
  }
  for (int i = 0; i < 4; i++) {
    for (int j = i + 1; j < 4; j++) {
      Iv dx = iv_sub(px[i], px[j]), dy = iv_sub(py[i], py[j]);
      Iv d2 = iv_add(iv_sq(dx), iv_sq(dy));
      Iv r = iv_mul(iv_mul(iv_scale(0.5, q[i]), q[j]), iv_inv_pos(d2));
      tot = iv_add(tot, iv_pow_iv(r, k_iv));
    }
  }
  F_out = tot;
}

static inline void eval_F_and_dk(const Iv v[7], Iv k_iv, Iv &F_out, Iv &dFdk_out) {
  Iv px[4] = {v[0], v[1], v[3], v[5]};
  Iv py[4] = {iv_c(0.0), v[2], v[4], v[6]};
  Iv q[4];
  Iv tot = iv_c(0.0), dtot = iv_c(0.0);
  for (int i = 0; i < 4; i++) {
    q[i] = iv_add(iv_c(1.0), iv_add(iv_sq(px[i]), iv_sq(py[i])));
    Iv base = iv_scale(0.5, q[i]);
    Iv T = iv_pow_iv(base, k_iv);
    tot = iv_add(tot, T);
    dtot = iv_add(dtot, iv_mul(T, iv_log_pos(base)));
  }
  for (int i = 0; i < 4; i++) {
    for (int j = i + 1; j < 4; j++) {
      Iv dx = iv_sub(px[i], px[j]), dy = iv_sub(py[i], py[j]);
      Iv d2 = iv_add(iv_sq(dx), iv_sq(dy));
      Iv base = iv_mul(iv_mul(iv_scale(0.5, q[i]), q[j]), iv_inv_pos(d2));
      Iv T = iv_pow_iv(base, k_iv);
      tot = iv_add(tot, T);
      dtot = iv_add(dtot, iv_mul(T, iv_log_pos(base)));
    }
  }
  F_out = tot;
  dFdk_out = dtot;
}

static inline void eval_U_fp_and_dk(double q0, Iv k_iv, Iv &U_out, Iv &dUdk_out) {
  Iv q = iv_c(q0);
  Iv one_p_q = iv_add(iv_c(1.0), q);
  Iv one_m_q2 = iv_sub(iv_c(1.0), iv_sq(q));
  Iv b1 = iv_inv_pos(one_p_q);
  Iv b2 = iv_inv_pos(one_m_q2);
  Iv b3 = iv_scale(0.5, b2);
  Iv T1 = iv_scale(4.0, iv_pow_iv(b1, k_iv));
  Iv T2 = iv_scale(4.0, iv_pow_iv(b2, k_iv));
  Iv T3 = iv_scale(2.0, iv_pow_iv(b3, k_iv));
  U_out = iv_add(T1, iv_add(T2, T3));
  Iv d1 = iv_mul(T1, iv_log_pos(b1));
  Iv d2 = iv_mul(T2, iv_log_pos(b2));
  Iv d3 = iv_mul(T3, iv_log_pos(b3));
  dUdk_out = iv_add(d1, iv_add(d2, d3));
}

static inline Iv eval_U_fp_only(double q0, Iv k_iv) {
  Iv q = iv_c(q0);
  Iv b1 = iv_inv_pos(iv_add(iv_c(1.0), q));
  Iv b2 = iv_inv_pos(iv_sub(iv_c(1.0), iv_sq(q)));
  Iv b3 = iv_scale(0.5, b2);
  return iv_add(iv_scale(4.0, iv_pow_iv(b1, k_iv)),
                iv_add(iv_scale(4.0, iv_pow_iv(b2, k_iv)),
                       iv_scale(2.0, iv_pow_iv(b3, k_iv))));
}

static inline void eval_vgh_c(const Iv v[7], Iv k_iv, Iv &val_out, Iv g_out[7], Iv H_out[7][7]) {
  Iv px[4] = {v[0], v[1], v[3], v[5]};
  Iv py[4] = {iv_c(0.0), v[2], v[4], v[6]};
  Iv q[4], inv_q[4], inv_q2[4], lq_gx[4], lq_gy[4], lq_hxx[4], lq_hyy[4], lq_hxy[4];
  Iv g[7], H[7][7];
  for (int a = 0; a < 7; a++) {
    g[a] = iv_c(0.0);
    for (int b = 0; b < 7; b++) H[a][b] = iv_c(0.0);
  }
  Iv tot = iv_c(0.0);
  Iv km1 = iv_sub(k_iv, iv_c(1.0));
  Iv two_k = iv_scale(2.0, k_iv);
  Iv four_k_km1 = iv_scale(4.0, iv_mul(k_iv, km1));

  for (int i = 0; i < 4; i++) {
    Iv x2 = iv_sq(px[i]), y2 = iv_sq(py[i]);
    q[i] = iv_add(iv_c(1.0), iv_add(x2, y2));
    inv_q[i] = iv_inv_pos(q[i]);
    inv_q2[i] = iv_sq(inv_q[i]);
    lq_gx[i] = iv_scale(2.0, iv_mul(px[i], inv_q[i]));
    lq_gy[i] = iv_scale(2.0, iv_mul(py[i], inv_q[i]));
    lq_hxx[i] = iv_scale(2.0, iv_mul(iv_add(iv_sub(iv_c(1.0), x2), y2), inv_q2[i]));
    lq_hyy[i] = iv_scale(2.0, iv_mul(iv_sub(iv_add(iv_c(1.0), x2), y2), inv_q2[i]));
    lq_hxy[i] = iv_scale(-4.0, iv_mul(iv_mul(px[i], py[i]), inv_q2[i]));

    Iv half_q = iv_scale(0.5, q[i]);
    Iv T = iv_pow_iv(half_q, k_iv);
    tot = iv_add(tot, T);
    Iv c1 = iv_mul(two_k, iv_mul(T, inv_q[i]));
    Iv c2 = iv_mul(four_k_km1, iv_mul(T, inv_q2[i]));
    int ix = VAR_IDX[i][0], iy = VAR_IDX[i][1];
    g[ix] = iv_add(g[ix], iv_mul(c1, px[i]));
    H[ix][ix] = iv_add(H[ix][ix], iv_add(c1, iv_mul(c2, x2)));
    if (iy >= 0) {
      g[iy] = iv_add(g[iy], iv_mul(c1, py[i]));
      H[iy][iy] = iv_add(H[iy][iy], iv_add(c1, iv_mul(c2, y2)));
      Iv hxy = iv_mul(c2, iv_mul(px[i], py[i]));
      H[ix][iy] = iv_add(H[ix][iy], hxy);
      H[iy][ix] = H[ix][iy];
    }
  }
  for (int i = 0; i < 4; i++) {
    for (int j = i + 1; j < 4; j++) {
      Iv dx = iv_sub(px[i], px[j]), dy = iv_sub(py[i], py[j]);
      Iv dx2 = iv_sq(dx), dy2 = iv_sq(dy);
      Iv d2 = iv_add(dx2, dy2);
      Iv id2 = iv_inv_pos(d2), id4 = iv_sq(id2);
      Iv r = iv_mul(iv_mul(iv_scale(0.5, q[i]), q[j]), id2);
      Iv T = iv_pow_iv(r, k_iv);
      tot = iv_add(tot, T);
      Iv kT = iv_mul(k_iv, T);
      Iv tdx = iv_scale(2.0, iv_mul(dx, id2)), tdy = iv_scale(2.0, iv_mul(dy, id2));
      Iv dp[4] = {iv_sub(lq_gx[i], tdx), iv_sub(lq_gy[i], tdy),
                  iv_add(lq_gx[j], tdx), iv_add(lq_gy[j], tdy)};
      int idx[4] = {VAR_IDX[i][0], VAR_IDX[i][1], VAR_IDX[j][0], VAR_IDX[j][1]};
      Iv hxx_d = iv_scale(2.0, iv_mul(iv_sub(dx2, dy2), id4));
      Iv hyy_d = iv_neg(hxx_d);
      Iv hxy_d = iv_scale(4.0, iv_mul(iv_mul(dx, dy), id4));
      Iv hp[4][4];
      hp[0][0] = iv_add(lq_hxx[i], hxx_d); hp[1][1] = iv_add(lq_hyy[i], hyy_d);
      hp[0][1] = hp[1][0] = iv_add(lq_hxy[i], hxy_d);
      hp[2][2] = iv_add(lq_hxx[j], hxx_d); hp[3][3] = iv_add(lq_hyy[j], hyy_d);
      hp[2][3] = hp[3][2] = iv_add(lq_hxy[j], hxy_d);
      hp[0][2] = hp[2][0] = iv_neg(hxx_d); hp[1][3] = hp[3][1] = iv_neg(hyy_d);
      hp[0][3] = hp[3][0] = iv_neg(hxy_d); hp[1][2] = hp[2][1] = iv_neg(hxy_d);
      for (int a = 0; a < 4; a++) {
        if (idx[a] < 0) continue;
        g[idx[a]] = iv_add(g[idx[a]], iv_mul(kT, dp[a]));
        for (int b = a; b < 4; b++) {
          if (idx[b] < 0) continue;
          Iv term = iv_mul(kT, iv_add(iv_mul(k_iv, iv_mul(dp[a], dp[b])), hp[a][b]));
          H[idx[a]][idx[b]] = iv_add(H[idx[a]][idx[b]], term);
          if (a != b) H[idx[b]][idx[a]] = H[idx[a]][idx[b]];
        }
      }
    }
  }
  val_out = tot;
  for (int a = 0; a < 7; a++) {
    g_out[a] = g[a];
    for (int b = 0; b < 7; b++) H_out[a][b] = H[a][b];
  }
}

/* Combined midpoint evaluator for Joint 8D (x, k)-centered forms:
 * At point v = mid:
 *   - g_pt[0..6]    = grad_v F(mid, k_mid)             (point k_mid -> zero k-wrapping)
 *   - HM_pt[0..6]^2 = H_v F(mid, k_mid)                (for approximate C = H_mid^{-1})
 *   - dg_dk[0..6]   = d/dk grad_v F(mid, [k_lo, k_hi]) (exact analytic interval derivative)
 */
static inline void eval_mid_vgh_dk(const Iv mid[7], Iv k_iv, double k_mid,
                                   Iv g_pt_out[7], Iv HM_pt_out[7][7], Iv dg_dk_out[7]) {
  Iv km_iv = iv_c(k_mid);
  Iv px[4] = {mid[0], mid[1], mid[3], mid[5]};
  Iv py[4] = {iv_c(0.0), mid[2], mid[4], mid[6]};
  Iv q[4], inv_q[4], inv_q2[4], lq_gx[4], lq_gy[4], lq_hxx[4], lq_hyy[4], lq_hxy[4];
  Iv g[7], dg[7], H[7][7];
  for (int a = 0; a < 7; a++) {
    g[a] = iv_c(0.0);
    dg[a] = iv_c(0.0);
    for (int b = 0; b < 7; b++) H[a][b] = iv_c(0.0);
  }
  Iv km1 = iv_sub(km_iv, iv_c(1.0));
  Iv two_km = iv_scale(2.0, km_iv);
  Iv four_km_km1 = iv_scale(4.0, iv_mul(km_iv, km1));

  for (int i = 0; i < 4; i++) {
    Iv x2 = iv_sq(px[i]), y2 = iv_sq(py[i]);
    q[i] = iv_add(iv_c(1.0), iv_add(x2, y2));
    inv_q[i] = iv_inv_pos(q[i]);
    inv_q2[i] = iv_sq(inv_q[i]);
    lq_gx[i] = iv_scale(2.0, iv_mul(px[i], inv_q[i]));
    lq_gy[i] = iv_scale(2.0, iv_mul(py[i], inv_q[i]));
    lq_hxx[i] = iv_scale(2.0, iv_mul(iv_add(iv_sub(iv_c(1.0), x2), y2), inv_q2[i]));
    lq_hyy[i] = iv_scale(2.0, iv_mul(iv_sub(iv_add(iv_c(1.0), x2), y2), inv_q2[i]));
    lq_hxy[i] = iv_scale(-4.0, iv_mul(iv_mul(px[i], py[i]), inv_q2[i]));

    Iv half_q = iv_scale(0.5, q[i]);
    Iv ln_hq = iv_log_pos(half_q);
    Iv T_pt = iv_exp_iv(iv_mul(km_iv, ln_hq));
    Iv T_iv = iv_exp_iv(iv_mul(k_iv, ln_hq));

    Iv c1 = iv_mul(two_km, iv_mul(T_pt, inv_q[i]));
    Iv c2 = iv_mul(four_km_km1, iv_mul(T_pt, inv_q2[i]));
    /* d/dk (2 * k * T / q) = 2 * T * (1 + k * ln(half_q)) / q */
    Iv dc1 = iv_scale(2.0, iv_mul(iv_mul(T_iv, iv_add(iv_c(1.0), iv_mul(k_iv, ln_hq))), inv_q[i]));

    int ix = VAR_IDX[i][0], iy = VAR_IDX[i][1];
    g[ix] = iv_add(g[ix], iv_mul(c1, px[i]));
    dg[ix] = iv_add(dg[ix], iv_mul(dc1, px[i]));
    H[ix][ix] = iv_add(H[ix][ix], iv_add(c1, iv_mul(c2, x2)));
    if (iy >= 0) {
      g[iy] = iv_add(g[iy], iv_mul(c1, py[i]));
      dg[iy] = iv_add(dg[iy], iv_mul(dc1, py[i]));
      H[iy][iy] = iv_add(H[iy][iy], iv_add(c1, iv_mul(c2, y2)));
      Iv hxy = iv_mul(c2, iv_mul(px[i], py[i]));
      H[ix][iy] = iv_add(H[ix][iy], hxy);
      H[iy][ix] = H[ix][iy];
    }
  }
  for (int i = 0; i < 4; i++) {
    for (int j = i + 1; j < 4; j++) {
      Iv dx = iv_sub(px[i], px[j]), dy = iv_sub(py[i], py[j]);
      Iv dx2 = iv_sq(dx), dy2 = iv_sq(dy);
      Iv d2 = iv_add(dx2, dy2);
      Iv id2 = iv_inv_pos(d2), id4 = iv_sq(id2);
      Iv r = iv_mul(iv_mul(iv_scale(0.5, q[i]), q[j]), id2);
      Iv ln_r = iv_log_pos(r);
      Iv T_pt = iv_exp_iv(iv_mul(km_iv, ln_r));
      Iv T_iv = iv_exp_iv(iv_mul(k_iv, ln_r));

      Iv kT = iv_mul(km_iv, T_pt);
      /* d/dk (k * T) = T * (1 + k * ln(r)) */
      Iv dkT = iv_mul(T_iv, iv_add(iv_c(1.0), iv_mul(k_iv, ln_r)));

      Iv tdx = iv_scale(2.0, iv_mul(dx, id2)), tdy = iv_scale(2.0, iv_mul(dy, id2));
      Iv dp[4] = {iv_sub(lq_gx[i], tdx), iv_sub(lq_gy[i], tdy),
                  iv_add(lq_gx[j], tdx), iv_add(lq_gy[j], tdy)};
      int idx[4] = {VAR_IDX[i][0], VAR_IDX[i][1], VAR_IDX[j][0], VAR_IDX[j][1]};
      Iv hxx_d = iv_scale(2.0, iv_mul(iv_sub(dx2, dy2), id4));
      Iv hyy_d = iv_neg(hxx_d);
      Iv hxy_d = iv_scale(4.0, iv_mul(iv_mul(dx, dy), id4));
      Iv hp[4][4];
      hp[0][0] = iv_add(lq_hxx[i], hxx_d); hp[1][1] = iv_add(lq_hyy[i], hyy_d);
      hp[0][1] = hp[1][0] = iv_add(lq_hxy[i], hxy_d);
      hp[2][2] = iv_add(lq_hxx[j], hxx_d); hp[3][3] = iv_add(lq_hyy[j], hyy_d);
      hp[2][3] = hp[3][2] = iv_add(lq_hxy[j], hxy_d);
      hp[0][2] = hp[2][0] = iv_neg(hxx_d); hp[1][3] = hp[3][1] = iv_neg(hyy_d);
      hp[0][3] = hp[3][0] = iv_neg(hxy_d); hp[1][2] = hp[2][1] = iv_neg(hxy_d);
      for (int a = 0; a < 4; a++) {
        if (idx[a] < 0) continue;
        g[idx[a]] = iv_add(g[idx[a]], iv_mul(kT, dp[a]));
        dg[idx[a]] = iv_add(dg[idx[a]], iv_mul(dkT, dp[a]));
        for (int b = a; b < 4; b++) {
          if (idx[b] < 0) continue;
          Iv term = iv_mul(kT, iv_add(iv_mul(km_iv, iv_mul(dp[a], dp[b])), hp[a][b]));
          H[idx[a]][idx[b]] = iv_add(H[idx[a]][idx[b]], term);
          if (a != b) H[idx[b]][idx[a]] = H[idx[a]][idx[b]];
        }
      }
    }
  }
  for (int a = 0; a < 7; a++) {
    g_pt_out[a] = g[a];
    dg_dk_out[a] = dg[a];
    for (int b = 0; b < 7; b++) HM_pt_out[a][b] = H[a][b];
  }
}
