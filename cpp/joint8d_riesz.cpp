/*
 * joint8d_riesz.cpp — Directed-rounding FE_UPWARD joint 8D (x0..x6, s)
 * branch-and-bound prover for 5-point Riesz s-energy minimization on S^2.
 *
 * Uses joint (x, k)-centered GCF1, PGCF, and TRAP enclosures:
 *   grad_v F_k(v) in g_pt + dg_dk * (k - k_mid) + H_B * (v - mid),
 *   C * grad_v F_k(v) in (C * g_pt) + (C * dg_dk) * (k - k_mid) + (C * H_B) * (v - mid),
 * where g_pt = grad_v F(mid, k_mid), dg_dk encloses d/dk grad_v F(mid, [k_lo, k_hi]),
 * and C approximates H(mid, k_mid)^{-1}.
 *
 * FE_UPWARD is set and verified once on the main thread and once on each OpenMP worker thread
 * (via require_fe_upward), and never toggled during execution.
 *
 * Compile:
 *   g++ -O3 -std=c++17 -fopenmp -frounding-math -fno-fast-math -ffp-contract=off joint8d_riesz.cpp -o joint8d_riesz -lm
 */

#include "riesz_eval.hpp"
#include <algorithm>
#include <atomic>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <ctime>
#include <mutex>
#include <thread>
#ifdef _OPENMP
#include <omp.h>
#endif
#include <vector>

static double now_sec() {
  struct timespec ts;
  clock_gettime(CLOCK_MONOTONIC, &ts);
  return (double)ts.tv_sec + (double)ts.tv_nsec * 1e-9;
}

static inline void require_fe_upward() {
  if (std::fesetround(FE_UPWARD) != 0 || std::fegetround() != FE_UPWARD) {
    std::fprintf(stderr, "FATAL: FE_UPWARD rounding mode unavailable\n");
    std::abort();
  }
}

static bool invert7(const double A[7][7], double inv[7][7]) {
  double M[7][14];
  for (int i = 0; i < 7; i++) {
    for (int j = 0; j < 7; j++) {
      M[i][j] = A[i][j];
      M[i][7 + j] = (i == j) ? 1.0 : 0.0;
    }
  }
  for (int col = 0; col < 7; col++) {
    int piv = col;
    for (int r = col + 1; r < 7; r++)
      if (std::fabs(M[r][col]) > std::fabs(M[piv][col])) piv = r;
    if (!std::isfinite(M[piv][col]) || std::fabs(M[piv][col]) < 1e-14) return false;
    if (piv != col) for (int c = 0; c < 14; c++) std::swap(M[col][c], M[piv][c]);
    double d = M[col][col];
    for (int c = 0; c < 14; c++) M[col][c] /= d;
    for (int r = 0; r < 7; r++) if (r != col) {
      double f = M[r][col];
      for (int c = 0; c < 14; c++) M[r][c] -= f * M[col][c];
    }
  }
  for (int i = 0; i < 7; i++) for (int j = 0; j < 7; j++) {
    inv[i][j] = M[i][7 + j];
    if (!std::isfinite(inv[i][j])) return false;
  }
  return true;
}

static bool verify_precond_pd(const Iv H[7][7], double &min_gersh_out) {
  /* Candidate Cholesky preconditioner computed under persistent FE_UPWARD (no mode toggle);
   * soundness rests exclusively on the outward interval congruence Linv * H * Linv^T below. */
  double Hmid[7][7], L[7][7] = {{0}}, Linv[7][7] = {{0}};
  for (int i = 0; i < 7; i++)
    for (int j = 0; j < 7; j++) {
      if (!iv_valid_finite(H[i][j])) {
        min_gersh_out = NAN;
        return false;
      }
      Hmid[i][j] = 0.5 * (H[i][j].lo + H[i][j].hi);
    }
  for (int i = 0; i < 7; i++) {
    for (int j = 0; j <= i; j++) {
      double s = Hmid[i][j];
      for (int k = 0; k < j; k++) s -= L[i][k] * L[j][k];
      if (i == j) {
        if (!(s > 0.0) || !std::isfinite(s)) {
          min_gersh_out = -1.0;
          return false;
        }
        L[i][j] = std::sqrt(s);
      } else {
        L[i][j] = s / L[j][j];
      }
    }
  }
  for (int i = 0; i < 7; i++) {
    Linv[i][i] = 1.0 / L[i][i];
    if (!(Linv[i][i] > 0.0) || !std::isfinite(Linv[i][i])) {
      min_gersh_out = -1.0;
      return false;
    }
    for (int j = 0; j < i; j++) {
      double s = 0.0;
      for (int k = j; k < i; k++) s -= L[i][k] * Linv[k][j];
      Linv[i][j] = s / L[i][i];
      if (!std::isfinite(Linv[i][j])) {
        min_gersh_out = -1.0;
        return false;
      }
    }
  }
  Iv T[7][7], M[7][7];
  for (int i = 0; i < 7; i++) {
    for (int j = 0; j < 7; j++) {
      Iv acc = iv_c(0.0);
      for (int k = 0; k < 7; k++) acc = iv_add(acc, iv_scale(Linv[i][k], H[k][j]));
      T[i][j] = acc;
    }
  }
  for (int i = 0; i < 7; i++) {
    for (int j = 0; j < 7; j++) {
      Iv acc = iv_c(0.0);
      for (int k = 0; k < 7; k++) acc = iv_add(acc, iv_scale(Linv[j][k], T[i][k]));
      M[i][j] = acc;
    }
  }
  double mg = 1e300;
  for (int i = 0; i < 7; i++) {
    if (iv_invalid(M[i][i])) { min_gersh_out = NAN; return false; }
    double off = 0.0;
    for (int j = 0; j < 7; j++) if (j != i) {
      if (iv_invalid(M[i][j])) { min_gersh_out = NAN; return false; }
      double mag = iv_fmax_nan(std::fabs(M[i][j].lo), std::fabs(M[i][j].hi));
      off = off + mag;
    }
    double g = -((-M[i][i].lo) + off);
    if (std::isnan(g) || g < mg) mg = g;
  }
  min_gersh_out = mg;
  return (mg > 0.0);
}

/* -------------------------------------------------------------------------
 * Exact Monotone-Bracket q*(k) Certification & Certified Tube
 * ------------------------------------------------------------------------- */

static double approx_q_bracket_nr(double k_exp, double k_coeff) {
  double q = (k_exp < 25.0) ? 0.12 : (std::log(k_exp) / k_exp);
  if (q < 1e-4) q = 1e-4;
  if (q > 0.3) q = 0.2;
  double c = 2.0 + std::pow(2.0, -k_coeff);
  for (int it = 0; it < 60; it++) {
    double f = std::pow(1.0 - q, k_exp + 1.0) - c * q;
    double df = -(k_exp + 1.0) * std::pow(1.0 - q, k_exp) - c;
    q -= f / df;
  }
  return q;
}

static bool certify_q_range(double k_lo, double k_hi, double &q_lo_out, double &q_hi_out) {
  /* Candidate bracket endpoints computed under persistent FE_UPWARD (no mode toggle);
   * soundness rests exclusively on the outward interval sign checks g_lb.lo > 0 and g_ub.hi < 0. */
  double q_lo = approx_q_bracket_nr(k_hi, k_lo) - 1e-12;
  double q_hi = approx_q_bracket_nr(k_lo, k_hi) + 1e-12;
  for (int widen = 0; widen < 10; widen++) {
    if (q_lo <= 0.0 || q_hi >= 1.0) return false;
    Iv one_m_qlo = iv_sub(iv_c(1.0), iv_c(q_lo));
    Iv term1_lo = iv_pow_iv(one_m_qlo, iv_add(iv_c(k_hi), iv_c(1.0)));
    Iv two_mk_lo = iv_pow_iv(iv_c(0.5), iv_c(k_lo));
    Iv g_lb = iv_sub(term1_lo, iv_mul(iv_add(iv_c(2.0), two_mk_lo), iv_c(q_lo)));

    Iv one_m_qhi = iv_sub(iv_c(1.0), iv_c(q_hi));
    Iv term1_hi = iv_pow_iv(one_m_qhi, iv_add(iv_c(k_lo), iv_c(1.0)));
    Iv two_mk_hi = iv_pow_iv(iv_c(0.5), iv_c(k_hi));
    Iv g_ub = iv_sub(term1_hi, iv_mul(iv_add(iv_c(2.0), two_mk_hi), iv_c(q_hi)));

    if (!iv_invalid(g_lb) && !iv_invalid(g_ub) && g_lb.lo > 0.0 && g_ub.hi < 0.0) {
      q_lo_out = q_lo;
      q_hi_out = q_hi;
      return true;
    }
    q_lo = -((-q_lo) + 1e-9);
    q_hi = q_hi + 1e-9;
  }
  return false;
}

static void fp_cp_coords_iv(Iv q, Iv v[7]) {
  Iv q2 = iv_sq(q);
  Iv s = iv_sqrt_pos(iv_sub(iv_c(1.0), q2));
  Iv t = iv_sqrt_pos(iv_add(iv_c(1.0), q2));
  Iv inv_s = iv_inv_pos(s);
  Iv inv_t = iv_inv_pos(t);
  Iv inv_st = iv_mul(inv_s, inv_t);
  Iv inv_1pq = iv_inv_pos(iv_add(iv_c(1.0), q));
  Iv s_over_t1pq = iv_mul(iv_mul(s, inv_t), inv_1pq);

  v[0] = iv_mul(t, inv_s);
  v[1] = iv_neg(iv_mul(s, inv_t));
  v[2] = iv_scale(-2.0, iv_mul(q, inv_st));
  v[3] = iv_mul(q2, inv_st);
  v[4] = iv_neg(iv_mul(q, inv_st));
  v[5] = iv_neg(iv_mul(q, s_over_t1pq));
  v[6] = s_over_t1pq;
}

struct TubeTile {
  double k_lo, k_hi;
  double q_lo, q_hi;
  Iv box[7];
  double min_gersh;
};

struct Box7Plain { Iv b[7]; };

static Box7Plain box7_union(const Box7Plain &a, const Box7Plain &b) {
  Box7Plain r;
  for (int d = 0; d < 7; d++) {
    r.b[d].lo = (a.b[d].lo < b.b[d].lo) ? a.b[d].lo : b.b[d].lo;
    r.b[d].hi = (a.b[d].hi > b.b[d].hi) ? a.b[d].hi : b.b[d].hi;
  }
  return r;
}

static bool try_certify_tile(double k_lo, double k_hi, double margin, TubeTile &tile) {
  double q_lo = 0.0, q_hi = 0.0;
  if (!certify_q_range(k_lo, k_hi, q_lo, q_hi)) return false;
  Iv curve_box[7];
  fp_cp_coords_iv({q_lo, q_hi}, curve_box);
  Iv T[7];
  for (int d = 0; d < 7; d++) {
    if (iv_invalid(curve_box[d])) return false;
    T[d] = {-((-curve_box[d].lo) + margin), curve_box[d].hi + margin};
  }
  Iv val, g[7], H[7][7];
  eval_vgh_c(T, {k_lo, k_hi}, val, g, H);
  double mg = 0.0;
  if (!verify_precond_pd(H, mg)) return false;
  tile.k_lo = k_lo;
  tile.k_hi = k_hi;
  tile.q_lo = q_lo;
  tile.q_hi = q_hi;
  for (int d = 0; d < 7; d++) tile.box[d] = T[d];
  tile.min_gersh = mg;
  return true;
}

static void build_tube_rec(double k_lo, double k_hi, std::vector<TubeTile> &tiles) {
  static const double MARGINS[] = {3e-4, 2e-4, 1.2e-4, 8e-5, 5e-5, 3e-5, 2e-5};
  for (double m : MARGINS) {
    TubeTile tile;
    if (try_certify_tile(k_lo, k_hi, m, tile) && tile.min_gersh > 0.05) {
      if (m >= 4e-5 || (k_hi - k_lo) <= 0.002) {
        tiles.push_back(tile);
        return;
      }
      break;
    }
  }
  if (k_hi - k_lo <= 1e-7) {
    for (double m : {1.5e-5, 1e-5, 5e-6, 2e-6}) {
      TubeTile tile;
      if (try_certify_tile(k_lo, k_hi, m, tile)) {
        tiles.push_back(tile);
        return;
      }
    }
    fprintf(stderr, "FATAL: failed to certify inner-basin tube tile on [%.12f, %.12f]\n", k_lo, k_hi);
    std::exit(2);
  }
  double km = pick_mid({k_lo, k_hi});
  build_tube_rec(k_lo, km, tiles);
  build_tube_rec(km, k_hi, tiles);
}

static bool certify_jensen_cutoff(double k_lo, double k_hi, double U_max,
                                  double &dmin2_out, double &rmax_out) {
  auto ok_d = [&](double d) -> bool {
    if (!(d > 0.0 && d < 2.0)) return false;
    Iv d_iv = iv_c(d);
    Iv two_over_d = iv_mul(iv_c(2.0), iv_inv_pos(d_iv));
    Iv t25_m_d = iv_sub(iv_c(25.0), d_iv);
    Iv c18_over = iv_mul(iv_c(18.0), iv_inv_pos(t25_m_d));
    if (iv_invalid(c18_over) || !(c18_over.hi < 1.0)) return false;
    /* Certify monotonicity precondition 1 + k_lo * log(18/(25-d)) < 0 so a -> a * b^a decreases on [k_lo, k_hi]. */
    Iv mono_cond = iv_add(iv_c(1.0), iv_mul(iv_c(k_lo), iv_log_pos(c18_over)));
    if (iv_invalid(mono_cond) || !(mono_cond.hi < 0.0)) return false;
    Iv term1 = iv_pow_iv(two_over_d, iv_c(k_lo));
    Iv term2 = iv_scale(9.0, iv_pow_iv(c18_over, iv_c(k_hi)));
    Iv lb = iv_add(term1, term2);
    if (iv_invalid(lb) || !(lb.lo > U_max)) return false;
    Iv lhs = iv_mul(iv_inv_pos(d_iv), term1);
    Iv rhs = iv_mul(iv_mul(iv_c(9.0), iv_inv_pos(t25_m_d)), iv_pow_iv(c18_over, iv_c(k_lo)));
    if (iv_invalid(lhs) || iv_invalid(rhs) || !(lhs.lo > rhs.hi)) return false;
    return true;
  };
  double lo = 0.5, hi = 1.98;
  if (!ok_d(lo)) return false;
  for (int it = 0; it < 50; it++) {
    double mid = pick_mid({lo, hi});
    if (mid <= lo || mid >= hi) break;
    if (ok_d(mid)) lo = mid; else hi = mid;
  }
  double dmin2 = -((-lo) + 1e-5);
  if (!ok_d(dmin2)) return false;
  Iv rmax_iv = iv_sqrt_pos(iv_sub(iv_mul(iv_c(4.0), iv_inv_pos(iv_c(dmin2))), iv_c(1.0)));
  if (iv_invalid(rmax_iv)) return false;
  dmin2_out = dmin2;
  rmax_out = rmax_iv.hi;
  return true;
}

/* -------------------------------------------------------------------------
 * Joint 8D Box & Work-Stealing Engine
 * ------------------------------------------------------------------------- */

struct Box8 {
  Iv b[7];
  Iv k;
  int tile_lo, tile_hi;
  int depth;
  uint64_t node_id = 0;
  uint8_t qmask = 0;
};

struct GlobalCtx {
  double dmin2;
  double rmax;
  std::vector<TubeTile> tiles;
  int seg_n = 0;
  std::vector<Box7Plain> seg;

  void build_seg() {
    seg_n = (int)tiles.size();
    seg.resize(2 * seg_n);
    for (int i = 0; i < seg_n; i++) {
      for (int d = 0; d < 7; d++) seg[seg_n + i].b[d] = tiles[i].box[d];
    }
    for (int i = seg_n - 1; i >= 1; i--) {
      seg[i] = box7_union(seg[2 * i], seg[2 * i + 1]);
    }
  }

  Box7Plain query_union(int l, int r) const {
    Box7Plain res;
    bool init = false;
    for (l += seg_n, r += seg_n + 1; l < r; l >>= 1, r >>= 1) {
      if (l & 1) { res = init ? box7_union(res, seg[l]) : seg[l]; init = true; l++; }
      if (r & 1) { --r; res = init ? box7_union(res, seg[r]) : seg[r]; init = true; }
    }
    return res;
  }

  double q_ref_mid(int tlo, int thi) const {
    int tm = (tlo + thi) / 2;
    return 0.5 * (tiles[tm].q_lo + tiles[tm].q_hi);
  }
  double q_ref_klo(int tlo) const { return tiles[tlo].q_hi; }
  double q_ref_khi(int thi) const { return tiles[thi].q_lo; }
};

static double delta_lb_k_8d(const Iv v[7], Iv k_iv, double q_lo_ref, double q_mid_ref, double q_hi_ref,
                            double &d_at_kmid_out) {
  d_at_kmid_out = NAN;
  Iv F_all, dF_all;
  eval_F_and_dk(v, k_iv, F_all, dF_all);
  if (iv_invalid(F_all)) return NAN;

  Iv U_all, dU_all;
  eval_U_fp_and_dk(q_mid_ref, k_iv, U_all, dU_all);
  if (iv_invalid(U_all)) return NAN;
  double best = -((-F_all.lo) + U_all.hi);
  if (best > 0.0) { d_at_kmid_out = best; return best; }

  if (k_iv.lo == k_iv.hi) { d_at_kmid_out = best; return best; }

  Iv dDelta = iv_sub(dF_all, dU_all);
  double dk = k_iv.hi + (-k_iv.lo);

  if (!iv_invalid(dDelta) && dDelta.lo >= -0.05) {
    Iv U_tmp, dU_lo;
    eval_U_fp_and_dk(q_lo_ref, k_iv, U_tmp, dU_lo);
    Iv dD_lo = iv_sub(dF_all, dU_lo);
    Iv F_lo;
    eval_F_only(v, iv_c(k_iv.lo), F_lo);
    Iv U_lo = eval_U_fp_only(q_lo_ref, iv_c(k_iv.lo));
    if (!iv_invalid(dD_lo) && !iv_invalid(F_lo) && !iv_invalid(U_lo)) {
      double slope_lb = (dD_lo.lo >= 0.0) ? 0.0 : dD_lo.lo;
      Iv D_lo = iv_add(iv_sub(F_lo, U_lo), iv_mul({0.0, dk}, {slope_lb, dD_lo.hi}));
      if (!iv_invalid(D_lo) && D_lo.lo > best) best = D_lo.lo;
      if (best > 0.0) { d_at_kmid_out = best; return best; }
    }
  }

  if (!iv_invalid(dDelta) && dDelta.hi <= 0.05) {
    Iv U_tmp, dU_hi;
    eval_U_fp_and_dk(q_hi_ref, k_iv, U_tmp, dU_hi);
    Iv dD_hi = iv_sub(dF_all, dU_hi);
    Iv F_hi;
    eval_F_only(v, iv_c(k_iv.hi), F_hi);
    Iv U_hi = eval_U_fp_only(q_hi_ref, iv_c(k_iv.hi));
    if (!iv_invalid(dD_hi) && !iv_invalid(F_hi) && !iv_invalid(U_hi)) {
      double slope_ub = (dD_hi.hi <= 0.0) ? 0.0 : dD_hi.hi;
      Iv D_hi = iv_add(iv_sub(F_hi, U_hi), iv_mul({-dk, 0.0}, {dD_hi.lo, slope_ub}));
      if (!iv_invalid(D_hi) && D_hi.lo > best) best = D_hi.lo;
      if (best > 0.0) { d_at_kmid_out = best; return best; }
    }
  }

  double k_mid = pick_mid(k_iv);
  Iv F_mid;
  eval_F_only(v, iv_c(k_mid), F_mid);
  Iv U_mid = eval_U_fp_only(q_mid_ref, iv_c(k_mid));
  Iv diff_mid = iv_sub(F_mid, U_mid);
  if (!iv_invalid(diff_mid)) {
    d_at_kmid_out = diff_mid.lo;
    if (!iv_invalid(dDelta)) {
      Iv dk_m = iv_dev(k_iv, k_mid);
      Iv D_mid = iv_add(diff_mid, iv_mul(dk_m, dDelta));
      if (!iv_invalid(D_mid) && D_mid.lo > best) best = D_mid.lo;
    }
  }
  return best;
}

static bool sym_clip_c(Iv b[7], double dmin2) {
  if (b[2].lo > b[4].hi || b[4].lo > b[6].hi || b[2].lo > b[6].hi) return false;
  if (b[4].lo < b[2].lo) b[4].lo = b[2].lo;
  if (b[6].lo < b[4].lo) b[6].lo = b[4].lo;
  if (b[4].hi > b[6].hi) b[4].hi = b[6].hi;
  if (b[2].hi > b[4].hi) b[2].hi = b[4].hi;
  if (b[2].lo > b[2].hi || b[4].lo > b[4].hi || b[6].lo > b[6].hi) return false;
  if (b[2].hi + b[4].hi + b[6].hi < 0.0) return false;
  double y3m = -(b[2].hi + b[4].hi);
  if (y3m > b[6].lo) b[6].lo = y3m;
  if (b[6].lo > b[6].hi) return false;
  Iv x0sq = iv_sq(b[0]);
  Iv xmax = iv_mul(iv_sub(x0sq, iv_c(1.0)), iv_inv_pos(iv_scale(2.0, b[0])));
  for (int i = 0; i < 3; i++) {
    int ix = 1 + 2 * i, iy = 2 + 2 * i;
    if (b[ix].lo > xmax.hi) return false;
    if (b[ix].hi > xmax.hi) b[ix].hi = xmax.hi;
    if (b[ix].lo < -b[0].hi) b[ix].lo = -b[0].hi;
    if (b[iy].lo < -b[0].hi) b[iy].lo = -b[0].hi;
    if (b[iy].hi > b[0].hi) b[iy].hi = b[0].hi;
    if (b[ix].lo > b[ix].hi || b[iy].lo > b[iy].hi) return false;
    if (iv_add(iv_sq(b[ix]), iv_sq(b[iy])).lo > x0sq.hi) return false;
  }
  Iv q0 = iv_add(iv_c(1.0), x0sq), q[3];
  for (int i = 0; i < 3; i++)
    q[i] = iv_add(iv_c(1.0), iv_add(iv_sq(b[1 + 2 * i]), iv_sq(b[2 + 2 * i])));
  for (int i = 0; i < 3; i++) {
    for (int j = i + 1; j < 3; j++) {
      Iv d2 = iv_add(iv_sq(iv_sub(b[1 + 2 * i], b[1 + 2 * j])),
                     iv_sq(iv_sub(b[2 + 2 * i], b[2 + 2 * j])));
      Iv rhs = iv_mul(q[i], q[j]);
      if (iv_mul(q0, d2).hi < rhs.lo) return false;
      if (iv_scale(4.0, d2).hi < iv_scale(dmin2, rhs).lo) return false;
    }
  }
  Iv S = iv_c(0.0);
  for (int i = 0; i < 3; i++) {
    Iv xi = b[1 + 2 * i], yi = b[2 + 2 * i];
    Iv num = iv_sub(iv_sub(iv_add(iv_sq(xi), iv_sq(yi)), iv_scale(2.0, iv_mul(b[0], xi))), iv_c(1.0));
    S = iv_add(S, iv_mul(num, iv_inv_pos(q[i])));
  }
  if (S.hi < 0.0) return false;
  return true;
}

static bool box_in_box(const Iv b[7], const Iv T[7]) {
  for (int d = 0; d < 7; d++) {
    if (!iv_valid_finite(b[d]) || !iv_valid_finite(T[d])) return false;
    if (b[d].lo < T[d].lo || b[d].hi > T[d].hi) return false;
  }
  return true;
}

static bool box_overlaps_box(const Iv b[7], const Iv T[7]) {
  for (int d = 0; d < 7; d++) {
    if (b[d].hi <= T[d].lo || b[d].lo >= T[d].hi) return false;
  }
  return true;
}

static bool face_cut_basin(const Iv b[7], const Iv T[7], int &cut_d, double &cut_x) {
  if (!box_overlaps_box(b, T)) return false;
  double best = -1.0;
  cut_d = -1; cut_x = 0.0;
  for (int d = 0; d < 7; d++) {
    if (b[d].lo < T[d].lo && T[d].lo < b[d].hi) {
      double ov = T[d].lo - b[d].lo;
      if (ov > best) { best = ov; cut_d = d; cut_x = T[d].lo; }
    }
    if (b[d].lo < T[d].hi && T[d].hi < b[d].hi) {
      double ov = b[d].hi - T[d].hi;
      if (ov > best) { best = ov; cut_d = d; cut_x = T[d].hi; }
    }
  }
  return cut_d >= 0;
}

struct Stats {
  uint64_t sym = 0, nat = 0, dk = 0, grd = 0, gcf = 0, pgcf = 0, trap = 0, bas = 0;
  uint64_t k_splits = 0, x_splits = 0, open = 0, max_depth = 0;
  uint64_t total_leaves() const { return sym + nat + dk + grd + gcf + pgcf + trap + bas; }
};

static bool box_hits_q(const Iv b[7], const double q_lo[7], const double q_hi[7]) {
  for (int d = 0; d < 7; d++) {
    if (b[d].hi < q_lo[d] || b[d].lo > q_hi[d]) return false;
  }
  return true;
}

static bool run_joint8d(double s_lo, double s_hi, uint64_t leaf_cap, bool disable_basin = false,
                        Stats *stats_out = nullptr, const char *cert_path = nullptr) {
  double t0 = now_sec();
  require_fe_upward();
  double k_min = 0.5 * s_lo;
  double k_max = 0.5 * s_hi;

  GlobalCtx G;
  build_tube_rec(k_min, k_max, G.tiles);
  G.build_seg();
  double t_tube = now_sec() - t0;

  double min_gersh_all = 1e300;
  double min_tile_dk = 1e300, max_tile_dk = 0.0;
  for (size_t i = 0; i < G.tiles.size(); i++) {
    if (i == 0 && G.tiles[i].k_lo != k_min) { fprintf(stderr, "TUBE START GAP!\n"); return false; }
    if (i > 0 && G.tiles[i].k_lo != G.tiles[i - 1].k_hi) { fprintf(stderr, "TUBE GAP at %zu!\n", i); return false; }
    if (i + 1 == G.tiles.size() && G.tiles[i].k_hi != k_max) { fprintf(stderr, "TUBE END GAP!\n"); return false; }
    min_gersh_all = iv_fmin_nan(min_gersh_all, G.tiles[i].min_gersh);
    double w = G.tiles[i].k_hi - G.tiles[i].k_lo;
    min_tile_dk = iv_fmin_nan(min_tile_dk, w);
    max_tile_dk = iv_fmax_nan(max_tile_dk, w);
  }

  double q_global = G.q_ref_mid(0, (int)G.tiles.size() - 1);
  Iv U_global = eval_U_fp_only(q_global, {k_min, k_max});
  if (!iv_valid_finite(U_global) || !certify_jensen_cutoff(k_min, k_max, U_global.hi, G.dmin2, G.rmax)) {
    fprintf(stderr, "FATAL: Jensen cutoff certification failed!\n");
    return false;
  }

  Iv rmax_iv = iv_c(G.rmax);
  Iv xmax_iv = iv_mul(iv_sub(iv_sq(rmax_iv), iv_c(1.0)), iv_inv_pos(iv_scale(2.0, rmax_iv)));
  if (!iv_valid_finite(rmax_iv) || !iv_valid_finite(xmax_iv)) {
    fprintf(stderr, "FATAL: Root box endpoint certification failed!\n");
    return false;
  }
  double xmax = xmax_iv.hi;

  FILE *cert_fp = nullptr;
  std::mutex cert_mtx;
  std::atomic<uint64_t> next_node_id{1};
  /* Exact TBP canonical neighborhood boxes Q1, Q2 (radius 0.003 in each coordinate around v_TBP^(1), v_TBP^(2)) */
  const double s3_half = 0.86602540378443864676;
  const double inv_s3 = 0.57735026918962576451;
  const double rad_q = 0.003;
  const double q1_lo[7] = {1.0, -0.5 - rad_q, -s3_half - rad_q, -rad_q, -rad_q, -0.5 - rad_q, s3_half - rad_q};
  const double q1_hi[7] = {1.0 + rad_q, -0.5 + rad_q, -s3_half + rad_q, rad_q, rad_q, -0.5 + rad_q, s3_half + rad_q};
  const double q2_lo[7] = {1.0, -rad_q, -inv_s3 - rad_q, -1.0 - rad_q, -rad_q, -rad_q, inv_s3 - rad_q};
  const double q2_hi[7] = {1.0 + rad_q, rad_q, -inv_s3 + rad_q, -1.0 + rad_q, rad_q, rad_q, inv_s3 + rad_q};
  if (cert_path) {
    cert_fp = std::fopen(cert_path, "w");
    if (!cert_fp) {
      fprintf(stderr, "FATAL: failed to open cert output %s\n", cert_path);
      return false;
    }
    fprintf(cert_fp, "SETUP %a %a %a %a %a %a %a %a %a %zu\n",
            s_lo, s_hi, k_min, k_max, G.dmin2, G.rmax, xmax, q_global, U_global.hi, G.tiles.size());
    fprintf(cert_fp, "QBOX 1");
    for (int d = 0; d < 7; d++) fprintf(cert_fp, " %a %a", q1_lo[d], q1_hi[d]);
    fprintf(cert_fp, "\nQBOX 2");
    for (int d = 0; d < 7; d++) fprintf(cert_fp, " %a %a", q2_lo[d], q2_hi[d]);
    fprintf(cert_fp, "\n");
    for (size_t i = 0; i < G.tiles.size(); i++) {
      const TubeTile &t = G.tiles[i];
      fprintf(cert_fp, "TILE %zu %a %a %a %a %a", i, t.k_lo, t.k_hi, t.q_lo, t.q_hi, t.min_gersh);
      for (int d = 0; d < 7; d++) fprintf(cert_fp, " %a %a", t.box[d].lo, t.box[d].hi);
      fprintf(cert_fp, "\n");
    }
  }

  printf("=== Joint 8D v4 [s=%.9f, %.9f] (ds=%.6f) | Tube=%zu tiles (min_gersh=%.4f [hex=%a], dk in [%.2e,%.2e], %.3fs) | dmin2=%.6f rmax=%.6f ===\n",
         s_lo, s_hi, s_hi - s_lo, G.tiles.size(), min_gersh_all, min_gersh_all, min_tile_dk, max_tile_dk, t_tube, G.dmin2, G.rmax);
  fflush(stdout);

  Box8 root;
  root.b[0] = {1.0, G.rmax};
  root.b[1] = {-G.rmax, xmax}; root.b[2] = {-G.rmax, G.rmax};
  root.b[3] = {-G.rmax, xmax}; root.b[4] = {-G.rmax, G.rmax};
  root.b[5] = {-G.rmax, xmax}; root.b[6] = {-G.rmax, G.rmax};
  root.k = {k_min, k_max};
  root.tile_lo = 0;
  root.tile_hi = (int)G.tiles.size() - 1;
  root.depth = 0;

  auto proc = [&](Box8 &cur, int &sd, double &split_val, double *margin_out = nullptr) -> int {
    if (margin_out) *margin_out = 1e300;
    Iv *b = cur.b;
    if (!sym_clip_c(b, G.dmin2)) return 0;

    if (!disable_basin && (cur.tile_hi - cur.tile_lo <= 8)) {
      bool in_all = true;
      for (int ti = cur.tile_lo; ti <= cur.tile_hi; ti++) {
        if (!box_in_box(b, G.tiles[ti].box)) { in_all = false; break; }
      }
      if (in_all) return 7;
    }

    double q_mid = G.q_ref_mid(cur.tile_lo, cur.tile_hi);
    double q_lo_ref = G.q_ref_klo(cur.tile_lo);
    double q_hi_ref = G.q_ref_khi(cur.tile_hi);
    Iv U_loc = eval_U_fp_only(q_mid, cur.k);

    Iv nat;
    eval_F_only(b, cur.k, nat);
    if (!iv_invalid(nat) && !iv_invalid(U_loc) && nat.lo > U_loc.hi) {
      if (margin_out) *margin_out = -((-nat.lo) + U_loc.hi);
      return 1;
    }

    sd = 0;
    double bw = -1.0;
    for (int d = 0; d < 7; d++) {
      double w = b[d].hi - b[d].lo;
      if (w > bw) { bw = w; sd = d; }
    }
    split_val = pick_mid(b[sd]);

    if (bw < 1.50) {
      if (!iv_invalid(nat) && !iv_invalid(U_loc) && nat.lo > U_loc.hi - 0.6) {
        double dummy = 0.0;
        double dlb = delta_lb_k_8d(b, cur.k, q_lo_ref, q_mid, q_hi_ref, dummy);
        if (!std::isnan(dlb) && dlb > 0.0) {
          if (margin_out) *margin_out = dlb;
          return 2;
        }
      }

      Iv valB, gB[7], HB[7][7];
      eval_vgh_c(b, cur.k, valB, gB, HB);
      if (!iv_invalid(valB) && !iv_invalid(U_loc) && valB.lo > U_loc.hi) {
        if (margin_out) *margin_out = -((-valB.lo) + U_loc.hi);
        return 1;
      }
      for (int d = 0; d < 7; d++) {
        if (!iv_invalid(gB[d]) && (gB[d].lo > 0.0 || gB[d].hi < 0.0)) {
          if (margin_out) *margin_out = (gB[d].lo > 0.0) ? gB[d].lo : -gB[d].hi;
          return 3;
        }
      }

      double m_pt[7], rad[7];
      Iv mid[7], dev[7];
      for (int d = 0; d < 7; d++) {
        m_pt[d] = pick_mid(b[d]);
        mid[d] = iv_c(m_pt[d]);
        dev[d] = iv_dev(b[d], m_pt[d]);
        rad[d] = iv_fmax_nan(-dev[d].lo, dev[d].hi);
      }
      double k_mid = pick_mid(cur.k);
      Iv dev_k = iv_dev(cur.k, k_mid);

      Iv g_pt[7], HM_pt[7][7], dg_dk[7];
      eval_mid_vgh_dk(mid, cur.k, k_mid, g_pt, HM_pt, dg_dk);

      /* Centered-in-k midpoint gradient: gM_c[i] = g_pt[i] + dg_dk[i] * dev_k */
      Iv gM_c[7];
      bool oracle_A = false;
      bool all_H_finite = true;
      double max_k_gw = 0.0, max_x_gw = 0.0;
      for (int i = 0; i < 7; i++) {
        Iv dk_term = iv_mul(dg_dk[i], dev_k);
        gM_c[i] = iv_add(g_pt[i], dk_term);
        Iv gc = gM_c[i];
        double x_rad = 0.0;
        bool row_fin = iv_valid_finite(gM_c[i]);
        for (int j = 0; j < 7; j++) {
          Iv hdev = iv_mul(HB[i][j], dev[j]);
          gc = iv_add(gc, hdev);
          if (!iv_valid_finite(HB[i][j]) || !iv_valid_finite(hdev)) {
            row_fin = false;
            all_H_finite = false;
          } else {
            x_rad += iv_fmax_nan(std::fabs(hdev.lo), std::fabs(hdev.hi));
          }
        }
        if (!iv_invalid(gc) && (gc.lo > 0.0 || gc.hi < 0.0)) {
          if (margin_out) *margin_out = (gc.lo > 0.0) ? gc.lo : -gc.hi;
          return 4;
        }
        if (row_fin) {
          double gm_mid = 0.5 * (g_pt[i].lo + g_pt[i].hi);
          double kw = dk_term.hi - dk_term.lo;
          if (std::fabs(gm_mid) > x_rad && kw > 0.0) oracle_A = true;
          if (kw > max_k_gw) max_k_gw = kw;
          if (2.0 * x_rad > max_x_gw) max_x_gw = 2.0 * x_rad;
        }
      }

      /* Joint 8D (x, k)-Centered PGCF:
       *   C * grad_v F_k(v) in (C * g_pt) + (C * dg_dk) * dev_k + sum_j (C * H_B)_{:,j} * dev_x[j]!
       * Note C * dg_dk ~ -dv_star/dk ~ 0.02, completely canceling cond(H) ~ 1000! */
      bool oracle_PGCF = false;
      if (bw < 0.15 && all_H_finite) {
        double Hmid[7][7], C[7][7];
        for (int i = 0; i < 7; i++)
          for (int j = 0; j < 7; j++)
            Hmid[i][j] = 0.5 * (HM_pt[i][j].lo + HM_pt[i][j].hi);
        if (invert7(Hmid, C)) {
          for (int row = 0; row < 7; row++) {
            Iv cg_pt = iv_c(0.0);
            Iv c_dg = iv_c(0.0);
            for (int i = 0; i < 7; i++) {
              cg_pt = iv_add(cg_pt, iv_scale(C[row][i], g_pt[i]));
              c_dg = iv_add(c_dg, iv_scale(C[row][i], dg_dk[i]));
            }
            Iv c_dk = iv_mul(c_dg, dev_k);
            Iv cg = iv_add(cg_pt, c_dk);
            double x_r = 0.0;
            for (int j = 0; j < 7; j++) {
              Iv ch = iv_c(0.0);
              for (int i = 0; i < 7; i++) ch = iv_add(ch, iv_scale(C[row][i], HB[i][j]));
              Iv term = iv_mul(ch, dev[j]);
              cg = iv_add(cg, term);
              x_r += iv_fmax_nan(std::fabs(term.lo), std::fabs(term.hi));
            }
            if (!iv_invalid(cg) && (cg.lo > 0.0 || cg.hi < 0.0)) {
              if (margin_out) *margin_out = (cg.lo > 0.0) ? cg.lo : -cg.hi;
              return 5;
            }
            if (!iv_invalid(cg_pt) && !iv_invalid(c_dk) && std::isfinite(x_r)) {
              double pt_mag = std::fabs(0.5 * (cg_pt.lo + cg_pt.hi));
              if (pt_mag > x_r && (c_dk.hi - c_dk.lo) > 0.0) oracle_PGCF = true;
            }
          }
        }
      }

      /* TRAP using k-centered gM_c! */
      bool oracle_B = false;
      bool trap_H_ok = all_H_finite;
      if (trap_H_ok) {
        for (int i = 0; i < 7 && trap_H_ok; i++)
          for (int j = 0; j < 7; j++)
            if (!iv_valid_finite(HB[i][j])) { trap_H_ok = false; break; }
      }
      if (trap_H_ok) {
        Iv lin = iv_c(0.0);
        for (int d = 0; d < 7; d++) lin = iv_add(lin, iv_mul(gM_c[d], dev[d]));
        double rem = 0.0;
        for (int i = 0; i < 7; i++) {
          double wii = HB[i][i].hi + (-HB[i][i].lo);
          rem = rem + 0.125 * (wii * (rad[i] * rad[i]));
          for (int j = i + 1; j < 7; j++) {
            double wij = HB[i][j].hi + (-HB[i][j].lo);
            rem = rem + 0.25 * (wij * (rad[i] * rad[j]));
          }
        }
        double d_at_kmid = NAN;
        double dmid_lb = delta_lb_k_8d(mid, cur.k, q_lo_ref, q_mid, q_hi_ref, d_at_kmid);
        if (!std::isnan(dmid_lb) && std::isfinite(rem)) {
          Iv trap_d = iv_sub(iv_add(iv_c(dmid_lb), iv_scale(0.5, lin)), {-rem, rem});
          if (!iv_invalid(trap_d) && trap_d.lo > 0.0) {
            if (margin_out) *margin_out = trap_d.lo;
            return 6;
          }
        }
        if (std::isfinite(d_at_kmid) && !iv_invalid(lin) && std::isfinite(rem)) {
          double lin_err = 0.5 * iv_fmax_nan(std::fabs(lin.lo), std::fabs(lin.hi));
          if (d_at_kmid > lin_err + rem) oracle_B = true;
        }
      }

      double dk = cur.k.hi - cur.k.lo;

      /* Oracle C: Inner-basin tube overlap */
      if (!disable_basin && bw < 0.04) {
        Box7Plain ubox = G.query_union(cur.tile_lo, cur.tile_hi);
        if (box_overlaps_box(b, ubox.b)) {
          if (cur.tile_lo < cur.tile_hi) {
            double umaxw = 0.0;
            for (int d = 0; d < 7; d++) umaxw = iv_fmax_nan(umaxw, ubox.b[d].hi - ubox.b[d].lo);
            if (bw < 2.5 * umaxw) {
              sd = 7;
              int tmid = (cur.tile_lo + cur.tile_hi) / 2;
              split_val = G.tiles[tmid].k_hi;
              if (split_val > cur.k.lo && split_val < cur.k.hi) return -1;
            }
          } else if (bw < 0.01) {
            int cd = -1; double cx = 0.0;
            if (face_cut_basin(b, G.tiles[cur.tile_lo].box, cd, cx)) {
              sd = cd;
              split_val = cx;
              return -1;
            }
          }
        }
      }

      /* Oracles A, PGCF, B, D */
      if (dk > 0.0 && all_H_finite &&
          (oracle_A || oracle_PGCF || oracle_B || (bw < 0.01 && max_k_gw > 2.0 * max_x_gw))) {
        sd = 7;
        if (cur.tile_lo < cur.tile_hi) {
          int tmid = (cur.tile_lo + cur.tile_hi) / 2;
          split_val = G.tiles[tmid].k_hi;
        } else {
          split_val = pick_mid(cur.k);
        }
        if (split_val > cur.k.lo && split_val < cur.k.hi) return -1;
      }

      double bsc = -1.0;
      for (int d = 0; d < 7; d++) {
        double hdd = std::fabs(0.5 * (HM_pt[d][d].lo + HM_pt[d][d].hi));
        double cw = (std::isfinite(hdd) && hdd > 1.0) ? iv_fmin_nan(8.0, std::pow(hdd, 0.25)) : 1.0;
        double sc = (b[d].hi - b[d].lo) * cw;
        if (sc > bsc) { bsc = sc; sd = d; }
      }
      split_val = pick_mid(b[sd]);
    }
    return -1;
  };

  auto do_split = [&](const Box8 &cur, int sd, double sv, Box8 &c1, Box8 &c2) -> bool {
    c1 = cur; c2 = cur;
    c1.depth = cur.depth + 1;
    c2.depth = cur.depth + 1;
    if (sd == 7) {
      if (!(sv > cur.k.lo && sv < cur.k.hi)) return false;
      c1.k.hi = sv;
      c2.k.lo = sv;
      int lo = cur.tile_lo, hi = cur.tile_hi;
      while (lo < hi) {
        int mid = (lo + hi + 1) / 2;
        if (G.tiles[mid].k_lo < sv) lo = mid; else hi = mid - 1;
      }
      c1.tile_hi = lo;
      lo = cur.tile_lo; hi = cur.tile_hi;
      while (lo < hi) {
        int mid = (lo + hi) / 2;
        if (G.tiles[mid].k_hi > sv) hi = mid; else lo = mid + 1;
      }
      c2.tile_lo = lo;
      return true;
    } else {
      if (!(sv > cur.b[sd].lo && sv < cur.b[sd].hi)) return false;
      c1.b[sd].hi = sv;
      c2.b[sd].lo = sv;
      return true;
    }
  };

  auto compute_qmask = [&](const Iv b[7]) -> uint8_t {
    uint8_t m = 0;
    if (box_hits_q(b, q1_lo, q1_hi)) m |= 1u;
    if (box_hits_q(b, q2_lo, q2_hi)) m |= 2u;
    return m;
  };

  auto box_hash = [&](const Iv pre_b[7], Iv k_iv) -> uint64_t {
    uint64_t h = 0x9e3779b97f4a7c15ULL;
    auto mix = [&](double x) {
      uint64_t u = 0;
      std::memcpy(&u, &x, sizeof(u));
      u ^= h;
      u = (u ^ (u >> 30)) * 0xbf58476d1ce4e5b9ULL;
      u = (u ^ (u >> 27)) * 0x94d049bb133111ebULL;
      h = u ^ (u >> 31);
    };
    for (int d = 0; d < 7; d++) { mix(pre_b[d].lo); mix(pre_b[d].hi); }
    mix(k_iv.lo); mix(k_iv.hi);
    return h;
  };

  auto emit_tree_leaf = [&](const Iv pre_b[7], const Box8 &cur, int r, double margin) {
    if (!cert_fp) return;
    bool is_tree = (cur.qmask != 0);
    const char *gtag = nullptr;
    if (r == 7) gtag = "bas";
    else if (r == 2) gtag = "dk";
    else if (r == 6 && margin < 5.0e-6) gtag = "tight_trap";
    else if (r == 1 && margin < 5.0e-4) gtag = "tight_nat";
    else if ((box_hash(pre_b, cur.k) % 5000ULL) == 0ULL) gtag = "stride";
    if (!is_tree && !gtag) return;
    std::lock_guard<std::mutex> lk(cert_mtx);
    if (is_tree) {
      fprintf(cert_fp, "TREE_LEAF %u %llu %d %d %d %d %a %a %a",
              (unsigned)cur.qmask, (unsigned long long)cur.node_id, r, cur.depth,
              cur.tile_lo, cur.tile_hi, cur.k.lo, cur.k.hi, margin);
      for (int d = 0; d < 7; d++) fprintf(cert_fp, " %a %a", pre_b[d].lo, pre_b[d].hi);
      for (int d = 0; d < 7; d++) fprintf(cert_fp, " %a %a", cur.b[d].lo, cur.b[d].hi);
      fprintf(cert_fp, "\n");
    }
    if (gtag) {
      fprintf(cert_fp, "GLOBAL_LEAF %s %d %d %d %d %a %a %a",
              gtag, r, cur.depth, cur.tile_lo, cur.tile_hi, cur.k.lo, cur.k.hi, margin);
      for (int d = 0; d < 7; d++) fprintf(cert_fp, " %a %a", pre_b[d].lo, pre_b[d].hi);
      for (int d = 0; d < 7; d++) fprintf(cert_fp, " %a %a", cur.b[d].lo, cur.b[d].hi);
      fprintf(cert_fp, "\n");
    }
  };

  auto emit_tree_split = [&](const Iv pre_b[7], const Box8 &cur, int sd, double sv,
                             Box8 &c1, Box8 &c2) {
    if (!cert_fp || cur.qmask == 0) return;
    c1.qmask = (uint8_t)(cur.qmask & compute_qmask(c1.b));
    c2.qmask = (uint8_t)(cur.qmask & compute_qmask(c2.b));
    c1.node_id = c1.qmask ? next_node_id.fetch_add(1, std::memory_order_relaxed) : 0ULL;
    c2.node_id = c2.qmask ? next_node_id.fetch_add(1, std::memory_order_relaxed) : 0ULL;
    std::lock_guard<std::mutex> lk(cert_mtx);
    fprintf(cert_fp, "TREE_SPLIT %u %llu %d %a %llu %llu %u %u %d %d %a %a",
            (unsigned)cur.qmask, (unsigned long long)cur.node_id, sd, sv,
            (unsigned long long)c1.node_id, (unsigned long long)c2.node_id,
            (unsigned)c1.qmask, (unsigned)c2.qmask,
            cur.tile_lo, cur.tile_hi, cur.k.lo, cur.k.hi);
    for (int d = 0; d < 7; d++) fprintf(cert_fp, " %a %a", pre_b[d].lo, pre_b[d].hi);
    for (int d = 0; d < 7; d++) fprintf(cert_fp, " %a %a", cur.b[d].lo, cur.b[d].hi);
    fprintf(cert_fp, "\n");
  };

  if (cert_fp) {
    root.qmask = compute_qmask(root.b);
    root.node_id = next_node_id.fetch_add(1, std::memory_order_relaxed);
  }

  std::vector<Box8> global_q = {root};
  Stats init_st;
  while (global_q.size() < 4096 && !global_q.empty()) {
    std::vector<Box8> nf;
    nf.reserve(global_q.size() * 2);
    for (auto cur : global_q) {
      Iv pre_b[7];
      if (cert_fp) for (int d = 0; d < 7; d++) pre_b[d] = cur.b[d];
      int sd = 0; double sv = 0.0; double margin = 1e300;
      int r = proc(cur, sd, sv, cert_fp ? &margin : nullptr);
      if (r >= 0) {
        if (cert_fp) emit_tree_leaf(pre_b, cur, r, margin);
        if (r == 0) init_st.sym++;
        else if (r == 1) init_st.nat++;
        else if (r == 2) init_st.dk++;
        else if (r == 3) init_st.grd++;
        else if (r == 4) init_st.gcf++;
        else if (r == 5) init_st.pgcf++;
        else if (r == 6) init_st.trap++;
        else if (r == 7) init_st.bas++;
        continue;
      }
      Box8 c1, c2;
      if (!do_split(cur, sd, sv, c1, c2)) { init_st.open++; continue; }
      if (cert_fp) emit_tree_split(pre_b, cur, sd, sv, c1, c2);
      if (sd == 7) init_st.k_splits++; else init_st.x_splits++;
      nf.push_back(c1);
      nf.push_back(c2);
    }
    global_q.swap(nf);
  }

  std::mutex q_mtx;
  std::atomic<size_t> q_size_hint{global_q.size()};
  std::atomic<int> active_workers{0};
  std::atomic<uint64_t> a_sym{init_st.sym}, a_nat{init_st.nat}, a_dk{init_st.dk},
      a_grd{init_st.grd}, a_gcf{init_st.gcf}, a_pgcf{init_st.pgcf}, a_trap{init_st.trap},
      a_bas{init_st.bas}, a_ks{init_st.k_splits}, a_xs{init_st.x_splits},
      a_open{init_st.open}, a_maxd{0}, a_tot{init_st.total_leaves()};

  auto worker_fn = [&](int nthreads) {
    require_fe_upward();
    std::vector<Box8> st;
    st.reserve(512);
    Stats ls;
    uint64_t local_steps = 0;

    while (true) {
      bool got = false;
      {
        std::lock_guard<std::mutex> lk(q_mtx);
        if (!global_q.empty()) {
          st.push_back(global_q.back());
          global_q.pop_back();
          q_size_hint.store(global_q.size(), std::memory_order_relaxed);
          active_workers.fetch_add(1, std::memory_order_acq_rel);
          got = true;
        }
      }
      if (!got) {
        if (active_workers.load(std::memory_order_acquire) == 0 &&
            q_size_hint.load(std::memory_order_acquire) == 0) {
          std::lock_guard<std::mutex> lk(q_mtx);
          if (global_q.empty() && active_workers.load(std::memory_order_acquire) == 0) break;
        }
        continue;
      }

      while (!st.empty()) {
        if ((local_steps & 63) == 0 && st.size() >= 6 &&
            q_size_hint.load(std::memory_order_relaxed) < (size_t)(2 * nthreads)) {
          std::lock_guard<std::mutex> lk(q_mtx);
          size_t donate = st.size() / 2;
          for (size_t i = 0; i < donate; i++) global_q.push_back(st[i]);
          st.erase(st.begin(), st.begin() + donate);
          q_size_hint.store(global_q.size(), std::memory_order_relaxed);
        }

        Box8 cur = st.back();
        st.pop_back();
        local_steps++;
        if ((uint64_t)cur.depth > ls.max_depth) ls.max_depth = (uint64_t)cur.depth;

        Iv pre_b[7];
        if (cert_fp) for (int d = 0; d < 7; d++) pre_b[d] = cur.b[d];
        int sd = 0; double sv = 0.0; double margin = 1e300;
        int r = proc(cur, sd, sv, cert_fp ? &margin : nullptr);
        if (r >= 0) {
          if (cert_fp) emit_tree_leaf(pre_b, cur, r, margin);
          if (r == 0) ls.sym++;
          else if (r == 1) ls.nat++;
          else if (r == 2) ls.dk++;
          else if (r == 3) ls.grd++;
          else if (r == 4) ls.gcf++;
          else if (r == 5) ls.pgcf++;
          else if (r == 6) ls.trap++;
          else if (r == 7) ls.bas++;
          continue;
        }
        if (cur.depth >= 160 || a_tot.load(std::memory_order_relaxed) + ls.total_leaves() >= leaf_cap) {
          ls.open++;
          continue;
        }
        Box8 c1, c2;
        if (!do_split(cur, sd, sv, c1, c2)) {
          ls.open++;
          continue;
        }
        if (cert_fp) emit_tree_split(pre_b, cur, sd, sv, c1, c2);
        if (sd == 7) ls.k_splits++; else ls.x_splits++;
        st.push_back(c2);
        st.push_back(c1);

        if ((ls.total_leaves() & 8191) == 0 && ls.total_leaves() > 0) {
          a_tot.fetch_add(ls.total_leaves(), std::memory_order_relaxed);
          a_sym += ls.sym; a_nat += ls.nat; a_dk += ls.dk; a_grd += ls.grd;
          a_gcf += ls.gcf; a_pgcf += ls.pgcf; a_trap += ls.trap; a_bas += ls.bas;
          a_ks += ls.k_splits; a_xs += ls.x_splits; a_open += ls.open;
          uint64_t prev = a_maxd.load();
          while (ls.max_depth > prev && !a_maxd.compare_exchange_weak(prev, ls.max_depth)) {}
          ls = Stats{};
        }
      }
      active_workers.fetch_sub(1, std::memory_order_acq_rel);
    }

    a_tot += ls.total_leaves();
    a_sym += ls.sym; a_nat += ls.nat; a_dk += ls.dk; a_grd += ls.grd;
    a_gcf += ls.gcf; a_pgcf += ls.pgcf; a_trap += ls.trap; a_bas += ls.bas;
    a_ks += ls.k_splits; a_xs += ls.x_splits; a_open += ls.open;
    uint64_t prev = a_maxd.load();
    while (ls.max_depth > prev && !a_maxd.compare_exchange_weak(prev, ls.max_depth)) {}
  };

#ifdef _OPENMP
  #pragma omp parallel
  {
    worker_fn(omp_get_num_threads());
  }
#else
  int nthreads = (int)std::thread::hardware_concurrency();
  if (nthreads < 1) nthreads = 1;
  if (const char *env_nt = std::getenv("OMP_NUM_THREADS")) {
    int parsed = std::atoi(env_nt);
    if (parsed >= 1) nthreads = parsed;
  }
  std::vector<std::thread> pool;
  pool.reserve((size_t)nthreads);
  for (int tid = 0; tid < nthreads; tid++) pool.emplace_back(worker_fn, nthreads);
  for (auto &th : pool) th.join();
#endif

  if (cert_fp) {
    std::fclose(cert_fp);
    cert_fp = nullptr;
  }

  Stats res;
  res.sym = a_sym; res.nat = a_nat; res.dk = a_dk; res.grd = a_grd;
  res.gcf = a_gcf; res.pgcf = a_pgcf; res.trap = a_trap; res.bas = a_bas;
  res.k_splits = a_ks; res.x_splits = a_xs; res.open = a_open; res.max_depth = a_maxd;
  if (stats_out) *stats_out = res;

  if (1ULL + res.x_splits + res.k_splits != res.total_leaves() + res.open) {
    fprintf(stderr, "FATAL: Binary-tree accounting invariant violated: 1 + %llu + %llu != %llu + %llu\n",
            (unsigned long long)res.x_splits, (unsigned long long)res.k_splits,
            (unsigned long long)res.total_leaves(), (unsigned long long)res.open);
    return false;
  }

  double dt = now_sec() - t0;
  printf("RESULT [%.9f, %.9f]%s | OPEN=%llu | leaves=%llu (sym=%llu nat=%llu dk=%llu grd=%llu gcf=%llu pgcf=%llu trap=%llu bas=%llu) | splits(x=%llu, k=%llu) | maxd=%llu | %.2fs\n",
         s_lo, s_hi, disable_basin ? " [NO-BASIN]" : "",
         (unsigned long long)res.open,
         (unsigned long long)res.total_leaves(),
         (unsigned long long)res.sym, (unsigned long long)res.nat, (unsigned long long)res.dk,
         (unsigned long long)res.grd, (unsigned long long)res.gcf, (unsigned long long)res.pgcf,
         (unsigned long long)res.trap, (unsigned long long)res.bas,
         (unsigned long long)res.x_splits, (unsigned long long)res.k_splits,
         (unsigned long long)res.max_depth, dt);
  fflush(stdout);
  return res.open == 0;
}

int main(int argc, char **argv) {
  printf("Joint 8D v4 Continuous-s 5-Point Riesz Prover (FE_UPWARD, zero heuristic padding)\n");
  const char *cert_path = nullptr;
  std::vector<const char *> pos_args;
  for (int i = 1; i < argc; i++) {
    if (std::strcmp(argv[i], "--export-cert") == 0 && i + 1 < argc) {
      cert_path = argv[++i];
    } else {
      pos_args.push_back(argv[i]);
    }
  }
  if (pos_args.size() >= 2) {
    double s_lo = std::atof(pos_args[0]);
    double s_hi = std::atof(pos_args[1]);
    uint64_t cap = (pos_args.size() >= 3) ? std::strtoull(pos_args[2], nullptr, 10) : 200000000ULL;
    bool no_bas = (pos_args.size() >= 4 && std::atoi(pos_args[3]) != 0);
    bool ok = run_joint8d(s_lo, s_hi, cap, no_bas, nullptr, cert_path);
    return ok ? 0 : 1;
  }
  double s_schwartz = 15.0 + 25.0 / 512.0;
  bool ok = run_joint8d(s_schwartz, 16.0, 200000000ULL, false, nullptr, cert_path);
  return ok ? 0 : 1;
}
