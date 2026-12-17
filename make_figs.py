#!/usr/bin/env python3
"""Deterministic publication figure generator for the 5-point Riesz s-energy manuscript."""
from __future__ import annotations

import math
import pathlib
import numpy as np
from scipy.optimize import brentq
from scipy.special import lambertw
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from mpl_toolkits.axes_grid1.inset_locator import inset_axes

OUT_DIR = pathlib.Path(__file__).resolve().parent / "paper" / "figs"
PREVIEW_DIR = pathlib.Path(__file__).resolve().parent / "_fig_previews"

plt.rcParams.update({
    "font.family": "serif",
    "font.serif": ["DejaVu Serif", "STIXGeneral", "Times New Roman"],
    "mathtext.fontset": "stix",
    "font.size": 9.5,
    "axes.titlesize": 10.5,
    "axes.labelsize": 9.5,
    "xtick.labelsize": 8.5,
    "ytick.labelsize": 8.5,
    "legend.fontsize": 8.0,
    "axes.linewidth": 0.8,
    "pdf.fonttype": 42,
    "ps.fonttype": 42,
    "figure.dpi": 150,
})

NAVY = "#1b365d"
TEAL = "#00798c"
CRIMSON = "#b83a4b"
GOLD = "#d68c00"
SLATE = "#52606d"
LIGHT_BG = "#f7f9fb"
GREEN = "#2a7b4f"


def q_star(k: float) -> float:
    c = 2.0 + 2.0 ** (-k)
    return brentq(lambda q: (1.0 - q) ** (k + 1.0) - c * q, 1e-12, 1.0 - 1e-12, xtol=1e-15, rtol=1e-15)


def M_k(k: float, q: float) -> float:
    return 4.0 * (1.0 + 2.0 ** (-k - 1.0)) * (1.0 - q * q) ** (-k) + 4.0 * (1.0 + q) ** (-k)


def U_k(k: float) -> float:
    return M_k(k, q_star(k))


def F_tbp(k: float) -> float:
    return 2.0 ** (-k) + 6.0 + 3.0 * (2.0 / 3.0) ** k


def U0_k(k: float) -> float:
    return 4.0 + 2.0 * math.exp(-0.60) + (1.68 / k) * (1.0 + math.log(k / 0.84))


def U1_k(k: float) -> float:
    return 4.0 + 2.0 * (1.0 + 1.0 / k) ** (-k) + (4.0 / k) * (1.0 + math.log(k / 2.0))


def save_fig(fig: plt.Figure, name: str) -> None:
    OUT_DIR.mkdir(parents=True, exist_ok=True)
    PREVIEW_DIR.mkdir(parents=True, exist_ok=True)
    pdf_path = OUT_DIR / f"{name}.pdf"
    png_path = PREVIEW_DIR / f"{name}.png"
    fig.savefig(pdf_path, format="pdf", bbox_inches="tight", pad_inches=0.06,
                metadata={"CreationDate": None, "ModDate": None})
    fig.savefig(png_path, format="png", dpi=150, bbox_inches="tight", pad_inches=0.06)
    plt.close(fig)


def make_fig1() -> None:
    """Figure 1: Energy competition & verification partition of (0, infinity)."""
    fig = plt.figure(figsize=(11.2, 4.2))
    gs = fig.add_gridspec(1, 2, width_ratios=[1.10, 1.05], wspace=0.44)

    # Panel (a)
    ax = fig.add_subplot(gs[0])
    s_vals = np.linspace(12.0, 80.0, 400)
    k_vals = s_vals / 2.0
    u_vals = np.array([U_k(k) for k in k_vals])
    tbp_vals = np.array([F_tbp(k) for k in k_vals])

    ax.plot(s_vals, tbp_vals, color=CRIMSON, lw=2.0, ls="--", label=r"Triangular bipyramid $2^{s/2}E_s(\mathrm{TBP})$")
    ax.plot(s_vals, u_vals, color=NAVY, lw=2.2, label=r"Square pyramid $U(s/2) = 2^{s/2}E_s(\mathrm{FP}(q^*))$")
    ax.fill_between(s_vals, u_vals, tbp_vals, where=(tbp_vals >= u_vals),
                    color=TEAL, alpha=0.10, label=r"Square-pyramid advantage ($s > s^*$)")

    s_star = brentq(lambda s: F_tbp(s / 2.0) - U_k(s / 2.0), 15.0, 15.1, xtol=1e-13)
    s_sch = 15.0 + 25.0 / 512.0
    ax.axvline(s_star, color=SLATE, lw=0.9, ls=":")
    ax.axvline(40.0, color=GREEN, lw=1.2, ls="-.")
    ax.axhline(6.0, color=CRIMSON, lw=0.7, ls=":", alpha=0.5)
    ax.axhline(4.0, color=NAVY, lw=0.7, ls=":", alpha=0.5)

    ax.scatter([s_sch, 40.0], [U_k(s_sch / 2.0), U_k(20.0)], color=[GOLD, GREEN], s=34, zorder=5)
    ax.annotate(r"$s^* \approx 15.048$", xy=(s_star, U_k(s_star / 2.0)), xytext=(18.5, 6.26),
                fontsize=8.0, color=SLATE,
                arrowprops=dict(arrowstyle="->", color=SLATE, lw=0.8))
    ax.annotate(r"$s = 40$ (analytic + Lean)", xy=(40.0, U_k(20.0)), xytext=(43.5, 4.78),
                fontsize=8.0, color=GREEN,
                arrowprops=dict(arrowstyle="->", color=GREEN, lw=0.85))
    ax.text(37.5, 6.07, r"$\to 6$", color=CRIMSON, fontsize=8.0, ha="right")
    ax.text(78.5, 4.08, r"$\to 4$", color=NAVY, fontsize=8.0, ha="right")

    ax.set_xlim(12, 80)
    ax.set_ylim(3.9, 6.65)
    ax.set_xlabel(r"Riesz exponent $s$")
    ax.set_ylabel(r"Normalized energy $2^{s/2} E_s(P)$")
    ax.set_title(r"(a) Normalized Energy Competition Across $s \in [12, 80]$")
    ax.grid(True, alpha=0.25, lw=0.5)
    ax.legend(loc="lower left", frameon=True, facecolor="white", framealpha=0.94, edgecolor="#d0d7de")

    axins = inset_axes(ax, width="43%", height="34%", loc="upper right", borderpad=1.7)
    sz = np.linspace(14.95, 16.08, 200)
    gap_pct = 100.0 * np.array([(F_tbp(s / 2.0) - U_k(s / 2.0)) / U_k(s / 2.0) for s in sz])
    axins.axhline(0.0, color="black", lw=0.7)
    axins.plot(sz, gap_pct, color=NAVY, lw=1.6)
    axins.axvline(s_star, color=SLATE, lw=0.8, ls=":")
    axins.axvline(s_sch, color=GOLD, lw=1.0, ls="--")
    axins.set_xlim(14.95, 16.08)
    axins.set_ylim(-0.08, 0.49)
    axins.set_title(r"Rel. gap $(\mathrm{TBP}-\mathrm{FP})/\mathrm{FP}$ (%)", fontsize=6.9, pad=3.0)
    axins.tick_params(labelsize=6.8)
    axins.text(15.08, 0.34, r"$15+\frac{25}{512}$", fontsize=6.7, color=GOLD)
    axins.grid(True, alpha=0.25, lw=0.4)

    # Panel (b): Verification Partition of (0, infinity)
    ax2 = fig.add_subplot(gs[1])
    ax2.set_xscale("log")
    ax2.set_xlim(0.5, 750.0)
    ax2.set_ylim(0.0, 4.75)

    # Row 3.8: Schwartz
    ax2.barh(3.8, s_star - 0.55, left=0.55, height=0.55, color=CRIMSON, alpha=0.86, edgecolor="#1f2933", lw=0.7)
    ax2.text(math.sqrt(0.55 * s_star), 3.88, r"$\mathrm{TBP}$ unique", ha="center", va="center",
             color="white", fontsize=7.8, fontweight="bold")
    ax2.text(math.sqrt(0.55 * s_star), 3.66, r"$(0, s^*)$", ha="center", va="center", color="white", fontsize=6.9)
    ax2.barh(3.8, s_sch - s_star, left=s_star, height=0.55, color=GOLD, alpha=0.95, edgecolor="#1f2933", lw=0.6)
    ax2.annotate(r"Schwartz: $(s^*, 15+\frac{25}{512})$" + "\n" + r"($s^*$ tie: TBP & FP)",
                 xy=(math.sqrt(s_star * s_sch), 4.10), xytext=(3.6, 4.44),
                 fontsize=7.2, color="#7a5200", ha="center",
                 arrowprops=dict(arrowstyle="->", color="#7a5200", lw=0.8))

    # Row 2.7: Layer 2 Joint 8D FE_UPWARD [15+25/512, 40] + [40, 60] overlap
    ax2.barh(2.7, 40.0 - s_sch, left=s_sch, height=0.55, color=TEAL, alpha=0.88, edgecolor="#1f2933", lw=0.7)
    ax2.text(math.sqrt(s_sch * 40.0), 2.78, "Joint 8D", ha="center", va="center",
             color="white", fontsize=7.3, fontweight="bold")
    ax2.text(math.sqrt(s_sch * 40.0), 2.57, r"$[15\frac{25}{512},40]$", ha="center", va="center",
             color="white", fontsize=6.3)
    ax2.barh(2.7, 60.0 - 40.0, left=40.0, height=0.55, color=TEAL, alpha=0.28,
             edgecolor=TEAL, lw=0.9, hatch="///")
    ax2.annotate("Overlap\n[40, 60]", xy=(math.sqrt(40.0 * 60.0), 2.98), xytext=(125.0, 2.7),
                 ha="center", va="center", color=NAVY, fontsize=7.0, fontweight="bold",
                 arrowprops=dict(arrowstyle="->", color=TEAL, lw=0.85))

    # Row 1.6: Layer 1 Analytic + Lean [40, infinity)
    ax2.barh(1.6, 460.0 - 40.0, left=40.0, height=0.55, color=GREEN, alpha=0.88, edgecolor="#1f2933", lw=0.7)
    ax2.text(math.sqrt(40.0 * 460.0), 1.69, r"Thm. 1.1: $[40, \infty)$", ha="center", va="center",
             color="white", fontsize=7.6, fontweight="bold")
    ax2.text(math.sqrt(40.0 * 460.0), 1.47, "Analytic + Lean 4", ha="center", va="center",
             color="white", fontsize=6.6)
    ax2.annotate("", xy=(700.0, 1.6), xytext=(460.0, 1.6),
                 arrowprops=dict(arrowstyle="-|>", color=GREEN, lw=2.0))

    # Row 0.55: Supporting Lean inner tube (Prop. 6.3)
    ax2.barh(0.55, 16.0 - s_sch, left=s_sch, height=0.34, color=NAVY, alpha=0.88, edgecolor="#1f2933", lw=0.6)
    ax2.annotate(r"Supporting Lean $2^{-16}$-ball tube" + "\n" + r"$[15+\frac{25}{512}, 16]$ (Prop. 6.3)",
                 xy=(16.2, 0.55), xytext=(28.0, 0.55), fontsize=7.0, color=NAVY, va="center",
                 arrowprops=dict(arrowstyle="->", color=NAVY, lw=0.85))

    for xv in [s_sch, 40.0, 60.0]:
        ax2.axvline(xv, color="#9aa5b1", lw=0.7, ls="--", zorder=0)

    ax2.set_yticks([0.55, 1.6, 2.7, 3.8])
    ax2.set_yticklabels(["Lean Local Tube\n(Prop. 6.3)", "Analytic + Lean\n(Thm. 1.1)", "FE_UPWARD C++\n(Thm. 1.2)", "External Preprint\n(Schwartz)"])
    ax2.set_xlabel(r"Riesz exponent $s$ (log scale)")
    ax2.set_title(r"(b) Partition of $(0, \infty)$ by Verification Layer")
    ax2.set_xticks([1, 5, 15.05, 40, 100, 200, 600])
    ax2.set_xticklabels(["1", "5", r"$15.05$", "40", "100", "200", r"$\to\infty$"])
    ax2.spines["top"].set_visible(False)
    ax2.spines["right"].set_visible(False)

    save_fig(fig, "fig1_phase_diagram")


def make_fig2() -> None:
    """Figure 2: Two-pair coordinate geometry and tilt-vs-imbalance dominance."""
    fig = plt.figure(figsize=(10.8, 4.2))
    gs = fig.add_gridspec(1, 2, width_ratios=[1.0, 1.15], wspace=0.26)

    # Panel (a)
    ax = fig.add_subplot(gs[0])
    ax.set_aspect("equal")
    ax.set_xlim(-1.46, 1.50)
    ax.set_ylim(-1.40, 1.40)
    ax.axis("off")

    theta = np.linspace(0, 2 * np.pi, 300)
    ax.plot(np.cos(theta), np.sin(theta), color="#9aa5b1", lw=1.1)
    ax.plot(np.cos(theta), 0.28 * np.sin(theta), color="#cbd2d9", lw=0.9, ls="--")

    ax.annotate("", xy=(0.0, 1.24), xytext=(0.0, -1.12),
                arrowprops=dict(arrowstyle="<->", color=SLATE, lw=0.9, ls=":"))
    ax.text(0.07, 1.17, r"$-\mathbf{w}$", color=SLATE, fontsize=8.5)
    ax.text(0.07, -1.14, r"$+\mathbf{w}$ (base side)", color=SLATE, fontsize=8.0)

    N_pt = (-0.22, 0.975)
    ax.scatter([N_pt[0]], [N_pt[1]], color=CRIMSON, s=60, zorder=6)
    ax.text(N_pt[0] - 0.14, N_pt[1] + 0.13, r"$N$ (apex)", color=CRIMSON, fontsize=8.6, fontweight="bold", ha="center")
    ax.text(-1.12, 0.72, r"$-N\cdot \mathbf{w} > 0.90$", color=CRIMSON, fontsize=7.6)

    c_pt = (0.16, -0.22)
    A_p = (-0.82, -0.29)
    A_m = (1.14, -0.15)
    ax.plot([A_p[0], A_m[0]], [A_p[1], A_m[1]], color=NAVY, lw=1.8, zorder=4)
    ax.scatter([A_p[0], A_m[0]], [A_p[1], A_m[1]], color=NAVY, s=48, zorder=5)
    ax.scatter([c_pt[0]], [c_pt[1]], color=NAVY, marker="s", s=34, zorder=6)
    ax.annotate("", xy=c_pt, xytext=(0.0, 0.0),
                arrowprops=dict(arrowstyle="->", color=NAVY, lw=1.2))
    ax.text(A_p[0] - 0.24, A_p[1] - 0.02, r"$A_-$", color=NAVY, fontsize=8.8, fontweight="bold")
    ax.text(A_m[0] + 0.05, A_m[1] - 0.02, r"$A_+$", color=NAVY, fontsize=8.8, fontweight="bold")
    ax.text(c_pt[0] + 0.08, c_pt[1] - 0.17, r"$c\,(|c|=t)$", color=NAVY, fontsize=7.8)

    b_pt = (-0.18, -0.37)
    B_p = (-0.54, -0.62)
    B_m = (0.18, -0.12)
    ax.plot([B_p[0], B_m[0]], [B_p[1], B_m[1]], color=TEAL, lw=1.8, zorder=4)
    ax.scatter([B_p[0], B_m[0]], [B_p[1], B_m[1]], color=TEAL, s=48, zorder=5)
    ax.scatter([b_pt[0]], [b_pt[1]], color=TEAL, marker="s", s=34, zorder=6)
    ax.annotate("", xy=b_pt, xytext=(0.0, 0.0),
                arrowprops=dict(arrowstyle="->", color=TEAL, lw=1.2))
    ax.text(B_p[0] - 0.24, B_p[1] - 0.07, r"$B_-$", color=TEAL, fontsize=8.8, fontweight="bold")
    ax.text(B_m[0] + 0.06, B_m[1] + 0.07, r"$B_+$", color=TEAL, fontsize=8.8, fontweight="bold")
    ax.text(-0.78, -0.82, r"$b\,(|b|=D)$", color=TEAL, fontsize=7.8)
    ax.annotate("", xy=(b_pt[0] - 0.03, b_pt[1] - 0.05), xytext=(-0.48, -0.74),
                arrowprops=dict(arrowstyle="->", color=TEAL, lw=0.75))

    for pa in [A_p, A_m]:
        for pb in [B_p, B_m]:
            ax.plot([pa[0], pb[0]], [pa[1], pb[1]], color=GOLD, lw=0.75, ls=":", alpha=0.75, zorder=2)

    ax.text(0.0, -1.32,
            r"$c = C \mathbf{w} + X E_c,\;\; b = B \mathbf{w} + Y E_b,\;\; \rho = \mathbf{u}\!\cdot\! \mathbf{v},\;\; C,B > 0$",
            ha="center", va="center", fontsize=7.7,
            bbox=dict(boxstyle="round,pad=0.3", facecolor=LIGHT_BG, edgecolor="#cbd2d9", lw=0.7))
    ax.set_title("(a) Two-Pair Coordinate Decomposition on $S^2$", pad=6)

    # Panel (b)
    ax2 = fig.add_subplot(gs[1])
    x = np.linspace(0.0, 1.0, 300)
    gain_exact = np.log(np.cosh(0.97 * x / 1.00025))
    gain_quad = 0.405 * x * x
    loss_bound = 0.37 * x * x

    ax2.plot(x, gain_exact, color=NAVY, lw=2.2, label=r"Imbalance penalty $\log\cosh\!\left(\frac{0.97\,x}{1.00025}\right)$")
    ax2.plot(x, gain_quad, color=TEAL, lw=1.5, ls="--", label=r"Certified lower bound $0.405\,x^2$")
    ax2.plot(x, loss_bound, color=CRIMSON, lw=1.9, ls="-.", label=r"Max tilt loss $< 0.37\,x^2$ ($k \geq 20$)")
    ax2.fill_between(x, loss_bound, gain_quad, color=GREEN, alpha=0.14, label=r"Uniform surplus $\geq 0.035\,x^2$")

    ax2.annotate(r"$\mathcal{E}_{\mathrm{cross}} \geq 4(1-tD)^{-k} e^{0.035\,x^2}$",
                 xy=(0.89, 0.388 * 0.89 * 0.89), xytext=(0.06, 0.28),
                 fontsize=8.0, color=GREEN,
                 bbox=dict(boxstyle="round,pad=0.25", facecolor="white", edgecolor=GREEN, lw=0.7),
                 arrowprops=dict(arrowstyle="->", color=GREEN, lw=0.9))

    ax2.set_xlim(0.0, 1.0)
    ax2.set_ylim(0.0, 0.47)
    ax2.set_xlabel(r"Scaled off-normal tilt $x = k\tau = k\max(|X|, |Y|) \in [0, 1)$")
    ax2.set_ylabel(r"Log-energy ratio contribution")
    ax2.set_title(r"(b) Uniform Quantitative Tilt Dominance ($s \geq 40$)")
    ax2.grid(True, alpha=0.25, lw=0.5)
    ax2.legend(loc="upper left", frameon=True, facecolor="white", framealpha=0.94, edgecolor="#d0d7de", fontsize=7.5)

    axins = ax2.inset_axes([0.52, 0.14, 0.44, 0.35])
    axins.set_facecolor("white")
    u = np.linspace(-0.5, 0.5, 200)
    for k_val, col in [(20.0, NAVY), (40.0, TEAL), (100.0, GOLD)]:
        r = q_star(k_val)
        t = r * np.exp(-u)
        D = r * np.exp(u)
        G_val = (4.0 * (1.0 - t * D) ** (-k_val)
                 + (2.0 * (1.0 - t * t)) ** (-k_val) + (2.0 * (1.0 - D * D)) ** (-k_val)
                 + 2.0 * (1.0 + t) ** (-k_val) + 2.0 * (1.0 + D) ** (-k_val))
        diff = G_val - M_k(k_val, r)
        axins.plot(u, diff, color=col, lw=1.35, label=f"$k={int(k_val)}$")
    axins.set_xlim(-0.5, 0.5)
    axins.set_ylim(-0.005, 0.145)
    axins.set_xlabel(r"$\frac{1}{2}\log(D/t)$", fontsize=6.6, labelpad=1)
    axins.set_title(r"$G_k(t,D) - M_k(\sqrt{tD}) \geq 0$", fontsize=6.9, pad=2,
                    bbox=dict(boxstyle="square,pad=0.1", facecolor="white", edgecolor="none", alpha=0.9))
    axins.tick_params(labelsize=6.4)
    axins.legend(fontsize=6.1, loc="upper center", frameon=False, ncol=3, columnspacing=0.5, handlelength=0.9)
    axins.grid(True, alpha=0.25, lw=0.4)

    save_fig(fig, "fig2_two_pair_symmetrization")


def make_fig3() -> None:
    """Figure 3: Optimal square-pyramid height q*(k) and analytic upper envelopes U(k) < U1(k) < U0(k)."""
    fig = plt.figure(figsize=(10.6, 4.0))
    gs = fig.add_gridspec(1, 2, wspace=0.26)

    # Panel (a)
    ax = fig.add_subplot(gs[0])
    s_grid = np.linspace(15.0 + 25.0 / 512.0, 200.0, 400)
    k_grid = s_grid / 2.0
    qs = np.array([q_star(k) for k in k_grid])
    trial = 1.7 / k_grid
    lambert_asym = np.real(lambertw(k_grid / 2.0)) / k_grid

    ax.plot(s_grid, qs, color=NAVY, lw=2.2, label=r"Exact equilibrium $q^*(s/2)$")
    ax.plot(s_grid, lambert_asym, color=TEAL, lw=1.5, ls="--", label=r"Leading asymptotic $W(k/2)/k$")
    ax.plot(s_grid[s_grid >= 40.0], trial[s_grid >= 40.0], color=GOLD, lw=1.6, ls="-.",
            label=r"Trial height $1.7 / k$ ($s \geq 40$)")

    pts_s = [15.0 + 25.0 / 512.0, 16.0, 40.0, 100.0, 200.0]
    pts_q = [q_star(s / 2.0) for s in pts_s]
    ax.scatter(pts_s, pts_q, color=CRIMSON, s=26, zorder=5)
    ax.annotate(r"$s=16$: $0.1351$", xy=(16.0, q_star(8.0)), xytext=(32.0, 0.138),
                fontsize=7.8, color=NAVY, arrowprops=dict(arrowstyle="->", color=NAVY, lw=0.75))
    ax.annotate(r"$s=40$: $0.0823$", xy=(40.0, q_star(20.0)), xytext=(60.0, 0.098),
                fontsize=7.8, color=NAVY, arrowprops=dict(arrowstyle="->", color=NAVY, lw=0.75))
    ax.annotate(r"$s=200$: $0.0281$", xy=(200.0, q_star(100.0)), xytext=(132.0, 0.048),
                fontsize=7.8, color=NAVY, arrowprops=dict(arrowstyle="->", color=NAVY, lw=0.75))

    ax.set_xlim(12, 205)
    ax.set_ylim(0.015, 0.156)
    ax.set_xlabel(r"Riesz exponent $s = 2k$")
    ax.set_ylabel(r"Optimal square-pyramid depth $q^*(k)$")
    ax.set_title(r"(a) Equilibrium Square-Pyramid Depth $q^*(s/2)$")
    ax.grid(True, alpha=0.25, lw=0.5)
    ax.legend(loc="upper right", frameon=True, facecolor="white", framealpha=0.94, edgecolor="#d0d7de")

    # Panel (b)
    ax2 = fig.add_subplot(gs[1])
    k2 = np.linspace(20.0, 100.0, 300)
    u2 = np.array([U_k(k) for k in k2])
    u1 = np.array([U1_k(k) for k in k2])
    u0 = np.array([U0_k(k) for k in k2])

    ax2.plot(2.0 * k2, u0, color=CRIMSON, lw=1.7, ls="-.", label=r"$\mathcal{U}_0(k)$ (used for $kt > 0.60$)")
    ax2.plot(2.0 * k2, u1, color=GOLD, lw=1.8, ls="--", label=r"$\mathcal{U}_1(k)$ (used for $kt > 1$)")
    ax2.plot(2.0 * k2, u2, color=NAVY, lw=2.2, label=r"$U(k) = M_k(q^*(k))$ (strictly decreasing)")
    ax2.axhline(5.41, color=SLATE, lw=0.9, ls=":", label=r"Constant ceiling $5.41$")
    ax2.fill_between(2.0 * k2, u2, u1, color=GOLD, alpha=0.12)

    ax2.set_xlim(38, 202)
    ax2.set_ylim(4.50, 5.52)
    ax2.set_xlabel(r"Riesz exponent $s = 2k \in [40, 200]$")
    ax2.set_ylabel(r"Normalized energy")
    ax2.set_title(r"(b) Analytic Upper Envelopes $U(k) < \mathcal{U}_1(k) < \mathcal{U}_0(k)$")
    ax2.grid(True, alpha=0.25, lw=0.5)
    ax2.legend(loc="lower left", frameon=True, facecolor="white", framealpha=0.94, edgecolor="#d0d7de", fontsize=7.5)

    axins = inset_axes(ax2, width="46%", height="42%", loc="upper right", borderpad=1.0)
    ks = np.linspace(20.0, 24.0, 120)
    axins.plot(2.0 * ks, [U0_k(k) for k in ks], color=CRIMSON, lw=1.4, ls="-.")
    axins.plot(2.0 * ks, [U1_k(k) for k in ks], color=GOLD, lw=1.5, ls="--")
    axins.plot(2.0 * ks, [U_k(k) for k in ks], color=NAVY, lw=1.8)
    axins.axhline(5.41, color=SLATE, lw=0.8, ls=":")
    axins.scatter([40.0], [M_k(20.0, 17.0 / 200.0)], color=GREEN, s=22, zorder=6)
    axins.annotate(r"$M_{20}(\frac{17}{200})=5.4067$", xy=(40.0, M_k(20.0, 17.0 / 200.0)),
                   xytext=(41.4, 5.315), fontsize=6.6, color=GREEN,
                   arrowprops=dict(arrowstyle="->", color=GREEN, lw=0.7))
    axins.set_xlim(39.6, 48.0)
    axins.set_ylim(5.28, 5.465)
    axins.set_title(r"Boundary zoom near $s = 40$", fontsize=7.2, pad=2)
    axins.tick_params(labelsize=6.8)
    axins.grid(True, alpha=0.25, lw=0.4)

    save_fig(fig, "fig3_pyramid_envelopes")


def make_fig4() -> None:
    """Figure 4: Joint 8D B&B leaf density & elimination-rule breakdown across [15+25/512, 200]."""
    fig = plt.figure(figsize=(10.6, 4.0))
    gs = fig.add_gridspec(1, 2, width_ratios=[1.22, 0.98], wspace=0.34)

    # Panel (a): Leaf density and k-split share across all 9 segments
    ax = fig.add_subplot(gs[0])
    segs = [
        (r"$[15\frac{25}{512},16]$", 16.0 - (15.0 + 25.0 / 512.0), 7_011_756, 385_056, False),
        ("[16,17]", 1.0, 6_964_926, 390_539, False),
        ("[17,18]", 1.0, 6_961_838, 394_465, False),
        ("[18,20]", 2.0, 10_421_115, 970_679, False),
        ("[20,24]", 4.0, 19_443_102, 3_074_036, False),
        ("[24,30]", 6.0, 34_303_353, 6_372_187, False),
        ("[30,40]", 10.0, 51_212_892, 9_199_910, False),
        ("[40,50]", 10.0, 24_289_818, 2_288_346, True),
        ("[50,60]", 10.0, 21_708_852, 1_068_364, True),
    ]
    idx = np.arange(len(segs))
    labels = [s[0] for s in segs]
    tot_m = np.array([s[2] / 1e6 for s in segs])
    ksplit_m = np.array([s[3] / 1e6 for s in segs])
    density_m = np.array([(s[2] / s[1]) / 1e6 for s in segs])
    colors = [NAVY if not s[4] else TEAL for s in segs]

    ax.bar(idx, density_m, color=colors, alpha=0.85, edgecolor="#1f2933", lw=0.6)
    ax.axvline(6.5, color=GREEN, lw=1.2, ls="--")
    ax.text(2.9, 8.2, r"Bridge $[15+\frac{25}{512}, 40]$" + "\n(136.3M leaves)",
            ha="center", va="center", fontsize=7.3, color=NAVY,
            bbox=dict(boxstyle="round,pad=0.24", facecolor=LIGHT_BG, edgecolor=NAVY, lw=0.6))
    ax.text(7.55, 8.2, "Overlap\n$[40, 60]$\n(46.0M)",
            ha="center", va="center", fontsize=6.9, color=TEAL,
            bbox=dict(boxstyle="round,pad=0.22", facecolor=LIGHT_BG, edgecolor=TEAL, lw=0.6))

    ax_r = ax.twinx()
    k_pct = 100.0 * ksplit_m / tot_m
    ax_r.plot(idx, k_pct, color=CRIMSON, marker="o", ms=4.2, lw=1.5, label=r"$k$-split fraction (%)")
    ax_r.set_ylabel(r"$k$-split share of internal nodes (%)", color=CRIMSON)
    ax_r.tick_params(axis="y", colors=CRIMSON)
    ax_r.set_ylim(0, 26)

    ax.set_xticks(idx)
    ax.set_xticklabels(labels, rotation=38, ha="right", fontsize=7.4)
    ax.set_ylabel(r"Leaf density (millions of leaves / unit $s$)")
    ax.set_ylim(0, 9.4)
    ax.set_title(r"(a) Joint 8D B&B Leaf Density Across All 9 Segments")
    ax.grid(True, axis="y", alpha=0.25, lw=0.5)

    # Panel (b): Elimination-rule breakdown across the 7 bridge segments
    ax2 = fig.add_subplot(gs[1])
    b_labels = [r"$[15\frac{25}{512},16]$", "[16,17]", "[17,18]", "[18,20]", "[20,24]", "[24,30]", "[30,40]"]
    # Exact counts from archived bridge logs: (sym, nat+dk, grd, gcf+pgcf, trap, bas)
    rule_data = np.array([
        [989_105,   383_100 + 16,      1_644_316, 1_820_729 + 207_533, 1_966_246, 711],
        [982_913,   402_412 + 22,      1_662_641, 1_824_549 + 164_393, 1_927_563, 433],
        [937_824,   406_339 + 21,      1_533_486, 1_935_467 + 168_980, 1_979_519, 202],
        [1_381_502, 539_394 + 66,      2_415_983, 2_991_674 + 246_183, 2_846_057, 256],
        [2_219_513, 907_501 + 375,     4_889_292, 6_095_590 + 449_424, 4_881_110, 297],
        [3_231_382, 1_349_971+184_614, 7_501_032, 10_582_228+583_913, 10_869_994, 219],
        [4_920_033, 2_343_870+968_687, 13_189_214,11_655_894+692_548, 17_442_420, 226],
    ], dtype=float)
    pct = 100.0 * rule_data / rule_data.sum(axis=1, keepdims=True)
    x2 = np.arange(len(b_labels))
    names = ["TRAP", "GCF1 + PGCF", "GRD", "NAT + DK", "SYM"]
    # Plot in order: TRAP, GCF1+PGCF, GRD, NAT+DK, SYM (bas is <0.02%, absorbed in caption)
    order = [4, 3, 2, 1, 0]
    cols = [NAVY, TEAL, GOLD, CRIMSON, SLATE]
    bottom = np.zeros(len(b_labels))
    for col_idx, name, col in zip(order, names, cols):
        ax2.bar(x2, pct[:, col_idx], bottom=bottom, width=0.62, color=col, alpha=0.88,
                edgecolor="white", lw=0.4, label=name)
        bottom += pct[:, col_idx]

    ax2.set_xticks(x2)
    ax2.set_xticklabels(b_labels, rotation=38, ha="right", fontsize=7.4)
    ax2.set_ylabel("Share of terminal leaves (%)")
    ax2.set_ylim(0, 103)
    ax2.set_title(r"(b) Bridge Elimination Rules ($[15+\frac{25}{512}, 40]$)")
    ax2.legend(loc="upper center", bbox_to_anchor=(0.5, -0.24), ncol=3, frameon=False, fontsize=7.4)
    ax2.grid(True, axis="y", alpha=0.22, lw=0.5)
    ax2.spines["top"].set_visible(False)
    ax2.spines["right"].set_visible(False)

    save_fig(fig, "fig4_joint8d_and_kernel_scaling")


def main() -> None:
    make_fig1()
    make_fig2()
    make_fig3()
    make_fig4()
    print(f"Generated 4 figures in {OUT_DIR}")


if __name__ == "__main__":
    main()
