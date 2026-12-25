#!/usr/bin/env python3
"""Generate publication-grade vector PDF figures (and hero.png) for draft3."""

from __future__ import annotations

import json
import math
import pathlib

import matplotlib
matplotlib.use("Agg")
import matplotlib.patches as mpatches
import matplotlib.pyplot as plt
import numpy as np


HERE = pathlib.Path(__file__).resolve().parent
PAPER_DIR = HERE.parent
INPUTS_DIR = PAPER_DIR / "inputs"

NAVY = "#1B4F72"
DARK_NAVY = "#163A54"
GOLD = "#C88A12"
AMBER_BG = "#FDF6E7"
GREEN = "#1E6B45"
GREEN_BG = "#EAF5EF"
RED = "#A62626"
RED_BG = "#FBEAEA"
TEAL = "#1F7A7A"
TINT = "#EDF3F7"
RULE = "#9EB5C5"
MUTED = "#4A5568"
INK = "#1A1A1A"


def configure_style() -> None:
    plt.rcParams.update({
        "font.family": "sans-serif",
        "font.sans-serif": ["DejaVu Sans", "Helvetica", "Arial"],
        "mathtext.fontset": "dejavusans",
        "axes.edgecolor": MUTED,
        "axes.linewidth": 0.8,
        "axes.labelcolor": INK,
        "xtick.color": INK,
        "ytick.color": INK,
        "text.color": INK,
        "grid.color": "#D7E0E8",
        "grid.linewidth": 0.6,
        "grid.linestyle": "--",
        "savefig.facecolor": "white",
        "figure.facecolor": "white",
        "pdf.fonttype": 42,
        "ps.fonttype": 42,
    })


def load_cert_data() -> tuple[np.ndarray, np.ndarray, np.ndarray, float, float, float]:
    cert = json.loads((INPUTS_DIR / "icosahedral_bloch_sos_cert.json").read_text(encoding="utf-8"))
    u_vecs = np.array([[n / d for n, d in coord] for coord in cert["bloch_rational_vectors"]], dtype=float)
    q3_num, q3_den = cert["Q3_rat"]
    b2_num, b2_den = cert["B2_rat"]
    q3_val = q3_num / q3_den
    b2_val = b2_num / b2_den
    ratio_val = q3_val / b2_val

    q_orbs = np.array([n / d for n, d in cert["sos_q_orbits"]], dtype=float)
    e_p2o = np.array(cert["even_p2o"], dtype=int)
    o_p2o = np.array(cert["odd_p2o"], dtype=int)
    ne_o = int(np.max(e_p2o)) + 1
    qe = q_orbs[e_p2o]
    qo = q_orbs[ne_o + o_p2o]
    return u_vecs, qe, qo, q3_val, b2_val, ratio_val


def make_hero(u_vecs: np.ndarray, q3_val: float, b2_val: float, ratio_val: float) -> None:
    fig = plt.figure(figsize=(7.60, 1.78))
    gs = fig.add_gridspec(1, 3, width_ratios=[1.05, 1.25, 1.15], wspace=0.25,
                          left=0.015, right=0.985, top=0.86, bottom=0.21)

    # Panel A: Orthographic Bloch Sphere vs Equatorial Real-Pauli Circle
    ax0 = fig.add_subplot(gs[0, 0])
    ax0.set_aspect("equal")
    ax0.set_xlim(-1.34, 1.34)
    ax0.set_ylim(-1.42, 1.22)
    ax0.axis("off")
    ax0.set_title("A. Bloch $S^2$ vs. Equatorial $S^1$", fontsize=8.6, fontweight="bold", color=DARK_NAVY, pad=4)

    # Outer sphere boundary & subtle fill
    sphere = mpatches.Circle((0, 0), 1.0, facecolor=TINT, edgecolor=RULE, linewidth=1.0, zorder=1)
    ax0.add_patch(sphere)

    # True orthonormal 3D orthographic projection (viewing slightly off +x so y=0 plane S^1 is crisp)
    phi_cam = np.deg2rad(22.0)
    el_cam = np.deg2rad(16.0)
    e_x = np.array([-np.sin(phi_cam), np.cos(phi_cam), 0.0])
    k_cam = np.array([np.cos(el_cam) * np.cos(phi_cam), np.cos(el_cam) * np.sin(phi_cam), np.sin(el_cam)])
    e_y = np.cross(k_cam, e_x)

    def proj(v):
        vv = np.asarray(v, dtype=float)
        return float(np.dot(vv, e_x)), float(np.dot(vv, e_y))

    def depth(v):
        return float(np.dot(np.asarray(v, dtype=float), k_cam))

    # Equatorial S^1 (u_1 = y = 0) traced through the exact same orthographic projection
    phi = np.linspace(0, 2 * np.pi, 360)
    circle_pts = np.column_stack([np.cos(phi), np.zeros_like(phi), np.sin(phi)])
    cx = circle_pts @ e_x
    cy = circle_pts @ e_y
    cz = circle_pts @ k_cam
    ax0.fill(cx, cy, color=TEAL, alpha=0.09, zorder=1)
    front = cz >= 0
    ax0.plot(np.where(front, np.nan, cx), np.where(front, np.nan, cy),
             color=TEAL, lw=1.0, ls="--", alpha=0.55, zorder=2)
    ax0.plot(np.where(front, cx, np.nan), np.where(front, cy, np.nan),
             color=TEAL, lw=1.55, ls="-", zorder=2)

    for u in u_vecs:
        xp, yp = proj(u)
        xm, ym = proj(-u)
        ax0.plot([xm, xp], [ym, yp], color=NAVY, lw=0.65, alpha=0.35, zorder=3)
        ax0.scatter([xp], [yp], s=26, color=NAVY, edgecolor="white", linewidth=0.5, zorder=5)
        ax0.scatter([xm], [ym], s=14, color=NAVY, alpha=0.45, zorder=4)
    # Highlight u_0 = (0,0,1) and u_1 (both with q_1 = 0, visibly on projected S^1)
    x0, y0 = proj(u_vecs[0])
    x1, y1 = proj(u_vecs[1])
    ax0.scatter([x0, x1], [y0, y1], s=34, color=GOLD, edgecolor=DARK_NAVY, linewidth=0.6, zorder=6)
    ax0.text(x0 + 0.11, y0 - 0.05, r"$u_0$", fontsize=7.5, color=DARK_NAVY, fontweight="bold")
    ax0.text(x1 - 0.28, y1 + 0.06, r"$u_1$", fontsize=7.5, color=DARK_NAVY, fontweight="bold",
             bbox=dict(boxstyle="round,pad=0.06", facecolor=TINT, edgecolor="none", alpha=0.8))
    ax0.text(0.0, -1.32, r"Real Pauli $S^1$ ($u_1=0$)", fontsize=7.4, color=TEAL, fontweight="bold", ha="center", va="center")
    ax0.text(-1.35, 1.02, r"$u^{\mathrm{wit}}\!\in\!\mathbb{Q}^3$", fontsize=7.4, color=NAVY, fontweight="bold")

    # Panel B: Certified 3-Tier Bounds on M_{5,2} = 5S + 2I_6
    ax1 = fig.add_subplot(gs[0, 1])
    ax1.set_title(r"B. Certified $5S + 2I_6$ Bounds", fontsize=8.3, fontweight="bold", color=DARK_NAVY, pad=5)
    tsir = 30 * math.sqrt(5) + 12
    labels = ["Classical\nLHV", "Planar\nSOS $B_2$", "Rational\n$Q_{3,\\mathbb{Q}}$", "Tsirelson\n$d\\geq 3$"]
    vals = [62.0, b2_val, q3_val, tsir]
    colors = [RED, TEAL, GOLD, NAVY]
    y_pos = np.arange(len(labels))
    bars = ax1.barh(y_pos, vals, height=0.58, color=colors, edgecolor=DARK_NAVY, linewidth=0.5, alpha=0.90)
    ax1.set_yticks(y_pos)
    ax1.set_yticklabels(labels, fontsize=7.0)
    ax1.set_xlim(52, 92.8)
    ax1.set_xlabel("Bell correlation value", fontsize=7.4, labelpad=2)
    ax1.tick_params(axis="x", labelsize=7.0)
    ax1.grid(axis="x", alpha=0.6)
    ax1.spines["top"].set_visible(False)
    ax1.spines["right"].set_visible(False)
    val_strs = ["62", f"{b2_val:.5f}", rf"$\approx${q3_val:.6f}", rf"$\approx${tsir:.6f}"]
    for bar, txt in zip(bars, val_strs):
        ax1.text(bar.get_width() + 0.55, bar.get_y() + bar.get_height() / 2, txt,
                 va="center", ha="left", fontsize=6.4, fontweight="bold", color=INK)
    ax1.text(0.98, 0.06, "Ratio > 1.09336\n(> $32/(3\\pi^2)$)", transform=ax1.transAxes,
             ha="right", va="bottom", fontsize=6.8, fontweight="bold", color=DARK_NAVY,
             bbox=dict(boxstyle="round,pad=0.22", facecolor=AMBER_BG, edgecolor=GOLD, lw=0.7))

    # Panel C: Werner Separation Regimes in V * eta_A * eta_B
    ax2 = fig.add_subplot(gs[0, 2])
    ax2.set_title("C. Unsharp Werner Separation", fontsize=8.3, fontweight="bold", color=DARK_NAVY, pad=5)
    v_lhv = 62.0 / tsir
    v_pl = b2_val / tsir
    ax2.axvspan(0.65, v_lhv, color=RED_BG, zorder=1)
    ax2.axvspan(v_lhv, v_pl, color=TINT, zorder=1)
    ax2.axvspan(v_pl, 1.0, color=GREEN_BG, zorder=1)
    ax2.axvline(1.0, color=MUTED, lw=0.8, ls="--", alpha=0.7, zorder=2)
    vv = np.linspace(0.65, 1.0, 200)
    ax2.plot(vv, vv * q3_val, color=NAVY, lw=1.7, zorder=4)
    ax2.plot([0.65, 1.0], [62.0, 62.0], color=RED, lw=1.1, ls="--", zorder=3)
    ax2.plot([0.65, 1.0], [b2_val, b2_val], color=TEAL, lw=1.2, ls="-.", zorder=3)
    ax2.axvline(v_pl, color=GREEN, lw=1.1, ls=":", zorder=3)
    ax2.scatter([1.0], [q3_val], color=GOLD, edgecolor=DARK_NAVY, s=30, zorder=5)
    ax2.set_xlim(0.65, 1.02)
    ax2.set_ylim(42.5, 83.0)
    ax2.set_xlabel(r"$V\eta_A\eta_B$", fontsize=7.8, labelpad=2)
    ax2.set_ylabel(r"$W_{M_{5,2}}$", fontsize=7.8, labelpad=1)
    ax2.tick_params(labelsize=7.3)
    ax2.spines["top"].set_visible(False)
    ax2.spines["right"].set_visible(False)
    ax2.text(0.715, 44.0, r"$W_{\max}\leq 62$" + "\n" + "(LHV cap)", fontsize=6.6, color=RED, ha="center", va="bottom", fontweight="bold")
    ax2.text(0.849, 44.0, r"All $W\leq B_2$" + "\n" + r"($72.32928$)", fontsize=6.6, color=TEAL, ha="center", va="bottom", fontweight="bold")
    ax2.text(0.958, 44.0, r"$W>B_2$" + "\n" + "possible", fontsize=6.3, color=GREEN, ha="center", va="bottom", fontweight="bold")
    ax2.text(0.755, 64.2, r"$W(u^{\mathrm{wit}})$", fontsize=6.8, color=NAVY, rotation=21, fontweight="bold")
    ax2.text(v_pl - 0.012, 76.5, rf"$V_{{\mathrm{{crit}}}} \approx {v_pl:.4f}$",
             ha="right", fontsize=7.2, color=GREEN, fontweight="bold")

    fig.savefig(HERE / "hero.pdf")
    fig.savefig(HERE / "hero.png", dpi=300)
    plt.close(fig)


def make_family_curves(q3_val: float, b2_val: float, ratio_val: float) -> None:
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(8.4, 1.74))
    fig.subplots_adjust(left=0.075, right=0.985, top=0.87, bottom=0.21, wspace=0.23)

    mu = np.linspace(0.0, 0.85, 600)
    mu_star = math.sqrt(2.0) - 1.0
    tsir = 6.0 * (math.sqrt(5.0) + mu)
    lhv = np.maximum(12.0, 10.0 + 6.0 * mu)
    wit = np.where(mu <= mu_star,
                   6.0 * np.sqrt((5.0 - mu**2) / np.maximum(1e-12, 1.0 - mu**2)),
                   12.0 + 6.0 * mu)

    # Panel A: Bell Value Curves across mu >= 0
    ax1.plot(mu, tsir, color=NAVY, lw=2.0, label=r"Tsirelson $6(\sqrt{5}+\mu)$")
    ax1.plot(mu, wit, color=TEAL, lw=1.9, label=r"Planar $\mathcal{W}_2(\mu)$")
    ax1.plot(mu, lhv, color=RED, lw=1.6, ls="--", label=r"LHV $\max(12,10+6\mu)$")
    ax1.axvline(1.0 / 3.0, color=RED, lw=0.9, ls=":", alpha=0.8)
    ax1.axvline(mu_star, color=TEAL, lw=1.0, ls=":", alpha=0.9)

    ax1.scatter([0.4], [q3_val / 5.0], color=GOLD, edgecolor=DARK_NAVY, s=40, zorder=6,
                label=r"$Q_{3,\mathbb{Q}}/5$ ($\mu=2/5$)")
    ax1.scatter([0.4], [b2_val / 5.0], color=TEAL, marker="s", edgecolor=DARK_NAVY, s=38, zorder=6,
                label=r"SOS $B_2/5$ ($\mu=2/5$)")

    wit_star = 12.0 + 6.0 * mu_star
    ax1.scatter([mu_star], [wit_star], color=TEAL, edgecolor="white", lw=0.7, s=32, zorder=7)
    ax1.annotate(r"$\mu_{\mathrm{LHV}}=1/3$", xy=(1.0 / 3.0, 12.0), xytext=(0.03, 10.45),
                 arrowprops=dict(arrowstyle="->", color=RED, lw=0.95), fontsize=8.0, color=RED, fontweight="bold",
                 bbox=dict(boxstyle="round,pad=0.14", facecolor="white", edgecolor="none", alpha=0.92))
    ax1.annotate(r"$\mu_*=\sqrt{2}-1$", xy=(mu_star + 0.012, wit_star), xytext=(0.48, 13.78),
                 arrowprops=dict(arrowstyle="->", color=TEAL, lw=0.95), fontsize=7.6, color=TEAL, fontweight="bold",
                 va="center", bbox=dict(boxstyle="round,pad=0.12", facecolor="white", edgecolor="none", alpha=0.94))

    ax1.set_title(r"A. $M_\mu = S + \mu I_6$ Spectral, Planar, and LHV Bounds", fontsize=9.2, fontweight="bold", color=DARK_NAVY)
    ax1.set_xlabel(r"Diagonal shift $\mu$", fontsize=8.6)
    ax1.set_ylabel(r"Bell value on $S + \mu I_6$", fontsize=8.6)
    ax1.set_xlim(0.0, 0.85)
    ax1.set_ylim(9.8, 23.0)
    ax1.tick_params(labelsize=8.0)
    ax1.grid(True, alpha=0.6)
    ax1.spines["top"].set_visible(False)
    ax1.spines["right"].set_visible(False)
    ax1.legend(loc="upper left", fontsize=7.4, frameon=True, facecolor="white", framealpha=0.96,
               ncol=2, columnspacing=0.75, handlelength=1.35, labelspacing=0.22, borderpad=0.28)

    # Panel B: Ratio Curve & Degree-6 Ceiling
    ratio_curve = tsir / wit
    r_ico = 1.098251207585
    t_opt = 0.17478885549
    mu_opt = math.sqrt(5.0) * t_opt
    bbt = 32.0 / (3.0 * math.pi**2)
    gisin = math.sqrt(3.0) * (math.sqrt(5.0) - 1.0) / 2.0

    ax2.plot(mu, ratio_curve, color=NAVY, lw=2.0, label=r"Upper bound $6(\sqrt{5}+\mu)/\mathcal{W}_2(\mu) \geq \mathcal{B}_3/\mathcal{B}_2$")
    ax2.axhline(r_ico, color=GOLD, lw=1.5, ls="--", label=rf"Family ceiling $r_{{\mathrm{{ico}}}} \approx {r_ico:.6f}$")
    ax2.axhline(bbt, color=RED, lw=1.3, ls="-.", label=rf"Continuum $32/(3\pi^2) \approx {bbt:.6f}$")
    ax2.axhline(gisin, color=MUTED, lw=1.1, ls=":", label=rf"Gisin $3\times 4 \approx {gisin:.4f}$")
    ax2.scatter([mu_opt], [r_ico], color=GOLD, edgecolor=DARK_NAVY, s=46, zorder=6)
    ax2.scatter([0.4], [ratio_val], color=GREEN, marker="D", edgecolor=DARK_NAVY, s=40, zorder=6,
                label=rf"Certified lower bound $Q_{{3,\mathbb{{Q}}}}/B_2 \approx {ratio_val:.6f}$")

    ax2.annotate(rf"$\mu_{{\mathrm{{opt}}}} \approx {mu_opt:.3f}$ (env. max)", xy=(mu_opt, r_ico), xytext=(0.03, 1.1065),
                 arrowprops=dict(arrowstyle="->", color=DARK_NAVY, lw=0.9), fontsize=7.6, color=DARK_NAVY, fontweight="bold")
    ax2.set_title(r"B. Ratio Ceiling $r_{\mathrm{ico}}$ vs. Certified Bound", fontsize=9.2, fontweight="bold", color=DARK_NAVY)
    ax2.set_xlabel(r"Diagonal shift $\mu$", fontsize=8.6)
    ax2.set_ylabel(r"Ratio bound / witness", fontsize=8.6)
    ax2.set_xlim(0.0, 0.85)
    ax2.set_ylim(0.996, 1.118)
    ax2.tick_params(labelsize=8.0)
    ax2.grid(True, alpha=0.6)
    ax2.spines["top"].set_visible(False)
    ax2.spines["right"].set_visible(False)
    ax2.legend(loc="lower right", fontsize=7.2, frameon=True, facecolor="white", framealpha=0.96,
               handlelength=1.55, labelspacing=0.22, borderpad=0.30)

    fig.savefig(HERE / "family_curves.pdf")
    fig.savefig(HERE / "family_curves.png", dpi=200)
    plt.close(fig)


def make_sos_phase(qe: np.ndarray, qo: np.ndarray, q3_val: float, b2_val: float) -> None:
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(8.4, 1.74))
    fig.subplots_adjust(left=0.078, right=0.980, top=0.87, bottom=0.21, wspace=0.24)

    # Panel A: SOS Gram Matrix Eigenvalue Spectrum
    ev_e = np.linalg.eigvalsh(qe)
    ev_o = np.linalg.eigvalsh(qo)
    ax1.semilogy(np.arange(1, len(ev_e) + 1), ev_e, color=NAVY, lw=1.8,
                 label=rf"$Q_{{\mathrm{{even}}}}$ ($133\times 133$, $\lambda_{{\min}}={ev_e[0]:.2e}$)")
    ax1.semilogy(np.arange(1, len(ev_o) + 1), ev_o, color=GOLD, lw=1.8, ls="--",
                 label=rf"$Q_{{\mathrm{{odd}}}}$ ($132\times 132$, $\lambda_{{\min}}={ev_o[0]:.2e}$)")
    ax1.axhline(ev_e[0], color=GREEN, lw=1.0, ls=":", alpha=0.85)
    ax1.set_title(r"A. Rational SOS Gram Spectra ($D_5 \times \mathbb{Z}_2$ Blocks)", fontsize=9.0, fontweight="bold", color=DARK_NAVY)
    ax1.set_xlabel("Eigenvalue index $k$ (sorted ascending)", fontsize=8.6)
    ax1.set_ylabel(r"Eigenvalue $\lambda_k(Q)$", fontsize=8.6)
    ax1.set_xlim(0, 138)
    ax1.set_ylim(7e-5, 95.0)
    ax1.tick_params(labelsize=8.0)
    ax1.grid(True, which="both", alpha=0.5)
    ax1.spines["top"].set_visible(False)
    ax1.spines["right"].set_visible(False)
    ax1.text(0.98, 0.14, "Blocks: 77, 56 (even); 72, 60 (odd)\n" + r"$5{,}985$ monoms (Lean $K=200$)",
             transform=ax1.transAxes, ha="right", va="bottom",
             fontsize=7.2, color=DARK_NAVY, bbox=dict(boxstyle="round,pad=0.22", facecolor=TINT, edgecolor=RULE, lw=0.75))
    ax1.legend(loc="upper left", fontsize=7.3, frameon=True, facecolor="white", framealpha=0.96,
               handlelength=1.55, labelspacing=0.24, borderpad=0.28)

    # Panel B: Two-Parameter (V, eta_A * eta_B) Experimental Phase Diagram
    # Strictly restrict shaded regimes and hyperbolas to the physical domain [0.65, 1] x [0.65, 1].
    tsir = 30.0 * math.sqrt(5.0) + 12.0
    c_lhv = 62.0 / tsir
    c_pl = b2_val / tsir
    v_grid = np.linspace(0.65, 1.0, 240)
    eta_grid = np.linspace(0.65, 1.0, 240)
    VV, EE = np.meshgrid(v_grid, eta_grid)
    prod = VV * EE

    ax2.contourf(VV, EE, prod, levels=[0.0, c_lhv, c_pl, 1.0001],
                 colors=[RED_BG, TINT, GREEN_BG], alpha=0.92)
    v_lhv_curve = v_grid[c_lhv / v_grid <= 1.0]
    ax2.plot(v_lhv_curve, c_lhv / v_lhv_curve, color=RED, lw=1.7, ls="--",
             label=rf"LHV cap $V\eta_A\eta_B \approx {c_lhv:.4f}$")
    v_pl_curve = v_grid[c_pl / v_grid <= 1.0]
    ax2.plot(v_pl_curve, c_pl / v_pl_curve, color=TEAL, lw=1.9,
             label=rf"Cert. threshold $V\eta_A\eta_B \approx {c_pl:.4f}$")
    # Physical boundary box at V = 1 and eta_A * eta_B = 1
    ax2.plot([1.0, 1.0], [0.65, 1.0], color=MUTED, lw=0.9, ls="--", alpha=0.75, zorder=4)
    ax2.plot([0.65, 1.0], [1.0, 1.0], color=MUTED, lw=0.9, ls="--", alpha=0.75, zorder=4)
    ax2.scatter([1.0], [1.0], color=GOLD, edgecolor=DARK_NAVY, s=44, zorder=6,
                label=r"$(V, \eta_A\eta_B)=(1,1)$ at $u^{\mathrm{wit}}$")

    ax2.text(0.735, 0.815, "All strategies\n" + r"$W \leq 62$ (LHV cap)", fontsize=7.6, color=RED, fontweight="bold", ha="center", va="center")
    ax2.text(0.946, 0.888, "All\n" + r"$W \leq B_2$", fontsize=7.2, color=TEAL, fontweight="bold", ha="center", va="center")
    ax2.annotate(r"$W > B_2$ possible", xy=(0.974, 0.972), xytext=(0.742, 0.972),
                 arrowprops=dict(arrowstyle="->", color=GREEN, lw=1.05),
                 fontsize=7.6, color=GREEN, fontweight="bold", ha="center", va="center",
                 bbox=dict(boxstyle="round,pad=0.18", facecolor=GREEN_BG, edgecolor=GREEN, lw=0.75))

    ax2.set_title(r"B. Unbiased Unsharp Pauli Separation ($5S+2I_6$)", fontsize=9.0, fontweight="bold", color=DARK_NAVY)
    ax2.set_xlabel("Werner visibility $V$", fontsize=8.6)
    ax2.set_ylabel(r"Sharpness product $\eta_A \eta_B$", fontsize=8.6)
    ax2.set_xlim(0.65, 1.02)
    ax2.set_ylim(0.65, 1.02)
    ax2.tick_params(labelsize=8.0)
    ax2.spines["top"].set_visible(False)
    ax2.spines["right"].set_visible(False)
    ax2.legend(loc="lower right", fontsize=7.1, frameon=True, facecolor="white", framealpha=0.96,
               handlelength=1.5, labelspacing=0.24, borderpad=0.28)

    fig.savefig(HERE / "sos_phase.pdf")
    fig.savefig(HERE / "sos_phase.png", dpi=200)
    plt.close(fig)


def main() -> None:
    configure_style()
    u_vecs, qe, qo, q3_val, b2_val, ratio_val = load_cert_data()
    make_hero(u_vecs, q3_val, b2_val, ratio_val)
    make_family_curves(q3_val, b2_val, ratio_val)
    make_sos_phase(qe, qo, q3_val, b2_val)
    print("Generated hero.pdf, hero.png, family_curves.pdf, sos_phase.pdf cleanly.")


if __name__ == "__main__":
    main()
