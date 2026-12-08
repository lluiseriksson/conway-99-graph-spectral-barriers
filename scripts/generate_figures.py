"""
Generate 3 publication-quality 300-DPI figures for Conway's 99-Graph Problem
directly from verified exact JSON certificates (`C01` - `C16`).
"""

import json
import math
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np


ROOT = Path(__file__).resolve().parent.parent
CERT_DIR = ROOT / "certificates"
FIG_DIR = ROOT / "figures"

plt.rcParams.update(
    {
        "font.family": "serif",
        "font.size": 9.5,
        "axes.titlesize": 10.2,
        "axes.labelsize": 9.5,
        "xtick.labelsize": 8.5,
        "ytick.labelsize": 8.5,
        "legend.fontsize": 8.0,
        "figure.dpi": 300,
    }
)


def load_cert(cid: str) -> dict:
    return json.loads((CERT_DIR / f"{cid}.json").read_text(encoding="utf-8"))


def make_fig1():
    """Fig 1: Complete m | 63 Divisibility Survivor Landscape & K_3 x K_3 / Conway99 Shell."""
    c01 = load_cert("C01")
    c04 = load_cert("C04")

    fig, axes = plt.subplots(1, 2, figsize=(10.6, 4.3))

    # Left panel: Surviving orders v on log10 scale vs t = k/2 across odd divisors m | 63
    ax = axes[0]
    cands = c01["surviving_candidates"]
    ms = [c["m"] for c in cands]
    ts = [c["t"] for c in cands]
    vs = [c["v"] for c in cands]
    colors = ["#78909c", "#2e7d32", "#c62828", "#2e7d32", "#1565c0", "#1565c0"]
    labels_txt = [r"$K_3$", r"$K_3\times K_3$", r"Conway $99$", r"Golay $243$", r"$6273$ (?)", r"$494019$ (?)"]
    x = np.arange(len(ms))
    bars = ax.bar(x, [math.log10(v) for v in vs], color=colors, edgecolor="#263238", linewidth=0.8)
    for b, v, lbl in zip(bars, vs, labels_txt):
        ax.text(
            b.get_x() + b.get_width() / 2.0,
            b.get_height() + 0.14,
            f"v={v}\n{lbl}",
            ha="center",
            va="bottom",
            fontsize=7.6,
        )
    ax.set_xticks(x)
    ax.set_xticklabels([f"m={m}\n(t={t})" for m, t in zip(ms, ts)])
    ax.set_ylabel(r"$\log_{10}(v)$")
    ax.set_ylim(0, 6.8)
    ax.set_title(r"All 6 Surviving $\mathrm{srg}(v,2t,1,2)$ Parameters ($m \mid 63$)")
    ax.grid(axis="y", alpha=0.25, ls="--")

    # Right panel: Conway 99 neighborhood shell & edge partition (21 + 168 + 504 = 693)
    ax = axes[1]
    shells = c04["edge_shells"]
    s_labels = [
        r"$N[x]$ ($1+14$ pts)" "\n" r"$7+14=21$ edges",
        r"Cross $N(x)\leftrightarrow N_2(x)$" "\n" r"$84\times 2 = 168$ edges",
        r"Internal $N_2(x)$ ($84$ pts)" "\n" r"$84\times 12/2 = 504$ edges",
    ]
    s_colors = ["#d32f2f", "#1976d2", "#388e3c"]
    y = np.arange(len(shells))
    hb = ax.barh(y, shells, color=s_colors, edgecolor="#263238", linewidth=0.8)
    for b, cnt in zip(hb, shells):
        pct = 100.0 * cnt / 693.0
        ax.text(
            cnt + 12,
            b.get_y() + b.get_height() / 2.0,
            f"{cnt} ({pct:.1f}%)",
            va="center",
            ha="left",
            fontsize=8.3,
            weight="bold",
        )
    ax.set_yticks(y)
    ax.set_yticklabels(s_labels)
    ax.set_xlabel("Edge count (total = 693)")
    ax.set_xlim(0, 680)
    ax.set_title(r"Conway $99$ Edge-Shell Decomposition ($1 + 14 + 84 = 99$)")
    ax.grid(axis="x", alpha=0.25, ls="--")

    fig.tight_layout()
    fig.savefig(FIG_DIR / "fig1_m63_classification_and_shells.png", bbox_inches="tight")
    plt.close(fig)


def make_fig2():
    """Fig 2: Conway99 R1.H2.R1.H2 (|E|=691) Local 2-Path Supply-vs-Demand Gap & Deficit Partitions."""
    c05 = load_cert("C05")
    c11 = load_cert("C11")

    fig, axes = plt.subplots(1, 2, figsize=(10.6, 4.3))

    # Left panel: 2-path supply (14-delta)*13 vs mu=2 demand 2*(84+delta)
    ax = axes[0]
    rows = c05["deficit_table"]
    deltas = [r["delta"] for r in rows]
    supply = [r["max_2path_supply"] for r in rows]
    demand = [r["mu2_demand"] for r in rows]
    ax.plot(deltas, demand, "o-", color="#c62828", lw=1.8, ms=4.8, label=r"$\mu \geq 2$ demand $2(84+\delta)$")
    ax.plot(deltas, supply, "s-", color="#1565c0", lw=1.8, ms=4.8, label=r"Max supply $(14-\delta)\cdot 13$")
    ax.fill_between(deltas, supply, demand, color="#ffcdd2", alpha=0.35, label=r"Gap $= 15\delta - 14 \geq 1$")
    ax.annotate(
        r"$\delta=1$: $169 < 170$" "\n" "(gap = 1)",
        xy=(1, 169.5),
        xytext=(3.2, 118),
        arrowprops=dict(arrowstyle="->", color="#263238", lw=1.0),
        fontsize=8.2,
        bbox=dict(boxstyle="round,pad=0.2", fc="white", ec="#90a4ae"),
    )
    ax.set_xlabel(r"Vertex degree deficit $\delta = 14 - \deg(u)$")
    ax.set_ylabel("2-paths to non-neighbors")
    ax.set_title(r"$\mathrm{R1.H2.R1.H2}$: Every $\delta \geq 1$ Forces $\mu(u,v) \leq 1$")
    ax.set_xlim(0.5, 14.5)
    ax.set_ylim(-5, 215)
    ax.grid(alpha=0.25, ls="--")
    ax.legend(loc="lower left", frameon=True)

    # Right panel: Slack in 2-path conservation across all 5 partitions of sum(delta)=4 (|E|=691)
    ax = axes[1]
    pslacks = c11["partition_slacks"]
    plabels = ["[" + ",".join(str(x) for x in r["partition"]) + "]" for r in pslacks]
    slacks = [r["slack"] for r in pslacks]
    x = np.arange(len(plabels))
    bars = ax.bar(x, slacks, color="#2e7d32", edgecolor="#1b5e20", linewidth=0.8)
    for b, s in zip(bars, slacks):
        ax.text(b.get_x() + b.get_width() / 2.0, s + 1.2, str(s), ha="center", va="bottom", fontsize=8.6, weight="bold")
    ax.set_xticks(x)
    ax.set_xticklabels(plabels)
    ax.set_xlabel(r"Degree-deficit partition ($\sum \delta_i = 4$, $|E|=691$)")
    ax.set_ylabel(r"2-path budget slack ($9011 - \sum \binom{d_i}{2}$)")
    ax.set_ylim(0, 72)
    ax.set_title(r"2-Path Conservation Slack Across All 5 Deficit Partitions")
    ax.grid(axis="y", alpha=0.25, ls="--")

    fig.tight_layout()
    fig.savefig(FIG_DIR / "fig2_deficit_691_and_partitions.png", bbox_inches="tight")
    plt.close(fig)


def make_fig3():
    """Fig 3: Delsarte Golay [11,5,6]_3 Weight-Multiplicity Duality & Krein/Hoffman Landscape."""
    c06 = load_cert("C06")
    c07 = load_cert("C07")
    c12 = load_cert("C12")

    fig, axes = plt.subplots(1, 2, figsize=(10.6, 4.3))

    # Left panel: Golay [11,5,6]_3 dual code weight distribution matching srg(243,22,1,2) multiplicities
    ax = axes[0]
    wd = c12["weight_distribution"]
    w_keys = sorted(int(k) for k in wd.keys())
    w_vals = [wd[str(k)] for k in w_keys]
    x = np.arange(len(w_keys))
    bars = ax.bar(x, w_vals, color=["#78909c", "#1565c0", "#d84315"], edgecolor="#263238", linewidth=0.8)
    annots = ["trivial (1)", r"mult $f=132$ ($r=4$)", r"mult $g=110$ ($s=-5$)"]
    for b, cnt, ann in zip(bars, w_vals, annots):
        ax.text(b.get_x() + b.get_width() / 2.0, cnt + 3.5, f"{cnt}\n{ann}", ha="center", va="bottom", fontsize=7.8)
    ax.set_xticks(x)
    ax.set_xticklabels([f"weight {w}" for w in w_keys])
    ax.set_ylabel("Dual codeword count ($3^5 = 243$)")
    ax.set_ylim(0, 165)
    ax.set_title(r"Delsarte Duality: Dual Golay $[11,5,6]_3 \leftrightarrow \mathrm{srg}(243,22,1,2)$")
    ax.grid(axis="y", alpha=0.25, ls="--")

    # Right panel: Hoffman coclique ratio alpha vs k across m|63 candidates + K3xK3/Conway99/Golay243
    ax = axes[1]
    sb = c07["spectral_bounds"][:4]  # v=9, 99, 243, 6273
    ks = [r["k"] for r in sb]
    alphas = [r["hoffman_alpha_num"] / r["hoffman_alpha_den"] for r in sb]
    vs_lbl = [f"v={r['v']}" for r in sb]
    ax.plot(ks, alphas, "o-", color="#6a1b9a", lw=1.8, ms=6.5, label=r"Hoffman bound $\frac{v(-s)}{k-s}$")
    offsets = [(14, -20), (-3, 145), (36, 10), (74, 585)]
    for k, a, vl, (tx, ty) in zip(ks, alphas, vs_lbl, offsets):
        ax.annotate(
            f"{vl}, " + r"$\alpha \leq " + f"{a:.0f}$",
            xy=(k, a),
            xytext=(tx, ty),
            arrowprops=dict(arrowstyle="-", color="#6a1b9a", lw=0.8),
            fontsize=8.0,
            bbox=dict(boxstyle="round,pad=0.15", fc="white", ec="#ce93d8", alpha=0.9),
        )
    ax.set_xlabel(r"Degree $k$")
    ax.set_ylabel(r"Hoffman coclique ceiling $\alpha(G)$")
    ax.set_xlim(-5, 132)
    ax.set_ylim(-50, 750)
    ax.set_title(r"Hoffman Coclique Ceiling & $\omega=3$ Threshold Across $\mathrm{srg}(v,k,1,2)$")
    ax.grid(alpha=0.25, ls="--")
    ax.legend(loc="upper left", frameon=True)

    fig.tight_layout()
    fig.savefig(FIG_DIR / "fig3_golay_duality_and_hoffman.png", bbox_inches="tight")
    plt.close(fig)


def main():
    FIG_DIR.mkdir(parents=True, exist_ok=True)
    make_fig1()
    make_fig2()
    make_fig3()
    print("Generated 3 figures in", FIG_DIR)


if __name__ == "__main__":
    main()
