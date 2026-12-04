"""Generate 3 publication-quality 300-DPI figures for Erdos Problem 142."""

import json
from fractions import Fraction
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

ROOT = Path(__file__).resolve().parent.parent
CERT_DIR = ROOT / "certificates"
FIG_DIR = ROOT / "figures"


def load_cert(prefix: str) -> dict:
    p = sorted(CERT_DIR.glob(f"{prefix}_*.json"))[0]
    return json.loads(p.read_text(encoding="utf-8"))


def fval(s: str) -> float:
    f = Fraction(s)
    return f.numerator / f.denominator


plt.rcParams.update({
    "font.family": "serif",
    "font.size": 10,
    "axes.titlesize": 11,
    "axes.labelsize": 10,
    "legend.fontsize": 8.5,
    "xtick.labelsize": 9,
    "ytick.labelsize": 9,
    "figure.dpi": 300,
})


def make_fig1() -> None:
    c01 = load_cert("C01")
    c11 = load_cert("C11")

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(12.8, 5.0))
    fig.subplots_adjust(wspace=0.25, bottom=0.14, top=0.83, left=0.07, right=0.98)

    # Panel A: Exact r_k(N)/N densities for k=3,4,5
    n3 = [r["N"] for r in c01["r3_1_to_20"]]
    d3 = [fval(r["density"]) for r in c01["r3_1_to_20"]]
    n4 = [r["N"] for r in c01["r4_1_to_16"]]
    d4 = [fval(r["density"]) for r in c01["r4_1_to_16"]]
    n5 = [r["N"] for r in c01["r5_1_to_14"]]
    d5 = [fval(r["density"]) for r in c01["r5_1_to_14"]]

    ax1.plot(n3, d3, "o-", color="#cf222e", lw=1.7, markersize=5, label=r"$r_3(N)/N$ (exact up to $N=20$)")
    ax1.plot(n4, d4, "s--", color="#1f6feb", lw=1.6, markersize=4.8, label=r"$r_4(N)/N$ (exact up to $N=16$)")
    ax1.plot(n5, d5, "^:", color="#2da44e", lw=1.6, markersize=5, label=r"$r_5(N)/N$ (exact up to $N=14$)")
    ax1.set_xlabel(r"Ambient Interval Length $N$")
    ax1.set_ylabel(r"Exact Extremal Density $r_k(N)/N$")
    ax1.set_ylim(0.38, 1.05)
    ax1.set_title(r"A. Exact Extremal Densities $r_k(N)/N$ for $k = 3, 4, 5$")
    ax1.legend(loc="upper right", frameon=True, fontsize=8.2)
    ax1.grid(True, linestyle=":", alpha=0.4)

    # Panel B: Hierarchy r_sidon(N) <= r_3(N) <= r_4(N) for N=1..14
    rows = c11["rows"]
    ns = [r["N"] for r in rows]
    rs = [r["r_sidon"] for r in rows]
    r3 = [r["r3"] for r in rows]
    r4 = [r["r4"] for r in rows]

    ax2.plot(ns, r4, "s--", color="#2da44e", lw=1.5, markersize=5, label=r"$r_4(N)$ (4-AP-free)")
    ax2.plot(ns, r3, "o-", color="#1f6feb", lw=1.7, markersize=5.2, label=r"$r_3(N)$ (3-AP-free)")
    ax2.plot(ns, rs, "D-", color="#cf222e", lw=1.6, markersize=4.8, label=r"$r_{\mathrm{Sidon}}(N)$ (B7 bridge)")
    ax2.fill_between(ns, rs, r3, color="#1f6feb", alpha=0.10)
    ax2.set_xlabel(r"Interval Length $N \in [1, 14]$")
    ax2.set_ylabel(r"Maximum Subset Cardinality")
    ax2.set_xticks(range(2, 15, 2))
    ax2.set_title(r"B. Structural Inclusion Hierarchy $r_{\mathrm{Sidon}}(N) \leq r_3(N) \leq r_4(N)$")
    ax2.legend(loc="upper left", frameon=True, fontsize=8.2)
    ax2.grid(True, linestyle=":", alpha=0.4)

    fig.suptitle(
        r"Erdős Problem 142: Exact Extremal $r_k(N)$ Densities and Sidon Inclusion Hierarchy",
        fontsize=12.4,
        fontweight="bold",
        y=0.95,
    )
    FIG_DIR.mkdir(parents=True, exist_ok=True)
    fig.savefig(FIG_DIR / "fig1_rk_extremal_and_sidon_hierarchy.png", dpi=300)
    plt.close(fig)


def make_fig2() -> None:
    c02 = load_cert("C02")
    c03 = load_cert("C03")
    c04 = load_cert("C04")

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(12.8, 5.0))
    fig.subplots_adjust(wspace=0.25, bottom=0.14, top=0.83, left=0.07, right=0.98)

    # Panel A: Behrend sphere shells vs Cantor base-3 density scaling vs log(N)
    c_ns = [r["N_3pow_d"] for r in c03["rows"]]
    c_ds = [fval(r["exact_density"]) for r in c03["rows"]]
    b_ns = [r["N_ambient"] for r in c02["rows"]]
    b_ds = [fval(r["density"]) for r in c02["rows"]]

    ax1.loglog(c_ns, c_ds, "o-", color="#1f6feb", lw=1.7, markersize=5.5, label=r"Cantor base-3 ($2^d/3^d$)")
    ax1.loglog(b_ns, b_ds, "s", color="#cf222e", markersize=6.5, label=r"Behrend sphere shells ($R^*$ in $\mathbb{Z}^d$)")
    beh_offsets = {
        (3, 3): (360, 0.036),
        (4, 4): (5500, 0.0085),
        (5, 4): (18000, 0.0068),
        (6, 3): (42000, 0.0048),
    }
    for row in c02["rows"]:
        key = (row["d"], row["M"])
        if key in beh_offsets:
            ax1.annotate(
                f"d={row['d']},M={row['M']}",
                xy=(row["N_ambient"], fval(row["density"])),
                xytext=beh_offsets[key],
                ha="center",
                fontsize=7.6,
                color="#a40e26",
                arrowprops=dict(arrowstyle="->", color="#a40e26", lw=0.8, shrinkA=1, shrinkB=3),
            )
    ax1.set_ylim(1.2e-3, 1.0)
    ax1.set_xlim(1.8, 110000)
    ax1.set_xlabel(r"Ambient Interval $N$ (log scale)")
    ax1.set_ylabel(r"Constructed 3-AP-Free Density $|S|/N$ (log scale)")
    ax1.set_title(r"A. Constructive Lower Bounds: Cantor Base-3 vs Behrend Spheres")
    ax1.legend(loc="lower left", frameon=True, fontsize=8.2)
    ax1.grid(True, which="both", linestyle=":", alpha=0.4)

    # Panel B: Wrap-around threshold 2N < p vs first wrap-around N
    rows4 = c04["rows"]
    ps = [r["p"] for r in rows4]
    safe_n = [r["max_safe_N_2N_lt_p"] for r in rows4]
    fail_n = [r["first_wraparound_N"] for r in rows4]

    x = range(len(ps))
    ax2.plot(x, safe_n, "o-", color="#2da44e", lw=1.8, markersize=6, label=r"Max guaranteed wrap-free $N = \lfloor (p-1)/2 \rfloor$")
    ax2.plot(x, fail_n, "s--", color="#cf222e", lw=1.7, markersize=6, label=r"First wrap-around failure $N_{\mathrm{fail}} > p/2$")
    ax2.fill_between(x, safe_n, fail_n, color="#bf8700", alpha=0.14, label=r"Phase boundary window $(p-1)/2 < N \leq N_{\mathrm{fail}}$")
    ax2.set_xticks(list(x))
    ax2.set_xticklabels([f"p={p}" for p in ps])
    ax2.set_xlabel(r"Target Cyclic Modulus $p$ ($\mathbb{Z}/p\mathbb{Z}$)")
    ax2.set_ylabel(r"Interval Bound $N$")
    ax2.set_title(r"B. Exact Modular Embedding Barrier: $2N < p$ Sharpness")
    ax2.legend(loc="upper left", frameon=True, fontsize=7.8)
    ax2.grid(True, linestyle=":", alpha=0.4)

    fig.suptitle(
        r"Structural Barriers: Behrend Geometry and the $2N < p$ Cyclic Embedding Threshold",
        fontsize=12.4,
        fontweight="bold",
        y=0.95,
    )
    fig.savefig(FIG_DIR / "fig2_behrend_vs_cantor_and_wraparound.png", dpi=300)
    plt.close(fig)


def make_fig3() -> None:
    c06 = load_cert("C06")
    c07 = load_cert("C07")

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(12.8, 5.0))
    fig.subplots_adjust(wspace=0.25, bottom=0.14, top=0.83, left=0.07, right=0.98)

    # Panel A: Additive energy E(A) comparison in Z/pZ: extremal 3-AP-free vs interval [0..k-1]
    rows7 = c07["rows"]
    ps = [r["p"] for r in rows7]
    e_ap = [r["energy_extremal"] for r in rows7]
    e_int = [r["energy_interval"] for r in rows7]

    x = range(len(ps))
    w = 0.35
    b1 = ax1.bar([i - w / 2 for i in x], e_ap, width=w, color="#1f6feb", edgecolor="#1b1f23", label=r"Maximal 3-AP-free $E(A)$ in $\mathbb{Z}/p\mathbb{Z}$")
    b2 = ax1.bar([i + w / 2 for i in x], e_int, width=w, color="#cf222e", alpha=0.85, edgecolor="#1b1f23", label=r"Contiguous interval $[0..r_3(\mathbb{Z}_p)-1]$")
    for bar, v in zip(b1, e_ap):
        ax1.text(bar.get_x() + bar.get_width() / 2, v + 2.5, str(v), ha="center", va="bottom", fontsize=8.0)
    for bar, v in zip(b2, e_int):
        ax1.text(bar.get_x() + bar.get_width() / 2, v + 2.5, str(v), ha="center", va="bottom", fontsize=8.0)
    ax1.set_xticks(list(x))
    ax1.set_xticklabels([f"p={r['p']}\n(r3={r['r3_Zp']})" for r in rows7])
    ax1.set_ylabel(r"Additive Energy $E(A) = |\{a_1+a_2=a_3+a_4 \ (\mathrm{mod}\ p)\}|$")
    ax1.set_ylim(0, 172)
    ax1.set_title(r"A. Additive Energy Deficit in Extremal 3-AP-Free Sets")
    ax1.legend(loc="upper left", frameon=True, fontsize=8.0)
    ax1.grid(axis="y", linestyle=":", alpha=0.4)

    # Panel B: Varnavides minimum 3-APs forced at size r_3(N) + 1
    rows6 = c06["rows"]
    ns = [r["N"] for r in rows6]
    mins = [r["min_3aps_at_r3_plus_1"] for r in rows6]
    ax2.bar(ns, mins, width=0.65, color="#2da44e", edgecolor="#1a7f37", alpha=0.88)
    for x0, y0 in zip(ns, mins):
        ax2.text(x0, y0 + 0.08, str(y0), ha="center", va="bottom", fontsize=8.5, fontweight="bold")
    ax2.set_xlabel(r"Interval $N \in [5, 12]$ (Threshold Size $|S| = r_3(N) + 1$)")
    ax2.set_ylabel(r"Minimum Non-Trivial 3-APs Forced")
    ax2.set_xticks(ns)
    ax2.set_ylim(0, max(mins) + 0.8)
    ax2.set_title(r"B. Exhaustive Varnavides Supersaturation Beyond $r_3(N)$")
    ax2.grid(axis="y", linestyle=":", alpha=0.4)

    fig.suptitle(
        r"Additive Energy Collapse and Exact Supersaturation Over Threshold $r_3(N)$",
        fontsize=12.4,
        fontweight="bold",
        y=0.95,
    )
    fig.savefig(FIG_DIR / "fig3_additive_energy_and_varnavides.png", dpi=300)
    plt.close(fig)


if __name__ == "__main__":
    make_fig1()
    make_fig2()
    make_fig3()
    print("FIGURES_B11_GENERATED_OK")
