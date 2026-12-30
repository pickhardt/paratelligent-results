"""Reproduce the manuscript's exact boundary-regret figure.

Requires numpy, scipy, and matplotlib. No sampling or fitted curves are used.
"""

from pathlib import Path

import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np
from scipy.stats import binom


def main():
    sizes = np.unique(np.r_[np.arange(1, 33), np.rint(np.geomspace(34, 10000, 160))]).astype(int)
    beta = .5
    one_threshold = np.floor((sizes + 1) * beta).astype(int)
    complementary_threshold = np.floor((sizes + 2) * beta).astype(int)
    deterministic_one = binom.sf(one_threshold - 1, sizes, beta)
    randomized_one = (1 - beta) * binom.pmf(one_threshold, sizes, beta)
    randomized_two = binom.pmf(complementary_threshold, sizes + 1, beta)
    one_limit = 1 / np.sqrt(2 * np.pi)
    two_limit = np.sqrt(2 / np.pi)

    plt.rcParams.update({
        "font.family": "serif",
        "font.serif": ["DejaVu Serif"],
        "mathtext.fontset": "stix",
        "font.size": 9,
        "axes.labelsize": 9,
        "axes.titlesize": 10,
        "legend.fontsize": 7.5,
        "pdf.fonttype": 42,
        "ps.fonttype": 42,
        "axes.spines.top": False,
        "axes.spines.right": False,
    })
    blue = "#235789"
    orange = "#b64f22"
    fig, axes = plt.subplots(1, 2, figsize=(7.1, 2.85), layout="constrained")
    left, right = axes
    left.loglog(sizes, np.ones_like(sizes), color=orange, ls="--", lw=1.4,
                label="Two risks: deterministic")
    left.loglog(sizes, deterministic_one, color=blue, ls="--", lw=1.2,
                label="One risk: deterministic")
    left.loglog(sizes, randomized_two, color=orange, lw=1.6,
                label="Two risks: randomized")
    left.loglog(sizes, randomized_one, color=blue, lw=1.6,
                label="One risk: randomized")
    left.set(title="(a) Optimal expected regret", ylabel="Expected fallback probability",
             xlabel="Calibration size $n$", ylim=(.003, 1.25), xlim=(1, 10000))
    left.legend(loc="lower left", frameon=False)
    left.grid(axis="y", which="major", color=".9", lw=.5)

    right.semilogx(sizes, np.sqrt(sizes) * randomized_two, color=orange, lw=1.6,
                  label="Two complementary risks")
    right.semilogx(sizes, np.sqrt(sizes) * randomized_one, color=blue, lw=1.6,
                  label="One risk")
    right.axhline(two_limit, color=orange, ls="--", lw=.9)
    right.axhline(one_limit, color=blue, ls="--", lw=.9)
    right.text(18, two_limit + .025, r"$\sqrt{2/\pi}$", color=orange, fontsize=10)
    right.text(18, one_limit + .025, r"$1/\sqrt{2\pi}$", color=blue, fontsize=10)
    right.set(title="(b) Sharp randomized constants", ylabel=r"$\sqrt{n}$ times expected regret",
              xlabel="Calibration size $n$", ylim=(.2, .9), xlim=(1, 10000))
    right.legend(loc="center right", frameon=False)
    right.grid(axis="y", color=".9", lw=.5)
    output = Path(__file__).with_name("boundary_regret.pdf")
    fig.savefig(output, metadata={"Title": "Exact boundary regret under fractional safe certification"})
    plt.close(fig)
    print(f"Wrote {output}")


if __name__ == "__main__":
    main()
