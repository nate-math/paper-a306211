"""Reproduce the vector figures. See verification/README.md for the environment."""

from math import exp, log, pi, sqrt
from pathlib import Path
import sys

import matplotlib as mpl
mpl.use("Agg")
import matplotlib.pyplot as plt

from counts import ALPHA, CENTER, CROSSING, LOWER, PHI, SHARP, SIGMA, histograms
from observations import examples, observed, predicted

INK = "#182D3B"
BLUE = "#00639F"
RUST = "#B64616"
TEAL = "#007769"
GREY = "#56646C"
META = {"CreationDate": None, "ModDate": None, "Creator": "A306211 / plots.py"}

mpl.rcParams.update({
    "font.family": "serif",
    "font.serif": ["DejaVu Serif"],
    "font.size": 10.3,
    "text.color": INK,
    "mathtext.fontset": "cm",
    "axes.edgecolor": "#97A2A9",
    "axes.spines.right": False,
    "axes.spines.top": False,
    "axes.labelcolor": INK,
    "axes.axisbelow": True,
    "axes.linewidth": 0.65,
    "axes.titlecolor": INK,
    "xtick.color": GREY, "ytick.color": GREY,
    "xtick.major.size": 3, "ytick.major.size": 3,
    "legend.frameon": False,
    "legend.fontsize": 9.8,
    "legend.handlelength": 2.2,
    "legend.handletextpad": 0.65,
    "pdf.fonttype": 42,
    "path.simplify": False,
})


def rate(t):
    if t <= 3:
        return (1 - 1 / t) * log(2)
    return ((t - 1) * log(t - 1) - (t - 2) * log(t - 2)) / t


def law(x, w):
    # The remaining interval has mass at most max(w, 1-w)^96.
    y, mass = 0, 1
    for _ in range(96):
        if x <= 1 / PHI:
            mass *= w
            x *= PHI
        else:
            y += mass * w
            mass *= 1 - w
            x = (x - 1 / PHI) * PHI**2
    return y


def panels(axes, labels):
    for ax, label in zip(axes.flat, labels):
        ax.set_title(label, loc="left", pad=8, size=11.5)
        ax.grid(axis="y", color="#DDE3E7", linewidth=0.65)


def pulses(dest):
    """The raw frequencies and two peaks in the coordinates of Theorem 4.1."""
    ns, fractions = [], []
    profiles = {6: ([], []), 10: ([], [])}
    for n, length, *_, fives in histograms():
        if n < 90:
            continue
        ns.append(n)
        fractions.append(fives / length)
        for k, (xs, ys) in profiles.items():
            m = 2**k
            y = (n - CENTER * m - k - 3) / (SIGMA * sqrt(m))
            if abs(y) <= 3:
                xs.append(y)
                # The individual factors overflow floating point at k = 10.
                ys.append(sqrt(m) * exp(log(fives) - (n - k) * log(PHI)))
        if n == 4200:
            break

    fig, ax = plt.subplots(figsize=(6.25, 2.04))
    fig.subplots_adjust(left=.079, right=.985, bottom=.23, top=.955)
    ax.grid(axis="y", color="#DDE3E7", linewidth=.65)
    ax.set_xscale("log", base=2)
    ticks = [100 * 2**i for i in range(6)]
    ax.set_xticks(ticks, [f"{n:,}" for n in ticks])
    ax.set_yticks([i / 100 for i in range(6)], [f"{i}%" for i in range(6)])
    ax.set(xlim=(90, 4200), ylim=(0, .05), xlabel=r"Generation $n$")
    ax.plot(ns, fractions, color=TEAL, lw=1.5)
    fig.savefig(dest / "frequency.pdf", metadata=META)
    plt.close(fig)

    fig, ax = plt.subplots(figsize=(6.25, 2.28))
    fig.subplots_adjust(left=.079, right=.985, bottom=.215, top=.965)
    ax.grid(axis="y", color="#DDE3E7", linewidth=.65)
    for (k, (xs, ys)), color in zip(profiles.items(), (RUST, TEAL)):
        ax.plot(xs, ys, color=color, lw=1.6 if k == 6 else 2.4, label=rf"$k={k}$")
    grid = [i / 200 for i in range(-600, 601)]
    ax.plot(grid, [sqrt(PHI / (2*pi)) * exp(-y*y / 2) for y in grid],
            color=INK, ls="--", lw=1.1, label="Gaussian limit")
    ax.set_yticks([i / 10 for i in range(6)])
    ax.set(xlim=(-3, 3), ylim=(0, .55), xlabel=r"Displacement $y$ from the peak center")
    ax.legend(loc="upper right", labelspacing=.25)
    fig.savefig(dest / "peaks.pdf", metadata=META)
    plt.close(fig)


def growth(dest):
    ns, lengths, peaks = [], [], []
    cycles = {7: ([], []), 11: ([], [])}
    for n, length, _, _, _, _, fives in histograms():
        if n < 200:
            continue
        ns.append(n)
        lengths.append(exp(log(length) - n * log(PHI) + ALPHA * log(n)))
        peaks.append(sqrt(log(length, PHI)) * (fives / length))
        for k, (xs, ys) in cycles.items():
            x = n / 2**k
            if CENTER <= x <= 2 * CENTER:
                xs.append(x)
                ys.append(log(fives) / log(length))
        if n == 16384:
            break
    fig, axes = plt.subplots(2, 2, figsize=(8.7, 5.6))
    fig.subplots_adjust(left=.077, right=.973, bottom=.095, top=.921, hspace=.64, wspace=.24)
    panels(axes, [
        r"(a) Normalized length  $n^\alpha L_n / \phi^n$",
        r"(b) Scaled frequency  $\sqrt{\log_\phi L_n}\ C_5(n) / L_n$",
        r"(c) Exponent  $\log C_5(n) \,/\, \log L_n$",
        r"(d) Share of fives up to fraction $x$",
    ])
    a, b, d, e = axes.flat
    for ax in (a, b):
        ax.set_xscale("log", base=2)
        ax.set_xlim(200, 16384)
        ticks = [256, 512, 1024, 2048, 4096, 8192, 16384]
        ax.set_xticks(ticks, [str(i) for i in ticks], fontsize=9)
        ax.set_xlabel(r"Generation $n$")
    a.plot(ns, lengths, color=TEAL, lw=1.45)
    for line in (LOWER, PHI * LOWER):
        a.axhline(line, color=GREY, ls="--", lw=.9)
    a.set_ylim(3.38, 5.96)
    a.set_yticks([LOWER, 4, 4.5, 5, PHI * LOWER], ["3.534", "4", "4.5", "5", "5.718"])
    b.plot(ns, peaks, color=RUST, lw=1.45)
    b.axhline(SHARP, color=GREY, ls="--", lw=.9)
    b.set_ylim(-.018, .56)
    b.set_yticks([0, .1, .2, .3, .4, SHARP], ["0", "0.1", "0.2", "0.3", "0.4", "0.519"])

    grid = [CENTER * (1 + i / 1500) for i in range(1501)]
    for (k, (x, y)), col, style in zip(cycles.items(), (RUST, TEAL), (":", "-")):
        d.plot(x, y, lw=1.7, color=col, ls=style, label=rf"$k={k}$")
    d.plot(grid, [max(rate(t), rate(t / 2)) / log(PHI) for t in grid], color=INK,
           lw=1.2, ls="--", label="Limit")
    d.set_xlim(CENTER, 2 * CENTER)
    d.set_ylim(.89, 1.004)
    d.set_xticks([CENTER, 4.5, CROSSING, 6.3, 2 * CENTER], ["3.618", "4.5", "5.403", "6.3", "7.236"])
    d.set_xlabel(r"Generation divided by $2^k$")
    d.legend(loc="lower left")
    xs = [i / 1024 for i in range(1025)]
    e.plot(xs, [law(x, 2 / 3) for x in xs], color=TEAL, lw=1.6, label=r"$n=4\cdot2^k$")
    e.plot(xs, xs, color=INK, ls="--", lw=1.1, label="At peaks")
    e.plot(xs, [law(x, 1 / 2) for x in xs], color=RUST, lw=1.6, label=r"$n=6\cdot2^k$")
    e.set(xlim=(0, 1), ylim=(0, 1))
    e.set_xlabel(r"Prefix fraction $x$")
    e.legend(loc="lower right", borderaxespad=0.1, labelspacing=.22)
    fig.savefig(dest / "growth.pdf", metadata=META)
    plt.close(fig)


def crossover(dest):
    fig, axes = plt.subplots(1, 2, figsize=(8.7, 2.65))
    fig.subplots_adjust(left=.061, right=.982, bottom=.202, top=.855, wspace=.22)
    panels(axes, [
        r"(a) Windows containing a five, $y\approx0$",
        r"(b) The limiting distance $\mathcal{D}(y,z)$",
    ])
    a, b = axes
    zs = [i / 200 for i in range(801)]
    a.plot(zs, [predicted(0, z) for z in zs], ls="--", color=INK, lw=1.4, label="Limit")
    for k, target, n, y, length, gaps in examples():
        if target != 0 or k not in (5, 8):
            continue
        root = sqrt(2**k)
        sizes = sorted({round(PHI ** (z * root)) for z in zs})
        a.plot([log(s, PHI) / root for s in sizes], [observed(length, gaps, s) for s in sizes],
               lw=1.6, color=RUST if k == 5 else TEAL, ls=":" if k == 5 else "-",
               label=rf"$n={n}$")
    a.set_xlim(0, 4)
    a.set_xlabel(r"Logarithmic width $z=\log_\phi s\,/\,\sqrt{m}$")
    a.legend(loc="lower right", labelspacing=.25)
    ys = [i / 100 for i in range(-430, 501)]
    for z, color, style in ((.5, BLUE, ":"), (1, TEAL, "-"), (2, RUST, "-."), (3, INK, "--")):
        b.plot(ys, [predicted(y, z) for y in ys], color=color, ls=style, lw=1.65, label=rf"$z={z}$")
    b.set_xlim(-4.3, 5)
    b.set_xlabel(r"Displacement $y$ from the peak center")
    b.legend(loc="upper right", borderaxespad=.15, labelspacing=.24)
    for ax in axes:
        ax.set_ylim(-.012, 1.02)
        ax.set_yticks([0, .25, .5, .75, 1], ["0", "0.25", "0.5", "0.75", "1"])
    fig.savefig(dest / "crossover.pdf", metadata=META)
    plt.close(fig)


if __name__ == "__main__":
    out = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).resolve().parent.parent
    out.mkdir(exist_ok=True, parents=True)
    pulses(out)
    growth(out)
    crossover(out)
