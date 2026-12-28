"""Check the finite window probabilities against the verified Lean stack.

The independent Python calculation works with a tree of exact run transforms.
Compare integer denominators and numerators before computing any ratios.
"""

from itertools import groupby
from math import sqrt
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
EXE = ROOT / "lean" / ".lake" / "build" / "bin" / "windowCounts"
sys.path.insert(0, str(ROOT / "paper" / "anc"))
from observations import PHI, examples, observed


def check(n, widths, expected):
    command = [EXE, str(n), *map(str, widths)]
    rows = subprocess.check_output(command, text=True).splitlines()
    for s, line in zip(widths, rows, strict=True):
        row = tuple(map(int, line.split()))
        totals = expected(s)
        if row != (n, s, *totals):
            raise ValueError(f"Mismatch for n={n}, s={s}: {row} vs {totals}")
    return len(rows)


def small():
    checked = 0
    x = [1]
    for n in range(1, 21):
        if n <= 12:
            widths = range(1, len(x) + 1)
        else:
            widths = sorted({1, 2, 3, 47, len(x) // 3, len(x) - 1, len(x)})

        def direct(s):
            total = len(x) + 1 - s
            return total, sum(5 in x[i:i+s] for i in range(total))

        checked += check(n, widths, direct)
        x += [len(list(group)) for _, group in groupby(x)]
    print(f"Matched {checked} direct counts in generations 1 through 20.", flush=True)


def curves():
    plotted = 0
    checked = 0
    for k, target, n, _, length, gaps in examples():
        root = sqrt(2**k)
        widths = {round(PHI ** (z * root)) for z in (0.5, 1, 2, 3)}
        if target == 0 and k in (5, 8):
            grid = {round(PHI ** (i / 200 * root)) for i in range(801)}
            plotted += len(grid)
            widths.update(grid)

        def exact(s):
            total = length + 1 - s
            avoid = sum(max(0, d + 1 - s)*v for d, v in gaps.items())
            if observed(length, gaps, s) != (total - avoid) / total:
                raise ValueError("Plotting probability differs from gap count")
            if n == 937 and s in (47, 4870847):
                # Nearest hundredth of one percent, using only integers.
                rounded = (20000 * (total - avoid) + total) // (2 * total)
                if rounded != {47: 2724, 4870847: 8708}[s]:
                    raise ValueError("Check the percentages in Section 8")
            return total, total - avoid

        checked += check(n, sorted(widths), exact)
        print(f"Matched {len(widths)} shared-tree counts at n={n}.", flush=True)
    print(f"Matched {checked} cases, including all {plotted} plotted pairs.")


if __name__ == "__main__":
    small()
    curves()
