"""Compare streamed output from Histograms.lean with two Python computations."""

from collections import Counter
from itertools import groupby
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "paper" / "anc"))
from counts import histograms


def check(last):
    if last < 20:
        raise ValueError("Use at least 20 generations")
    exact = histograms()
    word = [1]
    for n in range(1, last + 1):
        line = sys.stdin.readline()
        row = tuple(map(int, line.split()))
        if n <= 20:
            c = Counter(word)
            expected = (n, len(word), *(c[i] for i in range(1, 6)))
            if row != expected:
                raise ValueError(f"Direct enumeration differs at generation {n}")
            word = word + [len(list(g)) for _, g in groupby(word)]
        if n >= 12 and row != next(exact):
            raise ValueError(f"Python and Lean streams differ at generation {n}")
        if n % 1024 == 0:
            print(f"Compared through generation {n}.", flush=True)
    if sys.stdin.read().strip():
        raise ValueError("Unexpected extra input")
    print(f"All counts match for generations 1 through {last}.")


if __name__ == "__main__":
    check(int(sys.argv[1]))
