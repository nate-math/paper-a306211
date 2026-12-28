"""Independent checks for the plots, directly from the defining operation.

The shared concatenation tree adapts research/runs.py in proj-oeis.
Negative IDs denote single letters. ID 0 denotes the empty word.
A transform is exact even when a child consists of a single long run.
"""
from collections import Counter
from functools import cache
from itertools import groupby
from math import erfc, log, sqrt
import sys

from counts import CENTER, PHI, SIGMA, TAU, histograms


class Words:
    def __init__(self):
        self.nodes = [None]
        self.starts = [0]
        self.ends = [0]

    def first(self, x):
        return -x if x <= 0 else self.starts[x]

    def last(self, x):
        return -x if x <= 0 else self.ends[x]

    @cache
    def cat(self, x, y):
        if not x or not y:
            return x or y
        index = len(self.nodes)
        self.nodes.append((x, y))
        self.starts.append(self.first(x))
        self.ends.append(self.last(y))
        return index

    @cache
    def pop_first(self, x):
        if x <= 0:
            return 0
        left, right = self.nodes[x]
        return self.cat(self.pop_first(left), right)

    @cache
    def pop_last(self, x):
        if x <= 0:
            return 0
        left, right = self.nodes[x]
        return self.cat(left, self.pop_last(right))

    @cache
    def transform(self, x):
        if x <= 0:
            return -int(x != 0)
        left, right = self.nodes[x]
        u, v = self.transform(left), self.transform(right)
        if self.last(left) != self.first(right):
            return self.cat(u, v)
        run = self.last(u) + self.first(v)
        return self.cat(self.cat(self.pop_last(u), -run), self.pop_first(v))

    def read(self, x):
        if x < 0:
            yield -x
        elif x:
            for child in self.nodes[x]:
                yield from self.read(child)

    def gaps(self, word):
        """Return the histogram and the lengths of all five-free gaps."""
        # Children precede parents. Count occurrences of each subtree.
        visits = [0] * (word + 1)
        visits[word] = 1
        digits = Counter()
        for i in range(word, 0, -1):
            if visits[i]:
                for child in self.nodes[i]:
                    if child > 0:
                        visits[child] += visits[i]
                    else:
                        digits[-child] += visits[i]
        # A triple stores length, initial gap length, final gap length.
        stats = [None] * (word + 1)

        def get(i):
            if i < 0:
                return (1, 0, 0) if i == -5 else (1, 1, 1)
            return stats[i]

        counts = Counter()
        for i in range(1, word + 1):
            if not visits[i]:
                continue
            left, right = self.nodes[i]
            a, p, q = get(left)
            b, r, s = get(right)
            # Each internal gap occurs at exactly one join per occurrence.
            if q < a and r < b:
                counts[q + r] += visits[i]
            stats[i] = a + b, p if p < a else a + r, s if s < b else b + q
        length, p, q = stats[word]
        assert p < length
        counts[p] += 1
        counts[q] += 1
        assert sum((g + 1) * v for g, v in counts.items()) == length + 1
        assert sum(counts.values()) == digits[5] + 1
        assert digits.total() == length
        return digits, counts


def observed(length, counts, s):
    total = length + 1 - s
    assert 1 <= s <= length
    avoid = sum((g + 1 - s) * v for g, v in counts.items() if g >= s)
    return (total - avoid) / total


def predicted(y, z):
    def cdf(x):
        return erfc(-x / sqrt(2)) / 2

    left = TAU * cdf(-y - TAU * z / SIGMA)
    right = PHI * cdf(y - z / SIGMA)
    return 1 - (left + right) / (TAU - cdf(y))


def examples():
    # Rounding to nearest here keeps the central plots close to their labels.
    targets = {}
    for k in range(4, 9):
        m = 2**k
        for y in (-1, 0, 1):
            n = round(CENTER * m + k + 3 + y * SIGMA * sqrt(m))
            targets[n] = k, y
    end = max(targets)
    sys.setrecursionlimit(max(sys.getrecursionlimit(), end * 10))
    pool = Words()
    word = -1
    text = [1]
    stream = histograms()
    for n in range(1, end + 1):
        if n <= 20:
            assert list(pool.read(word)) == text
            if n == 11:
                runs = [len(list(g)) for _, g in groupby(text)]
                assert len(text) == 162 and sum(runs[:92]) == 150 and runs[92] == 5
            if n == 18:
                _, gaps = pool.gaps(word)
                for s in (1, 2, 5, 10, 31, 172):
                    valid = len(text) + 1 - s
                    hit = sum(5 in text[i:i+s] for i in range(valid))
                    assert observed(len(text), gaps, s) == hit / valid
            if n == 20:
                assert [text.index(i) + 1 for i in range(1, 6)] == [1, 3, 37, 60, 255]
            text += [len(list(g)) for _, g in groupby(text)]
        if n >= 12:
            index, length, *row = next(stream)
            assert n == index
        if n in targets:
            k, target = targets[n]
            digits, counts = pool.gaps(word)
            assert digits.total() == length
            assert row == [digits[i] for i in range(1, 6)]
            y = (n - CENTER * 2**k - k - 3) / (SIGMA * sqrt(2**k))
            yield k, target, n, y, length, counts
        if n < end:
            word = pool.cat(word, pool.transform(word))


if __name__ == "__main__":
    print(" k    n       y      z          width     exact   profile     error")
    for k, _, n, y, length, gaps in examples():
        for z in (0.5, 1, 2, 3):
            s = round(PHI ** (z * sqrt(2**k)))
            z = log(s, PHI) / sqrt(2**k)
            real = observed(length, gaps, s)
            limit = predicted(y, z)
            print(f"{k:2d} {n:4d} {y:7.3f} {z:6.3f} {s:14d} {real:9.5f} {limit:9.5f} {real-limit:9.5f}")
