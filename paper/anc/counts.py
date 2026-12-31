"""Stream exact histograms for OEIS A306211, with no large words.

Each scale holds a partial binomial sum and its last term. The correction
uses equation (filter) in the proof of the generating function. The four
remaining counts use the fourth differences and the row-one identities.
Only the final decimal displays use floating-point arithmetic.
"""

from dataclasses import dataclass
from itertools import count, islice
from math import erfc, exp, log, pi, sqrt
from typing import Iterator


@dataclass
class Scale:
    cutoff: int
    total: int = 1
    last: int = 0

    def advance(self, b: int) -> int:
        """Return the sum through cutoff at elapsed time b, from b-1."""
        if b:
            self.total = 2 * self.total - self.last
        if b == self.cutoff:
            self.last = 1
        elif b > self.cutoff:
            self.last, rem = divmod(self.last * b, b - self.cutoff)
            assert rem == 0
        return self.total


def fives() -> Iterator[int]:
    """Yield C_5(n) from n=1. The negative-time coefficients are zero."""
    scales = {}
    k = 3
    f1 = f2 = f3 = f4 = f5 = 0
    for n in count(1):
        if n == 2**k + k + 3:
            scales[n] = Scale(2**k + 1)
            k += 1
        j = sum(row.advance(n - a) for a, row in scales.items())
        seed = max(n - 11, 0) - max(n - 12, 0) + max(n - 13, 0) + max(n - 14, 0)
        impulse = -(n in scales) + 2 * (n - 1 in scales) + (n - 2 in scales) + (n - 4 in scales)
        f = seed + impulse + 3 * f1 - 2 * f2 - 2 * f3 + 3 * f4 - f5
        yield j + f
        f1, f2, f3, f4, f5 = f, f1, f2, f3, f4


def final(n: int) -> int:
    """The last symbol of W_n, n >= 11."""
    k = n.bit_length() - 1
    while 2**k + k + 5 > n:
        k -= 1
    index = n - (2**k + k + 5)
    if index == 0:
        return 4
    return 3 if index % 2 == 0 and index < 2**k else 1


def advance(differences: list[int], fourth: int) -> None:
    for j in range(3):
        differences[j] += differences[j + 1]
    differences[3] += fourth


def histograms() -> Iterator[tuple[int, ...]]:
    """Yield (n, length, ones, twos, threes, fours, fives) from n=12."""
    stream = islice(fives(), 11, None)
    length, following = 260, 416
    two, four = [50, 16, 5, 1], [23, 18, 8, 2]
    three, five, score = 16, next(stream), 4
    for n in count(12):
        one = length - two[0] - three - four[0] - five
        yield n, length, one, two[0], three, four[0], five
        new_five = next(stream)
        d5 = new_five - five
        score += final(n + 1) != 1
        second = following + length - 2 * d5 + two[1] - four[1] - score
        twice = 2 * length - following - two[1] - 3 * four[1] - 4 * d5
        assert twice % 2 == 0
        three += twice // 2
        length, following, five = following, second, new_five
        hit = int(final(n + 4) == 4)
        advance(two, hit)
        advance(four, (final(n + 3) == 3) + hit - (final(n + 3) == 4))


PHI = (1 + sqrt(5)) / 2
TAU = PHI**2
SIGMA = sqrt(PHI**3)
CENTER = 1 + TAU
ALPHA = log(PHI, 2)


def root(f, a, b):
    assert f(a) < 0 < f(b)
    for _ in range(60):
        mid = (a + b) / 2
        if f(mid) < 0:
            a = mid
        else:
            b = mid
    return (a + b) / 2


CROSSING = root(
    lambda t: (t - 2) * log(2 * (t - 2)) - (t - 1) * log(t - 1), CENTER, 6
)
YSTAR = root(
    lambda y: y * (PHI + erfc(y / sqrt(2)) / 2) - exp(-y*y/2) / sqrt(2*pi), 0, 1
)
LOWER = 2 * PHI * CENTER**ALPHA / sqrt(5)
SHARP = sqrt(5 * PHI * CENTER) * YSTAR / 2


if __name__ == "__main__":
    rate = (1 - 2 / CROSSING) * log(2)
    print(f"lambda={CROSSING:.10f}, growth={exp(rate):.10f}, exponent={rate/log(PHI):.10f}")
    print(f"A={LOWER:.10f}, phi*A={PHI*LOWER:.10f}, y*={YSTAR:.10f}, sharp={SHARP:.10f}")
    for row in islice(histograms(), 9):
        print(*row)
