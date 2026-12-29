"""Possible fixed points of a record with faulty rows, in exact arithmetic.

A second derivation of the intervals in AdaptiveInference/Archive/FaultyRow.lean, checked
against explicit witness maps. All readings are twice the map output. Pass integers or
Fractions, never floats.
"""

from fractions import Fraction as Q
from itertools import combinations, product
from random import Random


def band(rows):
    """One nonempty retained set. Return None on inconsistency."""
    if not rows:
        raise ValueError("unbounded case outside this finite interval routine")
    if any(l - h > abs(x - y) for (x, l, _), (y, _, h) in product(rows, repeat=2)):
        return None
    a = max(min(l - x, Q(l + x) / 3) for x, l, h in rows)
    b = min(max(h - x, Q(h + x) / 3) for x, l, h in rows)
    return (a, b) if a <= b else None


def components(rows, k):
    if not 0 <= k < len(rows):
        raise ValueError("require 0 <= k < number of rows")
    intervals = sorted(
        b for keep in combinations(rows, len(rows) - k) if (b := band(keep))
    )
    out = []
    for a, b in intervals:
        if out and out[-1][1] >= a:
            out[-1] = (out[-1][0], max(out[-1][1], b))
        else:
            out.append((a, b))
    return out


def witness(rows, p):
    anchors = [*rows, (p, 2 * p, 2 * p)]

    def g(t):
        return max(lo - abs(t - x) for x, lo, _ in anchors)

    return g(p) == 2 * p and all(l <= g(x) <= h for x, l, h in rows)


def check():
    rng = Random(1729)
    count = 0
    for _ in range(150):
        rows = []
        for i in range(rng.randrange(2, 6)):
            x, l = rng.randrange(-6, 7), rng.randrange(-9, 10)
            rows.append((x, l, l + rng.randrange(8)))
        k = rng.randrange(min(3, len(rows)))
        ans = components(rows, k)
        for p in (Q(i, 3) for i in range(-30, 31)):
            actual = any(witness(s, p) for s in combinations(rows, len(rows) - k))
            assert actual == any(a <= p <= b for a, b in ans), (rows, k, p, ans)
            count += 1
    for i in range(70, 101):
        u = Q(i, 10)
        rows = [(0, 2, 3), (1, 13, 15), (6, 0, u)]
        expected = [(Q(2, 3), 3)] + ([(Q(14, 3), (u + 6) / 3)] if u >= 8 else [])
        assert components(rows, 1) == expected
        assert components(rows, 0) == []
    assert band([(0, 4, 3)]) is None
    assert components([(0, 0, 0), (0, 0, 0), (0, 2, 2)], 1) == [(0, 0)]
    print(
        f"PASS {count} grid comparisons, 31 transition values, malformed and duplicate rows"
    )


if __name__ == "__main__":
    check()
