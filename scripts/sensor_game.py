"""Query counts for the sparse sensor game, in exact arithmetic.

    python3 scripts/sensor_game.py HYPOTHESES ERROR RANGE

Numbers may be written as 6, 6.01 or 601/100 and are read exactly. For small games the
script plays the three-query strategy against every hypothesis and every kind of reply.
This checks the examples. The general statements are proved in Lean.
"""

import argparse
from fractions import Fraction as Q


def meets(a, b):
    return a[0] <= b[1] and b[0] <= a[1]


def sample_replies(bands):
    """One reply from every cell that the band endpoints cut out of the line."""
    ends = sorted({v for band in bands for v in band})
    return ends + [(a + b) / 2 for a, b in zip(ends, ends[1:])]


def selector_game(m, e, d):
    """Two selectors, then the cell they point to. Works for d > 2e(m-1)."""
    code = [(i * d / (m - 1) - e, i * d / (m - 1) + e) for i in range(m)]
    wide = (-e, d + e)

    def bands(query):
        if query == "row":
            return code, [wide] * m
        if query == "column":
            return [wide] * m, code
        r, c = query
        return (
            [code[1] if i == r else wide for i in range(m)],
            [code[0] if j == c else wide for j in range(m)],
        )

    def pick(y):
        return next((i for i, (lo, hi) in enumerate(code) if lo <= y <= hi), 0)

    def ask(replies):
        return ["row", "column", tuple(map(pick, replies))][len(replies)]

    return bands, ask


def zigzag_game(e, d):
    """The overlapping game for three hypotheses per side. Works for d > 2e."""
    s = (d - 2 * e) / 6
    top = d + e
    low, high, full = (-e, e), (d - e, top), (-e, top)

    def bands(query):
        if query == "first":
            return (
                [low, (-e, e + 6 * s), (e + 3 * s, top)],
                [(-e, e + 3 * s), (-e, e + 3 * s), high],
            )
        rows, cols = [full] * 3, [full] * 3
        if len(query) == 4:
            r, r2, c, c2 = query
            rows[r], rows[r2] = low, (e + 2 * s, top)
            cols[c2], cols[c] = high, (-e, e + 4 * s)
        else:
            rows[query[0]], cols[query[1]] = low, high
        return rows, cols

    def ask(replies):
        if not replies:
            return "first"
        v = replies[0]
        plan = (0, 1, 0, 1) if v < e + 3 * s else (1, 2, 0, 1) if v < d - e else (1, 2, 2, 0)
        if len(replies) == 1:
            return plan
        r, r2, c, c2 = plan
        z = replies[1]
        return (r, c) if z <= e else (r2, c) if z < d - e else (r2, c2)

    return bands, ask


def play(m, bands, ask):
    """Follow every reply cell. After three queries no opposite pair may survive."""

    def follow(replies, rows, cols):
        if not rows or not cols:
            return 0
        if len(replies) == 3:
            raise AssertionError(f"undecided after {replies}")
        left, right = bands(ask(replies))
        apart = [(i, j) for i in range(m) for j in range(m) if not meets(left[i], right[j])]
        assert len(apart) <= 1, f"query separates {apart}"
        count = 1
        for y in sample_replies(left + right):
            count += follow(
                replies + [y],
                [i for i in rows if left[i][0] <= y <= left[i][1]],
                [j for j in cols if right[j][0] <= y <= right[j][1]],
            )
        return count

    return follow([], list(range(m)), list(range(m)))


def constructed_cost(m, e, d):
    """Queries used by the cheapest strategy proved in the library for this range."""
    k = 1
    while 2 ** k < m:
        k += 1
    best = 2 * k  # halving, valid for every d > 2e
    for k in range(1, best // 2):
        b = 2
        while b**k < m:
            b += 1
        if d > 2 * e * (b - 1):
            best = min(best, 2 * k + 1)
    return best


def report(m, e, d):
    if m < 3 or e < 0:
        raise ValueError("need at least three hypotheses per side and a nonnegative error")
    if d <= 2 * e:
        return f"No sparse game is solvable. The range must exceed {2 * e}."
    three = 2 * e if m == 3 else 2 * e * (m - 1)
    if d <= three:
        return (
            f"Between 4 and {constructed_cost(m, e, d)} adaptive queries, {m * m} fixed.\n"
            f"Three queries need a range above {three}."
        )
    line = f"3 adaptive queries, {m * m} fixed."
    if m <= 8:
        states = play(m, *(zigzag_game(e, d) if m == 3 else selector_game(m, e, d)))
        line += f"\nPlayed out {states} positions, none left undecided."
    return line


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("hypotheses", type=int, help="hypotheses on each side")
    parser.add_argument("error", type=Q, help="error radius of a reply")
    parser.add_argument("range", type=Q, help="range of the sensor")
    args = parser.parse_args()
    try:
        print(report(args.hypotheses, args.error, args.range))
    except ValueError as problem:
        parser.error(str(problem))
