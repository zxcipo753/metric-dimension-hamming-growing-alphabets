#!/usr/bin/env python3
"""Exact dual certificates for the five-dimensional lower bound."""

from fractions import Fraction
from functools import lru_cache
from itertools import combinations, permutations, product


# The denominator, type prices, and ordered (type, peg) prices in lexicographic
# order. Unlisted five-peg orbits use the elementary type prices in certificate().
EXCEPTIONAL_PRICES = {
    "2111000031": (
        40,
        (5, 2, 36, 28, 44),
        (0, 5, 0, 5, 0, 2, 2, 0, 15, 3, 18, 18, 14, 14, 7, 7, 15, 14, 15, 15),
    ),
    "2111002031": (
        40,
        (5, 5, 30, 30, 45),
        (0, 5, 0, 5, 0, 5, 0, 5, 15, 0, 15, 15, 15, 15, 5, 10, 15, 15, 15, 15),
    ),
    "2111003001": (
        40,
        (11, 8, 32, 14, 50),
        (11, 0, 0, 11, 0, 8, 0, 8, 12, 4, 16, 16, 7, 7, 7, 0, 17, 16, 17, 17),
    ),
    "2111003010": (
        40,
        (11, 8, 34, 12, 50),
        (11, 0, 0, 11, 0, 0, 8, 8, 12, 5, 17, 17, 6, 6, 6, 0, 17, 16, 17, 17),
    ),
    "2111003011": (
        40,
        (8, 8, 22, 29, 48),
        (0, 8, 0, 8, 0, 8, 8, 0, 11, 0, 11, 11, 16, 16, 13, 0, 16, 16, 16, 16),
    ),
    "2111003012": (
        40,
        (8, 8, 17, 34, 48),
        (0, 7, 1, 8, 0, 8, 8, 0, 3, 14, 17, 0, 16, 15, 18, 3, 16, 16, 16, 16),
    ),
    "2111003031": (
        40,
        (8, 8, 32, 19, 48),
        (0, 8, 0, 8, 0, 8, 0, 8, 16, 0, 16, 16, 11, 8, 8, 3, 16, 16, 16, 16),
    ),
    "2111043111": (
        40,
        (44, 0, 11, 32, 28),
        (6, 16, 22, 22, 0, 0, 0, 0, 1, 5, 5, 6, 16, 13, 16, 3, 14, 13, 14, 1),
    ),
    "2111300010": (
        40,
        (8, 11, 32, 14, 50),
        (8, 8, 0, 0, 0, 0, 11, 11, 16, 0, 16, 16, 7, 0, 7, 7, 16, 17, 17, 17),
    ),
    "2111300100": (
        40,
        (8, 8, 29, 22, 48),
        (0, 8, 8, 0, 0, 8, 0, 8, 16, 0, 13, 16, 11, 3, 8, 11, 16, 16, 16, 16),
    ),
    "2111300110": (
        40,
        (8, 8, 22, 32, 45),
        (8, 8, 0, 0, 0, 0, 8, 8, 11, 0, 11, 11, 16, 3, 13, 16, 16, 16, 13, 16),
    ),
    "2111300130": (
        40,
        (8, 9, 20, 30, 48),
        (0, 8, 0, 8, 0, 0, 9, 9, 0, 10, 10, 10, 16, 15, 1, 14, 16, 16, 16, 16),
    ),
    "2111300410": (
        40,
        (3, 6, 46, 31, 29),
        (0, 3, 3, 0, 0, 2, 6, 4, 8, 15, 23, 23, 14, 15, 2, 17, 14, 15, 0, 15),
    ),
    "2111303031": (
        40,
        (22, 8, 29, 8, 48),
        (11, 11, 0, 11, 0, 8, 0, 8, 0, 16, 16, 13, 8, 8, 0, 0, 16, 16, 16, 16),
    ),
    "2111303130": (
        40,
        (28, 10, 20, 9, 48),
        (14, 14, 0, 14, 0, 10, 0, 10, 1, 9, 10, 10, 9, 9, 0, 0, 16, 16, 16, 16),
    ),
    "2111303132": (
        40,
        (38, 8, 17, 5, 47),
        (16, 19, 3, 19, 0, 8, 0, 8, 1, 16, 15, 2, 5, 5, 0, 0, 16, 16, 16, 15),
    ),
    "2111303431": (
        40,
        (38, 17, 18, 6, 36),
        (19, 19, 0, 19, 0, 17, 14, 3, 0, 15, 15, 3, 6, 6, 0, 0, 18, 18, 3, 15),
    ),
    "2111323031": (
        40,
        (32, 8, 19, 8, 48),
        (16, 13, 3, 16, 0, 8, 8, 0, 8, 0, 11, 11, 8, 0, 8, 0, 16, 16, 16, 16),
    ),
    "2111323130": (
        40,
        (30, 8, 16, 11, 50),
        (15, 15, 3, 12, 0, 0, 8, 8, 8, 0, 8, 8, 11, 0, 11, 0, 17, 16, 17, 17),
    ),
    "2111323431": (
        40,
        (50, 8, 22, 11, 24),
        (16, 17, 17, 17, 0, 8, 0, 8, 11, 0, 11, 11, 11, 0, 11, 0, 12, 12, 0, 12),
    ),
    "2111340111": (
        40,
        (40, 0, 20, 30, 25),
        (5, 20, 20, 15, 0, 0, 0, 0, 5, 10, 5, 15, 15, 0, 15, 15, 5, 13, 20, 7),
    ),
    "2111343031": (
        40,
        (29, 5, 30, 5, 46),
        (15, 0, 15, 14, 0, 5, 3, 2, 0, 15, 15, 15, 5, 5, 0, 0, 23, 15, 23, 8),
    ),
    "2111343130": (
        40,
        (23, 5, 29, 15, 43),
        (15, 8, 8, 7, 0, 5, 0, 5, 5, 12, 17, 12, 15, 15, 0, 0, 20, 5, 23, 18),
    ),
    "2111343132": (
        40,
        (45, 5, 20, 5, 40),
        (15, 15, 15, 15, 0, 0, 5, 5, 5, 15, 15, 5, 5, 0, 5, 0, 20, 15, 20, 5),
    ),
    "2111343431": (
        40,
        (45, 8, 32, 8, 22),
        (16, 13, 16, 16, 0, 8, 0, 8, 0, 16, 16, 16, 8, 0, 8, 0, 11, 11, 11, 0),
    ),
    "2112002031": (
        40,
        (6, 14, 14, 30, 51),
        (6, 0, 0, 6, 7, 7, 7, 7, 0, 14, 14, 0, 15, 15, 15, 0, 15, 18, 18, 18),
    ),
    "2112042130": (
        40,
        (15, 14, 14, 36, 36),
        (7, 8, 14, 1, 0, 0, 14, 14, 14, 0, 14, 0, 18, 18, 10, 8, 18, 18, 18, 0),
    ),
    "2112300130": (
        40,
        (8, 8, 32, 19, 48),
        (8, 8, 0, 0, 0, 0, 8, 8, 0, 16, 16, 16, 11, 8, 3, 8, 16, 16, 16, 16),
    ),
    "2112302100": (
        40,
        (20, 5, 5, 40, 45),
        (15, 15, 5, 5, 0, 0, 5, 5, 0, 5, 5, 0, 20, 5, 15, 20, 15, 15, 15, 15),
    ),
    "2112342000": (
        40,
        (5, 40, 20, 20, 30),
        (5, 0, 0, 5, 0, 20, 20, 20, 10, 5, 20, 5, 15, 0, 15, 5, 15, 15, 15, 0),
    ),
    "2112342100": (
        40,
        (29, 15, 5, 43, 23),
        (17, 12, 12, 5, 15, 0, 0, 15, 0, 4, 5, 1, 23, 8, 15, 20, 8, 15, 15, 0),
    ),
}


@lru_cache(None)
def arrows(d):
    """List pairwise intersecting arrows and their forced pair owners."""
    pairs = list(combinations(range(d), 2))
    possible = []
    for targets in product(*[[-1] + [i for i in range(d) if i != p] for p in range(d)]):
        arcs = [(p, i) for p, i in enumerate(targets) if i >= 0]
        if any(set(a).isdisjoint(b) for a, b in combinations(arcs, 2)):
            continue
        needed = [
            (pairs.index((p, r)), i)
            for i in range(d)
            for p, r in combinations([p for p, j in arcs if j == i], 2)
        ]
        possible.append((arcs, needed))
    return possible


@lru_cache(None)
def clique_tests(d):
    pairs = list(combinations(range(d), 2))
    return [
        (i, sub, tuple(pairs.index(pair) for pair in combinations(sub, 2)))
        for i in range(d)
        for k in range(d)
        for sub in combinations([p for p in range(d) if i != p], k)
    ]


def orbits(d):
    """Yield the least assignment in each orbit under simultaneous peg relabeling."""
    D = range(d)
    pairs = list(combinations(D, 2))
    relabel = [
        (p, [pairs.index(tuple(sorted((p[i], p[j])))) for i, j in pairs])
        for p in permutations(D)
    ]
    seen = set()
    for own in product(*[[i for i in D if i not in edge] for edge in pairs]):
        if own in seen:
            continue
        for perm, dest in relabel:
            y = list(own)
            for j, idx in enumerate(dest):
                y[idx] = perm[own[j]]
            seen.add(tuple(y))
        yield own
    assert len(seen) == (d - 2) ** len(pairs)


def certificate(d, own):
    """Check all row inequalities for an ownership pattern and return its type price."""
    legal = [
        (i, set(t))
        for i, t, edges in clique_tests(d)
        if all(own[e] == i for e in edges)
    ]
    keys = [(i, p) for i in range(d) for p in range(d) if i != p]
    entry = EXCEPTIONAL_PRICES.get("".join(map(str, own)))
    if entry is None:
        k = [max(len(t) for j, t in legal if j == i) for i in range(d)]
        den = 9
        per_type = [0 if z == 4 else 2 if z == 3 else 3 for z in k]
        h = [(4 - z) * v for z, v in zip(k, per_type)]
        weights = [per_type[i] for i, p in keys]
    else:
        den, h, weights = entry
    assert (
        den > 0
        and len(h) == d
        and len(weights) == len(keys)
        and min((*h, *weights)) >= 0
    )
    w = dict(zip(keys, weights))
    for i, t in legal:
        assert h[i] <= sum(w[i, p] for p in range(d) if p != i and p not in t)
    assert all(3 * v <= den + h[p] for (i, p), v in w.items())
    for arcs, needed in arrows(d):
        if all(own[e] == i for e, i in needed):
            assert sum(w[i, p] for p, i in arcs) <= den
    assert 8 * sum(h) >= 23 * den
    return Fraction(sum(h), den)


def run():
    represented = set()
    prices = []
    for owner in orbits(5):
        prices.append(certificate(5, owner))
        key = "".join(map(str, owner))
        if key in EXCEPTIONAL_PRICES:
            represented.add(key)
    count = len(prices)
    assert count == 513 and len(represented) == 31
    assert represented == set(EXCEPTIONAL_PRICES)
    minimum = min(prices)
    bound = 2 * (5 + minimum) / (6 + minimum)
    assert minimum == Fraction(23, 8) and bound == Fraction(126, 71)
    return {
        "assignments": 3**10,
        "orbits": count,
        "exceptional_orbits": len(represented),
        "ordinary_orbits": count - len(represented),
        "minimum_total_type_price": str(minimum),
        "lower_bound": str(bound),
    }


if __name__ == "__main__":
    from pprint import pprint

    if not __debug__:
        raise SystemExit("Run with Python assertions enabled.")
    pprint(run())
