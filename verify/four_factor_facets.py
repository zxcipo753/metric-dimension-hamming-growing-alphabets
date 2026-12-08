#!/usr/bin/env python3
"""Integer discharging certificates for the two source tournaments."""

from collections import Counter
from itertools import combinations, combinations_with_replacement, product

PEGS = range(4)
PAIRS = list(combinations(PEGS, 2))

# Capacities are in sixths of a color. The cyclic row score is multiplied by two.
# S[p][i] is the sequence of spoke prices at grades 0,1,2 (only 0 off the peers).
# F[p,i] is the correction for an internal peer edge at a peripheral row.
CERTIFICATES = [
    (
        "transitive",
        (2, 1, 1, 0, 0, 0),
        (4, 6, 6, 6),
        13,
        1,
        [
            [(), (1,), (4,), (4,)],
            [(0,), (), (2, 2, 0), (2, 2, 0)],
            [(0,), (4, 5, 6), (), (4, 2, 0)],
            [(0,), (2, 5, 6), (4, 2, 6), ()],
        ],
        {(1, 2): 4, (1, 3): -2, (2, 1): 1, (2, 3): -2, (3, 1): 1, (3, 2): -2},
    ),
    (
        "cyclic",
        (3, 1, 2, 0, 0, 0),
        (78, 114, 116, 108),
        247,
        2,
        [
            [(), (99,), (57,), (153,)],
            [(0,), (), (114, 171, 228), (99, 27, 0)],
            [(0,), (99, 117, 0), (), (81, 27, 180)],
            [(0,), (117, 117, 216), (114, 171, 0), ()],
        ],
        {(1, 2): -171, (1, 3): 153, (2, 1): 99, (2, 3): -27, (3, 1): -117, (3, 2): 57},
    ),
]


def allowed(owner, i, labels):
    return all(
        owner[PAIRS.index(pair)] == i for pair in combinations(sorted(labels), 2)
    )


def one_direction(left, right):
    """A grade-two arm continues across a 0-edge into a grade-one or -two arm."""
    for p, i, g in left:
        if g == 2:
            for r, j, h in right:
                if h and len({i, 6 - p - i, 0, 6 - r - j}) == len({0, p, r, j}) == 4:
                    return True
    return False


def verify_certificate(name, owner, weight, bound, den, spoke, correction):
    """Compare scores with charges at typed rows, single centers and paired centers."""
    typed_count = center_count = standalones = 0
    typed_margin = single_margin = pair_margin = None

    def score(capacity):
        return den * (sum(w * c for w, c in zip(weight, capacity)) - 6 * bound)

    for i in PEGS:
        labels = [p for p in PEGS if p != i]
        for states in product(("I", "S", "L"), repeat=3):
            position = dict(zip(labels, states))
            internal = {p for p in labels if position[p] == "I"}
            if not allowed(owner, i, internal):
                continue
            peers = sorted(p for p in internal if p and i)
            for flags in product((0, 1), repeat=len(peers)):
                partner_zero = dict(zip(peers, flags))
                allowance = sum(
                    correction[p, i] * (int(0 in internal) - partner_zero[p])
                    for p in peers
                )
                for p in labels:
                    if position[p] == "S":
                        grade = 0
                        if p and i and 6 - p - i in internal:
                            grade = 1 + partner_zero[6 - p - i]
                        allowance += spoke[p][i][grade]
                capacity = [
                    6 if p == i else 2 if position[p] == "L" else 3 for p in PEGS
                ]
                margin = allowance - score(capacity)
                assert margin >= 0, (name, i, states, flags)
                typed_margin = (
                    margin if typed_margin is None else min(typed_margin, margin)
                )
                typed_count += 1

    worst = {}
    targets = [[i for i in PEGS if i != p] + ["T", "L"] for p in PEGS]
    for row in product(*targets):
        arcs = [(p, i) for p, i in enumerate(row) if isinstance(i, int)]
        if any(set(x).isdisjoint(y) for x, y in combinations(arcs, 2)):
            continue
        if not all(allowed(owner, i, [p for p, j in arcs if j == i]) for i in PEGS):
            continue
        grades = [range(3) if p and i else range(1) for p, i in arcs]
        for flags in product(*grades):
            center_count += 1
            adjusted = score([2 if t == "L" else 3 for t in row])
            adjusted += sum(spoke[p][i][g] for (p, i), g in zip(arcs, flags))
            if row[0] != "T":
                assert adjusted <= 0, (name, row, flags)
                single_margin = (
                    -adjusted
                    if single_margin is None
                    else min(single_margin, -adjusted)
                )
                standalones += 1
            else:
                signature = tuple((p, i, g) for (p, i), g in zip(arcs, flags) if g)
                worst[signature] = max(worst.get(signature, adjusted), adjusted)

    pairs = blocked = 0
    for left, right in combinations_with_replacement(sorted(worst), 2):
        if one_direction(left, right) or one_direction(right, left):
            blocked += 1
            continue
        margin = -worst[left] - worst[right]
        assert margin >= 0, (name, left, right)
        pair_margin = margin if pair_margin is None else min(pair_margin, margin)
        pairs += 1
    counts = (typed_count, center_count, standalones, len(worst), pairs, blocked)
    margins = (typed_margin, single_margin, pair_margin)
    assert counts == (123, 1053, 702, 65, 620, 1525)
    assert margins == (0, 0, 0)
    return dict(
        zip(
            (
                "typed_profiles",
                "center_profiles",
                "single_centers",
                "link_signatures",
                "allowed_pairs",
                "forbidden_pairs",
            ),
            counts,
        ),
        minimum_slacks=list(margins),
    )


def run():
    assignments = product(*[[i for i in PEGS if i not in pair] for pair in PAIRS])
    tournaments = Counter(
        tuple(sorted(owner.count(i) for i in PEGS)) for owner in assignments
    )
    assert tournaments == {
        (0, 1, 2, 3): 24,
        (1, 1, 1, 3): 8,
        (1, 1, 2, 2): 24,
        (0, 2, 2, 2): 8,
    }
    results = {c[0]: verify_certificate(*c) for c in CERTIFICATES}
    results["tournaments_by_sorted_wins"] = {
        ",".join(map(str, w)): n for w, n in tournaments.items()
    }
    previous, following = {1: 3, 2: 1, 3: 2}, {1: 2, 2: 3, 3: 1}
    spoke_lists = 0
    for heads in product((-1, 1, 2, 3), repeat=4):
        arcs = [(p, i) for p, i in enumerate(heads) if i >= 0]
        if any(p == i for p, i in arcs) or any(
            set(a).isdisjoint(b) for a, b in combinations(arcs, 2)
        ):
            continue
        if any(
            heads[previous[i]] == i and (heads[0] == i or heads[following[i]] == i)
            for i in previous
        ):
            continue
        primary = sum(heads[previous[i]] == i for i in previous)
        lateral = sum(heads[following[i]] == i for i in following)
        assert primary + lateral <= 3
        if heads[0] >= 0:
            assert primary <= 1 and primary + lateral <= 2
        spoke_lists += 1
    assert spoke_lists == 36
    results["cyclic_diagonal_spoke_lists"] = spoke_lists
    return results


if __name__ == "__main__":
    from pprint import pprint

    if not __debug__:
        raise SystemExit("Run with Python assertions enabled.")
    pprint(run())
