#!/usr/bin/env python3
"""Girth, deletion-word and signed-trail checks for the large-dimension theorem."""

from collections import defaultdict
from itertools import combinations, permutations
from math import factorial

from boards import disjoint_union, peripheral, tetrahedron, verify
from five_factor_upper import tree_ball, voltage_cover


def word_certificate(d, g):
    """Check all generator involutions and all reduced root images up to depth g."""
    words = [()]
    for depth in range(g):
        words += [
            w + (p,)
            for w in words
            if len(w) == depth
            for p in range(d)
            if not w or w[-1] != p
        ]
    index = {w: i for i, w in enumerate(words)}

    def step(w, p):
        if w and w[-1] == p:
            return w[:-1]
        return w + (p,) if len(w) < g else w

    generators = [[index[step(w, p)] for w in words] for p in range(d)]
    for gen in generators:
        assert all(gen[gen[i]] == i for i in range(len(words)))
    for i, w in enumerate(words):
        dest = 0
        for p in w:
            dest = generators[p][dest]
        assert dest == i
    return len(words)


def trail_checks():
    rows, dims = disjoint_union([tetrahedron(), peripheral()])
    cols = [
        [tuple(r for r, row in enumerate(rows) if row[p] == c) for c in range(n)]
        for p, n in enumerate(dims)
    ]
    count = 0
    for k in range(1, 4):
        forced = {}
        for x, row in enumerate(rows):
            for i, c in enumerate(row):
                if len(cols[i][c]) != 1:
                    continue
                for word in permutations([p for p in range(4) if p != i], k):
                    z = x
                    edges = []
                    response = {x: 1}
                    for p in word:
                        col = rows[z][p]
                        ends = cols[p][col]
                        if len(ends) != 2:
                            break
                        response = {v: -t for v, t in response.items()}
                        for v in ends:
                            response[v] = response.get(v, 0) + 1
                        edges.append((p, col))
                        z = sum(ends) - z
                    else:
                        assert {v: t for v, t in response.items() if t} == {z: 1}
                        key = (
                            i,
                            tuple(sorted(word[::2])),
                            tuple(sorted(word[1::2])),
                            z,
                        )
                        value = (x, tuple(sorted(edges)))
                        assert forced.setdefault(key, value) == value
                        count += 1
    assert count == 276
    # Exercise the multiplicity bound on Euler trails with revisits.
    edges = list(combinations(range(5), 2))
    groups = defaultdict(int)

    def extend(v, used, verts, k, z):
        if k:
            r = k + 1 - len(verts)
            key = (z, used)
            groups[key] += 1
            assert groups[key] <= k ** (2 * r + 1)
        if k == 6:
            return
        for j, (a, b) in enumerate(edges):
            if not used >> j & 1 and v in (a, b):
                w = a + b - v
                extend(w, used | 1 << j, verts | {w}, k + 1, z)

    for z in range(5):
        extend(z, 0, {z}, 0, z)
    assert len(groups) == 1285 and max(groups.values()) == 8
    k = 64
    assert 4 * k ** (2 * (k // 8) + 1) * 10**30 < factorial(k // 2) ** 2
    return count, len(groups), max(groups.values())


def matchings(seq):
    if not seq:
        yield ()
        return
    x = seq[0]
    for j in range(1, len(seq)):
        for tail in matchings(seq[1:j] + seq[j + 1 :]):
            yield ((x, seq[j]),) + tail


def small_cubic():
    # Incidence between pairs of six letters and perfect matchings on them.
    pairs = list(combinations(range(6), 2))
    right = list(matchings(tuple(range(6))))
    adj = [[j for j, m in enumerate(right) if p in m] for p in pairs]
    rows = [[] for _ in range(30)]
    for color in range(3):
        mate = {}

        def extend(i, visited):
            for j in adj[i]:
                if j in visited:
                    continue
                visited.add(j)
                if j not in mate or extend(mate[j], visited):
                    mate[j] = i
                    return True
            return False

        assert all(extend(i, set()) for i in range(15))
        for j, i in mate.items():
            rows[i].append(i)
            rows[15 + j].append(i)
            adj[i].remove(j)
    return [tuple(r) for r in rows]


def finite_puncturings():
    """Small matchings boards and explicit two-vertex voltage covers."""
    cubic = small_cubic()
    cubic_results = []
    for blocks in [[cubic], [cubic[1:]], [cubic[1:], cubic[1:]]]:
        board, orders = disjoint_union(blocks)
        cubic_results.append(verify(board, orders, True))
    assert cubic_results == [(15**3, 13), (15**3, 13), (30**3, 13)]
    voltages = {
        4: [
            (202, 467, 114, 828),
            (180, 2, 645, 237),
            (644, 299, 239, 628),
            (411, 212, 415, 354),
        ],
        5: [
            (420, 708, 423, 653),
            (344, 15, 382, 923),
            (599, 658, 51, 905),
            (81, 159, 759, 20),
            (258, 147, 691, 425),
        ],
        6: [
            (28, 825, 969, 371),
            (882, 13, 830, 352),
            (327, 906, 824, 697),
            (12, 833, 867, 317),
            (231, 255, 496, 648),
            (783, 10, 467, 841),
        ],
    }
    balls = []
    for degree, matrices in voltages.items():
        graph = voltage_cover(2, [(0, 1)] * degree, matrices)
        balls.append(tree_ball(graph, 0, degree))
    assert balls == [161, 1706, 23437]
    # On the alternating 12-cycle holes at distance two allow two opposite transfers.
    holes = {0, 2, 6, 8}
    signed = {j: sign for j, sign in [(0, 1), (1, -1), (6, -1), (7, 1)]}
    for row in set(range(12)) - holes:
        assert signed.get((row - 1) % 12, 0) + signed.get(row, 0) == 0
    assert all(
        sorted(sign for j, sign in signed.items() if j % 2 == p) == [-1, 1]
        for p in range(2)
    )
    return cubic_results, balls


def run():
    for d in range(3, 65):
        word = [p for j in range(d) for p in (j, (j + 2) % d)]
        assert all(p != r for p, r in zip(word, word[1:]))
        assert sorted(word[::2]) == sorted(word[1::2]) == list(range(d))
    sizes = [word_certificate(3, 6), word_certificate(4, 6)]
    assert sizes == [190, 1457]
    count, groups, multiplicity = trail_checks()
    cubic, regular = finite_puncturings()
    return {
        "reduced_word_counts": sizes,
        "balanced_deletion_words": [3, 64],
        "cubic_puncturings": cubic,
        "regular_cover_balls": regular,
        "telescoping_trails": count,
        "euler_groups": groups,
        "maximum_sample_multiplicity": multiplicity,
        "gap_at_dimension_2048_below": "1e-30",
    }


if __name__ == "__main__":
    from pprint import pprint

    if not __debug__:
        raise SystemExit("Run with Python assertions enabled.")
    pprint(run())
