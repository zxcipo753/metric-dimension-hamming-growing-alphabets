"""Affine lines, explicit matrix voltages, tree balls and five-peg transfer masks."""

from fractions import Fraction
from itertools import combinations, product
from boards import closure, partial_masks, tetrahedron

PRIME = 1009
IDENTITY = (1, 0, 0, 1)


def multiply(u, v):
    a, b, c, d = u
    e, f, g, h = v
    return (
        (a * e + b * g) % PRIME,
        (a * f + b * h) % PRIME,
        (c * e + d * g) % PRIME,
        (c * f + d * h) % PRIME,
    )


def tree_ball(adj, root, radius):
    """Verify that every reduced walk through the given depth has a different endpoint."""
    seen = {(root, IDENTITY)}
    frontier = [(root, IDENTITY, None)]
    for _ in range(radius):
        new = []
        for u, value, previous in frontier:
            for v, edge, mat in adj[u]:
                if edge == previous:
                    continue
                out = multiply(value, mat)
                assert (v, out) not in seen, (root, radius)
                seen.add((v, out))
                new.append((v, out, edge))
        frontier = new
    return len(seen)


# Oriented from a row to its class, in partition, class, then row order.
VOLTAGES = [
    (542, 142, 230, 427),
    (931, 545, 440, 483),
    (815, 271, 845, 796),
    (644, 858, 215, 100),
    (629, 174, 942, 421),
    (572, 505, 710, 805),
    (303, 78, 519, 410),
    (9, 822, 769, 166),
    (919, 848, 179, 522),
    (241, 78, 740, 273),
    (324, 286, 848, 870),
    (57, 976, 933, 876),
    (18, 227, 758, 198),
    (438, 790, 750, 65),
    (625, 8, 703, 9),
    (275, 310, 685, 996),
    (883, 827, 232, 231),
    (480, 913, 963, 108),
    (384, 662, 725, 748),
    (894, 487, 908, 261),
    (575, 76, 602, 971),
    (575, 454, 306, 110),
    (26, 205, 885, 303),
    (904, 526, 697, 996),
]


def voltage_cover(vertices, edges, matrices):
    """Lift each oriented edge by right multiplication and its inverse."""
    assert len(matrices) == len(edges)
    adj = [[] for _ in range(vertices)]
    for label, ((u, v), mat) in enumerate(zip(edges, matrices)):
        a, b, c, d = mat
        assert (a * d - b * c) % PRIME == 1
        inv = (d, -b % PRIME, -c % PRIME, a)
        assert multiply(mat, inv) == IDENTITY
        adj[u].append((v, label, mat))
        adj[v].append((u, label, inv))
    return adj


def run():
    # Every two of these triple classes have at most one tetrahedron in common.
    points = list(product(range(3), repeat=2))
    lines = [
        [
            {(x, y) for x, y in points if (x if slope == 3 else y - slope * x) % 3 == j}
            for j in range(3)
        ]
        for slope in range(4)
    ]
    all_lines = sum(lines, [])
    assert all(len(line) == 3 for line in all_lines)
    assert all(
        sum(point in line for line in family) == 1
        for point in points
        for family in lines
    )
    assert max(len(a & b) for a, b in combinations(all_lines, 2)) == 1
    assert min(len(a ^ b) for a, b in combinations(all_lines, 2)) == 4
    base_masks = partial_masks(tetrahedron())
    assert base_masks == {
        (1 | (1 << p), 1 | (1 << r)) for p in (1, 2, 3) for r in (1, 2, 3) if p != r
    }

    # Six-cycle pairs and two triple partitions, lifted in the incidence graph.
    parts = [
        [(0, 1), (2, 3), (4, 5)],
        [(1, 2), (3, 4), (5, 0)],
        [(0, 2, 4), (1, 3, 5)],
        [(0, 1, 2), (3, 4, 5)],
    ]
    edges = []
    c = 6
    for part in parts:
        assert sorted(r for cls in part for r in cls) == list(range(6))
        for cls in part:
            edges.extend((r, c) for r in cls)
            c += 1
    graph = voltage_cover(c, edges, VOLTAGES)
    balls = [tree_ball(graph, r, 10) for r in range(6)]
    assert balls == [4759] * 6

    matched = [(1, 2, 3), (0, 2, 4), (3, 4), (1, 4), (0, 3)]
    h = [17, 17, 16, 13, 13]
    owned = [pair for m in matched for pair in combinations(m, 2)]
    assert len(owned) == len(set(owned)) == 9
    shapes = {
        (1 << i | 1 << p, 1 << i | 1 << r)
        for i, m in enumerate(matched)
        for p in m
        for r in m
        if p != r
    }
    states = closure(shapes)
    assert states is not None
    dims6 = [
        sum(t * (6 if i == j else 3 if j in matched[i] else 2) for i, t in enumerate(h))
        for j in range(5)
    ]
    assert dims6 == [250] * 5 and sum(h) == 76
    assert Fraction(6 * sum(h), dims6[0]) == Fraction(228, 125)
    cyclic_transfers = set()
    for i in range(5):
        left = (1 << i) | (1 << ((i + 1) % 5))
        right = (1 << i) | (1 << ((i + 2) % 5))
        cyclic_transfers.update(((left, right), (right, left)))
    assert len(closure(cyclic_transfers)) == 11
    assert len(shapes) == 18 and len(states) == 29
    return {
        "affine_points": len(points),
        "affine_lines": len(all_lines),
        "tetrahedron_transfers": len(base_masks),
        "row_ball_sizes": balls,
        "two_matching_cycle_states": 11,
        "occupied_pairs": len(owned),
        "transfers": len(shapes),
        "closure_states": len(states),
        "row_multipliers": h,
        "scaled_orders": dims6,
        "upper_bound": "228/125",
    }


if __name__ == "__main__":
    from pprint import pprint

    if not __debug__:
        raise SystemExit("Run with Python assertions enabled.")
    pprint(run())
