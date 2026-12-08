"""Exact polar vertices, compatible block families and primal witnesses on all chambers."""

from fractions import Fraction
from itertools import accumulate, combinations, combinations_with_replacement
from functools import reduce
from math import gcd
from boards import (
    closure,
    disjoint_union,
    homogeneous,
    partial_masks,
    peripheral,
    tetrahedron,
)


def solve_square(mat, rhs):
    a = [list(map(Fraction, row)) + [Fraction(b)] for row, b in zip(mat, rhs)]
    n = len(a)
    for j in range(n):
        k = next((k for k in range(j, n) if a[k][j]), None)
        if k is None:
            return None
        a[k], a[j] = a[j], a[k]
        a[j] = [v / a[j][j] for v in a[j]]
        for k in range(n):
            if k != j and a[k][j]:
                a[k] = [v - a[k][j] * w for v, w in zip(a[k], a[j])]
    return tuple(row[-1] for row in a)


def dot(x, y):
    return sum(a * b for a, b in zip(x, y))


def leading_four(s, u, v, A):
    """Exact leading function at ordered integer or rational alphabet rates."""
    assert 0 <= s <= u <= v <= A
    proper = max(Fraction(A), Fraction(2 * (v + A), 3), Fraction(u + v + A, 2))
    correction = max(0, min(3 * s - A - u, 3 * u - A - v))
    return max(
        proper, Fraction(4 * A + 6 * (s + u + v), 13) - Fraction(2 * correction, 247)
    )


def library_vertices(blocks):
    """Vertices of the polar for a jointly repeatable library, in four dimensions."""
    limits = [(tuple(-int(i == j) for j in range(4)), 0) for i in range(4)]
    limits += [(disjoint_union([b])[1], len(b)) for b in blocks]
    vertices = set()
    for constraints in combinations(limits, 4):
        mat, rhs = zip(*constraints)
        y = solve_square(mat, rhs)
        if y is not None and all(dot(r, y) <= b for r, b in limits):
            vertices.add(y)
    return vertices


def ray_intersections(inequalities):
    """Primitive extreme directions of a pointed cone in four dimensions."""

    def det3(rows):
        (a, b, c), (d, e, f), (g, h, i) = rows
        return a * (e * i - f * h) - b * (d * i - f * g) + c * (d * h - e * g)

    result = set()
    for triple in combinations(inequalities, 3):
        ray = [(-1) ** j * det3([r[:j] + r[j + 1 :] for r in triple]) for j in range(4)]
        if not ray[0]:
            continue
        divisor = reduce(gcd, ray) * (1 if ray[0] > 0 else -1)
        ray = tuple(n // divisor for n in ray)
        if all(dot(a, ray) >= 0 for a in inequalities):
            result.add(ray)
    return result


def block_witness(blocks, orders, cost):
    """Find nonnegative block multiplicities with exactly the proposed ray cost."""
    dims = [disjoint_union([block])[1] for block in blocks]
    for size in range(1, min(4, len(blocks)) + 1):
        for indices in combinations(range(len(blocks)), size):
            for tight in combinations(range(4), size):
                values = solve_square(
                    [[dims[j][i] for j in indices] for i in tight],
                    [orders[i] for i in tight],
                )
                if values is None or min(values) < 0:
                    continue
                if sum(v * len(blocks[j]) for j, v in zip(indices, values)) != cost:
                    continue
                if all(
                    sum(v * dims[j][i] for j, v in zip(indices, values)) >= orders[i]
                    for i in range(4)
                ):
                    return tuple(
                        dict(zip(indices, values)).get(j, 0) for j in range(len(blocks))
                    )
    raise AssertionError(("missing ray witness", orders, cost))


def check_chambers(trans, cyclic, trans_blocks, cyclic_blocks):
    # Each form below is multiplied by 1482 = 6*247.
    proper = [(1482, 0, 0, 0), (988, 988, 0, 0), (741, 741, 741, 0)]
    t = tuple(114 * v for v in (4, 6, 6, 6))
    e1 = tuple(6 * v for v in (78, 114, 116, 108))
    e2 = tuple(6 * v for v in (78, 116, 108, 114))
    sorted_orders = [(1, -1, 0, 0), (0, 1, -1, 0), (0, 0, 1, -1), (0, 0, 0, 1)]
    x, y = (1, 0, 1, -3), (1, 1, -3, 0)

    def minus(a, b):
        return tuple(v - w for v, w in zip(a, b))

    def neg(a):
        return tuple(-v for v in a)

    branches = [
        ([x], t, trans),
        ([y], t, trans),
        ([neg(x), neg(y), minus(x, y)], e1, cyclic),
        ([neg(x), neg(y), minus(y, x)], e2, cyclic),
    ]
    all_rays = {}
    counts = []
    for conditions, four, vertices in branches:
        forms = proper + [four]
        branch_rays = set()
        for active in forms:
            normals = (
                sorted_orders
                + conditions
                + [minus(active, f) for f in forms if f != active]
            )
            for a in ray_intersections(normals):
                cost = Fraction(dot(active, a), 1482)
                assert max(dot(v, a) for v in vertices) == cost
                A, v, u, s = a
                assert cost == leading_four(s, u, v, A)
                branch_rays.add(a)
        counts.append(len(branch_rays))
        blocks = trans_blocks if vertices is trans else cyclic_blocks
        name = "T" if vertices is trans else "C"
        for a in branch_rays:
            cost = max(dot(v, a) for v in vertices)
            all_rays.setdefault(a, {})[name] = block_witness(blocks, a, cost)
    assert counts == [11, 9, 4, 4] and len(all_rays) == 14
    for A, v, u, s in all_rays:
        assert leading_four(s, u, v, A) >= Fraction(10 * s + 8 * u + 8 * v + 6 * A, 19)
    return counts, {
        ",".join(map(str, ray)): {
            name: list(map(str, weights)) for name, weights in sorted(witnesses.items())
        }
        for ray, witnesses in sorted(all_rays.items())
    }


def run():
    U, V = tetrahedron(), peripheral()
    H = [homogeneous(i, *[p for p in (0, 1, 2) if p != i]) for i in range(3)]
    K = homogeneous(1, 0, 3)
    C = [homogeneous(i, 0, i % 3 + 1) for i in (1, 2, 3)]
    names = ["U", "H0", "H1", "H2", "K", "V", "C1", "C2", "C3"]
    blocks = [U] + H + [K, V] + C
    masks = {n: partial_masks(b) for n, b in zip(names, blocks)}

    def states(names):
        return closure(set().union(*(masks[n] for n in names)))

    sizes = [len(masks[n]) for n in names]
    assert sizes == [6, 2, 2, 2, 2, 32, 2, 2, 2]
    accepted = [
        len(states(group)) for group in (names[:5], ["U", "V", "C1", "C2", "C3"])
    ]
    assert accepted == [13, 39]
    assert [states(["U", "V", "H" + str(i)]) is not None for i in range(3)] == [
        True,
        True,
        False,
    ]
    trans_blocks, cyclic_blocks = [U, H[1], H[2], K], [U, V] + C
    trans, cyclic = library_vertices(trans_blocks), library_vertices(cyclic_blocks)
    polar = []
    for vs in (trans, cyclic):
        polar.append(
            sorted(
                y
                for y in vs
                if not any(
                    z != y and all(b >= a for a, b in zip(accumulate(y), accumulate(z)))
                    for z in vs
                )
            )
        )
    expected = [
        [
            "0 2/13 6/13 18/13",
            "4/13 6/13 6/13 6/13",
            "1/2 1/2 1/2 0",
            "2/3 2/3 0 0",
            "1 0 0 0",
        ],
        [
            "6/19 6/13 116/247 108/247",
            "6/19 116/247 108/247 6/13",
            "6/13 6/13 8/13 0",
            "6/13 8/13 0 6/13",
            "2/3 2/3 0 0",
            "1 0 0 0",
        ],
    ]
    assert [[" ".join(map(str, y)) for y in group] for group in polar] == expected
    counts, witnesses = check_chambers(trans, cyclic, trans_blocks, cyclic_blocks)
    u_dims = disjoint_union([U])[1]
    for block in trans_blocks[1:] + cyclic_blocks[1:]:
        factor = Fraction(15, 2) if block is V else Fraction(3)
        assert all(factor * x >= y for x, y in zip(u_dims, disjoint_union([block])[1]))
        assert factor * len(U) - len(block) == 6
    # Finite integer cross-checks of the analytic slice formulas (Corollary 1.1)
    # and proper-subproduct equality locus (Corollary 6.1) proved in Section 6.
    for A in range(1, 31):
        for s in range(A + 1):
            three = (
                Fraction(3 * A, 2)
                if 12 * s <= 7 * A
                else Fraction(16 * A + 6 * s, 13)
                if 3 * s <= 2 * A
                else Fraction(308 * A + 108 * s, 247)
            )
            two = (
                Fraction(4 * A, 3)
                if 18 * s <= 11 * A
                else Fraction(10 * A + 12 * s, 13)
                if 3 * s <= 2 * A
                else Fraction(194 * A + 222 * s, 247)
            )
            assert leading_four(s, A, A, A) == three and leading_four(s, s, A, A) == two
            assert leading_four(s, s, s, A) == max(
                Fraction(A), Fraction(6 * A + 26 * s, 19)
            )
    selected_points = [
        (59, 100, 100, 100),
        (49, 49, 80, 80),
        (3, 5, 5, 5),
        (9, 10, 10, 10),
    ]
    selected_values = [leading_four(*point) for point in selected_points]
    assert selected_values == [
        Fraction(1954, 13),
        Fraction(1388, 13),
        Fraction(98, 13),
        Fraction(4052, 247),
    ]
    for s, u, v, A in combinations_with_replacement(range(14), 4):
        proper_forms = [Fraction(A), Fraction(2 * (A + v), 3), Fraction(A + v + u, 2)]
        proper = max(proper_forms)
        tests = (True, 3 * (s + u) <= 2 * proper + A, 6 * s <= proper + 2 * A)
        for form, test in zip(proper_forms, tests):
            if form == proper:
                assert (leading_four(s, u, v, A) == proper) == test
    return {
        "sample_values": dict(
            zip(
                [",".join(map(str, p)) for p in selected_points],
                map(str, selected_values),
            )
        ),
        "block_signatures": dict(zip(names, sizes)),
        "closure_sizes": accepted,
        "ordered_polar_vertices": expected,
        "chamber_ray_counts": counts,
        "ray_witnesses": witnesses,
    }


if __name__ == "__main__":
    from pprint import pprint

    if not __debug__:
        raise SystemExit("Run with Python assertions enabled.")
    pprint(run())
