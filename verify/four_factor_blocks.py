"""Diagonal blocks, redundant constructions, alphabet guards and explicit obstructions."""

from itertools import combinations, product
from math import prod
from boards import (
    columns,
    disjoint_union,
    homogeneous,
    keys_for,
    peripheral,
    tetrahedron,
    verify,
)


def spoke_cycle(size):
    """Four typed layers and one layer of centers with a four-cycle of arrows."""
    rows = []
    for layer, j in product(range(5), range(size)):
        row = []
        for p in range(4):
            if layer == p:
                value = ("singleton", j)
            elif layer == 4:
                value = ("spoke", (j + p) % size)
            elif layer == (p + 1) % 4:
                value = ("spoke", j)
            elif layer == (p + 2) % 4:
                value = ("even", j // 2)
            else:
                value = ("odd", ((j - 1) % size) // 2)
            row.append(value)
        rows.append(tuple(row))
    return rows


def bit_plane_count(rows, dims):
    """Pack three binary agreement-count planes into one integer per secret."""
    masks = [
        [
            sum(1 << j for j, row in enumerate(rows) if row[p] == color)
            for color in range(order)
        ]
        for p, order in enumerate(dims)
    ]
    width = len(rows)
    responses = set()
    for a, b, c, d in product(*masks):
        low, high = a ^ b, a & b
        carry = low & c
        low, high = low ^ c, high ^ carry
        carry = low & d
        result = (low ^ d) | ((high ^ carry) << width) | ((high & carry) << (2 * width))
        responses.add(result)
    return len(responses)


def recode(rows, old, new):
    """Shrink alphabets and append a common reference and one variant per recoded peg."""
    changed = [p for p in range(len(new)) if new[p] < old[p] and new[p] > 1]
    rows = [tuple(c if c < new[p] else 0 for p, c in enumerate(r)) for r in rows]
    if changed:
        base = (0,) * len(new)
        rows.append(base)
        for p in changed:
            rows.append(base[:p] + (1,) + base[p + 1 :])
    return list(dict.fromkeys(rows))


def enlarge(rows, old, new):
    ref = (0,) * len(old)
    guards = [ref]
    for p, a in enumerate(old):
        guards.extend(ref[:p] + (c,) + ref[p + 1 :] for c in range(a, new[p]))
    return list(dict.fromkeys(rows + guards))


def dominant(prefix, original, others, A):
    """Three small pegs precede the peg of order A. Duplicate the comparison rows."""
    changed = [p for p in range(3) if others[p] < original[p] and others[p] > 1]
    rows = [tuple(c if c < others[p] else 0 for p, c in enumerate(r)) for r in prefix]
    if changed:
        base = (0, 0, 0)
        for guard in [base] + [base[:p] + (1,) + base[p + 1 :] for p in changed]:
            rows.extend([guard, guard])
    assert len(rows) <= A - 1
    rows.extend([(0, 0, 0)] * (A - 1 - len(rows)))
    return [r + (j,) for j, r in enumerate(rows)]


def doubled_count(rows, dims):
    """Each allocation of pegs to the first copy gives a Cartesian product of response sets."""
    cols = columns(rows, dims)
    full = (1 << len(dims)) - 1
    groups = []
    for mask in range(full + 1):
        chosen = [col for p, col in enumerate(cols) if mask >> p & 1]
        responses = set(keys_for(chosen))
        assert len(responses) == prod(map(len, chosen))
        groups.append(responses)
    for m, n in combinations(range(full + 1), 2):
        assert groups[m].isdisjoint(groups[n]) or groups[full ^ m].isdisjoint(
            groups[full ^ n]
        )
    return sum(len(group) * len(groups[full ^ m]) for m, group in enumerate(groups))


def run():
    U, V = tetrahedron(), peripheral()
    tile, dims = disjoint_union([U, U, V])
    single = verify(tile, dims, True)
    assert (len(tile), dims, single) == (32, (19,) * 4, (130321, 40))
    assert bit_plane_count(tile, dims) == single[0]
    sizes_per_peg = [
        [sum(row[p] == c for row in tile) for c in range(19)] for p in range(4)
    ]
    assert [sizes.count(1) for sizes in sizes_per_peg] == [8, 6, 6, 6]
    assert [sum(max(0, k - 2) for k in sizes) for sizes in sizes_per_peg] == [
        2,
        0,
        0,
        0,
    ]
    union_checks = {}
    for h, k in [(2, 0), (0, 1), (1, 1), (3, 1)]:
        board, orders = disjoint_union([U] * h + [V] * k)
        assert orders == (4 * h + 11 * k,) + (2 * h + 15 * k,) * 3
        assert len(board) == 4 * h + 24 * k
        union_checks[f"{h}U+{k}V"] = verify(board, orders, True)
    twice = doubled_count(tile, dims)
    assert twice == 38**4
    alternatives = [
        [homogeneous(i, (i + 1) % 4, (i + 2) % 4) for i in range(4)],
        [U] + [homogeneous(i, 0, i % 3 + 1) for i in (1, 2, 3)],
    ]
    alternative_counts = []
    for library in alternatives:
        board, orders = disjoint_union(library)
        alternative_counts.append(verify(board, orders, True))
    assert alternative_counts == [(14**4, 40), (13**4, 40)]
    star = [tuple(map(int, word)) for word in "0000 0111 1011 2201 3210".split()]
    assert verify(star, (4, 3, 2, 2), True) == (48, 40)
    guard_checks = []
    for wanted in [(15,) * 4, (18, 16, 14, 11), (1, 2, 1, 9)]:
        guard_checks.append(verify(recode(tile, dims, wanted), wanted))
    guard_checks.append(verify(enlarge(tile, dims, (20,) * 4), (20,) * 4))
    prefix, _ = disjoint_union([[r[1:] for r in U]] * 2)
    for orders, A in [((4, 4, 4), 9), ((2, 3, 4), 15), ((1, 3, 4), 15)]:
        guard_checks.append(
            verify(dominant(prefix, (4,) * 3, orders, A), orders + (A,))
        )
    binary = [tuple(int(p == j) for p in range(3)) for j in range(3)]
    rows = [row + (2 * i + h,) for i, row in enumerate(binary) for h in (0, 1)]
    assert verify(rows, (2, 2, 2, 7)) == 56
    collisions = [
        ([spoke_cycle(4)], (0, 8, 7, 1), (1, 9, 6, 0)),
        (
            [[row[i:] + row[:i] for row in U] for i in range(4)],
            (0, 9, 8, 1),
            (1, 6, 0, 9),
        ),
        ([U, peripheral(4, 2)], (5, 7, 6, 7), (6, 4, 9, 5)),
    ]
    for blocks, x, y in collisions:
        board, orders = disjoint_union(blocks)
        assert all(0 <= p < a and 0 <= r < a for p, r, a in zip(x, y, orders))
        assert x != y and all(
            sum(t == p for t, p in zip(row, x)) == sum(t == p for t, p in zip(row, y))
            for row in board
        )
    return {
        "tile_responses": single[0],
        "disjoint_mask_pairs": single[1],
        "two_copy_responses": twice,
        "unions_of_blocks": union_checks,
        "alternative_boards": alternative_counts,
        "guard_response_counts": guard_checks,
        "explicit_obstructions": len(collisions),
    }


if __name__ == "__main__":
    from pprint import pprint

    if not __debug__:
        raise SystemExit("Run with Python assertions enabled.")
    pprint(run())
