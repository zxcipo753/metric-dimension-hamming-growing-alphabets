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


def dominant_prefix(orders):
    """Construct the 2v rows on the first three pegs in Proposition 6.2."""
    s, u, v = orders
    if not 1 <= s <= u <= v:
        raise ValueError("the three orders must be positive and nondecreasing")
    if v == 1:
        return [(0, 0, 0)] * 2

    w = v - v % 2
    old_sizes = [min(order, w) for order in orders]
    # Each column partitions the four rows into the two edges of its matching.
    sides = ((0, 0, 0), (0, 1, 1), (1, 0, 1), (1, 1, 0))
    rows = []
    for first_color in range(0, w, 2):
        for row in sides:
            rows.append(tuple((first_color + side) % n for side, n in zip(row, old_sizes)))
    if v % 2:
        for new_pegs in ((0, 1), (0, 2)):
            rows.append(tuple(w if order == v and p in new_pegs else 0
                              for p, order in enumerate(orders)))
    return rows


def check_dominant_prefix():
    """Check the block structure and odd-order repairs without enumerating secrets."""
    cases = ((1, 1, 1), (1, 1, 2), (1, 2, 3), (2, 3, 3), (3, 3, 3),
             (2, 3, 4), (4, 4, 4), (3, 4, 5), (3, 5, 5), (5, 5, 5), (3, 4, 7))
    matchings = (((0, 1), (2, 3)), ((0, 2), (1, 3)), ((0, 3), (1, 2)))
    new_indicators = ((1, 1), (1, 0), (0, 1))
    repaired = 0
    for orders in cases:
        v = orders[-1]
        rows = dominant_prefix(orders)
        assert len(rows) == 2 * v and all(len(row) == 3 for row in rows)
        assert all(0 <= c < n for row in rows for c, n in zip(row, orders))
        if v == 1:
            continue

        w = v - v % 2
        blocks, tail = rows[:2 * w], rows[2 * w:]
        contrasts = {}
        for p, order in enumerate(orders):
            assert {row[p] for row in blocks} == set(range(min(order, w)))
            (i, j), (k, l) = matchings[p]
            for start in range(0, len(blocks), 4):
                colors = [row[p] for row in blocks[start:start + 4]]
                assert colors[i] == colors[j] and colors[k] == colors[l]
                assert (colors[i] != colors[k]) == (order > 1)
            if order > w:
                assert tuple(row[p] == w for row in tail) == new_indicators[p]
                contrasts[p] = {
                    tuple((row[p] == w) - (row[p] == old) for row in tail)
                    for old in range(w)
                }
        for p, q in combinations(contrasts, 2):
            assert contrasts[p].isdisjoint(contrasts[q])
            # Old edges through row zero meet there: swapping them against the
            # two new colors leaves e_r-e_t on the blocks, but survives on the tail.
            old_p, old_q = blocks[0][p], blocks[0][q]
            diff = [(row[p] == old_p) - (row[p] == w)
                    + (row[q] == w) - (row[q] == old_q) for row in rows]
            assert sorted(x for x in diff[:2 * w] if x) == [-1, 1]
            assert any(diff[2 * w:])
            repaired += 1
    return {"orders": cases, "sample_old_block_differences_separated": repaired}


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
        "dominant_prefix": check_dominant_prefix(),
        "explicit_obstructions": len(collisions),
    }


if __name__ == "__main__":
    import argparse
    from pprint import pprint

    if not __debug__:
        raise SystemExit("Run with Python assertions enabled.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--dominant-only", action="store_true",
                        help="check only the 2v-row construction in Proposition 6.2")
    args = parser.parse_args()
    pprint(check_dominant_prefix() if args.dominant_only else run())
