"""Partitions, positional response codes and partial relations on finite boards.

Colors are local to a peg. A disjoint union assigns new colors at each copy.
Bit i in a signature means that peg i contributes a surviving color.
"""

from collections import defaultdict
from itertools import combinations, product
from math import prod


def disjoint_union(blocks):
    """Each row block gets fresh colors on each peg, by first occurrence.

    Precondition: every color in each block's intended alphabet appears in at
    least one row (full-palette blocks with no unused colors).
    """
    totals = [0] * len(blocks[0][0])
    rows = []
    for block in blocks:
        labels = [{} for _ in totals]
        for row in block:
            encoded = []
            for p, color in enumerate(row):
                if color not in labels[p]:
                    labels[p][color] = totals[p]
                    totals[p] += 1
                encoded.append(labels[p][color])
            rows.append(tuple(encoded))
    return rows, tuple(totals)


def tetrahedron():
    return [(i, i // 2, i % 2, (i // 2) ^ (i % 2)) for i in range(4)]


def homogeneous(singleton, pair_a, pair_b):
    """Six-cycle with two parity triples on its remaining peg."""
    block = []
    for j in range(6):
        row = [j % 2] * 4
        row[singleton], row[pair_a], row[pair_b] = j, j // 2, ((j - 1) % 6) // 2
        block.append(row)
    return block


def peripheral(n=6, center_size=3):
    """Rows (t,j), with t=0 the center, and t=1,2,3 the peripheral types."""
    assert n % 2 == n % center_size == 0
    rows = []
    for t, j in product(range(4), range(n)):
        first = (0, j // center_size) if t == 0 else (t, j // 2)
        row = [first]
        for p in (1, 2, 3):
            if t == p:
                row.append(("singleton", j))
            elif t in (0, p % 3 + 1):
                row.append(("spoke", j))
            else:
                row.append(("pair", ((j - 1) % n) // 2))
        rows.append(row)
    return rows


def columns(rows, dims):
    """A base-(d+1) digit per row records exactly how many pegs agree."""
    base = len(dims) + 1
    result = [[0] * a for a in dims]
    power = 1
    for row in rows:
        assert len(row) == len(dims)
        for p, c in enumerate(row):
            assert 0 <= c < dims[p]
            result[p][c] += power
        power *= base
    return result


def keys_for(cols):
    keys = [0]
    for col in cols:
        keys = [v + w for v in keys for w in col]
    return keys


def verify(rows, dims, repeatable=False):
    """Check full injectivity and, if requested, disjoint-mask independence."""
    cols = columns(rows, dims)
    # Sorting is compact even for the larger direct checks on single blocks.
    keys = keys_for(cols)
    keys.sort()
    assert all(keys[j - 1] != keys[j] for j in range(1, len(keys))), dims
    distinct = len(keys)
    assert distinct == prod(dims)
    del keys
    if repeatable:
        # Positive and negative peg sets are disjoint in this second test.
        # Only the empty mask is disjoint from the full mask.
        assert all(all(column) for column in cols)
        full_mask = (1 << len(dims)) - 1
        sets = {
            mask: set(keys_for([col for p, col in enumerate(cols) if mask >> p & 1]))
            for mask in range(full_mask)
        }
        comparisons = 1
        for p, n in combinations(sets, 2):
            if not p & n:
                assert sets[p].isdisjoint(sets[n]), (p, n)
                comparisons += 1
        return distinct, comparisons
    return distinct


def partial_masks(block):
    """Cancel equal colors, including when a peg occurs on both sides.

    Precondition: every color in each peg's alphabet is realized in `block`
    (no unused colors, as holds for all repeatable building blocks here).
    """
    rows, sizes = disjoint_union([block])
    weights = columns(rows, sizes)
    buckets = defaultdict(list)
    for seq in product(*(range(-1, n) for n in sizes)):
        key = sum(col[c] for c, col in zip(seq, weights) if c >= 0)
        buckets[key].append(seq)
    masks = set()
    for choices in buckets.values():
        for left, right in combinations(choices, 2):
            p = sum(1 << i for i, c in enumerate(left) if c >= 0 and c != right[i])
            n = sum(1 << i for i, c in enumerate(right) if c >= 0 and c != left[i])
            masks.update(((p, n), (n, p)))
    return masks


def closure(masks):
    """All jointly attainable mask pairs, or None on a nonempty collision."""
    seen = {(0, 0)}
    todo = list(seen)
    while todo:
        left, right = todo.pop()
        for p, n in masks:
            if p & left or n & right:
                continue
            nxt = p | left, n | right
            if nxt[0] == nxt[1]:
                return None
            if nxt not in seen:
                seen.add(nxt)
                todo.append(nxt)
    return seen
