"""Small resolving sets and exhaustive finite lower bounds."""

from boards import verify
from itertools import combinations, permutations


def partitions(q, a):
    """Build each unlabeled partition once, with zero or one unused color."""
    result = []

    def extend(r, classes):
        if len(classes) > a or len(classes) + q - r < a - 1:
            return
        if r == q:
            result.append(tuple(sorted(classes)))
            return
        for j in range(len(classes)):
            classes[j] += 1 << r
            extend(r + 1, classes)
            classes[j] -= 1 << r
        classes.append(1 << r)
        extend(r + 1, classes)
        classes.pop()

    extend(0, [])
    return sorted(result)


def differences(values):
    return {abs(x - y) for x, y in combinations(values, 2)}


def shape(partition):
    return tuple(sorted(bin(cls).count("1") for cls in partition))


def stabilizer(q, partition):
    maps = []
    for perm in permutations(range(q)):

        def mapped(cls):
            return sum(1 << perm[r] for r in range(q) if cls >> r & 1)

        if sorted(map(mapped, partition)) != list(partition):
            continue
        trans = [0] * (1 << q)
        for m in range(1, 1 << q):
            bit = m & -m
            trans[m] = trans[m - bit] | (1 << perm[bit.bit_length() - 1])
        maps.append(trans)
    return maps


def exclude(q, dims):
    """Test columns modulo row permutations and permutations of equal pegs."""
    row_keys = [sum(9**r for r in range(q) if m >> r & 1) for m in range(1 << q)]
    parts = {a: partitions(q, a) for a in set(dims)}
    cols = {
        a: [
            tuple(row_keys[m] for m in part) + ((0,) if len(part) < a else ())
            for part in parts[a]
        ]
        for a in set(dims)
    }
    diff = {a: [differences(col) for col in cols[a]] for a in set(dims)}
    shapes = {a: list(map(shape, parts[a])) for a in set(dims)}
    a, b, c, d = dims
    first = {}
    for i, typ in enumerate(shapes[a]):
        first.setdefault(typ, i)
    pairs = triples = fourths = 0
    for first_shape, i in first.items():
        maps = stabilizer(q, parts[a][i])
        done = set()
        for j, part in enumerate(parts[b]):
            second_shape = shapes[b][j]
            if a == b and second_shape < first_shape:
                continue
            if part in done or not diff[a][i].isdisjoint(diff[b][j]):
                continue
            for trans in maps:
                done.add(tuple(sorted(trans[m] for m in part)))
            pair = [x + y for x in cols[a][i] for y in cols[b][j]]
            prohibited = differences(pair)
            pairs += 1

            def choices(order):
                return [
                    k
                    for k, delta in enumerate(diff[order])
                    if (order != b or shapes[order][k] >= second_shape)
                    and delta.isdisjoint(prohibited)
                ]

            third = choices(c)
            fourth = third if c == d else choices(d)
            triples += len(third)
            for pos, k in enumerate(third):
                forbidden = differences([x + y for x in pair for y in cols[c][k]])
                # Identical partitions on two equal pegs always allow a swap.
                for ell in fourth[pos + 1 :] if c == d else fourth:
                    fourths += 1
                    assert not diff[d][ell].isdisjoint(forbidden), (dims, i, j, k, ell)
    return [pairs, triples, fourths]


WITNESSES = {
    (2, 2, 2, 2): "1000 0100 0010 0001",
    (2, 2, 2, 3): "0110 1011 1102",
    (3, 3, 4, 4): "2222 2003 1213 1113 1000 2132",
    (3, 3, 4, 5): "2010 2112 2111 1213 2230 1224",
    (3, 4, 4, 4): "1303 2022 2001 0133 0113 1020",
    (3, 4, 4, 5): "2302 1100 0200 1310 2223 1324",
    (4, 4, 4, 4): "0000 1111 2131 3213 3321 3332 3333",
    (5, 5, 5, 5): "0200 4212 2314 0013 1212 0124 3021 2031",
    (6, 6, 6, 6): "0501 0241 2223 5425 3005 3512 5333 1231 0310 3351",
    (10, 10, 10, 10): (
        "2468 0084 8001 7867 6850 1656 6459 8975 3497 "
        "4193 4752 8614 0841 5866 2635 2592 0273"
    ),
}

ABDOLLAHI = "4442 0312 2345 2550 1503 3204 3023 0155 1221 1014"

SINGLETON_HISTOGRAMS = {
    2: [0, 4, 0, 0, 0],
    5: [0, 7, 1, 0, 0],
    6: [2, 8, 0, 0, 0],
    10: [0, 17, 0, 0, 0],
}


def run():
    checked = {}
    for dims, words in WITNESSES.items():
        rows = [tuple(map(int, w)) for w in words.split()]
        assert len(rows) == len(set(rows))
        record = {
            "rows": len(rows),
            "distinct_responses": verify(rows, dims),
        }
        checked[",".join(map(str, dims))] = record
        if len(set(dims)) == 1 and dims[0] in SINGLETON_HISTOGRAMS:
            # Multiplicities include unused colors. They explain why these
            # particular finite witnesses behave differently under copying.
            sizes = [
                [sum(r[p] == c for r in rows) for c in range(order)]
                for p, order in enumerate(dims)
            ]
            singletons = [sum(sizes[p][c] == 1 for p, c in enumerate(r)) for r in rows]
            hist = [singletons.count(j) for j in range(5)]
            assert hist == SINGLETON_HISTOGRAMS[dims[0]]
            record["class_sizes_by_peg"] = [sorted(s, reverse=True) for s in sizes]
            record["rows_by_singleton_count"] = hist
            if dims[0] in (5, 6, 10):
                assert any(0 in s for s in sizes)
    assert verify([tuple(map(int, w)) for w in ABDOLLAHI.split()], (6,) * 4) == 1296
    cases = [
        (2, (2, 2, 2, 3)),
        (3, (2,) * 4),
        (5, (3, 3, 4, 4)),
        (5, (3, 3, 4, 5)),
        (6, (4,) * 4),
        (7, (5,) * 4),
        (5, (3, 4, 4, 4)),
        (5, (3, 4, 4, 5)),
    ]
    for q, dims in cases:
        record = checked[",".join(map(str, dims))]
        assert record["rows"] == q + 1
        record["exclusion_counts"] = exclude(q, dims)
    return checked


if __name__ == "__main__":
    from pprint import pprint

    if not __debug__:
        raise SystemExit("Run with Python assertions enabled.")
    pprint(run())
