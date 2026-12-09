#!/usr/bin/env python3
"""Finite certificates for the four-factor error and its diagonal specialization."""

from bisect import bisect_right
from collections import Counter
from fractions import Fraction
from itertools import combinations, combinations_with_replacement, product
import json
from math import prod
from random import Random
from typing import NamedTuple

from boards import (
    closure, columns, disjoint_union, homogeneous, partial_masks, peripheral,
    tetrahedron, verify,
)
from four_factor_cones import leading_four, run as verify_cones
from four_factor_facets import PEGS, allowed, one_direction


class Certificate(NamedTuple):
    name: str
    owner: tuple
    weights: tuple
    bound: int
    scale: int
    spokes: tuple
    corrections: tuple  # (p,i) in lexicographic order, both peripheral
    alpha: tuple
    neutral_zero: int   # single center whose 0-partner is in M_*
    beta: int           # bad center with a nonneutral 0-position

    @property
    def denominator(self):
        return self.scale * 6 * self.bound


TRANSITIVE = (2, 1, 1, 0, 0, 0)
CYCLIC = (3, 1, 2, 0, 0, 0)
PEER_PAIRS = tuple((p, i) for p in (1, 2, 3) for i in (1, 2, 3) if p != i)
CERTIFICATES = (
    Certificate(
        "transitive", TRANSITIVE, (4, 6, 6, 6), 13, 5,
        (((), (6,), (12,), (18,)),
         ((0,), (), (12, 18, 0), (12, 12, 0)),
         ((0,), (18, 24, 30), (), (18, 12, 0)),
         ((0,), (12, 24, 30), (18, 18, 30), ())),
        (12, -12, 6, -12, 6, -18), (0, 30, 30, 18), 12, 18,
    ),
    Certificate(
        "cyclic", CYCLIC, (78, 114, 116, 108), 247, 2,
        (((), (84,), (96,), (48,)),
         ((0,), (), (120, 132, 228), (84, 132, 0)),
         ((0,), (120, 132, 0), (), (96, 132, 180)),
         ((0,), (96, 132, 216), (108, 132, 0), ())),
        (-132, 48, 84, -132, -132, 96), (0, 216, 228, 180), 156, 24,
    ),
    Certificate(
        "diag_transitive", TRANSITIVE, (6, 8, 8, 10), 19, 1,
        (((), (0,), (6,), (6,)),
         ((0,), (), (0, 0, 0), (6, 6, 6)),
         ((0,), (6, 6, 6), (), (6, 6, 6)),
         ((0,), (0, 6, 6), (6, 6, 6), ())),
        (0, 0, 0, 0, 0, 0), (0, 6, 6, 6), 0, 0,
    ),
    Certificate(
        "diag_cyclic", CYCLIC, (18, 26, 26, 26), 57, 1,
        (((), (9,), (9,), (9,)),
         ((0,), (), (9, 15, 24), (12, 15, 15)),
         ((0,), (9, 15, 0), (), (12, 15, 24)),
         ((0,), (15, 18, 24), (15, 15, 15), ())),
        (0, 9, 6, 0, -15, 9), (0, 24, 24, 24), 18, 3,
    ),
)

# (doubleton label, two singleton labels), with canonical orientation.
SIGNATURES = tuple(
    (p, i, j) for p in PEGS for i, j in combinations([q for q in PEGS if q != p], 2)
)
PARTITIONS = tuple(
    (frozenset((0, p)), frozenset(PEGS) - {0, p}) for p in (1, 2, 3)
)


def forests():
    """Append a singleton set only when its pegs are in different components."""
    sets = [s for k in (2, 3, 4) for s in combinations(PEGS, k)]

    def extend(start, components, chosen):
        yield chosen
        for j in range(start, len(sets)):
            s = sets[j]
            roots = {components[p] for p in s}
            if len(roots) == len(s):
                merged = tuple(min(roots) if r in roots else r for r in components)
                yield from extend(j + 1, merged, chosen + (s,))

    for missing in product((0, 1), repeat=4):
        components = tuple(4 if missing[p] else p for p in PEGS)
        for chosen in extend(0, components, ()):
            yield missing, chosen


def certified_conflict(indices, missing):
    """A sum of signed edge identities can be padded to a genuine collision."""
    for signs in product((0, 1), repeat=len(indices)):
        sides = ({}, {})
        for index, sign in zip(indices, signs):
            p, i, j = SIGNATURES[index]
            left, right = sides[sign], sides[1 - sign]
            if p in left or i in right or j in right:
                break
            left[p] = 2
            right[i] = right[j] = 1
        else:
            left, right = sides
            # Unequal dictionaries certify a padded peg or unequal class sizes.
            if left != right and all(missing[p] for p in left.keys() ^ right.keys()):
                return True
    return False


def signature_pools(missing):
    """Yield the possible signature masks and the number of unexcluded partitions."""
    forbidden = [
        sum(1 << i for i in indices)
        for size in range(1, 5) for indices in combinations(range(12), size)
        if certified_conflict(indices, missing)
    ]
    exclusions = []
    for side, other in PARTITIONS:
        killed = 0
        for index, (p, i, j) in enumerate(SIGNATURES):
            for first, second in ((side, other), (other, side)):
                if p in first and {i, j} == second:
                    k, = first - {p}
                    if missing[k]:
                        killed |= 1 << index
        exclusions.append(killed)
    for mask in range(1 << 12):
        if all(mask & f != f for f in forbidden):
            yield mask, sum(mask & killed == 0 for killed in exclusions)


def local_profiles(cert):
    """Test typed endpoints, individual centers and all kinds of paired centers."""
    def score(capacity):
        return cert.scale * (sum(w * c for w, c in zip(cert.weights, capacity))
                             - 6 * cert.bound)

    corrections = dict(zip(PEER_PAIRS, cert.corrections))
    typed = 0
    for i in PEGS:
        labels = tuple(p for p in PEGS if p != i)
        for states in product("ISLX", repeat=3):
            pos = dict(zip(labels, states))
            internal = {p for p in labels if pos[p] == "I"}
            if not allowed(cert.owner, i, internal):
                continue
            peers = sorted(p for p in internal if p and i)
            for flags in product((0, 1), repeat=len(peers)):
                partner = dict(zip(peers, flags))
                allowance = states.count("X") * cert.alpha[i]
                allowance += sum(corrections[p, i] * (int(0 in internal) - partner[p])
                                 for p in peers)
                for p in labels:
                    if pos[p] == "S":
                        c = 6 - p - i
                        grade = 1 + partner[c] if p and i and c in internal else 0
                        allowance += cert.spokes[p][i][grade]
                capacity = [6 if p == i else 2 if pos[p] == "L" else 3 for p in PEGS]
                assert score(capacity) <= allowance
                typed += 1

    center_counts = Counter()
    worst = {}
    targets = [[i for i in PEGS if i != p] + ["N", "L"] for p in PEGS]
    for row in product(*targets):
        arcs = [(p, i) for p, i in enumerate(row) if isinstance(i, int)]
        if not all(allowed(cert.owner, i, [p for p, j in arcs if j == i]) for i in PEGS):
            continue
        bad = any(set(a).isdisjoint(b) for a, b in combinations(arcs, 2))
        for grades in product(*(range(3) if p and i else range(1) for p, i in arcs)):
            adjusted = score([2 if t == "L" else 3 for t in row])
            adjusted += sum(cert.spokes[p][i][g] for (p, i), g in zip(arcs, grades))
            center_counts[bad] += 1
            if row[0] != "N":
                assert adjusted <= (cert.beta if bad else 0)
                continue
            # A neutral edge has two possible destinations. Test both.
            assert adjusted <= cert.neutral_zero  # destination in M_*
            if bad and cert.name in ("transitive", "cyclic"):
                assert adjusted <= 0
            arms = tuple((p, i, g) for (p, i), g in zip(arcs, grades) if g)
            key = (arms, bad)  # destination in T, possibly of a different kind
            worst[key] = max(adjusted, worst.get(key, adjusted))

    maxima = {}
    for (left, bad_left), (right, bad_right) in combinations_with_replacement(worst, 2):
        if one_direction(left, right) or one_direction(right, left):
            continue
        pair_score = worst[left, bad_left] + worst[right, bad_right]
        assert pair_score <= 0
        kind = int(bad_left) + int(bad_right)
        maxima[kind] = max(pair_score, maxima.get(kind, pair_score))
    assert set(maxima) == {0, 1, 2}
    assert max(worst.values()) == cert.neutral_zero
    assert (typed, center_counts[False], center_counts[True]) == (298, 1053, 972)
    return {
        "denominator": cert.denominator, "typed_profiles": typed,
        "good_centers": center_counts[False], "bad_centers": center_counts[True],
        "paired_maxima_good_good_mixed_bad_bad": [maxima[k] for k in range(3)],
        "alpha": [str(Fraction(x, cert.denominator)) for x in cert.alpha],
        "r_T0": str(Fraction(cert.neutral_zero, cert.denominator)),
        "beta": str(Fraction(cert.beta, cert.denominator)),
    }


def source_losses(cert, configurations, pools, edge_caps, shared):
    """All costs are in integer score units until the final division."""
    pair_prices = [cert.alpha[i] + cert.alpha[j] for _, i, j in SIGNATURES]
    costs = [0] * (1 << 12)
    for mask in range(1, len(costs)):
        low = mask & -mask
        costs[mask] = costs[mask ^ low] + pair_prices[low.bit_length() - 1]

    budgets = {}
    for missing, states in pools.items():
        count = sum(missing)
        if shared:
            budgets[missing] = max(costs[mask] + hits * cert.beta for mask, hits in states)
        elif count == 1:
            k = missing.index(1)
            budgets[missing] = sum(pair_prices) + sum(
                max(0, 2 * cert.beta - cert.alpha[b] - cert.alpha[c])
                for b, c in combinations([p for p in PEGS if p != k], 2)
            )
        else:
            possible = sorted(
                (price for price, sig in zip(pair_prices, SIGNATURES)
                 if not all(missing[p] for p in sig)), reverse=True
            )
            budgets[missing] = sum(possible[:edge_caps[count]]) + 6 * cert.beta

    weights = [6 * cert.scale * w for w in cert.weights]
    worst = [0] * 5
    for missing, sets in configurations:
        count = sum(missing)
        if count == 4:
            total = sum(weights)  # delete the four empty colors and use repeatability
        else:
            total = sum(w for p, w in enumerate(weights) if missing[p]) + budgets[missing]
            for s in sets:
                total += sum(w if p in s else w // 2 for p, w in enumerate(weights))
                total -= cert.denominator
                if shared:
                    total += (0 not in s) * cert.neutral_zero
                else:
                    total += (4 - len(s)) * max(cert.alpha)
        worst[count] = max(worst[count], total)
    return [Fraction(v, cert.denominator) for v in worst]


def boundary_and_examples():
    for u, v, A in combinations_with_replacement(range(1, 50), 3):
        if (u, v, A) == (1, 1, 1):
            assert leading_four(1, u, v, A) == Fraction(32, 19)
            continue
        if 3 * u > v + A:
            d3 = (u + v + A) // 2
        elif (u, v, A) == (4, 6, 6):
            d3 = 8
        else:
            d3 = max(A - 1, (2 * (v + A - 1)) // 3)
        assert 0 <= leading_four(1, u, v, A) - d3 <= Fraction(4, 3)

    parallel = [(0, 0, 1, 0), (0, 0, 0, 1)]
    parallel += [(p, r, 0, 0) for p, r in product((1, 2), repeat=2)]
    assert verify(parallel, (3, 3, 2, 2)) == 36
    multi = [(2, 0, 2, 2), (2, 2, 0, 0), (0, 0, 2, 3), (0, 0, 3, 2)]
    multi += list(product(range(2), repeat=4))
    assert verify(multi, (4, 3, 4, 4)) == 192
    assert sum(col.count(0) for col in columns(multi, (4, 3, 4, 4))) == 1

    def classes(rows, x):
        return [{j for j, row in enumerate(rows) if row[p] == x[p]} for p in PEGS]

    assert classes(parallel, parallel[0])[:2] == [{0, 1}, {0, 1}]
    assert [len(classes(parallel, parallel[j])[2 + j]) for j in (0, 1)] == [1, 1]
    center = classes(multi, multi[0])
    assert min(map(len, center)) >= 2
    arrows = set()
    for p, edge in enumerate(center):
        if len(edge) == 2:
            y, = edge - {0}
            single = [i for i, cls in enumerate(classes(multi, multi[y])) if len(cls) == 1]
            if len(single) == 1:
                arrows.add((p, single[0]))
    assert arrows == {(0, 1), (2, 3), (3, 2)}
    hits = {frozenset((frozenset((p, j)), frozenset((r, i))))
            for (p, i), (r, j) in combinations(arrows, 2) if len({p, i, r, j}) == 4}
    assert len(hits) == 2


def verify_lower():
    boundary_and_examples()
    configurations = list(forests())
    counts = Counter(sum(m) for m, _ in configurations)
    assert [counts[i] for i in range(5)] == [55, 220, 96, 16, 1]
    assert len(configurations) == 388
    pools = {m: list(signature_pools(m)) for m in product((0, 1), repeat=4) if sum(m) < 4}
    edge_caps, joint_caps, pool_counts = {}, {}, {}
    for missing, states in pools.items():
        count = sum(missing)
        edge = max(bin(mask).count("1") for mask, _ in states)
        joint = max(2 * bin(mask).count("1") + hits for mask, hits in states)
        assert edge == edge_caps.setdefault(count, edge)
        assert joint == joint_caps.setdefault(count, joint)
        assert len(states) == pool_counts.setdefault(count, len(states))
    assert edge_caps == {0: 12, 1: 12, 2: 9, 3: 3}
    assert joint_caps == {0: 27, 1: 24, 2: 18, 3: 6}
    assert pool_counts == {0: 4096, 1: 4096, 2: 1344, 3: 42}

    expected = {
        "transitive": ("181/65", "197/65", "40/13", "159/65", "22/13"),
        "cyclic": ("645/247", "749/247", "713/247", "550/247", "32/19"),
        "diag_transitive": ("35/19", "45/19", "43/19", "36/19", "32/19"),
        "diag_cyclic": ("253/114", "151/57", "47/19", "2", "32/19"),
    }
    certificates = {}
    mixed_maxima = (-12, -72, -6, -9)
    for cert, mixed_max in zip(CERTIFICATES, mixed_maxima):
        shared = cert.name.startswith("diag")
        local = local_profiles(cert)
        assert local["paired_maxima_good_good_mixed_bad_bad"][1] == mixed_max
        if shared:
            assert Fraction(sum(cert.weights), cert.bound) == Fraction(32, 19)
        loss = source_losses(cert, configurations, pools, edge_caps, shared)
        assert tuple(loss) == tuple(map(Fraction, expected[cert.name]))
        local.update(loss_by_missing=list(map(str, loss)), max_defect=str(max(loss)))
        certificates[cert.name] = local

    coarse, tight = [0] * 5, [0] * 5
    for missing, sets in configurations:
        m = sum(missing)
        if m == 4:
            coarse[m] = tight[m] = 32
            continue
        loose_joint = 24 if m == 1 else 2 * edge_caps[m] + 6
        coarse[m] = max(coarse[m], 8 * m + sum(3 * len(s) + 1 for s in sets) + loose_joint)
        tight[m] = max(tight[m], 8 * m + sum(4 * len(s) - 3 for s in sets) + joint_caps[m])
    assert coarse == [51, 53, 54, 43, 32] and tight == [42, 47, 44, 35, 32]
    for name, numerators in (("source_free", coarse), ("diag_source_free", tight)):
        loss = [Fraction(n, 19) for n in numerators]
        certificates[name] = dict(loss_by_missing=list(map(str, loss)), max_defect=str(max(loss)))

    def largest(names):
        return max(Fraction(certificates[name]["max_defect"]) for name in names)

    general = largest(("transitive", "cyclic", "source_free"))
    diagonal = largest(("diag_transitive", "diag_cyclic", "diag_source_free"))
    assert general == Fraction(40, 13) < Fraction(308, 100)
    assert diagonal == Fraction(151, 57) and 0 >= Fraction(32, 19) - diagonal
    assert Fraction(7*15, 38) - general > Fraction(-1, 2)
    assert Fraction(7*17, 38) > general
    return {
        "certificates": certificates, "forests_by_missing": [counts[i] for i in range(5)],
        "retained_pools_per_missing_mask": [pool_counts[i] for i in range(4)],
        "signature_caps": [edge_caps[i] for i in range(4)],
        "joint_caps": [joint_caps[i] for i in range(4)],
        "global_defect": str(general), "diagonal_defect": str(diagonal),
        "strict_excess": "2b-A = 15 or 2b-A >= 17",
    }


# Four hexadecimal digits encode a row in peg order.
DIAGONAL_SEEDS = {
    2: "1000 0100 0010 0001",
    3: "0112 0221 1001 1022 2011 1200",
    4: "0323 1101 0011 0230 0032 2121 3203",
    5: "0000 0401 2232 3340 1242 4414 0324 2112 1133",
    6: "0300 4111 2422 3333 4440 5455 1221 2503 1102 0051 5434",
    7: "1001 4465 6503 3334 0662 5045 3606 6110 1215 2333 5452 1320",
    8: (
        "7571 1766 5010 2527 3732 0650 6343 1445 1222 2004 5473 0111 4154 "
        "3306"
    ),
    9: (
        "4162 2008 0546 3732 2577 8074 2205 0326 7280 3803 8311 6486 4250 "
        "8637 1113 5417"
    ),
    10: (
        "7022 8358 1993 8466 4219 4451 3679 2780 3533 3045 7115 5132 4968 "
        "8694 0707 6800 9887"
    ),
    11: (
        "24A5 2849 981A 0765 8929 9131 6282 A686 2A63 8491 3300 1256 3098 "
        "7521 7637 4713 9378 5352 7004"
    ),
    12: (
        "12B4 8547 6818 6A36 33AA 7400 0B4B 2039 7292 B57B 3128 7089 1365 "
        "A411 A914 4625 A709 9196 3653 1A5A 5B77"
    ),
    14: (
        "8861 49AB 5285 3894 B4A2 2DDC 2001 8020 0697 032A 3B7D 9110 643B "
        "1C18 9248 DC86 7775 A6C3 9DC6 C932 A399 7A54 D558 8BBC"
    ),
    15: (
        "C339 BEDA A587 39E1 8045 16BA 7A4B 84C0 350C DB22 A976 0858 2067 "
        "ED37 E298 94DD 5613 076D D8A1 4A19 3774 8B5B D1CC 6EB3 CC99 A42E"
    ),
}


def libraries():
    u, v = tetrahedron(), peripheral()
    transitive = [u, homogeneous(1, 0, 2), homogeneous(2, 0, 1), homogeneous(1, 0, 3)]
    cyclic = [u, v] + [homogeneous(i, 0, i % 3 + 1) for i in (1, 2, 3)]
    return transitive, cyclic


def guard_cost(old, new):
    return 1 if old > new else new - old


def verify_guards():
    rows, dims = disjoint_union([tetrahedron()] * 2)
    rows = rows[1:] + rows[:1]  # use a reference that needs relabeling
    rng = Random(42)
    targets = [(5, 4, 6, 2)] + [tuple(rng.randint(2, 6) for _ in PEGS) for _ in range(15)]
    for target in targets:
        reference = rows[0]
        recoded = []
        for row in rows:
            changed = []
            for p, val in enumerate(row):
                if val == reference[p]:
                    val = 0
                elif val == 0:
                    val = reference[p]
                changed.append(val if val < target[p] else 0)
            recoded.append(tuple(changed))
        base = (0,) * 4
        assert recoded[0] == base
        for p, (old, new) in enumerate(zip(dims, target)):
            variants = (1,) if old > new else range(old, new)
            recoded.extend(base[:p] + (c,) + base[p + 1:] for c in variants)
            for slack in (0, Fraction(1, 3), 7):
                change = old - new - slack
                assert guard_cost(old, new) <= max(1, -change)
        assert len(recoded) == len(rows) + sum(map(guard_cost, dims, target))
        assert verify(list(dict.fromkeys(recoded)), target) == prod(target)
    return len(targets)


def verify_diagonal(cyclic):
    u, v, *c = cyclic
    states = closure(set().union(*(partial_masks(block) for block in cyclic)))
    assert states is not None and len(states) == 39
    assert all(left != right or left == 0 for left, right in states)
    seed_rows, records = {}, {}
    assert set(DIAGONAL_SEEDS) == set(range(2, 13)) | {14, 15}
    for a, text in DIAGONAL_SEEDS.items():
        rows = [tuple(int(d, 16) for d in word) for word in text.split()]
        assert len(rows) == (32*a + 18) // 19
        assert verify(rows, (a,) * 4) == a**4
        missing = sum(col.count(0) for col in columns(rows, (a,) * 4))
        assert missing == 0  # required by partial_masks
        relations = partial_masks(rows)
        collisions = sum(
            1 for p, n in relations for left, right in states
            if not (p & left or n & right) and (p | left) == (n | right)
        )
        assert collisions == 0
        seed_rows[a] = rows
        records[a] = {"rows": len(rows), "distinct_responses": a**4, "missing": missing,
                      "partial_signatures": len(relations), "collisions": collisions}

    b13 = [u] + c
    b19 = [u, u, v]
    for blocks, a, q in ((b13, 13, 22), (b19, 19, 32)):
        board, dims = disjoint_union(blocks)
        assert dims == (a,) * 4 and len(board) == q
        assert verify(board, dims) == a**4
    alternate, dims = disjoint_union(
        [homogeneous(i, (i + 1) % 4, (i + 2) % 4) for i in PEGS]
    )
    assert len(alternate) == 24 and dims == (14,) * 4
    assert verify(alternate, dims, repeatable=True) == (14**4, 40)

    # Each base uses at most one seed. Arbitrarily many library blocks may follow it.
    bases = {a: [rows] for a, rows in seed_rows.items()}
    bases.update({13: b13, 19: b19})
    for a, seed in ((16, 3), (17, 4), (18, 5), (20, 7)):
        bases[a] = [seed_rows[seed]] + b13
    assert set(bases) == set(range(2, 21))
    residues = []
    for r in range(19):
        first = next(a for a in bases if a % 19 == r)
        assert first == (r if r >= 2 else r + 19)
        board, dims = disjoint_union(bases[first])
        assert dims == (first,) * 4 and verify(board, dims) == first**4
        q = len(board)
        excess = 19*q - 32*first
        assert excess <= 20
        if r == 16:
            assert excess == 20
        else:
            assert 0 <= excess <= 18 and q == (32*first + 18) // 19
        # Adding B19 preserves the signed numerator and commutes with the ceiling.
        shifted = q + 32
        assert 19*shifted - 32*(first + 19) == excess
        assert (32*(first + 19) + 18) // 19 == (32*first + 18) // 19 + 32
        residues.append({"r": r, "first_order": first, "rows": q, "19q_minus_32a": excess})
    assert verify([], (1,) * 4) == 1 and 0 <= (32 + 18) // 19
    assert max(item["19q_minus_32a"] for item in residues) == 20
    assert max(item["19q_minus_32a"] for item in residues if item["r"] != 16) == 18

    # The two library blocks alone also cover every order from their conductor.
    defects = []
    for a in range(216, 235):
        m = (3*a) % 19
        k, rem = divmod(a - 13*m, 19)
        assert k >= 0 and rem == 0
        defects.append(19*(32*k + 22*m) - 32*a)
    assert max(defects) == 36 and 215 - 13*((3*215) % 19) < 0
    return {
        "cyclic_closure_states": len(states), "seeds": records, "residues": residues,
        "singleton_order_rows": 0, "uniform_excess": "20/19",
        "two_block_excess_from_216": "36/19",
    }


def profiles(blocks):
    """Color matrix by peg and row costs in the declared order of the blocks."""
    colors = [disjoint_union([block])[1] for block in blocks]
    return tuple(zip(*colors)), tuple(map(len, blocks))


def finite_upper(families, diagonal):
    # Every listed combination gives a board. Keep its cheapest cost per palette.
    by_colors = {(a,) * 4: cert["rows"] for a, cert in diagonal["seeds"].items()}
    ranges = ((8, 6, 6, 6), (8, 3, 6, 6, 6))
    for (matrix, costs), limits in zip(families, ranges):
        for n in product(*(range(k) for k in limits)):
            if not any(n):
                continue
            colors = tuple(sum(b*x for b, x in zip(row, n)) for row in matrix)
            if max(colors) <= 32:
                q = sum(c*x for c, x in zip(costs, n))
                by_colors[colors] = min(q, by_colors.get(colors, q))
    ordered = sorted(by_colors.items(), key=lambda entry: entry[1])
    worst, extrema, count = None, [], 0
    for target in combinations_with_replacement(range(2, 23), 4):
        best = None
        for colors, q in ordered:
            if best is not None and q >= best:
                break
            cost = q + sum(map(guard_cost, colors, reversed(target)))
            best = cost if best is None else min(cost, best)
        difference = best - leading_four(*target)
        if worst is None or difference > worst:
            worst, extrema = difference, []
        if difference == worst:
            extrema.append((target, best))
        count += 1
    assert count == 10626
    assert worst == Fraction(1156, 247) and extrema == [((15, 18, 18, 19), 34)]
    return {"finite_tuples": count, "finite_floor0_max": str(worst),
            "finite_floor0_at": list(extrema[0][0]), "finite_cost": extrema[0][1],
            "finite_leading_value": str(leading_four(*extrema[0][0]))}


def dyadic_cover(matrix, costs, candidates, ceiling):
    """Intersect the 16 candidate prefixes on each closed four-dimensional box."""
    scale = 512
    threshold = ceiling * scale
    assert threshold.denominator == 1
    forms = []
    for size in range(5):
        for pegs in combinations(PEGS, size):
            slope = [c - sum(matrix[p][j] for p in pegs) for j, c in enumerate(costs)]
            offsets = [sum(t*e for t, e in zip(slope, ep)) for ep in candidates]
            ordered = sorted((x, idx) for idx, x in enumerate(offsets))
            values = [x for x, _ in ordered]
            prefix = [0]
            for _, idx in ordered:
                prefix.append(prefix[-1] | (1 << idx))
            forms.append((4 - size, slope[:4], values, prefix, offsets))

    full = (1 << len(candidates)) - 1
    todo = [((0,) * 4, (scale,) * 4)]
    volume = leaves = 0
    peak = None
    while todo:
        lo, hi = todo.pop()
        eligible = full
        maxima = []
        for constant, slope, values, prefix, offsets in forms:
            base = constant*scale - sum(t*(l if t >= 0 else h)
                                        for t, l, h in zip(slope, lo, hi))
            limit = (threshold.numerator - base) // scale
            eligible &= prefix[bisect_right(values, limit)]
            if not eligible:
                break
            maxima.append((base, offsets))
        if eligible:
            index = (eligible & -eligible).bit_length() - 1
            maximum = max(base + scale*offsets[index] for base, offsets in maxima)
            assert len(maxima) == 16 and maximum <= threshold
            peak = maximum if peak is None else max(peak, maximum)
            volume += prod(h - l for l, h in zip(lo, hi))
            leaves += 1
            continue
        d = max(range(4), key=lambda j: hi[j] - lo[j])
        assert hi[d] - lo[d] >= 2 and (hi[d] - lo[d]) % 2 == 0
        mid = ((lo[d] + hi[d]) // 2,)
        todo.append((lo, hi[:d] + mid + hi[d+1:]))
        todo.append((lo[:d] + mid + lo[d+1:], hi))
    assert volume == scale**4
    return leaves, Fraction(peak, scale)


def run():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    verify_cones()  # compatibility and real optima for both rounding families
    transitive, cyclic = libraries()
    lower = verify_lower()
    diagonal = verify_diagonal(cyclic)
    families = [profiles(blocks) for blocks in (transitive, cyclic)]
    upper = finite_upper(families, diagonal)
    for family, name, limits, bound, count in zip(
        families, ("transitive", "cyclic"), ((3, 3, 3, 3), (5, 2, 3, 3, 2)),
        (Fraction(47, 8), Fraction(383, 64)), (1455, 16767),
    ):
        candidates = list(product(*(range(k) for k in limits)))
        leaves, peak = dyadic_cover(*family, candidates, bound)
        assert (leaves, peak) == (count, bound)
        upper[name] = {"dyadic_boxes": leaves, "exact_upper_bound": str(peak)}
    assert max(map(Fraction, (upper["finite_floor0_max"], upper["transitive"]["exact_upper_bound"],
                              upper["cyclic"]["exact_upper_bound"]))) == Fraction(383, 64) < 6
    return {"lower": lower, "diagonal_construction": diagonal, "global_construction": upper,
            "simultaneous_alphabet_checks": verify_guards()}


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    print(json.dumps(run(), indent=2, sort_keys=True))
