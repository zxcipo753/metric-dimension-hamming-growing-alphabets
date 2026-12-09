# The metric dimension of Hamming graphs with growing alphabets

Qian Peng and Peiwei Wu · December 9, 2026  
Correspondence to Qian Peng at qianpeng@student.unimelb.edu.au.  
[Qian Peng's ORCID](https://orcid.org/0009-0009-2486-2485) · [Peiwei Wu's ORCID](https://orcid.org/0009-0008-3096-1669)

Qian Peng and Peiwei Wu, *The metric dimension of Hamming graphs with growing alphabets*, v2.0.0 (2026). [Zenodo concept DOI 10.5281/zenodo.24979216 (all versions)](https://doi.org/10.5281/zenodo.24979216).

[Read the manuscript](paper.pdf) · [LaTeX source](paper.tex) · [Lean 4 formalization](lean/README.md) · [Verification results](verify/verification_summary.json) · [v2.0.0 source tree](https://github.com/zxcipo753/metric-dimension-hamming-growing-alphabets/tree/v2.0.0) · [Versioned PDF](https://github.com/zxcipo753/metric-dimension-hamming-growing-alphabets/blob/v2.0.0/paper.pdf)

The metric dimension of a Cartesian product of cliques is the fewest landmarks whose distances distinguish all vertices. For four positive orders $s\le u\le v\le A$, the paper determines an explicit nonconvex leading function $\Phi_4$ and proves
$$
-\frac{40}{13}\le D_4(s,u,v,A)-\Phi_4(s,u,v,A)\le\frac{383}{64}.
$$
For four equal orders $a\ge1$, the error from $32a/19$ lies in $[-151/57,20/19]$. At most $\lceil32a/19\rceil$ landmarks suffice whenever $a\not\equiv16\pmod{19}$. Thirteen explicit boards in Appendix B extend along their residue classes by adding a 32-row block on 19 colors. They include 17-, 19- and 21-row boards at orders 10, 11 and 12, respectively.

The dimension equals $A-1$ whenever $A\ge2v+1$. The example $D_4(3,3,3,6)=6$ shows that this uniform threshold is sharp. The paper also characterizes equality with the leading term of the largest proper subproduct. On $(b,b,b,A)$ with $2\le b\le A<2b$, the four-factor dimension strictly exceeds $\lfloor(A+2b)/2\rfloor$ whenever $2b-A=15$ or $2b-A\ge17$.

For every fixed number $d$ of equal factors the limiting ratio $c_d$ exists and is strictly below two. As $d$ grows, $\log(1/(2-c_d))=\Theta(d\log d)$. For five factors the certified interval is $126/71\le c_5\le228/125$. Its exact value, the general four-factor additive corrections, and a leading constant in the logarithmic estimate remain open.

## Reproduce the certificates

Run the following from the repository root with Python 3.8 or later. The programs use one process, the standard library, and exact integer or rational arithmetic.

```sh
OMP_NUM_THREADS=1 python3 verify/verify_all.py
```

A successful run prints a result for each certificate and replaces [verification_summary.json](verify/verification_summary.json). The JSON is deterministic. Assertions must be enabled. To check just the construction in Proposition 6.2 on selected orders, run `python3 verify/four_factor_blocks.py --dominant-only`. This checks the matching blocks and, for odd orders, the two extra rows. The proposition and its sharpness are proved in the manuscript.

The finite checks cover the following portions of the proofs.

| File | What it verifies |
| --- | --- |
| [four_factor_facets.py](verify/four_factor_facets.py) | The 64 tournaments, both integer discharging tables, and every permitted pair of center profiles. |
| [verify_v120_upgrades.py](verify/verify_v120_upgrades.py) | The four finite discharging tables, 388 forests, joint signed-mask bounds, all 13 diagonal witnesses and 19 residue classes, 10,626 finite targets and the two complete dyadic covers. Run directly with `python3 verify/verify_v120_upgrades.py`. |
| [four_factor_cones.py](verify/four_factor_cones.py) | Block compatibility, exact ordered dual vertices, all 14 chamber rays and their block multiplicities, and finite integer cross-checks of the three unequal slices ($A\le 30$) and equality locus ($A\le 13$) proved analytically in Section 6. |
| [four_factor_blocks.py](verify/four_factor_blocks.py) | The 32-row diagonal board, all allocations in its 64-row double, alternative boards, guard rows, the $2v$-row dominant-factor construction on selected orders, and collisions in the paired-center and tetrahedral candidates. |
| [high_dim_bounds.py](verify/high_dim_bounds.py) | Finite examples of the word action, the sharpness words, the alternating identity, and Euler-trail multiplicities. |
| [five_factor_lower.py](verify/five_factor_lower.py) | All 59,049 assignments in 513 orbits, including the 31 exceptional integer price vectors. |
| [five_factor_upper.py](verify/five_factor_upper.py) | The affine-line triples, the six radius-ten balls in the matrix cover, compatible transfer signatures, and the five palette totals. |
| [finite_cases.py](verify/finite_cases.py) | All explicit boards in the finite-values table, Abdollahi's ten landmarks, and exhaustive exclusions one row below each of the eight exact values. |

[boards.py](verify/boards.py) contains the common partition, response, and mask operations. The manuscript proves the replication, alphabet changes, reduction to the rounding boxes, puncturing and the large-dimension trail bound. In particular the finite trail examples check instances of a general analytic argument.

## Lean 4 formalization

The [`lean/`](lean/) directory contains a complete, self-contained **Lean 4.35.0** formalization (pinned Mathlib commit `56a005855ea17e0b0958f73ec801ae140b0a1679`, 54 files, 25,294 lines) of Theorems 1–3, Corollaries 1.1 and 6.1, the `(b,b,b,A)` strict-excess threshold, Proposition 6.2 (dominant-factor threshold and sharpness), and the non-monotonicity witness $D_4(2,2,2,3)=3<4=D_4(2,2,2,2)$.

- Top-level specifications in [`lean/Hamming/SpecGate.lean`](lean/Hamming/SpecGate.lean) are stated directly on Mathlib's `SimpleGraph` and `SimpleGraph.dist`, with proved equivalences to Hamming distance (`hammingGraph_dist_eq`) and the four-factor box product `K_s □ K_u □ K_v □ K_A` (`D4_eq_metricDim_boxProd`), and definitional `rfl` checks in [`lean/Hamming/Audit.lean`](lean/Hamming/Audit.lean).
- **Zero** `sorry`, `admit`, custom `axiom`, or `native_decide`; `#print axioms` reports strictly `[propext, Classical.choice, Quot.sound]`.
- Double-kernel replay verified via `leanexport` (`22,720` declarations, `180,051,012` bytes), `leanchecker --from-export`, `leanchecker-paranoid --from-export`, `lake env leanchecker --fresh` (`Hamming.MainTheorem` and `Hamming.Audit`), and the independent Rust typechecker `nanoda_bin` (`24,041` declarations checked with no errors).

```sh
cd lean
lake --wfail build Hamming Hamming.MainTheorem Hamming.Audit
python3 -B check_lean.py --fresh
```

See [`lean/README.md`](lean/README.md) for the full module breakdown and checksums.

## Build the paper

The source includes both TikZ figures, the numerical tables, and the bibliography. The staged PDF was built with Tectonic 0.17.0. The fixed build date makes the output reproducible with the same TeX bundle.

```sh
SOURCE_DATE_EPOCH=1796774400 tectonic -X compile paper.tex
```

## Finite results and prior work

The local exclusions establish the decrease from four landmarks on orders $(2,2,2,2)$ to three on $(2,2,2,3)$, as well as the other exact cases in Proposition 9.1. The finite table gives a 17-row ten-color witness. The second 17-row witness in Appendix B uses all ten colors on every peg and accepts arbitrary cyclic blocks. For six colors this repository checks two ten-row witnesses. The matching lower bound of ten is reported in a separate proof submission. [Abdollahi's witness](https://mathoverflow.net/questions/514640) · [External lower-bound submission](https://github.com/lefttosolve2/open-math-agents/pull/181828)

Jung's Zenodo preprint compiles a table of 114 selected four-factor products. The manuscript cites that preprint for all eight exact values in Proposition 9.1 and gives independent certificates by enumerating partitions of the landmark rows. Its introduction also summarizes the three-factor results of Gledel and Jäger, Jung, and Wu and Peng. [Jung (four factors)](https://doi.org/10.5281/zenodo.24942310) · [Gledel and Jäger](https://arxiv.org/abs/2408.17229v1) · [Jung (three factors)](https://doi.org/10.5281/zenodo.24553339) · [Wu and Peng](https://hexagonmath.org/2611.01415v1)
