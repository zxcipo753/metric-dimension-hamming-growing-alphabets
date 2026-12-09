# The metric dimension of Hamming graphs with growing alphabets

Qian Peng and Peiwei Wu · December 9, 2026  
Correspondence to Qian Peng at qianpeng@student.unimelb.edu.au.  
[Qian Peng's ORCID](https://orcid.org/0009-0009-2486-2485) · [Peiwei Wu's ORCID](https://orcid.org/0009-0008-3096-1669)

Cite this version as Qian Peng and Peiwei Wu, *The metric dimension of Hamming graphs with growing alphabets*, v1.1.0 (2026). [Zenodo DOI 10.5281/zenodo.24989924](https://doi.org/10.5281/zenodo.24989924).

[Read the manuscript](paper.pdf) · [LaTeX source](paper.tex) · [Verification results](verify/verification_summary.json)

The metric dimension of a Cartesian product of cliques is the fewest landmarks whose distances distinguish all vertices. The paper determines its four-factor leading term for every ordered vector of alphabet sizes. The signed error satisfies $-11\le D_4-\Phi_4<16$ for every choice of positive orders. The leading function is nonconvex and equals $32a/19$ on the diagonal. For ordered sizes $s\le u\le v\le A$, the dimension is exactly $A-1$ whenever $A\ge 2v+1$. The example $D_4(3,3,3,6)=6$ shows that the uniform threshold cannot be lowered to $2v$. The paper characterizes equality with the leading term of the largest proper subproduct. On the slice $(b,b,b,A)$ with $2\le b\le A<2b$, the four-factor dimension strictly exceeds the largest proper-subproduct dimension whenever $2b-A\ge59$.

For every fixed number $d$ of equal factors the limiting ratio $c_d$ exists and is strictly below two. As $d$ grows, $\log(1/(2-c_d))=\Theta(d\log d)$. For five factors the certified interval is $126/71\le c_5\le228/125$. Its exact value, the general four-factor additive corrections, and a leading constant in the logarithmic estimate remain open.

## Reproduce the certificates

Run the following from the repository root with Python 3.8 or later. The programs use one process, the standard library, and exact integer or rational arithmetic.

```sh
OMP_NUM_THREADS=1 python3 verify/verify_all.py
```

A successful run prints a result for each certificate and replaces [verification_summary.json](verify/verification_summary.json). The JSON is deterministic. Assertions must be enabled. To check just the construction in Proposition 6.2 on the selected orders, run `python3 verify/four_factor_blocks.py --dominant-only`. This checks the matching blocks and, for odd orders, the two extra rows. The proposition and its sharpness are proved in the manuscript.

The finite checks cover the following portions of the proofs.

| File | What it verifies |
| --- | --- |
| [four_factor_facets.py](verify/four_factor_facets.py) | The 64 tournaments, both integer discharging tables, and every permitted pair of center profiles. |
| [four_factor_cones.py](verify/four_factor_cones.py) | Block compatibility, exact ordered dual vertices, all 14 chamber rays and their block multiplicities, and finite integer cross-checks of the three unequal slices ($A\le 30$) and equality locus ($A\le 13$) proved analytically in Section 6. |
| [four_factor_blocks.py](verify/four_factor_blocks.py) | The 32-row diagonal board, all allocations in its 64-row double, alternative boards, guard rows, the $2v$-row dominant-factor construction on selected orders, and collisions in the paired-center and tetrahedral candidates. |
| [high_dim_bounds.py](verify/high_dim_bounds.py) | Finite examples of the word action, the sharpness words, the alternating identity, and Euler-trail multiplicities. |
| [five_factor_lower.py](verify/five_factor_lower.py) | All 59,049 assignments in 513 orbits, including the 31 exceptional integer price vectors. |
| [five_factor_upper.py](verify/five_factor_upper.py) | The affine-line triples, the six radius-ten balls in the matrix cover, compatible transfer signatures, and the five palette totals. |
| [finite_cases.py](verify/finite_cases.py) | All explicit boards in the finite-values table, Abdollahi's ten landmarks, and exhaustive exclusions one row below each of the eight exact values. |

[boards.py](verify/boards.py) contains the common partition, response, and mask operations. The proofs of replication, uniform rounding, puncturing, and the large-dimension trail bound are in the manuscript. In particular the finite trail examples check instances of a general analytic argument.

## Build the paper

The source includes both TikZ figures, the numerical tables, and the bibliography. The staged PDF was built with Tectonic 0.17.0. The fixed build date makes the output reproducible with the same TeX bundle.

```sh
SOURCE_DATE_EPOCH=1796774400 tectonic -X compile paper.tex
```

## Finite results and prior work

The local exclusions establish the decrease from four landmarks on orders $(2,2,2,2)$ to three on $(2,2,2,3)$, as well as the other exact cases in Proposition 9.1. The 17-row ten-color witness gives an upper bound. For six colors this repository checks two ten-row witnesses. The matching lower bound of ten is reported in a separate proof submission. [Abdollahi's witness](https://mathoverflow.net/questions/514640) · [External lower-bound submission](https://github.com/lefttosolve2/open-math-agents/pull/181828)

Jung's Zenodo preprint compiles a table of 114 selected four-factor products. The manuscript cites that preprint for all eight exact values in Proposition 9.1 and gives independent certificates by enumerating partitions of the landmark rows. Its introduction also summarizes the three-factor results of Gledel and Jäger, Jung, and Wu and Peng. [Jung (four factors)](https://doi.org/10.5281/zenodo.24942310) · [Gledel and Jäger](https://arxiv.org/abs/2408.17229v1) · [Jung (three factors)](https://doi.org/10.5281/zenodo.24553339) · [Wu and Peng](https://hexagonmath.org/2611.01415v1)
