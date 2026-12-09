# Formalization of *The metric dimension of Hamming graphs with growing alphabets* (Lean 4)

Qian Peng (corresponding author, `qianpeng@student.unimelb.edu.au`, [ORCID 0009-0009-2486-2485](https://orcid.org/0009-0009-2486-2485)) and Peiwei Wu ([ORCID 0009-0008-3096-1669](https://orcid.org/0009-0008-3096-1669)) · December 9, 2026

End-to-end **Lean 4.35.0** formalization (pinned Mathlib commit `56a005855ea17e0b0958f73ec801ae140b0a1679`) of every main theorem, corollary, and threshold of *The metric dimension of Hamming graphs with growing alphabets*, independently verified with Lean's default and paranoid kernels (`leanchecker`, `leanchecker-paranoid`) and the Rust typechecker `nanoda_bin`.

## Top-Level Spec-Gate

[`Hamming/SpecGate.lean`](Hamming/SpecGate.lean) defines Hamming graphs, resolving sets, and metric dimension directly on Mathlib's `SimpleGraph` and `SimpleGraph.dist`, proves shortest-path distance equals Hamming distance (`hammingGraph_dist_eq`), and proves the four-factor Hamming graph is isomorphic to the iterated Mathlib box product `K_s □ K_u □ K_v □ K_A` (`D4_eq_metricDim_boxProd`). It states:

- `Theorem1_FourFactorsStmt` — exact `Φ_4` ray limit, uniform additive error `[-40/13, 383/64]` for all `1 ≤ s ≤ u ≤ v ≤ A`, diagonal limit `c_4 = 32/19`, diagonal error `[-151/57, 20/19]` for all `a ≥ 1`, ceiling `≤ ⌈32a/19⌉` on all `a ≢ 16 (mod 19)`, and `D_4(19k,…) ≤ 32k`;
- `Theorem2_HighDimGapStmt` — existence of `c_d < 2` for every `d ≥ 2` and `log(1/(2 - c_d)) = Θ(d log d)`;
- `Theorem3_FiveFactorsStmt` — five-factor diagonal bounds `126/71 ≤ c_5 ≤ 228/125`;
- `Cor1_SlicesNonconvexStmt` — exact unequal slices `(s,A,A,A)`, `(s,s,A,A)`, `(b,b,b,A)` and nonconvexity of `Φ_4`;
- `Cor6_LocusAndSliceStmt` — proper-subproduct equality locus `Φ_4 = P` and finite `(b,b,b,A)` strict excess for `2b - A = 15` or `2b - A ≥ 17`;
- `Prop6_DominantFactorStmt` — dominant-factor threshold `A ≥ 2v + 1 → D_4(s,u,v,A) = A - 1` and sharpness `D_4(3,3,3,6) = 6`;
- `Prop9_NonMonotoneStmt` — non-monotonicity witness `D_4(2,2,2,3) = 3 < 4 = D_4(2,2,2,2)`.

[`Hamming/MainTheorem.lean`](Hamming/MainTheorem.lean) exports `Hamming.MainTheorem.all_main_theorems : Hamming.SpecGate.AllMainTheoremsStmt`, and [`Hamming/Audit.lean`](Hamming/Audit.lean) verifies by definitional equality (`rfl`) that each of the seven specifications expands directly to its un-wrapped Mathlib `SimpleGraph` statement. The three-factor projection lower bound `P - 3/2` and `s = 1` upper bound are proved directly without external citations.

## Architecture (`Hamming.lean` + 53 modules, 25,294 lines)

- `Hamming/SpecGate.lean` & `Hamming/Contracts.lean`: pure Mathlib `SimpleGraph` specifications, distance/box-product equivalences, board/partial-relation bridges, and module contracts.
- `Hamming/Core.lean` & `Hamming/Core/` (`Basic`, `Copying`, `LocalGraph`, `Consequences`, `Dominant`): repeatability, augmentation (`γ_d`), alphabet changes, ray limits, local ownership, bipartite forest bound, elementary `d = 2, 3` projection lower bound, slices, dominant-factor theorem and sharpness, and non-monotonicity witness.
- `Hamming/D4Lower.lean` & `Hamming/D4Lower/` (`Common`, `Signatures`, `Tournament`, `SourceFree`, `Certificates`, `Discharging`): four-factor tournament classification, six-edge center exchange, algebraic signature-pool and forest bounds, four discharging certificates, and the `-40/13` global and `-151/57` diagonal lower bounds.
- `Hamming/D4Upper.lean` & `Hamming/D4Upper/` (`Blocks`, `BlockV`, `Refutation`, `SeedsBase`, `SeedsA`–`E`, `Seeds`, `Diagonal`, `Cones`, `FiniteCases`, `BoxCover`, `TransitiveCover`, `CyclicCoverBase`, `CyclicCover0`–`4`, `CyclicCover`): compatible block libraries, sparse refutation trees for `V` and the 13 diagonal seeds, 19 residue classes, closed-form cone decompositions, finite target palettes, and certified dyadic covers yielding `+383/64`, `+20/19`, and the 18/19 ceiling bound.
- `Hamming/D5Bounds.lean` & `Hamming/D5Bounds/` (`PriceTables`, `LowerPrices`, `LowerBound`, `ThreeMatchingBlock`, `TwoMatchingBlock`, `UpperBound`): algebraic `max k_i ≤ 2` plus symmetry-reduced 810-case five-factor lower bound (`126/71`), and affine-line tetrahedra plus word-group girth-`>20` two-matching upper bound (`228/125`).
- `Hamming/HighDim.lean` & `Hamming/HighDim/` (`WordGroup`, `Puncturing`, `GoodTrails`, `EulerMultiplicity`, `TrailCounting`): reduced-word involution groups, girth-`>2d` puncturing (`2 - c_d ≥ 2/B_d`), good-trail counting, alternating telescoping, Euler multiplicity `k^(2r+1)`, and `log(1/(2 - c_d)) = Θ(d log d)`.
- `Hamming/MainTheorem.lean`, `Hamming/Audit.lean`, `Hamming.lean`: final theorem assembly, `rfl` Spec-Gate checks, and library barrel.

## Verification

- **Axioms:** strictly `[propext, Classical.choice, Quot.sound]` (`0` `sorry`, `0` `admit`, `0` custom `axiom`, `0` `native_decide`).
- **Build:** `lake --wfail build Hamming Hamming.MainTheorem Hamming.Audit` exits `0` with `0` warnings.
- **Proof export (`leanexport`):** `180,051,012` bytes (`22,720` exported declarations; SHA-256 `7d99045935a3d136b6f1ac0b3b3438143d45cce0f99bbacc5d989db3b0d2c134`).
- **Kernel replay:** `leanchecker --from-export`, `leanchecker-paranoid --from-export`, `lake env leanchecker --fresh Hamming.MainTheorem`, and `lake env leanchecker --fresh Hamming.Audit` all exit `0`.
- **Independent Rust typechecker (`nanoda_bin`):** `Checked 24041 declarations with no errors` (`unpermitted_axiom_hard_error: true`, `permitted_axioms: ["Classical.choice", "Quot.sound", "propext"]`).

To reproduce the build and full double-kernel check:

```sh
lake --wfail build Hamming Hamming.MainTheorem Hamming.Audit
python3 -B check_lean.py
```

Add `--fresh` to `check_lean.py` to also replay `lake env leanchecker --fresh` across all transitive Mathlib imports.
