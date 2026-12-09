module

public import Hamming.SpecGate
public import Hamming.Contracts
public import Hamming.Core
public import Hamming.D4Lower
public import Hamming.D4Upper
public import Hamming.D5Bounds
public import Hamming.HighDim
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# Main Theorem Assembly (`SpecGate` ← `M1..M5`)

Wires together all five strictly file-disjoint worker modules:
- `Hamming.Core` (`M1`): `coreContract`, `cor1_slices_nonconvex`, `cor6_locus_and_slice`,
  `prop6_dominant_factor`, `prop9_non_monotone`;
- `Hamming.D4Lower` (`M2`): `d4_lower_global` (`-40/13`), `d4_lower_diagonal` (`-151/57`);
- `Hamming.D4Upper` (`M3`): `d4_upper_global` (`+383/64`), `d4_upper_diagonal` (`+20/19`),
  `d4_upper_diagonal_18_mod_19`, `d4_upper_19k`;
- `Hamming.D5Bounds` (`M4`): `theorem3_five_factors` (`126/71 ≤ c_5 ≤ 228/125`);
- `Hamming.HighDim` (`M5`): `wordGroupContract`, `theorem2_high_dim_gap` (`c_d < 2`, `Θ(d log d)`).

Discharges `Hamming.SpecGate.AllMainTheoremsStmt` and provides the definitional `rfl`
certificate `spec_gate_rfl`.
-/

namespace Hamming.MainTheorem

open Hamming.SpecGate Hamming.Contracts Filter Topology

/-! ## Elementary scaling and perturbation lemmas for `Phi4` -/

private lemma abs_max_sub_max_le (a b c d : ℝ) :
    |max a b - max c d| ≤ max |a - c| |b - d| := by
  rw [abs_le]
  have hac := le_abs_self (a - c)
  have hca := neg_le_abs (a - c)
  have hbd := le_abs_self (b - d)
  have hdb := neg_le_abs (b - d)
  constructor
  · have h1 : c - max |a - c| |b - d| ≤ a := by
      have : |a - c| ≤ max |a - c| |b - d| := le_max_left _ _
      linarith
    have h2 : d - max |a - c| |b - d| ≤ b := by
      have : |b - d| ≤ max |a - c| |b - d| := le_max_right _ _
      linarith
    have h3 : max c d ≤ max a b + max |a - c| |b - d| :=
      max_le (by linarith [le_max_left a b]) (by linarith [le_max_right a b])
    linarith
  · have h1 : a ≤ c + max |a - c| |b - d| := by
      have : |a - c| ≤ max |a - c| |b - d| := le_max_left _ _
      linarith
    have h2 : b ≤ d + max |a - c| |b - d| := by
      have : |b - d| ≤ max |a - c| |b - d| := le_max_right _ _
      linarith
    have h3 : max a b ≤ max c d + max |a - c| |b - d| := by
      apply max_le
      · linarith [le_max_left c d]
      · linarith [le_max_right c d]
    linarith

private lemma abs_min_sub_min_le (a b c d : ℝ) :
    |min a b - min c d| ≤ max |a - c| |b - d| := by
  rw [abs_le]
  have hac := le_abs_self (a - c)
  have hca := neg_le_abs (a - c)
  have hbd := le_abs_self (b - d)
  have hdb := neg_le_abs (b - d)
  have hml := le_max_left |a - c| |b - d|
  have hmr := le_max_right |a - c| |b - d|
  constructor
  · have h3 : min c d - max |a - c| |b - d| ≤ min a b :=
      le_min (by linarith [min_le_left c d]) (by linarith [min_le_right c d])
    linarith
  · have h3 : min a b - max |a - c| |b - d| ≤ min c d :=
      le_min (by linarith [min_le_left a b]) (by linarith [min_le_right a b])
    linarith

private lemma phi4_scale {t : ℝ} (ht : 0 ≤ t) (s u v A : ℝ) :
    Phi4 (t * s) (t * u) (t * v) (t * A) = t * Phi4 s u v A := by
  unfold Phi4 P4 L4 m4
  have hP :
      max (t * A) (max (2 * (t * v + t * A) / 3) ((t * u + t * v + t * A) / 2)) =
        t * max A (max (2 * (v + A) / 3) ((u + v + A) / 2)) := by
    rw [mul_max_of_nonneg _ _ ht, mul_max_of_nonneg _ _ ht]
    congr 1; congr 1 <;> ring
  have hL : (4 * (t * A) + 6 * (t * s + t * u + t * v)) / 13 =
      t * ((4 * A + 6 * (s + u + v)) / 13) := by ring
  have hm :
      max 0 (min (3 * (t * s) - t * A - t * u) (3 * (t * u) - t * A - t * v)) =
        t * max 0 (min (3 * s - A - u) (3 * u - A - v)) := by
    rw [mul_max_of_nonneg _ _ ht, mul_zero, mul_min_of_nonneg _ _ ht]
    congr 1; congr 1 <;> ring
  have hLm :
      (4 * (t * A) + 6 * (t * s + t * u + t * v)) / 13 -
          2 * max 0 (min (3 * (t * s) - t * A - t * u) (3 * (t * u) - t * A - t * v)) / 247 =
        t * ((4 * A + 6 * (s + u + v)) / 13 -
          2 * max 0 (min (3 * s - A - u) (3 * u - A - v)) / 247) := by
    rw [hL, hm]; ring
  rw [hP, hLm, ← mul_max_of_nonneg _ _ ht]

private lemma phi4_perturbation_bound {s s' u u' v v' A A' : ℝ}
    (hs : |s' - s| ≤ 1) (hu : |u' - u| ≤ 1) (hv : |v' - v| ≤ 1) (hA : |A' - A| ≤ 1) :
    |Phi4 s' u' v' A' - Phi4 s u v A| ≤ 8 := by
  rw [abs_le] at hs hu hv hA
  have hP : |P4 u' v' A' - P4 u v A| ≤ 8 := by
    unfold P4
    have h1 : |2 * (v' + A') / 3 - 2 * (v + A) / 3| ≤ 8 := by
      rw [abs_le]; constructor <;> linarith
    have h2 : |(u' + v' + A') / 2 - (u + v + A) / 2| ≤ 8 := by
      rw [abs_le]; constructor <;> linarith
    have h3 : |A' - A| ≤ 8 := by
      rw [abs_le]; constructor <;> linarith
    have h23 :
        |max (2 * (v' + A') / 3) ((u' + v' + A') / 2) -
          max (2 * (v + A) / 3) ((u + v + A) / 2)| ≤ 8 :=
      (abs_max_sub_max_le _ _ _ _).trans (max_le h1 h2)
    exact (abs_max_sub_max_le _ _ _ _).trans (max_le h3 h23)
  have hL : |L4 s' u' v' A' - L4 s u v A| ≤ 2 := by
    unfold L4
    rw [abs_le]; constructor <;> linarith
  have hm : |m4 s' u' v' A' - m4 s u v A| ≤ 5 := by
    unfold m4
    have hm1 : |(3 * s' - A' - u') - (3 * s - A - u)| ≤ 5 := by
      rw [abs_le]; constructor <;> linarith
    have hm2 : |(3 * u' - A' - v') - (3 * u - A - v)| ≤ 5 := by
      rw [abs_le]; constructor <;> linarith
    have hmin :
        |min (3 * s' - A' - u') (3 * u' - A' - v') -
          min (3 * s - A - u) (3 * u - A - v)| ≤ 5 :=
      (abs_min_sub_min_le _ _ _ _).trans (max_le hm1 hm2)
    exact (abs_max_sub_max_le 0 _ 0 _).trans (max_le (by norm_num) hmin)
  have hLm : |(L4 s' u' v' A' - 2 * m4 s' u' v' A' / 247) -
      (L4 s u v A - 2 * m4 s u v A / 247)| ≤ 8 := by
    rw [abs_le] at hL hm ⊢
    constructor <;> linarith
  unfold Phi4
  exact (abs_max_sub_max_le _ _ _ _).trans (max_le hP hLm)

private lemma abs_max_one_floor_sub_le_one {x : ℝ} (hx : 0 ≤ x) :
    |((max 1 ⌊x⌋₊ : ℕ) : ℝ) - x| ≤ 1 := by
  have hfl_le : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx
  have hlt_fl : x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
  have hmax : ((max 1 ⌊x⌋₊ : ℕ) : ℝ) = max (1 : ℝ) (⌊x⌋₊ : ℝ) := by
    push_cast; rfl
  rw [hmax, abs_le]
  constructor
  · linarith [le_max_right (1 : ℝ) (⌊x⌋₊ : ℝ)]
  · have : max (1 : ℝ) (⌊x⌋₊ : ℝ) ≤ x + 1 := max_le (by linarith) (by linarith)
    linarith

private lemma phi4_one_one_one_one : Phi4 1 1 1 1 = 32 / 19 := by
  norm_num [Phi4, P4, L4, m4]

/-! ## Assembly of all main theorems (`v1.2.0`) -/

/-- **Theorem 1 (Four factors)** assembled from `M1` (`Core`), `M2` (`D4Lower`), and `M3` (`D4Upper`). -/
theorem theorem1_four_factors : Theorem1_FourFactorsStmt := by
  have hCore := Hamming.Core.coreContract
  have hGlobal : ∀ s u v A : ℕ, 1 ≤ s → s ≤ u → u ≤ v → v ≤ A →
      -(40 : ℝ) / 13 ≤ (D4 s u v A : ℝ) - Phi4 s u v A ∧
      (D4 s u v A : ℝ) - Phi4 s u v A ≤ 383 / 64 :=
    fun s u v A hs hsu huv hvA =>
      ⟨Hamming.D4Lower.d4_lower_global hCore s u v A hs hsu huv hvA,
       Hamming.D4Upper.d4_upper_global hCore s u v A hs hsu huv hvA⟩
  have hRay : ∀ s u v A : ℝ, 0 ≤ s → s ≤ u → u ≤ v → v ≤ A →
      HasRayLimit 4 ![s, u, v, A] (Phi4 s u v A) := by
    intro s u v A hs hsu huv hvA
    unfold HasRayLimit
    have hbound :
        ∀ᶠ t : ℝ in atTop,
          ‖(D 4 (fun i => max 1 ⌊t * ![s, u, v, A] i⌋₊) : ℝ) / t - Phi4 s u v A‖ ≤ 14 / t := by
      filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with t ht
      have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht
      have ht_nonneg : 0 ≤ t := le_of_lt ht_pos
      let sN := max 1 ⌊t * s⌋₊
      let uN := max 1 ⌊t * u⌋₊
      let vN := max 1 ⌊t * v⌋₊
      let AN := max 1 ⌊t * A⌋₊
      have hvec : (fun i : Fin 4 => max 1 ⌊t * ![s, u, v, A] i⌋₊) = ![sN, uN, vN, AN] := by
        ext i; fin_cases i <;> rfl
      rw [hvec]
      change ‖(D4 sN uN vN AN : ℝ) / t - Phi4 s u v A‖ ≤ 14 / t
      have hsN1 : 1 ≤ sN := le_max_left _ _
      have hsuN : sN ≤ uN :=
        max_le_max_left 1 (Nat.floor_mono (mul_le_mul_of_nonneg_left hsu ht_nonneg))
      have huvN : uN ≤ vN :=
        max_le_max_left 1 (Nat.floor_mono (mul_le_mul_of_nonneg_left huv ht_nonneg))
      have hvAN : vN ≤ AN :=
        max_le_max_left 1 (Nat.floor_mono (mul_le_mul_of_nonneg_left hvA ht_nonneg))
      obtain ⟨hlo, hhi⟩ := hGlobal sN uN vN AN hsN1 hsuN huvN hvAN
      have hpert : |Phi4 sN uN vN AN - t * Phi4 s u v A| ≤ 8 := by
        rw [← phi4_scale ht_nonneg s u v A]
        exact phi4_perturbation_bound
          (abs_max_one_floor_sub_le_one (mul_nonneg ht_nonneg hs))
          (abs_max_one_floor_sub_le_one (mul_nonneg ht_nonneg (hs.trans hsu)))
          (abs_max_one_floor_sub_le_one (mul_nonneg ht_nonneg (hs.trans (hsu.trans huv))))
          (abs_max_one_floor_sub_le_one (mul_nonneg ht_nonneg (hs.trans (hsu.trans (huv.trans hvA)))))
      have hdiff : |(D4 sN uN vN AN : ℝ) - t * Phi4 s u v A| ≤ 14 := by
        rw [abs_le] at hpert ⊢
        constructor <;> linarith
      rw [Real.norm_eq_abs]
      have hdiv : (D4 sN uN vN AN : ℝ) / t - Phi4 s u v A =
          ((D4 sN uN vN AN : ℝ) - t * Phi4 s u v A) / t := by
        field_simp [ne_of_gt ht_pos]
      rw [hdiv, abs_div, abs_of_pos ht_pos]
      exact div_le_div_of_nonneg_right hdiff ht_nonneg
    have hzero : Tendsto (fun t : ℝ => (14 : ℝ) / t) atTop (nhds 0) := by
      simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.const_mul (14 : ℝ))
    exact tendsto_sub_nhds_zero_iff.mp (squeeze_zero_norm' hbound hzero)
  have hDiagLim : HasDiagLimit 4 (32 / 19) := by
    have h1 := hRay 1 1 1 1 (by norm_num) le_rfl le_rfl le_rfl
    rw [phi4_one_one_one_one] at h1
    have hvec1 : (![(1 : ℝ), 1, 1, 1] : Fin 4 → ℝ) = fun _ => 1 := by
      ext i; fin_cases i <;> rfl
    rw [hvec1] at h1
    exact h1.to_diagLimit
  refine ⟨hRay, hGlobal, hDiagLim, ?_, ?_, ?_⟩
  · intro a ha
    exact ⟨Hamming.D4Lower.d4_lower_diagonal hCore a ha,
           Hamming.D4Upper.d4_upper_diagonal hCore a ha⟩
  · exact Hamming.D4Upper.d4_upper_diagonal_18_mod_19 hCore
  · exact Hamming.D4Upper.d4_upper_19k hCore

/-- **Theorem 2 (The diagonal in arbitrary dimension)** from `M1` (`Core`) and `M5` (`HighDim`). -/
theorem theorem2_high_dim_gap : Theorem2_HighDimGapStmt :=
  Hamming.HighDim.theorem2_high_dim_gap Hamming.Core.coreContract

/-- **Theorem 3 (Five factors)** from `M1` (`Core`), `M4` (`D5Bounds`), and `M5` (`HighDim`). -/
theorem theorem3_five_factors : Theorem3_FiveFactorsStmt :=
  Hamming.D5Bounds.theorem3_five_factors Hamming.Core.coreContract Hamming.HighDim.wordGroupContract

/-- **Corollary 1.1 (Unequal slices and nonconvexity)** from `M1` (`Core`). -/
theorem cor1_slices_nonconvex : Cor1_SlicesNonconvexStmt :=
  Hamming.Core.cor1_slices_nonconvex

/-- **Corollary 6.1 & finite `(b,b,b,A)` strict-excess threshold** from `M1` and Theorem 1. -/
theorem cor6_locus_and_slice : Cor6_LocusAndSliceStmt :=
  Hamming.Core.cor6_locus_and_slice theorem1_four_factors

/-- **Proposition 6.2 (Dominant factor & sharpness)** from `M1` (`Core`). -/
theorem prop6_dominant_factor : Prop6_DominantFactorStmt :=
  Hamming.Core.prop6_dominant_factor

/-- **Proposition 9.1 (Failure of monotonicity)** from `M1` (`Core`). -/
theorem prop9_non_monotone : Prop9_NonMonotoneStmt :=
  Hamming.Core.prop9_non_monotone

/-- **All main theorems, corollaries, and thresholds of `v1.2.0`** proved end-to-end in pure Lean 4. -/
theorem all_main_theorems : AllMainTheoremsStmt :=
  ⟨theorem1_four_factors,
   theorem2_high_dim_gap,
   theorem3_five_factors,
   cor1_slices_nonconvex,
   cor6_locus_and_slice,
   prop6_dominant_factor,
   prop9_non_monotone⟩

/-- Definitional `rfl` Spec-Gate checks confirming that every theorem directly satisfies
the human-auditable Mathlib `SimpleGraph` statements in `Hamming.SpecGate`. -/
theorem spec_gate_rfl :
    AllMainTheoremsStmt =
      (Theorem1_FourFactorsStmt ∧
       Theorem2_HighDimGapStmt ∧
       Theorem3_FiveFactorsStmt ∧
       Cor1_SlicesNonconvexStmt ∧
       Cor6_LocusAndSliceStmt ∧
       Prop6_DominantFactorStmt ∧
       Prop9_NonMonotoneStmt) :=
  rfl

end Hamming.MainTheorem

namespace Hamming

/-- Top-level alias for `Hamming.MainTheorem.all_main_theorems`. -/
theorem all_main_theorems : Hamming.SpecGate.AllMainTheoremsStmt :=
  Hamming.MainTheorem.all_main_theorems

end Hamming
