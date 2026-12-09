module

public import Hamming.Core.Basic
public import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# Slices, Nonconvexity, Proper-Subproduct Locus, and Non-Monotonicity

This submodule proves:
- `cor1_slices_nonconvex` (Corollary 1.1),
- `cor6_locus_and_slice` (Corollary 6.1 and `(b,b,b,A)` strict-excess threshold),
- `prop9_non_monotone` (Proposition 9.1: `D_4(2,2,2,3) = 3 ∧ D_4(2,2,2,2) = 4`).
-/

namespace Hamming.Core

open Hamming.SpecGate Hamming.Contracts

/-! ## Corollary 1.1: Unequal slices and nonconvexity -/

theorem cor1_slices_nonconvex : Cor1_SlicesNonconvexStmt := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Slice `(s, A, A, A)`
    intro s A hs hsA
    unfold Phi4 P4 L4 m4
    have hP : max A (max (2 * (A + A) / 3) ((A + A + A) / 2)) = 3 * A / 2 := by
      rw [max_eq_right (by linarith : 2 * (A + A) / 3 ≤ (A + A + A) / 2),
        max_eq_right (by linarith : A ≤ (A + A + A) / 2)]
      ring
    rw [hP]
    have hmin : min (3 * s - A - A) (3 * A - A - A) = 3 * s - 2 * A := by
      rw [min_eq_left (by linarith)]; ring
    rw [hmin]
    split_ifs with h1 h2
    · have hm : max (0 : ℝ) (3 * s - 2 * A) = 0 := max_eq_left (by linarith)
      rw [hm]
      exact max_eq_left (by linarith)
    · have hm : max (0 : ℝ) (3 * s - 2 * A) = 0 := max_eq_left (by linarith)
      rw [hm, max_eq_right (by linarith)]
      ring
    · have hm : max (0 : ℝ) (3 * s - 2 * A) = 3 * s - 2 * A := max_eq_right (by linarith)
      rw [hm, max_eq_right (by linarith)]
      ring
  · -- Slice `(s, s, A, A)`
    intro s A hs hsA
    unfold Phi4 P4 L4 m4
    have hmin : min (3 * s - A - s) (3 * s - A - A) = 3 * s - 2 * A := by
      rw [min_eq_right (by linarith)]; ring
    rw [hmin]
    split_ifs with h1 h2
    · have hP : max A (max (2 * (A + A) / 3) ((s + A + A) / 2)) = 4 * A / 3 := by
        rw [max_eq_left (by linarith : (s + A + A) / 2 ≤ 2 * (A + A) / 3),
          max_eq_right (by linarith : A ≤ 2 * (A + A) / 3)]
        ring
      have hm : max (0 : ℝ) (3 * s - 2 * A) = 0 := max_eq_left (by linarith)
      rw [hP, hm]
      exact max_eq_left (by linarith)
    · have hP : max A (max (2 * (A + A) / 3) ((s + A + A) / 2)) = 4 * A / 3 := by
        rw [max_eq_left (by linarith : (s + A + A) / 2 ≤ 2 * (A + A) / 3),
          max_eq_right (by linarith : A ≤ 2 * (A + A) / 3)]
        ring
      have hm : max (0 : ℝ) (3 * s - 2 * A) = 0 := max_eq_left (by linarith)
      rw [hP, hm, max_eq_right (by linarith)]
      ring
    · have hP : max A (max (2 * (A + A) / 3) ((s + A + A) / 2)) = (s + 2 * A) / 2 := by
        rw [max_eq_right (by linarith : 2 * (A + A) / 3 ≤ (s + A + A) / 2),
          max_eq_right (by linarith : A ≤ (s + A + A) / 2)]
        ring
      have hm : max (0 : ℝ) (3 * s - 2 * A) = 3 * s - 2 * A := max_eq_right (by linarith)
      rw [hP, hm, max_eq_right (by linarith)]
      ring
  · -- Slice `(b, b, b, A)`
    intro b A hb hbA
    unfold Phi4 P4 L4 m4
    have hmin : min (3 * b - A - b) (3 * b - A - b) = 2 * b - A := by
      rw [min_self]; ring
    rw [hmin]
    by_cases h : A ≤ 2 * b
    · have hP : max A (max (2 * (b + A) / 3) ((b + b + A) / 2)) = (2 * b + A) / 2 := by
        rw [max_eq_right (by linarith : 2 * (b + A) / 3 ≤ (b + b + A) / 2),
          max_eq_right (by linarith : A ≤ (b + b + A) / 2)]
        ring
      have hm : max (0 : ℝ) (2 * b - A) = 2 * b - A := max_eq_right (by linarith)
      rw [hP, hm, max_eq_right (by linarith), max_eq_right (by linarith)]
      ring
    · have hP : max A (max (2 * (b + A) / 3) ((b + b + A) / 2)) = A := by
        rw [max_eq_left (by linarith : (b + b + A) / 2 ≤ 2 * (b + A) / 3),
          max_eq_left (by linarith : 2 * (b + A) / 3 ≤ A)]
      have hm : max (0 : ℝ) (2 * b - A) = 0 := max_eq_left (by linarith)
      rw [hP, hm, max_eq_left (by linarith), max_eq_left (by linarith)]
  · -- Nonconvexity witness at `(8, 12, 12, 12)`
    unfold Phi4 P4 L4 m4
    norm_num

/-! ## Corollary 6.1 & `(b, b, b, A)` strict-excess threshold -/

theorem cor6_locus_and_slice (hT1 : Theorem1_FourFactorsStmt) : Cor6_LocusAndSliceStmt := by
  refine ⟨?_, ?_⟩
  · intro s u v A hs hsu huv hvA
    have hP1 : A ≤ P4 u v A := le_max_left _ _
    have hP2 : 2 * (v + A) / 3 ≤ P4 u v A := le_trans (le_max_left _ _) (le_max_right _ _)
    have hP3 : (u + v + A) / 2 ≤ P4 u v A := le_trans (le_max_right _ _) (le_max_right _ _)
    refine ⟨?_, ?_, ?_⟩
    · -- Case `P4 = A`
      intro hPA
      have hv2 : 2 * v ≤ A := by linarith
      have hm0 : m4 s u v A = 0 := by
        unfold m4
        exact max_eq_left (le_trans (min_le_left _ _) (by linarith))
      unfold Phi4 L4
      rw [hPA, hm0]
      exact max_eq_left (by linarith)
    · -- Case `P4 = 2 * (A + v) / 3`
      intro hPv
      have h3u : 3 * u ≤ A + v := by linarith
      have hm0 : m4 s u v A = 0 := by
        unfold m4
        exact max_eq_left (le_trans (min_le_right _ _) (by linarith))
      unfold Phi4 L4
      rw [hm0]
      constructor
      · intro hEq
        have hle : (4 * A + 6 * (s + u + v)) / 13 - 2 * 0 / 247 ≤ P4 u v A := by
          rw [← hEq]; exact le_max_right _ _
        linarith
      · intro hle
        exact max_eq_left (by linarith)
    · -- Case `P4 = (A + v + u) / 2`
      intro hPu
      unfold Phi4 L4
      constructor
      · intro hEq
        have hle : (4 * A + 6 * (s + u + v)) / 13 - 2 * m4 s u v A / 247 ≤ P4 u v A := by
          rw [← hEq]; exact le_max_right _ _
        by_cases hmpos : 0 < m4 s u v A
        · exfalso
          have hmin_eq : m4 s u v A = min (3 * s - A - u) (3 * u - A - v) := by
            unfold m4 at hmpos ⊢
            exact max_eq_right (by
              by_contra hlt
              rw [max_eq_left (le_of_not_ge hlt)] at hmpos
              exact lt_irrefl 0 hmpos)
          have hg : m4 s u v A ≤ 3 * s - A - u := hmin_eq ▸ min_le_left _ _
          have hh : m4 s u v A ≤ 3 * u - A - v := hmin_eq ▸ min_le_right _ _
          linarith
        · have hm0 : m4 s u v A = 0 := le_antisymm (le_of_not_gt hmpos) (le_max_left 0 _)
          rw [hm0] at hle
          linarith
      · intro h6s
        have hm0 : m4 s u v A = 0 := by
          unfold m4
          by_contra hne
          have hmpos : 0 < max 0 (min (3 * s - A - u) (3 * u - A - v)) :=
            lt_of_le_of_ne (le_max_left _ _) (Ne.symm hne)
          have hmin_pos : 0 < min (3 * s - A - u) (3 * u - A - v) := by
            by_contra hle
            rw [max_eq_left (le_of_not_gt hle)] at hmpos
            exact lt_irrefl 0 hmpos
          have hg : 0 < 3 * s - A - u := lt_of_lt_of_le hmin_pos (min_le_left _ _)
          have hh : 0 < 3 * u - A - v := lt_of_lt_of_le hmin_pos (min_le_right _ _)
          linarith
        rw [hm0]
        exact max_eq_left (by linarith)
  · -- Finite `(b, b, b, A)` strict-excess threshold
    intro b A hb hbA hA2b hr
    have hlow := (hT1.2.1 b b b A (by omega) le_rfl le_rfl hbA).1
    have hphi : Phi4 (b : ℝ) (b : ℝ) (b : ℝ) (A : ℝ) = (6 * (A : ℝ) + 26 * (b : ℝ)) / 19 := by
      have hslice := cor1_slices_nonconvex.2.2.1 (b : ℝ) (A : ℝ) (Nat.cast_nonneg b) (by exact_mod_cast hbA)
      rw [hslice]
      have hlt : (A : ℝ) < 2 * (b : ℝ) := by exact_mod_cast hA2b
      exact max_eq_right (by linarith)
    rw [hphi] at hlow
    rcases hr with hr15 | hr17
    · have hA_eq : 2 * b = A + 15 := by omega
      have hdiv : 2 * ((A + 2 * b) / 2) + 1 = A + 2 * b := by omega
      have hdivR : (((A + 2 * b) / 2 : ℕ) : ℝ) = ((A : ℝ) + 2 * (b : ℝ) - 1) / 2 := by
        have h2 : (2 : ℝ) * (((A + 2 * b) / 2 : ℕ) : ℝ) + 1 = (A : ℝ) + 2 * (b : ℝ) := by
          exact_mod_cast hdiv
        linarith
      have hA_R : 2 * (b : ℝ) = (A : ℝ) + 15 := by exact_mod_cast hA_eq
      have hltR : (((A + 2 * b) / 2 : ℕ) : ℝ) < (D4 b b b A : ℝ) := by linarith
      exact_mod_cast hltR
    · have h17 : (A : ℝ) + 17 ≤ 2 * (b : ℝ) := by exact_mod_cast (show A + 17 ≤ 2 * b by omega)
      have hdivR : (((A + 2 * b) / 2 : ℕ) : ℝ) ≤ ((A : ℝ) + 2 * (b : ℝ)) / 2 := by
        have h2 : 2 * ((A + 2 * b) / 2) ≤ A + 2 * b := Nat.mul_div_le (A + 2 * b) 2
        have h2R : (2 : ℝ) * (((A + 2 * b) / 2 : ℕ) : ℝ) ≤ (A : ℝ) + 2 * (b : ℝ) := by
          exact_mod_cast h2
        linarith
      have hltR : (((A + 2 * b) / 2 : ℕ) : ℝ) < (D4 b b b A : ℝ) := by linarith
      exact_mod_cast hltR

/-! ## Proposition 9.1: Failure of monotonicity (`D_4(2, 2, 2, 3) = 3 < 4 = D_4(2, 2, 2, 2)`) -/

private def board2223 : Board 4 ![2, 2, 2, 3] 3 :=
  fun r i => match r, i with
  | ⟨0, _⟩, ⟨0, _⟩ => (0 : Fin 2)
  | ⟨0, _⟩, ⟨1, _⟩ => (1 : Fin 2)
  | ⟨0, _⟩, ⟨2, _⟩ => (1 : Fin 2)
  | ⟨0, _⟩, ⟨3, _⟩ => (0 : Fin 3)
  | ⟨1, _⟩, ⟨0, _⟩ => (1 : Fin 2)
  | ⟨1, _⟩, ⟨1, _⟩ => (0 : Fin 2)
  | ⟨1, _⟩, ⟨2, _⟩ => (1 : Fin 2)
  | ⟨1, _⟩, ⟨3, _⟩ => (1 : Fin 3)
  | ⟨2, _⟩, ⟨0, _⟩ => (1 : Fin 2)
  | ⟨2, _⟩, ⟨1, _⟩ => (1 : Fin 2)
  | ⟨2, _⟩, ⟨2, _⟩ => (0 : Fin 2)
  | ⟨2, _⟩, ⟨3, _⟩ => (2 : Fin 3)

private theorem board2223_check :
    ∀ (x0 x1 x2 y0 y1 y2 : Fin 2) (x3 y3 : Fin 3),
      (if x0 = 0 then (1 : ℕ) else 0) + (if x1 = 1 then 1 else 0) +
        (if x2 = 1 then 1 else 0) + (if x3 = 0 then 1 else 0) =
      (if y0 = 0 then 1 else 0) + (if y1 = 1 then 1 else 0) +
        (if y2 = 1 then 1 else 0) + (if y3 = 0 then 1 else 0) →
      (if x0 = 1 then (1 : ℕ) else 0) + (if x1 = 0 then 1 else 0) +
        (if x2 = 1 then 1 else 0) + (if x3 = 1 then 1 else 0) =
      (if y0 = 1 then 1 else 0) + (if y1 = 0 then 1 else 0) +
        (if y2 = 1 then 1 else 0) + (if y3 = 1 then 1 else 0) →
      (if x0 = 1 then (1 : ℕ) else 0) + (if x1 = 1 then 1 else 0) +
        (if x2 = 0 then 1 else 0) + (if x3 = 2 then 1 else 0) =
      (if y0 = 1 then 1 else 0) + (if y1 = 1 then 1 else 0) +
        (if y2 = 0 then 1 else 0) + (if y3 = 2 then 1 else 0) →
      x0 = y0 ∧ x1 = y1 ∧ x2 = y2 ∧ x3 = y3 := by
  decide

private theorem board2223_resolves : board2223.Resolves := by
  intro x y hxy
  have h0 := hxy 0
  have h1 := hxy 1
  have h2 := hxy 2
  rw [Board.agreements, Board.agreements, Finset.card_filter, Finset.card_filter,
    Fin.sum_univ_four, Fin.sum_univ_four] at h0 h1 h2
  dsimp only [board2223] at h0 h1 h2
  have ⟨e0, e1, e2, e3⟩ := board2223_check (x 0) (x 1) (x 2) (y 0) (y 1) (y 2) (x 3) (y 3) h0 h1 h2
  ext i
  fin_cases i
  · exact congrArg Fin.val e0
  · exact congrArg Fin.val e1
  · exact congrArg Fin.val e2
  · exact congrArg Fin.val e3

private theorem D4_2223_eq_3 : D4 2 2 2 3 = 3 := by
  have hub : D4 2 2 2 3 ≤ 3 := board2223.D_le_of_resolves board2223_resolves
  have hlb2 : 2 ≤ D4 2 2 2 3 := by
    obtain ⟨B, hB⟩ := exists_board_card_eq_D 4 ![2, 2, 2, 3]
    have ha : ∀ i : Fin 4, 1 ≤ ![2, 2, 2, 3] i := by intro i; fin_cases i <;> decide
    have h := order_sub_one_le_of_resolves ha hB 3
    exact h
  have hne2 : D4 2 2 2 3 ≠ 2 := by
    intro h2
    have h2' : D 4 ![2, 2, 2, 3] = 2 := h2
    obtain ⟨B₀, hB₀⟩ := exists_board_card_eq_D 4 ![2, 2, 2, 3]
    let B : Board 4 ![2, 2, 2, 3] 2 := fun r => B₀ (Fin.cast h2'.symm r)
    have hB : B.Resolves := by
      intro x y hxy; apply hB₀; intro r
      have hr' : Fin.cast h2'.symm (Fin.cast h2' r) = r := Fin.ext rfl
      simpa [Board.agreements, B, hr'] using hxy (Fin.cast h2' r)
    have ha : ∀ i : Fin 4, 1 ≤ ![2, 2, 2, 3] i := by intro i; fin_cases i <;> decide
    -- Peg 3 has 3 colors on 2 rows, so `B 0 3 ≠ B 1 3`.
    have h3ne : B 0 3 ≠ B 1 3 := by
      intro heq
      have hex : ∃ c₁ c₂ : Fin (![2, 2, 2, 3] 3), c₁ ≠ c₂ ∧ c₁ ≠ B 0 3 ∧ c₂ ≠ B 0 3 := by
        rcases h : B 0 3 with ⟨v, hv⟩
        change v < 3 at hv
        match v, hv with
        | 0, _ => exact ⟨⟨1, by decide⟩, ⟨2, by decide⟩, by decide,
            fun h' => by have := congrArg Fin.val h'; simp at this,
            fun h' => by have := congrArg Fin.val h'; simp at this⟩
        | 1, _ => exact ⟨⟨0, by decide⟩, ⟨2, by decide⟩, by decide,
            fun h' => by have := congrArg Fin.val h'; simp at this,
            fun h' => by have := congrArg Fin.val h'; simp at this⟩
        | 2, _ => exact ⟨⟨0, by decide⟩, ⟨1, by decide⟩, by decide,
            fun h' => by have := congrArg Fin.val h'; simp at this,
            fun h' => by have := congrArg Fin.val h'; simp at this⟩
      rcases hex with ⟨c₁, c₂, h12, h1, h2'⟩
      have hm1 : B.colorClass 3 c₁ = ∅ := by
        rw [colorClass_eq_empty_iff]
        intro r
        fin_cases r
        · exact h1.symm
        · change B 1 3 ≠ c₁; rw [← heq]; exact h1.symm
      have hm2 : B.colorClass 3 c₂ = ∅ := by
        rw [colorClass_eq_empty_iff]
        intro r
        fin_cases r
        · exact h2'.symm
        · change B 1 3 ≠ c₂; rw [← heq]; exact h2'.symm
      exact h12 (missing_color_unique ha hB hm1 hm2)
    -- Every peg `i ∈ {0, 1}` must be constant (`B 0 i = B 1 i`), else peg 3 cancels its flip.
    have hconst : ∀ i : Fin 2, B 0 (Fin.castAdd 2 i) = B 1 (Fin.castAdd 2 i) := by
      intro i
      by_contra hne
      let p : Fin 4 := Fin.castAdd 2 i
      have hp3 : p ≠ 3 := by fin_cases i <;> decide
      let X : HammingVertex 4 ![2, 2, 2, 3] := fun k =>
        if hk : k = p then hk ▸ B 0 p
        else if hk : k = 3 then hk ▸ B 1 3
        else ⟨0, ha k⟩
      let Y : HammingVertex 4 ![2, 2, 2, 3] := fun k =>
        if hk : k = p then hk ▸ B 1 p
        else if hk : k = 3 then hk ▸ B 0 3
        else ⟨0, ha k⟩
      have hnep : B 0 p ≠ B 1 p := hne
      have hXY : X = Y := by
        apply resolves_of_agreements_int_eq hB
        intro r
        have hdiff : ∑ k : Fin 4, (B.colorInd k (X k) r - B.colorInd k (Y k) r) = 0 := by
          have hsub :
              ∑ k : Fin 4, (B.colorInd k (X k) r - B.colorInd k (Y k) r) =
              ∑ k ∈ ({p, 3} : Finset (Fin 4)), (B.colorInd k (X k) r - B.colorInd k (Y k) r) := by
            symm
            refine Finset.sum_subset (Finset.subset_univ _) ?_
            intro k _ hk
            have hkp : k ≠ p := fun h => hk (by simp [h])
            have hk3 : k ≠ 3 := fun h => hk (by simp [h])
            simp [X, Y, hkp, hk3]
          rw [hsub, Finset.sum_pair hp3]
          simp only [X, Y, ↓reduceDIte, hp3.symm, Board.colorInd]
          fin_cases r
          · change (if B 0 p = B 0 p then (1 : ℤ) else 0) - (if B 0 p = B 1 p then 1 else 0) +
              ((if B 0 3 = B 1 3 then 1 else 0) - (if B 0 3 = B 0 3 then 1 else 0)) = 0
            split_ifs <;> omega
          · change (if B 1 p = B 0 p then (1 : ℤ) else 0) - (if B 1 p = B 1 p then 1 else 0) +
              ((if B 1 3 = B 1 3 then 1 else 0) - (if B 1 3 = B 0 3 then 1 else 0)) = 0
            split_ifs <;> omega
        rw [Finset.sum_sub_distrib] at hdiff
        linarith
      have hp := congrFun hXY p
      simp only [X, Y, ↓reduceDIte] at hp
      exact hne hp
    -- Now pegs 0 and 1 are both constant on `{0, 1}`, so flipping peg 0 and peg 1 oppositely collides!
    have h0c : B 0 0 = B 1 0 := hconst 0
    have h1c : B 0 1 = B 1 1 := hconst 1
    let alt0 : Fin (![2, 2, 2, 3] 0) :=
      if (B 0 0).val = 0 then ⟨1, by decide⟩ else ⟨0, by decide⟩
    let alt1 : Fin (![2, 2, 2, 3] 1) :=
      if (B 0 1).val = 0 then ⟨1, by decide⟩ else ⟨0, by decide⟩
    have halt0 : alt0 ≠ B 0 0 := by
      intro heq
      have hv := congrArg Fin.val heq
      dsimp only [alt0] at hv
      have hlt : (B 0 0).val < 2 := (B 0 0).isLt
      split_ifs at hv <;> simp at hv <;> omega
    have halt1 : alt1 ≠ B 0 1 := by
      intro heq
      have hv := congrArg Fin.val heq
      dsimp only [alt1] at hv
      have hlt : (B 0 1).val < 2 := (B 0 1).isLt
      split_ifs at hv <;> simp at hv <;> omega
    let X : HammingVertex 4 ![2, 2, 2, 3] := fun k => match k with
      | ⟨0, _⟩ => B 0 0
      | ⟨1, _⟩ => alt1
      | ⟨2, _⟩ => (0 : Fin 2)
      | ⟨3, _⟩ => (0 : Fin 3)
    let Y : HammingVertex 4 ![2, 2, 2, 3] := fun k => match k with
      | ⟨0, _⟩ => alt0
      | ⟨1, _⟩ => B 0 1
      | ⟨2, _⟩ => (0 : Fin 2)
      | ⟨3, _⟩ => (0 : Fin 3)
    have hXY : X = Y := by
      apply resolves_of_agreements_int_eq hB
      intro r
      rw [Fin.sum_univ_four, Fin.sum_univ_four]
      fin_cases r
      · change B.colorInd 0 (B 0 0) 0 + B.colorInd 1 alt1 0 + B.colorInd 2 (X 2) 0 + B.colorInd 3 (X 3) 0 =
          B.colorInd 0 alt0 0 + B.colorInd 1 (B 0 1) 0 + B.colorInd 2 (X 2) 0 + B.colorInd 3 (X 3) 0
        unfold Board.colorInd
        have h00 : (if B 0 0 = B 0 0 then (1 : ℤ) else 0) = 1 := by split_ifs <;> [rfl; contradiction]
        have h11 : (if B 0 1 = B 0 1 then (1 : ℤ) else 0) = 1 := by split_ifs <;> [rfl; contradiction]
        have ha0 : (if B 0 0 = alt0 then (1 : ℤ) else 0) = 0 := by
          split_ifs with h; exact absurd h.symm halt0; rfl
        have ha1 : (if B 0 1 = alt1 then (1 : ℤ) else 0) = 0 := by
          split_ifs with h; exact absurd h.symm halt1; rfl
        linarith
      · change B.colorInd 0 (B 0 0) 1 + B.colorInd 1 alt1 1 + B.colorInd 2 (X 2) 1 + B.colorInd 3 (X 3) 1 =
          B.colorInd 0 alt0 1 + B.colorInd 1 (B 0 1) 1 + B.colorInd 2 (X 2) 1 + B.colorInd 3 (X 3) 1
        unfold Board.colorInd
        have h00 : (if B 1 0 = B 0 0 then (1 : ℤ) else 0) = 1 := by
          split_ifs with h; rfl; exact absurd h0c.symm h
        have h11 : (if B 1 1 = B 0 1 then (1 : ℤ) else 0) = 1 := by
          split_ifs with h; rfl; exact absurd h1c.symm h
        have ha0 : (if B 1 0 = alt0 then (1 : ℤ) else 0) = 0 := by
          split_ifs with h; exact absurd (h0c.trans h).symm halt0; rfl
        have ha1 : (if B 1 1 = alt1 then (1 : ℤ) else 0) = 0 := by
          split_ifs with h; exact absurd (h1c.trans h).symm halt1; rfl
        linarith
    exact halt0.symm (congrFun hXY 0)
  omega

private def board2222 : Board 4 ![2, 2, 2, 2] 4 :=
  fun r i => ⟨if r.val = i.val then 1 else 0, by fin_cases i <;> split_ifs <;> decide⟩

private theorem board2222_resolves : board2222.Resolves := by
  intro x y hxy
  have hsum : ∀ (z : HammingVertex 4 ![2, 2, 2, 2]) (r : Fin 4),
      (board2222.agreements z r : ℤ) =
        3 - (∑ i : Fin 4, ((z i).val : ℤ)) + 2 * ((z r).val : ℤ) := by
    intro z r
    rw [board2222.agreements_eq_sum_colorInd]
    have hterm : ∀ i : Fin 4,
        board2222.colorInd i (z i) r =
          if i = r then ((z i).val : ℤ) else 1 - ((z i).val : ℤ) := by
      intro i
      unfold Board.colorInd board2222
      have h01 : (z i).val = 0 ∨ (z i).val = 1 := by
        have hlt : (z i).val < 2 := by fin_cases i <;> exact (z _).isLt
        omega
      by_cases hir : i = r
      · subst hir
        simp only [↓reduceIte]
        rcases h01 with h | h
        · have hne : (⟨1, by fin_cases i <;> decide⟩ : Fin (![2, 2, 2, 2] i)) ≠ z i :=
            fun heq => by have hv := congrArg Fin.val heq; simp at hv; omega
          simp [hne, h]
        · have heq : (⟨1, by fin_cases i <;> decide⟩ : Fin (![2, 2, 2, 2] i)) = z i :=
            Fin.ext (by simp [h])
          simp [heq, h]
      · have hne_val : r.val ≠ i.val := fun h => hir (Fin.ext h.symm)
        simp only [hir, hne_val, ↓reduceIte]
        rcases h01 with h | h
        · have heq : (⟨0, by fin_cases i <;> decide⟩ : Fin (![2, 2, 2, 2] i)) = z i :=
            Fin.ext (by simp [h])
          simp [heq, h]
        · have hne : (⟨0, by fin_cases i <;> decide⟩ : Fin (![2, 2, 2, 2] i)) ≠ z i :=
            fun heq => by have hv := congrArg Fin.val heq; simp at hv; omega
          simp [hne, h]
    simp_rw [hterm]
    have hsplit :
        ∑ i : Fin 4, (if i = r then ((z i).val : ℤ) else 1 - ((z i).val : ℤ)) =
        ∑ i : Fin 4, ((1 - ((z i).val : ℤ)) + if i = r then 2 * ((z i).val : ℤ) - 1 else 0) := by
      refine Finset.sum_congr rfl ?_
      intro i _; split_ifs <;> ring
    rw [hsplit, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, Nat.cast_ofNat]
    ring
  have htot : (∑ r : Fin 4, (board2222.agreements x r : ℤ)) =
      ∑ r : Fin 4, (board2222.agreements y r : ℤ) :=
    Finset.sum_congr rfl (fun r _ => congrArg Nat.cast (hxy r))
  simp_rw [hsum] at htot
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, Nat.cast_ofNat] at htot
  have hsx_sy : (∑ i : Fin 4, ((x i).val : ℤ)) = ∑ i : Fin 4, ((y i).val : ℤ) := by linarith
  ext r
  have hr := congrArg (Nat.cast (R := ℤ)) (hxy r)
  rw [hsum x r, hsum y r, hsx_sy] at hr
  omega

/-- Algebraic proof that no 3-row board resolves `![2, 2, 2, 2]`: four vectors in `{±1}^3` up to
sign either repeat or use all four, and `(1,1,1) + (1,-1,-1) - (1,1,-1) - (1,-1,1) = 0`. -/
private theorem no_resolving_board_2222_3 :
    ¬ ∃ B : Board 4 ![2, 2, 2, 2] 3, B.Resolves := by
  rintro ⟨B, hB⟩
  have hlt2 : ∀ (p : Fin 4), ![2, 2, 2, 2] p = 2 := by intro p; fin_cases p <;> rfl
  let u : Fin 4 → Fin 3 → ℤ := fun p r => if (B r p).val = 1 then 1 else -1
  have hu_diff : ∀ (p : Fin 4) (c₁ c₂ : Fin (![2, 2, 2, 2] p)) (r : Fin 3),
      B.colorInd p c₁ r - B.colorInd p c₂ r =
        ((c₁.val : ℤ) - (c₂.val : ℤ)) * u p r := by
    intro p c₁ c₂ r
    have h2 : ![2, 2, 2, 2] p = 2 := hlt2 p
    have hc1 : c₁.val = 0 ∨ c₁.val = 1 := by have := c₁.isLt; omega
    have hc2 : c₂.val = 0 ∨ c₂.val = 1 := by have := c₂.isLt; omega
    have hbr : (B r p).val = 0 ∨ (B r p).val = 1 := by have := (B r p).isLt; omega
    unfold Board.colorInd u
    have hiff1 : B r p = c₁ ↔ (B r p).val = c₁.val := Fin.ext_iff
    have hiff2 : B r p = c₂ ↔ (B r p).val = c₂.val := Fin.ext_iff
    simp only [hiff1, hiff2]
    rcases hc1 with h1 | h1 <;> rcases hc2 with h2' | h2' <;> rcases hbr with hb | hb <;>
      simp [h1, h2', hb]
  let s : Fin 4 → ℤ := fun p => u p 0
  let v : Fin 4 → Fin 2 × Fin 2 := fun p =>
    (if s p * u p 1 = 1 then 1 else 0, if s p * u p 2 = 1 then 1 else 0)
  have hno_comb : ∀ ε : Fin 4 → ℤ,
      (∀ p : Fin 4, ε p = -1 ∨ ε p = 0 ∨ ε p = 1) →
      (∃ p : Fin 4, ε p ≠ 0) →
      (∀ r : Fin 3, ∑ p : Fin 4, ε p * u p r = 0) → False := by
    intro ε hε hne hsum
    let X : HammingVertex 4 ![2, 2, 2, 2] := fun p =>
      ⟨if ε p = 1 then 1 else 0, by rw [hlt2 p]; split_ifs <;> decide⟩
    let Y : HammingVertex 4 ![2, 2, 2, 2] := fun p =>
      ⟨if ε p = -1 then 1 else 0, by rw [hlt2 p]; split_ifs <;> decide⟩
    have hXY : X = Y := by
      apply resolves_of_agreements_int_eq hB
      intro r
      have hdiff : ∑ p : Fin 4, (B.colorInd p (X p) r - B.colorInd p (Y p) r) = 0 := by
        calc
          ∑ p : Fin 4, (B.colorInd p (X p) r - B.colorInd p (Y p) r) =
              ∑ p : Fin 4, ε p * u p r := by
            refine Finset.sum_congr rfl ?_
            intro p _
            rw [hu_diff p (X p) (Y p) r]
            rcases hε p with h | h | h <;> simp [X, Y, h]
          _ = 0 := hsum r
      rw [Finset.sum_sub_distrib] at hdiff
      linarith
    rcases hne with ⟨p, hp⟩
    have hXp := congrArg Fin.val (congrFun hXY p)
    rcases hε p with h | h | h
    · simp [X, Y, h] at hXp
    · exact hp h
    · simp [X, Y, h] at hXp
  have hs_pm : ∀ p : Fin 4, s p = 1 ∨ s p = -1 := by
    intro p; dsimp [s, u]; split_ifs <;> simp
  have hv_val : ∀ p : Fin 4,
      s p * u p 0 = 1 ∧
      s p * u p 1 = (if (v p).1 = 1 then 1 else -1) ∧
      s p * u p 2 = (if (v p).2 = 1 then 1 else -1) := by
    intro p
    have hu_pm : ∀ r : Fin 3, u p r = 1 ∨ u p r = -1 := by
      intro r; dsimp [u]; split_ifs <;> simp
    have h1 : s p * u p 0 = 1 := by rcases hs_pm p with h | h <;> dsimp [s] at h ⊢ <;> simp [h]
    have h2 : s p * u p 1 = if (v p).1 = 1 then 1 else -1 := by
      rcases hs_pm p with h0 | h0 <;> rcases hu_pm 1 with h1' | h1' <;> simp [v, h0, h1']
    have h3 : s p * u p 2 = if (v p).2 = 1 then 1 else -1 := by
      rcases hs_pm p with h0 | h0 <;> rcases hu_pm 2 with h2' | h2' <;> simp [v, h0, h2']
    exact ⟨h1, h2, h3⟩
  by_cases hinj : Function.Injective v
  · let coeff : Fin 2 × Fin 2 → ℤ := fun ab => if ab.1 = ab.2 then 1 else -1
    let ε : Fin 4 → ℤ := fun p => coeff (v p) * s p
    apply hno_comb ε
    · intro p
      rcases hs_pm p with h | h <;> dsimp [ε, coeff] <;> split_ifs <;> simp [h]
    · refine ⟨0, ?_⟩
      rcases hs_pm 0 with h | h <;> dsimp [ε, coeff] <;> split_ifs <;> simp [h]
    · intro r
      have hsurj : Function.Surjective v :=
        (Fintype.bijective_iff_injective_and_card v).mpr ⟨hinj, by decide⟩ |>.2
      have hbij : ∑ p : Fin 4, ε p * u p r =
          ∑ ab : Fin 2 × Fin 2,
            coeff ab * (match r with
              | ⟨0, _⟩ => 1
              | ⟨1, _⟩ => if ab.1 = 1 then 1 else -1
              | ⟨2, _⟩ => if ab.2 = 1 then 1 else -1) := by
        refine Finset.sum_bij (fun p _ => v p) (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => hinj h) (fun ab _ => let ⟨p, hp⟩ := hsurj ab; ⟨p, Finset.mem_univ p, hp⟩) ?_
        intro p _
        dsimp only [ε]
        rw [mul_assoc]
        have hv := hv_val p
        fin_cases r
        · change coeff (v p) * (s p * u p 0) = coeff (v p) * 1; rw [hv.1]
        · change coeff (v p) * (s p * u p 1) = coeff (v p) * (if (v p).1 = 1 then 1 else -1)
          rw [hv.2.1]
        · change coeff (v p) * (s p * u p 2) = coeff (v p) * (if (v p).2 = 1 then 1 else -1)
          rw [hv.2.2]
      rw [hbij]
      fin_cases r <;> decide
  · unfold Function.Injective at hinj
    push Not at hinj
    rcases hinj with ⟨p₁, p₂, hv_eq, hp12⟩
    let ε : Fin 4 → ℤ := fun p => if p = p₁ then s p₁ else if p = p₂ then -s p₂ else 0
    apply hno_comb ε
    · intro p
      by_cases h1 : p = p₁
      · subst h1; rcases hs_pm p with h | h <;> simp [ε, h]
      · by_cases h2 : p = p₂
        · subst h2; rcases hs_pm p with h | h <;> simp [ε, h1, h]
        · simp [ε, h1, h2]
    · refine ⟨p₁, ?_⟩
      rcases hs_pm p₁ with h | h <;> simp [ε, h]
    · intro r
      have hsub :
          ∑ p : Fin 4, ε p * u p r = ∑ p ∈ ({p₁, p₂} : Finset (Fin 4)), ε p * u p r := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) ?_
        intro p _ hp
        have h1 : p ≠ p₁ := fun h => hp (by simp [h])
        have h2 : p ≠ p₂ := fun h => hp (by simp [h])
        simp [ε, h1, h2]
      rw [hsub, Finset.sum_pair hp12]
      simp only [ε, ↓reduceIte, hp12.symm, neg_mul]
      have hv1 := hv_val p₁
      have hv2 := hv_val p₂
      rw [hv_eq] at hv1
      fin_cases r
      · change s p₁ * u p₁ 0 + -(s p₂ * u p₂ 0) = 0; linarith [hv1.1, hv2.1]
      · change s p₁ * u p₁ 1 + -(s p₂ * u p₂ 1) = 0; linarith [hv1.2.1, hv2.2.1]
      · change s p₁ * u p₁ 2 + -(s p₂ * u p₂ 2) = 0; linarith [hv1.2.2, hv2.2.2]

private theorem D4_2222_eq_4 : D4 2 2 2 2 = 4 := by
  have hub : D4 2 2 2 2 ≤ 4 := board2222.D_le_of_resolves board2222_resolves
  have hlb : 4 ≤ D4 2 2 2 2 := by
    by_contra hlt
    have hle3 : D4 2 2 2 2 ≤ 3 := by omega
    obtain ⟨B₀, hB₀⟩ := exists_board_card_eq_D 4 ![2, 2, 2, 2]
    let pad : Board 4 ![2, 2, 2, 2] (3 - D4 2 2 2 2) :=
      fun _ i => ⟨0, by fin_cases i <;> decide⟩
    let B3 : Board 4 ![2, 2, 2, 2] 3 :=
      fun r => appendRows B₀ pad (Fin.cast (by change 3 = D4 2 2 2 2 + (3 - D4 2 2 2 2); omega) r)
    have hB3 : B3.Resolves := by
      have hres := appendRows_resolves hB₀ pad
      intro x y hxy
      apply hres
      intro r
      have hcast_eq :
          Fin.cast (by change 3 = D4 2 2 2 2 + (3 - D4 2 2 2 2); omega)
            (Fin.cast (by change D4 2 2 2 2 + (3 - D4 2 2 2 2) = 3; omega) r) = r :=
        Fin.ext rfl
      simpa [Board.agreements, B3, hcast_eq] using
        hxy (Fin.cast (by change D4 2 2 2 2 + (3 - D4 2 2 2 2) = 3; omega) r)
    exact no_resolving_board_2222_3 ⟨B3, hB3⟩
  omega

theorem prop9_non_monotone : Prop9_NonMonotoneStmt :=
  ⟨D4_2223_eq_3, D4_2222_eq_4⟩

end Hamming.Core
