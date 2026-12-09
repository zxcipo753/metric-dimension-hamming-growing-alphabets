module
public import Hamming.D4Upper.Cones
public import Hamming.D4Upper.Blocks
public import Hamming.D4Upper.Seeds
public import Hamming.D4Upper.Diagonal
public import Hamming.D4Upper.FiniteCases
public import Hamming.D4Upper.BoxCover
public import Hamming.D4Upper.TransitiveCover
public import Hamming.D4Upper.CyclicCover

@[expose] public section

/-!
# Four-Factor Upper Bounds (`+383/64` Global, `+20/19` Diagonal & `18/19` Ceiling)

This module exports the four public theorems of Worker M3 (`Hamming.D4Upper`):
1. `d4_upper_global` (`≤ 383/64` for all `1 ≤ s ≤ u ≤ v ≤ A`),
2. `d4_upper_diagonal` (`≤ 20/19` for all `a ≥ 1`, re-exported from `Diagonal`),
3. `d4_upper_diagonal_18_mod_19` (`≤ ⌈32a/19⌉₊` for `a % 19 ≠ 16`, re-exported from `Diagonal`),
4. `d4_upper_19k` (`Hdim 4 (19 * k) ≤ 32 * k` for `k ≥ 1`, re-exported from `Diagonal`).
-/

namespace Hamming.D4Upper

open Hamming.Contracts Hamming.SpecGate

private theorem d4_one_all : (D4 1 1 1 1 : ℝ) - Phi4 1 1 1 1 ≤ 383 / 64 := by
  let B : Board 4 ![1, 1, 1, 1] 0 := fun r => Fin.elim0 r
  have hres : B.Resolves := by
    intro x y _
    funext p
    have hx := (x p).isLt
    have hy := (y p).isLt
    have h1 : ![1, 1, 1, 1] p = 1 := by fin_cases p <;> rfl
    exact Fin.ext (by omega)
  have hd : D4 1 1 1 1 ≤ 0 := B.D_le_of_resolves hres
  have hd0 : D4 1 1 1 1 = 0 := Nat.le_zero.mp hd
  have hphi : (0 : ℝ) ≤ Phi4 1 1 1 1 := by
    unfold Phi4 P4
    exact le_trans (by norm_num : (0 : ℝ) ≤ 1) (le_trans (le_max_left _ _) (le_max_left _ _))
  rw [hd0, Nat.cast_zero]
  linarith

private theorem trMat_pos (p j : Fin 4) : 1 ≤ trMat p j := by
  fin_cases p <;> fin_cases j <;> decide

private theorem trCost_pos (j : Fin 4) : 1 ≤ trCost j := by
  fin_cases j <;> decide

private theorem cyMat_pos (p : Fin 4) (j : Fin 5) : 1 ≤ cyMat p j := by
  fin_cases p <;> fin_cases j <;> decide

private theorem cyCost_pos (j : Fin 5) : 1 ≤ cyCost j := by
  fin_cases j <;> decide

theorem d4_upper_global (cc : CoreContract) :
    ∀ s u v A : ℕ, 1 ≤ s → s ≤ u → u ≤ v → v ≤ A →
      (D4 s u v A : ℝ) - Phi4 s u v A ≤ 383 / 64 := by
  intro s u v A hs hsu huv hvA
  by_cases hA1 : A = 1
  · have hs1 : s = 1 := by omega
    have hu1 : u = 1 := by omega
    have hv1 : v = 1 := by omega
    subst hs1 hu1 hv1 hA1
    simpa using d4_one_all
  · have hA2 : 2 ≤ A := by omega
    rcases cone_optimum s u v A hs hsu huv hvA hA2 with
      ⟨n, hn, hcov, hcost⟩ | ⟨hc1, hc2, e, n, he0, hn, hcov, hcost⟩
    · -- Transitive region
      let N : Fin 4 → ℕ := fun j => ⌊n j⌋₊
      let f : Fin 4 → ℝ := fun j => n j - (N j : ℝ)
      have hf0 : ∀ j, 0 ≤ f j := fun j => (floor_fraction_bounds (hn j)).1
      have hf1 : ∀ j, f j ≤ 1 := fun j => (floor_fraction_bounds (hn j)).2
      by_cases hN0 : ∑ j : Fin 4, N j = 0
      · have hNj : ∀ j : Fin 4, N j = 0 := fun j =>
          (Finset.sum_eq_zero_iff.mp hN0) j (Finset.mem_univ j)
        have hn_lt : ∀ j : Fin 4, n j < 1 := fun j => by
          have h := Nat.lt_floor_add_one (n j)
          have hj : (⌊n j⌋₊ : ℝ) = 0 := by exact_mod_cast hNj j
          linarith
        have hA_real : (A : ℝ) < 13 := by
          have h0 := hcov 0
          simp only [Matrix.cons_val_zero, Fin.sum_univ_four, trMat] at h0
          norm_num at h0
          linarith [hn_lt 0, hn_lt 1, hn_lt 2, hn_lt 3]
        have hA12 : A ≤ 12 := by
          have hA13 : A < 13 := by exact_mod_cast hA_real
          omega
        exact d4_upper_finite_trans cc s u v A hs hsu huv hvA hA2 hA12
      · have hNpos : 0 < ∑ j : Fin 4, N j := Nat.pos_of_ne_zero hN0
        obtain ⟨idx, hbox⟩ := transitive_box_cover f hf0 hf1
        let eps : Fin 4 → ℕ := trCandFn idx
        let M : Fin 4 → ℕ := fun j => N j + eps j
        have hMpos : 0 < ∑ j : Fin 4, M j := by
          have hle : ∑ j : Fin 4, N j ≤ ∑ j : Fin 4, M j :=
            Finset.sum_le_sum fun j _ => Nat.le_add_right _ _
          omega
        obtain ⟨B, _, hrep⟩ := trans_combo_resolves cc M hMpos
        have hc_pos : ∀ p : Fin 4, 1 ≤ ∑ j : Fin 4, trMat p j * M j := by
          intro p
          have hle : ∑ j : Fin 4, M j ≤ ∑ j : Fin 4, trMat p j * M j := by
            refine Finset.sum_le_sum fun j _ => ?_
            exact Nat.le_mul_of_pos_left (M j) (trMat_pos p j)
          omega
        have hq_pos : 1 ≤ ∑ j : Fin 4, trCost j * M j := by
          have hle : ∑ j : Fin 4, M j ≤ ∑ j : Fin 4, trCost j * M j := by
            refine Finset.sum_le_sum fun j _ => ?_
            exact Nat.le_mul_of_pos_left (M j) (trCost_pos j)
          omega
        have hx_pos : ∀ p : Fin 4, 1 ≤ ![A, v, u, s] p := by
          intro p; fin_cases p <;> simp <;> omega
        have hch := cc.change_alphabets (d := 4) hc_pos hx_pos ⟨B, hrep.1⟩
        have hq0 : (if (∑ j : Fin 4, trCost j * M j) = 0 then 1 else 0) = 0 := by
          simp [show (∑ j : Fin 4, trCost j * M j) ≠ 0 by omega]
        rw [hq0, add_zero] at hch
        have hrev : ![s, u, v, A] ∘ revPerm = ![A, v, u, s] := by
          funext p; fin_cases p <;> simp [revPerm]
        have hd_eq : D4 s u v A = D 4 ![A, v, u, s] := by
          unfold D4; rw [← hrev, D_comp_perm]
        rw [hd_eq]
        have hcast : (D 4 ![A, v, u, s] : ℝ) ≤
            (((∑ j : Fin 4, trCost j * M j) +
              ∑ p : Fin 4, guardCost (∑ j : Fin 4, trMat p j * M j) (![A, v, u, s] p) : ℕ) : ℝ) :=
          Nat.cast_le.mpr hch
        have hex := rounded_board_excess_le (le_refl 4) trMat trCost ![A, v, u, s] hx_pos
          n hn (Phi4 s u v A)
          (fun p => by simpa only [Fin.eta] using hcov p)
          (by simpa only [Fin.eta] using hcost)
          eps
        dsimp only at hex hbox
        have hex' :
            (((∑ j : Fin 4, trCost j * M j) +
              ∑ p : Fin 4, guardCost (∑ j : Fin 4, trMat p j * M j) (![A, v, u, s] p) : ℕ) : ℝ) -
              Phi4 s u v A ≤
            (∑ j : Fin 4, (trCost j : ℝ) * ((eps j : ℝ) - f j)) +
              ∑ p : Fin 4, max (1 : ℝ) (-(∑ j : Fin 4, (trMat p j : ℝ) * ((eps j : ℝ) - f j))) := by
          simpa only [Fin.isLt, dite_true, Fin.eta, M, N, f] using hex
        linarith
    · -- Cyclic region
      let N : Fin 4 → ℕ := fun j => ⌊n j⌋₊
      let f : Fin 4 → ℝ := fun j => n j - (N j : ℝ)
      have hf0 : ∀ j, 0 ≤ f j := fun j => (floor_fraction_bounds (hn j)).1
      have hf1 : ∀ j, f j ≤ 1 := fun j => (floor_fraction_bounds (hn j)).2
      by_cases hN0 : ∑ j : Fin 4, N j = 0
      · have hNj : ∀ j : Fin 4, N j = 0 := fun j =>
          (Finset.sum_eq_zero_iff.mp hN0) j (Finset.mem_univ j)
        have hn_lt : ∀ j : Fin 4, n j < 1 := fun j => by
          have h := Nat.lt_floor_add_one (n j)
          have hj : (⌊n j⌋₊ : ℝ) = 0 := by exact_mod_cast hNj j
          linarith
        have hA_real : (A : ℝ) < 21 := by
          have h0 := hcov 0
          rw [he0] at h0
          simp only [Matrix.cons_val_three, Fin.sum_univ_four, cyMat] at h0
          norm_num at h0
          linarith [hn_lt 0, hn_lt 1, hn_lt 2, hn_lt 3]
        have hA20 : A ≤ 20 := by
          have hA21 : A < 21 := by exact_mod_cast hA_real
          omega
        have hs2 : 2 ≤ s := by omega
        exact d4_upper_finite_cyclic cc s u v A hs2 hsu huv hvA hA20 hc1 hc2
      · have hNpos : 0 < ∑ j : Fin 4, N j := Nat.pos_of_ne_zero hN0
        obtain ⟨idx, hbox⟩ := cyclic_box_cover f hf0 hf1
        let eps : Fin 5 → ℕ := cyCandFn idx
        let M : Fin 5 → ℕ := fun j => (if h : j.val < 4 then N ⟨j.val, h⟩ else 0) + eps j
        have hMpos : 0 < ∑ j : Fin 5, M j := by
          have hle : ∑ j : Fin 4, N j ≤ ∑ j : Fin 5, M j := by
            rw [Fin.sum_univ_five, Fin.sum_univ_four]
            simp [M]
            omega
          omega
        obtain ⟨B, _, hrep⟩ := cyclic_combo_resolves cc M hMpos
        have hc_pos : ∀ p : Fin 4, 1 ≤ ∑ j : Fin 5, cyMat p j * M j := by
          intro p
          have hle : ∑ j : Fin 5, M j ≤ ∑ j : Fin 5, cyMat p j * M j := by
            refine Finset.sum_le_sum fun j _ => ?_
            exact Nat.le_mul_of_pos_left (M j) (cyMat_pos p j)
          omega
        have hq_pos : 1 ≤ ∑ j : Fin 5, cyCost j * M j := by
          have hle : ∑ j : Fin 5, M j ≤ ∑ j : Fin 5, cyCost j * M j := by
            refine Finset.sum_le_sum fun j _ => ?_
            exact Nat.le_mul_of_pos_left (M j) (cyCost_pos j)
          omega
        let x : Fin 4 → ℕ := ![s, u, v, A] ∘ e
        have hx_pos : ∀ p : Fin 4, 1 ≤ x p := by
          intro p
          change 1 ≤ ![s, u, v, A] (e p)
          generalize e p = q
          fin_cases q <;> simp <;> omega
        have hch := cc.change_alphabets (d := 4) hc_pos hx_pos ⟨B, hrep.1⟩
        have hq0 : (if (∑ j : Fin 5, cyCost j * M j) = 0 then 1 else 0) = 0 := by
          simp [show (∑ j : Fin 5, cyCost j * M j) ≠ 0 by omega]
        rw [hq0, add_zero] at hch
        have hd_eq : D4 s u v A = D 4 x := by
          unfold D4
          exact (D_comp_perm ![s, u, v, A] e).symm
        rw [hd_eq]
        have hcast : (D 4 x : ℝ) ≤
            (((∑ j : Fin 5, cyCost j * M j) +
              ∑ p : Fin 4, guardCost (∑ j : Fin 5, cyMat p j * M j) (x p) : ℕ) : ℝ) :=
          Nat.cast_le.mpr hch
        have hex := rounded_board_excess_le (by decide : 4 ≤ 5) cyMat cyCost x hx_pos
          n hn (Phi4 s u v A)
          (fun p => hcov p)
          hcost
          eps
        dsimp only at hex hbox
        linarith

end Hamming.D4Upper
