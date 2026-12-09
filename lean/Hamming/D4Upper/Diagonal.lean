module
public import Hamming.D4Upper.Seeds
public import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace Hamming.D4Upper

open Hamming.Contracts Hamming.SpecGate

private theorem hdim_one_le_zero : Hdim 4 1 ≤ 0 := by
  let B : Board 4 (fun _ => 1) 0 := fun r => Fin.elim0 r
  have hres : B.Resolves := by
    intro x y _
    funext p
    exact Subsingleton.elim (x p) (y p)
  exact B.D_le_of_resolves hres

private theorem b13_b19_le (cc : CoreContract) (m k : ℕ) (hpos : 0 < m + k) :
    Hdim 4 (13 * m + 19 * k) ≤ 22 * m + 32 * k := by
  let n : Fin 5 → ℕ := ![m + 2 * k, k, m, m, m]
  have hne : 0 < ∑ j : Fin 5, n j := by
    simp [n, Fin.sum_univ_five]
    omega
  obtain ⟨B, _, hrep⟩ := cyclic_combo_resolves cc n hne
  have ha : (fun p => ∑ j : Fin 5, cyMat p j * n j) =
      (fun _ : Fin 4 => 13 * m + 19 * k) := by
    funext p
    fin_cases p <;> simp [cyMat, n, Fin.sum_univ_five] <;> omega
  have hq : (∑ j : Fin 5, cyCost j * n j) = 22 * m + 32 * k := by
    simp [cyCost, n, Fin.sum_univ_five]
    omega
  have hd := B.D_le_of_resolves hrep.1
  rw [ha, hq] at hd
  exact hd

theorem d4_upper_19k (cc : CoreContract) :
    ∀ k : ℕ, 1 ≤ k → Hdim 4 (19 * k) ≤ 32 * k := by
  intro k hk
  simpa using b13_b19_le cc 0 k (by omega)

private theorem hdim_linear_bound (cc : CoreContract) (a : ℕ) (ha : 1 ≤ a) :
    ∃ q : ℕ, Hdim 4 a ≤ q ∧
      19 * q ≤ 32 * a + (if a % 19 = 16 then 20 else 18) := by
  by_cases ha1 : a = 1
  · subst a
    exact ⟨0, hdim_one_le_zero, by decide⟩
  · have ha2 : 2 ≤ a := by omega
    set k := a / 19
    set r := a % 19
    have hdiv : a = 19 * k + r := (Nat.div_add_mod a 19).symm
    have hr : r < 19 := Nat.mod_lt a (by decide)
    have hcase : ∀ a₀ q₀ m k' : ℕ,
        a = a₀ + 13 * m + 19 * k' →
        Hdim 4 (a₀ + 13 * m + 19 * k') ≤ q₀ + 22 * m + 32 * k' →
        19 * (q₀ + 22 * m + 32 * k') ≤ 32 * a + (if r = 16 then 20 else 18) →
        ∃ q : ℕ, Hdim 4 a ≤ q ∧ 19 * q ≤ 32 * a + (if r = 16 then 20 else 18) := by
      intro a₀ q₀ m k' heq hle hbd
      rw [← heq] at hle
      exact ⟨q₀ + 22 * m + 32 * k', hle, hbd⟩
    interval_cases r
    · -- r = 0: k * B19
      have hk : 1 ≤ k := by omega
      refine ⟨32 * k, ?_, by simp; omega⟩
      have h := d4_upper_19k cc k hk
      simpa [hdiv] using h
    · -- r = 1: X7 + B13 + (k - 1) * B19
      have hk : 1 ≤ k := by omega
      exact hcase 7 12 1 (k - 1) (by omega) (seed_plus_B13_B19_le cc boardX7 boardX7_ok 1 (k - 1))
        (by simp; omega)
    · -- r = 2
      exact hcase 2 4 0 k (by omega) (seed_plus_B13_B19_le cc boardX2 boardX2_ok 0 k) (by simp; omega)
    · -- r = 3
      exact hcase 3 6 0 k (by omega) (seed_plus_B13_B19_le cc boardX3 boardX3_ok 0 k) (by simp; omega)
    · -- r = 4
      exact hcase 4 7 0 k (by omega) (seed_plus_B13_B19_le cc boardX4 boardX4_ok 0 k) (by simp; omega)
    · -- r = 5
      exact hcase 5 9 0 k (by omega) (seed_plus_B13_B19_le cc boardX5 boardX5_ok 0 k) (by simp; omega)
    · -- r = 6
      exact hcase 6 11 0 k (by omega) (seed_plus_B13_B19_le cc boardX6 boardX6_ok 0 k) (by simp; omega)
    · -- r = 7
      exact hcase 7 12 0 k (by omega) (seed_plus_B13_B19_le cc boardX7 boardX7_ok 0 k) (by simp; omega)
    · -- r = 8
      exact hcase 8 14 0 k (by omega) (seed_plus_B13_B19_le cc boardX8 boardX8_ok 0 k) (by simp; omega)
    · -- r = 9
      exact hcase 9 16 0 k (by omega) (seed_plus_B13_B19_le cc boardX9 boardX9_ok 0 k) (by simp; omega)
    · -- r = 10
      exact hcase 10 17 0 k (by omega) (seed_plus_B13_B19_le cc boardX10 boardX10_ok 0 k) (by simp; omega)
    · -- r = 11
      exact hcase 11 19 0 k (by omega) (seed_plus_B13_B19_le cc boardX11 boardX11_ok 0 k) (by simp; omega)
    · -- r = 12
      exact hcase 12 21 0 k (by omega) (seed_plus_B13_B19_le cc boardX12 boardX12_ok 0 k) (by simp; omega)
    · -- r = 13: B13 + k * B19
      refine ⟨22 + 32 * k, ?_, by simp; omega⟩
      have h := b13_b19_le cc 1 k (by omega)
      have heq : 13 * 1 + 19 * k = a := by omega
      have hq : 22 * 1 + 32 * k = 22 + 32 * k := by omega
      rw [heq, hq] at h
      exact h
    · -- r = 14
      exact hcase 14 24 0 k (by omega) (seed_plus_B13_B19_le cc boardX14 boardX14_ok 0 k) (by simp; omega)
    · -- r = 15
      exact hcase 15 26 0 k (by omega) (seed_plus_B13_B19_le cc boardX15 boardX15_ok 0 k) (by simp; omega)
    · -- r = 16: X3 + B13 + k * B19
      exact hcase 3 6 1 k (by omega) (seed_plus_B13_B19_le cc boardX3 boardX3_ok 1 k) (by simp; omega)
    · -- r = 17: X4 + B13 + k * B19
      exact hcase 4 7 1 k (by omega) (seed_plus_B13_B19_le cc boardX4 boardX4_ok 1 k) (by simp; omega)
    · -- r = 18: X5 + B13 + k * B19
      exact hcase 5 9 1 k (by omega) (seed_plus_B13_B19_le cc boardX5 boardX5_ok 1 k) (by simp; omega)

theorem d4_upper_diagonal (cc : CoreContract) :
    ∀ a : ℕ, 1 ≤ a → (Hdim 4 a : ℝ) - 32 * (a : ℝ) / 19 ≤ 20 / 19 := by
  intro a ha
  obtain ⟨q, hle, hbd⟩ := hdim_linear_bound cc a ha
  have hbd20 : 19 * q ≤ 32 * a + 20 := by split_ifs at hbd <;> omega
  have hq : (Hdim 4 a : ℝ) ≤ (q : ℝ) := Nat.cast_le.mpr hle
  have hr : (19 : ℝ) * (q : ℝ) ≤ 32 * (a : ℝ) + 20 := by exact_mod_cast hbd20
  linarith

theorem d4_upper_diagonal_18_mod_19 (cc : CoreContract) :
    ∀ a : ℕ, 1 ≤ a → a % 19 ≠ 16 → Hdim 4 a ≤ ⌈(32 * (a : ℝ)) / 19⌉₊ := by
  intro a ha hne
  obtain ⟨q, hle, hbd⟩ := hdim_linear_bound cc a ha
  simp only [hne, ite_false] at hbd
  refine le_trans hle ?_
  cases q with
  | zero => exact Nat.zero_le _
  | succ q' =>
    have hlt_nat : 19 * q' < 32 * a := by omega
    have hlt_real : (q' : ℝ) < (32 * (a : ℝ)) / 19 := by
      have h' : (19 : ℝ) * (q' : ℝ) < 32 * (a : ℝ) := by exact_mod_cast hlt_nat
      linarith
    exact Nat.succ_le_of_lt (Nat.lt_ceil.mpr hlt_real)

end Hamming.D4Upper
