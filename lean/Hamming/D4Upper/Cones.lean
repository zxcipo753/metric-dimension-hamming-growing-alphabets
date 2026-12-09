module
public import Hamming.SpecGate
public import Hamming.Contracts
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace Hamming.D4Upper

open Hamming.SpecGate

/-- Transitive family color matrix (rows = pegs 0..3, cols = U, H1, H2, K). -/
def trMat : Fin 4 → Fin 4 → ℕ :=
  ![![4, 3, 3, 3], ![2, 6, 3, 6], ![2, 3, 6, 2], ![2, 2, 2, 3]]

/-- Transitive family row costs (U, H1, H2, K). -/
def trCost : Fin 4 → ℕ := ![4, 6, 6, 6]

/-- Cyclic family color matrix (rows = pegs 0..3, cols = U, V, C1, C2, C3). -/
def cyMat : Fin 4 → Fin 5 → ℕ :=
  ![![4, 11, 3, 3, 3], ![2, 15, 6, 2, 3], ![2, 15, 3, 6, 2], ![2, 15, 2, 3, 6]]

/-- Cyclic family row costs (U, V, C1, C2, C3). -/
def cyCost : Fin 5 → ℕ := ![4, 24, 6, 6, 6]

/-- Reversal sends `![s,u,v,A]` to `![A,v,u,s]`. -/
def revPerm : Equiv.Perm (Fin 4) where
  toFun := ![3, 2, 1, 0]
  invFun := ![3, 2, 1, 0]
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- Peripheral rotation sends `![s,u,v,A]` to `![A,s,v,u]`. -/
def cycRotPerm : Equiv.Perm (Fin 4) where
  toFun := ![3, 0, 2, 1]
  invFun := ![1, 3, 2, 0]
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

@[simp] theorem revPerm_zero : revPerm 0 = 3 := rfl
@[simp] theorem revPerm_one : revPerm 1 = 2 := rfl
@[simp] theorem revPerm_two : revPerm 2 = 1 := rfl
@[simp] theorem revPerm_three : revPerm 3 = 0 := rfl

@[simp] theorem cycRotPerm_zero : cycRotPerm 0 = 3 := rfl
@[simp] theorem cycRotPerm_one : cycRotPerm 1 = 0 := rfl
@[simp] theorem cycRotPerm_two : cycRotPerm 2 = 2 := rfl
@[simp] theorem cycRotPerm_three : cycRotPerm 3 = 1 := rfl

private def TrFit (s u v A t : ℝ) : Prop :=
  ∃ x y z w : ℝ, 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ 0 ≤ w ∧
    A ≤ 4 * x + 3 * y + 3 * z + 3 * w ∧ v ≤ 2 * x + 6 * y + 3 * z + 6 * w ∧
    u ≤ 2 * x + 3 * y + 6 * z + 2 * w ∧ s ≤ 2 * x + 2 * y + 2 * z + 3 * w ∧
    4 * x + 6 * y + 6 * z + 6 * w = t

private def CyFit (a b c d t : ℝ) : Prop :=
  ∃ x y z w : ℝ, 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ 0 ≤ w ∧
    a ≤ 4 * x + 11 * y + 3 * z + 3 * w ∧ b ≤ 2 * x + 15 * y + 6 * z + 2 * w ∧
    c ≤ 2 * x + 15 * y + 3 * z + 6 * w ∧ d ≤ 2 * x + 15 * y + 2 * z + 3 * w ∧
    4 * x + 24 * y + 6 * z + 6 * w = t

private theorem max_four_choice {t a b c d : ℝ} (ht : t = max (max a (max b c)) d) :
    t = a ∨ t = b ∨ t = c ∨ t = d := by
  rcases max_choice (max a (max b c)) d with h | h
  · rcases max_choice a (max b c) with h' | h'
    · exact Or.inl (ht.trans (h.trans h'))
    · have hbc := ht.trans (h.trans h')
      rcases max_choice b c with hb | hc
      · exact Or.inr (Or.inl (hbc.trans hb))
      · exact Or.inr (Or.inr (Or.inl (hbc.trans hc)))
  · exact Or.inr (Or.inr (Or.inr (ht.trans h)))

set_option maxHeartbeats 2000000 in
/-- On the transitive cone the active linear form determines the weights. -/
private theorem transitive_fit (s u v A : ℝ) (hA : 0 ≤ A)
    (hsu : s ≤ u) (huv : u ≤ v) (hvA : v ≤ A)
    (h : 3 * s ≤ A + u ∨ 3 * u ≤ A + v) : TrFit s u v A (Phi4 s u v A) := by
  have hm : m4 s u v A = 0 := by
    apply max_eq_left
    rcases h with h | h
    · exact (min_le_left _ _).trans (by linarith)
    · exact (min_le_right _ _).trans (by linarith)
  have hper : 3 * s ≤ A + v := by rcases h with h | h <;> linarith
  have ht : Phi4 s u v A =
      max (max A (max (2 * (v + A) / 3) ((u + v + A) / 2))) ((4 * A + 6 * (s + u + v)) / 13) := by
    rw [Phi4, P4, L4, hm, mul_zero, zero_div, sub_zero]
  have bounds := ht.ge
  simp only [max_le_iff] at bounds
  obtain ⟨⟨ha, hb, hc⟩, hd⟩ := bounds
  rcases max_four_choice ht with htA | htV | htU | htL
  · refine ⟨A / 4, 0, 0, 0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  · -- The H1 weight fills the deficit on the third peg, using part of the K weight.
    let y := max 0 (u - (4 * A + v) / 9)
    have hy : 0 ≤ y := le_max_left _ _
    have hu : u - (4 * A + v) / 9 ≤ y := le_max_right _ _
    have hw : y ≤ (2 * v - A) / 9 := max_le (by linarith) (by linarith)
    have hs : y ≤ (A + v) / 3 - s := max_le (by linarith) (by linarith)
    refine ⟨(2 * A - v) / 6, y, 0, (2 * v - A) / 9 - y, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      linarith
  · refine ⟨(3 * A - v - u) / 8, (3 * v - u - A) / 12, (3 * u - v - A) / 12, 0,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  · refine ⟨(11 * A - 3 * v - 3 * u - 3 * s) / 26, (A + v - 3 * s) / 3, (-7 * A - 4 * v + 9 * u + 9 * s) / 39,
      (-5 * A - v - u + 12 * s) / 13, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- In cyclic peg order both chambers solve the same four tight row equations. -/
private theorem cyclic_fit_of_order (a b c d t : ℝ)
    (hx : 0 ≤ 195 * a - 57 * b - 71 * c - 15 * d) (hy : 0 ≤ 3 * d - a - c)
    (hz : 0 ≤ 3 * b + c - 4 * d) (hw : 0 ≤ 4 * c - b - 3 * d)
    (ht : t = (78 * a + 114 * b + 116 * c + 108 * d) / 247) : CyFit a b c d t := by
  refine ⟨(195 * a - 57 * b - 71 * c - 15 * d) / 494, (3 * d - a - c) / 19, (3 * b + c - 4 * d) / 13,
    (4 * c - b - 3 * d) / 13, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

private theorem cyclic_fit (s u v A : ℝ) (_hs : 0 ≤ s)
    (hsu : s ≤ u) (huv : u ≤ v) (hvA : v ≤ A) (h₁ : A + u < 3 * s) (h₂ : A + v < 3 * u) :
    CyFit A v u s (Phi4 s u v A) ∨ CyFit A s v u (Phi4 s u v A) := by
  let m := min (3 * s - A - u) (3 * u - A - v)
  have hm₁ : m ≤ 3 * s - A - u := min_le_left _ _
  have hm₂ : m ≤ 3 * u - A - v := min_le_right _ _
  have hm : m4 s u v A = m := max_eq_right (le_min (by linarith) (by linarith))
  have hp : P4 u v A ≤ L4 s u v A - 2 * m / 247 := by
    unfold P4 L4
    exact max_le (by linarith) (max_le (by linarith) (by linarith))
  have ht : Phi4 s u v A = (4 * A + 6 * (s + u + v)) / 13 - 2 * m / 247 := by
    rw [Phi4, hm, max_eq_right hp, L4]
  by_cases h : v + 3 * s ≤ 4 * u
  · have he : m = 3 * s - A - u := min_eq_left (by linarith)
    left
    apply cyclic_fit_of_order <;> linarith
  · have he : m = 3 * u - A - v := min_eq_right (by linarith)
    right
    apply cyclic_fit_of_order <;> linarith

private theorem cyclic_vector (b : Fin 4 → ℕ) {t : ℝ} (h : CyFit (b 0) (b 1) (b 2) (b 3) t) :
    ∃ n : Fin 4 → ℝ, (∀ j, 0 ≤ n j) ∧
      (∀ p, (b p : ℝ) ≤ ∑ j : Fin 4, (cyMat p (Fin.castSucc j) : ℝ) * n j) ∧
      (∑ j : Fin 4, (cyCost (Fin.castSucc j) : ℝ) * n j = t) := by
  obtain ⟨x, y, z, w, hx, hy, hz, hw, h₀, h₁, h₂, h₃, ht⟩ := h
  refine ⟨![x, y, z, w], ?_, ?_, ?_⟩
  · intro j
    fin_cases j
    · exact hx
    · exact hy
    · exact hz
    · exact hw
  · intro p
    rw [Fin.sum_univ_four]
    fin_cases p
    · exact h₀
    · exact h₁
    · exact h₂
    · exact h₃
  · rw [Fin.sum_univ_four]
    exact ht

/-- The transitive or cyclic block family attains the four-factor real optimum. -/
theorem cone_optimum (s u v A : ℕ) (hs : 1 ≤ s) (hsu : s ≤ u) (huv : u ≤ v) (hvA : v ≤ A)
    (hA2 : 2 ≤ A) :
    (∃ n : Fin 4 → ℝ,
      (∀ j, 0 ≤ n j) ∧
      (∀ p : Fin 4, ((![A, v, u, s] p : ℕ) : ℝ) ≤ ∑ j : Fin 4, (trMat p j : ℝ) * n j) ∧
      (∑ j : Fin 4, (trCost j : ℝ) * n j = Hamming.SpecGate.Phi4 s u v A))
    ∨
    (A + u < 3 * s ∧ A + v < 3 * u ∧
     ∃ (e : Equiv.Perm (Fin 4)) (n : Fin 4 → ℝ),
      e 0 = 3 ∧
      (∀ j, 0 ≤ n j) ∧
      (∀ p : Fin 4, ((![s, u, v, A] (e p) : ℕ) : ℝ) ≤
        ∑ j : Fin 4, (cyMat p (Fin.castSucc j) : ℝ) * n j) ∧
      (∑ j : Fin 4, (cyCost (Fin.castSucc j) : ℝ) * n j = Hamming.SpecGate.Phi4 s u v A)) := by
  have hsu' : (s : ℝ) ≤ u := by exact_mod_cast hsu
  have huv' : (u : ℝ) ≤ v := by exact_mod_cast huv
  have hvA' : (v : ℝ) ≤ A := by exact_mod_cast hvA
  by_cases h : 3 * s ≤ A + u ∨ 3 * u ≤ A + v
  · left
    have hA : (2 : ℝ) ≤ A := by exact_mod_cast hA2
    have hr : 3 * (s : ℝ) ≤ (A : ℝ) + u ∨ 3 * (u : ℝ) ≤ (A : ℝ) + v := by
      rcases h with h | h
      · left
        exact_mod_cast h
      · right
        exact_mod_cast h
    obtain ⟨x, y, z, w, hx, hy, hz, hw, h₀, h₁, h₂, h₃, ht⟩ :=
      transitive_fit s u v A (by linarith) hsu' huv' hvA' hr
    refine ⟨![x, y, z, w], ?_, ?_, ?_⟩
    · intro j
      fin_cases j
      · exact hx
      · exact hy
      · exact hz
      · exact hw
    · intro p
      rw [Fin.sum_univ_four]
      fin_cases p
      · exact h₀
      · exact h₁
      · exact h₂
      · exact h₃
    · rw [Fin.sum_univ_four]
      exact ht
  · have h₁ : A + u < 3 * s := lt_of_not_ge (fun he => h (Or.inl he))
    have h₂ : A + v < 3 * u := lt_of_not_ge (fun he => h (Or.inr he))
    refine Or.inr ⟨h₁, h₂, ?_⟩
    have hs' : (1 : ℝ) ≤ s := by exact_mod_cast hs
    rcases cyclic_fit s u v A (by linarith) hsu' huv' hvA'
        (by exact_mod_cast h₁) (by exact_mod_cast h₂) with hc | hc
    · obtain ⟨n, hn⟩ := cyclic_vector (fun p => ![s, u, v, A] (revPerm p)) hc
      exact ⟨revPerm, n, rfl, hn⟩
    · obtain ⟨n, hn⟩ := cyclic_vector (fun p => ![s, u, v, A] (cycRotPerm p)) hc
      exact ⟨cycRotPerm, n, rfl, hn⟩

end Hamming.D4Upper
