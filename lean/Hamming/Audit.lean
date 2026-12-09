module

public import Hamming.SpecGate
public import Hamming.MainTheorem

@[expose] public section

/-!
# Independent Spec-Gate `rfl` Audit (`Hamming.Audit`)

Explicitly expands every statement in `Hamming.SpecGate` down to Mathlib primitives
(`D4`, `Hdim`, `HasRayLimit`, `HasDiagLimit`, `Phi4`, `Real.log`) and checks by
definitional equality (`rfl`) that the exported theorems in `Hamming.MainTheorem`
match the exact human-auditable specifications.
-/

namespace Hamming.Audit

open Hamming.SpecGate

theorem theorem1_rfl :
    Theorem1_FourFactorsStmt =
      ((∀ s u v A : ℝ, 0 ≤ s → s ≤ u → u ≤ v → v ≤ A →
          HasRayLimit 4 ![s, u, v, A] (Phi4 s u v A)) ∧
       (∀ s u v A : ℕ, 1 ≤ s → s ≤ u → u ≤ v → v ≤ A →
          -(40 : ℝ) / 13 ≤ (D4 s u v A : ℝ) - Phi4 s u v A ∧
          (D4 s u v A : ℝ) - Phi4 s u v A ≤ 383 / 64) ∧
       HasDiagLimit 4 (32 / 19) ∧
       (∀ a : ℕ, 1 ≤ a →
          -(151 : ℝ) / 57 ≤ (Hdim 4 a : ℝ) - 32 * (a : ℝ) / 19 ∧
          (Hdim 4 a : ℝ) - 32 * (a : ℝ) / 19 ≤ 20 / 19) ∧
       (∀ a : ℕ, 1 ≤ a → a % 19 ≠ 16 →
          Hdim 4 a ≤ ⌈(32 * (a : ℝ)) / 19⌉₊) ∧
       (∀ k : ℕ, 1 ≤ k → Hdim 4 (19 * k) ≤ 32 * k)) :=
  rfl

theorem theorem2_rfl :
    Theorem2_HighDimGapStmt =
      (∃ c : ℕ → ℝ,
        (∀ d : ℕ, 2 ≤ d → HasDiagLimit d (c d) ∧ c d < 2) ∧
        (∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∃ D₀ : ℕ, ∀ d : ℕ, D₀ ≤ d →
          C₁ * ((d : ℝ) * Real.log (d : ℝ)) ≤ Real.log (1 / (2 - c d)) ∧
          Real.log (1 / (2 - c d)) ≤ C₂ * ((d : ℝ) * Real.log (d : ℝ)))) :=
  rfl

theorem theorem3_rfl :
    Theorem3_FiveFactorsStmt =
      (∃ c5 : ℝ, HasDiagLimit 5 c5 ∧ (126 : ℝ) / 71 ≤ c5 ∧ c5 ≤ 228 / 125) :=
  rfl

theorem cor1_rfl :
    Cor1_SlicesNonconvexStmt =
      ((∀ s A : ℝ, 0 ≤ s → s ≤ A →
          Phi4 s A A A =
            if s ≤ 7 * A / 12 then 3 * A / 2
            else if s ≤ 2 * A / 3 then (16 * A + 6 * s) / 13
            else (308 * A + 108 * s) / 247) ∧
       (∀ s A : ℝ, 0 ≤ s → s ≤ A →
          Phi4 s s A A =
            if s ≤ 11 * A / 18 then 4 * A / 3
            else if s ≤ 2 * A / 3 then (10 * A + 12 * s) / 13
            else (194 * A + 222 * s) / 247) ∧
       (∀ b A : ℝ, 0 ≤ b → b ≤ A →
          Phi4 b b b A = max A ((6 * A + 26 * b) / 19)) ∧
       (Phi4 8 12 12 12 - (Phi4 7 12 12 12 + Phi4 9 12 12 12) / 2 = 3 / 247)) :=
  rfl

theorem cor6_rfl :
    Cor6_LocusAndSliceStmt =
      ((∀ s u v A : ℝ, 0 ≤ s → s ≤ u → u ≤ v → v ≤ A →
          (P4 u v A = A → Phi4 s u v A = P4 u v A) ∧
          (P4 u v A = 2 * (A + v) / 3 →
            (Phi4 s u v A = P4 u v A ↔ s + u ≤ (2 * P4 u v A + A) / 3)) ∧
          (P4 u v A = (A + v + u) / 2 →
            (Phi4 s u v A = P4 u v A ↔ 6 * s ≤ P4 u v A + 2 * A))) ∧
       (∀ b A : ℕ, 2 ≤ b → b ≤ A → A < 2 * b →
          (2 * b - A = 15 ∨ 17 ≤ 2 * b - A) → (A + 2 * b) / 2 < D4 b b b A)) :=
  rfl

theorem prop6_rfl :
    Prop6_DominantFactorStmt =
      ((∀ s u v A : ℕ, 1 ≤ s → s ≤ u → u ≤ v → 2 * v + 1 ≤ A → D4 s u v A = A - 1) ∧
       D4 3 3 3 6 = 6 ∧
       (∀ C : ℤ,
         (∀ s u v A : ℕ, 1 ≤ s → s ≤ u → u ≤ v →
           2 * (v : ℤ) + C ≤ (A : ℤ) → D4 s u v A = A - 1) →
         1 ≤ C)) :=
  rfl

theorem prop9_rfl :
    Prop9_NonMonotoneStmt = (D4 2 2 2 3 = 3 ∧ D4 2 2 2 2 = 4) :=
  rfl

/-- Witness confirming every proved theorem matches its expanded `SpecGate` statement. -/
theorem verified_bundle : AllMainTheoremsStmt :=
  Hamming.MainTheorem.all_main_theorems

end Hamming.Audit
