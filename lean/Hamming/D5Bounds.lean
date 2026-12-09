module

public import Hamming.SpecGate
public import Hamming.Contracts
public import Hamming.D5Bounds.LowerBound
public import Hamming.D5Bounds.UpperBound

@[expose] public section

/-!
# Theorem 3: Five-Factor Diagonal Bounds (`126 / 71 ≤ c_5 ≤ 228 / 125`)

Exports `theorem3_five_factors` satisfying the `M4` interface contract:
`CoreContract → WordGroupContract → Theorem3_FiveFactorsStmt`.
-/

namespace Hamming.D5Bounds

open Hamming.SpecGate Hamming.Contracts

/-- **Theorem 3 (Five factors)**: The five-factor diagonal limit `c_5` exists and satisfies
`126 / 71 ≤ c_5 ≤ 228 / 125`. -/
theorem theorem3_five_factors
    (hCore : CoreContract)
    (hWord : WordGroupContract) :
    Theorem3_FiveFactorsStmt := by
  obtain ⟨c5, hc5⟩ := hCore.diag_limit_exists 5 (by decide)
  exact ⟨c5, hc5, d5_lower_bound hCore hc5, d5_upper_bound hCore hWord hc5⟩

end Hamming.D5Bounds
