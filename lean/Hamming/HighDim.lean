module

public import Hamming.SpecGate
public import Hamming.Contracts
public import Hamming.HighDim.WordGroup
public import Hamming.HighDim.Puncturing
public import Hamming.HighDim.TrailCounting

@[expose] public section

/-!
# General Dimension `d` (`Section 8`, `Theorem 2` & `WordGroupContract`)

This module is the public entrypoint for Worker M5 (`Hamming.HighDim`), exporting:
1. `Hamming.HighDim.wordGroupContract : Hamming.Contracts.WordGroupContract`
   (defined in `Hamming.HighDim.WordGroup`), and
2. `Hamming.HighDim.theorem2_high_dim_gap : Hamming.Contracts.CoreContract → Hamming.SpecGate.Theorem2_HighDimGapStmt`.
-/

namespace Hamming.HighDim

open Hamming.SpecGate Hamming.Contracts

/-- **Theorem 2 (The diagonal in arbitrary dimension)**:
for every fixed `d ≥ 2`, the diagonal limit `c_d` exists and satisfies `c_d < 2`,
and as `d → ∞`, `log(1 / (2 - c_d)) = Θ(d log d)`. -/
theorem theorem2_high_dim_gap (core : CoreContract) : Theorem2_HighDimGapStmt := by
  let c : ℕ → ℝ := fun d =>
    if h : 2 ≤ d then Classical.choose (core.diag_limit_exists d h) else 0
  have hc_lim : ∀ d : ℕ, 2 ≤ d → HasDiagLimit d (c d) := by
    intro d hd
    simp only [c, hd, ↓reduceDIte]
    exact Classical.choose_spec (core.diag_limit_exists d hd)
  have hc_lt : ∀ d : ℕ, 2 ≤ d → c d < 2 :=
    fun d hd => diag_limit_lt_two core d hd (c d) (hc_lim d hd)
  refine ⟨c, fun d hd => ⟨hc_lim d hd, hc_lt d hd⟩,
    (1 / 1024 : ℝ), (4 : ℝ), by norm_num, by norm_num, 32 * 3 ^ 12, ?_⟩
  intro d hd
  have hd2 : 2 ≤ d := by omega
  exact ⟨log_gap_ge core d hd (c d) (hc_lim d hd2) (hc_lt d hd2),
    log_gap_le core d hd2 (c d) (hc_lim d hd2)⟩

end Hamming.HighDim
