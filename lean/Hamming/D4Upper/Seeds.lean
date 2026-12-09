module
public import Hamming.D4Upper.SeedsA
public import Hamming.D4Upper.SeedsB
public import Hamming.D4Upper.SeedsC
public import Hamming.D4Upper.SeedsD
public import Hamming.D4Upper.SeedsE

@[expose] public section

namespace Hamming.D4Upper

open Hamming.Contracts Hamming.SpecGate

theorem seed_plus_B13_B19_le (cc : CoreContract) {a₀ q₀ : ℕ}
    (B₀ : Board 4 (diagDims a₀) q₀)
    (hok : B₀.FullPalette ∧ B₀.Resolves ∧
      (∀ I J L R : Finset (Fin 4),
        B₀.HasPartialRel I J → SignatureClosure cyclicSigSet (L, R) →
        Disjoint I L → Disjoint J R → I ∪ L ≠ J ∪ R))
    (m k : ℕ) :
    Hdim 4 (a₀ + 13 * m + 19 * k) ≤ q₀ + 22 * m + 32 * k := by
  let n : Fin 5 → ℕ := ![m + 2 * k, k, m, m, m]
  obtain ⟨B, _, hres⟩ := seed_plus_cyclic_combo_resolves cc B₀ hok.1 hok.2.1 hok.2.2 n
  have ha : (fun p => diagDims a₀ p + ∑ j : Fin 5, cyMat p j * n j) =
      (fun _ : Fin 4 => a₀ + 13 * m + 19 * k) := by
    funext p
    fin_cases p <;> simp [diagDims, cyMat, n, Fin.sum_univ_five] <;> omega
  have hq : q₀ + ∑ j : Fin 5, cyCost j * n j = q₀ + 22 * m + 32 * k := by
    simp [cyCost, n, Fin.sum_univ_five]
    omega
  have hd := B.D_le_of_resolves hres
  rw [ha, hq] at hd
  exact hd

end Hamming.D4Upper
