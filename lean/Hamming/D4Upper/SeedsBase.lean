module
public import Hamming.D4Upper.Blocks

@[expose] public section

namespace Hamming.D4Upper

open Hamming.Contracts Hamming.SpecGate

def forbSeed (m n : ℕ) : Bool :=
  decide (m < 16 ∧ n < 16) && (57896486333794321408383573556732653479353833615731517537147863985463691772182).testBit (m * 16 + n)

theorem forbSeed_symm (m n : ℕ) : forbSeed m n = forbSeed n m := by
  by_cases hm : m < 16
  · by_cases hn : n < 16
    · have h : ∀ a b : Fin 16, forbSeed a.val b.val = forbSeed b.val a.val := by decide
      exact h ⟨m, hm⟩ ⟨n, hn⟩
    · simp [forbSeed, hn]
  · simp [forbSeed, hm]

theorem forbSeed_zero : forbSeed 0 0 = false := by decide

theorem forbSeed_diag (m : Fin 16) (hne : m.val ≠ 0) : forbSeed m.val m.val = true := by
  revert m hne
  decide

theorem forbSeed_collides (i j l r : Fin 16) (hne : i.val ≠ 0 ∨ j.val ≠ 0)
    (hcl : cyclicClosure l.val r.val = true)
    (h1 : (i.val &&& l.val) = 0) (h2 : (j.val &&& r.val) = 0)
    (heq : (i.val ||| l.val) = (j.val ||| r.val)) :
    forbSeed i.val j.val = true := by
  revert i j l r hne hcl h1 h2 heq
  decide

def diagDims (a : ℕ) : Fin 4 → ℕ := fun _ => a

theorem certify_seed {a : ℕ} {rows : List Row4}
    (hv : rowsValid (diagDims a) rows = true)
    (hfull : checkFullPalette (diagDims a) rows = true)
    (href : refuteMaskPairs (diagDims a) rows (canonPairs forbSeed) = true) :
    let B := mkBoard (diagDims a) rows hv
    B.FullPalette ∧ B.Resolves ∧
      (∀ I J L R : Finset (Fin 4),
        B.HasPartialRel I J → SignatureClosure cyclicSigSet (L, R) →
        Disjoint I L → Disjoint J R → I ∪ L ≠ J ∪ R) := by
  intro B
  have hforb := certify_forbidden_masks hv forbSeed forbSeed_symm forbSeed_zero href
  refine ⟨fullPalette_of_check hv hfull, ?_, ?_⟩
  · apply resolves_of_diag_not_hasPartialRel
    intro M hM
    have hne : maskOfFinset M ≠ 0 := fun h0 => hM.ne_empty ((maskOfFinset_eq_zero_iff M).mp h0)
    exact hforb M M (forbSeed_diag ⟨maskOfFinset M, maskOfFinset_lt M⟩ hne)
  · intro I J L R hIJ hLR hd1 hd2 heq
    have hcl : cyclicClosure (maskOfFinset L) (maskOfFinset R) = true := cyclicClosure_mem hLR
    have hne : maskOfFinset I ≠ 0 ∨ maskOfFinset J ≠ 0 := by
      rcases hIJ with ⟨_, _, hne', _, _⟩
      rcases hne' with h1 | h2
      · exact Or.inl (fun h0 => h1.ne_empty ((maskOfFinset_eq_zero_iff _).mp h0))
      · exact Or.inr (fun h0 => h2.ne_empty ((maskOfFinset_eq_zero_iff _).mp h0))
    have h1 : (maskOfFinset I &&& maskOfFinset L) = 0 := (maskOfFinset_disjoint_iff I L).mp hd1
    have h2 : (maskOfFinset J &&& maskOfFinset R) = 0 := (maskOfFinset_disjoint_iff J R).mp hd2
    have h3 : (maskOfFinset I ||| maskOfFinset L) = (maskOfFinset J ||| maskOfFinset R) := by
      rw [← maskOfFinset_union, ← maskOfFinset_union, heq]
    have hf := forbSeed_collides
      ⟨maskOfFinset I, maskOfFinset_lt I⟩ ⟨maskOfFinset J, maskOfFinset_lt J⟩
      ⟨maskOfFinset L, maskOfFinset_lt L⟩ ⟨maskOfFinset R, maskOfFinset_lt R⟩
      hne hcl h1 h2 h3
    exact hforb I J hf hIJ

end Hamming.D4Upper
