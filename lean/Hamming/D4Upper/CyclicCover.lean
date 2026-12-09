module
public import Hamming.D4Upper.CyclicCover0
public import Hamming.D4Upper.CyclicCover1
public import Hamming.D4Upper.CyclicCover2
public import Hamming.D4Upper.CyclicCover3
public import Hamming.D4Upper.CyclicCover4

@[expose] public section

namespace Hamming.D4Upper

private def cyBoxTree : BoxTree :=
  (.split 0 128 (.split 1 128 cySubTree0 (.split 2 128 cySubTree1 cySubTree2)) (.split 1 128 cySubTree3 cySubTree4))

private theorem cyBoxTree_ok :
    checkBoxTree (by decide : 4 ≤ 5) 256 1532 cyMat cyCost cyCandFn cyBoxTree
      (0, 0, 0, 0) (256, 256, 256, 256) = true := by
  simp only [cyBoxTree, checkBoxTree, boxGet, boxSet, cySubTree0_ok, cySubTree1_ok, cySubTree2_ok, cySubTree3_ok, cySubTree4_ok]
  rfl

theorem cyclic_box_cover (f : Fin 4 → ℝ) (hf0 : ∀ j, 0 ≤ f j) (hf1 : ∀ j, f j ≤ 1) :
    ∃ idx : ℕ,
      let eps := cyCandFn idx
      let fExt : Fin 5 → ℝ := fun j => if h : j.val < 4 then f ⟨j.val, h⟩ else 0
      (∑ j : Fin 5, (cyCost j : ℝ) * ((eps j : ℝ) - fExt j)) +
        ∑ p : Fin 4, max (1 : ℝ) (-(∑ j : Fin 5, (cyMat p j : ℝ) * ((eps j : ℝ) - fExt j)))
      ≤ (383 : ℝ) / 64 := by
  obtain ⟨idx, h⟩ := boxTree_sound (by decide : 4 ≤ 5) 256 1532 (by decide) cyMat cyCost cyCandFn
    cyBoxTree (0, 0, 0, 0) (256, 256, 256, 256) cyBoxTree_ok f
    (fun j => by fin_cases j <;> simp [boxGet] <;> linarith [hf0 0, hf0 1, hf0 2, hf0 3])
    (fun j => by fin_cases j <;> simp [boxGet] <;> linarith [hf1 0, hf1 1, hf1 2, hf1 3])
  refine ⟨idx, ?_⟩
  have hrat : ((1532 : ℕ) : ℝ) / ((256 : ℕ) : ℝ) = (383 : ℝ) / 64 := by norm_num
  simpa only [hrat] using h

end Hamming.D4Upper
