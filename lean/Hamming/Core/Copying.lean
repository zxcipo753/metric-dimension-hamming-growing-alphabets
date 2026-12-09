module

public import Hamming.Core.Basic
public import Mathlib.Order.Filter.AtTopBot.Archimedean
public import Mathlib.Topology.Algebra.Order.LiminfLimsup
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section

/-!
# Copying, Augmentation, Compatible Block Unions, and Diagonal Limits

This submodule proves:
- `augment_repeatable` (Lemma 2.1, including `γ_3 = 4`, `γ_4 = 11`, general `γ_d`),
- `union_family_repeatable` and `seed_plus_library_resolves` (Sections 2 & 5.2),
- `diag_limit_exists`, `diag_limit_le_of_repeatable`, `diag_limit_ge_of_repeatable_lb` (Lemma 2.3).
-/

namespace Hamming.Core

open Hamming.SpecGate Hamming.Contracts Filter Topology

/-! ## Lemma 2.1: Augmentation to a repeatable board -/

/-- A list of disjoint mask pairs in which each pair introduces a peg outside the cumulative
union of all earlier supports. -/
def IsFreshChain {d : ℕ} : List (Finset (Fin d) × Finset (Fin d)) → Finset (Fin d) → Prop
  | [], _ => True
  | (M, N) :: rest, used =>
      Disjoint M N ∧ (∃ p : Fin d, p ∈ M ∪ N ∧ p ∉ used) ∧
        IsFreshChain rest (used ∪ M ∪ N)

private theorem exists_row_breaking_chain_aux {d : ℕ} {a : Fin d → ℕ} {q : ℕ}
    (ha : ∀ i, 2 ≤ a i) (B : Board d a q) (hB : B.Resolves)
    (L : List (Finset (Fin d) × Finset (Fin d))) :
    ∀ (used : Finset (Fin d)) (v₀ : HammingVertex d a),
      IsFreshChain L used →
      ∃ v : HammingVertex d a,
        (∀ p ∈ used, v p = v₀ p) ∧
        (∀ mn ∈ L, ¬ (appendRows B (fun _ : Fin 1 => v)).HasPartialRel mn.1 mn.2) := by
  classical
  have ha1 : ∀ i, 1 ≤ a i := fun i => le_trans (by decide) (ha i)
  induction L with
  | nil =>
    intro used v₀ _
    exact ⟨v₀, fun _ _ => rfl, fun _ h => by simp at h⟩
  | cons mn rest ih =>
    rcases mn with ⟨M, N⟩
    intro used v₀ hchain
    rcases hchain with ⟨hdisj, ⟨p₀, hp₀MN, hp₀used⟩, hrest⟩
    by_cases hrel : B.HasPartialRel M N
    · rcases hrel with ⟨f, g, _, _, hsumB⟩
      -- Pick a color at `p₀` breaking the unique relation `(f, g)`.
      let evalRow : HammingVertex d a → ℤ := fun w =>
        (∑ p ∈ M.attach, (if w p.1 = f p.1 p.2 then (1 : ℤ) else 0)) -
        (∑ p ∈ N.attach, (if w p.1 = g p.1 p.2 then (1 : ℤ) else 0))
      have hex_c : ∃ c : Fin (a p₀), evalRow (Function.update v₀ p₀ c) ≠ 0 := by
        -- Let `c₁` be the specified color on `p₀`, and `c₂ ≠ c₁` any other color.
        have hdiff_c : ∀ c₁ : Fin (a p₀), ∃ c₂ : Fin (a p₀), c₂ ≠ c₁ := by
          intro c₁
          by_cases h0 : c₁.val = 0
          · refine ⟨⟨1, by have := ha p₀; omega⟩, ?_⟩
            intro heq; have hv := congrArg Fin.val heq; dsimp at hv; omega
          · refine ⟨⟨0, ha1 p₀⟩, ?_⟩
            intro heq; have hv := congrArg Fin.val heq; dsimp at hv; omega
        rcases Finset.mem_union.mp hp₀MN with hp₀M | hp₀N
        · let c₁ : Fin (a p₀) := f p₀ hp₀M
          obtain ⟨c₂, hc₂⟩ := hdiff_c c₁
          have hsub : evalRow (Function.update v₀ p₀ c₁) - evalRow (Function.update v₀ p₀ c₂) = 1 := by
            have hp₀N : p₀ ∉ N := Finset.disjoint_left.mp hdisj hp₀M
            have hN_eq :
                ∑ p ∈ N.attach, (if Function.update v₀ p₀ c₁ p.1 = g p.1 p.2 then (1 : ℤ) else 0) =
                ∑ p ∈ N.attach, (if Function.update v₀ p₀ c₂ p.1 = g p.1 p.2 then (1 : ℤ) else 0) := by
              refine Finset.sum_congr rfl ?_
              intro p _
              have hne : p.1 ≠ p₀ := fun h => hp₀N (h ▸ p.2)
              simp [Function.update, hne]
            have hM_diff :
                (∑ p ∈ M.attach, (if Function.update v₀ p₀ c₁ p.1 = f p.1 p.2 then (1 : ℤ) else 0)) -
                (∑ p ∈ M.attach, (if Function.update v₀ p₀ c₂ p.1 = f p.1 p.2 then (1 : ℤ) else 0)) = 1 := by
              rw [← Finset.sum_sub_distrib, Finset.sum_eq_single ⟨p₀, hp₀M⟩]
              · simp [Function.update, c₁, hc₂]
              · intro p _ hpne
                have hne : p.1 ≠ p₀ := fun h => hpne (Subtype.ext h)
                simp [Function.update, hne]
              · intro h; exact False.elim (h (Finset.mem_attach _ _))
            dsimp only [evalRow]
            linarith
          by_cases hz : evalRow (Function.update v₀ p₀ c₁) = 0
          · exact ⟨c₂, by omega⟩
          · exact ⟨c₁, hz⟩
        · let c₁ : Fin (a p₀) := g p₀ hp₀N
          obtain ⟨c₂, hc₂⟩ := hdiff_c c₁
          have hsub : evalRow (Function.update v₀ p₀ c₁) - evalRow (Function.update v₀ p₀ c₂) = -1 := by
            have hp₀M : p₀ ∉ M := Finset.disjoint_right.mp hdisj hp₀N
            have hM_eq :
                ∑ p ∈ M.attach, (if Function.update v₀ p₀ c₁ p.1 = f p.1 p.2 then (1 : ℤ) else 0) =
                ∑ p ∈ M.attach, (if Function.update v₀ p₀ c₂ p.1 = f p.1 p.2 then (1 : ℤ) else 0) := by
              refine Finset.sum_congr rfl ?_
              intro p _
              have hne : p.1 ≠ p₀ := fun h => hp₀M (h ▸ p.2)
              simp [Function.update, hne]
            have hN_diff :
                (∑ p ∈ N.attach, (if Function.update v₀ p₀ c₁ p.1 = g p.1 p.2 then (1 : ℤ) else 0)) -
                (∑ p ∈ N.attach, (if Function.update v₀ p₀ c₂ p.1 = g p.1 p.2 then (1 : ℤ) else 0)) = 1 := by
              rw [← Finset.sum_sub_distrib, Finset.sum_eq_single ⟨p₀, hp₀N⟩]
              · simp [Function.update, c₁, hc₂]
              · intro p _ hpne
                have hne : p.1 ≠ p₀ := fun h => hpne (Subtype.ext h)
                simp [Function.update, hne]
              · intro h; exact False.elim (h (Finset.mem_attach _ _))
            dsimp only [evalRow]
            linarith
          by_cases hz : evalRow (Function.update v₀ p₀ c₁) = 0
          · exact ⟨c₂, by omega⟩
          · exact ⟨c₁, hz⟩
      obtain ⟨c_star, hc_star⟩ := hex_c
      let v₁ : HammingVertex d a := Function.update v₀ p₀ c_star
      obtain ⟨v, hv_eq, hv_rest⟩ := ih (used ∪ M ∪ N) v₁ hrest
      refine ⟨v, ?_, ?_⟩
      · intro p hp
        have h1 : v p = v₁ p := hv_eq p (Finset.mem_union_left N (Finset.mem_union_left M hp))
        have hne : p ≠ p₀ := fun h => hp₀used (h ▸ hp)
        simpa [v₁, Function.update, hne] using h1
      · intro mn' hmn'
        rcases List.mem_cons.mp hmn' with rfl | hmem
        · intro hpar
          rcases hpar with ⟨f', g', _, _, hsum'⟩
          have hsumB' : ∀ r : Fin q,
              (∑ p ∈ M.attach, B.colorInd p.1 (f' p.1 p.2) r) =
              (∑ p ∈ N.attach, B.colorInd p.1 (g' p.1 p.2) r) := by
            intro r
            have hr := hsum' (Fin.castAdd 1 r)
            simpa [Board.colorInd, appendRows, Fin.addCases_left] using hr
          have ⟨hff, hgg⟩ := disjoint_mask_unique B ha1 hB hdisj f' f g' g hsumB' hsumB
          have hlast := hsum' (Fin.natAdd q (0 : Fin 1))
          have hL :
              ∑ p ∈ M.attach, (appendRows B (fun _ : Fin 1 => v)).colorInd p.1 (f' p.1 p.2) (Fin.natAdd q 0) =
              ∑ p ∈ M.attach, (if v₁ p.1 = f p.1 p.2 then (1 : ℤ) else 0) := by
            refine Finset.sum_congr rfl ?_
            intro p _
            have hvp : v p.1 = v₁ p.1 :=
              hv_eq p.1 (Finset.mem_union_left N (Finset.mem_union_right used p.2))
            simp [Board.colorInd, appendRows, Fin.addCases_right, hvp, hff p.1 p.2]
          have hR :
              ∑ p ∈ N.attach, (appendRows B (fun _ : Fin 1 => v)).colorInd p.1 (g' p.1 p.2) (Fin.natAdd q 0) =
              ∑ p ∈ N.attach, (if v₁ p.1 = g p.1 p.2 then (1 : ℤ) else 0) := by
            refine Finset.sum_congr rfl ?_
            intro p _
            have hvp : v p.1 = v₁ p.1 := hv_eq p.1 (Finset.mem_union_right (used ∪ M) p.2)
            simp [Board.colorInd, appendRows, Fin.addCases_right, hvp, hgg p.1 p.2]
          rw [hL, hR] at hlast
          exact hc_star (sub_eq_zero.mpr hlast)
        · exact hv_rest mn' hmem
    · obtain ⟨v, hv_eq, hv_rest⟩ := ih (used ∪ M ∪ N) v₀ hrest
      refine ⟨v, ?_, ?_⟩
      · intro p hp
        exact hv_eq p (Finset.mem_union_left N (Finset.mem_union_left M hp))
      · intro mn' hmn'
        rcases List.mem_cons.mp hmn' with rfl | hmem
        · intro hpar
          exact hrel (appendRows_hasPartialRel_left hpar)
        · exact hv_rest mn' hmem

private theorem exists_board_breaking_chains {d : ℕ} {a : Fin d → ℕ}
    (ha : ∀ i, 2 ≤ a i)
    (Cs : List (List (Finset (Fin d) × Finset (Fin d))))
    (hCs : ∀ L ∈ Cs, IsFreshChain L ∅) :
    ∀ {q : ℕ} (B : Board d a q), B.Resolves →
      ∃ B' : Board d a (q + Cs.length),
        B'.Resolves ∧
        (B.FullPalette → B'.FullPalette) ∧
        (∀ L ∈ Cs, ∀ mn ∈ L, ¬ B'.HasPartialRel mn.1 mn.2) ∧
        (∀ M N, B'.HasPartialRel M N → B.HasPartialRel M N) := by
  induction Cs with
  | nil =>
    intro q B hB
    exact ⟨B, hB, id, fun _ h => by simp at h, fun _ _ h => h⟩
  | cons L rest ih =>
    intro q B hB
    have hL : IsFreshChain L ∅ := hCs L (List.mem_cons_self ..)
    have hrest : ∀ L' ∈ rest, IsFreshChain L' ∅ :=
      fun L' hL' => hCs L' (List.mem_cons_of_mem L hL')
    have ha1 : ∀ i, 1 ≤ a i := fun i => le_trans (by decide) (ha i)
    let v₀ : HammingVertex d a := fun p => ⟨0, ha1 p⟩
    obtain ⟨v, _, hvL⟩ := exists_row_breaking_chain_aux ha B hB L ∅ v₀ hL
    let B₁ : Board d a (q + 1) := appendRows B (fun _ : Fin 1 => v)
    have hB₁_res : B₁.Resolves := appendRows_resolves hB _
    obtain ⟨B₂, hB₂_res, hB₂_fp, hB₂_rest, hB₂_lift⟩ := ih hrest B₁ hB₁_res
    let B' : Board d a (q + (L :: rest).length) :=
      fun r => B₂ (Fin.cast (by dsimp; omega) r)
    have hB'_res : B'.Resolves := by
      intro x y hxy
      apply hB₂_res
      intro r
      have hr := hxy (Fin.cast (by dsimp; omega) r)
      simpa [Board.agreements, B'] using hr
    have hB'_par : ∀ M N, B'.HasPartialRel M N → B₂.HasPartialRel M N := by
      intro M N hpar
      rcases hpar with ⟨f, g, hne, hdiff, hsum⟩
      refine ⟨f, g, hne, hdiff, fun r => ?_⟩
      have hr := hsum (Fin.cast (by dsimp; omega) r)
      simpa [Board.colorInd, B'] using hr
    refine ⟨B', hB'_res, ?_, ?_, ?_⟩
    · intro hfp p c
      obtain ⟨r, hr⟩ := hB₂_fp (appendRows_fullPalette hfp _) p c
      refine ⟨Fin.cast (by dsimp; omega) r, ?_⟩
      simp only [Board.colorClass, Finset.mem_filter, Finset.mem_univ, true_and, B'] at hr ⊢
      simpa using hr
    · intro L' hL' mn hmn hpar
      have hpar₂ := hB'_par mn.1 mn.2 hpar
      rcases List.mem_cons.mp hL' with rfl | hmem
      · exact hvL mn hmn (hB₂_lift mn.1 mn.2 hpar₂)
      · exact hB₂_rest L' hmem mn hmn hpar₂
    · intro M N hpar
      exact appendRows_hasPartialRel_left (hB₂_lift M N (hB'_par M N hpar))

/-- Adding one row using any missing color makes a resolving board `FullPalette`. -/
private theorem exists_fullPalette_add_one {d : ℕ} {a : Fin d → ℕ} {q : ℕ}
    (ha : ∀ i, 1 ≤ a i) (B : Board d a q) (hB : B.Resolves) :
    ∃ B₁ : Board d a (q + 1), B₁.Resolves ∧ B₁.FullPalette := by
  classical
  let v : HammingVertex d a := fun p =>
    if h : ∃ c : Fin (a p), B.colorClass p c = ∅ then Classical.choose h else ⟨0, ha p⟩
  let B₁ : Board d a (q + 1) := appendRows B (fun _ : Fin 1 => v)
  refine ⟨B₁, appendRows_resolves hB _, ?_⟩
  intro p c
  by_cases hne : (B.colorClass p c).Nonempty
  · obtain ⟨r, hr⟩ := hne
    refine ⟨Fin.castAdd 1 r, ?_⟩
    simp only [Board.colorClass, Finset.mem_filter, Finset.mem_univ, true_and,
      B₁, appendRows, Fin.addCases_left] at hr ⊢
    exact hr
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    have hex : ∃ c' : Fin (a p), B.colorClass p c' = ∅ := ⟨c, hne⟩
    have hc_eq : Classical.choose hex = c :=
      missing_color_unique ha hB (Classical.choose_spec hex) hne
    refine ⟨Fin.natAdd q (0 : Fin 1), ?_⟩
    simp only [Board.colorClass, Finset.mem_filter, Finset.mem_univ, true_and,
      B₁, appendRows, Fin.addCases_right]
    simp only [v, hex, ↓reduceDIte, hc_eq]

/-- On a `FullPalette` board, every disjoint-mask partial relation has both masks nonempty. -/
private theorem fullPalette_disjoint_both_nonempty {d : ℕ} {a : Fin d → ℕ} {q : ℕ}
    {B : Board d a q} (hfp : B.FullPalette) {M N : Finset (Fin d)}
    (hpar : B.HasPartialRel M N) : M.Nonempty ∧ N.Nonempty := by
  rcases hpar with ⟨f, g, hne, _, hsum⟩
  have hM : M.Nonempty := by
    by_contra hMe
    rw [Finset.not_nonempty_iff_eq_empty] at hMe
    subst hMe
    rcases hne with h | ⟨p₀, hp₀⟩
    · simp at h
    · obtain ⟨r, hr⟩ := hfp p₀ (g p₀ hp₀)
      have hBr : B r p₀ = g p₀ hp₀ := (Finset.mem_filter.mp hr).2
      have hs := hsum r
      simp only [Finset.attach_empty, Finset.sum_empty] at hs
      have hpos : (0 : ℤ) < ∑ p ∈ N.attach, B.colorInd p.1 (g p.1 p.2) r := by
        have hmem : (⟨p₀, hp₀⟩ : {p // p ∈ N}) ∈ N.attach := Finset.mem_attach _ _
        have h1 : (1 : ℤ) ≤ B.colorInd p₀ (g p₀ hp₀) r := by simp [Board.colorInd, hBr]
        have hnn : ∀ p ∈ N.attach, (0 : ℤ) ≤ B.colorInd p.1 (g p.1 p.2) r := by
          intro p _; unfold Board.colorInd; split_ifs <;> omega
        have hle := Finset.single_le_sum hnn hmem
        dsimp only at hle
        omega
      omega
  have hN : N.Nonempty := by
    by_contra hNe
    rw [Finset.not_nonempty_iff_eq_empty] at hNe
    subst hNe
    rcases hM with ⟨p₀, hp₀⟩
    obtain ⟨r, hr⟩ := hfp p₀ (f p₀ hp₀)
    have hBr : B r p₀ = f p₀ hp₀ := (Finset.mem_filter.mp hr).2
    have hs := hsum r
    simp only [Finset.attach_empty, Finset.sum_empty] at hs
    have hpos : (0 : ℤ) < ∑ p ∈ M.attach, B.colorInd p.1 (f p.1 p.2) r := by
      have hmem : (⟨p₀, hp₀⟩ : {p // p ∈ M}) ∈ M.attach := Finset.mem_attach _ _
      have h1 : (1 : ℤ) ≤ B.colorInd p₀ (f p₀ hp₀) r := by simp [Board.colorInd, hBr]
      have hnn : ∀ p ∈ M.attach, (0 : ℤ) ≤ B.colorInd p.1 (f p.1 p.2) r := by
        intro p _; unfold Board.colorInd; split_ifs <;> omega
      have hle := Finset.single_le_sum hnn hmem
      dsimp only at hle
      omega
    omega
  exact ⟨hM, hN⟩

/-- Helper to convert a covering list of fresh chains into `augment_repeatable`. -/
private theorem augment_of_chains {d : ℕ} {a : Fin d → ℕ} {q : ℕ}
    (ha : ∀ i, 2 ≤ a i) (B : Board d a q) (hB : B.Resolves)
    (Cs : List (List (Finset (Fin d) × Finset (Fin d))))
    (hCs : ∀ L ∈ Cs, IsFreshChain L ∅)
    (hcov : ∀ M N : Finset (Fin d), Disjoint M N → M.Nonempty → N.Nonempty →
      ∃ L ∈ Cs, (M, N) ∈ L ∨ (N, M) ∈ L) :
    ∃ B' : Board d a (q + 1 + Cs.length), B'.IsRepeatable := by
  have ha1 : ∀ i, 1 ≤ a i := fun i => le_trans (by decide) (ha i)
  obtain ⟨B₁, hB₁_res, hB₁_fp⟩ := exists_fullPalette_add_one ha1 B hB
  obtain ⟨B', hB'_res, hB'_fp, hB'_break, _⟩ := exists_board_breaking_chains ha Cs hCs B₁ hB₁_res
  refine ⟨B', hB'_res, ?_⟩
  intro M N hdisj hpar
  have ⟨hM, hN⟩ := fullPalette_disjoint_both_nonempty (hB'_fp hB₁_fp) hpar
  obtain ⟨L, hL, hmem | hmem⟩ := hcov M N hdisj hM hN
  · exact hB'_break L hL (M, N) hmem hpar
  · exact hB'_break L hL (N, M) hmem (hasPartialRel_symm hpar)

private def chains3 : List (List (Finset (Fin 3) × Finset (Fin 3))) :=
  [ [({0}, {1}), ({0}, {1, 2})],
    [({0}, {2}), ({1}, {0, 2})],
    [({1}, {2}), ({2}, {0, 1})] ]

private theorem chains3_fresh : ∀ L ∈ chains3, IsFreshChain L ∅ := by
  simp only [chains3, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    IsFreshChain, Finset.disjoint_left]
  decide

private theorem chains3_cov :
    ∀ M N : Finset (Fin 3), Disjoint M N → M.Nonempty → N.Nonempty →
      ∃ L ∈ chains3, (M, N) ∈ L ∨ (N, M) ∈ L := by
  decide

private def chains4 : List (List (Finset (Fin 4) × Finset (Fin 4))) :=
  [ [({0}, {1}), ({0}, {1, 2}), ({0}, {1, 2, 3})],
    [({0}, {2}), ({1}, {0, 2}), ({1}, {0, 2, 3})],
    [({1}, {2}), ({2}, {0, 1}), ({2}, {0, 1, 3})],
    [({0}, {3}), ({0}, {1, 3}), ({3}, {0, 1, 2})],
    [({1}, {3}), ({1}, {0, 3}), ({0, 1}, {2, 3})],
    [({2}, {3}), ({2}, {0, 3}), ({0, 2}, {1, 3})],
    [({3}, {0, 1}), ({1}, {2, 3})],
    [({0}, {2, 3}), ({2}, {1, 3})],
    [({3}, {0, 2}), ({3}, {1, 2})],
    [({0, 3}, {1, 2})] ]

private theorem chains4_fresh : ∀ L ∈ chains4, IsFreshChain L ∅ := by
  intro L hL
  simp only [chains4, List.mem_cons, List.not_mem_nil, or_false] at hL
  rcases hL with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (simp only [IsFreshChain, Finset.disjoint_left]; decide)

private theorem chains4_cov :
    ∀ M N : Finset (Fin 4), Disjoint M N → M.Nonempty → N.Nonempty →
      ∃ L ∈ chains4, (M, N) ∈ L ∨ (N, M) ∈ L := by
  decide

/-- Cardinality of canonical unordered disjoint nonempty mask pairs on `Fin d`. -/
private theorem card_half_disjoint_nonempty (d : ℕ) :
    (Finset.univ.filter (fun mn : Finset (Fin d) × Finset (Fin d) =>
      Disjoint mn.1 mn.2 ∧ ∃ (h1 : mn.1.Nonempty) (h2 : mn.2.Nonempty),
        mn.1.min' h1 < mn.2.min' h2)).card =
      (3 ^ d - 2 ^ (d + 1) + 1) / 2 := by
  classical
  let A : Finset (Finset (Fin d) × Finset (Fin d)) :=
    Finset.univ.filter (fun mn => Disjoint mn.1 mn.2)
  let B : Finset (Finset (Fin d) × Finset (Fin d)) :=
    Finset.univ.filter (fun mn => Disjoint mn.1 mn.2 ∧ mn.1.Nonempty ∧ mn.2.Nonempty)
  let H : Finset (Finset (Fin d) × Finset (Fin d)) :=
    Finset.univ.filter (fun mn =>
      Disjoint mn.1 mn.2 ∧ ∃ (h1 : mn.1.Nonempty) (h2 : mn.2.Nonempty),
        mn.1.min' h1 < mn.2.min' h2)
  let H' : Finset (Finset (Fin d) × Finset (Fin d)) :=
    Finset.univ.filter (fun mn =>
      Disjoint mn.1 mn.2 ∧ ∃ (h1 : mn.1.Nonempty) (h2 : mn.2.Nonempty),
        mn.2.min' h2 < mn.1.min' h1)
  have hAcard : A.card = 3 ^ d := by
    let e : {mn : Finset (Fin d) × Finset (Fin d) // mn ∈ A} ≃ (Fin d → Fin 3) :=
      { toFun := fun ⟨⟨M, N⟩, _⟩ p => if p ∈ M then 1 else if p ∈ N then 2 else 0
        invFun := fun f =>
          ⟨(Finset.univ.filter (fun p => f p = 1), Finset.univ.filter (fun p => f p = 2)), by
            simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, Finset.disjoint_left]
            intro p h1 h2
            rw [h1] at h2; exact absurd h2 (by decide)⟩
        left_inv := by
          rintro ⟨⟨M, N⟩, hMN⟩
          have hdisj : Disjoint M N := (Finset.mem_filter.mp hMN).2
          ext p
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            by_cases hpM : p ∈ M
            · simp [hpM]
            · by_cases hpN : p ∈ N <;> simp [hpM, hpN]
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            by_cases hpM : p ∈ M
            · have hpN : p ∉ N := Finset.disjoint_left.mp hdisj hpM
              simp [hpM, hpN]
            · by_cases hpN : p ∈ N <;> simp [hpM, hpN]
        right_inv := by
          intro f
          ext p
          dsimp only
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rcases f p with ⟨v, hv⟩
          match v, hv with
          | 0, _ => simp
          | 1, _ => simp
          | 2, _ => simp }
    have h1 := Fintype.card_congr e
    simpa [Fintype.card_coe] using h1
  have hBcard : B.card = 3 ^ d - 2 ^ (d + 1) + 1 ∨ (d ≤ 1 ∧ B.card = 0) := by
    by_cases hd : d ≤ 1
    · right
      refine ⟨hd, Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr ?_)⟩
      rintro ⟨M, N⟩ hmem
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      rcases hmem with ⟨hdisj, ⟨p, hpM⟩, ⟨q, hqN⟩⟩
      have hpq : p = q := Fin.ext (by omega)
      exact Finset.disjoint_left.mp hdisj hpM (hpq ▸ hqN)
    · left
      let Z₁ : Finset (Finset (Fin d) × Finset (Fin d)) :=
        Finset.univ.filter (fun mn => mn.1 = ∅)
      let Z₂ : Finset (Finset (Fin d) × Finset (Fin d)) :=
        Finset.univ.filter (fun mn => mn.2 = ∅)
      have hZ1 : Z₁.card = 2 ^ d := by
        have : Z₁ = Finset.univ.image (fun N : Finset (Fin d) => (∅, N)) := by
          ext ⟨M, N⟩
          simp only [Z₁, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
            Prod.mk.injEq]
          exact ⟨fun h => ⟨N, h.symm, rfl⟩, fun ⟨_, h1, _⟩ => h1.symm⟩
        rw [this, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)]
        simp
      have hZ2 : Z₂.card = 2 ^ d := by
        have : Z₂ = Finset.univ.image (fun M : Finset (Fin d) => (M, ∅)) := by
          ext ⟨M, N⟩
          simp only [Z₂, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
            Prod.mk.injEq]
          exact ⟨fun h => ⟨M, rfl, h.symm⟩, fun ⟨_, _, h2⟩ => h2.symm⟩
        rw [this, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1)]
        simp
      have hZ12 : (Z₁ ∩ Z₂).card = 1 := by
        have : Z₁ ∩ Z₂ = {(∅, ∅)} := by
          ext ⟨M, N⟩
          simp [Z₁, Z₂, Prod.mk.injEq]
        rw [this]; simp
      have hU : (Z₁ ∪ Z₂).card = 2 ^ (d + 1) - 1 := by
        have hu := Finset.card_union_add_card_inter Z₁ Z₂
        rw [hZ1, hZ2, hZ12] at hu
        have h2 : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by decide)
        have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by ring
        omega
      have hsub : Z₁ ∪ Z₂ ⊆ A := by
        rintro ⟨M, N⟩ h
        simp only [Finset.mem_union, Z₁, Z₂, A, Finset.mem_filter, Finset.mem_univ, true_and] at h ⊢
        rcases h with rfl | rfl
        · exact Finset.disjoint_empty_left N
        · exact Finset.disjoint_empty_right M
      have hB_eq : B = A \ (Z₁ ∪ Z₂) := by
        ext ⟨M, N⟩
        simp only [B, A, Z₁, Z₂, Finset.mem_sdiff, Finset.mem_union, Finset.mem_filter,
          Finset.mem_univ, true_and, Finset.nonempty_iff_ne_empty]
        tauto
      rw [hB_eq, Finset.card_sdiff_of_subset hsub, hAcard, hU]
      have h32 : 2 ^ (d + 1) ≤ 3 ^ d := by
        have hd2 : 2 ≤ d := by omega
        clear *- hd2
        induction hd2 with
        | refl => decide
        | @step k _ ih =>
          have : 2 ^ (k + 1 + 1) = 2 * 2 ^ (k + 1) := by ring
          have : 3 ^ (k + 1) = 3 * 3 ^ k := by ring
          omega
      have h2pos : 1 ≤ 2 ^ (d + 1) := Nat.one_le_pow (d + 1) 2 (by decide)
      omega
  have hHH' : H.card = H'.card := by
    refine Finset.card_bij (fun mn _ => (mn.2, mn.1)) ?_ ?_ ?_
    · rintro ⟨M, N⟩ h
      simp only [H, H', Finset.mem_filter, Finset.mem_univ, true_and] at h ⊢
      rcases h with ⟨hdisj, h1, h2, hlt⟩
      exact ⟨hdisj.symm, h2, h1, hlt⟩
    · rintro ⟨M₁, N₁⟩ _ ⟨M₂, N₂⟩ _ h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext h.2 h.1
    · rintro ⟨M, N⟩ h
      refine ⟨(N, M), ?_, rfl⟩
      simp only [H, H', Finset.mem_filter, Finset.mem_univ, true_and] at h ⊢
      rcases h with ⟨hdisj, h1, h2, hlt⟩
      exact ⟨hdisj.symm, h2, h1, hlt⟩
  have hdisjH : Disjoint H H' := by
    rw [Finset.disjoint_left]
    rintro ⟨M, N⟩ h1 h2
    simp only [H, H', Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    rcases h1 with ⟨_, hM1, hN1, hlt1⟩
    rcases h2 with ⟨_, hM2, hN2, hlt2⟩
    exact lt_asymm hlt1 hlt2
  have hBun : B = H ∪ H' := by
    ext ⟨M, N⟩
    simp only [B, H, H', Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hdisj, hM, hN⟩
      have hne : M.min' hM ≠ N.min' hN := fun heq =>
        Finset.disjoint_left.mp hdisj (Finset.min'_mem M hM) (heq ▸ Finset.min'_mem N hN)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Or.inl ⟨hdisj, hM, hN, hlt⟩
      · exact Or.inr ⟨hdisj, hM, hN, hgt⟩
    · rintro (⟨hdisj, hM, hN, _⟩ | ⟨hdisj, hM, hN, _⟩) <;> exact ⟨hdisj, hM, hN⟩
  have h2H : 2 * H.card = B.card := by
    rw [hBun, Finset.card_union_of_disjoint hdisjH, ← hHH']
    omega
  change H.card = (3 ^ d - 2 ^ (d + 1) + 1) / 2
  rcases hBcard with hEq | ⟨hd, h0⟩
  · omega
  · have hzero : (3 ^ d - 2 ^ (d + 1) + 1) / 2 = 0 := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hd with rfl | rfl <;> decide
    omega

theorem augment_repeatable {d : ℕ} {a : Fin d → ℕ} {q : ℕ}
    (ha : ∀ i, 2 ≤ a i)
    (hB : ∃ B : Board d a q, B.Resolves) :
    ∃ q' : ℕ, q' ≤ q + gamma d ∧ ∃ B' : Board d a q', B'.IsRepeatable := by
  classical
  rcases hB with ⟨B, hB⟩
  by_cases hd3 : d = 3
  · subst hd3
    obtain ⟨B', hB'⟩ := augment_of_chains ha B hB chains3 chains3_fresh chains3_cov
    refine ⟨q + 1 + chains3.length, ?_, B', hB'⟩
    simp [gamma, chains3]
  · by_cases hd4 : d = 4
    · subst hd4
      obtain ⟨B', hB'⟩ := augment_of_chains ha B hB chains4 chains4_fresh chains4_cov
      refine ⟨q + 1 + chains4.length, ?_, B', hB'⟩
      simp [gamma, chains4]
    · let H : Finset (Finset (Fin d) × Finset (Fin d)) :=
        Finset.univ.filter (fun mn =>
          Disjoint mn.1 mn.2 ∧ ∃ (h1 : mn.1.Nonempty) (h2 : mn.2.Nonempty),
            mn.1.min' h1 < mn.2.min' h2)
      let Cs : List (List (Finset (Fin d) × Finset (Fin d))) :=
        H.toList.map (fun mn => [mn])
      have hCs_fresh : ∀ L ∈ Cs, IsFreshChain L ∅ := by
        intro L hL
        rcases List.mem_map.mp hL with ⟨⟨M, N⟩, hmem, rfl⟩
        have hmem' : (M, N) ∈ H := Finset.mem_toList.mp hmem
        simp only [H, Finset.mem_filter, Finset.mem_univ, true_and] at hmem'
        rcases hmem' with ⟨hdisj, ⟨p, hp⟩, _, _⟩
        exact ⟨hdisj, ⟨p, Finset.mem_union_left N hp, Finset.notMem_empty p⟩, trivial⟩
      have hCs_cov : ∀ M N : Finset (Fin d), Disjoint M N → M.Nonempty → N.Nonempty →
          ∃ L ∈ Cs, (M, N) ∈ L ∨ (N, M) ∈ L := by
        intro M N hdisj hM hN
        have hne : M.min' hM ≠ N.min' hN := fun heq =>
          Finset.disjoint_left.mp hdisj (Finset.min'_mem M hM) (heq ▸ Finset.min'_mem N hN)
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hmem : (M, N) ∈ H := by
            simp only [H, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨hdisj, hM, hN, hlt⟩
          exact ⟨[(M, N)], List.mem_map.mpr ⟨(M, N), Finset.mem_toList.mpr hmem, rfl⟩,
            Or.inl (List.mem_singleton_self _)⟩
        · have hmem : (N, M) ∈ H := by
            simp only [H, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨hdisj.symm, hN, hM, hgt⟩
          exact ⟨[(N, M)], List.mem_map.mpr ⟨(N, M), Finset.mem_toList.mpr hmem, rfl⟩,
            Or.inr (List.mem_singleton_self _)⟩
      obtain ⟨B', hB'⟩ := augment_of_chains ha B hB Cs hCs_fresh hCs_cov
      refine ⟨q + 1 + Cs.length, ?_, B', hB'⟩
      have hlen : Cs.length = (3 ^ d - 2 ^ (d + 1) + 1) / 2 := by
        simp only [Cs, List.length_map, Finset.length_toList]
        exact card_half_disjoint_nonempty d
      simp only [gamma, hd3, hd4, ↓reduceIte, hlen]
      omega

/-! ## Sections 2 & 5.2: Compatible block unions and seed + library closure -/

theorem signatureClosure_mono {d : ℕ} {S₁ S₂ : Set (Finset (Fin d) × Finset (Fin d))}
    (hsub : S₁ ⊆ S₂) {mn : Finset (Fin d) × Finset (Fin d)}
    (h : SignatureClosure S₁ mn) : SignatureClosure S₂ mn := by
  induction h with
  | zero => exact .zero
  | step _ hmem hL hR ih => exact .step ih (hsub hmem) hL hR

theorem signatureClosure_symm {d : ℕ} {S : Set (Finset (Fin d) × Finset (Fin d))}
    (hsym : ∀ P N, (P, N) ∈ S → (N, P) ∈ S) {L R : Finset (Fin d)}
    (h : SignatureClosure S (L, R)) : SignatureClosure S (R, L) := by
  generalize hmn : (L, R) = mn at h
  induction h generalizing L R with
  | zero =>
    rcases Prod.mk.inj hmn with ⟨rfl, rfl⟩
    exact .zero
  | @step L₀ R₀ P N _ hmem hL hR ih =>
    rcases Prod.mk.inj hmn with ⟨rfl, rfl⟩
    exact .step (ih rfl) (hsym P N hmem) hR hL

theorem signatureClosure_union {d : ℕ} {S : Set (Finset (Fin d) × Finset (Fin d))}
    {L₁ R₁ L₂ R₂ : Finset (Fin d)}
    (h₁ : SignatureClosure S (L₁, R₁)) (h₂ : SignatureClosure S (L₂, R₂))
    (hdisjL : Disjoint L₁ L₂) (hdisjR : Disjoint R₁ R₂) :
    SignatureClosure S (L₁ ∪ L₂, R₁ ∪ R₂) := by
  generalize hmn : (L₂, R₂) = mn at h₂
  induction h₂ generalizing L₂ R₂ with
  | zero =>
    rcases Prod.mk.inj hmn with ⟨rfl, rfl⟩
    simpa using h₁
  | @step L₀ R₀ P N _ hmem hL hR ih =>
    rcases Prod.mk.inj hmn with ⟨rfl, rfl⟩
    have hdisjL0 : Disjoint L₁ L₀ := Finset.disjoint_of_subset_right Finset.subset_union_left hdisjL
    have hdisjLP : Disjoint L₁ P := Finset.disjoint_of_subset_right Finset.subset_union_right hdisjL
    have hdisjR0 : Disjoint R₁ R₀ := Finset.disjoint_of_subset_right Finset.subset_union_left hdisjR
    have hdisjRP : Disjoint R₁ N := Finset.disjoint_of_subset_right Finset.subset_union_right hdisjR
    have hstep := SignatureClosure.step (ih hdisjL0 hdisjR0 rfl) hmem
      (Finset.disjoint_union_left.mpr ⟨hdisjLP, hL⟩)
      (Finset.disjoint_union_left.mpr ⟨hdisjRP, hR⟩)
    simpa [Finset.union_assoc] using hstep

/-- Disjoint union of a finite family of boards, with block decomposition into `SignatureClosure`. -/
private theorem exists_disjointUnion_board {d m : ℕ}
    {a : Fin m → Fin d → ℕ} {q : Fin m → ℕ}
    (Bs : ∀ k : Fin m, Board d (a k) (q k)) :
    ∃ B : Board d (fun p => ∑ k : Fin m, a k p) (∑ k : Fin m, q k),
      ((∀ k, (Bs k).FullPalette) → B.FullPalette) ∧
      (∀ (I J : Finset (Fin d))
        (f : ∀ p : Fin d, p ∈ I → Fin (∑ k : Fin m, a k p))
        (g : ∀ p : Fin d, p ∈ J → Fin (∑ k : Fin m, a k p)),
        (∀ p (hpI : p ∈ I) (hpJ : p ∈ J), f p hpI ≠ g p hpJ) →
        (∀ r : Fin (∑ k : Fin m, q k),
          (∑ p ∈ I.attach, B.colorInd p.1 (f p.1 p.2) r) =
          (∑ p ∈ J.attach, B.colorInd p.1 (g p.1 p.2) r)) →
        SignatureClosure {mn | ∃ k : Fin m, (Bs k).HasPartialRel mn.1 mn.2} (I, J)) := by
  classical
  have hcardRow : Fintype.card (Σ k : Fin m, Fin (q k)) = ∑ k : Fin m, q k := by simp
  let eRow : (Σ k : Fin m, Fin (q k)) ≃ Fin (∑ k : Fin m, q k) :=
    Fintype.equivFinOfCardEq hcardRow
  have hcardCol : ∀ p : Fin d, Fintype.card (Σ k : Fin m, Fin (a k p)) = ∑ k : Fin m, a k p := by
    intro p; simp
  let eCol : ∀ p : Fin d, (Σ k : Fin m, Fin (a k p)) ≃ Fin (∑ k : Fin m, a k p) :=
    fun p => Fintype.equivFinOfCardEq (hcardCol p)
  let B : Board d (fun p => ∑ k : Fin m, a k p) (∑ k : Fin m, q k) :=
    fun r p =>
      let kr := eRow.symm r
      eCol p ⟨kr.1, Bs kr.1 kr.2 p⟩
  refine ⟨B, ?_, ?_⟩
  · intro hfp p c
    rcases hkc : (eCol p).symm c with ⟨k, c'⟩
    obtain ⟨r', hr'⟩ := hfp k p c'
    have hBr' : Bs k r' p = c' := (Finset.mem_filter.mp hr').2
    refine ⟨eRow ⟨k, r'⟩, ?_⟩
    simp only [Board.colorClass, Finset.mem_filter, Finset.mem_univ, true_and]
    change eCol p ⟨(eRow.symm (eRow ⟨k, r'⟩)).1, Bs (eRow.symm (eRow ⟨k, r'⟩)).1 (eRow.symm (eRow ⟨k, r'⟩)).2 p⟩ = c
    rw [eRow.symm_apply_apply]
    dsimp only
    rw [hBr', ← hkc, Equiv.apply_symm_apply]
  · intro I J f g hdiff hsum
    let S' : Set (Finset (Fin d) × Finset (Fin d)) :=
      {mn | ∃ k : Fin m, (Bs k).HasPartialRel mn.1 mn.2}
    -- For each block `k`, extract the pegs whose chosen color belongs to block `k`.
    let Mk : Fin m → Finset (Fin d) :=
      fun k => I.filter (fun p => ∃ hp : p ∈ I, ((eCol p).symm (f p hp)).1 = k)
    let Nk : Fin m → Finset (Fin d) :=
      fun k => J.filter (fun p => ∃ hp : p ∈ J, ((eCol p).symm (g p hp)).1 = k)
    have hMk_mem : ∀ k p, p ∈ Mk k ↔ ∃ hp : p ∈ I, ((eCol p).symm (f p hp)).1 = k := by
      intro k p
      simp only [Mk, Finset.mem_filter]
      exact ⟨fun h => h.2, fun ⟨hp, hk⟩ => ⟨hp, hp, hk⟩⟩
    have hNk_mem : ∀ k p, p ∈ Nk k ↔ ∃ hp : p ∈ J, ((eCol p).symm (g p hp)).1 = k := by
      intro k p
      simp only [Nk, Finset.mem_filter]
      exact ⟨fun h => h.2, fun ⟨hp, hk⟩ => ⟨hp, hp, hk⟩⟩
    have hMk_rel : ∀ k : Fin m, (Mk k).Nonempty ∨ (Nk k).Nonempty →
        (Mk k, Nk k) ∈ S' := by
      intro k hne
      refine ⟨k, ?_⟩
      let fk : ∀ p : Fin d, p ∈ Mk k → Fin (a k p) := fun p hp =>
        have h := (hMk_mem k p).mp hp
        let hpI : p ∈ I := h.1
        have hk : ((eCol p).symm (f p hpI)).1 = k := h.2
        Fin.cast (by rw [hk]) ((eCol p).symm (f p hpI)).2
      let gk : ∀ p : Fin d, p ∈ Nk k → Fin (a k p) := fun p hp =>
        have h := (hNk_mem k p).mp hp
        let hpJ : p ∈ J := h.1
        have hk : ((eCol p).symm (g p hpJ)).1 = k := h.2
        Fin.cast (by rw [hk]) ((eCol p).symm (g p hpJ)).2
      refine ⟨fk, gk, hne, ?_, ?_⟩
      · intro p hpM hpN heq
        have hM := (hMk_mem k p).mp hpM
        have hN := (hNk_mem k p).mp hpN
        apply hdiff p hM.1 hN.1
        apply (eCol p).symm.injective
        refine Sigma.ext (hM.2.trans hN.2.symm) ?_
        have hval := congrArg Fin.val heq
        simp only [fk, gk, Fin.val_cast] at hval
        exact (Fin.heq_ext_iff (by rw [hM.2, hN.2])).mpr hval
      · intro r'
        have hr := hsum (eRow ⟨k, r'⟩)
        have hL :
            ∑ p ∈ I.attach, B.colorInd p.1 (f p.1 p.2) (eRow ⟨k, r'⟩) =
            ∑ p ∈ (Mk k).attach, (Bs k).colorInd p.1 (fk p.1 p.2) r' := by
          have hsub : Mk k ⊆ I := Finset.filter_subset _ _
          let gI : Fin d → ℤ := fun p =>
            if hp : p ∈ I then B.colorInd p (f p hp) (eRow ⟨k, r'⟩) else 0
          let gM : Fin d → ℤ := fun p =>
            if hp : p ∈ Mk k then (Bs k).colorInd p (fk p hp) r' else 0
          have h1 : ∑ p ∈ I.attach, B.colorInd p.1 (f p.1 p.2) (eRow ⟨k, r'⟩) = ∑ p ∈ I, gI p := by
            rw [← Finset.sum_attach I gI]
            exact Finset.sum_congr rfl (fun p _ => by simp [gI, p.2])
          have h2 : ∑ p ∈ (Mk k).attach, (Bs k).colorInd p.1 (fk p.1 p.2) r' =
              ∑ p ∈ Mk k, gM p := by
            rw [← Finset.sum_attach (Mk k) gM]
            exact Finset.sum_congr rfl (fun p _ => by simp [gM, p.2])
          rw [h1, h2]
          rw [← Finset.sum_subset hsub]
          · refine Finset.sum_congr rfl ?_
            intro p hpM
            have hM := (hMk_mem k p).mp hpM
            simp only [gI, gM, hM.1, hpM, ↓reduceDIte]
            have hBrow : B (eRow ⟨k, r'⟩) p = eCol p ⟨k, Bs k r' p⟩ := by
              change eCol p ⟨(eRow.symm (eRow ⟨k, r'⟩)).1,
                Bs (eRow.symm (eRow ⟨k, r'⟩)).1 (eRow.symm (eRow ⟨k, r'⟩)).2 p⟩ = _
              rw [eRow.symm_apply_apply]
            unfold Board.colorInd
            rw [hBrow]
            have hiff : eCol p ⟨k, Bs k r' p⟩ = f p hM.1 ↔ Bs k r' p = fk p hpM := by
              constructor
              · intro heq
                have hs := congrArg (eCol p).symm heq
                simp only [Equiv.symm_apply_apply] at hs
                have hval : (Bs k r' p).val = ((eCol p).symm (f p hM.1)).2.val := by
                  have hheq : HEq (Bs k r' p) ((eCol p).symm (f p hM.1)).2 := by
                    cases hσ : (eCol p).symm (f p hM.1) with
                    | mk k' c' =>
                      rw [hσ] at hs
                      cases hs
                      rfl
                  exact (Fin.heq_ext_iff (by rw [hM.2])).mp hheq
                exact Fin.ext (by simp only [fk, Fin.val_cast]; exact hval)
              · intro heq
                apply (eCol p).symm.injective
                simp only [Equiv.symm_apply_apply]
                refine Sigma.ext hM.2.symm ?_
                have hval := congrArg Fin.val heq
                simp only [fk, Fin.val_cast] at hval
                exact (Fin.heq_ext_iff (by rw [hM.2])).mpr hval
            simp [hiff]
          · intro p hpI hpM
            simp only [gI, hpI, ↓reduceDIte]
            have hk_ne : ((eCol p).symm (f p hpI)).1 ≠ k := fun hk =>
              hpM ((hMk_mem k p).mpr ⟨hpI, hk⟩)
            have hBrow : B (eRow ⟨k, r'⟩) p = eCol p ⟨k, Bs k r' p⟩ := by
              change eCol p ⟨(eRow.symm (eRow ⟨k, r'⟩)).1,
                Bs (eRow.symm (eRow ⟨k, r'⟩)).1 (eRow.symm (eRow ⟨k, r'⟩)).2 p⟩ = _
              rw [eRow.symm_apply_apply]
            unfold Board.colorInd
            rw [hBrow]
            have hne_col : eCol p ⟨k, Bs k r' p⟩ ≠ f p hpI := by
              intro h
              have hs := congrArg (fun x => ((eCol p).symm x).1) h
              simp only [Equiv.symm_apply_apply] at hs
              exact hk_ne hs.symm
            simp [hne_col]
        have hR :
            ∑ p ∈ J.attach, B.colorInd p.1 (g p.1 p.2) (eRow ⟨k, r'⟩) =
            ∑ p ∈ (Nk k).attach, (Bs k).colorInd p.1 (gk p.1 p.2) r' := by
          let gJ : Fin d → ℤ := fun p =>
            if hp : p ∈ J then B.colorInd p (g p hp) (eRow ⟨k, r'⟩) else 0
          let gN : Fin d → ℤ := fun p =>
            if hp : p ∈ Nk k then (Bs k).colorInd p (gk p hp) r' else 0
          have hsub : Nk k ⊆ J := Finset.filter_subset _ _
          have h1 : ∑ p ∈ J.attach, B.colorInd p.1 (g p.1 p.2) (eRow ⟨k, r'⟩) = ∑ p ∈ J, gJ p := by
            rw [← Finset.sum_attach J gJ]
            exact Finset.sum_congr rfl (fun p _ => by simp [gJ, p.2])
          have h2 : ∑ p ∈ (Nk k).attach, (Bs k).colorInd p.1 (gk p.1 p.2) r' =
              ∑ p ∈ Nk k, gN p := by
            rw [← Finset.sum_attach (Nk k) gN]
            exact Finset.sum_congr rfl (fun p _ => by simp [gN, p.2])
          rw [h1, h2]
          rw [← Finset.sum_subset hsub]
          · refine Finset.sum_congr rfl ?_
            intro p hpN
            have hN := (hNk_mem k p).mp hpN
            simp only [gJ, gN, hN.1, hpN, ↓reduceDIte]
            have hBrow : B (eRow ⟨k, r'⟩) p = eCol p ⟨k, Bs k r' p⟩ := by
              change eCol p ⟨(eRow.symm (eRow ⟨k, r'⟩)).1,
                Bs (eRow.symm (eRow ⟨k, r'⟩)).1 (eRow.symm (eRow ⟨k, r'⟩)).2 p⟩ = _
              rw [eRow.symm_apply_apply]
            unfold Board.colorInd
            rw [hBrow]
            have hiff : eCol p ⟨k, Bs k r' p⟩ = g p hN.1 ↔ Bs k r' p = gk p hpN := by
              constructor
              · intro heq
                have hs := congrArg (eCol p).symm heq
                simp only [Equiv.symm_apply_apply] at hs
                have hval : (Bs k r' p).val = ((eCol p).symm (g p hN.1)).2.val := by
                  have hheq : HEq (Bs k r' p) ((eCol p).symm (g p hN.1)).2 := by
                    cases hσ : (eCol p).symm (g p hN.1) with
                    | mk k' c' =>
                      rw [hσ] at hs
                      cases hs
                      rfl
                  exact (Fin.heq_ext_iff (by rw [hN.2])).mp hheq
                exact Fin.ext (by simp only [gk, Fin.val_cast]; exact hval)
              · intro heq
                apply (eCol p).symm.injective
                simp only [Equiv.symm_apply_apply]
                refine Sigma.ext hN.2.symm ?_
                have hval := congrArg Fin.val heq
                simp only [gk, Fin.val_cast] at hval
                exact (Fin.heq_ext_iff (by rw [hN.2])).mpr hval
            simp [hiff]
          · intro p hpJ hpN
            simp only [gJ, hpJ, ↓reduceDIte]
            have hk_ne : ((eCol p).symm (g p hpJ)).1 ≠ k := fun hk =>
              hpN ((hNk_mem k p).mpr ⟨hpJ, hk⟩)
            have hBrow : B (eRow ⟨k, r'⟩) p = eCol p ⟨k, Bs k r' p⟩ := by
              change eCol p ⟨(eRow.symm (eRow ⟨k, r'⟩)).1,
                Bs (eRow.symm (eRow ⟨k, r'⟩)).1 (eRow.symm (eRow ⟨k, r'⟩)).2 p⟩ = _
              rw [eRow.symm_apply_apply]
            unfold Board.colorInd
            rw [hBrow]
            have hne_col : eCol p ⟨k, Bs k r' p⟩ ≠ g p hpJ := by
              intro h
              have hs := congrArg (fun x => ((eCol p).symm x).1) h
              simp only [Equiv.symm_apply_apply] at hs
              exact hk_ne hs.symm
            simp [hne_col]
        rw [← hL, ← hR]
        exact hr
    -- Induction over subsets `T : Finset (Fin m)` to build `SignatureClosure S' (I, J)`.
    have hT : ∀ T : Finset (Fin m),
        SignatureClosure S' (T.biUnion Mk, T.biUnion Nk) := by
      intro T
      induction T using Finset.induction_on with
      | empty => simpa using SignatureClosure.zero
      | @insert k T hk ih =>
        rw [Finset.biUnion_insert, Finset.biUnion_insert]
        by_cases hne : (Mk k).Nonempty ∨ (Nk k).Nonempty
        · have hdisjM : Disjoint (T.biUnion Mk) (Mk k) := by
            rw [Finset.disjoint_left]
            intro p h1 h2
            rcases Finset.mem_biUnion.mp h1 with ⟨k', hk'T, hpk'⟩
            have hM1 := (hMk_mem k' p).mp hpk'
            have hM2 := (hMk_mem k p).mp h2
            have heq : k' = k := hM1.2.symm.trans hM2.2
            exact hk (heq ▸ hk'T)
          have hdisjN : Disjoint (T.biUnion Nk) (Nk k) := by
            rw [Finset.disjoint_left]
            intro p h1 h2
            rcases Finset.mem_biUnion.mp h1 with ⟨k', hk'T, hpk'⟩
            have hN1 := (hNk_mem k' p).mp hpk'
            have hN2 := (hNk_mem k p).mp h2
            have heq : k' = k := hN1.2.symm.trans hN2.2
            exact hk (heq ▸ hk'T)
          simpa [Finset.union_comm] using
            SignatureClosure.step ih (hMk_rel k hne) hdisjM hdisjN
        · push Not at hne
          simpa [hne.1, hne.2] using ih
    have hI_eq : (Finset.univ : Finset (Fin m)).biUnion Mk = I := by
      ext p
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, hMk_mem]
      exact ⟨fun ⟨_, hp, _⟩ => hp, fun hp => ⟨((eCol p).symm (f p hp)).1, hp, rfl⟩⟩
    have hJ_eq : (Finset.univ : Finset (Fin m)).biUnion Nk = J := by
      ext p
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, hNk_mem]
      exact ⟨fun ⟨_, hp, _⟩ => hp, fun hp => ⟨((eCol p).symm (g p hp)).1, hp, rfl⟩⟩
    simpa [hI_eq, hJ_eq] using hT Finset.univ

theorem union_family_repeatable {d m : ℕ} {a : Fin m → Fin d → ℕ} {q : Fin m → ℕ}
    (Bs : ∀ k : Fin m, Board d (a k) (q k))
    (S : Set (Finset (Fin d) × Finset (Fin d)))
    (_hm : 0 < m)
    (hBs : ∀ k, (Bs k).FullPalette ∧ (Bs k).Resolves ∧ (Bs k).SignatureSet ⊆ S)
    (hclosed : ∀ L : Finset (Fin d), L.Nonempty → ¬ SignatureClosure S (L, L)) :
    ∃ B : Board d (fun p => ∑ k : Fin m, a k p) (∑ k : Fin m, q k),
      B.FullPalette ∧ B.IsRepeatable := by
  classical
  obtain ⟨B, hBfp, hBdec⟩ := exists_disjointUnion_board Bs
  let S' : Set (Finset (Fin d) × Finset (Fin d)) :=
    {mn | ∃ k : Fin m, (Bs k).HasPartialRel mn.1 mn.2}
  have hS'_sub : S' ⊆ S := by
    rintro mn ⟨k, hk⟩
    exact (hBs k).2.2 hk
  have hS'_sym : ∀ P N, (P, N) ∈ S' → (N, P) ∈ S' := by
    rintro P N ⟨k, hk⟩
    exact ⟨k, hasPartialRel_symm hk⟩
  refine ⟨B, hBfp (fun k => (hBs k).1), ?_, ?_⟩
  · -- `B.Resolves`
    intro x y hxy
    by_contra hne
    let L : Finset (Fin d) := Finset.univ.filter (fun p : Fin d => x p ≠ y p)
    have hLne : L.Nonempty := by
      have : ∃ p, x p ≠ y p := by
        by_contra hall; push Not at hall; exact hne (funext hall)
      rcases this with ⟨p, hp⟩
      exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, hp⟩⟩
    have hsumL : ∀ r,
        (∑ p ∈ L.attach, B.colorInd p.1 (x p.1) r) =
        (∑ p ∈ L.attach, B.colorInd p.1 (y p.1) r) := by
      intro r
      have hz : ∑ p : Fin d, (B.colorInd p (x p) r - B.colorInd p (y p) r) = 0 := by
        rw [Finset.sum_sub_distrib, ← B.agreements_eq_sum_colorInd,
          ← B.agreements_eq_sum_colorInd, hxy r, sub_self]
      have hsub :
          ∑ p : Fin d, (B.colorInd p (x p) r - B.colorInd p (y p) r) =
          ∑ p ∈ L, (B.colorInd p (x p) r - B.colorInd p (y p) r) := by
        symm
        refine Finset.sum_subset (Finset.subset_univ L) ?_
        intro p _ hpL
        have heq : x p = y p := by
          by_contra h; exact hpL (Finset.mem_filter.mpr ⟨Finset.mem_univ p, h⟩)
        simp [heq]
      rw [hsub, Finset.sum_sub_distrib, ← Finset.sum_attach L, ← Finset.sum_attach L] at hz
      linarith
    have hsc' : SignatureClosure S' (L, L) :=
      hBdec L L (fun p _ => x p) (fun p _ => y p)
        (fun p hp _ => (Finset.mem_filter.mp hp).2) hsumL
    exact hclosed L hLne (signatureClosure_mono hS'_sub hsc')
  · -- No disjoint-mask partial relation
    intro M N hdisj hpar
    rcases hpar with ⟨f, g, hne, hdiff, hsum⟩
    have hsc' : SignatureClosure S' (M, N) := hBdec M N f g hdiff hsum
    have hsc_sym : SignatureClosure S' (N, M) := signatureClosure_symm hS'_sym hsc'
    have hsc_both : SignatureClosure S' (M ∪ N, N ∪ M) :=
      signatureClosure_union hsc' hsc_sym hdisj hdisj.symm
    rw [Finset.union_comm N M] at hsc_both
    have hMN_ne : (M ∪ N).Nonempty := by
      rcases hne with ⟨p, hp⟩ | ⟨p, hp⟩
      · exact ⟨p, Finset.mem_union_left N hp⟩
      · exact ⟨p, Finset.mem_union_right M hp⟩
    exact hclosed (M ∪ N) hMN_ne (signatureClosure_mono hS'_sub hsc_both)

theorem seed_plus_library_resolves {d m : ℕ} {a₀ : Fin d → ℕ} {q₀ : ℕ} (B₀ : Board d a₀ q₀)
    {a : Fin m → Fin d → ℕ} {q : Fin m → ℕ}
    (Bs : ∀ k : Fin m, Board d (a k) (q k))
    (S : Set (Finset (Fin d) × Finset (Fin d)))
    (hB₀fp : B₀.FullPalette) (_hB₀res : B₀.Resolves)
    (hBs : ∀ k, (Bs k).FullPalette ∧ (Bs k).Resolves ∧ (Bs k).SignatureSet ⊆ S)
    (hclosed : ∀ L : Finset (Fin d), L.Nonempty → ¬ SignatureClosure S (L, L))
    (hcompat : ∀ I J L R : Finset (Fin d),
      B₀.HasPartialRel I J → SignatureClosure S (L, R) →
      Disjoint I L → Disjoint J R → I ∪ L ≠ J ∪ R) :
    ∃ B : Board d (fun p => a₀ p + ∑ k : Fin m, a k p) (q₀ + ∑ k : Fin m, q k),
      B.FullPalette ∧ B.Resolves := by
  classical
  obtain ⟨Blib, hBlib_fp, hBlib_dec⟩ := exists_disjointUnion_board Bs
  have hBlib_fp' : Blib.FullPalette := hBlib_fp (fun k => (hBs k).1)
  let Qlib : ℕ := ∑ k : Fin m, q k
  let Alib : Fin d → ℕ := fun p => ∑ k : Fin m, a k p
  have hcardRow : Fintype.card (Fin q₀ ⊕ Fin Qlib) = q₀ + Qlib := by simp
  let eRow : (Fin q₀ ⊕ Fin Qlib) ≃ Fin (q₀ + Qlib) := Fintype.equivFinOfCardEq hcardRow
  have hcardCol : ∀ p : Fin d, Fintype.card (Fin (a₀ p) ⊕ Fin (Alib p)) = a₀ p + Alib p := by
    intro p; simp
  let eCol : ∀ p : Fin d, (Fin (a₀ p) ⊕ Fin (Alib p)) ≃ Fin (a₀ p + Alib p) :=
    fun p => Fintype.equivFinOfCardEq (hcardCol p)
  let B : Board d (fun p => a₀ p + Alib p) (q₀ + Qlib) :=
    fun r p => match eRow.symm r with
      | Sum.inl r₀ => eCol p (Sum.inl (B₀ r₀ p))
      | Sum.inr r₁ => eCol p (Sum.inr (Blib r₁ p))
  refine ⟨B, ?_, ?_⟩
  · -- FullPalette
    intro p c
    rcases hc : (eCol p).symm c with c₀ | c₁
    · obtain ⟨r₀, hr₀⟩ := hB₀fp p c₀
      have hBr : B₀ r₀ p = c₀ := (Finset.mem_filter.mp hr₀).2
      refine ⟨eRow (Sum.inl r₀), ?_⟩
      simp only [Board.colorClass, Finset.mem_filter, Finset.mem_univ, true_and, B,
        Equiv.symm_apply_apply, hBr]
      rw [← hc, Equiv.apply_symm_apply]
    · obtain ⟨r₁, hr₁⟩ := hBlib_fp' p c₁
      have hBr : Blib r₁ p = c₁ := (Finset.mem_filter.mp hr₁).2
      refine ⟨eRow (Sum.inr r₁), ?_⟩
      simp only [Board.colorClass, Finset.mem_filter, Finset.mem_univ, true_and, B,
        Equiv.symm_apply_apply, hBr]
      rw [← hc, Equiv.apply_symm_apply]
  · -- Resolves
    intro x y hxy
    by_contra hne
    let U : Finset (Fin d) := Finset.univ.filter (fun p : Fin d => x p ≠ y p)
    have hUne : U.Nonempty := by
      have : ∃ p, x p ≠ y p := by
        by_contra hall; push Not at hall; exact hne (funext hall)
      rcases this with ⟨p, hp⟩
      exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, hp⟩⟩
    let I : Finset (Fin d) := U.filter (fun p => ((eCol p).symm (x p)).isLeft)
    let L : Finset (Fin d) := U.filter (fun p => ((eCol p).symm (x p)).isRight)
    let J : Finset (Fin d) := U.filter (fun p => ((eCol p).symm (y p)).isLeft)
    let R : Finset (Fin d) := U.filter (fun p => ((eCol p).symm (y p)).isRight)
    have hdisjIL : Disjoint I L := by
      rw [Finset.disjoint_left]
      intro p h1 h2
      simp only [I, L, Finset.mem_filter] at h1 h2
      cases h : (eCol p).symm (x p) <;> simp [h] at h1 h2
    have hdisjJR : Disjoint J R := by
      rw [Finset.disjoint_left]
      intro p h1 h2
      simp only [J, R, Finset.mem_filter] at h1 h2
      cases h : (eCol p).symm (y p) <;> simp [h] at h1 h2
    have hIL_U : I ∪ L = U := by
      ext p
      simp only [I, L, Finset.mem_union, Finset.mem_filter]
      cases _ : (eCol p).symm (x p) <;> simp
    have hJR_U : J ∪ R = U := by
      ext p
      simp only [J, R, Finset.mem_union, Finset.mem_filter]
      cases _ : (eCol p).symm (y p) <;> simp
    -- Extract `f₀, g₀` on `I, J` and `f₁, g₁` on `L, R`.
    let f₀ : ∀ p : Fin d, p ∈ I → Fin (a₀ p) := fun p hp =>
      match h : (eCol p).symm (x p) with
      | Sum.inl c => c
      | Sum.inr _ => False.elim (by
          have hl := (Finset.mem_filter.mp hp).2
          rw [h] at hl; simp at hl)
    let g₀ : ∀ p : Fin d, p ∈ J → Fin (a₀ p) := fun p hp =>
      match h : (eCol p).symm (y p) with
      | Sum.inl c => c
      | Sum.inr _ => False.elim (by
          have hl := (Finset.mem_filter.mp hp).2
          rw [h] at hl; simp at hl)
    let f₁ : ∀ p : Fin d, p ∈ L → Fin (Alib p) := fun p hp =>
      match h : (eCol p).symm (x p) with
      | Sum.inr c => c
      | Sum.inl _ => False.elim (by
          have hr := (Finset.mem_filter.mp hp).2
          rw [h] at hr; simp at hr)
    let g₁ : ∀ p : Fin d, p ∈ R → Fin (Alib p) := fun p hp =>
      match h : (eCol p).symm (y p) with
      | Sum.inr c => c
      | Sum.inl _ => False.elim (by
          have hr := (Finset.mem_filter.mp hp).2
          rw [h] at hr; simp at hr)
    have hf₀_eq : ∀ p (hp : p ∈ I), (eCol p).symm (x p) = Sum.inl (f₀ p hp) := by
      intro p hp
      dsimp only [f₀]
      split
      · rename_i c h; exact h
      · rename_i c h; exact False.elim (by have hl := (Finset.mem_filter.mp hp).2; rw [h] at hl; simp at hl)
    have hg₀_eq : ∀ p (hp : p ∈ J), (eCol p).symm (y p) = Sum.inl (g₀ p hp) := by
      intro p hp
      dsimp only [g₀]
      split
      · rename_i c h; exact h
      · rename_i c h; exact False.elim (by have hl := (Finset.mem_filter.mp hp).2; rw [h] at hl; simp at hl)
    have hf₁_eq : ∀ p (hp : p ∈ L), (eCol p).symm (x p) = Sum.inr (f₁ p hp) := by
      intro p hp
      dsimp only [f₁]
      split
      · rename_i c h; exact h
      · rename_i c h; exact False.elim (by have hr := (Finset.mem_filter.mp hp).2; rw [h] at hr; simp at hr)
    have hg₁_eq : ∀ p (hp : p ∈ R), (eCol p).symm (y p) = Sum.inr (g₁ p hp) := by
      intro p hp
      dsimp only [g₁]
      split
      · rename_i c h; exact h
      · rename_i c h; exact False.elim (by have hr := (Finset.mem_filter.mp hp).2; rw [h] at hr; simp at hr)
    -- Row sum equality on `B₀` rows (`r = eRow (Sum.inl r₀)`).
    have hsum₀ : ∀ r₀ : Fin q₀,
        (∑ p ∈ I.attach, B₀.colorInd p.1 (f₀ p.1 p.2) r₀) =
        (∑ p ∈ J.attach, B₀.colorInd p.1 (g₀ p.1 p.2) r₀) := by
      intro r₀
      have hz : ∑ p ∈ U, (B.colorInd p (x p) (eRow (Sum.inl r₀)) -
          B.colorInd p (y p) (eRow (Sum.inl r₀))) = 0 := by
        have htot : ∑ p : Fin d, (B.colorInd p (x p) (eRow (Sum.inl r₀)) -
            B.colorInd p (y p) (eRow (Sum.inl r₀))) = 0 := by
          rw [Finset.sum_sub_distrib, ← B.agreements_eq_sum_colorInd,
            ← B.agreements_eq_sum_colorInd, hxy (eRow (Sum.inl r₀)), sub_self]
        rw [← htot]
        refine Finset.sum_subset (Finset.subset_univ U) ?_
        intro p _ hpU
        have heq : x p = y p := by
          by_contra h; exact hpU (Finset.mem_filter.mpr ⟨Finset.mem_univ p, h⟩)
        simp [heq]
      rw [Finset.sum_sub_distrib] at hz
      have hX : ∑ p ∈ U, B.colorInd p (x p) (eRow (Sum.inl r₀)) =
          ∑ p ∈ I.attach, B₀.colorInd p.1 (f₀ p.1 p.2) r₀ := by
        rw [← hIL_U, Finset.sum_union hdisjIL]
        have hL0 : ∑ p ∈ L, B.colorInd p (x p) (eRow (Sum.inl r₀)) = 0 := by
          refine Finset.sum_eq_zero ?_
          intro p hpL
          unfold Board.colorInd B
          have hne' : eCol p (Sum.inl (B₀ r₀ p)) ≠ x p := by
            intro h
            have hs := congrArg (eCol p).symm h
            rw [Equiv.symm_apply_apply, hf₁_eq p hpL] at hs
            exact Sum.inl_ne_inr hs
          simp [Equiv.symm_apply_apply, hne']
        rw [hL0, add_zero, ← Finset.sum_attach I]
        refine Finset.sum_congr rfl ?_
        intro p _
        unfold Board.colorInd B
        have hiff : eCol p (Sum.inl (B₀ r₀ p.1)) = x p.1 ↔ B₀ r₀ p.1 = f₀ p.1 p.2 := by
          constructor
          · intro h
            have hs := congrArg (eCol p.1).symm h
            rw [Equiv.symm_apply_apply, hf₀_eq p.1 p.2] at hs
            exact Sum.inl.inj hs
          · intro h
            apply (eCol p.1).symm.injective
            rw [Equiv.symm_apply_apply, hf₀_eq p.1 p.2, h]
        simp [Equiv.symm_apply_apply, hiff]
      have hY : ∑ p ∈ U, B.colorInd p (y p) (eRow (Sum.inl r₀)) =
          ∑ p ∈ J.attach, B₀.colorInd p.1 (g₀ p.1 p.2) r₀ := by
        rw [← hJR_U, Finset.sum_union hdisjJR]
        have hR0 : ∑ p ∈ R, B.colorInd p (y p) (eRow (Sum.inl r₀)) = 0 := by
          refine Finset.sum_eq_zero ?_
          intro p hpR
          unfold Board.colorInd B
          have hne' : eCol p (Sum.inl (B₀ r₀ p)) ≠ y p := by
            intro h
            have hs := congrArg (eCol p).symm h
            rw [Equiv.symm_apply_apply, hg₁_eq p hpR] at hs
            exact Sum.inl_ne_inr hs
          simp [Equiv.symm_apply_apply, hne']
        rw [hR0, add_zero, ← Finset.sum_attach J]
        refine Finset.sum_congr rfl ?_
        intro p _
        unfold Board.colorInd B
        have hiff : eCol p (Sum.inl (B₀ r₀ p.1)) = y p.1 ↔ B₀ r₀ p.1 = g₀ p.1 p.2 := by
          constructor
          · intro h
            have hs := congrArg (eCol p.1).symm h
            rw [Equiv.symm_apply_apply, hg₀_eq p.1 p.2] at hs
            exact Sum.inl.inj hs
          · intro h
            apply (eCol p.1).symm.injective
            rw [Equiv.symm_apply_apply, hg₀_eq p.1 p.2, h]
        simp [Equiv.symm_apply_apply, hiff]
      linarith
    -- Row sum equality on `Blib` rows (`r = eRow (Sum.inr r₁)`).
    have hsum₁ : ∀ r₁ : Fin Qlib,
        (∑ p ∈ L.attach, Blib.colorInd p.1 (f₁ p.1 p.2) r₁) =
        (∑ p ∈ R.attach, Blib.colorInd p.1 (g₁ p.1 p.2) r₁) := by
      intro r₁
      have hz : ∑ p ∈ U, (B.colorInd p (x p) (eRow (Sum.inr r₁)) -
          B.colorInd p (y p) (eRow (Sum.inr r₁))) = 0 := by
        have htot : ∑ p : Fin d, (B.colorInd p (x p) (eRow (Sum.inr r₁)) -
            B.colorInd p (y p) (eRow (Sum.inr r₁))) = 0 := by
          rw [Finset.sum_sub_distrib, ← B.agreements_eq_sum_colorInd,
            ← B.agreements_eq_sum_colorInd, hxy (eRow (Sum.inr r₁)), sub_self]
        rw [← htot]
        refine Finset.sum_subset (Finset.subset_univ U) ?_
        intro p _ hpU
        have heq : x p = y p := by
          by_contra h; exact hpU (Finset.mem_filter.mpr ⟨Finset.mem_univ p, h⟩)
        simp [heq]
      rw [Finset.sum_sub_distrib] at hz
      have hX : ∑ p ∈ U, B.colorInd p (x p) (eRow (Sum.inr r₁)) =
          ∑ p ∈ L.attach, Blib.colorInd p.1 (f₁ p.1 p.2) r₁ := by
        rw [← hIL_U, Finset.sum_union hdisjIL]
        have hI0 : ∑ p ∈ I, B.colorInd p (x p) (eRow (Sum.inr r₁)) = 0 := by
          refine Finset.sum_eq_zero ?_
          intro p hpI
          unfold Board.colorInd B
          have hne' : eCol p (Sum.inr (Blib r₁ p)) ≠ x p := by
            intro h
            have hs := congrArg (eCol p).symm h
            rw [Equiv.symm_apply_apply, hf₀_eq p hpI] at hs
            exact Sum.inr_ne_inl hs
          simp [Equiv.symm_apply_apply, hne']
        rw [hI0, zero_add, ← Finset.sum_attach L]
        refine Finset.sum_congr rfl ?_
        intro p _
        unfold Board.colorInd B
        have hiff : eCol p (Sum.inr (Blib r₁ p.1)) = x p.1 ↔ Blib r₁ p.1 = f₁ p.1 p.2 := by
          constructor
          · intro h
            have hs := congrArg (eCol p.1).symm h
            rw [Equiv.symm_apply_apply, hf₁_eq p.1 p.2] at hs
            exact Sum.inr.inj hs
          · intro h
            apply (eCol p.1).symm.injective
            rw [Equiv.symm_apply_apply, hf₁_eq p.1 p.2, h]
        simp [Equiv.symm_apply_apply, hiff]
      have hY : ∑ p ∈ U, B.colorInd p (y p) (eRow (Sum.inr r₁)) =
          ∑ p ∈ R.attach, Blib.colorInd p.1 (g₁ p.1 p.2) r₁ := by
        rw [← hJR_U, Finset.sum_union hdisjJR]
        have hJ0 : ∑ p ∈ J, B.colorInd p (y p) (eRow (Sum.inr r₁)) = 0 := by
          refine Finset.sum_eq_zero ?_
          intro p hpJ
          unfold Board.colorInd B
          have hne' : eCol p (Sum.inr (Blib r₁ p)) ≠ y p := by
            intro h
            have hs := congrArg (eCol p).symm h
            rw [Equiv.symm_apply_apply, hg₀_eq p hpJ] at hs
            exact Sum.inr_ne_inl hs
          simp [Equiv.symm_apply_apply, hne']
        rw [hJ0, zero_add, ← Finset.sum_attach R]
        refine Finset.sum_congr rfl ?_
        intro p _
        unfold Board.colorInd B
        have hiff : eCol p (Sum.inr (Blib r₁ p.1)) = y p.1 ↔ Blib r₁ p.1 = g₁ p.1 p.2 := by
          constructor
          · intro h
            have hs := congrArg (eCol p.1).symm h
            rw [Equiv.symm_apply_apply, hg₁_eq p.1 p.2] at hs
            exact Sum.inr.inj hs
          · intro h
            apply (eCol p.1).symm.injective
            rw [Equiv.symm_apply_apply, hg₁_eq p.1 p.2, h]
        simp [Equiv.symm_apply_apply, hiff]
      linarith
    -- Apply library block decomposition to `(L, R)`.
    have hdiff₁ : ∀ p (hpL : p ∈ L) (hpR : p ∈ R), f₁ p hpL ≠ g₁ p hpR := by
      intro p hpL hpR heq
      have hpU : p ∈ U := (Finset.mem_filter.mp hpL).1
      apply (Finset.mem_filter.mp hpU).2
      apply (eCol p).symm.injective
      rw [hf₁_eq p hpL, hg₁_eq p hpR, heq]
    have hsc : SignatureClosure S (L, R) :=
      signatureClosure_mono (by rintro mn ⟨k, hk⟩; exact (hBs k).2.2 hk)
        (hBlib_dec L R f₁ g₁ hdiff₁ hsum₁)
    by_cases hIJ : I.Nonempty ∨ J.Nonempty
    · have hB₀_rel : B₀.HasPartialRel I J := by
        refine ⟨f₀, g₀, hIJ, ?_, hsum₀⟩
        intro p hpI hpJ heq
        have hpU : p ∈ U := (Finset.mem_filter.mp hpI).1
        apply (Finset.mem_filter.mp hpU).2
        apply (eCol p).symm.injective
        rw [hf₀_eq p hpI, hg₀_eq p hpJ, heq]
      exact hcompat I J L R hB₀_rel hsc hdisjIL hdisjJR (hIL_U.trans hJR_U.symm)
    · push Not at hIJ
      have hLU : L = U := by simpa [hIJ.1] using hIL_U
      have hRU : R = U := by simpa [hIJ.2] using hJR_U
      rw [hLU, hRU] at hsc
      exact hclosed U hUne hsc

/-! ## Lemma 2.3: Diagonal limit existence and repeatable bounds -/

/-- Any positive number `k` of disjoint copies of a repeatable board resolves. -/
theorem repeatCopies_resolves {d : ℕ} {a : Fin d → ℕ} {q k : ℕ}
    (B : Board d a q) (hB : B.IsRepeatable) (_hk : 0 < k) :
    ∃ B' : Board d (fun p => k * a p) (k * q), B'.Resolves := by
  classical
  let eRow : Fin k × Fin q ≃ Fin (k * q) := finProdFinEquiv
  let eCol : ∀ p : Fin d, Fin k × Fin (a p) ≃ Fin (k * a p) := fun _ => finProdFinEquiv
  let B' : Board d (fun p => k * a p) (k * q) :=
    fun r p =>
      let jr := eRow.symm r
      eCol p (jr.1, B jr.2 p)
  refine ⟨B', ?_⟩
  intro x y hxy
  -- Split each secret coordinate into copy index `Fin k` and base color `Fin (a p)`.
  let idxX : Fin d → Fin k := fun p => ((eCol p).symm (x p)).1
  let colX : HammingVertex d a := fun p => ((eCol p).symm (x p)).2
  let idxY : Fin d → Fin k := fun p => ((eCol p).symm (y p)).1
  let colY : HammingVertex d a := fun p => ((eCol p).symm (y p)).2
  -- Helper: indicator of `B'` at `(j, r₀)`.
  have hind : ∀ (z : HammingVertex d (fun p => k * a p)) (p : Fin d) (j : Fin k) (r₀ : Fin q),
      B'.colorInd p (z p) (eRow (j, r₀)) =
        if ((eCol p).symm (z p)).1 = j then B.colorInd p ((eCol p).symm (z p)).2 r₀ else 0 := by
    intro z p j r₀
    unfold Board.colorInd B'
    simp only [Equiv.symm_apply_apply]
    have hiff : eCol p (j, B r₀ p) = z p ↔
        ((eCol p).symm (z p)).1 = j ∧ B r₀ p = ((eCol p).symm (z p)).2 := by
      constructor
      · intro h
        have hs := congrArg (eCol p).symm h
        simp only [Equiv.symm_apply_apply] at hs
        have h1 := congrArg Prod.fst hs
        have h2 := congrArg Prod.snd hs
        exact ⟨h1.symm, h2⟩
      · rintro ⟨h1, h2⟩
        apply (eCol p).symm.injective
        simp only [Equiv.symm_apply_apply]
        exact Prod.ext h1.symm h2
    by_cases hj : ((eCol p).symm (z p)).1 = j
    · simp [hj, hiff]
    · simp [hj, hiff]
  -- Step 1: Sum responses over copies `j : Fin k` to deduce `colX = colY`.
  have hcol : colX = colY := by
    apply resolves_of_agreements_int_eq hB.1
    intro r₀
    have hsum_j :
        ∑ j : Fin k, (B'.agreements x (eRow (j, r₀)) : ℤ) =
        ∑ j : Fin k, (B'.agreements y (eRow (j, r₀)) : ℤ) :=
      Finset.sum_congr rfl (fun j _ => congrArg Nat.cast (hxy (eRow (j, r₀))))
    have hX : ∑ j : Fin k, (B'.agreements x (eRow (j, r₀)) : ℤ) =
        ∑ p : Fin d, B.colorInd p (colX p) r₀ := by
      simp_rw [B'.agreements_eq_sum_colorInd, hind]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl ?_
      intro p _
      rw [Finset.sum_eq_single (idxX p)]
      · simp [idxX, colX]
      · intro j _ hj; simp [idxX, Ne.symm hj]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    have hY : ∑ j : Fin k, (B'.agreements y (eRow (j, r₀)) : ℤ) =
        ∑ p : Fin d, B.colorInd p (colY p) r₀ := by
      simp_rw [B'.agreements_eq_sum_colorInd, hind]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl ?_
      intro p _
      rw [Finset.sum_eq_single (idxY p)]
      · simp [idxY, colY]
      · intro j _ hj; simp [idxY, Ne.symm hj]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    rw [← hX, ← hY]
    exact hsum_j
  -- Step 2: If `idxX ≠ idxY`, restrict to one copy to get a disjoint-mask partial relation.
  have hidx : idxX = idxY := by
    by_contra hne
    have : ∃ p₀, idxX p₀ ≠ idxY p₀ := by
      by_contra hall; push Not at hall; exact hne (funext hall)
    rcases this with ⟨p₀, hp₀⟩
    let j₀ : Fin k := idxX p₀
    let M : Finset (Fin d) := Finset.univ.filter (fun p => idxX p = j₀ ∧ idxY p ≠ j₀)
    let N : Finset (Fin d) := Finset.univ.filter (fun p => idxY p = j₀ ∧ idxX p ≠ j₀)
    have hdisj : Disjoint M N := by
      rw [Finset.disjoint_left]
      intro p h1 h2
      exact (Finset.mem_filter.mp h1).2.2 (Finset.mem_filter.mp h2).2.1
    have hMne : M.Nonempty := ⟨p₀, Finset.mem_filter.mpr ⟨Finset.mem_univ p₀, rfl, hp₀.symm⟩⟩
    apply hB.2 M N hdisj
    refine ⟨fun p _ => colX p, fun p _ => colY p, Or.inl hMne,
      fun p hpM hpN => False.elim (Finset.disjoint_left.mp hdisj hpM hpN), ?_⟩
    intro r₀
    have hz : ∑ p : Fin d, (B'.colorInd p (x p) (eRow (j₀, r₀)) -
        B'.colorInd p (y p) (eRow (j₀, r₀))) = 0 := by
      rw [Finset.sum_sub_distrib, ← B'.agreements_eq_sum_colorInd,
        ← B'.agreements_eq_sum_colorInd, hxy (eRow (j₀, r₀)), sub_self]
    have hsub :
        ∑ p : Fin d, (B'.colorInd p (x p) (eRow (j₀, r₀)) -
          B'.colorInd p (y p) (eRow (j₀, r₀))) =
        ∑ p ∈ M ∪ N, (B'.colorInd p (x p) (eRow (j₀, r₀)) -
          B'.colorInd p (y p) (eRow (j₀, r₀))) := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) ?_
      intro p _ hpMN
      rw [hind x p j₀ r₀, hind y p j₀ r₀]
      change (if idxX p = j₀ then B.colorInd p (colX p) r₀ else 0) -
        (if idxY p = j₀ then B.colorInd p (colY p) r₀ else 0) = 0
      by_cases hx : idxX p = j₀ <;> by_cases hy : idxY p = j₀
      · rw [hcol]; simp [hx, hy]
      · exfalso; exact hpMN (Finset.mem_union_left N
          (Finset.mem_filter.mpr ⟨Finset.mem_univ p, hx, hy⟩))
      · exfalso; exact hpMN (Finset.mem_union_right M
          (Finset.mem_filter.mpr ⟨Finset.mem_univ p, hy, hx⟩))
      · simp [hx, hy]
    rw [hsub, Finset.sum_union hdisj] at hz
    have hMsum :
        ∑ p ∈ M, (B'.colorInd p (x p) (eRow (j₀, r₀)) -
          B'.colorInd p (y p) (eRow (j₀, r₀))) =
        ∑ p ∈ M.attach, B.colorInd p.1 (colX p.1) r₀ := by
      rw [← Finset.sum_attach M]
      refine Finset.sum_congr rfl ?_
      intro p _
      have hm := (Finset.mem_filter.mp p.2).2
      rw [hind x p.1 j₀ r₀, hind y p.1 j₀ r₀]
      change (if idxX p.1 = j₀ then B.colorInd p.1 (colX p.1) r₀ else 0) -
        (if idxY p.1 = j₀ then B.colorInd p.1 (colY p.1) r₀ else 0) = _
      simp [hm.1, hm.2]
    have hNsum :
        ∑ p ∈ N, (B'.colorInd p (x p) (eRow (j₀, r₀)) -
          B'.colorInd p (y p) (eRow (j₀, r₀))) =
        - ∑ p ∈ N.attach, B.colorInd p.1 (colY p.1) r₀ := by
      rw [← Finset.sum_neg_distrib, ← Finset.sum_attach N]
      refine Finset.sum_congr rfl ?_
      intro p _
      have hn := (Finset.mem_filter.mp p.2).2
      rw [hind x p.1 j₀ r₀, hind y p.1 j₀ r₀]
      change (if idxX p.1 = j₀ then B.colorInd p.1 (colX p.1) r₀ else 0) -
        (if idxY p.1 = j₀ then B.colorInd p.1 (colY p.1) r₀ else 0) = _
      simp [hn.1, hn.2]
    rw [hMsum, hNsum] at hz
    linarith
  -- Conclude `x = y`.
  ext p
  have heq : (eCol p).symm (x p) = (eCol p).symm (y p) :=
    Prod.ext (congrFun hidx p) (congrFun hcol p)
  exact congrArg Fin.val ((eCol p).symm.injective heq)

/-- Quantitative upper bound on `Hdim d n` from any repeatable diagonal board on `a ≥ 2`. -/
private theorem Hdim_le_of_repeatable {d a q : ℕ}
    (ha : 2 ≤ a) (B : Board d (fun _ => a) q) (hB : B.IsRepeatable)
    {n : ℕ} (hn : 1 ≤ n) :
    (Hdim d n : ℝ) ≤ (q : ℝ) / (a : ℝ) * (n : ℝ) + ((q + 1 + d : ℕ) : ℝ) := by
  let k : ℕ := (n + a - 1) / a
  have hk_pos : 0 < k := by
    have : a ≤ n + a - 1 := by omega
    exact Nat.div_pos this (by omega)
  have hle_ka : n ≤ k * a := by
    have hmod := Nat.div_add_mod (n + a - 1) a
    have hlt : (n + a - 1) % a < a := Nat.mod_lt _ (by omega)
    dsimp only [k]
    rw [Nat.mul_comm] at hmod
    omega
  have hka_le : k * a ≤ n + a - 1 := by
    dsimp only [k]
    exact Nat.div_mul_le_self (n + a - 1) a
  obtain ⟨B', hB'⟩ := repeatCopies_resolves B hB hk_pos
  have hca := change_alphabets (c := fun _ : Fin d => k * a) (a := fun _ : Fin d => n)
    (fun _ => by nlinarith) (fun _ => hn) ⟨B', hB'⟩
  have hg : ∑ _p : Fin d, guardCost (k * a) n ≤ d := by
    calc
      ∑ _p : Fin d, guardCost (k * a) n ≤ ∑ _p : Fin d, 1 := by
        refine Finset.sum_le_sum ?_
        intro _ _
        unfold guardCost
        split_ifs <;> omega
      _ = d := by simp
  have hnat : Hdim d n ≤ k * q + 1 + d := by
    have hif : (if k * q = 0 then 1 else 0) ≤ 1 := by split_ifs <;> omega
    change D d (fun _ => n) ≤ k * q + 1 + d
    omega
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 0 < a)
  have hk_real : (k : ℝ) ≤ (n : ℝ) / (a : ℝ) + 1 := by
    have hka' : (k : ℝ) * (a : ℝ) ≤ (n : ℝ) + (a : ℝ) := by
      exact_mod_cast (show k * a ≤ n + a by omega)
    have hrw : (n : ℝ) / (a : ℝ) + 1 = ((n : ℝ) + (a : ℝ)) / (a : ℝ) := by
      field_simp [ne_of_gt ha_pos]
    rw [hrw, le_div_iff₀ ha_pos]
    exact hka'
  calc
    (Hdim d n : ℝ) ≤ ((k * q + 1 + d : ℕ) : ℝ) := by exact_mod_cast hnat
    _ = (k : ℝ) * (q : ℝ) + ((1 + d : ℕ) : ℝ) := by push_cast; ring
    _ ≤ ((n : ℝ) / (a : ℝ) + 1) * (q : ℝ) + ((1 + d : ℕ) : ℝ) := by
      gcongr
    _ = (q : ℝ) / (a : ℝ) * (n : ℝ) + ((q + 1 + d : ℕ) : ℝ) := by push_cast; ring

/-- Sequential diagonal convergence implies real-scaled `HasDiagLimit`. -/
private theorem hasDiagLimit_of_seq {d : ℕ} {L : ℝ}
    (hseq : Tendsto (fun a : ℕ => (Hdim d a : ℝ) / (a : ℝ)) atTop (nhds L)) :
    HasDiagLimit d L := by
  refine ⟨?_, hseq⟩
  unfold HasRayLimit
  have hfl : Tendsto (fun t : ℝ => ⌊t⌋₊) atTop atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro N
    exact ⟨(N : ℝ), fun t ht => Nat.le_floor ht⟩
  have hupper : Tendsto (fun t : ℝ => (Hdim d ⌊t⌋₊ : ℝ) / (⌊t⌋₊ : ℝ)) atTop (nhds L) :=
    hseq.comp hfl
  have hratio : Tendsto (fun n : ℕ => (n : ℝ) / ((n : ℝ) + 1)) atTop (nhds 1) := by
    have h1 : Tendsto (fun n : ℕ => 1 - 1 / ((n : ℝ) + 1)) atTop (nhds (1 - 0)) := by
      refine tendsto_const_nhds.sub ?_
      exact tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    rw [sub_zero] at h1
    refine h1.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n _
    have hpos : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hpos]
    ring
  have hlower : Tendsto (fun t : ℝ => (Hdim d ⌊t⌋₊ : ℝ) / ((⌊t⌋₊ : ℝ) + 1)) atTop (nhds L) := by
    have hmul : Tendsto (fun n : ℕ => ((Hdim d n : ℝ) / (n : ℝ)) * ((n : ℝ) / ((n : ℝ) + 1)))
        atTop (nhds (L * 1)) := hseq.mul hratio
    rw [mul_one] at hmul
    have hcongr : Tendsto (fun n : ℕ => (Hdim d n : ℝ) / ((n : ℝ) + 1)) atTop (nhds L) := by
      refine hmul.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
      field_simp [hn0]
    exact hcongr.comp hfl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower hupper ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with t ht
    have hfl1 : 1 ≤ ⌊t⌋₊ := Nat.le_floor (by simpa using ht)
    have hmax : (fun _ : Fin d => max 1 ⌊t * (1 : ℝ)⌋₊) = (fun _ : Fin d => ⌊t⌋₊) := by
      ext _; simp [max_eq_right hfl1]
    rw [hmax]
    change (Hdim d ⌊t⌋₊ : ℝ) / ((⌊t⌋₊ : ℝ) + 1) ≤ (Hdim d ⌊t⌋₊ : ℝ) / t
    have hlt : t < (⌊t⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one t
    have ht0 : (0 : ℝ) < t := lt_of_lt_of_le zero_lt_one ht
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) ht0 (le_of_lt hlt)
  · filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with t ht
    have hfl1 : 1 ≤ ⌊t⌋₊ := Nat.le_floor (by simpa using ht)
    have hmax : (fun _ : Fin d => max 1 ⌊t * (1 : ℝ)⌋₊) = (fun _ : Fin d => ⌊t⌋₊) := by
      ext _; simp [max_eq_right hfl1]
    rw [hmax]
    change (Hdim d ⌊t⌋₊ : ℝ) / t ≤ (Hdim d ⌊t⌋₊ : ℝ) / (⌊t⌋₊ : ℝ)
    have hle : (⌊t⌋₊ : ℝ) ≤ t := Nat.floor_le (le_trans zero_le_one ht)
    have hfl0 : (0 : ℝ) < (⌊t⌋₊ : ℝ) := by exact_mod_cast (by omega : 0 < ⌊t⌋₊)
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hfl0 hle

theorem diag_limit_exists (d : ℕ) (_hd : 2 ≤ d) :
    ∃ L : ℝ, HasDiagLimit d L := by
  let S : Set ℝ := {x : ℝ | ∃ (a q : ℕ) (_B : Board d (fun _ => a) q),
    2 ≤ a ∧ _B.IsRepeatable ∧ x = (q : ℝ) / (a : ℝ)}
  have hSne : S.Nonempty := by
    obtain ⟨B0, hB0⟩ := exists_board_card_eq_D d (fun _ => 2)
    obtain ⟨q', _, B', hB'⟩ := augment_repeatable (d := d) (a := fun _ => 2)
      (fun _ => le_rfl) ⟨B0, hB0⟩
    exact ⟨(q' : ℝ) / (2 : ℝ), 2, q', B', le_rfl, hB', rfl⟩
  have hSbdd : BddBelow S := by
    refine ⟨0, ?_⟩
    rintro _ ⟨a, q, _, _, _, rfl⟩
    positivity
  let L : ℝ := sInf S
  refine ⟨L, hasDiagLimit_of_seq ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  -- Upper witness from definition of `sInf`.
  have hlt : L < L + ε / 2 := by linarith
  obtain ⟨x, hxS, hxlt⟩ := exists_lt_of_csInf_lt hSne hlt
  rcases hxS with ⟨a₀, q₀, B₀, ha₀, hB₀, rfl⟩
  -- Choose `N` large enough for both upper error `(q₀ + 1 + d) / n < ε / 2` and lower error `gamma d / n < ε`.
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt (((q₀ + 1 + d : ℕ) : ℝ) / (ε / 2))
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt ((gamma d : ℝ) / ε)
  refine ⟨max 2 (max N₁ N₂), fun n hn => ?_⟩
  have hn2 : 2 ≤ n := le_trans (le_max_left _ _) hn
  have hn1 : 1 ≤ n := by omega
  have hnN1 : N₁ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hnN2 : N₂ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  -- Upper bound on `Hdim d n / n`.
  have hub : (Hdim d n : ℝ) / (n : ℝ) < L + ε := by
    have hle := Hdim_le_of_repeatable ha₀ B₀ hB₀ hn1
    have hdiv : (Hdim d n : ℝ) / (n : ℝ) ≤
        (q₀ : ℝ) / (a₀ : ℝ) + ((q₀ + 1 + d : ℕ) : ℝ) / (n : ℝ) := by
      rw [div_le_iff₀ hn_pos]
      have : ((q₀ : ℝ) / (a₀ : ℝ) + ((q₀ + 1 + d : ℕ) : ℝ) / (n : ℝ)) * (n : ℝ) =
          (q₀ : ℝ) / (a₀ : ℝ) * (n : ℝ) + ((q₀ + 1 + d : ℕ) : ℝ) := by
        field_simp [ne_of_gt hn_pos]
      linarith
    have herr : ((q₀ + 1 + d : ℕ) : ℝ) / (n : ℝ) < ε / 2 := by
      rw [div_lt_iff₀ hn_pos]
      have hN1' : ((q₀ + 1 + d : ℕ) : ℝ) / (ε / 2) < (n : ℝ) :=
        lt_of_lt_of_le hN₁ (by exact_mod_cast hnN1)
      have hε2 : (0 : ℝ) < ε / 2 := by linarith
      rw [div_lt_iff₀ hε2] at hN1'
      linarith
    linarith
  -- Lower bound on `Hdim d n / n`.
  have hlb : L - ε < (Hdim d n : ℝ) / (n : ℝ) := by
    obtain ⟨Bn, hBn⟩ := exists_board_card_eq_D d (fun _ => n)
    obtain ⟨qn, hqn_le, Bn', hBn'⟩ := augment_repeatable (d := d) (a := fun _ => n)
      (fun _ => hn2) ⟨Bn, hBn⟩
    have hmem : (qn : ℝ) / (n : ℝ) ∈ S := ⟨n, qn, Bn', hn2, hBn', rfl⟩
    have hLle : L ≤ (qn : ℝ) / (n : ℝ) := csInf_le hSbdd hmem
    have hqn_real : (qn : ℝ) ≤ (Hdim d n : ℝ) + (gamma d : ℝ) := by
      change (qn : ℝ) ≤ (D d (fun _ => n) : ℝ) + (gamma d : ℝ)
      exact_mod_cast hqn_le
    have hqdiv : (qn : ℝ) / (n : ℝ) ≤ (Hdim d n : ℝ) / (n : ℝ) + (gamma d : ℝ) / (n : ℝ) := by
      rw [← add_div]
      exact div_le_div_of_nonneg_right hqn_real (le_of_lt hn_pos)
    have herr : (gamma d : ℝ) / (n : ℝ) < ε := by
      rw [div_lt_iff₀ hn_pos]
      have hN2' : (gamma d : ℝ) / ε < (n : ℝ) :=
        lt_of_lt_of_le hN₂ (by exact_mod_cast hnN2)
      rw [div_lt_iff₀ hε] at hN2'
      linarith
    linarith
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

theorem diag_limit_le_of_repeatable {d a q : ℕ} {L : ℝ}
    (_hd : 2 ≤ d) (ha : 2 ≤ a) (hL : HasDiagLimit d L)
    (hB : ∃ B : Board d (fun _ => a) q, B.IsRepeatable) :
    L ≤ (q : ℝ) / (a : ℝ) := by
  rcases hB with ⟨B, hB⟩
  have hlim : Tendsto (fun n : ℕ => (q : ℝ) / (a : ℝ) + ((q + 1 + d : ℕ) : ℝ) / (n : ℝ))
      atTop (nhds ((q : ℝ) / (a : ℝ))) := by
    have h0 : Tendsto (fun n : ℕ => ((q + 1 + d : ℕ) : ℝ) / (n : ℝ)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa using tendsto_const_nhds.add h0
  refine le_of_tendsto_of_tendsto hL.2 hlim ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hle := Hdim_le_of_repeatable ha B hB hn
  rw [div_le_iff₀ hn_pos]
  have : ((q : ℝ) / (a : ℝ) + ((q + 1 + d : ℕ) : ℝ) / (n : ℝ)) * (n : ℝ) =
      (q : ℝ) / (a : ℝ) * (n : ℝ) + ((q + 1 + d : ℕ) : ℝ) := by
    field_simp [ne_of_gt hn_pos]
  linarith

theorem diag_limit_ge_of_repeatable_lb {d : ℕ} {α L : ℝ}
    (_hd : 2 ≤ d) (hL : HasDiagLimit d L)
    (hlb : ∀ a : ℕ, 2 ≤ a → ∀ q : ℕ, ∀ B : Board d (fun _ => a) q, B.IsRepeatable →
      α * (a : ℝ) ≤ (q : ℝ)) :
    α ≤ L := by
  have hlim : Tendsto (fun n : ℕ => α - (gamma d : ℝ) / (n : ℝ)) atTop (nhds α) := by
    have h0 : Tendsto (fun n : ℕ => (gamma d : ℝ) / (n : ℝ)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa using tendsto_const_nhds.sub h0
  refine le_of_tendsto_of_tendsto hlim hL.2 ?_
  filter_upwards [Filter.eventually_ge_atTop 2] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  obtain ⟨Bn, hBn⟩ := exists_board_card_eq_D d (fun _ => n)
  obtain ⟨qn, hqn_le, Bn', hBn'⟩ := augment_repeatable (d := d) (a := fun _ => n)
    (fun _ => hn) ⟨Bn, hBn⟩
  have h1 : α * (n : ℝ) ≤ (qn : ℝ) := hlb n hn qn Bn' hBn'
  have h2 : (qn : ℝ) ≤ (Hdim d n : ℝ) + (gamma d : ℝ) := by
    change (qn : ℝ) ≤ (D d (fun _ => n) : ℝ) + (gamma d : ℝ)
    exact_mod_cast hqn_le
  rw [le_div_iff₀ hn_pos]
  have : (α - (gamma d : ℝ) / (n : ℝ)) * (n : ℝ) = α * (n : ℝ) - (gamma d : ℝ) := by
    field_simp [ne_of_gt hn_pos]
  linarith

end Hamming.Core
