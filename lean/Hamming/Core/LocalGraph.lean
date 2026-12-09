module

public import Hamming.Core.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Paths

@[expose] public section

/-!
# Doubleton Graph Structure, Bipartite Singleton Forest, and 3-Factor Projection Lower Bound

This submodule proves:
- `local_pair_owner_unique` (Lemma 3.1 part 1),
- `local_repeatable_structure` (Lemma 3.1 part 2),
- `bipartite_singleton_forest` (Section 3.3),
- `d3_projection_lower` (`P4 u v A - 3/2 ≤ D 3 ![u, v, A]`, self-contained via the forest edge bound).
-/

namespace Hamming.Core

open Hamming.SpecGate Hamming.Contracts SimpleGraph

/-! ## Helper lemmas for typed rows and doubleton edges -/

private theorem ne_of_isDoubletonEdge_isTyped {d : ℕ} {a : Fin d → ℕ} {q : ℕ}
    {B : Board d a q} {p i : Fin d} {z x : Fin q}
    (he : B.IsDoubletonEdge p z x) (hx : B.IsTyped i x) :
    p ≠ i := by
  intro hpi
  subst hpi
  have h1 : (B.colorClass p (B x p)).card = 1 := by
    have hmem : p ∈ B.singletonPegs x := by rw [hx]; exact Finset.mem_singleton_self p
    exact (Finset.mem_filter.mp hmem).2
  have h2 : (B.colorClass p (B x p)).card = 2 := by
    have he' := he.symm
    rw [he'.2, Finset.card_pair he'.1]
  omega

private theorem mem_NSet_iff {d : ℕ} {a : Fin d → ℕ} {q : ℕ}
    (B : Board d a q) (i p : Fin d) (z : Fin q) :
    p ∈ B.NSet i z ↔
      (B.IsTyped i z ∨ B.IsCenter z) ∧
        ∃ w : Fin q, B.IsDoubletonEdge p z w ∧ B.IsTyped i w := by
  classical
  unfold Board.NSet
  split_ifs with h
  · simp [h]
  · simp [h]

private theorem isTyped_unique {d : ℕ} {a : Fin d → ℕ} {q : ℕ}
    {B : Board d a q} {i j : Fin d} {x : Fin q}
    (hi : B.IsTyped i x) (hj : B.IsTyped j x) : i = j := by
  have h : ({i} : Finset (Fin d)) = {j} := hi.symm.trans hj
  exact Finset.singleton_injective h

/-! ## Lemma 3.1 part 1: Ownership uniqueness -/

theorem local_pair_owner_unique {d : ℕ} {a : Fin d → ℕ} {q : ℕ} (B : Board d a q)
    (ha : ∀ i, 1 ≤ a i) (hB : B.Resolves)
    {p r i j : Fin d} {z₁ z₂ : Fin q}
    (hpr : p ≠ r)
    (hp1 : p ∈ B.NSet i z₁) (hr1 : r ∈ B.NSet i z₁)
    (hp2 : p ∈ B.NSet j z₂) (hr2 : r ∈ B.NSet j z₂) :
    i = j := by
  classical
  by_contra hij
  rcases (mem_NSet_iff B i p z₁).mp hp1 with ⟨hz1, x₁, hex1, hx1⟩
  rcases (mem_NSet_iff B i r z₁).mp hr1 with ⟨_, y₁, hey1, hy1⟩
  rcases (mem_NSet_iff B j p z₂).mp hp2 with ⟨_, x₂, hex2, hx2⟩
  rcases (mem_NSet_iff B j r z₂).mp hr2 with ⟨_, y₂, hey2, hy2⟩
  have hpi : p ≠ i := ne_of_isDoubletonEdge_isTyped hex1 hx1
  have hri : r ≠ i := ne_of_isDoubletonEdge_isTyped hey1 hy1
  have hpj : p ≠ j := ne_of_isDoubletonEdge_isTyped hex2 hx2
  have hrj : r ≠ j := ne_of_isDoubletonEdge_isTyped hey2 hy2
  -- Build two colliding secrets on the four distinct pegs `{p, r, i, j}`.
  let X : HammingVertex d a := fun k =>
    if hk : k = p then hk ▸ B z₁ p
    else if hk : k = r then hk ▸ B z₂ r
    else if hk : k = i then hk ▸ B y₁ i
    else if hk : k = j then hk ▸ B x₂ j
    else ⟨0, ha k⟩
  let Y : HammingVertex d a := fun k =>
    if hk : k = p then hk ▸ B z₂ p
    else if hk : k = r then hk ▸ B z₁ r
    else if hk : k = i then hk ▸ B x₁ i
    else if hk : k = j then hk ▸ B y₂ j
    else ⟨0, ha k⟩
  have hXY : X = Y := by
    apply resolves_of_agreements_int_eq hB
    intro w
    have hdiff : ∑ k : Fin d, (B.colorInd k (X k) w - B.colorInd k (Y k) w) = 0 := by
      let S : Finset (Fin d) := {p, r, i, j}
      have hsub :
          ∑ k : Fin d, (B.colorInd k (X k) w - B.colorInd k (Y k) w) =
          ∑ k ∈ S, (B.colorInd k (X k) w - B.colorInd k (Y k) w) := by
        symm
        refine Finset.sum_subset (Finset.subset_univ S) ?_
        intro k _ hkS
        have hkp : k ≠ p := fun h => hkS (by simp [S, h])
        have hkr : k ≠ r := fun h => hkS (by simp [S, h])
        have hki : k ≠ i := fun h => hkS (by simp [S, h])
        have hkj : k ≠ j := fun h => hkS (by simp [S, h])
        simp [X, Y, hkp, hkr, hki, hkj]
      rw [hsub]
      have hp_not : p ∉ ({r, i, j} : Finset (Fin d)) := by simp [hpr, hpi, hpj]
      have hr_not : r ∉ ({i, j} : Finset (Fin d)) := by simp [hri, hrj]
      have hi_not : i ∉ ({j} : Finset (Fin d)) := by simp [hij]
      simp only [S, Finset.sum_insert hp_not, Finset.sum_insert hr_not,
        Finset.sum_insert hi_not, Finset.sum_singleton]
      have hXp : X p = B z₁ p := by simp [X]
      have hYp : Y p = B z₂ p := by simp [Y]
      have hXr : X r = B z₂ r := by simp [X, hpr.symm]
      have hYr : Y r = B z₁ r := by simp [Y, hpr.symm]
      have hXi : X i = B y₁ i := by simp [X, hpi.symm, hri.symm]
      have hYi : Y i = B x₁ i := by simp [Y, hpi.symm, hri.symm]
      have hXj : X j = B x₂ j := by simp [X, hpj.symm, hrj.symm, Ne.symm hij]
      have hYj : Y j = B y₂ j := by simp [Y, hpj.symm, hrj.symm, Ne.symm hij]
      rw [hXp, hYp, hXr, hYr, hXi, hYi, hXj, hYj]
      have hsing_x1 : B.colorClass i (B x₁ i) = {x₁} :=
        colorClass_of_mem_singletonPegs (by rw [hx1]; exact Finset.mem_singleton_self i)
      have hsing_y1 : B.colorClass i (B y₁ i) = {y₁} :=
        colorClass_of_mem_singletonPegs (by rw [hy1]; exact Finset.mem_singleton_self i)
      have hsing_x2 : B.colorClass j (B x₂ j) = {x₂} :=
        colorClass_of_mem_singletonPegs (by rw [hx2]; exact Finset.mem_singleton_self j)
      have hsing_y2 : B.colorClass j (B y₂ j) = {y₂} :=
        colorClass_of_mem_singletonPegs (by rw [hy2]; exact Finset.mem_singleton_self j)
      rw [colorInd_of_isDoubletonEdge hex1 w, colorInd_of_isDoubletonEdge hex2 w,
        colorInd_of_isDoubletonEdge hey2 w, colorInd_of_isDoubletonEdge hey1 w,
        colorInd_eq_ite_of_singleton hsing_y1 w, colorInd_eq_ite_of_singleton hsing_x1 w,
        colorInd_eq_ite_of_singleton hsing_x2 w, colorInd_eq_ite_of_singleton hsing_y2 w]
      ring
    rw [Finset.sum_sub_distrib] at hdiff
    linarith
  -- From `X p = Y p`, `{z₁, x₁} = {z₂, x₂}`, forcing a type clash.
  have hcol_p : B z₁ p = B z₂ p := by
    have hp := congrFun hXY p
    simpa [X, Y] using hp
  have hpair_eq : ({z₁, x₁} : Finset (Fin q)) = {z₂, x₂} := by
    rw [← hex1.2, hcol_p, hex2.2]
  by_cases hz12 : z₁ = z₂
  · subst hz12
    have hx12 : x₁ = x₂ := by
      have hmem : x₁ ∈ ({z₁, x₂} : Finset (Fin q)) := by
        rw [← hpair_eq]; simp
      rcases Finset.mem_insert.mp hmem with h1 | h2
      · exact False.elim (hex1.1 h1.symm)
      · exact Finset.mem_singleton.mp h2
    subst hx12
    exact hij (isTyped_unique hx1 hx2)
  · have hz1x2 : z₁ = x₂ := by
      have hmem : z₁ ∈ ({z₂, x₂} : Finset (Fin q)) := by
        rw [← hpair_eq]; simp
      rcases Finset.mem_insert.mp hmem with h1 | h2
      · exact False.elim (hz12 h1)
      · exact Finset.mem_singleton.mp h2
    subst hz1x2
    rcases hz1 with hti | hcen
    · exact hij (isTyped_unique hti hx2)
    · have hemp : (∅ : Finset (Fin d)) = {j} := hcen.symm.trans hx2
      exact Finset.singleton_ne_empty j hemp.symm

/-! ## Lemma 3.1 part 2: Local structure of repeatable boards -/

theorem local_repeatable_structure {d : ℕ} {a : Fin d → ℕ} {q : ℕ} (B : Board d a q)
    (hB : B.IsRepeatable) :
    (∀ r : Fin q, ¬ B.IsMulti r) ∧
    (∀ p r : Fin d, ∀ x y : Fin q,
      B.IsDoubletonEdge p x y → B.IsDoubletonEdge r x y → p = r) ∧
    (∀ p i j : Fin d, ∀ x y : Fin q,
      B.IsTyped i x → B.IsTyped j y → B.IsDoubletonEdge p x y → i = j) ∧
    (∀ z : Fin q, B.IsCenter z → ∀ p r i j : Fin d,
      p ∈ B.NSet i z → r ∈ B.NSet j z →
      ¬ Disjoint ({p, i} : Finset (Fin d)) ({r, j} : Finset (Fin d))) := by
  classical
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Part 1: `M_* = ∅`
    intro r hr
    obtain ⟨p₁, hp1, p₂, hp2, hne⟩ :=
      Finset.one_lt_card.mp (show 1 < (B.singletonPegs r).card by unfold Board.IsMulti at hr; omega)
    have hdisj : Disjoint ({p₁} : Finset (Fin d)) {p₂} := Finset.disjoint_singleton.mpr hne
    apply hB.2 {p₁} {p₂} hdisj
    refine ⟨fun k hk => (Finset.mem_singleton.mp hk) ▸ B r p₁,
      fun k hk => (Finset.mem_singleton.mp hk) ▸ B r p₂,
      Or.inl (Finset.singleton_nonempty p₁),
      fun k hk1 hk2 => False.elim (Finset.disjoint_left.mp hdisj hk1 hk2), ?_⟩
    intro w
    have h1 := colorClass_of_mem_singletonPegs hp1
    have h2 := colorClass_of_mem_singletonPegs hp2
    have hL : ({p₁} : Finset (Fin d)).attach = {⟨p₁, Finset.mem_singleton_self p₁⟩} := by
      ext ⟨k, hk⟩; simp [Finset.mem_singleton.mp hk]
    have hR : ({p₂} : Finset (Fin d)).attach = {⟨p₂, Finset.mem_singleton_self p₂⟩} := by
      ext ⟨k, hk⟩; simp [Finset.mem_singleton.mp hk]
    rw [hL, hR, Finset.sum_singleton, Finset.sum_singleton]
    dsimp only
    rw [colorInd_eq_ite_of_singleton h1 w, colorInd_eq_ite_of_singleton h2 w]
  · -- Part 2: No parallel doubletons
    intro p r x y hp hr
    by_contra hne
    have hdisj : Disjoint ({p} : Finset (Fin d)) {r} := Finset.disjoint_singleton.mpr hne
    apply hB.2 {p} {r} hdisj
    refine ⟨fun k hk => (Finset.mem_singleton.mp hk) ▸ B x p,
      fun k hk => (Finset.mem_singleton.mp hk) ▸ B x r,
      Or.inl (Finset.singleton_nonempty p),
      fun k hk1 hk2 => False.elim (Finset.disjoint_left.mp hdisj hk1 hk2), ?_⟩
    intro w
    have hL : ({p} : Finset (Fin d)).attach = {⟨p, Finset.mem_singleton_self p⟩} := by
      ext ⟨k, hk⟩; simp [Finset.mem_singleton.mp hk]
    have hR : ({r} : Finset (Fin d)).attach = {⟨r, Finset.mem_singleton_self r⟩} := by
      ext ⟨k, hk⟩; simp [Finset.mem_singleton.mp hk]
    rw [hL, hR, Finset.sum_singleton, Finset.sum_singleton]
    dsimp only
    rw [colorInd_of_isDoubletonEdge hp w, colorInd_of_isDoubletonEdge hr w]
  · -- Part 3: Every doubleton between typed rows is internal
    intro p i j x y hx hy he
    by_contra hij
    have hpi : p ≠ i := ne_of_isDoubletonEdge_isTyped he.symm hx
    have hpj : p ≠ j := ne_of_isDoubletonEdge_isTyped he hy
    have hdisj : Disjoint ({p} : Finset (Fin d)) {i, j} := by
      simp [Finset.disjoint_singleton_left, hpi, hpj]
    apply hB.2 {p} {i, j} hdisj
    let f : ∀ k : Fin d, k ∈ ({p} : Finset (Fin d)) → Fin (a k) :=
      fun k hk => (Finset.mem_singleton.mp hk) ▸ B x p
    let g : ∀ k : Fin d, k ∈ ({i, j} : Finset (Fin d)) → Fin (a k) :=
      fun k hk => if hki : k = i then hki ▸ B x i else
        (by rcases Finset.mem_insert.mp hk with h1 | h2
            · exact False.elim (hki h1)
            · exact Finset.mem_singleton.mp h2 : k = j) ▸ B y j
    refine ⟨f, g, Or.inl (Finset.singleton_nonempty p),
      fun k hk1 hk2 => False.elim (Finset.disjoint_left.mp hdisj hk1 hk2), ?_⟩
    intro w
    have hsing_x : B.colorClass i (B x i) = {x} :=
      colorClass_of_mem_singletonPegs (by rw [hx]; exact Finset.mem_singleton_self i)
    have hsing_y : B.colorClass j (B y j) = {y} :=
      colorClass_of_mem_singletonPegs (by rw [hy]; exact Finset.mem_singleton_self j)
    have hL_att : ({p} : Finset (Fin d)).attach = {⟨p, Finset.mem_singleton_self p⟩} := by
      ext ⟨k, hk⟩; simp [Finset.mem_singleton.mp hk]
    have hR_att : ({i, j} : Finset (Fin d)).attach = {⟨i, by simp⟩, ⟨j, by simp⟩} := by
      ext ⟨k, hk⟩
      simp only [Finset.mem_attach, Finset.mem_insert, Finset.mem_singleton, Subtype.mk.injEq,
        true_iff]
      exact Finset.mem_insert.mp hk |>.imp id Finset.mem_singleton.mp
    have hne_sub : (⟨i, by simp⟩ : {k // k ∈ ({i, j} : Finset (Fin d))}) ≠ ⟨j, by simp⟩ :=
      fun h => hij (congrArg Subtype.val h)
    rw [hL_att, Finset.sum_singleton, hR_att, Finset.sum_pair hne_sub]
    dsimp only [f, g]
    simp only [↓reduceDIte, Ne.symm hij]
    rw [colorInd_of_isDoubletonEdge he w,
      colorInd_eq_ite_of_singleton hsing_x w, colorInd_eq_ite_of_singleton hsing_y w]
  · -- Part 4: Center arrows have pairwise intersecting 2-element supports
    intro z _hz p r i j hp hr hdisj
    rcases (mem_NSet_iff B i p z).mp hp with ⟨_, x, hex, hx⟩
    rcases (mem_NSet_iff B j r z).mp hr with ⟨_, y, hey, hy⟩
    have hpi : p ≠ i := ne_of_isDoubletonEdge_isTyped hex hx
    have hrj : r ≠ j := ne_of_isDoubletonEdge_isTyped hey hy
    have hpr : p ≠ r := fun h =>
      Finset.disjoint_left.mp hdisj (by simp : p ∈ ({p, i} : Finset (Fin d))) (by simp [h])
    have hpj : p ≠ j := fun h =>
      Finset.disjoint_left.mp hdisj (by simp : p ∈ ({p, i} : Finset (Fin d))) (by simp [h])
    have hir : i ≠ r := fun h =>
      Finset.disjoint_left.mp hdisj (by simp : i ∈ ({p, i} : Finset (Fin d))) (by simp [h])
    have hij : i ≠ j := fun h =>
      Finset.disjoint_left.mp hdisj (by simp : i ∈ ({p, i} : Finset (Fin d))) (by simp [h])
    have hdisjMN : Disjoint ({p, j} : Finset (Fin d)) {r, i} := by
      rw [Finset.disjoint_left]
      intro k hk1 hk2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk1 hk2
      rcases hk1 with rfl | rfl <;> rcases hk2 with h | h
      · exact hpr h
      · exact hpi h
      · exact hrj h.symm
      · exact hij h.symm
    apply hB.2 {p, j} {r, i} hdisjMN
    refine ⟨fun k hk => if hkp : k = p then hkp ▸ B z p else
        have hkj : k = j := by
          rcases Finset.mem_insert.mp hk with h1 | h2
          · exact False.elim (hkp h1)
          · exact Finset.mem_singleton.mp h2
        hkj ▸ B y j,
      fun k hk => if hkr : k = r then hkr ▸ B z r else
        have hki : k = i := by
          rcases Finset.mem_insert.mp hk with h1 | h2
          · exact False.elim (hkr h1)
          · exact Finset.mem_singleton.mp h2
        hki ▸ B x i,
      Or.inl ⟨p, by simp⟩,
      fun k hk1 hk2 => False.elim (Finset.disjoint_left.mp hdisjMN hk1 hk2), ?_⟩
    intro w
    have hsing_x : B.colorClass i (B x i) = {x} :=
      colorClass_of_mem_singletonPegs (by rw [hx]; exact Finset.mem_singleton_self i)
    have hsing_y : B.colorClass j (B y j) = {y} :=
      colorClass_of_mem_singletonPegs (by rw [hy]; exact Finset.mem_singleton_self j)
    have hM_att : ({p, j} : Finset (Fin d)).attach = {⟨p, by simp⟩, ⟨j, by simp⟩} := by
      ext ⟨k, hk⟩
      simp only [Finset.mem_attach, Finset.mem_insert, Finset.mem_singleton, Subtype.mk.injEq,
        true_iff]
      exact Finset.mem_insert.mp hk |>.imp id Finset.mem_singleton.mp
    have hN_att : ({r, i} : Finset (Fin d)).attach = {⟨r, by simp⟩, ⟨i, by simp⟩} := by
      ext ⟨k, hk⟩
      simp only [Finset.mem_attach, Finset.mem_insert, Finset.mem_singleton, Subtype.mk.injEq,
        true_iff]
      exact Finset.mem_insert.mp hk |>.imp id Finset.mem_singleton.mp
    have hne_pj : (⟨p, by simp⟩ : {k // k ∈ ({p, j} : Finset (Fin d))}) ≠ ⟨j, by simp⟩ :=
      fun h => hpj (congrArg Subtype.val h)
    have hne_ri : (⟨r, by simp⟩ : {k // k ∈ ({r, i} : Finset (Fin d))}) ≠ ⟨i, by simp⟩ :=
      fun h => hir.symm (congrArg Subtype.val h)
    rw [hM_att, Finset.sum_pair hne_pj, hN_att, Finset.sum_pair hne_ri]
    simp only [↓reduceDIte, hpj.symm, hir]
    rw [colorInd_of_isDoubletonEdge hex w, colorInd_of_isDoubletonEdge hey w,
      colorInd_eq_ite_of_singleton hsing_x w, colorInd_eq_ite_of_singleton hsing_y w]
    ring

/-! ## Section 3.3: Bipartite singleton graph is a forest -/

private theorem walk_darts_map_fst {V : Type*} {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) : p.darts.map (fun e => e.fst) = p.support.dropLast := by
  induction p with
  | nil => rfl
  | @cons a b c h q ih =>
    simp only [Walk.darts, List.map_cons, Walk.support_cons]
    have hne : q.support ≠ [] := Walk.support_ne_nil q
    rw [List.dropLast_cons_of_ne_nil hne, ih]

private theorem walk_darts_map_snd {V : Type*} {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) : p.darts.map (fun e => e.snd) = p.support.tail := by
  induction p with
  | nil => rfl
  | @cons a b c h q ih =>
    cases q with
    | nil => rfl
    | cons h' q' =>
      simp only [Walk.darts, List.map_cons, Walk.support_cons, List.tail_cons] at ih ⊢
      rw [ih]

private theorem walk_darts_telescope {V : Type*} {G : SimpleGraph V} (φ : V → ℤ)
    {u v : V} (p : G.Walk u v) :
    (p.darts.map (fun e => φ e.snd - φ e.fst)).sum = φ v - φ u := by
  induction p with
  | nil => simp [Walk.darts]
  | @cons a b c h q ih =>
    simp only [Walk.darts, List.map_cons, List.sum_cons]
    linarith

private theorem closed_walk_dropLast_perm_tail {V : Type*} {G : SimpleGraph V} {u : V}
    (c : G.Walk u u) (hne : c ≠ Walk.nil) :
    c.support.dropLast.Perm c.support.tail := by
  cases c with
  | nil => exact False.elim (hne rfl)
  | @cons _ b _ h q =>
    have hq_ne : q.support ≠ [] := Walk.support_ne_nil q
    have hlast : q.support.getLast hq_ne = u := Walk.getLast_support q
    have hsplit : q.support.dropLast ++ [u] = q.support := by
      have hs := List.dropLast_append_getLast hq_ne
      rwa [hlast] at hs
    rw [Walk.support_cons, List.dropLast_cons_of_ne_nil hq_ne, List.tail_cons]
    conv_rhs => rw [← hsplit]
    exact (List.perm_append_singleton u q.support.dropLast).symm

theorem bipartite_singleton_forest {d : ℕ} {a : Fin d → ℕ} {q : ℕ} (B : Board d a q)
    (ha : ∀ i, 1 ≤ a i) (hB : B.Resolves) :
    (B.singletonBipartite).IsAcyclic := by
  classical
  intro v c hc
  let G := B.singletonBipartite
  let V := Fin d ⊕ Option {r : Fin q // B.IsMulti r}
  have hne : c ≠ Walk.nil := hc.ne_nil
  have htrail : c.IsTrail := hc.isTrail
  have hnodup_snd : (c.darts.map (fun e => e.snd)).Nodup := by
    rw [walk_darts_map_snd]; exact hc.support_nodup
  have hperm : (c.darts.map (fun e => e.fst)).Perm (c.darts.map (fun e => e.snd)) := by
    rw [walk_darts_map_fst, walk_darts_map_snd]
    exact closed_walk_dropLast_perm_tail c hne
  have hnodup_fst : (c.darts.map (fun e => e.fst)).Nodup := hperm.nodup_iff.mpr hnodup_snd
  have hnodup_edges : (c.darts.map Dart.edge).Nodup := htrail.edges_nodup
  have hnodup_darts : c.darts.Nodup := List.Nodup.of_map Dart.edge hnodup_edges
  -- Bipartiteness of `G`: every dart connects `inl p` and `inr o`.
  have hadj_bip : ∀ (e : G.Dart),
      (e.fst.isLeft ∧ e.snd.isRight) ∨ (e.fst.isRight ∧ e.snd.isLeft) := by
    intro e
    rcases e with ⟨⟨u, w⟩, hadj⟩
    cases u <;> cases w <;> simp [G, Board.singletonBipartite] at hadj ⊢
  -- Color associated to an adjacency between peg `p` and object `o`.
  let colOf : ∀ (p : Fin d) (o : Option {r : Fin q // B.IsMulti r}),
      G.Adj (Sum.inl p) (Sum.inr o) → Fin (a p) := fun p o hadj =>
    match o, hadj with
    | none, h => Classical.choose h
    | some r, _ => B r.1 p
  -- Potential function `φ : V → Fin q → ℤ`.
  let φ : V → Fin q → ℤ := fun u w =>
    match u with
    | Sum.inl _ => 0
    | Sum.inr none => 0
    | Sum.inr (some r) => if w = r.1 then 1 else 0
  have hcolOf_ind : ∀ (p : Fin d) (o : Option {r : Fin q // B.IsMulti r})
      (hadj : G.Adj (Sum.inl p) (Sum.inr o)) (w : Fin q),
      B.colorInd p (colOf p o hadj) w = φ (Sum.inr o) w := by
    intro p o hadj w
    cases o with
    | none =>
      have hemp : B.colorClass p (Classical.choose hadj) = ∅ := Classical.choose_spec hadj
      exact colorInd_eq_zero_of_colorClass_empty hemp w
    | some r =>
      have hsing : B.colorClass p (B r.1 p) = {r.1} := colorClass_of_mem_singletonPegs hadj
      exact colorInd_eq_ite_of_singleton hsing w
  have hcolOf_inj : ∀ (p : Fin d) {o₁ o₂ : Option {r : Fin q // B.IsMulti r}}
      (h₁ : G.Adj (Sum.inl p) (Sum.inr o₁)) (h₂ : G.Adj (Sum.inl p) (Sum.inr o₂)),
      colOf p o₁ h₁ = colOf p o₂ h₂ → o₁ = o₂ := by
    intro p o₁ o₂ h₁ h₂ heq
    cases o₁ with
    | none =>
      cases o₂ with
      | none => rfl
      | some r₂ =>
        have h0 := colorInd_eq_zero_of_colorClass_empty (Classical.choose_spec h₁) r₂.1
        have h1 := colorInd_eq_ite_of_singleton (colorClass_of_mem_singletonPegs h₂) r₂.1
        dsimp only [colOf] at heq
        rw [heq] at h0
        simp [h0] at h1
    | some r₁ =>
      cases o₂ with
      | none =>
        have h0 := colorInd_eq_zero_of_colorClass_empty (Classical.choose_spec h₂) r₁.1
        have h1 := colorInd_eq_ite_of_singleton (colorClass_of_mem_singletonPegs h₁) r₁.1
        dsimp only [colOf] at heq
        rw [← heq] at h0
        simp [h0] at h1
      | some r₂ =>
        have h1 := colorClass_of_mem_singletonPegs h₁
        have h2 := colorClass_of_mem_singletonPegs h₂
        dsimp only [colOf] at heq
        rw [heq] at h1
        have hs : ({r₁.1} : Finset (Fin q)) = {r₂.1} := h1.symm.trans h2
        have hr : r₁.1 = r₂.1 := Finset.singleton_injective hs
        exact congrArg some (Subtype.ext hr)
  -- For any dart `e` with `e.fst = Sum.inl p`, extract its `snd` as `Sum.inr o`.
  have hdart_out : ∀ e : G.Dart, ∀ p : Fin d, e.fst = Sum.inl p →
      ∃ (o : Option {r : Fin q // B.IsMulti r}) (h : G.Adj (Sum.inl p) (Sum.inr o)),
        e.snd = Sum.inr o := by
    rintro ⟨⟨u, w⟩, hadj⟩ p hp
    change u = Sum.inl p at hp
    subst hp
    cases w with
    | inl p' => exact False.elim hadj
    | inr o => exact ⟨o, hadj, rfl⟩
  have hdart_in : ∀ e : G.Dart, ∀ p : Fin d, e.snd = Sum.inl p →
      ∃ (o : Option {r : Fin q // B.IsMulti r}) (h : G.Adj (Sum.inl p) (Sum.inr o)),
        e.fst = Sum.inr o := by
    rintro ⟨⟨u, w⟩, hadj⟩ p hp
    change w = Sum.inl p at hp
    subst hp
    cases u with
    | inl p' => exact False.elim hadj
    | inr o => exact ⟨o, SimpleGraph.Adj.symm hadj, rfl⟩
  -- For every peg `p` appearing as `e.fst` in `c.darts`, `p` also appears as `e'.snd`.
  let P : Finset (Fin d) :=
    Finset.univ.filter (fun p : Fin d => Sum.inl p ∈ c.darts.map (fun e => e.fst))
  have hP_nonempty : P.Nonempty := by
    cases hc_eq : c with
    | nil => exact False.elim (hne hc_eq)
    | @cons _ w _ hadj q' =>
      cases v with
      | inl p =>
        exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, by rw [hc_eq]; simp [Walk.darts]⟩⟩
      | inr o =>
        cases w with
        | inl p =>
          have hsnd : Sum.inl p ∈ c.darts.map (fun e => e.snd) := by
            rw [hc_eq]; simp [Walk.darts]
          exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, hperm.mem_iff.mpr hsnd⟩⟩
        | inr o' => exact False.elim (by simp [Board.singletonBipartite] at hadj)
  -- Define `X p` from the unique outgoing dart at `inl p`, and `Y p` from the unique incoming dart.
  have hex_out : ∀ p ∈ P, ∃ e ∈ c.darts, e.fst = Sum.inl p := by
    intro p hp
    have hmem := (Finset.mem_filter.mp hp).2
    exact List.mem_map.mp hmem
  have hex_in : ∀ p ∈ P, ∃ e ∈ c.darts, e.snd = Sum.inl p := by
    intro p hp
    have hmem := hperm.mem_iff.mp (Finset.mem_filter.mp hp).2
    exact List.mem_map.mp hmem
  have huniq_out : ∀ {e₁ e₂ : G.Dart}, e₁ ∈ c.darts → e₂ ∈ c.darts → e₁.fst = e₂.fst → e₁ = e₂ := by
    intro e₁ e₂ h1 h2 heq
    by_contra hne_d
    obtain ⟨l₁, l₂, hl⟩ := List.append_of_mem h1
    have h2' : e₂ ∈ l₁ ++ l₂ := by
      have h2m : e₂ ∈ l₁ ++ e₁ :: l₂ := hl ▸ h2
      rcases List.mem_append.mp h2m with h | h
      · exact List.mem_append_left _ h
      · rcases List.mem_cons.mp h with rfl | h'
        · exact False.elim (hne_d rfl)
        · exact List.mem_append_right _ h'
    rw [hl] at hnodup_fst
    simp only [List.map_append, List.map_cons, List.nodup_append, List.nodup_cons] at hnodup_fst
    rcases List.mem_append.mp h2' with h | h
    · exact hnodup_fst.2.2 e₁.fst (heq ▸ List.mem_map_of_mem h) e₁.fst (List.mem_cons_self ..) rfl
    · exact hnodup_fst.2.1.1 (heq ▸ List.mem_map_of_mem h)
  have huniq_in : ∀ {e₁ e₂ : G.Dart}, e₁ ∈ c.darts → e₂ ∈ c.darts → e₁.snd = e₂.snd → e₁ = e₂ := by
    intro e₁ e₂ h1 h2 heq
    by_contra hne_d
    obtain ⟨l₁, l₂, hl⟩ := List.append_of_mem h1
    have h2' : e₂ ∈ l₁ ++ l₂ := by
      have h2m : e₂ ∈ l₁ ++ e₁ :: l₂ := hl ▸ h2
      rcases List.mem_append.mp h2m with h | h
      · exact List.mem_append_left _ h
      · rcases List.mem_cons.mp h with rfl | h'
        · exact False.elim (hne_d rfl)
        · exact List.mem_append_right _ h'
    rw [hl] at hnodup_snd
    simp only [List.map_append, List.map_cons, List.nodup_append, List.nodup_cons] at hnodup_snd
    rcases List.mem_append.mp h2' with h | h
    · exact hnodup_snd.2.2 e₁.snd (heq ▸ List.mem_map_of_mem h) e₁.snd (List.mem_cons_self ..) rfl
    · exact hnodup_snd.2.1.1 (heq ▸ List.mem_map_of_mem h)
  let outDart : ∀ p : Fin d, p ∈ P → G.Dart := fun p hp => Classical.choose (hex_out p hp)
  let inDart : ∀ p : Fin d, p ∈ P → G.Dart := fun p hp => Classical.choose (hex_in p hp)
  have hout_spec : ∀ p (hp : p ∈ P), outDart p hp ∈ c.darts ∧ (outDart p hp).fst = Sum.inl p :=
    fun p hp => Classical.choose_spec (hex_out p hp)
  have hin_spec : ∀ p (hp : p ∈ P), inDart p hp ∈ c.darts ∧ (inDart p hp).snd = Sum.inl p :=
    fun p hp => Classical.choose_spec (hex_in p hp)
  let X : HammingVertex d a := fun p =>
    if hp : p ∈ P then
      let h := hdart_out (outDart p hp) p (hout_spec p hp).2
      colOf p (Classical.choose h) (Classical.choose (Classical.choose_spec h))
    else ⟨0, ha p⟩
  let Y : HammingVertex d a := fun p =>
    if hp : p ∈ P then
      let h := hdart_in (inDart p hp) p (hin_spec p hp).2
      colOf p (Classical.choose h) (Classical.choose (Classical.choose_spec h))
    else ⟨0, ha p⟩
  -- Check `X p ≠ Y p` for every `p ∈ P`.
  have hXY_ne : X ≠ Y := by
    obtain ⟨p, hp⟩ := hP_nonempty
    intro hEq
    have hXp : X p = Y p := congrFun hEq p
    simp only [X, Y, hp, ↓reduceDIte] at hXp
    set ho := hdart_out (outDart p hp) p (hout_spec p hp).2
    set hi := hdart_in (inDart p hp) p (hin_spec p hp).2
    have ho_eq : Classical.choose ho = Classical.choose hi :=
      hcolOf_inj p _ _ hXp
    have hsnd_o : (outDart p hp).snd = Sum.inr (Classical.choose ho) :=
      Classical.choose_spec (Classical.choose_spec ho)
    have hfst_i : (inDart p hp).fst = Sum.inr (Classical.choose hi) :=
      Classical.choose_spec (Classical.choose_spec hi)
    have hedge_eq : (outDart p hp).edge = (inDart p hp).edge := by
      unfold Dart.edge
      rw [(hout_spec p hp).2, hsnd_o, (hin_spec p hp).2, hfst_i, ho_eq, Sym2.eq_swap]
    have hdart_ne : outDart p hp ≠ inDart p hp := by
      intro heq
      have hfst := congrArg (fun e : G.Dart => e.fst) heq
      rw [(hout_spec p hp).2, hfst_i] at hfst
      exact Sum.inl_ne_inr hfst
    -- Two distinct darts in `c.darts` have the same edge, contradicting `hnodup_edges`.
    obtain ⟨l₁, l₂, hl⟩ := List.append_of_mem (hout_spec p hp).1
    have hmem2 : inDart p hp ∈ l₁ ++ l₂ := by
      have hm : inDart p hp ∈ l₁ ++ outDart p hp :: l₂ := hl ▸ (hin_spec p hp).1
      rcases List.mem_append.mp hm with h | h
      · exact List.mem_append_left _ h
      · rcases List.mem_cons.mp h with h' | h'
        · exact False.elim (hdart_ne h'.symm)
        · exact List.mem_append_right _ h'
    rw [hl] at hnodup_edges
    simp only [List.map_append, List.map_cons, List.nodup_append, List.nodup_cons] at hnodup_edges
    rcases List.mem_append.mp hmem2 with h | h
    · exact hnodup_edges.2.2 (outDart p hp).edge (hedge_eq ▸ List.mem_map_of_mem h)
        (outDart p hp).edge (List.mem_cons_self ..) rfl
    · exact hnodup_edges.2.1.1 (hedge_eq ▸ List.mem_map_of_mem h)
  -- Check `X` and `Y` have identical agreement vectors on every row `w : Fin q`.
  have hXY_eq : X = Y := by
    apply resolves_of_agreements_int_eq hB
    intro w
    have htele : (c.darts.map (fun e => φ e.snd w - φ e.fst w)).sum = 0 := by
      rw [walk_darts_telescope (fun u => φ u w) c, sub_self]
    let D_fin : Finset G.Dart := c.darts.toFinset
    have hsum_D : ∑ e ∈ D_fin, (φ e.snd w - φ e.fst w) = 0 := by
      have : ∑ e ∈ D_fin, (φ e.snd w - φ e.fst w) =
          (c.darts.map (fun e => φ e.snd w - φ e.fst w)).sum := by
        rw [List.sum_toFinset _ hnodup_darts]
      rw [this, htele]
    let D_out : Finset G.Dart := D_fin.filter (fun e => e.fst.isLeft)
    let D_in : Finset G.Dart := D_fin.filter (fun e => e.snd.isLeft)
    have hdisjD : Disjoint D_out D_in := by
      rw [Finset.disjoint_left]
      intro e h1 h2
      have hb := hadj_bip e
      simp only [D_out, D_in, Finset.mem_filter] at h1 h2
      rcases hb with ⟨_, hr⟩ | ⟨hr, _⟩
      · cases h : e.snd <;> simp [h] at hr h2
      · cases h : e.fst <;> simp [h] at hr h1
    have hD_union : D_fin = D_out ∪ D_in := by
      ext e
      simp only [D_out, D_in, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro he
        rcases hadj_bip e with ⟨hl, _⟩ | ⟨_, hl⟩
        · exact Or.inl ⟨he, hl⟩
        · exact Or.inr ⟨he, hl⟩
      · rintro (⟨he, _⟩ | ⟨he, _⟩) <;> exact he
    have hsum_out : ∑ e ∈ D_out, (φ e.snd w - φ e.fst w) =
        ∑ p ∈ P, B.colorInd p (X p) w := by
      symm
      refine Finset.sum_bij (fun p hp => outDart p hp) ?_ ?_ ?_ ?_
      · intro p hp
        simp only [D_out, D_fin, Finset.mem_filter, List.mem_toFinset]
        exact ⟨(hout_spec p hp).1, by simp [(hout_spec p hp).2]⟩
      · intro p₁ hp₁ p₂ hp₂ heq
        have hf := congrArg (fun e : G.Dart => e.fst) heq
        rw [(hout_spec p₁ hp₁).2, (hout_spec p₂ hp₂).2] at hf
        exact Sum.inl.inj hf
      · intro e he
        simp only [D_out, D_fin, Finset.mem_filter, List.mem_toFinset] at he
        cases hf : e.fst with
        | inr o => simp [hf] at he
        | inl p =>
          have hpP : p ∈ P :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ p, List.mem_map.mpr ⟨e, he.1, hf⟩⟩
          exact ⟨p, hpP, huniq_out (hout_spec p hpP).1 he.1 ((hout_spec p hpP).2.trans hf.symm)⟩
      · intro p hp
        simp only [X, hp, ↓reduceDIte]
        set ho := hdart_out (outDart p hp) p (hout_spec p hp).2
        have hsnd : (outDart p hp).snd = Sum.inr (Classical.choose ho) :=
          Classical.choose_spec (Classical.choose_spec ho)
        have hφ : φ (outDart p hp).snd w = φ (Sum.inr (Classical.choose ho)) w :=
          congrArg (fun u => φ u w) hsnd
        rw [hcolOf_ind, (hout_spec p hp).2, hφ]
        simp [φ]
    have hsum_in : ∑ e ∈ D_in, (φ e.snd w - φ e.fst w) =
        - ∑ p ∈ P, B.colorInd p (Y p) w := by
      rw [← Finset.sum_neg_distrib]
      symm
      refine Finset.sum_bij (fun p hp => inDart p hp) ?_ ?_ ?_ ?_
      · intro p hp
        simp only [D_in, D_fin, Finset.mem_filter, List.mem_toFinset]
        exact ⟨(hin_spec p hp).1, by simp [(hin_spec p hp).2]⟩
      · intro p₁ hp₁ p₂ hp₂ heq
        have hs := congrArg (fun e : G.Dart => e.snd) heq
        rw [(hin_spec p₁ hp₁).2, (hin_spec p₂ hp₂).2] at hs
        exact Sum.inl.inj hs
      · intro e he
        simp only [D_in, D_fin, Finset.mem_filter, List.mem_toFinset] at he
        cases hs : e.snd with
        | inr o => simp [hs] at he
        | inl p =>
          have hpP : p ∈ P :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ p,
              hperm.mem_iff.mpr (List.mem_map.mpr ⟨e, he.1, hs⟩)⟩
          exact ⟨p, hpP, huniq_in (hin_spec p hpP).1 he.1 ((hin_spec p hpP).2.trans hs.symm)⟩
      · intro p hp
        simp only [Y, hp, ↓reduceDIte]
        set hi := hdart_in (inDart p hp) p (hin_spec p hp).2
        have hfst : (inDart p hp).fst = Sum.inr (Classical.choose hi) :=
          Classical.choose_spec (Classical.choose_spec hi)
        have hφ : φ (inDart p hp).fst w = φ (Sum.inr (Classical.choose hi)) w :=
          congrArg (fun u => φ u w) hfst
        rw [hcolOf_ind, (hin_spec p hp).2, hφ]
        simp [φ]
    rw [hD_union, Finset.sum_union hdisjD, hsum_out, hsum_in] at hsum_D
    have hP_eq : ∑ p ∈ P, B.colorInd p (X p) w = ∑ p ∈ P, B.colorInd p (Y p) w := by linarith
    have hdiff_tot : ∑ p : Fin d, (B.colorInd p (X p) w - B.colorInd p (Y p) w) = 0 := by
      have hsub :
          ∑ p : Fin d, (B.colorInd p (X p) w - B.colorInd p (Y p) w) =
          ∑ p ∈ P, (B.colorInd p (X p) w - B.colorInd p (Y p) w) := by
        symm
        refine Finset.sum_subset (Finset.subset_univ P) ?_
        intro p _ hpP
        simp [X, Y, hpP]
      rw [hsub, Finset.sum_sub_distrib, hP_eq, sub_self]
    rw [Finset.sum_sub_distrib] at hdiff_tot
    linarith
  exact hXY_ne hXY_eq

/-! ## Forest edge bound and self-contained 3-factor projection lower bound -/

/-- Any acyclic graph on a nonempty finite vertex type has at most `|V| - 1` edges. -/
private theorem acyclic_card_edgeFinset_add_one_le {V : Type*} [Fintype V] [Nonempty V]
    (H : SimpleGraph V) [Fintype H.edgeSet] (hH : H.IsAcyclic) :
    H.edgeFinset.card + 1 ≤ Fintype.card V := by
  classical
  have htop : (⊤ : SimpleGraph V).Connected := SimpleGraph.connected_top
  obtain ⟨T, hHT, _, hT⟩ := htop.exists_isTree_le_of_le_of_isAcyclic le_top hH
  have hcard : T.edgeFinset.card + 1 = Fintype.card V := hT.card_edgeFinset
  have hsub : H.edgeFinset ⊆ T.edgeFinset := by
    intro e he
    rw [SimpleGraph.mem_edgeFinset] at he ⊢
    exact SimpleGraph.edgeSet_mono hHT he
  have hle : H.edgeFinset.card ≤ T.edgeFinset.card := Finset.card_le_card hsub
  omega

/-- Elementary general-dimension forest lower bound: `2 ∑ a_i ≤ (d + 1) D_d(a) + 2 d`. -/
theorem forest_lower_bound {d : ℕ} (a : Fin d → ℕ) (ha : ∀ i, 1 ≤ a i) :
    2 * (∑ i : Fin d, a i) ≤ (d + 1) * D d a + 2 * d := by
  classical
  obtain ⟨B, hB⟩ := exists_board_card_eq_D d a
  let q := D d a
  -- Step 1: Per-peg color count `2 * a i ≤ q + 2 * m_i + x_i`.
  let miss : Fin d → ℕ := fun i => if ∃ c : Fin (a i), B.colorClass i c = ∅ then 1 else 0
  let sing : Fin d → ℕ := fun i => (Finset.univ.filter (fun r : Fin q => i ∈ B.singletonPegs r)).card
  have hpeg : ∀ i : Fin d, 2 * a i ≤ q + 2 * miss i + sing i := by
    intro i
    have hsum_c : ∑ c : Fin (a i), (B.colorClass i c).card = q := by
      have hpart : ∑ c : Fin (a i), (B.colorClass i c).card =
          (Finset.univ : Finset (Fin q)).card := by
        simpa [Board.colorClass] using
          (Finset.card_eq_sum_card_fiberwise (f := fun r : Fin q => B r i)
            (s := Finset.univ) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)).symm
      simpa using hpart
    have hmiss_sum : ∑ c : Fin (a i), (if (B.colorClass i c).card = 0 then 1 else 0) = miss i := by
      rw [← Finset.card_filter]
      by_cases hex : ∃ c : Fin (a i), B.colorClass i c = ∅
      · rcases hex with ⟨c₀, hc₀⟩
        have hfilt : Finset.univ.filter (fun c : Fin (a i) => (B.colorClass i c).card = 0) = {c₀} := by
          ext c
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
            Finset.card_eq_zero]
          exact ⟨fun hc => missing_color_unique ha hB hc hc₀, fun h => h ▸ hc₀⟩
        rw [hfilt, Finset.card_singleton]
        have hex' : ∃ c : Fin (a i), B.colorClass i c = ∅ := ⟨c₀, hc₀⟩
        simp [miss, hex']
      · have hfilt : Finset.univ.filter (fun c : Fin (a i) => (B.colorClass i c).card = 0) = ∅ := by
          ext c
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
            Finset.card_eq_zero]
          intro hc; exact hex ⟨c, hc⟩
        rw [hfilt, Finset.card_empty]
        simp [miss, hex]
    have hsing_sum : ∑ c : Fin (a i), (if (B.colorClass i c).card = 1 then 1 else 0) = sing i := by
      rw [← Finset.card_filter]
      unfold sing
      refine Finset.card_bij (fun c hc => Classical.choose (Finset.card_eq_one.mp (Finset.mem_filter.mp hc).2))
        ?_ ?_ ?_
      · intro c hc
        have h1 : (B.colorClass i c).card = 1 := (Finset.mem_filter.mp hc).2
        set r₀ := Classical.choose (Finset.card_eq_one.mp h1)
        have hr₀ : B.colorClass i c = {r₀} := Classical.choose_spec (Finset.card_eq_one.mp h1)
        have hBr : B r₀ i = c := by
          have : r₀ ∈ B.colorClass i c := by rw [hr₀]; exact Finset.mem_singleton_self r₀
          exact (Finset.mem_filter.mp this).2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Board.singletonPegs, hBr, h1]
      · intro c₁ hc₁ c₂ hc₂ heq
        have h1 : (B.colorClass i c₁).card = 1 := (Finset.mem_filter.mp hc₁).2
        have h2 : (B.colorClass i c₂).card = 1 := (Finset.mem_filter.mp hc₂).2
        set r₁ := Classical.choose (Finset.card_eq_one.mp h1)
        set r₂ := Classical.choose (Finset.card_eq_one.mp h2)
        have hr₁ : B.colorClass i c₁ = {r₁} := Classical.choose_spec (Finset.card_eq_one.mp h1)
        have hr₂ : B.colorClass i c₂ = {r₂} := Classical.choose_spec (Finset.card_eq_one.mp h2)
        have hmem1 : r₁ ∈ B.colorClass i c₁ := by rw [hr₁]; exact Finset.mem_singleton_self r₁
        have hmem2 : r₂ ∈ B.colorClass i c₂ := by rw [hr₂]; exact Finset.mem_singleton_self r₂
        have hB1 : B r₁ i = c₁ := (Finset.mem_filter.mp hmem1).2
        have hB2 : B r₂ i = c₂ := (Finset.mem_filter.mp hmem2).2
        rw [← hB1, ← hB2, heq]
      · intro r hr
        have hcard : (B.colorClass i (B r i)).card = 1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hr).2).2
        refine ⟨B r i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcard⟩, ?_⟩
        have hr_spec := Classical.choose_spec (Finset.card_eq_one.mp hcard)
        have hmem : r ∈ B.colorClass i (B r i) := by simp [Board.colorClass]
        rw [hr_spec] at hmem
        exact (Finset.mem_singleton.mp hmem).symm
    have hpt : ∀ c : Fin (a i),
        2 ≤ (B.colorClass i c).card +
            2 * (if (B.colorClass i c).card = 0 then 1 else 0) +
            (if (B.colorClass i c).card = 1 then 1 else 0) := by
      intro c; split_ifs <;> omega
    have hsum_le := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin (a i)))) (fun c _ => hpt c)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      Finset.sum_add_distrib, ← Finset.mul_sum] at hsum_le
    rw [hsum_c, hmiss_sum, hsing_sum] at hsum_le
    omega
  -- Step 2: Sum singletons over pegs via rows: `∑ i, sing i ≤ q + ∑_{r ∈ M_*} (|S(r)| - 1)`.
  let Mstar : Finset (Fin q) := Finset.univ.filter (fun r : Fin q => B.IsMulti r)
  have hsing_tot : ∑ i : Fin d, sing i = ∑ r : Fin q, (B.singletonPegs r).card := by
    simp only [sing, Finset.card_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl ?_
    intro r _
    simp
  have hsing_le : ∑ r : Fin q, (B.singletonPegs r).card ≤
      q + ∑ r ∈ Mstar, ((B.singletonPegs r).card - 1) := by
    have hpt : ∀ r : Fin q,
        (B.singletonPegs r).card ≤
          1 + (if r ∈ Mstar then (B.singletonPegs r).card - 1 else 0) := by
      intro r
      by_cases hm : r ∈ Mstar
      · have h2 : 2 ≤ (B.singletonPegs r).card := (Finset.mem_filter.mp hm).2
        simp [hm]; omega
      · have hlt : (B.singletonPegs r).card < 2 := by
          by_contra hge
          exact hm (Finset.mem_filter.mpr ⟨Finset.mem_univ r, by unfold Board.IsMulti; omega⟩)
        simp [hm]; omega
    have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin q))) (fun r _ => hpt r)
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, mul_one, Finset.sum_ite_mem, Finset.univ_inter] at hsum
    exact hsum
  -- Step 3: Forest edge bound on `B.singletonBipartite` gives `M + ∑_{r ∈ M_*} (|S(r)| - 1) ≤ d`.
  have hacyc : B.singletonBipartite.IsAcyclic := bipartite_singleton_forest B ha hB
  let V := Fin d ⊕ Option {r : Fin q // B.IsMulti r}
  have : Nonempty V := ⟨Sum.inr none⟩
  have hforest : B.singletonBipartite.edgeFinset.card + 1 ≤ Fintype.card V :=
    acyclic_card_edgeFinset_add_one_le B.singletonBipartite hacyc
  have hVcard : Fintype.card V = d + 1 + Mstar.card := by
    simp only [V, Fintype.card_sum, Fintype.card_fin, Fintype.card_option,
      Fintype.card_subtype, Mstar]
    omega
  -- Count edges of `B.singletonBipartite` via `Fin d × Option {r // B.IsMulti r}` pairs where `Adj`.
  let E_pairs : Finset (Fin d × Option {r : Fin q // B.IsMulti r}) :=
    Finset.univ.filter (fun po => B.singletonBipartite.Adj (Sum.inl po.1) (Sum.inr po.2))
  have hE_eq : E_pairs.card = B.singletonBipartite.edgeFinset.card := by
    refine Finset.card_bij (fun po _ => s(Sum.inl po.1, Sum.inr po.2)) ?_ ?_ ?_
    · intro po hpo
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
      exact (Finset.mem_filter.mp hpo).2
    · intro po₁ _ po₂ _ heq
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨h1, h2⟩ | ⟨h1, _⟩
      · exact Prod.ext (Sum.inl.inj h1) (Sum.inr.inj h2)
      · exact False.elim (Sum.inl_ne_inr h1)
    · intro e he
      rw [SimpleGraph.mem_edgeFinset] at he
      induction e using Sym2.ind with
      | _ u w =>
        rw [SimpleGraph.mem_edgeSet] at he
        rcases u with p | o <;> rcases w with p' | o'
        · exact False.elim (by simp [Board.singletonBipartite] at he)
        · exact ⟨(p, o'), Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩, rfl⟩
        · exact ⟨(p', o), Finset.mem_filter.mpr ⟨Finset.mem_univ _, SimpleGraph.Adj.symm he⟩,
            Sym2.eq_swap⟩
        · exact False.elim (by simp [Board.singletonBipartite] at he)
  have hE_count : E_pairs.card =
      (∑ i : Fin d, miss i) + ∑ r ∈ Mstar, (B.singletonPegs r).card := by
    have hsplit : E_pairs.card =
        (E_pairs.filter (fun po => po.2.isNone)).card +
        (E_pairs.filter (fun po => po.2.isSome)).card := by
      have hdisj : Disjoint (E_pairs.filter (fun po => po.2.isNone))
          (E_pairs.filter (fun po => po.2.isSome)) := by
        rw [Finset.disjoint_left]
        intro po h1 h2
        simp only [Finset.mem_filter] at h1 h2
        cases h : po.2 <;> simp [h] at h1 h2
      rw [← Finset.card_union_of_disjoint hdisj]
      congr 1; ext po
      simp only [Finset.mem_union, Finset.mem_filter]
      cases _ : po.2 <;> simp
    have hnone : (E_pairs.filter (fun po => po.2.isNone)).card = ∑ i : Fin d, miss i := by
      have h1 : ∑ i : Fin d, miss i =
          (Finset.univ.filter (fun i : Fin d => ∃ c : Fin (a i), B.colorClass i c = ∅)).card := by
        simp [miss, Finset.sum_boole]
      rw [h1]
      refine Finset.card_bij (fun po _ => po.1) ?_ ?_ ?_
      · intro po hpo
        simp only [E_pairs, Finset.mem_filter, Finset.mem_univ, true_and] at hpo
        rcases po with ⟨p, o⟩
        cases o with
        | none => exact Finset.mem_filter.mpr ⟨Finset.mem_univ p, hpo.1⟩
        | some _ => simp at hpo
      · intro po₁ h1 po₂ h2 heq
        rcases po₁ with ⟨p₁, o₁⟩
        rcases po₂ with ⟨p₂, o₂⟩
        dsimp only at heq
        simp only [Finset.mem_filter] at h1 h2
        cases o₁ <;> cases o₂ <;> simp at h1 h2
        exact Prod.ext heq rfl
      · intro p hp
        refine ⟨(p, none), ?_, rfl⟩
        simp only [E_pairs, Finset.mem_filter, Finset.mem_univ, true_and, Option.isNone_none,
          and_true]
        exact (Finset.mem_filter.mp hp).2
    have hsome : (E_pairs.filter (fun po => po.2.isSome)).card =
        ∑ r ∈ Mstar, (B.singletonPegs r).card := by
      have hsigma :
          (Finset.univ.sigma (fun r : {r : Fin q // B.IsMulti r} => B.singletonPegs r.1)).card =
          ∑ r ∈ Mstar, (B.singletonPegs r).card := by
        rw [Finset.card_sigma]
        refine Finset.sum_bij (fun r _ => r.1) ?_ ?_ ?_ ?_
        · intro r _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ r.1, r.2⟩
        · intro r₁ _ r₂ _ h; exact Subtype.ext h
        · intro r hr; exact ⟨⟨r, (Finset.mem_filter.mp hr).2⟩, Finset.mem_univ _, rfl⟩
        · intro _ _; rfl
      rw [← hsigma]
      refine Finset.card_bij (fun po hpo =>
          match h : po.2 with
          | some r => ⟨r, po.1⟩
          | none => False.elim (by
              have hs := (Finset.mem_filter.mp hpo).2
              rw [h] at hs; simp at hs))
        ?_ ?_ ?_
      · intro po hpo
        rcases po with ⟨p, o⟩
        cases o with
        | none => simp at hpo
        | some r =>
          simp only [E_pairs, Finset.mem_filter, Finset.mem_univ, true_and] at hpo
          exact Finset.mem_sigma.mpr ⟨Finset.mem_univ r, hpo.1⟩
      · intro po₁ h1 po₂ h2 heq
        rcases po₁ with ⟨p₁, o₁⟩
        rcases po₂ with ⟨p₂, o₂⟩
        cases o₁ <;> cases o₂ <;> simp at h1 h2 heq
        exact Prod.ext heq.2 (congrArg some heq.1)
      · rintro ⟨r, p⟩ hrp
        have hp : p ∈ B.singletonPegs r.1 := (Finset.mem_sigma.mp hrp).2
        refine ⟨(p, some r), ?_, rfl⟩
        simp only [E_pairs, Finset.mem_filter, Finset.mem_univ, true_and, Option.isSome_some,
          and_true]
        exact hp
    rw [hsplit, hnone, hsome]
  -- Combine `hE_count`, `hE_eq`, `hforest`, `hVcard` into `M + ∑_{M_*} (|S(r)| - 1) ≤ d`.
  have hM_le_d : ∑ i : Fin d, miss i ≤ d := by
    calc
      ∑ i : Fin d, miss i ≤ ∑ _i : Fin d, 1 := by
        refine Finset.sum_le_sum ?_
        intro i _; unfold miss; split_ifs <;> omega
      _ = d := by simp
  have hMstar_sum :
      (∑ r ∈ Mstar, ((B.singletonPegs r).card - 1)) + Mstar.card =
      ∑ r ∈ Mstar, (B.singletonPegs r).card := by
    have hcard1 : Mstar.card = ∑ _r ∈ Mstar, 1 := by simp
    rw [hcard1, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro r hr
    have h2 : 2 ≤ (B.singletonPegs r).card := (Finset.mem_filter.mp hr).2
    omega
  rw [hVcard, ← hE_eq, hE_count] at hforest
  have hforest_sum :
      (∑ i : Fin d, miss i) + ∑ r ∈ Mstar, ((B.singletonPegs r).card - 1) ≤ d := by
    omega
  -- Sum `hpeg` over all `i : Fin d` and conclude.
  have hsum_peg := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin d))) (fun i _ => hpeg i)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul] at hsum_peg
  have hq_mul : (d + 1) * D d a = d * q + q := by
    change (d + 1) * q = d * q + q
    ring
  omega

/-- Elementary self-contained 3-factor projection lower bound `P_4(u, v, A) - 3/2 ≤ D_3(u, v, A)`. -/
theorem d3_projection_lower (u v A : ℕ) (hu : 1 ≤ u) (huv : u ≤ v) (hvA : v ≤ A) :
    P4 u v A - 3 / 2 ≤ (D 3 ![u, v, A] : ℝ) := by
  have hv : 1 ≤ v := le_trans hu huv
  have hA : 1 ≤ A := le_trans hv hvA
  have ha3 : ∀ i : Fin 3, 1 ≤ ![u, v, A] i := by
    intro i; fin_cases i <;> simpa using ‹1 ≤ _›
  -- Bound 1: `A - 1 ≤ D 3 ![u, v, A]`
  have h1 : (A : ℝ) - 3 / 2 ≤ (D 3 ![u, v, A] : ℝ) := by
    obtain ⟨B, hB⟩ := exists_board_card_eq_D 3 ![u, v, A]
    have hle := order_sub_one_le_of_resolves ha3 hB 2
    simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at hle
    have hleR : (A : ℝ) - 1 ≤ (D 3 ![u, v, A] : ℝ) := by
      have : A ≤ D 3 ![u, v, A] + 1 := by omega
      exact_mod_cast (show (A : ℝ) - 1 ≤ (D 3 ![u, v, A] : ℝ) by
        have hR : (A : ℝ) ≤ (D 3 ![u, v, A] : ℝ) + 1 := by exact_mod_cast this
        linarith)
    linarith
  -- Bound 2: `2*(v + A)/3 - 3/2 ≤ D 2 ![v, A] ≤ D 3 ![u, v, A]`
  have h2 : 2 * ((v : ℝ) + (A : ℝ)) / 3 - 3 / 2 ≤ (D 3 ![u, v, A] : ℝ) := by
    let ι : Fin 2 ↪ Fin 3 :=
      ⟨fun j => ⟨j.val + 1, by omega⟩, fun j₁ j₂ h => Fin.ext (by
        have := congrArg Fin.val h; dsimp at this; omega)⟩
    have hcomp : ![u, v, A] ∘ ι = ![v, A] := by
      ext j; fin_cases j <;> rfl
    have hproj : D 2 ![v, A] ≤ D 3 ![u, v, A] := by
      rw [← hcomp]
      exact project_le ι ![u, v, A] ha3
    have ha2 : ∀ i : Fin 2, 1 ≤ ![v, A] i := by
      intro i; fin_cases i <;> simpa using ‹1 ≤ _›
    have hfor2 := forest_lower_bound ![v, A] ha2
    have hfor2' : 2 * (v + A) ≤ 3 * D 2 ![v, A] + 4 := by
      simpa [Fin.sum_univ_two] using hfor2
    have hR : 2 * ((v : ℝ) + (A : ℝ)) ≤ 3 * (D 3 ![u, v, A] : ℝ) + 4 := by
      exact_mod_cast (show 2 * (v + A) ≤ 3 * D 3 ![u, v, A] + 4 by omega)
    linarith
  -- Bound 3: `(u + v + A)/2 - 3/2 ≤ D 3 ![u, v, A]`
  have h3 : ((u : ℝ) + (v : ℝ) + (A : ℝ)) / 2 - 3 / 2 ≤ (D 3 ![u, v, A] : ℝ) := by
    have hfor3 := forest_lower_bound ![u, v, A] ha3
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at hfor3
    have hR : 2 * ((u : ℝ) + (v : ℝ) + (A : ℝ)) ≤ 4 * (D 3 ![u, v, A] : ℝ) + 6 := by
      exact_mod_cast (show 2 * (u + v + A) ≤ 4 * D 3 ![u, v, A] + 6 by omega)
    linarith
  unfold P4
  have hmax : max (A : ℝ) (max (2 * ((v : ℝ) + (A : ℝ)) / 3)
      (((u : ℝ) + (v : ℝ) + (A : ℝ)) / 2)) ≤ (D 3 ![u, v, A] : ℝ) + 3 / 2 :=
    max_le (by linarith) (max_le (by linarith) (by linarith))
  linarith

end Hamming.Core
