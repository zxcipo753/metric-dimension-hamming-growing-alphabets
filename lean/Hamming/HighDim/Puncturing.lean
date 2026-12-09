module

public import Hamming.SpecGate
public import Hamming.Contracts
public import Hamming.HighDim.WordGroup
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Max

@[expose] public section

/-!
# Puncturing a Graph of Matchings (`Section 8.1`)

Given `CoreContract` and `d ≥ 2`, this module takes the finite involution group `(G, σ)`
from `wordGroupContract d (2 * d)`, punctures a maximal `> 2d`-separated hole set `H ⊆ G`
from the right Cayley graph, proves the resulting diagonal board is repeatable via a
longest-simple-path argument, and deduces:
- `2 / ballBound d (2 * d) ≤ 2 - c_d`, hence `c_d < 2`, and
- `Real.log (1 / (2 - c_d)) ≤ 4 * (d * Real.log d)`.
-/

namespace Hamming.HighDim

open Hamming.SpecGate Hamming.Contracts

section CayleyBasic

variable {d : ℕ} {G : Type} [Group G]
variable (σ : Fin d → G)

private theorem prod_reverse_mul (hinv : ∀ p, σ p * σ p = 1) :
    ∀ w : List (Fin d), ((w.reverse).map σ).prod * (w.map σ).prod = 1
  | [] => by simp
  | a :: t => by
    have ih := prod_reverse_mul hinv t
    rw [List.reverse_cons, List.map_append, List.map_singleton, List.prod_append,
      List.prod_singleton, List.map_cons, List.prod_cons]
    calc
      ((t.reverse).map σ).prod * σ a * (σ a * (t.map σ).prod)
          = ((t.reverse).map σ).prod * (σ a * σ a) * (t.map σ).prod := by group
      _ = ((t.reverse).map σ).prod * (t.map σ).prod := by rw [hinv a, mul_one]
      _ = 1 := ih

private theorem mul_prod_reverse (hinv : ∀ p, σ p * σ p = 1) (w : List (Fin d)) :
    (w.map σ).prod * ((w.reverse).map σ).prod = 1 := by
  have h := prod_reverse_mul σ hinv w.reverse
  simpa using h

private theorem sigma_injective (hd : 2 ≤ d) (hinv : ∀ p, σ p * σ p = 1)
    (hgirth : ∀ w : List (Fin d), 1 ≤ w.length → w.length ≤ 2 * d → IsReducedWord w →
      (w.map σ).prod ≠ 1) :
    Function.Injective σ := by
  intro p q hpq
  by_contra hne
  have hred : IsReducedWord [p, q] := ⟨hne, trivial⟩
  have hne1 := hgirth [p, q] (by simp) (by simp; omega) hred
  apply hne1
  simp [hpq, hinv q]

/-- Equivalence relation identifying endpoints of each label-`p` matching edge `{x, x * σ p}`. -/
private def pairSetoid (hinv : ∀ p, σ p * σ p = 1) (p : Fin d) : Setoid G where
  r x y := x = y ∨ y = x * σ p
  iseqv := {
    refl := fun _ => Or.inl rfl
    symm := by
      rintro x y (rfl | rfl)
      · exact Or.inl rfl
      · exact Or.inr (by rw [mul_assoc, hinv p, mul_one])
    trans := by
      rintro x y z (rfl | rfl) (rfl | rfl)
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact Or.inr rfl
      · exact Or.inl (by rw [mul_assoc, hinv p, mul_one])
  }

/-- Reachability within `2 * d` reduced steps in the right Cayley graph. -/
private def WithinDist2d (u v : G) : Prop :=
  ∃ w : List (Fin d), w.length ≤ 2 * d ∧ IsReducedWord w ∧ u * (w.map σ).prod = v

private theorem withinDist2d_refl (u : G) : WithinDist2d σ u u :=
  ⟨[], Nat.zero_le _, trivial, by simp⟩

private theorem withinDist2d_symm (hinv : ∀ p, σ p * σ p = 1) {u v : G}
    (h : WithinDist2d σ u v) : WithinDist2d σ v u := by
  rcases h with ⟨w, hlen, hred, heq⟩
  refine ⟨w.reverse, by simpa using hlen, isReducedWord_reverse w hred, ?_⟩
  rw [← heq, mul_assoc, mul_prod_reverse σ hinv w, mul_one]

end CayleyBasic

section CayleyFinite

variable {d : ℕ} {G : Type} [Group G] [Fintype G] [DecidableEq G]
variable (σ : Fin d → G)

private theorem card_quotient_pairSetoid (hinv : ∀ p, σ p * σ p = 1) (hne1 : ∀ p, σ p ≠ 1)
    (p : Fin d) :
    letI : DecidableRel (pairSetoid σ hinv p).r :=
      fun x y => inferInstanceAs (Decidable (x = y ∨ y = x * σ p))
    2 * Fintype.card (Quotient (pairSetoid σ hinv p)) = Fintype.card G := by
  let _ : DecidableRel (pairSetoid σ hinv p).r :=
    fun x y => inferInstanceAs (Decidable (x = y ∨ y = x * σ p))
  let s := pairSetoid σ hinv p
  let f : G → Quotient s := Quotient.mk s
  have hfib : ∀ q : Quotient s, (Finset.univ.filter (fun x : G => f x = q)).card = 2 := by
    intro q
    induction q using Quotient.inductionOn with
    | h x =>
      have hset : Finset.univ.filter (fun y : G => f y = Quotient.mk s x) = {x, x * σ p} := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, f]
        rw [Quotient.eq]
        change (y = x ∨ x = y * σ p) ↔ y = x ∨ y = x * σ p
        constructor
        · rintro (rfl | h)
          · exact Or.inl rfl
          · exact Or.inr (by rw [h, mul_assoc, hinv p, mul_one])
        · rintro (rfl | rfl)
          · exact Or.inl rfl
          · exact Or.inr (by rw [mul_assoc, hinv p, mul_one])
      rw [hset, Finset.card_pair]
      intro hxx
      apply hne1 p
      have h1 : x * 1 = x * σ p := by simpa using hxx
      exact (mul_left_cancel h1).symm
  have hsum := Finset.card_eq_sum_card_fiberwise (f := f) (s := Finset.univ) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _)
  rw [Finset.card_univ] at hsum
  rw [hsum, Finset.sum_congr rfl (fun q _ => hfib q), Finset.sum_const, Finset.card_univ,
    smul_eq_mul, mul_comm]

private theorem card_ball2d_le (u : G) :
    letI := Classical.decPred (WithinDist2d σ u)
    (Finset.univ.filter (fun v : G => WithinDist2d σ u v)).card ≤ ballBound d (2 * d) := by
  classical
  have hsub :
      Finset.univ.filter (fun v : G => WithinDist2d σ u v) ⊆
        (Finset.univ : Finset (ReducedWord d (2 * d))).image (fun w => u * (w.1.map σ).prod) := by
    intro v hv
    rcases (Finset.mem_filter.mp hv).2 with ⟨w, hlen, hred, heq⟩
    exact Finset.mem_image.mpr ⟨⟨w, hlen, hred⟩, Finset.mem_univ _, heq⟩
  calc
    (Finset.univ.filter (fun v : G => WithinDist2d σ u v)).card
        ≤ ((Finset.univ : Finset (ReducedWord d (2 * d))).image
            (fun w => u * (w.1.map σ).prod)).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (ReducedWord d (2 * d))).card := Finset.card_image_le
    _ = Fintype.card (ReducedWord d (2 * d)) := Finset.card_univ
    _ = ballBound d (2 * d) := card_reducedWord d (2 * d)

/-- A hole set is `> 2d`-separated if no two distinct holes are within `2d` reduced steps. -/
private def IsSeparated (H : Finset G) : Prop :=
  ∀ x ∈ H, ∀ y ∈ H, x ≠ y → ¬ WithinDist2d σ x y

private theorem exists_maximal_separated (hinv : ∀ p, σ p * σ p = 1) :
    ∃ H : Finset G, IsSeparated σ H ∧ ∀ v : G, ∃ h ∈ H, WithinDist2d σ h v := by
  classical
  let cands : Finset (Finset G) := Finset.univ.filter (IsSeparated σ)
  have hne : cands.Nonempty := by
    refine ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    intro x hx; exact False.elim (Finset.notMem_empty x hx)
  obtain ⟨H, hHmem, hHmax⟩ := Finset.exists_max_image cands Finset.card hne
  have hHsep : IsSeparated σ H := (Finset.mem_filter.mp hHmem).2
  refine ⟨H, hHsep, ?_⟩
  intro v
  by_contra hno
  push Not at hno
  have hvnot : v ∉ H := fun hv => hno v hv (withinDist2d_refl σ v)
  have hinsSep : IsSeparated σ (insert v H) := by
    intro x hx y hy hxy
    rcases Finset.mem_insert.mp hx with rfl | hxH <;>
      rcases Finset.mem_insert.mp hy with rfl | hyH
    · exact False.elim (hxy rfl)
    · intro hdist
      exact hno y hyH (withinDist2d_symm σ hinv hdist)
    · exact hno x hxH
    · exact hHsep x hxH y hyH hxy
  have hinsMem : insert v H ∈ cands := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hinsSep⟩
  have hle : (insert v H).card ≤ H.card := hHmax (insert v H) hinsMem
  rw [Finset.card_insert_of_notMem hvnot] at hle
  omega

end CayleyFinite

/-- Punctured Cayley construction: for every `d ≥ 2`, there exists a repeatable diagonal board
on `a ≥ 2` colors and `q` rows with `2 * a ≤ (2 * a - q) * ballBound d (2 * d)`. -/
theorem exists_punctured_repeatable_board {d : ℕ} (hd : 2 ≤ d) :
    ∃ a q : ℕ, 2 ≤ a ∧ q ≤ 2 * a ∧
      2 * a ≤ (2 * a - q) * ballBound d (2 * d) ∧
      ∃ B : Board d (fun _ => a) q, B.IsRepeatable := by
  classical
  obtain ⟨G, hGrp, hFin, hDec, σ, hinv, hne1, hgirth⟩ :=
    wordGroupContract d (2 * d) hd (by omega)
  let _ : Group G := hGrp
  let _ : Fintype G := hFin
  let _ : DecidableEq G := hDec
  have hσinj : Function.Injective σ := sigma_injective σ hd hinv hgirth
  let p0 : Fin d := ⟨0, by omega⟩
  let p1 : Fin d := ⟨1, by omega⟩
  let a : ℕ := Fintype.card G / 2
  have h2a : 2 * a = Fintype.card G := by
    have h0 := card_quotient_pairSetoid σ hinv hne1 p0
    omega
  have ha2 : 2 ≤ a := by
    have hcard3 : 3 ≤ Fintype.card G := by
      have hsub : ({(1 : G), σ p0, σ p1} : Finset G) ⊆ Finset.univ := Finset.subset_univ _
      have h01 : σ p0 ≠ σ p1 := fun heq => by
        have hp : p0 = p1 := hσinj heq
        have hv := congrArg Fin.val hp
        simp [p0, p1] at hv
      have hcard : ({(1 : G), σ p0, σ p1} : Finset G).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_pair h01]
        simp [Ne.symm (hne1 p0), Ne.symm (hne1 p1)]
      calc
        3 = ({(1 : G), σ p0, σ p1} : Finset G).card := hcard.symm
        _ ≤ (Finset.univ : Finset G).card := Finset.card_le_card hsub
        _ = Fintype.card G := Finset.card_univ
    omega
  let _ : ∀ p : Fin d, DecidableRel (pairSetoid σ hinv p).r :=
    fun p x y => inferInstanceAs (Decidable (x = y ∨ y = x * σ p))
  have hqcard : ∀ p : Fin d, Fintype.card (Quotient (pairSetoid σ hinv p)) = a := by
    intro p
    have hp := card_quotient_pairSetoid σ hinv hne1 p
    omega
  let colorEquiv : ∀ p : Fin d, Quotient (pairSetoid σ hinv p) ≃ Fin a :=
    fun p => Fintype.equivFinOfCardEq (hqcard p)
  obtain ⟨H, hHsep, hHcov⟩ := exists_maximal_separated σ hinv
  let R : Finset G := Finset.univ \ H
  let q : ℕ := R.card
  have hq_add : q + H.card = 2 * a := by
    have hcard : (Finset.univ \ H).card = (Finset.univ : Finset G).card - H.card := by
      rw [Finset.card_sdiff, Finset.inter_univ]
    have hle : H.card ≤ Fintype.card G := Finset.card_le_univ H
    simp only [Finset.card_univ] at hcard
    change (Finset.univ \ H).card + H.card = 2 * a
    omega
  have hq_le : q ≤ 2 * a := by omega
  have hcov_card : 2 * a ≤ H.card * ballBound d (2 * d) := by
    let ball : G → Finset G := fun h => Finset.univ.filter (fun v : G => WithinDist2d σ h v)
    have hsub : (Finset.univ : Finset G) ⊆ H.biUnion ball := by
      intro v _
      rcases hHcov v with ⟨h, hh, hdist⟩
      exact Finset.mem_biUnion.mpr ⟨h, hh, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hdist⟩⟩
    calc
      2 * a = Fintype.card G := h2a
      _ = (Finset.univ : Finset G).card := Finset.card_univ.symm
      _ ≤ (H.biUnion ball).card := Finset.card_le_card hsub
      _ ≤ ∑ h ∈ H, (ball h).card := Finset.card_biUnion_le
      _ ≤ ∑ _h ∈ H, ballBound d (2 * d) :=
          Finset.sum_le_sum (fun h _ => card_ball2d_le σ h)
      _ = H.card * ballBound d (2 * d) := by simp
  have hdiff : 2 * a - q = H.card := by omega
  let rowEquiv : Fin q ≃ {x : G // x ∈ R} :=
    (Fintype.equivFinOfCardEq (by simp [q])).symm
  let B : Board d (fun _ => a) q :=
    fun r p => colorEquiv p (Quotient.mk (pairSetoid σ hinv p) (rowEquiv r).1)
  -- Core claim: `B` has no partial relation at all.
  have hNoPar : ∀ M N : Finset (Fin d), ¬ B.HasPartialRel M N := by
    intro M N hPar
    rcases hPar with ⟨f, g, hne, hdiff_fg, hsum⟩
    let Sel : Finset (Fin d × Bool) :=
      M.image (fun p => (p, true)) ∪ N.image (fun p => (p, false))
    have hSel_ne : Sel.Nonempty := by
      rcases hne with ⟨p, hp⟩ | ⟨p, hp⟩
      · exact ⟨(p, true), Finset.mem_union_left _ (Finset.mem_image.mpr ⟨p, hp, rfl⟩)⟩
      · exact ⟨(p, false), Finset.mem_union_right _ (Finset.mem_image.mpr ⟨p, hp, rfl⟩)⟩
    have hSel_card : Sel.card ≤ 2 * d := by
      calc
        Sel.card ≤ (M.image (fun p => (p, true))).card + (N.image (fun p => (p, false))).card :=
          Finset.card_union_le _ _
        _ ≤ M.card + N.card := Nat.add_le_add Finset.card_image_le Finset.card_image_le
        _ ≤ d + d := Nat.add_le_add (by simpa using Finset.card_le_univ M)
            (by simpa using Finset.card_le_univ N)
        _ = 2 * d := by omega
    let selColor : Fin d × Bool → Fin a := fun e =>
      if h : e.2 = true then
        if hm : e.1 ∈ M then f e.1 hm else ⟨0, by omega⟩
      else
        if hn : e.1 ∈ N then g e.1 hn else ⟨0, by omega⟩
    let selClass : Fin d × Bool → Finset G := fun e =>
      Finset.univ.filter (fun x : G =>
        colorEquiv e.1 (Quotient.mk (pairSetoid σ hinv e.1) x) = selColor e)
    have hmem_selClass_iff : ∀ e : Fin d × Bool, ∀ x y : G,
        x ∈ selClass e → (y ∈ selClass e ↔ y = x ∨ y = x * σ e.1) := by
      intro e x y hx
      simp only [selClass, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      constructor
      · intro hy
        have hq : Quotient.mk (pairSetoid σ hinv e.1) y = Quotient.mk (pairSetoid σ hinv e.1) x :=
          (colorEquiv e.1).injective (hy.trans hx.symm)
        have hr : y = x ∨ x = y * σ e.1 := Quotient.exact hq
        rcases hr with rfl | hxy
        · exact Or.inl rfl
        · exact Or.inr (by rw [hxy, mul_assoc, hinv e.1, mul_one])
      · intro hy
        have hq : Quotient.mk (pairSetoid σ hinv e.1) y = Quotient.mk (pairSetoid σ hinv e.1) x := by
          apply Quotient.sound
          rcases hy with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (by rw [mul_assoc, hinv e.1, mul_one])
        rw [hq, hx]
    have hselClass_ne : ∀ e : Fin d × Bool, (selClass e).Nonempty := by
      intro e
      obtain ⟨q₀, hq₀⟩ := (colorEquiv e.1).surjective (selColor e)
      induction q₀ using Quotient.inductionOn with
      | h x =>
        exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hq₀⟩⟩
    have hsel_diff_same_label : ∀ e₁ ∈ Sel, ∀ e₂ ∈ Sel, e₁.1 = e₂.1 → e₁ ≠ e₂ →
        selColor e₁ ≠ selColor e₂ := by
      intro e₁ he₁ e₂ he₂ hp hne_e
      rcases e₁ with ⟨p₁, b₁⟩
      rcases e₂ with ⟨p₂, b₂⟩
      dsimp at hp
      subst hp
      cases b₁ <;> cases b₂
      · exact False.elim (hne_e rfl)
      · have hpN : p₁ ∈ N := by
          rcases Finset.mem_union.mp he₁ with h1 | h1
          · rcases Finset.mem_image.mp h1 with ⟨_, _, heq⟩; simp at heq
          · rcases Finset.mem_image.mp h1 with ⟨p', hp', heq⟩
            simp only [Prod.mk.injEq, and_true] at heq; exact heq ▸ hp'
        have hpM : p₁ ∈ M := by
          rcases Finset.mem_union.mp he₂ with h2 | h2
          · rcases Finset.mem_image.mp h2 with ⟨p', hp', heq⟩
            simp only [Prod.mk.injEq, and_true] at heq; exact heq ▸ hp'
          · rcases Finset.mem_image.mp h2 with ⟨_, _, heq⟩; simp at heq
        simp only [selColor, hpM, hpN, ↓reduceDIte, Bool.false_eq_true]
        exact (hdiff_fg p₁ hpM hpN).symm
      · have hpM : p₁ ∈ M := by
          rcases Finset.mem_union.mp he₁ with h1 | h1
          · rcases Finset.mem_image.mp h1 with ⟨p', hp', heq⟩
            simp only [Prod.mk.injEq, and_true] at heq; exact heq ▸ hp'
          · rcases Finset.mem_image.mp h1 with ⟨_, _, heq⟩; simp at heq
        have hpN : p₁ ∈ N := by
          rcases Finset.mem_union.mp he₂ with h2 | h2
          · rcases Finset.mem_image.mp h2 with ⟨_, _, heq⟩; simp at heq
          · rcases Finset.mem_image.mp h2 with ⟨p', hp', heq⟩
            simp only [Prod.mk.injEq, and_true] at heq; exact heq ▸ hp'
        simp only [selColor, hpM, hpN, ↓reduceDIte, Bool.false_eq_true]
        exact hdiff_fg p₁ hpM hpN
      · exact False.elim (hne_e rfl)
    let SAdj : G → G → Prop := fun u v =>
      u ≠ v ∧ ∃ e ∈ Sel, u ∈ selClass e ∧ v ∈ selClass e
    have hSAdj_symm : ∀ {u v : G}, SAdj u v → SAdj v u := by
      rintro u v ⟨hne_uv, e, he, hu, hv⟩
      exact ⟨hne_uv.symm, e, he, hv, hu⟩
    have hSAdj_step : ∀ {u v : G} {e : Fin d × Bool},
        u ≠ v → u ∈ selClass e → v ∈ selClass e → v = u * σ e.1 := by
      intro u v e hne_uv hu hv
      rcases (hmem_selClass_iff e u v hu).mp hv with rfl | hstep
      · exact False.elim (hne_uv rfl)
      · exact hstep
    have hSAdj_edge_unique : ∀ {u v : G} {e₁ e₂ : Fin d × Bool},
        u ≠ v → e₁ ∈ Sel → e₂ ∈ Sel →
        u ∈ selClass e₁ → v ∈ selClass e₁ →
        u ∈ selClass e₂ → v ∈ selClass e₂ → e₁ = e₂ := by
      intro u v e₁ e₂ hne_uv he₁ he₂ hu₁ hv₁ hu₂ hv₂
      have h1 := hSAdj_step hne_uv hu₁ hv₁
      have h2 := hSAdj_step hne_uv hu₂ hv₂
      have hσeq : σ e₁.1 = σ e₂.1 := mul_left_cancel (h1.symm.trans h2)
      have hp : e₁.1 = e₂.1 := hσinj hσeq
      by_contra hne_e
      have hcdiff := hsel_diff_same_label e₁ he₁ e₂ he₂ hp hne_e
      have hc1 : colorEquiv e₁.1 (Quotient.mk (pairSetoid σ hinv e₁.1) u) = selColor e₁ :=
        (Finset.mem_filter.mp hu₁).2
      have hc2 : colorEquiv e₂.1 (Quotient.mk (pairSetoid σ hinv e₂.1) u) = selColor e₂ :=
        (Finset.mem_filter.mp hu₂).2
      rw [← hp] at hc2
      exact hcdiff (hc1.symm.trans hc2)
    have hNoLeafInR : ∀ x : G, x ∈ R →
        ¬ (∃ y : G, SAdj x y ∧ ∀ z : G, SAdj x z → z = y) := by
      intro x hxR ⟨y, hxy, huniq⟩
      let inc : Finset (Fin d × Bool) := Sel.filter (fun e => x ∈ selClass e)
      have hinc_card : inc.card = 1 := by
        rcases hxy with ⟨hne_xy, e₀, he₀, hx₀, hy₀⟩
        have hset : inc = {e₀} := by
          ext e
          simp only [inc, Finset.mem_filter, Finset.mem_singleton]
          constructor
          · rintro ⟨he, hxe⟩
            have hne_step : x ≠ x * σ e.1 := fun heq => by
              have h1 : x * 1 = x * σ e.1 := by simpa using heq
              exact hne1 e.1 (mul_left_cancel h1).symm
            have hmem_step : x * σ e.1 ∈ selClass e :=
              (hmem_selClass_iff e x (x * σ e.1) hxe).mpr (Or.inr rfl)
            have hadj : SAdj x (x * σ e.1) := ⟨hne_step, e, he, hxe, hmem_step⟩
            have hyeq : x * σ e.1 = y := huniq (x * σ e.1) hadj
            exact hSAdj_edge_unique hne_xy he he₀ hxe (hyeq ▸ hmem_step) hx₀ hy₀
          · rintro rfl
            exact ⟨he₀, hx₀⟩
        rw [hset, Finset.card_singleton]
      let r : Fin q := rowEquiv.symm ⟨x, hxR⟩
      have hrx : (rowEquiv r).1 = x := by simp [r]
      have hsum_r := hsum r
      have hL :
          ∑ p ∈ M.attach, B.colorInd p.1 (f p.1 p.2) r =
            ((inc.filter (fun e => e.2 = true)).card : ℤ) := by
        have hfilt :
            (M.attach.filter (fun p => B r p.1 = f p.1 p.2)).card =
              (inc.filter (fun e => e.2 = true)).card := by
          refine Finset.card_bij (fun p _ => (p.1, true)) ?_ ?_ ?_
          · intro p hp
            have hcond : B r p.1 = f p.1 p.2 := (Finset.mem_filter.mp hp).2
            simp only [inc, Sel, Finset.mem_filter, Finset.mem_union, Finset.mem_image]
            refine ⟨⟨Or.inl ⟨p.1, p.2, rfl⟩, ?_⟩, trivial⟩
            simp only [selClass, Finset.mem_filter, Finset.mem_univ, true_and, selColor, p.2,
              ↓reduceDIte]
            simpa [B, hrx] using hcond
          · intro p₁ _ p₂ _ heq
            exact Subtype.ext (congrArg Prod.fst heq)
          · intro e he
            simp only [inc, Sel, Finset.mem_filter, Finset.mem_union, Finset.mem_image] at he
            rcases he with ⟨⟨hmem, hxe⟩, hbt⟩
            rcases e with ⟨p, b⟩
            dsimp at hbt
            subst hbt
            have hpM : p ∈ M := by
              rcases hmem with ⟨p', hp', heq⟩ | ⟨_, _, heq⟩
              · simp only [Prod.mk.injEq, and_true] at heq; exact heq ▸ hp'
              · simp at heq
            refine ⟨⟨p, hpM⟩, ?_, rfl⟩
            simp only [Finset.mem_filter, Finset.mem_attach, true_and]
            simp only [selClass, Finset.mem_filter, Finset.mem_univ, true_and, selColor, hpM,
              ↓reduceDIte] at hxe
            simpa [B, hrx] using hxe
        rw [← hfilt, Finset.card_filter]
        push_cast
        refine Finset.sum_congr rfl ?_
        intro p _
        simp [Board.colorInd]
      have hR :
          ∑ p ∈ N.attach, B.colorInd p.1 (g p.1 p.2) r =
            ((inc.filter (fun e => e.2 = false)).card : ℤ) := by
        have hfilt :
            (N.attach.filter (fun p => B r p.1 = g p.1 p.2)).card =
              (inc.filter (fun e => e.2 = false)).card := by
          refine Finset.card_bij (fun p _ => (p.1, false)) ?_ ?_ ?_
          · intro p hp
            have hcond : B r p.1 = g p.1 p.2 := (Finset.mem_filter.mp hp).2
            simp only [inc, Sel, Finset.mem_filter, Finset.mem_union, Finset.mem_image]
            refine ⟨⟨Or.inr ⟨p.1, p.2, rfl⟩, ?_⟩, trivial⟩
            simp only [selClass, Finset.mem_filter, Finset.mem_univ, true_and, selColor, p.2,
              ↓reduceDIte, Bool.false_eq_true]
            simpa [B, hrx] using hcond
          · intro p₁ _ p₂ _ heq
            exact Subtype.ext (congrArg Prod.fst heq)
          · intro e he
            simp only [inc, Sel, Finset.mem_filter, Finset.mem_union, Finset.mem_image] at he
            rcases he with ⟨⟨hmem, hxe⟩, hbf⟩
            rcases e with ⟨p, b⟩
            dsimp at hbf
            subst hbf
            have hpN : p ∈ N := by
              rcases hmem with ⟨_, _, heq⟩ | ⟨p', hp', heq⟩
              · simp at heq
              · simp only [Prod.mk.injEq, and_true] at heq; exact heq ▸ hp'
            refine ⟨⟨p, hpN⟩, ?_, rfl⟩
            simp only [Finset.mem_filter, Finset.mem_attach, true_and]
            simp only [selClass, Finset.mem_filter, Finset.mem_univ, true_and, selColor, hpN,
              ↓reduceDIte, Bool.false_eq_true] at hxe
            simpa [B, hrx] using hxe
        rw [← hfilt, Finset.card_filter]
        push_cast
        refine Finset.sum_congr rfl ?_
        intro p _
        simp [Board.colorInd]
      rw [hL, hR] at hsum_r
      have hcard_eq :
          (inc.filter (fun e => e.2 = true)).card = (inc.filter (fun e => e.2 = false)).card :=
        Int.ofNat.inj hsum_r
      have hpart :
          (inc.filter (fun e => e.2 = true)).card + (inc.filter (fun e => e.2 = false)).card =
            inc.card := by
        rw [← Finset.card_union_of_disjoint]
        · congr 1
          ext e
          cases hb : e.2 <;> simp [hb]
        · rw [Finset.disjoint_left]
          intro e h1 h2
          have ht := (Finset.mem_filter.mp h1).2
          have hf := (Finset.mem_filter.mp h2).2
          simp [ht] at hf
      omega
    let IsSimplePath : List G → Prop := fun P =>
      P.Nodup ∧ 2 ≤ P.length ∧ ∀ (i : ℕ) (hi : i + 1 < P.length), SAdj P[i] P[i + 1]
    have hPathProps : ∀ (P : List G) (hP : IsSimplePath P),
        P.length ≤ 2 * d + 1 ∧
        ∃ (w : List (Fin d)) (_hwlen : w.length = P.length - 1), IsReducedWord w ∧
          P[0]'(by have := hP.2.1; omega) * (w.map σ).prod =
            P[P.length - 1]'(by have := hP.2.1; omega) ∧
          (∀ (i : ℕ) (hi : i + 1 < P.length),
            P[i + 1] = P[i] * σ (w[i]'(by omega))) := by
      intro P ⟨hnd, hlen2, hadj⟩
      let edgeOf : Fin (P.length - 1) → Fin d × Bool := fun i =>
        Classical.choose (hadj i.1 (by omega)).2
      have hedgeOf_spec : ∀ i : Fin (P.length - 1),
          edgeOf i ∈ Sel ∧
            P[i.1]'(by omega) ∈ selClass (edgeOf i) ∧
            P[i.1 + 1]'(by omega) ∈ selClass (edgeOf i) :=
        fun i => Classical.choose_spec (hadj i.1 (by omega)).2
      have hedgeOf_inj : Function.Injective edgeOf := by
        intro i j hij
        by_contra hne_ij
        have hstep_lt : ∀ a b : Fin (P.length - 1), edgeOf a = edgeOf b → a.1 < b.1 → False := by
          intro a b hab hlt
          have ha := hedgeOf_spec a
          have hb := hedgeOf_spec b
          rw [← hab] at hb
          rcases (hmem_selClass_iff (edgeOf a) (P[a.1]'(by omega)) (P[b.1 + 1]'(by omega)) ha.2.1).mp
              hb.2.2 with heq1 | heq2
          · have hidx := (List.Nodup.getElem_inj_iff hnd).mp heq1
            omega
          · have hst : P[a.1 + 1]'(by omega) = P[a.1]'(by omega) * σ (edgeOf a).1 :=
              hSAdj_step (hadj a.1 (by omega)).1 ha.2.1 ha.2.2
            have hidx := (List.Nodup.getElem_inj_iff hnd).mp (heq2.trans hst.symm)
            omega
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne_ij) with hlt | hgt
        · exact hstep_lt i j hij hlt
        · exact hstep_lt j i hij.symm hgt
      have hlen_le : P.length - 1 ≤ Sel.card := by
        have hsub : Finset.univ.image edgeOf ⊆ Sel := by
          intro e he
          rcases Finset.mem_image.mp he with ⟨i, _, rfl⟩
          exact (hedgeOf_spec i).1
        calc
          P.length - 1 = (Finset.univ : Finset (Fin (P.length - 1))).card := by simp
          _ = (Finset.univ.image edgeOf).card :=
              (Finset.card_image_of_injective _ hedgeOf_inj).symm
          _ ≤ Sel.card := Finset.card_le_card hsub
      let w : List (Fin d) := List.ofFn (fun i : Fin (P.length - 1) => (edgeOf i).1)
      have hw_len : w.length = P.length - 1 := by simp [w]
      have hw_step : ∀ (i : ℕ) (hi : i + 1 < P.length),
          P[i + 1] = P[i] * σ (w[i]'(by omega)) := by
        intro i hi
        have hsp := hedgeOf_spec ⟨i, by omega⟩
        have hst := hSAdj_step (hadj i hi).1 hsp.2.1 hsp.2.2
        simpa [w] using hst
      have hw_red : IsReducedWord w := by
        have haux : ∀ (l : List (Fin d)),
            (∀ (i : ℕ) (hi : i + 1 < l.length), l[i] ≠ l[i + 1]) → IsReducedWord l := by
          intro l
          induction l with
          | nil => intro _; trivial
          | cons a t ih =>
            cases t with
            | nil => intro _; trivial
            | cons b t' =>
              intro hne_adj
              refine ⟨hne_adj 0 (by simp), ih ?_⟩
              intro i hi
              exact hne_adj (i + 1) (by simpa using hi)
        apply haux w
        intro i hi heq
        have hi1 : i + 1 < P.length := by omega
        have hi2 : i + 2 < P.length := by omega
        have h1 := hw_step i hi1
        have h2 := hw_step (i + 1) hi2
        have hback : P[i + 2] = P[i] := by
          rw [h2, h1, ← heq, mul_assoc, hinv _, mul_one]
        have hidx := (List.Nodup.getElem_inj_iff hnd).mp hback
        omega
      have hw_prod : ∀ (k : ℕ) (hk : k < P.length),
          P[0]'(by omega) * ((w.take k).map σ).prod = P[k] := by
        intro k
        induction k with
        | zero => intro _; simp
        | succ k ih =>
          intro hk
          have hk0 : k < P.length := by omega
          have htake : w.take (k + 1) = w.take k ++ [w[k]'(by omega)] := by
            rw [List.take_add_one, List.getElem?_eq_getElem (by omega), Option.toList_some]
          rw [htake, List.map_append, List.map_singleton, List.prod_append, List.prod_singleton,
            ← mul_assoc, ih hk0]
          exact (hw_step k hk).symm
      refine ⟨by omega, w, hw_len, hw_red, ?_, hw_step⟩
      have hfull : w.take (P.length - 1) = w := List.take_of_length_le (by omega)
      simpa [hfull] using hw_prod (P.length - 1) (by omega)
    have hexPath : ∃ P : List G, IsSimplePath P := by
      rcases hSel_ne with ⟨e, he⟩
      obtain ⟨u, hu⟩ := hselClass_ne e
      have hne_u : u ≠ u * σ e.1 := fun h => by
        have h1 : u * 1 = u * σ e.1 := by simpa using h
        exact hne1 e.1 (mul_left_cancel h1).symm
      have hv : u * σ e.1 ∈ selClass e := (hmem_selClass_iff e u (u * σ e.1) hu).mpr (Or.inr rfl)
      refine ⟨[u, u * σ e.1], ?_, by simp, ?_⟩
      · simp [hne_u]
      · intro i hi
        have hi0 : i = 0 := by simp at hi; omega
        subst hi0
        exact ⟨hne_u, e, he, hu, hv⟩
    let hasLen : ℕ → Prop := fun n => ∃ P : List G, IsSimplePath P ∧ P.length = n
    let m : ℕ := Nat.findGreatest hasLen (2 * d + 1)
    have hexLen : ∃ n ≤ 2 * d + 1, hasLen n := by
      rcases hexPath with ⟨P, hP⟩
      exact ⟨P.length, (hPathProps P hP).1, P, hP, rfl⟩
    have hm_spec : hasLen m := by
      rcases hexLen with ⟨n, hn_le, hn⟩
      exact Nat.findGreatest_spec hn_le hn
    have hm_max : ∀ P' : List G, IsSimplePath P' → P'.length ≤ m := by
      intro P' hP'
      exact Nat.le_findGreatest (hPathProps P' hP').1 ⟨P', hP', rfl⟩
    rcases hm_spec with ⟨P, hP, hPlen⟩
    have hHeadUnique : ∀ (Q : List G) (hQ : IsSimplePath Q), Q.length = m →
        ∃ y : G, SAdj (Q[0]'(by have := hQ.2.1; omega)) y ∧
          ∀ z : G, SAdj (Q[0]'(by have := hQ.2.1; omega)) z → z = y := by
      intro Q hQ hQlen
      rcases hQ with ⟨hQnd, hQ2, hQadj⟩
      refine ⟨Q[1]'(by omega), hQadj 0 (by omega), ?_⟩
      intro z hz
      by_contra hz1
      by_cases hzmem : z ∈ Q
      · obtain ⟨j, hjlt, hzj⟩ := List.getElem_of_mem hzmem
        have hj0 : j ≠ 0 := by
          intro h0; subst h0; exact hz.1 hzj
        have hj1 : j ≠ 1 := by
          intro h1; subst h1; exact hz1 hzj.symm
        have hj2 : 2 ≤ j := by omega
        let Q' : List G := Q.take (j + 1)
        have hQ'len : Q'.length = j + 1 := List.length_take_of_le (by omega)
        have hQ'nd : Q'.Nodup := hQnd.sublist (List.take_sublist _ _)
        have hQ'adj : ∀ (i : ℕ) (hi : i + 1 < Q'.length), SAdj Q'[i] Q'[i + 1] := by
          intro i hi
          have hiQ : i + 1 < Q.length := by omega
          simpa [Q', List.getElem_take] using hQadj i hiQ
        have hQ'path : IsSimplePath Q' := ⟨hQ'nd, by omega, hQ'adj⟩
        obtain ⟨_, w, hwlen, hwred, hwprod, hwstep⟩ := hPathProps Q' hQ'path
        have hclose_adj : SAdj z (Q[0]'(by omega)) := hSAdj_symm hz
        rcases hclose_adj.2 with ⟨eClose, heClose, hzClose, h0Close⟩
        let edgeQ' : Fin j → Fin d × Bool := fun i =>
          Classical.choose (hQ'adj i.1 (by omega)).2
        have hedgeQ'_spec : ∀ i : Fin j,
            edgeQ' i ∈ Sel ∧
              Q'[i.1]'(by omega) ∈ selClass (edgeQ' i) ∧
              Q'[i.1 + 1]'(by omega) ∈ selClass (edgeQ' i) :=
          fun i => Classical.choose_spec (hQ'adj i.1 (by omega)).2
        have hClose_ne : ∀ i : Fin j, edgeQ' i ≠ eClose := by
          intro i heq
          have hi := hedgeQ'_spec i
          rw [heq] at hi
          by_cases hi0 : i.1 = 0
          · have h1in : Q[1]'(by omega) ∈ selClass eClose := by
              have h1eq : Q'[i.1 + 1]'(by omega) = Q[1]'(by omega) := by simp [Q', hi0]
              exact h1eq ▸ hi.2.2
            rcases (hmem_selClass_iff eClose (Q[0]'(by omega)) (Q[1]'(by omega)) h0Close).mp h1in
                with h10 | h1step
            · have hidx := (List.Nodup.getElem_inj_iff hQnd).mp h10
              omega
            · have hzstep := hSAdj_step hz.1 h0Close hzClose
              exact hz1 (hzstep.trans h1step.symm)
          · have hiin : Q[i.1]'(by omega) ∈ selClass eClose := by
              have hieq : Q'[i.1]'(by omega) = Q[i.1]'(by omega) := by simp [Q']
              exact hieq ▸ hi.2.1
            rcases (hmem_selClass_iff eClose (Q[0]'(by omega)) (Q[i.1]'(by omega)) h0Close).mp hiin
                with hi0' | histep
            · have hidx := (List.Nodup.getElem_inj_iff hQnd).mp hi0'
              omega
            · have hzstep := hSAdj_step hz.1 h0Close hzClose
              have hieq_z : Q[i.1]'(by omega) = Q[j]'(by omega) :=
                histep.trans (hzstep.symm.trans hzj.symm)
              have hidx := (List.Nodup.getElem_inj_iff hQnd).mp hieq_z
              omega
        have hedgeQ'_inj : Function.Injective edgeQ' := by
          intro i₁ i₂ hij
          by_contra hne_i
          have hstep_lt : ∀ a b : Fin j, edgeQ' a = edgeQ' b → a.1 < b.1 → False := by
            intro a b hab hlt
            have h1 := hedgeQ'_spec a
            have h2 := hedgeQ'_spec b
            rw [← hab] at h2
            rcases (hmem_selClass_iff (edgeQ' a) (Q'[a.1]'(by omega)) (Q'[b.1 + 1]'(by omega))
                h1.2.1).mp h2.2.2 with heq1 | heq2
            · have hidx := (List.Nodup.getElem_inj_iff hQ'nd).mp heq1
              omega
            · have hst := hSAdj_step (hQ'adj a.1 (by omega)).1 h1.2.1 h1.2.2
              have hidx := (List.Nodup.getElem_inj_iff hQ'nd).mp (heq2.trans hst.symm)
              omega
          rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne_i) with hlt | hgt
          · exact hstep_lt i₁ i₂ hij hlt
          · exact hstep_lt i₂ i₁ hij.symm hgt
        have hj1_le_2d : j + 1 ≤ 2 * d := by
          have hsub : insert eClose (Finset.univ.image edgeQ') ⊆ Sel := by
            intro e he
            rcases Finset.mem_insert.mp he with rfl | himg
            · exact heClose
            · rcases Finset.mem_image.mp himg with ⟨i, _, rfl⟩
              exact (hedgeQ'_spec i).1
          have hnotmem : eClose ∉ Finset.univ.image edgeQ' := by
            intro hm
            rcases Finset.mem_image.mp hm with ⟨i, _, heq⟩
            exact hClose_ne i heq
          have hcard : (insert eClose (Finset.univ.image edgeQ')).card = j + 1 := by
            rw [Finset.card_insert_of_notMem hnotmem,
              Finset.card_image_of_injective _ hedgeQ'_inj]
            simp
          calc
            j + 1 = (insert eClose (Finset.univ.image edgeQ')).card := hcard.symm
            _ ≤ Sel.card := Finset.card_le_card hsub
            _ ≤ 2 * d := hSel_card
        let cyc : List (Fin d) := w ++ [eClose.1]
        have hcyc_red : IsReducedWord cyc := by
          apply isReducedWord_append_singleton w eClose.1 hwred
          have hwpos : 0 < w.length := by omega
          have hlast : w.getLast? = some (w[j - 1]'(by omega)) := by
            rw [List.getLast?_eq_some_getLast (List.ne_nil_of_length_pos hwpos)]
            congr 1
            rw [List.getLast_eq_getElem]
            congr 1
            omega
          rw [hlast]
          intro heq_p
          have hstep_prev : Q'[j]'(by omega) = Q'[j - 1]'(by omega) * σ (w[j - 1]'(by omega)) := by
            have hst := hwstep (j - 1) (by omega)
            have hidx : j - 1 + 1 = j := by omega
            simpa [hidx] using hst
          have hstep_close : Q[0]'(by omega) = z * σ eClose.1 :=
            hSAdj_step hclose_adj.1 hzClose h0Close
          have hQ'j : Q'[j]'(by omega) = z := by simp [Q', hzj]
          have hback : Q[0]'(by omega) = Q[j - 1]'(by omega) := by
            rw [hstep_close, ← hQ'j, hstep_prev, heq_p, mul_assoc, hinv eClose.1, mul_one]
            simp [Q']
          have hidx := (List.Nodup.getElem_inj_iff hQnd).mp hback
          omega
        have hcyc_prod : (cyc.map σ).prod = 1 := by
          have hQ'0 : Q'[0]'(by omega) = Q[0]'(by omega) := by simp [Q']
          have hQ'last : Q'[Q'.length - 1]'(by omega) = z := by
            have hidx : Q'.length - 1 = j := by omega
            calc
              Q'[Q'.length - 1]'(by omega) = Q'[j]'(by omega) := by simp [hidx]
              _ = Q[j]'(by omega) := by simp [Q']
              _ = z := hzj
          have hstep_close : Q[0]'(by omega) = z * σ eClose.1 :=
            hSAdj_step hclose_adj.1 hzClose h0Close
          have hmul : Q[0]'(by omega) * (cyc.map σ).prod = Q[0]'(by omega) * 1 := by
            rw [mul_one]
            calc
              Q[0]'(by omega) * (cyc.map σ).prod
                  = Q'[0]'(by omega) * ((w.map σ).prod * σ eClose.1) := by
                    simp [cyc, hQ'0]
              _ = (Q'[0]'(by omega) * (w.map σ).prod) * σ eClose.1 := by rw [mul_assoc]
              _ = Q'[Q'.length - 1]'(by omega) * σ eClose.1 := by rw [hwprod]
              _ = z * σ eClose.1 := by rw [hQ'last]
              _ = Q[0]'(by omega) := hstep_close.symm
          exact mul_left_cancel hmul
        exact hgirth cyc (by simp [cyc]) (by simp [cyc]; omega) hcyc_red hcyc_prod
      · have hzQ_path : IsSimplePath (z :: Q) := by
          refine ⟨List.nodup_cons.mpr ⟨hzmem, hQnd⟩, by simp; omega, ?_⟩
          intro i hi
          cases i with
          | zero => simpa using hSAdj_symm hz
          | succ k =>
            simpa using hQadj k (by simp at hi; omega)
        have hle := hm_max (z :: Q) hzQ_path
        simp [hQlen] at hle
    have hP0_H : P[0]'(by have := hP.2.1; omega) ∈ H := by
      by_contra hnot
      have hR : P[0]'(by have := hP.2.1; omega) ∈ R :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot⟩
      exact hNoLeafInR _ hR (hHeadUnique P hP hPlen)
    have hPrev_path : IsSimplePath P.reverse := by
      rcases hP with ⟨hnd, hlen2, hadj⟩
      refine ⟨List.nodup_reverse.mpr hnd, by simpa using hlen2, ?_⟩
      intro i hi
      have hi' : i + 1 < P.length := by simpa using hi
      rw [List.getElem_reverse, List.getElem_reverse]
      have hidx : P.length - 1 - (i + 1) + 1 = P.length - 1 - i := by omega
      have hstep := hadj (P.length - 1 - (i + 1)) (by omega)
      have heq_el : P[P.length - 1 - (i + 1) + 1]'(by omega) = P[P.length - 1 - i]'(by omega) := by
        simp [hidx]
      rw [heq_el] at hstep
      exact hSAdj_symm hstep
    have hPlast_H : P[P.length - 1]'(by have := hP.2.1; omega) ∈ H := by
      by_contra hnot
      have hR : P[P.length - 1]'(by have := hP.2.1; omega) ∈ R :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot⟩
      have huniq := hHeadUnique P.reverse hPrev_path (by simpa using hPlen)
      have hhead : P.reverse[0]'(by simp; have := hP.2.1; omega) =
          P[P.length - 1]'(by have := hP.2.1; omega) := by
        simp [List.getElem_reverse]
      rw [hhead] at huniq
      exact hNoLeafInR _ hR huniq
    have hne_ends :
        P[0]'(by have := hP.2.1; omega) ≠ P[P.length - 1]'(by have := hP.2.1; omega) := by
      intro heq
      have hidx := (List.Nodup.getElem_inj_iff hP.1).mp heq
      have := hP.2.1
      omega
    obtain ⟨hPle, w, hwlen, hwred, hwprod, _⟩ := hPathProps P hP
    have hdist : WithinDist2d σ (P[0]'(by have := hP.2.1; omega))
        (P[P.length - 1]'(by have := hP.2.1; omega)) :=
      ⟨w, by omega, hwred, hwprod⟩
    exact hHsep _ hP0_H _ hPlast_H hne_ends hdist
  have hBrep : B.IsRepeatable := by
    refine ⟨?_, fun M N _ => hNoPar M N⟩
    intro x y hxy
    by_contra hne_xy
    let M : Finset (Fin d) := Finset.univ.filter (fun p : Fin d => x p ≠ y p)
    have hMne : M.Nonempty := by
      have hex : ∃ p : Fin d, x p ≠ y p := by
        by_contra hall
        push Not at hall
        exact hne_xy (funext hall)
      rcases hex with ⟨p, hp⟩
      exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, hp⟩⟩
    apply hNoPar M M
    refine ⟨fun p _ => x p, fun p _ => y p, Or.inl hMne,
      fun p hp _ => (Finset.mem_filter.mp hp).2, ?_⟩
    intro r
    have hag : (B.agreements x r : ℤ) = (B.agreements y r : ℤ) := by
      exact_mod_cast hxy r
    rw [B.agreements_eq_sum_colorInd x r, B.agreements_eq_sum_colorInd y r] at hag
    have hsplit : ∀ z : HammingVertex d (fun _ => a),
        ∑ p : Fin d, B.colorInd p (z p) r =
          (∑ p ∈ M, B.colorInd p (z p) r) + (∑ p ∈ Finset.univ \ M, B.colorInd p (z p) r) := by
      intro z
      rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.subset_univ M)]
    rw [hsplit x, hsplit y] at hag
    have hsame :
        ∑ p ∈ Finset.univ \ M, B.colorInd p (x p) r =
          ∑ p ∈ Finset.univ \ M, B.colorInd p (y p) r := by
      refine Finset.sum_congr rfl ?_
      intro p hp
      have hnot : ¬ (x p ≠ y p) := by
        have hp' := (Finset.mem_sdiff.mp hp).2
        simpa [M] using hp'
      push Not at hnot
      rw [hnot]
    have hMeq : ∑ p ∈ M, B.colorInd p (x p) r = ∑ p ∈ M, B.colorInd p (y p) r := by omega
    rw [Finset.sum_attach (f := fun p => B.colorInd p (x p) r),
      Finset.sum_attach (f := fun p => B.colorInd p (y p) r)]
    exact hMeq
  exact ⟨a, q, ha2, hq_le, by rw [hdiff]; exact hcov_card, B, hBrep⟩

/-! ## Consequences for `c_d` and `log (1 / (2 - c_d))` -/

theorem ballBound_pos (d g : ℕ) : 0 < ballBound d g := by
  unfold ballBound
  omega

theorem ballBound_le_pow (d : ℕ) (hd : 2 ≤ d) :
    ballBound d (2 * d) ≤ d ^ (2 * d + 3) := by
  unfold ballBound
  have hsum : ∑ j ∈ Finset.range (2 * d), (d - 1) ^ j ≤ (2 * d) * d ^ (2 * d - 1) := by
    calc
      ∑ j ∈ Finset.range (2 * d), (d - 1) ^ j
          ≤ ∑ _j ∈ Finset.range (2 * d), d ^ (2 * d - 1) := by
            refine Finset.sum_le_sum ?_
            intro j hj
            have hjlt : j < 2 * d := Finset.mem_range.mp hj
            calc
              (d - 1) ^ j ≤ d ^ j := Nat.pow_le_pow_left (Nat.sub_le d 1) j
              _ ≤ d ^ (2 * d - 1) := Nat.pow_le_pow_right (by omega) (by omega)
      _ = (2 * d) * d ^ (2 * d - 1) := by simp
  have hpow1 : d * ((2 * d) * d ^ (2 * d - 1)) = 2 * d ^ (2 * d + 1) := by
    have h2d : 2 * d - 1 + 1 = 2 * d := by omega
    calc
      d * ((2 * d) * d ^ (2 * d - 1))
          = 2 * (d * (d ^ (2 * d - 1) * d)) := by ring
      _ = 2 * (d * d ^ (2 * d)) := by rw [← pow_succ, h2d]
      _ = 2 * d ^ (2 * d + 1) := by rw [pow_succ']
  have h1le : 1 ≤ d ^ (2 * d + 1) := Nat.one_le_pow _ _ (by omega)
  have h3le : 3 ≤ d ^ 2 := by nlinarith
  calc
    1 + d * ∑ j ∈ Finset.range (2 * d), (d - 1) ^ j
        ≤ 1 + d * ((2 * d) * d ^ (2 * d - 1)) := Nat.add_le_add_left (Nat.mul_le_mul_left d hsum) 1
    _ = 1 + 2 * d ^ (2 * d + 1) := by rw [hpow1]
    _ ≤ d ^ (2 * d + 1) + 2 * d ^ (2 * d + 1) := Nat.add_le_add_right h1le _
    _ = 3 * d ^ (2 * d + 1) := by ring
    _ ≤ d ^ 2 * d ^ (2 * d + 1) := Nat.mul_le_mul_right _ h3le
    _ = d ^ (2 * d + 3) := by rw [← pow_add]; ring_nf

/-- Puncturing lower bound on the gap `2 - c_d ≥ 2 / B_d > 0`. -/
theorem diag_limit_puncturing_bound (core : CoreContract) (d : ℕ) (hd : 2 ≤ d)
    (L : ℝ) (hL : HasDiagLimit d L) :
    (2 : ℝ) / (ballBound d (2 * d) : ℝ) ≤ 2 - L := by
  obtain ⟨a, q, ha2, hq_le, hcov, B, hBrep⟩ := exists_punctured_repeatable_board hd
  have hLle : L ≤ (q : ℝ) / (a : ℝ) :=
    core.diag_limit_le_of_repeatable hd ha2 hL ⟨B, hBrep⟩
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 0 < a)
  have hB_pos : (0 : ℝ) < (ballBound d (2 * d) : ℝ) := by
    exact_mod_cast ballBound_pos d (2 * d)
  have hcovR : (2 : ℝ) * (a : ℝ) ≤ ((2 * a - q : ℕ) : ℝ) * (ballBound d (2 * d) : ℝ) := by
    exact_mod_cast hcov
  have hsubR : ((2 * a - q : ℕ) : ℝ) = 2 * (a : ℝ) - (q : ℝ) := by
    rw [Nat.cast_sub hq_le]; push_cast; ring
  rw [hsubR] at hcovR
  have hdiv : (2 : ℝ) / (ballBound d (2 * d) : ℝ) ≤ 2 - (q : ℝ) / (a : ℝ) := by
    rw [div_le_iff₀ hB_pos]
    have hmul : (2 - (q : ℝ) / (a : ℝ)) * (ballBound d (2 * d) : ℝ) =
        ((2 * (a : ℝ) - (q : ℝ)) * (ballBound d (2 * d) : ℝ)) / (a : ℝ) := by
      field_simp [ha_pos.ne']
    rw [hmul, le_div_iff₀ ha_pos]
    linarith
  linarith

/-- Strict gap `c_d < 2` for every `d ≥ 2`. -/
theorem diag_limit_lt_two (core : CoreContract) (d : ℕ) (hd : 2 ≤ d)
    (L : ℝ) (hL : HasDiagLimit d L) : L < 2 := by
  have hgap := diag_limit_puncturing_bound core d hd L hL
  have hB_pos : (0 : ℝ) < (ballBound d (2 * d) : ℝ) := by
    exact_mod_cast ballBound_pos d (2 * d)
  have hpos : (0 : ℝ) < (2 : ℝ) / (ballBound d (2 * d) : ℝ) := div_pos two_pos hB_pos
  linarith

/-- Upper bound `log(1 / (2 - c_d)) ≤ 4 * d * log d` for all `d ≥ 2`. -/
theorem log_gap_le (core : CoreContract) (d : ℕ) (hd : 2 ≤ d)
    (L : ℝ) (hL : HasDiagLimit d L) :
    Real.log (1 / (2 - L)) ≤ 4 * ((d : ℝ) * Real.log (d : ℝ)) := by
  have hgap := diag_limit_puncturing_bound core d hd L hL
  have hB_pos : (0 : ℝ) < (ballBound d (2 * d) : ℝ) := by
    exact_mod_cast ballBound_pos d (2 * d)
  have h2mL_pos : 0 < 2 - L := by
    have hpos : (0 : ℝ) < (2 : ℝ) / (ballBound d (2 * d) : ℝ) := div_pos two_pos hB_pos
    linarith
  have hinv_le : 1 / (2 - L) ≤ (ballBound d (2 * d) : ℝ) := by
    rw [div_le_iff₀ h2mL_pos]
    have h1 : (2 : ℝ) ≤ (2 - L) * (ballBound d (2 * d) : ℝ) := by
      rwa [div_le_iff₀ hB_pos] at hgap
    linarith
  have hB_le : (ballBound d (2 * d) : ℝ) ≤ (d : ℝ) ^ (2 * d + 3) := by
    exact_mod_cast ballBound_le_pow d hd
  have h1_pos : (0 : ℝ) < 1 / (2 - L) := div_pos one_pos h2mL_pos
  have hlog_nonneg : 0 ≤ Real.log (d : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ d))
  calc
    Real.log (1 / (2 - L)) ≤ Real.log ((d : ℝ) ^ (2 * d + 3)) :=
      Real.log_le_log h1_pos (hinv_le.trans hB_le)
    _ = ((2 * d + 3 : ℕ) : ℝ) * Real.log (d : ℝ) := by rw [Real.log_pow]
    _ ≤ (4 * (d : ℝ)) * Real.log (d : ℝ) := by
      apply mul_le_mul_of_nonneg_right _ hlog_nonneg
      have hnat : 2 * d + 3 ≤ 4 * d := by omega
      exact_mod_cast hnat
    _ = 4 * ((d : ℝ) * Real.log (d : ℝ)) := by ring

end Hamming.HighDim
