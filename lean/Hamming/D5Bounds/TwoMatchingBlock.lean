module

public import Hamming.SpecGate
public import Hamming.Contracts
public import Hamming.D5Bounds.ThreeMatchingBlock
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Tactic.FinCases

@[expose] public section

/-!
# Two-Matching Lifted Block via `WordGroupContract` (Section 7.3)

Constructs the canonical 5-factor two-matching block by lifting the 6-row base incidence
graph (`01|23|45`, `12|34|50`, `024|135`, `012|345`) via a proper 7-edge-coloring and the
finite involution group of girth `> 20` provided by `WordGroupContract 7 20`.

Proves:
`exists_block2 : WordGroupContract → ∃ g ≥ 1, ∃ B : Board 5 (block2Orders g) (6 * g),`
`  B.FullPalette ∧ B.Resolves ∧ B.SignatureSet ⊆ TransferSet 0 {1, 2}`.
-/

namespace Hamming.D5Bounds

open Hamming.SpecGate Hamming.Contracts
open scoped Classical

/-! ## Base 6-row incidence graph and proper 7-edge-coloring -/

/-- Orders of the lifted two-matching block with group order `g`. -/
def block2Orders (g : ℕ) (p : Fin 5) : ℕ :=
  match p.val with
  | 0 => 6 * g
  | 1 => 3 * g
  | 2 => 3 * g
  | 3 => 2 * g
  | _ => 2 * g

/-- Base class index in `Fin 10` for nonsingleton peg offset `p : Fin 4` (pegs `1..4`)
and base row `u : Fin 6`:
- `p = 0` (peg 1): `01|23|45` → classes `0, 1, 2`
- `p = 1` (peg 2): `12|34|50` → classes `3, 4, 5`
- `p = 2` (peg 3): `024|135`  → classes `6, 7`
- `p = 3` (peg 4): `012|345`  → classes `8, 9`. -/
def baseClassOf (p : Fin 4) (u : Fin 6) : Fin 10 :=
  match p.val with
  | 0 => ⟨u.val / 2, by omega⟩
  | 1 => ⟨3 + ((u.val + 5) % 6) / 2, by omega⟩
  | 2 => ⟨6 + u.val % 2, by omega⟩
  | _ => ⟨8 + u.val / 3, by omega⟩

/-- Which nonsingleton peg offset `Fin 4` owns base class `c : Fin 10`. -/
def baseClassPeg (c : Fin 10) : Fin 4 :=
  if c.val < 3 then 0
  else if c.val < 6 then 1
  else if c.val < 8 then 2
  else 3

/-- Local class index (`0..2` on pegs 1,2; `0..1` on pegs 3,4) of `c : Fin 10`. -/
def baseClassLocal (c : Fin 10) : ℕ :=
  if c.val < 3 then c.val
  else if c.val < 6 then c.val - 3
  else if c.val < 8 then c.val - 6
  else c.val - 8

/-- Base offset of peg `p : Fin 4` inside `Fin 10`. -/
def basePegOffset (p : Fin 4) : ℕ :=
  match p.val with
  | 0 => 0
  | 1 => 3
  | 2 => 6
  | _ => 8

/-- Explicit proper edge coloring of the 24 base incidences using colors in `Fin 7`. -/
def baseEdgeColor (p : Fin 4) (u : Fin 6) : Fin 7 :=
  match u.val, p.val with
  | 0, 0 => 0 | 0, 1 => 1 | 0, 2 => 2 | 0, _ => 3
  | 1, 0 => 1 | 1, 1 => 0 | 1, 2 => 2 | 1, _ => 4
  | 2, 0 => 0 | 2, 1 => 1 | 2, 2 => 3 | 2, _ => 2
  | 3, 0 => 1 | 3, 1 => 0 | 3, 2 => 3 | 3, _ => 2
  | 4, 0 => 0 | 4, 1 => 1 | 4, 2 => 4 | 4, _ => 3
  | _, 0 => 1 | _, 1 => 0 | _, 2 => 4 | _, _ => 5

private theorem baseClassOf_peg : ∀ (p : Fin 4) (u : Fin 6), baseClassPeg (baseClassOf p u) = p := by
  decide

private theorem baseEdgeColor_proper_row :
    ∀ (u : Fin 6) (p₁ p₂ : Fin 4), p₁ ≠ p₂ → baseEdgeColor p₁ u ≠ baseEdgeColor p₂ u := by
  decide

private theorem baseEdgeColor_proper_cls :
    ∀ (p : Fin 4) (u₁ u₂ : Fin 6),
      baseClassOf p u₁ = baseClassOf p u₂ → u₁ ≠ u₂ → baseEdgeColor p u₁ ≠ baseEdgeColor p u₂ := by
  decide

private theorem baseClass_card :
    ∀ c : Fin 10,
      (Finset.univ.filter (fun u : Fin 6 => baseClassOf (baseClassPeg c) u = c)).card =
        if (baseClassPeg c).val < 2 then 2 else 3 := by
  decide

private theorem baseClass_surj :
    ∀ c : Fin 10, ∃ u : Fin 6, baseClassOf (baseClassPeg c) u = c := by
  decide

private theorem baseClassLocal_lt :
    ∀ c : Fin 10, baseClassLocal c < if (baseClassPeg c).val < 2 then 3 else 2 := by
  decide

private theorem baseClass_reconstruct :
    ∀ c : Fin 10, basePegOffset (baseClassPeg c) + baseClassLocal c = c.val := by
  decide

/-! ## Abstract bipartite girth-forest degree bound -/

/-- Symmetric bipartite adjacency on `R ⊕ C`. -/
def BipAdj {R C : Type*} (Adj : R → C → Prop) : (R ⊕ C) → (R ⊕ C) → Prop
  | Sum.inl r, Sum.inr c => Adj r c
  | Sum.inr c, Sum.inl r => Adj r c
  | _, _ => False

private theorem bipAdj_symm {R C : Type*} {Adj : R → C → Prop} {u v : R ⊕ C}
    (h : BipAdj Adj u v) : BipAdj Adj v u := by
  cases u <;> cases v <;> exact h

private theorem bipAdj_ne {R C : Type*} {Adj : R → C → Prop} {u v : R ⊕ C}
    (h : BipAdj Adj u v) : u ≠ v := by
  cases u <;> cases v
  · exact False.elim h
  · simp
  · simp
  · exact False.elim h

/-- No closed nonbacktracking walk of length `1 ≤ L ≤ M` in the bipartite graph `Adj`. -/
def NoShortClosedWalk {R C : Type*} (Adj : R → C → Prop) (M : ℕ) : Prop :=
  ∀ (L : ℕ), 1 ≤ L → L ≤ M →
    ∀ s : Fin (L + 1) → R ⊕ C,
      s 0 = s ⟨L, by omega⟩ →
      (∀ k : Fin L, BipAdj Adj (s k.castSucc) (s k.succ)) →
      (∀ k : ℕ, (hk : k + 2 ≤ L) → s ⟨k, by omega⟩ ≠ s ⟨k + 2, by omega⟩) →
      False

private def inBip {R C : Type*} (SR : Finset R) (SC : Finset C) : R ⊕ C → Prop
  | Sum.inl r => r ∈ SR
  | Sum.inr c => c ∈ SC

private theorem bipartite_exists_deg_le_one {R C : Type*} [Fintype R] [Fintype C]
    [DecidableEq R] [DecidableEq C]
    {Adj : R → C → Prop} {SR : Finset R} {SC : Finset C}
    (hNo : NoShortClosedWalk Adj (2 * SC.card))
    (hne : SR.Nonempty ∨ SC.Nonempty) :
    (∃ r ∈ SR, (SC.filter (fun c => Adj r c)).card ≤ 1) ∨
    (∃ c ∈ SC, (SR.filter (fun r => Adj r c)).card ≤ 1) := by
  by_contra hAll
  push Not at hAll
  rcases hAll with ⟨hRdeg, hCdeg⟩
  -- Every vertex in `SR ⊕ SC` has at least two neighbors in `SR ⊕ SC`, hence a neighbor distinct from any `prev`.
  have hexStep : ∀ (v : R ⊕ C), inBip SR SC v → ∀ (prev : R ⊕ C),
      ∃ w : R ⊕ C, inBip SR SC w ∧ BipAdj Adj v w ∧ w ≠ prev := by
    intro v hv prev
    cases v with
    | inl r =>
      have h2 : 2 ≤ (SC.filter (fun c => Adj r c)).card := hRdeg r hv
      cases prev with
      | inl _ =>
        obtain ⟨c, hc⟩ := Finset.card_pos.mp (by omega : 0 < (SC.filter (fun c => Adj r c)).card)
        rcases Finset.mem_filter.mp hc with ⟨hcSC, hadj⟩
        exact ⟨Sum.inr c, hcSC, hadj, by simp⟩
      | inr c₀ =>
        have hpos : 0 < ((SC.filter (fun c => Adj r c)).erase c₀).card := by
          have := Finset.card_erase_le (s := SC.filter (fun c => Adj r c)) (a := c₀)
          have hsub : (SC.filter (fun c => Adj r c)).card - 1 ≤
              ((SC.filter (fun c => Adj r c)).erase c₀).card := by
            by_cases hm : c₀ ∈ SC.filter (fun c => Adj r c)
            · rw [Finset.card_erase_of_mem hm]
            · rw [Finset.erase_eq_of_notMem hm]; omega
          omega
        obtain ⟨c, hc⟩ := Finset.card_pos.mp hpos
        rcases Finset.mem_erase.mp hc with ⟨hne_c, hcf⟩
        rcases Finset.mem_filter.mp hcf with ⟨hcSC, hadj⟩
        exact ⟨Sum.inr c, hcSC, hadj, fun h => hne_c (Sum.inr.inj h)⟩
    | inr c =>
      have h2 : 2 ≤ (SR.filter (fun r => Adj r c)).card := hCdeg c hv
      cases prev with
      | inr _ =>
        obtain ⟨r, hr⟩ := Finset.card_pos.mp (by omega : 0 < (SR.filter (fun r => Adj r c)).card)
        rcases Finset.mem_filter.mp hr with ⟨hrSR, hadj⟩
        exact ⟨Sum.inl r, hrSR, hadj, by simp⟩
      | inl r₀ =>
        have hpos : 0 < ((SR.filter (fun r => Adj r c)).erase r₀).card := by
          have hsub : (SR.filter (fun r => Adj r c)).card - 1 ≤
              ((SR.filter (fun r => Adj r c)).erase r₀).card := by
            by_cases hm : r₀ ∈ SR.filter (fun r => Adj r c)
            · rw [Finset.card_erase_of_mem hm]
            · rw [Finset.erase_eq_of_notMem hm]; omega
          omega
        obtain ⟨r, hr⟩ := Finset.card_pos.mp hpos
        rcases Finset.mem_erase.mp hr with ⟨hne_r, hrf⟩
        rcases Finset.mem_filter.mp hrf with ⟨hrSR, hadj⟩
        exact ⟨Sum.inl r, hrSR, hadj, fun h => hne_r (Sum.inl.inj h)⟩
  -- Pick starting vertex `v₀` and neighbor `v₁`.
  obtain ⟨v₀, hv₀⟩ : ∃ v : R ⊕ C, inBip SR SC v := by
    rcases hne with ⟨r, hr⟩ | ⟨c, hc⟩
    · exact ⟨Sum.inl r, hr⟩
    · exact ⟨Sum.inr c, hc⟩
  obtain ⟨v₁, hv₁, hadj₀₁, _⟩ := hexStep v₀ hv₀ v₀
  -- Define infinite nonbacktracking walk via pairs `(curr, next)`.
  let nextState : {p : (R ⊕ C) × (R ⊕ C) // inBip SR SC p.1 ∧ inBip SR SC p.2 ∧ BipAdj Adj p.1 p.2} →
      {p : (R ⊕ C) × (R ⊕ C) // inBip SR SC p.1 ∧ inBip SR SC p.2 ∧ BipAdj Adj p.1 p.2} :=
    fun st =>
      let w := Classical.choose (hexStep st.1.2 st.2.2.1 st.1.1)
      let hw := Classical.choose_spec (hexStep st.1.2 st.2.2.1 st.1.1)
      ⟨(st.1.2, w), st.2.2.1, hw.1, hw.2.1⟩
  let st0 : {p : (R ⊕ C) × (R ⊕ C) // inBip SR SC p.1 ∧ inBip SR SC p.2 ∧ BipAdj Adj p.1 p.2} :=
    ⟨(v₀, v₁), hv₀, hv₁, hadj₀₁⟩
  let states : ℕ → {p : (R ⊕ C) × (R ⊕ C) // inBip SR SC p.1 ∧ inBip SR SC p.2 ∧ BipAdj Adj p.1 p.2} :=
    fun n => Nat.rec st0 (fun _ prev => nextState prev) n
  let seq : ℕ → R ⊕ C := fun n => (states n).1.1
  have hseq_succ : ∀ n : ℕ, seq (n + 1) = (states n).1.2 := fun _ => rfl
  have hseq_mem : ∀ n : ℕ, inBip SR SC (seq n) := fun n => (states n).2.1
  have hseq_adj : ∀ n : ℕ, BipAdj Adj (seq n) (seq (n + 1)) := fun n => (states n).2.2.2
  have hseq_nb : ∀ n : ℕ, seq n ≠ seq (n + 2) := by
    intro n
    have hspec := Classical.choose_spec (hexStep (states n).1.2 (states n).2.2.1 (states n).1.1)
    exact hspec.2.2.symm
  -- By Pigeonhole on finite `R ⊕ C`, `seq` repeats; take minimal period `L ≥ 1`.
  have hexRep : ∃ L : ℕ, 1 ≤ L ∧ ∃ i : ℕ, seq i = seq (i + L) := by
    obtain ⟨a, b, hab, hEq⟩ := Finite.exists_ne_map_eq_of_infinite seq
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · exact ⟨b - a, by omega, a, by rw [Nat.add_sub_cancel' (le_of_lt hlt)]; exact hEq⟩
    · exact ⟨a - b, by omega, b, by rw [Nat.add_sub_cancel' (le_of_lt hgt)]; exact hEq.symm⟩
  let L : ℕ := Nat.find hexRep
  have hLspec : 1 ≤ L ∧ ∃ i : ℕ, seq i = seq (i + L) := Nat.find_spec hexRep
  have hLmin : ∀ L' : ℕ, 1 ≤ L' → L' < L → ∀ j : ℕ, seq j ≠ seq (j + L') := by
    intro L' h1 hlt j heq
    exact Nat.find_min hexRep hlt ⟨h1, j, heq⟩
  obtain ⟨i, hi_eq⟩ := hLspec.2
  -- All vertices `seq (i + k)` for `k < L` are pairwise distinct.
  have hinj : ∀ a b : ℕ, a < L → b < L → seq (i + a) = seq (i + b) → a = b := by
    intro a b ha hb hEq
    by_contra hne_ab
    rcases lt_or_gt_of_ne hne_ab with hlt | hgt
    · exact hLmin (b - a) (by omega) (by omega) (i + a) (by
        have hadd : i + a + (b - a) = i + b := by omega
        rw [hadd]; exact hEq)
    · exact hLmin (a - b) (by omega) (by omega) (i + b) (by
        have hadd : i + b + (a - b) = i + a := by omega
        rw [hadd]; exact hEq.symm)
  -- Side alternation along `seq (i + k)` forces `L` to be even and `L / 2 ≤ SC.card`.
  have hside : ∀ k : ℕ, (seq (i + k)).isRight = xor (seq i).isRight (k % 2 == 1) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hadj : BipAdj Adj (seq (i + k)) (seq (i + k + 1)) := hseq_adj (i + k)
      have hflip : (seq (i + k + 1)).isRight = !(seq (i + k)).isRight := by
        cases h1 : seq (i + k) <;> cases h2 : seq (i + k + 1) <;>
          simp [h1, h2, BipAdj] at hadj ⊢
      rw [Nat.add_succ, hflip, ih]
      have hmod : ((k + 1) % 2 == 1) = !(k % 2 == 1) := by
        have h1 : k % 2 = 0 ∨ k % 2 = 1 := by omega
        rcases h1 with h1 | h1 <;> simp [h1, Nat.add_mod]
      rw [hmod]
      cases (seq i).isRight <;> cases (k % 2 == 1) <;> rfl
  have hLeven : L % 2 = 0 := by
    have h := hside L
    rw [← hi_eq] at h
    by_contra hodd
    have h1 : (L % 2 == 1) = true := by simp; omega
    rw [h1] at h
    cases hb : (seq i).isRight <;> simp [hb] at h
  -- Count indices `k < L` landing in `Sum.inr`, which inject into `SC`.
  let rightIdx : Finset (Fin L) :=
    Finset.univ.filter (fun k : Fin L => (seq (i + k.val)).isRight = true)
  have hcard_right : rightIdx.card = L / 2 := by
    let half : Fin (L / 2) → Fin L := fun j =>
      if (seq i).isRight then ⟨2 * j.val, by omega⟩ else ⟨2 * j.val + 1, by omega⟩
    symm
    have hhalf_card : (Finset.univ : Finset (Fin (L / 2))).card = L / 2 := by simp
    rw [← hhalf_card]
    refine Finset.card_bij (fun j _ => half j) ?_ ?_ ?_
    · intro j _
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [hside]
      dsimp [half]
      cases hb : (seq i).isRight
      · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_xor, beq_iff_eq]; omega
      · simp only [↓reduceIte, Bool.true_xor, Bool.not_eq_true', beq_eq_false_iff_ne]; omega
    · intro j₁ _ j₂ _ hEq
      dsimp [half] at hEq
      have hv := congrArg Fin.val hEq
      cases hb : (seq i).isRight <;> simp only [hb, Bool.false_eq_true, ↓reduceIte] at hv <;>
        exact Fin.ext (by omega)
    · intro k hk
      have hkr := (Finset.mem_filter.mp hk).2
      rw [hside] at hkr
      cases hb : (seq i).isRight
      · simp only [hb, Bool.false_xor, beq_iff_eq] at hkr
        refine ⟨⟨k.val / 2, by omega⟩, Finset.mem_univ _, Fin.ext ?_⟩
        dsimp [half]; simp only [hb, Bool.false_eq_true, ↓reduceIte]; omega
      · simp only [hb, Bool.true_xor, Bool.not_eq_true', beq_eq_false_iff_ne] at hkr
        refine ⟨⟨k.val / 2, by omega⟩, Finset.mem_univ _, Fin.ext ?_⟩
        dsimp [half]; simp only [hb, ↓reduceIte]; omega
  -- Extract a default element of `SC` (note `L ≥ 2`, so `rightIdx.card ≥ 1`).
  have hLge2 : 2 ≤ L := by
    by_contra hlt2
    have hL1 : L = 1 := by omega
    have hadj := hseq_adj i
    rw [← hL1, ← hi_eq] at hadj
    exact bipAdj_ne hadj rfl
  have hSC_pos : 0 < rightIdx.card := by omega
  obtain ⟨k0, hk0⟩ := Finset.card_pos.mp hSC_pos
  have hk0_r : (seq (i + k0.val)).isRight = true := (Finset.mem_filter.mp hk0).2
  obtain ⟨cDef, hcDef⟩ : ∃ c : C, seq (i + k0.val) = Sum.inr c := by
    cases h : seq (i + k0.val) with
    | inl r => simp [h] at hk0_r
    | inr c => exact ⟨c, rfl⟩
  let toC : Fin L → C := fun k =>
    match seq (i + k.val) with
    | Sum.inl _ => cDef
    | Sum.inr c => c
  have hL_le : L ≤ 2 * SC.card := by
    have hcard_le : rightIdx.card ≤ SC.card := by
      refine Finset.card_le_card_of_injOn toC ?_ ?_
      · intro k hk
        have hkr : (seq (i + k.val)).isRight = true := (Finset.mem_filter.mp (Finset.mem_coe.mp hk)).2
        have hmem := hseq_mem (i + k.val)
        dsimp [toC]
        cases h : seq (i + k.val) with
        | inl r => simp [h] at hkr
        | inr c =>
          rw [h] at hmem
          exact Finset.mem_coe.mpr hmem
      · intro k₁ hk₁ k₂ hk₂ hEq
        have hkr₁ : (seq (i + k₁.val)).isRight = true := (Finset.mem_filter.mp (Finset.mem_coe.mp hk₁)).2
        have hkr₂ : (seq (i + k₂.val)).isRight = true := (Finset.mem_filter.mp (Finset.mem_coe.mp hk₂)).2
        dsimp [toC] at hEq
        cases h1 : seq (i + k₁.val) with
        | inl r => simp [h1] at hkr₁
        | inr c₁ =>
          cases h2 : seq (i + k₂.val) with
          | inl r => simp [h2] at hkr₂
          | inr c₂ =>
            simp only [h1, h2] at hEq
            have hseqEq : seq (i + k₁.val) = seq (i + k₂.val) := by rw [h1, h2, hEq]
            exact Fin.ext (hinj k₁.val k₂.val k₁.isLt k₂.isLt hseqEq)
    omega
  -- Contradict `hNo` with the walk `k ↦ seq (i + k.val)`.
  apply hNo L hLspec.1 hL_le (fun k => seq (i + k.val))
  · simpa using hi_eq
  · intro k
    have h := hseq_adj (i + k.val)
    simpa [Nat.add_assoc] using h
  · intro k hk
    have h := hseq_nb (i + k)
    simpa [Nat.add_assoc] using h

private theorem bipartite_sum_degree_le {R C : Type*} [Fintype R] [Fintype C]
    [DecidableEq R] [DecidableEq C]
    {Adj : R → C → Prop} :
    ∀ (n : ℕ) (SR : Finset R) (SC : Finset C),
      SR.card + SC.card = n →
      1 ≤ n →
      NoShortClosedWalk Adj (2 * SC.card) →
      (∑ r ∈ SR, (SC.filter (fun c => Adj r c)).card) +
        (∑ c ∈ SC, (SR.filter (fun r => Adj r c)).card) + 2 ≤ 2 * n := by
  intro n
  induction n with
  | zero => intro _ _ _ h1; omega
  | succ m ih =>
    intro SR SC hcard _ hNo
    by_cases hm0 : m = 0
    · subst hm0
      have hzero :
          (∑ r ∈ SR, (SC.filter (fun c => Adj r c)).card) +
          (∑ c ∈ SC, (SR.filter (fun r => Adj r c)).card) = 0 := by
        by_cases hSR0 : SR.card = 0
        · have hSRe : SR = ∅ := Finset.card_eq_zero.mp hSR0
          simp [hSRe]
        · have hSC0 : SC.card = 0 := by omega
          have hSCe : SC = ∅ := Finset.card_eq_zero.mp hSC0
          simp [hSCe]
      omega
    have hne : SR.Nonempty ∨ SC.Nonempty := by
      by_cases hSR : SR.Nonempty
      · exact Or.inl hSR
      · rw [Finset.not_nonempty_iff_eq_empty] at hSR
        have : 0 < SC.card := by simp [hSR] at hcard; omega
        exact Or.inr (Finset.card_pos.mp this)
    rcases bipartite_exists_deg_le_one hNo hne with ⟨r₀, hr₀, hdeg⟩ | ⟨c₀, hc₀, hdeg⟩
    · let SR' := SR.erase r₀
      have hcard' : SR'.card + SC.card = m := by
        dsimp only [SR']
        have := Finset.card_erase_of_mem hr₀
        have hpos : 1 ≤ SR.card := Finset.card_pos.mpr ⟨r₀, hr₀⟩
        omega
      have hIH := ih SR' SC hcard' (by omega) hNo
      have hsumR :
          ∑ r ∈ SR, (SC.filter (fun c => Adj r c)).card =
            (SC.filter (fun c => Adj r₀ c)).card +
            ∑ r ∈ SR', (SC.filter (fun c => Adj r c)).card :=
        (Finset.add_sum_erase _ _ hr₀).symm
      have hsumC :
          ∑ c ∈ SC, (SR.filter (fun r => Adj r c)).card =
            (SC.filter (fun c => Adj r₀ c)).card +
            ∑ c ∈ SC, (SR'.filter (fun r => Adj r c)).card := by
        have hstep : ∀ c : C,
            (SR.filter (fun r => Adj r c)).card =
              (if Adj r₀ c then 1 else 0) + (SR'.filter (fun r => Adj r c)).card := by
          intro c
          have hflt : SR'.filter (fun r => Adj r c) = (SR.filter (fun r => Adj r c)).erase r₀ := by
            ext r; simp only [SR', Finset.mem_filter, Finset.mem_erase]; tauto
          rw [hflt]
          by_cases hadj : Adj r₀ c
          · have hmem : r₀ ∈ SR.filter (fun r => Adj r c) := Finset.mem_filter.mpr ⟨hr₀, hadj⟩
            rw [Finset.card_erase_of_mem hmem]
            have hpos : 1 ≤ (SR.filter (fun r => Adj r c)).card := Finset.card_pos.mpr ⟨r₀, hmem⟩
            simp only [hadj, ↓reduceIte]; omega
          · have hnmem : r₀ ∉ SR.filter (fun r => Adj r c) := fun h => hadj (Finset.mem_filter.mp h).2
            rw [Finset.erase_eq_of_notMem hnmem]
            simp only [hadj, ↓reduceIte]; omega
        calc
          ∑ c ∈ SC, (SR.filter (fun r => Adj r c)).card
              = ∑ c ∈ SC, ((if Adj r₀ c then 1 else 0) + (SR'.filter (fun r => Adj r c)).card) :=
                Finset.sum_congr rfl fun c _ => hstep c
          _ = (∑ c ∈ SC, if Adj r₀ c then 1 else 0) + ∑ c ∈ SC, (SR'.filter (fun r => Adj r c)).card :=
                Finset.sum_add_distrib
          _ = (SC.filter (fun c => Adj r₀ c)).card + ∑ c ∈ SC, (SR'.filter (fun r => Adj r c)).card := by
                rw [Finset.card_filter]
      omega
    · let SC' := SC.erase c₀
      have hcard' : SR.card + SC'.card = m := by
        dsimp only [SC']
        have := Finset.card_erase_of_mem hc₀
        have hpos : 1 ≤ SC.card := Finset.card_pos.mpr ⟨c₀, hc₀⟩
        omega
      have hNo' : NoShortClosedWalk Adj (2 * SC'.card) := by
        intro L h1 hle s hs hadj hnb
        have hle' : L ≤ 2 * SC.card := by
          have := Finset.card_erase_of_mem hc₀; omega
        exact hNo L h1 hle' s hs hadj hnb
      have hIH := ih SR SC' hcard' (by omega) hNo'
      have hsumC :
          ∑ c ∈ SC, (SR.filter (fun r => Adj r c)).card =
            (SR.filter (fun r => Adj r c₀)).card +
            ∑ c ∈ SC', (SR.filter (fun r => Adj r c)).card :=
        (Finset.add_sum_erase _ _ hc₀).symm
      have hsumR :
          ∑ r ∈ SR, (SC.filter (fun c => Adj r c)).card =
            (SR.filter (fun r => Adj r c₀)).card +
            ∑ r ∈ SR, (SC'.filter (fun c => Adj r c)).card := by
        have hstep : ∀ r : R,
            (SC.filter (fun c => Adj r c)).card =
              (if Adj r c₀ then 1 else 0) + (SC'.filter (fun c => Adj r c)).card := by
          intro r
          have hflt : SC'.filter (fun c => Adj r c) = (SC.filter (fun c => Adj r c)).erase c₀ := by
            ext c; simp only [SC', Finset.mem_filter, Finset.mem_erase]; tauto
          rw [hflt]
          by_cases hadj : Adj r c₀
          · have hmem : c₀ ∈ SC.filter (fun c => Adj r c) := Finset.mem_filter.mpr ⟨hc₀, hadj⟩
            rw [Finset.card_erase_of_mem hmem]
            have hpos : 1 ≤ (SC.filter (fun c => Adj r c)).card := Finset.card_pos.mpr ⟨c₀, hmem⟩
            simp only [hadj, ↓reduceIte]; omega
          · have hnmem : c₀ ∉ SC.filter (fun c => Adj r c) := fun h => hadj (Finset.mem_filter.mp h).2
            rw [Finset.erase_eq_of_notMem hnmem]
            simp only [hadj, ↓reduceIte]; omega
        calc
          ∑ r ∈ SR, (SC.filter (fun c => Adj r c)).card
              = ∑ r ∈ SR, ((if Adj r c₀ then 1 else 0) + (SC'.filter (fun c => Adj r c)).card) :=
                Finset.sum_congr rfl fun r _ => hstep r
          _ = (∑ r ∈ SR, if Adj r c₀ then 1 else 0) + ∑ r ∈ SR, (SC'.filter (fun c => Adj r c)).card :=
                Finset.sum_add_distrib
          _ = (SR.filter (fun r => Adj r c₀)).card + ∑ r ∈ SR, (SC'.filter (fun c => Adj r c)).card := by
                rw [Finset.card_filter]
      omega

/-! ## Lifted incidence graph and girth > 20 from `WordGroupContract` -/

private def LiftAdj {G : Type} [Group G] (σ : Fin 7 → G) (r : Fin 6 × G) (c : Fin 10 × G) : Prop :=
  baseClassOf (baseClassPeg c.1) r.1 = c.1 ∧ c.2 = r.2 * σ (baseEdgeColor (baseClassPeg c.1) r.1)

private def stepColor {G : Type} : ((Fin 6 × G) ⊕ (Fin 10 × G)) → ((Fin 6 × G) ⊕ (Fin 10 × G)) → Fin 7
  | Sum.inl (u, _), Sum.inr (c, _) => baseEdgeColor (baseClassPeg c) u
  | Sum.inr (c, _), Sum.inl (u, _) => baseEdgeColor (baseClassPeg c) u
  | _, _ => 0

private def vGroup {G : Type} : ((Fin 6 × G) ⊕ (Fin 10 × G)) → G
  | Sum.inl (_, g) => g
  | Sum.inr (_, h) => h

private theorem bipAdj_vGroup {G : Type} [Group G] {σ : Fin 7 → G}
    (hInv : ∀ k : Fin 7, σ k * σ k = 1)
    {v₁ v₂ : (Fin 6 × G) ⊕ (Fin 10 × G)} (h : BipAdj (LiftAdj σ) v₁ v₂) :
    vGroup v₂ = vGroup v₁ * σ (stepColor v₁ v₂) := by
  cases v₁ with
  | inl r =>
    cases v₂ with
    | inl _ => exact False.elim h
    | inr c => exact h.2
  | inr c =>
    cases v₂ with
    | inr _ => exact False.elim h
    | inl r =>
      rcases r with ⟨u, g⟩
      rcases c with ⟨c₀, h₀⟩
      have h2 : h₀ = g * σ (baseEdgeColor (baseClassPeg c₀) u) := h.2
      change g = h₀ * σ (baseEdgeColor (baseClassPeg c₀) u)
      rw [h2, mul_assoc, hInv, mul_one]

private theorem bipAdj_stepColor_ne {G : Type} [Group G] {σ : Fin 7 → G}
    (hInv : ∀ k : Fin 7, σ k * σ k = 1)
    {v₀ v₁ v₂ : (Fin 6 × G) ⊕ (Fin 10 × G)}
    (h01 : BipAdj (LiftAdj σ) v₀ v₁) (h12 : BipAdj (LiftAdj σ) v₁ v₂) (hne : v₀ ≠ v₂) :
    stepColor v₀ v₁ ≠ stepColor v₁ v₂ := by
  cases v₁ with
  | inl r =>
    cases v₀ with
    | inl _ => exact False.elim h01
    | inr c₀ =>
      cases v₂ with
      | inl _ => exact False.elim h12
      | inr c₂ =>
        rcases r with ⟨u, g⟩
        rcases c₀ with ⟨b₀, g₀⟩
        rcases c₂ with ⟨b₂, g₂⟩
        rcases h01 with ⟨h01a, h01b⟩
        rcases h12 with ⟨h12a, h12b⟩
        dsimp only at h01a h01b h12a h12b
        change baseEdgeColor (baseClassPeg b₀) u ≠ baseEdgeColor (baseClassPeg b₂) u
        have hpne : baseClassPeg b₀ ≠ baseClassPeg b₂ := by
          intro hpeq
          apply hne
          have hb : b₀ = b₂ := by rw [← h01a, ← h12a, hpeq]
          have hg : g₀ = g₂ := by rw [h01b, h12b, hpeq]
          rw [hb, hg]
        exact baseEdgeColor_proper_row u _ _ hpne
  | inr c =>
    cases v₀ with
    | inr _ => exact False.elim h01
    | inl r₀ =>
      cases v₂ with
      | inr _ => exact False.elim h12
      | inl r₂ =>
        rcases c with ⟨b, h⟩
        rcases r₀ with ⟨u₀, g₀⟩
        rcases r₂ with ⟨u₂, g₂⟩
        rcases h01 with ⟨h01a, h01b⟩
        rcases h12 with ⟨h12a, h12b⟩
        dsimp only at h01a h01b h12a h12b
        change baseEdgeColor (baseClassPeg b) u₀ ≠ baseEdgeColor (baseClassPeg b) u₂
        have hune : u₀ ≠ u₂ := by
          intro hueq
          apply hne
          have hg₀ : g₀ = h * σ (baseEdgeColor (baseClassPeg b) u₀) := by
            rw [h01b, mul_assoc, hInv, mul_one]
          have hg₂ : g₂ = h * σ (baseEdgeColor (baseClassPeg b) u₂) := by
            rw [h12b, mul_assoc, hInv, mul_one]
          rw [hueq] at hg₀
          rw [hueq, hg₀, hg₂]
        exact baseEdgeColor_proper_cls (baseClassPeg b) u₀ u₂ (h01a.trans h12a.symm) hune

private theorem isReducedWord_ofFn {d : ℕ} :
    ∀ (m : ℕ) (f : Fin m → Fin d),
      (∀ k : ℕ, (hk : k + 1 < m) → f ⟨k, by omega⟩ ≠ f ⟨k + 1, hk⟩) →
      IsReducedWord (List.ofFn f) := by
  intro m
  induction m with
  | zero => intro f _; simp [IsReducedWord]
  | succ n ih =>
    intro f hf
    cases n with
    | zero => simp [IsReducedWord]
    | succ k =>
      have h1 : List.ofFn f = f 0 :: List.ofFn (fun i : Fin (k + 1) => f i.succ) :=
        List.ofFn_succ
      have h2 : List.ofFn (fun i : Fin (k + 1) => f i.succ) =
          f (Fin.succ 0) :: List.ofFn (fun i : Fin k => f i.succ.succ) :=
        List.ofFn_succ
      rw [h1, h2]
      refine ⟨?_, ?_⟩
      · simpa using hf 0 (by omega)
      · rw [← h2]
        exact ih (fun j => f j.succ) (fun j hj => by
          simpa using hf (j + 1) (by omega))

private theorem lift_noShortClosedWalk {G : Type} [Group G] {σ : Fin 7 → G}
    (hInv : ∀ k : Fin 7, σ k * σ k = 1)
    (hGirth : ∀ w : List (Fin 7), 1 ≤ w.length → w.length ≤ 20 → IsReducedWord w →
      (w.map σ).prod ≠ 1) :
    NoShortClosedWalk (LiftAdj σ) 20 := by
  intro L h1 h20 s hclosed hadj hnb
  let f : Fin L → Fin 7 := fun k => stepColor (s k.castSucc) (s k.succ)
  let w : List (Fin 7) := List.ofFn f
  have hw_len : w.length = L := List.length_ofFn
  have hw_red : IsReducedWord w := by
    apply isReducedWord_ofFn L f
    intro k hk
    have h01 : BipAdj (LiftAdj σ) (s ⟨k, by omega⟩) (s ⟨k + 1, by omega⟩) := hadj ⟨k, by omega⟩
    have h12 : BipAdj (LiftAdj σ) (s ⟨k + 1, by omega⟩) (s ⟨k + 2, by omega⟩) := hadj ⟨k + 1, hk⟩
    have hne : s ⟨k, by omega⟩ ≠ s ⟨k + 2, by omega⟩ := hnb k (by omega)
    exact bipAdj_stepColor_ne hInv h01 h12 hne
  have hprod : ∀ m : ℕ, (hm : m ≤ L) →
      vGroup (s ⟨m, by omega⟩) =
        vGroup (s 0) * ((List.ofFn (fun k : Fin m => f ⟨k.val, by omega⟩)).map σ).prod := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have hprev := ih (by omega)
      have hstep := bipAdj_vGroup hInv (hadj ⟨k, by omega⟩)
      have hcat :
          List.ofFn (fun j : Fin (k + 1) => f ⟨j.val, by omega⟩) =
            List.ofFn (fun j : Fin k => f ⟨j.val, by omega⟩) ++ [f ⟨k, by omega⟩] := by
        rw [List.ofFn_succ', List.concat_eq_append]
        rfl
      rw [hcat, List.map_append, List.prod_append, List.map_singleton, List.prod_singleton, ← mul_assoc]
      rw [← hprev]
      exact hstep
  have hL := hprod L le_rfl
  rw [← hclosed] at hL
  have hfn_eq : (fun k : Fin L => f ⟨k.val, by omega⟩) = f := rfl
  rw [hfn_eq] at hL
  have hprod1 : (w.map σ).prod = 1 := by
    have h1' : vGroup (s 0) * 1 = vGroup (s 0) * (w.map σ).prod := by
      rw [mul_one]; exact hL
    exact (mul_left_cancel h1').symm
  exact hGirth w (by omega) (by omega) hw_red hprod1

/-! ## Construction of the lifted board and signature characterization -/

private theorem liftClass_card {G : Type} [Group G] [Fintype G] [DecidableEq G]
    (σ : Fin 7 → G) (hInv : ∀ k : Fin 7, σ k * σ k = 1) (c : Fin 10 × G) :
    (Finset.univ.filter (fun r : Fin 6 × G => LiftAdj σ r c)).card =
      if (baseClassPeg c.1).val < 2 then 2 else 3 := by
  rw [← baseClass_card c.1]
  symm
  refine Finset.card_bij
    (fun u _ => (u, c.2 * σ (baseEdgeColor (baseClassPeg c.1) u))) ?_ ?_ ?_
  · intro u hu
    have hcu : baseClassOf (baseClassPeg c.1) u = c.1 := (Finset.mem_filter.mp hu).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcu, ?_⟩
    simp [mul_assoc, hInv]
  · intro u₁ _ u₂ _ hEq
    exact congrArg Prod.fst hEq
  · intro r hr
    rcases (Finset.mem_filter.mp hr).2 with ⟨hcu, hcg⟩
    refine ⟨r.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcu⟩, ?_⟩
    ext
    · rfl
    · dsimp only; rw [hcg, mul_assoc, hInv, mul_one]

private theorem sum_attach_eq_sum_dite2 {α β : Type*} [Fintype α] [DecidableEq α]
    [AddCommMonoid β] (S : Finset α) (f : ∀ a : α, a ∈ S → β) :
    (∑ a ∈ S.attach, f a.1 a.2) = ∑ a : α, if h : a ∈ S then f a h else 0 := by
  symm
  rw [← Finset.sum_filter_of_ne (p := fun a => a ∈ S)]
  · have hflt : Finset.univ.filter (fun a : α => a ∈ S) = S := by ext a; simp
    rw [hflt]
    refine Finset.sum_bij (fun a ha => ⟨a, ha⟩) (fun _ _ => Finset.mem_attach _ _) ?_ ?_ ?_
    · intro a₁ _ a₂ _ h; exact congrArg Subtype.val h
    · intro x _; exact ⟨x.1, x.2, rfl⟩
    · intro a ha; simp [ha]
  · intro a _ hne
    by_contra hnot
    exact hne (by simp [hnot])

/-- Construct the canonical lifted two-matching board from a girth->20 involution group. -/
theorem exists_block2 (hWord : WordGroupContract) :
    ∃ (g : ℕ), 1 ≤ g ∧
      ∃ B : Board 5 (block2Orders g) (6 * g),
        B.FullPalette ∧ B.Resolves ∧ B.SignatureSet ⊆ TransferSet 0 {1, 2} := by
  obtain ⟨G, hGrp, hFin, hDec, σ, hInv, _, hGirth⟩ := hWord 7 20 (by decide) (by decide)
  let _ : Group G := hGrp
  let _ : Fintype G := hFin
  let _ : DecidableEq G := hDec
  let g : ℕ := Fintype.card G
  have hg_pos : 1 ≤ g := Fintype.card_pos_iff.mpr ⟨(1 : G)⟩
  let eG : G ≃ Fin g := Fintype.equivFin G
  -- Equivalences between `Fin (6*g)` and `Fin 6 × G`, and between colors on pegs `1..4` and lifted classes.
  let rowToPair : Fin (6 * g) → Fin 6 × G := fun r =>
    (⟨r.val / g, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq r.isLt (mul_comm 6 g))⟩,
     eG.symm ⟨r.val % g, Nat.mod_lt _ hg_pos⟩)
  let pairToRow : Fin 6 × G → Fin (6 * g) := fun p =>
    ⟨p.1.val * g + (eG p.2).val, by
      have h1 := p.1.isLt
      have h2 := (eG p.2).isLt
      have : p.1.val * g + (eG p.2).val < (p.1.val + 1) * g := by
        rw [Nat.add_mul, one_mul]; omega
      exact lt_of_lt_of_le this (Nat.mul_le_mul_right g h1)⟩
  have hrow_left : ∀ r : Fin (6 * g), pairToRow (rowToPair r) = r := by
    intro r
    apply Fin.ext
    dsimp [pairToRow, rowToPair]
    rw [Equiv.apply_symm_apply]
    dsimp only
    rw [mul_comm, Nat.div_add_mod]
  have hrow_right : ∀ p : Fin 6 × G, rowToPair (pairToRow p) = p := by
    intro ⟨u, x⟩
    ext
    · dsimp [rowToPair, pairToRow]
      have h2 := (eG x).isLt
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hg_pos, Nat.div_eq_of_lt h2, zero_add]
    · dsimp [rowToPair, pairToRow]
      have h2 := (eG x).isLt
      have hmod : (u.val * g + (eG x).val) % g = (eG x).val := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h2]
      have hfin : (⟨(u.val * g + (eG x).val) % g, Nat.mod_lt _ hg_pos⟩ : Fin g) = eG x :=
        Fin.ext hmod
      rw [hfin, Equiv.symm_apply_apply]
  -- Define lifted board `B : Board 5 (block2Orders g) (6 * g)`.
  let mkColor (m : ℕ) (loc : ℕ) (hloc : loc < m) (x : G) : Fin (m * g) :=
    ⟨loc * g + (eG x).val, by
      have h2 := (eG x).isLt
      have : loc * g + (eG x).val < (loc + 1) * g := by rw [Nat.add_mul, one_mul]; omega
      exact lt_of_lt_of_le this (Nat.mul_le_mul_right g hloc)⟩
  let B : Board 5 (block2Orders g) (6 * g) := fun r p =>
    let ux := rowToPair r
    match p with
    | ⟨0, _⟩ => ⟨r.val, by change r.val < 6 * g; exact r.isLt⟩
    | ⟨1, _⟩ =>
      let c := baseClassOf 0 ux.1
      mkColor 3 (baseClassLocal c) (by
        have hlt := baseClassLocal_lt c
        have hp : baseClassPeg c = 0 := baseClassOf_peg 0 ux.1
        rw [hp] at hlt; simpa using hlt) (ux.2 * σ (baseEdgeColor 0 ux.1))
    | ⟨2, _⟩ =>
      let c := baseClassOf 1 ux.1
      mkColor 3 (baseClassLocal c) (by
        have hlt := baseClassLocal_lt c
        have hp : baseClassPeg c = 1 := baseClassOf_peg 1 ux.1
        rw [hp] at hlt; simpa using hlt) (ux.2 * σ (baseEdgeColor 1 ux.1))
    | ⟨3, _⟩ =>
      let c := baseClassOf 2 ux.1
      mkColor 2 (baseClassLocal c) (by
        have hlt := baseClassLocal_lt c
        have hp : baseClassPeg c = 2 := baseClassOf_peg 2 ux.1
        rw [hp] at hlt; simpa using hlt) (ux.2 * σ (baseEdgeColor 2 ux.1))
    | ⟨4, _⟩ =>
      let c := baseClassOf 3 ux.1
      mkColor 2 (baseClassLocal c) (by
        have hlt := baseClassLocal_lt c
        have hp : baseClassPeg c = 3 := baseClassOf_peg 3 ux.1
        rw [hp] at hlt; simpa using hlt) (ux.2 * σ (baseEdgeColor 3 ux.1))
  -- Map colors on pegs `1..4` bijectively to lifted classes `Fin 10 × G`.
  let colorToClass : (p : Fin 5) → p ≠ 0 → Fin (block2Orders g p) → Fin 10 × G
    | ⟨0, _⟩, h, _ => False.elim (h rfl)
    | ⟨1, _⟩, _, c =>
      (⟨c.val / g, by
        have hc : c.val < 3 * g := c.isLt
        have : c.val / g < 3 := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hc)
        omega⟩, eG.symm ⟨c.val % g, Nat.mod_lt _ hg_pos⟩)
    | ⟨2, _⟩, _, c =>
      (⟨3 + c.val / g, by
        have hc : c.val < 3 * g := c.isLt
        have : c.val / g < 3 := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hc)
        omega⟩, eG.symm ⟨c.val % g, Nat.mod_lt _ hg_pos⟩)
    | ⟨3, _⟩, _, c =>
      (⟨6 + c.val / g, by
        have hc : c.val < 2 * g := c.isLt
        have : c.val / g < 2 := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hc)
        omega⟩, eG.symm ⟨c.val % g, Nat.mod_lt _ hg_pos⟩)
    | ⟨4, _⟩, _, c =>
      (⟨8 + c.val / g, by
        have hc : c.val < 2 * g := c.isLt
        have : c.val / g < 2 := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hc)
        omega⟩, eG.symm ⟨c.val % g, Nat.mod_lt _ hg_pos⟩)
  -- Key properties of `colorToClass`.
  have hcolor_peg : ∀ (p : Fin 5) (hp : p ≠ 0) (c : Fin (block2Orders g p)),
      (baseClassPeg (colorToClass p hp c).1).val + 1 = p.val := by
    intro p hp c
    match p with
    | ⟨0, _⟩ => exact False.elim (hp rfl)
    | ⟨1, _⟩ =>
      have hc : c.val < 3 * g := c.isLt
      have hdiv : c.val / g < 3 := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hc)
      dsimp only [colorToClass, baseClassPeg]
      simp only [hdiv, ↓reduceIte]; rfl
    | ⟨2, _⟩ =>
      have hc : c.val < 3 * g := c.isLt
      have hdiv : c.val / g < 3 := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hc)
      have h0 : 0 ≤ c.val / g := Nat.zero_le _
      dsimp only [colorToClass, baseClassPeg]
      have h1 : ¬ (3 + c.val / g < 3) := by omega
      have h2 : 3 + c.val / g < 6 := by omega
      simp only [h1, h2, ↓reduceIte]; rfl
    | ⟨3, _⟩ =>
      have hc : c.val < 2 * g := c.isLt
      have hdiv : c.val / g < 2 := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hc)
      have h0 : 0 ≤ c.val / g := Nat.zero_le _
      dsimp only [colorToClass, baseClassPeg]
      have h1 : ¬ (6 + c.val / g < 3) := by omega
      have h2 : ¬ (6 + c.val / g < 6) := by omega
      have h3 : 6 + c.val / g < 8 := by omega
      simp only [h1, h2, h3, ↓reduceIte]; rfl
    | ⟨4, _⟩ =>
      have hc : c.val < 2 * g := c.isLt
      have hdiv : c.val / g < 2 := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hc)
      have h0 : 0 ≤ c.val / g := Nat.zero_le _
      dsimp only [colorToClass, baseClassPeg]
      have h1 : ¬ (8 + c.val / g < 3) := by omega
      have h2 : ¬ (8 + c.val / g < 6) := by omega
      have h3 : ¬ (8 + c.val / g < 8) := by omega
      simp only [h1, h2, h3, ↓reduceIte]; rfl
  have hcolor_inj : ∀ (p : Fin 5) (hp : p ≠ 0) (c₁ c₂ : Fin (block2Orders g p)),
      colorToClass p hp c₁ = colorToClass p hp c₂ → c₁ = c₂ := by
    intro p hp c₁ c₂ hEq
    have h1 : (colorToClass p hp c₁).1.val = (colorToClass p hp c₂).1.val :=
      congrArg (fun z => z.1.val) hEq
    have h2 : (eG (colorToClass p hp c₁).2).val = (eG (colorToClass p hp c₂).2).val :=
      congrArg (fun z => (eG z.2).val) hEq
    match p with
    | ⟨0, _⟩ => exact False.elim (hp rfl)
    | ⟨1, _⟩ =>
      simp only [colorToClass, Equiv.apply_symm_apply] at h1 h2
      apply Fin.ext; rw [← Nat.div_add_mod c₁.val g, ← Nat.div_add_mod c₂.val g, h1, h2]
    | ⟨2, _⟩ =>
      simp only [colorToClass, Equiv.apply_symm_apply] at h1 h2
      have h1' : c₁.val / g = c₂.val / g := by omega
      apply Fin.ext; rw [← Nat.div_add_mod c₁.val g, ← Nat.div_add_mod c₂.val g, h1', h2]
    | ⟨3, _⟩ =>
      simp only [colorToClass, Equiv.apply_symm_apply] at h1 h2
      have h1' : c₁.val / g = c₂.val / g := by omega
      apply Fin.ext; rw [← Nat.div_add_mod c₁.val g, ← Nat.div_add_mod c₂.val g, h1', h2]
    | ⟨4, _⟩ =>
      simp only [colorToClass, Equiv.apply_symm_apply] at h1 h2
      have h1' : c₁.val / g = c₂.val / g := by omega
      apply Fin.ext; rw [← Nat.div_add_mod c₁.val g, ← Nat.div_add_mod c₂.val g, h1', h2]
  -- Equivalence between `B r p = c` and `LiftAdj σ (rowToPair r) (colorToClass p hp c)`.
  have hB_iff_lift : ∀ (r : Fin (6 * g)) (p : Fin 5) (hp : p ≠ 0) (c : Fin (block2Orders g p)),
      B r p = c ↔ LiftAdj σ (rowToPair r) (colorToClass p hp c) := by
    intro r p hp c
    have hmk_val : ∀ (loc : ℕ) (x : G) {n : ℕ} (c' : Fin n),
        loc * g + (eG x).val = c'.val ↔
          (loc = c'.val / g ∧ x = eG.symm ⟨c'.val % g, Nat.mod_lt _ hg_pos⟩) := by
      intro loc x n c'
      constructor
      · intro hv
        have hxlt := (eG x).isLt
        constructor
        · rw [← hv, Nat.add_comm, Nat.add_mul_div_right _ _ hg_pos, Nat.div_eq_of_lt hxlt, zero_add]
        · have hmod : c'.val % g = (eG x).val := by
            rw [← hv, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hxlt]
          have hfin : (⟨c'.val % g, Nat.mod_lt _ hg_pos⟩ : Fin g) = eG x := Fin.ext hmod
          rw [hfin, Equiv.symm_apply_apply]
      · rintro ⟨h1, h2⟩
        rw [h1, h2, Equiv.apply_symm_apply]
        dsimp only
        rw [mul_comm, Nat.div_add_mod]
    match p with
    | ⟨0, _⟩ => exact False.elim (hp rfl)
    | ⟨1, _⟩ =>
      have hc : c.val < 3 * g := c.isLt
      have hdiv : c.val / g < 3 := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hc)
      have hpeg : baseClassPeg (colorToClass 1 hp c).1 = 0 := by
        dsimp only [colorToClass, baseClassPeg]; simp only [hdiv, ↓reduceIte]
      rw [Fin.ext_iff]
      dsimp only [B, mkColor]
      rw [hmk_val]
      unfold LiftAdj
      rw [hpeg]
      have hloc_iff : baseClassLocal (baseClassOf 0 (rowToPair r).1) = c.val / g ↔
          baseClassOf 0 (rowToPair r).1 = (colorToClass 1 hp c).1 := by
        have hrec := baseClass_reconstruct (baseClassOf 0 (rowToPair r).1)
        rw [baseClassOf_peg] at hrec
        change 0 + baseClassLocal (baseClassOf 0 (rowToPair r).1) = (baseClassOf 0 (rowToPair r).1).val at hrec
        simp only [colorToClass, Fin.ext_iff]
        omega
      rw [hloc_iff, eq_comm (a := (colorToClass 1 hp c).2)]
    | ⟨2, _⟩ =>
      have hc : c.val < 3 * g := c.isLt
      have hdiv : c.val / g < 3 := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hc)
      have h0 : 0 ≤ c.val / g := Nat.zero_le _
      have hpeg : baseClassPeg (colorToClass 2 hp c).1 = 1 := by
        dsimp only [colorToClass, baseClassPeg]
        have h1 : ¬ (3 + c.val / g < 3) := by omega
        have h2 : 3 + c.val / g < 6 := by omega
        simp only [h1, h2, ↓reduceIte]
      rw [Fin.ext_iff]
      dsimp only [B, mkColor]
      rw [hmk_val]
      unfold LiftAdj
      rw [hpeg]
      have hloc_iff : baseClassLocal (baseClassOf 1 (rowToPair r).1) = c.val / g ↔
          baseClassOf 1 (rowToPair r).1 = (colorToClass 2 hp c).1 := by
        have hrec := baseClass_reconstruct (baseClassOf 1 (rowToPair r).1)
        rw [baseClassOf_peg] at hrec
        change 3 + baseClassLocal (baseClassOf 1 (rowToPair r).1) = (baseClassOf 1 (rowToPair r).1).val at hrec
        simp only [colorToClass, Fin.ext_iff]
        omega
      rw [hloc_iff, eq_comm (a := (colorToClass 2 hp c).2)]
    | ⟨3, _⟩ =>
      have hc : c.val < 2 * g := c.isLt
      have hdiv : c.val / g < 2 := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hc)
      have h0 : 0 ≤ c.val / g := Nat.zero_le _
      have hpeg : baseClassPeg (colorToClass 3 hp c).1 = 2 := by
        dsimp only [colorToClass, baseClassPeg]
        have h1 : ¬ (6 + c.val / g < 3) := by omega
        have h2 : ¬ (6 + c.val / g < 6) := by omega
        have h3 : 6 + c.val / g < 8 := by omega
        simp only [h1, h2, h3, ↓reduceIte]
      rw [Fin.ext_iff]
      dsimp only [B, mkColor]
      rw [hmk_val]
      unfold LiftAdj
      rw [hpeg]
      have hloc_iff : baseClassLocal (baseClassOf 2 (rowToPair r).1) = c.val / g ↔
          baseClassOf 2 (rowToPair r).1 = (colorToClass 3 hp c).1 := by
        have hrec := baseClass_reconstruct (baseClassOf 2 (rowToPair r).1)
        rw [baseClassOf_peg] at hrec
        change 6 + baseClassLocal (baseClassOf 2 (rowToPair r).1) = (baseClassOf 2 (rowToPair r).1).val at hrec
        simp only [colorToClass, Fin.ext_iff]
        omega
      rw [hloc_iff, eq_comm (a := (colorToClass 3 hp c).2)]
    | ⟨4, _⟩ =>
      have hc : c.val < 2 * g := c.isLt
      have hdiv : c.val / g < 2 := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hc)
      have h0 : 0 ≤ c.val / g := Nat.zero_le _
      have hpeg : baseClassPeg (colorToClass 4 hp c).1 = 3 := by
        dsimp only [colorToClass, baseClassPeg]
        have h1 : ¬ (8 + c.val / g < 3) := by omega
        have h2 : ¬ (8 + c.val / g < 6) := by omega
        have h3 : ¬ (8 + c.val / g < 8) := by omega
        simp only [h1, h2, h3, ↓reduceIte]
      rw [Fin.ext_iff]
      dsimp only [B, mkColor]
      rw [hmk_val]
      unfold LiftAdj
      rw [hpeg]
      have hloc_iff : baseClassLocal (baseClassOf 3 (rowToPair r).1) = c.val / g ↔
          baseClassOf 3 (rowToPair r).1 = (colorToClass 4 hp c).1 := by
        have hrec := baseClass_reconstruct (baseClassOf 3 (rowToPair r).1)
        rw [baseClassOf_peg] at hrec
        change 8 + baseClassLocal (baseClassOf 3 (rowToPair r).1) = (baseClassOf 3 (rowToPair r).1).val at hrec
        simp only [colorToClass, Fin.ext_iff]
        omega
      rw [hloc_iff, eq_comm (a := (colorToClass 4 hp c).2)]
  -- 1. Prove `B.FullPalette`.
  have hFull : B.FullPalette := by
    intro p c
    by_cases hp0 : p = 0
    · subst hp0
      refine ⟨⟨c.val, c.isLt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.ext rfl⟩⟩
    · let cl := colorToClass p hp0 c
      obtain ⟨u, hu⟩ := baseClass_surj cl.1
      let r := pairToRow (u, cl.2 * σ (baseEdgeColor (baseClassPeg cl.1) u))
      refine ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      rw [hB_iff_lift r p hp0 c]
      unfold LiftAdj
      rw [hrow_right]
      exact ⟨hu, by dsimp only [cl]; rw [mul_assoc, hInv, mul_one]⟩
  -- 2. Prove `B.SignatureSet ⊆ TransferSet 0 {1, 2}` using girth > 20 + bipartite degree sum.
  have hSig : B.SignatureSet ⊆ TransferSet 0 {1, 2} := by
    rintro ⟨M, N⟩ ⟨f, gfn, hne, hdiff, hsum⟩
    let M' : Finset (Fin 5) := M.erase 0
    let N' : Finset (Fin 5) := N.erase 0
    let Cpos : Finset (Fin 10 × G) :=
      M'.attach.image (fun p => colorToClass p.1 (Finset.mem_erase.mp p.2).1
        (f p.1 (Finset.mem_erase.mp p.2).2))
    let Cneg : Finset (Fin 10 × G) :=
      N'.attach.image (fun p => colorToClass p.1 (Finset.mem_erase.mp p.2).1
        (gfn p.1 (Finset.mem_erase.mp p.2).2))
    let Csel : Finset (Fin 10 × G) := Cpos ∪ Cneg
    -- `Cpos` and `Cneg` are disjoint (different pegs have distinct `baseClassPeg`, same peg has `f p ≠ gfn p`).
    have hCdisj : Disjoint Cpos Cneg := by
      rw [Finset.disjoint_left]
      intro c hcP hcN
      rcases Finset.mem_image.mp hcP with ⟨⟨p₁, hp₁⟩, _, rfl⟩
      rcases Finset.mem_image.mp hcN with ⟨⟨p₂, hp₂⟩, _, hEq⟩
      have hp₁0 : p₁ ≠ 0 := (Finset.mem_erase.mp hp₁).1
      have hp₂0 : p₂ ≠ 0 := (Finset.mem_erase.mp hp₂).1
      have hp_eq : p₁ = p₂ := by
        have h1 := hcolor_peg p₁ hp₁0 (f p₁ (Finset.mem_erase.mp hp₁).2)
        have h2 := hcolor_peg p₂ hp₂0 (gfn p₂ (Finset.mem_erase.mp hp₂).2)
        have hpeg := congrArg (fun z : Fin 10 × G => (baseClassPeg z.1).val) hEq
        dsimp only at hpeg
        exact Fin.ext (by omega)
      subst hp_eq
      exact hdiff p₁ (Finset.mem_erase.mp hp₁).2 (Finset.mem_erase.mp hp₂).2
        (hcolor_inj p₁ hp₁0 _ _ hEq.symm)
    -- `Csel.card ≤ 8`, so `2 * Csel.card ≤ 16 ≤ 20`.
    have hCsel_le8 : Csel.card ≤ 8 := by
      have hM' : M'.card ≤ 4 := by
        have : M' ⊆ Finset.univ.erase 0 := fun x hx =>
          Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hx).1, Finset.mem_univ x⟩
        exact le_trans (Finset.card_le_card this) (by simp)
      have hN' : N'.card ≤ 4 := by
        have : N' ⊆ Finset.univ.erase 0 := fun x hx =>
          Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hx).1, Finset.mem_univ x⟩
        exact le_trans (Finset.card_le_card this) (by simp)
      have hP : Cpos.card ≤ M'.card := le_trans Finset.card_image_le (by simp)
      have hN : Cneg.card ≤ N'.card := le_trans Finset.card_image_le (by simp)
      exact le_trans (Finset.card_union_le _ _) (by omega)
    have hNoCsel : NoShortClosedWalk (LiftAdj σ) (2 * Csel.card) := by
      intro L h1 hle s hs hadj hnb
      exact lift_noShortClosedWalk hInv hGirth L h1 (by omega) s hs hadj hnb
    -- Singleton rows on peg `0`.
    let Spos : Finset (Fin 6 × G) :=
      if h0 : (0 : Fin 5) ∈ M then {rowToPair ⟨(f 0 h0).val, (f 0 h0).isLt⟩} else ∅
    let Sneg : Finset (Fin 6 × G) :=
      if h0 : (0 : Fin 5) ∈ N then {rowToPair ⟨(gfn 0 h0).val, (gfn 0 h0).isLt⟩} else ∅
    have hSdisj : Disjoint Spos Sneg := by
      rw [Finset.disjoint_left]
      intro r hrP hrN
      dsimp [Spos] at hrP; dsimp [Sneg] at hrN
      split_ifs at hrP with hM0
      · split_ifs at hrN with hN0
        · simp only [Finset.mem_singleton] at hrP hrN
          have heq : rowToPair ⟨(f 0 hM0).val, (f 0 hM0).isLt⟩ =
              rowToPair ⟨(gfn 0 hN0).val, (gfn 0 hN0).isLt⟩ := hrP.symm.trans hrN
          have hrow := congrArg pairToRow heq
          rw [hrow_left, hrow_left] at hrow
          exact hdiff 0 hM0 hN0 (Fin.ext (congrArg Fin.val hrow))
        · simp at hrN
      · simp at hrP
    -- Active row set `Rrel`: all rows touched by `Csel` or in `Spos ∪ Sneg`.
    let Rrel : Finset (Fin 6 × G) :=
      Finset.univ.filter (fun r : Fin 6 × G => (∃ c ∈ Csel, LiftAdj σ r c) ∨ r ∈ Spos ∪ Sneg)
    -- Balance equation at every lifted row `r : Fin 6 × G`:
    -- `(1_{r ∈ Spos}) + |{c ∈ Cpos | LiftAdj r c}| = (1_{r ∈ Sneg}) + |{c ∈ Cneg | LiftAdj r c}|`.
    have hbal : ∀ r : Fin 6 × G,
        (if r ∈ Spos then 1 else 0) + (Cpos.filter (fun c => LiftAdj σ r c)).card =
        (if r ∈ Sneg then 1 else 0) + (Cneg.filter (fun c => LiftAdj σ r c)).card := by
      intro r
      have hside : ∀ (S : Finset (Fin 5)) (fn : ∀ p : Fin 5, p ∈ S → Fin (block2Orders g p)),
          ((∑ p ∈ S.attach, B.colorInd p.1 (fn p.1 p.2) (pairToRow r)) : ℤ) =
            ((if r ∈ (if h0 : (0 : Fin 5) ∈ S then {rowToPair ⟨(fn 0 h0).val, (fn 0 h0).isLt⟩} else (∅ : Finset (Fin 6 × G)))
              then (1 : ℕ) else 0) +
             (((S.erase 0).attach.image (fun p => colorToClass p.1 (Finset.mem_erase.mp p.2).1
                (fn p.1 (Finset.mem_erase.mp p.2).2))).filter (fun c => LiftAdj σ r c)).card : ℕ) := by
        intro S fn
        -- Split `∑ p ∈ S.attach` into `p = 0` and `p ∈ S.erase 0`.
        have hinjS : Set.InjOn (fun p : {x // x ∈ S.erase 0} =>
            colorToClass p.1 (Finset.mem_erase.mp p.2).1 (fn p.1 (Finset.mem_erase.mp p.2).2))
            ↑((S.erase 0).attach) := by
          intro p₁ _ p₂ _ hEq
          have hp₁0 := (Finset.mem_erase.mp p₁.2).1
          have hp₂0 := (Finset.mem_erase.mp p₂.2).1
          have h1 := hcolor_peg p₁.1 hp₁0 (fn p₁.1 (Finset.mem_erase.mp p₁.2).2)
          have h2 := hcolor_peg p₂.1 hp₂0 (fn p₂.1 (Finset.mem_erase.mp p₂.2).2)
          have hpeg := congrArg (fun z : Fin 10 × G => (baseClassPeg z.1).val) hEq
          dsimp only at hpeg
          exact Subtype.ext (Fin.ext (by omega))
        have hcard_img :
            (((S.erase 0).attach.image (fun p => colorToClass p.1 (Finset.mem_erase.mp p.2).1
                (fn p.1 (Finset.mem_erase.mp p.2).2))).filter (fun c => LiftAdj σ r c)).card =
            ((S.erase 0).attach.filter (fun p =>
                B (pairToRow r) p.1 = fn p.1 (Finset.mem_erase.mp p.2).2)).card := by
          rw [Finset.filter_image, Finset.card_image_of_injOn (hinjS.mono (by simp))]
          congr 1; ext p
          simp only [Finset.mem_filter, Finset.mem_attach, true_and]
          rw [hB_iff_lift (pairToRow r) p.1 (Finset.mem_erase.mp p.2).1 _, hrow_right]
        have hsum_er :
            (∑ p ∈ (S.erase 0).attach, B.colorInd p.1 (fn p.1 (Finset.mem_erase.mp p.2).2) (pairToRow r)) =
              (((S.erase 0).attach.filter (fun p =>
                B (pairToRow r) p.1 = fn p.1 (Finset.mem_erase.mp p.2).2)).card : ℤ) := by
          unfold Board.colorInd
          rw [Finset.card_filter]
          push_cast
          refine Finset.sum_congr rfl fun p _ => ?_
          split_ifs <;> rfl
        have hsum_split :
            (∑ p ∈ S.attach, B.colorInd p.1 (fn p.1 p.2) (pairToRow r)) =
              (if h0 : (0 : Fin 5) ∈ S then B.colorInd 0 (fn 0 h0) (pairToRow r) else 0) +
              ∑ p ∈ (S.erase 0).attach, B.colorInd p.1 (fn p.1 (Finset.mem_erase.mp p.2).2) (pairToRow r) := by
          rw [sum_attach_eq_sum_dite2 S (fun p hp => B.colorInd p (fn p hp) (pairToRow r)),
            ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin 5))]
          congr 1
          rw [sum_attach_eq_sum_dite2 (S.erase 0) (fun p hp => B.colorInd p (fn p (Finset.mem_erase.mp hp).2) (pairToRow r))]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin 5))]
          simp only [Finset.notMem_erase, ↓reduceDIte, zero_add]
          refine Finset.sum_congr rfl fun p hp => ?_
          have hp0 : p ≠ 0 := (Finset.mem_erase.mp hp).1
          by_cases hpS : p ∈ S
          · have hpE : p ∈ S.erase 0 := Finset.mem_erase.mpr ⟨hp0, hpS⟩
            simp [hpS, hpE]
          · have hpE : p ∉ S.erase 0 := fun h => hpS (Finset.mem_erase.mp h).2
            simp [hpS, hpE]
        have h0term :
            (if h0 : (0 : Fin 5) ∈ S then B.colorInd 0 (fn 0 h0) (pairToRow r) else 0) =
              ((if r ∈ (if h0 : (0 : Fin 5) ∈ S then {rowToPair ⟨(fn 0 h0).val, (fn 0 h0).isLt⟩} else (∅ : Finset (Fin 6 × G)))
                then (1 : ℕ) else 0) : ℤ) := by
          by_cases h0 : (0 : Fin 5) ∈ S
          · simp only [h0, ↓reduceDIte, Board.colorInd, Finset.mem_singleton]
            have hiff : B (pairToRow r) 0 = fn 0 h0 ↔ r = rowToPair ⟨(fn 0 h0).val, (fn 0 h0).isLt⟩ := by
              constructor
              · intro h
                have hrow : pairToRow r = ⟨(fn 0 h0).val, (fn 0 h0).isLt⟩ := Fin.ext (congrArg Fin.val h)
                rw [← hrow, hrow_right]
              · intro hr
                apply Fin.ext
                change (pairToRow r).val = (fn 0 h0).val
                rw [hr, hrow_left]
            simp only [hiff]
            split_ifs <;> rfl
          · simp [h0]
        rw [hsum_split, h0term, hsum_er, ← hcard_img]
        push_cast; rfl
      have hZ := hsum (pairToRow r)
      rw [hside M f, hside N gfn] at hZ
      exact_mod_cast hZ
    -- Every class `c ∈ Csel` has ALL its lifted rows in `Rrel`, hence exact degree 2 (peg 1,2) or 3 (peg 3,4).
    have hdegC : ∀ c ∈ Csel,
        (Rrel.filter (fun r => LiftAdj σ r c)).card = if (baseClassPeg c.1).val < 2 then 2 else 3 := by
      intro c hc
      have hflt : Rrel.filter (fun r => LiftAdj σ r c) = Finset.univ.filter (fun r => LiftAdj σ r c) := by
        ext r
        simp only [Rrel, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h => h.2, fun h => ⟨Or.inl ⟨c, hc, h⟩, h⟩⟩
      rw [hflt, liftClass_card σ hInv c]
    -- Degree of every row `r ∈ Rrel` splits by `Cpos ⊔ Cneg`.
    have hdegR_split : ∀ r : Fin 6 × G,
        (Csel.filter (fun c => LiftAdj σ r c)).card =
          (Cpos.filter (fun c => LiftAdj σ r c)).card + (Cneg.filter (fun c => LiftAdj σ r c)).card := by
      intro r
      have hflt : Csel.filter (fun c => LiftAdj σ r c) =
          Cpos.filter (fun c => LiftAdj σ r c) ∪ Cneg.filter (fun c => LiftAdj σ r c) := by
        ext c; simp only [Csel, Finset.mem_filter, Finset.mem_union]; tauto
      rw [hflt, Finset.card_union_of_disjoint]
      exact Finset.disjoint_filter_filter hCdisj
    -- Every row `r ∈ Rrel \ (Spos ∪ Sneg)` has degree ≥ 2, and every `r ∈ Spos ∪ Sneg` has degree ≥ 1.
    have hdegR_ge : ∀ r ∈ Rrel,
        (r ∉ Spos ∪ Sneg → 2 ≤ (Csel.filter (fun c => LiftAdj σ r c)).card) ∧
        (r ∈ Spos ∪ Sneg → 1 ≤ (Csel.filter (fun c => LiftAdj σ r c)).card) := by
      intro r hr
      have hb := hbal r
      have hsp := hdegR_split r
      constructor
      · intro hnot
        have hnotP : r ∉ Spos := fun h => hnot (Finset.mem_union_left _ h)
        have hnotN : r ∉ Sneg := fun h => hnot (Finset.mem_union_right _ h)
        simp only [hnotP, hnotN, ↓reduceIte, zero_add] at hb
        have hex : ∃ c ∈ Csel, LiftAdj σ r c := by
          rcases (Finset.mem_filter.mp hr).2 with h | h
          · exact h
          · exact False.elim (hnot h)
        rcases hex with ⟨c, hc, hadj⟩
        have hpos : 1 ≤ (Csel.filter (fun c => LiftAdj σ r c)).card :=
          Finset.card_pos.mpr ⟨c, Finset.mem_filter.mpr ⟨hc, hadj⟩⟩
        omega
      · intro hmem
        rcases Finset.mem_union.mp hmem with hrP | hrN
        · have hrN' : r ∉ Sneg := Finset.disjoint_left.mp hSdisj hrP
          simp only [hrP, hrN', ↓reduceIte] at hb
          omega
        · have hrP' : r ∉ Spos := Finset.disjoint_right.mp hSdisj hrN
          simp only [hrP', hrN, ↓reduceIte] at hb
          omega
    -- `Rrel.Nonempty ∨ Csel.Nonempty` since `M.Nonempty ∨ N.Nonempty`.
    have hRC_ne : Rrel.Nonempty ∨ Csel.Nonempty := by
      by_cases h0M : (0 : Fin 5) ∈ M
      · left
        let r0 := rowToPair ⟨(f 0 h0M).val, (f 0 h0M).isLt⟩
        exact ⟨r0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr (Finset.mem_union_left _ (by simp [Spos, h0M, r0]))⟩⟩
      · by_cases h0N : (0 : Fin 5) ∈ N
        · left
          let r0 := rowToPair ⟨(gfn 0 h0N).val, (gfn 0 h0N).isLt⟩
          exact ⟨r0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr (Finset.mem_union_right _ (by simp [Sneg, h0N, r0]))⟩⟩
        · right
          rcases hne with ⟨p, hp⟩ | ⟨p, hp⟩
          · have hp0 : p ≠ 0 := fun h => h0M (h ▸ hp)
            have hpM' : p ∈ M' := Finset.mem_erase.mpr ⟨hp0, hp⟩
            exact ⟨colorToClass p hp0 (f p hp),
              Finset.mem_union_left _ (Finset.mem_image.mpr ⟨⟨p, hpM'⟩, Finset.mem_attach _ _, rfl⟩)⟩
          · have hp0 : p ≠ 0 := fun h => h0N (h ▸ hp)
            have hpN' : p ∈ N' := Finset.mem_erase.mpr ⟨hp0, hp⟩
            exact ⟨colorToClass p hp0 (gfn p hp),
              Finset.mem_union_right _ (Finset.mem_image.mpr ⟨⟨p, hpN'⟩, Finset.mem_attach _ _, rfl⟩)⟩
    have hRC_pos : 1 ≤ Rrel.card + Csel.card := by
      rcases hRC_ne with h | h
      · have := Finset.Nonempty.card_pos h; omega
      · have := Finset.Nonempty.card_pos h; omega
    -- Apply `bipartite_sum_degree_le` to `(Rrel, Csel)`!
    have hdegSum := bipartite_sum_degree_le (Rrel.card + Csel.card) Rrel Csel rfl hRC_pos hNoCsel
    -- Lower-bound `∑ r ∈ Rrel, deg(r)` and `∑ c ∈ Csel, deg(c)`.
    have hSsub : Spos ∪ Sneg ⊆ Rrel := fun r hr =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr hr⟩
    have hScard_le2 : (Spos ∪ Sneg).card ≤ 2 := by
      refine le_trans (Finset.card_union_le _ _) ?_
      have h1 : Spos.card ≤ 1 := by dsimp [Spos]; split_ifs <;> simp
      have h2 : Sneg.card ≤ 1 := by dsimp [Sneg]; split_ifs <;> simp
      omega
    have hRsum_lb : 2 * Rrel.card ≤
        (∑ r ∈ Rrel, (Csel.filter (fun c => LiftAdj σ r c)).card) + (Spos ∪ Sneg).card := by
      have hterm : ∀ r ∈ Rrel,
          2 ≤ (Csel.filter (fun c => LiftAdj σ r c)).card + (if r ∈ Spos ∪ Sneg then 1 else 0) := by
        intro r hr
        by_cases hm : r ∈ Spos ∪ Sneg
        · have := (hdegR_ge r hr).2 hm; simp only [hm, ↓reduceIte]; omega
        · have := (hdegR_ge r hr).1 hm; simp only [hm, ↓reduceIte]; omega
      calc
        2 * Rrel.card = ∑ _r ∈ Rrel, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ r ∈ Rrel, ((Csel.filter (fun c => LiftAdj σ r c)).card + (if r ∈ Spos ∪ Sneg then 1 else 0)) :=
              Finset.sum_le_sum hterm
        _ = (∑ r ∈ Rrel, (Csel.filter (fun c => LiftAdj σ r c)).card) +
              ∑ r ∈ Rrel, (if r ∈ Spos ∪ Sneg then 1 else 0) := Finset.sum_add_distrib
        _ = (∑ r ∈ Rrel, (Csel.filter (fun c => LiftAdj σ r c)).card) + (Spos ∪ Sneg).card := by
              rw [← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hSsub]
    let Ctri := Csel.filter (fun c => ¬ ((baseClassPeg c.1).val < 2))
    have hCsum_eq :
        ∑ c ∈ Csel, (Rrel.filter (fun r => LiftAdj σ r c)).card = 2 * Csel.card + Ctri.card := by
      calc
        ∑ c ∈ Csel, (Rrel.filter (fun r => LiftAdj σ r c)).card
            = ∑ c ∈ Csel, (2 + if ¬ ((baseClassPeg c.1).val < 2) then 1 else 0) := by
              refine Finset.sum_congr rfl fun c hc => ?_
              rw [hdegC c hc]
              split_ifs <;> omega
        _ = (∑ _c ∈ Csel, 2) + ∑ c ∈ Csel, (if ¬ ((baseClassPeg c.1).val < 2) then 1 else 0) :=
              Finset.sum_add_distrib
        _ = 2 * Csel.card + Ctri.card := by
              rw [Finset.sum_const, smul_eq_mul, mul_comm, ← Finset.card_filter]
    -- All inequalities are tight!
    have hCtri_zero : Ctri.card = 0 := by omega
    have hScard_eq2 : (Spos ∪ Sneg).card = 2 := by omega
    have hRsum_eq :
        (∑ r ∈ Rrel, (Csel.filter (fun c => LiftAdj σ r c)).card) + (Spos ∪ Sneg).card = 2 * Rrel.card := by
      omega
    -- Deduce `0 ∈ M`, `0 ∈ N`, no triples (`Ctri = ∅`), `deg(r_+) = deg(r_-) = 1`, and `deg(r) = 2` elsewhere.
    have h0M : (0 : Fin 5) ∈ M := by
      by_contra hnot
      have h1 : Spos.card = 0 := by simp [Spos, hnot]
      have h2 : Sneg.card ≤ 1 := by dsimp [Sneg]; split_ifs <;> simp
      have := Finset.card_union_le Spos Sneg
      omega
    have h0N : (0 : Fin 5) ∈ N := by
      by_contra hnot
      have h1 : Spos.card ≤ 1 := by simp [Spos, h0M]
      have h2 : Sneg.card = 0 := by simp [Sneg, hnot]
      have := Finset.card_union_le Spos Sneg
      omega
    let rPos : Fin 6 × G := rowToPair ⟨(f 0 h0M).val, (f 0 h0M).isLt⟩
    let rNeg : Fin 6 × G := rowToPair ⟨(gfn 0 h0N).val, (gfn 0 h0N).isLt⟩
    have hSpos_eq : Spos = {rPos} := by simp [Spos, h0M, rPos]
    have hSneg_eq : Sneg = {rNeg} := by simp [Sneg, h0N, rNeg]
    have hrPos_ne_rNeg : rPos ≠ rNeg := by
      intro hEq
      have hmem : rPos ∈ Spos := by rw [hSpos_eq]; simp
      have hmem' : rPos ∈ Sneg := by rw [hSneg_eq, hEq]; simp
      exact Finset.disjoint_left.mp hSdisj hmem hmem'
    have hno_tri : ∀ c ∈ Csel, (baseClassPeg c.1).val < 2 := by
      intro c hc
      by_contra hnot
      have hmem : c ∈ Ctri := Finset.mem_filter.mpr ⟨hc, hnot⟩
      have hpos : 0 < Ctri.card := Finset.card_pos.mpr ⟨c, hmem⟩
      omega
    have hdegR_exact : ∀ r ∈ Rrel,
        (Csel.filter (fun c => LiftAdj σ r c)).card + (if r ∈ Spos ∪ Sneg then 1 else 0) = 2 := by
      intro r hr
      by_contra hne2
      have hge : ∀ x ∈ Rrel,
          2 ≤ (Csel.filter (fun c => LiftAdj σ x c)).card + (if x ∈ Spos ∪ Sneg then 1 else 0) := by
        intro x hx
        by_cases hm : x ∈ Spos ∪ Sneg
        · have := (hdegR_ge x hx).2 hm; simp only [hm, ↓reduceIte]; omega
        · have := (hdegR_ge x hx).1 hm; simp only [hm, ↓reduceIte]; omega
      have hgt : 3 ≤ (Csel.filter (fun c => LiftAdj σ r c)).card + (if r ∈ Spos ∪ Sneg then 1 else 0) := by
        have := hge r hr; omega
      have hsum_gt : 2 * Rrel.card + 1 ≤
          ∑ x ∈ Rrel, ((Csel.filter (fun c => LiftAdj σ x c)).card + (if x ∈ Spos ∪ Sneg then 1 else 0)) := by
        rw [← Finset.add_sum_erase _ _ hr]
        have hrem : 2 * (Rrel.erase r).card ≤
            ∑ x ∈ Rrel.erase r, ((Csel.filter (fun c => LiftAdj σ x c)).card + (if x ∈ Spos ∪ Sneg then 1 else 0)) := by
          calc
            2 * (Rrel.erase r).card = ∑ _x ∈ Rrel.erase r, 2 := by
              rw [Finset.sum_const, smul_eq_mul, mul_comm]
            _ ≤ _ := Finset.sum_le_sum fun x hx => hge x (Finset.mem_erase.mp hx).2
        have hc := Finset.card_erase_of_mem hr
        have hpos : 1 ≤ Rrel.card := Finset.card_pos.mpr ⟨r, hr⟩
        omega
      have hsum_eq' :
          ∑ x ∈ Rrel, ((Csel.filter (fun c => LiftAdj σ x c)).card + (if x ∈ Spos ∪ Sneg then 1 else 0)) =
            (∑ x ∈ Rrel, (Csel.filter (fun c => LiftAdj σ x c)).card) + (Spos ∪ Sneg).card := by
        rw [Finset.sum_add_distrib, ← Finset.card_filter, Finset.filter_mem_eq_inter,
          Finset.inter_eq_right.mpr hSsub]
      omega
    -- Helper: distinct classes in `Csel` sharing a row must lie on different pegs!
    have hdiff_peg_of_shared_row : ∀ {c₁ c₂ : Fin 10 × G} {r : Fin 6 × G},
        c₁ ∈ Csel → c₂ ∈ Csel → c₁ ≠ c₂ → LiftAdj σ r c₁ → LiftAdj σ r c₂ →
        baseClassPeg c₁.1 ≠ baseClassPeg c₂.1 := by
      intro c₁ c₂ r _ _ hne_c h1 h2 hpeq
      apply hne_c
      ext
      · rw [← h1.1, ← h2.1, hpeq]
      · rw [h1.2, h2.2, hpeq]
    -- Helper: two classes in `Cneg` (or `Cpos`) with the same `baseClassPeg` must be equal.
    have huniq_peg_Cneg : ∀ {c₁ c₂ : Fin 10 × G},
        c₁ ∈ Cneg → c₂ ∈ Cneg → baseClassPeg c₁.1 = baseClassPeg c₂.1 → c₁ = c₂ := by
      intro c₁ c₂ h1 h2 hpeq
      rcases Finset.mem_image.mp h1 with ⟨⟨p₁, hp₁⟩, _, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨⟨p₂, hp₂⟩, _, rfl⟩
      have hp₁0 := (Finset.mem_erase.mp hp₁).1
      have hp₂0 := (Finset.mem_erase.mp hp₂).1
      have hpeg1 := hcolor_peg p₁ hp₁0 (gfn p₁ (Finset.mem_erase.mp hp₁).2)
      have hpeg2 := hcolor_peg p₂ hp₂0 (gfn p₂ (Finset.mem_erase.mp hp₂).2)
      have hp_eq : p₁ = p₂ := Fin.ext (by
        have hpeg' := congrArg Fin.val hpeq
        dsimp only at hpeg'
        omega)
      subst hp_eq
      rfl
    -- Trace the 2-edge path starting at `rPos`.
    have hrPos_R : rPos ∈ Rrel := hSsub (Finset.mem_union_left _ (by rw [hSpos_eq]; simp))
    have hrNeg_R : rNeg ∈ Rrel := hSsub (Finset.mem_union_right _ (by rw [hSneg_eq]; simp))
    have hdeg_rPos : (Csel.filter (fun c => LiftAdj σ rPos c)).card = 1 := by
      have h := hdegR_exact rPos hrPos_R
      have hm : rPos ∈ Spos ∪ Sneg := Finset.mem_union_left _ (by rw [hSpos_eq]; simp)
      simp only [hm, ↓reduceIte] at h; omega
    have hdeg_rNeg : (Csel.filter (fun c => LiftAdj σ rNeg c)).card = 1 := by
      have h := hdegR_exact rNeg hrNeg_R
      have hm : rNeg ∈ Spos ∪ Sneg := Finset.mem_union_right _ (by rw [hSneg_eq]; simp)
      simp only [hm, ↓reduceIte] at h; omega
    -- At `rPos`, unique neighbor `c₁ ∈ Cneg`.
    have hCneg_rPos : (Cneg.filter (fun c => LiftAdj σ rPos c)).card = 1 ∧
        (Cpos.filter (fun c => LiftAdj σ rPos c)).card = 0 := by
      have hb := hbal rPos
      have hsp := hdegR_split rPos
      have hp : rPos ∈ Spos := by rw [hSpos_eq]; simp
      have hn : rPos ∉ Sneg := Finset.disjoint_left.mp hSdisj hp
      simp only [hp, hn, ↓reduceIte] at hb
      omega
    rcases Finset.card_eq_one.mp hCneg_rPos.1 with ⟨c₁, hc₁_flt⟩
    have hc₁_mem : c₁ ∈ Cneg.filter (fun c => LiftAdj σ rPos c) :=
      hc₁_flt ▸ Finset.mem_singleton_self c₁
    have hc₁_Cneg : c₁ ∈ Cneg := (Finset.mem_filter.mp hc₁_mem).1
    have hc₁_Csel : c₁ ∈ Csel := Finset.mem_union_right _ hc₁_Cneg
    have hc₁_rPos : LiftAdj σ rPos c₁ := (Finset.mem_filter.mp hc₁_mem).2
    -- `c₁` has degree 2 in `Rrel`; let `r₁ ≠ rPos` be its other row.
    have hc₁_deg2 : (Rrel.filter (fun r => LiftAdj σ r c₁)).card = 2 := by
      rw [hdegC c₁ hc₁_Csel]
      simp only [hno_tri c₁ hc₁_Csel, ↓reduceIte]
    rcases Finset.card_eq_two.mp hc₁_deg2 with ⟨x₁, y₁, hxy₁, hpair₁⟩
    have hrPos_in_c₁ : rPos ∈ ({x₁, y₁} : Finset (Fin 6 × G)) :=
      hpair₁ ▸ Finset.mem_filter.mpr ⟨hrPos_R, hc₁_rPos⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hrPos_in_c₁
    obtain ⟨r₁, hr₁_ne_rPos, hc₁_rows⟩ :
        ∃ r₁ : Fin 6 × G, r₁ ≠ rPos ∧ Rrel.filter (fun r => LiftAdj σ r c₁) = {rPos, r₁} := by
      rcases hrPos_in_c₁ with rfl | rfl
      · exact ⟨y₁, hxy₁.symm, hpair₁⟩
      · exact ⟨x₁, hxy₁, by rw [hpair₁, Finset.pair_comm]⟩
    have hr₁_mem : r₁ ∈ Rrel.filter (fun r => LiftAdj σ r c₁) := by rw [hc₁_rows]; simp
    have hr₁_R : r₁ ∈ Rrel := (Finset.mem_filter.mp hr₁_mem).1
    have hc₁_r₁ : LiftAdj σ r₁ c₁ := (Finset.mem_filter.mp hr₁_mem).2
    -- `r₁ ≠ rNeg`, because `rNeg` has `|Cneg(rNeg)| = 0`!
    have hCpos_rNeg : (Cpos.filter (fun c => LiftAdj σ rNeg c)).card = 1 ∧
        (Cneg.filter (fun c => LiftAdj σ rNeg c)).card = 0 := by
      have hb := hbal rNeg
      have hsp := hdegR_split rNeg
      have hn : rNeg ∈ Sneg := by rw [hSneg_eq]; simp
      have hp : rNeg ∉ Spos := Finset.disjoint_right.mp hSdisj hn
      simp only [hp, hn, ↓reduceIte] at hb
      omega
    have hr₁_ne_rNeg : r₁ ≠ rNeg := by
      intro hEq
      have hpos : 0 < (Cneg.filter (fun c => LiftAdj σ rNeg c)).card :=
        Finset.card_pos.mpr ⟨c₁, Finset.mem_filter.mpr ⟨hc₁_Cneg, hEq ▸ hc₁_r₁⟩⟩
      omega
    -- Hence `r₁ ∉ Spos ∪ Sneg`, so `deg(r₁) = 2`, giving unique `c₂ ∈ Cpos` at `r₁`.
    have hr₁_notS : r₁ ∉ Spos ∪ Sneg := by
      rw [hSpos_eq, hSneg_eq]; simp [hr₁_ne_rPos, hr₁_ne_rNeg]
    have hdeg_r₁ : (Csel.filter (fun c => LiftAdj σ r₁ c)).card = 2 := by
      have h := hdegR_exact r₁ hr₁_R
      simp only [hr₁_notS, ↓reduceIte] at h; omega
    have hCpos_r₁ : (Cpos.filter (fun c => LiftAdj σ r₁ c)).card = 1 ∧
        (Cneg.filter (fun c => LiftAdj σ r₁ c)).card = 1 := by
      have hb := hbal r₁
      have hsp := hdegR_split r₁
      have hp : r₁ ∉ Spos := fun h => hr₁_notS (Finset.mem_union_left _ h)
      have hn : r₁ ∉ Sneg := fun h => hr₁_notS (Finset.mem_union_right _ h)
      simp only [hp, hn, ↓reduceIte, zero_add] at hb
      omega
    rcases Finset.card_eq_one.mp hCpos_r₁.1 with ⟨c₂, hc₂_flt⟩
    have hc₂_mem : c₂ ∈ Cpos.filter (fun c => LiftAdj σ r₁ c) :=
      hc₂_flt ▸ Finset.mem_singleton_self c₂
    have hc₂_Cpos : c₂ ∈ Cpos := (Finset.mem_filter.mp hc₂_mem).1
    have hc₂_Csel : c₂ ∈ Csel := Finset.mem_union_left _ hc₂_Cpos
    have hc₂_r₁ : LiftAdj σ r₁ c₂ := (Finset.mem_filter.mp hc₂_mem).2
    have hc₁_ne_c₂ : c₁ ≠ c₂ := fun h => Finset.disjoint_left.mp hCdisj (h ▸ hc₂_Cpos) hc₁_Cneg
    have hpeg_ne : baseClassPeg c₁.1 ≠ baseClassPeg c₂.1 :=
      hdiff_peg_of_shared_row hc₁_Csel hc₂_Csel hc₁_ne_c₂ hc₁_r₁ hc₂_r₁
    -- `c₂` has degree 2 in `Rrel`; let `r₂ ≠ r₁` be its other row.
    have hc₂_deg2 : (Rrel.filter (fun r => LiftAdj σ r c₂)).card = 2 := by
      rw [hdegC c₂ hc₂_Csel]
      simp only [hno_tri c₂ hc₂_Csel, ↓reduceIte]
    rcases Finset.card_eq_two.mp hc₂_deg2 with ⟨x₂, y₂, hxy₂, hpair₂⟩
    have hr₁_in_c₂ : r₁ ∈ ({x₂, y₂} : Finset (Fin 6 × G)) :=
      hpair₂ ▸ Finset.mem_filter.mpr ⟨hr₁_R, hc₂_r₁⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr₁_in_c₂
    obtain ⟨r₂, hr₂_ne_r₁, hc₂_rows⟩ :
        ∃ r₂ : Fin 6 × G, r₂ ≠ r₁ ∧ Rrel.filter (fun r => LiftAdj σ r c₂) = {r₁, r₂} := by
      rcases hr₁_in_c₂ with rfl | rfl
      · exact ⟨y₂, hxy₂.symm, hpair₂⟩
      · exact ⟨x₂, hxy₂, by rw [hpair₂, Finset.pair_comm]⟩
    have hr₂_mem : r₂ ∈ Rrel.filter (fun r => LiftAdj σ r c₂) := by rw [hc₂_rows]; simp
    have hr₂_R : r₂ ∈ Rrel := (Finset.mem_filter.mp hr₂_mem).1
    have hc₂_r₂ : LiftAdj σ r₂ c₂ := (Finset.mem_filter.mp hr₂_mem).2
    -- `r₂ ≠ rPos` (since `|Cpos(rPos)| = 0`).
    have hr₂_ne_rPos : r₂ ≠ rPos := by
      intro hEq
      have hpos : 0 < (Cpos.filter (fun c => LiftAdj σ rPos c)).card :=
        Finset.card_pos.mpr ⟨c₂, Finset.mem_filter.mpr ⟨hc₂_Cpos, hEq ▸ hc₂_r₂⟩⟩
      omega
    -- Prove `r₂ = rNeg`!
    have hr₂_eq_rNeg : r₂ = rNeg := by
      by_contra hr₂_ne_rNeg
      have hr₂_notS : r₂ ∉ Spos ∪ Sneg := by
        rw [hSpos_eq, hSneg_eq]; simp [hr₂_ne_rPos, hr₂_ne_rNeg]
      have hdeg_r₂ : (Csel.filter (fun c => LiftAdj σ r₂ c)).card = 2 := by
        have h := hdegR_exact r₂ hr₂_R
        simp only [hr₂_notS, ↓reduceIte] at h; omega
      have hCneg_r₂ : (Cneg.filter (fun c => LiftAdj σ r₂ c)).card = 1 := by
        have hb := hbal r₂
        have hsp := hdegR_split r₂
        have hp : r₂ ∉ Spos := fun h => hr₂_notS (Finset.mem_union_left _ h)
        have hn : r₂ ∉ Sneg := fun h => hr₂_notS (Finset.mem_union_right _ h)
        simp only [hp, hn, ↓reduceIte, zero_add] at hb
        omega
      rcases Finset.card_eq_one.mp hCneg_r₂ with ⟨c₃, hc₃_flt⟩
      have hc₃_mem : c₃ ∈ Cneg.filter (fun c => LiftAdj σ r₂ c) :=
        hc₃_flt ▸ Finset.mem_singleton_self c₃
      have hc₃_Cneg : c₃ ∈ Cneg := (Finset.mem_filter.mp hc₃_mem).1
      have hc₃_Csel : c₃ ∈ Csel := Finset.mem_union_right _ hc₃_Cneg
      have hc₃_r₂ : LiftAdj σ r₂ c₃ := (Finset.mem_filter.mp hc₃_mem).2
      have hc₃_ne_c₂ : c₃ ≠ c₂ := fun h => Finset.disjoint_left.mp hCdisj (h ▸ hc₂_Cpos) hc₃_Cneg
      have hpeg₃₂ : baseClassPeg c₃.1 ≠ baseClassPeg c₂.1 :=
        hdiff_peg_of_shared_row hc₃_Csel hc₂_Csel hc₃_ne_c₂ hc₃_r₂ hc₂_r₂
      -- Since both `c₁, c₂, c₃` have `baseClassPeg < 2`, `c₃` and `c₁` have the SAME peg!
      have hpeg₃₁ : baseClassPeg c₃.1 = baseClassPeg c₁.1 := by
        have h1 := hno_tri c₁ hc₁_Csel
        have h2 := hno_tri c₂ hc₂_Csel
        have h3 := hno_tri c₃ hc₃_Csel
        have hne12 : (baseClassPeg c₁.1).val ≠ (baseClassPeg c₂.1).val := fun h => hpeg_ne (Fin.ext h)
        have hne32 : (baseClassPeg c₃.1).val ≠ (baseClassPeg c₂.1).val := fun h => hpeg₃₂ (Fin.ext h)
        exact Fin.ext (by omega)
      have hc₃_eq_c₁ : c₃ = c₁ := huniq_peg_Cneg hc₃_Cneg hc₁_Cneg hpeg₃₁
      have hr₂_in_c₁ : r₂ ∈ Rrel.filter (fun r => LiftAdj σ r c₁) :=
        Finset.mem_filter.mpr ⟨hr₂_R, hc₃_eq_c₁ ▸ hc₃_r₂⟩
      rw [hc₁_rows] at hr₂_in_c₁
      simp only [Finset.mem_insert, Finset.mem_singleton] at hr₂_in_c₁
      rcases hr₂_in_c₁ with rfl | rfl
      · exact hr₂_ne_rPos rfl
      · exact hr₂_ne_r₁ rfl
    subst hr₂_eq_rNeg
    -- Show `Csel = {c₁, c₂}` using `bipartite_exists_deg_le_one` on the complement `(Rrem, Crem)`!
    let Crem : Finset (Fin 10 × G) := Csel \ {c₁, c₂}
    let Rrem : Finset (Fin 6 × G) := Rrel \ {rPos, r₁, rNeg}
    have hCrem_empty : Crem = ∅ := by
      by_contra hne_rem
      have hCrem_ne : Crem.Nonempty := Finset.nonempty_iff_ne_empty.mpr hne_rem
      have hNoRem : NoShortClosedWalk (LiftAdj σ) (2 * Crem.card) := by
        intro L h1 hle s hs hadj hnb
        have hle' : L ≤ 2 * Csel.card := by
          dsimp only [Crem] at hle
          have := Finset.card_le_card (Finset.sdiff_subset (s := Csel) (t := {c₁, c₂}))
          omega
        exact hNoCsel L h1 hle' s hs hadj hnb
      -- No edges cross between `{rPos, r₁, rNeg}` and `Crem`, nor between `Rrem` and `{c₁, c₂}`!
      have hno_cross_C : ∀ c ∈ Crem, ∀ r ∈ ({rPos, r₁, rNeg} : Finset (Fin 6 × G)), ¬ LiftAdj σ r c := by
        intro c hc r hr hadj
        have hcCsel : c ∈ Csel := (Finset.mem_sdiff.mp hc).1
        have hcNot : c ≠ c₁ ∧ c ≠ c₂ := by
          have := (Finset.mem_sdiff.mp hc).2
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at this
          exact this
        simp only [Finset.mem_insert, Finset.mem_singleton] at hr
        rcases hr with hr | hr | hr
        · rw [hr] at hadj
          have h1 : Csel.filter (fun x => LiftAdj σ rPos x) = {c₁} := by
            symm
            refine Finset.eq_of_subset_of_card_le ?_ (by simp [hdeg_rPos])
            intro x hx; simp only [Finset.mem_singleton] at hx; subst hx
            exact Finset.mem_filter.mpr ⟨hc₁_Csel, hc₁_rPos⟩
          have hmem : c ∈ ({c₁} : Finset (Fin 10 × G)) := h1 ▸ Finset.mem_filter.mpr ⟨hcCsel, hadj⟩
          exact hcNot.1 (Finset.mem_singleton.mp hmem)
        · rw [hr] at hadj
          have h2 : Csel.filter (fun x => LiftAdj σ r₁ x) = {c₁, c₂} := by
            symm
            refine Finset.eq_of_subset_of_card_le ?_ (by rw [hdeg_r₁, Finset.card_pair hc₁_ne_c₂])
            intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl
            · exact Finset.mem_filter.mpr ⟨hc₁_Csel, hc₁_r₁⟩
            · exact Finset.mem_filter.mpr ⟨hc₂_Csel, hc₂_r₁⟩
          have hmem : c ∈ ({c₁, c₂} : Finset (Fin 10 × G)) := h2 ▸ Finset.mem_filter.mpr ⟨hcCsel, hadj⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with rfl | rfl
          · exact hcNot.1 rfl
          · exact hcNot.2 rfl
        · rw [hr] at hadj
          have h1 : Csel.filter (fun x => LiftAdj σ rNeg x) = {c₂} := by
            symm
            refine Finset.eq_of_subset_of_card_le ?_ (by simp [hdeg_rNeg])
            intro x hx; simp only [Finset.mem_singleton] at hx; subst hx
            exact Finset.mem_filter.mpr ⟨hc₂_Csel, hc₂_r₂⟩
          have hmem : c ∈ ({c₂} : Finset (Fin 10 × G)) := h1 ▸ Finset.mem_filter.mpr ⟨hcCsel, hadj⟩
          exact hcNot.2 (Finset.mem_singleton.mp hmem)
      have hno_cross_R : ∀ r ∈ Rrem, ∀ c ∈ ({c₁, c₂} : Finset (Fin 10 × G)), ¬ LiftAdj σ r c := by
        intro r hr c hc hadj
        have hrR : r ∈ Rrel := (Finset.mem_sdiff.mp hr).1
        have hrNot : r ≠ rPos ∧ r ≠ r₁ ∧ r ≠ rNeg := by
          have := (Finset.mem_sdiff.mp hr).2
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at this
          exact this
        simp only [Finset.mem_insert, Finset.mem_singleton] at hc
        rcases hc with rfl | rfl
        · have hmem : r ∈ ({rPos, r₁} : Finset (Fin 6 × G)) :=
            hc₁_rows ▸ Finset.mem_filter.mpr ⟨hrR, hadj⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with rfl | rfl
          · exact hrNot.1 rfl
          · exact hrNot.2.1 rfl
        · have hmem : r ∈ ({r₁, rNeg} : Finset (Fin 6 × G)) :=
            hc₂_rows ▸ Finset.mem_filter.mpr ⟨hrR, hadj⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with rfl | rfl
          · exact hrNot.2.1 rfl
          · exact hrNot.2.2 rfl
      rcases bipartite_exists_deg_le_one (SR := Rrem) (SC := Crem) hNoRem (Or.inr hCrem_ne) with ⟨r, hr, hdeg⟩ | ⟨c, hc, hdeg⟩
      · have hrR : r ∈ Rrel := (Finset.mem_sdiff.mp hr).1
        have hrNotS : r ∉ Spos ∪ Sneg := by
          have hrNot := (Finset.mem_sdiff.mp hr).2
          rw [hSpos_eq, hSneg_eq]
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hrNot
          simp [hrNot.1, hrNot.2.2]
        have heq_flt : Crem.filter (fun c => LiftAdj σ r c) = Csel.filter (fun c => LiftAdj σ r c) := by
          ext c
          simp only [Crem, Finset.mem_filter, Finset.mem_sdiff]
          constructor
          · rintro ⟨⟨hcS, _⟩, hadj⟩; exact ⟨hcS, hadj⟩
          · rintro ⟨hcS, hadj⟩
            exact ⟨⟨hcS, fun h => hno_cross_R r hr c h hadj⟩, hadj⟩
        rw [heq_flt] at hdeg
        have hge2 := (hdegR_ge r hrR).1 hrNotS
        omega
      · have hcCsel : c ∈ Csel := (Finset.mem_sdiff.mp hc).1
        have heq_flt : Rrem.filter (fun r => LiftAdj σ r c) = Rrel.filter (fun r => LiftAdj σ r c) := by
          ext r
          simp only [Rrem, Finset.mem_filter, Finset.mem_sdiff]
          constructor
          · rintro ⟨⟨hrR, _⟩, hadj⟩; exact ⟨hrR, hadj⟩
          · rintro ⟨hrR, hadj⟩
            exact ⟨⟨hrR, fun h => hno_cross_C c hc r h hadj⟩, hadj⟩
        rw [heq_flt, hdegC c hcCsel] at hdeg
        simp only [hno_tri c hcCsel, ↓reduceIte] at hdeg
        omega
    -- Conclude `Cpos = {c₂}` and `Cneg = {c₁}`, hence `M = {0, p}` and `N = {0, q}` with `p, q ∈ {1, 2}`, `p ≠ q`!
    have hCsel_sub : Csel ⊆ {c₁, c₂} := Finset.sdiff_eq_empty_iff_subset.mp hCrem_empty
    rcases Finset.mem_image.mp hc₂_Cpos with ⟨⟨pPos, hpPos⟩, _, hc₂_eq⟩
    rcases Finset.mem_image.mp hc₁_Cneg with ⟨⟨pNeg, hpNeg⟩, _, hc₁_eq⟩
    have hpPos0 : pPos ≠ 0 := (Finset.mem_erase.mp hpPos).1
    have hpPosM : pPos ∈ M := (Finset.mem_erase.mp hpPos).2
    have hpNeg0 : pNeg ≠ 0 := (Finset.mem_erase.mp hpNeg).1
    have hpNegN : pNeg ∈ N := (Finset.mem_erase.mp hpNeg).2
    have hpPos_mem12 : pPos ∈ ({1, 2} : Finset (Fin 5)) := by
      have h1 := hcolor_peg pPos hpPos0 (f pPos hpPosM)
      have h2 := hno_tri c₂ hc₂_Csel
      rw [← hc₂_eq] at h2
      dsimp only at h2
      have hv : pPos.val = 1 ∨ pPos.val = 2 := by omega
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases hv with h | h
      · left; exact Fin.ext h
      · right; exact Fin.ext h
    have hpNeg_mem12 : pNeg ∈ ({1, 2} : Finset (Fin 5)) := by
      have h1 := hcolor_peg pNeg hpNeg0 (gfn pNeg hpNegN)
      have h2 := hno_tri c₁ hc₁_Csel
      rw [← hc₁_eq] at h2
      dsimp only at h2
      have hv : pNeg.val = 1 ∨ pNeg.val = 2 := by omega
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases hv with h | h
      · left; exact Fin.ext h
      · right; exact Fin.ext h
    have hp_ne : pPos ≠ pNeg := by
      intro hEq
      have h1 := hcolor_peg pPos hpPos0 (f pPos hpPosM)
      have h2 := hcolor_peg pNeg hpNeg0 (gfn pNeg hpNegN)
      dsimp only at hc₂_eq hc₁_eq
      rw [hc₂_eq] at h1
      rw [hc₁_eq] at h2
      apply hpeg_ne
      exact Fin.ext (by rw [hEq] at h1; omega)
    have hM_eq : M = {0, pPos} := by
      ext x
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hx
        by_cases hx0 : x = 0
        · exact Or.inl hx0
        · right
          have hxM' : x ∈ M' := Finset.mem_erase.mpr ⟨hx0, hx⟩
          let cx := colorToClass x hx0 (f x hx)
          have hcx_P : cx ∈ Cpos := Finset.mem_image.mpr ⟨⟨x, hxM'⟩, Finset.mem_attach _ _, rfl⟩
          have hcx_in : cx ∈ ({c₁, c₂} : Finset (Fin 10 × G)) := hCsel_sub (Finset.mem_union_left _ hcx_P)
          simp only [Finset.mem_insert, Finset.mem_singleton] at hcx_in
          rcases hcx_in with hEq | hEq
          · exact False.elim (Finset.disjoint_left.mp hCdisj hcx_P (hEq ▸ hc₁_Cneg))
          · have h1 := hcolor_peg x hx0 (f x hx)
            have h2 := hcolor_peg pPos hpPos0 (f pPos hpPosM)
            dsimp only at hc₂_eq
            have hpeg := congrArg (fun z : Fin 10 × G => (baseClassPeg z.1).val) (hEq.trans hc₂_eq.symm)
            dsimp only [cx] at hpeg
            exact Fin.ext (by omega)
      · rintro (rfl | rfl)
        · exact h0M
        · exact hpPosM
    have hN_eq : N = {0, pNeg} := by
      ext x
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hx
        by_cases hx0 : x = 0
        · exact Or.inl hx0
        · right
          have hxN' : x ∈ N' := Finset.mem_erase.mpr ⟨hx0, hx⟩
          let cx := colorToClass x hx0 (gfn x hx)
          have hcx_N : cx ∈ Cneg := Finset.mem_image.mpr ⟨⟨x, hxN'⟩, Finset.mem_attach _ _, rfl⟩
          have hcx_in : cx ∈ ({c₁, c₂} : Finset (Fin 10 × G)) := hCsel_sub (Finset.mem_union_right _ hcx_N)
          simp only [Finset.mem_insert, Finset.mem_singleton] at hcx_in
          rcases hcx_in with hEq | hEq
          · have h1 := hcolor_peg x hx0 (gfn x hx)
            have h2 := hcolor_peg pNeg hpNeg0 (gfn pNeg hpNegN)
            dsimp only at hc₁_eq
            have hpeg := congrArg (fun z : Fin 10 × G => (baseClassPeg z.1).val) (hEq.trans hc₁_eq.symm)
            dsimp only [cx] at hpeg
            exact Fin.ext (by omega)
          · exact False.elim (Finset.disjoint_left.mp hCdisj (hEq ▸ hc₂_Cpos) hcx_N)
      · rintro (rfl | rfl)
        · exact h0N
        · exact hpNegN
    exact ⟨pPos, hpPos_mem12, pNeg, hpNeg_mem12, hp_ne, by rw [hM_eq, hN_eq]⟩
  have hRes : B.Resolves :=
    resolves_of_signatureSet_subset hSig (transferSet_no_diag 0 {1, 2} (by decide))
  exact ⟨g, hg_pos, B, hFull, hRes, hSig⟩

end Hamming.D5Bounds
