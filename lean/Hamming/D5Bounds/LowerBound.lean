module

public import Hamming.SpecGate
public import Hamming.Contracts
public import Hamming.D5Bounds.LowerPrices
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# Five-Factor Lower Bound (`126 / 71 ≤ c_5`)

Proves Section 7.1 of the paper: every repeatable diagonal five-factor board on alphabet
size `a ≥ 2` with `q` rows satisfies `126 * a ≤ 71 * q`, whence `126 / 71 ≤ c_5`.
-/

namespace Hamming.D5Bounds

open Hamming.SpecGate Hamming.Contracts
open scoped Classical

/-! ## Basic properties of repeatable boards on `Fin 5` -/

private theorem mem_NSet_ne {a q : ℕ} (B : Board 5 (fun _ => a) q)
    {i p : Fin 5} {z : Fin q} (hp : p ∈ B.NSet i z) : p ≠ i := by
  classical
  unfold Board.NSet at hp
  split_ifs at hp with hz
  · rcases (Finset.mem_filter.mp hp).2 with ⟨w, hedge, hw⟩
    rintro rfl
    have hw_sing : p ∈ B.singletonPegs w := by rw [hw]; simp
    have hcard1 : (B.colorClass p (B w p)).card = 1 := (Finset.mem_filter.mp hw_sing).2
    have hsym : B.IsDoubletonEdge p w z := hedge.symm
    have hcard2 : (B.colorClass p (B w p)).card = 2 := by
      rw [hsym.2, Finset.card_pair hsym.1]
    omega
  · simp at hp

private theorem isTyped_or_isCenter {a q : ℕ} {B : Board 5 (fun _ => a) q}
    (hNoMulti : ∀ r : Fin q, ¬ B.IsMulti r) (r : Fin q) :
    B.IsCenter r ∨ ∃ i : Fin 5, B.IsTyped i r := by
  have hlt : (B.singletonPegs r).card < 2 := by
    have := hNoMulti r
    unfold Board.IsMulti at this
    omega
  by_cases h0 : (B.singletonPegs r).card = 0
  · exact Or.inl (Finset.card_eq_zero.mp h0)
  · have h1 : (B.singletonPegs r).card = 1 := by omega
    rcases Finset.card_eq_one.mp h1 with ⟨i, hi⟩
    exact Or.inr ⟨i, hi⟩

private theorem isTyped_unique {a q : ℕ} {B : Board 5 (fun _ => a) q}
    {i j : Fin 5} {r : Fin q} (hi : B.IsTyped i r) (hj : B.IsTyped j r) : i = j := by
  have h : ({i} : Finset (Fin 5)) = {j} := hi.symm.trans hj
  exact Finset.singleton_injective h

private theorem not_isTyped_and_isCenter {a q : ℕ} {B : Board 5 (fun _ => a) q}
    {i : Fin 5} {r : Fin q} (hi : B.IsTyped i r) (hc : B.IsCenter r) : False := by
  have h : ({i} : Finset (Fin 5)) = ∅ := hi.symm.trans hc
  exact Finset.singleton_ne_empty i h

private theorem doubleton_partner_unique {a q : ℕ} {B : Board 5 (fun _ => a) q}
    {p : Fin 5} {z w₁ w₂ : Fin q}
    (h1 : B.IsDoubletonEdge p z w₁) (h2 : B.IsDoubletonEdge p z w₂) : w₁ = w₂ := by
  have hmem : w₁ ∈ ({z, w₂} : Finset (Fin q)) := by
    rw [← h2.2, h1.2]; simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with h | h
  · exact False.elim (h1.1 h.symm)
  · exact h

/-! ## Counting identities on a repeatable 5-factor diagonal board -/

private theorem card_typed_add_centers {a q : ℕ} (B : Board 5 (fun _ => a) q)
    (hNoMulti : ∀ r : Fin q, ¬ B.IsMulti r) :
    q = (∑ i : Fin 5, (Finset.univ.filter (fun r : Fin q => B.IsTyped i r)).card) +
      (Finset.univ.filter (fun r : Fin q => B.IsCenter r)).card := by
  let V : Fin 5 → Finset (Fin q) := fun i => Finset.univ.filter (fun r => B.IsTyped i r)
  let T : Finset (Fin q) := Finset.univ.filter (fun r => B.IsCenter r)
  have hdisjV : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin 5))) V := by
    intro i _ j _ hij
    change Disjoint (V i) (V j)
    rw [Finset.disjoint_left]
    intro r hri hrj
    exact hij (isTyped_unique (Finset.mem_filter.mp hri).2 (Finset.mem_filter.mp hrj).2)
  have hdisjVT : Disjoint (Finset.univ.biUnion V) T := by
    rw [Finset.disjoint_left]
    intro r hrV hrT
    rcases Finset.mem_biUnion.mp hrV with ⟨i, _, hri⟩
    exact not_isTyped_and_isCenter (Finset.mem_filter.mp hri).2 (Finset.mem_filter.mp hrT).2
  have huniv : Finset.univ.biUnion V ∪ T = Finset.univ := by
    ext r
    simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and,
      Finset.mem_filter, iff_true, V, T]
    rcases isTyped_or_isCenter hNoMulti r with hc | ⟨i, hi⟩
    · exact Or.inr hc
    · exact Or.inl ⟨i, hi⟩
  have hcard : q = (Finset.univ.biUnion V ∪ T).card := by
    rw [huniv]; simp
  exact hcard.trans (by rw [Finset.card_union_of_disjoint hdisjVT, Finset.card_biUnion hdisjV])

private theorem sum_colorClass_card {a q : ℕ} (B : Board 5 (fun _ => a) q) (p : Fin 5) :
    ∑ c : Fin a, (B.colorClass p c).card = q := by
  have h := Finset.card_eq_sum_card_fiberwise
    (f := fun r : Fin q => B r p) (s := Finset.univ) (t := Finset.univ)
    (fun r _ => Finset.mem_univ (B r p))
  simpa [Board.colorClass] using h.symm

private theorem card_singleton_colors_eq_typed {a q : ℕ} (B : Board 5 (fun _ => a) q)
    (hNoMulti : ∀ r : Fin q, ¬ B.IsMulti r) (p : Fin 5) :
    (Finset.univ.filter (fun c : Fin a => (B.colorClass p c).card = 1)).card =
      (Finset.univ.filter (fun r : Fin q => B.IsTyped p r)).card := by
  classical
  symm
  refine Finset.card_bij (fun r _ => B r p) ?_ ?_ ?_
  · intro r hr
    have htp : B.IsTyped p r := (Finset.mem_filter.mp hr).2
    have hmem : p ∈ B.singletonPegs r := by rw [htp]; simp
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hmem).2⟩
  · intro r₁ hr₁ r₂ hr₂ heq
    have htp₁ : B.IsTyped p r₁ := (Finset.mem_filter.mp hr₁).2
    have hmem₁ : p ∈ B.singletonPegs r₁ := by rw [htp₁]; simp
    have hcard1 : (B.colorClass p (B r₁ p)).card = 1 := (Finset.mem_filter.mp hmem₁).2
    rcases Finset.card_eq_one.mp hcard1 with ⟨r₀, hr₀⟩
    have hr₁_in : r₁ ∈ ({r₀} : Finset (Fin q)) := hr₀ ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
    have hr₂_in : r₂ ∈ ({r₀} : Finset (Fin q)) :=
      hr₀ ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq.symm⟩
    simp only [Finset.mem_singleton] at hr₁_in hr₂_in
    exact hr₁_in.trans hr₂_in.symm
  · intro c hc
    have hcard1 : (B.colorClass p c).card = 1 := (Finset.mem_filter.mp hc).2
    rcases Finset.card_eq_one.mp hcard1 with ⟨r, hr⟩
    have hr_in : r ∈ B.colorClass p c := hr ▸ Finset.mem_singleton_self r
    have hBrp : B r p = c := (Finset.mem_filter.mp hr_in).2
    have hp_sing : p ∈ B.singletonPegs r := by
      simp [Board.singletonPegs, hBrp, hcard1]
    have htp : B.IsTyped p r := by
      rcases isTyped_or_isCenter hNoMulti r with hc' | ⟨i, hi⟩
      · rw [hc'] at hp_sing; simp at hp_sing
      · rw [hi, Finset.mem_singleton] at hp_sing
        exact hp_sing ▸ hi
    exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, htp⟩, hBrp⟩

private theorem count_eq_peg {a q : ℕ} (B : Board 5 (fun _ => a) q)
    (hFull : B.FullPalette) (hNoMulti : ∀ r : Fin q, ¬ B.IsMulti r) (p : Fin 5) :
    q + (Finset.univ.filter (fun r : Fin q => B.IsTyped p r)).card =
      2 * a + ∑ c : Fin a, ((B.colorClass p c).card - 2) := by
  classical
  have h1 : ∀ c : Fin a,
      (B.colorClass p c).card + (if (B.colorClass p c).card = 1 then 1 else 0) =
        2 + ((B.colorClass p c).card - 2) := by
    intro c
    have hpos : 1 ≤ (B.colorClass p c).card := Finset.Nonempty.card_pos (hFull p c)
    split_ifs <;> omega
  have hsum :
      ∑ c : Fin a, ((B.colorClass p c).card + (if (B.colorClass p c).card = 1 then 1 else 0)) =
        ∑ c : Fin a, (2 + ((B.colorClass p c).card - 2)) :=
    Finset.sum_congr rfl fun c _ => h1 c
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, sum_colorClass_card,
    ← Finset.card_filter, card_singleton_colors_eq_typed B hNoMulti p] at hsum
  simpa [Finset.sum_const, smul_eq_mul, mul_comm] using hsum

/-! ## Extracting an ownership assignment from a repeatable 5-factor board -/

private def defaultOwner (p r : Fin 5) : Fin 5 :=
  if (0 : Fin 5) ≠ p ∧ (0 : Fin 5) ≠ r then 0
  else if (1 : Fin 5) ≠ p ∧ (1 : Fin 5) ≠ r then 1
  else 2

private theorem defaultOwner_symm (p r : Fin 5) : defaultOwner p r = defaultOwner r p := by
  unfold defaultOwner
  by_cases h0p : (0 : Fin 5) ≠ p <;> by_cases h0r : (0 : Fin 5) ≠ r <;>
    by_cases h1p : (1 : Fin 5) ≠ p <;> by_cases h1r : (1 : Fin 5) ≠ r <;>
    simp [h0p, h0r, h1p, h1r]

private theorem defaultOwner_ne (p r : Fin 5) :
    defaultOwner p r ≠ p ∧ defaultOwner p r ≠ r := by
  fin_cases p <;> fin_cases r <;> decide

private noncomputable def boardOwn {a q : ℕ} (hCore : CoreContract)
    (ha : 1 ≤ a) (B : Board 5 (fun _ => a) q) (hRes : B.Resolves) : Own5 := by
  let hasOwner : Fin 5 → Fin 5 → Prop :=
    fun p r => p ≠ r ∧ ∃ i : Fin 5, ∃ z : Fin q, p ∈ B.NSet i z ∧ r ∈ B.NSet i z
  let fn : Fin 5 → Fin 5 → Fin 5 := fun p r =>
    if h : hasOwner p r then Classical.choose h.2 else defaultOwner p r
  refine ⟨fn, ?_, ?_, ?_⟩
  · intro p r
    dsimp [fn]
    by_cases hpr : hasOwner p r
    · have hrp : hasOwner r p := by
        rcases hpr with ⟨hne, i, z, hp, hr⟩
        exact ⟨hne.symm, i, z, hr, hp⟩
      simp only [hpr, hrp, ↓reduceDIte]
      obtain ⟨z₁, hp₁, hr₁⟩ := Classical.choose_spec hpr.2
      obtain ⟨z₂, hr₂, hp₂⟩ := Classical.choose_spec hrp.2
      exact hCore.local_pair_owner_unique B (fun _ => ha) hRes hpr.1 hp₁ hr₁ hp₂ hr₂
    · have hrp : ¬ hasOwner r p := by
        rintro ⟨hne, i, z, hr, hp⟩
        exact hpr ⟨hne.symm, i, z, hp, hr⟩
      simp only [hpr, hrp, ↓reduceDIte]
      exact defaultOwner_symm p r
  · intro p r _
    dsimp [fn]
    by_cases h : hasOwner p r
    · simp only [h, ↓reduceDIte]
      obtain ⟨z, hp, _⟩ := Classical.choose_spec h.2
      exact (mem_NSet_ne B hp).symm
    · simp only [h, ↓reduceDIte]
      exact (defaultOwner_ne p r).1
  · intro p r _
    dsimp [fn]
    by_cases h : hasOwner p r
    · simp only [h, ↓reduceDIte]
      obtain ⟨z, _, hr⟩ := Classical.choose_spec h.2
      exact (mem_NSet_ne B hr).symm
    · simp only [h, ↓reduceDIte]
      exact (defaultOwner_ne p r).2

private theorem boardOwn_eq_of_mem_NSet {a q : ℕ} (hCore : CoreContract)
    (ha : 1 ≤ a) (B : Board 5 (fun _ => a) q) (hRes : B.Resolves)
    {p r i : Fin 5} {z : Fin q} (hpr : p ≠ r)
    (hp : p ∈ B.NSet i z) (hr : r ∈ B.NSet i z) :
    (boardOwn hCore ha B hRes).fn p r = i := by
  have h : p ≠ r ∧ ∃ j : Fin 5, ∃ z' : Fin q, p ∈ B.NSet j z' ∧ r ∈ B.NSet j z' :=
    ⟨hpr, i, z, hp, hr⟩
  change (if h' : p ≠ r ∧ ∃ j : Fin 5, ∃ z' : Fin q, p ∈ B.NSet j z' ∧ r ∈ B.NSet j z'
    then Classical.choose h'.2 else defaultOwner p r) = i
  split_ifs
  obtain ⟨z', hp', hr'⟩ := Classical.choose_spec h.2
  exact hCore.local_pair_owner_unique B (fun _ => ha) hRes hpr hp' hr' hp hr

/-! ## Main charging inequality and `126 / 71 ≤ c_5` -/

theorem repeatable_d5_lower (hCore : CoreContract) {a q : ℕ}
    (ha : 2 ≤ a) (B : Board 5 (fun _ => a) q) (hRep : B.IsRepeatable) :
    126 * a ≤ 71 * q := by
  classical
  by_cases hge : 2 * a ≤ q
  · omega
  push Not at hge
  let δ : ℕ := 2 * a - q
  have h2a : 2 * a = q + δ := by omega
  have hRes : B.Resolves := hRep.1
  have hFull : B.FullPalette := hRep.fullPalette
  obtain ⟨hNoMulti, _, hInternal, hCenterInter⟩ := hCore.local_repeatable_structure B hRep
  let own : Own5 := boardOwn hCore (by omega) B hRes
  obtain ⟨b, h, w, hV⟩ := exists_validPrices own
  let V : Fin 5 → Finset (Fin q) := fun i => Finset.univ.filter (fun r => B.IsTyped i r)
  let T : Finset (Fin q) := Finset.univ.filter (fun r => B.IsCenter r)
  let e : Fin 5 → ℕ := fun p => ∑ c : Fin a, ((B.colorClass p c).card - 2)
  let E : ℕ := ∑ p : Fin 5, e p
  have hv_eq : ∀ p : Fin 5, (V p).card = δ + e p := by
    intro p
    have hc := count_eq_peg B hFull hNoMulti p
    dsimp [V, e]
    omega
  have hq_eq : q = 5 * δ + E + T.card := by
    have hq1 := card_typed_add_centers B hNoMulti
    have hsumV : ∑ i : Fin 5, (V i).card = 5 * δ + E := by
      calc
        ∑ i : Fin 5, (V i).card = ∑ i : Fin 5, (δ + e i) :=
          Finset.sum_congr rfl fun i _ => hv_eq i
        _ = (∑ _i : Fin 5, δ) + ∑ i : Fin 5, e i := Finset.sum_add_distrib
        _ = 5 * δ + E := by simp [E]
    dsimp [V, T] at hsumV ⊢
    omega
  -- Define total noninternal charge `W` on typed rows and split into doubletons (`W₂`) and ≥3 classes (`W₃`).
  let term : Fin 5 → Fin q → Fin 5 → ℕ := fun i r p =>
    if r ∈ V i ∧ p ≠ i ∧ p ∉ B.NSet i r then w i p else 0
  let W : ℕ := ∑ i : Fin 5, ∑ r ∈ V i, ∑ p ∈ (Finset.univ.erase i) \ B.NSet i r, w i p
  -- Lower bound on `W` from `clique_bound`.
  have hW_lower : ∑ i : Fin 5, h i * (V i).card ≤ W := by
    refine Finset.sum_le_sum ?_
    intro i _
    calc
      h i * (V i).card = ∑ _r ∈ V i, h i := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ r ∈ V i, ∑ p ∈ (Finset.univ.erase i) \ B.NSet i r, w i p := by
        refine Finset.sum_le_sum ?_
        intro r _
        apply hV.clique_bound i (B.NSet i r)
        refine ⟨fun hmem => mem_NSet_ne B hmem rfl, fun p hp p' hp' hpp' => ?_⟩
        exact boardOwn_eq_of_mem_NSet hCore (by omega) B hRes hpp' hp hp'
  -- Rewrite `W` as a sum over `(r, p)` so we can partition by `(B.colorClass p (B r p)).card`.
  let rowPegCharge : Fin q → Fin 5 → ℕ := fun r p =>
    ∑ i : Fin 5, term i r p
  have hW_eq_sum : W = ∑ p : Fin 5, ∑ r : Fin q, rowPegCharge r p := by
    calc
      W = ∑ i : Fin 5, ∑ r : Fin q, ∑ p : Fin 5, term i r p := by
        refine Finset.sum_congr rfl ?_
        intro i _
        have hflt : Finset.univ.filter (fun r : Fin q => r ∈ V i) = V i := by
          ext r; simp
        calc
          ∑ r ∈ V i, ∑ p ∈ (Finset.univ.erase i) \ B.NSet i r, w i p
              = ∑ r ∈ Finset.univ.filter (fun r : Fin q => r ∈ V i),
                  ∑ p ∈ (Finset.univ.erase i) \ B.NSet i r, w i p := by rw [hflt]
          _ = ∑ r : Fin q, if r ∈ V i then
                  ∑ p ∈ (Finset.univ.erase i) \ B.NSet i r, w i p else 0 := by
                rw [Finset.sum_filter]
          _ = ∑ r : Fin q, ∑ p : Fin 5, term i r p := by
                refine Finset.sum_congr rfl ?_
                intro r _
                by_cases hr : r ∈ V i
                · simp only [hr, ↓reduceIte, term, true_and]
                  rw [← Finset.sum_filter]
                  congr 1
                  ext p
                  simp [Finset.mem_sdiff, Finset.mem_erase]
                · simp [hr, term]
      _ = ∑ r : Fin q, ∑ i : Fin 5, ∑ p : Fin 5, term i r p := Finset.sum_comm
      _ = ∑ r : Fin q, ∑ p : Fin 5, rowPegCharge r p := by
        refine Finset.sum_congr rfl fun r _ => Finset.sum_comm
      _ = ∑ p : Fin 5, ∑ r : Fin q, rowPegCharge r p := Finset.sum_comm
  -- Every nonzero `rowPegCharge r p` has `(B.colorClass p (B r p)).card ≥ 2`.
  have hcard_ge2 : ∀ r : Fin q, ∀ p : Fin 5,
      rowPegCharge r p ≠ 0 → 2 ≤ (B.colorClass p (B r p)).card := by
    intro r p hne
    have hex : ∃ i : Fin 5, term i r p ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hne (Finset.sum_eq_zero fun i _ => hall i)
    rcases hex with ⟨i, hi⟩
    have hcond : r ∈ V i ∧ p ≠ i ∧ p ∉ B.NSet i r := by
      dsimp [term] at hi
      split_ifs at hi with hc
      · exact hc
      · exact False.elim (hi rfl)
    have hr_in : r ∈ B.colorClass p (B r p) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
    have hpos : 1 ≤ (B.colorClass p (B r p)).card := Finset.card_pos.mpr ⟨r, hr_in⟩
    have hne1 : (B.colorClass p (B r p)).card ≠ 1 := by
      intro hc1
      have hp_sing : p ∈ B.singletonPegs r := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc1⟩
      have htp : B.IsTyped i r := (Finset.mem_filter.mp hcond.1).2
      rw [htp, Finset.mem_singleton] at hp_sing
      exact hcond.2.1 hp_sing
    omega
  -- Split `W = W₂ + W₃` by whether `(B.colorClass p (B r p)).card = 2` or `≥ 3`.
  let W₂ : ℕ := ∑ p : Fin 5, ∑ r ∈ Finset.univ.filter (fun r : Fin q => (B.colorClass p (B r p)).card = 2),
    rowPegCharge r p
  let W₃ : ℕ := ∑ p : Fin 5, ∑ r ∈ Finset.univ.filter (fun r : Fin q => 3 ≤ (B.colorClass p (B r p)).card),
    rowPegCharge r p
  have hW_split : W = W₂ + W₃ := by
    rw [hW_eq_sum]
    dsimp [W₂, W₃]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro p _
    rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro r _
    by_cases h0 : rowPegCharge r p = 0
    · simp [h0]
    · have hge2 := hcard_ge2 r p h0
      by_cases hc2 : (B.colorClass p (B r p)).card = 2
      · simp [hc2]
      · have hge3 : 3 ≤ (B.colorClass p (B r p)).card := by omega
        simp [hc2, hge3]
  -- Bound `W₂ ≤ b * T.card` using `arrow_bound` at each center `z ∈ T`.
  let centerArrow : Fin q → Fin 5 → Option (Fin 5) := fun z p =>
    if h : ∃ i : Fin 5, p ∈ B.NSet i z then some (Classical.choose h) else none
  have hW₂_le : W₂ ≤ b * T.card := by
    -- Bound each center's arrow sum by `b`.
    have hcenter_le : ∀ z ∈ T,
        (∑ p : Fin 5, match centerArrow z p with | none => 0 | some i => w i p) ≤ b := by
      intro z hz
      have hzC : B.IsCenter z := (Finset.mem_filter.mp hz).2
      apply hV.arrow_bound (centerArrow z)
      have hspec : ∀ p i : Fin 5, centerArrow z p = some i → p ∈ B.NSet i z := by
        intro p i hca
        dsimp [centerArrow] at hca
        split_ifs at hca with hex
        have hi : Classical.choose hex = i := Option.some.inj hca
        exact hi ▸ Classical.choose_spec hex
      refine ⟨fun p i hca => mem_NSet_ne B (hspec p i hca),
        fun p r i j hp hr => hCenterInter z hzC p r i j (hspec p i hp) (hspec r j hr),
        fun p r i hpr hp hr =>
          boardOwn_eq_of_mem_NSet hCore (by omega) B hRes hpr (hspec p i hp) (hspec r i hr)⟩
    have hsum_centers :
        (∑ p : Fin 5, ∑ z ∈ T, match centerArrow z p with | none => 0 | some i => w i p) ≤
          b * T.card := by
      rw [Finset.sum_comm]
      calc
        ∑ z ∈ T, ∑ p : Fin 5, (match centerArrow z p with | none => 0 | some i => w i p)
            ≤ ∑ _z ∈ T, b := Finset.sum_le_sum hcenter_le
        _ = b * T.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    refine le_trans ?_ hsum_centers
    refine Finset.sum_le_sum ?_
    intro p _
    -- Map each nonzero doubleton row `r` injectively to its doubleton partner `z ∈ T`.
    let S₂ := Finset.univ.filter (fun r : Fin q =>
      (B.colorClass p (B r p)).card = 2 ∧ rowPegCharge r p ≠ 0)
    have hW₂_eq_S₂ :
        (∑ r ∈ Finset.univ.filter (fun r : Fin q => (B.colorClass p (B r p)).card = 2),
          rowPegCharge r p) = ∑ r ∈ S₂, rowPegCharge r p := by
      rw [Finset.sum_filter, Finset.sum_filter]
      refine Finset.sum_congr rfl ?_
      intro r _
      by_cases h1 : (B.colorClass p (B r p)).card = 2 <;>
        by_cases h2 : rowPegCharge r p = 0 <;> simp [h1, h2]
    rw [hW₂_eq_S₂]
    -- For every `r ∈ S₂`, there is a unique `z ∈ T` with `B.IsDoubletonEdge p r z`.
    have hpartner : ∀ r ∈ S₂, ∃ z ∈ T, B.IsDoubletonEdge p r z ∧
        rowPegCharge r p = match centerArrow z p with | none => 0 | some i => w i p := by
      intro r hr
      rcases (Finset.mem_filter.mp hr).2 with ⟨hc2, hne0⟩
      have hex_i : ∃ i : Fin 5, term i r p ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hne0 (Finset.sum_eq_zero fun i _ => hall i)
      rcases hex_i with ⟨i, hi⟩
      have hcond : r ∈ V i ∧ p ≠ i ∧ p ∉ B.NSet i r := by
        dsimp [term] at hi
        split_ifs at hi with hc
        · exact hc
        · exact False.elim (hi rfl)
      have htp_r : B.IsTyped i r := (Finset.mem_filter.mp hcond.1).2
      have hcharge_eq : rowPegCharge r p = w i p := by
        dsimp [rowPegCharge]
        rw [Finset.sum_eq_single i]
        · simp [term, hcond]
        · intro j _ hji
          have hnot : r ∉ V j := fun hmem =>
            hji (isTyped_unique (Finset.mem_filter.mp hmem).2 htp_r)
          simp [term, hnot]
        · intro hi_abs; exact False.elim (hi_abs (Finset.mem_univ i))
      -- Extract the doubleton partner `z` of `r` on peg `p`.
      rcases Finset.card_eq_two.mp hc2 with ⟨x, y, hxy, hpair⟩
      have hr_in : r ∈ ({x, y} : Finset (Fin q)) :=
        hpair ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hr_in
      obtain ⟨z, hrz, hpair_rz⟩ : ∃ z : Fin q, r ≠ z ∧ B.colorClass p (B r p) = {r, z} := by
        rcases hr_in with rfl | rfl
        · exact ⟨y, hxy, hpair⟩
        · exact ⟨x, hxy.symm, by rw [hpair, Finset.pair_comm]⟩
      have hedge : B.IsDoubletonEdge p r z := ⟨hrz, hpair_rz⟩
      -- `z` must be a center (`z ∈ T`).
      have hzC : B.IsCenter z := by
        rcases isTyped_or_isCenter hNoMulti z with hc' | ⟨j, hj⟩
        · exact hc'
        · exfalso
          have hji : i = j := hInternal p i j r z htp_r hj hedge
          subst hji
          apply hcond.2.2
          unfold Board.NSet
          simp only [Or.inl htp_r, ↓reduceIte]
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, z, hedge, hj⟩
      have hp_NSet : p ∈ B.NSet i z := by
        unfold Board.NSet
        simp only [Or.inr hzC, ↓reduceIte]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, r, hedge.symm, htp_r⟩
      have huniq_NSet : ∀ j : Fin 5, p ∈ B.NSet j z → j = i := by
        intro j hj
        unfold Board.NSet at hj
        simp only [Or.inr hzC, ↓reduceIte] at hj
        rcases (Finset.mem_filter.mp hj).2 with ⟨r', hedge', htp'⟩
        have hrr' : r' = r := doubleton_partner_unique hedge' hedge.symm
        exact isTyped_unique (hrr' ▸ htp') htp_r
      have hca_eq : centerArrow z p = some i := by
        dsimp [centerArrow]
        split_ifs with hex
        · exact congrArg some (huniq_NSet _ (Classical.choose_spec hex))
        · exact False.elim (hex ⟨i, hp_NSet⟩)
      exact ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzC⟩, hedge, by rw [hcharge_eq, hca_eq]⟩
    -- Build the injective map `S₂ → T` and bound the sum.
    let f : Fin q → Fin q := fun r =>
      if h : r ∈ S₂ then Classical.choose (hpartner r h) else r
    have hf_mem : ∀ r ∈ S₂, f r ∈ T := by
      intro r hr
      dsimp [f]; simp only [hr, ↓reduceDIte]
      exact (Classical.choose_spec (hpartner r hr)).1
    have hf_inj : Set.InjOn f S₂ := by
      intro r₁ hr₁ r₂ hr₂ hEq
      have hr₁' : r₁ ∈ S₂ := Finset.mem_coe.mp hr₁
      have hr₂' : r₂ ∈ S₂ := Finset.mem_coe.mp hr₂
      have h1 := Classical.choose_spec (hpartner r₁ hr₁')
      have h2 := Classical.choose_spec (hpartner r₂ hr₂')
      dsimp [f] at hEq
      simp only [hr₁', hr₂', ↓reduceDIte] at hEq
      have hedge1 : B.IsDoubletonEdge p (Classical.choose (hpartner r₁ hr₁')) r₁ := h1.2.1.symm
      have hedge2 : B.IsDoubletonEdge p (Classical.choose (hpartner r₁ hr₁')) r₂ :=
        hEq ▸ h2.2.1.symm
      exact doubleton_partner_unique hedge1 hedge2
    have hsum_img :
        ∑ r ∈ S₂, rowPegCharge r p =
          ∑ z ∈ S₂.image f, (match centerArrow z p with | none => 0 | some i => w i p) := by
      rw [Finset.sum_image hf_inj]
      refine Finset.sum_congr rfl ?_
      intro r hr
      dsimp [f]; simp only [hr, ↓reduceDIte]
      exact (Classical.choose_spec (hpartner r hr)).2.2
    rw [hsum_img]
    exact Finset.sum_le_sum_of_subset (Finset.image_subset_iff.mpr hf_mem)
  -- Bound `W₃ ≤ b * E + ∑ p, h p * e p` using `large_class`.
  have hW₃_le : W₃ ≤ b * E + ∑ p : Fin 5, h p * e p := by
    have hRHS : b * E + ∑ p : Fin 5, h p * e p = ∑ p : Fin 5, e p * (b + h p) := by
      calc
        b * E + ∑ p : Fin 5, h p * e p
            = (∑ p : Fin 5, b * e p) + ∑ p : Fin 5, h p * e p := by
              rw [Finset.mul_sum]
        _ = ∑ p : Fin 5, (b * e p + h p * e p) := (Finset.sum_add_distrib).symm
        _ = ∑ p : Fin 5, e p * (b + h p) := by
              refine Finset.sum_congr rfl fun p _ => by ring
    rw [hRHS]
    refine Finset.sum_le_sum ?_
    intro p _
    -- Group rows in `{r | 3 ≤ (B.colorClass p (B r p)).card}` by their color `c = B r p`.
    have hgroup :
        ∑ r ∈ Finset.univ.filter (fun r : Fin q => 3 ≤ (B.colorClass p (B r p)).card),
            rowPegCharge r p =
          ∑ c ∈ Finset.univ.filter (fun c : Fin a => 3 ≤ (B.colorClass p c).card),
            ∑ r ∈ B.colorClass p c, rowPegCharge r p := by
      symm
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun r => B r p)
        (t := Finset.univ.filter (fun c : Fin a => 3 ≤ (B.colorClass p c).card))
        (s := Finset.univ.filter (fun r : Fin q => 3 ≤ (B.colorClass p (B r p)).card))
        (fun r hr => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hr).2⟩)]
      refine Finset.sum_congr rfl ?_
      intro c hc
      have hc3 : 3 ≤ (B.colorClass p c).card := (Finset.mem_filter.mp hc).2
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Board.colorClass]
      constructor
      · intro hrc; exact ⟨hrc ▸ hc3, hrc⟩
      · rintro ⟨_, hrc⟩; exact hrc
    rw [hgroup]
    have hclass_le : ∀ c : Fin a, 3 ≤ (B.colorClass p c).card →
        (∑ r ∈ B.colorClass p c, rowPegCharge r p) ≤
          ((B.colorClass p c).card - 2) * (b + h p) := by
      intro c hc3
      have hrow_le : ∀ r : Fin q, 3 * rowPegCharge r p ≤ b + h p := by
        intro r
        by_cases h0 : rowPegCharge r p = 0
        · rw [h0]; omega
        · have hex : ∃ i : Fin 5, term i r p ≠ 0 := by
            by_contra hall; push Not at hall
            exact h0 (Finset.sum_eq_zero fun i _ => hall i)
          rcases hex with ⟨i, hi⟩
          have hcond : r ∈ V i ∧ p ≠ i ∧ p ∉ B.NSet i r := by
            dsimp [term] at hi
            split_ifs at hi with hc
            · exact hc
            · exact False.elim (hi rfl)
          have htp_r : B.IsTyped i r := (Finset.mem_filter.mp hcond.1).2
          have hcharge_eq : rowPegCharge r p = w i p := by
            dsimp [rowPegCharge]
            rw [Finset.sum_eq_single i]
            · simp [term, hcond]
            · intro j _ hji
              have hnot : r ∉ V j := fun hmem =>
                hji (isTyped_unique (Finset.mem_filter.mp hmem).2 htp_r)
              simp [term, hnot]
            · intro hi_abs; exact False.elim (hi_abs (Finset.mem_univ i))
          rw [hcharge_eq]
          exact hV.large_class i p hcond.2.1
      have h3sum :
          3 * ∑ r ∈ B.colorClass p c, rowPegCharge r p ≤
            3 * (((B.colorClass p c).card - 2) * (b + h p)) := by
        calc
          3 * ∑ r ∈ B.colorClass p c, rowPegCharge r p
              = ∑ r ∈ B.colorClass p c, (3 * rowPegCharge r p) := Finset.mul_sum ..
          _ ≤ ∑ _r ∈ B.colorClass p c, (b + h p) := Finset.sum_le_sum fun r _ => hrow_le r
          _ = (B.colorClass p c).card * (b + h p) := by rw [Finset.sum_const, smul_eq_mul]
          _ ≤ (3 * ((B.colorClass p c).card - 2)) * (b + h p) :=
                Nat.mul_le_mul_right _ (by omega)
          _ = 3 * (((B.colorClass p c).card - 2) * (b + h p)) := by ring
      omega
    calc
      ∑ c ∈ Finset.univ.filter (fun c : Fin a => 3 ≤ (B.colorClass p c).card),
          ∑ r ∈ B.colorClass p c, rowPegCharge r p
          ≤ ∑ c ∈ Finset.univ.filter (fun c : Fin a => 3 ≤ (B.colorClass p c).card),
              ((B.colorClass p c).card - 2) * (b + h p) :=
            Finset.sum_le_sum fun c hc => hclass_le c (Finset.mem_filter.mp hc).2
      _ ≤ ∑ c : Fin a, ((B.colorClass p c).card - 2) * (b + h p) :=
            Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      _ = e p * (b + h p) := (Finset.sum_mul ..).symm
  -- Combine lower and upper bounds on `W`, cancel `∑ h i * e i`, and conclude `126 * a ≤ 71 * q`.
  have hcharge : (∑ i : Fin 5, h i) * δ ≤ b * (T.card + E) := by
    have hcomb : ∑ i : Fin 5, h i * (V i).card ≤ b * T.card + b * E + ∑ p : Fin 5, h p * e p := by
      omega
    have hLHS : ∑ i : Fin 5, h i * (V i).card =
        (∑ i : Fin 5, h i) * δ + ∑ i : Fin 5, h i * e i := by
      calc
        ∑ i : Fin 5, h i * (V i).card = ∑ i : Fin 5, h i * (δ + e i) :=
          Finset.sum_congr rfl fun i _ => by rw [hv_eq i]
        _ = ∑ i : Fin 5, (h i * δ + h i * e i) :=
          Finset.sum_congr rfl fun i _ => mul_add (h i) δ (e i)
        _ = (∑ i : Fin 5, h i * δ) + ∑ i : Fin 5, h i * e i := Finset.sum_add_distrib
        _ = (∑ i : Fin 5, h i) * δ + ∑ i : Fin 5, h i * e i := by rw [Finset.sum_mul]
    have hRHS : b * T.card + b * E = b * (T.card + E) := (mul_add b T.card E).symm
    omega
  have h8 : 23 * b * δ ≤ 8 * b * (T.card + E) := by
    calc
      23 * b * δ ≤ (8 * ∑ i : Fin 5, h i) * δ := Nat.mul_le_mul_right δ hV.total_price
      _ = 8 * ((∑ i : Fin 5, h i) * δ) := by ring
      _ ≤ 8 * (b * (T.card + E)) := Nat.mul_le_mul_left 8 hcharge
      _ = 8 * b * (T.card + E) := by ring
  have h23 : 23 * δ ≤ 8 * (T.card + E) := by
    have hb : 0 < b := hV.hb
    have hmul : b * (23 * δ) ≤ b * (8 * (T.card + E)) := by
      calc
        b * (23 * δ) = 23 * b * δ := by ring
        _ ≤ 8 * b * (T.card + E) := h8
        _ = b * (8 * (T.card + E)) := by ring
    exact Nat.le_of_mul_le_mul_left hmul hb
  omega

/-- Five-factor diagonal lower bound: `126 / 71 ≤ c_5`. -/
theorem d5_lower_bound (hCore : CoreContract) {c5 : ℝ} (hc5 : HasDiagLimit 5 c5) :
    (126 : ℝ) / 71 ≤ c5 := by
  apply hCore.diag_limit_ge_of_repeatable_lb (d := 5) (α := 126 / 71) (by decide) hc5
  intro a ha q B hRep
  have hNat : 126 * a ≤ 71 * q := repeatable_d5_lower hCore ha B hRep
  have hR : (126 : ℝ) * (a : ℝ) ≤ 71 * (q : ℝ) := by exact_mod_cast hNat
  rw [div_mul_eq_mul_div, div_le_iff₀ (by norm_num : (0 : ℝ) < 71)]
  linarith

end Hamming.D5Bounds
