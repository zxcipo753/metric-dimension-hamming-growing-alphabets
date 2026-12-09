module

public import Hamming.SpecGate
public import Hamming.Contracts
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FinCases

@[expose] public section

namespace Hamming.D4Lower

open Hamming.SpecGate Hamming.Contracts SimpleGraph

/-! ## Missing colors and color-class capacities -/

/-- Whether peg `p` misses at least one color on board `B`. -/
noncomputable def missingPeg {d : ℕ} {a : Fin d → ℕ} {q : ℕ}
    (B : Board d a q) (p : Fin d) : Bool := by
  classical
  exact decide (∃ c : Fin (a p), B.colorClass p c = ∅)

/-- Missing-peg boolean mask for a 4-factor board. -/
noncomputable def missingMask {a : Fin 4 → ℕ} {q : ℕ}
    (B : Board 4 a q) : Fin 4 → Bool :=
  fun p => missingPeg B p

/-- Number of pegs missing a color. -/
noncomputable def missingCount {d : ℕ} {a : Fin d → ℕ} {q : ℕ}
    (B : Board d a q) : ℕ :=
  (Finset.univ.filter (fun p : Fin d => missingPeg B p = true)).card

theorem missingPeg_eq_true_iff {d : ℕ} {a : Fin d → ℕ} {q : ℕ}
    (B : Board d a q) (p : Fin d) :
    missingPeg B p = true ↔ ∃ c : Fin (a p), B.colorClass p c = ∅ := by
  classical
  unfold missingPeg
  simp

theorem missingPeg_eq_false_iff {d : ℕ} {a : Fin d → ℕ} {q : ℕ}
    (B : Board d a q) (p : Fin d) :
    missingPeg B p = false ↔ ∀ c : Fin (a p), (B.colorClass p c).Nonempty := by
  classical
  unfold missingPeg
  simp [Finset.nonempty_iff_ne_empty]

theorem missingCount_eq_zero_of_fullPalette {d : ℕ} {a : Fin d → ℕ} {q : ℕ}
    {B : Board d a q} (hfull : B.FullPalette) :
    missingCount B = 0 := by
  unfold missingCount
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro p _
  rw [missingPeg_eq_true_iff]
  rintro ⟨c, hc⟩
  exact (Finset.not_nonempty_empty) (hc ▸ hfull p c)

/-- On a resolving board with positive alphabet sizes, each peg misses at most one color. -/
theorem empty_colorClass_unique {d : ℕ} {a : Fin d → ℕ} {q : ℕ}
    (B : Board d a q) (ha : ∀ i, 1 ≤ a i) (hB : B.Resolves)
    {p : Fin d} {c₁ c₂ : Fin (a p)}
    (hc₁ : B.colorClass p c₁ = ∅) (hc₂ : B.colorClass p c₂ = ∅) :
    c₁ = c₂ := by
  by_contra hne
  let base : HammingVertex d a := fun i => ⟨0, ha i⟩
  let x : HammingVertex d a := Function.update base p c₁
  let y : HammingVertex d a := Function.update base p c₂
  have hxy : x = y := by
    apply hB
    intro r
    have h1 : B r p ≠ c₁ := by
      intro heq
      have hm : r ∈ B.colorClass p c₁ := by simp [Board.colorClass, heq]
      simp [hc₁] at hm
    have h2 : B r p ≠ c₂ := by
      intro heq
      have hm : r ∈ B.colorClass p c₂ := by simp [Board.colorClass, heq]
      simp [hc₂] at hm
    unfold Board.agreements
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, x, y]
    by_cases hi : i = p
    · subst hi
      simp [Ne.symm h1, Ne.symm h2]
    · simp [hi]
  have hp := congrFun hxy p
  simp [x, y] at hp
  exact hne hp

/-- Present colors on peg `p`. -/
noncomputable def presentColors {d : ℕ} {a : Fin d → ℕ} {q : ℕ}
    (B : Board d a q) (p : Fin d) : Finset (Fin (a p)) := by
  classical
  exact Finset.univ.filter (fun c : Fin (a p) => (B.colorClass p c).Nonempty)

theorem card_presentColors_add_missing {d : ℕ} {a : Fin d → ℕ} {q : ℕ}
    (B : Board d a q) (ha : ∀ i, 1 ≤ a i) (hB : B.Resolves) (p : Fin d) :
    (presentColors B p).card + (if missingPeg B p = true then 1 else 0) = a p := by
  classical
  have hpart :
      (Finset.univ.filter (fun c : Fin (a p) => (B.colorClass p c).Nonempty)).card +
      (Finset.univ.filter (fun c : Fin (a p) => ¬ (B.colorClass p c).Nonempty)).card = a p := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h2 h1)),
      Finset.filter_union_filter_not_eq]
    simp
  have hpres : presentColors B p =
      Finset.univ.filter (fun c : Fin (a p) => (B.colorClass p c).Nonempty) := by
    ext c; simp [presentColors]
  rw [hpres]
  have habs :
      (Finset.univ.filter (fun c : Fin (a p) => ¬ (B.colorClass p c).Nonempty)).card =
        if missingPeg B p = true then 1 else 0 := by
    by_cases hm : missingPeg B p = true
    · simp only [hm, ↓reduceIte]
      obtain ⟨c₀, hc₀⟩ := (missingPeg_eq_true_iff B p).mp hm
      have hset :
          Finset.univ.filter (fun c : Fin (a p) => ¬ (B.colorClass p c).Nonempty) = {c₀} := by
        ext c
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.not_nonempty_iff_eq_empty,
          Finset.mem_singleton]
        constructor
        · intro hc
          exact empty_colorClass_unique B ha hB hc hc₀
        · rintro rfl
          exact hc₀
      rw [hset, Finset.card_singleton]
    · simp only [hm, Bool.false_eq_true, ↓reduceIte]
      have hfall : ∀ c : Fin (a p), (B.colorClass p c).Nonempty :=
        (missingPeg_eq_false_iff B p).mp (Bool.eq_false_iff.mpr hm)
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro c _
      simp [hfall c]
  rw [← habs]
  exact hpart

/-- Capacity `κ_p(r) ∈ {6, 3, 2}` of row `r` on peg `p`. -/
def cap {d : ℕ} {a : Fin d → ℕ} {q : ℕ} (B : Board d a q) (p : Fin d) (r : Fin q) : ℕ :=
  let k := (B.colorClass p (B r p)).card
  if k = 1 then 6 else if k = 2 then 3 else 2

theorem mem_colorClass_self {d : ℕ} {a : Fin d → ℕ} {q : ℕ}
    (B : Board d a q) (p : Fin d) (r : Fin q) :
    r ∈ B.colorClass p (B r p) := by
  simp [Board.colorClass]

theorem colorClass_card_pos_self {d : ℕ} {a : Fin d → ℕ} {q : ℕ}
    (B : Board d a q) (p : Fin d) (r : Fin q) :
    1 ≤ (B.colorClass p (B r p)).card :=
  Finset.card_pos.mpr ⟨r, mem_colorClass_self B p r⟩

theorem cap_le_three_of_ne_one {d : ℕ} {a : Fin d → ℕ} {q : ℕ}
    (B : Board d a q) (p : Fin d) (r : Fin q)
    (h : (B.colorClass p (B r p)).card ≠ 1) :
    cap B p r ≤ 3 := by
  unfold cap
  simp only [h, ↓reduceIte]
  split_ifs <;> omega

theorem six_mul_presentColors_le_sum_cap {d : ℕ} {a : Fin d → ℕ} {q : ℕ}
    (B : Board d a q) (p : Fin d) :
    6 * (presentColors B p).card ≤ ∑ r : Fin q, cap B p r := by
  classical
  have hfiber :
      ∑ r : Fin q, cap B p r =
        ∑ c ∈ presentColors B p, ∑ r ∈ B.colorClass p c, cap B p r := by
    have h1 := Finset.sum_fiberwise_of_maps_to
      (s := (Finset.univ : Finset (Fin q)))
      (t := presentColors B p)
      (g := fun r => B r p)
      (f := fun r => cap B p r)
      (by
        intro r _
        simp only [presentColors, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨r, mem_colorClass_self B p r⟩)
    rw [← h1]
    refine Finset.sum_congr rfl ?_
    intro c _
    congr 1
  rw [hfiber]
  calc
    6 * (presentColors B p).card = ∑ _c ∈ presentColors B p, 6 := by
      simp [Nat.mul_comm]
    _ ≤ ∑ c ∈ presentColors B p, ∑ r ∈ B.colorClass p c, cap B p r := by
      refine Finset.sum_le_sum ?_
      intro c hc
      have hpos : 1 ≤ (B.colorClass p c).card := by
        simp only [presentColors, Finset.mem_filter, Finset.mem_univ, true_and] at hc
        exact Finset.card_pos.mpr hc
      have hconst :
          ∑ r ∈ B.colorClass p c, cap B p r =
            (B.colorClass p c).card *
              (if (B.colorClass p c).card = 1 then 6
               else if (B.colorClass p c).card = 2 then 3 else 2) := by
        have hEq : ∀ r ∈ B.colorClass p c,
            cap B p r =
              (if (B.colorClass p c).card = 1 then 6
               else if (B.colorClass p c).card = 2 then 3 else 2) := by
          intro r hr
          have hbr : B r p = c := (Finset.mem_filter.mp hr).2
          simp [cap, hbr]
        rw [Finset.sum_congr rfl hEq, Finset.sum_const, smul_eq_mul]
      rw [hconst]
      set k := (B.colorClass p c).card
      by_cases hk1 : k = 1
      · simp [hk1]
      · by_cases hk2 : k = 2
        · simp [hk2]
        · simp only [hk1, hk2, ↓reduceIte]
          omega

theorem six_mul_sub_missing_le_sum_cap {d : ℕ} {a : Fin d → ℕ} {q : ℕ}
    (B : Board d a q) (ha : ∀ i, 1 ≤ a i) (hB : B.Resolves) (p : Fin d) :
    6 * (a p : ℤ) - 6 * (if missingPeg B p = true then (1 : ℤ) else 0) ≤
      ∑ r : Fin q, (cap B p r : ℤ) := by
  have h1 := card_presentColors_add_missing B ha hB p
  have h2 := six_mul_presentColors_le_sum_cap B p
  have h1z : ((presentColors B p).card : ℤ) +
      (if missingPeg B p = true then (1 : ℤ) else 0) = (a p : ℤ) := by
    split_ifs at h1 ⊢ <;> omega
  have h2z : 6 * ((presentColors B p).card : ℤ) ≤ ∑ r : Fin q, (cap B p r : ℤ) := by
    exact_mod_cast h2
  linarith

/-! ## Row partition into `V_i^*`, `T`, and `M_*` -/

noncomputable def typedRows {d : ℕ} {a : Fin d → ℕ} {q : ℕ}
    (B : Board d a q) (i : Fin d) : Finset (Fin q) := by
  classical
  exact Finset.univ.filter (fun r => B.IsTyped i r)

noncomputable def allTypedRows {d : ℕ} {a : Fin d → ℕ} {q : ℕ}
    (B : Board d a q) : Finset (Fin q) := by
  classical
  exact Finset.univ.filter (fun r => ∃ i : Fin d, B.IsTyped i r)

noncomputable def centerRows {d : ℕ} {a : Fin d → ℕ} {q : ℕ}
    (B : Board d a q) : Finset (Fin q) := by
  classical
  exact Finset.univ.filter (fun r => B.IsCenter r)

noncomputable def multiRows {d : ℕ} {a : Fin d → ℕ} {q : ℕ}
    (B : Board d a q) : Finset (Fin q) := by
  classical
  exact Finset.univ.filter (fun r => B.IsMulti r)

noncomputable def multiRowsNo0 {a : Fin 4 → ℕ} {q : ℕ}
    (B : Board 4 a q) : Finset (Fin q) := by
  classical
  exact Finset.univ.filter (fun r => B.IsMulti r ∧ (0 : Fin 4) ∉ B.singletonPegs r)

theorem isTyped_unique {d : ℕ} {a : Fin d → ℕ} {q : ℕ}
    {B : Board d a q} {i j : Fin d} {r : Fin q}
    (hi : B.IsTyped i r) (hj : B.IsTyped j r) : i = j := by
  unfold Board.IsTyped at hi hj
  exact Finset.singleton_injective (hi.symm.trans hj)

theorem isTyped_not_isCenter {d : ℕ} {a : Fin d → ℕ} {q : ℕ}
    {B : Board d a q} {i : Fin d} {r : Fin q}
    (hi : B.IsTyped i r) : ¬ B.IsCenter r := by
  intro hc
  unfold Board.IsTyped at hi
  unfold Board.IsCenter at hc
  have : ({i} : Finset (Fin d)) = ∅ := hi.symm.trans hc
  exact Finset.singleton_ne_empty i this

theorem isTyped_not_isMulti {d : ℕ} {a : Fin d → ℕ} {q : ℕ}
    {B : Board d a q} {i : Fin d} {r : Fin q}
    (hi : B.IsTyped i r) : ¬ B.IsMulti r := by
  intro hm
  unfold Board.IsTyped at hi
  unfold Board.IsMulti at hm
  rw [hi, Finset.card_singleton] at hm
  omega

theorem isCenter_not_isMulti {d : ℕ} {a : Fin d → ℕ} {q : ℕ}
    {B : Board d a q} {r : Fin q}
    (hc : B.IsCenter r) : ¬ B.IsMulti r := by
  intro hm
  unfold Board.IsCenter at hc
  unfold Board.IsMulti at hm
  rw [hc, Finset.card_empty] at hm
  omega

theorem row_trichotomy {d : ℕ} {a : Fin d → ℕ} {q : ℕ}
    (B : Board d a q) (r : Fin q) :
    (∃ i : Fin d, B.IsTyped i r) ∨ B.IsCenter r ∨ B.IsMulti r := by
  set k := (B.singletonPegs r).card with hk
  by_cases h0 : k = 0
  · right; left
    exact Finset.card_eq_zero.mp (hk ▸ h0)
  · by_cases h1 : k = 1
    · left
      obtain ⟨i, hi⟩ := Finset.card_eq_one.mp (hk ▸ h1)
      exact ⟨i, hi⟩
    · right; right
      unfold Board.IsMulti
      omega

theorem sum_rows_partition {d : ℕ} {a : Fin d → ℕ} {q : ℕ} {M : Type*} [AddCommMonoid M]
    (B : Board d a q) (f : Fin q → M) :
    ∑ r : Fin q, f r =
      (∑ i : Fin d, ∑ r ∈ typedRows B i, f r) +
      (∑ r ∈ centerRows B, f r) +
      (∑ r ∈ multiRows B, f r) := by
  classical
  have hbi : allTypedRows B = Finset.univ.biUnion (fun i : Fin d => typedRows B i) := by
    ext r
    simp [allTypedRows, typedRows]
  have hdisj_i : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin d))) (fun i => typedRows B i) := by
    intro i _ j _ hij
    change Disjoint (typedRows B i) (typedRows B j)
    rw [Finset.disjoint_left]
    intro r hri hrj
    simp only [typedRows, Finset.mem_filter, Finset.mem_univ, true_and] at hri hrj
    exact hij (isTyped_unique hri hrj)
  have htyped_sum :
      ∑ r ∈ allTypedRows B, f r = ∑ i : Fin d, ∑ r ∈ typedRows B i, f r := by
    rw [hbi, Finset.sum_biUnion hdisj_i]
  rw [← htyped_sum]
  have hunion : Finset.univ = (allTypedRows B ∪ centerRows B) ∪ multiRows B := by
    ext r
    simp only [Finset.mem_univ, Finset.mem_union, allTypedRows, centerRows, multiRows,
      Finset.mem_filter, true_and, true_iff]
    rcases row_trichotomy B r with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr h
  have hd1 : Disjoint (allTypedRows B) (centerRows B) := by
    rw [Finset.disjoint_left]
    intro r h1 h2
    simp only [allTypedRows, centerRows, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    rcases h1 with ⟨i, hi⟩
    exact isTyped_not_isCenter hi h2
  have hd2 : Disjoint (allTypedRows B ∪ centerRows B) (multiRows B) := by
    rw [Finset.disjoint_left]
    intro r h1 h2
    simp only [Finset.mem_union, allTypedRows, centerRows, multiRows, Finset.mem_filter,
      Finset.mem_univ, true_and] at h1 h2
    rcases h1 with ⟨i, hi⟩ | hc
    · exact isTyped_not_isMulti hi h2
    · exact isCenter_not_isMulti hc h2
  conv_lhs => rw [hunion]
  rw [Finset.sum_union hd2, Finset.sum_union hd1]

theorem card_rows_partition {d : ℕ} {a : Fin d → ℕ} {q : ℕ}
    (B : Board d a q) :
    q = (allTypedRows B).card + (multiRows B).card + (centerRows B).card := by
  have h := sum_rows_partition B (fun _ => (1 : ℕ))
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at h
  have hbi : allTypedRows B = Finset.univ.biUnion (fun i : Fin d => typedRows B i) := by
    ext r; simp [allTypedRows, typedRows]
  have hdisj_i : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin d))) (fun i => typedRows B i) := by
    intro i _ j _ hij
    change Disjoint (typedRows B i) (typedRows B j)
    rw [Finset.disjoint_left]
    intro r hri hrj
    simp only [typedRows, Finset.mem_filter, Finset.mem_univ, true_and] at hri hrj
    exact hij (isTyped_unique hri hrj)
  have hcard : (allTypedRows B).card = ∑ i : Fin d, (typedRows B i).card := by
    rw [hbi, Finset.card_biUnion hdisj_i]
  omega

/-! ## Doubleton edge API and incidence indicators -/

theorem isDoubletonEdge_color_eq {d : ℕ} {a : Fin d → ℕ} {q : ℕ}
    {B : Board d a q} {p : Fin d} {r₁ r₂ : Fin q}
    (h : B.IsDoubletonEdge p r₁ r₂) : B r₂ p = B r₁ p := by
  have hmem : r₂ ∈ B.colorClass p (B r₁ p) := by rw [h.2]; simp
  exact (Finset.mem_filter.mp hmem).2

theorem isDoubletonEdge_card_eq_two {d : ℕ} {a : Fin d → ℕ} {q : ℕ}
    {B : Board d a q} {p : Fin d} {r₁ r₂ : Fin q}
    (h : B.IsDoubletonEdge p r₁ r₂) : (B.colorClass p (B r₁ p)).card = 2 := by
  rw [h.2, Finset.card_pair h.1]

theorem isDoubletonEdge_unique {d : ℕ} {a : Fin d → ℕ} {q : ℕ}
    {B : Board d a q} {p : Fin d} {r₁ r₂ r₃ : Fin q}
    (h1 : B.IsDoubletonEdge p r₁ r₂) (h2 : B.IsDoubletonEdge p r₁ r₃) : r₂ = r₃ := by
  have hm : r₃ ∈ ({r₁, r₂} : Finset (Fin q)) := by
    rw [← h1.2, h2.2]; simp
  rcases Finset.mem_insert.mp hm with rfl | h
  · exact False.elim (h2.1 rfl)
  · exact (Finset.mem_singleton.mp h).symm

theorem card_colorClass_eq_two_iff {d : ℕ} {a : Fin d → ℕ} {q : ℕ}
    (B : Board d a q) (p : Fin d) (r : Fin q) :
    (B.colorClass p (B r p)).card = 2 ↔ ∃ w : Fin q, B.IsDoubletonEdge p r w := by
  constructor
  · intro hcard
    have hmem : r ∈ B.colorClass p (B r p) := mem_colorClass_self B p r
    have herase : ((B.colorClass p (B r p)).erase r).card = 1 := by
      rw [Finset.card_erase_of_mem hmem, hcard]
    obtain ⟨w, hw⟩ := Finset.card_eq_one.mp herase
    have hw_mem : w ∈ (B.colorClass p (B r p)).erase r := by rw [hw]; simp
    have hne : w ≠ r := (Finset.mem_erase.mp hw_mem).1
    refine ⟨w, hne.symm, ?_⟩
    rw [← Finset.insert_erase hmem, hw]
  · rintro ⟨w, hw⟩
    exact isDoubletonEdge_card_eq_two hw

/-- Unique doubleton partner of row `r` on peg `p` (returns `r` when not a doubleton). -/
noncomputable def dblPartner {d : ℕ} {a : Fin d → ℕ} {q : ℕ}
    (B : Board d a q) (p : Fin d) (r : Fin q) : Fin q := by
  classical
  exact if h : ∃ w : Fin q, B.IsDoubletonEdge p r w then Classical.choose h else r

theorem dblPartner_edge {d : ℕ} {a : Fin d → ℕ} {q : ℕ}
    {B : Board d a q} {p : Fin d} {r : Fin q}
    (h : (B.colorClass p (B r p)).card = 2) :
    B.IsDoubletonEdge p r (dblPartner B p r) := by
  classical
  have hex : ∃ w : Fin q, B.IsDoubletonEdge p r w := (card_colorClass_eq_two_iff B p r).mp h
  unfold dblPartner
  simp only [hex, ↓reduceDIte]
  exact Classical.choose_spec hex

theorem dblPartner_eq_of_edge {d : ℕ} {a : Fin d → ℕ} {q : ℕ}
    {B : Board d a q} {p : Fin d} {r w : Fin q}
    (h : B.IsDoubletonEdge p r w) :
    dblPartner B p r = w :=
  isDoubletonEdge_unique (dblPartner_edge (isDoubletonEdge_card_eq_two h)) h

theorem dblPartner_invol {d : ℕ} {a : Fin d → ℕ} {q : ℕ}
    {B : Board d a q} {p : Fin d} {r : Fin q}
    (h : (B.colorClass p (B r p)).card = 2) :
    dblPartner B p (dblPartner B p r) = r :=
  dblPartner_eq_of_edge (dblPartner_edge h).symm

theorem colorInd_of_singleton {d : ℕ} {a : Fin d → ℕ} {q : ℕ}
    {B : Board d a q} {p : Fin d} {r : Fin q}
    (h : (B.colorClass p (B r p)).card = 1) (w : Fin q) :
    B.colorInd p (B r p) w = if w = r then 1 else 0 := by
  have hsing : B.colorClass p (B r p) = {r} := by
    obtain ⟨u, hu⟩ := Finset.card_eq_one.mp h
    have hrm : r ∈ ({u} : Finset (Fin q)) := hu ▸ mem_colorClass_self B p r
    have hru : r = u := Finset.mem_singleton.mp hrm
    rw [hu, hru]
  unfold Board.colorInd
  have hiff : B w p = B r p ↔ w = r := by
    have : w ∈ B.colorClass p (B r p) ↔ w ∈ ({r} : Finset (Fin q)) := by rw [hsing]
    simpa [Board.colorClass] using this
  simp [hiff]

theorem colorInd_of_doubleton {d : ℕ} {a : Fin d → ℕ} {q : ℕ}
    {B : Board d a q} {p : Fin d} {r₁ r₂ : Fin q}
    (h : B.IsDoubletonEdge p r₁ r₂) (w : Fin q) :
    B.colorInd p (B r₁ p) w = (if w = r₁ then 1 else 0) + (if w = r₂ then 1 else 0) := by
  unfold Board.colorInd
  have hiff : B w p = B r₁ p ↔ w = r₁ ∨ w = r₂ := by
    have : w ∈ B.colorClass p (B r₁ p) ↔ w ∈ ({r₁, r₂} : Finset (Fin q)) := by rw [h.2]
    simpa [Board.colorClass] using this
  by_cases h1 : w = r₁
  · subst h1
    simp [h.1]
  · by_cases h2 : w = r₂
    · subst h2
      simp [h.1.symm, isDoubletonEdge_color_eq h]
    · have hne : B w p ≠ B r₁ p := by
        intro heq
        rcases hiff.mp heq with rfl | rfl
        · exact h1 rfl
        · exact h2 rfl
      simp [h1, h2, hne]

theorem colorInd_of_empty {d : ℕ} {a : Fin d → ℕ} {q : ℕ}
    {B : Board d a q} {p : Fin d} {c : Fin (a p)}
    (h : B.colorClass p c = ∅) (w : Fin q) :
    B.colorInd p c w = 0 := by
  unfold Board.colorInd
  have hne : B w p ≠ c := by
    intro heq
    have hm : w ∈ B.colorClass p c := by simp [Board.colorClass, heq]
    simp [h] at hm
  simp [hne]

theorem mem_singletonPegs_iff {d : ℕ} {a : Fin d → ℕ} {q : ℕ}
    (B : Board d a q) (r : Fin q) (p : Fin d) :
    p ∈ B.singletonPegs r ↔ (B.colorClass p (B r p)).card = 1 := by
  simp [Board.singletonPegs]

theorem isTyped_singleton_card {d : ℕ} {a : Fin d → ℕ} {q : ℕ}
    {B : Board d a q} {i : Fin d} {r : Fin q}
    (hi : B.IsTyped i r) : (B.colorClass i (B r i)).card = 1 := by
  have : i ∈ B.singletonPegs r := by rw [hi]; simp
  exact (mem_singletonPegs_iff B r i).mp this

theorem isTyped_ne_card_ne_one {d : ℕ} {a : Fin d → ℕ} {q : ℕ}
    {B : Board d a q} {i p : Fin d} {r : Fin q}
    (hi : B.IsTyped i r) (hpi : p ≠ i) : (B.colorClass p (B r p)).card ≠ 1 := by
  intro h1
  have : p ∈ B.singletonPegs r := (mem_singletonPegs_iff B r p).mpr h1
  rw [hi] at this
  exact hpi (Finset.mem_singleton.mp this)

theorem isDoubletonEdge_ne_typed {d : ℕ} {a : Fin d → ℕ} {q : ℕ}
    {B : Board d a q} {p i : Fin d} {x y : Fin q}
    (he : B.IsDoubletonEdge p x y) (hy : B.IsTyped i y) : p ≠ i := by
  intro hpi
  subst hpi
  have h1 := isTyped_singleton_card hy
  have h2 := isDoubletonEdge_card_eq_two he.symm
  omega

theorem mem_NSet_ne {d : ℕ} {a : Fin d → ℕ} {q : ℕ}
    {B : Board d a q} {i p : Fin d} {z : Fin q}
    (hp : p ∈ B.NSet i z) : p ≠ i := by
  classical
  unfold Board.NSet at hp
  split_ifs at hp with hz
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    rcases hp with ⟨w, hed, hw⟩
    exact isDoubletonEdge_ne_typed hed hw
  · simp at hp

theorem mem_NSet_of_typed {d : ℕ} {a : Fin d → ℕ} {q : ℕ}
    {B : Board d a q} {i : Fin d} {v : Fin q}
    (hv : B.IsTyped i v) (p : Fin d) :
    p ∈ B.NSet i v ↔ ∃ w : Fin q, B.IsDoubletonEdge p v w ∧ B.IsTyped i w := by
  classical
  unfold Board.NSet
  simp [hv]

theorem mem_NSet_of_center {d : ℕ} {a : Fin d → ℕ} {q : ℕ}
    {B : Board d a q} {i : Fin d} {z : Fin q}
    (hz : B.IsCenter z) (p : Fin d) :
    p ∈ B.NSet i z ↔ ∃ w : Fin q, B.IsDoubletonEdge p z w ∧ B.IsTyped i w := by
  classical
  unfold Board.NSet
  simp [hz]

/-! ## Forest edge-count bounds `bAll` and `bNo0` -/

/-- Upper bound `B_all(m)` on `∑_{r ∈ M_*} (|S(r)| - 1)`. -/
def bAll (m : Fin 4 → Bool) : ℕ :=
  let M := (Finset.univ.filter (fun p : Fin 4 => m p = true)).card
  if M = 0 then 3 else 4 - M

/-- Upper bound `B_no0(m)` on `∑_{r ∈ M_*, 0 ∉ S(r)} (|S(r)| - 1)`. -/
def bNo0 (m : Fin 4 → Bool) : ℕ :=
  let Mp := (Finset.univ.filter (fun p : Fin 4 => p ≠ 0 ∧ m p = true)).card
  if Mp = 0 then 2 else 3 - Mp

/-- Any finite nonempty acyclic simple graph satisfies `|E| + 1 ≤ |V|`. -/
theorem acyclic_card_edgeFinset_add_one_le {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsAcyclic) :
    G.edgeFinset.card + 1 ≤ Fintype.card V := by
  classical
  have htop : (⊤ : SimpleGraph V).Connected := SimpleGraph.connected_top
  obtain ⟨T, hGT, -, hT⟩ := htop.exists_isTree_le_of_le_of_isAcyclic le_top hG
  have hsub : G.edgeFinset ⊆ T.edgeFinset := by
    intro e he
    rw [SimpleGraph.mem_edgeFinset] at he ⊢
    exact SimpleGraph.edgeSet_mono hGT he
  calc
    G.edgeFinset.card + 1 ≤ T.edgeFinset.card + 1 :=
      Nat.add_le_add_right (Finset.card_le_card hsub) 1
    _ = Fintype.card V := hT.card_edgeFinset

/-- Helper: general bipartite forest bound for a subset of pegs `P` and multi-rows `R`
whose singleton sets all lie in `P`. -/
private theorem bipartite_forest_subset_bound {a : Fin 4 → ℕ} {q : ℕ}
    (B : Board 4 a q) (hAcy : B.singletonBipartite.IsAcyclic)
    (P : Finset (Fin 4)) (hPne : P.Nonempty)
    (R : Finset (Fin q))
    (hR_multi : ∀ r ∈ R, B.IsMulti r)
    (hR_sub : ∀ r ∈ R, B.singletonPegs r ⊆ P) :
    ∑ r ∈ R, ((B.singletonPegs r).card - 1) ≤
      let mP := (P.filter (fun p => missingPeg B p = true)).card
      if mP = 0 then P.card - 1 else P.card - mP := by
  classical
  set mP := (P.filter (fun p => missingPeg B p = true)).card with hmP
  let Vfull := Fin 4 ⊕ Option {r : Fin q // B.IsMulti r}
  -- Choose induced vertex subset U depending on whether mP = 0
  let U : Set Vfull :=
    {v | match v with
      | Sum.inl p => p ∈ P
      | Sum.inr none => mP ≠ 0
      | Sum.inr (some r) => r.1 ∈ R}
  let _instFinU : Fintype U := Fintype.ofFinite U
  obtain ⟨p₀, hp₀⟩ := hPne
  have _instNeU : Nonempty U := ⟨⟨Sum.inl p₀, hp₀⟩⟩
  let H : SimpleGraph U := B.singletonBipartite.induce U
  have hHAcy : H.IsAcyclic := hAcy.induce U
  have hcardE := acyclic_card_edgeFinset_add_one_le hHAcy
  -- Count vertices of U
  have hcardU : Fintype.card U = P.card + (if mP = 0 then 0 else 1) + R.card := by
    let e : U ≃ {p : Fin 4 // p ∈ P} ⊕ (({u : Unit // mP ≠ 0}) ⊕ {r : Fin q // r ∈ R}) :=
      { toFun := fun v => match v with
          | ⟨Sum.inl p, hp⟩ => Sum.inl ⟨p, hp⟩
          | ⟨Sum.inr none, hn⟩ => Sum.inr (Sum.inl ⟨(), hn⟩)
          | ⟨Sum.inr (some r), hr⟩ => Sum.inr (Sum.inr ⟨r.1, hr⟩)
        invFun := fun x => match x with
          | Sum.inl ⟨p, hp⟩ => ⟨Sum.inl p, hp⟩
          | Sum.inr (Sum.inl ⟨(), hn⟩) => ⟨Sum.inr none, hn⟩
          | Sum.inr (Sum.inr ⟨r, hr⟩) => ⟨Sum.inr (some ⟨r, hR_multi r hr⟩), hr⟩
        left_inv := by
          rintro ⟨v, hv⟩
          cases v with
          | inl p => rfl
          | inr o =>
            cases o with
            | none => rfl
            | some r => rfl
        right_inv := by
          rintro (⟨p, hp⟩ | ⟨⟨⟨⟩, hn⟩⟩ | ⟨r, hr⟩) <;> rfl }
    rw [Fintype.card_congr e, Fintype.card_sum, Fintype.card_sum, Fintype.card_coe, Fintype.card_coe]
    have hnone : Fintype.card {u : Unit // mP ≠ 0} = if mP = 0 then 0 else 1 := by
      by_cases h0 : mP = 0
      · simp [h0]
      · simp [h0]
    rw [hnone]
    omega
  -- Lower bound |E(H)| by injecting edges from R × S(r) plus (if mP ≠ 0) missing pegs in P
  let E_rows : Finset (Sym2 U) :=
    R.biUnion (fun r =>
      if hr : r ∈ R then
        (B.singletonPegs r).attach.image (fun p =>
          s(⟨Sum.inl p.1, hR_sub r hr p.2⟩, ⟨Sum.inr (some ⟨r, hR_multi r hr⟩), hr⟩))
      else ∅)
  let E_miss : Finset (Sym2 U) :=
    if hm0 : mP = 0 then ∅
    else
      (P.filter (fun p => missingPeg B p = true)).attach.image (fun p =>
        s(⟨Sum.inl p.1, (Finset.mem_filter.mp p.2).1⟩, ⟨Sum.inr none, hm0⟩))
  have hE_rows_sub : E_rows ⊆ H.edgeFinset := by
    intro e he
    simp only [E_rows, Finset.mem_biUnion] at he
    rcases he with ⟨r, hr, he⟩
    simp only [hr, ↓reduceDIte, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists] at he
    rcases he with ⟨p, hp, rfl⟩
    rw [SimpleGraph.mem_edgeFinset]
    exact hp
  have hE_miss_sub : E_miss ⊆ H.edgeFinset := by
    intro e he
    by_cases hm0 : mP = 0
    · simp [E_miss, hm0] at he
    · simp only [E_miss, hm0, ↓reduceDIte, Finset.mem_image, Finset.mem_attach, true_and,
        Subtype.exists] at he
      rcases he with ⟨p, hp, rfl⟩
      rw [SimpleGraph.mem_edgeFinset]
      exact (missingPeg_eq_true_iff B p).mp (Finset.mem_filter.mp hp).2
  have hE_disj : Disjoint E_rows E_miss := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    by_cases hm0 : mP = 0
    · simp [E_miss, hm0] at h2
    · simp only [E_rows, Finset.mem_biUnion] at h1
      rcases h1 with ⟨r, hr, h1⟩
      simp only [hr, ↓reduceDIte, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists] at h1
      rcases h1 with ⟨p₁, hp₁, rfl⟩
      simp only [E_miss, hm0, ↓reduceDIte, Finset.mem_image, Finset.mem_attach, true_and,
        Subtype.exists] at h2
      rcases h2 with ⟨p₂, hp₂, heq⟩
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨_, h⟩ | ⟨h, _⟩
      · have hval := congrArg Subtype.val h
        cases hval
      · have hval := congrArg Subtype.val h
        cases hval
  have hcard_rows : E_rows.card = ∑ r ∈ R, (B.singletonPegs r).card := by
    unfold E_rows
    rw [Finset.card_biUnion]
    · refine Finset.sum_congr rfl ?_
      intro r hr
      simp only [hr, ↓reduceDIte]
      rw [Finset.card_image_of_injective]
      · simp
      · intro p₁ p₂ h
        rw [Sym2.eq_iff] at h
        rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact Subtype.ext (Sum.inl.inj (congrArg Subtype.val h1))
        · have hval := congrArg Subtype.val h1
          cases hval
    · intro r₁ hr₁ r₂ hr₂ hne
      have hr₁' : r₁ ∈ R := hr₁
      have hr₂' : r₂ ∈ R := hr₂
      change Disjoint _ _
      simp only [hr₁', hr₂', ↓reduceDIte]
      rw [Finset.disjoint_left]
      intro e h1 h2
      simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists] at h1 h2
      rcases h1 with ⟨p₁, hp₁, rfl⟩
      rcases h2 with ⟨p₂, hp₂, heq⟩
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨_, h⟩ | ⟨h, _⟩
      · exact hne (congrArg Subtype.val (Option.some.inj (Sum.inr.inj (congrArg Subtype.val h)))).symm
      · have hval := congrArg Subtype.val h
        cases hval
  have hcard_miss : E_miss.card = mP := by
    by_cases hm0 : mP = 0
    · simp [E_miss, hm0]
    · simp only [E_miss, hm0, ↓reduceDIte]
      rw [Finset.card_image_of_injective]
      · simp [hmP]
      · intro p₁ p₂ h
        rw [Sym2.eq_iff] at h
        rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact Subtype.ext (Sum.inl.inj (congrArg Subtype.val h1))
        · have hval := congrArg Subtype.val h1
          cases hval
  have hE_le : E_rows.card + E_miss.card ≤ H.edgeFinset.card := by
    rw [← Finset.card_union_of_disjoint hE_disj]
    exact Finset.card_le_card (Finset.union_subset hE_rows_sub hE_miss_sub)
  have hsum_sub :
      ∑ r ∈ R, ((B.singletonPegs r).card - 1) + R.card = ∑ r ∈ R, (B.singletonPegs r).card := by
    have : R.card = ∑ _r ∈ R, 1 := by simp
    rw [this, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro r hr
    have hm : 2 ≤ (B.singletonPegs r).card := hR_multi r hr
    omega
  rw [hcard_rows, hcard_miss] at hE_le
  rw [hcardU] at hcardE
  dsimp only
  by_cases hm0 : mP = 0
  · simp only [hm0, ↓reduceIte] at hcardE ⊢
    omega
  · simp only [hm0, ↓reduceIte] at hcardE ⊢
    omega

theorem sum_multi_sub_one_le_bAll {a : Fin 4 → ℕ} {q : ℕ}
    (B : Board 4 a q) (hAcy : B.singletonBipartite.IsAcyclic) :
    ∑ r ∈ multiRows B, ((B.singletonPegs r).card - 1) ≤ bAll (missingMask B) := by
  have h := bipartite_forest_subset_bound B hAcy Finset.univ ⟨0, Finset.mem_univ 0⟩
    (multiRows B)
    (fun r hr => by simpa [multiRows] using hr)
    (fun r _ => Finset.subset_univ _)
  unfold bAll missingMask
  have hcard : (Finset.univ : Finset (Fin 4)).card = 4 := by decide
  rw [hcard] at h
  exact h

theorem sum_multi_no0_sub_one_le_bNo0 {a : Fin 4 → ℕ} {q : ℕ}
    (B : Board 4 a q) (hAcy : B.singletonBipartite.IsAcyclic) :
    ∑ r ∈ multiRowsNo0 B, ((B.singletonPegs r).card - 1) ≤ bNo0 (missingMask B) := by
  let P : Finset (Fin 4) := Finset.univ.filter (fun p : Fin 4 => p ≠ 0)
  have hPcard : P.card = 3 := by decide
  have h := bipartite_forest_subset_bound B hAcy P ⟨1, by simp [P]⟩
    (multiRowsNo0 B)
    (fun r hr => by
      simp only [multiRowsNo0, Finset.mem_filter, Finset.mem_univ, true_and] at hr
      exact hr.1)
    (fun r hr p hp => by
      simp only [multiRowsNo0, Finset.mem_filter, Finset.mem_univ, true_and] at hr
      simp only [P, Finset.mem_filter, Finset.mem_univ, true_and]
      intro hp0
      exact hr.2 (hp0 ▸ hp))
  have hfilt :
      P.filter (fun p => missingPeg B p = true) =
        Finset.univ.filter (fun p : Fin 4 => p ≠ 0 ∧ missingMask B p = true) := by
    ext p
    rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_filter]
    simp [missingMask]
  unfold bNo0
  rw [hPcard, hfilt] at h
  exact h

end Hamming.D4Lower
