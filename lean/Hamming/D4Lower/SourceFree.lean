module

public import Hamming.D4Lower.Signatures

@[expose] public section

namespace Hamming.D4Lower

open Hamming.SpecGate Hamming.Contracts

/-! ## Pure finite lemmas for the source-free bound -/

/-- Any 4-arrow pattern `f : Fin 4 → Fin 4` with `f p ≠ p` and at most 2 arrows to any head
contains two arrows with disjoint 2-element supports. -/
private theorem four_arrows_has_disjoint_pair (f : Fin 4 → Fin 4)
    (hne : ∀ p : Fin 4, f p ≠ p)
    (hdeg : ∀ i : Fin 4, (Finset.univ.filter (fun p : Fin 4 => f p = i)).card ≤ 2) :
    ∃ p r : Fin 4, Disjoint ({p, f p} : Finset (Fin 4)) {r, f r} := by
  have hcheck :
      ∀ f0 f1 f2 f3 : Fin 4,
        let f : Fin 4 → Fin 4 := ![f0, f1, f2, f3]
        (∀ p : Fin 4, f p ≠ p) →
        (∀ i : Fin 4, (Finset.univ.filter (fun p : Fin 4 => f p = i)).card ≤ 2) →
        ∃ p r : Fin 4, Disjoint ({p, f p} : Finset (Fin 4)) {r, f r} := by
    decide
  have hfeq : f = ![f 0, f 1, f 2, f 3] := by
    funext p; fin_cases p <;> rfl
  rw [hfeq] at hne hdeg ⊢
  exact hcheck (f 0) (f 1) (f 2) (f 3) hne hdeg

/-- For all 15 missing-peg masks with `M ≤ 3`, `8 M + 5 B_all(m) + algebraicBudget (fun _ => 2) 1 m ≤ 47`. -/
private theorem sourceFree_defect_bound_all_masks :
    ∀ m0 m1 m2 m3 : Bool,
      let m : Fin 4 → Bool := ![m0, m1, m2, m3]
      let M := (Finset.univ.filter (fun p : Fin 4 => m p = true)).card
      M ≤ 3 →
        (8 * (M : ℤ) + 5 * (bAll m : ℤ) + algebraicBudget (fun _ => 2) 1 m) ≤ 47 := by
  decide

/-! ## Color-excess accounting on 4-factor boards -/

/-- Excess `e_p = ∑_c (|C_p(c)| - 2)_+` on peg `p`. -/
def excessPeg {d : ℕ} {a : Fin d → ℕ} {q : ℕ} (B : Board d a q) (p : Fin d) : ℕ :=
  ∑ c : Fin (a p), ((B.colorClass p c).card - 2)

/-- Total excess `E = ∑_p e_p`. -/
def excessTotal {d : ℕ} {a : Fin d → ℕ} {q : ℕ} (B : Board d a q) : ℕ :=
  ∑ p : Fin d, excessPeg B p

/-- Number of rows that are singletons on peg `p`. -/
noncomputable def singletonsPeg {d : ℕ} {a : Fin d → ℕ} {q : ℕ}
    (B : Board d a q) (p : Fin d) : ℕ := by
  classical
  exact (Finset.univ.filter (fun r : Fin q => (B.colorClass p (B r p)).card = 1)).card

private theorem sum_card_colorClass_eq_q {d : ℕ} {a : Fin d → ℕ} {q : ℕ}
    (B : Board d a q) (p : Fin d) :
    ∑ c : Fin (a p), (B.colorClass p c).card = q := by
  have h := Finset.sum_fiberwise_of_maps_to
    (s := (Finset.univ : Finset (Fin q)))
    (t := (Finset.univ : Finset (Fin (a p))))
    (g := fun r => B r p)
    (f := fun _ => (1 : ℕ))
    (fun _ _ => Finset.mem_univ _)
  simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ, Fintype.card_fin] at h
  exact h

private theorem card_singleton_colors_eq_singletonsPeg {d : ℕ} {a : Fin d → ℕ} {q : ℕ}
    (B : Board d a q) (p : Fin d) :
    (Finset.univ.filter (fun c : Fin (a p) => (B.colorClass p c).card = 1)).card =
      singletonsPeg B p := by
  classical
  unfold singletonsPeg
  symm
  refine Finset.card_bij (fun r _ => B r p) ?_ ?_ ?_
  · intro r hr
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
    exact hr
  · intro r₁ hr₁ r₂ hr₂ heq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr₁
    have hmem1 : r₁ ∈ B.colorClass p (B r₁ p) := mem_colorClass_self B p r₁
    have hmem2 : r₂ ∈ B.colorClass p (B r₁ p) := by
      simp [Board.colorClass, heq]
    exact Finset.card_le_one.mp (le_of_eq hr₁) r₁ hmem1 r₂ hmem2
  · intro c hc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
    obtain ⟨r, hr⟩ := Finset.card_eq_one.mp hc
    have hrm : r ∈ B.colorClass p c := by rw [hr]; simp
    have hbr : B r p = c := (Finset.mem_filter.mp hrm).2
    refine ⟨r, ?_, hbr⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hbr, hc]

private theorem peg_count_identity {d : ℕ} {a : Fin d → ℕ} {q : ℕ}
    (B : Board d a q) (ha : ∀ i, 1 ≤ a i) (hB : B.Resolves) (p : Fin d) :
    q + 2 * (if missingPeg B p = true then 1 else 0) + singletonsPeg B p =
      2 * a p + excessPeg B p := by
  classical
  have hpoint : ∀ c : Fin (a p),
      (B.colorClass p c).card +
      2 * (if (B.colorClass p c).card = 0 then 1 else 0) +
      (if (B.colorClass p c).card = 1 then 1 else 0) =
      2 + ((B.colorClass p c).card - 2) := by
    intro c
    set k := (B.colorClass p c).card
    by_cases h0 : k = 0
    · simp [h0]
    · by_cases h1 : k = 1
      · simp [h1]
      · simp only [h0, h1, ↓reduceIte]
        omega
  have hsum := Finset.sum_congr rfl (fun c (_ : c ∈ (Finset.univ : Finset (Fin (a p)))) => hpoint c)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum
  rw [sum_card_colorClass_eq_q B p, ← Finset.mul_sum] at hsum
  have hzero :
      ∑ c : Fin (a p), (if (B.colorClass p c).card = 0 then 1 else 0) =
        if missingPeg B p = true then 1 else 0 := by
    rw [← Finset.card_filter]
    have h1 := card_presentColors_add_missing B ha hB p
    have hpart :
        (presentColors B p).card +
        (Finset.univ.filter (fun c : Fin (a p) => (B.colorClass p c).card = 0)).card = a p := by
      have hdisj : Disjoint (presentColors B p)
          (Finset.univ.filter (fun c : Fin (a p) => (B.colorClass p c).card = 0)) := by
        rw [Finset.disjoint_left]
        intro c h1' h2'
        simp only [presentColors, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.card_eq_zero, Finset.nonempty_iff_ne_empty] at h1' h2'
        exact h1' h2'
      rw [← Finset.card_union_of_disjoint hdisj]
      have hunion : presentColors B p ∪
          Finset.univ.filter (fun c : Fin (a p) => (B.colorClass p c).card = 0) = Finset.univ := by
        ext c
        simp only [presentColors, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.card_eq_zero, Finset.nonempty_iff_ne_empty, iff_true]
        exact (em (B.colorClass p c = ∅)).symm
      rw [hunion, Finset.card_univ, Fintype.card_fin]
    omega
  have hone :
      ∑ c : Fin (a p), (if (B.colorClass p c).card = 1 then 1 else 0) = singletonsPeg B p := by
    rw [← Finset.card_filter, card_singleton_colors_eq_singletonsPeg B p]
  have htwo : ∑ _c : Fin (a p), (2 : ℕ) = 2 * a p := by
    simp [Nat.mul_comm]
  rw [hzero, hone, htwo] at hsum
  exact hsum

private theorem sum_singletonsPeg_eq {d : ℕ} {a : Fin d → ℕ} {q : ℕ}
    (B : Board d a q) :
    ∑ p : Fin d, singletonsPeg B p =
      (allTypedRows B).card + ∑ r ∈ multiRows B, (B.singletonPegs r).card := by
  classical
  have hswap : ∑ p : Fin d, singletonsPeg B p = ∑ r : Fin q, (B.singletonPegs r).card := by
    have h1 : ∀ p : Fin d, singletonsPeg B p =
        ∑ r : Fin q, if (B.colorClass p (B r p)).card = 1 then 1 else 0 := by
      intro p; unfold singletonsPeg; rw [Finset.card_filter]
    have h2 : ∀ r : Fin q, (B.singletonPegs r).card =
        ∑ p : Fin d, if (B.colorClass p (B r p)).card = 1 then 1 else 0 := by
      intro r; unfold Board.singletonPegs; rw [Finset.card_filter]
    simp_rw [h1, h2]
    exact Finset.sum_comm
  rw [hswap, sum_rows_partition B (fun r => (B.singletonPegs r).card)]
  have hT : ∑ r ∈ centerRows B, (B.singletonPegs r).card = 0 := by
    refine Finset.sum_eq_zero ?_
    intro r hr
    have hrc : B.IsCenter r := (Finset.mem_filter.mp hr).2
    rw [hrc, Finset.card_empty]
  have hV : ∑ i : Fin d, ∑ r ∈ typedRows B i, (B.singletonPegs r).card = (allTypedRows B).card := by
    have hbi : allTypedRows B = Finset.univ.biUnion (fun i : Fin d => typedRows B i) := by
      ext r; simp [allTypedRows, typedRows]
    have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin d))) (fun i => typedRows B i) := by
      intro i _ j _ hij
      change Disjoint (typedRows B i) (typedRows B j)
      rw [Finset.disjoint_left]
      intro r h1 h2
      simp only [typedRows, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact hij (isTyped_unique h1 h2)
    rw [hbi, Finset.card_biUnion hdisj]
    refine Finset.sum_congr rfl ?_
    intro i _
    have hcongr : ∑ r ∈ typedRows B i, (B.singletonPegs r).card = ∑ _r ∈ typedRows B i, 1 := by
      refine Finset.sum_congr rfl ?_
      intro r hr
      have hrt : B.IsTyped i r := (Finset.mem_filter.mp hr).2
      rw [hrt, Finset.card_singleton]
    rw [hcongr, Finset.sum_const, smul_eq_mul, mul_one]
  rw [hV, hT, add_zero]

private theorem five_q_identity {a : Fin 4 → ℕ} {q : ℕ}
    (B : Board 4 a q) (ha : ∀ i, 1 ≤ a i) (hB : B.Resolves) :
    5 * q + 2 * missingCount B + (∑ r ∈ multiRows B, (B.singletonPegs r).card) =
      2 * (∑ p : Fin 4, a p) + excessTotal B + (multiRows B).card + (centerRows B).card := by
  have hsum := Finset.sum_congr rfl
    (fun p (_ : p ∈ (Finset.univ : Finset (Fin 4))) => peg_count_identity B ha hB p)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum] at hsum
  have h4q : ∑ _p : Fin 4, q = 4 * q := by simp
  have hM : ∑ p : Fin 4, (if missingPeg B p = true then 1 else 0) = missingCount B := by
    unfold missingCount; rw [Finset.card_filter]
  rw [h4q, hM, sum_singletonsPeg_eq B] at hsum
  have hpart := card_rows_partition B
  unfold excessTotal
  omega

/-! ## Non-internal incidence counting in a source-free tournament -/

/-- Centers having spokes on all 4 pegs. -/
noncomputable def fourSpokeCenters {a : Fin 4 → ℕ} {q : ℕ}
    (B : Board 4 a q) : Finset (Fin q) := by
  classical
  exact (centerRows B).filter (fun z => ∀ p : Fin 4, ∃ i : Fin 4, p ∈ B.NSet i z)

theorem fourSpokeCenters_isBadCenter {a : Fin 4 → ℕ} {q : ℕ}
    (B : Board 4 a q)
    (hsf : ∀ i : Fin 4, ∀ z : Fin q, (B.NSet i z).card ≤ 2)
    {z : Fin q} (hz : z ∈ fourSpokeCenters B) :
    IsBadCenter B z := by
  classical
  simp only [fourSpokeCenters, centerRows, Finset.mem_filter, Finset.mem_univ, true_and] at hz
  obtain ⟨hcz, hall⟩ := hz
  let f : Fin 4 → Fin 4 := fun p => Classical.choose (hall p)
  have hf : ∀ p : Fin 4, p ∈ B.NSet (f p) z := fun p => Classical.choose_spec (hall p)
  have hne : ∀ p : Fin 4, f p ≠ p := fun p => (mem_NSet_ne (hf p)).symm
  have hdeg : ∀ i : Fin 4, (Finset.univ.filter (fun p : Fin 4 => f p = i)).card ≤ 2 := by
    intro i
    have hsub : Finset.univ.filter (fun p : Fin 4 => f p = i) ⊆ B.NSet i z := by
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      exact hp ▸ hf p
    exact (Finset.card_le_card hsub).trans (hsf i z)
  obtain ⟨p, r, hdisj⟩ := four_arrows_has_disjoint_pair f hne hdeg
  exact ⟨hcz, p, f p, r, f r, hf p, hf r, hdisj⟩

private theorem typed_card_le_incidences {a : Fin 4 → ℕ} {q : ℕ}
    (B : Board 4 a q)
    (hsf : ∀ i : Fin 4, ∀ z : Fin q, (B.NSet i z).card ≤ 2) :
    (allTypedRows B).card ≤
      3 * excessTotal B + 3 * (centerRows B).card +
      (∑ i : Fin 4, ∑ v ∈ typedRows B i, (excPegs B i v).card) +
      (fourSpokeCenters B).card := by
  classical
  -- Large incidences (v, p) with 3 ≤ |(colorClass p (B v p))|
  let Large : Finset (Fin q × Fin 4) :=
    Finset.univ.filter (fun vp => 3 ≤ (B.colorClass vp.2 (B vp.1 vp.2)).card)
  -- Spoke incidences (v, p) with v ∈ allTypedRows B, doubleton on p, partner ∈ centerRows B
  let Spokes : Finset (Fin q × Fin 4) :=
    Finset.univ.filter (fun vp =>
      (∃ i : Fin 4, B.IsTyped i vp.1) ∧
      (B.colorClass vp.2 (B vp.1 vp.2)).card = 2 ∧
      B.IsCenter (dblPartner B vp.2 vp.1))
  -- Exceptional incidences (v, p) with v ∈ typedRows B i, p ∈ excPegs B i v
  let Exc : Finset (Fin q × Fin 4) :=
    Finset.univ.filter (fun vp => ∃ i : Fin 4, B.IsTyped i vp.1 ∧ vp.2 ∈ excPegs B i vp.1)
  -- 1. Every v ∈ allTypedRows B has at least one peg p with (v, p) ∈ Large ∪ Spokes ∪ Exc
  have hex_inc : ∀ v ∈ allTypedRows B, ∃ p : Fin 4, (v, p) ∈ Large ∪ Spokes ∪ Exc := by
    intro v hv
    simp only [allTypedRows, Finset.mem_filter, Finset.mem_univ, true_and] at hv
    obtain ⟨i, hi⟩ := hv
    have hcard_lt : (B.NSet i v).card < (Finset.univ.erase i).card := by
      have h3 : (Finset.univ.erase i : Finset (Fin 4)).card = 3 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ i)]; decide
      have hle := hsf i v
      omega
    have hnot_sub : ¬ (Finset.univ.erase i ⊆ B.NSet i v) := fun hsub =>
      not_le_of_gt hcard_lt (Finset.card_le_card hsub)
    obtain ⟨p, hp_er, hp_notN⟩ := Finset.not_subset.mp hnot_sub
    have hpi : p ≠ i := (Finset.mem_erase.mp hp_er).1
    have hne1 : (B.colorClass p (B v p)).card ≠ 1 := isTyped_ne_card_ne_one hi hpi
    have hpos : 1 ≤ (B.colorClass p (B v p)).card := colorClass_card_pos_self B p v
    refine ⟨p, ?_⟩
    by_cases h2 : (B.colorClass p (B v p)).card = 2
    · by_cases hC : B.IsCenter (dblPartner B p v)
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (by
          simp only [Spokes, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨⟨i, hi⟩, h2, hC⟩))
      · have hnotT : ¬ B.IsTyped i (dblPartner B p v) := by
          intro hT
          apply hp_notN
          rw [mem_NSet_of_typed hi]
          exact ⟨dblPartner B p v, dblPartner_edge h2, hT⟩
        exact Finset.mem_union_right _ (by
          simp only [Exc, Finset.mem_filter, Finset.mem_univ, true_and, excPegs]
          exact ⟨i, hi, h2, hnotT, hC⟩)
    · have h3 : 3 ≤ (B.colorClass p (B v p)).card := by omega
      exact Finset.mem_union_left _ (Finset.mem_union_left _ (by simp [Large, h3]))
  have htyped_le_union : (allTypedRows B).card ≤ (Large ∪ Spokes ∪ Exc).card := by
    let pick : Fin q → Fin q × Fin 4 := fun v =>
      if h : v ∈ allTypedRows B then (v, Classical.choose (hex_inc v h)) else (v, 0)
    refine Finset.card_le_card_of_injOn pick ?_ ?_
    · intro v hv
      have hv' : v ∈ allTypedRows B := hv
      rw [Finset.mem_coe]
      simp only [pick, hv', ↓reduceDIte]
      exact Classical.choose_spec (hex_inc v hv')
    · intro v₁ hv₁ v₂ hv₂ heq
      have hv₁' : v₁ ∈ allTypedRows B := hv₁
      have hv₂' : v₂ ∈ allTypedRows B := hv₂
      simp only [pick, hv₁', hv₂', ↓reduceDIte, Prod.mk.injEq] at heq
      exact heq.1
  -- 2. Bound Large.card ≤ 3 * excessTotal B
  have hLarge : Large.card ≤ 3 * excessTotal B := by
    have hL_eq : Large.card =
        ∑ p : Fin 4, (Finset.univ.filter (fun v : Fin q => 3 ≤ (B.colorClass p (B v p)).card)).card := by
      rw [Finset.card_filter, Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl ?_
      intro p _
      rw [Finset.card_filter]
    rw [hL_eq, excessTotal, Finset.mul_sum]
    refine Finset.sum_le_sum ?_
    intro p _
    have hfib := Finset.sum_fiberwise_of_maps_to
      (s := Finset.univ.filter (fun v : Fin q => 3 ≤ (B.colorClass p (B v p)).card))
      (t := (Finset.univ : Finset (Fin (a p))))
      (g := fun v => B v p)
      (f := fun _ => (1 : ℕ))
      (fun _ _ => Finset.mem_univ _)
    simp only [Finset.sum_const, smul_eq_mul, mul_one] at hfib
    rw [← hfib, excessPeg, Finset.mul_sum]
    refine Finset.sum_le_sum ?_
    intro c _
    by_cases hc3 : 3 ≤ (B.colorClass p c).card
    · have hsub :
          (Finset.univ.filter (fun v : Fin q => 3 ≤ (B.colorClass p (B v p)).card)).filter
            (fun v => B v p = c) ⊆ B.colorClass p c := by
        intro v hv
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Board.colorClass] at hv ⊢
        exact hv.2
      have hle := Finset.card_le_card hsub
      omega
    · have hemp :
          (Finset.univ.filter (fun v : Fin q => 3 ≤ (B.colorClass p (B v p)).card)).filter
            (fun v => B v p = c) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro v hv
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
        rw [hv.2] at hv
        exact hc3 hv.1
      rw [hemp, Finset.card_empty]
      omega
  -- 3. Bound Spokes.card ≤ 3 * (centerRows B).card + (fourSpokeCenters B).card
  have hSpokes : Spokes.card ≤ 3 * (centerRows B).card + (fourSpokeCenters B).card := by
    let CenterSpokes : Finset (Fin q × Fin 4) :=
      Finset.univ.filter (fun zp => B.IsCenter zp.1 ∧ ∃ i : Fin 4, zp.2 ∈ B.NSet i zp.1)
    have hSpokes_le_CS : Spokes.card ≤ CenterSpokes.card := by
      refine Finset.card_le_card_of_injOn (fun vp => (dblPartner B vp.2 vp.1, vp.2)) ?_ ?_
      · intro vp hvp
        have hvp' : vp ∈ Spokes := hvp
        simp only [Spokes, Finset.mem_filter, Finset.mem_univ, true_and] at hvp'
        rcases hvp' with ⟨⟨i, hi⟩, h2, hC⟩
        rw [Finset.mem_coe]
        simp only [CenterSpokes, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨hC, i, ?_⟩
        rw [mem_NSet_of_center hC]
        exact ⟨vp.1, (dblPartner_edge h2).symm, hi⟩
      · intro vp₁ h1 vp₂ h2 heq
        have h1' : vp₁ ∈ Spokes := h1
        have h2' : vp₂ ∈ Spokes := h2
        simp only [Spokes, Finset.mem_filter, Finset.mem_univ, true_and] at h1' h2'
        simp only [Prod.mk.injEq] at heq
        rcases vp₁ with ⟨v₁, p₁⟩
        rcases vp₂ with ⟨v₂, p₂⟩
        simp only at heq h1' h2'
        obtain ⟨hpart, rfl⟩ := heq
        have hv : v₁ = v₂ := by
          rw [← dblPartner_invol h1'.2.1, ← dblPartner_invol h2'.2.1, hpart]
        rw [hv]
    have hCS_eq : CenterSpokes.card =
        ∑ z ∈ centerRows B, (Finset.univ.filter (fun p : Fin 4 => ∃ i : Fin 4, p ∈ B.NSet i z)).card := by
      rw [Finset.card_filter, Fintype.sum_prod_type]
      rw [centerRows, Finset.sum_filter]
      refine Finset.sum_congr rfl ?_
      intro z _
      by_cases hz : B.IsCenter z
      · simp only [hz, true_and, ↓reduceIte, Finset.card_filter]
      · simp [hz]
    have hCS_le : CenterSpokes.card ≤
        ∑ z ∈ centerRows B, (3 + if z ∈ fourSpokeCenters B then 1 else 0) := by
      rw [hCS_eq]
      refine Finset.sum_le_sum ?_
      intro z hz
      by_cases h4 : z ∈ fourSpokeCenters B
      · simp only [h4, ↓reduceIte]
        exact (Finset.card_le_univ _).trans_eq (by decide)
      · simp only [h4, ↓reduceIte, add_zero]
        have hnotall : ¬ (∀ p : Fin 4, ∃ i : Fin 4, p ∈ B.NSet i z) := by
          intro hall
          apply h4
          simp only [fourSpokeCenters, Finset.mem_filter]
          exact ⟨hz, hall⟩
        push Not at hnotall
        obtain ⟨p₀, hp₀⟩ := hnotall
        have hsub : Finset.univ.filter (fun p : Fin 4 => ∃ i : Fin 4, p ∈ B.NSet i z) ⊆
            Finset.univ.erase p₀ := by
          intro p hp
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase] at hp ⊢
          refine ⟨?_, trivial⟩
          intro hpeq
          rcases hp with ⟨i, hi⟩
          exact hp₀ i (hpeq ▸ hi)
        exact (Finset.card_le_card hsub).trans_eq (by
          rw [Finset.card_erase_of_mem (Finset.mem_univ p₀)]; decide)
    have hRHS_eq :
        ∑ z ∈ centerRows B, (3 + if z ∈ fourSpokeCenters B then 1 else 0) =
          3 * (centerRows B).card + (fourSpokeCenters B).card := by
      rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_comm (centerRows B).card 3]
      congr 1
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul, mul_one]
      congr 1
      ext z
      simp only [Finset.mem_filter, fourSpokeCenters, and_iff_right_iff_imp]
      intro hz; exact hz.1
    exact hSpokes_le_CS.trans (hCS_le.trans_eq hRHS_eq)
  -- 4. Count Exc.card = ∑ i, ∑ v ∈ typedRows B i, (excPegs B i v).card
  have hExc : Exc.card = ∑ i : Fin 4, ∑ v ∈ typedRows B i, (excPegs B i v).card := by
    have hbi : Exc = Finset.univ.biUnion (fun i : Fin 4 =>
        Finset.univ.filter (fun vp : Fin q × Fin 4 => B.IsTyped i vp.1 ∧ vp.2 ∈ excPegs B i vp.1)) := by
      ext vp; simp [Exc]
    have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin 4))) (fun i =>
        Finset.univ.filter (fun vp : Fin q × Fin 4 => B.IsTyped i vp.1 ∧ vp.2 ∈ excPegs B i vp.1)) := by
      intro i _ j _ hij
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro vp h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact hij (isTyped_unique h1.1 h2.1)
    rw [hbi, Finset.card_biUnion hdisj]
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [Finset.card_filter, Fintype.sum_prod_type, typedRows, Finset.sum_filter]
    refine Finset.sum_congr rfl ?_
    intro v _
    by_cases hv : B.IsTyped i v
    · simp only [hv, true_and, ↓reduceIte, ← Finset.card_filter]
      congr 1; ext p; simp
    · simp [hv]
  -- Combine union cardinality bounds
  have hu1 : (Large ∪ Spokes ∪ Exc).card ≤ Large.card + Spokes.card + Exc.card :=
    (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
  have htot := htyped_le_union.trans hu1
  omega

/-- Master algebraic inequality in `ℤ` for a source-free resolving board. -/
private theorem sourceFree_master_ineq {a : Fin 4 → ℕ} {q : ℕ}
    (B : Board 4 a q) (ha : ∀ i, 1 ≤ a i) (hB : B.Resolves)
    (hsf : ∀ i : Fin 4, ∀ z : Fin q, (B.NSet i z).card ≤ 2) :
    8 * (∑ p : Fin 4, (a p : ℤ)) ≤
      19 * (q : ℤ) + 8 * (missingCount B : ℤ) +
      (4 * (∑ r ∈ multiRows B, ((B.singletonPegs r).card : ℤ)) - 3 * ((multiRows B).card : ℤ)) +
      (∑ i : Fin 4, ∑ v ∈ typedRows B i, ((excPegs B i v).card : ℤ)) +
      ((fourSpokeCenters B).card : ℤ) := by
  have h5 := five_q_identity B ha hB
  have hpart := card_rows_partition B
  have htyp := typed_card_le_incidences B hsf
  have h5z :
      5 * (q : ℤ) + 2 * (missingCount B : ℤ) +
        (∑ r ∈ multiRows B, ((B.singletonPegs r).card : ℤ)) =
      2 * (∑ p : Fin 4, (a p : ℤ)) + (excessTotal B : ℤ) +
        ((multiRows B).card : ℤ) + ((centerRows B).card : ℤ) := by
    exact_mod_cast h5
  have hpartz :
      (q : ℤ) = ((allTypedRows B).card : ℤ) + ((multiRows B).card : ℤ) +
        ((centerRows B).card : ℤ) := by
    exact_mod_cast hpart
  have htypz :
      ((allTypedRows B).card : ℤ) ≤
        3 * (excessTotal B : ℤ) + 3 * ((centerRows B).card : ℤ) +
        (∑ i : Fin 4, ∑ v ∈ typedRows B i, ((excPegs B i v).card : ℤ)) +
        ((fourSpokeCenters B).card : ℤ) := by
    exact_mod_cast htyp
  have hE0 : (0 : ℤ) ≤ (excessTotal B : ℤ) := Int.natCast_nonneg _
  linarith

/-! ## Exported source-free lower bounds (repeatable and `M ≤ 3`) -/

/-- **Repeatable source-free bound**: on a repeatable source-free 4-factor board,
`8 ∑_p a_p ≤ 19 q` with zero defect. -/
theorem sourceFree_repeatable_lower (hc : CoreContract) {a : Fin 4 → ℕ} {q : ℕ}
    (B : Board 4 a q) (ha : ∀ i, 1 ≤ a i) (hrep : B.IsRepeatable)
    (hsf : ∀ i : Fin 4, ∀ z : Fin q, (B.NSet i z).card ≤ 2) :
    8 * (∑ p : Fin 4, (a p : ℤ)) ≤ 19 * (q : ℤ) := by
  have hmaster := sourceFree_master_ineq B ha hrep.1 hsf
  obtain ⟨hnomulti, _, hinternal, hnoBad⟩ := hc.local_repeatable_structure B hrep
  have hM0 : missingCount B = 0 := missingCount_eq_zero_of_fullPalette hrep.fullPalette
  have hMulti0 : multiRows B = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro r hr
    simp only [multiRows, Finset.mem_filter, Finset.mem_univ, true_and] at hr
    exact hnomulti r hr
  have hExc0 : ∀ i : Fin 4, ∀ v ∈ typedRows B i, (excPegs B i v).card = 0 := by
    intro i v hv
    simp only [typedRows, Finset.mem_filter, Finset.mem_univ, true_and] at hv
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro p hp
    simp only [excPegs, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    obtain ⟨h2, hnotT, hnotC⟩ := hp
    have hed := dblPartner_edge h2
    rcases row_trichotomy B (dblPartner B p v) with ⟨j, hj⟩ | hc' | hm
    · have hij := hinternal p i j v (dblPartner B p v) hv hj hed
      exact hnotT (hij ▸ hj)
    · exact hnotC hc'
    · exact hnomulti _ hm
  have hFour0 : fourSpokeCenters B = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro z hz
    obtain ⟨hcz, p, i, r, j, hp, hr, hdisj⟩ := fourSpokeCenters_isBadCenter B hsf hz
    exact hnoBad z hcz p r i j hp hr hdisj
  have hExcSum0 : ∑ i : Fin 4, ∑ v ∈ typedRows B i, ((excPegs B i v).card : ℤ) = 0 := by
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun v hv => ?_
    simp [hExc0 i v hv]
  rw [hM0, hMulti0, hExcSum0, hFour0] at hmaster
  simp only [Nat.cast_zero, mul_zero, Finset.sum_empty, Finset.card_empty, sub_zero, add_zero] at hmaster
  exact hmaster

/-- **General source-free bound (`M ≤ 3`)**: on any resolving source-free 4-factor board
with at most 3 missing pegs, `8 ∑_p a_p - 47 ≤ 19 q`. -/
theorem sourceFree_general_lower (hc : CoreContract) {a : Fin 4 → ℕ} {q : ℕ}
    (B : Board 4 a q) (ha : ∀ i, 1 ≤ a i) (hB : B.Resolves)
    (hM3 : missingCount B ≤ 3)
    (hsf : ∀ i : Fin 4, ∀ z : Fin q, (B.NSet i z).card ≤ 2) :
    8 * (∑ p : Fin 4, (a p : ℤ)) - 47 ≤ 19 * (q : ℤ) := by
  have hmaster := sourceFree_master_ineq B ha hB hsf
  -- 1. Bound 4*R - 3*H ≤ 5 * bAll(missingMask B)
  have hmulti_le :
      4 * (∑ r ∈ multiRows B, ((B.singletonPegs r).card : ℤ)) - 3 * ((multiRows B).card : ℤ) ≤
        5 * (bAll (missingMask B) : ℤ) := by
    have hfor := sum_multi_sub_one_le_bAll B (hc.bipartite_singleton_forest B ha hB)
    have hstep :
        4 * (∑ r ∈ multiRows B, ((B.singletonPegs r).card : ℤ)) - 3 * ((multiRows B).card : ℤ) ≤
          5 * (∑ r ∈ multiRows B, (((B.singletonPegs r).card - 1 : ℕ) : ℤ)) := by
      have hcard : ((multiRows B).card : ℤ) = ∑ _r ∈ multiRows B, (1 : ℤ) := by simp
      rw [hcard, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum ?_
      intro r hr
      have hrm : 2 ≤ (B.singletonPegs r).card := by
        classical
        exact (Finset.mem_filter.mp hr).2
      omega
    have hforz :
        (∑ r ∈ multiRows B, (((B.singletonPegs r).card - 1 : ℕ) : ℤ)) ≤
          (bAll (missingMask B) : ℤ) := by
      exact_mod_cast hfor
    linarith
  -- 2. Bound exc + h_4 ≤ algebraicBudget (fun _ => 2) 1 (missingMask B)
  have hexc_le :
      (∑ i : Fin 4, ∑ v ∈ typedRows B i, ((excPegs B i v).card : ℤ)) ≤
        ∑ s ∈ realizedSigs B, (2 : ℤ) := by
    have h := sum_excPegs_le_sig hc B ha hB (fun _ => (1 : ℤ)) (fun _ => by norm_num)
    simpa [sigPrice] using h
  have hpool :
      (∑ s ∈ realizedSigs B, (2 : ℤ)) + 1 * ((fourSpokeCenters B).card : ℤ) ≤
        algebraicBudget (fun _ => 2) 1 (missingMask B) :=
    sig_and_bad_centers_le_budget hc B ha hB (fun _ => 2) (fun _ => by norm_num) 1 (by norm_num)
      (fourSpokeCenters B) (fun z hz => fourSpokeCenters_isBadCenter B hsf hz)
  -- 3. Evaluate the 15-mask finite bound
  have hmask_eq : missingMask B = ![missingMask B 0, missingMask B 1, missingMask B 2, missingMask B 3] := by
    funext p; fin_cases p <;> rfl
  have hM_eq :
      missingCount B =
        (Finset.univ.filter (fun p : Fin 4 => missingMask B p = true)).card := rfl
  have h47 := sourceFree_defect_bound_all_masks
    (missingMask B 0) (missingMask B 1) (missingMask B 2) (missingMask B 3)
  dsimp only at h47
  rw [← hmask_eq, ← hM_eq] at h47
  have h47' := h47 hM3
  linarith

end Hamming.D4Lower
