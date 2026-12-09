module

public import Hamming.D4Lower.Certificates

@[expose] public section

namespace Hamming.D4Lower

open Hamming.SpecGate Hamming.Contracts

/-! ## Row states, spoke grades, and center target profiles on a board -/

/-- Whether row `v ∈ V_i^*` has an internal `0`-edge (`b(v) ∈ Bool`). -/
noncomputable def bFlag {a : Fin 4 → ℕ} {q : ℕ}
    (B : Board 4 a q) (i : Fin 4) (v : Fin q) : Bool := by
  classical
  exact decide ((0 : Fin 4) ∈ B.NSet i v)

/-- Position state `0=I, 1=S, 2=L, 3=X` of peg `p` at a singly-typed row `v ∈ V_i^*`. -/
noncomputable def typedState {a : Fin 4 → ℕ} {q : ℕ}
    (B : Board 4 a q) (i : Fin 4) (v : Fin q) (p : Fin 4) : Fin 4 := by
  classical
  exact
    if (B.colorClass p (B v p)).card = 2 then
      if B.IsTyped i (dblPartner B p v) then 0
      else if B.IsCenter (dblPartner B p v) then 1
      else 3
    else 2

/-- Partner's `b`-bit `b(v_p)` on peg `p`. -/
noncomputable def typedPartnerB {a : Fin 4 → ℕ} {q : ℕ}
    (B : Board 4 a q) (i : Fin 4) (v : Fin q) (p : Fin 4) : Bool :=
  bFlag B i (dblPartner B p v)

/-- Spoke grade `g ∈ {0, 1, 2}` for a spoke `(p, i)` landing at `v ∈ V_i^*`. -/
noncomputable def spokeGrade {a : Fin 4 → ℕ} {q : ℕ}
    (B : Board 4 a q) (p i : Fin 4) (v : Fin q) : Fin 3 := by
  classical
  exact
    if p ≠ 0 ∧ i ≠ 0 ∧ p ≠ i ∧ thirdPeriph p i ∈ B.NSet i v then
      if bFlag B i (dblPartner B (thirdPeriph p i) v) then 2 else 1
    else 0

/-- Target `t p : Fin 5` of peg `p` at a center `z ∈ T`:
`i < 4` (`i ≠ p`) = spoke `p → i`; `p` = neutral doubleton `N`; `4` = large class `L`. -/
noncomputable def centerTarget {a : Fin 4 → ℕ} {q : ℕ}
    (B : Board 4 a q) (z : Fin q) (p : Fin 4) : Fin 5 := by
  classical
  exact
    if (B.colorClass p (B z p)).card = 2 then
      if h : ∃ i : Fin 4, B.IsTyped i (dblPartner B p z) then
        ⟨(Classical.choose h).val, Nat.lt_succ_of_lt (Classical.choose h).isLt⟩
      else
        ⟨p.val, Nat.lt_succ_of_lt p.isLt⟩
    else 4

/-- Grade `g p : Fin 3` of peg `p` at a center `z ∈ T`. -/
noncomputable def centerGrade {a : Fin 4 → ℕ} {q : ℕ}
    (B : Board 4 a q) (z : Fin q) (p : Fin 4) : Fin 3 :=
  if isCenterPeriphSpoke p (centerTarget B z p) then
    spokeGrade B p (centerHead (centerTarget B z p)) (dblPartner B p z)
  else 0

/-! ## Structural lemmas relating board predicates to encoded profiles -/

private theorem typedState_eq_zero_iff {a : Fin 4 → ℕ} {q : ℕ}
    {B : Board 4 a q} {i : Fin 4} {v : Fin q} (hv : B.IsTyped i v) (p : Fin 4) :
    typedState B i v p = 0 ↔ p ∈ B.NSet i v := by
  classical
  unfold typedState
  rw [mem_NSet_of_typed hv]
  constructor
  · intro h
    by_cases h2 : (B.colorClass p (B v p)).card = 2
    · simp only [h2, ↓reduceIte] at h
      by_cases hT : B.IsTyped i (dblPartner B p v)
      · exact ⟨dblPartner B p v, dblPartner_edge h2, hT⟩
      · simp only [hT, ↓reduceIte] at h
        split_ifs at h <;> cases h
    · simp only [h2, ↓reduceIte] at h; cases h
  · rintro ⟨w, hed, hw⟩
    have h2 : (B.colorClass p (B v p)).card = 2 := isDoubletonEdge_card_eq_two hed
    have hdw : dblPartner B p v = w := dblPartner_eq_of_edge hed
    simp [h2, hdw, hw]

private theorem typedState_eq_one_iff {a : Fin 4 → ℕ} {q : ℕ}
    {B : Board 4 a q} {i : Fin 4} {v : Fin q} (p : Fin 4) :
    typedState B i v p = 1 ↔
      (B.colorClass p (B v p)).card = 2 ∧ B.IsCenter (dblPartner B p v) := by
  classical
  unfold typedState
  constructor
  · intro h
    by_cases h2 : (B.colorClass p (B v p)).card = 2
    · simp only [h2, ↓reduceIte] at h
      by_cases hT : B.IsTyped i (dblPartner B p v)
      · simp [hT] at h
      · simp only [hT, ↓reduceIte] at h
        by_cases hC : B.IsCenter (dblPartner B p v)
        · exact ⟨h2, hC⟩
        · simp [hC] at h
    · simp [h2] at h
  · rintro ⟨h2, hC⟩
    have hnotT : ¬ B.IsTyped i (dblPartner B p v) := fun hT => isTyped_not_isCenter hT hC
    simp [h2, hnotT, hC]

private theorem typedState_eq_three_iff {a : Fin 4 → ℕ} {q : ℕ}
    {B : Board 4 a q} {i : Fin 4} {v : Fin q} (p : Fin 4) :
    typedState B i v p = 3 ↔ p ∈ excPegs B i v := by
  classical
  unfold typedState excPegs
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h
    by_cases h2 : (B.colorClass p (B v p)).card = 2
    · simp only [h2, ↓reduceIte] at h
      by_cases hT : B.IsTyped i (dblPartner B p v)
      · simp [hT] at h
      · simp only [hT, ↓reduceIte] at h
        by_cases hC : B.IsCenter (dblPartner B p v)
        · simp [hC] at h
        · exact ⟨h2, hT, hC⟩
    · simp [h2] at h
  · rintro ⟨h2, hT, hC⟩
    simp [h2, hT, hC]

private theorem typedCap_eq_cap {a : Fin 4 → ℕ} {q : ℕ}
    {B : Board 4 a q} {i : Fin 4} {v : Fin q} (hv : B.IsTyped i v) (p : Fin 4) :
    typedCap i p (typedState B i v p) = (cap B p v : ℤ) := by
  classical
  unfold typedCap cap
  by_cases hpi : p = i
  · subst hpi
    simp [isTyped_singleton_card hv]
  · have hne1 : (B.colorClass p (B v p)).card ≠ 1 := isTyped_ne_card_ne_one hv hpi
    simp only [beq_iff_eq, hpi, ↓reduceIte, hne1]
    by_cases h2 : (B.colorClass p (B v p)).card = 2
    · have hst_ne2 : typedState B i v p ≠ 2 := by
        unfold typedState
        simp only [h2, ↓reduceIte]
        split_ifs <;> decide
      simp [h2, hst_ne2]
    · have hst_eq2 : typedState B i v p = 2 := by
        unfold typedState; simp [h2]
      simp [h2, hst_eq2]

private theorem typedGrade_eq_spokeGrade {a : Fin 4 → ℕ} {q : ℕ}
    {B : Board 4 a q} {i : Fin 4} {v : Fin q} (hv : B.IsTyped i v)
    {p : Fin 4} (hpi : p ≠ i) :
    typedGrade i (typedState B i v) (typedPartnerB B i v) p = spokeGrade B p i v := by
  classical
  unfold typedGrade spokeGrade typedPartnerB
  by_cases hp0 : p = 0
  · simp [hp0]
  · by_cases hi0 : i = 0
    · simp [hi0]
    · by_cases hmem : thirdPeriph p i ∈ B.NSet i v
      · have h0 : typedState B i v (thirdPeriph p i) = 0 :=
          (typedState_eq_zero_iff hv _).mpr hmem
        simp [hp0, hi0, hpi, hmem, h0]
      · have hne0 : typedState B i v (thirdPeriph p i) ≠ 0 := by
          intro h; exact hmem ((typedState_eq_zero_iff hv _).mp h)
        simp [hp0, hi0, hpi, hmem, hne0]

private theorem centerTarget_spoke_iff {a : Fin 4 → ℕ} {q : ℕ}
    {B : Board 4 a q} {z : Fin q} (hz : B.IsCenter z) (p : Fin 4) :
    isCenterSpoke p (centerTarget B z p) = true ↔
      ∃ i : Fin 4, p ∈ B.NSet i z := by
  classical
  unfold centerTarget isCenterSpoke
  by_cases h2 : (B.colorClass p (B z p)).card = 2
  · simp only [h2, ↓reduceIte]
    by_cases hex : ∃ i : Fin 4, B.IsTyped i (dblPartner B p z)
    · simp only [hex, ↓reduceDIte, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne]
      set i := Classical.choose hex
      have hi : B.IsTyped i (dblPartner B p z) := Classical.choose_spec hex
      have hpi : p ≠ i := isDoubletonEdge_ne_typed (dblPartner_edge h2) hi
      have hval_ne : i.val ≠ p.val := fun h => hpi (Fin.ext h.symm)
      constructor
      · intro _
        refine ⟨i, (mem_NSet_of_center hz p).mpr ⟨dblPartner B p z, dblPartner_edge h2, hi⟩⟩
      · intro _
        exact ⟨i.isLt, hval_ne⟩
    · simp only [hex, ↓reduceDIte, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne]
      constructor
      · rintro ⟨_, hne⟩; exact False.elim (hne rfl)
      · rintro ⟨i, hi⟩
        obtain ⟨w, hed, hw⟩ := (mem_NSet_of_center hz p).mp hi
        have hdw : dblPartner B p z = w := dblPartner_eq_of_edge hed
        exact False.elim (hex ⟨i, hdw ▸ hw⟩)
  · simp only [h2, ↓reduceIte]
    constructor
    · intro h; simp at h
    · rintro ⟨i, hi⟩
      obtain ⟨w, hed, _⟩ := (mem_NSet_of_center hz p).mp hi
      exact False.elim (h2 (isDoubletonEdge_card_eq_two hed))

private theorem centerTarget_head_spec {a : Fin 4 → ℕ} {q : ℕ}
    {B : Board 4 a q} {z : Fin q} (hz : B.IsCenter z) {p : Fin 4}
    (hsp : isCenterSpoke p (centerTarget B z p) = true) :
    (B.colorClass p (B z p)).card = 2 ∧
    B.IsTyped (centerHead (centerTarget B z p)) (dblPartner B p z) ∧
    p ∈ B.NSet (centerHead (centerTarget B z p)) z := by
  classical
  obtain ⟨i, hi⟩ := (centerTarget_spoke_iff hz p).mp hsp
  obtain ⟨w, hed, hw⟩ := (mem_NSet_of_center hz p).mp hi
  have h2 : (B.colorClass p (B z p)).card = 2 := isDoubletonEdge_card_eq_two hed
  have hdw : dblPartner B p z = w := dblPartner_eq_of_edge hed
  have hex : ∃ j : Fin 4, B.IsTyped j (dblPartner B p z) := ⟨i, hdw ▸ hw⟩
  have hct : centerTarget B z p = ⟨(Classical.choose hex).val, Nat.lt_succ_of_lt (Classical.choose hex).isLt⟩ := by
    unfold centerTarget; simp [h2, hex]
  have hch : centerHead (centerTarget B z p) = Classical.choose hex := by
    rw [hct]; unfold centerHead; simp [Fin.eta]
  have htyp : B.IsTyped (centerHead (centerTarget B z p)) (dblPartner B p z) := by
    rw [hch]; exact Classical.choose_spec hex
  refine ⟨h2, htyp, (mem_NSet_of_center hz p).mpr ⟨dblPartner B p z, dblPartner_edge h2, htyp⟩⟩

private theorem centerCap_eq_cap {a : Fin 4 → ℕ} {q : ℕ}
    {B : Board 4 a q} {z : Fin q} (hz : B.IsCenter z) (p : Fin 4) :
    centerCap (centerTarget B z p) = (cap B p z : ℤ) := by
  classical
  have hne1 : (B.colorClass p (B z p)).card ≠ 1 := by
    intro h1
    have hm : p ∈ B.singletonPegs z := (mem_singletonPegs_iff B z p).mpr h1
    rw [hz] at hm; simp at hm
  unfold centerCap centerTarget cap
  simp only [hne1, ↓reduceIte]
  by_cases h2 : (B.colorClass p (B z p)).card = 2
  · simp only [h2, ↓reduceIte]
    by_cases hex : ∃ i : Fin 4, B.IsTyped i (dblPartner B p z)
    · have hne4 : (Classical.choose hex).val ≠ 4 := Nat.ne_of_lt (Classical.choose hex).isLt
      simp [hex, hne4]
    · have hne4 : p.val ≠ 4 := Nat.ne_of_lt p.isLt
      simp [hex, hne4]
  · simp [h2]

private theorem centerTarget_zero_eq_zero_iff {a : Fin 4 → ℕ} {q : ℕ}
    {B : Board 4 a q} {z : Fin q} :
    (centerTarget B z 0).val = 0 ↔
      (B.colorClass 0 (B z 0)).card = 2 ∧ ¬ ∃ i : Fin 4, B.IsTyped i (dblPartner B 0 z) := by
  classical
  unfold centerTarget
  by_cases h2 : (B.colorClass 0 (B z 0)).card = 2
  · simp only [h2, ↓reduceIte]
    by_cases hex : ∃ i : Fin 4, B.IsTyped i (dblPartner B 0 z)
    · simp only [hex, ↓reduceDIte, true_and, not_true_eq_false, iff_false]
      have hi := Classical.choose_spec hex
      have h0ne : (0 : Fin 4) ≠ Classical.choose hex :=
        isDoubletonEdge_ne_typed (dblPartner_edge h2) hi
      intro hval
      exact h0ne (Fin.ext hval.symm)
    · simp [hex]
  · simp [h2]

private theorem centerIsBad_imp_isBadCenter {a : Fin 4 → ℕ} {q : ℕ}
    {B : Board 4 a q} {z : Fin q} (hz : B.IsCenter z)
    (hbad : centerIsBad (centerTarget B z) = true) :
    IsBadCenter B z := by
  unfold centerIsBad at hbad
  rw [Bool.not_eq_true'] at hbad
  by_contra hnot
  have hall : ∀ p r : Fin 4,
      (if isCenterSpoke p (centerTarget B z p) && isCenterSpoke r (centerTarget B z r) then
        let i := centerHead (centerTarget B z p)
        let j := centerHead (centerTarget B z r)
        (p == r) || (p == j) || (i == r) || (i == j)
      else true) = true := by
    intro p r
    by_cases hsp : isCenterSpoke p (centerTarget B z p) = true ∧ isCenterSpoke r (centerTarget B z r) = true
    · simp only [hsp.1, hsp.2, Bool.and_self, ↓reduceIte]
      have hp := (centerTarget_head_spec hz hsp.1).2.2
      have hr := (centerTarget_head_spec hz hsp.2).2.2
      have hndisj : ¬ Disjoint ({p, centerHead (centerTarget B z p)} : Finset (Fin 4))
          {r, centerHead (centerTarget B z r)} := fun hd =>
        hnot ⟨hz, p, centerHead (centerTarget B z p), r, centerHead (centerTarget B z r), hp, hr, hd⟩
      rw [Finset.not_disjoint_iff] at hndisj
      rcases hndisj with ⟨u, hu1, hu2⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu1 hu2
      rcases hu1 with h1 | h1 <;> rcases hu2 with h2 | h2 <;>
        simp [h1.symm.trans h2]
    · have hf : (isCenterSpoke p (centerTarget B z p) && isCenterSpoke r (centerTarget B z r)) = false := by
        cases h1 : isCenterSpoke p (centerTarget B z p) <;>
          cases h2 : isCenterSpoke r (centerTarget B z r) <;> simp_all
      simp [hf]
  have toAllFin : ∀ {n : ℕ} (f : Fin n → Bool), (∀ x, f x = true) → allFin n f = true := by
    intro n
    induction n with
    | zero => intro _ _; rfl
    | succ m ih =>
      intro f hf
      simp only [allFin, Bool.and_eq_true]
      exact ⟨hf _, ih _ (fun x => hf _)⟩
  have htrue := toAllFin _ (fun p => toAllFin _ (fun r => hall p r))
  rw [htrue] at hbad
  cases hbad

private theorem centerGrade_eq_spokeGrade {a : Fin 4 → ℕ} {q : ℕ}
    {B : Board 4 a q} {z : Fin q} {p : Fin 4}
    (hsp : isCenterSpoke p (centerTarget B z p) = true) :
    centerGrade B z p = spokeGrade B p (centerHead (centerTarget B z p)) (dblPartner B p z) := by
  unfold centerGrade
  by_cases hps : isCenterPeriphSpoke p (centerTarget B z p) = true
  · simp [hps]
  · simp only [hps, Bool.false_eq_true, ↓reduceIte]
    unfold isCenterSpoke at hsp
    unfold isCenterPeriphSpoke at hps
    simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hsp
    have h0 : p = 0 ∨ centerHead (centerTarget B z p) = 0 := by
      by_contra h
      push Not at h
      have hne0 : (centerTarget B z p).val ≠ 0 := by
        intro hv
        apply h.2
        unfold centerHead
        simp only [hsp.1, ↓reduceDIte]
        exact Fin.ext hv
      have htrue : ((p != 0) && decide ((centerTarget B z p).val < 4) &&
          ((centerTarget B z p).val != 0) && ((centerTarget B z p).val != p.val)) = true := by
        simp [h.1, hsp.1, hne0, hsp.2]
      exact hps htrue
    unfold spokeGrade
    rcases h0 with hp0 | hi0
    · simp [hp0]
    · simp [hi0]

/-! ## Section 4.1: The Six-Edge Exchange Lemma (`eq:cross`) -/

/-- Helper: build a HammingVertex from 4 distinct peg assignments. -/
private def mkVertex4D {a : Fin 4 → ℕ}
    {p0 p1 p2 p3 : Fin 4}
    (c0 : Fin (a p0)) (c1 : Fin (a p1)) (c2 : Fin (a p2)) (c3 : Fin (a p3))
    (hcov : ∀ q : Fin 4, q = p0 ∨ q = p1 ∨ q = p2 ∨ q = p3) : HammingVertex 4 a :=
  fun q =>
    if h0 : q = p0 then h0 ▸ c0
    else if h1 : q = p1 then h1 ▸ c1
    else if h2 : q = p2 then h2 ▸ c2
    else
      have h3 : q = p3 := by
        rcases hcov q with h | h | h | h
        · exact False.elim (h0 h)
        · exact False.elim (h1 h)
        · exact False.elim (h2 h)
        · exact h
      h3 ▸ c3

private theorem mkVertex4D_0 {a : Fin 4 → ℕ} {p0 p1 p2 p3 : Fin 4}
    (c0 : Fin (a p0)) (c1 : Fin (a p1)) (c2 : Fin (a p2)) (c3 : Fin (a p3))
    (hcov : ∀ q : Fin 4, q = p0 ∨ q = p1 ∨ q = p2 ∨ q = p3) :
    mkVertex4D c0 c1 c2 c3 hcov p0 = c0 := by simp [mkVertex4D]

private theorem mkVertex4D_1 {a : Fin 4 → ℕ} {p0 p1 p2 p3 : Fin 4} (h01 : p0 ≠ p1)
    (c0 : Fin (a p0)) (c1 : Fin (a p1)) (c2 : Fin (a p2)) (c3 : Fin (a p3))
    (hcov : ∀ q : Fin 4, q = p0 ∨ q = p1 ∨ q = p2 ∨ q = p3) :
    mkVertex4D c0 c1 c2 c3 hcov p1 = c1 := by simp [mkVertex4D, h01.symm]

private theorem mkVertex4D_2 {a : Fin 4 → ℕ} {p0 p1 p2 p3 : Fin 4} (h02 : p0 ≠ p2) (h12 : p1 ≠ p2)
    (c0 : Fin (a p0)) (c1 : Fin (a p1)) (c2 : Fin (a p2)) (c3 : Fin (a p3))
    (hcov : ∀ q : Fin 4, q = p0 ∨ q = p1 ∨ q = p2 ∨ q = p3) :
    mkVertex4D c0 c1 c2 c3 hcov p2 = c2 := by simp [mkVertex4D, h02.symm, h12.symm]

private theorem mkVertex4D_3 {a : Fin 4 → ℕ} {p0 p1 p2 p3 : Fin 4}
    (h03 : p0 ≠ p3) (h13 : p1 ≠ p3) (h23 : p2 ≠ p3)
    (c0 : Fin (a p0)) (c1 : Fin (a p1)) (c2 : Fin (a p2)) (c3 : Fin (a p3))
    (hcov : ∀ q : Fin 4, q = p0 ∨ q = p1 ∨ q = p2 ∨ q = p3) :
    mkVertex4D c0 c1 c2 c3 hcov p3 = c3 := by simp [mkVertex4D, h03.symm, h13.symm, h23.symm]

private theorem periph_triple_cover (p i : Fin 4) (hp0 : p ≠ 0) (hi0 : i ≠ 0) (hpi : p ≠ i) :
    ∀ q : Fin 4, q = i ∨ q = thirdPeriph p i ∨ q = 0 ∨ q = p := by
  revert p i hp0 hi0 hpi; decide

private theorem periph_triple_cover_R (r j : Fin 4) (hr0 : r ≠ 0) (hj0 : j ≠ 0) (hrj : r ≠ j) :
    ∀ q : Fin 4, q = 0 ∨ q = thirdPeriph r j ∨ q = r ∨ q = j := by
  revert r j hr0 hj0 hrj; decide

/-- **Six-Edge Exchange (`eq:cross`)**: Two centers `z, z' ∈ T` joined by a `0`-doubleton cannot
have a grade-2 spoke `p → i` at `z` and a positive-grade spoke `r → j` at `z'` with `thirdPeriph r j = p`. -/
theorem paired_centers_masks_disjoint {a : Fin 4 → ℕ} {q : ℕ}
    (B : Board 4 a q) (hB : B.Resolves)
    {z z' : Fin q} (hz : B.IsCenter z) (hz' : B.IsCenter z')
    (hed0 : B.IsDoubletonEdge 0 z z') :
    masksDisjoint (centerG2Mask (centerTarget B z) (centerGrade B z))
                  (centerPCMask (centerTarget B z') (centerGrade B z')) = true := by
  rw [masksDisjoint_eq_true_iff]
  intro k ⟨hG2, hPC⟩
  -- Unpack peripheral peg p ∈ {1, 2, 3} from k ∈ {0, 1, 2}
  have hunpackG2 :
      ∃ p : Fin 4, p.val = k.val + 1 ∧
        isCenterPeriphSpoke p (centerTarget B z p) = true ∧ centerGrade B z p = 2 := by
    unfold centerG2Mask at hG2
    obtain ⟨hb0, hb1, hb2⟩ := bitAt_mkMask3
      (isCenterPeriphSpoke 1 (centerTarget B z 1) && centerGrade B z 1 == 2)
      (isCenterPeriphSpoke 2 (centerTarget B z 2) && centerGrade B z 2 == 2)
      (isCenterPeriphSpoke 3 (centerTarget B z 3) && centerGrade B z 3 == 2)
    fin_cases k <;> dsimp only at hG2 ⊢
    · have h' : bitAt (mkMask3 _ _ _) 0 = true := hG2
      rw [hb0, Bool.and_eq_true, beq_iff_eq] at h'; exact ⟨1, rfl, h'.1, h'.2⟩
    · have h' : bitAt (mkMask3 _ _ _) 1 = true := hG2
      rw [hb1, Bool.and_eq_true, beq_iff_eq] at h'; exact ⟨2, rfl, h'.1, h'.2⟩
    · have h' : bitAt (mkMask3 _ _ _) 2 = true := hG2
      rw [hb2, Bool.and_eq_true, beq_iff_eq] at h'; exact ⟨3, rfl, h'.1, h'.2⟩
  obtain ⟨p, hpk, hps_p, hg2_p⟩ := hunpackG2
  have hunpackPC :
      ∃ r : Fin 4, r ≠ 0 ∧
        isCenterPeriphSpoke r (centerTarget B z' r) = true ∧
        centerGrade B z' r ≠ 0 ∧
        thirdPeriph r (centerHead (centerTarget B z' r)) = p := by
    unfold centerPCMask at hPC
    obtain ⟨hb0, hb1, hb2⟩ := bitAt_mkMask3
      (hasPCBit 1 (centerTarget B z') (centerGrade B z'))
      (hasPCBit 2 (centerTarget B z') (centerGrade B z'))
      (hasPCBit 3 (centerTarget B z') (centerGrade B z'))
    have hbit : hasPCBit p (centerTarget B z') (centerGrade B z') = true := by
      fin_cases k <;> dsimp only at hPC hpk
      · have hp1 : p = 1 := Fin.ext hpk; rw [hp1]
        have h' : bitAt (mkMask3 _ _ _) 0 = true := hPC; rwa [hb0] at h'
      · have hp2 : p = 2 := Fin.ext hpk; rw [hp2]
        have h' : bitAt (mkMask3 _ _ _) 1 = true := hPC; rwa [hb1] at h'
      · have hp3 : p = 3 := Fin.ext hpk; rw [hp3]
        have h' : bitAt (mkMask3 _ _ _) 2 = true := hPC; rwa [hb2] at h'
    unfold hasPCBit at hbit
    simp only [Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hbit
    rcases hbit with (⟨⟨h1, h2⟩, h3⟩ | ⟨⟨h1, h2⟩, h3⟩) | ⟨⟨h1, h2⟩, h3⟩
    · exact ⟨1, by decide, h1, h2, h3⟩
    · exact ⟨2, by decide, h1, h2, h3⟩
    · exact ⟨3, by decide, h1, h2, h3⟩
  obtain ⟨r, hr0, hps_r, hgr_ne0, hthird_eq⟩ := hunpackPC
  -- Extract left walk r0 -0- r1 -c- r2 -p- z
  have hsp_p : isCenterSpoke p (centerTarget B z p) = true := by
    unfold isCenterPeriphSpoke at hps_p; unfold isCenterSpoke
    simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hps_p ⊢
    exact ⟨hps_p.1.1.2, hps_p.2⟩
  set i := centerHead (centerTarget B z p) with hi_def
  set r2 := dblPartner B p z
  obtain ⟨hcard_pz, hr2_typ, _⟩ := centerTarget_head_spec hz hsp_p
  have hed3 : B.IsDoubletonEdge p r2 z := (dblPartner_edge hcard_pz).symm
  have hp0 : p ≠ 0 := by intro h; rw [h] at hpk; simp at hpk
  have hpi : p ≠ i := isDoubletonEdge_ne_typed hed3.symm hr2_typ
  have hi0 : i ≠ 0 := by
    unfold isCenterPeriphSpoke at hps_p
    simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hps_p
    intro h
    apply hps_p.1.2
    have hv := congrArg Fin.val h
    rw [hi_def] at hv
    unfold centerHead at hv
    simpa [hps_p.1.1.2] using hv
  set c := thirdPeriph p i with hc_def
  obtain ⟨hc0, hcp, hci⟩ := thirdPeriph_spec p i hp0 hi0 hpi
  have hg2_spoke : spokeGrade B p i r2 = 2 := by
    rw [← centerGrade_eq_spokeGrade hsp_p]; exact hg2_p
  have hc_in_N : c ∈ B.NSet i r2 ∧ bFlag B i (dblPartner B c r2) = true := by
    unfold spokeGrade at hg2_spoke
    rw [← hc_def] at hg2_spoke
    by_cases hmem : c ∈ B.NSet i r2
    · simp only [hp0, hi0, hpi, hmem, ne_eq, not_false_eq_true, and_self, ↓reduceIte] at hg2_spoke
      by_cases hb : bFlag B i (dblPartner B c r2) = true
      · exact ⟨hmem, hb⟩
      · simp [hb] at hg2_spoke
    · simp [hmem] at hg2_spoke
  obtain ⟨r1, hed2_rev, hr1_typ⟩ := (mem_NSet_of_typed hr2_typ c).mp hc_in_N.1
  have hr1_eq : dblPartner B c r2 = r1 := dblPartner_eq_of_edge hed2_rev
  have hed2 : B.IsDoubletonEdge c r1 r2 := hed2_rev.symm
  have h0_in_N : (0 : Fin 4) ∈ B.NSet i r1 := by
    have hb := hc_in_N.2
    rw [hr1_eq] at hb
    unfold bFlag at hb
    exact of_decide_eq_true hb
  obtain ⟨r0, hed1_rev, hr0_typ⟩ := (mem_NSet_of_typed hr1_typ 0).mp h0_in_N
  have hed1 : B.IsDoubletonEdge 0 r0 r1 := hed1_rev.symm
  -- Extract right walk z' -r- r5 -p- r6
  have hsp_r : isCenterSpoke r (centerTarget B z' r) = true := by
    unfold isCenterPeriphSpoke at hps_r; unfold isCenterSpoke
    simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hps_r ⊢
    exact ⟨hps_r.1.1.2, hps_r.2⟩
  set j := centerHead (centerTarget B z' r) with hj_def
  set r5 := dblPartner B r z'
  obtain ⟨hcard_rz', hr5_typ, _⟩ := centerTarget_head_spec hz' hsp_r
  have hed5 : B.IsDoubletonEdge r z' r5 := dblPartner_edge hcard_rz'
  have hrj : r ≠ j := isDoubletonEdge_ne_typed hed5 hr5_typ
  have hj0 : j ≠ 0 := by
    unfold isCenterPeriphSpoke at hps_r
    simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hps_r
    intro h
    apply hps_r.1.2
    have hv := congrArg Fin.val h
    rw [hj_def] at hv
    unfold centerHead at hv
    simpa [hps_r.1.1.2] using hv
  have hgr_spoke : spokeGrade B r j r5 ≠ 0 := by
    rw [← centerGrade_eq_spokeGrade hsp_r]; exact hgr_ne0
  have hp_in_Nr5 : p ∈ B.NSet j r5 := by
    unfold spokeGrade at hgr_spoke
    by_cases hcond : r ≠ 0 ∧ j ≠ 0 ∧ r ≠ j ∧ thirdPeriph r j ∈ B.NSet j r5
    · exact hthird_eq ▸ hcond.2.2.2
    · simp [hcond] at hgr_spoke
  obtain ⟨r6, hed6, hr6_typ⟩ := (mem_NSet_of_typed hr5_typ p).mp hp_in_Nr5
  -- Build the two colliding secrets x (on i, c, 0, p) and y (on 0, p, r, j)
  obtain ⟨hp0', hpr, hpj⟩ := hthird_eq ▸ thirdPeriph_spec r j hr0 hj0 hrj
  have hcovL := periph_triple_cover p i hp0 hi0 hpi
  have hcovR : ∀ q' : Fin 4, q' = 0 ∨ q' = p ∨ q' = r ∨ q' = j :=
    hthird_eq ▸ periph_triple_cover_R r j hr0 hj0 hrj
  let x := mkVertex4D (B r0 i) (B r1 c) (B z 0) (B r5 p) hcovL
  let y := mkVertex4D (B r0 0) (B r2 p) (B z' r) (B r6 j) hcovR
  have hxy : x = y := by
    apply hB
    intro w
    have hZ : (B.agreements x w : ℤ) = (B.agreements y w : ℤ) := by
      rw [B.agreements_eq_sum_colorInd, B.agreements_eq_sum_colorInd]
      rw [sum_fin4_distinct _ hci.symm hi0 hpi.symm hc0 hcp hp0.symm,
          sum_fin4_distinct _ hp0.symm hr0.symm hj0.symm hpr hpj hrj]
      simp only [x, y,
        mkVertex4D_0, mkVertex4D_1 hci.symm, mkVertex4D_2 hi0 hc0, mkVertex4D_3 hpi.symm hcp hp0.symm,
        mkVertex4D_1 hp0.symm, mkVertex4D_2 hr0.symm hpr, mkVertex4D_3 hj0.symm hpj hrj]
      rw [colorInd_of_singleton (isTyped_singleton_card hr0_typ),
          colorInd_of_doubleton hed2, colorInd_of_doubleton hed0, colorInd_of_doubleton hed6,
          colorInd_of_doubleton hed1, colorInd_of_doubleton hed3, colorInd_of_doubleton hed5,
          colorInd_of_singleton (isTyped_singleton_card hr6_typ)]
      ring
    exact Int.ofNat.inj hZ
  have hcol0 : B z 0 = B r0 0 := by
    have h0 := congrFun hxy 0
    simpa [x, y, mkVertex4D_0, mkVertex4D_2 hi0 hc0] using h0
  have hz_mem : z ∈ ({r0, r1} : Finset (Fin q)) := by
    rw [← hed1.2, ← hcol0]
    exact mem_colorClass_self B 0 z
  rcases Finset.mem_insert.mp hz_mem with rfl | h1
  · exact isTyped_not_isCenter hr0_typ hz
  · exact isTyped_not_isCenter hr1_typ (Finset.mem_singleton.mp h1 ▸ hz)

/-! ## Cancellation lemmas (internal corrections, spokes, paired centers) -/

/-- Internal edge corrections `F_{p,i} * (b(v) - b(v_p))` telescope to `0` over `V_i^*`. -/
private theorem sum_internal_corrections_eq_zero {a : Fin 4 → ℕ} {q : ℕ}
    (B : Board 4 a q) (c : Cert) (i : Fin 4) :
    ∑ v ∈ typedRows B i,
      (∑ p : Fin 4,
        if p != 0 && i != 0 && p != i && typedState B i v p == 0 then
          c.corr p i * ((if (0 : Fin 4) != i && typedState B i v 0 == 0 then (1 : ℤ) else 0) -
            if typedPartnerB B i v p then 1 else 0)
        else 0) = 0 := by
  classical
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero ?_
  intro p _
  by_cases hcond : p ≠ 0 ∧ i ≠ 0 ∧ p ≠ i
  · rcases hcond with ⟨hp0, hi0, hpi⟩
    let S : Finset (Fin q) := (typedRows B i).filter (fun v => p ∈ B.NSet i v)
    have hrew :
        (∑ v ∈ typedRows B i,
          if p != 0 && i != 0 && p != i && typedState B i v p == 0 then
            c.corr p i * ((if (0 : Fin 4) != i && typedState B i v 0 == 0 then (1 : ℤ) else 0) -
              if typedPartnerB B i v p then 1 else 0)
          else 0) =
        ∑ v ∈ S, c.corr p i * ((if bFlag B i v then (1 : ℤ) else 0) -
          (if bFlag B i (dblPartner B p v) then 1 else 0)) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl ?_
      intro v hv
      have hvt : B.IsTyped i v := (Finset.mem_filter.mp hv).2
      have h0_eq : ((0 : Fin 4) != i && typedState B i v 0 == 0) = bFlag B i v := by
        unfold bFlag
        by_cases h0 : (0 : Fin 4) ∈ B.NSet i v
        · have hs0 : typedState B i v 0 = 0 := (typedState_eq_zero_iff hvt 0).mpr h0
          simp [hi0.symm, h0, hs0]
        · have hs0 : typedState B i v 0 ≠ 0 := fun h => h0 ((typedState_eq_zero_iff hvt 0).mp h)
          simp [hi0.symm, h0, hs0]
      by_cases hpmem : p ∈ B.NSet i v
      · have hsp : typedState B i v p = 0 := (typedState_eq_zero_iff hvt p).mpr hpmem
        have hcondB : (p != 0 && i != 0 && p != i && typedState B i v p == 0) = true := by
          simp [hp0, hi0, hpi, hsp]
        simp only [hcondB, hpmem, ↓reduceIte, h0_eq, typedPartnerB]
        rfl
      · have hsp : typedState B i v p ≠ 0 := fun h => hpmem ((typedState_eq_zero_iff hvt p).mp h)
        simp [hp0, hi0, hpi, hpmem, hsp]
    rw [hrew, ← Finset.mul_sum, Finset.sum_sub_distrib]
    have hbij :
        ∑ v ∈ S, (if bFlag B i (dblPartner B p v) = true then (1 : ℤ) else 0) =
        ∑ v ∈ S, (if bFlag B i v = true then (1 : ℤ) else 0) := by
      refine Finset.sum_bij (fun v _ => dblPartner B p v) ?_ ?_ ?_ ?_
      · intro v hv
        simp only [S, Finset.mem_filter] at hv ⊢
        have hvt : B.IsTyped i v := (Finset.mem_filter.mp hv.1).2
        obtain ⟨w, hed, hw⟩ := (mem_NSet_of_typed hvt p).mp hv.2
        have hdw : dblPartner B p v = w := dblPartner_eq_of_edge hed
        rw [hdw]
        refine ⟨by simp [typedRows, hw], (mem_NSet_of_typed hw p).mpr ⟨v, hed.symm, hvt⟩⟩
      · intro v₁ hv₁ v₂ hv₂ heq
        simp only [S, Finset.mem_filter] at hv₁ hv₂
        have hv₁t : B.IsTyped i v₁ := (Finset.mem_filter.mp hv₁.1).2
        have hv₂t : B.IsTyped i v₂ := (Finset.mem_filter.mp hv₂.1).2
        obtain ⟨w₁, hed₁, _⟩ := (mem_NSet_of_typed hv₁t p).mp hv₁.2
        obtain ⟨w₂, hed₂, _⟩ := (mem_NSet_of_typed hv₂t p).mp hv₂.2
        have h2₁ := isDoubletonEdge_card_eq_two hed₁
        have h2₂ := isDoubletonEdge_card_eq_two hed₂
        rw [← dblPartner_invol h2₁, ← dblPartner_invol h2₂, heq]
      · intro w hw
        simp only [S, Finset.mem_filter] at hw
        have hwt : B.IsTyped i w := (Finset.mem_filter.mp hw.1).2
        obtain ⟨v, hed, hv⟩ := (mem_NSet_of_typed hwt p).mp hw.2
        refine ⟨v, ?_, dblPartner_eq_of_edge hed.symm⟩
        simp only [S, Finset.mem_filter]
        exact ⟨by simp [typedRows, hv], (mem_NSet_of_typed hv p).mpr ⟨w, hed.symm, hwt⟩⟩
      · intro _ _; rfl
    rw [hbij, sub_self, mul_zero]
  · refine Finset.sum_eq_zero ?_
    intro v _
    have hf : (p != 0 && i != 0 && p != i && typedState B i v p == 0) = false := by
      by_cases h1 : p = 0 <;> by_cases h2 : i = 0 <;> by_cases h3 : p = i <;> simp_all
    simp [hf]

/-- Spoke payments at typed rows equal spoke payments at centers (1-to-1 correspondence via `dblPartner`). -/
private theorem sum_spokes_typed_eq_center {a : Fin 4 → ℕ} {q : ℕ}
    (B : Board 4 a q) (c : Cert) :
    (∑ i : Fin 4, ∑ v ∈ typedRows B i,
      ∑ p : Fin 4,
        if p != i && typedState B i v p == 1 then
          c.spoke p i (typedGrade i (typedState B i v) (typedPartnerB B i v) p)
        else 0) =
    (∑ z ∈ centerRows B,
      ∑ p : Fin 4,
        if isCenterSpoke p (centerTarget B z p) then
          c.spoke p (centerHead (centerTarget B z p)) (centerGrade B z p)
        else 0) := by
  classical
  -- Move `∑ p : Fin 4` outside on both sides!
  have hL' :
      (∑ i : Fin 4, ∑ v ∈ typedRows B i,
        ∑ p : Fin 4,
          if p != i && typedState B i v p == 1 then
            c.spoke p i (typedGrade i (typedState B i v) (typedPartnerB B i v) p)
          else 0) =
      ∑ p : Fin 4, ∑ i : Fin 4, ∑ v ∈ typedRows B i,
        if p != i && typedState B i v p == 1 then
          c.spoke p i (spokeGrade B p i v)
        else 0 := by
    have hstep1 : ∀ i : Fin 4,
        (∑ v ∈ typedRows B i, ∑ p : Fin 4,
          if p != i && typedState B i v p == 1 then
            c.spoke p i (typedGrade i (typedState B i v) (typedPartnerB B i v) p)
          else 0) =
        ∑ p : Fin 4, ∑ v ∈ typedRows B i,
          if p != i && typedState B i v p == 1 then
            c.spoke p i (spokeGrade B p i v)
          else 0 := by
      intro i
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun v hv => ?_
      have hvt : B.IsTyped i v := (Finset.mem_filter.mp hv).2
      by_cases hpi : p = i
      · have hf : (p != i && typedState B i v p == 1) = false := by simp [hpi]
        simp only [hf, Bool.false_eq_true, ↓reduceIte]
      · have hpiB : (p != i) = true := bne_iff_ne.mpr hpi
        simp only [hpiB, Bool.true_and]
        split_ifs
        · rw [typedGrade_eq_spokeGrade hvt hpi]
        · rfl
    simp_rw [hstep1]
    exact Finset.sum_comm
  rw [hL']
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro p _
  -- For fixed p : Fin 4, match typed rows with a p-spoke to centers with a p-spoke via dblPartner B p!
  let TV : Finset (Fin q) :=
    Finset.univ.filter (fun v =>
      (∃ i : Fin 4, B.IsTyped i v) ∧
      (B.colorClass p (B v p)).card = 2 ∧
      B.IsCenter (dblPartner B p v))
  let TC : Finset (Fin q) :=
    (centerRows B).filter (fun z => isCenterSpoke p (centerTarget B z p) = true)
  have hLHS_p :
      (∑ i : Fin 4, ∑ v ∈ typedRows B i,
        if p != i && typedState B i v p == 1 then c.spoke p i (spokeGrade B p i v) else 0) =
      ∑ v ∈ TV,
        c.spoke p (centerHead (centerTarget B (dblPartner B p v) p))
          (spokeGrade B p (centerHead (centerTarget B (dblPartner B p v) p)) v) := by
    have hinner : ∀ i : Fin 4,
        (∑ v ∈ typedRows B i,
          if p != i && typedState B i v p == 1 then c.spoke p i (spokeGrade B p i v) else 0) =
        ∑ v ∈ TV.filter (fun v => B.IsTyped i v),
          c.spoke p (centerHead (centerTarget B (dblPartner B p v) p))
            (spokeGrade B p (centerHead (centerTarget B (dblPartner B p v) p)) v) := by
      intro i
      rw [typedRows, Finset.sum_filter, Finset.sum_filter]
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl ?_
      intro v _
      by_cases hvt : B.IsTyped i v
      · by_cases hsp : (B.colorClass p (B v p)).card = 2 ∧ B.IsCenter (dblPartner B p v)
        · have hpi : p ≠ i := isDoubletonEdge_ne_typed (dblPartner_edge hsp.1).symm hvt
          have hst1 : typedState B i v p = 1 := (typedState_eq_one_iff p).mpr hsp
          have hz_sp : isCenterSpoke p (centerTarget B (dblPartner B p v) p) = true := by
            rw [centerTarget_spoke_iff hsp.2]
            exact ⟨i, (mem_NSet_of_center hsp.2 p).mpr ⟨v, (dblPartner_edge hsp.1).symm, hvt⟩⟩
          have hhead_typ := (centerTarget_head_spec hsp.2 hz_sp).2.1
          rw [dblPartner_invol hsp.1] at hhead_typ
          have hhead_eq : centerHead (centerTarget B (dblPartner B p v) p) = i :=
            isTyped_unique hhead_typ hvt
          have hexT : ∃ j : Fin 4, B.IsTyped j v := ⟨i, hvt⟩
          simp [hvt, hexT, hsp.1, hsp.2, hpi, hst1, hhead_eq]
        · have hnot1 : typedState B i v p ≠ 1 := by
            intro h1; exact hsp ((typedState_eq_one_iff p).mp h1)
          have hnotTV : ¬ ((∃ j : Fin 4, B.IsTyped j v) ∧ (B.colorClass p (B v p)).card = 2 ∧
              B.IsCenter (dblPartner B p v)) := fun h => hsp ⟨h.2.1, h.2.2⟩
          simp [hvt, hnot1, hnotTV]
      · simp [hvt]
    simp_rw [hinner]
    have hbi : TV = Finset.univ.biUnion (fun i : Fin 4 => TV.filter (fun v => B.IsTyped i v)) := by
      ext v
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
      constructor
      · intro hv
        have hv' := hv
        simp only [TV, Finset.mem_filter, Finset.mem_univ, true_and] at hv'
        obtain ⟨i, hi⟩ := hv'.1
        exact ⟨i, hv, hi⟩
      · rintro ⟨_, hv, _⟩; exact hv
    have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin 4)))
        (fun i => TV.filter (fun v => B.IsTyped i v)) := by
      intro i _ j _ hij
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro v h1 h2
      simp only [Finset.mem_filter] at h1 h2
      exact hij (isTyped_unique h1.2 h2.2)
    rw [← Finset.sum_biUnion hdisj, ← hbi]
  have hRHS_p :
      (∑ z ∈ centerRows B,
        if isCenterSpoke p (centerTarget B z p) = true then
          c.spoke p (centerHead (centerTarget B z p)) (centerGrade B z p)
        else 0) =
      ∑ z ∈ TC, c.spoke p (centerHead (centerTarget B z p)) (centerGrade B z p) := by
    rw [Finset.sum_filter]
  rw [hLHS_p, hRHS_p]
  refine Finset.sum_bij (fun v _ => dblPartner B p v) ?_ ?_ ?_ ?_
  · intro v hv
    simp only [TV, Finset.mem_filter, Finset.mem_univ, true_and] at hv
    rcases hv with ⟨⟨i, hi⟩, h2, hC⟩
    simp only [TC, centerRows, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨hC, (centerTarget_spoke_iff hC p).mpr ?_⟩
    exact ⟨i, (mem_NSet_of_center hC p).mpr ⟨v, (dblPartner_edge h2).symm, hi⟩⟩
  · intro v₁ hv₁ v₂ hv₂ heq
    simp only [TV, Finset.mem_filter, Finset.mem_univ, true_and] at hv₁ hv₂
    rw [← dblPartner_invol hv₁.2.1, ← dblPartner_invol hv₂.2.1, heq]
  · intro z hz
    simp only [TC, centerRows, Finset.mem_filter, Finset.mem_univ, true_and] at hz
    obtain ⟨hC, hsp⟩ := hz
    obtain ⟨h2, htyp, _⟩ := centerTarget_head_spec hC hsp
    refine ⟨dblPartner B p z, ?_, dblPartner_invol h2⟩
    simp only [TV, Finset.mem_filter, Finset.mem_univ, true_and]
    have h2' : (B.colorClass p (B (dblPartner B p z) p)).card = 2 :=
      isDoubletonEdge_card_eq_two (dblPartner_edge h2).symm
    exact ⟨⟨_, htyp⟩, h2', by rw [dblPartner_invol h2]; exact hC⟩
  · intro v hv
    simp only [TV, Finset.mem_filter, Finset.mem_univ, true_and] at hv
    rcases hv with ⟨⟨i, hi⟩, h2, hC⟩
    have hsp : isCenterSpoke p (centerTarget B (dblPartner B p v) p) = true :=
      (centerTarget_spoke_iff hC p).mpr ⟨i, (mem_NSet_of_center hC p).mpr ⟨v, (dblPartner_edge h2).symm, hi⟩⟩
    rw [centerGrade_eq_spokeGrade hsp, dblPartner_invol h2]

/-! ## Unified Discharging Theorems (Repeatable and `M ≤ 3`) -/

/-- Master per-row discharging inequality for any valid certificate `c` on any resolving board `B`
obeying `c.owner`. -/
private theorem discharging_core_bound {c : Cert} (hvalid : CertValid c)
    {a : Fin 4 → ℕ} {q : ℕ} (B : Board 4 a q) (ha : ∀ i, 1 ≤ a i) (hB : B.Resolves)
    (hob : BoardObeysOwner B c.owner) :
    (∑ p : Fin 4, 6 * c.scale * c.weight p * (a p : ℤ)) - c.denom * (q : ℤ) ≤
      (∑ p : Fin 4, if missingPeg B p = true then 6 * c.scale * c.weight p else 0) +
      (∑ i : Fin 4, ∑ v ∈ typedRows B i, ((excPegs B i v).card : ℤ) * c.alpha i) +
      c.beta * (((centerRows B).filter (fun z =>
        (centerTarget B z 0).val ≠ 0 ∧ centerIsBad (centerTarget B z) = true)).card : ℤ) +
      ∑ r ∈ multiRows B,
        ((∑ p : Fin 4, if p ∈ B.singletonPegs r then 6 * c.scale * c.weight p
                       else 3 * c.scale * c.weight p) -
          c.denom + (if (0 : Fin 4) ∉ B.singletonPegs r then c.neutralZero else 0)) := by
  classical
  -- Step 1: Eq. (score) in ℤ
  have hscore_sum :
      (∑ p : Fin 4, 6 * c.scale * c.weight p * (a p : ℤ)) - c.denom * (q : ℤ) ≤
        (∑ p : Fin 4, if missingPeg B p = true then 6 * c.scale * c.weight p else 0) +
        ∑ r : Fin q, c.score (fun p => (cap B p r : ℤ)) := by
    have hpeg : ∀ p : Fin 4,
        6 * c.scale * c.weight p * (a p : ℤ) -
          (if missingPeg B p = true then 6 * c.scale * c.weight p else 0) ≤
        c.scale * c.weight p * ∑ r : Fin q, (cap B p r : ℤ) := by
      intro p
      have h6 := six_mul_sub_missing_le_sum_cap B ha hB p
      have hsw : 0 ≤ c.scale * c.weight p :=
        mul_nonneg (le_of_lt hvalid.scale_pos) (hvalid.weight_nonneg p)
      have hmul := mul_le_mul_of_nonneg_left h6 hsw
      split_ifs at hmul ⊢ <;> linarith
    have hsum := Finset.sum_le_sum (fun p (_ : p ∈ (Finset.univ : Finset (Fin 4))) => hpeg p)
    rw [Finset.sum_sub_distrib] at hsum
    have hswap :
        ∑ p : Fin 4, c.scale * c.weight p * ∑ r : Fin q, (cap B p r : ℤ) =
          ∑ r : Fin q, c.scale * ∑ p : Fin 4, c.weight p * (cap B p r : ℤ) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun p _ => by ring
    rw [hswap] at hsum
    have hsub :
        ∑ r : Fin q, c.score (fun p => (cap B p r : ℤ)) =
          (∑ r : Fin q, c.scale * ∑ p : Fin 4, c.weight p * (cap B p r : ℤ)) -
          c.denom * (q : ℤ) := by
      unfold Cert.score Cert.denom
      simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      ring
    linarith
  -- Step 2: Partition ∑ r, score(r) into typedRows + centerRows + multiRows
  rw [sum_rows_partition B (fun r => c.score (fun p => (cap B p r : ℤ)))] at hscore_sum
  -- Step 3: Bound typed rows using CertValid.typed_bound + internal correction telescoping
  have htyped_bound :
      ∑ i : Fin 4, ∑ v ∈ typedRows B i, c.score (fun p => (cap B p v : ℤ)) ≤
        (∑ i : Fin 4, ∑ v ∈ typedRows B i, ((excPegs B i v).card : ℤ) * c.alpha i) +
        (∑ i : Fin 4, ∑ v ∈ typedRows B i, ∑ p : Fin 4,
          if p != i && typedState B i v p == 1 then
            c.spoke p i (typedGrade i (typedState B i v) (typedPartnerB B i v) p)
          else 0) := by
    have hper_i : ∀ i : Fin 4,
        ∑ v ∈ typedRows B i, c.score (fun p => (cap B p v : ℤ)) ≤
          (∑ v ∈ typedRows B i, ((excPegs B i v).card : ℤ) * c.alpha i) +
          (∑ v ∈ typedRows B i, ∑ p : Fin 4,
            if p != i && typedState B i v p == 1 then
              c.spoke p i (typedGrade i (typedState B i v) (typedPartnerB B i v) p)
            else 0) := by
      intro i
      have hpoint : ∀ v ∈ typedRows B i,
          c.score (fun p => (cap B p v : ℤ)) ≤
            ((excPegs B i v).card : ℤ) * c.alpha i +
            (∑ p : Fin 4,
              if p != i && typedState B i v p == 1 then
                c.spoke p i (typedGrade i (typedState B i v) (typedPartnerB B i v) p)
              else 0) +
            (∑ p : Fin 4,
              if p != 0 && i != 0 && p != i && typedState B i v p == 0 then
                c.corr p i * ((if (0 : Fin 4) != i && typedState B i v 0 == 0 then (1 : ℤ) else 0) -
                  if typedPartnerB B i v p then 1 else 0)
              else 0) := by
        intro v hv
        have hvt : B.IsTyped i v := (Finset.mem_filter.mp hv).2
        have htb := hvalid.typed_bound i (typedState B i v) (typedPartnerB B i v) (by
          intro p r _ _ hpr hsp hsr
          exact hob i p r v hpr ((typedState_eq_zero_iff hvt p).mp hsp)
            ((typedState_eq_zero_iff hvt r).mp hsr))
        rw [← Cert.score4_eq, ← typedCap_eq_cap hvt 0, ← typedCap_eq_cap hvt 1,
            ← typedCap_eq_cap hvt 2, ← typedCap_eq_cap hvt 3]
        -- Match typedRHS with the Finset sums
        have hkX : ((excPegs B i v).card : ℤ) =
            (if (0 : Fin 4) != i && typedState B i v 0 == 3 then (1 : ℤ) else 0) +
            (if (1 : Fin 4) != i && typedState B i v 1 == 3 then (1 : ℤ) else 0) +
            (if (2 : Fin 4) != i && typedState B i v 2 == 3 then (1 : ℤ) else 0) +
            (if (3 : Fin 4) != i && typedState B i v 3 == 3 then (1 : ℤ) else 0) := by
          have hcard : ((excPegs B i v).card : ℤ) =
              ∑ p : Fin 4, if p ∈ excPegs B i v then (1 : ℤ) else 0 := by
            rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
              mul_one]
            congr 2; ext p; simp
          rw [hcard, Fin.sum_univ_four]
          have hp_iff : ∀ p : Fin 4, (p ∈ excPegs B i v) ↔ (p != i && typedState B i v p == 3) = true := by
            intro p
            rw [← typedState_eq_three_iff (B := B) (i := i) (v := v) p]
            simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq]
            constructor
            · intro h3
              refine ⟨?_, h3⟩
              intro hpi; subst hpi
              have hmem := (typedState_eq_three_iff p).mp h3
              simp only [excPegs, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
              have h1 := isTyped_singleton_card hvt
              omega
            · exact And.right
          simp only [hp_iff]
        rw [Fin.sum_univ_four, Fin.sum_univ_four]
        unfold typedRHS at htb
        dsimp only at htb
        rw [hkX]
        exact htb
      have hsum_i := Finset.sum_le_sum hpoint
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
          sum_internal_corrections_eq_zero B c i, add_zero] at hsum_i
      exact hsum_i
    have hsum_all := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin 4))) => hper_i i)
    rw [Finset.sum_add_distrib] at hsum_all
    exact hsum_all
  -- Step 4: Bound centers + spoke payments using CertValid.center_bound & paired_centers_masks_disjoint
  let adj : Fin q → ℤ := fun z => centerAdjusted c (centerTarget B z) (centerGrade B z)
  have hadj_eq :
      (∑ z ∈ centerRows B, c.score (fun p => (cap B p z : ℤ))) +
      (∑ z ∈ centerRows B, ∑ p : Fin 4,
        if isCenterSpoke p (centerTarget B z p) then
          c.spoke p (centerHead (centerTarget B z p)) (centerGrade B z p)
        else 0) =
      ∑ z ∈ centerRows B, adj z := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro z hz
    have hzc : B.IsCenter z := (Finset.mem_filter.mp hz).2
    unfold adj centerAdjusted
    rw [← Cert.score4_eq, centerCap_eq_cap hzc 0, centerCap_eq_cap hzc 1,
        centerCap_eq_cap hzc 2, centerCap_eq_cap hzc 3, Fin.sum_univ_four]
    ring
  have hcenter_one : ∀ z ∈ centerRows B,
      if (centerTarget B z 0).val = 0 then
        adj z ≤ c.neutralZero ∧
        adj z ≤ c.capTable (centerG2Mask (centerTarget B z) (centerGrade B z))
                           (centerPCMask (centerTarget B z) (centerGrade B z))
      else if centerIsBad (centerTarget B z) = true then
        adj z ≤ c.beta
      else
        adj z ≤ 0 := by
    intro z hz
    have hzc : B.IsCenter z := (Finset.mem_filter.mp hz).2
    exact hvalid.center_bound (centerTarget B z) (centerGrade B z)
      (by unfold centerGrade isCenterPeriphSpoke; simp)
      (fun p hps => by unfold centerGrade; simp [hps])
      (fun p r hpr hsp hsr hhead => by
        have hp := (centerTarget_head_spec hzc hsp).2.2
        have hr := (centerTarget_head_spec hzc hsr).2.2
        rw [← hhead] at hr
        exact hob (centerHead (centerTarget B z p)) p r z hpr hp hr)
  -- Partition centerRows B into: T_pair (0-partner in T), T_mult (0-partner in M_*), T_nonneut (t0 ≠ 0)
  let T_pair : Finset (Fin q) :=
    (centerRows B).filter (fun z => (centerTarget B z 0).val = 0 ∧ B.IsCenter (dblPartner B 0 z))
  let T_mult : Finset (Fin q) :=
    (centerRows B).filter (fun z => (centerTarget B z 0).val = 0 ∧ B.IsMulti (dblPartner B 0 z))
  let T_nonneut : Finset (Fin q) :=
    (centerRows B).filter (fun z => (centerTarget B z 0).val ≠ 0)
  have hT_part : centerRows B = T_pair ∪ T_mult ∪ T_nonneut := by
    ext z
    simp only [T_pair, T_mult, T_nonneut, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hz
      by_cases h0 : (centerTarget B z 0).val = 0
      · have ⟨_, hnotT⟩ := centerTarget_zero_eq_zero_iff.mp h0
        rcases row_trichotomy B (dblPartner B 0 z) with ⟨i, hi⟩ | hC | hM
        · exact False.elim (hnotT ⟨i, hi⟩)
        · exact Or.inl (Or.inl ⟨hz, h0, hC⟩)
        · exact Or.inl (Or.inr ⟨hz, h0, hM⟩)
      · exact Or.inr ⟨hz, h0⟩
    · rintro ((⟨hz, _⟩ | ⟨hz, _⟩) | ⟨hz, _⟩) <;> exact hz
  have hT_d1 : Disjoint T_pair T_mult := by
    rw [Finset.disjoint_left]
    intro z h1 h2
    simp only [T_pair, T_mult, Finset.mem_filter] at h1 h2
    exact isCenter_not_isMulti h1.2.2 h2.2.2
  have hT_d2 : Disjoint (T_pair ∪ T_mult) T_nonneut := by
    rw [Finset.disjoint_left]
    intro z h1 h2
    simp only [T_pair, T_mult, T_nonneut, Finset.mem_union, Finset.mem_filter] at h1 h2
    rcases h1 with ⟨_, h0, _⟩ | ⟨_, h0, _⟩ <;> exact h2.2 h0
  -- Bound ∑ T_pair adj ≤ 0 via involution dblPartner B 0 and paired_centers_masks_disjoint!
  have hT_pair_le : ∑ z ∈ T_pair, adj z ≤ 0 := by
    have hbij : ∑ z ∈ T_pair, adj (dblPartner B 0 z) = ∑ z ∈ T_pair, adj z := by
      refine Finset.sum_bij (fun z _ => dblPartner B 0 z) ?_ ?_ ?_ ?_
      · intro z hz
        simp only [T_pair, Finset.mem_filter] at hz ⊢
        have hzc : B.IsCenter z := (Finset.mem_filter.mp hz.1).2
        have ⟨h2, _⟩ := centerTarget_zero_eq_zero_iff.mp hz.2.1
        have h2' : (B.colorClass 0 (B (dblPartner B 0 z) 0)).card = 2 :=
          isDoubletonEdge_card_eq_two (dblPartner_edge h2).symm
        have hnotT' : ¬ ∃ i : Fin 4, B.IsTyped i (dblPartner B 0 (dblPartner B 0 z)) := by
          rw [dblPartner_invol h2]
          rintro ⟨i, hi⟩
          exact isTyped_not_isCenter hi hzc
        refine ⟨by simp [centerRows, hz.2.2],
          centerTarget_zero_eq_zero_iff.mpr ⟨h2', hnotT'⟩,
          by rw [dblPartner_invol h2]; exact hzc⟩
      · intro z₁ h1 z₂ h2 heq
        simp only [T_pair, Finset.mem_filter] at h1 h2
        have h2₁ := (centerTarget_zero_eq_zero_iff.mp h1.2.1).1
        have h2₂ := (centerTarget_zero_eq_zero_iff.mp h2.2.1).1
        rw [← dblPartner_invol h2₁, ← dblPartner_invol h2₂, heq]
      · intro w hw
        simp only [T_pair, Finset.mem_filter] at hw
        have hwc : B.IsCenter w := (Finset.mem_filter.mp hw.1).2
        have ⟨h2, _⟩ := centerTarget_zero_eq_zero_iff.mp hw.2.1
        have h2' : (B.colorClass 0 (B (dblPartner B 0 w) 0)).card = 2 :=
          isDoubletonEdge_card_eq_two (dblPartner_edge h2).symm
        have hnotT' : ¬ ∃ i : Fin 4, B.IsTyped i (dblPartner B 0 (dblPartner B 0 w)) := by
          rw [dblPartner_invol h2]
          rintro ⟨i, hi⟩
          exact isTyped_not_isCenter hi hwc
        refine ⟨dblPartner B 0 w, ?_, dblPartner_invol h2⟩
        simp only [T_pair, Finset.mem_filter]
        exact ⟨by simp [centerRows, hw.2.2],
          centerTarget_zero_eq_zero_iff.mpr ⟨h2', hnotT'⟩,
          by rw [dblPartner_invol h2]; exact hwc⟩
      · intro _ _; rfl
    have h2sum : 2 * ∑ z ∈ T_pair, adj z = ∑ z ∈ T_pair, (adj z + adj (dblPartner B 0 z)) := by
      rw [Finset.sum_add_distrib, hbij]; ring
    have hpair_le0 : ∑ z ∈ T_pair, (adj z + adj (dblPartner B 0 z)) ≤ 0 := by
      refine Finset.sum_nonpos ?_
      intro z hz
      simp only [T_pair, Finset.mem_filter] at hz
      have hzc : B.IsCenter z := (Finset.mem_filter.mp hz.1).2
      have hwc : B.IsCenter (dblPartner B 0 z) := hz.2.2
      have ⟨h2, _⟩ := centerTarget_zero_eq_zero_iff.mp hz.2.1
      have hed0 : B.IsDoubletonEdge 0 z (dblPartner B 0 z) := dblPartner_edge h2
      have h2' : (B.colorClass 0 (B (dblPartner B 0 z) 0)).card = 2 :=
        isDoubletonEdge_card_eq_two hed0.symm
      have hw0 : (centerTarget B (dblPartner B 0 z) 0).val = 0 := by
        rw [centerTarget_zero_eq_zero_iff]
        refine ⟨h2', ?_⟩
        rw [dblPartner_invol h2]
        rintro ⟨i, hi⟩; exact isTyped_not_isCenter hi hzc
      have hz_cap := (by simpa [hz.2.1] using hcenter_one z hz.1 : _ ∧ _).2
      have hw_mem : dblPartner B 0 z ∈ centerRows B := by simp [centerRows, hwc]
      have hw_cap := (by simpa [hw0] using hcenter_one (dblPartner B 0 z) hw_mem : _ ∧ _).2
      have hdisj1 := paired_centers_masks_disjoint B hB hzc hwc hed0
      have hdisj2 := paired_centers_masks_disjoint B hB hwc hzc hed0.symm
      have hpb := hvalid.pair_bound _ _ _ _ hdisj1 hdisj2
      linarith
    linarith
  -- Bound ∑ T_mult adj ≤ c.neutralZero * (multiRowsNo0 B).card
  have hT_mult_le : ∑ z ∈ T_mult, adj z ≤
      ∑ r ∈ multiRows B, if (0 : Fin 4) ∉ B.singletonPegs r then c.neutralZero else 0 := by
    have hle1 : ∑ z ∈ T_mult, adj z ≤ (T_mult.card : ℤ) * c.neutralZero := by
      have hpt : ∀ z ∈ T_mult, adj z ≤ c.neutralZero := by
        intro z hz
        simp only [T_mult, Finset.mem_filter] at hz
        exact (by simpa [hz.2.1] using hcenter_one z hz.1 : _ ∧ _).1
      calc
        ∑ z ∈ T_mult, adj z ≤ ∑ _z ∈ T_mult, c.neutralZero := Finset.sum_le_sum hpt
        _ = (T_mult.card : ℤ) * c.neutralZero := by rw [Finset.sum_const, nsmul_eq_mul]
    have hcard_le : T_mult.card ≤ (multiRowsNo0 B).card := by
      refine Finset.card_le_card_of_injOn (fun z => dblPartner B 0 z) ?_ ?_
      · intro z hz
        have hz' : z ∈ T_mult := hz
        simp only [T_mult, Finset.mem_filter] at hz'
        have ⟨h2, _⟩ := centerTarget_zero_eq_zero_iff.mp hz'.2.1
        have h2' : (B.colorClass 0 (B (dblPartner B 0 z) 0)).card = 2 :=
          isDoubletonEdge_card_eq_two (dblPartner_edge h2).symm
        rw [Finset.mem_coe]
        simp only [multiRowsNo0, Finset.mem_filter, Finset.mem_univ, true_and, mem_singletonPegs_iff]
        exact ⟨hz'.2.2, by omega⟩
      · intro z₁ h1 z₂ h2 heq
        have h1' : z₁ ∈ T_mult := h1
        have h2' : z₂ ∈ T_mult := h2
        dsimp only at heq
        simp only [T_mult, Finset.mem_filter] at h1' h2'
        have h2₁ := (centerTarget_zero_eq_zero_iff.mp h1'.2.1).1
        have h2₂ := (centerTarget_zero_eq_zero_iff.mp h2'.2.1).1
        rw [← dblPartner_invol h2₁, ← dblPartner_invol h2₂, heq]
    have hrhs :
        (∑ r ∈ multiRows B, if (0 : Fin 4) ∉ B.singletonPegs r then c.neutralZero else 0) =
        ((multiRowsNo0 B).card : ℤ) * c.neutralZero := by
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
      congr 3
      ext r
      simp [multiRows, multiRowsNo0]
    rw [hrhs]
    exact hle1.trans (mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr hcard_le) hvalid.neutralZero_nonneg)
  -- Bound ∑ T_nonneut adj ≤ c.beta * (T_bad).card
  let T_bad : Finset (Fin q) :=
    (centerRows B).filter (fun z => (centerTarget B z 0).val ≠ 0 ∧ centerIsBad (centerTarget B z) = true)
  have hT_nonneut_le : ∑ z ∈ T_nonneut, adj z ≤ c.beta * (T_bad.card : ℤ) := by
    have hpt : ∀ z ∈ T_nonneut, adj z ≤ if centerIsBad (centerTarget B z) = true then c.beta else 0 := by
      intro z hz
      simp only [T_nonneut, Finset.mem_filter] at hz
      have h1 := hcenter_one z hz.1
      simp only [hz.2, ↓reduceIte] at h1
      by_cases hbad : centerIsBad (centerTarget B z) = true
      · simp only [hbad, ↓reduceIte] at h1 ⊢; exact h1
      · simp only [hbad] at h1 ⊢; exact h1
    calc
      ∑ z ∈ T_nonneut, adj z
          ≤ ∑ z ∈ T_nonneut, if centerIsBad (centerTarget B z) = true then c.beta else 0 :=
        Finset.sum_le_sum hpt
      _ = c.beta * (T_bad.card : ℤ) := by
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
          mul_comm]
        congr 3
        ext z
        simp only [T_nonneut, T_bad, Finset.mem_filter, and_assoc]
  have hcenter_tot :
      ∑ z ∈ centerRows B, adj z ≤
        c.beta * (T_bad.card : ℤ) +
        ∑ r ∈ multiRows B, if (0 : Fin 4) ∉ B.singletonPegs r then c.neutralZero else 0 := by
    rw [hT_part, Finset.sum_union hT_d2, Finset.sum_union hT_d1]
    linarith
  -- Step 5: Bound multi-rows score(r) ≤ (∑_{p ∈ S} 6ρW_p + ∑_{p ∉ S} 3ρW_p) - denom
  have hmulti_score :
      ∑ r ∈ multiRows B, c.score (fun p => (cap B p r : ℤ)) ≤
        ∑ r ∈ multiRows B,
          ((∑ p : Fin 4, if p ∈ B.singletonPegs r then 6 * c.scale * c.weight p
                         else 3 * c.scale * c.weight p) - c.denom) := by
    refine Finset.sum_le_sum ?_
    intro r _
    unfold Cert.score Cert.denom
    have hpt : ∀ p : Fin 4,
        c.scale * (c.weight p * (cap B p r : ℤ)) ≤
          if p ∈ B.singletonPegs r then 6 * c.scale * c.weight p else 3 * c.scale * c.weight p := by
      intro p
      have hsw : 0 ≤ c.scale * c.weight p :=
        mul_nonneg (le_of_lt hvalid.scale_pos) (hvalid.weight_nonneg p)
      by_cases hp : p ∈ B.singletonPegs r
      · simp only [hp, ↓reduceIte]
        have h1 : (B.colorClass p (B r p)).card = 1 := (mem_singletonPegs_iff B r p).mp hp
        have hc6 : cap B p r = 6 := by simp [cap, h1]
        rw [hc6]; push_cast; linarith
      · simp only [hp, ↓reduceIte]
        have hne1 : (B.colorClass p (B r p)).card ≠ 1 := fun h1 =>
          hp ((mem_singletonPegs_iff B r p).mpr h1)
        have hle3 : (cap B p r : ℤ) ≤ 3 := Int.ofNat_le.mpr (cap_le_three_of_ne_one B p r hne1)
        have hmul := mul_le_mul_of_nonneg_left hle3 hsw
        linarith
    have hsum := Finset.sum_le_sum (fun p (_ : p ∈ (Finset.univ : Finset (Fin 4))) => hpt p)
    rw [mul_sub, Finset.mul_sum]
    linarith
  -- Step 6: Combine all pieces (spoke payments cancel!)
  have hspokes := sum_spokes_typed_eq_center B c
  have hmulti_comb :
      (∑ r ∈ multiRows B,
        ((∑ p : Fin 4, if p ∈ B.singletonPegs r then 6 * c.scale * c.weight p
                       else 3 * c.scale * c.weight p) - c.denom)) +
      (∑ r ∈ multiRows B, if (0 : Fin 4) ∉ B.singletonPegs r then c.neutralZero else 0) =
      ∑ r ∈ multiRows B,
        ((∑ p : Fin 4, if p ∈ B.singletonPegs r then 6 * c.scale * c.weight p
                       else 3 * c.scale * c.weight p) -
          c.denom + (if (0 : Fin 4) ∉ B.singletonPegs r then c.neutralZero else 0)) := by
    rw [← Finset.sum_add_distrib]
  linarith

/-- **Repeatable Discharging Lower Bound**: on a repeatable board obeying `c.owner`,
`∑_p 6 ρ W_p a_p ≤ d_0 q` with zero defect. -/
theorem discharging_repeatable_lower (hc : CoreContract) {c : Cert} (hvalid : CertValid c)
    {a : Fin 4 → ℕ} {q : ℕ} (B : Board 4 a q) (ha : ∀ i, 1 ≤ a i)
    (hrep : B.IsRepeatable) (hob : BoardObeysOwner B c.owner) :
    (∑ p : Fin 4, 6 * c.scale * c.weight p * (a p : ℤ)) ≤ c.denom * (q : ℤ) := by
  have hcore := discharging_core_bound hvalid B ha hrep.1 hob
  obtain ⟨hnomulti, _, hinternal, hnoBad⟩ := hc.local_repeatable_structure B hrep
  have hfull := hrep.fullPalette
  have hmiss0 : (∑ p : Fin 4, if missingPeg B p = true then 6 * c.scale * c.weight p else 0) = 0 := by
    refine Finset.sum_eq_zero fun p _ => ?_
    have hf : missingPeg B p = false := (missingPeg_eq_false_iff B p).mpr (hfull p)
    simp [hf]
  have hmulti0 : multiRows B = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro r hr
    have hrm : B.IsMulti r := by classical exact (Finset.mem_filter.mp hr).2
    exact hnomulti r hrm
  have hexc0 : (∑ i : Fin 4, ∑ v ∈ typedRows B i, ((excPegs B i v).card : ℤ) * c.alpha i) = 0 := by
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun v hv => ?_
    have hvt : B.IsTyped i v := by classical exact (Finset.mem_filter.mp hv).2
    have hemp : excPegs B i v = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro p hp
      have hp' : (B.colorClass p (B v p)).card = 2 ∧
          ¬ B.IsTyped i (dblPartner B p v) ∧ ¬ B.IsCenter (dblPartner B p v) := by
        classical exact (Finset.mem_filter.mp hp).2
      rcases row_trichotomy B (dblPartner B p v) with ⟨j, hj⟩ | hc' | hm
      · have hij := hinternal p i j v (dblPartner B p v) hvt hj (dblPartner_edge hp'.1)
        exact hp'.2.1 (hij ▸ hj)
      · exact hp'.2.2 hc'
      · exact hnomulti _ hm
    simp [hemp]
  have hbad0 :
      (centerRows B).filter (fun z =>
        (centerTarget B z 0).val ≠ 0 ∧ centerIsBad (centerTarget B z) = true) = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro z hz
    simp only [Finset.mem_filter] at hz
    have hzc : B.IsCenter z := by classical exact (Finset.mem_filter.mp hz.1).2
    obtain ⟨_, p, i, r, j, hp, hr, hdisj⟩ := centerIsBad_imp_isBadCenter hzc hz.2.2
    exact hnoBad z hzc p r i j hp hr hdisj
  rw [hmiss0, hexc0, hbad0, hmulti0] at hcore
  simp only [Finset.card_empty, Nat.cast_zero, mul_zero, Finset.sum_empty, add_zero] at hcore
  linarith

/-- **General Discharging Lower Bound (`M ≤ 3`)**: on any resolving board obeying `c.owner`
with at most 3 missing pegs, `(∑_p 6 ρ W_p a_p) - c.maxDefectNum ≤ d_0 q`. -/
theorem discharging_general_lower (hc : CoreContract) {c : Cert} (hvalid : CertValid c)
    {a : Fin 4 → ℕ} {q : ℕ} (B : Board 4 a q) (ha : ∀ i, 1 ≤ a i)
    (hB : B.Resolves) (hM3 : missingCount B ≤ 3) (hob : BoardObeysOwner B c.owner) :
    (∑ p : Fin 4, 6 * c.scale * c.weight p * (a p : ℤ)) - c.maxDefectNum ≤ c.denom * (q : ℤ) := by
  classical
  have hcore := discharging_core_bound hvalid B ha hB hob
  -- 1. Bound exceptional doubletons + bad centers by algebraicBudget
  have hexc := sum_excPegs_le_sig hc B ha hB c.alpha hvalid.alpha_nonneg
  let T_bad := (centerRows B).filter (fun z =>
    (centerTarget B z 0).val ≠ 0 ∧ centerIsBad (centerTarget B z) = true)
  have hpool := sig_and_bad_centers_le_budget hc B ha hB
    (sigPrice c.alpha)
    (fun s => add_nonneg (hvalid.alpha_nonneg _) (hvalid.alpha_nonneg _))
    c.beta hvalid.beta_nonneg T_bad
    (fun z hz => by
      simp only [T_bad, Finset.mem_filter] at hz
      exact centerIsBad_imp_isBadCenter (Finset.mem_filter.mp hz.1).2 hz.2.2)
  -- 2. Bound multi-row contributions using CertValid.multi_bound + bAll + bNo0
  have hmulti_le :
      ∑ r ∈ multiRows B,
        ((∑ p : Fin 4, if p ∈ B.singletonPegs r then 6 * c.scale * c.weight p
                       else 3 * c.scale * c.weight p) -
          c.denom + (if (0 : Fin 4) ∉ B.singletonPegs r then c.neutralZero else 0)) ≤
      c.aAll * (bAll (missingMask B) : ℤ) + c.aNo0 * (bNo0 (missingMask B) : ℤ) := by
    have hpt : ∀ r ∈ multiRows B,
        ((∑ p : Fin 4, if p ∈ B.singletonPegs r then 6 * c.scale * c.weight p
                       else 3 * c.scale * c.weight p) -
          c.denom + (if (0 : Fin 4) ∉ B.singletonPegs r then c.neutralZero else 0)) ≤
        c.aAll * (((B.singletonPegs r).card - 1 : ℕ) : ℤ) +
          (if (0 : Fin 4) ∉ B.singletonPegs r then
            c.aNo0 * (((B.singletonPegs r).card - 1 : ℕ) : ℤ)
           else 0) := by
      intro r hr
      have hrm : 2 ≤ (B.singletonPegs r).card := (Finset.mem_filter.mp hr).2
      exact hvalid.multi_bound (B.singletonPegs r) hrm
    have hsum1 := (Finset.sum_le_sum hpt).trans_eq Finset.sum_add_distrib
    rw [← Finset.mul_sum] at hsum1
    have hno0_eq :
        (∑ r ∈ multiRows B,
          if (0 : Fin 4) ∉ B.singletonPegs r then
            c.aNo0 * (((B.singletonPegs r).card - 1 : ℕ) : ℤ)
          else 0) =
        c.aNo0 * ∑ r ∈ multiRowsNo0 B, (((B.singletonPegs r).card - 1 : ℕ) : ℤ) := by
      rw [← Finset.sum_filter, ← Finset.mul_sum]
      congr 2
      ext r
      simp [multiRows, multiRowsNo0]
    rw [hno0_eq] at hsum1
    have hAcy := hc.bipartite_singleton_forest B ha hB
    have hball : (∑ r ∈ multiRows B, (((B.singletonPegs r).card - 1 : ℕ) : ℤ)) ≤
        (bAll (missingMask B) : ℤ) := by
      exact_mod_cast sum_multi_sub_one_le_bAll B hAcy
    have hbno0 : (∑ r ∈ multiRowsNo0 B, (((B.singletonPegs r).card - 1 : ℕ) : ℤ)) ≤
        (bNo0 (missingMask B) : ℤ) := by
      exact_mod_cast sum_multi_no0_sub_one_le_bNo0 B hAcy
    exact hsum1.trans (add_le_add
      (mul_le_mul_of_nonneg_left hball hvalid.aAll_nonneg)
      (mul_le_mul_of_nonneg_left hbno0 hvalid.aNo0_nonneg))
  -- 3. Combine with CertValid.mask_bound
  have hmask := hvalid.mask_bound (missingMask B) hM3
  have hmiss_eq :
      (∑ p : Fin 4, if missingPeg B p = true then 6 * c.scale * c.weight p else 0) =
      (∑ p : Fin 4, if missingMask B p = true then 6 * c.scale * c.weight p else 0) := rfl
  rw [hmiss_eq] at hcore
  linarith

end Hamming.D4Lower
