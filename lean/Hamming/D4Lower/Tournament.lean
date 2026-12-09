module

public import Hamming.D4Lower.Common
public import Mathlib.GroupTheory.Perm.Fin

@[expose] public section

namespace Hamming.D4Lower

open Hamming.SpecGate Hamming.Contracts

/-! ## Ownership tables on the 6 unordered pairs of `Fin 4` -/

/-- Canonical index in `Fin 6` for an unordered pair of distinct pegs of `Fin 4`:
`0=(0,1), 1=(0,2), 2=(0,3), 3=(1,2), 4=(1,3), 5=(2,3)`. -/
def pairIdx (p r : Fin 4) : Fin 6 :=
  let a := min p r
  let b := max p r
  match a.val, b.val with
  | 0, 1 => 0 | 0, 2 => 1 | 0, 3 => 2
  | 1, 2 => 3 | 1, 3 => 4 | 2, 3 => 5
  | _, _ => 0

/-- First peg of pair `k : Fin 6` (`pairA k < pairB k`). -/
def pairA : Fin 6 → Fin 4
  | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 0 | ⟨2, _⟩ => 0
  | ⟨3, _⟩ => 1 | ⟨4, _⟩ => 1 | ⟨5, _⟩ => 2

/-- Second peg of pair `k : Fin 6`. -/
def pairB : Fin 6 → Fin 4
  | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 2 | ⟨2, _⟩ => 3
  | ⟨3, _⟩ => 2 | ⟨4, _⟩ => 3 | ⟨5, _⟩ => 3

/-- Smaller complementary peg of pair `k : Fin 6`. -/
def compLo : Fin 6 → Fin 4
  | ⟨0, _⟩ => 2 | ⟨1, _⟩ => 1 | ⟨2, _⟩ => 1
  | ⟨3, _⟩ => 0 | ⟨4, _⟩ => 0 | ⟨5, _⟩ => 0

/-- Larger complementary peg of pair `k : Fin 6`. -/
def compHi : Fin 6 → Fin 4
  | ⟨0, _⟩ => 3 | ⟨1, _⟩ => 3 | ⟨2, _⟩ => 2
  | ⟨3, _⟩ => 3 | ⟨4, _⟩ => 2 | ⟨5, _⟩ => 1

/-- Canonical transitive owner `(2, 1, 1, 0, 0, 0)` (source on peg `0`, `1 > 2 > 3`). -/
def transitiveOwner : Fin 6 → Fin 4
  | ⟨0, _⟩ => 2 | ⟨1, _⟩ => 1 | ⟨2, _⟩ => 1
  | ⟨3, _⟩ => 0 | ⟨4, _⟩ => 0 | ⟨5, _⟩ => 0

/-- Canonical cyclic owner `(3, 1, 2, 0, 0, 0)` (source on peg `0`, 3-cycle `1 → 3 → 2 → 1`). -/
def cyclicOwner : Fin 6 → Fin 4
  | ⟨0, _⟩ => 3 | ⟨1, _⟩ => 1 | ⟨2, _⟩ => 2
  | ⟨3, _⟩ => 0 | ⟨4, _⟩ => 0 | ⟨5, _⟩ => 0

/-- Peripheral 3-cycle `1 ↦ 2 ↦ 3 ↦ 1` fixing `0`. -/
def permRot1 : Equiv.Perm (Fin 4) where
  toFun | 0 => 0 | 1 => 2 | 2 => 3 | 3 => 1
  invFun | 0 => 0 | 1 => 3 | 2 => 1 | 3 => 2
  left_inv x := by fin_cases x <;> rfl
  right_inv x := by fin_cases x <;> rfl

/-- Peripheral 3-cycle `1 ↦ 3 ↦ 2 ↦ 1` fixing `0`. -/
def permRot2 : Equiv.Perm (Fin 4) where
  toFun | 0 => 0 | 1 => 3 | 2 => 1 | 3 => 2
  invFun | 0 => 0 | 1 => 2 | 2 => 3 | 3 => 1
  left_inv x := by fin_cases x <;> rfl
  right_inv x := by fin_cases x <;> rfl

theorem pairIdx_comm (p r : Fin 4) : pairIdx p r = pairIdx r p := by
  revert p r; decide

theorem pairIdx_pairAB (k : Fin 6) : pairIdx (pairA k) (pairB k) = k := by
  revert k; decide

theorem pairAB_of_pairIdx (p r : Fin 4) (h : p ≠ r) :
    (pairA (pairIdx p r) = p ∧ pairB (pairIdx p r) = r) ∨
    (pairA (pairIdx p r) = r ∧ pairB (pairIdx p r) = p) := by
  revert p r h; decide

theorem pair_comp_cover (k : Fin 6) (i : Fin 4) :
    i = pairA k ∨ i = pairB k ∨ i = compLo k ∨ i = compHi k := by
  revert k i; decide

theorem pair_ne_AB (k : Fin 6) : pairA k ≠ pairB k := by
  revert k; decide

/-- Pull back an ownership table along a permutation `e : Equiv.Perm (Fin 4)`. -/
def pullOwner (e : Equiv.Perm (Fin 4)) (own : Fin 6 → Fin 4) : Fin 6 → Fin 4 :=
  fun k => e.symm (own (pairIdx (e (pairA k)) (e (pairB k))))

theorem pullOwner_permRot1_cyclic : pullOwner permRot1 cyclicOwner = cyclicOwner := by
  funext k; revert k; decide

theorem pullOwner_permRot2_cyclic : pullOwner permRot2 cyclicOwner = cyclicOwner := by
  funext k; revert k; decide

/-- Construct a concrete ownership table from a 6-bit choice `bits : Fin 6 → Bool`. -/
private def ownerFromBits (bits : Fin 6 → Bool) : Fin 6 → Fin 4 :=
  fun k => if bits k then compHi k else compLo k

/-- Explicit list of all 24 permutations of `Fin 4` as `Fin 4 → Fin 4` tables,
represented via `Equiv.Perm (Fin 4)` from `List` of 4-tuples, for fast pure-kernel checking. -/
private def permFromTuple (a b c d : Fin 4) : Fin 4 → Fin 4
  | 0 => a | 1 => b | 2 => c | 3 => d

private def isBij4 (f : Fin 4 → Fin 4) : Bool :=
  (Finset.univ.image f).card == 4

private def allPermTuples : List (Fin 4 × Fin 4 × Fin 4 × Fin 4) :=
  [(0,1,2,3), (0,1,3,2), (0,2,1,3), (0,2,3,1), (0,3,1,2), (0,3,2,1),
   (1,0,2,3), (1,0,3,2), (1,2,0,3), (1,2,3,0), (1,3,0,2), (1,3,2,0),
   (2,0,1,3), (2,0,3,1), (2,1,0,3), (2,1,3,0), (2,3,0,1), (2,3,1,0),
   (3,0,1,2), (3,0,2,1), (3,1,0,2), (3,1,2,0), (3,2,0,1), (3,2,1,0)]

private def checkPermMatches (own target : Fin 6 → Fin 4) (t : Fin 4 × Fin 4 × Fin 4 × Fin 4) : Bool :=
  let f := permFromTuple t.1 t.2.1 t.2.2.1 t.2.2.2
  (List.finRange 6).all fun k => own (pairIdx (f (pairA k)) (f (pairB k))) == f (target k)

private def isSourceFreeOwner (own : Fin 6 → Fin 4) : Bool :=
  (List.finRange 4).all fun i =>
    (List.finRange 6).any fun k => pairA k != i && pairB k != i && own k != i

private def classifyBits (bits : Fin 6 → Bool) : Bool :=
  let own := ownerFromBits bits
  isSourceFreeOwner own ||
    allPermTuples.any (checkPermMatches own transitiveOwner) ||
    allPermTuples.any (checkPermMatches own cyclicOwner)

private theorem classify_all_64 :
    ∀ b0 b1 b2 b3 b4 b5 : Bool,
      classifyBits (fun k : Fin 6 =>
        match k.val with
        | 0 => b0 | 1 => b1 | 2 => b2 | 3 => b3 | 4 => b4 | _ => b5) = true := by
  decide

private def tupleDistinct (t : Fin 4 × Fin 4 × Fin 4 × Fin 4) : Bool :=
  t.1 != t.2.1 && t.1 != t.2.2.1 && t.1 != t.2.2.2 &&
  t.2.1 != t.2.2.1 && t.2.1 != t.2.2.2 && t.2.2.1 != t.2.2.2

private theorem allPermTuples_distinct : allPermTuples.all tupleDistinct = true := by
  decide

private theorem permTuple_to_equiv (t : Fin 4 × Fin 4 × Fin 4 × Fin 4)
    (ht : t ∈ allPermTuples) :
    ∃ e : Equiv.Perm (Fin 4), ∀ x : Fin 4, e x = permFromTuple t.1 t.2.1 t.2.2.1 t.2.2.2 x := by
  have hd : tupleDistinct t = true := (List.all_eq_true.mp allPermTuples_distinct) t ht
  simp only [tupleDistinct, Bool.and_eq_true, bne_iff_ne] at hd
  rcases hd with ⟨⟨⟨⟨⟨h01, h02⟩, h03⟩, h12⟩, h13⟩, h23⟩
  have hinj : Function.Injective (permFromTuple t.1 t.2.1 t.2.2.1 t.2.2.2) := by
    intro x y hxy
    fin_cases x <;> fin_cases y <;> simp_all [permFromTuple]
  exact ⟨Equiv.ofBijective _ (Finite.injective_iff_bijective.mp hinj), fun _ => rfl⟩

private theorem compLo_ne_compHi (k : Fin 6) : compLo k ≠ compHi k := by
  revert k; decide

/-- Every valid ownership table on `Fin 6` is either source-free, or pulled back by some
permutation `e : Equiv.Perm (Fin 4)` to `transitiveOwner`, or to `cyclicOwner`. -/
theorem classify_owner (own : Fin 6 → Fin 4)
    (hvalid : ∀ k : Fin 6, own k = compLo k ∨ own k = compHi k) :
    (∀ i : Fin 4, ∃ k : Fin 6, pairA k ≠ i ∧ pairB k ≠ i ∧ own k ≠ i) ∨
    (∃ e : Equiv.Perm (Fin 4), pullOwner e own = transitiveOwner) ∨
    (∃ e : Equiv.Perm (Fin 4), pullOwner e own = cyclicOwner) := by
  let bits : Fin 6 → Bool := fun k => decide (own k = compHi k)
  have hown_eq : own = ownerFromBits bits := by
    funext k
    unfold ownerFromBits bits
    rcases hvalid k with h | h
    · simp [h, compLo_ne_compHi]
    · simp [h]
  have hbits_eq :
      bits = fun k : Fin 6 =>
        match k.val with
        | 0 => bits 0 | 1 => bits 1 | 2 => bits 2
        | 3 => bits 3 | 4 => bits 4 | _ => bits 5 := by
    funext k; fin_cases k <;> rfl
  have hcl := classify_all_64 (bits 0) (bits 1) (bits 2) (bits 3) (bits 4) (bits 5)
  rw [← hbits_eq] at hcl
  unfold classifyBits at hcl
  rw [← hown_eq] at hcl
  simp only [Bool.or_eq_true] at hcl
  rcases hcl with (hsf | htr) | hcy
  · left
    intro i
    unfold isSourceFreeOwner at hsf
    simp only [List.all_eq_true, List.mem_finRange, true_implies, List.any_eq_true,
      Bool.and_eq_true, bne_iff_ne] at hsf
    obtain ⟨k, _, ⟨⟨h1, h2⟩, h3⟩⟩ := hsf i
    exact ⟨k, h1, h2, h3⟩
  · right; left
    simp only [List.any_eq_true] at htr
    obtain ⟨t, ht, hmatch⟩ := htr
    obtain ⟨e, he⟩ := permTuple_to_equiv t ht
    refine ⟨e, ?_⟩
    funext k
    unfold checkPermMatches at hmatch
    simp only [List.all_eq_true, List.mem_finRange, true_implies, beq_iff_eq] at hmatch
    have hk := hmatch k
    simp only [← he] at hk
    unfold pullOwner
    exact e.symm_apply_eq.mpr hk
  · right; right
    simp only [List.any_eq_true] at hcy
    obtain ⟨t, ht, hmatch⟩ := hcy
    obtain ⟨e, he⟩ := permTuple_to_equiv t ht
    refine ⟨e, ?_⟩
    funext k
    unfold checkPermMatches at hmatch
    simp only [List.all_eq_true, List.mem_finRange, true_implies, beq_iff_eq] at hmatch
    have hk := hmatch k
    simp only [← he] at hk
    unfold pullOwner
    exact e.symm_apply_eq.mpr hk

/-! ## Extracting the ownership table from a resolving board & permutation transport -/

/-- A 4-factor board obeys ownership table `own` if every pair `{p, r}` witnessing `N_i(z)`
has `own (pairIdx p r) = i`. -/
def BoardObeysOwner {a : Fin 4 → ℕ} {q : ℕ} (B : Board 4 a q) (own : Fin 6 → Fin 4) : Prop :=
  ∀ (i p r : Fin 4) (z : Fin q), p ≠ r → p ∈ B.NSet i z → r ∈ B.NSet i z → own (pairIdx p r) = i

/-- Ownership table extracted from a resolving board `B`. -/
noncomputable def boardOwner {a : Fin 4 → ℕ} {q : ℕ} (B : Board 4 a q) : Fin 6 → Fin 4 := by
  classical
  exact fun k =>
    if h : ∃ i : Fin 4, ∃ z : Fin q, pairA k ∈ B.NSet i z ∧ pairB k ∈ B.NSet i z then
      Classical.choose h
    else
      compLo k

theorem boardOwner_valid {a : Fin 4 → ℕ} {q : ℕ} (B : Board 4 a q) (k : Fin 6) :
    boardOwner B k = compLo k ∨ boardOwner B k = compHi k := by
  classical
  unfold boardOwner
  by_cases h : ∃ i : Fin 4, ∃ z : Fin q, pairA k ∈ B.NSet i z ∧ pairB k ∈ B.NSet i z
  · simp only [h, ↓reduceDIte]
    obtain ⟨z, hA, hB⟩ := Classical.choose_spec h
    set i := Classical.choose h
    have h1 : pairA k ≠ i := mem_NSet_ne hA
    have h2 : pairB k ≠ i := mem_NSet_ne hB
    rcases pair_comp_cover k i with hA' | hB' | hlo | hhi
    · exact False.elim (h1 hA'.symm)
    · exact False.elim (h2 hB'.symm)
    · exact Or.inl hlo
    · exact Or.inr hhi
  · simp [h]

theorem boardOwner_obeys (hc : CoreContract) {a : Fin 4 → ℕ} {q : ℕ}
    (B : Board 4 a q) (ha : ∀ i, 1 ≤ a i) (hB : B.Resolves) :
    BoardObeysOwner B (boardOwner B) := by
  classical
  intro i p r z hpr hp hr
  set k := pairIdx p r
  have hex : ∃ i' : Fin 4, ∃ z' : Fin q, pairA k ∈ B.NSet i' z' ∧ pairB k ∈ B.NSet i' z' := by
    rcases pairAB_of_pairIdx p r hpr with ⟨hA, hB'⟩ | ⟨hA, hB'⟩
    · exact ⟨i, z, hA ▸ hp, hB' ▸ hr⟩
    · exact ⟨i, z, hA ▸ hr, hB' ▸ hp⟩
  unfold boardOwner
  simp only [hex, ↓reduceDIte]
  set i₀ := Classical.choose hex
  obtain ⟨z', hA', hB'⟩ := Classical.choose_spec hex
  have hA'' : pairA (pairIdx p r) ∈ B.NSet i₀ z' := hA'
  have hB'' : pairB (pairIdx p r) ∈ B.NSet i₀ z' := hB'
  rcases pairAB_of_pairIdx p r hpr with ⟨hA, hB2⟩ | ⟨hA, hB2⟩
  · rw [hA] at hA''; rw [hB2] at hB''
    exact hc.local_pair_owner_unique B ha hB hpr hA'' hB'' hp hr
  · rw [hA] at hA''; rw [hB2] at hB''
    exact hc.local_pair_owner_unique B ha hB hpr hB'' hA'' hp hr

/-! ## Permutation invariance of color classes, doubletons, row types, and `NSet` -/

theorem colorClass_permutePegs {d : ℕ} {a : Fin d → ℕ} {q : ℕ}
    (B : Board d a q) (e : Equiv.Perm (Fin d)) (p : Fin d) (c : Fin (a (e p))) :
    (B.permutePegs e).colorClass p c = B.colorClass (e p) c :=
  rfl

theorem isDoubletonEdge_permutePegs {d : ℕ} {a : Fin d → ℕ} {q : ℕ}
    (B : Board d a q) (e : Equiv.Perm (Fin d)) (p : Fin d) (x y : Fin q) :
    (B.permutePegs e).IsDoubletonEdge p x y ↔ B.IsDoubletonEdge (e p) x y := by
  simp only [Board.IsDoubletonEdge, Board.permutePegs, colorClass_permutePegs]

theorem mem_singletonPegs_permutePegs {d : ℕ} {a : Fin d → ℕ} {q : ℕ}
    (B : Board d a q) (e : Equiv.Perm (Fin d)) (r : Fin q) (p : Fin d) :
    p ∈ (B.permutePegs e).singletonPegs r ↔ e p ∈ B.singletonPegs r := by
  simp only [mem_singletonPegs_iff, Board.permutePegs, colorClass_permutePegs]

theorem isTyped_permutePegs {d : ℕ} {a : Fin d → ℕ} {q : ℕ}
    (B : Board d a q) (e : Equiv.Perm (Fin d)) (i : Fin d) (r : Fin q) :
    (B.permutePegs e).IsTyped i r ↔ B.IsTyped (e i) r := by
  unfold Board.IsTyped
  constructor
  · intro h
    ext p
    have hp := congrArg (fun S => e.symm p ∈ S) h
    simp only [mem_singletonPegs_permutePegs, Equiv.apply_symm_apply, Finset.mem_singleton] at hp
    simpa [Equiv.symm_apply_eq] using hp
  · intro h
    ext p
    have hp := congrArg (fun S => e p ∈ S) h
    simp only [← mem_singletonPegs_permutePegs, Finset.mem_singleton] at hp
    simpa [e.injective.eq_iff] using hp

theorem isCenter_permutePegs {d : ℕ} {a : Fin d → ℕ} {q : ℕ}
    (B : Board d a q) (e : Equiv.Perm (Fin d)) (r : Fin q) :
    (B.permutePegs e).IsCenter r ↔ B.IsCenter r := by
  unfold Board.IsCenter
  constructor
  · intro h
    rw [Finset.eq_empty_iff_forall_notMem] at h ⊢
    intro p hp
    apply h (e.symm p)
    rw [mem_singletonPegs_permutePegs, Equiv.apply_symm_apply]
    exact hp
  · intro h
    rw [Finset.eq_empty_iff_forall_notMem] at h ⊢
    intro p hp
    apply h (e p)
    exact (mem_singletonPegs_permutePegs B e r p).mp hp

theorem mem_NSet_permutePegs {d : ℕ} {a : Fin d → ℕ} {q : ℕ}
    (B : Board d a q) (e : Equiv.Perm (Fin d)) (i p : Fin d) (z : Fin q) :
    p ∈ (B.permutePegs e).NSet i z ↔ e p ∈ B.NSet (e i) z := by
  classical
  unfold Board.NSet
  simp only [isTyped_permutePegs, isCenter_permutePegs, isDoubletonEdge_permutePegs]
  split_ifs <;> simp

theorem boardObeysOwner_permutePegs {a : Fin 4 → ℕ} {q : ℕ}
    {B : Board 4 a q} {own : Fin 6 → Fin 4} (h : BoardObeysOwner B own)
    (e : Equiv.Perm (Fin 4)) :
    BoardObeysOwner (B.permutePegs e) (pullOwner e own) := by
  intro i p r z hpr hp hr
  rw [mem_NSet_permutePegs] at hp hr
  have hepr : e p ≠ e r := fun heq => hpr (e.injective heq)
  have hown := h (e i) (e p) (e r) z hepr hp hr
  unfold pullOwner
  rcases pairAB_of_pairIdx p r hpr with ⟨hA, hB⟩ | ⟨hA, hB⟩
  · rw [hA, hB, hown, Equiv.symm_apply_apply]
  · rw [hA, hB, pairIdx_comm, hown, Equiv.symm_apply_apply]

theorem permutePegs_trans {d : ℕ} {a : Fin d → ℕ} {q : ℕ}
    (B : Board d a q) (e₁ e₂ : Equiv.Perm (Fin d)) :
    (B.permutePegs e₂).permutePegs e₁ = B.permutePegs (e₁.trans e₂) := by
  rfl

/-- **Main Tournament Classification for a 4-Factor Board**:
Every resolving 4-factor board is either:
1. Source-free (`|B.NSet i z| ≤ 2` for all `i, z`), OR
2. Equivalent by peg permutation `e` to `transitiveOwner`, OR
3. Equivalent by peg permutation `e` (and its two peripheral 3-cycle rotations) to `cyclicOwner`. -/
theorem classify_board_owner (hc : CoreContract) {a : Fin 4 → ℕ} {q : ℕ}
    (B : Board 4 a q) (ha : ∀ i, 1 ≤ a i) (hB : B.Resolves) :
    (∀ i : Fin 4, ∀ z : Fin q, (B.NSet i z).card ≤ 2) ∨
    (∃ e : Equiv.Perm (Fin 4), BoardObeysOwner (B.permutePegs e) transitiveOwner) ∨
    (∃ e : Equiv.Perm (Fin 4),
      BoardObeysOwner (B.permutePegs e) cyclicOwner ∧
      BoardObeysOwner (B.permutePegs (permRot1.trans e)) cyclicOwner ∧
      BoardObeysOwner (B.permutePegs (permRot2.trans e)) cyclicOwner) := by
  have hob := boardOwner_obeys hc B ha hB
  rcases classify_owner (boardOwner B) (boardOwner_valid B) with hsf | ⟨e, he⟩ | ⟨e, he⟩
  · left
    intro i z
    obtain ⟨k, hAi, hBi, hown_ne⟩ := hsf i
    have hsub : B.NSet i z ⊆ Finset.univ.erase i := by
      intro p hp
      exact Finset.mem_erase.mpr ⟨mem_NSet_ne hp, Finset.mem_univ p⟩
    have hnotboth : ¬ (pairA k ∈ B.NSet i z ∧ pairB k ∈ B.NSet i z) := by
      rintro ⟨hA, hB'⟩
      have hEq := hob i (pairA k) (pairB k) z (pair_ne_AB k) hA hB'
      rw [pairIdx_pairAB] at hEq
      exact hown_ne hEq
    by_cases hA : pairA k ∈ B.NSet i z
    · have hBnot : pairB k ∉ B.NSet i z := fun hB' => hnotboth ⟨hA, hB'⟩
      have hsub2 : B.NSet i z ⊆ (Finset.univ.erase i).erase (pairB k) := by
        intro p hp
        exact Finset.mem_erase.mpr ⟨fun heq => hBnot (heq ▸ hp), hsub hp⟩
      have hcard : ((Finset.univ.erase i).erase (pairB k)).card = 2 := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hBi, Finset.mem_univ _⟩),
            Finset.card_erase_of_mem (Finset.mem_univ i)]
        decide
      exact (Finset.card_le_card hsub2).trans_eq hcard
    · have hsub2 : B.NSet i z ⊆ (Finset.univ.erase i).erase (pairA k) := by
        intro p hp
        exact Finset.mem_erase.mpr ⟨fun heq => hA (heq ▸ hp), hsub hp⟩
      have hcard : ((Finset.univ.erase i).erase (pairA k)).card = 2 := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hAi, Finset.mem_univ _⟩),
            Finset.card_erase_of_mem (Finset.mem_univ i)]
        decide
      exact (Finset.card_le_card hsub2).trans_eq hcard
  · right; left
    refine ⟨e, ?_⟩
    rw [← he]
    exact boardObeysOwner_permutePegs hob e
  · right; right
    have h0 : BoardObeysOwner (B.permutePegs e) cyclicOwner := by
      rw [← he]
      exact boardObeysOwner_permutePegs hob e
    have h1 : BoardObeysOwner (B.permutePegs (permRot1.trans e)) cyclicOwner := by
      rw [← permutePegs_trans, ← pullOwner_permRot1_cyclic]
      exact boardObeysOwner_permutePegs h0 permRot1
    have h2 : BoardObeysOwner (B.permutePegs (permRot2.trans e)) cyclicOwner := by
      rw [← permutePegs_trans, ← pullOwner_permRot2_cyclic]
      exact boardObeysOwner_permutePegs h0 permRot2
    exact ⟨e, h0, h1, h2⟩

end Hamming.D4Lower
