module

public import Hamming.SpecGate
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Card

@[expose] public section

/-!
# Shared Combinatorial Layer & Parallel Worker Contracts (`M1..M5`)

This module is read-only for all parallel workers `M1..M5`. It defines:
1. The board representation `Board d a q`, agreement vectors, color classes,
   signed partial relations, repeatability, signature closure, and the doubleton graph.
2. Proved, complete bridge theorems connecting `Board.Resolves` to `SpecGate.IsResolvingSet`
   and `SpecGate.D`, plus coordinate permutation invariance `D_comp_perm`.
3. Two contract structures (`CoreContract` proved by `M1`, `WordGroupContract` proved by `M5`)
   and the exact top-level output signatures for workers `M1..M5`, enabling 100% strictly
   file-disjoint parallel development.
-/

namespace Hamming.Contracts

open Hamming.SpecGate SimpleGraph

/-! ## Boards, agreement vectors, and bridge to `SpecGate.D` -/

/-- A board of `q` landmarks (rows) in the `d`-factor Hamming graph with alphabet sizes `a`. -/
abbrev Board (d : ℕ) (a : Fin d → ℕ) (q : ℕ) : Type :=
  Fin q → HammingVertex d a

/-- Number of coordinates in which secret `x` agrees with row `r` of board `B`. -/
def Board.agreements {d : ℕ} {a : Fin d → ℕ} {q : ℕ}
    (B : Board d a q) (x : HammingVertex d a) (r : Fin q) : ℕ :=
  (Finset.univ.filter (fun p : Fin d => x p = B r p)).card

/-- A board resolves if agreement vectors distinguish all secrets. -/
def Board.Resolves {d : ℕ} {a : Fin d → ℕ} {q : ℕ} (B : Board d a q) : Prop :=
  ∀ x y : HammingVertex d a, (∀ r : Fin q, B.agreements x r = B.agreements y r) → x = y

theorem Board.agreements_add_hammingDist {d : ℕ} {a : Fin d → ℕ} {q : ℕ}
    (B : Board d a q) (x : HammingVertex d a) (r : Fin q) :
    B.agreements x r + hammingDist x (B r) = d := by
  unfold Board.agreements hammingDist
  rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
  calc
    ∑ p : Fin d, ((if x p = B r p then 1 else 0) + (if x p ≠ B r p then 1 else 0))
        = ∑ _p : Fin d, 1 := by
          refine Finset.sum_congr rfl ?_
          intro p _
          by_cases h : x p = B r p <;> simp [h]
    _ = d := by simp

theorem Board.agreements_eq_iff_dist_eq {d : ℕ} {a : Fin d → ℕ} {q : ℕ}
    (B : Board d a q) (x y : HammingVertex d a) (r : Fin q) :
    B.agreements x r = B.agreements y r ↔
      (hammingGraph d a).dist x (B r) = (hammingGraph d a).dist y (B r) := by
  rw [hammingGraph_dist_eq, hammingGraph_dist_eq]
  have hx := B.agreements_add_hammingDist x r
  have hy := B.agreements_add_hammingDist y r
  omega

/-- A board resolves iff the finset of its distinct rows is a resolving set of `hammingGraph d a`. -/
theorem Board.resolves_iff_image_isResolvingSet {d : ℕ} {a : Fin d → ℕ} {q : ℕ}
    (B : Board d a q) :
    B.Resolves ↔ IsResolvingSet (hammingGraph d a) (Finset.univ.image B) := by
  constructor
  · intro hB x y hxy
    apply hB
    intro r
    exact (B.agreements_eq_iff_dist_eq x y r).mpr
      (hxy (B r) (Finset.mem_image.mpr ⟨r, Finset.mem_univ r, rfl⟩))
  · intro hQ x y hxy
    apply hQ
    intro v hv
    rcases Finset.mem_image.mp hv with ⟨r, _, rfl⟩
    exact (B.agreements_eq_iff_dist_eq x y r).mp (hxy r)

/-- Any resolving board of `q` rows certifies `D d a ≤ q`. -/
theorem Board.D_le_of_resolves {d : ℕ} {a : Fin d → ℕ} {q : ℕ}
    {B : Board d a q} (hB : B.Resolves) :
    D d a ≤ q := by
  have hres := (B.resolves_iff_image_isResolvingSet).mp hB
  calc
    D d a ≤ (Finset.univ.image B).card := D_le_of_resolving hres
    _ ≤ (Finset.univ : Finset (Fin q)).card := Finset.card_image_le
    _ = q := by simp

/-- Every Hamming graph admits a resolving board with exactly `D d a` rows. -/
theorem exists_board_card_eq_D (d : ℕ) (a : Fin d → ℕ) :
    ∃ B : Board d a (D d a), B.Resolves := by
  obtain ⟨Q, hcard, hres⟩ := exists_resolving_card_eq_D d a
  let e : Fin (D d a) ≃ {v // v ∈ Q} := (Fintype.equivFinOfCardEq (by simp [hcard])).symm
  let B : Board d a (D d a) := fun r => (e r).1
  refine ⟨B, ?_⟩
  rw [Board.resolves_iff_image_isResolvingSet]
  have himg : Finset.univ.image B = Q := by
    ext v
    simp only [Finset.mem_image, Finset.mem_univ, true_and, B]
    constructor
    · rintro ⟨r, rfl⟩
      exact (e r).2
    · intro hv
      exact ⟨e.symm ⟨v, hv⟩, by simp⟩
  rwa [himg]

/-- `k ≤ D d a` iff every resolving board has at least `k` rows. -/
theorem le_D_of_forall_resolving_board {d : ℕ} {a : Fin d → ℕ} {k : ℕ}
    (hk : ∀ q : ℕ, ∀ B : Board d a q, B.Resolves → k ≤ q) :
    k ≤ D d a := by
  obtain ⟨B, hB⟩ := exists_board_card_eq_D d a
  exact hk (D d a) B hB

/-! ## Coordinate permutations -/

/-- Relabel coordinates of a board by a permutation `e : Equiv.Perm (Fin d)`. -/
def Board.permutePegs {d : ℕ} {a : Fin d → ℕ} {q : ℕ}
    (e : Equiv.Perm (Fin d)) (B : Board d a q) : Board d (a ∘ e) q :=
  fun r p => B r (e p)

private theorem val_congr_dep {d : ℕ} {a : Fin d → ℕ} (x : HammingVertex d a)
    {p q : Fin d} (h : p = q) : (x p).val = (x q).val := by
  subst h; rfl

/-- Graph isomorphism induced by permuting coordinates of `hammingGraph d a`. -/
def hammingGraph_perm_iso {d : ℕ} (a : Fin d → ℕ) (e : Equiv.Perm (Fin d)) :
    hammingGraph d (a ∘ e) ≃g hammingGraph d a where
  toFun x p := Fin.cast (by simp only [Function.comp_apply, Equiv.apply_symm_apply]) (x (e.symm p))
  invFun y p := y (e p)
  left_inv x := by
    ext p
    simp only [Fin.val_cast]
    exact val_congr_dep x (e.symm_apply_apply p)
  right_inv y := by
    ext p
    simp only [Fin.val_cast]
    exact val_congr_dep y (e.apply_symm_apply p)
  map_rel_iff' := by
    intro x y
    let toF : HammingVertex d (a ∘ e) → HammingVertex d a :=
      fun z p => Fin.cast (by simp only [Function.comp_apply, Equiv.apply_symm_apply]) (z (e.symm p))
    change hammingDist (toF x) (toF y) = 1 ↔ hammingDist x y = 1
    have hcard : hammingDist (toF x) (toF y) = hammingDist x y := by
      unfold hammingDist
      refine Finset.card_bij (fun p _ => e.symm p) ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, toF] at hp ⊢
        intro heq
        apply hp
        exact Fin.ext (by simp [Fin.val_cast, heq])
      · intro p₁ _ p₂ _ h
        exact e.symm.injective h
      · intro p hp
        refine ⟨e p, ?_, Equiv.symm_apply_apply e p⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, toF] at hp ⊢
        intro heq
        apply hp
        have hval := congrArg Fin.val heq
        simp only [Fin.val_cast] at hval
        exact Fin.ext (by
          rw [← val_congr_dep x (e.symm_apply_apply p), ← val_congr_dep y (e.symm_apply_apply p)]
          exact hval)
    rw [hcard]

theorem D_comp_perm {d : ℕ} (a : Fin d → ℕ) (e : Equiv.Perm (Fin d)) :
    D d (a ∘ e) = D d a :=
  metricDim_congr (hammingGraph_perm_iso a e)

theorem Board.permutePegs_resolves_iff {d : ℕ} {a : Fin d → ℕ} {q : ℕ}
    (e : Equiv.Perm (Fin d)) (B : Board d a q) :
    (B.permutePegs e).Resolves ↔ B.Resolves := by
  have hag : ∀ (x : HammingVertex d a) (r : Fin q),
      (B.permutePegs e).agreements (fun p => x (e p)) r = B.agreements x r := by
    intro x r
    unfold Board.agreements Board.permutePegs
    refine Finset.card_bij (fun p _ => e p) ?_ ?_ ?_
    · intro p hp
      simpa using hp
    · intro p₁ _ p₂ _ h
      exact e.injective h
    · intro p hp
      refine ⟨e.symm p, ?_, Equiv.apply_symm_apply e p⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact Fin.ext (by
        rw [val_congr_dep x (e.apply_symm_apply p), val_congr_dep (B r) (e.apply_symm_apply p)]
        exact congrArg Fin.val hp)
  constructor
  · intro hP x y hxy
    have hEq : (fun p => x (e p)) = (fun p => y (e p)) := by
      apply hP
      intro r
      rw [hag x r, hag y r]
      exact hxy r
    ext p
    have hp := congrArg Fin.val (congrFun hEq (e.symm p))
    rw [val_congr_dep x (e.apply_symm_apply p), val_congr_dep y (e.apply_symm_apply p)] at hp
    exact hp
  · intro hB x y hxy
    let x' : HammingVertex d a :=
      fun p => Fin.cast (by simp only [Function.comp_apply, Equiv.apply_symm_apply]) (x (e.symm p))
    let y' : HammingVertex d a :=
      fun p => Fin.cast (by simp only [Function.comp_apply, Equiv.apply_symm_apply]) (y (e.symm p))
    have hx' : (fun p => x' (e p)) = x := by
      ext p; simp only [x', Fin.val_cast]; exact val_congr_dep x (e.symm_apply_apply p)
    have hy' : (fun p => y' (e p)) = y := by
      ext p; simp only [y', Fin.val_cast]; exact val_congr_dep y (e.symm_apply_apply p)
    have hxy' : x' = y' := by
      apply hB
      intro r
      rw [← hag x' r, ← hag y' r, hx', hy']
      exact hxy r
    rw [← hx', ← hy', hxy']

/-! ## Color classes, incidence indicators, partial relations, and repeatability -/

/-- Set of rows on which color `c` appears on peg `p`. -/
def Board.colorClass {d : ℕ} {a : Fin d → ℕ} {q : ℕ}
    (B : Board d a q) (p : Fin d) (c : Fin (a p)) : Finset (Fin q) :=
  Finset.univ.filter (fun r : Fin q => B r p = c)

/-- Integer incidence indicator `1_{C_p(c)}(r) ∈ {0, 1}`. -/
def Board.colorInd {d : ℕ} {a : Fin d → ℕ} {q : ℕ}
    (B : Board d a q) (p : Fin d) (c : Fin (a p)) (r : Fin q) : ℤ :=
  if B r p = c then 1 else 0

theorem Board.agreements_eq_sum_colorInd {d : ℕ} {a : Fin d → ℕ} {q : ℕ}
    (B : Board d a q) (x : HammingVertex d a) (r : Fin q) :
    (B.agreements x r : ℤ) = ∑ p : Fin d, B.colorInd p (x p) r := by
  unfold Board.agreements Board.colorInd
  rw [Finset.card_filter]
  push_cast
  refine Finset.sum_congr rfl ?_
  intro p _
  by_cases h : x p = B r p
  · simp [h]
  · simp [h, Ne.symm h]

/-- Every color in every peg's alphabet appears on at least one row. -/
def Board.FullPalette {d : ℕ} {a : Fin d → ℕ} {q : ℕ} (B : Board d a q) : Prop :=
  ∀ p : Fin d, ∀ c : Fin (a p), (B.colorClass p c).Nonempty

/-- A reduced partial relation with signature `(M, N)` on board `B`:
at least one peg-color choice remains (`M.Nonempty ∨ N.Nonempty`), pegs in `M ∩ N`
choose distinct colors on the two sides, and the signed indicator sums agree on every row. -/
def Board.HasPartialRel {d : ℕ} {a : Fin d → ℕ} {q : ℕ}
    (B : Board d a q) (M N : Finset (Fin d)) : Prop :=
  ∃ (f : ∀ p : Fin d, p ∈ M → Fin (a p)) (g : ∀ p : Fin d, p ∈ N → Fin (a p)),
    (M.Nonempty ∨ N.Nonempty) ∧
    (∀ p (hpM : p ∈ M) (hpN : p ∈ N), f p hpM ≠ g p hpN) ∧
    (∀ r : Fin q,
      (∑ p ∈ M.attach, B.colorInd p.1 (f p.1 p.2) r) =
      (∑ p ∈ N.attach, B.colorInd p.1 (g p.1 p.2) r))

/-- Set of partial-relation signatures `(M, N)` realized by `B`. -/
def Board.SignatureSet {d : ℕ} {a : Fin d → ℕ} {q : ℕ}
    (B : Board d a q) : Set (Finset (Fin d) × Finset (Fin d)) :=
  {mn | B.HasPartialRel mn.1 mn.2}

/-- A board is *repeatable* (Lemma 2.1 criterion) if it resolves and admits no nonempty
partial relation with disjoint masks `M ∩ N = ∅`. -/
def Board.IsRepeatable {d : ℕ} {a : Fin d → ℕ} {q : ℕ} (B : Board d a q) : Prop :=
  B.Resolves ∧ ∀ M N : Finset (Fin d), Disjoint M N → ¬ B.HasPartialRel M N

/-- Every repeatable board uses every color on every peg (`FullPalette`). -/
theorem Board.IsRepeatable.fullPalette {d : ℕ} {a : Fin d → ℕ} {q : ℕ}
    {B : Board d a q} (hB : B.IsRepeatable) : B.FullPalette := by
  intro p c
  by_contra hemp
  rw [Finset.not_nonempty_iff_eq_empty] at hemp
  apply hB.2 {p} ∅ (Finset.disjoint_empty_right {p})
  refine ⟨fun q hq => by
      have hqp : q = p := Finset.mem_singleton.mp hq
      exact hqp ▸ c,
    fun _ hq => False.elim (Finset.notMem_empty _ hq),
    Or.inl (Finset.singleton_nonempty p),
    fun _ _ hq => False.elim (Finset.notMem_empty _ hq), ?_⟩
  intro r
  simp only [Finset.attach_empty, Finset.sum_empty]
  refine Finset.sum_eq_zero ?_
  intro q _
  rcases q with ⟨q, hq⟩
  have hqp : q = p := Finset.mem_singleton.mp hq
  subst hqp
  unfold Board.colorInd
  have hne : B r q ≠ c := by
    intro heq
    have hmem : r ∈ B.colorClass q c := by
      simp [Board.colorClass, heq]
    simp [hemp] at hmem
  simp [hne]

private theorem mem_of_mem_map_perm {d : ℕ} (e : Equiv.Perm (Fin d))
    {S : Finset (Fin d)} {p : Fin d} (hp : p ∈ S.map e.toEmbedding) :
    e.symm p ∈ S := by
  rcases Finset.mem_map.mp hp with ⟨q, hq, hqp⟩
  have : e.symm p = q := by
    rw [← hqp]
    exact Equiv.symm_apply_apply e q
  exact this ▸ hq

/-- Repeatability is invariant under permuting pegs. -/
theorem Board.permutePegs_repeatable_iff {d : ℕ} {a : Fin d → ℕ} {q : ℕ}
    (e : Equiv.Perm (Fin d)) (B : Board d a q) :
    (B.permutePegs e).IsRepeatable ↔ B.IsRepeatable := by
  have hrel : ∀ (M N : Finset (Fin d)),
      (B.permutePegs e).HasPartialRel M N ↔
        B.HasPartialRel (M.map e.toEmbedding) (N.map e.toEmbedding) := by
    intro M N
    constructor
    · rintro ⟨f, g, hne, hdiff, hsum⟩
      let f' : ∀ p : Fin d, p ∈ M.map e.toEmbedding → Fin (a p) :=
        fun p hp => Fin.cast (by simp only [Function.comp_apply, Equiv.apply_symm_apply])
          (f (e.symm p) (mem_of_mem_map_perm e hp))
      let g' : ∀ p : Fin d, p ∈ N.map e.toEmbedding → Fin (a p) :=
        fun p hp => Fin.cast (by simp only [Function.comp_apply, Equiv.apply_symm_apply])
          (g (e.symm p) (mem_of_mem_map_perm e hp))
      refine ⟨f', g', by simpa using hne, ?_, ?_⟩
      · intro p hpM hpN heq
        apply hdiff (e.symm p) (mem_of_mem_map_perm e hpM) (mem_of_mem_map_perm e hpN)
        have hval := congrArg Fin.val heq
        simp only [f', g', Fin.val_cast] at hval
        exact Fin.ext hval
      · intro r
        have hL :
            ∑ p ∈ (M.map e.toEmbedding).attach, B.colorInd p.1 (f' p.1 p.2) r =
              ∑ p ∈ M.attach, (B.permutePegs e).colorInd p.1 (f p.1 p.2) r := by
          refine Finset.sum_bij (fun p _ => ⟨e.symm p.1, mem_of_mem_map_perm e p.2⟩)
            (fun _ _ => Finset.mem_attach _ _) ?_ ?_ ?_
          · intro p₁ _ p₂ _ h
            apply Subtype.ext
            exact e.symm.injective (congrArg Subtype.val h)
          · intro p _
            refine ⟨⟨e p.1, Finset.mem_map.mpr ⟨p.1, p.2, rfl⟩⟩, Finset.mem_attach _ _, ?_⟩
            apply Subtype.ext
            exact Equiv.symm_apply_apply e p.1
          · intro p _
            unfold Board.colorInd Board.permutePegs
            have hcond :
                B r p.1 = f' p.1 p.2 ↔
                  B r (e (e.symm p.1)) = f (e.symm p.1) (mem_of_mem_map_perm e p.2) := by
              constructor <;> intro h <;> apply Fin.ext
              · have hv := congrArg Fin.val h
                simp only [f', Fin.val_cast] at hv
                rw [val_congr_dep (B r) (e.apply_symm_apply p.1)]
                exact hv
              · have hv := congrArg Fin.val h
                simp only [f', Fin.val_cast]
                rw [← val_congr_dep (B r) (e.apply_symm_apply p.1)]
                exact hv
            simp [hcond]
        have hR :
            ∑ p ∈ (N.map e.toEmbedding).attach, B.colorInd p.1 (g' p.1 p.2) r =
              ∑ p ∈ N.attach, (B.permutePegs e).colorInd p.1 (g p.1 p.2) r := by
          refine Finset.sum_bij (fun p _ => ⟨e.symm p.1, mem_of_mem_map_perm e p.2⟩)
            (fun _ _ => Finset.mem_attach _ _) ?_ ?_ ?_
          · intro p₁ _ p₂ _ h
            apply Subtype.ext
            exact e.symm.injective (congrArg Subtype.val h)
          · intro p _
            refine ⟨⟨e p.1, Finset.mem_map.mpr ⟨p.1, p.2, rfl⟩⟩, Finset.mem_attach _ _, ?_⟩
            apply Subtype.ext
            exact Equiv.symm_apply_apply e p.1
          · intro p _
            unfold Board.colorInd Board.permutePegs
            have hcond :
                B r p.1 = g' p.1 p.2 ↔
                  B r (e (e.symm p.1)) = g (e.symm p.1) (mem_of_mem_map_perm e p.2) := by
              constructor <;> intro h <;> apply Fin.ext
              · have hv := congrArg Fin.val h
                simp only [g', Fin.val_cast] at hv
                rw [val_congr_dep (B r) (e.apply_symm_apply p.1)]
                exact hv
              · have hv := congrArg Fin.val h
                simp only [g', Fin.val_cast]
                rw [← val_congr_dep (B r) (e.apply_symm_apply p.1)]
                exact hv
            simp [hcond]
        rw [hL, hR]
        exact hsum r
    · rintro ⟨f, g, hne, hdiff, hsum⟩
      refine ⟨fun p hp => f (e p) (Finset.mem_map.mpr ⟨p, hp, rfl⟩),
        fun p hp => g (e p) (Finset.mem_map.mpr ⟨p, hp, rfl⟩),
        by simpa using hne,
        fun p hpM hpN => hdiff (e p) (Finset.mem_map.mpr ⟨p, hpM, rfl⟩)
          (Finset.mem_map.mpr ⟨p, hpN, rfl⟩), ?_⟩
      intro r
      have hL :
          ∑ p ∈ M.attach, (B.permutePegs e).colorInd p.1
              (f (e p.1) (Finset.mem_map.mpr ⟨p.1, p.2, rfl⟩)) r =
            ∑ p ∈ (M.map e.toEmbedding).attach, B.colorInd p.1 (f p.1 p.2) r := by
        refine Finset.sum_bij (fun p _ => ⟨e p.1, Finset.mem_map.mpr ⟨p.1, p.2, rfl⟩⟩)
          (fun _ _ => Finset.mem_attach _ _) ?_ ?_ ?_
        · intro p₁ _ p₂ _ h
          apply Subtype.ext
          exact e.injective (congrArg Subtype.val h)
        · intro p _
          rcases Finset.mem_map.mp p.2 with ⟨q, hq, hpq⟩
          refine ⟨⟨q, hq⟩, Finset.mem_attach _ _, ?_⟩
          apply Subtype.ext
          exact hpq
        · intro p _
          rfl
      have hR :
          ∑ p ∈ N.attach, (B.permutePegs e).colorInd p.1
              (g (e p.1) (Finset.mem_map.mpr ⟨p.1, p.2, rfl⟩)) r =
            ∑ p ∈ (N.map e.toEmbedding).attach, B.colorInd p.1 (g p.1 p.2) r := by
        refine Finset.sum_bij (fun p _ => ⟨e p.1, Finset.mem_map.mpr ⟨p.1, p.2, rfl⟩⟩)
          (fun _ _ => Finset.mem_attach _ _) ?_ ?_ ?_
        · intro p₁ _ p₂ _ h
          apply Subtype.ext
          exact e.injective (congrArg Subtype.val h)
        · intro p _
          rcases Finset.mem_map.mp p.2 with ⟨q, hq, hpq⟩
          refine ⟨⟨q, hq⟩, Finset.mem_attach _ _, ?_⟩
          apply Subtype.ext
          exact hpq
        · intro p _
          rfl
      rw [hL, hR]
      exact hsum r
  constructor
  · rintro ⟨hres, hrep⟩
    refine ⟨(B.permutePegs_resolves_iff e).mp hres, fun M N hdisj hpar => ?_⟩
    have hdisj' : Disjoint (M.map e.symm.toEmbedding) (N.map e.symm.toEmbedding) := by
      rw [Finset.disjoint_left] at hdisj ⊢
      intro p hpM hpN
      rcases Finset.mem_map.mp hpM with ⟨q₁, hq₁, rfl⟩
      rcases Finset.mem_map.mp hpN with ⟨q₂, hq₂, heq⟩
      have : q₁ = q₂ := e.symm.injective heq.symm
      exact hdisj hq₁ (this ▸ hq₂)
    apply hrep (M.map e.symm.toEmbedding) (N.map e.symm.toEmbedding) hdisj'
    rw [hrel]
    have hM : (M.map e.symm.toEmbedding).map e.toEmbedding = M := by
      ext p; simp
    have hN : (N.map e.symm.toEmbedding).map e.toEmbedding = N := by
      ext p; simp
    rwa [hM, hN]
  · rintro ⟨hres, hrep⟩
    refine ⟨(B.permutePegs_resolves_iff e).mpr hres, fun M N hdisj hpar => ?_⟩
    rw [hrel] at hpar
    have hdisj' : Disjoint (M.map e.toEmbedding) (N.map e.toEmbedding) := by
      rw [Finset.disjoint_left] at hdisj ⊢
      intro p hpM hpN
      rcases Finset.mem_map.mp hpM with ⟨q₁, hq₁, rfl⟩
      rcases Finset.mem_map.mp hpN with ⟨q₂, hq₂, heq⟩
      have : q₁ = q₂ := e.injective heq.symm
      exact hdisj hq₁ (this ▸ hq₂)
    exact hrep _ _ hdisj' hpar

/-- Inductive closure of a set of signature pairs `(P, N)` by disjointly adjoining
signatures on both sides (Section 2). -/
inductive SignatureClosure {d : ℕ} (S : Set (Finset (Fin d) × Finset (Fin d))) :
    Finset (Fin d) × Finset (Fin d) → Prop
  | zero : SignatureClosure S (∅, ∅)
  | step {L R P N : Finset (Fin d)} :
      SignatureClosure S (L, R) →
      (P, N) ∈ S →
      Disjoint L P →
      Disjoint R N →
      SignatureClosure S (L ∪ P, R ∪ N)

/-- Augmentation bound `γ_d` from Lemma 2.1. -/
def gamma (d : ℕ) : ℕ :=
  if d = 3 then 4 else if d = 4 then 11 else 1 + (3 ^ d - 2 ^ (d + 1) + 1) / 2

/-- Guard cost `g(c, a)` for changing a peg alphabet from `c` to `a` (Lemma 2.2). -/
def guardCost (c a : ℕ) : ℕ :=
  if a < c then 1 else a - c

/-! ## Doubleton graph, row types, centers, and bipartite singleton graph -/

/-- Set of pegs on which row `r` forms a singleton color class. -/
def Board.singletonPegs {d : ℕ} {a : Fin d → ℕ} {q : ℕ}
    (B : Board d a q) (r : Fin q) : Finset (Fin d) :=
  Finset.univ.filter (fun p : Fin d => (B.colorClass p (B r p)).card = 1)

/-- Row `r` is singly typed of type `i` (`r ∈ V_i^*`). -/
def Board.IsTyped {d : ℕ} {a : Fin d → ℕ} {q : ℕ}
    (B : Board d a q) (i : Fin d) (r : Fin q) : Prop :=
  B.singletonPegs r = {i}

/-- Row `r` is a center (`r ∈ T`, no singleton pegs). -/
def Board.IsCenter {d : ℕ} {a : Fin d → ℕ} {q : ℕ}
    (B : Board d a q) (r : Fin q) : Prop :=
  B.singletonPegs r = ∅

/-- Row `r` has at least two singleton pegs (`r ∈ M_*`). -/
def Board.IsMulti {d : ℕ} {a : Fin d → ℕ} {q : ℕ}
    (B : Board d a q) (r : Fin q) : Prop :=
  2 ≤ (B.singletonPegs r).card

/-- Rows `r₁, r₂` form a doubleton (two-row color class) on peg `p`. -/
def Board.IsDoubletonEdge {d : ℕ} {a : Fin d → ℕ} {q : ℕ}
    (B : Board d a q) (p : Fin d) (r₁ r₂ : Fin q) : Prop :=
  r₁ ≠ r₂ ∧ B.colorClass p (B r₁ p) = {r₁, r₂}

theorem Board.IsDoubletonEdge.symm {d : ℕ} {a : Fin d → ℕ} {q : ℕ}
    {B : Board d a q} {p : Fin d} {r₁ r₂ : Fin q}
    (h : B.IsDoubletonEdge p r₁ r₂) : B.IsDoubletonEdge p r₂ r₁ := by
  have hmem : r₂ ∈ B.colorClass p (B r₁ p) := by
    rw [h.2]; simp
  have heq : B r₂ p = B r₁ p := (Finset.mem_filter.mp hmem).2
  refine ⟨h.1.symm, ?_⟩
  rw [heq, h.2, Finset.pair_comm]

/-- Incidence label set `N_i(z)` (Section 3.1): internal labels if `z ∈ V_i^*`,
spoke labels into `V_i^*` if `z ∈ T`, and `∅` otherwise. -/
noncomputable def Board.NSet {d : ℕ} {a : Fin d → ℕ} {q : ℕ}
    (B : Board d a q) (i : Fin d) (z : Fin q) : Finset (Fin d) := by
  classical
  exact
    if B.IsTyped i z ∨ B.IsCenter z then
      Finset.univ.filter (fun p : Fin d =>
        ∃ w : Fin q, B.IsDoubletonEdge p z w ∧ B.IsTyped i w)
    else ∅

/-- The bipartite singleton graph on `Fin d ⊕ Option {r : Fin q // B.IsMulti r}` (Section 3.3):
peg `p` is joined to `none` iff peg `p` misses a color, and to `some r` iff `p ∈ B.singletonPegs r`. -/
def Board.singletonBipartite {d : ℕ} {a : Fin d → ℕ} {q : ℕ} (B : Board d a q) :
    SimpleGraph (Fin d ⊕ Option {r : Fin q // B.IsMulti r}) where
  Adj u v := match u, v with
    | Sum.inl p, Sum.inr none => ∃ c : Fin (a p), B.colorClass p c = ∅
    | Sum.inr none, Sum.inl p => ∃ c : Fin (a p), B.colorClass p c = ∅
    | Sum.inl p, Sum.inr (some r) => p ∈ B.singletonPegs r.1
    | Sum.inr (some r), Sum.inl p => p ∈ B.singletonPegs r.1
    | _, _ => False
  symm := ⟨by rintro (p | (_ | r)) (p' | (_ | r')) h <;> exact h⟩
  loopless := ⟨by rintro (p | (_ | r)) h <;> exact h⟩

/-! ## Shared cross-worker contracts (`M1` and `M5`) -/

/-- **Contract proved by Worker M1 (`Hamming.Core`)** and consumed read-only by `M2..M5`. -/
structure CoreContract : Prop where
  /-- Lemma 2.1 (augmentation): any resolving board on orders `≥ 2` can be made repeatable
  by adding at most `gamma d` rows. -/
  augment_repeatable :
    ∀ {d : ℕ} {a : Fin d → ℕ} {q : ℕ},
      (∀ i, 2 ≤ a i) →
      (∃ B : Board d a q, B.Resolves) →
      ∃ q' : ℕ, q' ≤ q + gamma d ∧ ∃ B' : Board d a q', B'.IsRepeatable
  /-- Lemma 2.2 (changing alphabets): simultaneous alphabet change from `c` to `a`. -/
  change_alphabets :
    ∀ {d : ℕ} {c a : Fin d → ℕ} {q : ℕ},
      (∀ i, 1 ≤ c i) → (∀ i, 1 ≤ a i) →
      (∃ B : Board d c q, B.Resolves) →
      D d a ≤ q + (if q = 0 then 1 else 0) + ∑ p : Fin d, guardCost (c p) (a p)
  /-- Lemma 2.2 (projection): dropping coordinates does not increase metric dimension. -/
  project_le :
    ∀ {k d : ℕ} (ι : Fin k ↪ Fin d) (a : Fin d → ℕ),
      (∀ i, 1 ≤ a i) → D k (a ∘ ι) ≤ D d a
  /-- Unit factor suppression in four dimensions (`s = 1`). -/
  unit_factor_eq :
    ∀ u v A : ℕ, 1 ≤ u → 1 ≤ v → 1 ≤ A → D4 1 u v A = D 3 ![u, v, A]
  /-- Lemma 2.4 (four missing colors): deleting one unused color per peg yields a repeatable board. -/
  delete_all_missing_repeatable :
    ∀ {d : ℕ} {a : Fin d → ℕ} {q : ℕ},
      1 ≤ d → (∀ i, 2 ≤ a i) →
      ∀ B : Board d a q, B.Resolves →
      (∀ p : Fin d, ∃ c : Fin (a p), B.colorClass p c = ∅) →
      ∃ B' : Board d (fun p => a p - 1) q, B'.IsRepeatable
  /-- Section 2 (disjoint union closure for compatible block libraries): any nonempty finite family
  of full-palette resolving blocks whose signature closure contains no nonempty balanced pair
  combines into a repeatable full-palette board of summed orders and row counts. -/
  union_family_repeatable :
    ∀ {d m : ℕ} {a : Fin m → Fin d → ℕ} {q : Fin m → ℕ}
      (Bs : ∀ k : Fin m, Board d (a k) (q k))
      (S : Set (Finset (Fin d) × Finset (Fin d))),
      0 < m →
      (∀ k, (Bs k).FullPalette ∧ (Bs k).Resolves ∧ (Bs k).SignatureSet ⊆ S) →
      (∀ L : Finset (Fin d), L.Nonempty → ¬ SignatureClosure S (L, L)) →
      ∃ B : Board d (fun p => ∑ k : Fin m, a k p) (∑ k : Fin m, q k),
        B.FullPalette ∧ B.IsRepeatable
  /-- Section 5.2 (one seed plus arbitrary library blocks): joining a full-palette resolving seed `B₀`
  to any (possibly empty) family from a compatible library yields a full-palette resolving board
  whenever no partial signature of `B₀` balances a state in `SignatureClosure S`. -/
  seed_plus_library_resolves :
    ∀ {d m : ℕ} {a₀ : Fin d → ℕ} {q₀ : ℕ} (B₀ : Board d a₀ q₀)
      {a : Fin m → Fin d → ℕ} {q : Fin m → ℕ}
      (Bs : ∀ k : Fin m, Board d (a k) (q k))
      (S : Set (Finset (Fin d) × Finset (Fin d))),
      B₀.FullPalette → B₀.Resolves →
      (∀ k, (Bs k).FullPalette ∧ (Bs k).Resolves ∧ (Bs k).SignatureSet ⊆ S) →
      (∀ L : Finset (Fin d), L.Nonempty → ¬ SignatureClosure S (L, L)) →
      (∀ I J L R : Finset (Fin d),
        B₀.HasPartialRel I J → SignatureClosure S (L, R) →
        Disjoint I L → Disjoint J R → I ∪ L ≠ J ∪ R) →
      ∃ B : Board d (fun p => a₀ p + ∑ k : Fin m, a k p) (q₀ + ∑ k : Fin m, q k),
        B.FullPalette ∧ B.Resolves
  /-- Lemma 2.3 (existence of diagonal limit `c_d`). -/
  diag_limit_exists :
    ∀ d : ℕ, 2 ≤ d → ∃ L : ℝ, HasDiagLimit d L
  /-- Lemma 2.3 (upper bound on `c_d` from any repeatable diagonal board on `a ≥ 2`). -/
  diag_limit_le_of_repeatable :
    ∀ {d a q : ℕ} {L : ℝ},
      2 ≤ d → 2 ≤ a → HasDiagLimit d L →
      (∃ B : Board d (fun _ => a) q, B.IsRepeatable) →
      L ≤ (q : ℝ) / (a : ℝ)
  /-- Lemma 2.3 (lower bound on `c_d` from a uniform slope lower bound on repeatable boards). -/
  diag_limit_ge_of_repeatable_lb :
    ∀ {d : ℕ} {α L : ℝ},
      2 ≤ d → HasDiagLimit d L →
      (∀ a : ℕ, 2 ≤ a → ∀ q : ℕ, ∀ B : Board d (fun _ => a) q, B.IsRepeatable →
        α * (a : ℝ) ≤ (q : ℝ)) →
      α ≤ L
  /-- Lemma 3.1 part 1 (ownership uniqueness): a pair of distinct labels occurs in `N_i(z)`
  for at most one type `i`, over all roots `z`. -/
  local_pair_owner_unique :
    ∀ {d : ℕ} {a : Fin d → ℕ} {q : ℕ} (B : Board d a q),
      (∀ i, 1 ≤ a i) → B.Resolves →
      ∀ {p r i j : Fin d} {z₁ z₂ : Fin q},
        p ≠ r → p ∈ B.NSet i z₁ → r ∈ B.NSet i z₁ →
        p ∈ B.NSet j z₂ → r ∈ B.NSet j z₂ → i = j
  /-- Lemma 3.1 part 2 (repeatable doubleton structure): on a repeatable board, `M_* = ∅`,
  no two pegs share a doubleton (simple graph), every doubleton between typed rows is internal,
  and center arrows have pairwise intersecting 2-element supports. -/
  local_repeatable_structure :
    ∀ {d : ℕ} {a : Fin d → ℕ} {q : ℕ} (B : Board d a q),
      B.IsRepeatable →
      (∀ r : Fin q, ¬ B.IsMulti r) ∧
      (∀ p r : Fin d, ∀ x y : Fin q,
        B.IsDoubletonEdge p x y → B.IsDoubletonEdge r x y → p = r) ∧
      (∀ p i j : Fin d, ∀ x y : Fin q,
        B.IsTyped i x → B.IsTyped j y → B.IsDoubletonEdge p x y → i = j) ∧
      (∀ z : Fin q, B.IsCenter z → ∀ p r i j : Fin d,
        p ∈ B.NSet i z → r ∈ B.NSet j z →
        ¬ Disjoint ({p, i} : Finset (Fin d)) ({r, j} : Finset (Fin d)))
  /-- Section 3.2 (disjoint-mask uniqueness): on any resolving board, fixed disjoint masks `(M, N)`
  have at most one assignment of colors (including missing colors) giving equal row sums. -/
  disjoint_mask_unique :
    ∀ {d : ℕ} {a : Fin d → ℕ} {q : ℕ} (B : Board d a q),
      (∀ i, 1 ≤ a i) → B.Resolves →
      ∀ {M N : Finset (Fin d)}, Disjoint M N →
      ∀ (f₁ f₂ : ∀ p : Fin d, p ∈ M → Fin (a p))
        (g₁ g₂ : ∀ p : Fin d, p ∈ N → Fin (a p)),
        (∀ r : Fin q,
          (∑ p ∈ M.attach, B.colorInd p.1 (f₁ p.1 p.2) r) =
          (∑ p ∈ N.attach, B.colorInd p.1 (g₁ p.1 p.2) r)) →
        (∀ r : Fin q,
          (∑ p ∈ M.attach, B.colorInd p.1 (f₂ p.1 p.2) r) =
          (∑ p ∈ N.attach, B.colorInd p.1 (g₂ p.1 p.2) r)) →
        (∀ p hp, f₁ p hp = f₂ p hp) ∧ (∀ p hp, g₁ p hp = g₂ p hp)
  /-- Section 3.3 (forest theorem): the bipartite graph of missing pegs and multiply-singleton rows
  is acyclic. -/
  bipartite_singleton_forest :
    ∀ {d : ℕ} {a : Fin d → ℕ} {q : ℕ} (B : Board d a q),
      (∀ i, 1 ≤ a i) → B.Resolves →
      (B.singletonBipartite).IsAcyclic
  /-- Elementary 3-factor projection lower bound `D_3(u, v, A) ≥ P_4(u, v, A) - 3/2`,
  proved directly from the `d = 2, 3` forest bounds without external citations. -/
  d3_projection_lower :
    ∀ u v A : ℕ, 1 ≤ u → u ≤ v → v ≤ A →
      P4 u v A - 3 / 2 ≤ (D 3 ![u, v, A] : ℝ)

/-- Reduced word predicate: no two consecutive letters are equal. -/
def IsReducedWord {d : ℕ} : List (Fin d) → Prop
  | [] => True
  | [_] => True
  | a :: b :: t => a ≠ b ∧ IsReducedWord (b :: t)

/-- **Contract proved by Worker M5 (`Hamming.HighDim`)** and also consumed read-only by `M4`:
Section 8.1 finite reduced-word involution group with girth `> g`. -/
def WordGroupContract : Prop :=
  ∀ d g : ℕ, 2 ≤ d → 2 ≤ g →
    ∃ (G : Type) (_ : Group G) (_ : Fintype G) (_ : DecidableEq G) (σ : Fin d → G),
      (∀ p : Fin d, σ p * σ p = 1) ∧
      (∀ p : Fin d, σ p ≠ 1) ∧
      (∀ w : List (Fin d), 1 ≤ w.length → w.length ≤ g → IsReducedWord w →
        (w.map σ).prod ≠ 1)

end Hamming.Contracts
