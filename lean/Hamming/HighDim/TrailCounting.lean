module

public import Hamming.SpecGate
public import Hamming.Contracts
public import Hamming.HighDim.EulerMultiplicity
public import Hamming.HighDim.GoodTrails
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Telescoping, Resolution Uniqueness, Eq. (10), and Asymptotic Lower Bound (`Section 8.2`)

This module completes Section 8.2:
1. Alternating telescoping identity Eq. (9) along surviving doubleton trails.
2. Resolution uniqueness: fixing `(i, endpt, S, negLabels)` determines the start row `z₀`
   and every edge color on `S`.
3. Fiber bound via `card_eulerWalks_le` (`EulerMultiplicity.lean`), yielding Eq. (10):
   `2 - c_d ≤ 4 * k ^ (2 * ⌊k/8⌋ + 1) / (⌊k/2⌋! * ⌈k/2⌉!)` for `d ≥ 64`, `k = ⌊d/32⌋`.
4. Elementary factorial lower bound (via `Real.sum_le_exp_of_nonneg` and `Nat.choose_le_two_pow`)
   yielding `(1 / 1024) * d * log d ≤ log(1 / (2 - c_d))` for all `d ≥ 32 * 3 ^ 12`.
-/

namespace Hamming.HighDim

open Hamming.SpecGate Hamming.Contracts

/-! ## Alternating index sets and surviving trail vertices -/

/-- Indices `j : Fin k` carrying a negative sign `(-1)^(k - 1 - j) = -1` in Eq. (9). -/
def negIdx (k : ℕ) : Finset (Fin k) :=
  Finset.univ.filter (fun j : Fin k => (k - 1 - j.1) % 2 = 1)

/-- Indices `j : Fin k` carrying a positive sign `(-1)^(k - 1 - j) = +1` in Eq. (9). -/
def posIdx (k : ℕ) : Finset (Fin k) :=
  Finset.univ.filter (fun j : Fin k => (k - 1 - j.1) % 2 = 0)

theorem card_negIdx (k : ℕ) : (negIdx k).card = k / 2 := by
  symm
  rw [← Fintype.card_fin (k / 2), ← Finset.card_univ]
  refine Finset.card_bij (fun t _ => (⟨k - 1 - (2 * t.1 + 1), by have := t.isLt; omega⟩ : Fin k)) ?_ ?_ ?_
  · intro t _
    simp only [negIdx, Finset.mem_filter, Finset.mem_univ, true_and]
    have := t.isLt; omega
  · intro t₁ _ t₂ _ heq
    have hv := congrArg Fin.val heq
    dsimp at hv
    have := t₁.isLt; have := t₂.isLt
    exact Fin.ext (by omega)
  · intro j hj
    have hmod : (k - 1 - j.1) % 2 = 1 := (Finset.mem_filter.mp hj).2
    have := j.isLt
    refine ⟨⟨(k - 1 - j.1) / 2, by omega⟩, Finset.mem_univ _, ?_⟩
    exact Fin.ext (by dsimp; omega)

section SurvivingTrail

variable {d a q k : ℕ} (B : Board d (fun _ => a) q)

theorem trailPos_isSome_of_le {z₀ : Fin q} {w : Fin k ↪ Fin d}
    (hok : (trailPos B z₀ w k (le_refl k)).isSome) {m : ℕ} (hm : m ≤ k) :
    (trailPos B z₀ w m hm).isSome := by
  cases h : trailPos B z₀ w m hm with
  | some _ => rfl
  | none =>
    have hnone := trailPos_none_mono B z₀ w hm (le_refl k) h
    rw [hnone] at hok
    simp at hok

/-- Vertex `z_m` (`0 ≤ m ≤ k`) along a surviving trail `(z₀, w)`. -/
noncomputable def trailVertex (z₀ : Fin q) (w : Fin k ↪ Fin d)
    (hok : (trailPos B z₀ w k (le_refl k)).isSome) (m : Fin (k + 1)) : Fin q :=
  (trailPos B z₀ w m.1 (Nat.le_of_lt_succ m.2)).get
    (trailPos_isSome_of_le B hok (Nat.le_of_lt_succ m.2))

theorem trailPos_eq_some_trailVertex (z₀ : Fin q) (w : Fin k ↪ Fin d)
    (hok : (trailPos B z₀ w k (le_refl k)).isSome) (m : Fin (k + 1)) :
    trailPos B z₀ w m.1 (Nat.le_of_lt_succ m.2) = some (trailVertex B z₀ w hok m) := by
  simp [trailVertex]

theorem trailVertex_zero (z₀ : Fin q) (w : Fin k ↪ Fin d)
    (hok : (trailPos B z₀ w k (le_refl k)).isSome) :
    trailVertex B z₀ w hok ⟨0, Nat.zero_lt_succ k⟩ = z₀ := by
  have h1 := trailPos_eq_some_trailVertex B z₀ w hok ⟨0, Nat.zero_lt_succ k⟩
  rw [trailPos_zero] at h1
  exact (Option.some.inj h1).symm

theorem trailVertex_step (z₀ : Fin q) (w : Fin k ↪ Fin d)
    (hok : (trailPos B z₀ w k (le_refl k)).isSome) (j : Fin k) :
    matchStep B (w j) (trailVertex B z₀ w hok j.castSucc) =
      some (trailVertex B z₀ w hok j.succ) := by
  have h1 := trailPos_eq_some_trailVertex B z₀ w hok j.castSucc
  have h2 := trailPos_eq_some_trailVertex B z₀ w hok j.succ
  have hsucc := trailPos_succ B z₀ w j.1 j.2
  change trailPos B z₀ w j.1 _ = some (trailVertex B z₀ w hok j.castSucc) at h1
  change trailPos B z₀ w (j.1 + 1) _ = some (trailVertex B z₀ w hok j.succ) at h2
  rw [hsucc, h1] at h2
  simpa using h2

theorem trailVertex_doubleton (z₀ : Fin q) (w : Fin k ↪ Fin d)
    (hok : (trailPos B z₀ w k (le_refl k)).isSome) (j : Fin k) :
    B.IsDoubletonEdge (w j) (trailVertex B z₀ w hok j.castSucc) (trailVertex B z₀ w hok j.succ) :=
  (matchStep_eq_some_iff B (w j) _ _).mp (trailVertex_step B z₀ w hok j)

theorem colorInd_of_doubleton {p : Fin d} {u v : Fin q}
    (h : B.IsDoubletonEdge p u v) (r : Fin q) :
    B.colorInd p (B u p) r = (if r = u then (1 : ℤ) else 0) + (if r = v then 1 else 0) := by
  have hmem : r ∈ B.colorClass p (B u p) ↔ r = u ∨ r = v := by
    rw [h.2]; simp
  have hiff : B r p = B u p ↔ r = u ∨ r = v := by
    simpa [Board.colorClass] using hmem
  unfold Board.colorInd
  by_cases hru : r = u
  · subst hru
    simp [h.1]
  · by_cases hrv : r = v
    · subst hrv
      have hcond : B r p = B u p := hiff.mpr (Or.inr rfl)
      simp [hcond, hru]
    · have hcond : ¬ (B r p = B u p) := by
        intro hc
        rcases hiff.mp hc with h1 | h2
        · exact hru h1
        · exact hrv h2
      simp [hcond, hru, hrv]

/-- **Eq. (9) (Alternating telescoping identity)** along a surviving trail. -/
theorem trail_telescope (z₀ : Fin q) (w : Fin k ↪ Fin d)
    (hok : (trailPos B z₀ w k (le_refl k)).isSome) (r : Fin q) :
    ∀ (m : ℕ) (hm : m ≤ k),
      (if r = trailVertex B z₀ w hok ⟨m, by omega⟩ then (1 : ℤ) else 0) =
        (-1 : ℤ) ^ m * (if r = z₀ then 1 else 0) +
          ∑ j : Fin m, (-1 : ℤ) ^ (m - 1 - j.1) *
            B.colorInd (w ⟨j.1, by omega⟩)
              (B (trailVertex B z₀ w hok ⟨j.1, by omega⟩) (w ⟨j.1, by omega⟩)) r
  | 0, _ => by
    simp only [pow_zero, one_mul, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
    rw [trailVertex_zero]
  | m + 1, hm => by
    have ih := trail_telescope z₀ w hok r m (by omega)
    have hstep := colorInd_of_doubleton B (trailVertex_doubleton B z₀ w hok ⟨m, by omega⟩) r
    have hsum_split :
        ∑ j : Fin (m + 1), (-1 : ℤ) ^ (m + 1 - 1 - j.1) *
            B.colorInd (w ⟨j.1, by omega⟩)
              (B (trailVertex B z₀ w hok ⟨j.1, by omega⟩) (w ⟨j.1, by omega⟩)) r =
          (∑ j : Fin m, (-1 : ℤ) ^ (m - j.1) *
            B.colorInd (w ⟨j.1, by omega⟩)
              (B (trailVertex B z₀ w hok ⟨j.1, by omega⟩) (w ⟨j.1, by omega⟩)) r) +
          B.colorInd (w ⟨m, by omega⟩)
            (B (trailVertex B z₀ w hok ⟨m, by omega⟩) (w ⟨m, by omega⟩)) r := by
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last, Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mul]
    have hneg_sum :
        ∑ j : Fin m, (-1 : ℤ) ^ (m - j.1) *
            B.colorInd (w ⟨j.1, by omega⟩)
              (B (trailVertex B z₀ w hok ⟨j.1, by omega⟩) (w ⟨j.1, by omega⟩)) r =
          - ∑ j : Fin m, (-1 : ℤ) ^ (m - 1 - j.1) *
            B.colorInd (w ⟨j.1, by omega⟩)
              (B (trailVertex B z₀ w hok ⟨j.1, by omega⟩) (w ⟨j.1, by omega⟩)) r := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl ?_
      intro j _
      have hexp : m - j.1 = (m - 1 - j.1) + 1 := by omega
      rw [hexp, pow_succ]
      ring
    rw [hsum_split, hneg_sum, pow_succ]
    change (if r = trailVertex B z₀ w hok ⟨m + 1, by omega⟩ then (1 : ℤ) else 0) = _
    have hstep' :
        B.colorInd (w ⟨m, by omega⟩)
            (B (trailVertex B z₀ w hok ⟨m, by omega⟩) (w ⟨m, by omega⟩)) r =
          (if r = trailVertex B z₀ w hok ⟨m, by omega⟩ then (1 : ℤ) else 0) +
          (if r = trailVertex B z₀ w hok ⟨m + 1, by omega⟩ then 1 else 0) := by
      simpa [Fin.castSucc, Fin.succ] using hstep
    linarith

/-- Distinct vertices visited plus revisits equals `k + 1` along any surviving trail. -/
theorem card_trailVertices_add_revisitCount (z₀ : Fin q) (w : Fin k ↪ Fin d)
    (hok : (trailPos B z₀ w k (le_refl k)).isSome) :
    (Finset.univ.image (trailVertex B z₀ w hok)).card + revisitCount B z₀ w = k + 1 := by
  classical
  have haux : ∀ (m : ℕ) (hm : m ≤ k),
      ((Finset.univ : Finset (Fin (m + 1))).image
          (fun t => trailVertex B z₀ w hok ⟨t.1, by omega⟩)).card +
        ((Finset.univ : Finset (Fin m)).filter
          (fun j => RevisitAt B z₀ w ⟨j.1, by omega⟩)).card = m + 1 := by
    intro m
    induction m with
    | zero =>
      intro _
      simp
    | succ n ih =>
      intro hn
      have ihn := ih (by omega)
      let prevV : Finset (Fin q) :=
        (Finset.univ : Finset (Fin (n + 1))).image
          (fun t => trailVertex B z₀ w hok ⟨t.1, by omega⟩)
      let nextV : Finset (Fin q) :=
        (Finset.univ : Finset (Fin (n + 2))).image
          (fun t => trailVertex B z₀ w hok ⟨t.1, by omega⟩)
      let znext : Fin q := trailVertex B z₀ w hok ⟨n + 1, by omega⟩
      have hnext_eq : nextV = insert znext prevV := by
        ext v
        simp only [nextV, prevV, znext, Finset.mem_image, Finset.mem_univ, true_and,
          Finset.mem_insert]
        constructor
        · rintro ⟨t, rfl⟩
          by_cases ht : t.1 = n + 1
          · left; congr 1; exact Fin.ext ht
          · right; exact ⟨⟨t.1, by omega⟩, rfl⟩
        · rintro (rfl | ⟨t, rfl⟩)
          · exact ⟨⟨n + 1, by omega⟩, rfl⟩
          · exact ⟨⟨t.1, by omega⟩, rfl⟩
      have hrev_iff : RevisitAt B z₀ w ⟨n, by omega⟩ ↔ znext ∈ prevV := by
        unfold RevisitAt
        constructor
        · rintro ⟨y, hynext, t, hyt⟩
          have h1 := trailPos_eq_some_trailVertex B z₀ w hok ⟨n + 1, by omega⟩
          have hyz : y = znext := Option.some.inj (hynext.symm.trans h1)
          subst hyz
          have h2 := trailPos_eq_some_trailVertex B z₀ w hok ⟨t.1, by omega⟩
          have htz : trailVertex B z₀ w hok ⟨t.1, by omega⟩ = znext :=
            Option.some.inj (h2.symm.trans hyt)
          exact Finset.mem_image.mpr ⟨t, Finset.mem_univ t, htz⟩
        · intro hmem
          rcases Finset.mem_image.mp hmem with ⟨t, _, ht⟩
          refine ⟨znext, trailPos_eq_some_trailVertex B z₀ w hok ⟨n + 1, by omega⟩, t, ?_⟩
          rw [← ht]
          exact trailPos_eq_some_trailVertex B z₀ w hok ⟨t.1, by omega⟩
      have hrev_card :
          ((Finset.univ : Finset (Fin (n + 1))).filter
              (fun j => RevisitAt B z₀ w ⟨j.1, by omega⟩)).card =
            ((Finset.univ : Finset (Fin n)).filter
              (fun j => RevisitAt B z₀ w ⟨j.1, by omega⟩)).card +
              (if znext ∈ prevV then 1 else 0) := by
        rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_castSucc]
        simp only [Fin.val_castSucc, Fin.val_last, hrev_iff]
      have hprev_sum :
          prevV.card +
            ((Finset.univ : Finset (Fin n)).filter
              (fun j => RevisitAt B z₀ w ⟨j.1, by omega⟩)).card = n + 1 := ihn
      change nextV.card + _ = n + 2
      rw [hnext_eq, hrev_card]
      by_cases hmem : znext ∈ prevV
      · rw [Finset.insert_eq_of_mem hmem]
        simp only [hmem, ↓reduceIte]
        omega
      · rw [Finset.card_insert_of_notMem hmem]
        simp only [hmem, ↓reduceIte]
        omega
  simpa [revisitCount] using haux k (le_refl k)

/-- Backwards reversed list of edge labels of `w : Fin k ↪ Fin d`. -/
def revLabels (w : Fin k ↪ Fin d) : List (Fin d) :=
  List.ofFn (fun t : Fin k => w ⟨k - 1 - t.1, by omega⟩)

theorem revLabels_injective : Function.Injective (revLabels (d := d) (k := k)) := by
  intro w₁ w₂ heq
  refine Function.Embedding.ext fun j => ?_
  have hj := j.isLt
  have hget := congrArg (fun l : List (Fin d) => l[k - 1 - j.1]?) heq
  simp only [revLabels, List.getElem?_ofFn] at hget
  have hlt : k - 1 - j.1 < k := by omega
  simp only [hlt, ↓reduceDIte, Option.some.injEq] at hget
  have hidx : (⟨k - 1 - (k - 1 - j.1), by omega⟩ : Fin k) = j := Fin.ext (by dsimp; omega)
  simpa [hidx] using hget

/-- The reversed label list of a surviving trail is a valid `IsEulerWalk` starting at `z_k`. -/
theorem revLabels_isEulerWalk (z₀ : Fin q) (w : Fin k ↪ Fin d)
    (hok : (trailPos B z₀ w k (le_refl k)).isSome)
    (ends : Fin d → Finset (Fin q))
    (hends : ∀ j : Fin k,
      ends (w j) = {trailVertex B z₀ w hok j.castSucc, trailVertex B z₀ w hok j.succ}) :
    IsEulerWalk ends (trailVertex B z₀ w hok ⟨k, Nat.lt_succ_self k⟩)
      (Finset.univ.image w) (revLabels w) := by
  have haux : ∀ (m : ℕ) (hm : m ≤ k),
      IsEulerWalk ends (trailVertex B z₀ w hok ⟨m, by omega⟩)
        ((Finset.univ : Finset (Fin m)).image (fun t => w ⟨t.1, by omega⟩))
        (List.ofFn (fun t : Fin m => w ⟨m - 1 - t.1, by omega⟩)) := by
    intro m
    induction m with
    | zero =>
      intro _
      simp [IsEulerWalk]
    | succ n ih =>
      intro hn
      let U : Finset (Fin d) :=
        (Finset.univ : Finset (Fin (n + 1))).image (fun t => w ⟨t.1, by omega⟩)
      let U' : Finset (Fin d) :=
        (Finset.univ : Finset (Fin n)).image (fun t => w ⟨t.1, by omega⟩)
      let p : Fin d := w ⟨n, by omega⟩
      have hlist :
          List.ofFn (fun t : Fin (n + 1) => w ⟨n + 1 - 1 - t.1, by omega⟩) =
            p :: List.ofFn (fun t : Fin n => w ⟨n - 1 - t.1, by omega⟩) := by
        rw [List.ofFn_succ]
        simp only [Fin.val_zero, Fin.val_succ, Nat.add_sub_cancel, Nat.sub_zero]
        congr 1
        congr 1
        funext t
        congr 1
        have := t.isLt
        exact Fin.ext (by dsimp; omega)
      have hpU : p ∈ U := Finset.mem_image.mpr ⟨⟨n, by omega⟩, Finset.mem_univ _, rfl⟩
      have hUerase : U.erase p = U' := by
        ext x
        simp only [U, U', p, Finset.mem_erase, Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hne, ⟨t, rfl⟩⟩
          have htne : t.1 ≠ n := by
            intro htn
            apply hne
            congr 1
            exact Fin.ext htn
          exact ⟨⟨t.1, by omega⟩, rfl⟩
        · rintro ⟨t, rfl⟩
          refine ⟨?_, ⟨⟨t.1, by omega⟩, rfl⟩⟩
          intro heq
          have hv := congrArg Fin.val (w.injective heq)
          dsimp at hv
          omega
      have hend_p : ends p =
          {trailVertex B z₀ w hok ⟨n, by omega⟩, trailVertex B z₀ w hok ⟨n + 1, by omega⟩} :=
        hends ⟨n, by omega⟩
      have hne_end : trailVertex B z₀ w hok ⟨n, by omega⟩ ≠
          trailVertex B z₀ w hok ⟨n + 1, by omega⟩ :=
        (trailVertex_doubleton B z₀ w hok ⟨n, by omega⟩).1
      rw [hlist]
      refine ⟨hpU, ?_, trailVertex B z₀ w hok ⟨n, by omega⟩, ?_, hne_end, ?_⟩
      · rw [hend_p]; simp
      · rw [hend_p]; simp
      · rw [hUerase]
        exact ih (by omega)
  simpa [revLabels] using haux k (le_refl k)

end SurvivingTrail

/-! ## Resolution uniqueness & Eq. (10) on repeatable diagonal boards -/

private theorem neg_one_pow_of_mod_two (n : ℕ) :
    (-1 : ℤ) ^ n = if n % 2 = 0 then 1 else -1 := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, ih]
    split_ifs <;> omega

/-- Resolution uniqueness for good trails sharing the same `(type, endpoint, label set, negative labels)`. -/
private theorem goodTrail_resolution_unique {d a q k R : ℕ}
    (core : CoreContract) (hd0 : 0 < d) (ha : 2 ≤ a)
    (B : Board d (fun _ => a) q) (hB : B.IsRepeatable)
    {z₁ z₂ : Fin q} {w₁ w₂ : Fin k ↪ Fin d}
    (hg₁ : IsGoodTrail B hd0 R z₁ w₁) (hg₂ : IsGoodTrail B hd0 R z₂ w₂)
    (htype : rowType B hd0 z₁ = rowType B hd0 z₂)
    (hend : trailVertex B z₁ w₁ hg₁.2.2.1 ⟨k, Nat.lt_succ_self k⟩ =
            trailVertex B z₂ w₂ hg₂.2.2.1 ⟨k, Nat.lt_succ_self k⟩)
    (hS : Finset.univ.image w₁ = Finset.univ.image w₂)
    (hneg : (negIdx k).image w₁ = (negIdx k).image w₂) :
    z₁ = z₂ ∧
      ∀ (j₁ j₂ : Fin k), w₁ j₁ = w₂ j₂ →
        B (trailVertex B z₁ w₁ hg₁.2.2.1 j₁.castSucc) (w₁ j₁) =
        B (trailVertex B z₂ w₂ hg₂.2.2.1 j₂.castSucc) (w₂ j₂) := by
  classical
  let i : Fin d := rowType B hd0 z₁
  let S : Finset (Fin d) := Finset.univ.image w₁
  let neg : Finset (Fin d) := (negIdx k).image w₁
  let pos : Finset (Fin d) := (posIdx k).image w₁
  have hi_not_S : i ∉ S := by
    intro hm
    rcases Finset.mem_image.mp hm with ⟨j, _, hj⟩
    exact hg₁.2.1 j hj
  have hpos_neg_disj : Disjoint pos neg := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    rcases Finset.mem_image.mp hp1 with ⟨j₁, hj₁, rfl⟩
    rcases Finset.mem_image.mp hp2 with ⟨j₂, hj₂, heq⟩
    have hjeq : j₂ = j₁ := w₁.injective heq
    subst hjeq
    have h0 := (Finset.mem_filter.mp hj₁).2
    have h1 := (Finset.mem_filter.mp hj₂).2
    omega
  have hpos_union_neg : pos ∪ neg = S := by
    ext p
    simp only [pos, neg, S, posIdx, negIdx, Finset.mem_union, Finset.mem_image,
      Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (⟨j, _, rfl⟩ | ⟨j, _, rfl⟩) <;> exact ⟨j, rfl⟩
    · rintro ⟨j, rfl⟩
      by_cases hm : (k - 1 - j.1) % 2 = 0
      · exact Or.inl ⟨j, hm, rfl⟩
      · exact Or.inr ⟨j, by omega, rfl⟩
  have hpos_eq2 : (posIdx k).image w₂ = pos := by
    have hdisj2 : Disjoint ((posIdx k).image w₂) ((negIdx k).image w₂) := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      rcases Finset.mem_image.mp hp1 with ⟨j₁, hj₁, rfl⟩
      rcases Finset.mem_image.mp hp2 with ⟨j₂, hj₂, heq⟩
      have hjeq : j₂ = j₁ := w₂.injective heq
      subst hjeq
      have h0 := (Finset.mem_filter.mp hj₁).2
      have h1 := (Finset.mem_filter.mp hj₂).2
      omega
    have hunion2 : (posIdx k).image w₂ ∪ (negIdx k).image w₂ = S := by
      dsimp only [S]
      rw [hS]
      ext p
      simp only [posIdx, negIdx, Finset.mem_union, Finset.mem_image,
        Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro (⟨j, _, rfl⟩ | ⟨j, _, rfl⟩) <;> exact ⟨j, rfl⟩
      · rintro ⟨j, rfl⟩
        by_cases hm : (k - 1 - j.1) % 2 = 0
        · exact Or.inl ⟨j, hm, rfl⟩
        · exact Or.inr ⟨j, by omega, rfl⟩
    ext p
    constructor
    · intro hp
      have hpS : p ∈ S := by rw [← hunion2]; exact Finset.mem_union_left _ hp
      have hpnot : p ∉ neg := by
        dsimp only [neg]
        rw [hneg]
        exact Finset.disjoint_left.mp hdisj2 hp
      rw [← hpos_union_neg] at hpS
      exact (Finset.mem_union.mp hpS).resolve_right hpnot
    · intro hp
      have hpS : p ∈ S := by rw [← hpos_union_neg]; exact Finset.mem_union_left _ hp
      have hpnot : p ∉ (negIdx k).image w₂ := by
        rw [← hneg]
        exact Finset.disjoint_left.mp hpos_neg_disj hp
      rw [← hunion2] at hpS
      exact (Finset.mem_union.mp hpS).resolve_right hpnot
  -- Color functions on `S` for the two trails.
  let c₁ : Fin d → Fin a := fun p =>
    if hp : ∃ j : Fin k, w₁ j = p then
      B (trailVertex B z₁ w₁ hg₁.2.2.1 (Classical.choose hp).castSucc) p
    else ⟨0, by omega⟩
  let c₂ : Fin d → Fin a := fun p =>
    if hp : ∃ j : Fin k, w₂ j = p then
      B (trailVertex B z₂ w₂ hg₂.2.2.1 (Classical.choose hp).castSucc) p
    else ⟨0, by omega⟩
  have hc₁_eq : ∀ j : Fin k,
      c₁ (w₁ j) = B (trailVertex B z₁ w₁ hg₁.2.2.1 j.castSucc) (w₁ j) := by
    intro j
    have hex : ∃ j' : Fin k, w₁ j' = w₁ j := ⟨j, rfl⟩
    have hch : Classical.choose hex = j := w₁.injective (Classical.choose_spec hex)
    simp only [c₁, hex, ↓reduceDIte, hch]
  have hc₂_eq : ∀ j : Fin k,
      c₂ (w₂ j) = B (trailVertex B z₂ w₂ hg₂.2.2.1 j.castSucc) (w₂ j) := by
    intro j
    have hex : ∃ j' : Fin k, w₂ j' = w₂ j := ⟨j, rfl⟩
    have hch : Classical.choose hex = j := w₂.injective (Classical.choose_spec hex)
    simp only [c₂, hex, ↓reduceDIte, hch]
  -- Singleton color indicator identity for typed starts `z₁, z₂`.
  have hsing₁ : ∀ r : Fin q,
      B.colorInd i (B z₁ i) r = (if r = z₁ then (1 : ℤ) else 0) := by
    intro r
    have h1 : (B.colorClass i (B z₁ i)).card = 1 :=
      (isTyped_iff_card_colorClass_eq_one B core hB i z₁).mp (rowType_spec B hd0 hg₁.1)
    obtain ⟨u, hu⟩ := Finset.card_eq_one.mp h1
    have hz1_mem : z₁ ∈ B.colorClass i (B z₁ i) := by simp [Board.colorClass]
    rw [hu] at hz1_mem
    have huz : u = z₁ := (Finset.mem_singleton.mp hz1_mem).symm
    rw [huz] at hu
    have hiff : B r i = B z₁ i ↔ r = z₁ := by
      have hm : r ∈ B.colorClass i (B z₁ i) ↔ r = z₁ := by rw [hu]; simp
      simpa [Board.colorClass] using hm
    unfold Board.colorInd
    simp [hiff]
  have hsing₂ : ∀ r : Fin q,
      B.colorInd i (B z₂ i) r = (if r = z₂ then (1 : ℤ) else 0) := by
    intro r
    have ht2 : B.IsTyped i z₂ := by
      dsimp only [i]
      rw [htype]
      exact rowType_spec B hd0 hg₂.1
    have h1 : (B.colorClass i (B z₂ i)).card = 1 :=
      (isTyped_iff_card_colorClass_eq_one B core hB i z₂).mp ht2
    obtain ⟨u, hu⟩ := Finset.card_eq_one.mp h1
    have hz2_mem : z₂ ∈ B.colorClass i (B z₂ i) := by simp [Board.colorClass]
    rw [hu] at hz2_mem
    have huz : u = z₂ := (Finset.mem_singleton.mp hz2_mem).symm
    rw [huz] at hu
    have hiff : B r i = B z₂ i ↔ r = z₂ := by
      have hm : r ∈ B.colorClass i (B z₂ i) ↔ r = z₂ := by rw [hu]; simp
      simpa [Board.colorClass] using hm
    unfold Board.colorInd
    simp [hiff]
  -- Rewrite the alternating sum of a trail as `∑_{p ∈ pos} - ∑_{p ∈ neg}`.
  have hsum_trail₁ : ∀ r : Fin q,
      ∑ j : Fin k, (-1 : ℤ) ^ (k - 1 - j.1) *
          B.colorInd (w₁ j) (B (trailVertex B z₁ w₁ hg₁.2.2.1 j.castSucc) (w₁ j)) r =
        (∑ p ∈ pos, B.colorInd p (c₁ p) r) - (∑ p ∈ neg, B.colorInd p (c₁ p) r) := by
    intro r
    have hpart : (Finset.univ : Finset (Fin k)) = posIdx k ∪ negIdx k := by
      ext j
      simp only [posIdx, negIdx, Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and,
        true_iff]
      omega
    have hdisj_idx : Disjoint (posIdx k) (negIdx k) := by
      rw [Finset.disjoint_left]
      intro j h1 h2
      have := (Finset.mem_filter.mp h1).2
      have := (Finset.mem_filter.mp h2).2
      omega
    rw [hpart, Finset.sum_union hdisj_idx]
    have hpos_sum :
        ∑ j ∈ posIdx k, (-1 : ℤ) ^ (k - 1 - j.1) *
            B.colorInd (w₁ j) (B (trailVertex B z₁ w₁ hg₁.2.2.1 j.castSucc) (w₁ j)) r =
          ∑ p ∈ pos, B.colorInd p (c₁ p) r := by
      rw [Finset.sum_image (fun j₁ _ j₂ _ h => w₁.injective h)]
      refine Finset.sum_congr rfl ?_
      intro j hj
      have hm : (k - 1 - j.1) % 2 = 0 := (Finset.mem_filter.mp hj).2
      rw [neg_one_pow_of_mod_two, hc₁_eq j]
      simp [hm]
    have hneg_sum :
        ∑ j ∈ negIdx k, (-1 : ℤ) ^ (k - 1 - j.1) *
            B.colorInd (w₁ j) (B (trailVertex B z₁ w₁ hg₁.2.2.1 j.castSucc) (w₁ j)) r =
          - ∑ p ∈ neg, B.colorInd p (c₁ p) r := by
      rw [Finset.sum_image (fun j₁ _ j₂ _ h => w₁.injective h), ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl ?_
      intro j hj
      have hm : (k - 1 - j.1) % 2 = 1 := (Finset.mem_filter.mp hj).2
      have hm0 : ¬ ((k - 1 - j.1) % 2 = 0) := by omega
      rw [neg_one_pow_of_mod_two, hc₁_eq j]
      simp [hm0]
    rw [hpos_sum, hneg_sum]
    ring
  have hsum_trail₂ : ∀ r : Fin q,
      ∑ j : Fin k, (-1 : ℤ) ^ (k - 1 - j.1) *
          B.colorInd (w₂ j) (B (trailVertex B z₂ w₂ hg₂.2.2.1 j.castSucc) (w₂ j)) r =
        (∑ p ∈ pos, B.colorInd p (c₂ p) r) - (∑ p ∈ neg, B.colorInd p (c₂ p) r) := by
    intro r
    have hpart : (Finset.univ : Finset (Fin k)) = posIdx k ∪ negIdx k := by
      ext j
      simp only [posIdx, negIdx, Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and,
        true_iff]
      omega
    have hdisj_idx : Disjoint (posIdx k) (negIdx k) := by
      rw [Finset.disjoint_left]
      intro j h1 h2
      have := (Finset.mem_filter.mp h1).2
      have := (Finset.mem_filter.mp h2).2
      omega
    rw [hpart, Finset.sum_union hdisj_idx]
    have hpos_sum :
        ∑ j ∈ posIdx k, (-1 : ℤ) ^ (k - 1 - j.1) *
            B.colorInd (w₂ j) (B (trailVertex B z₂ w₂ hg₂.2.2.1 j.castSucc) (w₂ j)) r =
          ∑ p ∈ pos, B.colorInd p (c₂ p) r := by
      rw [← hpos_eq2, Finset.sum_image (fun j₁ _ j₂ _ h => w₂.injective h)]
      refine Finset.sum_congr rfl ?_
      intro j hj
      have hm : (k - 1 - j.1) % 2 = 0 := (Finset.mem_filter.mp hj).2
      rw [neg_one_pow_of_mod_two, hc₂_eq j]
      simp [hm]
    have hneg_sum :
        ∑ j ∈ negIdx k, (-1 : ℤ) ^ (k - 1 - j.1) *
            B.colorInd (w₂ j) (B (trailVertex B z₂ w₂ hg₂.2.2.1 j.castSucc) (w₂ j)) r =
          - ∑ p ∈ neg, B.colorInd p (c₂ p) r := by
      rw [show neg = (negIdx k).image w₂ from hneg,
        Finset.sum_image (fun j₁ _ j₂ _ h => w₂.injective h), ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl ?_
      intro j hj
      have hm : (k - 1 - j.1) % 2 = 1 := (Finset.mem_filter.mp hj).2
      have hm0 : ¬ ((k - 1 - j.1) % 2 = 0) := by omega
      rw [neg_one_pow_of_mod_two, hc₂_eq j]
      simp [hm0]
    rw [hpos_sum, hneg_sum]
    ring
  -- Construct the two secrets `x, y : HammingVertex d (fun _ => a)` and apply `B.Resolves`!
  let c0 : Fin a := ⟨0, by omega⟩
  let x : HammingVertex d (fun _ => a) := fun p =>
    if p = i then (if k % 2 = 0 then B z₁ i else B z₂ i)
    else if p ∈ pos then c₁ p
    else if p ∈ neg then c₂ p
    else c0
  let y : HammingVertex d (fun _ => a) := fun p =>
    if p = i then (if k % 2 = 0 then B z₂ i else B z₁ i)
    else if p ∈ pos then c₂ p
    else if p ∈ neg then c₁ p
    else c0
  have hxy : x = y := by
    apply hB.1
    intro r
    have hZ : (B.agreements x r : ℤ) = (B.agreements y r : ℤ) := by
      rw [B.agreements_eq_sum_colorInd x r, B.agreements_eq_sum_colorInd y r]
      have hsplit : ∀ f : Fin d → ℤ,
          ∑ p : Fin d, f p =
            f i + (∑ p ∈ pos, f p) + (∑ p ∈ neg, f p) +
              ∑ p ∈ Finset.univ \ (insert i S), f p := by
        intro f
        have h1 : Finset.univ = insert i S ∪ (Finset.univ \ insert i S) :=
          (Finset.union_sdiff_of_subset (Finset.subset_univ _)).symm
        conv_lhs => rw [h1]
        rw [Finset.sum_union Finset.disjoint_sdiff,
          Finset.sum_insert hi_not_S, ← hpos_union_neg,
          Finset.sum_union hpos_neg_disj]
        ring
      rw [hsplit (fun p => B.colorInd p (x p) r), hsplit (fun p => B.colorInd p (y p) r)]
      have hrest :
          ∑ p ∈ Finset.univ \ insert i S, B.colorInd p (x p) r =
            ∑ p ∈ Finset.univ \ insert i S, B.colorInd p (y p) r := by
        refine Finset.sum_congr rfl ?_
        intro p hp
        have hnot : p ∉ insert i S := (Finset.mem_sdiff.mp hp).2
        have hpi : p ≠ i := fun h => hnot (Finset.mem_insert.mpr (Or.inl h))
        have hpS : p ∉ S := fun h => hnot (Finset.mem_insert.mpr (Or.inr h))
        have hppos : p ∉ pos := fun h => hpS (hpos_union_neg ▸ Finset.mem_union_left _ h)
        have hpneg : p ∉ neg := fun h => hpS (hpos_union_neg ▸ Finset.mem_union_right _ h)
        simp [x, y, hpi, hppos, hpneg]
      have hpos_x : ∑ p ∈ pos, B.colorInd p (x p) r = ∑ p ∈ pos, B.colorInd p (c₁ p) r := by
        refine Finset.sum_congr rfl ?_
        intro p hp
        have hpi : p ≠ i := fun h => hi_not_S (h ▸ (hpos_union_neg ▸ Finset.mem_union_left _ hp))
        simp [x, hpi, hp]
      have hpos_y : ∑ p ∈ pos, B.colorInd p (y p) r = ∑ p ∈ pos, B.colorInd p (c₂ p) r := by
        refine Finset.sum_congr rfl ?_
        intro p hp
        have hpi : p ≠ i := fun h => hi_not_S (h ▸ (hpos_union_neg ▸ Finset.mem_union_left _ hp))
        simp [y, hpi, hp]
      have hneg_x : ∑ p ∈ neg, B.colorInd p (x p) r = ∑ p ∈ neg, B.colorInd p (c₂ p) r := by
        refine Finset.sum_congr rfl ?_
        intro p hp
        have hpi : p ≠ i := fun h => hi_not_S (h ▸ (hpos_union_neg ▸ Finset.mem_union_right _ hp))
        have hnp : p ∉ pos := Finset.disjoint_right.mp hpos_neg_disj hp
        simp [x, hpi, hnp, hp]
      have hneg_y : ∑ p ∈ neg, B.colorInd p (y p) r = ∑ p ∈ neg, B.colorInd p (c₁ p) r := by
        refine Finset.sum_congr rfl ?_
        intro p hp
        have hpi : p ≠ i := fun h => hi_not_S (h ▸ (hpos_union_neg ▸ Finset.mem_union_right _ hp))
        have hnp : p ∉ pos := Finset.disjoint_right.mp hpos_neg_disj hp
        simp [y, hpi, hnp, hp]
      rw [hrest, hpos_x, hpos_y, hneg_x, hneg_y]
      have ht1 := trail_telescope B z₁ w₁ hg₁.2.2.1 r k (le_refl k)
      have ht2 := trail_telescope B z₂ w₂ hg₂.2.2.1 r k (le_refl k)
      simp only [Fin.eta] at ht1 ht2
      have hcast1 :
          ∑ j : Fin k, (-1 : ℤ) ^ (k - 1 - j.1) *
              B.colorInd (w₁ j) (B (trailVertex B z₁ w₁ hg₁.2.2.1 ⟨j.1, by omega⟩) (w₁ j)) r =
            (∑ p ∈ pos, B.colorInd p (c₁ p) r) - (∑ p ∈ neg, B.colorInd p (c₁ p) r) :=
        hsum_trail₁ r
      have hcast2 :
          ∑ j : Fin k, (-1 : ℤ) ^ (k - 1 - j.1) *
              B.colorInd (w₂ j) (B (trailVertex B z₂ w₂ hg₂.2.2.1 ⟨j.1, by omega⟩) (w₂ j)) r =
            (∑ p ∈ pos, B.colorInd p (c₂ p) r) - (∑ p ∈ neg, B.colorInd p (c₂ p) r) :=
        hsum_trail₂ r
      rw [hend] at ht1
      rw [hcast1, ← hsing₁ r] at ht1
      rw [hcast2, ← hsing₂ r] at ht2
      have heq_t := ht1.symm.trans ht2
      rw [neg_one_pow_of_mod_two] at heq_t
      simp only [x, y, ↓reduceIte]
      split_ifs at heq_t ⊢ <;> linarith
    exact Int.ofNat.inj hZ
  -- Read off `z₁ = z₂` and `c₁ p = c₂ p` for all `p ∈ S`.
  have hz_eq : z₁ = z₂ := by
    have hxi : x i = y i := congrFun hxy i
    simp only [x, y, ↓reduceIte] at hxi
    have hcol : B z₁ i = B z₂ i := by
      split_ifs at hxi with hmod
      · exact hxi
      · exact hxi.symm
    have h1 : (B.colorClass i (B z₁ i)).card = 1 :=
      (isTyped_iff_card_colorClass_eq_one B core hB i z₁).mp (rowType_spec B hd0 hg₁.1)
    obtain ⟨u, hu⟩ := Finset.card_eq_one.mp h1
    have hm1 : z₁ ∈ B.colorClass i (B z₁ i) := by simp [Board.colorClass]
    have hm2 : z₂ ∈ B.colorClass i (B z₁ i) := by simp [Board.colorClass, hcol]
    rw [hu] at hm1 hm2
    exact (Finset.mem_singleton.mp hm1).trans (Finset.mem_singleton.mp hm2).symm
  refine ⟨hz_eq, ?_⟩
  intro j₁ j₂ hw
  have hpS : w₁ j₁ ∈ S := Finset.mem_image.mpr ⟨j₁, Finset.mem_univ _, rfl⟩
  have hpi : w₁ j₁ ≠ i := fun h => hi_not_S (h ▸ hpS)
  have hxp : x (w₁ j₁) = y (w₁ j₁) := congrFun hxy (w₁ j₁)
  rw [← hpos_union_neg] at hpS
  rcases Finset.mem_union.mp hpS with hpp | hpn
  · simp only [x, y, hpi, hpp, ↓reduceIte] at hxp
    rw [← hc₁_eq j₁, hxp, hw, hc₂_eq j₂]
  · have hnp : w₁ j₁ ∉ pos := Finset.disjoint_right.mp hpos_neg_disj hpn
    simp only [x, y, hpi, hnp, hpn, ↓reduceIte] at hxp
    rw [← hc₁_eq j₁, ← hxp, hw, hc₂_eq j₂]

/-- Main integer inequality behind Eq. (10) on any repeatable diagonal board with `q ≤ 2 * a`. -/
theorem repeatable_board_eq10_nat (core : CoreContract) {d a q : ℕ}
    (hd : 64 ≤ d) (ha : 2 ≤ a) (B : Board d (fun _ => a) q) (hB : B.IsRepeatable) (hq : q ≤ 2 * a) :
    let k : ℕ := d / 32
    let R : ℕ := k / 8
    (2 * a - q) * (k / 2).factorial * (k - k / 2).factorial ≤ 4 * a * k ^ (2 * R + 1) := by
  classical
  intro k R
  have hd0 : 0 < d := by omega
  have hk2 : 2 ≤ k := by dsimp [k]; omega
  have hkd : k ≤ d := by dsimp [k]; omega
  let Good := goodTrails B hd0 k R
  have hGood_lb : (typedRows B).card * d.descFactorial k ≤ 2 * Good.card :=
    card_goodTrails_ge B core hd hB hq
  let trailEnd : Fin q × (Fin k ↪ Fin d) → Fin q := fun x =>
    if h : (trailPos B x.1 x.2 k (le_refl k)).isSome then
      trailVertex B x.1 x.2 h ⟨k, Nat.lt_succ_self k⟩
    else x.1
  let trailData : Fin q × (Fin k ↪ Fin d) →
      Fin d × Fin q × Finset (Fin d) × Finset (Fin d) := fun x =>
    (rowType B hd0 x.1, trailEnd x, Finset.univ.image x.2, (negIdx k).image x.2)
  -- Bound the size of each fiber of `trailData` in `Good` by `k ^ (2 * R + 1)` using Lemma 8.3!
  have hFiber_le : ∀ τ ∈ Good.image trailData,
      (Good.filter (fun x => trailData x = τ)).card ≤ k ^ (2 * R + 1) := by
    intro τ hτ
    rcases Finset.mem_image.mp hτ with ⟨x₀, hx₀, rfl⟩
    have hg₀ : IsGoodTrail B hd0 R x₀.1 x₀.2 := (Finset.mem_filter.mp hx₀).2
    let S : Finset (Fin d) := Finset.univ.image x₀.2
    let endpt : Fin q := trailVertex B x₀.1 x₀.2 hg₀.2.2.1 ⟨k, Nat.lt_succ_self k⟩
    have hSk : S.card = k := by
      rw [Finset.card_image_of_injective _ x₀.2.injective, Finset.card_univ, Fintype.card_fin]
    -- Fixed 2-element edge endpoints for every `p ∈ S` determined by `x₀`.
    let ends : Fin d → Finset (Fin q) := fun p =>
      if h : ∃ j : Fin k, x₀.2 j = p then
        B.colorClass p (B (trailVertex B x₀.1 x₀.2 hg₀.2.2.1 (Classical.choose h).castSucc) p)
      else ∅
    have hends_x0 : ∀ j : Fin k,
        ends (x₀.2 j) =
          {trailVertex B x₀.1 x₀.2 hg₀.2.2.1 j.castSucc,
           trailVertex B x₀.1 x₀.2 hg₀.2.2.1 j.succ} := by
      intro j
      have hex : ∃ j' : Fin k, x₀.2 j' = x₀.2 j := ⟨j, rfl⟩
      have hch : Classical.choose hex = j := x₀.2.injective (Classical.choose_spec hex)
      simp only [ends, hex, ↓reduceDIte, hch]
      exact (trailVertex_doubleton B x₀.1 x₀.2 hg₀.2.2.1 j).2
    have hcard2 : ∀ p ∈ S, (ends p).card = 2 := by
      intro p hp
      rcases Finset.mem_image.mp hp with ⟨j, _, rfl⟩
      rw [hends_x0 j, Finset.card_pair (trailVertex_doubleton B x₀.1 x₀.2 hg₀.2.2.1 j).1]
    have hV_eq : S.biUnion ends = Finset.univ.image (trailVertex B x₀.1 x₀.2 hg₀.2.2.1) := by
      ext v
      simp only [S, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨p, ⟨j, rfl⟩, hv⟩
        rw [hends_x0 j] at hv
        rcases Finset.mem_insert.mp hv with rfl | hv'
        · exact ⟨j.castSucc, rfl⟩
        · exact ⟨j.succ, (Finset.mem_singleton.mp hv').symm⟩
      · rintro ⟨m, rfl⟩
        by_cases hm : m.1 < k
        · refine ⟨x₀.2 ⟨m.1, hm⟩, ⟨⟨m.1, hm⟩, rfl⟩, ?_⟩
          rw [hends_x0 ⟨m.1, hm⟩]
          have hcast : (⟨m.1, hm⟩ : Fin k).castSucc = m := Fin.ext rfl
          simp [hcast]
        · have hmk : m.1 = k := by omega
          let jlast : Fin k := ⟨k - 1, by omega⟩
          refine ⟨x₀.2 jlast, ⟨jlast, rfl⟩, ?_⟩
          rw [hends_x0 jlast]
          have hsucc : jlast.succ = m := Fin.ext (by dsimp [jlast]; omega)
          simp [hsucc]
    have hR_cond : k + 1 ≤ (S.biUnion ends).card + R := by
      rw [hV_eq]
      have hsum := card_trailVertices_add_revisitCount B x₀.1 x₀.2 hg₀.2.2.1
      have hle := hg₀.2.2.2
      omega
    have hex_walk : ∃ l₀ : List (Fin d), IsEulerWalk ends endpt S l₀ :=
      ⟨revLabels x₀.2, revLabels_isEulerWalk B x₀.1 x₀.2 hg₀.2.2.1 ends hends_x0⟩
    -- Every `x` in the fiber has `x.1 = x₀.1` and `IsEulerWalk ends endpt S (revLabels x.2)`.
    let Fib := Good.filter (fun x => trailData x = trailData x₀)
    have hFib_props : ∀ x ∈ Fib, x.1 = x₀.1 ∧ IsEulerWalk ends endpt S (revLabels x.2) := by
      intro x hx
      have hxG : x ∈ Good := (Finset.mem_filter.mp hx).1
      have hdata : trailData x = trailData x₀ := (Finset.mem_filter.mp hx).2
      have hgx : IsGoodTrail B hd0 R x.1 x.2 := (Finset.mem_filter.mp hxG).2
      simp only [trailData, Prod.mk.injEq] at hdata
      rcases hdata with ⟨htype, hend_raw, hSeq, hnegeq⟩
      have hend_eq :
          trailVertex B x.1 x.2 hgx.2.2.1 ⟨k, Nat.lt_succ_self k⟩ = endpt := by
        simpa [trailEnd, hgx.2.2.1, hg₀.2.2.1, endpt] using hend_raw
      obtain ⟨hz_eq, hcol_eq⟩ :=
        goodTrail_resolution_unique core hd0 ha B hB hgx hg₀ htype hend_eq hSeq hnegeq
      refine ⟨hz_eq, ?_⟩
      have hends_x : ∀ j : Fin k,
          ends (x.2 j) =
            {trailVertex B x.1 x.2 hgx.2.2.1 j.castSucc,
             trailVertex B x.1 x.2 hgx.2.2.1 j.succ} := by
        intro j
        have hmemS : x.2 j ∈ Finset.univ.image x₀.2 := by
          rw [← hSeq]; exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩
        rcases Finset.mem_image.mp hmemS with ⟨j₀, _, hj₀⟩
        have hex : ∃ j' : Fin k, x₀.2 j' = x.2 j := ⟨j₀, hj₀⟩
        have hch : Classical.choose hex = j₀ := x₀.2.injective ((Classical.choose_spec hex).trans hj₀.symm)
        simp only [ends, hex, ↓reduceDIte, hch]
        have hcol := hcol_eq j j₀ hj₀.symm
        rw [hj₀] at hcol
        rw [← hcol]
        exact (trailVertex_doubleton B x.1 x.2 hgx.2.2.1 j).2
      have hwalk := revLabels_isEulerWalk B x.1 x.2 hgx.2.2.1 ends hends_x
      rw [hend_eq, hSeq] at hwalk
      exact hwalk
    let F : Finset (List (Fin d)) := Fib.image (fun x => revLabels x.2)
    have hFib_eq_F : Fib.card = F.card := by
      symm
      refine Finset.card_image_of_injOn ?_
      intro x₁ hx₁ x₂ hx₂ heq
      have h1 := (hFib_props x₁ hx₁).1
      have h2 := (hFib_props x₂ hx₂).1
      exact Prod.ext (h1.trans h2.symm) (revLabels_injective heq)
    have hF_euler : ∀ l ∈ F, IsEulerWalk ends endpt S l := by
      intro l hl
      rcases Finset.mem_image.mp hl with ⟨x, hx, rfl⟩
      exact (hFib_props x hx).2
    rw [show Good.filter (fun x => trailData x = trailData x₀) = Fib from rfl, hFib_eq_F]
    exact card_eulerWalks_le (by omega) hSk hcard2 hex_walk hR_cond F hF_euler
  -- Bound the cardinality of `Good.image trailData` by `d * q * (d - 1).choose k * k.choose (k / 2)`.
  let DataSpace : Finset (Fin d × Fin q × Finset (Fin d) × Finset (Fin d)) :=
    (Finset.univ : Finset (Fin d)).biUnion fun i =>
      (Finset.univ : Finset (Fin q)).biUnion fun endpt =>
        ((Finset.univ.erase i).powersetCard k).biUnion fun S =>
          (S.powersetCard (k / 2)).image fun neg => (i, endpt, S, neg)
  have himg_sub : Good.image trailData ⊆ DataSpace := by
    intro τ hτ
    rcases Finset.mem_image.mp hτ with ⟨x, hx, rfl⟩
    have hgx : IsGoodTrail B hd0 R x.1 x.2 := (Finset.mem_filter.mp hx).2
    refine Finset.mem_biUnion.mpr ⟨rowType B hd0 x.1, Finset.mem_univ _, ?_⟩
    refine Finset.mem_biUnion.mpr ⟨trailEnd x, Finset.mem_univ _, ?_⟩
    refine Finset.mem_biUnion.mpr ⟨Finset.univ.image x.2, ?_, ?_⟩
    · refine Finset.mem_powersetCard.mpr ⟨?_, ?_⟩
      · intro p hp
        rcases Finset.mem_image.mp hp with ⟨j, _, rfl⟩
        exact Finset.mem_erase.mpr ⟨hgx.2.1 j, Finset.mem_univ _⟩
      · rw [Finset.card_image_of_injective _ x.2.injective, Finset.card_univ, Fintype.card_fin]
    · refine Finset.mem_image.mpr ⟨(negIdx k).image x.2, ?_, rfl⟩
      refine Finset.mem_powersetCard.mpr ⟨Finset.image_subset_image (Finset.subset_univ _), ?_⟩
      rw [Finset.card_image_of_injective _ x.2.injective, card_negIdx k]
  have hDataSpace_card : DataSpace.card ≤ d * q * (d - 1).choose k * k.choose (k / 2) := by
    have hstep1 : DataSpace.card ≤
        ∑ i : Fin d, ∑ _endpt : Fin q,
          ∑ S ∈ (Finset.univ.erase i).powersetCard k, (S.powersetCard (k / 2)).card := by
      refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun i _ => ?_)
      refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ => ?_)
      refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun S _ => Finset.card_image_le)
    have hstep2 :
        ∑ i : Fin d, ∑ _endpt : Fin q,
            ∑ S ∈ (Finset.univ.erase i).powersetCard k, (S.powersetCard (k / 2)).card =
          d * q * (d - 1).choose k * k.choose (k / 2) := by
      have hinner : ∀ i : Fin d,
          ∑ S ∈ (Finset.univ.erase i).powersetCard k, (S.powersetCard (k / 2)).card =
            (d - 1).choose k * k.choose (k / 2) := by
        intro i
        have hS : ∀ S ∈ (Finset.univ.erase i).powersetCard k,
            (S.powersetCard (k / 2)).card = k.choose (k / 2) := by
          intro S hS
          rw [Finset.card_powersetCard, (Finset.mem_powersetCard.mp hS).2]
        rw [Finset.sum_congr rfl hS, Finset.sum_const, Finset.card_powersetCard,
          Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
          smul_eq_mul]
      simp only [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      ring
    exact hstep1.trans (le_of_eq hstep2)
  -- Upper bound on `Good.card` by summing over fibers.
  have hGood_ub : Good.card ≤ d * q * (d - 1).choose k * k.choose (k / 2) * k ^ (2 * R + 1) := by
    rw [Finset.card_eq_sum_card_fiberwise (f := trailData) (t := Good.image trailData)
      (fun x hx => Finset.mem_image_of_mem trailData hx)]
    calc
      ∑ τ ∈ Good.image trailData, (Good.filter (fun x => trailData x = τ)).card
          ≤ ∑ _τ ∈ Good.image trailData, k ^ (2 * R + 1) := Finset.sum_le_sum hFiber_le
      _ = (Good.image trailData).card * k ^ (2 * R + 1) := by simp
      _ ≤ DataSpace.card * k ^ (2 * R + 1) :=
          Nat.mul_le_mul_right _ (Finset.card_le_card himg_sub)
      _ ≤ (d * q * (d - 1).choose k * k.choose (k / 2)) * k ^ (2 * R + 1) :=
          Nat.mul_le_mul_right _ hDataSpace_card
  -- Combine lower and upper bounds on `Good.card` and cancel `d * d.descFactorial k > 0`.
  have hV_ge : d * (2 * a - q) ≤ (typedRows B).card := by
    have hV := typedRows_card_eq_delta_add_excess B core hB hq
    omega
  have hchoose_fact : k.choose (k / 2) * (k / 2).factorial * (k - k / 2).factorial = k.factorial :=
    Nat.choose_mul_factorial_mul_factorial (Nat.div_le_self k 2)
  have hdesc_le : (d - 1).choose k * k.factorial ≤ d.descFactorial k := by
    rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
    have hmono : ∀ n m t : ℕ, n ≤ m → n.descFactorial t ≤ m.descFactorial t := by
      intro n m t hnm
      induction t with
      | zero => simp
      | succ s ih =>
        rw [Nat.descFactorial_succ, Nat.descFactorial_succ]
        exact Nat.mul_le_mul (Nat.sub_le_sub_right hnm s) ih
    exact hmono (d - 1) d k (Nat.sub_le d 1)
  have hprod_le :
      (d * d.descFactorial k) * ((2 * a - q) * (k / 2).factorial * (k - k / 2).factorial) ≤
        (d * d.descFactorial k) * (4 * a * k ^ (2 * R + 1)) := by
    calc
      (d * d.descFactorial k) * ((2 * a - q) * (k / 2).factorial * (k - k / 2).factorial)
          = (d * (2 * a - q) * d.descFactorial k) * ((k / 2).factorial * (k - k / 2).factorial) := by
            ring
      _ ≤ ((typedRows B).card * d.descFactorial k) * ((k / 2).factorial * (k - k / 2).factorial) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hV_ge)
      _ ≤ (2 * Good.card) * ((k / 2).factorial * (k - k / 2).factorial) :=
            Nat.mul_le_mul_right _ hGood_lb
      _ ≤ (2 * (d * q * (d - 1).choose k * k.choose (k / 2) * k ^ (2 * R + 1))) *
            ((k / 2).factorial * (k - k / 2).factorial) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hGood_ub)
      _ = 2 * d * q * ((d - 1).choose k * (k.choose (k / 2) * (k / 2).factorial * (k - k / 2).factorial)) *
            k ^ (2 * R + 1) := by ring
      _ = 2 * d * q * ((d - 1).choose k * k.factorial) * k ^ (2 * R + 1) := by rw [hchoose_fact]
      _ ≤ 2 * d * (2 * a) * d.descFactorial k * k ^ (2 * R + 1) := by
            apply Nat.mul_le_mul_right
            apply Nat.mul_le_mul
            · exact Nat.mul_le_mul_left (2 * d) hq
            · exact hdesc_le
      _ = (d * d.descFactorial k) * (4 * a * k ^ (2 * R + 1)) := by ring
  have hdesc_pos : 0 < d.descFactorial k := by
    have hne : d.descFactorial k ≠ 0 := fun h0 => by
      have hlt := Nat.descFactorial_eq_zero_iff_lt.mp h0
      omega
    omega
  exact Nat.le_of_mul_le_mul_left hprod_le (Nat.mul_pos hd0 hdesc_pos)

/-- **Eq. (10)**: upper bound on `2 - c_d` for every `d ≥ 64`. -/
theorem diag_limit_trail_upper (core : CoreContract) (d : ℕ) (hd : 64 ≤ d)
    (L : ℝ) (hL : HasDiagLimit d L) :
    let k : ℕ := d / 32
    let R : ℕ := k / 8
    2 - L ≤
      (4 * (k : ℝ) ^ (2 * R + 1)) /
        (((k / 2).factorial * (k - k / 2).factorial : ℕ) : ℝ) := by
  intro k R
  let denom : ℕ := (k / 2).factorial * (k - k / 2).factorial
  have hdenom_pos : (0 : ℝ) < (denom : ℝ) := by
    exact_mod_cast Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
  let M : ℝ := (4 * (k : ℝ) ^ (2 * R + 1)) / (denom : ℝ)
  have hM_nonneg : 0 ≤ M := by
    dsimp [M]
    positivity
  have hlb : 2 - M ≤ L := by
    apply core.diag_limit_ge_of_repeatable_lb (by omega) hL
    intro a ha q B hB
    by_cases hq : q ≤ 2 * a
    · have hnat := repeatable_board_eq10_nat core hd ha B hB hq
      have hreal :
          ((2 * a - q : ℕ) : ℝ) * (denom : ℝ) ≤ 4 * (a : ℝ) * (k : ℝ) ^ (2 * R + 1) := by
        have hnat' : (2 * a - q) * denom ≤ 4 * a * k ^ (2 * R + 1) := by
          simpa [denom, mul_assoc] using hnat
        exact_mod_cast hnat'
      have hsub : ((2 * a - q : ℕ) : ℝ) = 2 * (a : ℝ) - (q : ℝ) := by
        rw [Nat.cast_sub hq]; push_cast; ring
      rw [hsub] at hreal
      have hdiv : 2 * (a : ℝ) - (q : ℝ) ≤ M * (a : ℝ) := by
        dsimp [M]
        have hmul : (4 * (k : ℝ) ^ (2 * R + 1)) / (denom : ℝ) * (a : ℝ) =
            (4 * (a : ℝ) * (k : ℝ) ^ (2 * R + 1)) / (denom : ℝ) := by ring
        rw [hmul, le_div_iff₀ hdenom_pos]
        exact hreal
      linarith
    · have hqa : 2 * (a : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : 2 * a ≤ q)
      have ha_nonneg : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg a
      have hMa : 0 ≤ M * (a : ℝ) := mul_nonneg hM_nonneg ha_nonneg
      linarith
  linarith

/-! ## Elementary factorial & logarithm lower bound (`log(1/(2 - c_d)) = Ω(d log d)`) -/

private theorem pow_div_factorial_le_exp (x : ℝ) (hx : 0 ≤ x) (n : ℕ) :
    x ^ n / (n.factorial : ℝ) ≤ Real.exp x := by
  have hmem : n ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.lt_succ_self n)
  have hsingle :
      x ^ n / (n.factorial : ℝ) ≤ ∑ i ∈ Finset.range (n + 1), x ^ i / (i.factorial : ℝ) := by
    refine Finset.single_le_sum (f := fun i => x ^ i / (i.factorial : ℝ)) ?_ hmem
    intro i _
    positivity
  exact hsingle.trans (Real.sum_le_exp_of_nonneg hx (n + 1))

/-- Lower bound `(1 / 1024) * d * log d ≤ log(1 / (2 - L))` for all `d ≥ 32 * 3 ^ 12`. -/
theorem log_gap_ge (core : CoreContract) (d : ℕ) (hd : 32 * 3 ^ 12 ≤ d)
    (L : ℝ) (hL : HasDiagLimit d L) (hLlt : L < 2) :
    (1 / 1024 : ℝ) * ((d : ℝ) * Real.log (d : ℝ)) ≤ Real.log (1 / (2 - L)) := by
  have hd64 : 64 ≤ d := by omega
  let k : ℕ := d / 32
  let R : ℕ := k / 8
  have hk_lb : 3 ^ 12 ≤ k := by dsimp [k]; omega
  have hk_pos_nat : 4 ≤ k := by omega
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have h2mL_pos : 0 < 2 - L := by linarith
  have hgap := diag_limit_trail_upper core d hd64 L hL
  -- Step 1: elementary factorial lower bound `⌊k/2⌋! * ⌈k/2⌉! ≥ k^k / (2^k * exp k)`.
  let denom : ℕ := (k / 2).factorial * (k - k / 2).factorial
  have hdenom_pos : (0 : ℝ) < (denom : ℝ) := by
    exact_mod_cast Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
  have hfact_lb : (k : ℝ) ^ k ≤ (denom : ℝ) * (2 : ℝ) ^ k * Real.exp (k : ℝ) := by
    have hchoose : k.factorial ≤ denom * 2 ^ k := by
      have h1 : k.choose (k / 2) * denom = k.factorial := by
        simpa [denom, mul_assoc] using Nat.choose_mul_factorial_mul_factorial (Nat.div_le_self k 2)
      calc
        k.factorial = k.choose (k / 2) * denom := h1.symm
        _ = denom * k.choose (k / 2) := mul_comm _ _
        _ ≤ denom * 2 ^ k := Nat.mul_le_mul_left denom (Nat.choose_le_two_pow k (k / 2))
    have hchooseR : (k.factorial : ℝ) ≤ (denom : ℝ) * (2 : ℝ) ^ k := by
      exact_mod_cast hchoose
    have hexp := pow_div_factorial_le_exp (k : ℝ) (Nat.cast_nonneg k) k
    have hkf_pos : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
    have hpow : (k : ℝ) ^ k ≤ (k.factorial : ℝ) * Real.exp (k : ℝ) := by
      rw [div_le_iff₀ hkf_pos] at hexp
      linarith
    exact hpow.trans (mul_le_mul_of_nonneg_right hchooseR (Real.exp_pos _).le)
  -- Step 2: deduce `k ^ (k / 2) / (4 * 2 ^ k * exp k) ≤ 1 / (2 - L)`.
  have hnum_pos : (0 : ℝ) < 4 * (k : ℝ) ^ (2 * R + 1) := by positivity
  have hinv_ge : (denom : ℝ) / (4 * (k : ℝ) ^ (2 * R + 1)) ≤ 1 / (2 - L) := by
    rw [div_le_div_iff₀ hnum_pos h2mL_pos, one_mul]
    have h1 := (le_div_iff₀ hdenom_pos).mp hgap
    linarith
  have hexp_split : 2 * R + 1 + k / 2 ≤ k := by dsimp [R]; omega
  have hpow_ge : (k : ℝ) ^ (2 * R + 1) * (k : ℝ) ^ (k / 2) ≤ (k : ℝ) ^ k := by
    rw [← pow_add]
    exact pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ k)) hexp_split
  have hlower_pos : (0 : ℝ) < (k : ℝ) ^ (k / 2) / (4 * (2 : ℝ) ^ k * Real.exp (k : ℝ)) := by
    positivity
  have hlower_le :
      (k : ℝ) ^ (k / 2) / (4 * (2 : ℝ) ^ k * Real.exp (k : ℝ)) ≤ 1 / (2 - L) := by
    have hmid :
        (k : ℝ) ^ (k / 2) / (4 * (2 : ℝ) ^ k * Real.exp (k : ℝ)) ≤
          (denom : ℝ) / (4 * (k : ℝ) ^ (2 * R + 1)) := by
      rw [div_le_div_iff₀ (by positivity) hnum_pos]
      calc
        (k : ℝ) ^ (k / 2) * (4 * (k : ℝ) ^ (2 * R + 1))
            = 4 * ((k : ℝ) ^ (2 * R + 1) * (k : ℝ) ^ (k / 2)) := by ring
        _ ≤ 4 * (k : ℝ) ^ k := mul_le_mul_of_nonneg_left hpow_ge (by norm_num)
        _ ≤ 4 * ((denom : ℝ) * (2 : ℝ) ^ k * Real.exp (k : ℝ)) :=
            mul_le_mul_of_nonneg_left hfact_lb (by norm_num)
        _ = (denom : ℝ) * (4 * (2 : ℝ) ^ k * Real.exp (k : ℝ)) := by ring
    exact hmid.trans hinv_ge
  -- Step 3: take `Real.log` and simplify with elementary bounds on `exp 1`.
  have hlog_ge :
      Real.log ((k : ℝ) ^ (k / 2) / (4 * (2 : ℝ) ^ k * Real.exp (k : ℝ))) ≤
        Real.log (1 / (2 - L)) :=
    Real.log_le_log hlower_pos hlower_le
  have hlog_eq :
      Real.log ((k : ℝ) ^ (k / 2) / (4 * (2 : ℝ) ^ k * Real.exp (k : ℝ))) =
        ((k / 2 : ℕ) : ℝ) * Real.log (k : ℝ) -
          (Real.log 4 + (k : ℝ) * Real.log 2 + (k : ℝ)) := by
    rw [Real.log_div (by positivity) (by positivity),
      Real.log_mul (by positivity) (Real.exp_pos _).ne',
      Real.log_mul (by norm_num) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_exp]
  rw [hlog_eq] at hlog_ge
  have hexp1_gt2 : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hexp1_lt3 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
  have hlog2_le : Real.log 2 ≤ 1 := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (by norm_num) hexp1_gt2.le
  have hlog4_le : Real.log 4 ≤ 2 := by
    have h4 : (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
    rw [h4, Real.log_pow]
    push_cast
    linarith
  have hlogk_ge12 : (12 : ℝ) ≤ Real.log (k : ℝ) := by
    have hexp12 : Real.exp 12 ≤ (k : ℝ) := by
      have h12 : Real.exp 12 = (Real.exp 1) ^ 12 := by
        rw [← Real.exp_nat_mul]; norm_num
      rw [h12]
      calc
        (Real.exp 1) ^ 12 ≤ (3 : ℝ) ^ 12 :=
          pow_le_pow_left₀ (Real.exp_pos 1).le hexp1_lt3.le 12
        _ ≤ (k : ℝ) := by exact_mod_cast hk_lb
    rw [← Real.log_exp 12]
    exact Real.log_le_log (Real.exp_pos 12) hexp12
  have hlogk_nonneg : 0 ≤ Real.log (k : ℝ) := by linarith
  have hk_div2 : (3 / 8 : ℝ) * (k : ℝ) ≤ ((k / 2 : ℕ) : ℝ) := by
    have hnat : 3 * k ≤ 8 * (k / 2) := by omega
    have hR : (3 : ℝ) * (k : ℝ) ≤ 8 * ((k / 2 : ℕ) : ℝ) := by exact_mod_cast hnat
    linarith
  have hsub_le : Real.log 4 + (k : ℝ) * Real.log 2 + (k : ℝ) ≤ 3 * (k : ℝ) := by
    have hk2R : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 2 ≤ k)
    have hmul : (k : ℝ) * Real.log 2 ≤ (k : ℝ) * 1 :=
      mul_le_mul_of_nonneg_left hlog2_le hk_pos.le
    linarith
  have h3k_le : 3 * (k : ℝ) ≤ (1 / 4 : ℝ) * (k : ℝ) * Real.log (k : ℝ) := by
    nlinarith
  have hstep_k : (1 / 8 : ℝ) * ((k : ℝ) * Real.log (k : ℝ)) ≤ Real.log (1 / (2 - L)) := by
    have h1 : (3 / 8 : ℝ) * (k : ℝ) * Real.log (k : ℝ) ≤
        ((k / 2 : ℕ) : ℝ) * Real.log (k : ℝ) :=
      mul_le_mul_of_nonneg_right hk_div2 hlogk_nonneg
    linarith
  -- Step 4: compare `k` and `log k` to `d` and `log d`.
  have hd_le_64k : (d : ℝ) ≤ 64 * (k : ℝ) := by
    have hnat : d ≤ 64 * k := by dsimp [k]; omega
    exact_mod_cast hnat
  have hd_le_k2 : (d : ℝ) ≤ (k : ℝ) ^ 2 := by
    have hnat : d ≤ k ^ 2 := by
      have h64 : 64 ≤ k := by omega
      have h1 : d ≤ 64 * k := by dsimp [k]; omega
      nlinarith
    exact_mod_cast hnat
  have hlogd_le : Real.log (d : ℝ) ≤ 2 * Real.log (k : ℝ) := by
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
    have h := Real.log_le_log hd_pos hd_le_k2
    rw [Real.log_pow] at h
    push_cast at h
    exact h
  have hlogd_nonneg : 0 ≤ Real.log (d : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ d))
  have hfinal :
      (1 / 1024 : ℝ) * ((d : ℝ) * Real.log (d : ℝ)) ≤
        (1 / 8 : ℝ) * ((k : ℝ) * Real.log (k : ℝ)) := by
    nlinarith
  exact hfinal.trans hstep_k

end Hamming.HighDim
