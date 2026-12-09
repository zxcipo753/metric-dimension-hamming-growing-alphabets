module

public import Hamming.SpecGate
public import Hamming.Contracts
public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Repeatable Board Counting & Good Trails (`Section 8.2`, `Lemma 8.2`)

This module proves:
1. Elementary embedding counting lemmas on `Fin k ↪ Fin d`.
2. Repeatable diagonal board identities (`V_* = d * δ + E`, non-doubleton incidences `≤ 4 * V_*`)
   and properties of the partial matching step `matchStep`.
3. **Lemma 8.2 (`lem:good`)**: on a repeatable diagonal board with `d ≥ 64`, `k = d / 32`,
   `R = k / 8`, and `q ≤ 2 * a`, at least `V_* * (d)_k / 2` trails `(z₀, w)` are good.
-/

namespace Hamming.HighDim

open Hamming.SpecGate Hamming.Contracts

/-! ## Part A: Elementary combinatorics on `Fin k ↪ Fin d` -/

theorem card_emb_fin (k d : ℕ) :
    Fintype.card (Fin k ↪ Fin d) = d.descFactorial k := by
  rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]

/-- Double-counting: the number of `k`-embeddings into `Fin d` hitting a fixed `i : Fin d`
satisfies `d * count = k * d.descFactorial k`. -/
theorem card_emb_hitting_eq (d k : ℕ) (i : Fin d) :
    d * (Finset.univ.filter (fun w : Fin k ↪ Fin d => ∃ j : Fin k, w j = i)).card =
      k * d.descFactorial k := by
  classical
  let hitCount : Fin d → ℕ := fun x =>
    (Finset.univ.filter (fun w : Fin k ↪ Fin d => ∃ j : Fin k, w j = x)).card
  have hconst : ∀ x : Fin d, hitCount x = hitCount i := by
    intro x
    let sw : Equiv.Perm (Fin d) := Equiv.swap x i
    refine Finset.card_bij (fun w _ => w.trans sw.toEmbedding) ?_ ?_ ?_
    · intro w hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
      rcases hw with ⟨j, hj⟩
      exact ⟨j, by simp [sw, hj]⟩
    · intro w₁ _ w₂ _ h
      exact Function.Embedding.ext fun t =>
        sw.injective (congrArg (fun e : Fin k ↪ Fin d => e t) h)
    · intro w hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
      refine ⟨w.trans sw.toEmbedding, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rcases hw with ⟨j, hj⟩
        exact ⟨j, by simp [sw, hj]⟩
      · exact Function.Embedding.ext fun t => by simp [sw]
  have hsum_eq : ∑ x : Fin d, hitCount x = d * hitCount i := by
    rw [Finset.sum_congr rfl (fun x _ => hconst x), Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul]
  have hdouble :
      ∑ x : Fin d, hitCount x =
        ∑ w : Fin k ↪ Fin d,
          (Finset.univ.filter (fun x : Fin d => ∃ j : Fin k, w j = x)).card := by
    simp only [hitCount, Finset.card_filter]
    exact Finset.sum_comm
  have hrow : ∀ w : Fin k ↪ Fin d,
      (Finset.univ.filter (fun x : Fin d => ∃ j : Fin k, w j = x)).card = k := by
    intro w
    have hset :
        Finset.univ.filter (fun x : Fin d => ∃ j : Fin k, w j = x) = Finset.univ.image w := by
      ext x; simp
    rw [hset, Finset.card_image_of_injective _ w.injective, Finset.card_univ, Fintype.card_fin]
  rw [Finset.sum_congr rfl (fun w _ => hrow w), Finset.sum_const, Finset.card_univ,
    card_emb_fin, smul_eq_mul, mul_comm] at hdouble
  exact hsum_eq.symm.trans hdouble

/-- Restriction of `w : Fin k ↪ Fin d` to its first `m` entries (`m ≤ k`). -/
def embPrefix {d k : ℕ} (m : ℕ) (hm : m ≤ k) (w : Fin k ↪ Fin d) : Fin m ↪ Fin d where
  toFun t := w ⟨t.1, by omega⟩
  inj' t₁ t₂ h := by
    have h1 := w.injective h
    exact Fin.ext (by simpa using congrArg Fin.val h1)

/-- Fiber bound: fixing the first `j` entries and the `j`-th entry of `w : Fin k ↪ Fin d`
leaves at most `(d - (j + 1)).descFactorial (k - (j + 1))` completions. -/
theorem card_emb_prefix_letter_fiber {d k : ℕ} (j : Fin k)
    (u : Fin j.1 ↪ Fin d) (p : Fin d)
    [DecidablePred (fun w : Fin k ↪ Fin d => embPrefix j.1 (Nat.le_of_lt j.2) w = u ∧ w j = p)] :
    (Finset.univ.filter (fun w : Fin k ↪ Fin d =>
      embPrefix j.1 (Nat.le_of_lt j.2) w = u ∧ w j = p)).card ≤
        (d - (j.1 + 1)).descFactorial (k - (j.1 + 1)) := by
  let S := Finset.univ.filter (fun w : Fin k ↪ Fin d =>
    embPrefix j.1 (Nat.le_of_lt j.2) w = u ∧ w j = p)
  change S.card ≤ (d - (j.1 + 1)).descFactorial (k - (j.1 + 1))
  by_cases hp : ∃ t : Fin j.1, u t = p
  · have hemp : S = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro w _ ⟨hpre, hwj⟩
      rcases hp with ⟨t, ht⟩
      have hwt : w ⟨t.1, by omega⟩ = p := by
        have := congrArg (fun e : Fin j.1 ↪ Fin d => e t) hpre
        exact this.trans ht
      have heq := w.injective (hwt.trans hwj.symm)
      have hv := congrArg Fin.val heq
      dsimp at hv
      omega
    rw [hemp, Finset.card_empty]
    exact Nat.zero_le _
  · push Not at hp
    classical
    let used : Finset (Fin d) := insert p (Finset.univ.image u)
    have hpnot : p ∉ Finset.univ.image u := by
      intro hm
      rcases Finset.mem_image.mp hm with ⟨t, _, ht⟩
      exact hp t ht
    have hused_card : used.card = j.1 + 1 := by
      rw [Finset.card_insert_of_notMem hpnot, Finset.card_image_of_injective _ u.injective,
        Finset.card_univ, Fintype.card_fin]
    let Rest : Type := { x : Fin d // x ∉ used }
    have hRest_card : Fintype.card Rest = d - (j.1 + 1) := by
      rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, hused_card]
    have hinj : ∀ w ∈ S,
        ∀ t : Fin (k - (j.1 + 1)), w ⟨j.1 + 1 + t.1, by omega⟩ ∉ used := by
      intro w hw t hmem
      have hpre : embPrefix j.1 (Nat.le_of_lt j.2) w = u := (Finset.mem_filter.mp hw).2.1
      have hwj : w j = p := (Finset.mem_filter.mp hw).2.2
      rcases Finset.mem_insert.mp hmem with heq | himg
      · have hidx := congrArg Fin.val (w.injective (heq.trans hwj.symm))
        dsimp at hidx
        omega
      · rcases Finset.mem_image.mp himg with ⟨s, _, hs⟩
        have hws : w ⟨s.1, by omega⟩ = u s := congrArg (fun e : Fin j.1 ↪ Fin d => e s) hpre
        have hidx := congrArg Fin.val (w.injective (hs.symm.trans hws.symm))
        dsimp at hidx
        omega
    let suf : (w : Fin k ↪ Fin d) → w ∈ S → (Fin (k - (j.1 + 1)) ↪ Rest) := fun w hw =>
      { toFun := fun t => ⟨w ⟨j.1 + 1 + t.1, by omega⟩, hinj w hw t⟩
        inj' := fun t₁ t₂ h => by
          have h1 := congrArg Fin.val (w.injective (congrArg Subtype.val h))
          dsimp at h1
          exact Fin.ext (by omega) }
    have hsuf_inj : ∀ w₁ (h₁ : w₁ ∈ S) w₂ (h₂ : w₂ ∈ S), suf w₁ h₁ = suf w₂ h₂ → w₁ = w₂ := by
      intro w₁ h₁ w₂ h₂ heq
      have hpre1 := (Finset.mem_filter.mp h₁).2.1
      have hwj1 := (Finset.mem_filter.mp h₁).2.2
      have hpre2 := (Finset.mem_filter.mp h₂).2.1
      have hwj2 := (Finset.mem_filter.mp h₂).2.2
      refine Function.Embedding.ext fun m => ?_
      by_cases hm1 : m.1 < j.1
      · have hm1' : w₁ m = embPrefix j.1 (Nat.le_of_lt j.2) w₁ ⟨m.1, hm1⟩ := rfl
        have hm2' : w₂ m = embPrefix j.1 (Nat.le_of_lt j.2) w₂ ⟨m.1, hm1⟩ := rfl
        rw [hm1', hm2', hpre1, hpre2]
      · by_cases hm2 : m.1 = j.1
        · have hmj : m = j := Fin.ext hm2
          rw [hmj, hwj1, hwj2]
        · let t : Fin (k - (j.1 + 1)) := ⟨m.1 - (j.1 + 1), by omega⟩
          have htval : j.1 + 1 + t.1 = m.1 := by dsimp [t]; omega
          have h12 : (suf w₁ h₁ t).1 = (suf w₂ h₂ t).1 :=
            congrArg (fun e : Fin (k - (j.1 + 1)) ↪ Rest => (e t).1) heq
          change w₁ ⟨j.1 + 1 + t.1, by omega⟩ = w₂ ⟨j.1 + 1 + t.1, by omega⟩ at h12
          have hm1' : (⟨j.1 + 1 + t.1, by omega⟩ : Fin k) = m := Fin.ext htval
          simpa [hm1'] using h12
    by_cases hS : S.Nonempty
    · rcases hS with ⟨w₀, hw₀⟩
      have hcard_le : S.card ≤ (Finset.univ : Finset (Fin (k - (j.1 + 1)) ↪ Rest)).card := by
        refine Finset.card_le_card_of_injOn (fun w => if hw : w ∈ S then suf w hw else suf w₀ hw₀)
          (fun _ _ => Finset.mem_univ _) ?_
        intro w₁ hw₁ w₂ hw₂ heq
        have hw1' : w₁ ∈ S := hw₁
        have hw2' : w₂ ∈ S := hw₂
        dsimp only at heq
        simp only [hw1', hw2', ↓reduceDIte] at heq
        exact hsuf_inj w₁ hw1' w₂ hw2' heq
      rw [Finset.card_univ, Fintype.card_embedding_eq, Fintype.card_fin, hRest_card] at hcard_le
      exact hcard_le
    · rw [Finset.not_nonempty_iff_eq_empty.mp hS, Finset.card_empty]
      exact Nat.zero_le _

theorem descFactorial_split_middle (d k j : ℕ) (hj : j < k) :
    (d - j) * (d.descFactorial j * (d - (j + 1)).descFactorial (k - (j + 1))) =
      d.descFactorial k := by
  have h1 := Nat.descFactorial_mul_descFactorial (n := d) (k := j + 1) (m := k) (by omega)
  rw [Nat.descFactorial_succ] at h1
  calc
    (d - j) * (d.descFactorial j * (d - (j + 1)).descFactorial (k - (j + 1)))
        = (d - (j + 1)).descFactorial (k - (j + 1)) * ((d - j) * d.descFactorial j) := by ring
    _ = d.descFactorial k := h1

private theorem two_mul_sum_range_id (n : ℕ) :
    2 * ∑ i ∈ Finset.range n, i = n * (n - 1) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    cases m with
    | zero => simp
    | succ m' =>
      simp only [Nat.add_sub_cancel]
      ring

/-! ## Part B: Repeatable diagonal board counts & partial matching steps -/

section RepeatableBoard

variable {d a q : ℕ} (B : Board d (fun _ => a) q)

/-- Set of singly typed rows on board `B`. -/
noncomputable def typedRows : Finset (Fin q) := by
  classical
  exact Finset.univ.filter (fun r : Fin q => ∃ i : Fin d, B.IsTyped i r)

/-- Unique type of a singly typed row (or arbitrary default if not typed). -/
noncomputable def rowType (hd : 0 < d) (r : Fin q) : Fin d := by
  classical
  exact if h : ∃ i : Fin d, B.IsTyped i r then Classical.choose h else ⟨0, hd⟩

theorem isTyped_iff_card_colorClass_eq_one (core : CoreContract) (hB : B.IsRepeatable)
    (i : Fin d) (r : Fin q) :
    B.IsTyped i r ↔ (B.colorClass i (B r i)).card = 1 := by
  have hNoMulti := (core.local_repeatable_structure B hB).1 r
  unfold Board.IsMulti Board.singletonPegs at hNoMulti
  unfold Board.IsTyped Board.singletonPegs
  constructor
  · intro h
    have hi : i ∈ Finset.univ.filter (fun p : Fin d => (B.colorClass p (B r p)).card = 1) := by
      rw [h]; exact Finset.mem_singleton_self i
    exact (Finset.mem_filter.mp hi).2
  · intro h1
    have hi : i ∈ Finset.univ.filter (fun p : Fin d => (B.colorClass p (B r p)).card = 1) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ i, h1⟩
    have hcard : (Finset.univ.filter (fun p : Fin d => (B.colorClass p (B r p)).card = 1)).card = 1 := by
      have hpos := Finset.card_pos.mpr ⟨i, hi⟩
      omega
    obtain ⟨j, hj⟩ := Finset.card_eq_one.mp hcard
    rw [hj] at hi ⊢
    have hij : i = j := Finset.mem_singleton.mp hi
    rw [hij]

theorem isTyped_unique {i j : Fin d} {r : Fin q}
    (hi : B.IsTyped i r) (hj : B.IsTyped j r) : i = j := by
  unfold Board.IsTyped at hi hj
  exact Finset.singleton_injective (hi.symm.trans hj)

theorem rowType_spec (hd : 0 < d) {r : Fin q} (hr : r ∈ typedRows B) :
    B.IsTyped (rowType B hd r) r := by
  classical
  have hex : ∃ i : Fin d, B.IsTyped i r := (Finset.mem_filter.mp hr).2
  simp only [rowType, hex, ↓reduceDIte]
  exact Classical.choose_spec hex

theorem rowType_eq_of_isTyped (hd : 0 < d) {i : Fin d} {r : Fin q} (h : B.IsTyped i r) :
    rowType B hd r = i := by
  have hr : r ∈ typedRows B := by
    classical
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ r, ⟨i, h⟩⟩
  exact isTyped_unique B (rowType_spec B hd hr) h

/-- Excess color-class size on peg `p`: `e_p = ∑_c (|C_p(c)| - 2)_+`. -/
def pegExcess (p : Fin d) : ℕ :=
  ∑ c : Fin a, ((B.colorClass p c).card - 2)

/-- Total excess `E = ∑_p e_p`. -/
def totalExcess : ℕ :=
  ∑ p : Fin d, pegExcess B p

theorem card_typedRows_eq_sum_peg (core : CoreContract) (hB : B.IsRepeatable) :
    (typedRows B).card =
      ∑ p : Fin d, (Finset.univ.filter (fun c : Fin a => (B.colorClass p c).card = 1)).card := by
  classical
  have hpart :
      typedRows B =
        Finset.univ.biUnion (fun p : Fin d => Finset.univ.filter (fun r : Fin q => B.IsTyped p r)) := by
    ext r
    simp only [typedRows, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
  have hdisj :
      ((Finset.univ : Finset (Fin d)) : Set (Fin d)).PairwiseDisjoint
        (fun p => Finset.univ.filter (fun r : Fin q => B.IsTyped p r)) := by
    intro p₁ _ p₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro r hr₁ hr₂
    exact hne (isTyped_unique B (Finset.mem_filter.mp hr₁).2 (Finset.mem_filter.mp hr₂).2)
  rw [hpart, Finset.card_biUnion hdisj]
  refine Finset.sum_congr rfl ?_
  intro p _
  refine Finset.card_bij (fun r _ => B r p) ?_ ?_ ?_
  · intro r hr
    have ht : B.IsTyped p r := (Finset.mem_filter.mp hr).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (isTyped_iff_card_colorClass_eq_one B core hB p r).mp ht⟩
  · intro r₁ hr₁ r₂ hr₂ heq
    have h1 : (B.colorClass p (B r₁ p)).card = 1 :=
      (isTyped_iff_card_colorClass_eq_one B core hB p r₁).mp (Finset.mem_filter.mp hr₁).2
    obtain ⟨w, hw⟩ := Finset.card_eq_one.mp h1
    have hm1 : r₁ ∈ B.colorClass p (B r₁ p) := by simp [Board.colorClass]
    have hm2 : r₂ ∈ B.colorClass p (B r₁ p) := by simp [Board.colorClass, heq]
    rw [hw] at hm1 hm2
    exact (Finset.mem_singleton.mp hm1).trans (Finset.mem_singleton.mp hm2).symm
  · intro c hc
    have h1 : (B.colorClass p c).card = 1 := (Finset.mem_filter.mp hc).2
    obtain ⟨r, hr⟩ := Finset.card_eq_one.mp h1
    have hrmem : r ∈ B.colorClass p c := by rw [hr]; exact Finset.mem_singleton_self r
    have hBrp : B r p = c := (Finset.mem_filter.mp hrmem).2
    refine ⟨r, ?_, hBrp⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ r, ?_⟩
    rw [isTyped_iff_card_colorClass_eq_one B core hB p r, hBrp]
    exact h1

theorem peg_row_count_eq (p : Fin d) :
    ∑ c : Fin a, (B.colorClass p c).card = q := by
  have h := Finset.card_eq_sum_card_fiberwise (f := fun r : Fin q => B r p)
    (s := Finset.univ) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
  simpa [Board.colorClass] using h.symm

theorem peg_counting_identity (hB : B.IsRepeatable) (p : Fin d) :
    2 * a + pegExcess B p =
      q + (Finset.univ.filter (fun c : Fin a => (B.colorClass p c).card = 1)).card := by
  have hFull := hB.fullPalette
  have hpt : ∀ c : Fin a,
      2 + ((B.colorClass p c).card - 2) =
        (B.colorClass p c).card + (if (B.colorClass p c).card = 1 then 1 else 0) := by
    intro c
    have hpos : 1 ≤ (B.colorClass p c).card := Finset.card_pos.mpr (hFull p c)
    split_ifs <;> omega
  have hsum :
      ∑ c : Fin a, (2 + ((B.colorClass p c).card - 2)) =
        ∑ c : Fin a, ((B.colorClass p c).card + (if (B.colorClass p c).card = 1 then 1 else 0)) :=
    Finset.sum_congr rfl (fun c _ => hpt c)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul, mul_comm a 2, ← Finset.card_filter,
    peg_row_count_eq B p] at hsum
  exact hsum

/-- Diagonal counting identity `V_* = d * (2 * a - q) + E` when `q ≤ 2 * a`. -/
theorem typedRows_card_eq_delta_add_excess (core : CoreContract) (hB : B.IsRepeatable) (hq : q ≤ 2 * a) :
    (typedRows B).card = d * (2 * a - q) + totalExcess B := by
  rw [card_typedRows_eq_sum_peg B core hB]
  unfold totalExcess
  have hpeg : ∀ p : Fin d,
      (Finset.univ.filter (fun c : Fin a => (B.colorClass p c).card = 1)).card =
        (2 * a - q) + pegExcess B p := by
    intro p
    have h := peg_counting_identity B hB p
    omega
  rw [Finset.sum_congr rfl (fun p _ => hpeg p), Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul]

/-- Number of non-doubleton row-peg positions is at most `4 * V_*` when `q ≤ 2 * a`. -/
theorem card_nonDoubleton_le (core : CoreContract) (hB : B.IsRepeatable) (hq : q ≤ 2 * a) :
    (Finset.univ.filter (fun rp : Fin q × Fin d =>
      (B.colorClass rp.2 (B rp.1 rp.2)).card ≠ 2)).card ≤ 4 * (typedRows B).card := by
  have hFull := hB.fullPalette
  have hsplit :
      (Finset.univ.filter (fun rp : Fin q × Fin d =>
          (B.colorClass rp.2 (B rp.1 rp.2)).card ≠ 2)).card =
        ∑ p : Fin d, ∑ c : Fin a,
          if (B.colorClass p c).card ≠ 2 then (B.colorClass p c).card else 0 := by
    rw [Finset.card_filter, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl ?_
    intro p _
    have hfib := Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (Fin q)))
      (t := (Finset.univ : Finset (Fin a))) (g := fun r : Fin q => B r p)
      (f := fun r : Fin q => if (B.colorClass p (B r p)).card ≠ 2 then 1 else 0)
      (fun _ _ => Finset.mem_univ _)
    rw [← hfib]
    refine Finset.sum_congr rfl ?_
    intro c _
    have hcongr :
        ∑ r ∈ Finset.univ.filter (fun r : Fin q => B r p = c),
            (if (B.colorClass p (B r p)).card ≠ 2 then 1 else 0) =
          ∑ _r ∈ B.colorClass p c, (if (B.colorClass p c).card ≠ 2 then 1 else 0) := by
      refine Finset.sum_congr rfl ?_
      intro r hr
      have hrc : B r p = c := (Finset.mem_filter.mp hr).2
      simp [hrc]
    rw [hcongr, Finset.sum_const, smul_eq_mul]
    split_ifs <;> simp
  have hbound :
      ∑ p : Fin d, ∑ c : Fin a,
          (if (B.colorClass p c).card ≠ 2 then (B.colorClass p c).card else 0) ≤
        (typedRows B).card + 3 * totalExcess B := by
    rw [card_typedRows_eq_sum_peg B core hB, totalExcess, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum ?_
    intro p _
    rw [Finset.card_filter, pegExcess, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum ?_
    intro c _
    have hpos : 1 ≤ (B.colorClass p c).card := Finset.card_pos.mpr (hFull p c)
    split_ifs <;> omega
  have hV := typedRows_card_eq_delta_add_excess B core hB hq
  rw [hsplit]
  omega

/-- Partial matching step along peg `p`: sends `r` to its unique doubleton partner, or `none`. -/
noncomputable def matchStep (p : Fin d) (r : Fin q) : Option (Fin q) := by
  classical
  exact if h : ∃ r' : Fin q, B.IsDoubletonEdge p r r' then some (Classical.choose h) else none

theorem matchStep_eq_some_iff (p : Fin d) (r r' : Fin q) :
    matchStep B p r = some r' ↔ B.IsDoubletonEdge p r r' := by
  classical
  unfold matchStep
  constructor
  · intro h
    split_ifs at h with hex
    · injection h with heq
      rw [← heq]
      exact Classical.choose_spec hex
  · intro hedge
    have hex : ∃ w : Fin q, B.IsDoubletonEdge p r w := ⟨r', hedge⟩
    simp only [hex, ↓reduceDIte, Option.some.injEq]
    have hch := Classical.choose_spec hex
    have hpair : ({r, Classical.choose hex} : Finset (Fin q)) = {r, r'} :=
      hch.2.symm.trans hedge.2
    have hmem : Classical.choose hex ∈ ({r, r'} : Finset (Fin q)) := by
      rw [← hpair]; simp
    rcases Finset.mem_insert.mp hmem with heq | hmem'
    · exact False.elim (hch.1 heq.symm)
    · exact Finset.mem_singleton.mp hmem'

theorem matchStep_eq_none_iff (p : Fin d) (r : Fin q) :
    matchStep B p r = none ↔ (B.colorClass p (B r p)).card ≠ 2 := by
  classical
  constructor
  · intro hnone hcard2
    have hr : r ∈ B.colorClass p (B r p) := by simp [Board.colorClass]
    have her : ((B.colorClass p (B r p)).erase r).card = 1 := by
      rw [Finset.card_erase_of_mem hr, hcard2]
    obtain ⟨r', hr'⟩ := Finset.card_eq_one.mp her
    have hr'mem : r' ∈ (B.colorClass p (B r p)).erase r := by rw [hr']; simp
    have hne : r ≠ r' := (Finset.mem_erase.mp hr'mem).1.symm
    have hpair : B.colorClass p (B r p) = {r, r'} := by
      rw [← Finset.insert_erase hr, hr']
    have hsome : matchStep B p r = some r' :=
      (matchStep_eq_some_iff B p r r').mpr ⟨hne, hpair⟩
    rw [hnone] at hsome
    simp at hsome
  · intro hne2
    by_contra hnot
    cases h : matchStep B p r with
    | none => exact hnot h
    | some r' =>
      have hedge := (matchStep_eq_some_iff B p r r').mp h
      apply hne2
      rw [hedge.2, Finset.card_pair hedge.1]

theorem matchStep_symm {p : Fin d} {r r' : Fin q}
    (h : matchStep B p r = some r') : matchStep B p r' = some r :=
  (matchStep_eq_some_iff B p r' r).mpr ((matchStep_eq_some_iff B p r r').mp h).symm

theorem matchStep_ne {p : Fin d} {r r' : Fin q}
    (h : matchStep B p r = some r') : r ≠ r' :=
  ((matchStep_eq_some_iff B p r r').mp h).1

theorem matchStep_injective {p : Fin d} {r₁ r₂ y : Fin q}
    (h₁ : matchStep B p r₁ = some y) (h₂ : matchStep B p r₂ = some y) : r₁ = r₂ := by
  have h1' := matchStep_symm B h₁
  have h2' := matchStep_symm B h₂
  have heq : some r₁ = some r₂ := h1'.symm.trans h2'
  exact Option.some.inj heq

theorem matchStep_label_injective (core : CoreContract) (hB : B.IsRepeatable)
    {p₁ p₂ : Fin d} {r y : Fin q}
    (h₁ : matchStep B p₁ r = some y) (h₂ : matchStep B p₂ r = some y) : p₁ = p₂ :=
  (core.local_repeatable_structure B hB).2.1 p₁ p₂ r y
    ((matchStep_eq_some_iff B p₁ r y).mp h₁)
    ((matchStep_eq_some_iff B p₂ r y).mp h₂)

/-- Multi-step partial walk along a list of pegs. -/
noncomputable def walkList : Fin q → List (Fin d) → Option (Fin q)
  | r, [] => some r
  | r, p :: t => (matchStep B p r).bind (fun r' => walkList r' t)

theorem walkList_append (r : Fin q) :
    ∀ l₁ l₂ : List (Fin d),
      walkList B r (l₁ ++ l₂) = (walkList B r l₁).bind (fun y => walkList B y l₂)
  | [], l₂ => rfl
  | p :: t, l₂ => by
    simp only [List.cons_append, walkList]
    cases h : matchStep B p r with
    | none => rfl
    | some r' => exact walkList_append r' t l₂

theorem walkList_injective :
    ∀ (l : List (Fin d)) {r₁ r₂ y : Fin q},
      walkList B r₁ l = some y → walkList B r₂ l = some y → r₁ = r₂
  | [], _, _, _, h₁, h₂ => Option.some.inj (h₁.trans h₂.symm)
  | p :: t, r₁, r₂, y, h₁, h₂ => by
    simp only [walkList] at h₁ h₂
    cases hs₁ : matchStep B p r₁ with
    | none => simp [hs₁] at h₁
    | some u₁ =>
      cases hs₂ : matchStep B p r₂ with
      | none => simp [hs₂] at h₂
      | some u₂ =>
        simp only [hs₁, hs₂, Option.bind_some] at h₁ h₂
        have hu : u₁ = u₂ := walkList_injective t h₁ h₂
        subst hu
        exact matchStep_injective B hs₁ hs₂

/-- Position after `m` steps along an embedding `w : Fin k ↪ Fin d` (`m ≤ k`). -/
noncomputable def trailPos {k : ℕ} (z₀ : Fin q) (w : Fin k ↪ Fin d)
    (m : ℕ) (hm : m ≤ k) : Option (Fin q) :=
  walkList B z₀ (List.ofFn (fun t : Fin m => w ⟨t.1, by omega⟩))

theorem trailPos_zero {k : ℕ} (z₀ : Fin q) (w : Fin k ↪ Fin d) :
    trailPos B z₀ w 0 (Nat.zero_le k) = some z₀ := by
  simp [trailPos, walkList]

theorem trailPos_succ {k : ℕ} (z₀ : Fin q) (w : Fin k ↪ Fin d) (j : ℕ) (hj : j < k) :
    trailPos B z₀ w (j + 1) (Nat.succ_le_of_lt hj) =
      (trailPos B z₀ w j (Nat.le_of_lt hj)).bind (matchStep B (w ⟨j, hj⟩)) := by
  unfold trailPos
  have hof :
      List.ofFn (fun t : Fin (j + 1) => w ⟨t.1, by omega⟩) =
        List.ofFn (fun t : Fin j => w ⟨t.1, by omega⟩) ++ [w ⟨j, hj⟩] := by
    apply List.ext_getElem
    · simp
    · intro i hi₁ hi₂
      simp only [List.length_ofFn] at hi₁
      simp only [List.getElem_ofFn, List.getElem_append, List.length_ofFn, List.getElem_singleton]
      split_ifs with hlt
      · rfl
      · have hij : i = j := by omega
        congr 1
        exact Fin.ext hij
  rw [hof, walkList_append B z₀]
  cases walkList B z₀ (List.ofFn (fun t : Fin j => w ⟨t.1, by omega⟩)) with
  | none => rfl
  | some y =>
    simp only [Option.bind_some, walkList]
    cases matchStep B (w ⟨j, hj⟩) y <;> rfl

theorem trailPos_eq_of_prefix_eq {k : ℕ} (z₀ : Fin q) (w₁ w₂ : Fin k ↪ Fin d)
    {m : ℕ} (hm : m ≤ k) (hpre : embPrefix m hm w₁ = embPrefix m hm w₂) :
    trailPos B z₀ w₁ m hm = trailPos B z₀ w₂ m hm := by
  unfold trailPos
  congr 1
  apply List.ext_getElem
  · simp
  · intro i hi₁ hi₂
    simp only [List.getElem_ofFn]
    exact congrArg (fun e : Fin m ↪ Fin d => e ⟨i, by simpa using hi₁⟩) hpre

theorem trailPos_none_mono {k : ℕ} (z₀ : Fin q) (w : Fin k ↪ Fin d)
    {m₁ m₂ : ℕ} (h12 : m₁ ≤ m₂) (h2k : m₂ ≤ k)
    (hnone : trailPos B z₀ w m₁ (h12.trans h2k) = none) :
    trailPos B z₀ w m₂ h2k = none := by
  induction m₂ with
  | zero =>
    have hm1 : m₁ = 0 := by omega
    subst hm1; exact hnone
  | succ n ih =>
    by_cases h : m₁ ≤ n
    · rw [trailPos_succ B z₀ w n (by omega), ih h (by omega) hnone]
      rfl
    · have hm1 : m₁ = n + 1 := by omega
      subst hm1; exact hnone

/-! ## Part C: Good trails and Lemma 8.2 -/

/-- Step `j` arrives at a previously visited vertex (stops counting after any missing step). -/
def RevisitAt {k : ℕ} (z₀ : Fin q) (w : Fin k ↪ Fin d) (j : Fin k) : Prop :=
  ∃ y : Fin q,
    trailPos B z₀ w (j.1 + 1) (Nat.succ_le_of_lt j.2) = some y ∧
    ∃ m : Fin (j.1 + 1), trailPos B z₀ w m.1 (by omega) = some y

/-- Number of revisit steps along `(z₀, w)`. -/
noncomputable def revisitCount {k : ℕ} (z₀ : Fin q) (w : Fin k ↪ Fin d) : ℕ := by
  classical
  exact (Finset.univ.filter (fun j : Fin k => RevisitAt B z₀ w j)).card

/-- A trail `(z₀, w)` is *good* (Section 8.2) if `z₀` is typed, `w` avoids `rowType z₀`,
all `k` matching steps succeed, and `revisitCount ≤ R`. -/
def IsGoodTrail (hd : 0 < d) {k : ℕ} (R : ℕ) (z₀ : Fin q) (w : Fin k ↪ Fin d) : Prop :=
  z₀ ∈ typedRows B ∧
  (∀ j : Fin k, w j ≠ rowType B hd z₀) ∧
  (trailPos B z₀ w k (le_refl k)).isSome ∧
  revisitCount B z₀ w ≤ R

/-- Finite set of all good trails of length `k` with revisit bound `R`. -/
noncomputable def goodTrails (hd : 0 < d) (k R : ℕ) : Finset (Fin q × (Fin k ↪ Fin d)) := by
  classical
  exact (typedRows B ×ˢ (Finset.univ : Finset (Fin k ↪ Fin d))).filter
    (fun p => IsGoodTrail B hd R p.1 p.2)

/-- **Lemma 8.2**: for `d ≥ 64`, `k = d / 32`, `R = k / 8`, and a repeatable diagonal board
with `q ≤ 2 * a`, at least `V_* * (d)_k / 2` trails are good. -/
theorem card_goodTrails_ge (core : CoreContract) (hd : 64 ≤ d)
    (hB : B.IsRepeatable) (hq : q ≤ 2 * a) :
    (typedRows B).card * d.descFactorial (d / 32) ≤
      2 * (goodTrails B (by omega) (d / 32) ((d / 32) / 8)).card := by
  classical
  let k : ℕ := d / 32
  let R : ℕ := k / 8
  have hd0 : 0 < d := by omega
  have hk2 : 2 ≤ k := by dsimp [k]; omega
  have hkd : k ≤ d := by dsimp [k]; omega
  let Ω : Finset (Fin q × (Fin k ↪ Fin d)) :=
    typedRows B ×ˢ (Finset.univ : Finset (Fin k ↪ Fin d))
  have hΩ_card : Ω.card = (typedRows B).card * d.descFactorial k := by
    rw [Finset.card_product, Finset.card_univ, card_emb_fin]
  let Good := goodTrails B hd0 k R
  let Bad1 := Ω.filter (fun p => ∃ j : Fin k, p.2 j = rowType B hd0 p.1)
  let Bad2 := Ω.filter (fun p => trailPos B p.1 p.2 k (le_refl k) = none)
  let Bad3 := Ω.filter (fun p => R + 1 ≤ revisitCount B p.1 p.2)
  have hcover : Ω ⊆ Good ∪ (Bad1 ∪ (Bad2 ∪ Bad3)) := by
    intro p hp
    have hz : p.1 ∈ typedRows B := (Finset.mem_product.mp hp).1
    by_cases h1 : ∃ j : Fin k, p.2 j = rowType B hd0 p.1
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, h1⟩))
    · by_cases h2 : trailPos B p.1 p.2 k (le_refl k) = none
      · exact Finset.mem_union_right _ (Finset.mem_union_right _
          (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, h2⟩)))
      · by_cases h3 : R + 1 ≤ revisitCount B p.1 p.2
        · exact Finset.mem_union_right _ (Finset.mem_union_right _
            (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, h3⟩)))
        · refine Finset.mem_union_left _ ?_
          dsimp only [Good, goodTrails]
          refine Finset.mem_filter.mpr ⟨hp, hz, ?_, ?_, ?_⟩
          · push Not at h1; exact h1
          · cases hpos : trailPos B p.1 p.2 k (le_refl k) with
            | none => exact False.elim (h2 hpos)
            | some _ => rfl
          · omega
  have hΩ_le : Ω.card ≤ Good.card + Bad1.card + Bad2.card + Bad3.card := by
    calc
      Ω.card ≤ (Good ∪ (Bad1 ∪ (Bad2 ∪ Bad3))).card := Finset.card_le_card hcover
      _ ≤ Good.card + (Bad1 ∪ (Bad2 ∪ Bad3)).card := Finset.card_union_le _ _
      _ ≤ Good.card + (Bad1.card + (Bad2 ∪ Bad3).card) :=
          Nat.add_le_add_left (Finset.card_union_le _ _) _
      _ ≤ Good.card + (Bad1.card + (Bad2.card + Bad3.card)) :=
          Nat.add_le_add_left (Nat.add_le_add_left (Finset.card_union_le _ _) _) _
      _ = Good.card + Bad1.card + Bad2.card + Bad3.card := by omega
  -- Bound 1: `(d - k + 1) * Bad1.card ≤ k * Ω.card`.
  have hBad1 : (d - k + 1) * Bad1.card ≤ k * Ω.card := by
    have hd_Bad1 : d * Bad1.card = k * Ω.card := by
      have hcard :
          Bad1.card =
            ∑ z₀ ∈ typedRows B,
              (Finset.univ.filter (fun w : Fin k ↪ Fin d =>
                ∃ j : Fin k, w j = rowType B hd0 z₀)).card := by
        rw [Finset.card_filter, Finset.sum_product]
        refine Finset.sum_congr rfl ?_
        intro z₀ _
        rw [Finset.card_filter]
      rw [hcard, Finset.mul_sum]
      have hterm : ∀ z₀ ∈ typedRows B,
          d * (Finset.univ.filter (fun w : Fin k ↪ Fin d =>
              ∃ j : Fin k, w j = rowType B hd0 z₀)).card = k * d.descFactorial k :=
        fun z₀ _ => card_emb_hitting_eq d k (rowType B hd0 z₀)
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, hΩ_card]
      ring
    calc
      (d - k + 1) * Bad1.card ≤ d * Bad1.card := Nat.mul_le_mul_right _ (by omega)
      _ = k * Ω.card := hd_Bad1
  -- Bound 2: `(d - k + 1) * Bad2.card ≤ 4 * k * Ω.card`.
  have hBad2 : (d - k + 1) * Bad2.card ≤ 4 * k * Ω.card := by
    let FailAt : Fin k → Finset (Fin q × (Fin k ↪ Fin d)) := fun j =>
      Ω.filter (fun p =>
        ∃ y : Fin q, trailPos B p.1 p.2 j.1 (Nat.le_of_lt j.2) = some y ∧
          matchStep B (p.2 j) y = none)
    have hBad2_sub : Bad2 ⊆ Finset.univ.biUnion FailAt := by
      intro p hp
      have hpΩ : p ∈ Ω := (Finset.mem_filter.mp hp).1
      have hnone : trailPos B p.1 p.2 k (le_refl k) = none := (Finset.mem_filter.mp hp).2
      have hexFail : ∀ m : ℕ, (hm : m ≤ k) → trailPos B p.1 p.2 m hm = none →
          ∃ j : Fin k, ∃ y : Fin q,
            trailPos B p.1 p.2 j.1 (Nat.le_of_lt j.2) = some y ∧
            matchStep B (p.2 j) y = none := by
        intro m
        induction m with
        | zero =>
          intro hm hn
          rw [trailPos_zero] at hn
          simp at hn
        | succ n ih =>
          intro hm hn
          cases hprev : trailPos B p.1 p.2 n (by omega) with
          | none => exact ih (by omega) hprev
          | some y =>
            refine ⟨⟨n, by omega⟩, y, hprev, ?_⟩
            rw [trailPos_succ B p.1 p.2 n (by omega), hprev] at hn
            simpa using hn
      obtain ⟨j, y, hpos, hstep⟩ := hexFail k (le_refl k) hnone
      exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j,
        Finset.mem_filter.mpr ⟨hpΩ, y, hpos, hstep⟩⟩
    have hFail_bound : ∀ j : Fin k, (d - k + 1) * (FailAt j).card ≤ 4 * Ω.card := by
      intro j
      let key : Fin q × (Fin k ↪ Fin d) → (Fin j.1 ↪ Fin d) × Fin q × Fin d :=
        fun x => (embPrefix j.1 (Nat.le_of_lt j.2) x.2, x.1, x.2 j)
      let K : Finset ((Fin j.1 ↪ Fin d) × Fin q × Fin d) := (FailAt j).image key
      have hfib_le : ∀ t ∈ K,
          ((FailAt j).filter (fun x => key x = t)).card ≤
            (d - (j.1 + 1)).descFactorial (k - (j.1 + 1)) := by
        intro t _
        rcases t with ⟨u, z₀, lp⟩
        calc
          ((FailAt j).filter (fun x => key x = (u, z₀, lp))).card
              ≤ (Finset.univ.filter (fun w : Fin k ↪ Fin d =>
                embPrefix j.1 (Nat.le_of_lt j.2) w = u ∧ w j = lp)).card := by
                refine Finset.card_le_card_of_injOn Prod.snd ?_ ?_
                · intro x hx
                  have hkx := (Finset.mem_filter.mp hx).2
                  simp only [key, Prod.mk.injEq] at hkx
                  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkx.1, hkx.2.2⟩
                · intro x₁ hx₁ x₂ hx₂ hsnd
                  have hk1 := (Finset.mem_filter.mp hx₁).2
                  have hk2 := (Finset.mem_filter.mp hx₂).2
                  simp only [key, Prod.mk.injEq] at hk1 hk2
                  exact Prod.ext (hk1.2.1.trans hk2.2.1.symm) hsnd
          _ ≤ (d - (j.1 + 1)).descFactorial (k - (j.1 + 1)) :=
                card_emb_prefix_letter_fiber j u lp
      have hFail_le_K :
          (FailAt j).card ≤ K.card * (d - (j.1 + 1)).descFactorial (k - (j.1 + 1)) := by
        rw [Finset.card_eq_sum_card_fiberwise (f := key) (t := K)
          (fun x hx => Finset.mem_image_of_mem key hx)]
        calc
          ∑ t ∈ K, ((FailAt j).filter (fun x => key x = t)).card
              ≤ ∑ _t ∈ K, (d - (j.1 + 1)).descFactorial (k - (j.1 + 1)) :=
                Finset.sum_le_sum hfib_le
          _ = K.card * (d - (j.1 + 1)).descFactorial (k - (j.1 + 1)) := by simp
      have hK_le : K.card ≤ d.descFactorial j.1 * (4 * (typedRows B).card) := by
        rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst)
          (t := (Finset.univ : Finset (Fin j.1 ↪ Fin d))) (fun _ _ => Finset.mem_univ _)]
        have hu_le : ∀ u : Fin j.1 ↪ Fin d,
            (K.filter (fun t => t.1 = u)).card ≤ 4 * (typedRows B).card := by
          intro u
          let NonDbl := Finset.univ.filter (fun rp : Fin q × Fin d =>
            (B.colorClass rp.2 (B rp.1 rp.2)).card ≠ 2)
          let uList : List (Fin d) := List.ofFn u
          have hu_sub :
              ∀ t ∈ K.filter (fun t => t.1 = u),
                ∃ y : Fin q, walkList B t.2.1 uList = some y ∧ (y, t.2.2) ∈ NonDbl := by
            intro t ht
            have htK := (Finset.mem_filter.mp ht).1
            have htu := (Finset.mem_filter.mp ht).2
            rcases Finset.mem_image.mp htK with ⟨x, hx, rfl⟩
            dsimp [key] at htu
            rcases (Finset.mem_filter.mp hx).2 with ⟨y, hypos, hstep⟩
            have hwalk : walkList B x.1 uList = some y := by
              have heq : List.ofFn (fun s : Fin j.1 => x.2 ⟨s.1, by omega⟩) = uList := by
                dsimp [uList]
                congr 1
                funext s
                exact congrArg (fun e : Fin j.1 ↪ Fin d => e s) htu
              simpa [trailPos, heq] using hypos
            refine ⟨y, hwalk, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
            exact (matchStep_eq_none_iff B (x.2 j) y).mp hstep
          let toNonDbl : (Fin j.1 ↪ Fin d) × Fin q × Fin d → Fin q × Fin d := fun t =>
            if h : ∃ y : Fin q, walkList B t.2.1 uList = some y then
              (Classical.choose h, t.2.2)
            else (t.2.1, t.2.2)
          have hmaps : ∀ t ∈ K.filter (fun t => t.1 = u), toNonDbl t ∈ NonDbl := by
            intro t ht
            obtain ⟨y, hy, hmem⟩ := hu_sub t ht
            have hex : ∃ y' : Fin q, walkList B t.2.1 uList = some y' := ⟨y, hy⟩
            have hch : Classical.choose hex = y := Option.some.inj ((Classical.choose_spec hex).symm.trans hy)
            simp only [toNonDbl, hex, ↓reduceDIte, hch]
            exact hmem
          have hinj_u : Set.InjOn toNonDbl ((K.filter (fun t => t.1 = u) : Finset _) : Set _) := by
            intro t₁ ht₁ t₂ ht₂ heq
            obtain ⟨y₁, hy₁, _⟩ := hu_sub t₁ ht₁
            obtain ⟨y₂, hy₂, _⟩ := hu_sub t₂ ht₂
            have hex₁ : ∃ y : Fin q, walkList B t₁.2.1 uList = some y := ⟨y₁, hy₁⟩
            have hex₂ : ∃ y : Fin q, walkList B t₂.2.1 uList = some y := ⟨y₂, hy₂⟩
            have hc₁ : Classical.choose hex₁ = y₁ := Option.some.inj ((Classical.choose_spec hex₁).symm.trans hy₁)
            have hc₂ : Classical.choose hex₂ = y₂ := Option.some.inj ((Classical.choose_spec hex₂).symm.trans hy₂)
            simp only [toNonDbl, hex₁, hex₂, ↓reduceDIte, hc₁, hc₂, Prod.mk.injEq] at heq
            have hz : t₁.2.1 = t₂.2.1 := walkList_injective B uList hy₁ (heq.1 ▸ hy₂)
            have hu1 : t₁.1 = u := (Finset.mem_filter.mp ht₁).2
            have hu2 : t₂.1 = u := (Finset.mem_filter.mp ht₂).2
            exact Prod.ext (hu1.trans hu2.symm) (Prod.ext hz heq.2)
          calc
            (K.filter (fun t => t.1 = u)).card
                ≤ NonDbl.card := Finset.card_le_card_of_injOn toNonDbl hmaps hinj_u
            _ ≤ 4 * (typedRows B).card := card_nonDoubleton_le B core hB hq
        calc
          ∑ u : Fin j.1 ↪ Fin d, (K.filter (fun t => t.1 = u)).card
              ≤ ∑ _u : Fin j.1 ↪ Fin d, 4 * (typedRows B).card :=
                Finset.sum_le_sum (fun u _ => hu_le u)
          _ = Fintype.card (Fin j.1 ↪ Fin d) * (4 * (typedRows B).card) := by simp
          _ = d.descFactorial j.1 * (4 * (typedRows B).card) := by rw [card_emb_fin]
      calc
        (d - k + 1) * (FailAt j).card
            ≤ (d - j.1) * (FailAt j).card := Nat.mul_le_mul_right _ (by omega)
        _ ≤ (d - j.1) * (K.card * (d - (j.1 + 1)).descFactorial (k - (j.1 + 1))) :=
            Nat.mul_le_mul_left _ hFail_le_K
        _ ≤ (d - j.1) * ((d.descFactorial j.1 * (4 * (typedRows B).card)) *
              (d - (j.1 + 1)).descFactorial (k - (j.1 + 1))) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hK_le)
        _ = 4 * (typedRows B).card *
              ((d - j.1) * (d.descFactorial j.1 * (d - (j.1 + 1)).descFactorial (k - (j.1 + 1)))) := by
            ring
        _ = 4 * (typedRows B).card * d.descFactorial k := by
            rw [descFactorial_split_middle d k j.1 j.2]
        _ = 4 * Ω.card := by rw [hΩ_card]; ring
    calc
      (d - k + 1) * Bad2.card
          ≤ (d - k + 1) * (Finset.univ.biUnion FailAt).card :=
            Nat.mul_le_mul_left _ (Finset.card_le_card hBad2_sub)
      _ ≤ (d - k + 1) * ∑ j : Fin k, (FailAt j).card :=
            Nat.mul_le_mul_left _ Finset.card_biUnion_le
      _ = ∑ j : Fin k, (d - k + 1) * (FailAt j).card := Finset.mul_sum _ _ _
      _ ≤ ∑ _j : Fin k, 4 * Ω.card := Finset.sum_le_sum (fun j _ => hFail_bound j)
      _ = 4 * k * Ω.card := by simp; ring
  -- Bound 3: `(d - k + 1) * Bad3.card ≤ 4 * (k - 1) * Ω.card`.
  have hBad3 : (d - k + 1) * Bad3.card ≤ 4 * (k - 1) * Ω.card := by
    let S_rev : ℕ := ∑ p ∈ Ω, revisitCount B p.1 p.2
    let RevAt : Fin k → Finset (Fin q × (Fin k ↪ Fin d)) := fun j =>
      Ω.filter (fun p => RevisitAt B p.1 p.2 j)
    have hS_eq : S_rev = ∑ j : Fin k, (RevAt j).card := by
      simp only [S_rev, revisitCount, RevAt, Finset.card_filter]
      exact Finset.sum_comm
    have hRev_bound : ∀ j : Fin k, (d - k + 1) * (RevAt j).card ≤ j.1 * Ω.card := by
      intro j
      let key : Fin q × (Fin k ↪ Fin d) → (Fin j.1 ↪ Fin d) × Fin q × Fin d :=
        fun x => (embPrefix j.1 (Nat.le_of_lt j.2) x.2, x.1, x.2 j)
      let K : Finset ((Fin j.1 ↪ Fin d) × Fin q × Fin d) := (RevAt j).image key
      have hfib_le : ∀ t ∈ K,
          ((RevAt j).filter (fun x => key x = t)).card ≤
            (d - (j.1 + 1)).descFactorial (k - (j.1 + 1)) := by
        intro t _
        rcases t with ⟨u, z₀, lp⟩
        calc
          ((RevAt j).filter (fun x => key x = (u, z₀, lp))).card
              ≤ (Finset.univ.filter (fun w : Fin k ↪ Fin d =>
                embPrefix j.1 (Nat.le_of_lt j.2) w = u ∧ w j = lp)).card := by
                refine Finset.card_le_card_of_injOn Prod.snd ?_ ?_
                · intro x hx
                  have hkx := (Finset.mem_filter.mp hx).2
                  simp only [key, Prod.mk.injEq] at hkx
                  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkx.1, hkx.2.2⟩
                · intro x₁ hx₁ x₂ hx₂ hsnd
                  have hk1 := (Finset.mem_filter.mp hx₁).2
                  have hk2 := (Finset.mem_filter.mp hx₂).2
                  simp only [key, Prod.mk.injEq] at hk1 hk2
                  exact Prod.ext (hk1.2.1.trans hk2.2.1.symm) hsnd
          _ ≤ (d - (j.1 + 1)).descFactorial (k - (j.1 + 1)) :=
                card_emb_prefix_letter_fiber j u lp
      have hRev_le_K :
          (RevAt j).card ≤ K.card * (d - (j.1 + 1)).descFactorial (k - (j.1 + 1)) := by
        rw [Finset.card_eq_sum_card_fiberwise (f := key) (t := K)
          (fun x hx => Finset.mem_image_of_mem key hx)]
        calc
          ∑ t ∈ K, ((RevAt j).filter (fun x => key x = t)).card
              ≤ ∑ _t ∈ K, (d - (j.1 + 1)).descFactorial (k - (j.1 + 1)) :=
                Finset.sum_le_sum hfib_le
          _ = K.card * (d - (j.1 + 1)).descFactorial (k - (j.1 + 1)) := by simp
      have hK_le : K.card ≤ (typedRows B).card * d.descFactorial j.1 * j.1 := by
        let uzOf : (Fin j.1 ↪ Fin d) × Fin q × Fin d → Fin q × (Fin j.1 ↪ Fin d) :=
          fun t => (t.2.1, t.1)
        have hmaps_uz : ∀ t ∈ K, uzOf t ∈ typedRows B ×ˢ (Finset.univ : Finset (Fin j.1 ↪ Fin d)) := by
          intro t ht
          rcases Finset.mem_image.mp ht with ⟨x, hx, rfl⟩
          have hxΩ : x ∈ Ω := (Finset.mem_filter.mp hx).1
          exact Finset.mem_product.mpr ⟨(Finset.mem_product.mp hxΩ).1, Finset.mem_univ _⟩
        rw [Finset.card_eq_sum_card_fiberwise (f := uzOf)
          (t := typedRows B ×ˢ (Finset.univ : Finset (Fin j.1 ↪ Fin d))) hmaps_uz]
        have huz_le : ∀ uz : Fin q × (Fin j.1 ↪ Fin d),
            (K.filter (fun t => uzOf t = uz)).card ≤ j.1 := by
          intro ⟨z₀, u⟩
          let uList : List (Fin d) := List.ofFn u
          let prevPos : Fin j.1 → Option (Fin q) := fun m =>
            walkList B z₀ (List.ofFn (fun s : Fin m.1 => u ⟨s.1, by omega⟩))
          have hhit : ∀ t ∈ K.filter (fun t => uzOf t = (z₀, u)),
              ∃ zj y : Fin q, walkList B z₀ uList = some zj ∧
                matchStep B t.2.2 zj = some y ∧
                ∃ m : Fin j.1, prevPos m = some y := by
            intro t ht
            have htK := (Finset.mem_filter.mp ht).1
            have htuz := (Finset.mem_filter.mp ht).2
            rcases Finset.mem_image.mp htK with ⟨x, hx, rfl⟩
            simp only [uzOf, key, Prod.mk.injEq] at htuz
            rcases htuz with ⟨hzx, hux⟩
            subst hzx
            rcases (Finset.mem_filter.mp hx).2 with ⟨y, hy_succ, m, hm_pos⟩
            rw [trailPos_succ B x.1 x.2 j.1 j.2] at hy_succ
            cases hcur : trailPos B x.1 x.2 j.1 (Nat.le_of_lt j.2) with
            | none => simp [hcur] at hy_succ
            | some zj =>
              rw [hcur] at hy_succ
              simp only [Option.bind_some] at hy_succ
              have hwalk_u : walkList B x.1 uList = some zj := by
                have hl : List.ofFn (fun s : Fin j.1 => x.2 ⟨s.1, by omega⟩) = uList := by
                  dsimp [uList]; congr 1; funext s
                  exact congrArg (fun e : Fin j.1 ↪ Fin d => e s) hux
                simpa [trailPos, hl] using hcur
              have hm_lt : m.1 < j.1 := by
                by_contra hge
                have hmj : m.1 = j.1 := by omega
                have hsame : trailPos B x.1 x.2 m.1 (by omega) =
                    trailPos B x.1 x.2 j.1 (Nat.le_of_lt j.2) := by
                  unfold trailPos
                  congr 1
                  apply List.ext_getElem
                  · simp [hmj]
                  · intro i hi₁ hi₂
                    simp only [List.getElem_ofFn]
                rw [hsame, hcur] at hm_pos
                have hyzj : zj = y := Option.some.inj hm_pos
                exact matchStep_ne B hy_succ hyzj
              have hprev : prevPos ⟨m.1, hm_lt⟩ = some y := by
                have hl : List.ofFn (fun s : Fin m.1 => x.2 ⟨s.1, by omega⟩) =
                    List.ofFn (fun s : Fin m.1 => u ⟨s.1, by omega⟩) := by
                  congr 1; funext s
                  exact congrArg (fun e : Fin j.1 ↪ Fin d => e ⟨s.1, by omega⟩) hux
                simpa [prevPos, trailPos, hl] using hm_pos
              exact ⟨zj, y, hwalk_u, hy_succ, ⟨m.1, hm_lt⟩, hprev⟩
          by_cases hne : (K.filter (fun t => uzOf t = (z₀, u))).Nonempty
          · rcases hne with ⟨t₀, ht₀⟩
            obtain ⟨zj, _, hwalk_zj, _, _⟩ := hhit t₀ ht₀
            have hm_exists : ∀ t ∈ K.filter (fun t => uzOf t = (z₀, u)),
                ∃ m : Fin j.1, ∃ y : Fin q, matchStep B t.2.2 zj = some y ∧ prevPos m = some y := by
              intro t ht
              obtain ⟨zj', y, hwalk', hst', m, hm⟩ := hhit t ht
              have hzeq : zj' = zj := Option.some.inj (hwalk'.symm.trans hwalk_zj)
              subst hzeq
              exact ⟨m, y, hst', hm⟩
            let toIdx : (Fin j.1 ↪ Fin d) × Fin q × Fin d → Fin j.1 := fun t =>
              if h : ∃ m : Fin j.1, ∃ y : Fin q, matchStep B t.2.2 zj = some y ∧ prevPos m = some y then
                Classical.choose h
              else
                Classical.choose (hm_exists t₀ ht₀)
            have hinj_idx : Set.InjOn toIdx ((K.filter (fun t => uzOf t = (z₀, u)) : Finset _) : Set _) := by
              intro t₁ ht₁ t₂ ht₂ heq
              have h1 := hm_exists t₁ ht₁
              have h2 := hm_exists t₂ ht₂
              simp only [toIdx, h1, h2, ↓reduceDIte] at heq
              rcases Classical.choose_spec h1 with ⟨y₁, hst₁, hp₁⟩
              rcases Classical.choose_spec h2 with ⟨y₂, hst₂, hp₂⟩
              rw [← heq] at hp₂
              have hyeq : y₁ = y₂ := Option.some.inj (hp₁.symm.trans hp₂)
              subst hyeq
              have hpeq : t₁.2.2 = t₂.2.2 := matchStep_label_injective B core hB hst₁ hst₂
              have huz1 : uzOf t₁ = (z₀, u) := (Finset.mem_filter.mp ht₁).2
              have huz2 : uzOf t₂ = (z₀, u) := (Finset.mem_filter.mp ht₂).2
              simp only [uzOf, Prod.mk.injEq] at huz1 huz2
              exact Prod.ext (huz1.2.trans huz2.2.symm) (Prod.ext (huz1.1.trans huz2.1.symm) hpeq)
            calc
              (K.filter (fun t => uzOf t = (z₀, u))).card
                  ≤ (Finset.univ : Finset (Fin j.1)).card :=
                    Finset.card_le_card_of_injOn toIdx (fun _ _ => Finset.mem_univ _) hinj_idx
              _ = j.1 := by simp
          · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
            exact Nat.zero_le _
        calc
          ∑ uz ∈ typedRows B ×ˢ (Finset.univ : Finset (Fin j.1 ↪ Fin d)),
              (K.filter (fun t => uzOf t = uz)).card
              ≤ ∑ _uz ∈ typedRows B ×ˢ (Finset.univ : Finset (Fin j.1 ↪ Fin d)), j.1 :=
                Finset.sum_le_sum (fun uz _ => huz_le uz)
          _ = (typedRows B).card * d.descFactorial j.1 * j.1 := by
              rw [Finset.sum_const, Finset.card_product, Finset.card_univ, card_emb_fin, smul_eq_mul]
      calc
        (d - k + 1) * (RevAt j).card
            ≤ (d - j.1) * (RevAt j).card := Nat.mul_le_mul_right _ (by omega)
        _ ≤ (d - j.1) * (K.card * (d - (j.1 + 1)).descFactorial (k - (j.1 + 1))) :=
            Nat.mul_le_mul_left _ hRev_le_K
        _ ≤ (d - j.1) * (((typedRows B).card * d.descFactorial j.1 * j.1) *
              (d - (j.1 + 1)).descFactorial (k - (j.1 + 1))) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hK_le)
        _ = j.1 * (typedRows B).card *
              ((d - j.1) * (d.descFactorial j.1 * (d - (j.1 + 1)).descFactorial (k - (j.1 + 1)))) := by
            ring
        _ = j.1 * (typedRows B).card * d.descFactorial k := by
            rw [descFactorial_split_middle d k j.1 j.2]
        _ = j.1 * Ω.card := by rw [hΩ_card]; ring
    have hS_bound : 2 * (d - k + 1) * S_rev ≤ k * (k - 1) * Ω.card := by
      have hsum_j : 2 * ∑ j : Fin k, j.1 = k * (k - 1) := by
        rw [Fin.sum_univ_eq_sum_range (fun n => n) k]
        exact two_mul_sum_range_id k
      calc
        2 * (d - k + 1) * S_rev
            = 2 * ((d - k + 1) * ∑ j : Fin k, (RevAt j).card) := by rw [hS_eq]; ring
        _ = 2 * ∑ j : Fin k, (d - k + 1) * (RevAt j).card := by rw [Finset.mul_sum]
        _ ≤ 2 * ∑ j : Fin k, j.1 * Ω.card :=
            Nat.mul_le_mul_left 2 (Finset.sum_le_sum (fun j _ => hRev_bound j))
        _ = (2 * ∑ j : Fin k, j.1) * Ω.card := by rw [← Finset.sum_mul]; ring
        _ = k * (k - 1) * Ω.card := by rw [hsum_j]
    have hMarkov : (R + 1) * Bad3.card ≤ S_rev := by
      calc
        (R + 1) * Bad3.card = ∑ _p ∈ Bad3, (R + 1) := by simp [mul_comm]
        _ ≤ ∑ p ∈ Bad3, revisitCount B p.1 p.2 :=
            Finset.sum_le_sum (fun p hp => (Finset.mem_filter.mp hp).2)
        _ ≤ ∑ p ∈ Ω, revisitCount B p.1 p.2 :=
            Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    have hk_le_8R : k ≤ 8 * (R + 1) := by dsimp [R]; omega
    have hmul : 2 * k * ((d - k + 1) * Bad3.card) ≤ 2 * k * (4 * (k - 1) * Ω.card) := by
      calc
        2 * k * ((d - k + 1) * Bad3.card)
            ≤ 2 * (8 * (R + 1)) * ((d - k + 1) * Bad3.card) :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hk_le_8R)
        _ = 8 * (2 * (d - k + 1) * ((R + 1) * Bad3.card)) := by ring
        _ ≤ 8 * (2 * (d - k + 1) * S_rev) :=
              Nat.mul_le_mul_left 8 (Nat.mul_le_mul_left _ hMarkov)
        _ ≤ 8 * (k * (k - 1) * Ω.card) := Nat.mul_le_mul_left 8 hS_bound
        _ = 2 * k * (4 * (k - 1) * Ω.card) := by ring
    exact Nat.le_of_mul_le_mul_left hmul (by omega)
  have hBadTotal : (d - k + 1) * (Bad1.card + Bad2.card + Bad3.card) ≤
      (k + 4 * k + 4 * (k - 1)) * Ω.card := by
    calc
      (d - k + 1) * (Bad1.card + Bad2.card + Bad3.card)
          = (d - k + 1) * Bad1.card + (d - k + 1) * Bad2.card + (d - k + 1) * Bad3.card := by ring
      _ ≤ k * Ω.card + 4 * k * Ω.card + 4 * (k - 1) * Ω.card := by omega
      _ = (k + 4 * k + 4 * (k - 1)) * Ω.card := by ring
  have hcoef : 2 * (k + 4 * k + 4 * (k - 1)) ≤ d - k + 1 := by dsimp [k]; omega
  have h2Bad : (d - k + 1) * (2 * (Bad1.card + Bad2.card + Bad3.card)) ≤ (d - k + 1) * Ω.card := by
    calc
      (d - k + 1) * (2 * (Bad1.card + Bad2.card + Bad3.card))
          = 2 * ((d - k + 1) * (Bad1.card + Bad2.card + Bad3.card)) := by ring
      _ ≤ 2 * ((k + 4 * k + 4 * (k - 1)) * Ω.card) := Nat.mul_le_mul_left 2 hBadTotal
      _ = (2 * (k + 4 * k + 4 * (k - 1))) * Ω.card := by ring
      _ ≤ (d - k + 1) * Ω.card := Nat.mul_le_mul_right _ hcoef
  have hBad_half : 2 * (Bad1.card + Bad2.card + Bad3.card) ≤ Ω.card :=
    Nat.le_of_mul_le_mul_left h2Bad (by omega)
  change (typedRows B).card * d.descFactorial k ≤ 2 * Good.card
  rw [← hΩ_card]
  omega

end RepeatableBoard

end Hamming.HighDim
