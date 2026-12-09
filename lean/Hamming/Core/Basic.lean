module

public import Hamming.SpecGate
public import Hamming.Contracts
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Logic.Equiv.Fin.Basic

@[expose] public section

/-!
# Core Board Operations, Projections, Alphabet Changes, and Uniqueness

This submodule establishes foundational properties of Hamming boards:
- `disjoint_mask_unique` (Section 3.2),
- `unit_factor_eq` (suppressing a factor of order `1`),
- `project_le` (Lemma 2.2 projection),
- `delete_all_missing_repeatable` (Lemma 2.4),
- `change_alphabets` (Lemma 2.2 simultaneous alphabet change),
- basic helper lemmas on color classes, missing colors, and adding rows.
-/

namespace Hamming.Core

open Hamming.SpecGate Hamming.Contracts

/-! ## Basic properties of `colorInd`, `colorClass`, and `Resolves` -/

theorem colorClass_eq_empty_iff {d : ℕ} {a : Fin d → ℕ} {q : ℕ}
    (B : Board d a q) (p : Fin d) (c : Fin (a p)) :
    B.colorClass p c = ∅ ↔ ∀ r : Fin q, B r p ≠ c := by
  simp [Board.colorClass, Finset.filter_eq_empty_iff]

theorem colorInd_eq_zero_of_colorClass_empty {d : ℕ} {a : Fin d → ℕ} {q : ℕ}
    {B : Board d a q} {p : Fin d} {c : Fin (a p)}
    (h : B.colorClass p c = ∅) (r : Fin q) :
    B.colorInd p c r = 0 := by
  have hne : B r p ≠ c := (colorClass_eq_empty_iff B p c).mp h r
  simp [Board.colorInd, hne]

theorem colorInd_eq_ite_of_singleton {d : ℕ} {a : Fin d → ℕ} {q : ℕ}
    {B : Board d a q} {p : Fin d} {c : Fin (a p)} {r₀ : Fin q}
    (h : B.colorClass p c = {r₀}) (r : Fin q) :
    B.colorInd p c r = if r = r₀ then 1 else 0 := by
  have hiff : B r p = c ↔ r = r₀ := by
    have hmem : r ∈ B.colorClass p c ↔ r ∈ ({r₀} : Finset (Fin q)) := by rw [h]
    simpa [Board.colorClass] using hmem
  simp [Board.colorInd, hiff]

theorem colorClass_of_mem_singletonPegs {d : ℕ} {a : Fin d → ℕ} {q : ℕ}
    {B : Board d a q} {r : Fin q} {p : Fin d}
    (hp : p ∈ B.singletonPegs r) :
    B.colorClass p (B r p) = {r} := by
  have hcard : (B.colorClass p (B r p)).card = 1 := (Finset.mem_filter.mp hp).2
  have hmem : r ∈ B.colorClass p (B r p) := by simp [Board.colorClass]
  rcases Finset.card_eq_one.mp hcard with ⟨r', hr'⟩
  have hrr' : r = r' := by
    rw [hr'] at hmem
    exact Finset.mem_singleton.mp hmem
  subst hrr'
  exact hr'

theorem colorInd_of_isDoubletonEdge {d : ℕ} {a : Fin d → ℕ} {q : ℕ}
    {B : Board d a q} {p : Fin d} {r₁ r₂ : Fin q}
    (h : B.IsDoubletonEdge p r₁ r₂) (w : Fin q) :
    B.colorInd p (B r₁ p) w = (if w = r₁ then 1 else 0) + (if w = r₂ then 1 else 0) := by
  have hiff : B w p = B r₁ p ↔ w = r₁ ∨ w = r₂ := by
    have hmem : w ∈ B.colorClass p (B r₁ p) ↔ w ∈ ({r₁, r₂} : Finset (Fin q)) := by rw [h.2]
    simpa [Board.colorClass] using hmem
  unfold Board.colorInd
  by_cases hw1 : w = r₁
  · subst hw1
    have hne : w ≠ r₂ := h.1
    simp [hne]
  · by_cases hw2 : w = r₂
    · subst hw2
      have h12 : B w p = B r₁ p := hiff.mpr (Or.inr rfl)
      simp [hw1, h12]
    · have hne : B w p ≠ B r₁ p := by
        intro heq
        rcases hiff.mp heq with h1 | h2
        · exact hw1 h1
        · exact hw2 h2
      simp [hw1, hw2, hne]

theorem hasPartialRel_symm {d : ℕ} {a : Fin d → ℕ} {q : ℕ}
    {B : Board d a q} {M N : Finset (Fin d)}
    (h : B.HasPartialRel M N) : B.HasPartialRel N M := by
  rcases h with ⟨f, g, hne, hdiff, hsum⟩
  exact ⟨g, f, hne.symm, fun p hpN hpM => (hdiff p hpM hpN).symm, fun r => (hsum r).symm⟩

theorem resolves_of_agreements_int_eq {d : ℕ} {a : Fin d → ℕ} {q : ℕ}
    {B : Board d a q} (hB : B.Resolves) {x y : HammingVertex d a}
    (h : ∀ r : Fin q, ∑ p : Fin d, B.colorInd p (x p) r = ∑ p : Fin d, B.colorInd p (y p) r) :
    x = y := by
  apply hB
  intro r
  have hz : (B.agreements x r : ℤ) = (B.agreements y r : ℤ) := by
    rw [B.agreements_eq_sum_colorInd, B.agreements_eq_sum_colorInd]
    exact h r
  exact Int.ofNat.inj hz

/-- A resolving board misses at most one color on each peg. -/
theorem missing_color_unique {d : ℕ} {a : Fin d → ℕ} {q : ℕ}
    {B : Board d a q} (ha : ∀ i, 1 ≤ a i) (hB : B.Resolves)
    {p : Fin d} {c₁ c₂ : Fin (a p)}
    (h₁ : B.colorClass p c₁ = ∅) (h₂ : B.colorClass p c₂ = ∅) :
    c₁ = c₂ := by
  let x : HammingVertex d a := fun i => if h : i = p then h ▸ c₁ else ⟨0, ha i⟩
  let y : HammingVertex d a := fun i => if h : i = p then h ▸ c₂ else ⟨0, ha i⟩
  have hxy : x = y := by
    apply resolves_of_agreements_int_eq hB
    intro r
    refine Finset.sum_congr rfl ?_
    intro i _
    by_cases hi : i = p
    · subst hi
      simp only [x, y, ↓reduceDIte]
      rw [colorInd_eq_zero_of_colorClass_empty h₁, colorInd_eq_zero_of_colorClass_empty h₂]
    · simp [x, y, hi]
  have hp := congrFun hxy p
  simpa [x, y] using hp

/-- On any resolving board, each peg uses at least `a p - 1` rows. -/
theorem order_sub_one_le_of_resolves {d : ℕ} {a : Fin d → ℕ} {q : ℕ}
    {B : Board d a q} (ha : ∀ i, 1 ≤ a i) (hB : B.Resolves) (p : Fin d) :
    a p - 1 ≤ q := by
  classical
  let used : Finset (Fin (a p)) := Finset.univ.image (fun r : Fin q => B r p)
  have hcard_le : used.card ≤ q := by
    calc
      used.card ≤ (Finset.univ : Finset (Fin q)).card := Finset.card_image_le
      _ = q := by simp
  have hmiss_le : (Finset.univ \ used).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro c₁ hc₁ c₂ hc₂
    have hm1 : B.colorClass p c₁ = ∅ := by
      rw [colorClass_eq_empty_iff]
      intro r hr
      have : c₁ ∈ used := Finset.mem_image.mpr ⟨r, Finset.mem_univ r, hr⟩
      exact (Finset.mem_sdiff.mp hc₁).2 this
    have hm2 : B.colorClass p c₂ = ∅ := by
      rw [colorClass_eq_empty_iff]
      intro r hr
      have : c₂ ∈ used := Finset.mem_image.mpr ⟨r, Finset.mem_univ r, hr⟩
      exact (Finset.mem_sdiff.mp hc₂).2 this
    exact missing_color_unique ha hB hm1 hm2
  have htot : (Finset.univ \ used).card + used.card = a p := by
    have hsub : used ⊆ (Finset.univ : Finset (Fin (a p))) := Finset.subset_univ _
    rw [Finset.card_sdiff_add_card_eq_card hsub]
    simp
  omega

/-- Adding rows to a board preserves resolution and lifts partial relations back. -/
def appendRows {d : ℕ} {a : Fin d → ℕ} {q₁ q₂ : ℕ}
    (B₁ : Board d a q₁) (B₂ : Board d a q₂) : Board d a (q₁ + q₂) :=
  Fin.addCases B₁ B₂

theorem appendRows_resolves {d : ℕ} {a : Fin d → ℕ} {q₁ q₂ : ℕ}
    {B₁ : Board d a q₁} (hB₁ : B₁.Resolves) (B₂ : Board d a q₂) :
    (appendRows B₁ B₂).Resolves := by
  intro x y hxy
  apply hB₁
  intro r
  have hr := hxy (Fin.castAdd q₂ r)
  simpa [Board.agreements, appendRows, Fin.addCases_left] using hr

theorem appendRows_fullPalette {d : ℕ} {a : Fin d → ℕ} {q₁ q₂ : ℕ}
    {B₁ : Board d a q₁} (hB₁ : B₁.FullPalette) (B₂ : Board d a q₂) :
    (appendRows B₁ B₂).FullPalette := by
  intro p c
  obtain ⟨r, hr⟩ := hB₁ p c
  refine ⟨Fin.castAdd q₂ r, ?_⟩
  simp only [Board.colorClass, Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
  simpa [appendRows] using hr

theorem appendRows_hasPartialRel_left {d : ℕ} {a : Fin d → ℕ} {q₁ q₂ : ℕ}
    {B₁ : Board d a q₁} {B₂ : Board d a q₂} {M N : Finset (Fin d)}
    (h : (appendRows B₁ B₂).HasPartialRel M N) : B₁.HasPartialRel M N := by
  rcases h with ⟨f, g, hne, hdiff, hsum⟩
  refine ⟨f, g, hne, hdiff, fun r => ?_⟩
  have hr := hsum (Fin.castAdd q₂ r)
  simpa [Board.colorInd, appendRows, Fin.addCases_left] using hr

/-- Relabeling colors on each peg by a permutation preserves resolution. -/
def relabelColors {d : ℕ} {a : Fin d → ℕ} {q : ℕ}
    (σ : ∀ p : Fin d, Equiv.Perm (Fin (a p))) (B : Board d a q) : Board d a q :=
  fun r p => σ p (B r p)

theorem relabelColors_resolves {d : ℕ} {a : Fin d → ℕ} {q : ℕ}
    (σ : ∀ p : Fin d, Equiv.Perm (Fin (a p))) {B : Board d a q} (hB : B.Resolves) :
    (relabelColors σ B).Resolves := by
  intro x y hxy
  let x' : HammingVertex d a := fun p => (σ p).symm (x p)
  let y' : HammingVertex d a := fun p => (σ p).symm (y p)
  have hxy' : x' = y' := by
    apply hB
    intro r
    have h1 : B.agreements x' r = (relabelColors σ B).agreements x r := by
      unfold Board.agreements relabelColors
      congr 1; ext p
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, x']
      exact (σ p).symm_apply_eq
    have h2 : B.agreements y' r = (relabelColors σ B).agreements y r := by
      unfold Board.agreements relabelColors
      congr 1; ext p
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, y']
      exact (σ p).symm_apply_eq
    rw [h1, h2]
    exact hxy r
  ext p
  have hp := congrFun hxy' p
  exact congrArg Fin.val ((σ p).symm.injective hp)

/-! ## Section 3.2: Disjoint-mask uniqueness -/

theorem disjoint_mask_unique {d : ℕ} {a : Fin d → ℕ} {q : ℕ} (B : Board d a q)
    (ha : ∀ i, 1 ≤ a i) (hB : B.Resolves)
    {M N : Finset (Fin d)} (hdisj : Disjoint M N)
    (f₁ f₂ : ∀ p : Fin d, p ∈ M → Fin (a p))
    (g₁ g₂ : ∀ p : Fin d, p ∈ N → Fin (a p))
    (h₁ : ∀ r : Fin q,
      (∑ p ∈ M.attach, B.colorInd p.1 (f₁ p.1 p.2) r) =
      (∑ p ∈ N.attach, B.colorInd p.1 (g₁ p.1 p.2) r))
    (h₂ : ∀ r : Fin q,
      (∑ p ∈ M.attach, B.colorInd p.1 (f₂ p.1 p.2) r) =
      (∑ p ∈ N.attach, B.colorInd p.1 (g₂ p.1 p.2) r)) :
    (∀ p hp, f₁ p hp = f₂ p hp) ∧ (∀ p hp, g₁ p hp = g₂ p hp) := by
  classical
  let x : HammingVertex d a := fun p =>
    if hpM : p ∈ M then f₁ p hpM
    else if hpN : p ∈ N then g₂ p hpN
    else ⟨0, ha p⟩
  let y : HammingVertex d a := fun p =>
    if hpM : p ∈ M then f₂ p hpM
    else if hpN : p ∈ N then g₁ p hpN
    else ⟨0, ha p⟩
  have hxy : x = y := by
    apply resolves_of_agreements_int_eq hB
    intro r
    have hdiff :
        (∑ p : Fin d, (B.colorInd p (x p) r - B.colorInd p (y p) r)) = 0 := by
      have hsplit :
          ∑ p : Fin d, (B.colorInd p (x p) r - B.colorInd p (y p) r) =
            ∑ p ∈ M ∪ N, (B.colorInd p (x p) r - B.colorInd p (y p) r) := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) ?_
        intro p _ hpMN
        have hpM : p ∉ M := fun h => hpMN (Finset.mem_union_left N h)
        have hpN : p ∉ N := fun h => hpMN (Finset.mem_union_right M h)
        simp [x, y, hpM, hpN]
      rw [hsplit, Finset.sum_union hdisj]
      have hMsum :
          ∑ p ∈ M, (B.colorInd p (x p) r - B.colorInd p (y p) r) =
            (∑ p ∈ M.attach, B.colorInd p.1 (f₁ p.1 p.2) r) -
            (∑ p ∈ M.attach, B.colorInd p.1 (f₂ p.1 p.2) r) := by
        rw [← Finset.sum_sub_distrib, ← Finset.sum_attach M]
        refine Finset.sum_congr rfl ?_
        intro p _
        simp [x, y, p.2]
      have hNsum :
          ∑ p ∈ N, (B.colorInd p (x p) r - B.colorInd p (y p) r) =
            (∑ p ∈ N.attach, B.colorInd p.1 (g₂ p.1 p.2) r) -
            (∑ p ∈ N.attach, B.colorInd p.1 (g₁ p.1 p.2) r) := by
        rw [← Finset.sum_sub_distrib, ← Finset.sum_attach N]
        refine Finset.sum_congr rfl ?_
        intro p _
        have hpM : p.1 ∉ M := Finset.disjoint_right.mp hdisj p.2
        simp [x, y, hpM, p.2]
      rw [hMsum, hNsum, h₁ r, h₂ r]
      ring
    rw [Finset.sum_sub_distrib] at hdiff
    linarith
  constructor
  · intro p hpM
    have hp := congrFun hxy p
    simpa [x, y, hpM] using hp
  · intro p hpN
    have hpM : p ∉ M := Finset.disjoint_right.mp hdisj hpN
    have hp := congrFun hxy p
    simpa [x, y, hpM, hpN] using hp.symm

/-! ## Projection and Unit Factor Suppression -/

/-- Projection onto any subset of pegs does not increase metric dimension (Lemma 2.2). -/
theorem project_le {k d : ℕ} (ι : Fin k ↪ Fin d) (a : Fin d → ℕ)
    (ha : ∀ i, 1 ≤ a i) :
    D k (a ∘ ι) ≤ D d a := by
  classical
  obtain ⟨B, hB⟩ := exists_board_card_eq_D d a
  let B' : Board k (a ∘ ι) (D d a) := fun r j => B r (ι j)
  apply B'.D_le_of_resolves
  intro x y hxy
  let lift : HammingVertex k (a ∘ ι) → HammingVertex d a := fun z p =>
    if h : ∃ j : Fin k, ι j = p then
      let j := Classical.choose h
      have hj : ι j = p := Classical.choose_spec h
      Fin.cast (by rw [← hj]; rfl) (z j)
    else ⟨0, ha p⟩
  have hlift_apply : ∀ (z : HammingVertex k (a ∘ ι)) (j : Fin k), lift z (ι j) = z j := by
    intro z j
    have hex : ∃ j' : Fin k, ι j' = ι j := ⟨j, rfl⟩
    have hj : Classical.choose hex = j := ι.injective (Classical.choose_spec hex)
    ext
    simp only [lift, hex, ↓reduceDIte, Fin.val_cast]
    rw [hj]
  have hlift_eq : lift x = lift y := by
    apply resolves_of_agreements_int_eq hB
    intro r
    have hdiff :
        ∑ p : Fin d, (B.colorInd p (lift x p) r - B.colorInd p (lift y p) r) = 0 := by
      have hsub :
          ∑ p : Fin d, (B.colorInd p (lift x p) r - B.colorInd p (lift y p) r) =
            ∑ p ∈ Finset.univ.map ι, (B.colorInd p (lift x p) r - B.colorInd p (lift y p) r) := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) ?_
        intro p _ hp
        have hnot : ¬ ∃ j : Fin k, ι j = p := by
          rintro ⟨j, rfl⟩
          exact hp (Finset.mem_map.mpr ⟨j, Finset.mem_univ j, rfl⟩)
        simp [lift, hnot]
      rw [hsub, Finset.sum_map, Finset.sum_sub_distrib]
      have hx :
          ∑ j : Fin k, B.colorInd (ι j) (lift x (ι j)) r =
            ∑ j : Fin k, B'.colorInd j (x j) r := by
        refine Finset.sum_congr rfl ?_
        intro j _
        rw [hlift_apply x j]
        rfl
      have hy :
          ∑ j : Fin k, B.colorInd (ι j) (lift y (ι j)) r =
            ∑ j : Fin k, B'.colorInd j (y j) r := by
        refine Finset.sum_congr rfl ?_
        intro j _
        rw [hlift_apply y j]
        rfl
      rw [hx, hy, ← B'.agreements_eq_sum_colorInd, ← B'.agreements_eq_sum_colorInd, hxy r]
      ring
    rw [Finset.sum_sub_distrib] at hdiff
    linarith
  ext j
  have hj := congrFun hlift_eq (ι j)
  rw [hlift_apply x j, hlift_apply y j] at hj
  exact congrArg Fin.val hj

/-- Suppressing a unit factor in four dimensions: `D_4(1, u, v, A) = D_3(u, v, A)`. -/
def hammingGraph4_unit_iso (u v A : ℕ) :
    hammingGraph 4 ![1, u, v, A] ≃g hammingGraph 3 ![u, v, A] where
  toFun x i := match i with
    | ⟨0, _⟩ => x 1
    | ⟨1, _⟩ => x 2
    | ⟨2, _⟩ => x 3
  invFun y i := match i with
    | ⟨0, _⟩ => ⟨0, Nat.zero_lt_one⟩
    | ⟨1, _⟩ => y 0
    | ⟨2, _⟩ => y 1
    | ⟨3, _⟩ => y 2
  left_inv x := by
    ext i
    fin_cases i
    · have h0 := (x 0).isLt
      simp at h0
      exact h0.symm
    · rfl
    · rfl
    · rfl
  right_inv y := by
    ext i
    fin_cases i <;> rfl
  map_rel_iff' := by
    intro x y
    let toF : HammingVertex 4 ![1, u, v, A] → HammingVertex 3 ![u, v, A] :=
      fun z i => match i with
        | ⟨0, _⟩ => z 1
        | ⟨1, _⟩ => z 2
        | ⟨2, _⟩ => z 3
    change hammingDist (toF x) (toF y) = 1 ↔ hammingDist x y = 1
    have h0 : x 0 = y 0 := by
      have hx := (x 0).isLt
      have hy := (y 0).isLt
      simp at hx hy
      exact Fin.ext (by omega)
    have hcard : hammingDist (toF x) (toF y) = hammingDist x y := by
      unfold hammingDist
      rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_three, Fin.sum_univ_four]
      simp only [toF, h0, ne_eq, not_true_eq_false, ↓reduceIte, zero_add]
      rfl
    rw [hcard]

theorem unit_factor_eq (u v A : ℕ) (_hu : 1 ≤ u) (_hv : 1 ≤ v) (_hA : 1 ≤ A) :
    D4 1 u v A = D 3 ![u, v, A] :=
  metricDim_congr (hammingGraph4_unit_iso u v A)

/-! ## Lemma 2.4: Deleting one missing color per peg yields a repeatable board -/

private def embedSkip {n : ℕ} (hn : 2 ≤ n) (c₀ : Fin n) (k : Fin (n - 1)) : Fin n :=
  if h : k.val < c₀.val then
    ⟨k.val, lt_trans h c₀.isLt⟩
  else
    ⟨k.val + 1, by omega⟩

private theorem embedSkip_ne {n : ℕ} (hn : 2 ≤ n) (c₀ : Fin n) (k : Fin (n - 1)) :
    embedSkip hn c₀ k ≠ c₀ := by
  unfold embedSkip
  split_ifs with h
  · intro heq
    have hv := congrArg Fin.val heq
    dsimp at hv
    omega
  · intro heq
    have hv := congrArg Fin.val heq
    dsimp at hv
    omega

private theorem embedSkip_injective {n : ℕ} (hn : 2 ≤ n) (c₀ : Fin n) :
    Function.Injective (embedSkip hn c₀) := by
  intro k₁ k₂ heq
  have hv := congrArg Fin.val heq
  unfold embedSkip at hv
  split_ifs at hv with h1 h2 h2 <;> dsimp at hv
  · exact Fin.ext hv
  · omega
  · omega
  · exact Fin.ext (by omega)

private def unembedSkip {n : ℕ} (hn : 2 ≤ n) (c₀ : Fin n) (c : Fin n) (hc : c ≠ c₀) :
    Fin (n - 1) :=
  if h : c.val < c₀.val then
    ⟨c.val, by omega⟩
  else
    ⟨c.val - 1, by
      have hne : c.val ≠ c₀.val := fun hv => hc (Fin.ext hv)
      omega⟩

private theorem embedSkip_unembedSkip {n : ℕ} (hn : 2 ≤ n) (c₀ c : Fin n) (hc : c ≠ c₀) :
    embedSkip hn c₀ (unembedSkip hn c₀ c hc) = c := by
  have hne : c.val ≠ c₀.val := fun hv => hc (Fin.ext hv)
  unfold unembedSkip
  split_ifs with h1
  · unfold embedSkip
    have h2 : (⟨c.val, by omega⟩ : Fin (n - 1)).val < c₀.val := h1
    simp only [h2, ↓reduceDIte]
  · unfold embedSkip
    have h2 : ¬ (⟨c.val - 1, by omega⟩ : Fin (n - 1)).val < c₀.val := by dsimp; omega
    simp only [h2, ↓reduceDIte]
    exact Fin.ext (by dsimp; omega)

theorem delete_all_missing_repeatable {d : ℕ} {a : Fin d → ℕ} {q : ℕ}
    (_hd : 1 ≤ d) (ha : ∀ i, 2 ≤ a i)
    (B : Board d a q) (hB : B.Resolves)
    (hmiss : ∀ p : Fin d, ∃ c : Fin (a p), B.colorClass p c = ∅) :
    ∃ B' : Board d (fun p => a p - 1) q, B'.IsRepeatable := by
  classical
  let c₀ : ∀ p : Fin d, Fin (a p) := fun p => Classical.choose (hmiss p)
  have hc₀ : ∀ p : Fin d, B.colorClass p (c₀ p) = ∅ := fun p => Classical.choose_spec (hmiss p)
  have hne_row : ∀ (r : Fin q) (p : Fin d), B r p ≠ c₀ p :=
    fun r p => (colorClass_eq_empty_iff B p (c₀ p)).mp (hc₀ p) r
  let B' : Board d (fun p => a p - 1) q :=
    fun r p => unembedSkip (ha p) (c₀ p) (B r p) (hne_row r p)
  have hind : ∀ (p : Fin d) (k : Fin (a p - 1)) (r : Fin q),
      B.colorInd p (embedSkip (ha p) (c₀ p) k) r = B'.colorInd p k r := by
    intro p k r
    unfold Board.colorInd B'
    have hiff : B r p = embedSkip (ha p) (c₀ p) k ↔
        unembedSkip (ha p) (c₀ p) (B r p) (hne_row r p) = k := by
      constructor
      · intro h
        apply embedSkip_injective (ha p) (c₀ p)
        rw [embedSkip_unembedSkip, h]
      · intro h
        rw [← h, embedSkip_unembedSkip]
    simp [hiff]
  refine ⟨B', ?_, ?_⟩
  · intro x y hxy
    let x' : HammingVertex d a := fun p => embedSkip (ha p) (c₀ p) (x p)
    let y' : HammingVertex d a := fun p => embedSkip (ha p) (c₀ p) (y p)
    have hxy' : x' = y' := by
      apply resolves_of_agreements_int_eq hB
      intro r
      have hx : ∑ p : Fin d, B.colorInd p (x' p) r = ∑ p : Fin d, B'.colorInd p (x p) r :=
        Finset.sum_congr rfl (fun p _ => hind p (x p) r)
      have hy : ∑ p : Fin d, B.colorInd p (y' p) r = ∑ p : Fin d, B'.colorInd p (y p) r :=
        Finset.sum_congr rfl (fun p _ => hind p (y p) r)
      rw [hx, hy, ← B'.agreements_eq_sum_colorInd, ← B'.agreements_eq_sum_colorInd, hxy r]
    ext p
    have hp := congrFun hxy' p
    exact congrArg Fin.val (embedSkip_injective (ha p) (c₀ p) hp)
  · intro M N hdisj hpar
    rcases hpar with ⟨f, g, hne, _, hsum⟩
    let x : HammingVertex d a := fun p =>
      if hpM : p ∈ M then embedSkip (ha p) (c₀ p) (f p hpM) else c₀ p
    let y : HammingVertex d a := fun p =>
      if hpN : p ∈ N then embedSkip (ha p) (c₀ p) (g p hpN) else c₀ p
    have hxy : x = y := by
      apply resolves_of_agreements_int_eq hB
      intro r
      have hx : ∑ p : Fin d, B.colorInd p (x p) r =
          ∑ p ∈ M.attach, B'.colorInd p.1 (f p.1 p.2) r := by
        calc
          ∑ p : Fin d, B.colorInd p (x p) r = ∑ p ∈ M, B.colorInd p (x p) r := by
            symm
            refine Finset.sum_subset (Finset.subset_univ M) ?_
            intro p _ hpM
            simp only [x, hpM, ↓reduceDIte]
            exact colorInd_eq_zero_of_colorClass_empty (hc₀ p) r
          _ = ∑ p ∈ M.attach, B.colorInd p.1 (x p.1) r := (Finset.sum_attach M _).symm
          _ = ∑ p ∈ M.attach, B'.colorInd p.1 (f p.1 p.2) r := by
            refine Finset.sum_congr rfl ?_
            intro p _
            simp only [x, p.2, ↓reduceDIte]
            exact hind p.1 (f p.1 p.2) r
      have hy : ∑ p : Fin d, B.colorInd p (y p) r =
          ∑ p ∈ N.attach, B'.colorInd p.1 (g p.1 p.2) r := by
        calc
          ∑ p : Fin d, B.colorInd p (y p) r = ∑ p ∈ N, B.colorInd p (y p) r := by
            symm
            refine Finset.sum_subset (Finset.subset_univ N) ?_
            intro p _ hpN
            simp only [y, hpN, ↓reduceDIte]
            exact colorInd_eq_zero_of_colorClass_empty (hc₀ p) r
          _ = ∑ p ∈ N.attach, B.colorInd p.1 (y p.1) r := (Finset.sum_attach N _).symm
          _ = ∑ p ∈ N.attach, B'.colorInd p.1 (g p.1 p.2) r := by
            refine Finset.sum_congr rfl ?_
            intro p _
            simp only [y, p.2, ↓reduceDIte]
            exact hind p.1 (g p.1 p.2) r
      rw [hx, hy]
      exact hsum r
    rcases hne with ⟨p, hpM⟩ | ⟨p, hpN⟩
    · have hpN : p ∉ N := Finset.disjoint_left.mp hdisj hpM
      have hp := congrFun hxy p
      simp only [x, y, hpM, hpN, ↓reduceDIte] at hp
      exact embedSkip_ne (ha p) (c₀ p) (f p hpM) hp
    · have hpM : p ∉ M := Finset.disjoint_right.mp hdisj hpN
      have hp := congrFun hxy p
      simp only [x, y, hpM, hpN, ↓reduceDIte] at hp
      exact embedSkip_ne (ha p) (c₀ p) (g p hpN) hp.symm

/-! ## Lemma 2.2: Simultaneous alphabet change -/

private theorem change_alphabets_nonempty {d : ℕ} {c a : Fin d → ℕ} {q : ℕ}
    (hq : 0 < q) (hc : ∀ i, 1 ≤ c i) (ha : ∀ i, 1 ≤ a i)
    (B₀ : Board d c q) (hB₀ : B₀.Resolves) :
    D d a ≤ q + ∑ p : Fin d, guardCost (c p) (a p) := by
  classical
  -- Step 1: Relabel colors on each peg so row 0 is all zeros.
  let r₀ : Fin q := ⟨0, hq⟩
  let σ : ∀ p : Fin d, Equiv.Perm (Fin (c p)) :=
    fun p => Equiv.swap (B₀ r₀ p) ⟨0, hc p⟩
  let B : Board d c q := relabelColors σ B₀
  have hB : B.Resolves := relabelColors_resolves σ hB₀
  have hB0 : ∀ p : Fin d, B r₀ p = ⟨0, hc p⟩ := by
    intro p
    simp [B, relabelColors, σ]
  -- Step 2: Recode original rows to alphabet `a` and define guard rows.
  let recodeRow : Board d a q := fun r p =>
    if h : (B r p).val < a p then ⟨(B r p).val, h⟩ else ⟨0, ha p⟩
  have hrecode0 : ∀ p : Fin d, recodeRow r₀ p = ⟨0, ha p⟩ := by
    intro p
    have hlt : (0 : ℕ) < a p := ha p
    simp [recodeRow, hB0 p, hlt]
  let guardRow : (Σ p : Fin d, Fin (guardCost (c p) (a p))) → HammingVertex d a :=
    fun ⟨p₀, k⟩ p =>
      if hp : p = p₀ then
        hp ▸ (if hlt : a p₀ < c p₀ then
            if h2 : 1 < a p₀ then ⟨1, h2⟩ else ⟨0, ha p₀⟩
          else
            ⟨c p₀ + k.val, by
              have hk : k.val < guardCost (c p₀) (a p₀) := k.isLt
              simp only [guardCost, hlt, ↓reduceIte] at hk
              omega⟩)
      else ⟨0, ha p⟩
  -- Assemble the board of size `q + ∑ p, guardCost (c p) (a p)`.
  let gTot : ℕ := ∑ p : Fin d, guardCost (c p) (a p)
  have hcardG : Fintype.card (Σ p : Fin d, Fin (guardCost (c p) (a p))) = gTot := by
    simp [gTot]
  let eG : (Σ p : Fin d, Fin (guardCost (c p) (a p))) ≃ Fin gTot :=
    Fintype.equivFinOfCardEq hcardG
  let G : Board d a gTot := fun r => guardRow (eG.symm r)
  let B' : Board d a (q + gTot) := appendRows recodeRow G
  apply B'.D_le_of_resolves
  intro x y hxy
  -- Agreement equality on row r₀ and on every guard row.
  have hrec_eq : ∀ r : Fin q,
      recodeRow.agreements x r = recodeRow.agreements y r := by
    intro r
    have hr := hxy (Fin.castAdd gTot r)
    simpa [B', Board.agreements, appendRows, Fin.addCases_left] using hr
  have hguard_eq : ∀ (p₀ : Fin d) (k : Fin (guardCost (c p₀) (a p₀))),
      (∑ p : Fin d, (if guardRow ⟨p₀, k⟩ p = x p then (1 : ℤ) else 0)) =
      (∑ p : Fin d, (if guardRow ⟨p₀, k⟩ p = y p then (1 : ℤ) else 0)) := by
    intro p₀ k
    have hr := hxy (Fin.natAdd q (eG ⟨p₀, k⟩))
    have hz : (B'.agreements x (Fin.natAdd q (eG ⟨p₀, k⟩)) : ℤ) =
        (B'.agreements y (Fin.natAdd q (eG ⟨p₀, k⟩)) : ℤ) := congrArg Nat.cast hr
    rw [B'.agreements_eq_sum_colorInd, B'.agreements_eq_sum_colorInd] at hz
    simpa [B', appendRows, Fin.addCases_right, G, Board.colorInd] using hz
  -- Helper: comparing guard row `(p₀, k)` against row `r₀` isolates peg `p₀`.
  have hguard_diff : ∀ (p₀ : Fin d) (k : Fin (guardCost (c p₀) (a p₀))),
      (if guardRow ⟨p₀, k⟩ p₀ = x p₀ then (1 : ℤ) else 0) -
        (if (⟨0, ha p₀⟩ : Fin (a p₀)) = x p₀ then (1 : ℤ) else 0) =
      (if guardRow ⟨p₀, k⟩ p₀ = y p₀ then (1 : ℤ) else 0) -
        (if (⟨0, ha p₀⟩ : Fin (a p₀)) = y p₀ then (1 : ℤ) else 0) := by
    intro p₀ k
    have h0z :
        (∑ p : Fin d, (if (⟨0, ha p⟩ : Fin (a p)) = x p then (1 : ℤ) else 0)) =
        (∑ p : Fin d, (if (⟨0, ha p⟩ : Fin (a p)) = y p then (1 : ℤ) else 0)) := by
      have hz := congrArg (Nat.cast (R := ℤ)) (hrec_eq r₀)
      rw [recodeRow.agreements_eq_sum_colorInd, recodeRow.agreements_eq_sum_colorInd] at hz
      simpa [Board.colorInd, hrecode0] using hz
    have hsub := congrArg₂ (· - ·) (hguard_eq p₀ k) h0z
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib] at hsub
    have hL :
        ∑ p : Fin d,
            ((if guardRow ⟨p₀, k⟩ p = x p then (1 : ℤ) else 0) -
              (if (⟨0, ha p⟩ : Fin (a p)) = x p then (1 : ℤ) else 0)) =
          (if guardRow ⟨p₀, k⟩ p₀ = x p₀ then (1 : ℤ) else 0) -
            (if (⟨0, ha p₀⟩ : Fin (a p₀)) = x p₀ then (1 : ℤ) else 0) := by
      rw [Finset.sum_eq_single p₀]
      · intro p _ hp
        simp [guardRow, hp]
      · intro h; exact False.elim (h (Finset.mem_univ p₀))
    have hR :
        ∑ p : Fin d,
            ((if guardRow ⟨p₀, k⟩ p = y p then (1 : ℤ) else 0) -
              (if (⟨0, ha p⟩ : Fin (a p)) = y p then (1 : ℤ) else 0)) =
          (if guardRow ⟨p₀, k⟩ p₀ = y p₀ then (1 : ℤ) else 0) -
            (if (⟨0, ha p₀⟩ : Fin (a p₀)) = y p₀ then (1 : ℤ) else 0) := by
      rw [Finset.sum_eq_single p₀]
      · intro p _ hp
        simp [guardRow, hp]
      · intro h; exact False.elim (h (Finset.mem_univ p₀))
    rw [hL, hR] at hsub
    exact hsub
  -- Property A: On shrinking pegs (`a p < c p`), `x p = 0 ↔ y p = 0`.
  have hshrink_zero : ∀ p : Fin d, a p < c p →
      ((x p).val = 0 ↔ (y p).val = 0) := by
    intro p hlt
    by_cases h1 : 1 < a p
    · have hk0 : 0 < guardCost (c p) (a p) := by simp [guardCost, hlt]
      have hd := hguard_diff p ⟨0, hk0⟩
      have hgp : guardRow ⟨p, ⟨0, hk0⟩⟩ p = ⟨1, h1⟩ := by
        simp [guardRow, hlt, h1]
      rw [hgp] at hd
      have hne01 : (⟨1, h1⟩ : Fin (a p)) ≠ ⟨0, ha p⟩ := by
        intro h; have hv := congrArg Fin.val h; simp at hv
      by_cases hx0 : x p = ⟨0, ha p⟩ <;> by_cases hy0 : y p = ⟨0, ha p⟩
      · simp [Fin.ext_iff] at hx0 hy0; simp [hx0, hy0]
      · have _ : (⟨1, h1⟩ : Fin (a p)) ≠ x p := fun h => hne01 (h.trans hx0)
        exfalso
        split_ifs at hd <;> omega
      · have _ : (⟨1, h1⟩ : Fin (a p)) ≠ y p := fun h => hne01 (h.trans hy0)
        exfalso
        split_ifs at hd <;> omega
      · simp [Fin.ext_iff] at hx0 hy0; simp [hx0, hy0]
    · have ha1 : a p = 1 := by have := ha p; omega
      have hx0 : (x p).val = 0 := by have := (x p).isLt; omega
      have hy0 : (y p).val = 0 := by have := (y p).isLt; omega
      simp [hx0, hy0]
  -- Property B: On enlarging pegs (`c p < a p`), new colors are identified identically.
  have henlarge_new : ∀ p : Fin d, c p < a p →
      ∀ h : Fin (a p), c p ≤ h.val → (x p = h ↔ y p = h) := by
    intro p hlt h hh
    have hnotlt : ¬ a p < c p := by omega
    have hk : h.val - c p < guardCost (c p) (a p) := by
      simp only [guardCost, hnotlt, ↓reduceIte]
      have := h.isLt; omega
    have hd := hguard_diff p ⟨h.val - c p, hk⟩
    have hgp : guardRow ⟨p, ⟨h.val - c p, hk⟩⟩ p = h := by
      simp only [guardRow, ↓reduceDIte, hnotlt]
      ext
      dsimp
      omega
    rw [hgp] at hd
    have hne0 : h ≠ ⟨0, ha p⟩ := by
      intro heq
      have hv := congrArg Fin.val heq
      dsimp at hv
      have hc1 := hc p
      omega
    by_cases hxh : h = x p <;> by_cases hyh : h = y p
    · simp [hxh.symm, hyh.symm]
    · have _ : (⟨0, ha p⟩ : Fin (a p)) ≠ x p := fun h0 => hne0 (hxh.trans h0.symm)
      exfalso
      split_ifs at hd <;> omega
    · have _ : (⟨0, ha p⟩ : Fin (a p)) ≠ y p := fun h0 => hne0 (hyh.trans h0.symm)
      exfalso
      split_ifs at hd <;> omega
    · simp [Ne.symm hxh, Ne.symm hyh]
  -- Step 3: Lift `x, y` to old secrets `x', y' : HammingVertex d c`.
  let lift : HammingVertex d a → HammingVertex d c := fun z p =>
    if h : (z p).val < c p then ⟨(z p).val, h⟩ else ⟨0, hc p⟩
  have hxy' : lift x = lift y := by
    apply resolves_of_agreements_int_eq hB
    intro r
    have hrec_z :
        ∑ p : Fin d, recodeRow.colorInd p (x p) r =
        ∑ p : Fin d, recodeRow.colorInd p (y p) r := by
      rw [← recodeRow.agreements_eq_sum_colorInd,
        ← recodeRow.agreements_eq_sum_colorInd, hrec_eq r]
    have hterm : ∀ p : Fin d,
        B.colorInd p (lift x p) r - B.colorInd p (lift y p) r =
        recodeRow.colorInd p (x p) r - recodeRow.colorInd p (y p) r := by
      intro p
      by_cases hlt : a p < c p
      · -- Shrinking peg
        have hxl : (x p).val < c p := lt_trans (x p).isLt hlt
        have hyl : (y p).val < c p := lt_trans (y p).isLt hlt
        by_cases hbr : (B r p).val < a p
        · have hxiff : B r p = lift x p ↔ recodeRow r p = x p := by
            simp [lift, hxl, recodeRow, hbr, Fin.ext_iff]
          have hyiff : B r p = lift y p ↔ recodeRow r p = y p := by
            simp [lift, hyl, recodeRow, hbr, Fin.ext_iff]
          simp [Board.colorInd, hxiff, hyiff]
        · have hxne : B r p ≠ lift x p := by
            intro h; have hv := congrArg Fin.val h
            simp only [lift, hxl, ↓reduceDIte] at hv
            have := (x p).isLt; omega
          have hyne : B r p ≠ lift y p := by
            intro h; have hv := congrArg Fin.val h
            simp only [lift, hyl, ↓reduceDIte] at hv
            have := (y p).isLt; omega
          have hrx : recodeRow r p = x p ↔ (x p).val = 0 := by
            simp [recodeRow, hbr, Fin.ext_iff, eq_comm]
          have hry : recodeRow r p = y p ↔ (y p).val = 0 := by
            simp [recodeRow, hbr, Fin.ext_iff, eq_comm]
          have hxy0 := hshrink_zero p hlt
          simp [Board.colorInd, hxne, hyne, hrx, hry, hxy0]
      · -- Same or enlarging peg (`c p ≤ a p`)
        have hbr : (B r p).val < a p := lt_of_lt_of_le (B r p).isLt (by omega)
        by_cases hxc : (x p).val < c p
        · have hyc : (y p).val < c p := by
            by_contra hge
            have hlt' : c p < a p := by have := (y p).isLt; omega
            have heq := (henlarge_new p hlt' (y p) (by omega)).mpr rfl
            rw [heq] at hxc; omega
          have hxiff : B r p = lift x p ↔ recodeRow r p = x p := by
            simp [lift, hxc, recodeRow, hbr, Fin.ext_iff]
          have hyiff : B r p = lift y p ↔ recodeRow r p = y p := by
            simp [lift, hyc, recodeRow, hbr, Fin.ext_iff]
          simp [Board.colorInd, hxiff, hyiff]
        · have hlt' : c p < a p := by have := (x p).isLt; omega
          have hxy_p : x p = y p := ((henlarge_new p hlt' (x p) (by omega)).mp rfl).symm
          have hyc : ¬ (y p).val < c p := by rw [← hxy_p]; exact hxc
          simp [Board.colorInd, lift, hyc, hxy_p]
    have hsum :
        ∑ p : Fin d, (B.colorInd p (lift x p) r - B.colorInd p (lift y p) r) = 0 := by
      calc
        ∑ p : Fin d, (B.colorInd p (lift x p) r - B.colorInd p (lift y p) r) =
            ∑ p : Fin d, (recodeRow.colorInd p (x p) r - recodeRow.colorInd p (y p) r) :=
          Finset.sum_congr rfl (fun p _ => hterm p)
        _ = 0 := by rw [Finset.sum_sub_distrib, hrec_z, sub_self]
    rw [Finset.sum_sub_distrib] at hsum
    linarith
  -- Step 4: Recover `x = y` from `lift x = lift y`.
  ext p
  by_cases hxc : (x p).val < c p
  · by_cases hyc : (y p).val < c p
    · have hp := congrArg Fin.val (congrFun hxy' p)
      simpa [lift, hxc, hyc] using hp
    · have hlt' : c p < a p := by have := (y p).isLt; omega
      have heq := (henlarge_new p hlt' (y p) (by omega)).mpr rfl
      rw [heq] at hxc; omega
  · have hlt' : c p < a p := by have := (x p).isLt; omega
    have heq := ((henlarge_new p hlt' (x p) (by omega)).mp rfl).symm
    exact congrArg Fin.val heq

theorem change_alphabets {d : ℕ} {c a : Fin d → ℕ} {q : ℕ}
    (hc : ∀ i, 1 ≤ c i) (ha : ∀ i, 1 ≤ a i)
    (hB : ∃ B : Board d c q, B.Resolves) :
    D d a ≤ q + (if q = 0 then 1 else 0) + ∑ p : Fin d, guardCost (c p) (a p) := by
  rcases hB with ⟨B, hB⟩
  by_cases hq : q = 0
  · subst hq
    let B₁ : Board d c 1 := fun _ p => ⟨0, hc p⟩
    have hB₁ : B₁.Resolves := by
      intro x y _
      apply hB
      intro r; exact Fin.elim0 r
    have h := change_alphabets_nonempty Nat.zero_lt_one hc ha B₁ hB₁
    simpa using h
  · have hpos : 0 < q := Nat.pos_of_ne_zero hq
    have h := change_alphabets_nonempty hpos hc ha B hB
    simpa [hq] using h

end Hamming.Core
