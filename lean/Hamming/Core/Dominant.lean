module

public import Hamming.Core.Basic
public import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# Dominant Factor Threshold and Sharpness (Proposition 6.2)

This submodule proves `prop6_dominant_factor`:
1. For all `1 ≤ s ≤ u ≤ v` and `2 * v + 1 ≤ A`, `D_4(s, u, v, A) = A - 1`.
2. Sharpness: `D_4(3, 3, 3, 6) = 6`, so the additive constant `+1` in `A ≥ 2v + C` is best possible.
-/

namespace Hamming.Core

open Hamming.SpecGate Hamming.Contracts

/-! ## Forbidden difference set `E` -/

/-- A signed row vector lies in `E = {0} ∪ {±e_r} ∪ {e_r - e_t}` iff it is a difference of at
most two unit indicators indexed by `Option (Fin q)`. -/
private def InE {q : ℕ} (f : Fin q → ℤ) : Prop :=
  ∃ o₁ o₂ : Option (Fin q), ∀ r : Fin q,
    f r = (if o₁ = some r then (1 : ℤ) else 0) - (if o₂ = some r then (1 : ℤ) else 0)

/-! ## Part 1: Three-peg `2v`-row prefix avoiding `E` -/

/-- The three orthogonal Walsh contrasts on `Fin 4`. -/
private def contrast (i : Fin 3) (t : Fin 4) : ℤ :=
  match i, t with
  | 0, 0 => 1 | 0, 1 => 1 | 0, 2 => -1 | 0, 3 => -1
  | 1, 0 => 1 | 1, 1 => -1 | 1, 2 => 1 | 1, 3 => -1
  | 2, 0 => 1 | 2, 1 => -1 | 2, 2 => -1 | 2, 3 => 1

/-- The matching bit `0` or `1` of peg `i` on position `t` in a 4-row block. -/
private def matchBit (i : Fin 3) (t : Fin 4) : ℕ :=
  if contrast i t = 1 then 0 else 1

private theorem contrast_ortho_matchBit :
    ∀ i j : Fin 3, ∀ bit : Fin 2,
      (∑ t : Fin 4, contrast i t * (if matchBit j t = bit.val then (1 : ℤ) else 0)) =
        if i = j then (if bit.val = 0 then 2 else -2) else 0 := by
  decide

private theorem matchBit_card_two :
    ∀ i : Fin 3, ∀ bit : Fin 2,
      (∑ t : Fin 4, (if matchBit i t = bit.val then (1 : ℤ) else 0)) = 2 := by
  decide

private theorem contrast_pair_pattern :
    ∀ t₁ t₂ : Fin 4, t₁ ≠ t₂ →
      ∃ i₁ i₂ i₃ : Fin 3,
        i₁ ≠ i₂ ∧ i₁ ≠ i₃ ∧ i₂ ≠ i₃ ∧
        |contrast i₁ t₁ - contrast i₁ t₂| = 2 ∧
        |contrast i₂ t₁ - contrast i₂ t₂| = 2 ∧
        contrast i₃ t₁ - contrast i₃ t₂ = 0 := by
  decide

private theorem mod_succ_ne {k n : ℕ} (hk : 2 ≤ k) : n % k ≠ (n + 1) % k := by
  have h1 : n % k < k := Nat.mod_lt n (by omega)
  have hdiv := Nat.div_add_mod n k
  by_cases h : n % k + 1 = k
  · have : n + 1 = k * (n / k + 1) := by nlinarith
    rw [this, Nat.mul_mod_right]
    omega
  · have hlt : n % k + 1 < k := by omega
    have : n + 1 = k * (n / k) + (n % k + 1) := by omega
    rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
    omega

private theorem exists_dominant_prefix {s u v : ℕ}
    (hs : 1 ≤ s) (hsu : s ≤ u) (huv : u ≤ v) (hv2 : 2 ≤ v) :
    ∃ P : Board 3 ![s, u, v] (2 * v),
      ∀ x y : HammingVertex 3 ![s, u, v], x ≠ y →
        ¬ InE (fun r => (P.agreements x r : ℤ) - (P.agreements y r : ℤ)) := by
  let a : Fin 3 → ℕ := ![s, u, v]
  have ha1 : ∀ i : Fin 3, 1 ≤ a i := by
    intro i; fin_cases i <;> dsimp [a] <;> omega
  have hav : ∀ i : Fin 3, a i ≤ v := by
    intro i; fin_cases i <;> dsimp [a] <;> omega
  let m : ℕ := v / 2
  let w : ℕ := 2 * m
  have hw2 : 2 ≤ w := by omega
  have hw_le : w ≤ v := by omega
  have hv_le_w1 : v ≤ w + 1 := by omega
  let a' : Fin 3 → ℕ := fun i => min (a i) w
  have ha'_pos : ∀ i : Fin 3, 0 < a' i := fun i => lt_min (ha1 i) (by omega)
  have ha'_le_a : ∀ i : Fin 3, a' i ≤ a i := fun i => min_le_left _ _
  have ha'_le_w : ∀ i : Fin 3, a' i ≤ w := fun i => min_le_right _ _
  let P : Board 3 a (2 * v) := fun r i =>
    if _hr : r.val < 2 * w then
      let b : ℕ := r.val / 4
      let t : Fin 4 := ⟨r.val % 4, Nat.mod_lt _ (by decide)⟩
      ⟨(2 * b + matchBit i t) % a' i,
        lt_of_lt_of_le (Nat.mod_lt _ (ha'_pos i)) (ha'_le_a i)⟩
    else
      if _hnew : a i = v then
        if r.val = 2 * w then
          if i = 2 then ⟨0, ha1 i⟩ else ⟨w, by omega⟩
        else
          if i = 1 then ⟨0, ha1 i⟩ else ⟨w, by omega⟩
      else ⟨0, ha1 i⟩
  refine ⟨P, ?_⟩
  intro x y hne ⟨o₁, o₂, ho⟩
  have hx_lt_a : ∀ i : Fin 3, (x i).val < a i := fun i => (x i).isLt
  have hy_lt_a : ∀ i : Fin 3, (y i).val < a i := fun i => (y i).isLt
  let Δ : Fin (2 * v) → ℤ := fun r => (P.agreements x r : ℤ) - (P.agreements y r : ℤ)
  let rowOf : Fin m → Fin 4 → Fin (2 * v) := fun b t =>
    ⟨4 * b.val + t.val, by have := b.isLt; have := t.isLt; omega⟩
  have hrow_lt : ∀ (b : Fin m) (t : Fin 4), (rowOf b t).val < 2 * w := by
    intro b t; dsimp [rowOf]; have := b.isLt; have := t.isLt; omega
  have hrow_inj : ∀ {b : Fin m} {t₁ t₂ : Fin 4}, rowOf b t₁ = rowOf b t₂ → t₁ = t₂ := by
    intro b t₁ t₂ h
    have hv : 4 * b.val + t₁.val = 4 * b.val + t₂.val := congrArg Fin.val h
    exact Fin.ext (by omega)
  have hP_block : ∀ (b : Fin m) (t : Fin 4) (i : Fin 3),
      P (rowOf b t) i = ⟨(2 * b.val + matchBit i t) % a' i,
        lt_of_lt_of_le (Nat.mod_lt _ (ha'_pos i)) (ha'_le_a i)⟩ := by
    intro b t i
    have hlt := hrow_lt b t
    have hdiv : (4 * b.val + t.val) / 4 = b.val := by have := t.isLt; omega
    have hmod : (4 * b.val + t.val) % 4 = t.val := by have := t.isLt; omega
    have ht_eq : (⟨(4 * b.val + t.val) % 4, Nat.mod_lt _ (by decide)⟩ : Fin 4) = t :=
      Fin.ext hmod
    ext
    change (P (rowOf b t) i).val = (2 * b.val + matchBit i t) % a' i
    simp only [P, hlt, ↓reduceDIte, rowOf]
    rw [hdiv, ht_eq]
  let col0 : Fin m → ∀ i : Fin 3, Fin (a i) := fun b i =>
    ⟨(2 * b.val) % a' i, lt_of_lt_of_le (Nat.mod_lt _ (ha'_pos i)) (ha'_le_a i)⟩
  let col1 : Fin m → ∀ i : Fin 3, Fin (a i) := fun b i =>
    ⟨(2 * b.val + 1) % a' i, lt_of_lt_of_le (Nat.mod_lt _ (ha'_pos i)) (ha'_le_a i)⟩
  have hcol_ne : ∀ (b : Fin m) (i : Fin 3), 2 ≤ a i → col0 b i ≠ col1 b i := by
    intro b i hai heq
    have hv : (2 * b.val) % a' i = (2 * b.val + 1) % a' i := congrArg Fin.val heq
    exact mod_succ_ne (le_min hai hw2) hv
  have hcolInd_block : ∀ (b : Fin m) (i : Fin 3) (c : Fin (a i)) (t : Fin 4),
      2 ≤ a i →
      P.colorInd i c (rowOf b t) =
        (if c = col0 b i then if matchBit i t = 0 then 1 else 0 else 0) +
        (if c = col1 b i then if matchBit i t = 1 then 1 else 0 else 0) := by
    intro b i c t hai
    unfold Board.colorInd
    rw [hP_block b t i]
    have hmb : matchBit i t = 0 ∨ matchBit i t = 1 := by
      unfold matchBit; split_ifs <;> simp
    have hne01 := hcol_ne b i hai
    rcases hmb with h0 | h1
    · have heq : (⟨(2 * b.val + matchBit i t) % a' i,
          lt_of_lt_of_le (Nat.mod_lt _ (ha'_pos i)) (ha'_le_a i)⟩ : Fin (a i)) = col0 b i := by
        ext; simp [col0, h0]
      rw [heq, h0]
      by_cases hc : c = col0 b i
      · subst hc; simp [hne01]
      · simp [hc, Ne.symm hc]
    · have heq : (⟨(2 * b.val + matchBit i t) % a' i,
          lt_of_lt_of_le (Nat.mod_lt _ (ha'_pos i)) (ha'_le_a i)⟩ : Fin (a i)) = col1 b i := by
        ext; simp [col1, h1]
      rw [heq, h1]
      by_cases hc : c = col1 b i
      · subst hc; simp [hne01.symm]
      · simp [hc, Ne.symm hc]
  -- Dot product of `Δ` with `contrast i` on block `b`.
  have hdot_block : ∀ (b : Fin m) (i : Fin 3),
      (∑ t : Fin 4, contrast i t * Δ (rowOf b t)) =
        if 2 ≤ a i then
          2 * ((if x i = col0 b i then (1 : ℤ) else 0) - (if x i = col1 b i then 1 else 0) -
               ((if y i = col0 b i then 1 else 0) - (if y i = col1 b i then 1 else 0)))
        else 0 := by
    intro b i
    have hΔ_sum : ∀ t : Fin 4, Δ (rowOf b t) =
        ∑ j : Fin 3, (P.colorInd j (x j) (rowOf b t) - P.colorInd j (y j) (rowOf b t)) := by
      intro t
      dsimp only [Δ]
      rw [P.agreements_eq_sum_colorInd, P.agreements_eq_sum_colorInd, ← Finset.sum_sub_distrib]
    simp_rw [hΔ_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hterm : ∀ j : Fin 3,
        (∑ t : Fin 4, contrast i t * (P.colorInd j (x j) (rowOf b t) - P.colorInd j (y j) (rowOf b t))) =
        if j = i then
          if 2 ≤ a i then
            2 * ((if x i = col0 b i then (1 : ℤ) else 0) - (if x i = col1 b i then 1 else 0) -
                 ((if y i = col0 b i then 1 else 0) - (if y i = col1 b i then 1 else 0)))
          else 0
        else 0 := by
      intro j
      by_cases haj : 2 ≤ a j
      · have hpiece : ∀ c : Fin (a j),
            (∑ t : Fin 4, contrast i t * P.colorInd j c (rowOf b t)) =
            if i = j then
              2 * ((if c = col0 b j then (1 : ℤ) else 0) - (if c = col1 b j then 1 else 0))
            else 0 := by
          intro c
          simp_rw [hcolInd_block b j c _ haj, mul_add, Finset.sum_add_distrib]
          have h0 : ∑ t : Fin 4, contrast i t *
              (if c = col0 b j then if matchBit j t = 0 then (1 : ℤ) else 0 else 0) =
              (if c = col0 b j then (1 : ℤ) else 0) *
                (∑ t : Fin 4, contrast i t * (if matchBit j t = (0 : Fin 2).val then (1 : ℤ) else 0)) := by
            by_cases hc : c = col0 b j <;> simp [hc]
          have h1 : ∑ t : Fin 4, contrast i t *
              (if c = col1 b j then if matchBit j t = 1 then (1 : ℤ) else 0 else 0) =
              (if c = col1 b j then (1 : ℤ) else 0) *
                (∑ t : Fin 4, contrast i t * (if matchBit j t = (1 : Fin 2).val then (1 : ℤ) else 0)) := by
            by_cases hc : c = col1 b j <;> simp [hc]
          rw [h0, h1, contrast_ortho_matchBit i j 0, contrast_ortho_matchBit i j 1]
          simp only [Fin.val_zero, Fin.val_one, ↓reduceIte, one_ne_zero]
          split_ifs <;> ring
        have hsub :
            (∑ t : Fin 4, contrast i t * (P.colorInd j (x j) (rowOf b t) - P.colorInd j (y j) (rowOf b t))) =
            (∑ t : Fin 4, contrast i t * P.colorInd j (x j) (rowOf b t)) -
            (∑ t : Fin 4, contrast i t * P.colorInd j (y j) (rowOf b t)) := by
          simp_rw [mul_sub, Finset.sum_sub_distrib]
        rw [hsub, hpiece (x j), hpiece (y j)]
        by_cases hji : j = i
        · subst hji; simp [haj]; ring
        · simp [hji, Ne.symm hji]
      · have hxyj : x j = y j := by
          have := ha1 j; have := hx_lt_a j; have := hy_lt_a j; exact Fin.ext (by omega)
        simp only [hxyj, sub_self, mul_zero, Finset.sum_const_zero]
        by_cases hji : j = i
        · subst hji; simp [haj]
        · simp [hji]
    simp_rw [hterm]
    simp
  -- Sum of `Δ` on each block `b`.
  have hsum_block : ∀ b : Fin m,
      (∑ t : Fin 4, Δ (rowOf b t)) =
        ∑ j : Fin 3,
          if 2 ≤ a j then
            2 * (((if x j = col0 b j then (1 : ℤ) else 0) + (if x j = col1 b j then 1 else 0)) -
                 ((if y j = col0 b j then 1 else 0) + (if y j = col1 b j then 1 else 0)))
          else 0 := by
    intro b
    have hΔ_sum : ∀ t : Fin 4, Δ (rowOf b t) =
        ∑ j : Fin 3, (P.colorInd j (x j) (rowOf b t) - P.colorInd j (y j) (rowOf b t)) := by
      intro t
      dsimp only [Δ]
      rw [P.agreements_eq_sum_colorInd, P.agreements_eq_sum_colorInd, ← Finset.sum_sub_distrib]
    simp_rw [hΔ_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl ?_
    intro j _
    by_cases haj : 2 ≤ a j
    · simp only [haj, ↓reduceIte]
      have hpiece : ∀ c : Fin (a j),
          (∑ t : Fin 4, P.colorInd j c (rowOf b t)) =
          2 * ((if c = col0 b j then (1 : ℤ) else 0) + (if c = col1 b j then 1 else 0)) := by
        intro c
        simp_rw [hcolInd_block b j c _ haj, Finset.sum_add_distrib]
        have h0 : ∑ t : Fin 4, (if c = col0 b j then if matchBit j t = 0 then (1 : ℤ) else 0 else 0) =
            (if c = col0 b j then (1 : ℤ) else 0) *
              (∑ t : Fin 4, if matchBit j t = (0 : Fin 2).val then (1 : ℤ) else 0) := by
          by_cases hc : c = col0 b j <;> simp [hc]
        have h1 : ∑ t : Fin 4, (if c = col1 b j then if matchBit j t = 1 then (1 : ℤ) else 0 else 0) =
            (if c = col1 b j then (1 : ℤ) else 0) *
              (∑ t : Fin 4, if matchBit j t = (1 : Fin 2).val then (1 : ℤ) else 0) := by
          by_cases hc : c = col1 b j <;> simp [hc]
        rw [h0, h1, matchBit_card_two j 0, matchBit_card_two j 1]
        ring
      rw [Finset.sum_sub_distrib, hpiece (x j), hpiece (y j)]
      ring
    · have hxyj : x j = y j := by
        have := ha1 j; have := hx_lt_a j; have := hy_lt_a j; exact Fin.ext (by omega)
      simp [haj, hxyj]
  have hold_occurs : ∀ (i : Fin 3) (c : Fin (a i)), c.val < a' i →
      ∃ b : Fin m, c = col0 b i ∨ c = col1 b i := by
    intro i c hc
    have hlt_w : c.val < w := lt_of_lt_of_le hc (ha'_le_w i)
    let b : Fin m := ⟨c.val / 2, by omega⟩
    refine ⟨b, ?_⟩
    by_cases heven : c.val % 2 = 0
    · left
      ext
      change c.val = (2 * (c.val / 2)) % a' i
      have h2b : 2 * (c.val / 2) = c.val := by omega
      rw [h2b, Nat.mod_eq_of_lt hc]
    · right
      ext
      change c.val = (2 * (c.val / 2) + 1) % a' i
      have h2b : 2 * (c.val / 2) + 1 = c.val := by omega
      rw [h2b, Nat.mod_eq_of_lt hc]
  -- If `dot_i = 0` on all blocks `b`, then `x i = y i`.
  have hzero_dots_eq : ∀ i : Fin 3,
      (∀ b : Fin m, (∑ t : Fin 4, contrast i t * Δ (rowOf b t)) = 0) → x i = y i := by
    intro i hall
    by_contra hxyi
    have hai : 2 ≤ a i := by
      have := ha1 i; have := hx_lt_a i; have := hy_lt_a i
      by_contra hlt; exact hxyi (Fin.ext (by omega))
    have hex_old : (x i).val < a' i ∨ (y i).val < a' i := by
      by_contra hboth
      push Not at hboth
      have hxv : (x i).val < v := lt_of_lt_of_le (hx_lt_a i) (hav i)
      have hyv : (y i).val < v := lt_of_lt_of_le (hy_lt_a i) (hav i)
      have ha'i : a' i = w := by
        dsimp only [a']
        by_cases hle : a i ≤ w
        · have := hx_lt_a i; have h1 : a' i ≤ (x i).val := hboth.1
          dsimp only [a'] at h1; rw [min_eq_left hle] at h1; omega
        · exact min_eq_right (by omega)
      exact hxyi (Fin.ext (by omega))
    have hbreak : ∀ c : Fin (a i), (c = x i ∨ c = y i) → c.val < a' i → False := by
      intro c hc hcold
      obtain ⟨b, hb⟩ := hold_occurs i c hcold
      have hd := hall b
      rw [hdot_block b i] at hd
      simp only [hai, ↓reduceIte] at hd
      have hne01 := hcol_ne b i hai
      rcases hc with rfl | rfl <;> rcases hb with h0 | h1
      · rw [h0] at hd hxyi
        have hyn0 : y i ≠ col0 b i := Ne.symm hxyi
        simp only [↓reduceIte, hne01, hyn0] at hd
        split_ifs at hd <;> omega
      · rw [h1] at hd hxyi
        have hyn1 : y i ≠ col1 b i := Ne.symm hxyi
        simp only [↓reduceIte, hne01.symm, hyn1] at hd
        split_ifs at hd <;> omega
      · rw [h0] at hd hxyi
        simp only [↓reduceIte, hne01, hxyi] at hd
        split_ifs at hd <;> omega
      · rw [h1] at hd hxyi
        simp only [↓reduceIte, hne01.symm, hxyi] at hd
        split_ifs at hd <;> omega
    rcases hex_old with hx | hy
    · exact hbreak (x i) (Or.inl rfl) hx
    · exact hbreak (y i) (Or.inr rfl) hy
  have heven_block : ∀ b : Fin m, ∃ k : ℤ, (∑ t : Fin 4, Δ (rowOf b t)) = 2 * k := by
    intro b
    rw [hsum_block b]
    refine ⟨∑ j : Fin 3, if 2 ≤ a j then
        ((if x j = col0 b j then (1 : ℤ) else 0) + (if x j = col1 b j then 1 else 0)) -
        ((if y j = col0 b j then 1 else 0) + (if y j = col1 b j then 1 else 0)) else 0, ?_⟩
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro j _; split_ifs <;> ring
  by_cases hall0 : ∀ b : Fin m, ∀ t : Fin 4, Δ (rowOf b t) = 0
  · apply hne
    ext i
    exact congrArg Fin.val (hzero_dots_eq i (fun b => by simp [hall0 b]))
  · push Not at hall0
    rcases hall0 with ⟨b₀, t₀, hΔne⟩
    have ho_ne : o₁ ≠ o₂ := by
      intro heq; subst heq
      have h0 := ho (rowOf b₀ t₀)
      change Δ (rowOf b₀ t₀) = _ at h0
      omega
    have hboth_in_b0 : ∃ t₁ t₂ : Fin 4, t₁ ≠ t₂ ∧ o₁ = some (rowOf b₀ t₁) ∧ o₂ = some (rowOf b₀ t₂) := by
      have hsum_o : ∀ b : Fin m,
          (∑ t : Fin 4, Δ (rowOf b t)) =
          (if ∃ t : Fin 4, o₁ = some (rowOf b t) then (1 : ℤ) else 0) -
          (if ∃ t : Fin 4, o₂ = some (rowOf b t) then (1 : ℤ) else 0) := by
        intro b
        have h1 : ∑ t : Fin 4, Δ (rowOf b t) =
            (∑ t : Fin 4, if o₁ = some (rowOf b t) then (1 : ℤ) else 0) -
            (∑ t : Fin 4, if o₂ = some (rowOf b t) then (1 : ℤ) else 0) := by
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl (fun t _ => ho (rowOf b t))
        have hpart : ∀ o : Option (Fin (2 * v)),
            (∑ t : Fin 4, if o = some (rowOf b t) then (1 : ℤ) else 0) =
            if ∃ t : Fin 4, o = some (rowOf b t) then 1 else 0 := by
          intro o
          by_cases hex : ∃ t : Fin 4, o = some (rowOf b t)
          · rcases hex with ⟨t', ht'⟩
            have hex' : ∃ t : Fin 4, o = some (rowOf b t) := ⟨t', ht'⟩
            simp only [hex', ↓reduceIte]
            rw [Finset.sum_eq_single t']
            · simp [ht']
            · intro t _ hne_t
              have hneq : o ≠ some (rowOf b t) := by
                rw [ht']; intro h; exact hne_t (hrow_inj (Option.some.inj h)).symm
              simp [hneq]
            · intro h; exact False.elim (h (Finset.mem_univ t'))
          · simp only [hex, ↓reduceIte]
            refine Finset.sum_eq_zero ?_
            intro t _
            have hneq : o ≠ some (rowOf b t) := fun h => hex ⟨t, h⟩
            simp [hneq]
        rw [h1, hpart o₁, hpart o₂]
      have hsum0 := hsum_o b₀
      obtain ⟨k, hk⟩ := heven_block b₀
      rw [hk] at hsum0
      have hhit : (∃ t : Fin 4, o₁ = some (rowOf b₀ t)) ∨ (∃ t : Fin 4, o₂ = some (rowOf b₀ t)) := by
        have h0 := ho (rowOf b₀ t₀)
        by_cases h1 : o₁ = some (rowOf b₀ t₀)
        · exact Or.inl ⟨t₀, h1⟩
        · by_cases h2 : o₂ = some (rowOf b₀ t₀)
          · exact Or.inr ⟨t₀, h2⟩
          · simp [h1, h2] at h0; exact False.elim (hΔne h0)
      have h12 : (∃ t : Fin 4, o₁ = some (rowOf b₀ t)) ∧ (∃ t : Fin 4, o₂ = some (rowOf b₀ t)) := by
        by_cases c1 : ∃ t : Fin 4, o₁ = some (rowOf b₀ t) <;>
          by_cases c2 : ∃ t : Fin 4, o₂ = some (rowOf b₀ t)
        · exact ⟨c1, c2⟩
        · simp [c1, c2] at hsum0; omega
        · simp [c1, c2] at hsum0; omega
        · rcases hhit with h | h
          · exact False.elim (c1 h)
          · exact False.elim (c2 h)
      rcases h12 with ⟨⟨t₁, ht1⟩, ⟨t₂, ht2⟩⟩
      refine ⟨t₁, t₂, ?_, ht1, ht2⟩
      intro heq; subst heq; exact ho_ne (ht1.trans ht2.symm)
    rcases hboth_in_b0 with ⟨t₁, t₂, ht12, ho1, ho2⟩
    have hΔ_out : ∀ r : Fin (2 * v), r ≠ rowOf b₀ t₁ → r ≠ rowOf b₀ t₂ → Δ r = 0 := by
      intro r h1 h2
      have h := ho r
      rw [ho1, ho2] at h
      have hn1 : some (rowOf b₀ t₁) ≠ some r := fun heq => h1 (Option.some.inj heq).symm
      have hn2 : some (rowOf b₀ t₂) ≠ some r := fun heq => h2 (Option.some.inj heq).symm
      simpa [Δ, hn1, hn2] using h
    have hΔ_other_block : ∀ b : Fin m, b ≠ b₀ → ∀ t : Fin 4, Δ (rowOf b t) = 0 := by
      intro b hb t
      apply hΔ_out
      · intro heq
        have hv : 4 * b.val + t.val = 4 * b₀.val + t₁.val := congrArg Fin.val heq
        have := t.isLt; have := t₁.isLt; exact hb (Fin.ext (by omega))
      · intro heq
        have hv : 4 * b.val + t.val = 4 * b₀.val + t₂.val := congrArg Fin.val heq
        have := t.isLt; have := t₂.isLt; exact hb (Fin.ext (by omega))
    have hΔ_b0 : ∀ t : Fin 4, Δ (rowOf b₀ t) =
        (if t = t₁ then (1 : ℤ) else 0) - (if t = t₂ then 1 else 0) := by
      intro t
      have h := ho (rowOf b₀ t)
      rw [ho1, ho2] at h
      have h1 : some (rowOf b₀ t₁) = some (rowOf b₀ t) ↔ t = t₁ :=
        ⟨fun heq => (hrow_inj (Option.some.inj heq)).symm, fun heq => by subst heq; rfl⟩
      have h2 : some (rowOf b₀ t₂) = some (rowOf b₀ t) ↔ t = t₂ :=
        ⟨fun heq => (hrow_inj (Option.some.inj heq)).symm, fun heq => by subst heq; rfl⟩
      change Δ (rowOf b₀ t) = _ at h
      rw [h]
      simp [h1, h2]
    have hdot_b0 : ∀ i : Fin 3,
        (∑ t : Fin 4, contrast i t * Δ (rowOf b₀ t)) = contrast i t₁ - contrast i t₂ := by
      intro i
      simp_rw [hΔ_b0, mul_sub, Finset.sum_sub_distrib]
      have s1 : ∑ t : Fin 4, contrast i t * (if t = t₁ then (1 : ℤ) else 0) = contrast i t₁ := by
        rw [Finset.sum_eq_single t₁]
        · simp
        · intro t _ ht; simp [ht]
        · intro h; exact False.elim (h (Finset.mem_univ t₁))
      have s2 : ∑ t : Fin 4, contrast i t * (if t = t₂ then (1 : ℤ) else 0) = contrast i t₂ := by
        rw [Finset.sum_eq_single t₂]
        · simp
        · intro t _ ht; simp [ht]
        · intro h; exact False.elim (h (Finset.mem_univ t₂))
      rw [s1, s2]
    obtain ⟨i₁, i₂, i₃, hi12, hi13, hi23, habs1, habs2, hzero3⟩ := contrast_pair_pattern t₁ t₂ ht12
    -- Any peg `i` with `|dot(b₀)| = 2` has `a i = v`, `v = w + 1`, and compares `w` vs a color on `b₀`.
    have hnew_of_abs2 : ∀ i : Fin 3,
        |contrast i t₁ - contrast i t₂| = 2 →
        a i = v ∧ v = w + 1 ∧
        (((x i).val = w ∧ (y i = col0 b₀ i ∨ y i = col1 b₀ i)) ∨
         ((y i).val = w ∧ (x i = col0 b₀ i ∨ x i = col1 b₀ i))) := by
      intro i habs
      have hd0 := hdot_block b₀ i
      rw [hdot_b0 i] at hd0
      have hai : 2 ≤ a i := by
        by_contra hlt; simp [hlt] at hd0; rw [hd0] at habs; norm_num at habs
      simp only [hai, ↓reduceIte] at hd0
      have hnot_both_old : ¬ ((x i).val < a' i ∧ (y i).val < a' i) := by
        rintro ⟨hx_old, hy_old⟩
        have hne01 := hcol_ne b₀ i hai
        have hnot_both_b0 : ¬ ((x i = col0 b₀ i ∨ x i = col1 b₀ i) ∧
            (y i = col0 b₀ i ∨ y i = col1 b₀ i)) := by
          rintro ⟨hx | hx, hy | hy⟩
          · rw [hx, hy] at hd0; simp at hd0; rw [hd0] at habs; norm_num at habs
          · rw [hx, hy] at hd0; simp [hne01, hne01.symm] at hd0; rw [hd0] at habs; norm_num at habs
          · rw [hx, hy] at hd0; simp [hne01, hne01.symm] at hd0; rw [hd0] at habs; norm_num at habs
          · rw [hx, hy] at hd0; simp at hd0; rw [hd0] at habs; norm_num at habs
        have hdot_other_zero : ∀ b : Fin m, b ≠ b₀ →
            (if x i = col0 b i then (1 : ℤ) else 0) - (if x i = col1 b i then 1 else 0) -
            ((if y i = col0 b i then 1 else 0) - (if y i = col1 b i then 1 else 0)) = 0 := by
          intro b hb
          have hdz := hdot_block b i
          have h0 : ∑ t : Fin 4, contrast i t * Δ (rowOf b t) = 0 := by
            simp [hΔ_other_block b hb]
          rw [h0] at hdz
          simp only [hai, ↓reduceIte] at hdz
          linarith
        have hxy_ne : x i ≠ y i := by
          intro heq; rw [heq] at hd0; simp at hd0; rw [hd0] at habs; norm_num at habs
        have hnot_on_b0_contradict : ∀ c : Fin (a i), (c = x i ∨ c = y i) →
            c.val < a' i → c ≠ col0 b₀ i → c ≠ col1 b₀ i → False := by
          intro c hc hcold hc0 hc1
          obtain ⟨b₁, hb1⟩ := hold_occurs i c hcold
          have hb1_ne : b₁ ≠ b₀ := by
            intro heq; subst heq; rcases hb1 with h | h
            · exact hc0 h
            · exact hc1 h
          have hdz := hdot_other_zero b₁ hb1_ne
          have hne01' := hcol_ne b₁ i hai
          rcases hc with rfl | rfl <;> rcases hb1 with h0 | h1
          · rw [h0] at hdz hxy_ne; simp [hne01', Ne.symm hxy_ne] at hdz; split_ifs at hdz <;> omega
          · rw [h1] at hdz hxy_ne; simp [hne01'.symm, Ne.symm hxy_ne] at hdz; split_ifs at hdz <;> omega
          · rw [h0] at hdz hxy_ne; simp [hne01', hxy_ne] at hdz; split_ifs at hdz <;> omega
          · rw [h1] at hdz hxy_ne; simp [hne01'.symm, hxy_ne] at hdz; split_ifs at hdz <;> omega
        by_cases hx0 : x i = col0 b₀ i ∨ x i = col1 b₀ i
        · have hy0 : ¬ (y i = col0 b₀ i ∨ y i = col1 b₀ i) := fun hy => hnot_both_b0 ⟨hx0, hy⟩
          push Not at hy0
          exact hnot_on_b0_contradict (y i) (Or.inr rfl) hy_old hy0.1 hy0.2
        · push Not at hx0
          exact hnot_on_b0_contradict (x i) (Or.inl rfl) hx_old hx0.1 hx0.2
      have hge : a' i ≤ (x i).val ∨ a' i ≤ (y i).val := by
        by_contra hlt; push Not at hlt; exact hnot_both_old hlt
      have haiv : a i = v ∧ v = w + 1 ∧ a' i = w := by
        have h1 := hav i
        rcases hge with h | h
        · have hxl := hx_lt_a i
          by_cases hle : a i ≤ w
          · have : a' i = a i := min_eq_left hle; omega
          · have : a' i = w := min_eq_right (by omega); omega
        · have hyl := hy_lt_a i
          by_cases hle : a i ≤ w
          · have : a' i = a i := min_eq_left hle; omega
          · have : a' i = w := min_eq_right (by omega); omega
      refine ⟨haiv.1, haiv.2.1, ?_⟩
      have hc0_lt : (col0 b₀ i).val < w := by
        change (2 * b₀.val) % a' i < w; rw [haiv.2.2]; exact Nat.mod_lt _ (by omega)
      have hc1_lt : (col1 b₀ i).val < w := by
        change (2 * b₀.val + 1) % a' i < w; rw [haiv.2.2]; exact Nat.mod_lt _ (by omega)
      rcases hge with hxge | hyge
      · have hxw : (x i).val = w := by have := hx_lt_a i; omega
        have hx0 : x i ≠ col0 b₀ i := fun h => by rw [h] at hxw; omega
        have hx1 : x i ≠ col1 b₀ i := fun h => by rw [h] at hxw; omega
        simp only [hx0, hx1, ↓reduceIte] at hd0
        have hy_on : y i = col0 b₀ i ∨ y i = col1 b₀ i := by
          by_contra hnot; push Not at hnot
          simp [hnot.1, hnot.2] at hd0
          rw [hd0] at habs; norm_num at habs
        exact Or.inl ⟨hxw, hy_on⟩
      · have hyw : (y i).val = w := by have := hy_lt_a i; omega
        have hy0 : y i ≠ col0 b₀ i := fun h => by rw [h] at hyw; omega
        have hy1 : y i ≠ col1 b₀ i := fun h => by rw [h] at hyw; omega
        simp only [hy0, hy1, ↓reduceIte] at hd0
        have hx_on : x i = col0 b₀ i ∨ x i = col1 b₀ i := by
          by_contra hnot; push Not at hnot
          simp [hnot.1, hnot.2] at hd0
          rw [hd0] at habs; norm_num at habs
        exact Or.inr ⟨hyw, hx_on⟩
    obtain ⟨ha1_v, hv_odd, hcase1⟩ := hnew_of_abs2 i₁ habs1
    obtain ⟨ha2_v, _, hcase2⟩ := hnew_of_abs2 i₂ habs2
    have hx3_eq : x i₃ = y i₃ := by
      apply hzero_dots_eq i₃
      intro b
      by_cases hb : b = b₀
      · subst hb; rw [hdot_b0 i₃]; exact hzero3
      · simp [hΔ_other_block b hb]
    have hsum_b0_zero : (∑ t : Fin 4, Δ (rowOf b₀ t)) = 0 := by
      simp_rw [hΔ_b0]
      rw [Finset.sum_sub_distrib]
      simp
    have hclt_b0 : ∀ (i : Fin 3) (c : Fin (a i)), a i = v →
        (c = col0 b₀ i ∨ c = col1 b₀ i) → c.val < w := by
      intro i c haiv hc
      have ha'w : a' i = w := by dsimp [a']; rw [haiv]; exact min_eq_right hw_le
      rcases hc with rfl | rfl
      · change (2 * b₀.val) % a' i < w; rw [ha'w]; exact Nat.mod_lt _ (by omega)
      · change (2 * b₀.val + 1) % a' i < w; rw [ha'w]; exact Nat.mod_lt _ (by omega)
    have hside_sum : ∀ i : Fin 3, a i = v →
        ∀ (h : ((x i).val = w ∧ (y i = col0 b₀ i ∨ y i = col1 b₀ i)) ∨
               ((y i).val = w ∧ (x i = col0 b₀ i ∨ x i = col1 b₀ i))),
        (if 2 ≤ a i then
          2 * (((if x i = col0 b₀ i then (1 : ℤ) else 0) + (if x i = col1 b₀ i then 1 else 0)) -
               ((if y i = col0 b₀ i then 1 else 0) + (if y i = col1 b₀ i then 1 else 0)))
        else 0) = if (x i).val = w then -2 else 2 := by
      intro i haiv hc
      have hai2 : 2 ≤ a i := by omega
      have hne01 := hcol_ne b₀ i hai2
      have hclt0 : (col0 b₀ i).val < w := hclt_b0 i (col0 b₀ i) haiv (Or.inl rfl)
      have hclt1 : (col1 b₀ i).val < w := hclt_b0 i (col1 b₀ i) haiv (Or.inr rfl)
      simp only [hai2, ↓reduceIte]
      rcases hc with ⟨hxw, hy⟩ | ⟨hyw, hx⟩
      · have hx0 : x i ≠ col0 b₀ i := fun h => by rw [h] at hxw; omega
        have hx1 : x i ≠ col1 b₀ i := fun h => by rw [h] at hxw; omega
        simp only [hxw, ↓reduceIte]
        rcases hy with hy | hy <;> simp [hx0, hx1, hy, hne01, hne01.symm]
      · have hy0 : y i ≠ col0 b₀ i := fun h => by rw [h] at hyw; omega
        have hy1 : y i ≠ col1 b₀ i := fun h => by rw [h] at hyw; omega
        have hxne : (x i).val ≠ w := ne_of_lt (hclt_b0 i (x i) haiv hx)
        simp only [hxne, ↓reduceIte]
        rcases hx with hx | hx <;> simp [hy0, hy1, hx, hne01, hne01.symm]
    have hsum_split : (Finset.univ : Finset (Fin 3)) = {i₁, i₂, i₃} := by
      symm
      apply Finset.eq_univ_of_card
      rw [Finset.card_insert_of_notMem (by simp [hi12, hi13]),
        Finset.card_insert_of_notMem (by simp [hi23]), Finset.card_singleton]
      rfl
    have hsb := hsum_block b₀
    rw [hsum_b0_zero, hsum_split, Finset.sum_insert (by simp [hi12, hi13]),
      Finset.sum_insert (by simp [hi23]), Finset.sum_singleton,
      hside_sum i₁ ha1_v hcase1, hside_sum i₂ ha2_v hcase2] at hsb
    have h3_zero :
        (if 2 ≤ a i₃ then
          2 * (((if x i₃ = col0 b₀ i₃ then (1 : ℤ) else 0) + (if x i₃ = col1 b₀ i₃ then 1 else 0)) -
               ((if y i₃ = col0 b₀ i₃ then 1 else 0) + (if y i₃ = col1 b₀ i₃ then 1 else 0)))
        else 0) = 0 := by simp [hx3_eq]
    rw [h3_zero, add_zero] at hsb
    -- Appended rows `rA = 2 * w` and `rB = 2 * w + 1`.
    let rA : Fin (2 * v) := ⟨2 * w, by omega⟩
    let rB : Fin (2 * v) := ⟨2 * w + 1, by omega⟩
    have hrA_zero : Δ rA = 0 := by
      apply hΔ_out rA
      · intro h; have : 2 * w = 4 * b₀.val + t₁.val := congrArg Fin.val h
        have := b₀.isLt; have := t₁.isLt; omega
      · intro h; have : 2 * w = 4 * b₀.val + t₂.val := congrArg Fin.val h
        have := b₀.isLt; have := t₂.isLt; omega
    have hrB_zero : Δ rB = 0 := by
      apply hΔ_out rB
      · intro h; have : 2 * w + 1 = 4 * b₀.val + t₁.val := congrArg Fin.val h
        have := b₀.isLt; have := t₁.isLt; omega
      · intro h; have : 2 * w + 1 = 4 * b₀.val + t₂.val := congrArg Fin.val h
        have := b₀.isLt; have := t₂.isLt; omega
    have hΔ_r : ∀ r : Fin (2 * v), Δ r =
        (P.colorInd i₁ (x i₁) r - P.colorInd i₁ (y i₁) r) +
        (P.colorInd i₂ (x i₂) r - P.colorInd i₂ (y i₂) r) := by
      intro r
      dsimp only [Δ]
      rw [P.agreements_eq_sum_colorInd, P.agreements_eq_sum_colorInd, ← Finset.sum_sub_distrib,
        hsum_split, Finset.sum_insert (by simp [hi12, hi13]),
        Finset.sum_insert (by simp [hi23]), Finset.sum_singleton, hx3_eq, sub_self, add_zero]
    have hnew_vec : ∀ (i : Fin 3) (c_old : Fin (a i)) (haiv : a i = v), c_old.val < w →
        let newC : Fin (a i) := ⟨w, by omega⟩
        let vA := P.colorInd i newC rA - P.colorInd i c_old rA
        let vB := P.colorInd i newC rB - P.colorInd i c_old rB
        (i = 0 → vA = 1 ∧ vB = 1) ∧
        (i = 1 → vA = 1 ∧ (vB = 0 ∨ vB = -1)) ∧
        (i = 2 → (vA = 0 ∨ vA = -1) ∧ vB = 1) := by
      intro i c_old haiv hcold
      have hcold_ne_w : c_old ≠ ⟨w, by omega⟩ := fun h => by
        have hv : c_old.val = w := congrArg Fin.val h; omega
      refine ⟨?_, ?_, ?_⟩
      · intro hi0; subst hi0
        have hPA : P rA 0 = ⟨w, by omega⟩ := by
          ext; change (P rA 0).val = w; simp [P, rA, haiv]
        have hPB : P rB 0 = ⟨w, by omega⟩ := by
          ext; change (P rB 0).val = w; simp [P, rB, haiv]
        simp [Board.colorInd, hPA, hPB, hcold_ne_w.symm]
      · intro hi1; subst hi1
        have hPA : P rA 1 = ⟨w, by omega⟩ := by
          ext; change (P rA 1).val = w; simp [P, rA, haiv]
        have hPB : P rB 1 = ⟨0, ha1 1⟩ := by
          ext; change (P rB 1).val = 0; simp [P, rB, haiv]
        have h0_ne_w : (⟨0, ha1 1⟩ : Fin (a 1)) ≠ ⟨w, by omega⟩ := fun h => by
          have hv : (0 : ℕ) = w := congrArg Fin.val h; omega
        simp only [Board.colorInd, hPA, hPB, ↓reduceIte, hcold_ne_w.symm, h0_ne_w]
        constructor
        · omega
        · split_ifs <;> omega
      · intro hi2; subst hi2
        have hPA : P rA 2 = ⟨0, ha1 2⟩ := by
          ext; change (P rA 2).val = 0; simp [P, rA, haiv]
        have hPB : P rB 2 = ⟨w, by omega⟩ := by
          ext; change (P rB 2).val = w; simp [P, rB, haiv]
        have h0_ne_w : (⟨0, ha1 2⟩ : Fin (a 2)) ≠ ⟨w, by omega⟩ := fun h => by
          have hv : (0 : ℕ) = w := congrArg Fin.val h; omega
        simp only [Board.colorInd, hPA, hPB, ↓reduceIte, hcold_ne_w.symm, h0_ne_w]
        constructor
        · split_ifs <;> omega
        · omega
    have hdisj_S : ∀ (j₁ j₂ : Fin 3) (o₁' : Fin (a j₁)) (o₂' : Fin (a j₂)),
        j₁ ≠ j₂ → (hj1v : a j₁ = v) → (hj2v : a j₂ = v) → o₁'.val < w → o₂'.val < w →
        let n₁ : Fin (a j₁) := ⟨w, by omega⟩
        let n₂ : Fin (a j₂) := ⟨w, by omega⟩
        (P.colorInd j₁ n₁ rA - P.colorInd j₁ o₁' rA) + (P.colorInd j₂ o₂' rA - P.colorInd j₂ n₂ rA) = 0 →
        (P.colorInd j₁ n₁ rB - P.colorInd j₁ o₁' rB) + (P.colorInd j₂ o₂' rB - P.colorInd j₂ n₂ rB) = 0 →
        False := by
      intro j₁ j₂ o₁' o₂' hj12 hj1v hj2v ho1' ho2' n₁ n₂ hA hB
      have hv1 := hnew_vec j₁ o₁' hj1v ho1'
      have hv2 := hnew_vec j₂ o₂' hj2v ho2'
      dsimp only [n₁, n₂] at hA hB
      dsimp only at hv1 hv2
      fin_cases j₁ <;> fin_cases j₂
      · exact hj12 rfl
      · have a1 := hv1.1 rfl; have a2 := hv2.2.1 rfl; omega
      · have a1 := hv1.1 rfl; have a2 := hv2.2.2 rfl; omega
      · have a1 := hv1.2.1 rfl; have a2 := hv2.1 rfl; omega
      · exact hj12 rfl
      · have a1 := hv1.2.1 rfl; have a2 := hv2.2.2 rfl; omega
      · have a1 := hv1.2.2 rfl; have a2 := hv2.1 rfl; omega
      · have a1 := hv1.2.2 rfl; have a2 := hv2.2.1 rfl; omega
      · exact hj12 rfl
    rw [hΔ_r rA] at hrA_zero
    rw [hΔ_r rB] at hrB_zero
    rcases hcase1 with ⟨hx1w, hy1⟩ | ⟨hy1w, hx1⟩ <;> rcases hcase2 with ⟨hx2w, hy2⟩ | ⟨hy2w, hx2⟩
    · simp [hx1w, hx2w] at hsb
    · have hx1_eq : x i₁ = ⟨w, by omega⟩ := Fin.ext hx1w
      have hy2_eq : y i₂ = ⟨w, by omega⟩ := Fin.ext hy2w
      rw [hx1_eq, hy2_eq] at hrA_zero hrB_zero
      exact hdisj_S i₁ i₂ (y i₁) (x i₂) hi12 ha1_v ha2_v
        (hclt_b0 i₁ (y i₁) ha1_v hy1) (hclt_b0 i₂ (x i₂) ha2_v hx2) hrA_zero hrB_zero
    · have hy1_eq : y i₁ = ⟨w, by omega⟩ := Fin.ext hy1w
      have hx2_eq : x i₂ = ⟨w, by omega⟩ := Fin.ext hx2w
      rw [hy1_eq, hx2_eq] at hrA_zero hrB_zero
      exact hdisj_S i₂ i₁ (y i₂) (x i₁) hi12.symm ha2_v ha1_v
        (hclt_b0 i₂ (y i₂) ha2_v hy2) (hclt_b0 i₁ (x i₁) ha1_v hx1)
        (by linarith) (by linarith)
    · have hx1_ne : (x i₁).val ≠ w := ne_of_lt (hclt_b0 i₁ (x i₁) ha1_v hx1)
      have hx2_ne : (x i₂).val ≠ w := ne_of_lt (hclt_b0 i₂ (x i₂) ha2_v hx2)
      simp [hx1_ne, hx2_ne] at hsb

/-- Extending a `2v`-row prefix avoiding `E` with distinct colors on peg 3 resolves `![s,u,v,A]`. -/
private theorem D4_le_of_dominant_prefix {s u v A q : ℕ}
    (hs : 1 ≤ s) (hsu : s ≤ u) (huv : u ≤ v) (hv2 : 2 ≤ v)
    (hq1 : 2 * v ≤ q) (hq2 : q ≤ A) (hq3 : A ≤ q + 1) :
    D4 s u v A ≤ q := by
  obtain ⟨P, hP⟩ := exists_dominant_prefix hs hsu huv hv2
  let B : Board 4 ![s, u, v, A] q := fun r i =>
    match i with
    | ⟨0, _⟩ => if h : r.val < 2 * v then P ⟨r.val, h⟩ 0 else ⟨0, hs⟩
    | ⟨1, _⟩ => if h : r.val < 2 * v then P ⟨r.val, h⟩ 1 else ⟨0, by change 0 < u; omega⟩
    | ⟨2, _⟩ => if h : r.val < 2 * v then P ⟨r.val, h⟩ 2 else ⟨0, by change 0 < v; omega⟩
    | ⟨3, _⟩ => ⟨r.val, by change r.val < A; have := r.isLt; omega⟩
  apply B.D_le_of_resolves
  intro X Y hXY
  let x3 : HammingVertex 3 ![s, u, v] := fun i =>
    match i with
    | ⟨0, _⟩ => X 0
    | ⟨1, _⟩ => X 1
    | ⟨2, _⟩ => X 2
  let y3 : HammingVertex 3 ![s, u, v] := fun i =>
    match i with
    | ⟨0, _⟩ => Y 0
    | ⟨1, _⟩ => Y 1
    | ⟨2, _⟩ => Y 2
  have h3eq : x3 = y3 := by
    by_contra hne3
    apply hP x3 y3 hne3
    let o₁ : Option (Fin (2 * v)) :=
      if h : (Y 3).val < 2 * v then some ⟨(Y 3).val, h⟩ else none
    let o₂ : Option (Fin (2 * v)) :=
      if h : (X 3).val < 2 * v then some ⟨(X 3).val, h⟩ else none
    refine ⟨o₁, o₂, fun r => ?_⟩
    let r' : Fin q := ⟨r.val, lt_of_lt_of_le r.isLt hq1⟩
    have hagree := congrArg (Nat.cast (R := ℤ)) (hXY r')
    rw [B.agreements_eq_sum_colorInd, B.agreements_eq_sum_colorInd,
      Fin.sum_univ_four, Fin.sum_univ_four] at hagree
    dsimp only
    rw [P.agreements_eq_sum_colorInd, P.agreements_eq_sum_colorInd,
      Fin.sum_univ_three, Fin.sum_univ_three]
    have hrlt : r.val < 2 * v := r.isLt
    have hB0 : B r' 0 = P r 0 := by
      have h : (if h : r.val < 2 * v then (P ⟨r.val, h⟩ 0 : Fin s) else ⟨0, hs⟩) = P r 0 := by
        simp only [hrlt, ↓reduceDIte]
      exact h
    have hB1 : B r' 1 = P r 1 := by
      have h : (if h : r.val < 2 * v then (P ⟨r.val, h⟩ 1 : Fin u) else ⟨0, by omega⟩) = P r 1 := by
        simp only [hrlt, ↓reduceDIte]
      exact h
    have hB2 : B r' 2 = P r 2 := by
      have h : (if h : r.val < 2 * v then (P ⟨r.val, h⟩ 2 : Fin v) else ⟨0, by omega⟩) = P r 2 := by
        simp only [hrlt, ↓reduceDIte]
      exact h
    have h0 : B.colorInd 0 (X 0) r' = P.colorInd 0 (x3 0) r ∧
        B.colorInd 0 (Y 0) r' = P.colorInd 0 (y3 0) r := by
      dsimp only [Board.colorInd, x3, y3]; rw [hB0]; exact ⟨rfl, rfl⟩
    have h1 : B.colorInd 1 (X 1) r' = P.colorInd 1 (x3 1) r ∧
        B.colorInd 1 (Y 1) r' = P.colorInd 1 (y3 1) r := by
      dsimp only [Board.colorInd, x3, y3]; rw [hB1]; exact ⟨rfl, rfl⟩
    have h2 : B.colorInd 2 (X 2) r' = P.colorInd 2 (x3 2) r ∧
        B.colorInd 2 (Y 2) r' = P.colorInd 2 (y3 2) r := by
      dsimp only [Board.colorInd, x3, y3]; rw [hB2]; exact ⟨rfl, rfl⟩
    have h3Y : B.colorInd 3 (Y 3) r' = if o₁ = some r then (1 : ℤ) else 0 := by
      unfold Board.colorInd
      have hiff : B r' 3 = Y 3 ↔ o₁ = some r := by
        dsimp only [B, r', o₁]
        split_ifs with hlt
        · simp only [Option.some.injEq, Fin.ext_iff, eq_comm]
        · constructor
          · intro h; have hv : r.val = (Y 3).val := congrArg Fin.val h; omega
          · intro h; exact False.elim h
      simp only [hiff]
    have h3X : B.colorInd 3 (X 3) r' = if o₂ = some r then (1 : ℤ) else 0 := by
      unfold Board.colorInd
      have hiff : B r' 3 = X 3 ↔ o₂ = some r := by
        dsimp only [B, r', o₂]
        split_ifs with hlt
        · simp only [Option.some.injEq, Fin.ext_iff, eq_comm]
        · constructor
          · intro h; have hv : r.val = (X 3).val := congrArg Fin.val h; omega
          · intro h; exact False.elim h
      simp only [hiff]
    linarith
  have hX0 : X 0 = Y 0 := congrFun h3eq 0
  have hX1 : X 1 = Y 1 := congrFun h3eq 1
  have hX2 : X 2 = Y 2 := congrFun h3eq 2
  have hX3 : X 3 = Y 3 := by
    have h3ind : ∀ r : Fin q, B.colorInd 3 (X 3) r = B.colorInd 3 (Y 3) r := by
      intro r
      have hagree := congrArg (Nat.cast (R := ℤ)) (hXY r)
      rw [B.agreements_eq_sum_colorInd, B.agreements_eq_sum_colorInd,
        Fin.sum_univ_four, Fin.sum_univ_four, hX0, hX1, hX2] at hagree
      linarith
    by_cases hxlt : (X 3).val < q
    · have h := h3ind ⟨(X 3).val, hxlt⟩
      have hBr : B ⟨(X 3).val, hxlt⟩ 3 = X 3 := Fin.ext rfl
      unfold Board.colorInd at h
      rw [hBr] at h
      simp only [↓reduceIte] at h
      split_ifs at h with hy
      · exact hy
      · omega
    · by_cases hylt : (Y 3).val < q
      · have h := h3ind ⟨(Y 3).val, hylt⟩
        have hBr : B ⟨(Y 3).val, hylt⟩ 3 = Y 3 := Fin.ext rfl
        unfold Board.colorInd at h
        rw [hBr] at h
        simp only [↓reduceIte] at h
        split_ifs at h with hx
        · exact hx.symm
        · omega
      · have hXlt : (X 3).val < A := (X 3).isLt
        have hYlt : (Y 3).val < A := (Y 3).isLt
        exact Fin.ext (by omega)
  ext i
  fin_cases i
  · exact congrArg Fin.val hX0
  · exact congrArg Fin.val hX1
  · exact congrArg Fin.val hX2
  · exact congrArg Fin.val hX3

/-! ## Part 2: Sharpness (`D_4(3, 3, 3, 6) = 6`) via modular `ThreePart5` elimination -/

private def setInd (S : Finset (Fin 5)) (r : Fin 5) : ℤ :=
  if r ∈ S then 1 else 0

private theorem setInd_diff_inE_of_card_le_one {S₁ S₂ : Finset (Fin 5)}
    (h1 : S₁.card ≤ 1) (h2 : S₂.card ≤ 1) :
    InE (fun r => setInd S₁ r - setInd S₂ r) := by
  have hopt : ∀ S : Finset (Fin 5), S.card ≤ 1 →
      ∃ o : Option (Fin 5), ∀ r : Fin 5, setInd S r = if o = some r then 1 else 0 := by
    intro S hS
    by_cases h0 : S = ∅
    · subst h0; exact ⟨none, fun r => by simp [setInd]⟩
    · have hcard : S.card = 1 := by
        have hpos : 0 < S.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr h0)
        omega
      rcases Finset.card_eq_one.mp hcard with ⟨x, rfl⟩
      exact ⟨some x, fun r => by simp [setInd, eq_comm]⟩
  obtain ⟨o₁, ho₁⟩ := hopt S₁ h1
  obtain ⟨o₂, ho₂⟩ := hopt S₂ h2
  exact ⟨o₁, o₂, fun r => by dsimp only; rw [ho₁ r, ho₂ r]⟩

private theorem setInd_diff_inE_of_inter_one {P₁ P₂ : Finset (Fin 5)}
    (h1 : P₁.card = 2) (h2 : P₂.card = 2) (hinter : (P₁ ∩ P₂).Nonempty) :
    InE (fun r => setInd P₁ r - setInd P₂ r) := by
  rcases hinter with ⟨c, hc⟩
  have hc1 : c ∈ P₁ := (Finset.mem_inter.mp hc).1
  have hc2 : c ∈ P₂ := (Finset.mem_inter.mp hc).2
  have he1 : (P₁.erase c).card = 1 := by rw [Finset.card_erase_of_mem hc1, h1]
  have he2 : (P₂.erase c).card = 1 := by rw [Finset.card_erase_of_mem hc2, h2]
  rcases Finset.card_eq_one.mp he1 with ⟨u, hu⟩
  rcases Finset.card_eq_one.mp he2 with ⟨v, hv⟩
  have hP1 : P₁ = {c, u} := by rw [← Finset.insert_erase hc1, hu]
  have hP2 : P₂ = {c, v} := by rw [← Finset.insert_erase hc2, hv]
  have hcu : c ≠ u := fun h => by subst h; rw [hP1] at h1; simp at h1
  have hcv : c ≠ v := fun h => by subst h; rw [hP2] at h2; simp at h2
  refine ⟨some u, some v, fun r => ?_⟩
  dsimp only
  rw [hP1, hP2]
  unfold setInd
  by_cases hrc : r = c
  · subst hrc; simp [hcu.symm, hcv.symm]
  · by_cases hru : r = u
    · subst hru
      by_cases hrv : r = v
      · subst hrv; simp [hrc]
      · simp [hrc, hrv, Ne.symm hrv]
    · by_cases hrv : r = v
      · subst hrv; simp [hrc, hru, Ne.symm hru]
      · simp [hrc, hru, hrv, Ne.symm hru, Ne.symm hrv]

/-- Abstraction of the first three pegs of a hypothetical 5-row resolving board on `(3, 3, 3, 6)`. -/
private structure ThreePart5 where
  C : Fin 3 → Fin 3 → Finset (Fin 5)
  disj : ∀ (i : Fin 3) {c₁ c₂ : Fin 3}, c₁ ≠ c₂ → Disjoint (C i c₁) (C i c₂)
  union : ∀ i : Fin 3, C i 0 ∪ C i 1 ∪ C i 2 = Finset.univ
  noInE : ∀ x y : Fin 3 → Fin 3, x ≠ y →
    ¬ InE (fun r => ∑ i : Fin 3, (setInd (C i (x i)) r - setInd (C i (y i)) r))

namespace ThreePart5

private def permute (T : ThreePart5) (e : Equiv.Perm (Fin 3)) : ThreePart5 where
  C i c := T.C (e i) c
  disj i _ _ h := T.disj (e i) h
  union i := T.union (e i)
  noInE x y hxy hE := by
    apply T.noInE (fun i => x (e.symm i)) (fun i => y (e.symm i))
    · intro heq; apply hxy; funext i
      have h := congrFun heq (e i)
      simpa using h
    · have hsum : (fun r => ∑ i : Fin 3, (setInd (T.C i (x (e.symm i))) r -
            setInd (T.C i (y (e.symm i))) r)) =
          (fun r => ∑ i : Fin 3, (setInd (T.C (e i) (x i)) r - setInd (T.C (e i) (y i)) r)) := by
        ext r
        symm
        refine Finset.sum_bij (fun i _ => e i) (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => e.injective h)
          (fun j _ => ⟨e.symm j, Finset.mem_univ _, e.apply_symm_apply j⟩) ?_
        intro i _; simp
      rwa [hsum]

private theorem union_of_ne (T : ThreePart5) (i : Fin 3) {c0 c1 c2 : Fin 3}
    (h01 : c0 ≠ c1) (h02 : c0 ≠ c2) (h12 : c1 ≠ c2) :
    T.C i c0 ∪ T.C i c1 ∪ T.C i c2 = Finset.univ := by
  have huniv : ({c0, c1, c2} : Finset (Fin 3)) = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_insert_of_notMem (by simp [h01, h02]),
      Finset.card_insert_of_notMem (by simp [h12]), Finset.card_singleton]; rfl
  ext r
  simp only [Finset.mem_union, Finset.mem_univ, iff_true]
  have hr : r ∈ T.C i 0 ∪ T.C i 1 ∪ T.C i 2 := by rw [T.union i]; exact Finset.mem_univ r
  have h0 : (0 : Fin 3) ∈ ({c0, c1, c2} : Finset (Fin 3)) := by rw [huniv]; exact Finset.mem_univ _
  have h1 : (1 : Fin 3) ∈ ({c0, c1, c2} : Finset (Fin 3)) := by rw [huniv]; exact Finset.mem_univ _
  have h2 : (2 : Fin 3) ∈ ({c0, c1, c2} : Finset (Fin 3)) := by rw [huniv]; exact Finset.mem_univ _
  simp only [Finset.mem_insert, Finset.mem_singleton] at h0 h1 h2
  simp only [Finset.mem_union] at hr
  rcases hr with (hm | hm) | hm
  · rcases h0 with rfl | rfl | rfl <;> tauto
  · rcases h1 with rfl | rfl | rfl <;> tauto
  · rcases h2 with rfl | rfl | rfl <;> tauto

private theorem card_sum (T : ThreePart5) (i : Fin 3) :
    (T.C i 0).card + (T.C i 1).card + (T.C i 2).card = 5 := by
  have hd01 : Disjoint (T.C i 0) (T.C i 1) := T.disj i (by decide)
  have hd012 : Disjoint (T.C i 0 ∪ T.C i 1) (T.C i 2) :=
    Finset.disjoint_union_left.mpr ⟨T.disj i (by decide), T.disj i (by decide)⟩
  have h := congrArg Finset.card (T.union i)
  rw [Finset.card_union_of_disjoint hd012, Finset.card_union_of_disjoint hd01] at h
  simpa using h

private theorem no1 (T : ThreePart5) (i : Fin 3) {c₁ c₂ : Fin 3} (hne : c₁ ≠ c₂) :
    ¬ InE (fun r => setInd (T.C i c₁) r - setInd (T.C i c₂) r) := by
  intro hE
  let x : Fin 3 → Fin 3 := fun j => if j = i then c₁ else 0
  let y : Fin 3 → Fin 3 := fun j => if j = i then c₂ else 0
  have hxy : x ≠ y := fun h => hne (by simpa [x, y] using congrFun h i)
  apply T.noInE x y hxy
  have heq : (fun r => ∑ j : Fin 3, (setInd (T.C j (x j)) r - setInd (T.C j (y j)) r)) =
      (fun r => setInd (T.C i c₁) r - setInd (T.C i c₂) r) := by
    ext r
    rw [Finset.sum_eq_single i]
    · simp [x, y]
    · intro j _ hj; simp [x, y, hj]
    · intro h; exact False.elim (h (Finset.mem_univ i))
  rwa [heq]

private theorem no2 (T : ThreePart5) {i j : Fin 3} (hij : i ≠ j)
    {c₁ c₂ d₁ d₂ : Fin 3} (hne : c₁ ≠ c₂ ∨ d₁ ≠ d₂) :
    ¬ InE (fun r => (setInd (T.C i c₁) r - setInd (T.C i c₂) r) +
                    (setInd (T.C j d₁) r - setInd (T.C j d₂) r)) := by
  intro hE
  let x : Fin 3 → Fin 3 := fun k => if k = i then c₁ else if k = j then d₁ else 0
  let y : Fin 3 → Fin 3 := fun k => if k = i then c₂ else if k = j then d₂ else 0
  have hxy : x ≠ y := by
    intro h
    rcases hne with h1 | h2
    · exact h1 (by simpa [x, y] using congrFun h i)
    · exact h2 (by simpa [x, y, hij.symm] using congrFun h j)
  apply T.noInE x y hxy
  have heq : (fun r => ∑ k : Fin 3, (setInd (T.C k (x k)) r - setInd (T.C k (y k)) r)) =
      (fun r => (setInd (T.C i c₁) r - setInd (T.C i c₂) r) +
                (setInd (T.C j d₁) r - setInd (T.C j d₂) r)) := by
    ext r
    have hsub :
        ∑ k : Fin 3, (setInd (T.C k (x k)) r - setInd (T.C k (y k)) r) =
        ∑ k ∈ ({i, j} : Finset (Fin 3)), (setInd (T.C k (x k)) r - setInd (T.C k (y k)) r) := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) ?_
      intro k _ hk
      have hki : k ≠ i := fun h => hk (by simp [h])
      have hkj : k ≠ j := fun h => hk (by simp [h])
      simp [x, y, hki, hkj]
    rw [hsub, Finset.sum_pair hij]
    simp [x, y, hij.symm]
  rwa [heq]

private theorem card_le1_uniq (T : ThreePart5) (i : Fin 3) {c₁ c₂ : Fin 3}
    (h1 : (T.C i c₁).card ≤ 1) (h2 : (T.C i c₂).card ≤ 1) : c₁ = c₂ := by
  by_contra hne
  exact T.no1 i hne (setInd_diff_inE_of_card_le_one h1 h2)

private theorem shape (T : ThreePart5) (i : Fin 3) :
    (∃ c0 c2 c3 : Fin 3, c0 ≠ c2 ∧ c0 ≠ c3 ∧ c2 ≠ c3 ∧
      T.C i c0 = ∅ ∧ (T.C i c2).card = 2 ∧ (T.C i c3).card = 3) ∨
    (∃ c1 ca cb : Fin 3, c1 ≠ ca ∧ c1 ≠ cb ∧ ca ≠ cb ∧
      (T.C i c1).card = 1 ∧ (T.C i ca).card = 2 ∧ (T.C i cb).card = 2) := by
  have hsum := T.card_sum i
  have hge2 : ∀ {a b : Fin 3}, a ≠ b → (T.C i a).card ≤ 1 → 2 ≤ (T.C i b).card := by
    intro a b hab ha; by_contra hlt; exact hab (T.card_le1_uniq i ha (by omega))
  by_cases h0 : (T.C i 0).card ≤ 1
  · have h1 := hge2 (by decide : (0 : Fin 3) ≠ 1) h0
    have h2 := hge2 (by decide : (0 : Fin 3) ≠ 2) h0
    by_cases hc0 : (T.C i 0).card = 0
    · left
      have he0 : T.C i 0 = ∅ := Finset.card_eq_zero.mp hc0
      by_cases hc1 : (T.C i 1).card = 2
      · exact ⟨0, 1, 2, by decide, by decide, by decide, he0, hc1, by omega⟩
      · exact ⟨0, 2, 1, by decide, by decide, by decide, he0, by omega, by omega⟩
    · right; exact ⟨0, 1, 2, by decide, by decide, by decide, by omega, by omega, by omega⟩
  · by_cases h1 : (T.C i 1).card ≤ 1
    · have h2 := hge2 (by decide : (1 : Fin 3) ≠ 2) h1
      by_cases hc1 : (T.C i 1).card = 0
      · left
        have he1 : T.C i 1 = ∅ := Finset.card_eq_zero.mp hc1
        by_cases hc0 : (T.C i 0).card = 2
        · exact ⟨1, 0, 2, by decide, by decide, by decide, he1, hc0, by omega⟩
        · exact ⟨1, 2, 0, by decide, by decide, by decide, he1, by omega, by omega⟩
      · right; exact ⟨1, 0, 2, by decide, by decide, by decide, by omega, by omega, by omega⟩
    · have h2 : (T.C i 2).card ≤ 1 := by omega
      by_cases hc2 : (T.C i 2).card = 0
      · left
        have he2 : T.C i 2 = ∅ := Finset.card_eq_zero.mp hc2
        by_cases hc0 : (T.C i 0).card = 2
        · exact ⟨2, 0, 1, by decide, by decide, by decide, he2, hc0, by omega⟩
        · exact ⟨2, 1, 0, by decide, by decide, by decide, he2, by omega, by omega⟩
      · right; exact ⟨2, 0, 1, by decide, by decide, by decide, by omega, by omega, by omega⟩

private theorem exists_small (T : ThreePart5) (i : Fin 3) : ∃ cs : Fin 3, (T.C i cs).card ≤ 1 := by
  rcases T.shape i with ⟨c0, _, _, _, _, _, he, _, _⟩ | ⟨c1, _, _, _, _, _, h1, _, _⟩
  · exact ⟨c0, by simp [he]⟩
  · exact ⟨c1, by omega⟩

private theorem no_common_pair (T : ThreePart5) {i j : Fin 3} (hij : i ≠ j) (c d : Fin 3)
    (hc2 : (T.C i c).card = 2) (heq : T.C i c = T.C j d) : False := by
  obtain ⟨cs, hcs⟩ := T.exists_small i
  obtain ⟨ds, hds⟩ := T.exists_small j
  have hci : c ≠ cs := fun h => by rw [h] at hc2; omega
  apply T.no2 hij (Or.inl hci) (c₁ := c) (c₂ := cs) (d₁ := ds) (d₂ := d)
  have hsimp : (fun r => (setInd (T.C i c) r - setInd (T.C i cs) r) +
      (setInd (T.C j ds) r - setInd (T.C j d) r)) =
      (fun r => setInd (T.C j ds) r - setInd (T.C i cs) r) := by
    ext r; rw [heq]; ring
  rw [hsimp]
  exact setInd_diff_inE_of_card_le_one hds hcs

private theorem no_common_sing (T : ThreePart5) {i j : Fin 3} (hij : i ≠ j) (c d : Fin 3)
    (hc1 : (T.C i c).card = 1) (heq : T.C i c = T.C j d) : False := by
  rcases T.shape i with ⟨c0, _, _, _, _, _, he0, _, _⟩ | ⟨ci, ca, cb, hica, _, _, _, hca2, _⟩
  · have := T.card_le1_uniq i (c₁ := c) (c₂ := c0) (by omega) (by simp [he0])
    subst this; simp [he0] at hc1
  · have hceq : c = ci := T.card_le1_uniq i (c₁ := c) (c₂ := ci) (by omega) (by omega); subst hceq
    rcases T.shape j with ⟨d0, _, _, _, _, _, he0, _, _⟩ | ⟨dj, da, db, hjda, hjdb, hdab, _, hda2, hdb2⟩
    · have := T.card_le1_uniq j (c₁ := d) (c₂ := d0) (by rw [← heq]; omega) (by simp [he0])
      subst this; rw [he0] at heq; simp [heq] at hc1
    · have hdeq : d = dj := T.card_le1_uniq j (c₁ := d) (c₂ := dj) (by rw [← heq]; omega) (by omega); subst hdeq
      obtain ⟨r, hr⟩ := Finset.card_pos.mp (by omega : 0 < (T.C i ca).card)
      have hr_not_d : r ∉ T.C j d := heq ▸ (fun h => Finset.disjoint_left.mp (T.disj i hica) h hr)
      have hm : r ∈ T.C j d ∪ T.C j da ∪ T.C j db := by
        rw [T.union_of_ne j hjda hjdb hdab]; exact Finset.mem_univ r
      simp only [Finset.mem_union, hr_not_d, false_or] at hm
      have hcol : ∀ dp : Fin 3, (T.C j dp).card = 2 → r ∈ T.C j dp → False := by
        intro dp hdp2 hrdp
        apply T.no2 hij (Or.inl hica.symm) (c₁ := ca) (c₂ := c) (d₁ := d) (d₂ := dp)
        have hsimp : (fun u => (setInd (T.C i ca) u - setInd (T.C i c) u) +
            (setInd (T.C j d) u - setInd (T.C j dp) u)) =
            (fun u => setInd (T.C i ca) u - setInd (T.C j dp) u) := by
          ext u; rw [heq]; ring
        rw [hsimp]
        exact setInd_diff_inE_of_inter_one hca2 hdp2 ⟨r, Finset.mem_inter.mpr ⟨hr, hrdp⟩⟩
      rcases hm with h | h
      · exact hcol da hda2 h
      · exact hcol db hdb2 h

private theorem no_two_empty (T : ThreePart5) {i j : Fin 3} (hij : i ≠ j)
    {c0 c2 c3 d0 d2 : Fin 3}
    (hc02 : c0 ≠ c2) (hc03 : c0 ≠ c3) (hc23 : c2 ≠ c3)
    (hCi0 : T.C i c0 = ∅) (hCi2 : (T.C i c2).card = 2) (hCi3 : (T.C i c3).card = 3)
    (hCj0 : T.C j d0 = ∅) (hCj2 : (T.C j d2).card = 2) : False := by
  by_cases hinter : (T.C i c2 ∩ T.C j d2).Nonempty
  · apply T.no2 hij (Or.inl hc02.symm) (c₁ := c2) (c₂ := c0) (d₁ := d0) (d₂ := d2)
    have hsimp : (fun u => (setInd (T.C i c2) u - setInd (T.C i c0) u) +
        (setInd (T.C j d0) u - setInd (T.C j d2) u)) =
        (fun u => setInd (T.C i c2) u - setInd (T.C j d2) u) := by
      ext u; simp only [setInd, hCi0, hCj0, Finset.notMem_empty, ↓reduceIte]; ring
    rw [hsimp]
    exact setInd_diff_inE_of_inter_one hCi2 hCj2 hinter
  · have hdisj : Disjoint (T.C i c2) (T.C j d2) :=
      Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp hinter)
    have hsub : T.C j d2 ⊆ T.C i c3 := by
      intro u hu
      have hm : u ∈ T.C i c0 ∪ T.C i c2 ∪ T.C i c3 := by
        rw [T.union_of_ne i hc02 hc03 hc23]; exact Finset.mem_univ u
      simp only [Finset.mem_union, hCi0, Finset.notMem_empty, false_or] at hm
      rcases hm with h | h
      · exact False.elim (Finset.disjoint_left.mp hdisj h hu)
      · exact h
    have hsdiff : (T.C i c3 \ T.C j d2).card = 1 := by
      rw [Finset.card_sdiff_of_subset hsub, hCi3, hCj2]
    rcases Finset.card_eq_one.mp hsdiff with ⟨z, hz⟩
    apply T.no2 hij (Or.inl hc03.symm) (c₁ := c3) (c₂ := c0) (d₁ := d0) (d₂ := d2)
    refine ⟨some z, none, fun r => ?_⟩
    dsimp only
    simp only [setInd, hCi0, hCj0, Finset.notMem_empty, ↓reduceIte, sub_zero, zero_sub]
    by_cases hr2 : r ∈ T.C j d2
    · have hr3 : r ∈ T.C i c3 := hsub hr2
      have hrz : r ≠ z := fun h => by
        subst h
        have hmem : r ∈ T.C i c3 \ T.C j d2 := by rw [hz]; exact Finset.mem_singleton_self r
        exact (Finset.mem_sdiff.mp hmem).2 hr2
      simp [hr2, hr3, Ne.symm hrz]
    · by_cases hr3 : r ∈ T.C i c3
      · have hmem : r ∈ T.C i c3 \ T.C j d2 := Finset.mem_sdiff.mpr ⟨hr3, hr2⟩
        rw [hz] at hmem
        have hrz : r = z := Finset.mem_singleton.mp hmem
        subst hrz
        simp [hr2, hr3]
      · have hrz : r ≠ z := fun h => by
          subst h
          have hmem : r ∈ T.C i c3 \ T.C j d2 := by rw [hz]; exact Finset.mem_singleton_self r
          exact hr3 (Finset.mem_sdiff.mp hmem).1
        simp [hr2, hr3, Ne.symm hrz]

private theorem empty_avoids_sing (T : ThreePart5) {k i : Fin 3} (hki : k ≠ i)
    {c0 c2 c3 d1 da db : Fin 3}
    (hc02 : c0 ≠ c2) (hc03 : c0 ≠ c3) (hc23 : c2 ≠ c3)
    (hCk0 : T.C k c0 = ∅) (hCk2 : (T.C k c2).card = 2) (hCk3 : (T.C k c3).card = 3)
    (hd1a : d1 ≠ da) (hd1b : d1 ≠ db) (hdab : da ≠ db)
    (hCi1 : (T.C i d1).card = 1) (hCia : (T.C i da).card = 2) (hCib : (T.C i db).card = 2) :
    Disjoint (T.C i d1) (T.C k c2) := by
  rw [Finset.disjoint_left]
  intro x hx1 hx2
  have he2 : ((T.C k c2).erase x).card = 1 := by rw [Finset.card_erase_of_mem hx2, hCk2]
  rcases Finset.card_eq_one.mp he2 with ⟨v, hv⟩
  have hv_er : v ∈ (T.C k c2).erase x := by rw [hv]; exact Finset.mem_singleton_self v
  have hv_mem : v ∈ T.C k c2 := Finset.mem_of_mem_erase hv_er
  have hxv : x ≠ v := (Finset.ne_of_mem_erase hv_er).symm
  have hCk2_eq : T.C k c2 = {x, v} := by rw [← Finset.insert_erase hx2, hv]
  have hex_pair : ∃ dp : Fin 3, (T.C i dp).card = 2 ∧ Disjoint (T.C i dp) (T.C k c2) := by
    have hxd : ∀ dp : Fin 3, dp ≠ d1 → x ∉ T.C i dp := fun dp hne h =>
      Finset.disjoint_left.mp (T.disj i hne.symm) hx1 h
    by_cases hva : v ∈ T.C i da
    · have hvb : v ∉ T.C i db := fun h => Finset.disjoint_left.mp (T.disj i hdab) hva h
      refine ⟨db, hCib, ?_⟩
      rw [hCk2_eq, Finset.disjoint_right]
      intro r hr; simp only [Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl
      · exact hxd db hd1b.symm
      · exact hvb
    · refine ⟨da, hCia, ?_⟩
      rw [hCk2_eq, Finset.disjoint_right]
      intro r hr; simp only [Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl
      · exact hxd da hd1a.symm
      · exact hva
  rcases hex_pair with ⟨dp, hdp2, hdisj_dp⟩
  have hsub : T.C i dp ⊆ T.C k c3 := by
    intro u hu
    have hm : u ∈ T.C k c0 ∪ T.C k c2 ∪ T.C k c3 := by
      rw [T.union_of_ne k hc02 hc03 hc23]; exact Finset.mem_univ u
    simp only [Finset.mem_union, hCk0, Finset.notMem_empty, false_or] at hm
    rcases hm with h | h
    · exact False.elim (Finset.disjoint_left.mp hdisj_dp hu h)
    · exact h
  have hsdiff : (T.C k c3 \ T.C i dp).card = 1 := by
    rw [Finset.card_sdiff_of_subset hsub, hCk3, hdp2]
  rcases Finset.card_eq_one.mp hsdiff with ⟨u, hu⟩
  have hu_sd : u ∈ T.C k c3 \ T.C i dp := by rw [hu]; exact Finset.mem_singleton_self u
  have hu_in_c3 : u ∈ T.C k c3 := (Finset.mem_sdiff.mp hu_sd).1
  have hu_not_dp : u ∉ T.C i dp := (Finset.mem_sdiff.mp hu_sd).2
  have hu_not_c2 : u ∉ T.C k c2 := fun h => Finset.disjoint_left.mp (T.disj k hc23) h hu_in_c3
  have hCi1_eq : T.C i d1 = {x} := by
    rcases Finset.card_eq_one.mp hCi1 with ⟨x', hx'⟩
    have hx_eq : x = x' := Finset.mem_singleton.mp (by rw [← hx']; exact hx1)
    subst hx_eq; exact hx'
  have huv_ne : u ≠ v := fun h => hu_not_c2 (h ▸ hv_mem)
  have hux_ne : u ≠ x := fun h => hu_not_c2 (h ▸ hx2)
  have hv_not_c3 : v ∉ T.C k c3 := fun h => Finset.disjoint_left.mp (T.disj k hc23) hv_mem h
  have hx_not_c3 : x ∉ T.C k c3 := fun h => Finset.disjoint_left.mp (T.disj k hc23) hx2 h
  have hv_not_dp : v ∉ T.C i dp := fun h => Finset.disjoint_left.mp hdisj_dp h hv_mem
  have hx_not_dp : x ∉ T.C i dp := fun h => Finset.disjoint_left.mp hdisj_dp h hx2
  apply T.no2 hki (Or.inl hc23.symm) (c₁ := c3) (c₂ := c2) (d₁ := d1) (d₂ := dp)
  refine ⟨some u, some v, fun r => ?_⟩
  dsimp only
  rw [hCk2_eq, hCi1_eq]
  unfold setInd
  by_cases hru : r = u
  · subst hru; simp [hu_in_c3, hu_not_dp, hux_ne, huv_ne, huv_ne.symm]
  · by_cases hrv : r = v
    · subst hrv; simp [hv_not_c3, hv_not_dp, hxv.symm, huv_ne]
    · by_cases hrx : r = x
      · subst hrx; simp [hx_not_c3, hx_not_dp, hux_ne, hxv.symm]
      · by_cases hrdp : r ∈ T.C i dp
        · have hrc3 : r ∈ T.C k c3 := hsub hrdp
          simp [hrc3, hrdp, hrv, hrx, Ne.symm hru, Ne.symm hrv]
        · have hrc3 : r ∉ T.C k c3 := fun h => by
            have hmem : r ∈ T.C k c3 \ T.C i dp := Finset.mem_sdiff.mpr ⟨h, hrdp⟩
            rw [hu] at hmem; exact hru (Finset.mem_singleton.mp hmem)
          simp [hrc3, hrdp, hrv, hrx, Ne.symm hru, Ne.symm hrv]

/-- A `(2, 2, 1)` peg with singleton `{s}` avoiding `{u, v}` must split `{w, r, u, v}` as
`{w, u} | {r, v}` or `{w, v} | {r, u}`. -/
private theorem pair_split (T : ThreePart5) (p cs : Fin 3) {s w r u v : Fin 5}
    (hsw : s ≠ w) (hsr : s ≠ r) (hsu : s ≠ u) (hsv : s ≠ v)
    (hwr : w ≠ r) (hwu : w ≠ u) (hwv : w ≠ v) (hru : r ≠ u) (hrv : r ≠ v) (huv : u ≠ v)
    (hcs : T.C p cs = {s}) (hno_uv : ∀ c : Fin 3, T.C p c ≠ {u, v}) :
    (∃ cA cB : Fin 3, cs ≠ cA ∧ cs ≠ cB ∧ cA ≠ cB ∧ T.C p cA = {w, u} ∧ T.C p cB = {r, v}) ∨
    (∃ cA cB : Fin 3, cs ≠ cA ∧ cs ≠ cB ∧ cA ≠ cB ∧ T.C p cA = {w, v} ∧ T.C p cB = {r, u}) := by
  rcases T.shape p with ⟨c0, _, _, _, _, _, he0, _, _⟩ | ⟨c1, ca, cb, h1a, h1b, hab', _, hca, hcb⟩
  · have := T.card_le1_uniq p (c₁ := cs) (c₂ := c0) (by simp [hcs]) (by simp [he0])
    subst this; simp [he0] at hcs
  · have hceq : cs = c1 := T.card_le1_uniq p (c₁ := cs) (c₂ := c1) (by simp [hcs]) (by omega); subst hceq
    have h5 : ({s, w, r, u, v} : Finset (Fin 5)) = Finset.univ := by
      apply Finset.eq_univ_of_card
      rw [Finset.card_insert_of_notMem (by simp [hsw, hsr, hsu, hsv]),
        Finset.card_insert_of_notMem (by simp [hwr, hwu, hwv]),
        Finset.card_insert_of_notMem (by simp [hru, hrv]),
        Finset.card_insert_of_notMem (by simp [huv]), Finset.card_singleton]; rfl
    have hwith_w : ∀ (cA cB : Fin 3), cs ≠ cA → cs ≠ cB → cA ≠ cB →
        (T.C p cA).card = 2 → (T.C p cB).card = 2 → w ∈ T.C p cA →
        (T.C p cA = {w, u} ∧ T.C p cB = {r, v}) ∨ (T.C p cA = {w, v} ∧ T.C p cB = {r, u}) := by
      intro cA cB hsA hsB hAB hA2 _ hwA
      have hA_er : ((T.C p cA).erase w).card = 1 := by rw [Finset.card_erase_of_mem hwA, hA2]
      rcases Finset.card_eq_one.mp hA_er with ⟨t, ht⟩
      have ht_er : t ∈ (T.C p cA).erase w := by rw [ht]; exact Finset.mem_singleton_self t
      have htA : t ∈ T.C p cA := Finset.mem_of_mem_erase ht_er
      have htw : t ≠ w := Finset.ne_of_mem_erase ht_er
      have hts : t ≠ s := fun h => Finset.disjoint_left.mp (T.disj p hsA) (by simp [hcs, h]) htA
      have hA_eq : T.C p cA = {w, t} := by rw [← Finset.insert_erase hwA, ht]
      have hB_eq : T.C p cB = Finset.univ \ (T.C p cs ∪ T.C p cA) := by
        ext q'
        simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union]
        constructor
        · intro hqB hq
          rcases hq with h1 | h2
          · exact Finset.disjoint_left.mp (T.disj p hsB) h1 hqB
          · exact Finset.disjoint_left.mp (T.disj p hAB) h2 hqB
        · intro hnot
          have hm : q' ∈ T.C p cs ∪ T.C p cA ∪ T.C p cB := by
            rw [T.union_of_ne p hsA hsB hAB]; exact Finset.mem_univ q'
          simp only [Finset.mem_union] at hm
          rcases hm with (h1 | h2) | h3
          · exact False.elim (hnot (Or.inl h1))
          · exact False.elim (hnot (Or.inr h2))
          · exact h3
      have ht5 : t ∈ ({s, w, r, u, v} : Finset (Fin 5)) := by rw [h5]; exact Finset.mem_univ t
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht5
      rcases ht5 with rfl | rfl | rfl | rfl | rfl
      · exact False.elim (hts rfl)
      · exact False.elim (htw rfl)
      · exfalso
        apply hno_uv cB
        rw [hB_eq, hcs, hA_eq, ← h5]
        ext q'; simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hq5, hnot⟩; tauto
        · rintro (rfl | rfl)
          · refine ⟨by tauto, ?_⟩; push Not; exact ⟨hsu.symm, hwu.symm, hru.symm⟩
          · refine ⟨by tauto, ?_⟩; push Not; exact ⟨hsv.symm, hwv.symm, hrv.symm⟩
      · left; refine ⟨hA_eq, ?_⟩
        rw [hB_eq, hcs, hA_eq, ← h5]
        ext q'; simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hq5, hnot⟩; tauto
        · rintro (rfl | rfl)
          · refine ⟨by tauto, ?_⟩; push Not; exact ⟨hsr.symm, hwr.symm, hru⟩
          · refine ⟨by tauto, ?_⟩; push Not; exact ⟨hsv.symm, hwv.symm, huv.symm⟩
      · right; refine ⟨hA_eq, ?_⟩
        rw [hB_eq, hcs, hA_eq, ← h5]
        ext q'; simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hq5, hnot⟩; tauto
        · rintro (rfl | rfl)
          · refine ⟨by tauto, ?_⟩; push Not; exact ⟨hsr.symm, hwr.symm, hrv⟩
          · refine ⟨by tauto, ?_⟩; push Not; exact ⟨hsu.symm, hwu.symm, huv⟩
    have hw_mem : w ∈ T.C p ca ∨ w ∈ T.C p cb := by
      have hm : w ∈ T.C p cs ∪ T.C p ca ∪ T.C p cb := by
        rw [T.union_of_ne p h1a h1b hab']; exact Finset.mem_univ w
      simp only [Finset.mem_union, hcs, Finset.mem_singleton, hsw.symm, false_or] at hm
      exact hm
    rcases hw_mem with hwa | hwb
    · rcases hwith_w ca cb h1a h1b hab' hca hcb hwa with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨ca, cb, h1a, h1b, hab', h1, h2⟩
      · exact Or.inr ⟨ca, cb, h1a, h1b, hab', h1, h2⟩
    · rcases hwith_w cb ca h1b h1a hab'.symm hcb hca hwb with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨cb, ca, h1b, h1a, hab'.symm, h1, h2⟩
      · exact Or.inr ⟨cb, ca, h1b, h1a, hab'.symm, h1, h2⟩

/-- Final elimination once peg 0 is `{x} | {y, a} | {z, b}`, peg 1 has `{y}` avoiding `{a, b}`,
and peg 2 either contains `{a, b}` or has `{z}` avoiding `{a, b}`. -/
private theorem elim_oriented (T : ThreePart5) {x y z a b : Fin 5}
    (hxy : x ≠ y) (hxz : x ≠ z) (hxa : x ≠ a) (hxb : x ≠ b)
    (hyz : y ≠ z) (hya : y ≠ a) (hyb : y ≠ b) (hza : z ≠ a) (hzb : z ≠ b) (hab : a ≠ b)
    {c0s c0a c0b c1s : Fin 3} (h0a : c0s ≠ c0a) (h0ab : c0a ≠ c0b)
    (hC0s : T.C 0 c0s = {x}) (hC0a : T.C 0 c0a = {y, a}) (hC0b : T.C 0 c0b = {z, b})
    (hC1s : T.C 1 c1s = {y}) (hno_ab1 : ∀ c : Fin 3, T.C 1 c ≠ {a, b})
    (hp2 : (∃ c2 ct : Fin 3, T.C 2 c2 = {a, b} ∧ (T.C 2 ct).card ≤ 1) ∨
           ((∃ c2 : Fin 3, T.C 2 c2 = {z}) ∧ (∀ c : Fin 3, T.C 2 c ≠ {a, b}))) : False := by
  have h5 : ({x, y, z, a, b} : Finset (Fin 5)) = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_insert_of_notMem (by simp [hxy, hxz, hxa, hxb]),
      Finset.card_insert_of_notMem (by simp [hyz, hya, hyb]),
      Finset.card_insert_of_notMem (by simp [hza, hzb]),
      Finset.card_insert_of_notMem (by simp [hab]), Finset.card_singleton]; rfl
  -- Peg 1 is forced to `{y} | {x, b} | {z, a}` since it cannot share `{z, b}` with peg 0.
  have hC1_forced : ∃ c1a c1b : Fin 3, T.C 1 c1a = {x, b} ∧ T.C 1 c1b = {z, a} := by
    rcases T.pair_split 1 c1s hxy.symm hyz hya hyb hxz hxa hxb hza hzb hab hC1s hno_ab1 with
      ⟨_, c1b, _, _, _, _, hzb_eq⟩ | ⟨c1a, c1b, _, _, _, h4, h5'⟩
    · exact False.elim (T.no_common_pair (by decide : (0 : Fin 3) ≠ 1) c0b c1b
        (by rw [hC0b, Finset.card_pair hzb]) (hC0b.trans hzb_eq.symm))
    · exact ⟨c1a, c1b, h4, h5'⟩
  rcases hC1_forced with ⟨c1a, _, hC1a, _⟩
  have hsum01 : ∀ r : Fin 5,
      (setInd (T.C 0 c0a) r - setInd (T.C 0 c0s) r) +
      (setInd (T.C 1 c1a) r - setInd (T.C 1 c1s) r) = setInd ({a, b} : Finset (Fin 5)) r := by
    intro r
    rw [hC0a, hC0s, hC1a, hC1s]
    unfold setInd
    have hr5 : r ∈ ({x, y, z, a, b} : Finset (Fin 5)) := by rw [h5]; exact Finset.mem_univ r
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr5
    rcases hr5 with rfl | rfl | rfl | rfl | rfl <;>
      simp [hxy, hxa, hxb, hya, hyb, hza, hzb, hab,
        hxy.symm, hxz.symm, hxa.symm, hxb.symm, hyz.symm, hya.symm, hyb.symm, hab.symm]
  rcases hp2 with ⟨c2ab, c2t, hC2ab, hC2t⟩ | ⟨⟨c2s, hC2s⟩, hno_ab2⟩
  · -- Peg 2 contains `{a, b}` and small class `T.C 2 c2t`.
    let xV : Fin 3 → Fin 3 := fun k => match k with | 0 => c0a | 1 => c1a | 2 => c2t
    let yV : Fin 3 → Fin 3 := fun k => match k with | 0 => c0s | 1 => c1s | 2 => c2ab
    have hxyV : xV ≠ yV := fun h => h0a.symm (by simpa [xV, yV] using congrFun h 0)
    apply T.noInE xV yV hxyV
    have heq : (fun r => ∑ k : Fin 3, (setInd (T.C k (xV k)) r - setInd (T.C k (yV k)) r)) =
        (fun r => setInd (T.C 2 c2t) r - setInd ∅ r) := by
      ext r
      rw [Fin.sum_univ_three]
      change (setInd (T.C 0 c0a) r - setInd (T.C 0 c0s) r) +
        (setInd (T.C 1 c1a) r - setInd (T.C 1 c1s) r) +
        (setInd (T.C 2 c2t) r - setInd (T.C 2 c2ab) r) = setInd (T.C 2 c2t) r - setInd ∅ r
      have hs := hsum01 r
      rw [hC2ab]
      have hemp : setInd ∅ r = 0 := by simp [setInd]
      linarith
    rw [heq]
    exact setInd_diff_inE_of_card_le_one hC2t (by simp)
  · -- Peg 2 has singleton `{z}` and avoids `{a, b}` -> forced to `{z} | {x, a} | {y, b}`!
    have hC2_forced : ∃ c2a : Fin 3, T.C 2 c2a = {x, a} := by
      rcases T.pair_split 2 c2s hxz.symm hyz.symm hza hzb hxy hxa hxb hya hyb hab hC2s hno_ab2 with
        ⟨c2a, _, _, _, _, h4, _⟩ | ⟨c2a, _, _, _, _, hxb_eq, _⟩
      · exact ⟨c2a, h4⟩
      · exact False.elim (T.no_common_pair (by decide : (1 : Fin 3) ≠ 2) c1a c2a
          (by rw [hC1a, Finset.card_pair hxb]) (hC1a.trans hxb_eq.symm))
    rcases hC2_forced with ⟨c2a, hC2a⟩
    let xV : Fin 3 → Fin 3 := fun k => match k with | 0 => c0a | 1 => c1a | 2 => c2s
    let yV : Fin 3 → Fin 3 := fun k => match k with | 0 => c0b | 1 => c1s | 2 => c2a
    have hxyV : xV ≠ yV := fun h => h0ab (by simpa [xV, yV] using congrFun h 0)
    apply T.noInE xV yV hxyV
    refine ⟨none, none, fun r => ?_⟩
    dsimp only
    rw [Fin.sum_univ_three]
    change (setInd (T.C 0 c0a) r - setInd (T.C 0 c0b) r) +
      (setInd (T.C 1 c1a) r - setInd (T.C 1 c1s) r) +
      (setInd (T.C 2 c2s) r - setInd (T.C 2 c2a) r) = _
    rw [hC0a, hC0b, hC1a, hC1s, hC2s, hC2a]
    unfold setInd
    have hr5 : r ∈ ({x, y, z, a, b} : Finset (Fin 5)) := by rw [h5]; exact Finset.mem_univ r
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr5
    rcases hr5 with rfl | rfl | rfl | rfl | rfl <;>
      simp [hxy, hxz, hxa, hxb, hyz, hya, hyb, hza, hzb, hab,
        hxy.symm, hxz.symm, hxa.symm, hxb.symm, hyz.symm, hya.symm, hyb.symm,
        hza.symm, hzb.symm, hab.symm]

/-- Unoriented wrapper: swaps `a ↔ b` according to peg 0's split and invokes `elim_oriented`. -/
private theorem elim (T : ThreePart5) {x y z a b : Fin 5}
    (hxy : x ≠ y) (hxz : x ≠ z) (hxa : x ≠ a) (hxb : x ≠ b)
    (hyz : y ≠ z) (hya : y ≠ a) (hyb : y ≠ b) (hza : z ≠ a) (hzb : z ≠ b) (hab : a ≠ b)
    {c0s c1s : Fin 3} (hC0s : T.C 0 c0s = {x}) (hno_ab0 : ∀ c : Fin 3, T.C 0 c ≠ {a, b})
    (hC1s : T.C 1 c1s = {y}) (hno_ab1 : ∀ c : Fin 3, T.C 1 c ≠ {a, b})
    (hp2 : (∃ c2 ct : Fin 3, T.C 2 c2 = {a, b} ∧ (T.C 2 ct).card ≤ 1) ∨
           ((∃ c2 : Fin 3, T.C 2 c2 = {z}) ∧ (∀ c : Fin 3, T.C 2 c ≠ {a, b}))) : False := by
  rcases T.pair_split 0 c0s hxy hxz hxa hxb hyz hya hyb hza hzb hab hC0s hno_ab0 with
    ⟨c0a, c0b, h1, _, h3, h4, h5⟩ | ⟨c0a, c0b, h1, _, h3, h4, h5⟩
  · exact T.elim_oriented hxy hxz hxa hxb hyz hya hyb hza hzb hab h1 h3 hC0s h4 h5 hC1s hno_ab1 hp2
  · have hswap : ({b, a} : Finset (Fin 5)) = {a, b} := Finset.pair_comm b a
    have hno_ba1 : ∀ c : Fin 3, T.C 1 c ≠ {b, a} := fun c => hswap.symm ▸ hno_ab1 c
    have hp2' : (∃ c2 ct : Fin 3, T.C 2 c2 = {b, a} ∧ (T.C 2 ct).card ≤ 1) ∨
        ((∃ c2 : Fin 3, T.C 2 c2 = {z}) ∧ (∀ c : Fin 3, T.C 2 c ≠ {b, a})) := by
      rcases hp2 with ⟨c2, ct, h, ht⟩ | ⟨hz, hno⟩
      · exact Or.inl ⟨c2, ct, h.trans hswap.symm, ht⟩
      · exact Or.inr ⟨hz, fun c => hswap.symm ▸ hno c⟩
    exact T.elim_oriented hxy hxz hxb hxa hyz hyb hya hzb hza hab.symm h1 h3 hC0s h4 h5 hC1s hno_ba1 hp2'

private theorem elim_peg2_empty (T : ThreePart5)
    (he2 : ∃ c0 c2 c3 : Fin 3, c0 ≠ c2 ∧ c0 ≠ c3 ∧ c2 ≠ c3 ∧
      T.C 2 c0 = ∅ ∧ (T.C 2 c2).card = 2 ∧ (T.C 2 c3).card = 3) : False := by
  rcases he2 with ⟨c0, c2, c3, hc02, hc03, hc23, hCp2_0, hCp2_2, hCp2_3⟩
  have h0_sing : ∃ d1 da db : Fin 3, d1 ≠ da ∧ d1 ≠ db ∧ da ≠ db ∧
      (T.C 0 d1).card = 1 ∧ (T.C 0 da).card = 2 ∧ (T.C 0 db).card = 2 := by
    rcases T.shape 0 with ⟨e0, e2, e3, he02, he03, he23, h0, h2, h3⟩ | h
    · exact False.elim (T.no_two_empty (by decide : (0 : Fin 3) ≠ 2) he02 he03 he23 h0 h2 h3 hCp2_0 hCp2_2)
    · exact h
  have h1_sing : ∃ d1 da db : Fin 3, d1 ≠ da ∧ d1 ≠ db ∧ da ≠ db ∧
      (T.C 1 d1).card = 1 ∧ (T.C 1 da).card = 2 ∧ (T.C 1 db).card = 2 := by
    rcases T.shape 1 with ⟨e0, e2, e3, he02, he03, he23, h0, h2, h3⟩ | h
    · exact False.elim (T.no_two_empty (by decide : (1 : Fin 3) ≠ 2) he02 he03 he23 h0 h2 h3 hCp2_0 hCp2_2)
    · exact h
  rcases h0_sing with ⟨d0, da0, db0, hd0a, hd0b, hdab0, hC0_1, hC0_a, hC0_b⟩
  rcases h1_sing with ⟨d1, da1, db1, hd1a, hd1b, hdab1, hC1_1, hC1_a, hC1_b⟩
  rcases Finset.card_eq_one.mp hC0_1 with ⟨x, hx⟩
  rcases Finset.card_eq_one.mp hC1_1 with ⟨y, hy⟩
  rcases Finset.card_eq_two.mp hCp2_2 with ⟨a, b, hab, hCab⟩
  have hxy : x ≠ y := fun h =>
    T.no_common_sing (by decide : (0 : Fin 3) ≠ 1) d0 d1 hC0_1 (by rw [hx, hy, h])
  have hdisj0 := T.empty_avoids_sing (by decide : (2 : Fin 3) ≠ 0) hc02 hc03 hc23
    hCp2_0 hCp2_2 hCp2_3 hd0a hd0b hdab0 hC0_1 hC0_a hC0_b
  have hdisj1 := T.empty_avoids_sing (by decide : (2 : Fin 3) ≠ 1) hc02 hc03 hc23
    hCp2_0 hCp2_2 hCp2_3 hd1a hd1b hdab1 hC1_1 hC1_a hC1_b
  have hxa : x ≠ a := fun h => by
    subst h; exact (Finset.disjoint_left.mp hdisj0) (a := x) (by simp [hx]) (by simp [hCab])
  have hxb : x ≠ b := fun h => by
    subst h; exact (Finset.disjoint_left.mp hdisj0) (a := x) (by simp [hx]) (by simp [hCab])
  have hya : y ≠ a := fun h => by
    subst h; exact (Finset.disjoint_left.mp hdisj1) (a := y) (by simp [hy]) (by simp [hCab])
  have hyb : y ≠ b := fun h => by
    subst h; exact (Finset.disjoint_left.mp hdisj1) (a := y) (by simp [hy]) (by simp [hCab])
  have hrem : (Finset.univ \ ({x, y, a, b} : Finset (Fin 5))).card = 1 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      Finset.card_insert_of_notMem (by simp [hxy, hxa, hxb]),
      Finset.card_insert_of_notMem (by simp [hya, hyb]),
      Finset.card_insert_of_notMem (by simp [hab]), Finset.card_singleton]
  rcases Finset.card_eq_one.mp hrem with ⟨z, hz⟩
  have hz_mem : z ∈ Finset.univ \ ({x, y, a, b} : Finset (Fin 5)) := by
    rw [hz]; exact Finset.mem_singleton_self z
  have hz_not : z ∉ ({x, y, a, b} : Finset (Fin 5)) := (Finset.mem_sdiff.mp hz_mem).2
  have hxz : x ≠ z := fun h => hz_not (by simp [h])
  have hyz : y ≠ z := fun h => hz_not (by simp [h])
  have hza : z ≠ a := fun h => hz_not (by simp [h])
  have hzb : z ≠ b := fun h => hz_not (by simp [h])
  exact T.elim hxy hxz hxa hxb hyz hya hyb hza hzb hab hx
    (fun c heq => T.no_common_pair (by decide : (0 : Fin 3) ≠ 2) c c2
      (by rw [heq, Finset.card_pair hab]) (heq.trans hCab.symm))
    hy
    (fun c heq => T.no_common_pair (by decide : (1 : Fin 3) ≠ 2) c c2
      (by rw [heq, Finset.card_pair hab]) (heq.trans hCab.symm))
    (Or.inl ⟨c2, c0, hCab, by simp [hCp2_0]⟩)

private theorem false (T : ThreePart5) : False := by
  -- If any peg has an empty class, swap it to peg 2 and apply `elim_peg2_empty`.
  rcases T.shape 0 with he0 | ⟨d0, _, _, _, _, _, hC0_1, _, _⟩
  · exact (T.permute (Equiv.swap 0 2)).elim_peg2_empty (by simpa [permute] using he0)
  rcases T.shape 1 with he1 | ⟨d1, _, _, _, _, _, hC1_1, _, _⟩
  · exact (T.permute (Equiv.swap 1 2)).elim_peg2_empty (by simpa [permute] using he1)
  rcases T.shape 2 with he2 | ⟨d2, _, _, _, _, _, hC2_1, _, _⟩
  · exact T.elim_peg2_empty he2
  -- All 3 pegs have shape `(2, 2, 1)` with distinct singletons `s0, s1, s2`.
  rcases Finset.card_eq_one.mp hC0_1 with ⟨s0, hs0⟩
  rcases Finset.card_eq_one.mp hC1_1 with ⟨s1, hs1⟩
  rcases Finset.card_eq_one.mp hC2_1 with ⟨s2, hs2⟩
  have hs01 : s0 ≠ s1 := fun h => T.no_common_sing (by decide : (0 : Fin 3) ≠ 1) d0 d1 hC0_1 (by rw [hs0, hs1, h])
  have hs02 : s0 ≠ s2 := fun h => T.no_common_sing (by decide : (0 : Fin 3) ≠ 2) d0 d2 hC0_1 (by rw [hs0, hs2, h])
  have hs12 : s1 ≠ s2 := fun h => T.no_common_sing (by decide : (1 : Fin 3) ≠ 2) d1 d2 hC1_1 (by rw [hs1, hs2, h])
  have hrem2 : (Finset.univ \ ({s0, s1, s2} : Finset (Fin 5))).card = 2 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      Finset.card_insert_of_notMem (by simp [hs01, hs02]),
      Finset.card_insert_of_notMem (by simp [hs12]), Finset.card_singleton]
  rcases Finset.card_eq_two.mp hrem2 with ⟨a, b, hab, hab_eq⟩
  have ha_mem : a ∈ Finset.univ \ ({s0, s1, s2} : Finset (Fin 5)) := by rw [hab_eq]; simp
  have hb_mem : b ∈ Finset.univ \ ({s0, s1, s2} : Finset (Fin 5)) := by rw [hab_eq]; simp
  have ha_not : a ∉ ({s0, s1, s2} : Finset (Fin 5)) := (Finset.mem_sdiff.mp ha_mem).2
  have hb_not : b ∉ ({s0, s1, s2} : Finset (Fin 5)) := (Finset.mem_sdiff.mp hb_mem).2
  have hs0a : s0 ≠ a := fun h => ha_not (by simp [h])
  have hs0b : s0 ≠ b := fun h => hb_not (by simp [h])
  have hs1a : s1 ≠ a := fun h => ha_not (by simp [h])
  have hs1b : s1 ≠ b := fun h => hb_not (by simp [h])
  have hs2a : s2 ≠ a := fun h => ha_not (by simp [h])
  have hs2b : s2 ≠ b := fun h => hb_not (by simp [h])
  -- If peg 0 or peg 1 contains `{a, b}`, swap it to peg 2.
  by_cases h0ab : ∃ c : Fin 3, T.C 0 c = {a, b}
  · rcases h0ab with ⟨cab, hcab⟩
    let T' := T.permute (Equiv.swap 0 2)
    have hsw1 : (Equiv.swap (0 : Fin 3) 2) 1 = 1 := by decide
    exact T'.elim hs12.symm hs02.symm hs2a hs2b hs01.symm hs1a hs1b hs0a hs0b hab
      (by simpa [T', permute] using hs2)
      (fun c heq => T'.no_common_pair (by decide : (0 : Fin 3) ≠ 2) c cab
        (by rw [heq, Finset.card_pair hab]) (heq.trans (by simpa [T', permute] using hcab.symm)))
      (by simpa [T', permute, hsw1] using hs1)
      (fun c heq => T'.no_common_pair (by decide : (1 : Fin 3) ≠ 2) c cab
        (by rw [heq, Finset.card_pair hab]) (heq.trans (by simpa [T', permute] using hcab.symm)))
      (Or.inl ⟨cab, d0, by simpa [T', permute] using hcab, by simpa [T', permute] using (by omega : (T.C 0 d0).card ≤ 1)⟩)
  · by_cases h1ab : ∃ c : Fin 3, T.C 1 c = {a, b}
    · rcases h1ab with ⟨cab, hcab⟩
      let T' := T.permute (Equiv.swap 1 2)
      have hsw0 : (Equiv.swap (1 : Fin 3) 2) 0 = 0 := by decide
      exact T'.elim hs02 hs01 hs0a hs0b hs12.symm hs2a hs2b hs1a hs1b hab
        (by simpa [T', permute, hsw0] using hs0)
        (fun c heq => T'.no_common_pair (by decide : (0 : Fin 3) ≠ 2) c cab
          (by rw [heq, Finset.card_pair hab]) (heq.trans (by simpa [T', permute] using hcab.symm)))
        (by simpa [T', permute] using hs2)
        (fun c heq => T'.no_common_pair (by decide : (1 : Fin 3) ≠ 2) c cab
          (by rw [heq, Finset.card_pair hab]) (heq.trans (by simpa [T', permute] using hcab.symm)))
        (Or.inl ⟨cab, d1, by simpa [T', permute] using hcab, by simpa [T', permute] using (by omega : (T.C 1 d1).card ≤ 1)⟩)
    · push Not at h0ab h1ab
      by_cases h2ab : ∃ c : Fin 3, T.C 2 c = {a, b}
      · rcases h2ab with ⟨cab, hcab⟩
        exact T.elim hs01 hs02 hs0a hs0b hs12 hs1a hs1b hs2a hs2b hab
          hs0 h0ab hs1 h1ab (Or.inl ⟨cab, d2, hcab, by omega⟩)
      · push Not at h2ab
        exact T.elim hs01 hs02 hs0a hs0b hs12 hs1a hs1b hs2a hs2b hab
          hs0 h0ab hs1 h1ab (Or.inr ⟨⟨d2, hs2⟩, h2ab⟩)

end ThreePart5

private theorem no_resolving_board_3336_5 :
    ¬ ∃ B : Board 4 ![3, 3, 3, 6] 5, B.Resolves := by
  classical
  rintro ⟨B, hB⟩
  have ha4 : ∀ i : Fin 4, 1 ≤ ![3, 3, 3, 6] i := by intro i; fin_cases i <;> decide
  have hpeg3_cov : ∀ r : Fin 5, ∃ c : Fin (![3, 3, 3, 6] 3), B.colorClass 3 c = {r} := by
    let used : Finset (Fin (![3, 3, 3, 6] 3)) := Finset.univ.image (fun r : Fin 5 => B r 3)
    have hcard_le : used.card ≤ 5 := by
      calc used.card ≤ (Finset.univ : Finset (Fin 5)).card := Finset.card_image_le
      _ = 5 := by simp
    have hmiss_le : (Finset.univ \ used).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro c₁ hc₁ c₂ hc₂
      have hm1 : B.colorClass 3 c₁ = ∅ := by
        rw [colorClass_eq_empty_iff]
        intro r hr; exact (Finset.mem_sdiff.mp hc₁).2 (Finset.mem_image.mpr ⟨r, Finset.mem_univ r, hr⟩)
      have hm2 : B.colorClass 3 c₂ = ∅ := by
        rw [colorClass_eq_empty_iff]
        intro r hr; exact (Finset.mem_sdiff.mp hc₂).2 (Finset.mem_image.mpr ⟨r, Finset.mem_univ r, hr⟩)
      exact missing_color_unique ha4 hB hm1 hm2
    have htot : (Finset.univ \ used).card + used.card = 6 := by
      rw [Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
      rfl
    have hused5 : used.card = 5 := by omega
    have hinj : Function.Injective (fun r : Fin 5 => B r 3) := by
      have hcard_eq : (Finset.univ.image (fun r : Fin 5 => B r 3)).card =
          (Finset.univ : Finset (Fin 5)).card := by simpa [used] using hused5
      have hinjOn := Finset.injOn_of_card_image_eq hcard_eq
      intro r₁ r₂ h; exact hinjOn (Finset.mem_univ r₁) (Finset.mem_univ r₂) h
    intro r
    refine ⟨B r 3, ?_⟩
    ext r'
    simp only [Board.colorClass, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun h => hinj h, fun h => h ▸ rfl⟩
  have hpeg3_miss : ∃ c : Fin (![3, 3, 3, 6] 3), B.colorClass 3 c = ∅ := by
    let used : Finset (Fin (![3, 3, 3, 6] 3)) := Finset.univ.image (fun r : Fin 5 => B r 3)
    have hcard_le : used.card ≤ 5 := by
      calc used.card ≤ (Finset.univ : Finset (Fin 5)).card := Finset.card_image_le
      _ = 5 := by simp
    have hne : (Finset.univ \ used).Nonempty := by
      rw [← Finset.card_pos]
      have htot : (Finset.univ \ used).card + used.card = 6 := by
        rw [Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
        rfl
      omega
    rcases hne with ⟨c, hc⟩
    refine ⟨c, ?_⟩
    rw [colorClass_eq_empty_iff]
    intro r hr
    exact (Finset.mem_sdiff.mp hc).2 (Finset.mem_image.mpr ⟨r, Finset.mem_univ r, hr⟩)
  have hpeg3_realize : ∀ f : Fin 5 → ℤ, InE f →
      ∃ c₁ c₂ : Fin (![3, 3, 3, 6] 3), ∀ r : Fin 5, B.colorInd 3 c₁ r - B.colorInd 3 c₂ r = f r := by
    rintro f ⟨o₁, o₂, ho⟩
    have hopt : ∀ o : Option (Fin 5), ∃ c : Fin (![3, 3, 3, 6] 3),
        ∀ r : Fin 5, B.colorInd 3 c r = if o = some r then 1 else 0 := by
      intro o
      cases o with
      | none =>
        obtain ⟨c, hc⟩ := hpeg3_miss
        exact ⟨c, fun r => by simp [colorInd_eq_zero_of_colorClass_empty hc]⟩
      | some r₀ =>
        obtain ⟨c, hc⟩ := hpeg3_cov r₀
        exact ⟨c, fun r => by rw [colorInd_eq_ite_of_singleton hc r]; simp [eq_comm]⟩
    obtain ⟨c₁, hc₁⟩ := hopt o₁
    obtain ⟨c₂, hc₂⟩ := hopt o₂
    exact ⟨c₁, c₂, fun r => by rw [hc₁ r, hc₂ r, ho r]⟩
  let C : Fin 3 → Fin 3 → Finset (Fin 5) := fun i c =>
    B.colorClass (Fin.castSucc i) (Fin.cast (by fin_cases i <;> rfl) c)
  have hC_ind : ∀ (i : Fin 3) (c : Fin 3) (r : Fin 5),
      setInd (C i c) r = B.colorInd (Fin.castSucc i) (Fin.cast (by fin_cases i <;> rfl) c) r := by
    intro i c r; simp [setInd, C, Board.colorClass, Board.colorInd]
  let T : ThreePart5 :=
    { C := C
      disj := by
        intro i c₁ c₂ hne
        rw [Finset.disjoint_left]
        intro r h1 h2
        simp only [C, Board.colorClass, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        have heq : (Fin.cast (by fin_cases i <;> rfl) c₁ : Fin (![3, 3, 3, 6] (Fin.castSucc i))) =
            Fin.cast (by fin_cases i <;> rfl) c₂ := h1.symm.trans h2
        exact hne (Fin.ext (by simpa using congrArg Fin.val heq))
      union := by
        intro i
        ext r
        simp only [Finset.mem_union, Finset.mem_univ, iff_true]
        let v : Fin 3 := Fin.cast (by fin_cases i <;> rfl) (B r (Fin.castSucc i))
        have hmem : r ∈ C i v := by
          simp only [C, Board.colorClass, Finset.mem_filter, Finset.mem_univ, true_and, v]
          ext; simp
        rcases v with ⟨val, hval⟩
        match val, hval with
        | 0, _ => exact Or.inl (Or.inl hmem)
        | 1, _ => exact Or.inl (Or.inr hmem)
        | 2, _ => exact Or.inr hmem
      noInE := by
        intro x y hxy hE
        obtain ⟨c₃, d₃, h3⟩ := hpeg3_realize _ hE
        let X : HammingVertex 4 ![3, 3, 3, 6] := fun k => match k with
          | ⟨0, _⟩ => x 0
          | ⟨1, _⟩ => x 1
          | ⟨2, _⟩ => x 2
          | ⟨3, _⟩ => d₃
        let Y : HammingVertex 4 ![3, 3, 3, 6] := fun k => match k with
          | ⟨0, _⟩ => y 0
          | ⟨1, _⟩ => y 1
          | ⟨2, _⟩ => y 2
          | ⟨3, _⟩ => c₃
        have hXY : X = Y := by
          apply resolves_of_agreements_int_eq hB
          intro r
          have h3r := h3 r
          rw [Fin.sum_univ_three] at h3r
          rw [Fin.sum_univ_four, Fin.sum_univ_four]
          have h0x := hC_ind 0 (x 0) r; have h0y := hC_ind 0 (y 0) r
          have h1x := hC_ind 1 (x 1) r; have h1y := hC_ind 1 (y 1) r
          have h2x := hC_ind 2 (x 2) r; have h2y := hC_ind 2 (y 2) r
          change B.colorInd 0 (x 0) r + B.colorInd 1 (x 1) r + B.colorInd 2 (x 2) r + B.colorInd 3 d₃ r =
            B.colorInd 0 (y 0) r + B.colorInd 1 (y 1) r + B.colorInd 2 (y 2) r + B.colorInd 3 c₃ r
          have e0x : setInd (C 0 (x 0)) r = B.colorInd 0 (x 0) r := h0x
          have e0y : setInd (C 0 (y 0)) r = B.colorInd 0 (y 0) r := h0y
          have e1x : setInd (C 1 (x 1)) r = B.colorInd 1 (x 1) r := h1x
          have e1y : setInd (C 1 (y 1)) r = B.colorInd 1 (y 1) r := h1y
          have e2x : setInd (C 2 (x 2)) r = B.colorInd 2 (x 2) r := h2x
          have e2y : setInd (C 2 (y 2)) r = B.colorInd 2 (y 2) r := h2y
          linarith
        apply hxy
        ext i
        fin_cases i
        · exact congrArg Fin.val (congrFun hXY 0)
        · exact congrArg Fin.val (congrFun hXY 1)
        · exact congrArg Fin.val (congrFun hXY 2) }
  exact T.false

theorem D4_3_3_3_6_eq_6 : D4 3 3 3 6 = 6 := by
  have hub : D4 3 3 3 6 ≤ 6 :=
    D4_le_of_dominant_prefix (s := 3) (u := 3) (v := 3) (A := 6) (q := 6)
      (by decide) le_rfl le_rfl (by decide) (by decide) le_rfl (by decide)
  have hlb5 : 5 ≤ D4 3 3 3 6 := by
    obtain ⟨B, hB⟩ := exists_board_card_eq_D 4 ![3, 3, 3, 6]
    have ha4 : ∀ i : Fin 4, 1 ≤ ![3, 3, 3, 6] i := by intro i; fin_cases i <;> decide
    exact order_sub_one_le_of_resolves ha4 hB 3
  have hne5 : D4 3 3 3 6 ≠ 5 := by
    intro h5
    have h5' : D 4 ![3, 3, 3, 6] = 5 := h5
    obtain ⟨B, hB⟩ := exists_board_card_eq_D 4 ![3, 3, 3, 6]
    have hB5 : ∃ B' : Board 4 ![3, 3, 3, 6] 5, B'.Resolves := by
      refine ⟨fun r => B (Fin.cast h5'.symm r), ?_⟩
      intro x y hxy
      apply hB
      intro r
      have hr' : Fin.cast h5'.symm (Fin.cast h5' r) = r := Fin.ext rfl
      simpa [Board.agreements, hr'] using hxy (Fin.cast h5' r)
    exact no_resolving_board_3336_5 hB5
  omega

theorem prop6_dominant_factor : Prop6_DominantFactorStmt := by
  refine ⟨?_, D4_3_3_3_6_eq_6, ?_⟩
  · intro s u v A hs hsu huv hA
    have ha4 : ∀ i : Fin 4, 1 ≤ ![s, u, v, A] i := by
      intro i; fin_cases i <;> simp <;> omega
    have hlb : A - 1 ≤ D4 s u v A := by
      obtain ⟨B, hB⟩ := exists_board_card_eq_D 4 ![s, u, v, A]
      exact order_sub_one_le_of_resolves ha4 hB 3
    have hub : D4 s u v A ≤ A - 1 := by
      by_cases hv1 : v = 1
      · have hs1 : s = 1 := by omega
        have hu1 : u = 1 := by omega
        subst hs1 hu1 hv1
        let B : Board 4 ![1, 1, 1, A] (A - 1) := fun r i =>
          match i with
          | ⟨0, _⟩ => ⟨0, Nat.zero_lt_one⟩
          | ⟨1, _⟩ => ⟨0, Nat.zero_lt_one⟩
          | ⟨2, _⟩ => ⟨0, Nat.zero_lt_one⟩
          | ⟨3, _⟩ => ⟨r.val, by change r.val < A; have := r.isLt; omega⟩
        apply B.D_le_of_resolves
        intro X Y hXY
        have h3ind : ∀ r : Fin (A - 1), B.colorInd 3 (X 3) r = B.colorInd 3 (Y 3) r := by
          intro r
          have hagree := congrArg (Nat.cast (R := ℤ)) (hXY r)
          rw [B.agreements_eq_sum_colorInd, B.agreements_eq_sum_colorInd,
            Fin.sum_univ_four, Fin.sum_univ_four] at hagree
          have h0 : X 0 = Y 0 := Fin.ext (by have := (X 0).isLt; have := (Y 0).isLt; simp at *; omega)
          have h1 : X 1 = Y 1 := Fin.ext (by have := (X 1).isLt; have := (Y 1).isLt; simp at *; omega)
          have h2 : X 2 = Y 2 := Fin.ext (by have := (X 2).isLt; have := (Y 2).isLt; simp at *; omega)
          rw [h0, h1, h2] at hagree
          linarith
        have hX3 : X 3 = Y 3 := by
          by_cases hxlt : (X 3).val < A - 1
          · have h := h3ind ⟨(X 3).val, hxlt⟩
            have hBr : B ⟨(X 3).val, hxlt⟩ 3 = X 3 := Fin.ext rfl
            unfold Board.colorInd at h
            rw [hBr] at h
            simp only [↓reduceIte] at h
            split_ifs at h with hy
            · exact hy
            · omega
          · by_cases hylt : (Y 3).val < A - 1
            · have h := h3ind ⟨(Y 3).val, hylt⟩
              have hBr : B ⟨(Y 3).val, hylt⟩ 3 = Y 3 := Fin.ext rfl
              unfold Board.colorInd at h
              rw [hBr] at h
              simp only [↓reduceIte] at h
              split_ifs at h with hx
              · exact hx.symm
              · omega
            · have hXlt : (X 3).val < A := (X 3).isLt
              have hYlt : (Y 3).val < A := (Y 3).isLt
              exact Fin.ext (by omega)
        ext i
        fin_cases i
        · have := (X 0).isLt; have := (Y 0).isLt; simp at *; omega
        · have := (X 1).isLt; have := (Y 1).isLt; simp at *; omega
        · have := (X 2).isLt; have := (Y 2).isLt; simp at *; omega
        · exact congrArg Fin.val hX3
      · exact D4_le_of_dominant_prefix hs hsu huv (by omega) (by omega) (by omega) (by omega)
    omega
  · intro C hC
    by_contra hlt
    have hle0 : C ≤ 0 := by omega
    have h := hC 3 3 3 6 (by decide) le_rfl le_rfl (by omega)
    rw [D4_3_3_3_6_eq_6] at h
    omega

end Hamming.Core
