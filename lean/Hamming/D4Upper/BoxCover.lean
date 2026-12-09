module
public import Hamming.Contracts
public import Mathlib.Tactic.Linarith
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Ring

@[expose] public section

namespace Hamming.D4Upper

abbrev Box4 := ℕ × ℕ × ℕ × ℕ

def boxGet (b : Box4) : Fin 4 → ℕ
  | ⟨0, _⟩ => b.1
  | ⟨1, _⟩ => b.2.1
  | ⟨2, _⟩ => b.2.2.1
  | ⟨3, _⟩ => b.2.2.2

def boxSet (b : Box4) (axis : Fin 4) (val : ℕ) : Box4 :=
  match axis with
  | ⟨0, _⟩ => (val, b.2.1, b.2.2.1, b.2.2.2)
  | ⟨1, _⟩ => (b.1, val, b.2.2.1, b.2.2.2)
  | ⟨2, _⟩ => (b.1, b.2.1, val, b.2.2.2)
  | ⟨3, _⟩ => (b.1, b.2.1, b.2.2.1, val)

inductive BoxTree where
  | leaf (candIdx : ℕ)
  | split (axis : Fin 4) (mid : ℕ) (left right : BoxTree)

def sumFin : {n : ℕ} → (Fin n → ℕ) → ℕ
  | 0, _ => 0
  | n + 1, f => sumFin (fun i : Fin n => f i.castSucc) + f (Fin.last n)

def constTerm (b0 b1 b2 b3 : Bool) : ℕ :=
  (if b0 then 0 else 1) + (if b1 then 0 else 1) +
  (if b2 then 0 else 1) + (if b3 then 0 else 1)

def colSub {k : ℕ} (mat : Fin 4 → Fin k → ℕ) (b0 b1 b2 b3 : Bool) (j : Fin k) : ℕ :=
  (if b0 then mat 0 j else 0) + (if b1 then mat 1 j else 0) +
  (if b2 then mat 2 j else 0) + (if b3 then mat 3 j else 0)

abbrev firstFour {k : ℕ} (hk : 4 ≤ k) (j : Fin 4) : Fin k :=
  ⟨j.val, j.isLt.trans_le hk⟩

def checkAffine {k : ℕ} (hk : 4 ≤ k) (scale rhs c : ℕ)
    (pos neg eps : Fin k → ℕ) (lo hi : Box4) : Bool :=
  Nat.ble
    (scale * c + scale * sumFin (fun j => pos j * eps j) +
      sumFin (fun j => neg (firstFour hk j) * boxGet hi j))
    (rhs + scale * sumFin (fun j => neg j * eps j) +
      sumFin (fun j => pos (firstFour hk j) * boxGet lo j))

def checkForm {k : ℕ} (hk : 4 ≤ k) (scale rhs : ℕ)
    (mat : Fin 4 → Fin k → ℕ) (cost eps : Fin k → ℕ) (lo hi : Box4)
    (b0 b1 b2 b3 : Bool) : Bool :=
  let sub := colSub mat b0 b1 b2 b3
  checkAffine hk scale rhs (constTerm b0 b1 b2 b3)
    (fun j => cost j - sub j) (fun j => sub j - cost j) eps lo hi

def allForms (t : Bool → Bool → Bool → Bool → Bool) : Bool :=
  (t false false false false && t false false false true &&
   t false false true false && t false false true true) &&
  (t false true false false && t false true false true &&
   t false true true false && t false true true true) &&
  (t true false false false && t true false false true &&
   t true false true false && t true false true true) &&
  (t true true false false && t true true false true &&
   t true true true false && t true true true true)

def checkLeaf {k : ℕ} (hk : 4 ≤ k) (scale rhs : ℕ)
    (mat : Fin 4 → Fin k → ℕ) (cost eps : Fin k → ℕ) (lo hi : Box4) : Bool :=
  allForms (checkForm hk scale rhs mat cost eps lo hi)

def checkBoxTree {k : ℕ} (hk : 4 ≤ k) (scale rhs : ℕ)
    (mat : Fin 4 → Fin k → ℕ) (cost : Fin k → ℕ)
    (candFn : ℕ → Fin k → ℕ) : BoxTree → Box4 → Box4 → Bool
  | .leaf idx, lo, hi => checkLeaf hk scale rhs mat cost (candFn idx) lo hi
  | .split axis mid left right, lo, hi =>
      Nat.ble (boxGet lo axis) mid &&
      Nat.ble mid (boxGet hi axis) &&
      checkBoxTree hk scale rhs mat cost candFn left lo (boxSet hi axis mid) &&
      checkBoxTree hk scale rhs mat cost candFn right (boxSet lo axis mid) hi

private theorem allForms_spec {t : Bool → Bool → Bool → Bool → Bool}
    (h : allForms t = true) (a b c d : Bool) : t a b c d = true := by
  simp only [allForms, Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨s₀, s₁⟩, s₂⟩, s₃⟩
  rcases s₀ with ⟨⟨⟨h₀, h₁⟩, h₂⟩, h₃⟩
  rcases s₁ with ⟨⟨⟨h₄, h₅⟩, h₆⟩, h₇⟩
  rcases s₂ with ⟨⟨⟨h₈, h₉⟩, h₁₀⟩, h₁₁⟩
  rcases s₃ with ⟨⟨⟨h₁₂, h₁₃⟩, h₁₄⟩, h₁₅⟩
  cases a <;> cases b <;> cases c <;> cases d <;> assumption

private theorem sumFin_eq_sum {n : ℕ} (f : Fin n → ℕ) :
    sumFin f = ∑ j, f j := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sumFin, Fin.sum_univ_castSucc f, ih]

private def extendFour {α : Type*} [Zero α] {k : ℕ} (f : Fin 4 → α) (j : Fin k) : α :=
  if h : j.val < 4 then f ⟨j.val, h⟩ else 0

private noncomputable def dot {k : ℕ} (a : Fin k → ℕ) (v : Fin k → ℝ) : ℝ :=
  ∑ j, (a j : ℝ) * v j

private theorem sum_extend {k : ℕ} (hk : 4 ≤ k) (w : Fin k → ℝ) (f : Fin 4 → ℝ) :
    (∑ j, w j * extendFour f j) = ∑ i : Fin 4, w (firstFour hk i) * f i := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [Fin.sum_univ_add]
  have ht : (∑ j : Fin m, w (Fin.natAdd 4 j) * extendFour f (Fin.natAdd 4 j)) = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    have hj : ¬ (Fin.natAdd 4 j).val < 4 := by change ¬ 4 + j.val < 4; omega
    simp only [extendFour, hj, dite_false, mul_zero]
  rw [ht, add_zero]
  apply Finset.sum_congr rfl
  intro i _
  change w (Fin.castAdd m i) * (if h : i.val < 4 then f ⟨i.val, h⟩ else 0) =
    w (Fin.castAdd m i) * f i
  simp only [i.isLt, dite_true]

private theorem scaled_dot {k : ℕ} (hk : 4 ≤ k) (scale : ℕ)
    (a : Fin k → ℕ) (f : Fin 4 → ℝ) :
    (scale : ℝ) * dot a (extendFour f) =
      ∑ j : Fin 4, (a (firstFour hk j) : ℝ) * ((scale : ℝ) * f j) := by
  unfold dot
  rw [sum_extend hk, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem affine_sound {k : ℕ} (hk : 4 ≤ k) (scale rhs c : ℕ) (hs : 0 < scale)
    (pos neg eps : Fin k → ℕ) (lo hi : Box4)
    (hc : checkAffine hk scale rhs c pos neg eps lo hi = true) (f : Fin 4 → ℝ)
    (hlo : ∀ j, (boxGet lo j : ℝ) ≤ (scale : ℝ) * f j)
    (hhi : ∀ j, (scale : ℝ) * f j ≤ (boxGet hi j : ℝ)) :
    let v := fun j : Fin k => (eps j : ℝ) - extendFour f j
    (c : ℝ) + dot pos v - dot neg v ≤ (rhs : ℝ) / (scale : ℝ) := by
  unfold checkAffine at hc
  have hr := (Nat.cast_le (α := ℝ)).2 (Nat.le_of_ble_eq_true hc)
  simp only [sumFin_eq_sum, Nat.cast_add, Nat.cast_mul, Nat.cast_sum] at hr
  have hl : (∑ j : Fin 4, (pos (firstFour hk j) : ℝ) * (boxGet lo j : ℝ)) ≤
      (scale : ℝ) * dot pos (extendFour f) := by
    rw [scaled_dot hk]
    exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hlo j) (Nat.cast_nonneg _)
  have hu : (scale : ℝ) * dot neg (extendFour f) ≤
      ∑ j : Fin 4, (neg (firstFour hk j) : ℝ) * (boxGet hi j : ℝ) := by
    rw [scaled_dot hk]
    exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hhi j) (Nat.cast_nonneg _)
  have hd (a : Fin k → ℕ) :
      dot a (fun j => (eps j : ℝ) - extendFour f j) =
        (∑ j, (a j : ℝ) * (eps j : ℝ)) - dot a (extendFour f) := by
    simp only [dot, mul_sub, Finset.sum_sub_distrib]
  apply (le_div_iff₀ (Nat.cast_pos.mpr hs : (0 : ℝ) < scale)).2
  rw [hd pos, hd neg]
  linarith only [hr, hl, hu]

private theorem cast_parts (a b : ℕ) :
    ((a - b : ℕ) : ℝ) - ((b - a : ℕ) : ℝ) = (a : ℝ) - (b : ℝ) := by
  rcases le_total a b with h | h
  · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero, Nat.cast_sub h]
    ring
  · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero, Nat.cast_sub h, sub_zero]

private theorem dot_parts {k : ℕ} (a b : Fin k → ℕ) (v : Fin k → ℝ) :
    dot (fun j => a j - b j) v - dot (fun j => b j - a j) v = dot a v - dot b v := by
  simp only [dot, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  simp only [← sub_mul, cast_parts]

private theorem dot_colSub {k : ℕ} (mat : Fin 4 → Fin k → ℕ)
    (a b c d : Bool) (v : Fin k → ℝ) :
    dot (colSub mat a b c d) v =
      (if a then dot (mat 0) v else 0) + (if b then dot (mat 1) v else 0) +
      (if c then dot (mat 2) v else 0) + (if d then dot (mat 3) v else 0) := by
  have pick (e : Bool) (r : Fin k → ℕ) :
      (∑ j, ((if e then r j else 0 : ℕ) : ℝ) * v j) = if e then dot r v else 0 := by
    cases e <;> simp [dot]
  change (∑ j, (colSub mat a b c d j : ℝ) * v j) = _
  simp only [colSub, Nat.cast_add, add_mul, Finset.sum_add_distrib, pick]

private theorem max_choice (s : ℝ) :
    ∃ b : Bool, max 1 (-s) = ((if b then 0 else 1 : ℕ) : ℝ) - (if b then s else 0) := by
  rcases le_total 1 (-s) with h | h
  · exact ⟨true, by simp [max_eq_right h]⟩
  · exact ⟨false, by simp [max_eq_left h]⟩

private theorem leaf_sound {k : ℕ} (hk : 4 ≤ k) (scale rhs : ℕ) (hs : 0 < scale)
    (mat : Fin 4 → Fin k → ℕ) (cost eps : Fin k → ℕ) (lo hi : Box4)
    (hc : checkLeaf hk scale rhs mat cost eps lo hi = true) (f : Fin 4 → ℝ)
    (hlo : ∀ j, (boxGet lo j : ℝ) ≤ (scale : ℝ) * f j)
    (hhi : ∀ j, (scale : ℝ) * f j ≤ (boxGet hi j : ℝ)) :
    let v := fun j : Fin k => (eps j : ℝ) - extendFour f j
    dot cost v + ∑ p : Fin 4, max 1 (-dot (mat p) v) ≤ (rhs : ℝ) / (scale : ℝ) := by
  intro v
  obtain ⟨a, ha⟩ := max_choice (dot (mat 0) v)
  obtain ⟨b, hb⟩ := max_choice (dot (mat 1) v)
  obtain ⟨c, hc'⟩ := max_choice (dot (mat 2) v)
  obtain ⟨d, hd⟩ := max_choice (dot (mat 3) v)
  let sub := colSub mat a b c d
  have htest := allForms_spec (t := checkForm hk scale rhs mat cost eps lo hi) hc a b c d
  have hform := affine_sound hk scale rhs (constTerm a b c d) hs
    (fun j => cost j - sub j) (fun j => sub j - cost j) eps lo hi htest f hlo hhi
  change (constTerm a b c d : ℝ) + dot (fun j => cost j - sub j) v -
    dot (fun j => sub j - cost j) v ≤ (rhs : ℝ) / (scale : ℝ) at hform
  rw [add_sub_assoc, dot_parts] at hform
  change (constTerm a b c d : ℝ) + (dot cost v - dot (colSub mat a b c d) v) ≤ _ at hform
  rw [dot_colSub] at hform
  simp only [constTerm, Nat.cast_add] at hform
  rw [Fin.sum_univ_four, ha, hb, hc', hd]
  linarith only [hform]

private theorem boxGet_set (b : Box4) (axis : Fin 4) (val : ℕ) (j : Fin 4) :
    boxGet (boxSet b axis val) j = if j = axis then val else boxGet b j := by
  fin_cases axis <;> fin_cases j <;> rfl

theorem boxTree_sound {k : ℕ} (hk : 4 ≤ k)
    (scale rhs : ℕ) (hscale : 0 < scale)
    (mat : Fin 4 → Fin k → ℕ) (cost : Fin k → ℕ)
    (candFn : ℕ → Fin k → ℕ) (tree : BoxTree) (lo hi : Box4)
    (hcheck : checkBoxTree hk scale rhs mat cost candFn tree lo hi = true)
    (f : Fin 4 → ℝ)
    (hlo : ∀ j : Fin 4, (boxGet lo j : ℝ) ≤ (scale : ℝ) * f j)
    (hhi : ∀ j : Fin 4, (scale : ℝ) * f j ≤ (boxGet hi j : ℝ)) :
    ∃ idx : ℕ,
      let eps := candFn idx
      let fExt : Fin k → ℝ := fun j => if h : j.val < 4 then f ⟨j.val, h⟩ else 0
      (∑ j : Fin k, (cost j : ℝ) * ((eps j : ℝ) - fExt j)) +
        ∑ p : Fin 4, max (1 : ℝ) (-(∑ j : Fin k, (mat p j : ℝ) * ((eps j : ℝ) - fExt j)))
      ≤ (rhs : ℝ) / (scale : ℝ) := by
  induction tree generalizing lo hi with
  | leaf idx =>
    exact ⟨idx, leaf_sound hk scale rhs hscale mat cost (candFn idx) lo hi hcheck f hlo hhi⟩
  | split axis mid left right ihl ihr =>
    simp only [checkBoxTree, Bool.and_eq_true] at hcheck
    rcases hcheck with ⟨⟨_, hl⟩, hr⟩
    rcases le_total ((scale : ℝ) * f axis) (mid : ℝ) with hm | hm
    · apply ihl lo (boxSet hi axis mid) hl hlo
      intro j
      rw [boxGet_set]
      by_cases h : j = axis
      · subst j
        simpa only [ite_true] using hm
      · simpa only [h, ite_false] using hhi j
    · apply ihr (boxSet lo axis mid) hi hr _ hhi
      intro j
      rw [boxGet_set]
      by_cases h : j = axis
      · subst j
        simpa only [ite_true] using hm
      · simpa only [h, ite_false] using hlo j

theorem guardCost_le_max_one_neg {old new : ℕ} {delta : ℝ}
    (h : delta ≤ (old : ℝ) - (new : ℝ)) :
    (Hamming.Contracts.guardCost old new : ℝ) ≤ max (1 : ℝ) (-delta) := by
  by_cases hlt : new < old
  · simpa only [Hamming.Contracts.guardCost, hlt, ite_true, Nat.cast_one] using
      (le_max_left (1 : ℝ) (-delta))
  · simp only [Hamming.Contracts.guardCost, hlt, ite_false, Nat.cast_sub (le_of_not_gt hlt)]
    exact le_trans (by linarith only [h]) (le_max_right 1 (-delta))

theorem floor_fraction_bounds {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ r - (⌊r⌋₊ : ℝ) ∧ r - (⌊r⌋₊ : ℝ) ≤ 1 := by
  exact ⟨sub_nonneg.mpr (Nat.floor_le hr), by linarith only [Nat.lt_floor_add_one r]⟩

private theorem rounding_identity {k : ℕ} (hk : 4 ≤ k) (a eps : Fin k → ℕ)
    (n : Fin 4 → ℝ) (N : Fin 4 → ℕ) :
    ((∑ j, a j * (extendFour N j + eps j) : ℕ) : ℝ) =
      (∑ i : Fin 4, (a (firstFour hk i) : ℝ) * n i) +
        dot a (fun j => (eps j : ℝ) - extendFour (fun i => n i - (N i : ℝ)) j) := by
  have hN (j : Fin k) : ((extendFour N j : ℕ) : ℝ) = extendFour (fun i => (N i : ℝ)) j := by
    by_cases h : j.val < 4 <;> simp [extendFour, h]
  simp only [dot, Nat.cast_sum, Nat.cast_mul, Nat.cast_add, hN, mul_add, mul_sub,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, sum_extend hk]
  ring

theorem rounded_board_excess_le {k : ℕ} (hk : 4 ≤ k)
    (mat : Fin 4 → Fin k → ℕ) (cost : Fin k → ℕ)
    (x : Fin 4 → ℕ) (_hx : ∀ p, 1 ≤ x p) (n : Fin 4 → ℝ) (_hn : ∀ j, 0 ≤ n j)
    (F : ℝ)
    (hcover : ∀ p, (x p : ℝ) ≤
      ∑ j : Fin 4, (mat p ⟨j.val, j.isLt.trans_le hk⟩ : ℝ) * n j)
    (hcost : (∑ j : Fin 4, (cost ⟨j.val, j.isLt.trans_le hk⟩ : ℝ) * n j) = F)
    (eps : Fin k → ℕ) :
    let N := fun j : Fin 4 => ⌊n j⌋₊
    let f := fun j : Fin 4 => n j - (N j : ℝ)
    let fExt := fun j : Fin k => if h : j.val < 4 then f ⟨j.val, h⟩ else 0
    let M := fun j : Fin k => (if h : j.val < 4 then N ⟨j.val, h⟩ else 0) + eps j
    let c := fun p : Fin 4 => ∑ j : Fin k, mat p j * M j
    let q := ∑ j : Fin k, cost j * M j
    ((q + ∑ p : Fin 4, Hamming.Contracts.guardCost (c p) (x p) : ℕ) : ℝ) - F ≤
      (∑ j : Fin k, (cost j : ℝ) * ((eps j : ℝ) - fExt j)) +
        ∑ p : Fin 4, max (1 : ℝ) (-(∑ j : Fin k, (mat p j : ℝ) * ((eps j : ℝ) - fExt j))) := by
  intro N f fExt M c q
  let v := fun j : Fin k => (eps j : ℝ) - fExt j
  have hq : (q : ℝ) = F + dot cost v := by
    rw [← hcost]
    exact rounding_identity hk cost eps n N
  have hg : (∑ p : Fin 4, (Hamming.Contracts.guardCost (c p) (x p) : ℝ)) ≤
      ∑ p : Fin 4, max (1 : ℝ) (-dot (mat p) v) := by
    apply Finset.sum_le_sum
    intro p _
    apply guardCost_le_max_one_neg
    have hp : (c p : ℝ) =
        (∑ j : Fin 4, (mat p (firstFour hk j) : ℝ) * n j) + dot (mat p) v :=
      rounding_identity hk (mat p) eps n N
    linarith only [hp, hcover p]
  rw [Nat.cast_add, Nat.cast_sum Finset.univ (fun p => Hamming.Contracts.guardCost (c p) (x p)), hq]
  change F + dot cost v + (∑ p, (Hamming.Contracts.guardCost (c p) (x p) : ℝ)) - F ≤
    dot cost v + ∑ p, max (1 : ℝ) (-dot (mat p) v)
  linarith only [hg]

end Hamming.D4Upper
