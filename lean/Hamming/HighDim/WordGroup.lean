module

public import Hamming.Contracts
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.List
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section

/-!
# Reduced-Word Involution Group (`Section 8.1`)

For integers `d ≥ 2` and `g ≥ 2`, this module constructs the finite involution group
acting on reduced words of length at most `g` over `Fin d`, proving
`Hamming.Contracts.WordGroupContract` and bounding the number of reduced words by
`ballBound d g = 1 + d * ∑ j ∈ Finset.range g, (d - 1) ^ j`.
-/

namespace Hamming.HighDim

open Hamming.Contracts

/-- Closed-ball upper bound `B(d, g) = 1 + d * ∑_{j=0}^{g-1} (d - 1)^j` on the number
of reduced words of length at most `g` over `d` letters. -/
def ballBound (d g : ℕ) : ℕ :=
  1 + d * ∑ j ∈ Finset.range g, (d - 1) ^ j

/-- Decidability of `IsReducedWord`. -/
def isReducedWordBool {d : ℕ} : List (Fin d) → Bool
  | [] => true
  | [_] => true
  | a :: b :: t => decide (a ≠ b) && isReducedWordBool (b :: t)

theorem isReducedWordBool_eq_true_iff {d : ℕ} :
    ∀ w : List (Fin d), isReducedWordBool w = true ↔ IsReducedWord w
  | [] => by simp [isReducedWordBool, IsReducedWord]
  | [_] => by simp [isReducedWordBool, IsReducedWord]
  | a :: b :: t => by
    simp [isReducedWordBool, IsReducedWord, isReducedWordBool_eq_true_iff (b :: t)]

instance instDecidableIsReducedWord {d : ℕ} (w : List (Fin d)) : Decidable (IsReducedWord w) :=
  decidable_of_iff (isReducedWordBool w = true) (isReducedWordBool_eq_true_iff w)

theorem isReducedWord_tail {d : ℕ} {a : Fin d} {t : List (Fin d)}
    (h : IsReducedWord (a :: t)) : IsReducedWord t := by
  cases t with
  | nil => trivial
  | cons b t' => exact h.2

theorem isReducedWord_cons_iff {d : ℕ} (a : Fin d) :
    ∀ t : List (Fin d), IsReducedWord (a :: t) ↔
      (match t with | [] => True | b :: _ => a ≠ b) ∧ IsReducedWord t
  | [] => by simp [IsReducedWord]
  | b :: t' => by simp [IsReducedWord]

theorem isReducedWord_append_singleton {d : ℕ} :
    ∀ (w : List (Fin d)) (a : Fin d),
      IsReducedWord w →
      (match w.getLast? with | none => True | some b => b ≠ a) →
      IsReducedWord (w ++ [a])
  | [], a, _, _ => by simp [IsReducedWord]
  | [x], a, _, hlast => by
    simp only [List.getLast?_singleton] at hlast
    exact ⟨hlast, trivial⟩
  | x :: y :: t, a, hred, hlast => by
    refine ⟨hred.1, ?_⟩
    apply isReducedWord_append_singleton (y :: t) a hred.2
    simpa [List.getLast?_cons_cons] using hlast

theorem isReducedWord_reverse {d : ℕ} :
    ∀ w : List (Fin d), IsReducedWord w → IsReducedWord w.reverse
  | [], _ => by simp [IsReducedWord]
  | [x], _ => by simp [IsReducedWord]
  | a :: b :: t, hred => by
    have hrev : IsReducedWord (b :: t).reverse := isReducedWord_reverse (b :: t) hred.2
    rw [List.reverse_cons]
    apply isReducedWord_append_singleton (b :: t).reverse a hrev
    have hlast : (b :: t).reverse.getLast? = some b := by
      rw [List.reverse_cons, List.getLast?_concat]
    rw [hlast]
    exact hred.1.symm

/-- Reduced words of length at most `g` over `Fin d`. -/
abbrev ReducedWord (d g : ℕ) : Type :=
  { w : List (Fin d) // w.length ≤ g ∧ IsReducedWord w }

/-- Letters eligible to prepend to word `w` while preserving reducedness. -/
def nextLetters (d : ℕ) : List (Fin d) → Finset (Fin d)
  | [] => Finset.univ
  | b :: _ => Finset.univ.erase b

theorem mem_nextLetters {d : ℕ} (a : Fin d) :
    ∀ w : List (Fin d), a ∈ nextLetters d w ↔ match w with | [] => True | b :: _ => a ≠ b
  | [] => by simp [nextLetters]
  | b :: _ => by simp [nextLetters, Finset.mem_erase]

/-- Exact finite set of reduced words of length `n` over `Fin d`. -/
def reducedWordsExact (d : ℕ) : ℕ → Finset (List (Fin d))
  | 0 => {[]}
  | n + 1 =>
    (reducedWordsExact d n).biUnion fun w =>
      (nextLetters d w).image (fun a => a :: w)

theorem mem_reducedWordsExact {d : ℕ} :
    ∀ (n : ℕ) (w : List (Fin d)),
      w ∈ reducedWordsExact d n ↔ w.length = n ∧ IsReducedWord w
  | 0, w => by
    cases w with
    | nil => simp [reducedWordsExact, IsReducedWord]
    | cons a t => simp [reducedWordsExact]
  | n + 1, w => by
    cases w with
    | nil =>
      simp [reducedWordsExact]
    | cons a t =>
      simp only [reducedWordsExact, Finset.mem_biUnion, Finset.mem_image,
        List.cons.injEq, List.length_cons, Nat.add_right_cancel_iff]
      constructor
      · rintro ⟨w', hw', a', ha', rfl, rfl⟩
        have ht := (mem_reducedWordsExact n w').mp hw'
        exact ⟨ht.1, (isReducedWord_cons_iff a' w').mpr ⟨(mem_nextLetters a' w').mp ha', ht.2⟩⟩
      · rintro ⟨hlen, hred⟩
        have hcons := (isReducedWord_cons_iff a t).mp hred
        exact ⟨t, (mem_reducedWordsExact n t).mpr ⟨hlen, hcons.2⟩,
          a, (mem_nextLetters a t).mpr hcons.1, rfl, rfl⟩

theorem card_reducedWordsExact_zero (d : ℕ) :
    (reducedWordsExact d 0).card = 1 := by
  simp [reducedWordsExact]

theorem card_reducedWordsExact_succ (d n : ℕ) :
    (reducedWordsExact d (n + 1)).card = d * (d - 1) ^ n := by
  induction n with
  | zero =>
    rw [reducedWordsExact, reducedWordsExact, Finset.singleton_biUnion, nextLetters,
      Finset.card_image_of_injective _ (fun _ _ h => by injection h)]
    simp
  | succ m ih =>
    have hdisj :
        (reducedWordsExact d (m + 1) : Set (List (Fin d))).PairwiseDisjoint
          (fun w => (nextLetters d w).image (fun a => a :: w)) := by
      intro w₁ _ w₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      rcases Finset.mem_image.mp hx₁ with ⟨a₁, _, rfl⟩
      rcases Finset.mem_image.mp hx₂ with ⟨a₂, _, heq⟩
      injection heq with _ htail
      exact hne htail.symm
    rw [reducedWordsExact, Finset.card_biUnion hdisj]
    have hterm :
        ∀ w ∈ reducedWordsExact d (m + 1),
          ((nextLetters d w).image (fun a => a :: w)).card = d - 1 := by
      intro w hw
      have hlen : w.length = m + 1 := ((mem_reducedWordsExact (m + 1) w).mp hw).1
      cases w with
      | nil => simp at hlen
      | cons b t =>
        rw [Finset.card_image_of_injective _ (fun _ _ h => by injection h)]
        simp [nextLetters]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, ih]
    ring

/-- Finite set of all reduced words of length at most `g` over `Fin d`. -/
def reducedWordsFinset (d g : ℕ) : Finset (List (Fin d)) :=
  (Finset.range (g + 1)).biUnion (reducedWordsExact d)

theorem mem_reducedWordsFinset {d g : ℕ} (w : List (Fin d)) :
    w ∈ reducedWordsFinset d g ↔ w.length ≤ g ∧ IsReducedWord w := by
  simp only [reducedWordsFinset, Finset.mem_biUnion, Finset.mem_range, mem_reducedWordsExact]
  constructor
  · rintro ⟨n, hn, rfl, hred⟩
    exact ⟨Nat.lt_succ_iff.mp hn, hred⟩
  · rintro ⟨hlen, hred⟩
    exact ⟨w.length, Nat.lt_succ_of_le hlen, rfl, hred⟩

theorem card_reducedWordsFinset (d g : ℕ) :
    (reducedWordsFinset d g).card = ballBound d g := by
  unfold reducedWordsFinset ballBound
  have hdisj :
      ((Finset.range (g + 1) : Finset ℕ) : Set ℕ).PairwiseDisjoint (reducedWordsExact d) := by
    intro n₁ _ n₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro w hw₁ hw₂
    have h1 := ((mem_reducedWordsExact n₁ w).mp hw₁).1
    have h2 := ((mem_reducedWordsExact n₂ w).mp hw₂).1
    exact hne (h1.symm.trans h2)
  rw [Finset.card_biUnion hdisj, Finset.sum_range_succ', card_reducedWordsExact_zero, Nat.add_comm]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro j _
  exact card_reducedWordsExact_succ d j

/-- Equivalence between `ReducedWord d g` and the finset `reducedWordsFinset d g`. -/
def reducedWordEquivFinset (d g : ℕ) : ReducedWord d g ≃ { w // w ∈ reducedWordsFinset d g } where
  toFun x := ⟨x.1, (mem_reducedWordsFinset x.1).mpr x.2⟩
  invFun x := ⟨x.1, (mem_reducedWordsFinset x.1).mp x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instFintypeReducedWord (d g : ℕ) : Fintype (ReducedWord d g) :=
  Fintype.ofEquiv { w // w ∈ reducedWordsFinset d g } (reducedWordEquivFinset d g).symm

theorem card_reducedWord (d g : ℕ) :
    Fintype.card (ReducedWord d g) = ballBound d g := by
  rw [Fintype.card_congr (reducedWordEquivFinset d g), Fintype.card_coe, card_reducedWordsFinset]

/-- Raw head-push/pop action of letter `p` on words of length at most `g`. -/
def stepList {d : ℕ} (g : ℕ) (p : Fin d) : List (Fin d) → List (Fin d)
  | [] => if 1 ≤ g then [p] else []
  | a :: t =>
    if a = p then t
    else if (a :: t).length < g then p :: a :: t
    else a :: t

theorem stepList_mem {d g : ℕ} (p : Fin d) {w : List (Fin d)}
    (hlen : w.length ≤ g) (hred : IsReducedWord w) :
    (stepList g p w).length ≤ g ∧ IsReducedWord (stepList g p w) := by
  cases w with
  | nil =>
    simp only [stepList]
    split_ifs with h1
    · exact ⟨h1, trivial⟩
    · exact ⟨Nat.zero_le g, trivial⟩
  | cons a t =>
    simp only [stepList]
    split_ifs with hap hlt
    · exact ⟨Nat.le_trans (Nat.le_succ _) hlen, isReducedWord_tail hred⟩
    · exact ⟨hlt, ⟨Ne.symm hap, hred⟩⟩
    · exact ⟨hlen, hred⟩

theorem stepList_involutive {d g : ℕ} (p : Fin d) {w : List (Fin d)}
    (hlen : w.length ≤ g) (hred : IsReducedWord w) :
    stepList g p (stepList g p w) = w := by
  cases w with
  | nil =>
    by_cases h1 : 1 ≤ g
    · simp [stepList, h1]
    · simp [stepList, h1]
  | cons a t =>
    by_cases hap : a = p
    · subst hap
      have h1 : 1 ≤ g := by simp only [List.length_cons] at hlen; omega
      have hstep : stepList g a (a :: t) = t := by simp [stepList]
      rw [hstep]
      cases t with
      | nil => simp [stepList, h1]
      | cons b t' =>
        have hne : b ≠ a := hred.1.symm
        have htlt : t'.length + 1 < g := by simpa [List.length_cons] using hlen
        simp [stepList, hne, htlt]
    · by_cases hlt : t.length + 1 < g
      · have hstep : stepList g p (a :: t) = p :: a :: t := by
          simp [stepList, hap, hlt]
        rw [hstep]
        simp [stepList]
      · have hstep : stepList g p (a :: t) = a :: t := by
          simp [stepList, hap, hlt]
        rw [hstep, hstep]

/-- Involution `σ_p : Equiv.Perm (ReducedWord d g)` acting at the head of reduced words. -/
def wordPerm (d g : ℕ) (p : Fin d) : Equiv.Perm (ReducedWord d g) where
  toFun x := ⟨stepList g p x.1, stepList_mem p x.2.1 x.2.2⟩
  invFun x := ⟨stepList g p x.1, stepList_mem p x.2.1 x.2.2⟩
  left_inv x := Subtype.ext (stepList_involutive p x.2.1 x.2.2)
  right_inv x := Subtype.ext (stepList_involutive p x.2.1 x.2.2)

theorem wordPerm_mul_self (d g : ℕ) (p : Fin d) :
    wordPerm d g p * wordPerm d g p = 1 := by
  refine Equiv.ext fun x => Subtype.ext ?_
  exact stepList_involutive p x.2.1 x.2.2

/-- The empty reduced word. -/
def emptyReducedWord (d g : ℕ) : ReducedWord d g :=
  ⟨[], Nat.zero_le g, trivial⟩

theorem wordPerm_prod_empty {d g : ℕ} :
    ∀ w : List (Fin d), w.length ≤ g → IsReducedWord w →
      ((w.map (wordPerm d g)).prod (emptyReducedWord d g)).1 = w
  | [], _, _ => rfl
  | p :: t, hlen, hred => by
    have htlen : t.length ≤ g := Nat.le_trans (Nat.le_succ _) hlen
    have htred : IsReducedWord t := isReducedWord_tail hred
    have ih := wordPerm_prod_empty t htlen htred
    have hprod :
        ((p :: t).map (wordPerm d g)).prod (emptyReducedWord d g) =
          wordPerm d g p ((t.map (wordPerm d g)).prod (emptyReducedWord d g)) := by
      simp [List.map_cons, List.prod_cons, Equiv.Perm.mul_apply]
    rw [hprod]
    change stepList g p ((t.map (wordPerm d g)).prod (emptyReducedWord d g)).1 = p :: t
    rw [ih]
    cases t with
    | nil =>
      have h1 : 1 ≤ g := by simpa using hlen
      simp [stepList, h1]
    | cons b t' =>
      have hne : b ≠ p := hred.1.symm
      have htlt : t'.length + 1 < g := by
        simpa [List.length_cons] using hlen
      simp [stepList, hne, htlt]

theorem wordPerm_prod_ne_one {d g : ℕ} (w : List (Fin d))
    (h1 : 1 ≤ w.length) (hle : w.length ≤ g) (hred : IsReducedWord w) :
    (w.map (wordPerm d g)).prod ≠ 1 := by
  intro heq
  have hval : ((w.map (wordPerm d g)).prod (emptyReducedWord d g)).1 = [] := by
    rw [heq]; rfl
  rw [wordPerm_prod_empty w hle hred] at hval
  subst hval
  simp at h1

theorem wordPerm_ne_one {d g : ℕ} (hg : 1 ≤ g) (p : Fin d) :
    wordPerm d g p ≠ 1 := by
  have h := wordPerm_prod_ne_one (d := d) (g := g) [p] (by simp) (by simpa using hg) trivial
  simpa using h

/-- **Contract export (`WordGroupContract`)**: finite reduced-word involution group
with girth strictly exceeding `g`. -/
theorem wordGroupContract : WordGroupContract := by
  intro d g _ hg
  classical
  refine ⟨Equiv.Perm (ReducedWord d g), inferInstance, inferInstance, inferInstance,
    wordPerm d g, ?_, ?_, ?_⟩
  · intro p
    exact wordPerm_mul_self d g p
  · intro p
    exact wordPerm_ne_one (Nat.le_trans (by decide : 1 ≤ 2) hg) p
  · intro w h1 hle hred
    exact wordPerm_prod_ne_one w h1 hle hred

end Hamming.HighDim
