module

public import Hamming.SpecGate
public import Hamming.Contracts
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.FinCases

@[expose] public section

/-!
# Three-Matching Affine-Line Block (`q = 36`, orders `(36, 18, 18, 18, 12)`)

Constructs the canonical 5-factor three-matching block from Section 7.2:
nine disjoint `K_4` tetrahedra indexed by `F_3^2`, with three matching pegs inside each
tetrahedron and twelve affine-line triples on peg `4`.

Proves:
1. `block3_fullPalette : block3.FullPalette`
2. `block3_signatureSet : block3.SignatureSet ⊆ TransferSet 0 {1, 2, 3}`
3. `block3_resolves : block3.Resolves`
-/

namespace Hamming.D5Bounds

open Hamming.SpecGate Hamming.Contracts

/-! ## Transfer signature sets and resolution bridge -/

/-- Set of transfer signatures `({i, p}, {i, r})` with `p, r ∈ S` and `p ≠ r`. -/
def TransferSet (i : Fin 5) (S : Finset (Fin 5)) : Set (Finset (Fin 5) × Finset (Fin 5)) :=
  { mn | ∃ p ∈ S, ∃ r ∈ S, p ≠ r ∧ mn = ({i, p}, {i, r}) }

theorem transferSet_no_diag (i : Fin 5) (S : Finset (Fin 5)) (hi : i ∉ S)
    (M : Finset (Fin 5)) (_hM : M.Nonempty) : (M, M) ∉ TransferSet i S := by
  rintro ⟨p, hp, r, hr, hpr, hEq⟩
  have h1 : M = {i, p} := congrArg Prod.fst hEq
  have h2 : M = {i, r} := congrArg Prod.snd hEq
  have hprSet : ({i, p} : Finset (Fin 5)) = {i, r} := h1.symm.trans h2
  have hp_in : p ∈ ({i, r} : Finset (Fin 5)) := hprSet ▸ by simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp_in
  rcases hp_in with rfl | rfl
  · exact hi hp
  · exact hpr rfl

/-- If every partial relation signature of `B` lies in a set `S` containing no nonempty
diagonal pair `(M, M)`, then `B` resolves. -/
theorem resolves_of_signatureSet_subset {d : ℕ} {a : Fin d → ℕ} {q : ℕ}
    {B : Board d a q} {S : Set (Finset (Fin d) × Finset (Fin d))}
    (hsub : B.SignatureSet ⊆ S)
    (hnoDiag : ∀ M : Finset (Fin d), M.Nonempty → (M, M) ∉ S) :
    B.Resolves := by
  classical
  intro x y hxy
  by_contra hne
  let M : Finset (Fin d) := Finset.univ.filter (fun p : Fin d => x p ≠ y p)
  have hM : M.Nonempty := by
    have hex : ∃ p : Fin d, x p ≠ y p := by
      by_contra hall
      push Not at hall
      exact hne (funext hall)
    rcases hex with ⟨p, hp⟩
    exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, hp⟩⟩
  have hpar : B.HasPartialRel M M := by
    refine ⟨fun p _ => x p, fun p _ => y p, Or.inl hM, ?_, ?_⟩
    · intro p hpM _
      exact (Finset.mem_filter.mp hpM).2
    · intro r
      have htot :
          ∑ p : Fin d, B.colorInd p (x p) r = ∑ p : Fin d, B.colorInd p (y p) r := by
        rw [← B.agreements_eq_sum_colorInd, ← B.agreements_eq_sum_colorInd, hxy r]
      have hsplitX :
          ∑ p : Fin d, B.colorInd p (x p) r =
            (∑ p ∈ M, B.colorInd p (x p) r) + ∑ p ∈ Finset.univ \ M, B.colorInd p (x p) r := by
        rw [← Finset.sum_union Finset.disjoint_sdiff]
        congr 1
        ext p; by_cases hp : p ∈ M <;> simp [hp]
      have hsplitY :
          ∑ p : Fin d, B.colorInd p (y p) r =
            (∑ p ∈ M, B.colorInd p (y p) r) + ∑ p ∈ Finset.univ \ M, B.colorInd p (y p) r := by
        rw [← Finset.sum_union Finset.disjoint_sdiff]
        congr 1
        ext p; by_cases hp : p ∈ M <;> simp [hp]
      have hrest :
          ∑ p ∈ Finset.univ \ M, B.colorInd p (x p) r =
            ∑ p ∈ Finset.univ \ M, B.colorInd p (y p) r := by
        refine Finset.sum_congr rfl ?_
        intro p hp
        have hnot : ¬ (x p ≠ y p) := by
          intro hc
          exact (Finset.mem_sdiff.mp hp).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ p, hc⟩)
        push Not at hnot
        rw [hnot]
      have hM_eq : ∑ p ∈ M, B.colorInd p (x p) r = ∑ p ∈ M, B.colorInd p (y p) r := by
        omega
      calc
        ∑ p ∈ M.attach, B.colorInd p.1 (x p.1) r
            = ∑ p ∈ M, B.colorInd p (x p) r := Finset.sum_attach M (fun p => B.colorInd p (x p) r)
        _ = ∑ p ∈ M, B.colorInd p (y p) r := hM_eq
        _ = ∑ p ∈ M.attach, B.colorInd p.1 (y p.1) r :=
              (Finset.sum_attach M (fun p => B.colorInd p (y p) r)).symm
  exact hnoDiag M hM (hsub hpar)

/-! ## Explicit 36-row canonical 3-matching block -/

def block3Orders (p : Fin 5) : ℕ :=
  match p.val with
  | 0 => 36
  | 1 => 18
  | 2 => 18
  | 3 => 18
  | _ => 12

def rowTet (r : Fin 36) : Fin 9 := ⟨r.val / 4, by omega⟩
def rowDir (r : Fin 36) : Fin 4 := ⟨r.val % 4, by omega⟩
def mkRow36 (t : Fin 9) (d : Fin 4) : Fin 36 := ⟨4 * t.val + d.val, by omega⟩

theorem mkRow36_tet (t : Fin 9) (d : Fin 4) : rowTet (mkRow36 t d) = t := by
  apply Fin.ext; simp [rowTet, mkRow36]; omega

theorem mkRow36_dir (t : Fin 9) (d : Fin 4) : rowDir (mkRow36 t d) = d := by
  apply Fin.ext; simp [rowDir, mkRow36]

theorem mkRow36_rowTet_rowDir (r : Fin 36) : mkRow36 (rowTet r) (rowDir r) = r := by
  apply Fin.ext; simp [mkRow36, rowTet, rowDir]; omega

/-- The three perfect matchings on `Fin 4` (indexed by `q ∈ {1, 2, 3}` as `Fin 3` offset). -/
def tetMatchBit (q : Fin 3) (d : Fin 4) : Fin 2 :=
  match q.val with
  | 0 => ⟨d.val / 2, by omega⟩
  | 1 => ⟨d.val % 2, by omega⟩
  | _ => ⟨if d.val / 2 = d.val % 2 then 0 else 1, by split_ifs <;> omega⟩

/-- Affine line intercept in `F_3^2` for tetrahedron `t` and direction `d`. -/
def affineIntercept (t : Fin 9) (d : Fin 4) : Fin 3 :=
  let x := t.val / 3
  let y := t.val % 3
  match d.val with
  | 0 => ⟨y, by omega⟩
  | 1 => ⟨(y + 2 * x) % 3, by omega⟩
  | 2 => ⟨(y + x) % 3, by omega⟩
  | _ => ⟨x, by omega⟩

/-- Canonical 36-row three-matching block with singleton peg `0`, matching pegs `1, 2, 3`,
and affine-line triple peg `4`. -/
def block3 : Board 5 block3Orders 36 := fun r p =>
  match p with
  | ⟨0, _⟩ => ⟨r.val, by change r.val < 36; exact r.isLt⟩
  | ⟨1, _⟩ => ⟨2 * (rowTet r).val + (tetMatchBit 0 (rowDir r)).val, by
      change 2 * (rowTet r).val + (tetMatchBit 0 (rowDir r)).val < 18; omega⟩
  | ⟨2, _⟩ => ⟨2 * (rowTet r).val + (tetMatchBit 1 (rowDir r)).val, by
      change 2 * (rowTet r).val + (tetMatchBit 1 (rowDir r)).val < 18; omega⟩
  | ⟨3, _⟩ => ⟨2 * (rowTet r).val + (tetMatchBit 2 (rowDir r)).val, by
      change 2 * (rowTet r).val + (tetMatchBit 2 (rowDir r)).val < 18; omega⟩
  | ⟨4, _⟩ => ⟨3 * (rowDir r).val + (affineIntercept (rowTet r) (rowDir r)).val, by
      change 3 * (rowDir r).val + (affineIntercept (rowTet r) (rowDir r)).val < 12; omega⟩

theorem block3_fullPalette : block3.FullPalette := by
  intro p c
  match p with
  | ⟨0, _⟩ =>
    refine ⟨⟨c.val, c.isLt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.ext rfl⟩⟩
  | ⟨1, _⟩ =>
    have hc : c.val < 18 := c.isLt
    refine ⟨mkRow36 ⟨c.val / 2, by omega⟩ (if c.val % 2 = 0 then 0 else 2),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.ext ?_⟩⟩
    change 2 * (rowTet (mkRow36 ⟨c.val / 2, by omega⟩ (if c.val % 2 = 0 then 0 else 2))).val +
      (tetMatchBit 0 (rowDir (mkRow36 ⟨c.val / 2, by omega⟩ (if c.val % 2 = 0 then 0 else 2)))).val = c.val
    rw [mkRow36_tet, mkRow36_dir]
    split_ifs <;> simp [tetMatchBit] <;> omega
  | ⟨2, _⟩ =>
    have hc : c.val < 18 := c.isLt
    refine ⟨mkRow36 ⟨c.val / 2, by omega⟩ (if c.val % 2 = 0 then 0 else 1),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.ext ?_⟩⟩
    change 2 * (rowTet (mkRow36 ⟨c.val / 2, by omega⟩ (if c.val % 2 = 0 then 0 else 1))).val +
      (tetMatchBit 1 (rowDir (mkRow36 ⟨c.val / 2, by omega⟩ (if c.val % 2 = 0 then 0 else 1)))).val = c.val
    rw [mkRow36_tet, mkRow36_dir]
    split_ifs <;> simp [tetMatchBit] <;> omega
  | ⟨3, _⟩ =>
    have hc : c.val < 18 := c.isLt
    refine ⟨mkRow36 ⟨c.val / 2, by omega⟩ (if c.val % 2 = 0 then 0 else 1),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.ext ?_⟩⟩
    change 2 * (rowTet (mkRow36 ⟨c.val / 2, by omega⟩ (if c.val % 2 = 0 then 0 else 1))).val +
      (tetMatchBit 2 (rowDir (mkRow36 ⟨c.val / 2, by omega⟩ (if c.val % 2 = 0 then 0 else 1)))).val = c.val
    rw [mkRow36_tet, mkRow36_dir]
    split_ifs <;> simp [tetMatchBit] <;> omega
  | ⟨4, _⟩ =>
    have h4 : ∀ c' : Fin 12, ∃ r : Fin 36, (block3 r 4).val = c'.val := by decide
    obtain ⟨r, hr⟩ := h4 c
    exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.ext hr⟩⟩

/-! ## Mod-2 parity exclusion of the affine-line triple peg `4` -/

private def tetSum3 (p : Fin 5) (c : Fin (block3Orders p)) (t : Fin 9) : ℤ :=
  ∑ d : Fin 4, block3.colorInd p c (mkRow36 t d)

private theorem tetSum3_match_even :
    (∀ c : Fin 18, ∀ t : Fin 9, tetSum3 1 c t % 2 = 0) ∧
    (∀ c : Fin 18, ∀ t : Fin 9, tetSum3 2 c t % 2 = 0) ∧
    (∀ c : Fin 18, ∀ t : Fin 9, tetSum3 3 c t % 2 = 0) := by
  decide

private theorem tetSum3_peg4_single :
    ∀ c : Fin 12, (Finset.univ.filter (fun t : Fin 9 => tetSum3 4 c t % 2 ≠ 0)).card = 3 := by
  decide

private theorem tetSum3_peg4_diff :
    ∀ c₁ c₂ : Fin 12, c₁ ≠ c₂ →
      4 ≤ (Finset.univ.filter (fun t : Fin 9 => (tetSum3 4 c₁ t - tetSum3 4 c₂ t) % 2 ≠ 0)).card := by
  decide

private theorem sum_attach_eq_sum_dite {α β : Type*} [Fintype α] [DecidableEq α]
    [AddCommMonoid β] (S : Finset α) (f : ∀ a : α, a ∈ S → β) :
    (∑ a ∈ S.attach, f a.1 a.2) = ∑ a : α, if h : a ∈ S then f a h else 0 := by
  classical
  symm
  rw [← Finset.sum_filter_of_ne (p := fun a => a ∈ S)]
  · have hflt : Finset.univ.filter (fun a : α => a ∈ S) = S := by ext a; simp
    rw [hflt]
    refine Finset.sum_bij (fun a ha => ⟨a, ha⟩) (fun _ _ => Finset.mem_attach _ _) ?_ ?_ ?_
    · intro a₁ _ a₂ _ h; exact congrArg Subtype.val h
    · intro x _; exact ⟨x.1, x.2, rfl⟩
    · intro a ha; simp [ha]
  · intro a _ hne
    by_contra hnot
    exact hne (by simp [hnot])

private theorem tetSum3_peg0 (c : Fin (block3Orders 0)) (t : Fin 9) :
    tetSum3 0 c t = if t = rowTet c then 1 else 0 := by
  unfold tetSum3 Board.colorInd
  have hblock : ∀ d : Fin 4,
      (block3 (mkRow36 t d) 0 = c) ↔ (t = rowTet c ∧ d = rowDir c) := by
    intro d
    constructor
    · intro h
      have hrow : mkRow36 t d = c := Fin.ext (congrArg Fin.val h)
      rw [← hrow, mkRow36_tet, mkRow36_dir]
      exact ⟨rfl, rfl⟩
    · rintro ⟨rfl, rfl⟩
      apply Fin.ext
      change (mkRow36 (rowTet c) (rowDir c)).val = c.val
      simp [mkRow36, rowTet, rowDir]; omega
  by_cases ht : t = rowTet c
  · subst ht
    simp only [↓reduceIte]
    rw [Finset.sum_eq_single (rowDir c)]
    · simp only [(hblock (rowDir c)).mpr ⟨rfl, rfl⟩, ↓reduceIte]
    · intro d _ hd
      have hne : ¬ (block3 (mkRow36 (rowTet c) d) 0 = c) := fun h => hd ((hblock d).mp h).2
      simp only [hne, ↓reduceIte]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  · simp only [ht, ↓reduceIte]
    refine Finset.sum_eq_zero ?_
    intro d _
    have hne : ¬ (block3 (mkRow36 t d) 0 = c) := fun h => ht ((hblock d).mp h).1
    simp only [hne, ↓reduceIte]

private theorem block3_no_peg4 {M N : Finset (Fin 5)}
    (f : ∀ p : Fin 5, p ∈ M → Fin (block3Orders p))
    (g : ∀ p : Fin 5, p ∈ N → Fin (block3Orders p))
    (hdiff : ∀ p (hpM : p ∈ M) (hpN : p ∈ N), f p hpM ≠ g p hpN)
    (hsum : ∀ r : Fin 36,
      (∑ p ∈ M.attach, block3.colorInd p.1 (f p.1 p.2) r) =
      (∑ p ∈ N.attach, block3.colorInd p.1 (g p.1 p.2) r)) :
    (4 : Fin 5) ∉ M ∧ (4 : Fin 5) ∉ N := by
  have htet : ∀ t : Fin 9,
      (∑ p ∈ M.attach, tetSum3 p.1 (f p.1 p.2) t) =
      (∑ p ∈ N.attach, tetSum3 p.1 (g p.1 p.2) t) := by
    intro t
    calc
      ∑ p ∈ M.attach, tetSum3 p.1 (f p.1 p.2) t
          = ∑ d : Fin 4, ∑ p ∈ M.attach, block3.colorInd p.1 (f p.1 p.2) (mkRow36 t d) :=
            Finset.sum_comm
      _ = ∑ d : Fin 4, ∑ p ∈ N.attach, block3.colorInd p.1 (g p.1 p.2) (mkRow36 t d) :=
            Finset.sum_congr rfl fun d _ => hsum (mkRow36 t d)
      _ = ∑ p ∈ N.attach, tetSum3 p.1 (g p.1 p.2) t := Finset.sum_comm
  -- For each `t`, compute `LHS - RHS` modulo 2; pegs `1, 2, 3` drop out!
  let side0 : Fin 9 → ℤ := fun t =>
    (if h0 : (0 : Fin 5) ∈ M then tetSum3 0 (f 0 h0) t else 0) -
    (if h0 : (0 : Fin 5) ∈ N then tetSum3 0 (g 0 h0) t else 0)
  let side4 : Fin 9 → ℤ := fun t =>
    (if h4 : (4 : Fin 5) ∈ M then tetSum3 4 (f 4 h4) t else 0) -
    (if h4 : (4 : Fin 5) ∈ N then tetSum3 4 (g 4 h4) t else 0)
  have hmod2_sum : ∀ (S : Finset (Fin 5)) (fn : ∀ p : Fin 5, p ∈ S → Fin (block3Orders p)) (t : Fin 9),
      (∑ p ∈ S.attach, tetSum3 p.1 (fn p.1 p.2) t) % 2 =
        ((if h0 : (0 : Fin 5) ∈ S then tetSum3 0 (fn 0 h0) t else 0) +
         (if h4 : (4 : Fin 5) ∈ S then tetSum3 4 (fn 4 h4) t else 0)) % 2 := by
    intro S fn t
    rw [sum_attach_eq_sum_dite S (fun p hp => tetSum3 p (fn p hp) t), Fin.sum_univ_five]
    have hm1 : (if hp : (1 : Fin 5) ∈ S then tetSum3 1 (fn 1 hp) t else 0) % 2 = 0 := by
      split_ifs with hp
      · exact tetSum3_match_even.1 (fn 1 hp) t
      · rfl
    have hm2 : (if hp : (2 : Fin 5) ∈ S then tetSum3 2 (fn 2 hp) t else 0) % 2 = 0 := by
      split_ifs with hp
      · exact tetSum3_match_even.2.1 (fn 2 hp) t
      · rfl
    have hm3 : (if hp : (3 : Fin 5) ∈ S then tetSum3 3 (fn 3 hp) t else 0) % 2 = 0 := by
      split_ifs with hp
      · exact tetSum3_match_even.2.2 (fn 3 hp) t
      · rfl
    omega
  have hpar_eq : ∀ t : Fin 9, side4 t % 2 ≠ 0 ↔ side0 t % 2 ≠ 0 := by
    intro t
    have h1 := congrArg (fun z : ℤ => z % 2) (htet t)
    rw [hmod2_sum M f t, hmod2_sum N g t] at h1
    dsimp [side4, side0]
    omega
  -- `side0` is nonzero on at most 2 tetrahedra.
  have hcard0_le2 : (Finset.univ.filter (fun t : Fin 9 => side0 t % 2 ≠ 0)).card ≤ 2 := by
    let S0 : Finset (Fin 9) :=
      (if h0 : (0 : Fin 5) ∈ M then {rowTet (f 0 h0)} else ∅) ∪
      (if h0 : (0 : Fin 5) ∈ N then {rowTet (g 0 h0)} else ∅)
    have hsub : Finset.univ.filter (fun t : Fin 9 => side0 t % 2 ≠ 0) ⊆ S0 := by
      intro t ht
      have hne : side0 t % 2 ≠ 0 := (Finset.mem_filter.mp ht).2
      dsimp [side0] at hne
      dsimp [S0]
      by_cases hM0 : (0 : Fin 5) ∈ M <;> by_cases hN0 : (0 : Fin 5) ∈ N
      · simp only [hM0, hN0, ↓reduceDIte] at hne
        rw [tetSum3_peg0, tetSum3_peg0] at hne
        simp only [hM0, hN0, ↓reduceDIte, Finset.mem_union, Finset.mem_singleton]
        by_contra hnot
        push Not at hnot
        simp [hnot.1, hnot.2] at hne
      · simp only [hM0, hN0, ↓reduceDIte, sub_zero] at hne
        rw [tetSum3_peg0] at hne
        simp only [hM0, hN0, ↓reduceDIte, Finset.union_empty, Finset.mem_singleton]
        by_contra hnot
        simp [hnot] at hne
      · simp only [hM0, hN0, ↓reduceDIte, zero_sub] at hne
        rw [tetSum3_peg0] at hne
        simp only [hM0, hN0, ↓reduceDIte, Finset.empty_union, Finset.mem_singleton]
        by_contra hnot
        simp [hnot] at hne
      · simp [hM0, hN0] at hne
    have hS0_le2 : S0.card ≤ 2 := by
      dsimp [S0]
      refine le_trans (Finset.card_union_le _ _) ?_
      have h1 : (if h0 : (0 : Fin 5) ∈ M then ({rowTet (f 0 h0)} : Finset (Fin 9)) else ∅).card ≤ 1 := by
        split_ifs <;> simp
      have h2 : (if h0 : (0 : Fin 5) ∈ N then ({rowTet (g 0 h0)} : Finset (Fin 9)) else ∅).card ≤ 1 := by
        split_ifs <;> simp
      omega
    exact le_trans (Finset.card_le_card hsub) hS0_le2
  have hcard_eq :
      (Finset.univ.filter (fun t : Fin 9 => side4 t % 2 ≠ 0)).card =
      (Finset.univ.filter (fun t : Fin 9 => side0 t % 2 ≠ 0)).card := by
    congr 1; ext t; simp [hpar_eq t]
  by_cases hM4 : (4 : Fin 5) ∈ M <;> by_cases hN4 : (4 : Fin 5) ∈ N
  · exfalso
    have h4ge : 4 ≤ (Finset.univ.filter (fun t : Fin 9 => side4 t % 2 ≠ 0)).card := by
      have hne4 : f 4 hM4 ≠ g 4 hN4 := hdiff 4 hM4 hN4
      simpa [side4, hM4, hN4] using tetSum3_peg4_diff (f 4 hM4) (g 4 hN4) hne4
    omega
  · exfalso
    have h3eq : (Finset.univ.filter (fun t : Fin 9 => side4 t % 2 ≠ 0)).card = 3 := by
      simpa [side4, hM4, hN4] using tetSum3_peg4_single (f 4 hM4)
    omega
  · exfalso
    have h3eq : (Finset.univ.filter (fun t : Fin 9 => side4 t % 2 ≠ 0)).card = 3 := by
      have hflt :
          Finset.univ.filter (fun t : Fin 9 => side4 t % 2 ≠ 0) =
            Finset.univ.filter (fun t : Fin 9 => tetSum3 4 (g 4 hN4) t % 2 ≠ 0) := by
        ext t
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, side4, hM4, hN4, ↓reduceDIte,
          zero_sub]
        omega
      rw [hflt]
      exact tetSum3_peg4_single (g 4 hN4)
    omega
  · exact ⟨hM4, hN4⟩

/-! ## Walsh–Hadamard single-tetrahedron signature characterization -/

private def colorTet3 : (p : Fin 5) → p ≠ 4 → Fin (block3Orders p) → Fin 9
  | ⟨0, _⟩, _, c => rowTet c
  | ⟨1, _⟩, _, c => ⟨c.val / 2, by have := c.isLt; change c.val < 18 at this; omega⟩
  | ⟨2, _⟩, _, c => ⟨c.val / 2, by have := c.isLt; change c.val < 18 at this; omega⟩
  | ⟨3, _⟩, _, c => ⟨c.val / 2, by have := c.isLt; change c.val < 18 at this; omega⟩
  | ⟨4, _⟩, h, _ => False.elim (h rfl)

private def colorBit3 : (p : Fin 5) → p ≠ 0 → p ≠ 4 → Fin (block3Orders p) → Fin 2
  | ⟨0, _⟩, h, _, _ => False.elim (h rfl)
  | ⟨1, _⟩, _, _, c => ⟨c.val % 2, by omega⟩
  | ⟨2, _⟩, _, _, c => ⟨c.val % 2, by omega⟩
  | ⟨3, _⟩, _, _, c => ⟨c.val % 2, by omega⟩
  | ⟨4, _⟩, _, h, _ => False.elim (h rfl)

private def chi4 (q : Fin 4) (d : Fin 4) : ℤ :=
  match q.val with
  | 0 => 1
  | 1 => if (tetMatchBit 0 d).val = 0 then 1 else -1
  | 2 => if (tetMatchBit 1 d).val = 0 then 1 else -1
  | _ => if (tetMatchBit 2 d).val = 0 then 1 else -1

private theorem block3_colorInd_of_ne_tet {p : Fin 5} (hp4 : p ≠ 4)
    (c : Fin (block3Orders p)) {t : Fin 9} (ht : colorTet3 p hp4 c ≠ t) (d : Fin 4) :
    block3.colorInd p c (mkRow36 t d) = 0 := by
  unfold Board.colorInd
  have hne : block3 (mkRow36 t d) p ≠ c := by
    intro heq
    apply ht
    match p with
    | ⟨0, _⟩ =>
      have hrow : mkRow36 t d = c := Fin.ext (congrArg Fin.val heq)
      simp [colorTet3, ← hrow, mkRow36_tet]
    | ⟨1, _⟩ =>
      have hv := congrArg Fin.val heq
      simp only [block3, mkRow36_tet, mkRow36_dir] at hv
      apply Fin.ext; simp only [colorTet3]; omega
    | ⟨2, _⟩ =>
      have hv := congrArg Fin.val heq
      simp only [block3, mkRow36_tet, mkRow36_dir] at hv
      apply Fin.ext; simp only [colorTet3]; omega
    | ⟨3, _⟩ =>
      have hv := congrArg Fin.val heq
      simp only [block3, mkRow36_tet, mkRow36_dir] at hv
      apply Fin.ext; simp only [colorTet3]; omega
    | ⟨4, _⟩ => exact False.elim (hp4 rfl)
  simp [hne]

private theorem block3_walsh_match :
    (∀ (b : Fin 2) (q : Fin 4),
      (∑ d : Fin 4, (if tetMatchBit 0 d = b then (1 : ℤ) else 0) * chi4 q d) =
        if q = 0 then 2 else if q.val = 1 then (if b = 0 then 2 else -2) else 0) ∧
    (∀ (b : Fin 2) (q : Fin 4),
      (∑ d : Fin 4, (if tetMatchBit 1 d = b then (1 : ℤ) else 0) * chi4 q d) =
        if q = 0 then 2 else if q.val = 2 then (if b = 0 then 2 else -2) else 0) ∧
    (∀ (b : Fin 2) (q : Fin 4),
      (∑ d : Fin 4, (if tetMatchBit 2 d = b then (1 : ℤ) else 0) * chi4 q d) =
        if q = 0 then 2 else if q.val = 3 then (if b = 0 then 2 else -2) else 0) := by
  decide

private theorem block3_colorInd_eq_match {p : Fin 5} (hp0 : p ≠ 0) (hp4 : p ≠ 4)
    (c : Fin (block3Orders p)) {t : Fin 9} (ht : colorTet3 p hp4 c = t) (d : Fin 4) :
    block3.colorInd p c (mkRow36 t d) =
      if tetMatchBit ⟨p.val - 1, by omega⟩ d = colorBit3 p hp0 hp4 c then 1 else 0 := by
  unfold Board.colorInd
  match p with
  | ⟨0, _⟩ => exact False.elim (hp0 rfl)
  | ⟨1, _⟩ =>
    have hc : c.val < 18 := c.isLt
    have ht' : c.val / 2 = t.val := by
      have := congrArg Fin.val ht; simpa [colorTet3] using this
    have hiff : block3 (mkRow36 t d) 1 = c ↔ tetMatchBit 0 d = colorBit3 1 hp0 hp4 c := by
      constructor <;> intro h <;> apply Fin.ext
      · have hv := congrArg Fin.val h
        simp only [block3, mkRow36_tet, mkRow36_dir] at hv
        change (tetMatchBit 0 d).val = c.val % 2; omega
      · have hv := congrArg Fin.val h
        change (tetMatchBit 0 d).val = c.val % 2 at hv
        simp only [block3, mkRow36_tet, mkRow36_dir]; omega
    simp [hiff]
  | ⟨2, _⟩ =>
    have hc : c.val < 18 := c.isLt
    have ht' : c.val / 2 = t.val := by
      have := congrArg Fin.val ht; simpa [colorTet3] using this
    have hiff : block3 (mkRow36 t d) 2 = c ↔ tetMatchBit 1 d = colorBit3 2 hp0 hp4 c := by
      constructor <;> intro h <;> apply Fin.ext
      · have hv := congrArg Fin.val h
        simp only [block3, mkRow36_tet, mkRow36_dir] at hv
        change (tetMatchBit 1 d).val = c.val % 2; omega
      · have hv := congrArg Fin.val h
        change (tetMatchBit 1 d).val = c.val % 2 at hv
        simp only [block3, mkRow36_tet, mkRow36_dir]; omega
    simp [hiff]
  | ⟨3, _⟩ =>
    have hc : c.val < 18 := c.isLt
    have ht' : c.val / 2 = t.val := by
      have := congrArg Fin.val ht; simpa [colorTet3] using this
    have hiff : block3 (mkRow36 t d) 3 = c ↔ tetMatchBit 2 d = colorBit3 3 hp0 hp4 c := by
      constructor <;> intro h <;> apply Fin.ext
      · have hv := congrArg Fin.val h
        simp only [block3, mkRow36_tet, mkRow36_dir] at hv
        change (tetMatchBit 2 d).val = c.val % 2; omega
      · have hv := congrArg Fin.val h
        change (tetMatchBit 2 d).val = c.val % 2 at hv
        simp only [block3, mkRow36_tet, mkRow36_dir]; omega
    simp [hiff]
  | ⟨4, _⟩ => exact False.elim (hp4 rfl)

private theorem block3_colorInd_eq_peg0 (c : Fin 36) {t : Fin 9} (ht : rowTet c = t) (d : Fin 4) :
    block3.colorInd 0 c (mkRow36 t d) = if d = rowDir c then 1 else 0 := by
  unfold Board.colorInd
  have hiff : block3 (mkRow36 t d) 0 = c ↔ d = rowDir c := by
    constructor
    · intro h
      have hrow : mkRow36 t d = c := Fin.ext (congrArg Fin.val h)
      rw [← hrow, mkRow36_dir]
    · intro hd
      subst hd; subst ht
      apply Fin.ext
      change (mkRow36 (rowTet c) (rowDir c)).val = c.val
      rw [mkRow36_rowTet_rowDir]
  simp [hiff]

private theorem chi4_diff_pattern :
    ∀ d₁ d₂ : Fin 4, d₁ ≠ d₂ →
      (chi4 1 d₁ - chi4 1 d₂ = 0 ∧ (chi4 2 d₁ - chi4 2 d₂ = 2 ∨ chi4 2 d₁ - chi4 2 d₂ = -2) ∧
        (chi4 3 d₁ - chi4 3 d₂ = 2 ∨ chi4 3 d₁ - chi4 3 d₂ = -2)) ∨
      (chi4 2 d₁ - chi4 2 d₂ = 0 ∧ (chi4 1 d₁ - chi4 1 d₂ = 2 ∨ chi4 1 d₁ - chi4 1 d₂ = -2) ∧
        (chi4 3 d₁ - chi4 3 d₂ = 2 ∨ chi4 3 d₁ - chi4 3 d₂ = -2)) ∨
      (chi4 3 d₁ - chi4 3 d₂ = 0 ∧ (chi4 1 d₁ - chi4 1 d₂ = 2 ∨ chi4 1 d₁ - chi4 1 d₂ = -2) ∧
        (chi4 2 d₁ - chi4 2 d₂ = 2 ∨ chi4 2 d₁ - chi4 2 d₂ = -2)) := by
  decide

/-- Every partial relation of `block3` has signature `({0, p}, {0, r})` with `p, r ∈ {1, 2, 3}`, `p ≠ r`. -/
theorem block3_signatureSet : block3.SignatureSet ⊆ TransferSet 0 {1, 2, 3} := by
  classical
  rintro ⟨M, N⟩ ⟨f, g, hne, hdiff, hsum⟩
  obtain ⟨hM4, hN4⟩ := block3_no_peg4 f g hdiff hsum
  -- Define per-tetrahedron active masks `Mt` and `Nt`.
  let tetOfM : ∀ p : Fin 5, p ∈ M → Fin 9 := fun p hp =>
    colorTet3 p (fun h => hM4 (h ▸ hp)) (f p hp)
  let tetOfN : ∀ p : Fin 5, p ∈ N → Fin 9 := fun p hp =>
    colorTet3 p (fun h => hN4 (h ▸ hp)) (g p hp)
  let Mt : Fin 9 → Finset (Fin 5) := fun t =>
    Finset.univ.filter (fun p => ∃ hp : p ∈ M, tetOfM p hp = t)
  let Nt : Fin 9 → Finset (Fin 5) := fun t =>
    Finset.univ.filter (fun p => ∃ hp : p ∈ N, tetOfN p hp = t)
  -- For a fixed tetrahedron `t`, take inner products with `chi4 q` (`q : Fin 4`).
  have htet_class : ∀ t : Fin 9, (Mt t).Nonempty ∨ (Nt t).Nonempty →
      (0 : Fin 5) ∈ Mt t ∧ (0 : Fin 5) ∈ Nt t ∧
      ∃ p ∈ ({1, 2, 3} : Finset (Fin 5)), ∃ r ∈ ({1, 2, 3} : Finset (Fin 5)),
        p ≠ r ∧ Mt t = {0, p} ∧ Nt t = {0, r} := by
    intro t hact
    -- Compute Walsh dot product of `LHS - RHS` on tetrahedron `t` with `chi4 q`.
    let wPeg : Fin 5 → Fin 4 → ℤ := fun p q =>
      (if hp : p ∈ Mt t then
        ∑ d : Fin 4, block3.colorInd p (f p ((Finset.mem_filter.mp hp).2.choose)) (mkRow36 t d) * chi4 q d
       else 0) -
      (if hp : p ∈ Nt t then
        ∑ d : Fin 4, block3.colorInd p (g p ((Finset.mem_filter.mp hp).2.choose)) (mkRow36 t d) * chi4 q d
       else 0)
    have hwalsh_zero : ∀ q : Fin 4, ∑ p : Fin 5, wPeg p q = 0 := by
      intro q
      have hEq :
          (∑ d : Fin 4, (∑ p ∈ M.attach, block3.colorInd p.1 (f p.1 p.2) (mkRow36 t d)) * chi4 q d) =
          (∑ d : Fin 4, (∑ p ∈ N.attach, block3.colorInd p.1 (g p.1 p.2) (mkRow36 t d)) * chi4 q d) :=
        Finset.sum_congr rfl fun d _ => by rw [hsum (mkRow36 t d)]
      have hside : ∀ (S : Finset (Fin 5)) (fn : ∀ p : Fin 5, p ∈ S → Fin (block3Orders p))
          (hS4 : (4 : Fin 5) ∉ S),
          (∑ d : Fin 4, (∑ p ∈ S.attach, block3.colorInd p.1 (fn p.1 p.2) (mkRow36 t d)) * chi4 q d) =
          ∑ p : Fin 5,
            if hp : p ∈ Finset.univ.filter (fun p => ∃ hpS : p ∈ S, colorTet3 p (fun h => hS4 (h ▸ hpS)) (fn p hpS) = t) then
              ∑ d : Fin 4, block3.colorInd p (fn p ((Finset.mem_filter.mp hp).2.choose)) (mkRow36 t d) * chi4 q d
            else 0 := by
        intro S fn hS4
        calc
          ∑ d : Fin 4, (∑ p ∈ S.attach, block3.colorInd p.1 (fn p.1 p.2) (mkRow36 t d)) * chi4 q d
              = ∑ d : Fin 4, ∑ p ∈ S.attach, block3.colorInd p.1 (fn p.1 p.2) (mkRow36 t d) * chi4 q d :=
                Finset.sum_congr rfl fun d _ => Finset.sum_mul ..
          _ = ∑ p ∈ S.attach, ∑ d : Fin 4, block3.colorInd p.1 (fn p.1 p.2) (mkRow36 t d) * chi4 q d :=
                Finset.sum_comm
          _ = ∑ p : Fin 5, if hpS : p ∈ S then
                ∑ d : Fin 4, block3.colorInd p (fn p hpS) (mkRow36 t d) * chi4 q d else 0 :=
                sum_attach_eq_sum_dite S (fun p hpS => ∑ d : Fin 4, block3.colorInd p (fn p hpS) (mkRow36 t d) * chi4 q d)
          _ = _ := by
                refine Finset.sum_congr rfl ?_
                intro p _
                by_cases hpS : p ∈ S
                · by_cases ht' : colorTet3 p (fun h => hS4 (h ▸ hpS)) (fn p hpS) = t
                  · have hmem : p ∈ Finset.univ.filter (fun p => ∃ hpS : p ∈ S, colorTet3 p (fun h => hS4 (h ▸ hpS)) (fn p hpS) = t) :=
                      Finset.mem_filter.mpr ⟨Finset.mem_univ p, hpS, ht'⟩
                    simp [hpS, hmem]
                  · have hnmem : p ∉ Finset.univ.filter (fun p => ∃ hpS : p ∈ S, colorTet3 p (fun h => hS4 (h ▸ hpS)) (fn p hpS) = t) := by
                      simp [hpS, ht']
                    simp only [hpS, hnmem, ↓reduceDIte]
                    refine Finset.sum_eq_zero fun d _ => ?_
                    rw [block3_colorInd_of_ne_tet (fun h => hS4 (h ▸ hpS)) (fn p hpS) ht' d, zero_mul]
                · have hnmem : p ∉ Finset.univ.filter (fun p => ∃ hpS : p ∈ S, colorTet3 p (fun h => hS4 (h ▸ hpS)) (fn p hpS) = t) := by
                    simp [hpS]
                  simp [hpS, hnmem]
      rw [hside M f hM4, hside N g hN4] at hEq
      have hsub : (∑ p : Fin 5, wPeg p q) =
          (∑ p : Fin 5, if hp : p ∈ Mt t then ∑ d : Fin 4, block3.colorInd p (f p ((Finset.mem_filter.mp hp).2.choose)) (mkRow36 t d) * chi4 q d else 0) -
          (∑ p : Fin 5, if hp : p ∈ Nt t then ∑ d : Fin 4, block3.colorInd p (g p ((Finset.mem_filter.mp hp).2.choose)) (mkRow36 t d) * chi4 q d else 0) :=
        Finset.sum_sub_distrib _ _
      rw [hsub]
      exact sub_eq_zero.mpr hEq
    -- Peg 4 is absent from `Mt t` and `Nt t`.
    have hw4 : ∀ q : Fin 4, wPeg 4 q = 0 := by
      intro q
      have h4m : (4 : Fin 5) ∉ Mt t := by simp [Mt, hM4]
      have h4n : (4 : Fin 5) ∉ Nt t := by simp [Nt, hN4]
      simp [wPeg, h4m, h4n]
    -- Compute `wPeg p q` explicitly for matching pegs `p ∈ {1, 2, 3}`.
    have hwMatch : ∀ (p : Fin 5) (hp0 : p ≠ 0) (hp4 : p ≠ 4) (q : Fin 4),
        (q = 0 → wPeg p 0 = (if p ∈ Mt t then (2 : ℤ) else 0) - (if p ∈ Nt t then 2 else 0)) ∧
        (q.val ≠ 0 → q.val ≠ p.val → wPeg p q = 0) ∧
        (q.val = p.val →
          ((p ∉ Mt t ∧ p ∉ Nt t → wPeg p q = 0) ∧
           (p ∈ Mt t ∧ p ∉ Nt t → wPeg p q = 2 ∨ wPeg p q = -2) ∧
           (p ∉ Mt t ∧ p ∈ Nt t → wPeg p q = 2 ∨ wPeg p q = -2) ∧
           (p ∈ Mt t ∧ p ∈ Nt t → wPeg p q = 4 ∨ wPeg p q = -4))) := by
      intro p hp0 hp4 q
      have htermM : ∀ hp : p ∈ Mt t,
          (∑ d : Fin 4, block3.colorInd p (f p ((Finset.mem_filter.mp hp).2.choose)) (mkRow36 t d) * chi4 q d) =
            if q = 0 then 2 else if q.val = p.val then
              (if colorBit3 p hp0 hp4 (f p ((Finset.mem_filter.mp hp).2.choose)) = 0 then 2 else -2)
            else 0 := by
        intro hp
        have ht' := (Finset.mem_filter.mp hp).2.choose_spec
        have hrew : ∀ d : Fin 4,
            block3.colorInd p (f p ((Finset.mem_filter.mp hp).2.choose)) (mkRow36 t d) =
              if tetMatchBit ⟨p.val - 1, by omega⟩ d = colorBit3 p hp0 hp4 (f p ((Finset.mem_filter.mp hp).2.choose))
              then 1 else 0 := fun d => block3_colorInd_eq_match hp0 hp4 _ ht' d
        simp_rw [hrew]
        fin_cases p
        · exact False.elim (hp0 rfl)
        · exact block3_walsh_match.1 _ q
        · exact block3_walsh_match.2.1 _ q
        · exact block3_walsh_match.2.2 _ q
        · exact False.elim (hp4 rfl)
      have htermN : ∀ hp : p ∈ Nt t,
          (∑ d : Fin 4, block3.colorInd p (g p ((Finset.mem_filter.mp hp).2.choose)) (mkRow36 t d) * chi4 q d) =
            if q = 0 then 2 else if q.val = p.val then
              (if colorBit3 p hp0 hp4 (g p ((Finset.mem_filter.mp hp).2.choose)) = 0 then 2 else -2)
            else 0 := by
        intro hp
        have ht' := (Finset.mem_filter.mp hp).2.choose_spec
        have hrew : ∀ d : Fin 4,
            block3.colorInd p (g p ((Finset.mem_filter.mp hp).2.choose)) (mkRow36 t d) =
              if tetMatchBit ⟨p.val - 1, by omega⟩ d = colorBit3 p hp0 hp4 (g p ((Finset.mem_filter.mp hp).2.choose))
              then 1 else 0 := fun d => block3_colorInd_eq_match hp0 hp4 _ ht' d
        simp_rw [hrew]
        fin_cases p
        · exact False.elim (hp0 rfl)
        · exact block3_walsh_match.1 _ q
        · exact block3_walsh_match.2.1 _ q
        · exact block3_walsh_match.2.2 _ q
        · exact False.elim (hp4 rfl)
      -- When `p ∈ Mt t ∩ Nt t`, the two matching bits must be distinct (since `f p ≠ g p` and same tetrahedron `t`).
      have hbit_ne : ∀ (hpm : p ∈ Mt t) (hpn : p ∈ Nt t),
          colorBit3 p hp0 hp4 (f p ((Finset.mem_filter.mp hpm).2.choose)) ≠
            colorBit3 p hp0 hp4 (g p ((Finset.mem_filter.mp hpn).2.choose)) := by
        intro hpm hpn hbeq
        have htm := (Finset.mem_filter.mp hpm).2.choose_spec
        have htn := (Finset.mem_filter.mp hpn).2.choose_spec
        have htet_eq : colorTet3 p (fun h => hM4 (h ▸ (Finset.mem_filter.mp hpm).2.choose))
            (f p ((Finset.mem_filter.mp hpm).2.choose)) =
          colorTet3 p (fun h => hN4 (h ▸ (Finset.mem_filter.mp hpn).2.choose))
            (g p ((Finset.mem_filter.mp hpn).2.choose)) := htm.trans htn.symm
        have hfg_val : ∀ (a b : Fin (block3Orders p)),
            colorTet3 p hp4 a = colorTet3 p hp4 b →
            colorBit3 p hp0 hp4 a = colorBit3 p hp0 hp4 b → a = b := by
          intro a b ht_ab hb_ab
          fin_cases p
          · exact False.elim (hp0 rfl)
          · apply Fin.ext
            have h1 : a.val / 2 = b.val / 2 := by
              have := congrArg Fin.val ht_ab; simpa [colorTet3] using this
            have h2 : a.val % 2 = b.val % 2 := by
              have := congrArg Fin.val hb_ab; simpa [colorBit3] using this
            omega
          · apply Fin.ext
            have h1 : a.val / 2 = b.val / 2 := by
              have := congrArg Fin.val ht_ab; simpa [colorTet3] using this
            have h2 : a.val % 2 = b.val % 2 := by
              have := congrArg Fin.val hb_ab; simpa [colorBit3] using this
            omega
          · apply Fin.ext
            have h1 : a.val / 2 = b.val / 2 := by
              have := congrArg Fin.val ht_ab; simpa [colorTet3] using this
            have h2 : a.val % 2 = b.val % 2 := by
              have := congrArg Fin.val hb_ab; simpa [colorBit3] using this
            omega
          · exact False.elim (hp4 rfl)
        exact hdiff p ((Finset.mem_filter.mp hpm).2.choose) ((Finset.mem_filter.mp hpn).2.choose)
          (hfg_val _ _ htet_eq hbeq)
      refine ⟨?_, ?_, ?_⟩
      · rintro rfl
        dsimp [wPeg]
        by_cases hpm : p ∈ Mt t <;> by_cases hpn : p ∈ Nt t
        · simp only [hpm, hpn, ↓reduceDIte, htermM hpm, htermN hpn, ↓reduceIte]
        · simp only [hpm, hpn, ↓reduceDIte, htermM hpm, ↓reduceIte]
        · simp only [hpm, hpn, ↓reduceDIte, htermN hpn, ↓reduceIte]
        · simp only [hpm, hpn, ↓reduceDIte, ↓reduceIte]
      · intro hq0 hqp
        have hq0' : q ≠ 0 := fun h => hq0 (congrArg Fin.val h)
        dsimp [wPeg]
        by_cases hpm : p ∈ Mt t <;> by_cases hpn : p ∈ Nt t
        · simp only [hpm, hpn, ↓reduceDIte, htermM hpm, htermN hpn, hq0', hqp, ↓reduceIte, sub_self]
        · simp only [hpm, hpn, ↓reduceDIte, htermM hpm, hq0', hqp, ↓reduceIte, sub_self]
        · simp only [hpm, hpn, ↓reduceDIte, htermN hpn, hq0', hqp, ↓reduceIte, sub_self]
        · simp only [hpm, hpn, ↓reduceDIte, sub_self]
      · intro hqp
        have hq0' : q ≠ 0 := by
          intro h; subst h; exact hp0 (Fin.ext hqp.symm)
        refine ⟨?_, ?_, ?_, ?_⟩
        · rintro ⟨hpm, hpn⟩; simp [wPeg, hpm, hpn]
        · rintro ⟨hpm, hpn⟩
          dsimp [wPeg]; simp only [hpm, hpn, ↓reduceDIte, htermM hpm, hq0', hqp, ↓reduceIte, sub_zero]
          split_ifs <;> simp
        · rintro ⟨hpm, hpn⟩
          dsimp [wPeg]; simp only [hpm, hpn, ↓reduceDIte, htermN hpn, hq0', hqp, ↓reduceIte, zero_sub]
          split_ifs <;> simp
        · rintro ⟨hpm, hpn⟩
          dsimp [wPeg]; simp only [hpm, hpn, ↓reduceDIte, htermM hpm, htermN hpn, hq0', hqp, ↓reduceIte]
          have hne := hbit_ne hpm hpn
          generalize hb1 : colorBit3 p hp0 hp4 (f p ((Finset.mem_filter.mp hpm).2.choose)) = b1 at hne ⊢
          generalize hb2 : colorBit3 p hp0 hp4 (g p ((Finset.mem_filter.mp hpn).2.choose)) = b2 at hne ⊢
          fin_cases b1 <;> fin_cases b2
          · exact False.elim (hne rfl)
          · left; decide
          · right; decide
          · exact False.elim (hne rfl)
    -- Compute `wPeg 0 q`.
    have hw0_eq : ∀ q : Fin 4,
        wPeg 0 q =
          (if hp : (0 : Fin 5) ∈ Mt t then chi4 q (rowDir (f 0 ((Finset.mem_filter.mp hp).2.choose))) else 0) -
          (if hp : (0 : Fin 5) ∈ Nt t then chi4 q (rowDir (g 0 ((Finset.mem_filter.mp hp).2.choose))) else 0) := by
      intro q
      dsimp [wPeg]
      congr 1
      · by_cases hp : (0 : Fin 5) ∈ Mt t
        · simp only [hp, ↓reduceDIte]
          have ht' : rowTet (f 0 ((Finset.mem_filter.mp hp).2.choose)) = t :=
            (Finset.mem_filter.mp hp).2.choose_spec
          simp_rw [block3_colorInd_eq_peg0 _ ht']
          rw [Finset.sum_eq_single (rowDir (f 0 ((Finset.mem_filter.mp hp).2.choose)))]
          · simp
          · intro d _ hd; simp [hd]
          · intro h; exact False.elim (h (Finset.mem_univ _))
        · simp only [hp, ↓reduceDIte]
      · by_cases hp : (0 : Fin 5) ∈ Nt t
        · simp only [hp, ↓reduceDIte]
          have ht' : rowTet (g 0 ((Finset.mem_filter.mp hp).2.choose)) = t :=
            (Finset.mem_filter.mp hp).2.choose_spec
          simp_rw [block3_colorInd_eq_peg0 _ ht']
          rw [Finset.sum_eq_single (rowDir (g 0 ((Finset.mem_filter.mp hp).2.choose)))]
          · simp
          · intro d _ hd; simp [hd]
          · intro h; exact False.elim (h (Finset.mem_univ _))
        · simp only [hp, ↓reduceDIte]
    -- From `q = 0`: `wPeg 0 0` is even, so `0 ∈ Mt t ↔ 0 ∈ Nt t`.
    have h0_iff : (0 : Fin 5) ∈ Mt t ↔ (0 : Fin 5) ∈ Nt t := by
      have hz0 := hwalsh_zero 0
      rw [Fin.sum_univ_five, hw4 0, hw0_eq 0,
        (hwMatch 1 (by decide) (by decide) 0).1 rfl,
        (hwMatch 2 (by decide) (by decide) 0).1 rfl,
        (hwMatch 3 (by decide) (by decide) 0).1 rfl] at hz0
      simp only [chi4] at hz0
      by_cases hm0 : (0 : Fin 5) ∈ Mt t <;> by_cases hn0 : (0 : Fin 5) ∈ Nt t <;>
        simp [hm0, hn0] at hz0 ⊢ <;> omega
    -- From `q = 1, 2, 3`: `wPeg 0 q + wPeg q q = 0`.
    have hq1 : wPeg 0 1 + wPeg 1 1 = 0 := by
      have hz := hwalsh_zero 1
      rw [Fin.sum_univ_five, hw4 1,
        (hwMatch 2 (by decide) (by decide) 1).2.1 (by decide) (by decide),
        (hwMatch 3 (by decide) (by decide) 1).2.1 (by decide) (by decide)] at hz
      omega
    have hq2 : wPeg 0 2 + wPeg 2 2 = 0 := by
      have hz := hwalsh_zero 2
      rw [Fin.sum_univ_five, hw4 2,
        (hwMatch 1 (by decide) (by decide) 2).2.1 (by decide) (by decide),
        (hwMatch 3 (by decide) (by decide) 2).2.1 (by decide) (by decide)] at hz
      omega
    have hq3 : wPeg 0 3 + wPeg 3 3 = 0 := by
      have hz := hwalsh_zero 3
      rw [Fin.sum_univ_five, hw4 3,
        (hwMatch 1 (by decide) (by decide) 3).2.1 (by decide) (by decide),
        (hwMatch 2 (by decide) (by decide) 3).2.1 (by decide) (by decide)] at hz
      omega
    -- Show `0 ∈ Mt t` and `0 ∈ Nt t` (otherwise `wPeg 0 q = 0` forces `Mt t = Nt t = ∅`).
    have h0M : (0 : Fin 5) ∈ Mt t := by
      by_contra h0notM
      have h0notN : (0 : Fin 5) ∉ Nt t := fun h => h0notM (h0_iff.mpr h)
      have hw0z : ∀ q : Fin 4, wPeg 0 q = 0 := fun q => by simp [hw0_eq q, h0notM, h0notN]
      have hnot_match : ∀ (p : Fin 5) (hp0 : p ≠ 0) (hp4 : p ≠ 4) (q : Fin 4),
          q.val = p.val → wPeg p q = 0 → p ∉ Mt t ∧ p ∉ Nt t := by
        intro p hp0 hp4 q hqp hwz
        have hm := (hwMatch p hp0 hp4 q).2.2 hqp
        by_cases hpm : p ∈ Mt t <;> by_cases hpn : p ∈ Nt t
        · rcases hm.2.2.2 ⟨hpm, hpn⟩ with h | h <;> omega
        · rcases hm.2.1 ⟨hpm, hpn⟩ with h | h <;> omega
        · rcases hm.2.2.1 ⟨hpm, hpn⟩ with h | h <;> omega
        · exact ⟨hpm, hpn⟩
      have h1not := hnot_match 1 (by decide) (by decide) 1 rfl (by rw [hw0z 1] at hq1; omega)
      have h2not := hnot_match 2 (by decide) (by decide) 2 rfl (by rw [hw0z 2] at hq2; omega)
      have h3not := hnot_match 3 (by decide) (by decide) 3 rfl (by rw [hw0z 3] at hq3; omega)
      have h4m : (4 : Fin 5) ∉ Mt t := by simp [Mt, hM4]
      have h4n : (4 : Fin 5) ∉ Nt t := by simp [Nt, hN4]
      rcases hact with ⟨p, hp⟩ | ⟨p, hp⟩
      · fin_cases p
        · exact h0notM hp
        · exact h1not.1 hp
        · exact h2not.1 hp
        · exact h3not.1 hp
        · exact h4m hp
      · fin_cases p
        · exact h0notN hp
        · exact h1not.2 hp
        · exact h2not.2 hp
        · exact h3not.2 hp
        · exact h4n hp
    have h0N : (0 : Fin 5) ∈ Nt t := h0_iff.mp h0M
    -- Now `d₁ = rowDir (f 0 _)` and `d₂ = rowDir (g 0 _)` are distinct in `Fin 4`.
    set d₁ := rowDir (f 0 ((Finset.mem_filter.mp h0M).2.choose))
    set d₂ := rowDir (g 0 ((Finset.mem_filter.mp h0N).2.choose))
    have hd_ne : d₁ ≠ d₂ := by
      intro hdeq
      have ht1 : rowTet (f 0 ((Finset.mem_filter.mp h0M).2.choose)) = t :=
        (Finset.mem_filter.mp h0M).2.choose_spec
      have ht2 : rowTet (g 0 ((Finset.mem_filter.mp h0N).2.choose)) = t :=
        (Finset.mem_filter.mp h0N).2.choose_spec
      apply hdiff 0 ((Finset.mem_filter.mp h0M).2.choose) ((Finset.mem_filter.mp h0N).2.choose)
      have hval : (f 0 ((Finset.mem_filter.mp h0M).2.choose)).val =
          (g 0 ((Finset.mem_filter.mp h0N).2.choose)).val := by
        have h1 := congrArg Fin.val (mkRow36_rowTet_rowDir (f 0 ((Finset.mem_filter.mp h0M).2.choose)))
        have h2 := congrArg Fin.val (mkRow36_rowTet_rowDir (g 0 ((Finset.mem_filter.mp h0N).2.choose)))
        rw [ht1] at h1
        rw [ht2] at h2
        rw [← h1, ← h2]
        exact congrArg (fun d : Fin 4 => (mkRow36 t d).val) hdeq
      exact Fin.ext hval
    -- Translate `wPeg 0 q = chi4 q d₁ - chi4 q d₂` and deduce membership of `1, 2, 3` in `Mt t, Nt t`.
    have hw0_diff : ∀ q : Fin 4, wPeg 0 q = chi4 q d₁ - chi4 q d₂ := fun q => by
      simp [hw0_eq q, h0M, h0N, d₁, d₂]
    have hcase0 : ∀ (p : Fin 5) (hp0 : p ≠ 0) (hp4 : p ≠ 4) (q : Fin 4),
        q.val = p.val → wPeg p q = 0 → p ∉ Mt t ∧ p ∉ Nt t := by
      intro p hp0 hp4 q hqp hwz
      have hm := (hwMatch p hp0 hp4 q).2.2 hqp
      by_cases hpm : p ∈ Mt t <;> by_cases hpn : p ∈ Nt t
      · rcases hm.2.2.2 ⟨hpm, hpn⟩ with h | h <;> omega
      · rcases hm.2.1 ⟨hpm, hpn⟩ with h | h <;> omega
      · rcases hm.2.2.1 ⟨hpm, hpn⟩ with h | h <;> omega
      · exact ⟨hpm, hpn⟩
    have hcase2 : ∀ (p : Fin 5) (hp0 : p ≠ 0) (hp4 : p ≠ 4) (q : Fin 4),
        q.val = p.val → (wPeg p q = 2 ∨ wPeg p q = -2) →
        (p ∈ Mt t ∧ p ∉ Nt t) ∨ (p ∉ Mt t ∧ p ∈ Nt t) := by
      intro p hp0 hp4 q hqp hw2
      have hm := (hwMatch p hp0 hp4 q).2.2 hqp
      by_cases hpm : p ∈ Mt t <;> by_cases hpn : p ∈ Nt t
      · rcases hm.2.2.2 ⟨hpm, hpn⟩ with h | h <;> rcases hw2 with h2 | h2 <;> omega
      · exact Or.inl ⟨hpm, hpn⟩
      · exact Or.inr ⟨hpm, hpn⟩
      · have h0 := hm.1 ⟨hpm, hpn⟩; rcases hw2 with h2 | h2 <;> omega
    -- From `q = 0`: `∑_{p ∈ {1,2,3}} (1_{p ∈ Mt t} - 1_{p ∈ Nt t}) = 0`.
    have hbal0 :
        ((if (1 : Fin 5) ∈ Mt t then (1 : ℤ) else 0) +
         (if (2 : Fin 5) ∈ Mt t then 1 else 0) +
         (if (3 : Fin 5) ∈ Mt t then 1 else 0)) =
        ((if (1 : Fin 5) ∈ Nt t then (1 : ℤ) else 0) +
         (if (2 : Fin 5) ∈ Nt t then 1 else 0) +
         (if (3 : Fin 5) ∈ Nt t then 1 else 0)) := by
      have hz0 := hwalsh_zero 0
      rw [Fin.sum_univ_five, hw4 0, hw0_diff 0,
        (hwMatch 1 (by decide) (by decide) 0).1 rfl,
        (hwMatch 2 (by decide) (by decide) 0).1 rfl,
        (hwMatch 3 (by decide) (by decide) 0).1 rfl] at hz0
      have hc0 : ∀ x y : Fin 4, chi4 0 x - chi4 0 y = 0 := fun _ _ => rfl
      have h2mul : ∀ p : Fin 5,
          ((if p ∈ Mt t then (2 : ℤ) else 0) - (if p ∈ Nt t then 2 else 0)) =
            2 * ((if p ∈ Mt t then (1 : ℤ) else 0) - (if p ∈ Nt t then 1 else 0)) := fun p => by
        by_cases hm : p ∈ Mt t <;> by_cases hn : p ∈ Nt t <;> simp [hm, hn]
      rw [hc0, h2mul 1, h2mul 2, h2mul 3] at hz0
      omega
    have h4m : (4 : Fin 5) ∉ Mt t := by simp [Mt, hM4]
    have h4n : (4 : Fin 5) ∉ Nt t := by simp [Nt, hN4]
    refine ⟨h0M, h0N, ?_⟩
    -- Use `chi4_diff_pattern d₁ d₂ hd_ne` to get the exact pair `(p, r)`.
    have hmk_eq : ∀ (a b c : Fin 5),
        a ∈ Mt t → a ∉ Nt t → b ∉ Mt t → b ∈ Nt t → c ∉ Mt t → c ∉ Nt t →
        a ≠ 0 → a ≠ 4 → b ≠ 0 → b ≠ 4 → c ≠ 0 → c ≠ 4 → a ≠ b → a ≠ c → b ≠ c →
        Mt t = {0, a} ∧ Nt t = {0, b} := by
      intro a b c haM haN hbM hbN hcM hcN ha0 ha4 hb0 hb4 hc0 hc4 hab hac hbc
      constructor <;> ext x
      · simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro hx
          by_cases hx0 : x = 0
          · exact Or.inl hx0
          · by_cases hxa : x = a
            · exact Or.inr hxa
            · exfalso
              have hcard5 : ({0, 4, a, b, c} : Finset (Fin 5)) = Finset.univ := by
                refine Finset.eq_univ_of_card _ ?_
                have h4_0 : (0 : Fin 5) ≠ 4 := by decide
                have h1 : (0 : Fin 5) ∉ ({4, a, b, c} : Finset (Fin 5)) := by
                  simp [h4_0, ha0.symm, hb0.symm, hc0.symm]
                have h2 : (4 : Fin 5) ∉ ({a, b, c} : Finset (Fin 5)) := by
                  simp [ha4.symm, hb4.symm, hc4.symm]
                have h3 : a ∉ ({b, c} : Finset (Fin 5)) := by simp [hab, hac]
                rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2,
                  Finset.card_insert_of_notMem h3, Finset.card_pair hbc]
                simp
              have hx_in : x ∈ ({0, 4, a, b, c} : Finset (Fin 5)) := hcard5 ▸ Finset.mem_univ x
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx_in
              rcases hx_in with rfl | rfl | rfl | rfl | rfl
              · exact hx0 rfl
              · exact h4m hx
              · exact hxa rfl
              · exact hbM hx
              · exact hcM hx
        · rintro (rfl | rfl)
          · exact h0M
          · exact haM
      · simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro hx
          by_cases hx0 : x = 0
          · exact Or.inl hx0
          · by_cases hxb : x = b
            · exact Or.inr hxb
            · exfalso
              have hcard5 : ({0, 4, a, b, c} : Finset (Fin 5)) = Finset.univ := by
                refine Finset.eq_univ_of_card _ ?_
                have h4_0 : (0 : Fin 5) ≠ 4 := by decide
                have h1 : (0 : Fin 5) ∉ ({4, a, b, c} : Finset (Fin 5)) := by
                  simp [h4_0, ha0.symm, hb0.symm, hc0.symm]
                have h2 : (4 : Fin 5) ∉ ({a, b, c} : Finset (Fin 5)) := by
                  simp [ha4.symm, hb4.symm, hc4.symm]
                have h3 : a ∉ ({b, c} : Finset (Fin 5)) := by simp [hab, hac]
                rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2,
                  Finset.card_insert_of_notMem h3, Finset.card_pair hbc]
                simp
              have hx_in : x ∈ ({0, 4, a, b, c} : Finset (Fin 5)) := hcard5 ▸ Finset.mem_univ x
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx_in
              rcases hx_in with rfl | rfl | rfl | rfl | rfl
              · exact hx0 rfl
              · exact h4n hx
              · exact haN hx
              · exact hxb rfl
              · exact hcN hx
        · rintro (rfl | rfl)
          · exact h0N
          · exact hbN
    rcases chi4_diff_pattern d₁ d₂ hd_ne with
      ⟨h1z, h2pm, h3pm⟩ | ⟨h2z, h1pm, h3pm⟩ | ⟨h3z, h1pm, h2pm⟩
    · have h1 := hcase0 1 (by decide) (by decide) 1 rfl (by rw [hw0_diff 1] at hq1; omega)
      have h2 := hcase2 2 (by decide) (by decide) 2 rfl (by rw [hw0_diff 2] at hq2; rcases h2pm with h | h <;> omega)
      have h3 := hcase2 3 (by decide) (by decide) 3 rfl (by rw [hw0_diff 3] at hq3; rcases h3pm with h | h <;> omega)
      rcases h2 with ⟨h2m, h2n⟩ | ⟨h2m, h2n⟩ <;> rcases h3 with ⟨h3m, h3n⟩ | ⟨h3m, h3n⟩
      · simp [h1.1, h1.2, h2m, h2n, h3m, h3n] at hbal0
      · exact ⟨2, by decide, 3, by decide, by decide,
          hmk_eq 2 3 1 h2m h2n h3m h3n h1.1 h1.2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)⟩
      · exact ⟨3, by decide, 2, by decide, by decide,
          hmk_eq 3 2 1 h3m h3n h2m h2n h1.1 h1.2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)⟩
      · simp [h1.1, h1.2, h2m, h2n, h3m, h3n] at hbal0
    · have h2 := hcase0 2 (by decide) (by decide) 2 rfl (by rw [hw0_diff 2] at hq2; omega)
      have h1 := hcase2 1 (by decide) (by decide) 1 rfl (by rw [hw0_diff 1] at hq1; rcases h1pm with h | h <;> omega)
      have h3 := hcase2 3 (by decide) (by decide) 3 rfl (by rw [hw0_diff 3] at hq3; rcases h3pm with h | h <;> omega)
      rcases h1 with ⟨h1m, h1n⟩ | ⟨h1m, h1n⟩ <;> rcases h3 with ⟨h3m, h3n⟩ | ⟨h3m, h3n⟩
      · simp [h2.1, h2.2, h1m, h1n, h3m, h3n] at hbal0
      · exact ⟨1, by decide, 3, by decide, by decide,
          hmk_eq 1 3 2 h1m h1n h3m h3n h2.1 h2.2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)⟩
      · exact ⟨3, by decide, 1, by decide, by decide,
          hmk_eq 3 1 2 h3m h3n h1m h1n h2.1 h2.2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)⟩
      · simp [h2.1, h2.2, h1m, h1n, h3m, h3n] at hbal0
    · have h3 := hcase0 3 (by decide) (by decide) 3 rfl (by rw [hw0_diff 3] at hq3; omega)
      have h1 := hcase2 1 (by decide) (by decide) 1 rfl (by rw [hw0_diff 1] at hq1; rcases h1pm with h | h <;> omega)
      have h2 := hcase2 2 (by decide) (by decide) 2 rfl (by rw [hw0_diff 2] at hq2; rcases h2pm with h | h <;> omega)
      rcases h1 with ⟨h1m, h1n⟩ | ⟨h1m, h1n⟩ <;> rcases h2 with ⟨h2m, h2n⟩ | ⟨h2m, h2n⟩
      · simp [h3.1, h3.2, h1m, h1n, h2m, h2n] at hbal0
      · exact ⟨1, by decide, 2, by decide, by decide,
          hmk_eq 1 2 3 h1m h1n h2m h2n h3.1 h3.2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)⟩
      · exact ⟨2, by decide, 1, by decide, by decide,
          hmk_eq 2 1 3 h2m h2n h1m h1n h3.1 h3.2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)⟩
      · simp [h3.1, h3.2, h1m, h1n, h2m, h2n] at hbal0
  -- There exists at least one active tetrahedron `t₀`, and it is unique (since every active
  -- tetrahedron contains peg `0` in `Mt t`, which uniquely determines `t = tetOfM 0 _`).
  obtain ⟨t₀, ht₀⟩ : ∃ t₀ : Fin 9, (Mt t₀).Nonempty ∨ (Nt t₀).Nonempty := by
    rcases hne with ⟨p, hp⟩ | ⟨p, hp⟩
    · exact ⟨tetOfM p hp, Or.inl ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, hp, rfl⟩⟩⟩
    · exact ⟨tetOfN p hp, Or.inr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, hp, rfl⟩⟩⟩
  obtain ⟨h0Mt₀, _, p, hp, r, hr, hpr, hMt₀, hNt₀⟩ := htet_class t₀ ht₀
  have huniq : ∀ t : Fin 9, (Mt t).Nonempty ∨ (Nt t).Nonempty → t = t₀ := by
    intro t ht
    obtain ⟨h0Mt, _, _⟩ := htet_class t ht
    have h1 := (Finset.mem_filter.mp h0Mt).2.choose_spec
    have h2 := (Finset.mem_filter.mp h0Mt₀).2.choose_spec
    exact h1.symm.trans h2
  have hM_eq : M = Mt t₀ := by
    ext x
    constructor
    · intro hx
      have ht := huniq (tetOfM x hx) (Or.inl ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx, rfl⟩⟩)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx, ht⟩
    · intro hx
      exact (Finset.mem_filter.mp hx).2.choose
  have hN_eq : N = Nt t₀ := by
    ext x
    constructor
    · intro hx
      have ht := huniq (tetOfN x hx) (Or.inr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx, rfl⟩⟩)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx, ht⟩
    · intro hx
      exact (Finset.mem_filter.mp hx).2.choose
  refine ⟨p, hp, r, hr, hpr, ?_⟩
  rw [hM_eq, hN_eq, hMt₀, hNt₀]

theorem block3_resolves : block3.Resolves :=
  resolves_of_signatureSet_subset block3_signatureSet
    (transferSet_no_diag 0 {1, 2, 3} (by decide))

end Hamming.D5Bounds
