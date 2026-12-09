module

public import Hamming.D4Lower.Tournament
public import Hamming.D4Lower.Signatures

@[expose] public section

namespace Hamming.D4Lower

/-! ## Fast pure-kernel finite universal quantifiers -/

def allBool (f : Bool → Bool) : Bool :=
  f false && f true

theorem allBool_eq_true {f : Bool → Bool} (h : allBool f = true) (b : Bool) :
    f b = true := by
  simp only [allBool, Bool.and_eq_true] at h
  cases b
  · exact h.1
  · exact h.2

def allFin : (n : ℕ) → (Fin n → Bool) → Bool
  | 0, _ => true
  | n + 1, f => f ⟨n, Nat.lt_succ_self n⟩ && allFin n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)

theorem allFin_eq_true {n : ℕ} {f : Fin n → Bool} (h : allFin n f = true) :
    ∀ i : Fin n, f i = true := by
  induction n with
  | zero => intro i; exact i.elim0
  | succ m ih =>
    simp only [allFin, Bool.and_eq_true] at h
    intro i
    by_cases hi : i.val = m
    · have : i = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext hi
      exact this ▸ h.1
    · have hlt : i.val < m := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp i.isLt) hi
      exact ih h.2 ⟨i.val, hlt⟩

/-! ## Peripheral peg helper and 3-bit mask helpers -/

/-- The unique third peripheral peg `6 - p - i` when `p, i ∈ {1, 2, 3}` are distinct,
and `0` otherwise. -/
def thirdPeriph (p i : Fin 4) : Fin 4 :=
  match p.val, i.val with
  | 1, 2 => 3 | 2, 1 => 3
  | 1, 3 => 2 | 3, 1 => 2
  | 2, 3 => 1 | 3, 2 => 1
  | _, _ => 0

theorem thirdPeriph_spec (p i : Fin 4) (hp0 : p ≠ 0) (hi0 : i ≠ 0) (hpi : p ≠ i) :
    thirdPeriph p i ≠ 0 ∧ thirdPeriph p i ≠ p ∧ thirdPeriph p i ≠ i := by
  revert p i hp0 hi0 hpi; decide

theorem thirdPeriph_comm (p i : Fin 4) : thirdPeriph p i = thirdPeriph i p := by
  revert p i; decide

theorem thirdPeriph_eq_of_distinct (p i c : Fin 4)
    (hp0 : p ≠ 0) (hi0 : i ≠ 0) (hc0 : c ≠ 0)
    (hpi : p ≠ i) (hpc : p ≠ c) (hic : i ≠ c) :
    c = thirdPeriph p i := by
  revert p i c hp0 hi0 hc0 hpi hpc hic; decide

/-- Extract bit `k ∈ {0, 1, 2}` (corresponding to peripheral peg `1, 2, 3`) of a 3-bit mask in `Fin 8`. -/
def bitAt (m : Fin 8) (k : Fin 3) : Bool :=
  match k.val with
  | 0 => m.val % 2 == 1
  | 1 => (m.val / 2) % 2 == 1
  | _ => (m.val / 4) % 2 == 1

/-- Two 3-bit masks in `Fin 8` share no set bit (100% kernel-reducible, no bitwise ops). -/
def masksDisjoint (a b : Fin 8) : Bool :=
  !(bitAt a 0 && bitAt b 0) && !(bitAt a 1 && bitAt b 1) && !(bitAt a 2 && bitAt b 2)

theorem masksDisjoint_eq_true_iff (a b : Fin 8) :
    masksDisjoint a b = true ↔ ∀ k : Fin 3, ¬ (bitAt a k = true ∧ bitAt b k = true) := by
  revert a b; decide

/-- Build a 3-bit mask in `Fin 8` from three boolean flags (zero arithmetic overhead in kernel). -/
def mkMask3 (b1 b2 b3 : Bool) : Fin 8 :=
  match b1, b2, b3 with
  | false, false, false => 0 | true, false, false => 1
  | false, true, false => 2  | true, true, false => 3
  | false, false, true => 4  | true, false, true => 5
  | false, true, true => 6   | true, true, true => 7

theorem bitAt_mkMask3 (b1 b2 b3 : Bool) :
    bitAt (mkMask3 b1 b2 b3) 0 = b1 ∧
    bitAt (mkMask3 b1 b2 b3) 1 = b2 ∧
    bitAt (mkMask3 b1 b2 b3) 2 = b3 := by
  cases b1 <;> cases b2 <;> cases b3 <;> decide

/-! ## Integer discharging certificate structure -/

/-- An integer discharging certificate for a source-on-peg-0 tournament. -/
structure Cert where
  owner : Fin 6 → Fin 4
  weight : Fin 4 → ℤ
  bound : ℤ
  scale : ℤ
  spoke : Fin 4 → Fin 4 → Fin 3 → ℤ
  corr : Fin 4 → Fin 4 → ℤ
  alpha : Fin 4 → ℤ
  neutralZero : ℤ
  beta : ℤ
  aAll : ℤ
  aNo0 : ℤ
  maxDefectNum : ℤ
  capTable : Fin 8 → Fin 8 → ℤ

/-- Denominator `d_0 = 6 * scale * bound`. -/
def Cert.denom (c : Cert) : ℤ :=
  6 * c.scale * c.bound

/-- Row score `d(κ) = scale * (∑_p weight p * κ p - 6 * bound)`. -/
def Cert.score (c : Cert) (κ : Fin 4 → ℤ) : ℤ :=
  c.scale * ((∑ p : Fin 4, c.weight p * κ p) - 6 * c.bound)

/-- Fast 4-argument row score. -/
def Cert.score4 (c : Cert) (k0 k1 k2 k3 : ℤ) : ℤ :=
  c.scale * (c.weight 0 * k0 + c.weight 1 * k1 + c.weight 2 * k2 + c.weight 3 * k3 - 6 * c.bound)

theorem Cert.score4_eq (c : Cert) (κ : Fin 4 → ℤ) :
    c.score4 (κ 0) (κ 1) (κ 2) (κ 3) = c.score κ := by
  unfold Cert.score4 Cert.score
  rw [Fin.sum_univ_four]

/-! ## Computable checkers for typed profiles, center profiles, pairs, multi-rows, and masks -/

-- Typed row state at peg `p ≠ i`: `0 = I` (internal), `1 = S` (spoke), `2 = L` (large), `3 = X` (exceptional).

def typedCap (i p : Fin 4) (stp : Fin 4) : ℤ :=
  if p == i then 6 else if stp == 2 then 2 else 3

def typedGrade (i : Fin 4) (st : Fin 4 → Fin 4) (bp : Fin 4 → Bool) (p : Fin 4) : Fin 3 :=
  if p != 0 && i != 0 && st (thirdPeriph p i) == 0 then
    if bp (thirdPeriph p i) then 2 else 1
  else 0

def typedOwnerOk (own : Fin 6 → Fin 4) (i : Fin 4) (st : Fin 4 → Fin 4) : Bool :=
  allFin 4 fun p =>
    allFin 4 fun r =>
      if p != i && r != i && p != r && st p == 0 && st r == 0 then
        own (pairIdx p r) == i
      else true

def typedRHS (c : Cert) (i : Fin 4) (st : Fin 4 → Fin 4) (bp : Fin 4 → Bool) : ℤ :=
  let bSelf : ℤ := if (0 : Fin 4) != i && st 0 == 0 then 1 else 0
  let kX : ℤ :=
    (if (0 : Fin 4) != i && st 0 == 3 then 1 else 0) +
    (if (1 : Fin 4) != i && st 1 == 3 then 1 else 0) +
    (if (2 : Fin 4) != i && st 2 == 3 then 1 else 0) +
    (if (3 : Fin 4) != i && st 3 == 3 then 1 else 0)
  let corrTerm (p : Fin 4) : ℤ :=
    if p != 0 && i != 0 && p != i && st p == 0 then
      c.corr p i * (bSelf - if bp p then 1 else 0)
    else 0
  let spokeTerm (p : Fin 4) : ℤ :=
    if p != i && st p == 1 then c.spoke p i (typedGrade i st bp p) else 0
  kX * c.alpha i +
    (spokeTerm 0 + spokeTerm 1 + spokeTerm 2 + spokeTerm 3) +
    (corrTerm 0 + corrTerm 1 + corrTerm 2 + corrTerm 3)

def checkTypedOne (c : Cert) (i : Fin 4) (st : Fin 4 → Fin 4) (bp : Fin 4 → Bool) : Bool :=
  decide (c.score4 (typedCap i 0 (st 0)) (typedCap i 1 (st 1))
      (typedCap i 2 (st 2)) (typedCap i 3 (st 3)) ≤ typedRHS c i st bp)

/-- Check all typed profiles for `c` (only branching `bp p` when `p` is an internal peer). -/
def checkTypedAll (c : Cert) : Bool :=
  allFin 4 fun i =>
    allFin 4 fun s0 =>
      if i == 0 && s0 != 0 then true else
      allFin 4 fun s1 =>
        if i == 1 && s1 != 0 then true else
        allFin 4 fun s2 =>
          if i == 2 && s2 != 0 then true else
          allFin 4 fun s3 =>
            if i == 3 && s3 != 0 then true else
            let st : Fin 4 → Fin 4 := ![s0, s1, s2, s3]
            if !typedOwnerOk c.owner i st then true else
            let need1 := i != 0 && i != 1 && s1 == 0
            let need2 := i != 0 && i != 2 && s2 == 0
            let need3 := i != 0 && i != 3 && s3 == 0
            allBool fun b1 =>
              if !need1 && b1 then true else
              allBool fun b2 =>
                if !need2 && b2 then true else
                allBool fun b3 =>
                  if !need3 && b3 then true else
                  let bp : Fin 4 → Bool := ![false, b1, b2, b3]
                  checkTypedOne c i st bp

-- Center row target at peg `p : Fin 4` encoded as `t p : Fin 5`:
-- `t p.val < 4 ∧ t p.val ≠ p.val` means spoke `p → ⟨t p.val, _⟩`;
-- `t p.val == p.val` means neutral (`N`, cap 3);
-- `t p.val == 4` means large (`L`, cap 2).

def isCenterSpoke (p : Fin 4) (tp : Fin 5) : Bool :=
  decide (tp.val < 4) && (tp.val != p.val)

def isCenterPeriphSpoke (p : Fin 4) (tp : Fin 5) : Bool :=
  (p != 0) && decide (tp.val < 4) && (tp.val != 0) && (tp.val != p.val)

def centerHead (tp : Fin 5) : Fin 4 :=
  if h : tp.val < 4 then ⟨tp.val, h⟩ else 0

def centerCap (tp : Fin 5) : ℤ :=
  if tp.val == 4 then 2 else 3

def centerOwnerOk (own : Fin 6 → Fin 4) (t : Fin 4 → Fin 5) : Bool :=
  allFin 4 fun p =>
    allFin 4 fun r =>
      if p != r && isCenterSpoke p (t p) && isCenterSpoke r (t r) &&
         centerHead (t p) == centerHead (t r) then
        own (pairIdx p r) == centerHead (t p)
      else true

def centerIsBad (t : Fin 4 → Fin 5) : Bool :=
  !(allFin 4 fun p =>
    allFin 4 fun r =>
      if isCenterSpoke p (t p) && isCenterSpoke r (t r) then
        let i := centerHead (t p)
        let j := centerHead (t r)
        (p == r) || (p == j) || (i == r) || (i == j)
      else true)

def centerG2Mask (t : Fin 4 → Fin 5) (g : Fin 4 → Fin 3) : Fin 8 :=
  mkMask3 (isCenterPeriphSpoke 1 (t 1) && g 1 == 2)
          (isCenterPeriphSpoke 2 (t 2) && g 2 == 2)
          (isCenterPeriphSpoke 3 (t 3) && g 3 == 2)

def hasPCBit (p : Fin 4) (t : Fin 4 → Fin 5) (g : Fin 4 → Fin 3) : Bool :=
  (isCenterPeriphSpoke 1 (t 1) && g 1 != 0 && thirdPeriph 1 (centerHead (t 1)) == p) ||
  (isCenterPeriphSpoke 2 (t 2) && g 2 != 0 && thirdPeriph 2 (centerHead (t 2)) == p) ||
  (isCenterPeriphSpoke 3 (t 3) && g 3 != 0 && thirdPeriph 3 (centerHead (t 3)) == p)

def centerPCMask (t : Fin 4 → Fin 5) (g : Fin 4 → Fin 3) : Fin 8 :=
  mkMask3 (hasPCBit 1 t g) (hasPCBit 2 t g) (hasPCBit 3 t g)

def centerAdjusted (c : Cert) (t : Fin 4 → Fin 5) (g : Fin 4 → Fin 3) : ℤ :=
  c.score4 (centerCap (t 0)) (centerCap (t 1)) (centerCap (t 2)) (centerCap (t 3)) +
    (if isCenterSpoke 0 (t 0) then c.spoke 0 (centerHead (t 0)) (g 0) else 0) +
    (if isCenterSpoke 1 (t 1) then c.spoke 1 (centerHead (t 1)) (g 1) else 0) +
    (if isCenterSpoke 2 (t 2) then c.spoke 2 (centerHead (t 2)) (g 2) else 0) +
    (if isCenterSpoke 3 (t 3) then c.spoke 3 (centerHead (t 3)) (g 3) else 0)

def checkCenterOne (c : Cert) (t : Fin 4 → Fin 5) (g : Fin 4 → Fin 3) : Bool :=
  let adj := centerAdjusted c t g
  if (t 0).val == 0 then
    decide (adj ≤ c.neutralZero) && decide (adj ≤ c.capTable (centerG2Mask t g) (centerPCMask t g))
  else if centerIsBad t then
    decide (adj ≤ c.beta)
  else
    decide (adj ≤ 0)

/-- Check all valid center profiles for `c`. -/
def checkCenterAll (c : Cert) : Bool :=
  allFin 5 fun t0 =>
    allFin 5 fun t1 =>
      allFin 5 fun t2 =>
        allFin 5 fun t3 =>
          let t : Fin 4 → Fin 5 := ![t0, t1, t2, t3]
          if !centerOwnerOk c.owner t then true else
          let p1 := isCenterPeriphSpoke 1 t1
          let p2 := isCenterPeriphSpoke 2 t2
          let p3 := isCenterPeriphSpoke 3 t3
          allFin 3 fun g1 =>
            if !p1 && g1 != 0 then true else
            allFin 3 fun g2 =>
              if !p2 && g2 != 0 then true else
              allFin 3 fun g3 =>
                if !p3 && g3 != 0 then true else
                let g : Fin 4 → Fin 3 := ![0, g1, g2, g3]
                checkCenterOne c t g

/-- Check all compatible `(g1, c1), (g2, c2)` pairs in `capTable`. -/
def checkPairAll (c : Cert) : Bool :=
  allFin 8 fun g1 =>
    allFin 8 fun c1 =>
      allFin 8 fun g2 =>
        allFin 8 fun c2 =>
          if masksDisjoint g1 c2 && masksDisjoint g2 c1 then
            decide (c.capTable g1 c1 + c.capTable g2 c2 ≤ 0)
          else true

/-- Check the linear multi-row bound on all 11 subsets `S ⊆ Fin 4` with `|S| ≥ 2`. -/
def checkMultiAll (c : Cert) : Bool :=
  allBool fun s0 => allBool fun s1 => allBool fun s2 => allBool fun s3 =>
    let k : ℕ := (if s0 then 1 else 0) + (if s1 then 1 else 0) +
                 (if s2 then 1 else 0) + (if s3 then 1 else 0)
    if k < 2 then true else
    let cost : ℤ :=
      (if s0 then 6 * c.scale * c.weight 0 else 3 * c.scale * c.weight 0) +
      (if s1 then 6 * c.scale * c.weight 1 else 3 * c.scale * c.weight 1) +
      (if s2 then 6 * c.scale * c.weight 2 else 3 * c.scale * c.weight 2) +
      (if s3 then 6 * c.scale * c.weight 3 else 3 * c.scale * c.weight 3) -
      c.denom + (if !s0 then c.neutralZero else 0)
    let rhs : ℤ :=
      c.aAll * ((k - 1 : ℕ) : ℤ) + (if !s0 then c.aNo0 * ((k - 1 : ℕ) : ℤ) else 0)
    decide (cost ≤ rhs)

/-- Check the 15 missing-peg masks with `M ≤ 3`. -/
def checkMasksAll (c : Cert) : Bool :=
  allBool fun m0 => allBool fun m1 => allBool fun m2 => allBool fun m3 =>
    let m : Fin 4 → Bool := ![m0, m1, m2, m3]
    let M : ℕ := (if m0 then 1 else 0) + (if m1 then 1 else 0) +
                 (if m2 then 1 else 0) + (if m3 then 1 else 0)
    if M == 4 then true else
    let missCost : ℤ :=
      (if m0 then 6 * c.scale * c.weight 0 else 0) +
      (if m1 then 6 * c.scale * c.weight 1 else 0) +
      (if m2 then 6 * c.scale * c.weight 2 else 0) +
      (if m3 then 6 * c.scale * c.weight 3 else 0)
    let tot : ℤ :=
      missCost + algebraicBudget (sigPrice c.alpha) c.beta m +
      c.aAll * (bAll m : ℤ) + c.aNo0 * (bNo0 m : ℤ)
    decide (tot ≤ c.maxDefectNum)

/-- Check positivity of certificate parameters. -/
def checkBasic (c : Cert) : Bool :=
  decide (0 < c.scale) && decide (0 < c.bound) &&
  allFin 4 (fun p => decide (0 ≤ c.weight p)) &&
  allFin 4 (fun p => decide (0 ≤ c.alpha p)) &&
  decide (0 ≤ c.neutralZero) && decide (0 ≤ c.beta) &&
  decide (0 ≤ c.aAll) && decide (0 ≤ c.aNo0)

/-- Full validity predicate for an integer discharging certificate. -/
structure CertValid (c : Cert) : Prop where
  basic : checkBasic c = true
  typed : checkTypedAll c = true
  center : checkCenterAll c = true
  pair : checkPairAll c = true
  multi : checkMultiAll c = true
  masks : checkMasksAll c = true

/-! ## Reflection lemmas from `CertValid c` into clean `Prop` inequalities -/

theorem CertValid.scale_pos {c : Cert} (h : CertValid c) : 0 < c.scale := by
  have hb := h.basic
  unfold checkBasic at hb
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
  exact hb.1.1.1.1.1.1.1

theorem CertValid.bound_pos {c : Cert} (h : CertValid c) : 0 < c.bound := by
  have hb := h.basic
  unfold checkBasic at hb
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
  exact hb.1.1.1.1.1.1.2

theorem CertValid.weight_nonneg {c : Cert} (h : CertValid c) (p : Fin 4) : 0 ≤ c.weight p := by
  have hb := h.basic
  unfold checkBasic at hb
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
  exact of_decide_eq_true (allFin_eq_true hb.1.1.1.1.1.2 p)

theorem CertValid.alpha_nonneg {c : Cert} (h : CertValid c) (p : Fin 4) : 0 ≤ c.alpha p := by
  have hb := h.basic
  unfold checkBasic at hb
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
  exact of_decide_eq_true (allFin_eq_true hb.1.1.1.1.2 p)

theorem CertValid.neutralZero_nonneg {c : Cert} (h : CertValid c) : 0 ≤ c.neutralZero := by
  have hb := h.basic
  unfold checkBasic at hb
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
  exact hb.1.1.1.2

theorem CertValid.beta_nonneg {c : Cert} (h : CertValid c) : 0 ≤ c.beta := by
  have hb := h.basic
  unfold checkBasic at hb
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
  exact hb.1.1.2

theorem CertValid.aAll_nonneg {c : Cert} (h : CertValid c) : 0 ≤ c.aAll := by
  have hb := h.basic
  unfold checkBasic at hb
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
  exact hb.1.2

theorem CertValid.aNo0_nonneg {c : Cert} (h : CertValid c) : 0 ≤ c.aNo0 := by
  have hb := h.basic
  unfold checkBasic at hb
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
  exact hb.2

/-- Reflected typed-row bound for any valid state tuple obeying ownership. -/
theorem CertValid.typed_bound {c : Cert} (h : CertValid c)
    (i : Fin 4) (st : Fin 4 → Fin 4) (bp : Fin 4 → Bool)
    (hown : ∀ p r : Fin 4, p ≠ i → r ≠ i → p ≠ r → st p = 0 → st r = 0 → c.owner (pairIdx p r) = i) :
    c.score4 (typedCap i 0 (st 0)) (typedCap i 1 (st 1))
      (typedCap i 2 (st 2)) (typedCap i 3 (st 3)) ≤ typedRHS c i st bp := by
  -- Normalize st at i to 0, and bp p to false when not an internal peer (neither changes LHS or RHS!)
  let st' : Fin 4 → Fin 4 := fun p => if p = i then 0 else st p
  let bp' : Fin 4 → Bool := fun p => if i ≠ 0 ∧ p ≠ 0 ∧ p ≠ i ∧ st p = 0 then bp p else false
  have hst'_eq : st' = ![st' 0, st' 1, st' 2, st' 3] := by funext p; fin_cases p <;> rfl
  have hbp'_eq : bp' = ![false, bp' 1, bp' 2, bp' 3] := by
    funext p; fin_cases p
    · simp [bp']
    · rfl
    · rfl
    · rfl
  -- Show typedOwnerOk holds on st'
  have hown' : typedOwnerOk c.owner i st' = true := by
    unfold typedOwnerOk
    have hall : ∀ p r : Fin 4,
        (if p != i && r != i && p != r && st' p == 0 && st' r == 0 then
          c.owner (pairIdx p r) == i
        else true) = true := by
      intro p r
      by_cases hcond : p ≠ i ∧ r ≠ i ∧ p ≠ r ∧ st' p = 0 ∧ st' r = 0
      · rcases hcond with ⟨hpi, hri, hpr, hsp, hsr⟩
        have hsp' : st p = 0 := by simpa [st', hpi] using hsp
        have hsr' : st r = 0 := by simpa [st', hri] using hsr
        simp [hpi, hri, hpr, hsp, hsr, hown p r hpi hri hpr hsp' hsr']
      · split_ifs with hc
        · simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hc
          exact False.elim (hcond ⟨hc.1.1.1.1, hc.1.1.1.2, hc.1.1.2, hc.1.2, hc.2⟩)
        · rfl
    -- Convert universal property to nested allFin = true
    have toAllFin : ∀ {n : ℕ} (f : Fin n → Bool), (∀ x, f x = true) → allFin n f = true := by
      intro n
      induction n with
      | zero => intro _ _; rfl
      | succ m ih =>
        intro f hf
        simp only [allFin, Bool.and_eq_true]
        exact ⟨hf _, ih _ (fun x => hf _)⟩
    exact toAllFin _ (fun p => toAllFin _ (fun r => hall p r))
  -- Instantiate checkTypedAll at (i, st' 0, st' 1, st' 2, st' 3, bp' 1, bp' 2, bp' 3)
  have ht := allFin_eq_true h.typed i
  have ht0 := allFin_eq_true ht (st' 0)
  have h0_ok : (i == 0 && st' 0 != 0) = false := by
    by_cases hi : i = 0 <;> simp [st', hi]
  simp only [h0_ok, Bool.false_eq_true, ↓reduceIte] at ht0
  have ht1 := allFin_eq_true ht0 (st' 1)
  have h1_ok : (i == 1 && st' 1 != 0) = false := by
    by_cases hi : i = 1 <;> simp [st', hi]
  simp only [h1_ok, Bool.false_eq_true, ↓reduceIte] at ht1
  have ht2 := allFin_eq_true ht1 (st' 2)
  have h2_ok : (i == 2 && st' 2 != 0) = false := by
    by_cases hi : i = 2 <;> simp [st', hi]
  simp only [h2_ok, Bool.false_eq_true, ↓reduceIte] at ht2
  have ht3 := allFin_eq_true ht2 (st' 3)
  have h3_ok : (i == 3 && st' 3 != 0) = false := by
    by_cases hi : i = 3 <;> simp [st', hi]
  simp only [h3_ok, Bool.false_eq_true, ↓reduceIte] at ht3
  rw [← hst'_eq] at ht3
  simp only [hown', Bool.not_true, Bool.false_eq_true, ↓reduceIte] at ht3
  have hb1 := allBool_eq_true ht3 (bp' 1)
  have hb1_ok : (!(i != 0 && i != 1 && st' 1 == 0) && bp' 1) = false := by
    by_cases hcond : i ≠ 0 ∧ i ≠ 1 ∧ st 1 = 0
    · simp [st', hcond.1, hcond.2.1, hcond.2.2, Ne.symm hcond.2.1]
    · have : bp' 1 = false := by
        simp only [bp', ite_eq_right_iff]
        intro hc
        exact False.elim (hcond ⟨hc.1, hc.2.2.1.symm, hc.2.2.2⟩)
      simp [this]
  simp only [hb1_ok, Bool.false_eq_true, ↓reduceIte] at hb1
  have hb2 := allBool_eq_true hb1 (bp' 2)
  have hb2_ok : (!(i != 0 && i != 2 && st' 2 == 0) && bp' 2) = false := by
    by_cases hcond : i ≠ 0 ∧ i ≠ 2 ∧ st 2 = 0
    · simp [st', hcond.1, hcond.2.1, hcond.2.2, Ne.symm hcond.2.1]
    · have : bp' 2 = false := by
        simp only [bp', ite_eq_right_iff]
        intro hc
        exact False.elim (hcond ⟨hc.1, hc.2.2.1.symm, hc.2.2.2⟩)
      simp [this]
  simp only [hb2_ok, Bool.false_eq_true, ↓reduceIte] at hb2
  have hb3 := allBool_eq_true hb2 (bp' 3)
  have hb3_ok : (!(i != 0 && i != 3 && st' 3 == 0) && bp' 3) = false := by
    by_cases hcond : i ≠ 0 ∧ i ≠ 3 ∧ st 3 = 0
    · simp [st', hcond.1, hcond.2.1, hcond.2.2, Ne.symm hcond.2.1]
    · have : bp' 3 = false := by
        simp only [bp', ite_eq_right_iff]
        intro hc
        exact False.elim (hcond ⟨hc.1, hc.2.2.1.symm, hc.2.2.2⟩)
      simp [this]
  simp only [hb3_ok, Bool.false_eq_true, ↓reduceIte] at hb3
  rw [← hbp'_eq] at hb3
  unfold checkTypedOne at hb3
  have hineq := of_decide_eq_true hb3
  -- Show LHS and RHS are identical between (st', bp') and (st, bp)!
  have hcap_eq : ∀ p : Fin 4, typedCap i p (st' p) = typedCap i p (st p) := by
    intro p; unfold typedCap
    by_cases hpi : p = i <;> simp [st', hpi]
  have hrhs_eq : typedRHS c i st' bp' = typedRHS c i st bp := by
    unfold typedRHS
    have hbSelf : ((0 : Fin 4) != i && st' 0 == 0) = ((0 : Fin 4) != i && st 0 == 0) := by
      by_cases h0 : (0 : Fin 4) = i <;> simp [st', h0]
    have hkX : ∀ p : Fin 4, (p != i && st' p == 3) = (p != i && st p == 3) := by
      intro p; by_cases hpi : p = i <;> simp [st', hpi]
    have hcorr : ∀ p : Fin 4,
        (if p != 0 && i != 0 && p != i && st' p == 0 then
          c.corr p i * ((if (0 : Fin 4) != i && st' 0 == 0 then (1 : ℤ) else 0) - if bp' p then 1 else 0)
         else 0) =
        (if p != 0 && i != 0 && p != i && st p == 0 then
          c.corr p i * ((if (0 : Fin 4) != i && st 0 == 0 then (1 : ℤ) else 0) - if bp p then 1 else 0)
         else 0) := by
      intro p
      by_cases hpi : p = i
      · simp [hpi]
      · by_cases hp0 : p = 0
        · simp [hp0]
        · by_cases hi0 : i = 0
          · simp [hi0]
          · by_cases hsp : st p = 0
            · simp [st', bp', hpi, hp0, hi0, hsp, hbSelf]
            · simp [st', hpi, hp0, hi0, hsp]
    have hspoke : ∀ p : Fin 4,
        (if p != i && st' p == 1 then c.spoke p i (typedGrade i st' bp' p) else 0) =
        (if p != i && st p == 1 then c.spoke p i (typedGrade i st bp p) else 0) := by
      intro p
      by_cases hpi : p = i
      · simp [hpi]
      · simp only [st', hpi, ↓reduceIte]
        by_cases hsp : st p = 1
        · simp only [hsp, beq_self_eq_true]
          have hcond : (p != i && true) = true := by simp [hpi]
          simp only [hcond, ↓reduceIte]
          congr 1
          unfold typedGrade
          by_cases hp0 : p = 0
          · simp [hp0]
          · by_cases hi0 : i = 0
            · simp [hi0]
            · obtain ⟨hc0, _, hci⟩ := thirdPeriph_spec p i hp0 hi0 hpi
              by_cases hsc : st (thirdPeriph p i) = 0
              · simp [bp', hp0, hi0, hc0, hci, hsc]
              · simp [hp0, hi0, hci, hsc]
        · simp [hsp]
    dsimp only
    rw [hkX 0, hkX 1, hkX 2, hkX 3, hspoke 0, hspoke 1, hspoke 2, hspoke 3,
        hcorr 0, hcorr 1, hcorr 2, hcorr 3]
  rw [hcap_eq 0, hcap_eq 1, hcap_eq 2, hcap_eq 3, hrhs_eq] at hineq
  exact hineq

/-- Reflected center-row bound for any valid center tuple obeying ownership. -/
theorem CertValid.center_bound {c : Cert} (h : CertValid c)
    (t : Fin 4 → Fin 5) (g : Fin 4 → Fin 3)
    (hg0 : g 0 = 0)
    (hg_periph : ∀ p : Fin 4, isCenterPeriphSpoke p (t p) = false → g p = 0)
    (hown : ∀ p r : Fin 4, p ≠ r → isCenterSpoke p (t p) = true → isCenterSpoke r (t r) = true →
      centerHead (t p) = centerHead (t r) → c.owner (pairIdx p r) = centerHead (t p)) :
    if (t 0).val = 0 then
      centerAdjusted c t g ≤ c.neutralZero ∧
      centerAdjusted c t g ≤ c.capTable (centerG2Mask t g) (centerPCMask t g)
    else if centerIsBad t = true then
      centerAdjusted c t g ≤ c.beta
    else
      centerAdjusted c t g ≤ 0 := by
  have ht_eq : t = ![t 0, t 1, t 2, t 3] := by funext p; fin_cases p <;> rfl
  have hg_eq : g = ![0, g 1, g 2, g 3] := by
    funext p; fin_cases p
    · exact hg0
    · rfl
    · rfl
    · rfl
  have hown' : centerOwnerOk c.owner t = true := by
    unfold centerOwnerOk
    have toAllFin : ∀ {n : ℕ} (f : Fin n → Bool), (∀ x, f x = true) → allFin n f = true := by
      intro n
      induction n with
      | zero => intro _ _; rfl
      | succ m ih =>
        intro f hf
        simp only [allFin, Bool.and_eq_true]
        exact ⟨hf _, ih _ (fun x => hf _)⟩
    refine toAllFin _ fun p => toAllFin _ fun r => ?_
    split_ifs with hc
    · simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hc ⊢
      exact hown p r hc.1.1.1 hc.1.1.2 hc.1.2 hc.2
    · rfl
  have hc0 := allFin_eq_true h.center (t 0)
  have hc1 := allFin_eq_true hc0 (t 1)
  have hc2 := allFin_eq_true hc1 (t 2)
  have hc3 := allFin_eq_true hc2 (t 3)
  dsimp only at hc3
  rw [← ht_eq] at hc3
  simp only [hown', Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hc3
  have hgp1 := allFin_eq_true hc3 (g 1)
  have h1_ok : (!isCenterPeriphSpoke 1 (t 1) && g 1 != 0) = false := by
    cases hps : isCenterPeriphSpoke 1 (t 1)
    · simp [hg_periph 1 hps]
    · simp
  simp only [h1_ok, Bool.false_eq_true, ↓reduceIte] at hgp1
  have hgp2 := allFin_eq_true hgp1 (g 2)
  have h2_ok : (!isCenterPeriphSpoke 2 (t 2) && g 2 != 0) = false := by
    cases hps : isCenterPeriphSpoke 2 (t 2)
    · simp [hg_periph 2 hps]
    · simp
  simp only [h2_ok, Bool.false_eq_true, ↓reduceIte] at hgp2
  have hgp3 := allFin_eq_true hgp2 (g 3)
  have h3_ok : (!isCenterPeriphSpoke 3 (t 3) && g 3 != 0) = false := by
    cases hps : isCenterPeriphSpoke 3 (t 3)
    · simp [hg_periph 3 hps]
    · simp
  simp only [h3_ok, Bool.false_eq_true, ↓reduceIte] at hgp3
  rw [← hg_eq] at hgp3
  unfold checkCenterOne at hgp3
  by_cases ht0 : (t 0).val = 0
  · simp only [ht0, beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hgp3 ⊢
    exact hgp3
  · simp only [ht0, beq_iff_eq, ↓reduceIte] at hgp3 ⊢
    by_cases hbad : centerIsBad t = true
    · simp only [hbad, ↓reduceIte, decide_eq_true_eq] at hgp3 ⊢
      exact hgp3
    · simp only [hbad, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hgp3 ⊢
      exact hgp3

/-- Reflected compatible paired-center bound. -/
theorem CertValid.pair_bound {c : Cert} (h : CertValid c)
    (g1 c1 g2 c2 : Fin 8)
    (h12 : masksDisjoint g1 c2 = true) (h21 : masksDisjoint g2 c1 = true) :
    c.capTable g1 c1 + c.capTable g2 c2 ≤ 0 := by
  have hp := allFin_eq_true (allFin_eq_true (allFin_eq_true (allFin_eq_true h.pair g1) c1) g2) c2
  simp only [h12, h21, Bool.and_self, ↓reduceIte, decide_eq_true_eq] at hp
  exact hp

/-- Reflected linear multi-row bound for any singleton set `S ⊆ Fin 4` with `2 ≤ S.card`. -/
theorem CertValid.multi_bound {c : Cert} (h : CertValid c)
    (S : Finset (Fin 4)) (hS : 2 ≤ S.card) :
    (∑ p : Fin 4, if p ∈ S then 6 * c.scale * c.weight p else 3 * c.scale * c.weight p) -
      c.denom + (if (0 : Fin 4) ∉ S then c.neutralZero else 0) ≤
    c.aAll * ((S.card - 1 : ℕ) : ℤ) +
      (if (0 : Fin 4) ∉ S then c.aNo0 * ((S.card - 1 : ℕ) : ℤ) else 0) := by
  let s0 := decide ((0 : Fin 4) ∈ S)
  let s1 := decide ((1 : Fin 4) ∈ S)
  let s2 := decide ((2 : Fin 4) ∈ S)
  let s3 := decide ((3 : Fin 4) ∈ S)
  have hm := allBool_eq_true (allBool_eq_true (allBool_eq_true (allBool_eq_true h.multi s0) s1) s2) s3
  dsimp only at hm
  have hcard : S.card = (if s0 then 1 else 0) + (if s1 then 1 else 0) +
      (if s2 then 1 else 0) + (if s3 then 1 else 0) := by
    have h1 : S.card = ∑ p : Fin 4, if p ∈ S then 1 else 0 := by
      rw [← Finset.card_filter]; congr 1; ext p; simp
    rw [h1, Fin.sum_univ_four]
    simp [s0, s1, s2, s3]
  have hnotlt : ¬ ((if s0 then 1 else 0) + (if s1 then 1 else 0) +
      (if s2 then 1 else 0) + (if s3 then 1 else 0) < 2) := by omega
  simp only [hnotlt, ↓reduceIte, decide_eq_true_eq] at hm
  rw [Fin.sum_univ_four, hcard]
  have hs0 : (!s0 = true) ↔ ((0 : Fin 4) ∉ S) := by simp [s0]
  simpa [s0, s1, s2, s3, hs0] using hm

/-- Reflected 15-mask total defect bound for `M ≤ 3`. -/
theorem CertValid.mask_bound {c : Cert} (h : CertValid c)
    (m : Fin 4 → Bool)
    (hM3 : (Finset.univ.filter (fun p : Fin 4 => m p = true)).card ≤ 3) :
    (∑ p : Fin 4, if m p = true then 6 * c.scale * c.weight p else 0) +
      algebraicBudget (sigPrice c.alpha) c.beta m +
      c.aAll * (bAll m : ℤ) + c.aNo0 * (bNo0 m : ℤ) ≤
    c.maxDefectNum := by
  have hmeq : m = ![m 0, m 1, m 2, m 3] := by funext p; fin_cases p <;> rfl
  have hm := allBool_eq_true (allBool_eq_true (allBool_eq_true (allBool_eq_true h.masks (m 0)) (m 1)) (m 2)) (m 3)
  dsimp only at hm
  rw [← hmeq] at hm
  have hM_eq : (Finset.univ.filter (fun p : Fin 4 => m p = true)).card =
      (if m 0 = true then 1 else 0) + (if m 1 = true then 1 else 0) +
      (if m 2 = true then 1 else 0) + (if m 3 = true then 1 else 0) := by
    rw [Finset.card_filter, Fin.sum_univ_four]
  have hne4 : (((if m 0 = true then 1 else 0) + (if m 1 = true then 1 else 0) +
      (if m 2 = true then 1 else 0) + (if m 3 = true then 1 else 0)) == 4) = false := by
    rw [beq_eq_false_iff_ne]; omega
  simp only [hne4, Bool.false_eq_true, ↓reduceIte] at hm
  have hineq := of_decide_eq_true hm
  rw [Fin.sum_univ_four]
  exact hineq

/-! ## The four concrete discharging certificates (`v1.2.0` Table 1 & Section 4.2) -/

def capTableTransitive (g pc : Fin 8) : ℤ :=
  match g.val, pc.val with
  | 0, 0 => -12 | 0, 1 => -12 | 0, 2 => -6 | 0, 3 => -12
  | 0, 4 => -6 | 0, 5 => -6 | 0, 6 => 0 | 0, 7 => -6
  | 1, 2 => -24 | 1, 3 => -24 | 1, 4 => -30 | 1, 5 => -36
  | 1, 6 => -18 | 1, 7 => -18 | 2, 1 => -36 | 2, 3 => -24
  | 2, 4 => 0 | 2, 5 => 0 | 2, 6 => 0 | 2, 7 => 0
  | 3, 4 => -30 | 3, 5 => -48 | 3, 6 => -12 | 3, 7 => -12
  | 4, 1 => 0 | 4, 2 => 0 | 4, 3 => 0 | 4, 5 => 6
  | 4, 6 => 6 | 4, 7 => 6 | 5, 2 => -30 | 5, 3 => -12
  | 5, 6 => -12 | 5, 7 => -6 | 6, 1 => -30 | 6, 3 => -18
  | 6, 5 => 12 | 6, 7 => 12 | 7, 7 => 0
  | _, _ => -10000

def capTableCyclic (g pc : Fin 8) : ℤ :=
  match g.val, pc.val with
  | 0, 0 => -156 | 0, 1 => -120 | 0, 2 => -108 | 0, 3 => -84
  | 0, 4 => -144 | 0, 5 => -108 | 0, 6 => -96 | 0, 7 => -72
  | 1, 2 => -240 | 1, 3 => -216 | 1, 4 => -48 | 1, 5 => -12
  | 1, 6 => -12 | 1, 7 => 24 | 2, 1 => -72 | 2, 3 => -36
  | 2, 4 => -276 | 2, 5 => -60 | 2, 6 => -228 | 2, 7 => -24
  | 3, 4 => -240 | 3, 5 => 36 | 3, 6 => -360 | 3, 7 => 72
  | 4, 1 => -264 | 4, 2 => -36 | 4, 3 => 0 | 4, 5 => -252
  | 4, 6 => -24 | 4, 7 => 12 | 5, 2 => -252 | 5, 3 => -348
  | 5, 6 => 72 | 5, 7 => 108 | 6, 1 => -288 | 6, 3 => 48
  | 6, 5 => -384 | 6, 7 => 60 | 7, 7 => 156
  | _, _ => -10000

def capTableDiagCyclic (g pc : Fin 8) : ℤ :=
  match g.val, pc.val with
  | 0, 0 => -18 | 0, 1 => -15 | 0, 2 => -15 | 0, 3 => -12
  | 0, 4 => -12 | 0, 5 => -9 | 0, 6 => -9 | 0, 7 => -6
  | 1, 2 => -15 | 1, 3 => -15 | 1, 4 => -3 | 1, 5 => 0
  | 1, 6 => 0 | 1, 7 => 3 | 2, 1 => -6 | 2, 3 => -3
  | 2, 4 => -27 | 2, 5 => 0 | 2, 6 => -24 | 2, 7 => 3
  | 3, 4 => -30 | 3, 5 => 9 | 3, 6 => -24 | 3, 7 => 12
  | 4, 1 => -18 | 4, 2 => -9 | 4, 3 => -6 | 4, 5 => -12
  | 4, 6 => -3 | 4, 7 => 0 | 5, 2 => -15 | 5, 3 => -15
  | 5, 6 => 6 | 5, 7 => 9 | 6, 1 => -15 | 6, 3 => 3
  | 6, 5 => -27 | 6, 7 => 9 | 7, 7 => 18
  | _, _ => -10000

def certTransitive : Cert where
  owner := transitiveOwner
  weight := ![4, 6, 6, 6]
  bound := 13
  scale := 5
  spoke p i g := match p.val, i.val, g.val with
    | 0, 1, _ => 6 | 0, 2, _ => 12 | 0, 3, _ => 18
    | 1, 2, 0 => 12 | 1, 2, 1 => 18 | 1, 2, 2 => 0
    | 1, 3, 0 => 12 | 1, 3, 1 => 12 | 1, 3, 2 => 0
    | 2, 1, 0 => 18 | 2, 1, 1 => 24 | 2, 1, 2 => 30
    | 2, 3, 0 => 18 | 2, 3, 1 => 12 | 2, 3, 2 => 0
    | 3, 1, 0 => 12 | 3, 1, 1 => 24 | 3, 1, 2 => 30
    | 3, 2, 0 => 18 | 3, 2, 1 => 18 | 3, 2, 2 => 30
    | _, _, _ => 0
  corr p i := match p.val, i.val with
    | 1, 2 => 12 | 1, 3 => -12 | 2, 1 => 6 | 2, 3 => -12 | 3, 1 => 6 | 3, 2 => -18
    | _, _ => 0
  alpha := ![0, 30, 30, 18]
  neutralZero := 12
  beta := 18
  aAll := 90
  aNo0 := 42
  maxDefectNum := 1002
  capTable := capTableTransitive

def certCyclic : Cert where
  owner := cyclicOwner
  weight := ![78, 114, 116, 108]
  bound := 247
  scale := 2
  spoke p i g := match p.val, i.val, g.val with
    | 0, 1, _ => 84 | 0, 2, _ => 96 | 0, 3, _ => 48
    | 1, 2, 0 => 120 | 1, 2, 1 => 132 | 1, 2, 2 => 228
    | 1, 3, 0 => 84 | 1, 3, 1 => 132 | 1, 3, 2 => 0
    | 2, 1, 0 => 120 | 2, 1, 1 => 132 | 2, 1, 2 => 0
    | 2, 3, 0 => 96 | 2, 3, 1 => 132 | 2, 3, 2 => 180
    | 3, 1, 0 => 96 | 3, 1, 1 => 132 | 3, 1, 2 => 216
    | 3, 2, 0 => 108 | 3, 2, 1 => 132 | 3, 2, 2 => 0
    | _, _, _ => 0
  corr p i := match p.val, i.val with
    | 1, 2 => -132 | 1, 3 => 48 | 2, 1 => 84 | 2, 3 => -132 | 3, 1 => -132 | 3, 2 => 96
    | _, _ => 0
  alpha := ![0, 216, 228, 180]
  neutralZero := 156
  beta := 24
  aAll := 696
  aNo0 := 372
  maxDefectNum := 7968
  capTable := capTableCyclic

def certDiagTransitive : Cert where
  owner := transitiveOwner
  weight := ![6, 8, 8, 10]
  bound := 19
  scale := 1
  spoke p i g := match p.val, i.val, g.val with
    | 0, 1, _ => 0 | 0, 2, _ => 6 | 0, 3, _ => 6
    | 1, 2, _ => 0
    | 1, 3, _ => 6
    | 2, 1, _ => 6
    | 2, 3, _ => 6
    | 3, 1, 0 => 0 | 3, 1, 1 => 6 | 3, 1, 2 => 6
    | 3, 2, _ => 6
    | _, _, _ => 0
  corr _ _ := 0
  alpha := ![0, 6, 6, 6]
  neutralZero := 0
  beta := 0
  aAll := 30
  aNo0 := 6
  maxDefectNum := 270
  capTable _ _ := 0

def certDiagCyclic : Cert where
  owner := cyclicOwner
  weight := ![18, 26, 26, 26]
  bound := 57
  scale := 1
  spoke p i g := match p.val, i.val, g.val with
    | 0, 1, _ => 9 | 0, 2, _ => 9 | 0, 3, _ => 9
    | 1, 2, 0 => 9 | 1, 2, 1 => 15 | 1, 2, 2 => 24
    | 1, 3, 0 => 12 | 1, 3, 1 => 15 | 1, 3, 2 => 15
    | 2, 1, 0 => 9 | 2, 1, 1 => 15 | 2, 1, 2 => 0
    | 2, 3, 0 => 12 | 2, 3, 1 => 15 | 2, 3, 2 => 24
    | 3, 1, 0 => 15 | 3, 1, 1 => 18 | 3, 1, 2 => 24
    | 3, 2, 0 => 15 | 3, 2, 1 => 15 | 3, 2, 2 => 15
    | _, _, _ => 0
  corr p i := match p.val, i.val with
    | 1, 2 => 0 | 1, 3 => 9 | 2, 1 => 6 | 2, 3 => 0 | 3, 1 => -15 | 3, 2 => 9
    | _, _ => 0
  alpha := ![0, 24, 24, 24]
  neutralZero := 18
  beta := 3
  aAll := 78
  aNo0 := 42
  maxDefectNum := 906
  capTable := capTableDiagCyclic

/-! ## Pure-kernel certification of all four discharging certificates -/

theorem certTransitive_valid : CertValid certTransitive where
  basic := by decide
  typed := by decide
  center := by decide
  pair := by decide
  multi := by decide
  masks := by decide

theorem certCyclic_valid : CertValid certCyclic where
  basic := by decide
  typed := by decide
  center := by decide
  pair := by decide
  multi := by decide
  masks := by decide

theorem certDiagTransitive_valid : CertValid certDiagTransitive where
  basic := by decide
  typed := by decide
  center := by decide
  pair := by decide
  multi := by decide
  masks := by decide

theorem certDiagCyclic_valid : CertValid certDiagCyclic where
  basic := by decide
  typed := by decide
  center := by decide
  pair := by decide
  multi := by decide
  masks := by decide

end Hamming.D4Lower
