module

public import Hamming.D4Lower.Common

@[expose] public section

namespace Hamming.D4Lower

open Hamming.SpecGate Hamming.Contracts

/-! ## The 12 exceptional signatures and 3 unordered bipartitions of `Fin 4` -/

/-- Doubleton peg `p` of signature `s : Fin 12`. -/
def sigP : Fin 12 → Fin 4
  | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 0 | ⟨2, _⟩ => 0
  | ⟨3, _⟩ => 1 | ⟨4, _⟩ => 1 | ⟨5, _⟩ => 1
  | ⟨6, _⟩ => 2 | ⟨7, _⟩ => 2 | ⟨8, _⟩ => 2
  | ⟨9, _⟩ => 3 | ⟨10, _⟩ => 3 | ⟨11, _⟩ => 3

/-- First singleton peg `i` of signature `s : Fin 12` (with `sigI s < sigJ s`). -/
def sigI : Fin 12 → Fin 4
  | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 1 | ⟨2, _⟩ => 2
  | ⟨3, _⟩ => 0 | ⟨4, _⟩ => 0 | ⟨5, _⟩ => 2
  | ⟨6, _⟩ => 0 | ⟨7, _⟩ => 0 | ⟨8, _⟩ => 1
  | ⟨9, _⟩ => 0 | ⟨10, _⟩ => 0 | ⟨11, _⟩ => 1

/-- Second singleton peg `j` of signature `s : Fin 12` (with `sigI s < sigJ s`). -/
def sigJ : Fin 12 → Fin 4
  | ⟨0, _⟩ => 2 | ⟨1, _⟩ => 3 | ⟨2, _⟩ => 3
  | ⟨3, _⟩ => 2 | ⟨4, _⟩ => 3 | ⟨5, _⟩ => 3
  | ⟨6, _⟩ => 1 | ⟨7, _⟩ => 3 | ⟨8, _⟩ => 3
  | ⟨9, _⟩ => 1 | ⟨10, _⟩ => 2 | ⟨11, _⟩ => 2

/-- Fourth (unused) peg `k` of signature `s : Fin 12`. -/
def sigK : Fin 12 → Fin 4
  | ⟨0, _⟩ => 3 | ⟨1, _⟩ => 2 | ⟨2, _⟩ => 1
  | ⟨3, _⟩ => 3 | ⟨4, _⟩ => 2 | ⟨5, _⟩ => 0
  | ⟨6, _⟩ => 3 | ⟨7, _⟩ => 1 | ⟨8, _⟩ => 0
  | ⟨9, _⟩ => 2 | ⟨10, _⟩ => 1 | ⟨11, _⟩ => 0

/-- First side `A` (containing peg `0`) of bipartition `π : Fin 3`. -/
def partA : Fin 3 → Finset (Fin 4)
  | ⟨0, _⟩ => {0, 1}
  | ⟨1, _⟩ => {0, 2}
  | ⟨2, _⟩ => {0, 3}

/-- Second side `B` (avoiding peg `0`) of bipartition `π : Fin 3`. -/
def partB : Fin 3 → Finset (Fin 4)
  | ⟨0, _⟩ => {2, 3}
  | ⟨1, _⟩ => {1, 3}
  | ⟨2, _⟩ => {1, 2}

/-- Unique bipartition `π : Fin 3` determined by `{sigI s, sigJ s}`. -/
def sigPart : Fin 12 → Fin 3
  | ⟨0, _⟩ => 2 | ⟨1, _⟩ => 1 | ⟨2, _⟩ => 0
  | ⟨3, _⟩ => 1 | ⟨4, _⟩ => 2 | ⟨5, _⟩ => 0
  | ⟨6, _⟩ => 0 | ⟨7, _⟩ => 2 | ⟨8, _⟩ => 1
  | ⟨9, _⟩ => 0 | ⟨10, _⟩ => 1 | ⟨11, _⟩ => 2

/-- Canonical signature index for distinct pegs `p, i, j`. -/
def mkSig (p i j : Fin 4) : Fin 12 :=
  let a := min i j
  let b := max i j
  match p.val, a.val, b.val with
  | 0, 1, 2 => 0 | 0, 1, 3 => 1 | 0, 2, 3 => 2
  | 1, 0, 2 => 3 | 1, 0, 3 => 4 | 1, 2, 3 => 5
  | 2, 0, 1 => 6 | 2, 0, 3 => 7 | 2, 1, 3 => 8
  | 3, 0, 1 => 9 | 3, 0, 2 => 10 | 3, 1, 2 => 11
  | _, _, _ => 0

/-- Whether signature `s` belongs to the missing-color conflict clique of partition `π`. -/
def inClique (m : Fin 4 → Bool) (π : Fin 3) (s : Fin 12) : Bool :=
  (sigPart s == π) && m (sigK s)

theorem sig_pegs_distinct (s : Fin 12) :
    sigP s ≠ sigI s ∧ sigP s ≠ sigJ s ∧ sigP s ≠ sigK s ∧
    sigI s ≠ sigJ s ∧ sigI s ≠ sigK s ∧ sigJ s ≠ sigK s := by
  revert s; decide

theorem sig_pegs_cover (s : Fin 12) (q : Fin 4) :
    q = sigP s ∨ q = sigI s ∨ q = sigJ s ∨ q = sigK s := by
  revert s q; decide

theorem mkSig_spec (p i j : Fin 4) (hpi : p ≠ i) (hpj : p ≠ j) (hij : i ≠ j) :
    sigP (mkSig p i j) = p ∧
    ((sigI (mkSig p i j) = i ∧ sigJ (mkSig p i j) = j) ∨
     (sigI (mkSig p i j) = j ∧ sigJ (mkSig p i j) = i)) := by
  revert p i j hpi hpj hij; decide

theorem partA_disjoint_partB (π : Fin 3) : Disjoint (partA π) (partB π) := by
  revert π; decide

theorem partA_union_partB (π : Fin 3) : partA π ∪ partB π = Finset.univ := by
  revert π; decide

theorem sigPart_sides (s : Fin 12) :
    (({sigP s, sigK s} : Finset (Fin 4)) = partA (sigPart s) ∧
      ({sigI s, sigJ s} : Finset (Fin 4)) = partB (sigPart s)) ∨
    (({sigP s, sigK s} : Finset (Fin 4)) = partB (sigPart s) ∧
      ({sigI s, sigJ s} : Finset (Fin 4)) = partA (sigPart s)) := by
  revert s; decide

theorem sigPart_eq_pair_structure (s₁ s₂ : Fin 12) (hne : s₁ ≠ s₂)
    (hp : sigPart s₁ = sigPart s₂) :
    (sigI s₁ = sigI s₂ ∧ sigJ s₁ = sigJ s₂ ∧ sigP s₁ = sigK s₂ ∧ sigP s₂ = sigK s₁) ∨
    (sigP s₁ ≠ sigP s₂ ∧ sigK s₁ ≠ sigK s₂ ∧
      sigP s₁ ≠ sigK s₁ ∧ sigP s₂ ≠ sigK s₂ ∧
      ((sigI s₂ = sigP s₁ ∧ sigJ s₂ = sigK s₁) ∨ (sigI s₂ = sigK s₁ ∧ sigJ s₂ = sigP s₁)) ∧
      ((sigI s₁ = sigP s₂ ∧ sigJ s₁ = sigK s₂) ∨ (sigI s₁ = sigK s₂ ∧ sigJ s₁ = sigP s₂))) := by
  revert s₁ s₂ hne hp; decide

theorem disjoint_pairs_hit_part (p i r j : Fin 4)
    (hpi : p ≠ i) (hrj : r ≠ j)
    (hdisj : Disjoint ({p, i} : Finset (Fin 4)) {r, j}) :
    ∃ π : Fin 3,
      (({p, j} : Finset (Fin 4)) = partA π ∧ ({r, i} : Finset (Fin 4)) = partB π) ∨
      (({r, i} : Finset (Fin 4)) = partA π ∧ ({p, j} : Finset (Fin 4)) = partB π) := by
  revert p i r j hpi hrj hdisj; decide

/-! ## Realized signatures, bad centers, and conflict lemmas (C1–C5) -/

/-- Signature `s = (p, {i, j})` is realized on board `B` by a doubleton on `p`
equal to the sum of two singletons on `i` and `j`. -/
def RealizesSig {a : Fin 4 → ℕ} {q : ℕ} (B : Board 4 a q) (s : Fin 12) : Prop :=
  ∃ (cp : Fin (a (sigP s))) (ci : Fin (a (sigI s))) (cj : Fin (a (sigJ s))),
    (B.colorClass (sigP s) cp).card = 2 ∧
    (B.colorClass (sigI s) ci).card = 1 ∧
    (B.colorClass (sigJ s) cj).card = 1 ∧
    ∀ r : Fin q, B.colorInd (sigP s) cp r = B.colorInd (sigI s) ci r + B.colorInd (sigJ s) cj r

/-- A center `z ∈ T` is *bad* if two of its spokes have disjoint 2-element supports. -/
def IsBadCenter {a : Fin 4 → ℕ} {q : ℕ} (B : Board 4 a q) (z : Fin q) : Prop :=
  B.IsCenter z ∧
    ∃ p i r j : Fin 4,
      p ∈ B.NSet i z ∧ r ∈ B.NSet j z ∧ Disjoint ({p, i} : Finset (Fin 4)) {r, j}

/-- Center `z ∈ T` *hits* bipartition `π : Fin 3` via disjoint spokes `p → i`, `r → j`
with `{p, j} = partA π` and `{r, i} = partB π`. -/
def CenterHitsPart {a : Fin 4 → ℕ} {q : ℕ} (B : Board 4 a q) (z : Fin q) (π : Fin 3) : Prop :=
  B.IsCenter z ∧
    ∃ p i r j : Fin 4,
      p ∈ B.NSet i z ∧ r ∈ B.NSet j z ∧
      Disjoint ({p, i} : Finset (Fin 4)) {r, j} ∧
      ({p, j} : Finset (Fin 4)) = partA π ∧ ({r, i} : Finset (Fin 4)) = partB π

theorem badCenter_exists_hit {a : Fin 4 → ℕ} {q : ℕ} {B : Board 4 a q} {z : Fin q}
    (hz : IsBadCenter B z) :
    ∃ π : Fin 3, CenterHitsPart B z π := by
  rcases hz with ⟨hc, p, i, r, j, hp, hr, hdisj⟩
  have hpi : p ≠ i := mem_NSet_ne hp
  have hrj : r ≠ j := mem_NSet_ne hr
  obtain ⟨π, hπ⟩ := disjoint_pairs_hit_part p i r j hpi hrj hdisj
  rcases hπ with ⟨hA, hB⟩ | ⟨hA, hB⟩
  · exact ⟨π, hc, p, i, r, j, hp, hr, hdisj, hA, hB⟩
  · exact ⟨π, hc, r, j, p, i, hr, hp, hdisj.symm, hA, hB⟩

/-- Helper: sum of `f` over `Fin 4` when `a, b, c, d` are pairwise distinct. -/
theorem sum_fin4_distinct {M : Type*} [AddCommMonoid M] (f : Fin 4 → M)
    {p0 p1 p2 p3 : Fin 4}
    (h01 : p0 ≠ p1) (h02 : p0 ≠ p2) (h03 : p0 ≠ p3)
    (h12 : p1 ≠ p2) (h13 : p1 ≠ p3) (h23 : p2 ≠ p3) :
    ∑ q : Fin 4, f q = f p0 + f p1 + f p2 + f p3 := by
  have huniv : (Finset.univ : Finset (Fin 4)) = {p0, p1, p2, p3} := by
    revert p0 p1 p2 p3 h01 h02 h03 h12 h13 h23; decide
  rw [huniv]
  rw [Finset.sum_insert (by simp [h01, h02, h03])]
  rw [Finset.sum_insert (by simp [h12, h13])]
  rw [Finset.sum_insert (by simp [h23])]
  rw [Finset.sum_singleton]
  ac_rfl

/-- Helper: build a HammingVertex from 4 distinct peg assignments. -/
private def mkVertex4 {a : Fin 4 → ℕ}
    {p0 p1 p2 p3 : Fin 4}
    (c0 : Fin (a p0)) (c1 : Fin (a p1)) (c2 : Fin (a p2)) (c3 : Fin (a p3))
    (hcov : ∀ q : Fin 4, q = p0 ∨ q = p1 ∨ q = p2 ∨ q = p3) : HammingVertex 4 a :=
  fun q =>
    if h0 : q = p0 then h0 ▸ c0
    else if h1 : q = p1 then h1 ▸ c1
    else if h2 : q = p2 then h2 ▸ c2
    else
      have h3 : q = p3 := by
        rcases hcov q with h | h | h | h
        · exact False.elim (h0 h)
        · exact False.elim (h1 h)
        · exact False.elim (h2 h)
        · exact h
      h3 ▸ c3

private theorem mkVertex4_apply0 {a : Fin 4 → ℕ} {p0 p1 p2 p3 : Fin 4}
    (c0 : Fin (a p0)) (c1 : Fin (a p1)) (c2 : Fin (a p2)) (c3 : Fin (a p3))
    (hcov : ∀ q : Fin 4, q = p0 ∨ q = p1 ∨ q = p2 ∨ q = p3) :
    mkVertex4 c0 c1 c2 c3 hcov p0 = c0 := by
  simp [mkVertex4]

private theorem mkVertex4_apply1 {a : Fin 4 → ℕ} {p0 p1 p2 p3 : Fin 4}
    (h01 : p0 ≠ p1)
    (c0 : Fin (a p0)) (c1 : Fin (a p1)) (c2 : Fin (a p2)) (c3 : Fin (a p3))
    (hcov : ∀ q : Fin 4, q = p0 ∨ q = p1 ∨ q = p2 ∨ q = p3) :
    mkVertex4 c0 c1 c2 c3 hcov p1 = c1 := by
  simp [mkVertex4, h01.symm]

private theorem mkVertex4_apply2 {a : Fin 4 → ℕ} {p0 p1 p2 p3 : Fin 4}
    (h02 : p0 ≠ p2) (h12 : p1 ≠ p2)
    (c0 : Fin (a p0)) (c1 : Fin (a p1)) (c2 : Fin (a p2)) (c3 : Fin (a p3))
    (hcov : ∀ q : Fin 4, q = p0 ∨ q = p1 ∨ q = p2 ∨ q = p3) :
    mkVertex4 c0 c1 c2 c3 hcov p2 = c2 := by
  simp [mkVertex4, h02.symm, h12.symm]

private theorem mkVertex4_apply3 {a : Fin 4 → ℕ} {p0 p1 p2 p3 : Fin 4}
    (h03 : p0 ≠ p3) (h13 : p1 ≠ p3) (h23 : p2 ≠ p3)
    (c0 : Fin (a p0)) (c1 : Fin (a p1)) (c2 : Fin (a p2)) (c3 : Fin (a p3))
    (hcov : ∀ q : Fin 4, q = p0 ∨ q = p1 ∨ q = p2 ∨ q = p3) :
    mkVertex4 c0 c1 c2 c3 hcov p3 = c3 := by
  simp [mkVertex4, h03.symm, h13.symm, h23.symm]

private theorem colorInd_cast {d : ℕ} {a : Fin d → ℕ} {q : ℕ}
    (B : Board d a q) {p₁ p₂ : Fin d} (h : p₁ = p₂) (c : Fin (a p₁)) (r : Fin q) :
    B.colorInd p₂ (h ▸ c) r = B.colorInd p₁ c r := by
  subst h; rfl

private theorem colorClass_cast {d : ℕ} {a : Fin d → ℕ} {q : ℕ}
    (B : Board d a q) {p₁ p₂ : Fin d} (h : p₁ = p₂) (c : Fin (a p₁)) :
    B.colorClass p₂ (h ▸ c) = B.colorClass p₁ c := by
  subst h; rfl

/-- Realized signatures finset on board `B`. -/
noncomputable def realizedSigs {a : Fin 4 → ℕ} {q : ℕ} (B : Board 4 a q) : Finset (Fin 12) := by
  classical
  exact Finset.univ.filter (fun s : Fin 12 => RealizesSig B s)

theorem mem_realizedSigs_iff {a : Fin 4 → ℕ} {q : ℕ} (B : Board 4 a q) (s : Fin 12) :
    s ∈ realizedSigs B ↔ RealizesSig B s := by
  classical
  simp [realizedSigs]

/-- **Lemma C1**: If all three pegs of signature `s` miss a color, `s` cannot be realized. -/
theorem not_realizesSig_of_all_missing {a : Fin 4 → ℕ} {q : ℕ}
    (B : Board 4 a q) (ha : ∀ i, 1 ≤ a i) (hB : B.Resolves)
    (s : Fin 12)
    (hmp : missingPeg B (sigP s) = true)
    (hmi : missingPeg B (sigI s) = true)
    (hmj : missingPeg B (sigJ s) = true) :
    ¬ RealizesSig B s := by
  rintro ⟨cp, ci, cj, hcp, -, -, hsum⟩
  obtain ⟨ep, hep⟩ := (missingPeg_eq_true_iff B (sigP s)).mp hmp
  obtain ⟨ei, hei⟩ := (missingPeg_eq_true_iff B (sigI s)).mp hmi
  obtain ⟨ej, hej⟩ := (missingPeg_eq_true_iff B (sigJ s)).mp hmj
  let ck : Fin (a (sigK s)) := ⟨0, ha (sigK s)⟩
  obtain ⟨hpi, hpj, hpk, hij, hik, hjk⟩ := sig_pegs_distinct s
  have hcov := sig_pegs_cover s
  let x := mkVertex4 cp ei ej ck hcov
  let y := mkVertex4 ep ci cj ck hcov
  have hxy : x = y := by
    apply hB
    intro r
    have hZ : (B.agreements x r : ℤ) = (B.agreements y r : ℤ) := by
      rw [B.agreements_eq_sum_colorInd, B.agreements_eq_sum_colorInd]
      rw [sum_fin4_distinct _ hpi hpj hpk hij hik hjk,
          sum_fin4_distinct _ hpi hpj hpk hij hik hjk]
      simp only [x, y,
        mkVertex4_apply0, mkVertex4_apply1 hpi, mkVertex4_apply2 hpj hij,
        mkVertex4_apply3 hpk hik hjk]
      rw [colorInd_of_empty hep, colorInd_of_empty hei, colorInd_of_empty hej, hsum r]
      ring
    exact Int.ofNat.inj hZ
  have hpeq : cp = ep := by
    have := congrFun hxy (sigP s)
    simpa [x, y, mkVertex4_apply0] using this
  rw [hpeq, hep] at hcp
  simp at hcp

/-- **Lemmas C2 & C3**: Any two distinct signatures in the same missing-color clique `K(m, π)`
cannot both be realized on a resolving board. -/
theorem not_both_realizesSig_inClique {a : Fin 4 → ℕ} {q : ℕ}
    (B : Board 4 a q) (hB : B.Resolves)
    (π : Fin 3) {s₁ s₂ : Fin 12} (hne : s₁ ≠ s₂)
    (hc1 : inClique (missingMask B) π s₁ = true)
    (hc2 : inClique (missingMask B) π s₂ = true) :
    ¬ (RealizesSig B s₁ ∧ RealizesSig B s₂) := by
  rintro ⟨⟨cp1, ci1, cj1, hcp1, hci1, hcj1, hsum1⟩, ⟨cp2, ci2, cj2, hcp2, hci2, hcj2, hsum2⟩⟩
  simp only [inClique, Bool.and_eq_true, beq_iff_eq, missingMask] at hc1 hc2
  obtain ⟨hp1, hmk1⟩ := hc1
  obtain ⟨hp2, hmk2⟩ := hc2
  obtain ⟨ek1, hek1⟩ := (missingPeg_eq_true_iff B (sigK s₁)).mp hmk1
  obtain ⟨ek2, hek2⟩ := (missingPeg_eq_true_iff B (sigK s₂)).mp hmk2
  obtain ⟨hpi1, hpj1, hpk1, hij1, hik1, hjk1⟩ := sig_pegs_distinct s₁
  have hcov1 := sig_pegs_cover s₁
  rcases sigPart_eq_pair_structure s₁ s₂ hne (hp1.trans hp2.symm) with
    ⟨hI, hJ, hP1K2, hP2K1⟩ | ⟨hP12, hK12, hP1K1, hP2K2, h2side, h1side⟩
  · -- Lemma C2 (same side): P1 + K1(0) + I2 + J2 = K2(0) + P2 + I1 + J1
    -- Here sigP s₁ = sigK s₂, sigK s₁ = sigP s₂, sigI s₁ = sigI s₂, sigJ s₁ = sigJ s₂
    let ci2' : Fin (a (sigI s₁)) := hI ▸ ci2
    let cj2' : Fin (a (sigJ s₁)) := hJ ▸ cj2
    let ek2' : Fin (a (sigP s₁)) := hP1K2.symm ▸ ek2
    let cp2' : Fin (a (sigK s₁)) := hP2K1 ▸ cp2
    let x := mkVertex4 cp1 ci2' cj2' ek1 hcov1
    let y := mkVertex4 ek2' ci1 cj1 cp2' hcov1
    have hxy : x = y := by
      apply hB
      intro r
      have hZ : (B.agreements x r : ℤ) = (B.agreements y r : ℤ) := by
        rw [B.agreements_eq_sum_colorInd, B.agreements_eq_sum_colorInd]
        rw [sum_fin4_distinct _ hpi1 hpj1 hpk1 hij1 hik1 hjk1,
            sum_fin4_distinct _ hpi1 hpj1 hpk1 hij1 hik1 hjk1]
        simp only [x, y,
          mkVertex4_apply0, mkVertex4_apply1 hpi1, mkVertex4_apply2 hpj1 hij1,
          mkVertex4_apply3 hpk1 hik1 hjk1]
        have hIndI : B.colorInd (sigI s₁) ci2' r = B.colorInd (sigI s₂) ci2 r :=
          colorInd_cast B hI.symm ci2 r
        have hIndJ : B.colorInd (sigJ s₁) cj2' r = B.colorInd (sigJ s₂) cj2 r :=
          colorInd_cast B hJ.symm cj2 r
        have hIndP2 : B.colorInd (sigK s₁) cp2' r = B.colorInd (sigP s₂) cp2 r :=
          colorInd_cast B hP2K1 cp2 r
        have hIndK2 : B.colorInd (sigP s₁) ek2' r = B.colorInd (sigK s₂) ek2 r :=
          colorInd_cast B hP1K2.symm ek2 r
        rw [hIndI, hIndJ, hIndP2, hIndK2,
          colorInd_of_empty hek1, colorInd_of_empty hek2, hsum1 r, hsum2 r]
        ring
      exact Int.ofNat.inj hZ
    have hpeq : cp1 = ek2' := by
      have := congrFun hxy (sigP s₁)
      simpa [x, y, mkVertex4_apply0] using this
    have hcard0 : (B.colorClass (sigP s₁) ek2').card = 0 := by
      rw [colorClass_cast B hP1K2.symm ek2, hek2, Finset.card_empty]
    rw [hpeq] at hcp1
    omega
  · -- Lemma C3 (opposite sides): P1 + P2 + K1(0) + K2(0) = I1 + J1 + I2 + J2
    -- Note: {sigI s₁, sigJ s₁} = {sigP s₂, sigK s₂} and {sigI s₂, sigJ s₂} = {sigP s₁, sigK s₁}.
    -- So the 4 distinct pegs are p0 = sigP s₁, p1 = sigP s₂, p2 = sigK s₁, p3 = sigK s₂!
    -- Extract the singleton colors on each of the 4 pegs:
    have h1_extract :
        ∃ (cP2 : Fin (a (sigP s₂))) (cK2 : Fin (a (sigK s₂))),
          (B.colorClass (sigP s₂) cP2).card = 1 ∧
          (B.colorClass (sigK s₂) cK2).card = 1 ∧
          ∀ r, B.colorInd (sigP s₁) cp1 r =
            B.colorInd (sigP s₂) cP2 r + B.colorInd (sigK s₂) cK2 r := by
      rcases h1side with ⟨hI1, hJ1⟩ | ⟨hI1, hJ1⟩
      · refine ⟨hI1 ▸ ci1, hJ1 ▸ cj1, ?_, ?_, ?_⟩
        · rw [colorClass_cast B hI1 ci1]; exact hci1
        · rw [colorClass_cast B hJ1 cj1]; exact hcj1
        · intro r
          rw [colorInd_cast B hI1 ci1 r, colorInd_cast B hJ1 cj1 r]
          exact hsum1 r
      · refine ⟨hJ1 ▸ cj1, hI1 ▸ ci1, ?_, ?_, ?_⟩
        · rw [colorClass_cast B hJ1 cj1]; exact hcj1
        · rw [colorClass_cast B hI1 ci1]; exact hci1
        · intro r
          rw [colorInd_cast B hJ1 cj1 r, colorInd_cast B hI1 ci1 r, hsum1 r]
          ring
    have h2_extract :
        ∃ (cP1 : Fin (a (sigP s₁))) (cK1 : Fin (a (sigK s₁))),
          (B.colorClass (sigP s₁) cP1).card = 1 ∧
          (B.colorClass (sigK s₁) cK1).card = 1 ∧
          ∀ r, B.colorInd (sigP s₂) cp2 r =
            B.colorInd (sigP s₁) cP1 r + B.colorInd (sigK s₁) cK1 r := by
      rcases h2side with ⟨hI2, hJ2⟩ | ⟨hI2, hJ2⟩
      · refine ⟨hI2 ▸ ci2, hJ2 ▸ cj2, ?_, ?_, ?_⟩
        · rw [colorClass_cast B hI2 ci2]; exact hci2
        · rw [colorClass_cast B hJ2 cj2]; exact hcj2
        · intro r
          rw [colorInd_cast B hI2 ci2 r, colorInd_cast B hJ2 cj2 r]
          exact hsum2 r
      · refine ⟨hJ2 ▸ cj2, hI2 ▸ ci2, ?_, ?_, ?_⟩
        · rw [colorClass_cast B hJ2 cj2]; exact hcj2
        · rw [colorClass_cast B hI2 ci2]; exact hci2
        · intro r
          rw [colorInd_cast B hJ2 cj2 r, colorInd_cast B hI2 ci2 r, hsum2 r]
          ring
    obtain ⟨cP2, cK2, -, -, hsum1'⟩ := h1_extract
    obtain ⟨cP1, cK1, hcP1, -, hsum2'⟩ := h2_extract
    have hP1K2 : sigP s₁ ≠ sigK s₂ := by
      rcases h1side with ⟨hI1, hJ1⟩ | ⟨hI1, hJ1⟩
      · exact hJ1 ▸ hpj1
      · exact hI1 ▸ hpi1
    have hP2K1 : sigP s₂ ≠ sigK s₁ := by
      obtain ⟨hpi2, hpj2, -, -, -, -⟩ := sig_pegs_distinct s₂
      rcases h2side with ⟨hI2, hJ2⟩ | ⟨hI2, hJ2⟩
      · exact hJ2 ▸ hpj2
      · exact hI2 ▸ hpi2
    have hcov : ∀ q : Fin 4, q = sigP s₁ ∨ q = sigP s₂ ∨ q = sigK s₁ ∨ q = sigK s₂ := by
      intro q
      rcases hcov1 q with h | h | h | h
      · exact Or.inl h
      · rcases h1side with ⟨hI1, _⟩ | ⟨hI1, _⟩
        · exact Or.inr (Or.inl (hI1 ▸ h))
        · exact Or.inr (Or.inr (Or.inr (hI1 ▸ h)))
      · rcases h1side with ⟨_, hJ1⟩ | ⟨_, hJ1⟩
        · exact Or.inr (Or.inr (Or.inr (hJ1 ▸ h)))
        · exact Or.inr (Or.inl (hJ1 ▸ h))
      · exact Or.inr (Or.inr (Or.inl h))
    let x := mkVertex4 cp1 cp2 ek1 ek2 hcov
    let y := mkVertex4 cP1 cP2 cK1 cK2 hcov
    have hxy : x = y := by
      apply hB
      intro r
      have hZ : (B.agreements x r : ℤ) = (B.agreements y r : ℤ) := by
        rw [B.agreements_eq_sum_colorInd, B.agreements_eq_sum_colorInd]
        rw [sum_fin4_distinct _ hP12 hP1K1 hP1K2 hP2K1 hP2K2 hK12,
            sum_fin4_distinct _ hP12 hP1K1 hP1K2 hP2K1 hP2K2 hK12]
        simp only [x, y,
          mkVertex4_apply0, mkVertex4_apply1 hP12, mkVertex4_apply2 hP1K1 hP2K1,
          mkVertex4_apply3 hP1K2 hP2K2 hK12]
        rw [colorInd_of_empty hek1, colorInd_of_empty hek2, hsum1' r, hsum2' r]
        ring
      exact Int.ofNat.inj hZ
    have hpeq : cp1 = cP1 := by
      have := congrFun hxy (sigP s₁)
      simpa [x, y, mkVertex4_apply0] using this
    rw [hpeq] at hcp1
    omega

/-- Helper: extract the disjoint-mask color assignment on `(partA π, partB π)` from
a center `z` hitting partition `π`. -/
private theorem centerHitsPart_assignment {a : Fin 4 → ℕ} {q : ℕ}
    {B : Board 4 a q} {z : Fin q} {π : Fin 3} (hz : CenterHitsPart B z π) :
    ∃ (f : ∀ p : Fin 4, p ∈ partA π → Fin (a p))
      (g : ∀ p : Fin 4, p ∈ partB π → Fin (a p))
      (pA : Fin 4) (hpA : pA ∈ partA π) (pB : Fin 4) (hpB : pB ∈ partB π)
      (x y : Fin q),
      B.IsDoubletonEdge pA z x ∧ B.IsDoubletonEdge pB z y ∧ x ≠ y ∧
      f pA hpA = B z pA ∧ g pB hpB = B z pB ∧
      (∀ q' hq', (B.colorClass q' (f q' hq')).card = if q' = pA then 2 else 1) ∧
      (∀ q' hq', (B.colorClass q' (g q' hq')).card = if q' = pB then 2 else 1) ∧
      (∀ r : Fin q,
        (∑ q' ∈ (partA π).attach, B.colorInd q'.1 (f q'.1 q'.2) r) =
        (∑ q' ∈ (partB π).attach, B.colorInd q'.1 (g q'.1 q'.2) r)) := by
  rcases hz with ⟨hc, p, i, r, j, hp, hr, hdisj, hA, hB⟩
  obtain ⟨x, hed_p, hx⟩ := (mem_NSet_of_center hc p).mp hp
  obtain ⟨y, hed_r, hy⟩ := (mem_NSet_of_center hc r).mp hr
  have hpi : p ≠ i := mem_NSet_ne hp
  have hrj : r ≠ j := mem_NSet_ne hr
  have hpj : p ≠ j := by
    intro h; subst h
    exact (Finset.disjoint_left.mp hdisj) (a := p) (by simp) (by simp)
  have hri : r ≠ i := by
    intro h; subst h
    exact (Finset.disjoint_left.mp hdisj) (a := r) (by simp) (by simp)
  have hij : i ≠ j := by
    intro h; subst h
    exact (Finset.disjoint_left.mp hdisj) (a := i) (by simp) (by simp)
  have hxy : x ≠ y := by
    intro h; subst h
    exact hij (isTyped_unique hx hy)
  have hpA : p ∈ partA π := by rw [← hA]; simp
  have hjA : j ∈ partA π := by rw [← hA]; simp
  have hrB : r ∈ partB π := by rw [← hB]; simp
  have hiB : i ∈ partB π := by rw [← hB]; simp
  let f : ∀ q' : Fin 4, q' ∈ partA π → Fin (a q') := fun q' hq' =>
    if h : q' = p then h ▸ B z p
    else
      have hqj : q' = j := by
        rw [← hA] at hq'
        rcases Finset.mem_insert.mp hq' with rfl | h'
        · exact False.elim (h rfl)
        · exact Finset.mem_singleton.mp h'
      hqj ▸ B y j
  let g : ∀ q' : Fin 4, q' ∈ partB π → Fin (a q') := fun q' hq' =>
    if h : q' = r then h ▸ B z r
    else
      have hqi : q' = i := by
        rw [← hB] at hq'
        rcases Finset.mem_insert.mp hq' with rfl | h'
        · exact False.elim (h rfl)
        · exact Finset.mem_singleton.mp h'
      hqi ▸ B x i
  refine ⟨f, g, p, hpA, r, hrB, x, y, hed_p, hed_r, hxy, ?_, ?_, ?_, ?_, ?_⟩
  · simp [f]
  · simp [g]
  · intro q' hq'
    by_cases hqp : q' = p
    · subst hqp
      simp only [f, ↓reduceDIte, ↓reduceIte]
      exact isDoubletonEdge_card_eq_two hed_p
    · have hqj : q' = j := by
        rw [← hA] at hq'
        rcases Finset.mem_insert.mp hq' with rfl | h'
        · exact False.elim (hqp rfl)
        · exact Finset.mem_singleton.mp h'
      subst hqj
      simp only [f, hqp, ↓reduceDIte, ↓reduceIte]
      exact isTyped_singleton_card hy
  · intro q' hq'
    by_cases hqr : q' = r
    · subst hqr
      simp only [g, ↓reduceDIte, ↓reduceIte]
      exact isDoubletonEdge_card_eq_two hed_r
    · have hqi : q' = i := by
        rw [← hB] at hq'
        rcases Finset.mem_insert.mp hq' with rfl | h'
        · exact False.elim (hqr rfl)
        · exact Finset.mem_singleton.mp h'
      subst hqi
      simp only [g, hqr, ↓reduceDIte, ↓reduceIte]
      exact isTyped_singleton_card hx
  · intro row
    have hsumA :
        ∑ q' ∈ (partA π).attach, B.colorInd q'.1 (f q'.1 q'.2) row =
          B.colorInd p (B z p) row + B.colorInd j (B y j) row := by
      have hatt : (partA π).attach = {⟨p, hpA⟩, ⟨j, hjA⟩} := by
        ext ⟨q', hq'⟩
        simp only [Finset.mem_attach, Finset.mem_insert, Finset.mem_singleton, Subtype.mk.injEq,
          true_iff]
        rw [← hA] at hq'
        simpa using hq'
      rw [hatt, Finset.sum_pair (by intro h; exact hpj (congrArg Subtype.val h))]
      simp [f, hpj.symm]
    have hsumB :
        ∑ q' ∈ (partB π).attach, B.colorInd q'.1 (g q'.1 q'.2) row =
          B.colorInd r (B z r) row + B.colorInd i (B x i) row := by
      have hatt : (partB π).attach = {⟨r, hrB⟩, ⟨i, hiB⟩} := by
        ext ⟨q', hq'⟩
        simp only [Finset.mem_attach, Finset.mem_insert, Finset.mem_singleton, Subtype.mk.injEq,
          true_iff]
        rw [← hB] at hq'
        simpa using hq'
      rw [hatt, Finset.sum_pair (by intro h; exact hri (congrArg Subtype.val h))]
      simp [g, hri.symm]
    rw [hsumA, hsumB]
    rw [colorInd_of_doubleton hed_p, colorInd_of_singleton (isTyped_singleton_card hy),
        colorInd_of_doubleton hed_r, colorInd_of_singleton (isTyped_singleton_card hx)]
    ring

/-- **Lemma C5**: Each bipartition `π : Fin 3` is hit by at most one bad center. -/
theorem centerHitsPart_unique (hc : CoreContract) {a : Fin 4 → ℕ} {q : ℕ}
    (B : Board 4 a q) (ha : ∀ i, 1 ≤ a i) (hB : B.Resolves)
    {π : Fin 3} {z₁ z₂ : Fin q}
    (h1 : CenterHitsPart B z₁ π) (h2 : CenterHitsPart B z₂ π) :
    z₁ = z₂ := by
  obtain ⟨f₁, g₁, pA₁, hpA₁, pB₁, hpB₁, x₁, y₁, hedA₁, hedB₁, hxy₁, hfA₁, hgB₁, hcf₁, hcg₁, hs₁⟩ :=
    centerHitsPart_assignment h1
  obtain ⟨f₂, g₂, pA₂, hpA₂, pB₂, hpB₂, x₂, y₂, hedA₂, hedB₂, _, hfA₂, hgB₂, hcf₂, hcg₂, hs₂⟩ :=
    centerHitsPart_assignment h2
  obtain ⟨hf_eq, hg_eq⟩ :=
    hc.disjoint_mask_unique B ha hB (partA_disjoint_partB π) f₁ f₂ g₁ g₂ hs₁ hs₂
  have hpA_eq : pA₁ = pA₂ := by
    have h1c := hcf₁ pA₁ hpA₁
    have h2c := hcf₂ pA₁ hpA₁
    rw [← hf_eq pA₁ hpA₁] at h2c
    simp only [↓reduceIte] at h1c
    split_ifs at h2c with heq
    · exact heq
    · omega
  have hpB_eq : pB₁ = pB₂ := by
    have h1c := hcg₁ pB₁ hpB₁
    have h2c := hcg₂ pB₁ hpB₁
    rw [← hg_eq pB₁ hpB₁] at h2c
    simp only [↓reduceIte] at h1c
    split_ifs at h2c with heq
    · exact heq
    · omega
  subst hpA_eq; subst hpB_eq
  have hcolA : B z₁ pA₁ = B z₂ pA₁ := by
    rw [← hfA₁, ← hfA₂, hf_eq pA₁ hpA₁]
  have hcolB : B z₁ pB₁ = B z₂ pB₁ := by
    rw [← hgB₁, ← hgB₂, hg_eq pB₁ hpB₁]
  have hz₂_in_A : z₂ ∈ ({z₁, x₁} : Finset (Fin q)) := by
    rw [← hedA₁.2, hcolA]
    exact mem_colorClass_self B pA₁ z₂
  have hz₂_in_B : z₂ ∈ ({z₁, y₁} : Finset (Fin q)) := by
    rw [← hedB₁.2, hcolB]
    exact mem_colorClass_self B pB₁ z₂
  rcases Finset.mem_insert.mp hz₂_in_A with rfl | hx
  · rfl
  · rcases Finset.mem_insert.mp hz₂_in_B with rfl | hy
    · rfl
    · have h1' : z₂ = x₁ := Finset.mem_singleton.mp hx
      have h2' : z₂ = y₁ := Finset.mem_singleton.mp hy
      exact False.elim (hxy₁ (h1'.symm.trans h2'))

/-- **Lemma C4**: If some center `z` hits partition `π` and signature `s` lies in
`inClique (missingMask B) π`, then `s` cannot be realized on `B`. -/
theorem not_realizesSig_of_hit_inClique (hc : CoreContract) {a : Fin 4 → ℕ} {q : ℕ}
    (B : Board 4 a q) (ha : ∀ i, 1 ≤ a i) (hB : B.Resolves)
    {z : Fin q} {π : Fin 3} (hz : CenterHitsPart B z π)
    {s : Fin 12} (hcliq : inClique (missingMask B) π s = true) :
    ¬ RealizesSig B s := by
  rintro ⟨cp, ci, cj, -, -, -, hsum⟩
  simp only [inClique, Bool.and_eq_true, beq_iff_eq, missingMask] at hcliq
  obtain ⟨hsp, hmk⟩ := hcliq
  obtain ⟨ek, hek⟩ := (missingPeg_eq_true_iff B (sigK s)).mp hmk
  obtain ⟨f₁, g₁, _, _, _, _, _, _, _, _, _, _, _, hcf₁, hcg₁, hs₁⟩ :=
    centerHitsPart_assignment hz
  obtain ⟨hpi, hpj, hpk, hij, hik, hjk⟩ := sig_pegs_distinct s
  have hside := sigPart_sides s
  rw [hsp] at hside
  rcases hside with ⟨hPK, hIJ⟩ | ⟨hPK, hIJ⟩
  · -- {sigP s, sigK s} = partA π and {sigI s, sigJ s} = partB π
    have hpA : sigP s ∈ partA π := by rw [← hPK]; simp
    have hkA : sigK s ∈ partA π := by rw [← hPK]; simp
    have hiB : sigI s ∈ partB π := by rw [← hIJ]; simp
    have hjB : sigJ s ∈ partB π := by rw [← hIJ]; simp
    let f₂ : ∀ q' : Fin 4, q' ∈ partA π → Fin (a q') := fun q' hq' =>
      if h : q' = sigP s then h ▸ cp
      else
        have hqk : q' = sigK s := by
          rw [← hPK] at hq'
          rcases Finset.mem_insert.mp hq' with rfl | h'
          · exact False.elim (h rfl)
          · exact Finset.mem_singleton.mp h'
        hqk ▸ ek
    let g₂ : ∀ q' : Fin 4, q' ∈ partB π → Fin (a q') := fun q' hq' =>
      if h : q' = sigI s then h ▸ ci
      else
        have hqj : q' = sigJ s := by
          rw [← hIJ] at hq'
          rcases Finset.mem_insert.mp hq' with rfl | h'
          · exact False.elim (h rfl)
          · exact Finset.mem_singleton.mp h'
        hqj ▸ cj
    have hs₂ : ∀ r : Fin q,
        (∑ q' ∈ (partA π).attach, B.colorInd q'.1 (f₂ q'.1 q'.2) r) =
        (∑ q' ∈ (partB π).attach, B.colorInd q'.1 (g₂ q'.1 q'.2) r) := by
      intro r
      have hAatt : (partA π).attach = {⟨sigP s, hpA⟩, ⟨sigK s, hkA⟩} := by
        ext ⟨q', hq'⟩
        simp only [Finset.mem_attach, Finset.mem_insert, Finset.mem_singleton, Subtype.mk.injEq,
          true_iff]
        rw [← hPK] at hq'; simpa using hq'
      have hBatt : (partB π).attach = {⟨sigI s, hiB⟩, ⟨sigJ s, hjB⟩} := by
        ext ⟨q', hq'⟩
        simp only [Finset.mem_attach, Finset.mem_insert, Finset.mem_singleton, Subtype.mk.injEq,
          true_iff]
        rw [← hIJ] at hq'; simpa using hq'
      rw [hAatt, Finset.sum_pair (by intro h; exact hpk (congrArg Subtype.val h)),
          hBatt, Finset.sum_pair (by intro h; exact hij (congrArg Subtype.val h))]
      simp only [f₂, g₂, ↓reduceDIte, hpk.symm, hij.symm]
      rw [colorInd_of_empty hek, add_zero]
      exact hsum r
    obtain ⟨hf_eq, -⟩ :=
      hc.disjoint_mask_unique B ha hB (partA_disjoint_partB π) f₁ f₂ g₁ g₂ hs₁ hs₂
    have hk_eq : f₁ (sigK s) hkA = ek := by
      have := hf_eq (sigK s) hkA
      simpa [f₂, hpk.symm] using this
    have hcard := hcf₁ (sigK s) hkA
    rw [hk_eq, hek, Finset.card_empty] at hcard
    split_ifs at hcard
  · -- {sigP s, sigK s} = partB π and {sigI s, sigJ s} = partA π
    have hiA : sigI s ∈ partA π := by rw [← hIJ]; simp
    have hjA : sigJ s ∈ partA π := by rw [← hIJ]; simp
    have hpB : sigP s ∈ partB π := by rw [← hPK]; simp
    have hkB : sigK s ∈ partB π := by rw [← hPK]; simp
    let f₂ : ∀ q' : Fin 4, q' ∈ partA π → Fin (a q') := fun q' hq' =>
      if h : q' = sigI s then h ▸ ci
      else
        have hqj : q' = sigJ s := by
          rw [← hIJ] at hq'
          rcases Finset.mem_insert.mp hq' with rfl | h'
          · exact False.elim (h rfl)
          · exact Finset.mem_singleton.mp h'
        hqj ▸ cj
    let g₂ : ∀ q' : Fin 4, q' ∈ partB π → Fin (a q') := fun q' hq' =>
      if h : q' = sigP s then h ▸ cp
      else
        have hqk : q' = sigK s := by
          rw [← hPK] at hq'
          rcases Finset.mem_insert.mp hq' with rfl | h'
          · exact False.elim (h rfl)
          · exact Finset.mem_singleton.mp h'
        hqk ▸ ek
    have hs₂ : ∀ r : Fin q,
        (∑ q' ∈ (partA π).attach, B.colorInd q'.1 (f₂ q'.1 q'.2) r) =
        (∑ q' ∈ (partB π).attach, B.colorInd q'.1 (g₂ q'.1 q'.2) r) := by
      intro r
      have hAatt : (partA π).attach = {⟨sigI s, hiA⟩, ⟨sigJ s, hjA⟩} := by
        ext ⟨q', hq'⟩
        simp only [Finset.mem_attach, Finset.mem_insert, Finset.mem_singleton, Subtype.mk.injEq,
          true_iff]
        rw [← hIJ] at hq'; simpa using hq'
      have hBatt : (partB π).attach = {⟨sigP s, hpB⟩, ⟨sigK s, hkB⟩} := by
        ext ⟨q', hq'⟩
        simp only [Finset.mem_attach, Finset.mem_insert, Finset.mem_singleton, Subtype.mk.injEq,
          true_iff]
        rw [← hPK] at hq'; simpa using hq'
      rw [hAatt, Finset.sum_pair (by intro h; exact hij (congrArg Subtype.val h)),
          hBatt, Finset.sum_pair (by intro h; exact hpk (congrArg Subtype.val h))]
      simp only [f₂, g₂, ↓reduceDIte, hpk.symm, hij.symm]
      rw [colorInd_of_empty hek, add_zero]
      exact (hsum r).symm
    obtain ⟨-, hg_eq⟩ :=
      hc.disjoint_mask_unique B ha hB (partA_disjoint_partB π) f₁ f₂ g₁ g₂ hs₁ hs₂
    have hk_eq : g₁ (sigK s) hkB = ek := by
      have := hg_eq (sigK s) hkB
      simpa [g₂, hpk.symm] using this
    have hcard := hcg₁ (sigK s) hkB
    rw [hk_eq, hek, Finset.card_empty] at hcard
    split_ifs at hcard

/-! ## Purely algebraic signature + bad-center pool bound -/

/-- Signature price `u_σ = α_i + α_j`. -/
def sigPrice (α : Fin 4 → ℤ) (s : Fin 12) : ℤ :=
  α (sigI s) + α (sigJ s)

/-- Clique ceiling `max(β, max_{s ∈ K(m, π)} u_s)`. -/
def cliqueMax (u : Fin 12 → ℤ) (β : ℤ) (m : Fin 4 → Bool) (π : Fin 3) : ℤ :=
  (Finset.univ.filter (fun s : Fin 12 => inClique m π s = true)).fold max β u

/-- Purely algebraic upper bound on `∑_{s ∈ S} u_s + β · h(S)`. -/
def algebraicBudget (u : Fin 12 → ℤ) (β : ℤ) (m : Fin 4 → Bool) : ℤ :=
  (∑ s ∈ Finset.univ.filter (fun s : Fin 12 =>
      m (sigK s) = false ∧ !(m (sigP s) && m (sigI s) && m (sigJ s))), u s) +
    ∑ π : Fin 3, cliqueMax u β m π

private theorem le_fold_max_base {α : Type*} (s : Finset α) (b : ℤ) (f : α → ℤ) :
    b ≤ s.fold max b f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.fold_insert ha]
    exact ih.trans (le_max_right _ _)

private theorem le_fold_max_of_mem {α : Type*} {s : Finset α} {b : ℤ} {f : α → ℤ}
    {a : α} (ha : a ∈ s) :
    f a ≤ s.fold max b f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at ha
  | @insert x t hx ih =>
    rw [Finset.fold_insert hx]
    rcases Finset.mem_insert.mp ha with rfl | hat
    · exact le_max_left _ _
    · exact (ih hat).trans (le_max_right _ _)

/-- **Master Algebraic Pool Bound**: bounds `∑_{s realized} u_s + β * |H_centers|`
purely algebraically with zero `2^12` enumeration. -/
theorem sig_and_bad_centers_le_budget
    (hc : CoreContract) {a : Fin 4 → ℕ} {q : ℕ}
    (B : Board 4 a q) (ha : ∀ i, 1 ≤ a i) (hB : B.Resolves)
    (u : Fin 12 → ℤ) (hu : ∀ s, 0 ≤ u s) (β : ℤ) (hβ : 0 ≤ β)
    (H_centers : Finset (Fin q)) (hH : ∀ z ∈ H_centers, IsBadCenter B z) :
    (∑ s ∈ realizedSigs B, u s) +
      β * (H_centers.card : ℤ) ≤
      algebraicBudget u β (missingMask B) := by
  classical
  let m := missingMask B
  let S_all : Finset (Fin 12) := realizedSigs B
  let S_free : Finset (Fin 12) := S_all.filter (fun s => m (sigK s) = false)
  let S_cl : Fin 3 → Finset (Fin 12) := fun π => S_all.filter (fun s => inClique m π s = true)
  -- Partition S_all into S_free and the 3 disjoint cliques S_cl π
  have hpartS : S_all = S_free ∪ Finset.univ.biUnion S_cl := by
    ext s
    simp only [S_all, S_free, S_cl, Finset.mem_union, Finset.mem_filter, Finset.mem_biUnion,
      Finset.mem_univ, true_and, inClique, Bool.and_eq_true, beq_iff_eq]
    constructor
    · intro hs
      cases hm : m (sigK s)
      · exact Or.inl ⟨hs, rfl⟩
      · exact Or.inr ⟨sigPart s, hs, rfl, rfl⟩
    · rintro (⟨hs, _⟩ | ⟨_, hs, _, _⟩)
      · exact hs
      · exact hs
  have hdisj_fc : Disjoint S_free (Finset.univ.biUnion S_cl) := by
    rw [Finset.disjoint_left]
    intro s h1 h2
    simp only [S_free, S_cl, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and,
      inClique, Bool.and_eq_true, beq_iff_eq] at h1 h2
    rcases h2 with ⟨_, _, _, hm⟩
    rw [h1.2] at hm
    cases hm
  have hdisj_cl : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin 3))) S_cl := by
    intro π₁ _ π₂ _ hne
    change Disjoint (S_cl π₁) (S_cl π₂)
    rw [Finset.disjoint_left]
    intro s h1 h2
    simp only [S_cl, Finset.mem_filter, inClique, Bool.and_eq_true, beq_iff_eq] at h1 h2
    exact hne (h1.2.1.symm.trans h2.2.1)
  have hsumS :
      ∑ s ∈ S_all, u s = (∑ s ∈ S_free, u s) + ∑ π : Fin 3, ∑ s ∈ S_cl π, u s := by
    conv_lhs => rw [hpartS]
    rw [Finset.sum_union hdisj_fc, Finset.sum_biUnion hdisj_cl]
  -- Bound S_free using Lemma C1
  have hfree_sub :
      S_free ⊆ Finset.univ.filter (fun s : Fin 12 =>
        m (sigK s) = false ∧ !(m (sigP s) && m (sigI s) && m (sigJ s))) := by
    intro s hs
    simp only [S_free, S_all, Finset.mem_filter, Finset.mem_univ, true_and, mem_realizedSigs_iff] at hs ⊢
    refine ⟨hs.2, ?_⟩
    cases hp : m (sigP s) <;> cases hi : m (sigI s) <;> cases hj : m (sigJ s)
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · exact False.elim (not_realizesSig_of_all_missing B ha hB s hp hi hj hs.1)
  have hfree_le :
      ∑ s ∈ S_free, u s ≤
        ∑ s ∈ Finset.univ.filter (fun s : Fin 12 =>
          m (sigK s) = false ∧ !(m (sigP s) && m (sigI s) && m (sigJ s))), u s :=
    Finset.sum_le_sum_of_subset_of_nonneg hfree_sub (fun s _ _ => hu s)
  -- Bound H_centers.card by the number of hit partitions via Lemma C5
  let HitParts : Finset (Fin 3) := Finset.univ.filter (fun π => ∃ z, CenterHitsPart B z π)
  have hH_le_hit : H_centers.card ≤ HitParts.card := by
    let choosePart : Fin q → Fin 3 := fun z =>
      if h : IsBadCenter B z then Classical.choose (badCenter_exists_hit h) else 0
    refine Finset.card_le_card_of_injOn choosePart ?_ ?_
    · intro z hz
      have hbad := hH z hz
      rw [Finset.mem_coe, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      simp only [choosePart, hbad, ↓reduceDIte]
      exact ⟨z, Classical.choose_spec (badCenter_exists_hit hbad)⟩
    · intro z₁ hz₁ z₂ hz₂ heq
      have hb1 := hH z₁ hz₁
      have hb2 := hH z₂ hz₂
      simp only [choosePart, hb1, hb2, ↓reduceDIte] at heq
      have hh1 := Classical.choose_spec (badCenter_exists_hit hb1)
      have hh2 := Classical.choose_spec (badCenter_exists_hit hb2)
      rw [← heq] at hh2
      exact centerHitsPart_unique hc B ha hB hh1 hh2
  have hβH :
      β * (H_centers.card : ℤ) ≤
        ∑ π : Fin 3, (if ∃ z, CenterHitsPart B z π then β else 0) := by
    have h1 : β * (H_centers.card : ℤ) ≤ β * (HitParts.card : ℤ) :=
      mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hH_le_hit) hβ
    have h2 : β * (HitParts.card : ℤ) =
        ∑ π : Fin 3, (if ∃ z, CenterHitsPart B z π then β else 0) := by
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
        mul_comm]
    exact h1.trans_eq h2
  -- Bound each clique π + hit indicator by cliqueMax u β m π using Lemmas C2, C3, C4
  have hcl_le : ∀ π : Fin 3,
      (∑ s ∈ S_cl π, u s) + (if ∃ z, CenterHitsPart B z π then β else 0) ≤
        cliqueMax u β m π := by
    intro π
    by_cases hhit : ∃ z, CenterHitsPart B z π
    · rcases hhit with ⟨z, hz⟩
      have hemp : S_cl π = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro s hs
        simp only [S_cl, S_all, Finset.mem_filter, mem_realizedSigs_iff] at hs
        exact not_realizesSig_of_hit_inClique hc B ha hB hz hs.2 hs.1
      rw [hemp, Finset.sum_empty, zero_add]
      have hex : ∃ z, CenterHitsPart B z π := ⟨z, hz⟩
      simp only [hex, ↓reduceIte]
      exact le_fold_max_base _ _ _
    · simp only [hhit, ↓reduceIte, add_zero]
      have hcard : (S_cl π).card ≤ 1 := by
        rw [Finset.card_le_one]
        intro s₁ hs₁ s₂ hs₂
        by_contra hne
        simp only [S_cl, S_all, Finset.mem_filter, mem_realizedSigs_iff] at hs₁ hs₂
        exact not_both_realizesSig_inClique B hB π hne hs₁.2 hs₂.2 ⟨hs₁.1, hs₂.1⟩
      rcases Finset.eq_empty_or_nonempty (S_cl π) with hemp | ⟨s₀, hs₀⟩
      · rw [hemp, Finset.sum_empty]
        exact hβ.trans (le_fold_max_base _ _ _)
      · have hsing : S_cl π = {s₀} := by
          ext s
          simp only [Finset.mem_singleton]
          constructor
          · intro hs
            exact Finset.card_le_one.mp hcard s hs s₀ hs₀
          · rintro rfl; exact hs₀
        rw [hsing, Finset.sum_singleton]
        have hs₀_in : s₀ ∈ Finset.univ.filter (fun s : Fin 12 => inClique m π s = true) := by
          simp only [S_cl, Finset.mem_filter] at hs₀
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact hs₀.2
        exact le_fold_max_of_mem hs₀_in
  -- Combine everything
  unfold algebraicBudget
  have hsum_cl :
      (∑ π : Fin 3, ∑ s ∈ S_cl π, u s) +
        (∑ π : Fin 3, (if ∃ z, CenterHitsPart B z π then β else 0)) ≤
      ∑ π : Fin 3, cliqueMax u β m π := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum (fun π _ => hcl_le π)
  have hcomb :
      (∑ s ∈ S_all, u s) + β * (H_centers.card : ℤ) ≤
        (∑ s ∈ S_free, u s) +
        ((∑ π : Fin 3, ∑ s ∈ S_cl π, u s) +
          ∑ π : Fin 3, (if ∃ z, CenterHitsPart B z π then β else 0)) := by
    rw [hsumS]; linarith
  exact hcomb.trans (add_le_add hfree_le hsum_cl)

/-! ## Exceptional typed-row positions map into realized signatures -/

/-- The exceptional doubleton peg positions at a singly-typed row `v ∈ V_i^*`:
doubletons whose partner is neither in `V_i^*` nor a center in `T`. -/
noncomputable def excPegs {a : Fin 4 → ℕ} {q : ℕ}
    (B : Board 4 a q) (i : Fin 4) (v : Fin q) : Finset (Fin 4) := by
  classical
  exact Finset.univ.filter (fun p : Fin 4 =>
    (B.colorClass p (B v p)).card = 2 ∧
    ¬ B.IsTyped i (dblPartner B p v) ∧
    ¬ B.IsCenter (dblPartner B p v))

/-- Assign a canonical signature `s : Fin 12` to an exceptional position `(v, p)` at `v ∈ V_i^*`. -/
private noncomputable def excPartnerType {a : Fin 4 → ℕ} {q : ℕ}
    (B : Board 4 a q) (i : Fin 4) (w : Fin q) : Fin 4 := by
  classical
  exact
    if h : ∃ j : Fin 4, j ≠ i ∧ j ∈ B.singletonPegs w then Classical.choose h else i

private theorem excPartnerType_spec {a : Fin 4 → ℕ} {q : ℕ}
    {B : Board 4 a q} {i : Fin 4} {w : Fin q}
    (hnotT : ¬ B.IsTyped i w) (hnotC : ¬ B.IsCenter w) :
    excPartnerType B i w ≠ i ∧ excPartnerType B i w ∈ B.singletonPegs w := by
  classical
  have hex : ∃ j : Fin 4, j ≠ i ∧ j ∈ B.singletonPegs w := by
    rcases row_trichotomy B w with ⟨j, hj⟩ | hc | hm
    · refine ⟨j, ?_, ?_⟩
      · intro hji; subst hji; exact hnotT hj
      · rw [hj]; simp
    · exact False.elim (hnotC hc)
    · have hne : ((B.singletonPegs w).erase i).Nonempty := by
        rw [← Finset.card_pos]
        have h1 : (B.singletonPegs w).card - 1 ≤ ((B.singletonPegs w).erase i).card :=
          Finset.pred_card_le_card_erase
        unfold Board.IsMulti at hm
        omega
      obtain ⟨j, hj⟩ := hne
      exact ⟨j, (Finset.mem_erase.mp hj).1, (Finset.mem_erase.mp hj).2⟩
  unfold excPartnerType
  simp only [hex, ↓reduceDIte]
  exact Classical.choose_spec hex

/-- **Exceptional-position bound**: the weighted sum of exceptional doubleton slots over all
singly-typed rows is bounded by `∑_{s realized} (α_{sigI s} + α_{sigJ s})`. -/
theorem sum_excPegs_le_sig (hc : CoreContract) {a : Fin 4 → ℕ} {q : ℕ}
    (B : Board 4 a q) (ha : ∀ i, 1 ≤ a i) (hB : B.Resolves)
    (α : Fin 4 → ℤ) (hα : ∀ i, 0 ≤ α i) :
    (∑ i : Fin 4, ∑ v ∈ typedRows B i, ((excPegs B i v).card : ℤ) * α i) ≤
      ∑ s ∈ realizedSigs B, sigPrice α s := by
  classical
  -- Flatten to the finite set of triples (i, v, p) with v ∈ typedRows B i and p ∈ excPegs B i v
  let E : Finset (Fin 4 × Fin q × Fin 4) :=
    Finset.univ.filter (fun t => B.IsTyped t.1 t.2.1 ∧ t.2.2 ∈ excPegs B t.1 t.2.1)
  have hLHS :
      (∑ i : Fin 4, ∑ v ∈ typedRows B i, ((excPegs B i v).card : ℤ) * α i) =
        ∑ t ∈ E, α t.1 := by
    have h1 :
        ∑ t ∈ E, α t.1 =
          ∑ i : Fin 4, ∑ v : Fin q, ∑ p : Fin 4,
            if B.IsTyped i v ∧ p ∈ excPegs B i v then α i else 0 := by
      rw [Finset.sum_filter]
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl ?_
      intro i _
      rw [Fintype.sum_prod_type]
    rw [h1]
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [typedRows, Finset.sum_filter]
    refine Finset.sum_congr rfl ?_
    intro v _
    by_cases hv : B.IsTyped i v
    · simp only [hv, true_and, ↓reduceIte]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hfeq : Finset.univ.filter (fun p => p ∈ excPegs B i v) = excPegs B i v := by
        ext p; simp
      rw [hfeq]
    · simp [hv]
  rw [hLHS]
  -- Map each triple t = (i, v, p) ∈ E to its signature σ(t) : Fin 12
  let mapSig : Fin 4 × Fin q × Fin 4 → Fin 12 := fun t =>
    mkSig t.2.2 t.1 (excPartnerType B t.1 (dblPartner B t.2.2 t.2.1))
  let S_real : Finset (Fin 12) := realizedSigs B
  -- Key properties of mapSig for t ∈ E
  have hmap_spec : ∀ t ∈ E,
      let i := t.1
      let v := t.2.1
      let p := t.2.2
      let w := dblPartner B p v
      let j := excPartnerType B i w
      let s := mapSig t
      B.IsDoubletonEdge p v w ∧
      p ≠ i ∧ p ≠ j ∧ i ≠ j ∧
      sigP s = p ∧
      ((sigI s = i ∧ sigJ s = j) ∨ (sigI s = j ∧ sigJ s = i)) ∧
      RealizesSig B s ∧
      ∀ r : Fin q, B.colorInd p (B v p) r = B.colorInd i (B v i) r + B.colorInd j (B w j) r := by
    intro t ht
    simp only [E, Finset.mem_filter, Finset.mem_univ, true_and, excPegs] at ht
    rcases ht with ⟨hv, hcard2, hnotT, hnotC⟩
    set i := t.1
    set v := t.2.1
    set p := t.2.2
    set w := dblPartner B p v
    set j := excPartnerType B i w
    have hed : B.IsDoubletonEdge p v w := dblPartner_edge hcard2
    have ⟨hji, hj_mem⟩ := excPartnerType_spec hnotT hnotC
    have hpi : p ≠ i := isDoubletonEdge_ne_typed hed.symm hv
    have hpj : p ≠ j := by
      intro h
      have h1 : (B.colorClass j (B w j)).card = 1 := (mem_singletonPegs_iff B w j).mp hj_mem
      have h2 : (B.colorClass p (B w p)).card = 2 := isDoubletonEdge_card_eq_two hed.symm
      rw [h] at h2
      omega
    have hij : i ≠ j := hji.symm
    obtain ⟨hsp, hsij⟩ := mkSig_spec p i j hpi hpj hij
    have hsum : ∀ r : Fin q,
        B.colorInd p (B v p) r = B.colorInd i (B v i) r + B.colorInd j (B w j) r := by
      intro r
      rw [colorInd_of_doubleton hed,
          colorInd_of_singleton (isTyped_singleton_card hv),
          colorInd_of_singleton ((mem_singletonPegs_iff B w j).mp hj_mem)]
    have hreal : RealizesSig B (mapSig t) := by
      set s := mapSig t
      rcases hsij with ⟨hsi, hsj⟩ | ⟨hsi, hsj⟩
      · refine ⟨hsp.symm ▸ B v p, hsi.symm ▸ B v i, hsj.symm ▸ B w j, ?_, ?_, ?_, ?_⟩
        · rw [colorClass_cast B hsp.symm]; exact hcard2
        · rw [colorClass_cast B hsi.symm]; exact isTyped_singleton_card hv
        · rw [colorClass_cast B hsj.symm]; exact (mem_singletonPegs_iff B w j).mp hj_mem
        · intro r
          rw [colorInd_cast B hsp.symm, colorInd_cast B hsi.symm, colorInd_cast B hsj.symm]
          exact hsum r
      · refine ⟨hsp.symm ▸ B v p, hsi.symm ▸ B w j, hsj.symm ▸ B v i, ?_, ?_, ?_, ?_⟩
        · rw [colorClass_cast B hsp.symm]; exact hcard2
        · rw [colorClass_cast B hsi.symm]; exact (mem_singletonPegs_iff B w j).mp hj_mem
        · rw [colorClass_cast B hsj.symm]; exact isTyped_singleton_card hv
        · intro r
          rw [colorInd_cast B hsp.symm, colorInd_cast B hsi.symm, colorInd_cast B hsj.symm, hsum r]
          ring
    exact ⟨hed, hpi, hpj, hij, hsp, hsij, hreal, hsum⟩
  -- Group E by mapSig into fibers over S_real
  rw [← Finset.sum_fiberwise_of_maps_to (t := S_real) (g := mapSig)
    (fun t ht => by
      rw [mem_realizedSigs_iff]
      exact (hmap_spec t ht).2.2.2.2.2.2.1)]
  refine Finset.sum_le_sum ?_
  intro s hs
  -- Show that on fiber F_s = {t ∈ E | mapSig t = s}, at most one element has t.1 = sigI s
  -- and at most one element has t.1 = sigJ s, and every element has t.1 ∈ {sigI s, sigJ s}.
  let Fs := E.filter (fun t => mapSig t = s)
  -- Helper: any two elements t₁, t₂ ∈ Fs with t₁.1 = t₂.1 must be equal!
  have hfiber_unique_type : ∀ t₁ ∈ Fs, ∀ t₂ ∈ Fs, t₁.1 = t₂.1 → t₁ = t₂ := by
    intro t₁ ht₁ t₂ ht₂ h12
    simp only [Fs, Finset.mem_filter] at ht₁ ht₂
    obtain ⟨hed1, _, _, _, hsp1, hsij1, _, hsum1⟩ := hmap_spec t₁ ht₁.1
    obtain ⟨hed2, _, _, _, hsp2, hsij2, _, hsum2⟩ := hmap_spec t₂ ht₂.1
    rw [ht₁.2] at hsp1 hsij1
    rw [ht₂.2] at hsp2 hsij2
    have hp_eq : t₁.2.2 = t₂.2.2 := hsp1.symm.trans hsp2
    -- Apply hc.disjoint_mask_unique on M = {sigP s}, N = {sigI s, sigJ s}
    obtain ⟨hpi_s, hpj_s, _, hij_s, _, _⟩ := sig_pegs_distinct s
    have hdisj : Disjoint ({sigP s} : Finset (Fin 4)) {sigI s, sigJ s} := by
      simp [hpi_s, hpj_s]
    -- Build (f₁, g₁) and (f₂, g₂) from t₁ and t₂
    have mkAssign : ∀ t ∈ Fs,
        ∃ (f : ∀ q' : Fin 4, q' ∈ ({sigP s} : Finset (Fin 4)) → Fin (a q'))
          (g : ∀ q' : Fin 4, q' ∈ ({sigI s, sigJ s} : Finset (Fin 4)) → Fin (a q')),
          (∀ hq', f (sigP s) hq' = (hsp1.symm ▸ (if h : t.2.2 = t₁.2.2 then h ▸ B t.2.1 t.2.2 else ⟨0, ha _⟩))) ∧
          (∀ r : Fin q,
            (∑ q' ∈ ({sigP s} : Finset (Fin 4)).attach, B.colorInd q'.1 (f q'.1 q'.2) r) =
            (∑ q' ∈ ({sigI s, sigJ s} : Finset (Fin 4)).attach, B.colorInd q'.1 (g q'.1 q'.2) r)) := by
      intro t ht
      simp only [Fs, Finset.mem_filter] at ht
      obtain ⟨_, _, _, _, hspt, hsijt, _, hsumt⟩ := hmap_spec t ht.1
      rw [ht.2] at hspt hsijt
      have hpt : t.2.2 = t₁.2.2 := hspt.symm.trans hsp1
      let f : ∀ q' : Fin 4, q' ∈ ({sigP s} : Finset (Fin 4)) → Fin (a q') := fun q' hq' =>
        have hqp : t.2.2 = q' := hspt.symm.trans (Finset.mem_singleton.mp hq').symm
        hqp ▸ B t.2.1 t.2.2
      let w := dblPartner B t.2.2 t.2.1
      let j := excPartnerType B t.1 w
      let g : ∀ q' : Fin 4, q' ∈ ({sigI s, sigJ s} : Finset (Fin 4)) → Fin (a q') := fun q' hq' =>
        if h : q' = t.1 then h ▸ B t.2.1 t.1
        else
          have hqj : q' = j := by
            rcases hsijt with ⟨hi, hj⟩ | ⟨hi, hj⟩
            · rcases Finset.mem_insert.mp hq' with rfl | h'
              · exact False.elim (h hi)
              · exact (Finset.mem_singleton.mp h').trans hj
            · rcases Finset.mem_insert.mp hq' with rfl | h'
              · exact hi
              · exact False.elim (h ((Finset.mem_singleton.mp h').trans hj))
          hqj ▸ B w j
      refine ⟨f, g, ?_, ?_⟩
      · intro hq'
        simp only [f, hpt, ↓reduceDIte]
        have hcast : ∀ {p1 p2 p3 : Fin 4} (h1 : p1 = p2) (h2 : p2 = p3) (c : Fin (a p1)),
            (h1.trans h2) ▸ c = h2 ▸ (h1 ▸ c) := by
          intro _ _ _ h1 h2 _; subst h1; subst h2; rfl
        rw [← hcast hpt hsp1.symm]
      · intro r
        have hL :
            ∑ q' ∈ ({sigP s} : Finset (Fin 4)).attach, B.colorInd q'.1 (f q'.1 q'.2) r =
              B.colorInd t.2.2 (B t.2.1 t.2.2) r := by
          have hsing : ({sigP s} : Finset (Fin 4)).attach = {⟨sigP s, Finset.mem_singleton_self _⟩} := by
            ext ⟨q', hq'⟩; simp [Finset.mem_singleton.mp hq']
          rw [hsing, Finset.sum_singleton]
          simp only [f]
          exact colorInd_cast B _ (B t.2.1 t.2.2) r
        have hR :
            ∑ q' ∈ ({sigI s, sigJ s} : Finset (Fin 4)).attach, B.colorInd q'.1 (g q'.1 q'.2) r =
              B.colorInd t.1 (B t.2.1 t.1) r + B.colorInd j (B w j) r := by
          have hpair : ({sigI s, sigJ s} : Finset (Fin 4)).attach =
              {⟨sigI s, by simp⟩, ⟨sigJ s, by simp⟩} := by
            ext ⟨q', hq'⟩
            simp only [Finset.mem_attach, Finset.mem_insert, Finset.mem_singleton, Subtype.mk.injEq,
              true_iff]
            simpa using hq'
          rw [hpair, Finset.sum_pair (by intro h; exact hij_s (congrArg Subtype.val h))]
          rcases hsijt with ⟨hi, hj⟩ | ⟨hi, hj⟩
          · have hne : sigJ s ≠ t.1 := hi ▸ hij_s.symm
            simp only [g, hi, ↓reduceDIte, hne]
            rw [colorInd_cast B hi.symm (B t.2.1 t.1) r, colorInd_cast B _ (B w j) r]
          · have hne : sigI s ≠ t.1 := hj ▸ hij_s
            simp only [g, hj, ↓reduceDIte, hne]
            rw [colorInd_cast B _ (B w j) r, colorInd_cast B hj.symm (B t.2.1 t.1) r, add_comm]
        rw [hL, hR]
        exact hsumt r
    obtain ⟨f₁, g₁, hf₁, hsumA⟩ := mkAssign t₁ (by simp [Fs, ht₁.1, ht₁.2])
    obtain ⟨f₂, g₂, hf₂, hsumB⟩ := mkAssign t₂ (by simp [Fs, ht₂.1, ht₂.2])
    obtain ⟨hf_eq, -⟩ := hc.disjoint_mask_unique B ha hB hdisj f₁ f₂ g₁ g₂ hsumA hsumB
    have hcol : B t₁.2.1 t₁.2.2 = (hp_eq.symm ▸ B t₂.2.1 t₂.2.2) := by
      have heq := hf_eq (sigP s) (Finset.mem_singleton_self _)
      rw [hf₁, hf₂] at heq
      simp only [↓reduceDIte, hp_eq.symm] at heq
      have h_inj : ∀ {p1 p2 : Fin 4} (h : p1 = p2) (c₁ c₂ : Fin (a p1)),
          (h ▸ c₁ : Fin (a p2)) = (h ▸ c₂ : Fin (a p2)) → c₁ = c₂ := by
        intro _ _ h _ _ hc; subst h; exact hc
      exact h_inj hsp1.symm _ _ heq
    -- Therefore t₂.2.1 ∈ {t₁.2.1, dblPartner B t₁.2.2 t₁.2.1}
    have ht2_mem : t₂.2.1 ∈ ({t₁.2.1, dblPartner B t₁.2.2 t₁.2.1} : Finset (Fin q)) := by
      rw [← hed1.2, hcol]
      have hcast_mem : B.colorClass t₁.2.2 (hp_eq.symm ▸ B t₂.2.1 t₂.2.2) =
          B.colorClass t₂.2.2 (B t₂.2.1 t₂.2.2) := colorClass_cast B hp_eq.symm _
      rw [hcast_mem]
      exact mem_colorClass_self B t₂.2.2 t₂.2.1
    have hv_eq : t₁.2.1 = t₂.2.1 := by
      rcases Finset.mem_insert.mp ht2_mem with h | h
      · exact h.symm
      · have hw : t₂.2.1 = dblPartner B t₁.2.2 t₁.2.1 := Finset.mem_singleton.mp h
        -- Impossible because t₂ has same type t₁.1, contradicting ¬ B.IsTyped t₁.1 (dblPartner ...)
        have ht1_exc := ht₁.1
        have ht2_typ := ht₂.1
        simp only [E, Finset.mem_filter, Finset.mem_univ, true_and, excPegs] at ht1_exc ht2_typ
        have hT2 : B.IsTyped t₁.1 (dblPartner B t₁.2.2 t₁.2.1) := by
          rw [← hw, h12]; exact ht2_typ.1
        exact False.elim (ht1_exc.2.2.1 hT2)
    rcases t₁ with ⟨i₁, v₁, p₁⟩
    rcases t₂ with ⟨i₂, v₂, p₂⟩
    simp only at h12 hv_eq hp_eq
    subst h12; subst hv_eq; subst hp_eq; rfl
  -- Split Fs into t.1 = sigI s and t.1 = sigJ s
  let FI := Fs.filter (fun t => t.1 = sigI s)
  let FJ := Fs.filter (fun t => t.1 = sigJ s)
  have hFs_union : Fs = FI ∪ FJ := by
    ext t
    simp only [FI, FJ, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro ht
      have hspec := hmap_spec t (Finset.mem_filter.mp ht).1
      have hst : mapSig t = s := (Finset.mem_filter.mp ht).2
      have hsij := hspec.2.2.2.2.2.1
      rw [hst] at hsij
      rcases hsij with ⟨hi, _⟩ | ⟨_, hj⟩
      · exact Or.inl ⟨ht, hi.symm⟩
      · exact Or.inr ⟨ht, hj.symm⟩
    · rintro (⟨ht, _⟩ | ⟨ht, _⟩) <;> exact ht
  have hFIJ_disj : Disjoint FI FJ := by
    rw [Finset.disjoint_left]
    intro t h1 h2
    simp only [FI, FJ, Finset.mem_filter] at h1 h2
    exact (sig_pegs_distinct s).2.2.2.1 (h1.2.symm.trans h2.2)
  have hFI_card : FI.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro t₁ h1 t₂ h2
    simp only [FI, Finset.mem_filter] at h1 h2
    exact hfiber_unique_type t₁ h1.1 t₂ h2.1 (h1.2.trans h2.2.symm)
  have hFJ_card : FJ.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro t₁ h1 t₂ h2
    simp only [FJ, Finset.mem_filter] at h1 h2
    exact hfiber_unique_type t₁ h1.1 t₂ h2.1 (h1.2.trans h2.2.symm)
  have hsum_I : ∑ t ∈ FI, α t.1 ≤ α (sigI s) := by
    have hconst : ∑ t ∈ FI, α t.1 = (FI.card : ℤ) * α (sigI s) := by
      have hcongr : ∑ t ∈ FI, α t.1 = ∑ _t ∈ FI, α (sigI s) :=
        Finset.sum_congr rfl (fun t ht => by rw [(Finset.mem_filter.mp ht).2])
      rw [hcongr, Finset.sum_const, nsmul_eq_mul]
    rw [hconst]
    have h1 : (FI.card : ℤ) ≤ 1 := Int.ofNat_le.mpr hFI_card
    nlinarith [hα (sigI s)]
  have hsum_J : ∑ t ∈ FJ, α t.1 ≤ α (sigJ s) := by
    have hconst : ∑ t ∈ FJ, α t.1 = (FJ.card : ℤ) * α (sigJ s) := by
      have hcongr : ∑ t ∈ FJ, α t.1 = ∑ _t ∈ FJ, α (sigJ s) :=
        Finset.sum_congr rfl (fun t ht => by rw [(Finset.mem_filter.mp ht).2])
      rw [hcongr, Finset.sum_const, nsmul_eq_mul]
    rw [hconst]
    have h1 : (FJ.card : ℤ) ≤ 1 := Int.ofNat_le.mpr hFJ_card
    nlinarith [hα (sigJ s)]
  change ∑ t ∈ Fs, α t.1 ≤ sigPrice α s
  rw [hFs_union, Finset.sum_union hFIJ_disj]
  unfold sigPrice
  linarith

end Hamming.D4Lower
