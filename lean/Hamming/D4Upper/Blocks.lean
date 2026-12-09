module
public import Hamming.D4Upper.Cones
public import Hamming.D4Upper.Refutation
public import Hamming.D4Upper.BlockV

@[expose] public section

namespace Hamming.D4Upper

open Hamming.Contracts Hamming.SpecGate

/-! ## Elementary blocks (`U, H1, H2, K, V, C1, C2, C3`) -/

def dimsU : Fin 4 → ℕ := ![4, 2, 2, 2]
def rowsU : List Row4 := [(0, 0, 0, 0), (1, 0, 1, 1), (2, 1, 0, 1), (3, 1, 1, 0)]
theorem rowsU_valid : rowsValid dimsU rowsU = true := by decide
theorem rowsU_full : checkFullPalette dimsU rowsU = true := by decide
def allowU (m n : ℕ) : Bool := decide (m < 16 ∧ n < 16) && (892029807941224926290070157258664018417025024).testBit (m * 16 + n)
def forbU (m n : ℕ) : Bool := (m != 0 || n != 0) && !allowU m n
theorem forbU_symm (m n : ℕ) : forbU m n = forbU n m := by
  by_cases hm : m < 16
  · by_cases hn : n < 16
    · have h : ∀ a b : Fin 16, forbU a.val b.val = forbU b.val a.val := by decide
      exact h ⟨m, hm⟩ ⟨n, hn⟩
    · have h1 : allowU m n = false := by simp [allowU, hn]
      have h2 : allowU n m = false := by simp [allowU, hn]
      cases n with | zero => omega | succ _ => simp [forbU, h1, h2]
  · have h1 : allowU m n = false := by simp [allowU, hm]
    have h2 : allowU n m = false := by simp [allowU, hm]
    cases m with | zero => omega | succ _ => simp [forbU, h1, h2]
theorem rowsU_refute : refuteMaskPairs dimsU rowsU (canonPairs forbU) = true := by decide
def boardU : Board 4 dimsU 4 := mkBoard dimsU rowsU rowsU_valid

def dimsH1 : Fin 4 → ℕ := ![3, 6, 3, 2]
def rowsH1 : List Row4 := [(0, 0, 0, 0), (0, 1, 1, 1), (1, 2, 1, 0), (1, 3, 2, 1), (2, 4, 2, 0), (2, 5, 0, 1)]
theorem rowsH1_valid : rowsValid dimsH1 rowsH1 = true := by decide
theorem rowsH1_full : checkFullPalette dimsH1 rowsH1 = true := by decide
def allowH1 (m n : ℕ) : Bool := decide (m < 16 ∧ n < 16) && (633825300114132715146861084672).testBit (m * 16 + n)
def forbH1 (m n : ℕ) : Bool := (m != 0 || n != 0) && !allowH1 m n
theorem forbH1_symm (m n : ℕ) : forbH1 m n = forbH1 n m := by
  by_cases hm : m < 16
  · by_cases hn : n < 16
    · have h : ∀ a b : Fin 16, forbH1 a.val b.val = forbH1 b.val a.val := by decide
      exact h ⟨m, hm⟩ ⟨n, hn⟩
    · have h1 : allowH1 m n = false := by simp [allowH1, hn]
      have h2 : allowH1 n m = false := by simp [allowH1, hn]
      cases n with | zero => omega | succ _ => simp [forbH1, h1, h2]
  · have h1 : allowH1 m n = false := by simp [allowH1, hm]
    have h2 : allowH1 n m = false := by simp [allowH1, hm]
    cases m with | zero => omega | succ _ => simp [forbH1, h1, h2]
theorem rowsH1_refute : refuteMaskPairs dimsH1 rowsH1 (canonPairs forbH1) = true := by decide
def boardH1 : Board 4 dimsH1 6 := mkBoard dimsH1 rowsH1 rowsH1_valid

def dimsH2 : Fin 4 → ℕ := ![3, 3, 6, 2]
def rowsH2 : List Row4 := [(0, 0, 0, 0), (0, 1, 1, 1), (1, 1, 2, 0), (1, 2, 3, 1), (2, 2, 4, 0), (2, 0, 5, 1)]
theorem rowsH2_valid : rowsValid dimsH2 rowsH2 = true := by decide
theorem rowsH2_full : checkFullPalette dimsH2 rowsH2 = true := by decide
def allowH2 (m n : ℕ) : Bool := decide (m < 16 ∧ n < 16) && (2535378571708914139260587606016).testBit (m * 16 + n)
def forbH2 (m n : ℕ) : Bool := (m != 0 || n != 0) && !allowH2 m n
theorem forbH2_symm (m n : ℕ) : forbH2 m n = forbH2 n m := by
  by_cases hm : m < 16
  · by_cases hn : n < 16
    · have h : ∀ a b : Fin 16, forbH2 a.val b.val = forbH2 b.val a.val := by decide
      exact h ⟨m, hm⟩ ⟨n, hn⟩
    · have h1 : allowH2 m n = false := by simp [allowH2, hn]
      have h2 : allowH2 n m = false := by simp [allowH2, hn]
      cases n with | zero => omega | succ _ => simp [forbH2, h1, h2]
  · have h1 : allowH2 m n = false := by simp [allowH2, hm]
    have h2 : allowH2 n m = false := by simp [allowH2, hm]
    cases m with | zero => omega | succ _ => simp [forbH2, h1, h2]
theorem rowsH2_refute : refuteMaskPairs dimsH2 rowsH2 (canonPairs forbH2) = true := by decide
def boardH2 : Board 4 dimsH2 6 := mkBoard dimsH2 rowsH2 rowsH2_valid

def dimsK : Fin 4 → ℕ := ![3, 6, 2, 3]
def rowsK : List Row4 := [(0, 0, 0, 0), (0, 1, 1, 1), (1, 2, 0, 1), (1, 3, 1, 2), (2, 4, 0, 2), (2, 5, 1, 0)]
theorem rowsK_valid : rowsValid dimsK rowsK = true := by decide
theorem rowsK_full : checkFullPalette dimsK rowsK = true := by decide
def allowK (m n : ℕ) : Bool := decide (m < 16 ∧ n < 16) && (11692013098647223345629478661730552387623612055552).testBit (m * 16 + n)
def forbK (m n : ℕ) : Bool := (m != 0 || n != 0) && !allowK m n
theorem forbK_symm (m n : ℕ) : forbK m n = forbK n m := by
  by_cases hm : m < 16
  · by_cases hn : n < 16
    · have h : ∀ a b : Fin 16, forbK a.val b.val = forbK b.val a.val := by decide
      exact h ⟨m, hm⟩ ⟨n, hn⟩
    · have h1 : allowK m n = false := by simp [allowK, hn]
      have h2 : allowK n m = false := by simp [allowK, hn]
      cases n with | zero => omega | succ _ => simp [forbK, h1, h2]
  · have h1 : allowK m n = false := by simp [allowK, hm]
    have h2 : allowK n m = false := by simp [allowK, hm]
    cases m with | zero => omega | succ _ => simp [forbK, h1, h2]
theorem rowsK_refute : refuteMaskPairs dimsK rowsK (canonPairs forbK) = true := by decide
def boardK : Board 4 dimsK 6 := mkBoard dimsK rowsK rowsK_valid

def dimsC1 : Fin 4 → ℕ := ![3, 6, 3, 2]
def rowsC1 : List Row4 := [(0, 0, 0, 0), (0, 1, 1, 1), (1, 2, 1, 0), (1, 3, 2, 1), (2, 4, 2, 0), (2, 5, 0, 1)]
theorem rowsC1_valid : rowsValid dimsC1 rowsC1 = true := by decide
theorem rowsC1_full : checkFullPalette dimsC1 rowsC1 = true := by decide
def allowC1 (m n : ℕ) : Bool := decide (m < 16 ∧ n < 16) && (633825300114132715146861084672).testBit (m * 16 + n)
def forbC1 (m n : ℕ) : Bool := (m != 0 || n != 0) && !allowC1 m n
theorem forbC1_symm (m n : ℕ) : forbC1 m n = forbC1 n m := by
  by_cases hm : m < 16
  · by_cases hn : n < 16
    · have h : ∀ a b : Fin 16, forbC1 a.val b.val = forbC1 b.val a.val := by decide
      exact h ⟨m, hm⟩ ⟨n, hn⟩
    · have h1 : allowC1 m n = false := by simp [allowC1, hn]
      have h2 : allowC1 n m = false := by simp [allowC1, hn]
      cases n with | zero => omega | succ _ => simp [forbC1, h1, h2]
  · have h1 : allowC1 m n = false := by simp [allowC1, hm]
    have h2 : allowC1 n m = false := by simp [allowC1, hm]
    cases m with | zero => omega | succ _ => simp [forbC1, h1, h2]
theorem rowsC1_refute : refuteMaskPairs dimsC1 rowsC1 (canonPairs forbC1) = true := by decide
def boardC1 : Board 4 dimsC1 6 := mkBoard dimsC1 rowsC1 rowsC1_valid

def dimsC2 : Fin 4 → ℕ := ![3, 2, 6, 3]
def rowsC2 : List Row4 := [(0, 0, 0, 0), (0, 1, 1, 1), (1, 0, 2, 1), (1, 1, 3, 2), (2, 0, 4, 2), (2, 1, 5, 0)]
theorem rowsC2_valid : rowsValid dimsC2 rowsC2 = true := by decide
theorem rowsC2_full : checkFullPalette dimsC2 rowsC2 = true := by decide
def allowC2 (m n : ℕ) : Bool := decide (m < 16 ∧ n < 16) && (200867255532373784442745261542650277075432515743948700909568).testBit (m * 16 + n)
def forbC2 (m n : ℕ) : Bool := (m != 0 || n != 0) && !allowC2 m n
theorem forbC2_symm (m n : ℕ) : forbC2 m n = forbC2 n m := by
  by_cases hm : m < 16
  · by_cases hn : n < 16
    · have h : ∀ a b : Fin 16, forbC2 a.val b.val = forbC2 b.val a.val := by decide
      exact h ⟨m, hm⟩ ⟨n, hn⟩
    · have h1 : allowC2 m n = false := by simp [allowC2, hn]
      have h2 : allowC2 n m = false := by simp [allowC2, hn]
      cases n with | zero => omega | succ _ => simp [forbC2, h1, h2]
  · have h1 : allowC2 m n = false := by simp [allowC2, hm]
    have h2 : allowC2 n m = false := by simp [allowC2, hm]
    cases m with | zero => omega | succ _ => simp [forbC2, h1, h2]
theorem rowsC2_refute : refuteMaskPairs dimsC2 rowsC2 (canonPairs forbC2) = true := by decide
def boardC2 : Board 4 dimsC2 6 := mkBoard dimsC2 rowsC2 rowsC2_valid

def dimsC3 : Fin 4 → ℕ := ![3, 3, 2, 6]
def rowsC3 : List Row4 := [(0, 0, 0, 0), (0, 1, 1, 1), (1, 1, 0, 2), (1, 2, 1, 3), (2, 2, 0, 4), (2, 0, 1, 5)]
theorem rowsC3_valid : rowsValid dimsC3 rowsC3 = true := by decide
theorem rowsC3_full : checkFullPalette dimsC3 rowsC3 = true := by decide
def allowC3 (m n : ℕ) : Bool := decide (m < 16 ∧ n < 16) && (748311674276505589478383566926248097986019585949696).testBit (m * 16 + n)
def forbC3 (m n : ℕ) : Bool := (m != 0 || n != 0) && !allowC3 m n
theorem forbC3_symm (m n : ℕ) : forbC3 m n = forbC3 n m := by
  by_cases hm : m < 16
  · by_cases hn : n < 16
    · have h : ∀ a b : Fin 16, forbC3 a.val b.val = forbC3 b.val a.val := by decide
      exact h ⟨m, hm⟩ ⟨n, hn⟩
    · have h1 : allowC3 m n = false := by simp [allowC3, hn]
      have h2 : allowC3 n m = false := by simp [allowC3, hn]
      cases n with | zero => omega | succ _ => simp [forbC3, h1, h2]
  · have h1 : allowC3 m n = false := by simp [allowC3, hm]
    have h2 : allowC3 n m = false := by simp [allowC3, hm]
    cases m with | zero => omega | succ _ => simp [forbC3, h1, h2]
theorem rowsC3_refute : refuteMaskPairs dimsC3 rowsC3 (canonPairs forbC3) = true := by decide
def boardC3 : Board 4 dimsC3 6 := mkBoard dimsC3 rowsC3 rowsC3_valid

def boardV : Board 4 dimsV 24 := mkBoard dimsV rowsV rowsV_valid

/-! ## Transitive and cyclic signature sets and closures (`13` and `39` states) -/

def transSig (m n : ℕ) : Bool :=
  decide (m < 16 ∧ n < 16) && (11692905128455164573724972603710857906049477771264).testBit (m * 16 + n)

def transClosure (m n : ℕ) : Bool :=
  decide (m < 16 ∧ n < 16) && (11692905128455164573724972603710857906049477771265).testBit (m * 16 + n)

def cyclicSig (m n : ℕ) : Bool :=
  decide (m < 16 ∧ n < 16) && (47267730757113040414842645933505066980063707372186207141271493757125923962880).testBit (m * 16 + n)

def cyclicClosure (m n : ℕ) : Bool :=
  decide (m < 16 ∧ n < 16) && (47267730757113040414842645933505066980063707372186207141271493757125923962881).testBit (m * 16 + n)

def transSigSet : Set (Finset (Fin 4) × Finset (Fin 4)) :=
  {mn | transSig (maskOfFinset mn.1) (maskOfFinset mn.2) = true}

def cyclicSigSet : Set (Finset (Fin 4) × Finset (Fin 4)) :=
  {mn | cyclicSig (maskOfFinset mn.1) (maskOfFinset mn.2) = true}

theorem transClosure_closed : checkClosureClosed transSig transClosure = true := by decide
theorem cyclicClosure_closed : checkClosureClosed cyclicSig cyclicClosure = true := by decide

theorem transClosure_mem {L R : Finset (Fin 4)} (h : SignatureClosure transSigSet (L, R)) :
    transClosure (maskOfFinset L) (maskOfFinset R) = true :=
  signatureClosure_mem_of_check transSig transClosure transClosure_closed h

theorem cyclicClosure_mem {L R : Finset (Fin 4)} (h : SignatureClosure cyclicSigSet (L, R)) :
    cyclicClosure (maskOfFinset L) (maskOfFinset R) = true :=
  signatureClosure_mem_of_check cyclicSig cyclicClosure cyclicClosure_closed h

theorem transClosure_no_balanced (L : Finset (Fin 4)) (hL : L.Nonempty) :
    ¬ SignatureClosure transSigSet (L, L) := by
  intro h
  have hc := transClosure_mem h
  have hne : maskOfFinset L ≠ 0 := by
    intro h0
    exact hL.ne_empty ((maskOfFinset_eq_zero_iff L).mp h0)
  have hcheck : ∀ m : Fin 16, m.val ≠ 0 → transClosure m.val m.val = false := by decide
  have hlt := maskOfFinset_lt L
  have hf := hcheck ⟨maskOfFinset L, hlt⟩ hne
  simp [hf] at hc

theorem cyclicClosure_no_balanced (L : Finset (Fin 4)) (hL : L.Nonempty) :
    ¬ SignatureClosure cyclicSigSet (L, L) := by
  intro h
  have hc := cyclicClosure_mem h
  have hne : maskOfFinset L ≠ 0 := by
    intro h0
    exact hL.ne_empty ((maskOfFinset_eq_zero_iff L).mp h0)
  have hcheck : ∀ m : Fin 16, m.val ≠ 0 → cyclicClosure m.val m.val = false := by decide
  have hlt := maskOfFinset_lt L
  have hf := hcheck ⟨maskOfFinset L, hlt⟩ hne
  simp [hf] at hc

/-! ## Generic block certification helper -/

private theorem certify_block {a : Fin 4 → ℕ} {rows : List Row4}
    (hv : rowsValid a rows = true) (hfull : checkFullPalette a rows = true)
    (allow S : ℕ → ℕ → Bool)
    (hsym : ∀ m n, ((m != 0 || n != 0) && !allow m n) = ((n != 0 || m != 0) && !allow n m))
    (href : refuteMaskPairs a rows (canonPairs fun m n => (m != 0 || n != 0) && !allow m n) = true)
    (hdiag : ∀ m : Fin 16, m.val ≠ 0 → allow m.val m.val = false)
    (hsub : ∀ m n : Fin 16, allow m.val n.val = true → S m.val n.val = true) :
    let B := mkBoard a rows hv
    B.FullPalette ∧ B.Resolves ∧
      B.SignatureSet ⊆ {mn | S (maskOfFinset mn.1) (maskOfFinset mn.2) = true} := by
  intro B
  have hforb : ∀ M N : Finset (Fin 4),
      (((maskOfFinset M != 0 || maskOfFinset N != 0) && !allow (maskOfFinset M) (maskOfFinset N)) = true) →
      ¬ B.HasPartialRel M N :=
    certify_forbidden_masks hv (fun m n => (m != 0 || n != 0) && !allow m n) hsym (by simp) href
  refine ⟨fullPalette_of_check hv hfull, ?_, ?_⟩
  · apply resolves_of_diag_not_hasPartialRel
    intro M hM
    have hne : maskOfFinset M ≠ 0 := fun h0 => hM.ne_empty ((maskOfFinset_eq_zero_iff M).mp h0)
    have hd := hdiag ⟨maskOfFinset M, maskOfFinset_lt M⟩ hne
    apply hforb M M
    simp [hne, hd]
  · intro mn hmn
    change S (maskOfFinset mn.1) (maskOfFinset mn.2) = true
    have hne : maskOfFinset mn.1 ≠ 0 ∨ maskOfFinset mn.2 ≠ 0 := by
      rcases hmn with ⟨_, _, hne', _, _⟩
      rcases hne' with h1 | h2
      · exact Or.inl (fun h0 => h1.ne_empty ((maskOfFinset_eq_zero_iff _).mp h0))
      · exact Or.inr (fun h0 => h2.ne_empty ((maskOfFinset_eq_zero_iff _).mp h0))
    have hall : allow (maskOfFinset mn.1) (maskOfFinset mn.2) = true := by
      by_contra ha
      have haf : allow (maskOfFinset mn.1) (maskOfFinset mn.2) = false := Bool.eq_false_iff.mpr ha
      apply hforb mn.1 mn.2 _ hmn
      rcases hne with h1 | h2
      · simp [h1, haf]
      · simp [h2, haf]
    exact hsub ⟨maskOfFinset mn.1, maskOfFinset_lt mn.1⟩ ⟨maskOfFinset mn.2, maskOfFinset_lt mn.2⟩ hall

theorem boardU_trans_ok :
    boardU.FullPalette ∧ boardU.Resolves ∧ boardU.SignatureSet ⊆ transSigSet :=
  certify_block rowsU_valid rowsU_full allowU transSig forbU_symm rowsU_refute (by decide) (by decide)

theorem boardH1_trans_ok :
    boardH1.FullPalette ∧ boardH1.Resolves ∧ boardH1.SignatureSet ⊆ transSigSet :=
  certify_block rowsH1_valid rowsH1_full allowH1 transSig forbH1_symm rowsH1_refute (by decide) (by decide)

theorem boardH2_trans_ok :
    boardH2.FullPalette ∧ boardH2.Resolves ∧ boardH2.SignatureSet ⊆ transSigSet :=
  certify_block rowsH2_valid rowsH2_full allowH2 transSig forbH2_symm rowsH2_refute (by decide) (by decide)

theorem boardK_trans_ok :
    boardK.FullPalette ∧ boardK.Resolves ∧ boardK.SignatureSet ⊆ transSigSet :=
  certify_block rowsK_valid rowsK_full allowK transSig forbK_symm rowsK_refute (by decide) (by decide)

theorem boardU_cyclic_ok :
    boardU.FullPalette ∧ boardU.Resolves ∧ boardU.SignatureSet ⊆ cyclicSigSet :=
  certify_block rowsU_valid rowsU_full allowU cyclicSig forbU_symm rowsU_refute (by decide) (by decide)

theorem boardV_cyclic_ok :
    boardV.FullPalette ∧ boardV.Resolves ∧ boardV.SignatureSet ⊆ cyclicSigSet :=
  certify_block rowsV_valid rowsV_full allowV cyclicSig forbV_symm rowsV_refute (by decide) (by decide)

theorem boardC1_cyclic_ok :
    boardC1.FullPalette ∧ boardC1.Resolves ∧ boardC1.SignatureSet ⊆ cyclicSigSet :=
  certify_block rowsC1_valid rowsC1_full allowC1 cyclicSig forbC1_symm rowsC1_refute (by decide) (by decide)

theorem boardC2_cyclic_ok :
    boardC2.FullPalette ∧ boardC2.Resolves ∧ boardC2.SignatureSet ⊆ cyclicSigSet :=
  certify_block rowsC2_valid rowsC2_full allowC2 cyclicSig forbC2_symm rowsC2_refute (by decide) (by decide)

theorem boardC3_cyclic_ok :
    boardC3.FullPalette ∧ boardC3.Resolves ∧ boardC3.SignatureSet ⊆ cyclicSigSet :=
  certify_block rowsC3_valid rowsC3_full allowC3 cyclicSig forbC3_symm rowsC3_refute (by decide) (by decide)

/-! ## Multiplicity-indexed disjoint union combinators -/

def slotList {r : ℕ} (n : Fin r → ℕ) : List (Fin r) :=
  (List.finRange r).flatMap fun j => List.replicate (n j) j

private theorem sum_finRange {r : ℕ} (g : Fin r → ℕ) :
    ((List.finRange r).map g).sum = ∑ j : Fin r, g j := by
  have h1 : (List.finRange r).toFinset = (Finset.univ : Finset (Fin r)) := by
    ext x
    simp
  rw [← h1, List.sum_toFinset g (List.nodup_finRange r)]

theorem slotList_length {r : ℕ} (n : Fin r → ℕ) :
    (slotList n).length = ∑ j : Fin r, n j := by
  unfold slotList
  rw [List.length_flatMap, ← sum_finRange]
  congr 1
  simp

private theorem list_sum_flatMap {α : Type*} (l : List α) (g : α → List ℕ) :
    (l.flatMap g).sum = (l.map fun x => (g x).sum).sum := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [List.flatMap_cons, List.sum_append, ih]

theorem sum_slotList_get {r : ℕ} (n : Fin r → ℕ) (f : Fin r → ℕ) :
    (∑ k : Fin (slotList n).length, f ((slotList n).get k)) = ∑ j : Fin r, f j * n j := by
  have h1 : (∑ k : Fin (slotList n).length, f ((slotList n).get k)) = ((slotList n).map f).sum := by
    rw [← List.sum_ofFn]
    congr 1
    apply List.ext_getElem
    · simp
    · intro i hi _
      simp
  rw [h1, slotList, List.map_flatMap, list_sum_flatMap, ← sum_finRange]
  congr 1
  apply List.map_congr_left
  intro j _
  simp [Nat.mul_comm]

private def trBlockDims : Fin 4 → Fin 4 → ℕ
  | ⟨0, _⟩ => dimsU
  | ⟨1, _⟩ => dimsH1
  | ⟨2, _⟩ => dimsH2
  | ⟨3, _⟩ => dimsK

private def trBlockRows : Fin 4 → ℕ
  | ⟨0, _⟩ => 4
  | ⟨1, _⟩ => 6
  | ⟨2, _⟩ => 6
  | ⟨3, _⟩ => 6

private def trBlock : (j : Fin 4) → Board 4 (trBlockDims j) (trBlockRows j)
  | ⟨0, _⟩ => boardU
  | ⟨1, _⟩ => boardH1
  | ⟨2, _⟩ => boardH2
  | ⟨3, _⟩ => boardK

private theorem trBlockDims_eq (p j : Fin 4) : trBlockDims j p = trMat p j := by
  fin_cases p <;> fin_cases j <;> rfl

private theorem trBlockRows_eq (j : Fin 4) : trBlockRows j = trCost j := by
  fin_cases j <;> rfl

private theorem trBlock_ok (j : Fin 4) :
    (trBlock j).FullPalette ∧ (trBlock j).Resolves ∧ (trBlock j).SignatureSet ⊆ transSigSet := by
  fin_cases j
  · exact boardU_trans_ok
  · exact boardH1_trans_ok
  · exact boardH2_trans_ok
  · exact boardK_trans_ok

private def cyBlockDims : Fin 5 → Fin 4 → ℕ
  | ⟨0, _⟩ => dimsU
  | ⟨1, _⟩ => dimsV
  | ⟨2, _⟩ => dimsC1
  | ⟨3, _⟩ => dimsC2
  | ⟨4, _⟩ => dimsC3

private def cyBlockRows : Fin 5 → ℕ
  | ⟨0, _⟩ => 4
  | ⟨1, _⟩ => 24
  | ⟨2, _⟩ => 6
  | ⟨3, _⟩ => 6
  | ⟨4, _⟩ => 6

private def cyBlock : (j : Fin 5) → Board 4 (cyBlockDims j) (cyBlockRows j)
  | ⟨0, _⟩ => boardU
  | ⟨1, _⟩ => boardV
  | ⟨2, _⟩ => boardC1
  | ⟨3, _⟩ => boardC2
  | ⟨4, _⟩ => boardC3

private theorem cyBlockDims_eq (p : Fin 4) (j : Fin 5) : cyBlockDims j p = cyMat p j := by
  fin_cases p <;> fin_cases j <;> rfl

private theorem cyBlockRows_eq (j : Fin 5) : cyBlockRows j = cyCost j := by
  fin_cases j <;> rfl

private theorem cyBlock_ok (j : Fin 5) :
    (cyBlock j).FullPalette ∧ (cyBlock j).Resolves ∧ (cyBlock j).SignatureSet ⊆ cyclicSigSet := by
  fin_cases j
  · exact boardU_cyclic_ok
  · exact boardV_cyclic_ok
  · exact boardC1_cyclic_ok
  · exact boardC2_cyclic_ok
  · exact boardC3_cyclic_ok

theorem trans_combo_resolves (cc : CoreContract) (n : Fin 4 → ℕ)
    (hne : 0 < ∑ j : Fin 4, n j) :
    ∃ B : Board 4 (fun p => ∑ j : Fin 4, trMat p j * n j) (∑ j : Fin 4, trCost j * n j),
      B.FullPalette ∧ B.IsRepeatable := by
  let sl := slotList n
  have hpos : 0 < sl.length := by simpa only [sl, slotList_length] using hne
  have h := cc.union_family_repeatable (fun k : Fin sl.length => trBlock (sl.get k))
    transSigSet hpos (fun k => trBlock_ok (sl.get k)) transClosure_no_balanced
  have ha : (fun p => ∑ k : Fin sl.length, trBlockDims (sl.get k) p) =
      (fun p => ∑ j : Fin 4, trMat p j * n j) := by
    funext p
    simpa only [trBlockDims_eq] using sum_slotList_get n (fun j => trMat p j)
  have hq : (∑ k : Fin sl.length, trBlockRows (sl.get k)) = ∑ j : Fin 4, trCost j * n j := by
    simpa only [trBlockRows_eq] using sum_slotList_get n trCost
  rw [ha, hq] at h
  exact h

theorem cyclic_combo_resolves (cc : CoreContract) (n : Fin 5 → ℕ)
    (hne : 0 < ∑ j : Fin 5, n j) :
    ∃ B : Board 4 (fun p => ∑ j : Fin 5, cyMat p j * n j) (∑ j : Fin 5, cyCost j * n j),
      B.FullPalette ∧ B.IsRepeatable := by
  let sl := slotList n
  have hpos : 0 < sl.length := by simpa only [sl, slotList_length] using hne
  have h := cc.union_family_repeatable (fun k : Fin sl.length => cyBlock (sl.get k))
    cyclicSigSet hpos (fun k => cyBlock_ok (sl.get k)) cyclicClosure_no_balanced
  have ha : (fun p => ∑ k : Fin sl.length, cyBlockDims (sl.get k) p) =
      (fun p => ∑ j : Fin 5, cyMat p j * n j) := by
    funext p
    simpa only [cyBlockDims_eq] using sum_slotList_get n (fun j => cyMat p j)
  have hq : (∑ k : Fin sl.length, cyBlockRows (sl.get k)) = ∑ j : Fin 5, cyCost j * n j := by
    simpa only [cyBlockRows_eq] using sum_slotList_get n cyCost
  rw [ha, hq] at h
  exact h

theorem seed_plus_cyclic_combo_resolves (cc : CoreContract)
    {a₀ : Fin 4 → ℕ} {q₀ : ℕ} (B₀ : Board 4 a₀ q₀)
    (hfull : B₀.FullPalette) (hres : B₀.Resolves)
    (hcompat : ∀ I J L R : Finset (Fin 4),
      B₀.HasPartialRel I J → SignatureClosure cyclicSigSet (L, R) →
      Disjoint I L → Disjoint J R → I ∪ L ≠ J ∪ R)
    (n : Fin 5 → ℕ) :
    ∃ B : Board 4 (fun p => a₀ p + ∑ j : Fin 5, cyMat p j * n j)
        (q₀ + ∑ j : Fin 5, cyCost j * n j),
      B.FullPalette ∧ B.Resolves := by
  let sl := slotList n
  have h := cc.seed_plus_library_resolves B₀ (fun k : Fin sl.length => cyBlock (sl.get k))
    cyclicSigSet hfull hres (fun k => cyBlock_ok (sl.get k)) cyclicClosure_no_balanced hcompat
  have ha : (fun p => a₀ p + ∑ k : Fin sl.length, cyBlockDims (sl.get k) p) =
      (fun p => a₀ p + ∑ j : Fin 5, cyMat p j * n j) := by
    funext p
    congr 1
    simpa only [cyBlockDims_eq] using sum_slotList_get n (fun j => cyMat p j)
  have hq : (q₀ + ∑ k : Fin sl.length, cyBlockRows (sl.get k)) = q₀ + ∑ j : Fin 5, cyCost j * n j := by
    congr 1
    simpa only [cyBlockRows_eq] using sum_slotList_get n cyCost
  rw [ha, hq] at h
  exact h

end Hamming.D4Upper
