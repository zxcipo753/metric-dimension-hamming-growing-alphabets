module
public import Hamming.Contracts
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.List.Perm.Subperm

@[expose] public section

namespace Hamming.D4Upper

open Hamming.Contracts Hamming.SpecGate

abbrev Row4 := ℕ × ℕ × ℕ × ℕ

def row4Get (r : Row4) : Fin 4 → ℕ
  | ⟨0, _⟩ => r.1
  | ⟨1, _⟩ => r.2.1
  | ⟨2, _⟩ => r.2.2.1
  | ⟨3, _⟩ => r.2.2.2

def rowsValid (a : Fin 4 → ℕ) (rows : List Row4) : Bool :=
  rows.all fun r => decide (row4Get r 0 < a 0 ∧ row4Get r 1 < a 1 ∧
    row4Get r 2 < a 2 ∧ row4Get r 3 < a 3)

def mkBoard (a : Fin 4 → ℕ) (rows : List Row4) (hv : rowsValid a rows = true) :
    Board 4 a rows.length := fun r p => ⟨row4Get (rows.get r) p, by
  simp only [rowsValid, List.all_eq_true, decide_eq_true_eq] at hv
  have hr := hv (rows.get r) (rows.get_mem r)
  fin_cases p
  · exact hr.1
  · exact hr.2.1
  · exact hr.2.2.1
  · exact hr.2.2.2⟩

def checkFullPalette (a : Fin 4 → ℕ) (rows : List Row4) : Bool :=
  (List.finRange 4).all fun p =>
    (List.range (a p)).all fun c => rows.any fun r => row4Get r p == c

theorem fullPalette_of_check {a : Fin 4 → ℕ} {rows : List Row4}
    (hv : rowsValid a rows = true) (h : checkFullPalette a rows = true) :
    (mkBoard a rows hv).FullPalette := by
  intro p c
  have hp := List.all_eq_true.mp h p (List.mem_finRange p)
  have hc := List.all_eq_true.mp hp c.val (List.mem_range.mpr c.isLt)
  obtain ⟨v, hmem, heq⟩ := List.any_eq_true.mp hc
  obtain ⟨r, rfl⟩ := List.mem_iff_get.mp hmem
  exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.ext (beq_iff_eq.mp heq)⟩⟩

theorem hasPartialRel_symm {d : ℕ} {a : Fin d → ℕ} {q : ℕ} {B : Board d a q}
    {M N : Finset (Fin d)} (h : B.HasPartialRel M N) : B.HasPartialRel N M := by
  obtain ⟨f, g, hn, hd, he⟩ := h
  exact ⟨g, f, hn.symm, fun p i j => (hd p j i).symm, fun r => (he r).symm⟩

theorem resolves_of_diag_not_hasPartialRel {d : ℕ} {a : Fin d → ℕ} {q : ℕ}
    {B : Board d a q} (h : ∀ M : Finset (Fin d), M.Nonempty → ¬ B.HasPartialRel M M) :
    B.Resolves := by
  classical
  intro x y he
  by_contra hne
  let M := Finset.univ.filter fun p => x p ≠ y p
  have hm : M.Nonempty := by
    by_contra hn
    apply hne
    funext p
    by_contra hp
    exact hn ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩⟩
  apply h M hm
  refine ⟨fun p _ => x p, fun p _ => y p, Or.inl hm,
    fun _ hp _ => (Finset.mem_filter.mp hp).2, ?_⟩
  intro r
  have ht := congrArg (fun n : ℕ => (n : ℤ)) (he r)
  change (B.agreements x r : ℤ) = (B.agreements y r : ℤ) at ht
  rw [B.agreements_eq_sum_colorInd, B.agreements_eq_sum_colorInd] at ht
  have splitSum (z : HammingVertex d a) :
      ∑ p : Fin d, B.colorInd p (z p) r =
        (∑ p ∈ M, B.colorInd p (z p) r) + ∑ p ∈ Finset.univ \ M, B.colorInd p (z p) r := by
    rw [← Finset.sum_union Finset.disjoint_sdiff,
      Finset.union_sdiff_of_subset (Finset.subset_univ M)]
  have hc : ∑ p ∈ Finset.univ \ M, B.colorInd p (x p) r =
      ∑ p ∈ Finset.univ \ M, B.colorInd p (y p) r := by
    refine Finset.sum_congr rfl fun p hp => ?_
    have hp' := (Finset.mem_sdiff.mp hp).2
    have hxy : x p = y p := by simpa [M] using hp'
    rw [hxy]
  rw [splitSum x, splitSum y, hc] at ht
  rw [Finset.sum_attach M (fun p => B.colorInd p (x p) r),
    Finset.sum_attach M (fun p => B.colorInd p (y p) r)]
  exact add_right_cancel ht

def maskOfFinset (S : Finset (Fin 4)) : ℕ :=
  (if (0 : Fin 4) ∈ S then 1 else 0) + (if (1 : Fin 4) ∈ S then 2 else 0) +
  (if (2 : Fin 4) ∈ S then 4 else 0) + (if (3 : Fin 4) ∈ S then 8 else 0)

def pegsOfMask (m : ℕ) : List (Fin 4) := (List.finRange 4).filter fun p => m.testBit p.val

def finsetOfMask (m : ℕ) : Finset (Fin 4) := (pegsOfMask m).toFinset

section
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem maskOfFinset_lt (S : Finset (Fin 4)) : maskOfFinset S < 16 := by
  revert S
  decide

theorem maskOfFinset_empty : maskOfFinset ∅ = 0 := by decide

theorem maskOfFinset_eq_zero_iff (S : Finset (Fin 4)) : maskOfFinset S = 0 ↔ S = ∅ := by
  revert S
  decide

theorem maskOfFinset_disjoint_iff (S T : Finset (Fin 4)) :
    Disjoint S T ↔ (maskOfFinset S &&& maskOfFinset T) = 0 := by
  revert S T
  decide

theorem maskOfFinset_union (S T : Finset (Fin 4)) :
    maskOfFinset (S ∪ T) = (maskOfFinset S ||| maskOfFinset T) := by
  revert S T
  decide

theorem finsetOfMask_maskOfFinset (S : Finset (Fin 4)) :
    finsetOfMask (maskOfFinset S) = S := by
  revert S
  decide

end

theorem maskOfFinset_inj {S T : Finset (Fin 4)} (h : maskOfFinset S = maskOfFinset T) :
    S = T := by simpa only [finsetOfMask_maskOfFinset] using congrArg finsetOfMask h

theorem signatureClosure_mem_of_closed (S C : ℕ → ℕ → Bool) (h0 : C 0 0 = true)
    (hstep : ∀ l < 16, ∀ r < 16, ∀ p < 16, ∀ n < 16,
      C l r = true → S p n = true → (l &&& p) = 0 → (r &&& n) = 0 →
      C (l ||| p) (r ||| n) = true) {L R : Finset (Fin 4)}
    (h : SignatureClosure {mn | S (maskOfFinset mn.1) (maskOfFinset mn.2) = true} (L, R)) :
    C (maskOfFinset L) (maskOfFinset R) = true := by
  have aux {mn : Finset (Fin 4) × Finset (Fin 4)}
      (hc : SignatureClosure {s | S (maskOfFinset s.1) (maskOfFinset s.2) = true} mn) :
      C (maskOfFinset mn.1) (maskOfFinset mn.2) = true := by
    induction hc with
    | zero => simpa only [maskOfFinset_empty] using h0
    | @step l r p n _ hs hl hr ih =>
      simpa only [maskOfFinset_union] using
        hstep _ (maskOfFinset_lt l) _ (maskOfFinset_lt r) _ (maskOfFinset_lt p)
          _ (maskOfFinset_lt n) ih hs ((maskOfFinset_disjoint_iff _ _).mp hl)
          ((maskOfFinset_disjoint_iff _ _).mp hr)
  exact aux h

def checkClosureClosed (S C : ℕ → ℕ → Bool) : Bool :=
  let ms := List.range 16
  C 0 0 && ms.all fun l => ms.all fun r =>
    if C l r then ms.all fun p =>
      if (l &&& p) == 0 then ms.all fun n =>
        if (r &&& n) == 0 && S p n then C (l ||| p) (r ||| n) else true
      else true
    else true

theorem signatureClosure_mem_of_check (S C : ℕ → ℕ → Bool)
    (hc : checkClosureClosed S C = true) {L R : Finset (Fin 4)}
    (h : SignatureClosure {mn | S (maskOfFinset mn.1) (maskOfFinset mn.2) = true} (L, R)) :
    C (maskOfFinset L) (maskOfFinset R) = true := by
  obtain ⟨h0, hall⟩ := Bool.and_eq_true_iff.mp hc
  apply signatureClosure_mem_of_closed S C h0 _ h
  intro l hl r hr p hp n hn hc' hs hlp hrn
  have hl' := List.all_eq_true.mp hall l (List.mem_range.mpr hl)
  have hr' := List.all_eq_true.mp hl' r (List.mem_range.mpr hr)
  simp only [hc', ite_true] at hr'
  have hp' := List.all_eq_true.mp hr' p (List.mem_range.mpr hp)
  simp only [beq_iff_eq.mpr hlp, ite_true] at hp'
  have hn' := List.all_eq_true.mp hp' n (List.mem_range.mpr hn)
  simpa [hrn, hs] using hn'

/-! Each occurrence of a row accounts for one unit of unmatched incidence. -/

def cancelAddOne (r : ℕ) (pos neg : List ℕ) : List ℕ × List ℕ :=
  if neg.contains r then (pos, neg.erase r) else (r :: pos, neg)

private theorem cancelAddOne_hit {r : ℕ} {pos neg : List ℕ} (h : r ∈ neg) :
    cancelAddOne r pos neg = (pos, neg.erase r) := by
  simp only [cancelAddOne, List.contains_iff_mem.mpr h, ite_true]

private theorem cancelAddOne_miss {r : ℕ} {pos neg : List ℕ} (h : r ∉ neg) :
    cancelAddOne r pos neg = (r :: pos, neg) := by
  have hnc : neg.contains r = false := Bool.eq_false_iff.mpr fun he => h (List.contains_iff_mem.mp he)
  simp only [cancelAddOne, hnc, Bool.false_eq_true, ite_false]

def cancelAddRows : List ℕ → List ℕ → List ℕ → List ℕ × List ℕ
  | [], pos, neg => (pos, neg)
  | r :: rs, pos, neg =>
    let t := cancelAddOne r pos neg
    cancelAddRows rs t.1 t.2

def cancelSubOne (r : ℕ) (pos neg : List ℕ) : List ℕ × List ℕ :=
  (cancelAddOne r neg pos).swap

def cancelSubRows (rs pos neg : List ℕ) : List ℕ × List ℕ :=
  (cancelAddRows rs neg pos).swap

def RowsSeparated (pos neg : List ℕ) : Prop := ∀ x ∈ pos, x ∉ neg

theorem cancelAddOne_disjoint (r : ℕ) (pos neg : List ℕ) (h : RowsSeparated pos neg) :
    RowsSeparated (cancelAddOne r pos neg).1 (cancelAddOne r pos neg).2 := by
  by_cases hr : r ∈ neg
  · rw [cancelAddOne_hit hr]
    exact fun x hx hy => h x hx (List.mem_of_mem_erase hy)
  · rw [cancelAddOne_miss hr]
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hr
    · exact h x hx

theorem cancelAddRows_disjoint (rs pos neg : List ℕ) (h : RowsSeparated pos neg) :
    RowsSeparated (cancelAddRows rs pos neg).1 (cancelAddRows rs pos neg).2 := by
  induction rs generalizing pos neg with
  | nil => exact h
  | cons r rs ih => exact ih _ _ (cancelAddOne_disjoint r pos neg h)

def RowsBelow (q : ℕ) (rs : List ℕ) : Prop := ∀ x ∈ rs, x < q

theorem cancelAddOne_bounded {q r : ℕ} {pos neg : List ℕ}
    (hr : r < q) (hp : RowsBelow q pos) (hn : RowsBelow q neg) :
    RowsBelow q (cancelAddOne r pos neg).1 ∧ RowsBelow q (cancelAddOne r pos neg).2 := by
  by_cases hm : r ∈ neg
  · rw [cancelAddOne_hit hm]
    exact ⟨hp, fun x hx => hn x (List.mem_of_mem_erase hx)⟩
  · rw [cancelAddOne_miss hm]
    refine ⟨?_, hn⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hr
    · exact hp x hx

theorem cancelAddRows_bounded {q : ℕ} (rs pos neg : List ℕ)
    (hr : RowsBelow q rs) (hp : RowsBelow q pos) (hn : RowsBelow q neg) :
    RowsBelow q (cancelAddRows rs pos neg).1 ∧ RowsBelow q (cancelAddRows rs pos neg).2 := by
  induction rs generalizing pos neg with
  | nil => exact ⟨hp, hn⟩
  | cons r rs ih =>
    have ht := cancelAddOne_bounded (hr r (by simp)) hp hn
    have tailBound : RowsBelow q rs := fun x hx => hr x (List.mem_cons_of_mem _ hx)
    apply ih <;> first | exact tailBound | exact ht.1 | exact ht.2

theorem cancelAddOne_count (r : ℕ) (pos neg : List ℕ) (x : ℕ) :
    ((cancelAddOne r pos neg).1.count x : ℤ) - ((cancelAddOne r pos neg).2.count x : ℤ) =
      (pos.count x : ℤ) - (neg.count x : ℤ) + (if x = r then 1 else 0) := by
  by_cases hr : r ∈ neg
  · have hpos := List.count_pos_iff.mpr hr
    by_cases hx : x = r
    · subst x
      simp only [cancelAddOne_hit hr, ite_true, List.count_erase_self]
      omega
    · simp only [cancelAddOne_hit hr, hx, ite_false, List.count_erase_of_ne hx, add_zero]
  · by_cases hx : x = r
    · subst x
      simp only [cancelAddOne_miss hr, ite_true, List.count_cons_self]
      omega
    · simp only [cancelAddOne_miss hr, hx, ite_false, List.count_cons_of_ne (Ne.symm hx), add_zero]

theorem cancelAddRows_count (rs pos neg : List ℕ) (x : ℕ) :
    ((cancelAddRows rs pos neg).1.count x : ℤ) - ((cancelAddRows rs pos neg).2.count x : ℤ) =
      (pos.count x : ℤ) - (neg.count x : ℤ) + (rs.count x : ℤ) := by
  induction rs generalizing pos neg with
  | nil => simp [cancelAddRows]
  | cons r rs ih =>
    simp only [cancelAddRows, ih, cancelAddOne_count]
    by_cases hx : x = r
    · subst x
      simp only [ite_true, List.count_cons_self]
      omega
    · simp only [hx, ite_false, List.count_cons_of_ne (Ne.symm hx), add_zero]

theorem cancelAddRows_count_of_nodup (rs pos neg : List ℕ) (hn : rs.Nodup) (x : ℕ) :
    ((cancelAddRows rs pos neg).1.count x : ℤ) - ((cancelAddRows rs pos neg).2.count x : ℤ) =
      (pos.count x : ℤ) - (neg.count x : ℤ) + (if x ∈ rs then 1 else 0) := by
  rw [cancelAddRows_count]
  by_cases hx : x ∈ rs
  · simp [hx, hn.count_of_mem hx]
  · simp [hx, List.count_eq_zero_of_not_mem hx]

/-! The search uses a table of row indices for each peg and color. Its bounds
and incidence lists are shared by all mask pairs in a batch. -/

def getRowVal (rows : List Row4) (r : ℕ) (p : Fin 4) : ℕ :=
  row4Get (rows.getD r (0, 0, 0, 0)) p

def classRows (rows : List Row4) (p : Fin 4) (c : ℕ) : List ℕ :=
  ((rows.zipIdx).filter fun rc => row4Get rc.1 p == c).map Prod.snd

private theorem classRows_mem (rows : List Row4) (p : Fin 4) (c r : ℕ) :
    r ∈ classRows rows p c ↔ r < rows.length ∧ getRowVal rows r p = c := by
  constructor
  · intro h
    obtain ⟨⟨v, i⟩, hm, rfl⟩ := List.mem_map.mp h
    obtain ⟨hv, he⟩ := List.mem_filter.mp hm
    have hi := List.mk_mem_zipIdx_iff_getElem?.mp hv
    obtain ⟨hlt, _⟩ := List.getElem?_eq_some_iff.mp hi
    refine ⟨hlt, ?_⟩
    simpa only [getRowVal, List.getD_eq_getElem?_getD, hi, Option.getD_some] using
      (show row4Get v p = c from beq_iff_eq.mp he)
  · rintro ⟨hr, he⟩
    have hi := List.getElem?_eq_getElem (l := rows) hr
    refine List.mem_map.mpr ⟨(rows[r], r), List.mem_filter.mpr
      ⟨List.mk_mem_zipIdx_iff_getElem?.mpr hi, beq_iff_eq.mpr ?_⟩, rfl⟩
    simpa only [getRowVal, List.getD_eq_getElem?_getD, hi, Option.getD_some] using he

private theorem classRows_nodup (rows : List Row4) (p : Fin 4) (c : ℕ) :
    (classRows rows p c).Nodup := by
  unfold classRows
  apply List.Nodup.sublist (List.Sublist.map Prod.snd List.filter_sublist)
  rw [List.zipIdx_map_snd]
  exact List.nodup_range' _

def cache4 {α : Type} (f : Fin 4 → α) : Fin 4 → α := ![f 0, f 1, f 2, f 3]

private theorem cache4_apply {α : Type} (f : Fin 4 → α) (p : Fin 4) :
    cache4 f p = f p := by fin_cases p <;> rfl

abbrev ClassTable := Fin 4 → List (List ℕ)

def ccTable (a : Fin 4 → ℕ) (rows : List Row4) : ClassTable :=
  cache4 fun p => (List.range (a p)).map (classRows rows p)

def ccGet (cc : ClassTable) (p : Fin 4) (c : ℕ) : List ℕ := (cc p).getD c []

private theorem ccGet_valid {a : Fin 4 → ℕ} {rows : List Row4} {p : Fin 4} {c : ℕ}
    (hc : c < a p) : ccGet (ccTable a rows) p c = classRows rows p c := by
  simp only [ccGet, ccTable, cache4_apply, List.getD_eq_getElem?_getD,
    List.getElem?_map, List.getElem?_range hc, Option.map_some, Option.getD_some]

def maxSz (cc : ClassTable) : Fin 4 → ℕ :=
  cache4 fun p => ((cc p).map List.length).max?.getD 0

def sumMaxSz (sz : Fin 4 → ℕ) : List (Fin 4) → ℕ
  | [] => 0
  | p :: ps => sz p + sumMaxSz sz ps

private theorem classRows_le_max {a : Fin 4 → ℕ} {rows : List Row4} {p : Fin 4} {c : ℕ}
    (hc : c < a p) :
    (ccGet (ccTable a rows) p c).length ≤ maxSz (ccTable a rows) p := by
  rw [ccGet_valid hc, maxSz, cache4_apply]
  apply List.le_max?_getD_of_mem
  apply List.mem_map.mpr
  refine ⟨classRows rows p c, ?_, rfl⟩
  rw [ccTable, cache4_apply]
  exact List.mem_map.mpr ⟨c, List.mem_range.mpr hc, rfl⟩

def lookupVal : List (Fin 4 × ℕ) → Fin 4 → Option ℕ
  | [], _ => none
  | (q, c) :: vs, p => if q == p then some c else lookupVal vs p

structure SearchSide where
  rem : List (Fin 4)
  vals : List (Fin 4 × ℕ)
  residual : List ℕ

def assignColor (cc : ClassTable) (u v : SearchSide) (p : Fin 4) (c : ℕ) :
    SearchSide × SearchSide :=
  let t := cancelAddRows (ccGet cc p c) u.residual v.residual
  (⟨u.rem.erase p, (p, c) :: u.vals, t.1⟩, { v with residual := t.2 })

def tryColor (cc : ClassTable) (ok : Fin 4 → ℕ → ℕ → Bool)
    (next : SearchSide → SearchSide → Bool) (u v : SearchSide) (p : Fin 4) (c : ℕ) : Bool :=
  let run (_ : Unit) :=
    let t := assignColor cc u v p c
    next t.1 t.2
  match lookupVal v.vals p with
  | none => run ()
  | some d => if ok p c d then run () else true

def pickHead {α : Type} (xs ys : List α) (prefer : α → α → Bool)
    (left right : α → Bool) (empty : Unit → Bool) : Bool :=
  match xs, ys with
  | [], [] => empty ()
  | x :: _, [] => left x
  | [], y :: _ => right y
  | x :: _, y :: _ => if prefer x y then left x else right y

def freeChoice (a : Fin 4 → ℕ) (symPeg : Option (Fin 4)) (u v : SearchSide)
    (plus minus : Fin 4 → ℕ → Bool) : Bool :=
  let usual (_ : Unit) := pickHead u.rem v.rem (fun p q => decide (a p ≤ a q))
    (fun p => (List.range (a p)).all (plus p))
    (fun p => (List.range (a p)).all (minus p)) (fun _ => false)
  match symPeg with
  | some p => if u.rem.contains p then (List.range (a p - 1)).all (plus p) else usual ()
  | none => usual ()

def colorOK (symPeg : Option (Fin 4)) (p : Fin 4) (c d : ℕ) : Bool :=
  c != d && (symPeg != some p || decide (c < d))

def tooLong (sz : Fin 4 → ℕ) (u v : SearchSide) : Bool :=
  decide (sumMaxSz sz v.rem < u.residual.length) ||
    decide (sumMaxSz sz u.rem < v.residual.length)

def refuteLoop (a : Fin 4 → ℕ) (rows : List Row4) (cc : ClassTable) (sz : Fin 4 → ℕ)
    (symPeg : Option (Fin 4)) : ℕ → SearchSide → SearchSide → Bool
  | 0, u, v => tooLong sz u v
  | fuel + 1, u, v =>
    if tooLong sz u v then true else
      let next := fun t w => refuteLoop a rows cc sz symPeg fuel t w
      let plus := tryColor cc (colorOK symPeg) next u v
      let minus := tryColor cc (fun p c d => colorOK symPeg p d c) (fun t s => next s t) v u
      pickHead u.residual v.residual (fun _ _ => decide (v.rem.length ≤ u.rem.length))
        (fun r => v.rem.all fun p => minus p (getRowVal rows r p))
        (fun r => u.rem.all fun p => plus p (getRowVal rows r p))
        (fun _ => freeChoice a symPeg u v plus minus)
termination_by structural fuel _ _ => fuel

/-! With a fixed completion, the residual on each side together with the
future incidences has the same multiplicity on both sides at every row. -/

private def future (cc : ClassTable) (f : Fin 4 → ℕ) (ps : List (Fin 4)) : List ℕ :=
  ps.flatMap fun p => ccGet cc p (f p)

private structure SideFits (a f : Fin 4 → ℕ) (s : SearchSide) : Prop where
  bound : ∀ p ∈ s.rem, f p < a p
  assigned : ∀ p c, lookupVal s.vals p = some c → c = f p

private structure Completes (a : Fin 4 → ℕ) (cc : ClassTable) (f g : Fin 4 → ℕ)
    (u v : SearchSide) : Prop where
  leftFits : SideFits a f u
  rightFits : SideFits a g v
  separated : RowsSeparated u.residual v.residual
  balance : ∀ x, u.residual.count x + (future cc f u.rem).count x =
    v.residual.count x + (future cc g v.rem).count x

private theorem Completes.swap {a f g : Fin 4 → ℕ} {cc : ClassTable} {u v : SearchSide}
    (h : Completes a cc f g u v) : Completes a cc g f v u :=
  ⟨h.rightFits, h.leftFits, fun x hx hy => h.separated x hy hx, fun x => (h.balance x).symm⟩

private theorem Completes.assign {a f g : Fin 4 → ℕ} {cc : ClassTable} {u v : SearchSide}
    (h : Completes a cc f g u v) {p : Fin 4} (hp : p ∈ u.rem) :
    Completes a cc f g (assignColor cc u v p (f p)).1 (assignColor cc u v p (f p)).2 := by
  refine ⟨⟨fun j hj => h.leftFits.bound j (List.mem_of_mem_erase hj), ?_⟩,
    ⟨h.rightFits.bound, h.rightFits.assigned⟩,
    cancelAddRows_disjoint _ _ _ h.separated, ?_⟩
  · intro j c hj
    change (if p == j then some (f p) else lookupVal u.vals j) = some c at hj
    by_cases he : p = j
    · subst j
      simpa using hj.symm
    · exact h.leftFits.assigned j c (by simpa [he] using hj)
  · intro x
    have hperm := List.Perm.flatMap_right (fun j => ccGet cc j (f j)) (List.perm_cons_erase hp)
    have hcnt : (future cc f u.rem).count x =
        (ccGet cc p (f p)).count x + (future cc f (u.rem.erase p)).count x := by
      simpa only [future, List.flatMap_cons, List.count_append] using hperm.count_eq x
    have hd := cancelAddRows_count (ccGet cc p (f p)) u.residual v.residual x
    have hb := h.balance x
    change (cancelAddRows (ccGet cc p (f p)) u.residual v.residual).1.count x +
        (future cc f (u.rem.erase p)).count x =
      (cancelAddRows (ccGet cc p (f p)) u.residual v.residual).2.count x +
        (future cc g v.rem).count x
    omega

private theorem Completes.residual_le {a f g : Fin 4 → ℕ} {cc : ClassTable} {u v : SearchSide}
    (h : Completes a cc f g u v) (x : ℕ) :
    u.residual.count x ≤ (future cc g v.rem).count x := by
  by_cases hx : x ∈ u.residual
  · have hn := List.count_eq_zero_of_not_mem (h.separated x hx)
    have hb := h.balance x
    omega
  · rw [List.count_eq_zero_of_not_mem hx]
    exact Nat.zero_le _

private theorem future_length_le {a g : Fin 4 → ℕ} {rows : List Row4}
    (ps : List (Fin 4)) (hb : ∀ p ∈ ps, g p < a p) :
    (future (ccTable a rows) g ps).length ≤ sumMaxSz (maxSz (ccTable a rows)) ps := by
  induction ps with
  | nil => exact Nat.le_refl 0
  | cons p ps ih =>
    change ((ccGet (ccTable a rows) p (g p)) ++ future (ccTable a rows) g ps).length ≤
      maxSz (ccTable a rows) p + sumMaxSz (maxSz (ccTable a rows)) ps
    rw [List.length_append]
    exact Nat.add_le_add (classRows_le_max (hb p (by simp)))
      (ih (fun j hj => hb j (List.mem_cons_of_mem _ hj)))

private theorem Completes.fits_length {a f g : Fin 4 → ℕ} {rows : List Row4} {u v : SearchSide}
    (h : Completes a (ccTable a rows) f g u v) :
    u.residual.length ≤ sumMaxSz (maxSz (ccTable a rows)) v.rem :=
  (List.subperm_iff_count.mpr h.residual_le).length_le.trans
    (future_length_le _ h.rightFits.bound)

private theorem Completes.not_tooLong {a f g : Fin 4 → ℕ} {rows : List Row4} {u v : SearchSide}
    (h : Completes a (ccTable a rows) f g u v) : tooLong (maxSz (ccTable a rows)) u v = false :=
  Bool.or_eq_false_iff.mpr
    ⟨decide_eq_false_iff_not.mpr (Nat.not_lt_of_ge h.fits_length),
      decide_eq_false_iff_not.mpr (Nat.not_lt_of_ge h.swap.fits_length)⟩

private theorem Completes.forced {a f g : Fin 4 → ℕ} {rows : List Row4} {u v : SearchSide}
    (h : Completes a (ccTable a rows) f g u v) {r : ℕ} (hr : r ∈ u.residual) :
    ∃ p ∈ v.rem, getRowVal rows r p = g p := by
  have hpos := (List.count_pos_iff.mpr hr).trans_le (h.residual_le r)
  obtain ⟨p, hp, hmem⟩ := List.mem_flatMap.mp (List.count_pos_iff.mp hpos)
  rw [ccGet_valid (h.rightFits.bound p hp)] at hmem
  exact ⟨p, hp, ((classRows_mem _ _ _ _).mp hmem).2⟩

private theorem tryColor_false {a f g : Fin 4 → ℕ} {cc : ClassTable} {u v : SearchSide}
    {ok : Fin 4 → ℕ → ℕ → Bool} {next : SearchSide → SearchSide → Bool}
    (h : Completes a cc f g u v) {p : Fin 4} (hp : p ∈ u.rem)
    (hok : ok p (f p) (g p) = true)
    (hn : ∀ s t, Completes a cc f g s t → next s t = false) :
    tryColor cc ok next u v p (f p) = false := by
  have ht := hn _ _ (h.assign hp)
  cases he : lookupVal v.vals p with
  | none => simpa only [tryColor, he] using ht
  | some c =>
    have hc := h.rightFits.assigned p c he
    subst c
    simpa only [tryColor, he, hok, ite_true] using ht

private theorem pickHead_false {α : Type} {xs ys : List α} {prefer : α → α → Bool}
    {left right : α → Bool} {empty : Unit → Bool}
    (hl : ∀ x ∈ xs, left x = false) (hr : ∀ y ∈ ys, right y = false) (he : empty () = false) :
    pickHead xs ys prefer left right empty = false := by
  cases xs with
  | nil =>
    cases ys with
    | nil => exact he
    | cons y ys => exact hr y (by simp)
  | cons x xs =>
    cases ys with
    | nil => exact hl x (by simp)
    | cons y ys =>
      change (if prefer x y then left x else right y) = false
      split
      · exact hl x (by simp)
      · exact hr y (by simp)

private theorem range_all_false {n c : ℕ} {k : ℕ → Bool} (hc : c < n) (hk : k c = false) :
    (List.range n).all k = false :=
  List.all_eq_false.mpr ⟨c, List.mem_range.mpr hc, Bool.eq_false_iff.mp hk⟩

private theorem freeChoice_false {a f g : Fin 4 → ℕ} {s : Option (Fin 4)} {u v : SearchSide}
    {plus minus : Fin 4 → ℕ → Bool}
    (hu : SideFits a f u) (hv : SideFits a g v)
    (hs : ∀ p, s = some p → f p < g p ∧ g p < a p)
    (hp : ∀ p ∈ u.rem, plus p (f p) = false)
    (hn : ∀ p ∈ v.rem, minus p (g p) = false) : freeChoice a s u v plus minus = false := by
  have usual := @pickHead_false (Fin 4) u.rem v.rem (fun p q => decide (a p ≤ a q))
    (fun p => (List.range (a p)).all (plus p)) (fun p => (List.range (a p)).all (minus p))
    (fun _ => false) (fun p hm => range_all_false (hu.bound p hm) (hp p hm))
    (fun p hm => range_all_false (hv.bound p hm) (hn p hm)) rfl
  cases s with
  | none => exact usual
  | some p =>
    by_cases hm : p ∈ u.rem
    · obtain ⟨hlt, hb⟩ := hs p rfl
      have hc : f p < a p - 1 := by omega
      simpa only [freeChoice, List.contains_iff_mem.mpr hm, ite_true] using
        range_all_false hc (hp p hm)
    · have hmiss : u.rem.contains p = false := Bool.eq_false_iff.mpr fun h => hm (List.contains_iff_mem.mp h)
      simpa only [freeChoice, hmiss, Bool.false_eq_true, ite_false] using usual

private theorem refuteLoop_false {a f g : Fin 4 → ℕ} {rows : List Row4} {s : Option (Fin 4)}
    (hd : ∀ p, f p ≠ g p) (hs : ∀ p, s = some p → f p < g p ∧ g p < a p)
    (fuel : ℕ) (u v : SearchSide) (h : Completes a (ccTable a rows) f g u v) :
    refuteLoop a rows (ccTable a rows) (maxSz (ccTable a rows)) s fuel u v = false := by
  have hok (p : Fin 4) : colorOK s p (f p) (g p) = true := by
    by_cases he : s = some p
    · simp [colorOK, he, hd p, (hs p he).1]
    · simp [colorOK, he, hd p]
  induction fuel generalizing u v with
  | zero => exact h.not_tooLong
  | succ fuel ih =>
    let cc := ccTable a rows
    let next := refuteLoop a rows cc (maxSz cc) s fuel
    let plus := tryColor cc (colorOK s) next u v
    let minus := tryColor cc (fun p c d => colorOK s p d c) (fun t w => next w t) v u
    have hp (p : Fin 4) (hm : p ∈ u.rem) : plus p (f p) = false :=
      tryColor_false (ok := colorOK s) (next := next) h hm (hok p) ih
    have hn (p : Fin 4) (hm : p ∈ v.rem) : minus p (g p) = false :=
      tryColor_false (ok := fun j c d => colorOK s j d c) (next := fun t w => next w t)
        h.swap hm (hok p) (fun t w hw => ih w t hw.swap)
    rw [refuteLoop]
    simp only [h.not_tooLong, Bool.false_eq_true, ite_false]
    apply pickHead_false
    · intro r hr
      obtain ⟨p, hm, he⟩ := h.forced hr
      apply List.all_eq_false.mpr
      exact ⟨p, hm, Bool.eq_false_iff.mp (he.symm ▸ hn p hm)⟩
    · intro r hr
      obtain ⟨p, hm, he⟩ := h.swap.forced hr
      apply List.all_eq_false.mpr
      exact ⟨p, hm, Bool.eq_false_iff.mp (he.symm ▸ hp p hm)⟩
    · exact freeChoice_false h.leftFits h.rightFits hs hp hn

def startSide (ps : List (Fin 4)) : SearchSide := ⟨ps, [], []⟩

def refuteMaskPairWith (a : Fin 4 → ℕ) (rows : List Row4) (cc : ClassTable)
    (sz : Fin 4 → ℕ) (m n : ℕ) : Bool :=
  let left := pegsOfMask m
  let right := pegsOfMask n
  refuteLoop a rows cc sz (if m == n then left.head? else none) 8
    (startSide left) (startSide right)

def refuteMaskPair (a : Fin 4 → ℕ) (rows : List Row4) (m n : ℕ) : Bool :=
  let cc := ccTable a rows
  refuteMaskPairWith a rows cc (maxSz cc) m n

def refuteMaskPairs (a : Fin 4 → ℕ) (rows : List Row4) (pairs : List (ℕ × ℕ)) : Bool :=
  let cc := ccTable a rows
  let sz := maxSz cc
  pairs.all fun mn => refuteMaskPairWith a rows cc sz mn.1 mn.2

private theorem count_incidence {a : Fin 4 → ℕ} {rows : List Row4}
    (hv : rowsValid a rows = true) (p : Fin 4) (c : Fin (a p)) (r : Fin rows.length) :
    ((ccGet (ccTable a rows) p c.val).count r.val : ℤ) = (mkBoard a rows hv).colorInd p c r := by
  have hval : getRowVal rows r.val p = ((mkBoard a rows hv) r p).val := by
    change row4Get (rows.getD r.val (0, 0, 0, 0)) p = row4Get rows[r.val] p
    simp [List.getD_eq_getElem?_getD]
  rw [ccGet_valid c.isLt, (classRows_nodup rows p c.val).count]
  simp only [classRows_mem, hval, Board.colorInd, r.isLt, true_and]
  by_cases he : (mkBoard a rows hv) r p = c
  · simp [he]
  · have hne : ((mkBoard a rows hv) r p).val ≠ c.val := fun hm => he (Fin.ext hm)
    simp [he, hne]

private theorem initial_count {a : Fin 4 → ℕ} {rows : List Row4}
    (hv : rowsValid a rows = true) {ps : List (Fin 4)} (hn : ps.Nodup)
    (w : ∀ p, p ∈ ps.toFinset → Fin (a p)) (f : Fin 4 → ℕ)
    (hf : ∀ p (hp : p ∈ ps.toFinset), f p = (w p hp).val) (r : Fin rows.length) :
    ((future (ccTable a rows) f ps).count r.val : ℤ) =
      ∑ p ∈ ps.toFinset.attach, (mkBoard a rows hv).colorInd p.1 (w p.1 p.2) r := by
  let k (p : Fin 4) := (ccGet (ccTable a rows) p (f p)).count r.val
  have hc : (future (ccTable a rows) f ps).count r.val = (ps.map k).sum :=
    List.count_flatMap
  rw [hc, ← List.sum_toFinset k hn, Nat.cast_sum,
    ← Finset.sum_attach ps.toFinset (fun p => (k p : ℤ))]
  refine Finset.sum_congr rfl fun p _ => ?_
  change ((ccGet (ccTable a rows) p.1 (f p.1)).count r.val : ℤ) = _
  rw [hf p.1 p.2]
  exact count_incidence hv p.1 (w p.1 p.2) r

private theorem future_outside {a f : Fin 4 → ℕ} {rows : List Row4} {ps : List (Fin 4)}
    (hb : ∀ p ∈ ps, f p < a p) {x : ℕ} (hx : ¬ x < rows.length) :
    (future (ccTable a rows) f ps).count x = 0 := by
  apply List.count_eq_zero_of_not_mem
  intro hm
  obtain ⟨p, hp, hpc⟩ := List.mem_flatMap.mp hm
  rw [ccGet_valid (hb p hp)] at hpc
  exact hx ((classRows_mem _ _ _ _).mp hpc).1

private theorem initial_completion {a : Fin 4 → ℕ} {rows : List Row4}
    (hv : rowsValid a rows = true) {ps ns : List (Fin 4)} (hps : ps.Nodup) (hns : ns.Nodup)
    (h : (mkBoard a rows hv).HasPartialRel ps.toFinset ns.toFinset) :
    ∃ f g : Fin 4 → ℕ, (∀ p, f p ≠ g p) ∧
      Completes a (ccTable a rows) f g (startSide ps) (startSide ns) := by
  obtain ⟨w, z, _, hd, hsum⟩ := h
  let f (p : Fin 4) := if hp : p ∈ ps.toFinset then (w p hp).val else a p
  let g (p : Fin 4) := if hp : p ∈ ns.toFinset then (z p hp).val else a p + 1
  have hf (p : Fin 4) (hp : p ∈ ps.toFinset) : f p = (w p hp).val := by simp only [f, hp, dite_true]
  have hg (p : Fin 4) (hp : p ∈ ns.toFinset) : g p = (z p hp).val := by simp only [g, hp, dite_true]
  have bf (p : Fin 4) (hp : p ∈ ps) : f p < a p := by
    rw [hf p (List.mem_toFinset.mpr hp)]
    exact Fin.isLt _
  have bg (p : Fin 4) (hp : p ∈ ns) : g p < a p := by
    rw [hg p (List.mem_toFinset.mpr hp)]
    exact Fin.isLt _
  refine ⟨f, g, ?_, ⟨⟨bf, by simp [startSide, lookupVal]⟩,
    ⟨bg, by simp [startSide, lookupVal]⟩, by simp [RowsSeparated, startSide], ?_⟩⟩
  · intro p
    by_cases hp : p ∈ ps.toFinset
    · rw [hf p hp]
      by_cases hn : p ∈ ns.toFinset
      · rw [hg p hn]
        exact Fin.val_ne_of_ne (hd p hp hn)
      · have hb := (w p hp).isLt
        simp only [g, hn, dite_false]
        omega
    · simp only [f, hp, dite_false]
      by_cases hn : p ∈ ns.toFinset
      · rw [hg p hn]
        exact Ne.symm (Nat.ne_of_lt (z p hn).isLt)
      · have hg' : g p = a p + 1 := by simp only [g, hn, dite_false]
        rw [hg']
        omega
  · intro x
    simp only [startSide, List.count_nil, Nat.zero_add]
    by_cases hx : x < rows.length
    · let r : Fin rows.length := ⟨x, hx⟩
      have he := (initial_count hv hps w f hf r).trans
        ((hsum r).trans (initial_count hv hns z g hg r).symm)
      exact_mod_cast he
    · rw [future_outside bf hx, future_outside bg hx]

theorem not_hasPartialRel_of_refuteMaskPair {a : Fin 4 → ℕ} {rows : List Row4}
    (hv : rowsValid a rows = true) {m n : ℕ} (hc : refuteMaskPair a rows m n = true) :
    ¬ (mkBoard a rows hv).HasPartialRel (finsetOfMask m) (finsetOfMask n) := by
  intro hr
  have nd (k : ℕ) : (pegsOfMask k).Nodup :=
    List.Nodup.filter _ (List.nodup_finRange 4)
  obtain ⟨f, g, hd, h⟩ := initial_completion hv (nd m) (nd n) hr
  suffices he : refuteMaskPair a rows m n = false by exact (Bool.eq_false_iff.mp he) hc
  unfold refuteMaskPair refuteMaskPairWith
  dsimp only
  by_cases he : m = n
  · subst n
    simp only [beq_self_eq_true, ite_true]
    cases hs : (pegsOfMask m).head? with
    | none => exact refuteLoop_false hd (by simp) _ _ _ h
    | some p =>
      obtain ⟨ts, ht⟩ := List.head?_eq_some_iff.mp hs
      have hp : p ∈ (startSide (pegsOfMask m)).rem := by
        change p ∈ pegsOfMask m
        rw [ht]
        exact List.Mem.head _
      by_cases hlt : f p < g p
      · apply refuteLoop_false hd _ _ _ _ h
        intro j hj
        have heq : p = j := Option.some.inj hj
        subst j
        exact ⟨hlt, h.rightFits.bound p hp⟩
      · apply refuteLoop_false (fun j => (hd j).symm) _ _ _ _ h.swap
        intro j hj
        have heq : p = j := Option.some.inj hj
        subst j
        exact ⟨lt_of_le_of_ne (Nat.le_of_not_gt hlt) (hd p).symm, h.leftFits.bound p hp⟩
  · have hne : (m == n) = false := Bool.eq_false_iff.mpr fun hmn => he (beq_iff_eq.mp hmn)
    simp only [hne, Bool.false_eq_true, ite_false]
    exact refuteLoop_false hd (by simp) _ _ _ h

theorem not_hasPartialRel_of_refuteMaskPairs {a : Fin 4 → ℕ} {rows : List Row4}
    (hv : rowsValid a rows = true) {pairs : List (ℕ × ℕ)}
    (hc : refuteMaskPairs a rows pairs = true) :
    ∀ p ∈ pairs, ¬ (mkBoard a rows hv).HasPartialRel (finsetOfMask p.1) (finsetOfMask p.2) := by
  intro p hp
  exact not_hasPartialRel_of_refuteMaskPair hv (List.all_eq_true.mp hc p hp)

def canonPairs (forb : ℕ → ℕ → Bool) : List (ℕ × ℕ) :=
  (List.range 16).flatMap fun m =>
    (((List.range 16).filter fun n => decide (m ≤ n) && forb m n)).map fun n => (m, n)

private theorem mem_canonPairs {forb : ℕ → ℕ → Bool} {m n : ℕ} (hm : m < 16)
    (hn : n < 16) (hle : m ≤ n) (hf : forb m n = true) : (m, n) ∈ canonPairs forb := by
  apply List.mem_flatMap.mpr
  refine ⟨m, List.mem_range.mpr hm, List.mem_map.mpr ⟨n, List.mem_filter.mpr
    ⟨List.mem_range.mpr hn, ?_⟩, rfl⟩⟩
  simp [hle, hf]

theorem certify_forbidden_masks {a : Fin 4 → ℕ} {rows : List Row4}
    (hv : rowsValid a rows = true) (forb : ℕ → ℕ → Bool)
    (hsym : ∀ m n, forb m n = forb n m) (_hzero : forb 0 0 = false)
    (hc : refuteMaskPairs a rows (canonPairs forb) = true) (M N : Finset (Fin 4))
    (hf : forb (maskOfFinset M) (maskOfFinset N) = true) :
    ¬ (mkBoard a rows hv).HasPartialRel M N := by
  have ordered (P Q : Finset (Fin 4)) (hle : maskOfFinset P ≤ maskOfFinset Q)
      (hforb : forb (maskOfFinset P) (maskOfFinset Q) = true) :
      ¬ (mkBoard a rows hv).HasPartialRel P Q := by
    have hm := mem_canonPairs (maskOfFinset_lt P) (maskOfFinset_lt Q) hle hforb
    simpa only [finsetOfMask_maskOfFinset] using
      not_hasPartialRel_of_refuteMaskPairs hv hc (maskOfFinset P, maskOfFinset Q) hm
  rcases le_total (maskOfFinset M) (maskOfFinset N) with h | h
  · exact ordered M N h hf
  · exact fun hr => ordered N M h ((hsym _ _).trans hf) (hasPartialRel_symm hr)

end Hamming.D4Upper
