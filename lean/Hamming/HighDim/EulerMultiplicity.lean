module

public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# Euler Multiplicity Bound (`Lemma 8.3`)

Purely combinatorial proof of Lemma 8.3: given a finite set `S` of `k` labeled 2-element
edges on a vertex set `V_0 = ⋃_{p ∈ S} ends p` that admits at least one Euler traversal
starting at `u_0`, let `r` satisfy `k + 1 ≤ |V_0| + r`. Then the number of distinct Euler
traversals of `S` starting at `u_0` is at most `k ^ (2 * r + 1)`.

The proof uses the exact choice-budget potential
`Φ(u, U) = (∑ v ∈ V_0, (remDeg U v - 2)) + (if 2 ≤ remDeg U u then 1 else 0)`,
which stays invariant on forced moves (`remDeg U u = 1`) and drops by at least `1` on
every branching move (`remDeg U u ≥ 2`).
-/

namespace Hamming.HighDim

section EulerMultiplicity

variable {V E : Type*} [DecidableEq V] [DecidableEq E]

/-- Number of remaining edges in `U` incident to vertex `v`. -/
def remDeg (ends : E → Finset V) (U : Finset E) (v : V) : ℕ :=
  (U.filter (fun p => v ∈ ends p)).card

/-- Choice-budget potential `Φ(u, U)` for backwards Euler traversals. -/
def eulerPotential (V₀ : Finset V) (ends : E → Finset V) (u : V) (U : Finset E) : ℕ :=
  (∑ v ∈ V₀, (remDeg ends U v - 2)) + (if 2 ≤ remDeg ends U u then 1 else 0)

/-- Predicate that `l : List E` is a valid Euler traversal of edge set `U` starting at `u`. -/
def IsEulerWalk (ends : E → Finset V) : V → Finset E → List E → Prop
  | _, U, [] => U = ∅
  | u, U, p :: t =>
    p ∈ U ∧ u ∈ ends p ∧ ∃ u' ∈ ends p, u' ≠ u ∧ IsEulerWalk ends u' (U.erase p) t

private theorem exists_unique_other_end {s : Finset V} {u : V}
    (hs : s.card = 2) (hu : u ∈ s) :
    ∃ u' ∈ s, u' ≠ u ∧ ∀ w ∈ s, w = u ∨ w = u' := by
  have herase : (s.erase u).card = 1 := by
    rw [Finset.card_erase_of_mem hu, hs]
  obtain ⟨u', hu'⟩ := Finset.card_eq_one.mp herase
  have hu'mem : u' ∈ s.erase u := by rw [hu']; exact Finset.mem_singleton_self u'
  have hu's : u' ∈ s := (Finset.mem_erase.mp hu'mem).2
  have hu'ne : u' ≠ u := (Finset.mem_erase.mp hu'mem).1
  refine ⟨u', hu's, hu'ne, ?_⟩
  intro w hw
  by_cases hwu : w = u
  · exact Or.inl hwu
  · right
    have hw_er : w ∈ s.erase u := Finset.mem_erase.mpr ⟨hwu, hw⟩
    rw [hu'] at hw_er
    exact Finset.mem_singleton.mp hw_er

private theorem remDeg_erase_edge {ends : E → Finset V} {U : Finset E} {p : E} {u u' : V}
    (hp : p ∈ U) (h2 : (ends p).card = 2) (hu : u ∈ ends p) (hu' : u' ∈ ends p) (hne : u' ≠ u) :
    (∀ v : V, v ≠ u → v ≠ u' → remDeg ends (U.erase p) v = remDeg ends U v) ∧
    remDeg ends (U.erase p) u + 1 = remDeg ends U u ∧
    remDeg ends (U.erase p) u' + 1 = remDeg ends U u' := by
  obtain ⟨w, _, _, hall⟩ := exists_unique_other_end h2 hu
  have hwu' : u' = w := (hall u' hu').resolve_left hne
  subst hwu'
  have hmem_iff : ∀ v : V, v ∈ ends p ↔ v = u ∨ v = u' := by
    intro v
    constructor
    · exact hall v
    · rintro (rfl | rfl) <;> assumption
  have hfilter_erase : ∀ v : V,
      (U.erase p).filter (fun e => v ∈ ends e) =
        (U.filter (fun e => v ∈ ends e)).erase p := by
    intro v
    ext e
    simp only [Finset.mem_filter, Finset.mem_erase]
    tauto
  refine ⟨?_, ?_, ?_⟩
  · intro v hvu hvu'
    unfold remDeg
    rw [hfilter_erase v, Finset.erase_eq_of_notMem]
    simp only [Finset.mem_filter, not_and]
    intro _ hvin
    rcases (hmem_iff v).mp hvin with rfl | rfl
    · exact hvu rfl
    · exact hvu' rfl
  · unfold remDeg
    rw [hfilter_erase u]
    have hpin : p ∈ U.filter (fun e => u ∈ ends e) := Finset.mem_filter.mpr ⟨hp, hu⟩
    have hcard := Finset.card_erase_of_mem hpin
    have hpos : 0 < (U.filter (fun e => u ∈ ends e)).card := Finset.card_pos.mpr ⟨p, hpin⟩
    omega
  · unfold remDeg
    rw [hfilter_erase u']
    have hpin : p ∈ U.filter (fun e => u' ∈ ends e) := Finset.mem_filter.mpr ⟨hp, hu'⟩
    have hcard := Finset.card_erase_of_mem hpin
    have hpos : 0 < (U.filter (fun e => u' ∈ ends e)).card := Finset.card_pos.mpr ⟨p, hpin⟩
    omega

private theorem eulerPotential_step {V₀ : Finset V} {ends : E → Finset V} {U : Finset E}
    {p : E} {u u' : V}
    (hp : p ∈ U) (h2 : (ends p).card = 2) (hsub : ends p ⊆ V₀)
    (hu : u ∈ ends p) (hu' : u' ∈ ends p) (hne : u' ≠ u) :
    (remDeg ends U u = 1 → eulerPotential V₀ ends u' (U.erase p) = eulerPotential V₀ ends u U) ∧
    (2 ≤ remDeg ends U u → eulerPotential V₀ ends u' (U.erase p) + 1 ≤ eulerPotential V₀ ends u U) := by
  obtain ⟨hother, hdu, hdu'⟩ := remDeg_erase_edge hp h2 hu hu' hne
  have huV : u ∈ V₀ := hsub hu
  have hu'V : u' ∈ V₀ := hsub hu'
  have hsum_split : ∀ f : V → ℕ,
      ∑ v ∈ V₀, f v = f u + f u' + ∑ v ∈ (V₀.erase u).erase u', f v := by
    intro f
    have hu'in : u' ∈ V₀.erase u := Finset.mem_erase.mpr ⟨hne, hu'V⟩
    rw [← Finset.add_sum_erase V₀ f huV, ← Finset.add_sum_erase (V₀.erase u) f hu'in, add_assoc]
  have hrest :
      ∑ v ∈ (V₀.erase u).erase u', (remDeg ends (U.erase p) v - 2) =
        ∑ v ∈ (V₀.erase u).erase u', (remDeg ends U v - 2) := by
    refine Finset.sum_congr rfl ?_
    intro v hv
    have hv1 : v ≠ u' := (Finset.mem_erase.mp hv).1
    have hv2 : v ≠ u := (Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).1
    rw [hother v hv2 hv1]
  unfold eulerPotential
  rw [hsum_split (fun v => remDeg ends (U.erase p) v - 2),
    hsum_split (fun v => remDeg ends U v - 2), hrest]
  constructor
  · intro hdeg1
    split_ifs <;> omega
  · intro hdeg2
    split_ifs <;> omega

/-- Core induction: any finite set `F` of valid Euler traversals of `U` starting at `u`
has cardinality at most `k ^ eulerPotential V₀ ends u U`. -/
theorem card_le_pow_eulerPotential
    {V₀ : Finset V} {ends : E → Finset V} {k : ℕ} (hk : 1 ≤ k) :
    ∀ (n : ℕ) (U : Finset E), U.card = n → U.card ≤ k →
      (∀ p ∈ U, ends p ⊆ V₀) → (∀ p ∈ U, (ends p).card = 2) →
      ∀ (u : V) (F : Finset (List E)),
        (∀ l ∈ F, IsEulerWalk ends u U l) →
        F.card ≤ k ^ eulerPotential V₀ ends u U
  | 0, U, hcard, _, _, _, u, F, hF => by
    have hU : U = ∅ := Finset.card_eq_zero.mp hcard
    subst hU
    have hsub : F ⊆ {[]} := by
      intro l hl
      have hw := hF l hl
      cases l with
      | nil => exact Finset.mem_singleton_self []
      | cons p t =>
        simp only [IsEulerWalk, Finset.notMem_empty, false_and] at hw
    calc
      F.card ≤ ({[]} : Finset (List E)).card := Finset.card_le_card hsub
      _ = 1 := Finset.card_singleton []
      _ ≤ k ^ eulerPotential V₀ ends u ∅ := Nat.one_le_pow _ _ (by omega)
  | n + 1, U, hcard, hUk, hsubV, hcard2, u, F, hF => by
    let inc : Finset E := U.filter (fun p => u ∈ ends p)
    have hinc_card_eq : inc.card = remDeg ends U u := rfl
    have hinc_le : inc.card ≤ k := (Finset.card_filter_le _ _).trans hUk
    -- For each `p ∈ inc`, collect tails of walks in `F` starting with `p`.
    let tailSet : E → Finset (List E) := fun p =>
      (F.filter (fun l => l.head? = some p)).image List.tail
    have hF_sub : F ⊆ inc.biUnion (fun p => (tailSet p).image (List.cons p)) := by
      intro l hl
      have hw := hF l hl
      cases l with
      | nil =>
        simp only [IsEulerWalk] at hw
        simp [hw] at hcard
      | cons p t =>
        rcases hw with ⟨hpU, hup, _⟩
        refine Finset.mem_biUnion.mpr ⟨p, Finset.mem_filter.mpr ⟨hpU, hup⟩, ?_⟩
        refine Finset.mem_image.mpr ⟨t, ?_, rfl⟩
        exact Finset.mem_image.mpr ⟨p :: t, Finset.mem_filter.mpr ⟨hl, rfl⟩, rfl⟩
    have hF_le_sum : F.card ≤ ∑ p ∈ inc, (tailSet p).card := by
      calc
        F.card ≤ (inc.biUnion (fun p => (tailSet p).image (List.cons p))).card :=
          Finset.card_le_card hF_sub
        _ ≤ ∑ p ∈ inc, ((tailSet p).image (List.cons p)).card := Finset.card_biUnion_le
        _ ≤ ∑ p ∈ inc, (tailSet p).card :=
          Finset.sum_le_sum (fun p _ => Finset.card_image_le)
    have htail_bound : ∀ p ∈ inc,
        ∃ u' ∈ ends p, u' ≠ u ∧
          (tailSet p).card ≤ k ^ eulerPotential V₀ ends u' (U.erase p) := by
      intro p hp
      have hpU : p ∈ U := (Finset.mem_filter.mp hp).1
      have hup : u ∈ ends p := (Finset.mem_filter.mp hp).2
      obtain ⟨u', hu'mem, hu'ne, hall⟩ := exists_unique_other_end (hcard2 p hpU) hup
      refine ⟨u', hu'mem, hu'ne, ?_⟩
      have herase_card : (U.erase p).card = n := by
        rw [Finset.card_erase_of_mem hpU, hcard]
        omega
      refine card_le_pow_eulerPotential hk n (U.erase p) herase_card (by omega)
        (fun e he => hsubV e (Finset.mem_of_mem_erase he))
        (fun e he => hcard2 e (Finset.mem_of_mem_erase he)) u' (tailSet p) ?_
      intro t ht
      rcases Finset.mem_image.mp ht with ⟨l, hl, rfl⟩
      have hlF : l ∈ F := (Finset.mem_filter.mp hl).1
      have hhd : l.head? = some p := (Finset.mem_filter.mp hl).2
      cases l with
      | nil => simp at hhd
      | cons p' t' =>
        simp only [List.head?_cons, Option.some.injEq] at hhd
        subst hhd
        rcases hF (p' :: t') hlF with ⟨_, _, w, hwm, hwne, hwt⟩
        have hwu' : w = u' := (hall w hwm).resolve_left hwne
        simpa [hwu'] using hwt
    by_cases hdeg0 : inc.card = 0
    · have hinc_empty : inc = ∅ := Finset.card_eq_zero.mp hdeg0
      rw [hinc_empty, Finset.sum_empty] at hF_le_sum
      omega
    · by_cases hdeg1 : inc.card = 1
      · obtain ⟨p₀, hp₀⟩ := Finset.card_eq_one.mp hdeg1
        have hp₀_mem : p₀ ∈ inc := by rw [hp₀]; exact Finset.mem_singleton_self p₀
        have hp₀U : p₀ ∈ U := (Finset.mem_filter.mp hp₀_mem).1
        have hp₀u : u ∈ ends p₀ := (Finset.mem_filter.mp hp₀_mem).2
        obtain ⟨u', hu'mem, hu'ne, htb⟩ := htail_bound p₀ hp₀_mem
        have hpot_eq := (eulerPotential_step hp₀U (hcard2 p₀ hp₀U) (hsubV p₀ hp₀U)
          hp₀u hu'mem hu'ne).1 (by rw [← hinc_card_eq, hdeg1])
        rw [hp₀, Finset.sum_singleton] at hF_le_sum
        rw [← hpot_eq]
        exact hF_le_sum.trans htb
      · have hdeg2 : 2 ≤ remDeg ends U u := by rw [← hinc_card_eq]; omega
        have hterm_le : ∀ p ∈ inc,
            (tailSet p).card ≤ k ^ (eulerPotential V₀ ends u U - 1) := by
          intro p hp
          have hpU : p ∈ U := (Finset.mem_filter.mp hp).1
          have hpu : u ∈ ends p := (Finset.mem_filter.mp hp).2
          obtain ⟨u', hu'mem, hu'ne, htb⟩ := htail_bound p hp
          have hpot_le := (eulerPotential_step hpU (hcard2 p hpU) (hsubV p hpU)
            hpu hu'mem hu'ne).2 hdeg2
          exact htb.trans (Nat.pow_le_pow_right (by omega) (by omega))
        have hpot_pos : 1 ≤ eulerPotential V₀ ends u U := by
          unfold eulerPotential
          simp [hdeg2]
        calc
          F.card ≤ ∑ p ∈ inc, (tailSet p).card := hF_le_sum
          _ ≤ ∑ _p ∈ inc, k ^ (eulerPotential V₀ ends u U - 1) :=
              Finset.sum_le_sum hterm_le
          _ = inc.card * k ^ (eulerPotential V₀ ends u U - 1) := by simp
          _ ≤ k * k ^ (eulerPotential V₀ ends u U - 1) :=
              Nat.mul_le_mul_right _ hinc_le
          _ = k ^ (eulerPotential V₀ ends u U - 1 + 1) := by rw [pow_succ']
          _ = k ^ eulerPotential V₀ ends u U := by rw [Nat.sub_add_cancel hpot_pos]

omit [DecidableEq E] in
private theorem handshake_remDeg {ends : E → Finset V} (S : Finset E)
    (hcard2 : ∀ p ∈ S, (ends p).card = 2) :
    ∑ v ∈ S.biUnion ends, remDeg ends S v = 2 * S.card := by
  let V₀ : Finset V := S.biUnion ends
  have h1 :
      ∑ v ∈ V₀, remDeg ends S v =
        ∑ v ∈ V₀, ∑ p ∈ S, (if v ∈ ends p then 1 else 0) := by
    refine Finset.sum_congr rfl ?_
    intro v _
    unfold remDeg
    rw [Finset.card_filter]
  rw [h1, Finset.sum_comm]
  have h2 : ∀ p ∈ S, ∑ v ∈ V₀, (if v ∈ ends p then 1 else 0) = 2 := by
    intro p hp
    rw [← Finset.card_filter]
    have hfilt : V₀.filter (fun v => v ∈ ends p) = ends p := by
      ext v
      simp only [Finset.mem_filter, V₀, Finset.mem_biUnion]
      constructor
      · exact fun h => h.2
      · intro hv; exact ⟨⟨p, hp, hv⟩, hv⟩
    rw [hfilt, hcard2 p hp]
  rw [Finset.sum_congr rfl h2, Finset.sum_const]
  simp [mul_comm]

private theorem eulerWalk_degree_parity {ends : E → Finset V} :
    ∀ (l : List E) (u : V) (U : Finset E),
      (∀ p ∈ U, (ends p).card = 2) →
      IsEulerWalk ends u U l →
      ∃ w : V, ∀ v : V,
        remDeg ends U v % 2 = ((if v = u then 1 else 0) + (if v = w then 1 else 0)) % 2
  | [], u, U, _, hw => by
    have hU : U = ∅ := hw
    subst hU
    refine ⟨u, fun v => ?_⟩
    simp only [remDeg, Finset.filter_empty, Finset.card_empty]
    by_cases h : v = u <;> simp [h]
  | p :: t, u, U, hcard2, hw => by
    rcases hw with ⟨hpU, hup, u', hu'mem, hu'ne, ht⟩
    obtain ⟨w, hwpar⟩ := eulerWalk_degree_parity t u' (U.erase p)
      (fun e he => hcard2 e (Finset.mem_of_mem_erase he)) ht
    obtain ⟨hother, hdu, hdu'⟩ := remDeg_erase_edge hpU (hcard2 p hpU) hup hu'mem hu'ne
    refine ⟨w, fun v => ?_⟩
    have hpar_v := hwpar v
    by_cases hvu : v = u
    · subst hvu
      have hne' : v ≠ u' := hu'ne.symm
      simp only [↓reduceIte, hne'] at hpar_v ⊢
      omega
    · by_cases hvu' : v = u'
      · subst hvu'
        simp only [hvu, ↓reduceIte] at hpar_v ⊢
        omega
      · have heq := hother v hvu hvu'
        simp only [hvu, hvu', ↓reduceIte] at hpar_v ⊢
        omega

/-- **Lemma 8.3 (Euler multiplicity)**: if `S` is a set of `k ≥ 1` 2-element edges with
`V₀ = S.biUnion ends`, `k + 1 ≤ V₀.card + r`, and at least one Euler walk starting at `u₀`,
then any finset `F` of Euler walks of `S` starting at `u₀` has `F.card ≤ k ^ (2 * r + 1)`. -/
theorem card_eulerWalks_le {ends : E → Finset V} {S : Finset E} {k r : ℕ}
    (hk : 1 ≤ k) (hSk : S.card = k) (hcard2 : ∀ p ∈ S, (ends p).card = 2)
    {u₀ : V} (hex : ∃ l₀ : List E, IsEulerWalk ends u₀ S l₀)
    (hr : k + 1 ≤ (S.biUnion ends).card + r)
    (F : Finset (List E)) (hF : ∀ l ∈ F, IsEulerWalk ends u₀ S l) :
    F.card ≤ k ^ (2 * r + 1) := by
  let V₀ : Finset V := S.biUnion ends
  have hsubV : ∀ p ∈ S, ends p ⊆ V₀ := fun p hp => Finset.subset_biUnion_of_mem ends hp
  have hbound := card_le_pow_eulerPotential hk S.card S rfl (by omega) hsubV hcard2 u₀ F hF
  -- Bound `eulerPotential V₀ ends u₀ S ≤ 2 * r + 1`.
  rcases hex with ⟨l₀, hl₀⟩
  obtain ⟨w₀, hw₀⟩ := eulerWalk_degree_parity l₀ u₀ S hcard2 hl₀
  have hdeg_pos : ∀ v ∈ V₀, 1 ≤ remDeg ends S v := by
    intro v hv
    rcases Finset.mem_biUnion.mp hv with ⟨p, hpS, hvp⟩
    exact Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr ⟨hpS, hvp⟩⟩
  have hdeg1_sub : V₀.filter (fun v => remDeg ends S v = 1) ⊆ ({u₀, w₀} : Finset V) := by
    intro v hv
    have hd1 : remDeg ends S v = 1 := (Finset.mem_filter.mp hv).2
    have hpar := hw₀ v
    rw [hd1] at hpar
    by_cases h1 : v = u₀
    · simp [h1]
    · by_cases h2 : v = w₀
      · simp [h2]
      · simp [h1, h2] at hpar
  have hdeg1_card : (V₀.filter (fun v => remDeg ends S v = 1)).card ≤ 2 :=
    (Finset.card_le_card hdeg1_sub).trans (Finset.card_le_two)
  have hsum_Z :
      (∑ v ∈ V₀, ((remDeg ends S v - 2 : ℕ) : ℤ)) =
        (∑ v ∈ V₀, (remDeg ends S v : ℤ)) - 2 * (V₀.card : ℤ) +
          ((V₀.filter (fun v => remDeg ends S v = 1)).card : ℤ) := by
    have hpt : ∀ v ∈ V₀,
        ((remDeg ends S v - 2 : ℕ) : ℤ) =
          (remDeg ends S v : ℤ) - 2 + (if remDeg ends S v = 1 then 1 else 0) := by
      intro v hv
      have hp := hdeg_pos v hv
      split_ifs with h1
      · simp [h1]
      · have hge2 : 2 ≤ remDeg ends S v := by omega
        rw [Nat.cast_sub hge2]
        norm_num
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_const, nsmul_eq_mul, mul_comm (V₀.card : ℤ) 2, Finset.card_filter]
    push_cast
    rfl
  have hhand : ∑ v ∈ V₀, (remDeg ends S v : ℤ) = 2 * (k : ℤ) := by
    have hN := handshake_remDeg S hcard2
    rw [hSk] at hN
    exact_mod_cast hN
  rw [hhand] at hsum_Z
  have hsum_le : ∑ v ∈ V₀, (remDeg ends S v - 2) ≤ 2 * r := by
    have hZ : ((∑ v ∈ V₀, (remDeg ends S v - 2) : ℕ) : ℤ) ≤ (2 * r : ℤ) := by
      push_cast
      rw [hsum_Z]
      have h1 : ((V₀.filter (fun v => remDeg ends S v = 1)).card : ℤ) ≤ 2 := by
        exact_mod_cast hdeg1_card
      have hrZ : (k : ℤ) + 1 ≤ (V₀.card : ℤ) + (r : ℤ) := by
        exact_mod_cast hr
      linarith
    exact_mod_cast hZ
  have hpot_le : eulerPotential V₀ ends u₀ S ≤ 2 * r + 1 := by
    unfold eulerPotential
    split_ifs <;> omega
  exact hbound.trans (Nat.pow_le_pow_right (by omega) hpot_le)

end EulerMultiplicity

end Hamming.HighDim
