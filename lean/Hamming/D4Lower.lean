module

public import Hamming.SpecGate
public import Hamming.Contracts
public import Hamming.D4Lower.Common
public import Hamming.D4Lower.Signatures
public import Hamming.D4Lower.Tournament
public import Hamming.D4Lower.SourceFree
public import Hamming.D4Lower.Certificates
public import Hamming.D4Lower.Discharging

@[expose] public section

namespace Hamming.D4Lower

open Hamming.SpecGate Hamming.Contracts

/-! ## Permutation helpers and Section 4.4 ("Forgetting the labels") algebra -/

private theorem colorClass_cast_eq {d : ℕ} {a : Fin d → ℕ} {q : ℕ}
    (B : Board d a q) {p₁ p₂ : Fin d} (heq : p₁ = p₂) (c : Fin (a p₁)) :
    B.colorClass p₂ (heq ▸ c) = B.colorClass p₁ c := by
  subst heq; rfl

private theorem missingCount_permutePegs {a : Fin 4 → ℕ} {q : ℕ}
    (B : Board 4 a q) (e : Equiv.Perm (Fin 4)) :
    missingCount (B.permutePegs e) = missingCount B := by
  classical
  unfold missingCount
  refine Finset.card_bij (fun p _ => e p) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, missingPeg_eq_true_iff] at hp ⊢
    rcases hp with ⟨c, hc⟩
    exact ⟨c, colorClass_permutePegs B e p c ▸ hc⟩
  · intro p₁ _ p₂ _ h
    exact e.injective h
  · intro p hp
    refine ⟨e.symm p, ?_, Equiv.apply_symm_apply e p⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, missingPeg_eq_true_iff] at hp ⊢
    rcases hp with ⟨c, hc⟩
    have hpe : p = e (e.symm p) := (Equiv.apply_symm_apply e p).symm
    let c' : Fin (a (e (e.symm p))) := Fin.cast (congrArg a hpe) c
    refine ⟨c', ?_⟩
    rw [colorClass_permutePegs]
    have hcast : B.colorClass (e (e.symm p)) c' = B.colorClass p c := by
      generalize hq : e (e.symm p) = q at hpe c' ⊢
      subst hpe; rfl
    exact hcast.trans hc

private theorem all_missing_of_missingCount_eq_four {a : Fin 4 → ℕ} {q : ℕ}
    (B : Board 4 a q) (h4 : missingCount B = 4) :
    ∀ p : Fin 4, ∃ c : Fin (a p), B.colorClass p c = ∅ := by
  intro p
  have huniv : Finset.univ.filter (fun i : Fin 4 => missingPeg B i = true) = Finset.univ :=
    Finset.eq_univ_of_card _ (by simpa [missingCount] using h4)
  have hmem : p ∈ Finset.univ.filter (fun i : Fin 4 => missingPeg B i = true) := by
    rw [huniv]; exact Finset.mem_univ p
  exact (missingPeg_eq_true_iff B p).mp (Finset.mem_filter.mp hmem).2

private theorem sum_perm_fin4 (s u v A : ℝ) (e : Equiv.Perm (Fin 4)) :
    let a : Fin 4 → ℝ := ![s, u, v, A]
    a (e 0) + a (e 1) + a (e 2) + a (e 3) = s + u + v + A := by
  intro a
  have h1 : ∑ p : Fin 4, a (e p) = ∑ p : Fin 4, a p := Equiv.sum_comp e a
  rw [Fin.sum_univ_four, Fin.sum_univ_four] at h1
  simpa [a] using h1

private theorem perm_le_max (s u v A : ℝ) (hsu : s ≤ u) (huv : u ≤ v) (hvA : v ≤ A)
    (i : Fin 4) : (![s, u, v, A] : Fin 4 → ℝ) i ≤ A := by
  fin_cases i <;> simp <;> linarith

/-- Helper: cyclic rotation max over all 6 permutations of `(s, u, v)` when peg `0` holds `A`. -/
private def pick3 (s u v : ℝ) (j : Fin 3) : ℝ :=
  match j.val with | 0 => s | 1 => u | _ => v

private theorem cyclic_rot_base (s u v A : ℝ) (hsu : s ≤ u) (huv : u ≤ v)
    (j1 j2 j3 : Fin 3) (h12 : j1 ≠ j2) (h13 : j1 ≠ j3) (h23 : j2 ≠ j3) :
    let f (x y z : ℝ) : ℝ := 78 * A + 114 * x + 116 * y + 108 * z
    max (78 * A + 114 * v + 116 * u + 108 * s) (78 * A + 116 * v + 108 * u + 114 * s) ≤
      max (f (pick3 s u v j1) (pick3 s u v j2) (pick3 s u v j3))
        (max (f (pick3 s u v j2) (pick3 s u v j3) (pick3 s u v j1))
             (f (pick3 s u v j3) (pick3 s u v j1) (pick3 s u v j2))) := by
  intro f
  rcases j1 with ⟨j1, hj1⟩; rcases j2 with ⟨j2, hj2⟩; rcases j3 with ⟨j3, hj3⟩
  have h12' : j1 ≠ j2 := fun h => h12 (Fin.ext h)
  have h13' : j1 ≠ j3 := fun h => h13 (Fin.ext h)
  have h23' : j2 ≠ j3 := fun h => h23 (Fin.ext h)
  have hcases :
      (j1 = 0 ∧ j2 = 1 ∧ j3 = 2) ∨ (j1 = 0 ∧ j2 = 2 ∧ j3 = 1) ∨
      (j1 = 1 ∧ j2 = 0 ∧ j3 = 2) ∨ (j1 = 1 ∧ j2 = 2 ∧ j3 = 0) ∨
      (j1 = 2 ∧ j2 = 0 ∧ j3 = 1) ∨ (j1 = 2 ∧ j2 = 1 ∧ j3 = 0) := by omega
  rcases hcases with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
    (simp only [pick3, f]; refine max_le ?_ ?_)
  all_goals first
    | exact le_max_of_le_left (by linarith)
    | exact le_max_of_le_right (le_max_of_le_left (by linarith))
    | exact le_max_of_le_right (le_max_of_le_right (by linarith))

/-- Section 4.4 cyclic label-forgetting bound: for any permutation `e` of `(s, u, v, A)`,
the maximum of the three cyclic rotations is at least `247 * max(E₁, E₂)`. -/
private theorem cyclic_max_rot_ge (s u v A : ℝ) (hsu : s ≤ u) (huv : u ≤ v) (hvA : v ≤ A)
    (e : Equiv.Perm (Fin 4)) :
    let a : Fin 4 → ℝ := ![s, u, v, A]
    let f (w x y z : ℝ) : ℝ := 78 * w + 114 * x + 116 * y + 108 * z
    max (78 * A + 114 * v + 116 * u + 108 * s) (78 * A + 116 * v + 108 * u + 114 * s) ≤
      max (f (a (e 0)) (a (e 1)) (a (e 2)) (a (e 3)))
        (max (f (a (e 0)) (a (e 2)) (a (e 3)) (a (e 1)))
             (f (a (e 0)) (a (e 3)) (a (e 1)) (a (e 2)))) := by
  intro a f
  -- First swap peg `0` with `pA = e.symm 3` (which holds `A`); since `78` is the smallest weight
  -- and `a (e 0) ≤ A`, swapping only decreases each of the three rotations.
  set pA : Fin 4 := e.symm 3 with hpA_def
  let e' : Equiv.Perm (Fin 4) := (Equiv.swap 0 pA).trans e
  have he'0 : e' 0 = 3 := by simp [e', hpA_def]
  have hdec :
      max (f (a (e' 0)) (a (e' 1)) (a (e' 2)) (a (e' 3)))
        (max (f (a (e' 0)) (a (e' 2)) (a (e' 3)) (a (e' 1)))
             (f (a (e' 0)) (a (e' 3)) (a (e' 1)) (a (e' 2)))) ≤
      max (f (a (e 0)) (a (e 1)) (a (e 2)) (a (e 3)))
        (max (f (a (e 0)) (a (e 2)) (a (e 3)) (a (e 1)))
             (f (a (e 0)) (a (e 3)) (a (e 1)) (a (e 2)))) := by
    have h0le : a (e 0) ≤ A := perm_le_max s u v A hsu huv hvA (e 0)
    have hpA : a (e pA) = A := by simp [a, hpA_def]
    have hpA_cases : pA = 0 ∨ pA = 1 ∨ pA = 2 ∨ pA = 3 := by
      have : ∀ x : Fin 4, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by decide
      exact this pA
    rcases hpA_cases with h | h | h | h
    · have : e' = e := by ext x; simp [e', h]
      rw [this]
    · have h1 : a (e 1) = A := h ▸ hpA
      have he0 : e' 0 = e 1 := by simp [e', h]
      have he1 : e' 1 = e 0 := by simp [e', h]
      have he2 : e' 2 = e 2 := by dsimp [e']; rw [h, Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)]
      have he3 : e' 3 = e 3 := by dsimp [e']; rw [h, Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)]
      rw [he0, he1, he2, he3]
      refine max_le_max ?_ (max_le_max ?_ ?_) <;> (dsimp only [f]; linarith)
    · have h2 : a (e 2) = A := h ▸ hpA
      have he0 : e' 0 = e 2 := by simp [e', h]
      have he1 : e' 1 = e 1 := by dsimp [e']; rw [h, Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)]
      have he2 : e' 2 = e 0 := by simp [e', h]
      have he3 : e' 3 = e 3 := by dsimp [e']; rw [h, Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)]
      rw [he0, he1, he2, he3]
      refine max_le_max ?_ (max_le_max ?_ ?_) <;> (dsimp only [f]; linarith)
    · have h3 : a (e 3) = A := h ▸ hpA
      have he0 : e' 0 = e 3 := by simp [e', h]
      have he1 : e' 1 = e 1 := by dsimp [e']; rw [h, Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)]
      have he2 : e' 2 = e 2 := by dsimp [e']; rw [h, Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)]
      have he3 : e' 3 = e 0 := by simp [e', h]
      rw [he0, he1, he2, he3]
      refine max_le_max ?_ (max_le_max ?_ ?_) <;> (dsimp only [f]; linarith)
  -- Now e' 0 = 3, so e' 1, e' 2, e' 3 ∈ {0, 1, 2} are pairwise distinct!
  have hlt1 : (e' 1).val < 3 := by
    have hne : e' 1 ≠ e' 0 := fun h => absurd (e'.injective h) (by decide)
    rw [he'0] at hne
    have hne_val : (e' 1).val ≠ 3 := fun h => hne (Fin.ext h)
    have := (e' 1).isLt; omega
  have hlt2 : (e' 2).val < 3 := by
    have hne : e' 2 ≠ e' 0 := fun h => absurd (e'.injective h) (by decide)
    rw [he'0] at hne
    have hne_val : (e' 2).val ≠ 3 := fun h => hne (Fin.ext h)
    have := (e' 2).isLt; omega
  have hlt3 : (e' 3).val < 3 := by
    have hne : e' 3 ≠ e' 0 := fun h => absurd (e'.injective h) (by decide)
    rw [he'0] at hne
    have hne_val : (e' 3).val ≠ 3 := fun h => hne (Fin.ext h)
    have := (e' 3).isLt; omega
  let j1 : Fin 3 := ⟨(e' 1).val, hlt1⟩
  let j2 : Fin 3 := ⟨(e' 2).val, hlt2⟩
  let j3 : Fin 3 := ⟨(e' 3).val, hlt3⟩
  have h12 : j1 ≠ j2 := by
    intro h
    have hv : (e' 1).val = (e' 2).val := congrArg (fun x : Fin 3 => x.val) h
    exact absurd (e'.injective (Fin.ext hv)) (by decide)
  have h13 : j1 ≠ j3 := by
    intro h
    have hv : (e' 1).val = (e' 3).val := congrArg (fun x : Fin 3 => x.val) h
    exact absurd (e'.injective (Fin.ext hv)) (by decide)
  have h23 : j2 ≠ j3 := by
    intro h
    have hv : (e' 2).val = (e' 3).val := congrArg (fun x : Fin 3 => x.val) h
    exact absurd (e'.injective (Fin.ext hv)) (by decide)
  have hb_eq : ∀ (x : Fin 4) (hx : x.val < 3), a x = pick3 s u v ⟨x.val, hx⟩ := by
    intro x hx
    rcases x with ⟨k, hk⟩
    dsimp only at hx
    have hcases : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases hcases with rfl | rfl | rfl <;> rfl
  have ha0 : a (e' 0) = A := by rw [he'0]; rfl
  have hbase := cyclic_rot_base s u v A hsu huv j1 j2 j3 h12 h13 h23
  dsimp only at hbase
  rw [← hb_eq (e' 1) hlt1, ← hb_eq (e' 2) hlt2, ← hb_eq (e' 3) hlt3] at hbase
  have heq :
      max (f (a (e' 0)) (a (e' 1)) (a (e' 2)) (a (e' 3)))
        (max (f (a (e' 0)) (a (e' 2)) (a (e' 3)) (a (e' 1)))
             (f (a (e' 0)) (a (e' 3)) (a (e' 1)) (a (e' 2)))) =
      max (78 * A + 114 * a (e' 1) + 116 * a (e' 2) + 108 * a (e' 3))
        (max (78 * A + 114 * a (e' 2) + 116 * a (e' 3) + 108 * a (e' 1))
             (78 * A + 114 * a (e' 3) + 116 * a (e' 1) + 108 * a (e' 2))) := by
    simp only [f, ha0]
  rw [heq] at hdec
  exact hbase.trans hdec

/-- `L4 - 2 * m4 / 247 ≤ max(E₁, E₂)` identically on all reals. -/
private theorem L4_sub_m4_le_max_E (s u v A : ℝ) :
    L4 s u v A - 2 * m4 s u v A / 247 ≤
      max ((78 * A + 114 * v + 116 * u + 108 * s) / 247)
          ((78 * A + 116 * v + 108 * u + 114 * s) / 247) := by
  unfold L4 m4
  have hm1 : min (3 * s - A - u) (3 * u - A - v) ≤ max 0 (min (3 * s - A - u) (3 * u - A - v)) :=
    le_max_right _ _
  by_cases h : 3 * s - A - u ≤ 3 * u - A - v
  · rw [min_eq_left h] at hm1 ⊢
    exact le_max_of_le_left (by linarith)
  · rw [min_eq_right (le_of_not_ge h)] at hm1 ⊢
    exact le_max_of_le_right (by linarith)

/-- Source-free form `8(s+u+v+A)/19` dominates `L4 - 2*m4/247` when `s ≤ u ≤ v ≤ A`. -/
private theorem L4_sub_m4_le_sourceFree (s u v A : ℝ) (hsu : s ≤ u) (huv : u ≤ v) (hvA : v ≤ A) :
    L4 s u v A - 2 * m4 s u v A / 247 ≤ 8 * (s + u + v + A) / 19 := by
  refine (L4_sub_m4_le_max_E s u v A).trans ?_
  refine max_le ?_ ?_ <;> linarith

/-! ## Board-level global and diagonal lower bounds (repeatable and `M ≤ 3`) -/

/-- On any **repeatable** 4-factor board on sorted orders `1 ≤ s ≤ u ≤ v ≤ A`,
`L4 s u v A - 2 * m4 s u v A / 247 ≤ q` with zero defect. -/
private theorem repeatable_global_lower (hc : CoreContract)
    {s u v A q : ℕ} (hs : 1 ≤ s) (hsu : s ≤ u) (huv : u ≤ v) (hvA : v ≤ A)
    (B : Board 4 ![s, u, v, A] q) (hrep : B.IsRepeatable) :
    L4 s u v A - 2 * m4 s u v A / 247 ≤ (q : ℝ) := by
  have ha : ∀ p : Fin 4, 1 ≤ (![s, u, v, A] : Fin 4 → ℕ) p := by
    intro p; fin_cases p <;> simp <;> omega
  have hsuR : (s : ℝ) ≤ (u : ℝ) := Nat.cast_le.mpr hsu
  have huvR : (u : ℝ) ≤ (v : ℝ) := Nat.cast_le.mpr huv
  have hvAR : (v : ℝ) ≤ (A : ℝ) := Nat.cast_le.mpr hvA
  rcases classify_board_owner hc B ha hrep.1 with hsf | ⟨e, he⟩ | ⟨e, he0, he1, he2⟩
  · -- Source-free repeatable
    have hsfZ := sourceFree_repeatable_lower hc B ha hrep hsf
    rw [Fin.sum_univ_four] at hsfZ
    have hsfR : 8 * ((s : ℝ) + u + v + A) ≤ 19 * (q : ℝ) := by
      have hcast : (8 * ((s : ℤ) + u + v + A) : ℝ) ≤ (19 * (q : ℤ) : ℝ) := by
        exact_mod_cast hsfZ
      push_cast at hcast
      linarith
    exact (L4_sub_m4_le_sourceFree s u v A hsuR huvR hvAR).trans (by linarith)
  · -- Transitive repeatable
    have hae : ∀ p : Fin 4, 1 ≤ ((![s, u, v, A] : Fin 4 → ℕ) ∘ e) p := fun p => ha (e p)
    have hrepe : (B.permutePegs e).IsRepeatable := (B.permutePegs_repeatable_iff e).mpr hrep
    have htrZ := discharging_repeatable_lower hc certTransitive_valid (B.permutePegs e) hae hrepe he
    rw [Fin.sum_univ_four] at htrZ
    have htrR :
        4 * ((![s, u, v, A] : Fin 4 → ℕ) (e 0) : ℝ) +
        6 * (((![s, u, v, A] : Fin 4 → ℕ) (e 1) : ℝ) +
             ((![s, u, v, A] : Fin 4 → ℕ) (e 2) : ℝ) +
             ((![s, u, v, A] : Fin 4 → ℕ) (e 3) : ℝ)) ≤ 13 * (q : ℝ) := by
      have hcast :
          ((6 * certTransitive.scale * certTransitive.weight 0 * (((![s, u, v, A] : Fin 4 → ℕ) (e 0) : ℕ) : ℤ) +
            6 * certTransitive.scale * certTransitive.weight 1 * (((![s, u, v, A] : Fin 4 → ℕ) (e 1) : ℕ) : ℤ) +
            6 * certTransitive.scale * certTransitive.weight 2 * (((![s, u, v, A] : Fin 4 → ℕ) (e 2) : ℕ) : ℤ) +
            6 * certTransitive.scale * certTransitive.weight 3 * (((![s, u, v, A] : Fin 4 → ℕ) (e 3) : ℕ) : ℤ) : ℤ) : ℝ) ≤
          ((certTransitive.denom * (q : ℤ) : ℤ) : ℝ) := by
        exact_mod_cast htrZ
      norm_num [certTransitive, Cert.denom] at hcast
      linarith
    have hsum := sum_perm_fin4 (s : ℝ) u v A e
    have hcast_a : ∀ p : Fin 4, ((![s, u, v, A] : Fin 4 → ℕ) p : ℝ) = (![(s : ℝ), u, v, A] : Fin 4 → ℝ) p := by
      intro p; fin_cases p <;> simp
    simp only [hcast_a] at htrR
    have h0le : (![(s : ℝ), u, v, A] : Fin 4 → ℝ) (e 0) ≤ A := perm_le_max s u v A hsuR huvR hvAR (e 0)
    have hm0 : (0 : ℝ) ≤ m4 s u v A := le_max_left _ _
    unfold L4
    dsimp only at hsum
    linarith
  · -- Cyclic repeatable (all 3 rotations)
    have hrot : ∀ (e' : Equiv.Perm (Fin 4)),
        BoardObeysOwner (B.permutePegs e') cyclicOwner →
        78 * ((![(s : ℝ), u, v, A] : Fin 4 → ℝ) (e' 0)) +
        114 * ((![(s : ℝ), u, v, A] : Fin 4 → ℝ) (e' 1)) +
        116 * ((![(s : ℝ), u, v, A] : Fin 4 → ℝ) (e' 2)) +
        108 * ((![(s : ℝ), u, v, A] : Fin 4 → ℝ) (e' 3)) ≤ 247 * (q : ℝ) := by
      intro e' he'
      have hae' : ∀ p : Fin 4, 1 ≤ ((![s, u, v, A] : Fin 4 → ℕ) ∘ e') p := fun p => ha (e' p)
      have hrepe' : (B.permutePegs e').IsRepeatable := (B.permutePegs_repeatable_iff e').mpr hrep
      have hcyZ := discharging_repeatable_lower hc certCyclic_valid (B.permutePegs e') hae' hrepe' he'
      rw [Fin.sum_univ_four] at hcyZ
      have hcast :
          ((6 * certCyclic.scale * certCyclic.weight 0 * (((![s, u, v, A] : Fin 4 → ℕ) (e' 0) : ℕ) : ℤ) +
            6 * certCyclic.scale * certCyclic.weight 1 * (((![s, u, v, A] : Fin 4 → ℕ) (e' 1) : ℕ) : ℤ) +
            6 * certCyclic.scale * certCyclic.weight 2 * (((![s, u, v, A] : Fin 4 → ℕ) (e' 2) : ℕ) : ℤ) +
            6 * certCyclic.scale * certCyclic.weight 3 * (((![s, u, v, A] : Fin 4 → ℕ) (e' 3) : ℕ) : ℤ) : ℤ) : ℝ) ≤
          ((certCyclic.denom * (q : ℤ) : ℤ) : ℝ) := by
        exact_mod_cast hcyZ
      norm_num [certCyclic, Cert.denom] at hcast
      have hcast_a : ∀ p : Fin 4, ((![s, u, v, A] : Fin 4 → ℕ) p : ℝ) = (![(s : ℝ), u, v, A] : Fin 4 → ℝ) p := by
        intro p; fin_cases p <;> simp
      simp only [hcast_a] at hcast
      linarith
    have hb0 := hrot e he0
    have hb1 := hrot (permRot1.trans e) he1
    have hb2 := hrot (permRot2.trans e) he2
    have hr1 : (permRot1.trans e) 0 = e 0 ∧ (permRot1.trans e) 1 = e 2 ∧
        (permRot1.trans e) 2 = e 3 ∧ (permRot1.trans e) 3 = e 1 := ⟨rfl, rfl, rfl, rfl⟩
    have hr2 : (permRot2.trans e) 0 = e 0 ∧ (permRot2.trans e) 1 = e 3 ∧
        (permRot2.trans e) 2 = e 1 ∧ (permRot2.trans e) 3 = e 2 := ⟨rfl, rfl, rfl, rfl⟩
    rw [hr1.1, hr1.2.1, hr1.2.2.1, hr1.2.2.2] at hb1
    rw [hr2.1, hr2.2.1, hr2.2.2.1, hr2.2.2.2] at hb2
    have hmax := cyclic_max_rot_ge s u v A hsuR huvR hvAR e
    dsimp only at hmax
    have hmax_le : max (78 * (A : ℝ) + 114 * v + 116 * u + 108 * s)
        (78 * A + 116 * v + 108 * u + 114 * s) ≤ 247 * (q : ℝ) :=
      hmax.trans (max_le hb0 (max_le hb1 hb2))
    have hE := L4_sub_m4_le_max_E (s : ℝ) u v A
    have hE1 : (78 * (A : ℝ) + 114 * v + 116 * u + 108 * s) / 247 ≤ (q : ℝ) := by
      have := (le_max_left _ _).trans hmax_le; linarith
    have hE2 : (78 * (A : ℝ) + 116 * v + 108 * u + 114 * s) / 247 ≤ (q : ℝ) := by
      have := (le_max_right _ _).trans hmax_le; linarith
    exact hE.trans (max_le hE1 hE2)

/-- On any **repeatable** diagonal 4-factor board on order `b ≥ 1`, `32 b / 19 ≤ q`. -/
private theorem repeatable_diag_lower (hc : CoreContract)
    {b q : ℕ} (hb : 1 ≤ b)
    (B : Board 4 (fun _ => b) q) (hrep : B.IsRepeatable) :
    32 * (b : ℝ) / 19 ≤ (q : ℝ) := by
  have ha : ∀ _ : Fin 4, 1 ≤ b := fun _ => hb
  rcases classify_board_owner hc B ha hrep.1 with hsf | ⟨e, he⟩ | ⟨e, he0, _, _⟩
  · have hsfZ := sourceFree_repeatable_lower hc B ha hrep hsf
    rw [Fin.sum_univ_four] at hsfZ
    have hcast : (8 * ((b : ℤ) + b + b + b) : ℝ) ≤ (19 * (q : ℤ) : ℝ) := by exact_mod_cast hsfZ
    push_cast at hcast; linarith
  · have hrepe : (B.permutePegs e).IsRepeatable := (B.permutePegs_repeatable_iff e).mpr hrep
    have htrZ := discharging_repeatable_lower hc certDiagTransitive_valid (B.permutePegs e) ha hrepe he
    rw [Fin.sum_univ_four] at htrZ
    have hcast :
        ((6 * certDiagTransitive.scale * certDiagTransitive.weight 0 * (b : ℤ) +
          6 * certDiagTransitive.scale * certDiagTransitive.weight 1 * (b : ℤ) +
          6 * certDiagTransitive.scale * certDiagTransitive.weight 2 * (b : ℤ) +
          6 * certDiagTransitive.scale * certDiagTransitive.weight 3 * (b : ℤ) : ℤ) : ℝ) ≤
        ((certDiagTransitive.denom * (q : ℤ) : ℤ) : ℝ) := by exact_mod_cast htrZ
    norm_num [certDiagTransitive, Cert.denom] at hcast
    linarith
  · have hrepe : (B.permutePegs e).IsRepeatable := (B.permutePegs_repeatable_iff e).mpr hrep
    have hcyZ := discharging_repeatable_lower hc certDiagCyclic_valid (B.permutePegs e) ha hrepe he0
    rw [Fin.sum_univ_four] at hcyZ
    have hcast :
        ((6 * certDiagCyclic.scale * certDiagCyclic.weight 0 * (b : ℤ) +
          6 * certDiagCyclic.scale * certDiagCyclic.weight 1 * (b : ℤ) +
          6 * certDiagCyclic.scale * certDiagCyclic.weight 2 * (b : ℤ) +
          6 * certDiagCyclic.scale * certDiagCyclic.weight 3 * (b : ℤ) : ℤ) : ℝ) ≤
        ((certDiagCyclic.denom * (q : ℤ) : ℤ) : ℝ) := by exact_mod_cast hcyZ
    norm_num [certDiagCyclic, Cert.denom] at hcast
    linarith

/-! ## Main Exported Theorems of Worker M2 (`Hamming.D4Lower`) -/

private theorem isRepeatable_cast {d : ℕ} {a b : Fin d → ℕ} {q : ℕ}
    (h : a = b) (B : Board d a q) (hrep : B.IsRepeatable) :
    (h ▸ B : Board d b q).IsRepeatable := by
  subst h; exact hrep

/-- **Global four-factor lower bound**: for all integers `1 ≤ s ≤ u ≤ v ≤ A`,
`-40/13 ≤ D_4(s, u, v, A) - Φ_4(s, u, v, A)`. -/
theorem d4_lower_global (hc : CoreContract) :
    ∀ s u v A : ℕ, 1 ≤ s → s ≤ u → u ≤ v → v ≤ A →
      -(40 : ℝ) / 13 ≤ (D4 s u v A : ℝ) - Phi4 s u v A := by
  intro s u v A hs hsu huv hvA
  have hsuR : (s : ℝ) ≤ (u : ℝ) := Nat.cast_le.mpr hsu
  have huvR : (u : ℝ) ≤ (v : ℝ) := Nat.cast_le.mpr huv
  have hvAR : (v : ℝ) ≤ (A : ℝ) := Nat.cast_le.mpr hvA
  by_cases hs1 : s = 1
  · subst hs1
    by_cases hA1 : A = 1
    · have hu1 : u = 1 := by omega
      have hv1 : v = 1 := by omega
      subst hA1; subst hu1; subst hv1
      have hphi : Phi4 1 1 1 1 = 32 / 19 := by
        unfold Phi4 P4 L4 m4
        norm_num
      simp only [Nat.cast_one]
      rw [hphi]
      have hd0 : (0 : ℝ) ≤ (D4 1 1 1 1 : ℝ) := Nat.cast_nonneg _
      linarith
    · have hA2 : 2 ≤ A := by omega
      have hunit := hc.unit_factor_eq u v A (by omega) (by omega) (by omega)
      have hd3 := hc.d3_projection_lower u v A (by omega) huv hvA
      have hm0 : m4 (1 : ℝ) u v A = 0 := by
        unfold m4
        have h1 : 3 * (1 : ℝ) - A - u ≤ 0 := by
          have : (2 : ℝ) ≤ A := by exact_mod_cast hA2
          have : (1 : ℝ) ≤ u := by exact_mod_cast hsu
          linarith
        exact max_eq_left ((min_le_left _ _).trans h1)
      have hLP : L4 (1 : ℝ) u v A ≤ P4 u v A := by
        unfold L4 P4
        have h1 : (4 * (A : ℝ) + 6 * (1 + u + v)) / 13 ≤ (u + v + A) / 2 := by
          have : (2 : ℝ) ≤ A := by exact_mod_cast hA2
          have : (1 : ℝ) ≤ u := by exact_mod_cast hsu
          linarith
        exact h1.trans (le_max_of_le_right (le_max_right _ _))
      have hphi : Phi4 (1 : ℝ) u v A = P4 u v A := by
        unfold Phi4
        rw [hm0]
        exact max_eq_left (by linarith)
      simp only [Nat.cast_one]
      rw [hunit, hphi]
      linarith
  · have hs2 : 2 ≤ s := by omega
    -- Part 1: P4 u v A - 40/13 ≤ D4 s u v A via projection to 3 factors
    have hP_lb : P4 u v A - 40 / 13 ≤ (D4 s u v A : ℝ) := by
      have hproj : D 3 ![u, v, A] ≤ D4 s u v A := by
        unfold D4
        have hcomp : (![s, u, v, A] : Fin 4 → ℕ) ∘ (Fin.succEmb 3) = ![u, v, A] := by
          funext i; fin_cases i <;> rfl
        rw [← hcomp]
        exact hc.project_le (Fin.succEmb 3) ![s, u, v, A] (by intro i; fin_cases i <;> simp <;> omega)
      have hd3 := hc.d3_projection_lower u v A (by omega) huv hvA
      have hprojR : (D 3 ![u, v, A] : ℝ) ≤ (D4 s u v A : ℝ) := Nat.cast_le.mpr hproj
      linarith
    -- Part 2: L4 - 2*m4/247 - 40/13 ≤ D4 s u v A via optimal resolving board
    have hL_lb : L4 s u v A - 2 * m4 s u v A / 247 - 40 / 13 ≤ (D4 s u v A : ℝ) := by
      obtain ⟨B, hB⟩ := exists_board_card_eq_D 4 ![s, u, v, A]
      set q := D4 s u v A
      have ha2 : ∀ p : Fin 4, 2 ≤ (![s, u, v, A] : Fin 4 → ℕ) p := by
        intro p; fin_cases p <;> simp <;> omega
      have ha1 : ∀ p : Fin 4, 1 ≤ (![s, u, v, A] : Fin 4 → ℕ) p := fun p => le_trans (by omega) (ha2 p)
      by_cases hM4 : missingCount B = 4
      · -- M = 4: delete one missing color per peg via Lemma 2.4 -> repeatable board on (s-1,u-1,v-1,A-1)
        obtain ⟨B', hrep'⟩ := hc.delete_all_missing_repeatable (by omega) ha2 B hB
          (all_missing_of_missingCount_eq_four B hM4)
        have hord : (fun p : Fin 4 => (![s, u, v, A] : Fin 4 → ℕ) p - 1) = ![s - 1, u - 1, v - 1, A - 1] := by
          funext p; fin_cases p <;> rfl
        let B'' : Board 4 ![s - 1, u - 1, v - 1, A - 1] q := hord ▸ B'
        have hrep'' : B''.IsRepeatable := isRepeatable_cast hord B' hrep'
        have hlb := repeatable_global_lower hc (by omega : 1 ≤ s - 1) (by omega) (by omega) (by omega) B'' hrep''
        have hs1' : ((s - 1 : ℕ) : ℝ) = (s : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ s), Nat.cast_one]
        have hu1' : ((u - 1 : ℕ) : ℝ) = (u : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ u), Nat.cast_one]
        have hv1' : ((v - 1 : ℕ) : ℝ) = (v : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ v), Nat.cast_one]
        have hA1' : ((A - 1 : ℕ) : ℝ) = (A : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ A), Nat.cast_one]
        rw [hs1', hu1', hv1', hA1'] at hlb
        have hm_shift : m4 ((s : ℝ) - 1) (u - 1) (v - 1) (A - 1) ≤ m4 s u v A := by
          unfold m4
          refine max_le (le_max_left _ _) ?_
          refine le_max_of_le_right ?_
          exact min_le_min (by linarith) (by linarith)
        unfold L4 at hlb ⊢
        linarith
      · -- M ≤ 3: tournament classification + SourceFree / Discharging
        have hM3 : missingCount B ≤ 3 := by
          have hle4 : missingCount B ≤ 4 := (Finset.card_le_univ _).trans_eq (by decide)
          omega
        rcases classify_board_owner hc B ha1 hB with hsf | ⟨e, he⟩ | ⟨e, he0, he1, he2⟩
        · have hsfZ := sourceFree_general_lower hc B ha1 hB hM3 hsf
          rw [Fin.sum_univ_four] at hsfZ
          have hcast : ((8 * ((s : ℤ) + u + v + A) - 47 : ℤ) : ℝ) ≤ ((19 * (q : ℤ) : ℤ) : ℝ) := by
            exact_mod_cast hsfZ
          push_cast at hcast
          have hsfR := L4_sub_m4_le_sourceFree s u v A hsuR huvR hvAR
          linarith
        · have hae : ∀ p : Fin 4, 1 ≤ ((![s, u, v, A] : Fin 4 → ℕ) ∘ e) p := fun p => ha1 (e p)
          have hBe : (B.permutePegs e).Resolves := (B.permutePegs_resolves_iff e).mpr hB
          have hMe : missingCount (B.permutePegs e) ≤ 3 := by rwa [missingCount_permutePegs]
          have htrZ := discharging_general_lower hc certTransitive_valid (B.permutePegs e) hae hBe hMe he
          rw [Fin.sum_univ_four] at htrZ
          have hcast :
              ((6 * certTransitive.scale * certTransitive.weight 0 * (((![s, u, v, A] : Fin 4 → ℕ) (e 0) : ℕ) : ℤ) +
                6 * certTransitive.scale * certTransitive.weight 1 * (((![s, u, v, A] : Fin 4 → ℕ) (e 1) : ℕ) : ℤ) +
                6 * certTransitive.scale * certTransitive.weight 2 * (((![s, u, v, A] : Fin 4 → ℕ) (e 2) : ℕ) : ℤ) +
                6 * certTransitive.scale * certTransitive.weight 3 * (((![s, u, v, A] : Fin 4 → ℕ) (e 3) : ℕ) : ℤ) -
                certTransitive.maxDefectNum : ℤ) : ℝ) ≤
              ((certTransitive.denom * (q : ℤ) : ℤ) : ℝ) := by
            exact_mod_cast htrZ
          norm_num [certTransitive, Cert.denom] at hcast
          have hcast_a : ∀ p : Fin 4, ((![s, u, v, A] : Fin 4 → ℕ) p : ℝ) = (![(s : ℝ), u, v, A] : Fin 4 → ℝ) p := by
            intro p; fin_cases p <;> simp
          simp only [hcast_a] at hcast
          have hsum := sum_perm_fin4 (s : ℝ) u v A e
          have h0le : (![(s : ℝ), u, v, A] : Fin 4 → ℝ) (e 0) ≤ A := perm_le_max s u v A hsuR huvR hvAR (e 0)
          have hm0 : (0 : ℝ) ≤ m4 s u v A := le_max_left _ _
          unfold L4
          dsimp only at hsum
          linarith
        · have hrot : ∀ (e' : Equiv.Perm (Fin 4)),
              BoardObeysOwner (B.permutePegs e') cyclicOwner →
              78 * ((![(s : ℝ), u, v, A] : Fin 4 → ℝ) (e' 0)) +
              114 * ((![(s : ℝ), u, v, A] : Fin 4 → ℝ) (e' 1)) +
              116 * ((![(s : ℝ), u, v, A] : Fin 4 → ℝ) (e' 2)) +
              108 * ((![(s : ℝ), u, v, A] : Fin 4 → ℝ) (e' 3)) - 664 ≤ 247 * (q : ℝ) := by
            intro e' he'
            have hae' : ∀ p : Fin 4, 1 ≤ ((![s, u, v, A] : Fin 4 → ℕ) ∘ e') p := fun p => ha1 (e' p)
            have hBe' : (B.permutePegs e').Resolves := (B.permutePegs_resolves_iff e').mpr hB
            have hMe' : missingCount (B.permutePegs e') ≤ 3 := by rwa [missingCount_permutePegs]
            have hcyZ := discharging_general_lower hc certCyclic_valid (B.permutePegs e') hae' hBe' hMe' he'
            rw [Fin.sum_univ_four] at hcyZ
            have hcast :
                ((6 * certCyclic.scale * certCyclic.weight 0 * (((![s, u, v, A] : Fin 4 → ℕ) (e' 0) : ℕ) : ℤ) +
                  6 * certCyclic.scale * certCyclic.weight 1 * (((![s, u, v, A] : Fin 4 → ℕ) (e' 1) : ℕ) : ℤ) +
                  6 * certCyclic.scale * certCyclic.weight 2 * (((![s, u, v, A] : Fin 4 → ℕ) (e' 2) : ℕ) : ℤ) +
                  6 * certCyclic.scale * certCyclic.weight 3 * (((![s, u, v, A] : Fin 4 → ℕ) (e' 3) : ℕ) : ℤ) -
                  certCyclic.maxDefectNum : ℤ) : ℝ) ≤
                ((certCyclic.denom * (q : ℤ) : ℤ) : ℝ) := by
              exact_mod_cast hcyZ
            norm_num [certCyclic, Cert.denom] at hcast
            have hcast_a : ∀ p : Fin 4, ((![s, u, v, A] : Fin 4 → ℕ) p : ℝ) = (![(s : ℝ), u, v, A] : Fin 4 → ℝ) p := by
              intro p; fin_cases p <;> simp
            simp only [hcast_a] at hcast
            linarith
          have hb0 := hrot e he0
          have hb1 := hrot (permRot1.trans e) he1
          have hb2 := hrot (permRot2.trans e) he2
          have hr1 : (permRot1.trans e) 0 = e 0 ∧ (permRot1.trans e) 1 = e 2 ∧
              (permRot1.trans e) 2 = e 3 ∧ (permRot1.trans e) 3 = e 1 := ⟨rfl, rfl, rfl, rfl⟩
          have hr2 : (permRot2.trans e) 0 = e 0 ∧ (permRot2.trans e) 1 = e 3 ∧
              (permRot2.trans e) 2 = e 1 ∧ (permRot2.trans e) 3 = e 2 := ⟨rfl, rfl, rfl, rfl⟩
          rw [hr1.1, hr1.2.1, hr1.2.2.1, hr1.2.2.2] at hb1
          rw [hr2.1, hr2.2.1, hr2.2.2.1, hr2.2.2.2] at hb2
          have hmax := cyclic_max_rot_ge s u v A hsuR huvR hvAR e
          dsimp only at hmax
          have hmax_le : max (78 * (A : ℝ) + 114 * v + 116 * u + 108 * s)
              (78 * A + 116 * v + 108 * u + 114 * s) ≤ 247 * (q : ℝ) + 664 :=
            hmax.trans (max_le (by linarith) (max_le (by linarith) (by linarith)))
          have hE := L4_sub_m4_le_max_E (s : ℝ) u v A
          have hE1 : (78 * (A : ℝ) + 114 * v + 116 * u + 108 * s) / 247 - 40 / 13 ≤ (q : ℝ) := by
            have := (le_max_left _ _).trans hmax_le; linarith
          have hE2 : (78 * (A : ℝ) + 116 * v + 108 * u + 114 * s) / 247 - 40 / 13 ≤ (q : ℝ) := by
            have := (le_max_right _ _).trans hmax_le; linarith
          have hmaxE : max ((78 * (A : ℝ) + 114 * v + 116 * u + 108 * s) / 247)
              ((78 * A + 116 * v + 108 * u + 114 * s) / 247) ≤ (q : ℝ) + 40 / 13 :=
            max_le (by linarith) (by linarith)
          linarith
    -- Combine Part 1 and Part 2
    unfold Phi4
    have hphi_le : max (P4 u v A) (L4 s u v A - 2 * m4 s u v A / 247) ≤ (D4 s u v A : ℝ) + 40 / 13 :=
      max_le (by linarith) (by linarith)
    linarith

/-- **Diagonal four-factor lower bound**: for all integers `a ≥ 1`,
`-151/57 ≤ dim H(4, a) - 32a/19`. -/
theorem d4_lower_diagonal (hc : CoreContract) :
    ∀ a : ℕ, 1 ≤ a →
      -(151 : ℝ) / 57 ≤ (Hdim 4 a : ℝ) - 32 * (a : ℝ) / 19 := by
  intro a ha
  by_cases ha1 : a = 1
  · subst ha1
    have h0 : (0 : ℝ) ≤ (Hdim 4 1 : ℝ) := Nat.cast_nonneg _
    norm_num
    linarith
  · have ha2 : 2 ≤ a := by omega
    obtain ⟨B, hB⟩ := exists_board_card_eq_D 4 (fun _ => a)
    set q := Hdim 4 a
    have ha2' : ∀ _ : Fin 4, 2 ≤ a := fun _ => ha2
    have ha1' : ∀ _ : Fin 4, 1 ≤ a := fun _ => ha
    by_cases hM4 : missingCount B = 4
    · -- M = 4: reduce to repeatable board on a - 1 ≥ 1
      obtain ⟨B', hrep'⟩ := hc.delete_all_missing_repeatable (by omega) ha2' B hB
        (all_missing_of_missingCount_eq_four B hM4)
      have hlb : 32 * ((a - 1 : ℕ) : ℝ) / 19 ≤ (q : ℝ) :=
        repeatable_diag_lower hc (by omega : 1 ≤ a - 1) B' hrep'
      have ha_sub : ((a - 1 : ℕ) : ℝ) = (a : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ a), Nat.cast_one]
      rw [ha_sub] at hlb
      linarith
    · -- M ≤ 3: tournament classification + diagonal certificates
      have hM3 : missingCount B ≤ 3 := by
        have hle4 : missingCount B ≤ 4 := (Finset.card_le_univ _).trans_eq (by decide)
        omega
      rcases classify_board_owner hc B ha1' hB with hsf | ⟨e, he⟩ | ⟨e, he0, _, _⟩
      · have hsfZ := sourceFree_general_lower hc B ha1' hB hM3 hsf
        rw [Fin.sum_univ_four] at hsfZ
        have hcast : ((8 * ((a : ℤ) + a + a + a) - 47 : ℤ) : ℝ) ≤ ((19 * (q : ℤ) : ℤ) : ℝ) := by
          exact_mod_cast hsfZ
        push_cast at hcast
        linarith
      · have hBe : (B.permutePegs e).Resolves := (B.permutePegs_resolves_iff e).mpr hB
        have hMe : missingCount (B.permutePegs e) ≤ 3 := by rwa [missingCount_permutePegs]
        have htrZ := discharging_general_lower hc certDiagTransitive_valid (B.permutePegs e) ha1' hBe hMe he
        rw [Fin.sum_univ_four] at htrZ
        have hcast :
            ((6 * certDiagTransitive.scale * certDiagTransitive.weight 0 * (a : ℤ) +
              6 * certDiagTransitive.scale * certDiagTransitive.weight 1 * (a : ℤ) +
              6 * certDiagTransitive.scale * certDiagTransitive.weight 2 * (a : ℤ) +
              6 * certDiagTransitive.scale * certDiagTransitive.weight 3 * (a : ℤ) -
              certDiagTransitive.maxDefectNum : ℤ) : ℝ) ≤
            ((certDiagTransitive.denom * (q : ℤ) : ℤ) : ℝ) := by
          exact_mod_cast htrZ
        norm_num [certDiagTransitive, Cert.denom] at hcast
        linarith
      · have hBe : (B.permutePegs e).Resolves := (B.permutePegs_resolves_iff e).mpr hB
        have hMe : missingCount (B.permutePegs e) ≤ 3 := by rwa [missingCount_permutePegs]
        have hcyZ := discharging_general_lower hc certDiagCyclic_valid (B.permutePegs e) ha1' hBe hMe he0
        rw [Fin.sum_univ_four] at hcyZ
        have hcast :
            ((6 * certDiagCyclic.scale * certDiagCyclic.weight 0 * (a : ℤ) +
              6 * certDiagCyclic.scale * certDiagCyclic.weight 1 * (a : ℤ) +
              6 * certDiagCyclic.scale * certDiagCyclic.weight 2 * (a : ℤ) +
              6 * certDiagCyclic.scale * certDiagCyclic.weight 3 * (a : ℤ) -
              certDiagCyclic.maxDefectNum : ℤ) : ℝ) ≤
            ((certDiagCyclic.denom * (q : ℤ) : ℤ) : ℝ) := by
          exact_mod_cast hcyZ
        norm_num [certDiagCyclic, Cert.denom] at hcast
        linarith

end Hamming.D4Lower
