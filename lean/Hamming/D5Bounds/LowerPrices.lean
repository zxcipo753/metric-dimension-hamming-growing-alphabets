module

public import Hamming.D5Bounds.PriceTables
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Logic.Equiv.Fintype
public import Mathlib.Tactic.FinCases

@[expose] public section

/-!
# Five-Factor Price Certificates (Lemma 7.1)

Proves that every ownership assignment on `Fin 5` admits nonnegative integer prices
`(b, h, w)` satisfying all inequalities of Eq. (7) and `23 * b ≤ 8 * ∑ i, h i`.

To keep pure-kernel checking fast:
1. Every pairwise-intersecting no-loop arrow set on `Fin 5` is shown algebraically to be
   either a star or a directed 3-cycle.
2. The elementary `b = 9` price vector satisfies all local inequalities unconditionally, and
   fails `8 * ∑ h ≥ 23 * b` only when `∑ h < 26`.
3. Every assignment with `∑ h < 26` reduces via `Equiv.Perm (Fin 5)` to either one of 9
   derangements (when some peg owns a 4-clique) or one of 81 two-triangle assignments, each
   mapped explicitly to one of the 31 Table 5 certificates.
-/

namespace Hamming.D5Bounds

/-! ## Ownership assignments and price validity -/

structure Own5 where
  fn : Fin 5 → Fin 5 → Fin 5
  symm : ∀ p r : Fin 5, fn p r = fn r p
  ne_left : ∀ p r : Fin 5, p ≠ r → fn p r ≠ p
  ne_right : ∀ p r : Fin 5, p ≠ r → fn p r ≠ r

def Own5.AgreeOnPairs (o₁ o₂ : Own5) : Prop :=
  ∀ p r : Fin 5, p ≠ r → o₁.fn p r = o₂.fn p r

def Own5.IsOwnedClique (own : Own5) (i : Fin 5) (H : Finset (Fin 5)) : Prop :=
  i ∉ H ∧ ∀ p ∈ H, ∀ r ∈ H, p ≠ r → own.fn p r = i

def Own5.IsAllowedArrow (own : Own5) (arrow : Fin 5 → Option (Fin 5)) : Prop :=
  (∀ p i : Fin 5, arrow p = some i → p ≠ i) ∧
  (∀ p r i j : Fin 5, arrow p = some i → arrow r = some j →
    ¬ Disjoint ({p, i} : Finset (Fin 5)) ({r, j} : Finset (Fin 5))) ∧
  (∀ p r i : Fin 5, p ≠ r → arrow p = some i → arrow r = some i → own.fn p r = i)

structure ValidPrices (own : Own5) (b : ℕ) (h : Fin 5 → ℕ) (w : Fin 5 → Fin 5 → ℕ) : Prop where
  hb : 0 < b
  clique_bound :
    ∀ i : Fin 5, ∀ H : Finset (Fin 5), own.IsOwnedClique i H →
      h i ≤ ∑ p ∈ (Finset.univ.erase i) \ H, w i p
  arrow_bound :
    ∀ arrow : Fin 5 → Option (Fin 5), own.IsAllowedArrow arrow →
      (∑ p : Fin 5, match arrow p with | none => 0 | some i => w i p) ≤ b
  large_class :
    ∀ i p : Fin 5, p ≠ i → 3 * w i p ≤ b + h p
  total_price :
    23 * b ≤ 8 * ∑ i : Fin 5, h i

theorem ValidPrices.of_agreeOnPairs {o₁ o₂ : Own5} {b : ℕ} {h : Fin 5 → ℕ}
    {w : Fin 5 → Fin 5 → ℕ} (hAg : o₁.AgreeOnPairs o₂) (hV : ValidPrices o₂ b h w) :
    ValidPrices o₁ b h w where
  hb := hV.hb
  clique_bound i H hH := by
    apply hV.clique_bound i H
    refine ⟨hH.1, fun p hp r hr hpr => ?_⟩
    rw [← hAg p r hpr]
    exact hH.2 p hp r hr hpr
  arrow_bound arrow hA := by
    apply hV.arrow_bound arrow
    refine ⟨hA.1, hA.2.1, fun p r i hpr hp hr => ?_⟩
    rw [← hAg p r hpr]
    exact hA.2.2 p r i hpr hp hr
  large_class := hV.large_class
  total_price := hV.total_price

/-! ## Relabeling invariance under `Equiv.Perm (Fin 5)` -/

def Own5.permute (e : Equiv.Perm (Fin 5)) (own : Own5) : Own5 where
  fn p r := e (own.fn (e.symm p) (e.symm r))
  symm p r := by rw [own.symm]
  ne_left p r hpr heq := by
    have h1 : e.symm p ≠ e.symm r := fun h => hpr (e.symm.injective h)
    exact own.ne_left (e.symm p) (e.symm r) h1 (e.injective (by simpa using heq))
  ne_right p r hpr heq := by
    have h1 : e.symm p ≠ e.symm r := fun h => hpr (e.symm.injective h)
    exact own.ne_right (e.symm p) (e.symm r) h1 (e.injective (by simpa using heq))

theorem Own5.permute_apply (e : Equiv.Perm (Fin 5)) (own : Own5) (p r : Fin 5) :
    (own.permute e).fn (e p) (e r) = e (own.fn p r) := by
  simp [Own5.permute]

theorem ValidPrices.unpermute {own : Own5} (e : Equiv.Perm (Fin 5))
    {b : ℕ} {h : Fin 5 → ℕ} {w : Fin 5 → Fin 5 → ℕ}
    (hV : ValidPrices (own.permute e) b h w) :
    ValidPrices own b (fun i => h (e i)) (fun i p => w (e i) (e p)) where
  hb := hV.hb
  clique_bound i H hH := by
    have hH' : (own.permute e).IsOwnedClique (e i) (H.map e.toEmbedding) := by
      refine ⟨?_, ?_⟩
      · intro hmem
        rcases Finset.mem_map.mp hmem with ⟨x, hx, hxe⟩
        exact hH.1 (e.injective hxe ▸ hx)
      · intro p hp r hr hpr
        rcases Finset.mem_map.mp hp with ⟨p₀, hp₀, rfl⟩
        rcases Finset.mem_map.mp hr with ⟨r₀, hr₀, rfl⟩
        have hne : p₀ ≠ r₀ := fun h => hpr (congrArg e h)
        simp only [Equiv.toEmbedding_apply, own.permute_apply]
        exact congrArg e (hH.2 p₀ hp₀ r₀ hr₀ hne)
    have hle := hV.clique_bound (e i) (H.map e.toEmbedding) hH'
    have hsum :
        ∑ q ∈ (Finset.univ.erase (e i)) \ (H.map e.toEmbedding), w (e i) q =
          ∑ p ∈ (Finset.univ.erase i) \ H, w (e i) (e p) := by
      refine Finset.sum_bij (fun q _ => e.symm q) ?_ ?_ ?_ ?_
      · intro q hq
        simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_univ, and_true,
          Finset.mem_map, Equiv.toEmbedding_apply, not_exists, not_and] at hq ⊢
        refine ⟨fun h => hq.1 (by simpa using congrArg e h), fun hmem => hq.2 (e.symm q) hmem (e.apply_symm_apply q)⟩
      · intro q₁ _ q₂ _ h
        exact e.symm.injective h
      · intro p hp
        refine ⟨e p, ?_, e.symm_apply_apply p⟩
        simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_univ, and_true,
          Finset.mem_map, Equiv.toEmbedding_apply, not_exists, not_and] at hp ⊢
        refine ⟨fun h => hp.1 (e.injective h), fun x hx hxe => hp.2 (e.injective hxe ▸ hx)⟩
      · intro q _
        simp
    exact hsum ▸ hle
  arrow_bound arrow hA := by
    let arrow' : Fin 5 → Option (Fin 5) := fun q => (arrow (e.symm q)).map e
    have hA' : (own.permute e).IsAllowedArrow arrow' := by
      refine ⟨?_, ?_, ?_⟩
      · intro q j hq
        simp only [arrow', Option.map_eq_some_iff] at hq
        rcases hq with ⟨i, hi, rfl⟩
        intro heq
        have h1 := hA.1 (e.symm q) i hi
        exact h1 (e.injective (by simpa using heq))
      · intro q₁ q₂ j₁ j₂ hq₁ hq₂ hdisj
        simp only [arrow', Option.map_eq_some_iff] at hq₁ hq₂
        rcases hq₁ with ⟨i₁, hi₁, rfl⟩
        rcases hq₂ with ⟨i₂, hi₂, rfl⟩
        apply hA.2.1 (e.symm q₁) (e.symm q₂) i₁ i₂ hi₁ hi₂
        rw [Finset.disjoint_left] at hdisj ⊢
        intro x hx₁ hx₂
        have hx₁' : e x ∈ ({q₁, e i₁} : Finset (Fin 5)) := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx₁ ⊢
          rcases hx₁ with rfl | rfl
          · left; exact e.apply_symm_apply q₁
          · right; rfl
        have hx₂' : e x ∈ ({q₂, e i₂} : Finset (Fin 5)) := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx₂ ⊢
          rcases hx₂ with rfl | rfl
          · left; exact e.apply_symm_apply q₂
          · right; rfl
        exact hdisj hx₁' hx₂'
      · intro q₁ q₂ j hne hq₁ hq₂
        simp only [arrow', Option.map_eq_some_iff] at hq₁ hq₂
        rcases hq₁ with ⟨i₁, hi₁, rfl⟩
        rcases hq₂ with ⟨i₂, hi₂, hij⟩
        have hi : i₁ = i₂ := e.injective hij.symm
        subst hi
        have hne' : e.symm q₁ ≠ e.symm q₂ := fun h => hne (e.symm.injective h)
        change e (own.fn (e.symm q₁) (e.symm q₂)) = e i₁
        exact congrArg e (hA.2.2 (e.symm q₁) (e.symm q₂) i₁ hne' hi₁ hi₂)
    have hle := hV.arrow_bound arrow' hA'
    have hsum :
        ∑ q : Fin 5, (match arrow' q with | none => 0 | some j => w j q) =
          ∑ p : Fin 5, (match arrow p with | none => 0 | some i => w (e i) (e p)) := by
      calc
        ∑ q : Fin 5, (match arrow' q with | none => 0 | some j => w j q)
            = ∑ q : Fin 5, (match arrow (e.symm q) with | none => 0 | some i => w (e i) (e (e.symm q))) := by
              refine Finset.sum_congr rfl ?_
              intro q _
              cases hq : arrow (e.symm q) with
              | none => simp [arrow', hq]
              | some i => simp [arrow', hq]
        _ = ∑ p : Fin 5, (match arrow p with | none => 0 | some i => w (e i) (e p)) :=
              Equiv.sum_comp e.symm (fun p => match arrow p with | none => 0 | some i => w (e i) (e p))
    exact hsum ▸ hle
  large_class i p hpi := hV.large_class (e i) (e p) (fun h => hpi (e.injective h))
  total_price := by
    have hsum : ∑ i : Fin 5, h (e i) = ∑ j : Fin 5, h j := Equiv.sum_comp e h
    rw [hsum]
    exact hV.total_price

/-! ## Star / Directed 3-Cycle decomposition of intersecting arrow sets -/

private theorem mem_pair_iff {a b x : Fin 5} :
    x ∈ ({a, b} : Finset (Fin 5)) ↔ x = a ∨ x = b := by
  simp

/-- Every pairwise-intersecting no-loop arrow set on `Fin 5` is either a star centered at
some `v` or a directed 3-cycle `a → b → c → a`. -/
theorem arrow_star_or_three_cycle (arrow : Fin 5 → Option (Fin 5))
    (hNoLoop : ∀ p i : Fin 5, arrow p = some i → p ≠ i)
    (hInter : ∀ p r i j : Fin 5, arrow p = some i → arrow r = some j →
      ¬ Disjoint ({p, i} : Finset (Fin 5)) ({r, j} : Finset (Fin 5))) :
    (∃ v : Fin 5, ∀ p i : Fin 5, arrow p = some i → p = v ∨ i = v) ∨
    (∃ a b c : Fin 5, a ≠ b ∧ b ≠ c ∧ c ≠ a ∧
      arrow a = some b ∧ arrow b = some c ∧ arrow c = some a ∧
      ∀ d : Fin 5, d ≠ a → d ≠ b → d ≠ c → arrow d = none) := by
  by_cases hStar : ∃ v : Fin 5, ∀ p i : Fin 5, arrow p = some i → p = v ∨ i = v
  · exact Or.inl hStar
  right
  push Not at hStar
  -- There exists at least one active arrow `a → b`.
  obtain ⟨a, b, hab, _⟩ := hStar 0
  have hne_ab : a ≠ b := hNoLoop a b hab
  -- Since `a` is not a star center, there is an arrow `p₁ → q₁` avoiding `a`.
  obtain ⟨p₁, q₁, hpq₁, hp₁a, hq₁a⟩ := hStar a
  have hne_pq₁ : p₁ ≠ q₁ := hNoLoop p₁ q₁ hpq₁
  -- `{p₁, q₁}` meets `{a, b}`, so `b ∈ {p₁, q₁}`.
  have hb_in₁ : b = p₁ ∨ b = q₁ := by
    have hnd := hInter a p₁ b q₁ hab hpq₁
    rw [Finset.not_disjoint_iff] at hnd
    rcases hnd with ⟨x, hx₁, hx₂⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx₁ hx₂
    rcases hx₁ with rfl | rfl
    · rcases hx₂ with rfl | rfl
      · exact False.elim (hp₁a rfl)
      · exact False.elim (hq₁a rfl)
    · exact hx₂
  -- Define `c` as the vertex of `{p₁, q₁}` other than `b`.
  let c : Fin 5 := if b = p₁ then q₁ else p₁
  have hcb : c ≠ b := by
    dsimp [c]
    split_ifs with h
    · exact h ▸ hne_pq₁.symm
    · exact Ne.symm h
  have hca : c ≠ a := by
    dsimp [c]
    split_ifs <;> assumption
  have hpair₁ : ({p₁, q₁} : Finset (Fin 5)) = {b, c} := by
    dsimp [c]
    rcases hb_in₁ with h | h
    · subst h; simp
    · subst h
      simp [hne_pq₁.symm, Finset.pair_comm]
  -- Since `b` is not a star center, there is an arrow `p₂ → q₂` avoiding `b`.
  obtain ⟨p₂, q₂, hpq₂, hp₂b, hq₂b⟩ := hStar b
  have hne_pq₂ : p₂ ≠ q₂ := hNoLoop p₂ q₂ hpq₂
  have ha_in₂ : a = p₂ ∨ a = q₂ := by
    have hnd := hInter a p₂ b q₂ hab hpq₂
    rw [Finset.not_disjoint_iff] at hnd
    rcases hnd with ⟨x, hx₁, hx₂⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx₁ hx₂
    rcases hx₁ with rfl | rfl
    · exact hx₂
    · rcases hx₂ with rfl | rfl
      · exact False.elim (hp₂b rfl)
      · exact False.elim (hq₂b rfl)
  have hc_in₂ : c = p₂ ∨ c = q₂ := by
    have hnd := hInter p₁ p₂ q₁ q₂ hpq₁ hpq₂
    rw [hpair₁, Finset.not_disjoint_iff] at hnd
    rcases hnd with ⟨x, hx₁, hx₂⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx₁ hx₂
    rcases hx₁ with rfl | rfl
    · rcases hx₂ with rfl | rfl
      · exact False.elim (hp₂b rfl)
      · exact False.elim (hq₂b rfl)
    · exact hx₂
  have hpair₂ : ({p₂, q₂} : Finset (Fin 5)) = {a, c} := by
    rcases ha_in₂ with rfl | rfl <;> rcases hc_in₂ with h | h
    · exact False.elim (hca h)
    · subst h; rfl
    · subst h; exact Finset.pair_comm c a
    · exact False.elim (hca h)
  -- Every active arrow must lie inside `{a, b, c}`.
  have hin_abc : ∀ x y : Fin 5, arrow x = some y → (x = a ∨ x = b ∨ x = c) := by
    intro x y hxy
    have h1 := hInter x a y b hxy hab
    have h2 := hInter x p₁ y q₁ hxy hpq₁
    have h3 := hInter x p₂ y q₂ hxy hpq₂
    rw [hpair₁] at h2
    rw [hpair₂] at h3
    rw [Finset.not_disjoint_iff] at h1 h2 h3
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨hxa, hxb, hxc⟩
    rcases h1 with ⟨u₁, hu₁, hu₁'⟩
    rcases h2 with ⟨u₂, hu₂, hu₂'⟩
    rcases h3 with ⟨u₃, hu₃, hu₃'⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu₁ hu₁' hu₂ hu₂' hu₃ hu₃'
    have hy₁ : y = a ∨ y = b := by
      rcases hu₁ with rfl | rfl
      · rcases hu₁' with rfl | rfl
        · exact False.elim (hxa rfl)
        · exact False.elim (hxb rfl)
      · exact hu₁'
    have hy₂ : y = b ∨ y = c := by
      rcases hu₂ with rfl | rfl
      · rcases hu₂' with rfl | rfl
        · exact False.elim (hxb rfl)
        · exact False.elim (hxc rfl)
      · exact hu₂'
    have hy₃ : y = a ∨ y = c := by
      rcases hu₃ with rfl | rfl
      · rcases hu₃' with rfl | rfl
        · exact False.elim (hxa rfl)
        · exact False.elim (hxc rfl)
      · exact hu₃'
    rcases hy₁ with rfl | rfl
    · rcases hy₂ with h | h
      · exact hne_ab h
      · exact hca h.symm
    · rcases hy₃ with h | h
      · exact hne_ab h.symm
      · exact hcb h.symm
  -- Determine `arrow b` and `arrow c` from `{p₁, q₁} = {b, c}` and `{p₂, q₂} = {a, c}`.
  have hp₂_eq : p₂ = c := by
    have hmem : p₂ ∈ ({a, c} : Finset (Fin 5)) := by
      rw [← hpair₂]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl
    · have : q₂ = b := Option.some.inj (hpq₂.symm.trans hab)
      exact False.elim (hq₂b this)
    · rfl
  have hq₂_eq : q₂ = a := by
    have hmem : a ∈ ({p₂, q₂} : Finset (Fin 5)) := by
      rw [hpair₂]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h | h
    · exact False.elim (hca (hp₂_eq ▸ h.symm))
    · exact h.symm
  have hca_arr : arrow c = some a := by
    rwa [hp₂_eq, hq₂_eq] at hpq₂
  have hp₁_eq : p₁ = b := by
    have hmem : p₁ ∈ ({b, c} : Finset (Fin 5)) := by
      rw [← hpair₁]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h | h
    · exact h
    · have : q₁ = a := Option.some.inj ((h ▸ hpq₁).symm.trans hca_arr)
      exact False.elim (hq₁a this)
  have hq₁_eq : q₁ = c := by
    have hmem : c ∈ ({p₁, q₁} : Finset (Fin 5)) := by
      rw [hpair₁]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h | h
    · exact False.elim (hcb (hp₁_eq ▸ h))
    · exact h.symm
  have hbc_arr : arrow b = some c := by
    rw [← hp₁_eq, ← hq₁_eq]
    exact hpq₁
  refine ⟨a, b, c, hne_ab, hcb.symm, hca, hab, hbc_arr, hca_arr, ?_⟩
  intro d hda hdb hdc
  cases hd : arrow d with
  | none => rfl
  | some y =>
    rcases hin_abc d y hd with rfl | rfl | rfl
    · exact False.elim (hda rfl)
    · exact False.elim (hdb rfl)
    · exact False.elim (hdc rfl)

/-- `ValidPrices` follows from star bounds and directed 3-cycle bounds. -/
theorem validPrices_of_star_cycle {own : Own5} {b : ℕ} {h : Fin 5 → ℕ}
    {w : Fin 5 → Fin 5 → ℕ}
    (hb : 0 < b)
    (hclique : ∀ i : Fin 5, ∀ H : Finset (Fin 5), own.IsOwnedClique i H →
      h i ≤ ∑ p ∈ (Finset.univ.erase i) \ H, w i p)
    (hstar : ∀ v : Fin 5, ∀ S : Finset (Fin 5), own.IsOwnedClique v S →
      ∀ j : Fin 5, j ≠ v → (∑ p ∈ S, w v p) + w j v ≤ b)
    (hcycle : ∀ a x c : Fin 5, a ≠ x → x ≠ c → c ≠ a → w x a + w c x + w a c ≤ b)
    (hlarge : ∀ i p : Fin 5, p ≠ i → 3 * w i p ≤ b + h p)
    (htotal : 23 * b ≤ 8 * ∑ i : Fin 5, h i) :
    ValidPrices own b h w where
  hb := hb
  clique_bound := hclique
  large_class := hlarge
  total_price := htotal
  arrow_bound arrow hA := by
    rcases arrow_star_or_three_cycle arrow hA.1 hA.2.1 with
      ⟨v, hv⟩ | ⟨a, x, c, hax, hxc, hca, ha, hx, hc, hrest⟩
    · let S : Finset (Fin 5) := Finset.univ.filter (fun p : Fin 5 => p ≠ v ∧ arrow p = some v)
      have hS : own.IsOwnedClique v S := by
        refine ⟨by simp [S], fun p hp r hr hpr => ?_⟩
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hp hr
        exact hA.2.2 p r v hpr hp.2 hr.2
      have hsplit :
          (∑ p : Fin 5, match arrow p with | none => 0 | some i => w i p) =
            (∑ p ∈ S, w v p) + (match arrow v with | none => 0 | some j => w j v) := by
        rw [← Finset.sum_erase_add _ _ (Finset.mem_univ v)]
        congr 1
        have hSsub : S ⊆ Finset.univ.erase v := by
          intro p hp
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hp
          exact Finset.mem_erase.mpr ⟨hp.1, Finset.mem_univ p⟩
        rw [← Finset.sum_subset hSsub]
        · refine Finset.sum_congr rfl ?_
          intro p hp
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hp
          simp [hp.2]
        · intro p hp hpS
          have hpv : p ≠ v := (Finset.mem_erase.mp hp).1
          cases hap : arrow p with
          | none => rfl
          | some i =>
            rcases hv p i hap with rfl | rfl
            · exact False.elim (hpv rfl)
            · exfalso
              apply hpS
              simp [S, hpv, hap]
      rw [hsplit]
      cases hav : arrow v with
      | none =>
        let j : Fin 5 := if v = 0 then 1 else 0
        have hjv : j ≠ v := by
          dsimp [j]
          split_ifs with hv0
          · subst hv0; decide
          · exact Ne.symm hv0
        calc
          (∑ p ∈ S, w v p) + 0 ≤ (∑ p ∈ S, w v p) + w j v := by omega
          _ ≤ b := hstar v S hS j hjv
      | some j =>
        have hjv : j ≠ v := (hA.1 v j hav).symm
        exact hstar v S hS j hjv
    · have hsum :
          (∑ p : Fin 5, match arrow p with | none => 0 | some i => w i p) =
            w x a + w c x + w a c := by
        have h1 : Finset.univ = ({a, x, c} : Finset (Fin 5)) ∪ (Finset.univ \ {a, x, c}) := by
          ext p; by_cases hp : p ∈ ({a, x, c} : Finset (Fin 5)) <;> simp
        have hdisj : Disjoint ({a, x, c} : Finset (Fin 5)) (Finset.univ \ {a, x, c}) :=
          Finset.disjoint_sdiff
        rw [h1, Finset.sum_union hdisj]
        have hzero : ∑ p ∈ Finset.univ \ ({a, x, c} : Finset (Fin 5)),
            (match arrow p with | none => 0 | some i => w i p) = 0 := by
          refine Finset.sum_eq_zero ?_
          intro p hp
          simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton, not_or] at hp
          rw [hrest p hp.1 hp.2.1 hp.2.2]
        rw [hzero, add_zero]
        have ha_not : a ∉ ({x, c} : Finset (Fin 5)) := by simp [hax, hca.symm]
        have hx_not : x ∉ ({c} : Finset (Fin 5)) := by simp [hxc]
        rw [Finset.sum_insert ha_not, Finset.sum_insert hx_not, Finset.sum_singleton]
        simp only [ha, hx, hc]
        omega
      rw [hsum]
      exact hcycle a x c hax hxc hca

/-! ## Elementary `b = 9` prices -/

def Own5.HasClique4 (own : Own5) (i : Fin 5) : Prop :=
  ∀ p r : Fin 5, p ≠ i → r ≠ i → p ≠ r → own.fn p r = i

def Own5.HasClique3 (own : Own5) (i : Fin 5) : Prop :=
  ∃ x y z : Fin 5, x ≠ i ∧ y ≠ i ∧ z ≠ i ∧ x ≠ y ∧ y ≠ z ∧ x ≠ z ∧
    own.fn x y = i ∧ own.fn y z = i ∧ own.fn x z = i

def Own5.HasClique2 (own : Own5) (i : Fin 5) : Prop :=
  ∃ x y : Fin 5, x ≠ i ∧ y ≠ i ∧ x ≠ y ∧ own.fn x y = i

instance (own : Own5) (i : Fin 5) : Decidable (own.HasClique4 i) := by
  unfold Own5.HasClique4; infer_instance

instance (own : Own5) (i : Fin 5) : Decidable (own.HasClique3 i) := by
  unfold Own5.HasClique3; infer_instance

instance (own : Own5) (i : Fin 5) : Decidable (own.HasClique2 i) := by
  unfold Own5.HasClique2; infer_instance

def Own5.maxClique (own : Own5) (i : Fin 5) : ℕ :=
  if own.HasClique4 i then 4
  else if own.HasClique3 i then 3
  else if own.HasClique2 i then 2
  else 1

def perType (k : ℕ) : ℕ :=
  if k = 4 then 0 else if k = 3 then 2 else 3

def Own5.elemH (own : Own5) (i : Fin 5) : ℕ :=
  (4 - own.maxClique i) * perType (own.maxClique i)

def Own5.elemW (own : Own5) (i _p : Fin 5) : ℕ :=
  perType (own.maxClique i)

theorem Own5.card_le_maxClique (own : Own5) {i : Fin 5} {H : Finset (Fin 5)}
    (hH : own.IsOwnedClique i H) : H.card ≤ own.maxClique i := by
  have hsub : H ⊆ Finset.univ.erase i := by
    intro x hx
    exact Finset.mem_erase.mpr ⟨fun h => hH.1 (h ▸ hx), Finset.mem_univ x⟩
  have hle4 : H.card ≤ 4 := by
    calc H.card ≤ (Finset.univ.erase i).card := Finset.card_le_card hsub
      _ = 4 := by simp
  by_cases hc4 : H.card = 4
  · have hEq : H = Finset.univ.erase i :=
      Finset.eq_of_subset_of_card_le hsub (by simp [hc4])
    have h4 : own.HasClique4 i := by
      intro p r hpi hri hpr
      apply hH.2 p (hEq ▸ Finset.mem_erase.mpr ⟨hpi, Finset.mem_univ p⟩)
        r (hEq ▸ Finset.mem_erase.mpr ⟨hri, Finset.mem_univ r⟩) hpr
    simp [Own5.maxClique, h4, hc4]
  by_cases hc3 : H.card = 3
  · rcases Finset.card_eq_three.mp hc3 with ⟨x, y, z, hxy, hxz, hyz, rfl⟩
    have h3 : own.HasClique3 i := by
      refine ⟨x, y, z, ?_, ?_, ?_, hxy, hyz, hxz, ?_, ?_, ?_⟩
      · intro h; exact hH.1 (by simp [h])
      · intro h; exact hH.1 (by simp [h])
      · intro h; exact hH.1 (by simp [h])
      · exact hH.2 x (by simp) y (by simp) hxy
      · exact hH.2 y (by simp) z (by simp) hyz
      · exact hH.2 x (by simp) z (by simp) hxz
    unfold Own5.maxClique
    split_ifs <;> omega
  by_cases hc2 : H.card = 2
  · rcases Finset.card_eq_two.mp hc2 with ⟨x, y, hxy, rfl⟩
    have h2 : own.HasClique2 i := by
      refine ⟨x, y, ?_, ?_, hxy, ?_⟩
      · intro h; exact hH.1 (by simp [h])
      · intro h; exact hH.1 (by simp [h])
      · exact hH.2 x (by simp) y (by simp) hxy
    unfold Own5.maxClique
    split_ifs <;> omega
  · unfold Own5.maxClique
    split_ifs <;> omega

theorem Own5.elem_validPrices (own : Own5)
    (hsum : 26 ≤ ∑ i : Fin 5, own.elemH i) :
    ValidPrices own 9 own.elemH own.elemW := by
  refine validPrices_of_star_cycle (by omega) ?_ ?_ ?_ ?_ ?_
  · intro i H hH
    have hsub : H ⊆ Finset.univ.erase i := fun x hx =>
      Finset.mem_erase.mpr ⟨fun h => hH.1 (h ▸ hx), Finset.mem_univ x⟩
    have hcard : ((Finset.univ.erase i) \ H).card = 4 - H.card := by
      rw [Finset.card_sdiff_of_subset hsub]
      simp
    have hle := own.card_le_maxClique hH
    unfold Own5.elemH Own5.elemW
    rw [Finset.sum_const, hcard, smul_eq_mul]
    exact Nat.mul_le_mul_right _ (by omega)
  · intro v S hS j _
    have hle := own.card_le_maxClique hS
    unfold Own5.elemW
    rw [Finset.sum_const, smul_eq_mul]
    have h1 : S.card * perType (own.maxClique v) ≤ 6 := by
      unfold Own5.maxClique at hle ⊢
      unfold perType
      split_ifs at hle ⊢ <;> omega
    have h2 : perType (own.maxClique j) ≤ 3 := by
      unfold perType; split_ifs <;> omega
    exact Nat.add_le_add h1 h2
  · intro a x c _ _ _
    unfold Own5.elemW
    have h1 : perType (own.maxClique x) ≤ 3 := by unfold perType; split_ifs <;> omega
    have h2 : perType (own.maxClique c) ≤ 3 := by unfold perType; split_ifs <;> omega
    have h3 : perType (own.maxClique a) ≤ 3 := by unfold perType; split_ifs <;> omega
    omega
  · intro i p _
    unfold Own5.elemW
    have h1 : perType (own.maxClique i) ≤ 3 := by unfold perType; split_ifs <;> omega
    omega
  · omega

theorem Own5.hasClique4_permute (own : Own5) (e : Equiv.Perm (Fin 5)) (i : Fin 5) :
    (own.permute e).HasClique4 (e i) ↔ own.HasClique4 i := by
  constructor
  · intro h p r hpi hri hpr
    have h1 := h (e p) (e r) (fun h => hpi (e.injective h))
      (fun h => hri (e.injective h)) (fun h => hpr (e.injective h))
    rw [own.permute_apply] at h1
    exact e.injective h1
  · intro h p r hpi hri hpr
    have h1 := h (e.symm p) (e.symm r)
      (fun h => hpi (by simpa using congrArg e h))
      (fun h => hri (by simpa using congrArg e h))
      (fun h => hpr (e.symm.injective h))
    change e (own.fn (e.symm p) (e.symm r)) = e i
    exact congrArg e h1

theorem Own5.hasClique3_permute (own : Own5) (e : Equiv.Perm (Fin 5)) (i : Fin 5) :
    (own.permute e).HasClique3 (e i) ↔ own.HasClique3 i := by
  constructor
  · rintro ⟨x, y, z, hxi, hyi, hzi, hxy, hyz, hxz, h1, h2, h3⟩
    refine ⟨e.symm x, e.symm y, e.symm z,
      fun h => hxi (by simpa using congrArg e h),
      fun h => hyi (by simpa using congrArg e h),
      fun h => hzi (by simpa using congrArg e h),
      fun h => hxy (e.symm.injective h),
      fun h => hyz (e.symm.injective h),
      fun h => hxz (e.symm.injective h),
      e.injective h1, e.injective h2, e.injective h3⟩
  · rintro ⟨x, y, z, hxi, hyi, hzi, hxy, hyz, hxz, h1, h2, h3⟩
    refine ⟨e x, e y, e z,
      fun h => hxi (e.injective h),
      fun h => hyi (e.injective h),
      fun h => hzi (e.injective h),
      fun h => hxy (e.injective h),
      fun h => hyz (e.injective h),
      fun h => hxz (e.injective h),
      by rw [own.permute_apply, h1],
      by rw [own.permute_apply, h2],
      by rw [own.permute_apply, h3]⟩

theorem Own5.hasClique2_permute (own : Own5) (e : Equiv.Perm (Fin 5)) (i : Fin 5) :
    (own.permute e).HasClique2 (e i) ↔ own.HasClique2 i := by
  constructor
  · rintro ⟨x, y, hxi, hyi, hxy, h1⟩
    refine ⟨e.symm x, e.symm y,
      fun h => hxi (by simpa using congrArg e h),
      fun h => hyi (by simpa using congrArg e h),
      fun h => hxy (e.symm.injective h),
      e.injective h1⟩
  · rintro ⟨x, y, hxi, hyi, hxy, h1⟩
    refine ⟨e x, e y,
      fun h => hxi (e.injective h),
      fun h => hyi (e.injective h),
      fun h => hxy (e.injective h),
      by rw [own.permute_apply, h1]⟩

theorem Own5.sum_elemH_permute (own : Own5) (e : Equiv.Perm (Fin 5)) :
    ∑ i : Fin 5, (own.permute e).elemH i = ∑ i : Fin 5, own.elemH i := by
  rw [← Equiv.sum_comp e (fun i => (own.permute e).elemH i)]
  refine Finset.sum_congr rfl ?_
  intro i _
  simp only [Own5.elemH, Own5.maxClique, own.hasClique4_permute, own.hasClique3_permute,
    own.hasClique2_permute]

/-! ## Reflected verification of the 31 Table 5 entries and 9 + 81 reduced cases -/

def maskHas (m : Fin 16) (k : Fin 4) : Bool :=
  (m.val / (2 ^ k.val)) % 2 == 1

def otherPeg (i : Fin 5) (k : Fin 4) : Fin 5 :=
  if k.val < i.val then ⟨k.val, by omega⟩ else ⟨k.val + 1, by omega⟩

theorem otherPeg_ne (i : Fin 5) (k : Fin 4) : otherPeg i k ≠ i := by
  unfold otherPeg
  split_ifs with h
  · intro heq; have := congrArg Fin.val heq; dsimp at this; omega
  · intro heq; have := congrArg Fin.val heq; dsimp at this; omega

theorem otherPeg_injective (i : Fin 5) : Function.Injective (otherPeg i) := by
  intro a b h
  unfold otherPeg at h
  have hv := congrArg Fin.val h
  split_ifs at hv <;> dsimp at hv <;> exact Fin.ext (by omega)

theorem otherPeg_surj (i p : Fin 5) (hpi : p ≠ i) : ∃ k : Fin 4, otherPeg i k = p := by
  have hne : p.val ≠ i.val := fun h => hpi (Fin.ext h)
  by_cases hlt : p.val < i.val
  · refine ⟨⟨p.val, by omega⟩, ?_⟩
    apply Fin.ext
    simp [otherPeg, hlt]
  · refine ⟨⟨p.val - 1, by omega⟩, ?_⟩
    apply Fin.ext
    have hge : ¬ (p.val - 1 < i.val) := by omega
    simp [otherPeg, hge]
    omega

def checkCliqueMask (ownFn : Fin 5 → Fin 5 → Fin 5) (i : Fin 5) (m : Fin 16) : Bool :=
  (List.finRange 4).all fun k₁ =>
    (List.finRange 4).all fun k₂ =>
      if maskHas m k₁ && maskHas m k₂ && decide (k₁ ≠ k₂) then
        decide (ownFn (otherPeg i k₁) (otherPeg i k₂) = i)
      else true

def sumMaskW (wFn : Fin 5 → Fin 5 → ℕ) (i : Fin 5) (m : Fin 16) (compl : Bool) : ℕ :=
  ((List.finRange 4).map fun k =>
    if maskHas m k != compl then wFn i (otherPeg i k) else 0).sum

def checkEntry (e : RawPriceEntry) : Bool :=
  let okOwn :=
    (List.finRange 5).all fun p =>
      (List.finRange 5).all fun r =>
        if decide (p = r) then true
        else decide (e.ownFn p r = e.ownFn r p ∧ e.ownFn p r ≠ p ∧ e.ownFn p r ≠ r)
  let okTotal := decide (23 * 40 ≤ 8 * (e.h0 + e.h1 + e.h2 + e.h3 + e.h4))
  let okLarge :=
    (List.finRange 5).all fun i =>
      (List.finRange 5).all fun p =>
        if decide (p = i) then true
        else decide (3 * e.wFn i p ≤ 40 + e.hFn p)
  let okCliqueStar :=
    (List.finRange 5).all fun i =>
      let maxOut := ((List.finRange 4).map fun k => e.wFn (otherPeg i k) i).foldl Nat.max 0
      (List.finRange 16).all fun m =>
        if checkCliqueMask e.ownFn i m then
          decide (e.hFn i ≤ sumMaskW e.wFn i m true) &&
          decide (sumMaskW e.wFn i m false + maxOut ≤ 40)
        else true
  let okCycle :=
    (List.finRange 5).all fun a =>
      (List.finRange 5).all fun b =>
        (List.finRange 5).all fun c =>
          if decide (a ≠ b ∧ b ≠ c ∧ c ≠ a) then
            decide (e.wFn b a + e.wFn c b + e.wFn a c ≤ 40)
          else true
  okOwn && okTotal && okLarge && okCliqueStar && okCycle

theorem table5_all_check : (List.finRange 31).all (fun idx => checkEntry (table5 idx)) = true := by
  decide

private theorem foldl_max_ge (l : List ℕ) (init x : ℕ) (hx : x ∈ l) :
    x ≤ l.foldl Nat.max init := by
  induction l generalizing init with
  | nil => simp at hx
  | cons a t ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hx with rfl | ht
    · have hbase : Nat.max init x ≤ t.foldl Nat.max (Nat.max init x) := by
        clear ih hx
        generalize Nat.max init x = m
        induction t generalizing m with
        | nil => exact le_rfl
        | cons b s ihs =>
          simp only [List.foldl_cons]
          exact le_trans (Nat.le_max_left m b) (ihs (Nat.max m b))
      exact le_trans (Nat.le_max_right init x) hbase
    · exact ih (Nat.max init a) ht

private theorem exists_mask_of_subset (i : Fin 5) (H : Finset (Fin 5)) :
    ∃ m : Fin 16, ∀ k : Fin 4, maskHas m k = true ↔ otherPeg i k ∈ H := by
  let b : Fin 4 → ℕ := fun k => if otherPeg i k ∈ H then 1 else 0
  let n : ℕ := b 0 + 2 * b 1 + 4 * b 2 + 8 * b 3
  have hlt : n < 16 := by
    have h0 : b 0 ≤ 1 := by dsimp [b]; split_ifs <;> omega
    have h1 : b 1 ≤ 1 := by dsimp [b]; split_ifs <;> omega
    have h2 : b 2 ≤ 1 := by dsimp [b]; split_ifs <;> omega
    have h3 : b 3 ≤ 1 := by dsimp [b]; split_ifs <;> omega
    omega
  refine ⟨⟨n, hlt⟩, fun k => ?_⟩
  by_cases h0 : otherPeg i 0 ∈ H <;> by_cases h1 : otherPeg i 1 ∈ H <;>
    by_cases h2 : otherPeg i 2 ∈ H <;> by_cases h3 : otherPeg i 3 ∈ H <;>
    fin_cases k <;> simp [maskHas, n, b, h0, h1, h2, h3]

private theorem sum_mask_false_eq (wFn : Fin 5 → Fin 5 → ℕ) (i : Fin 5)
    (H : Finset (Fin 5)) (hi : i ∉ H) (m : Fin 16)
    (hm : ∀ k : Fin 4, maskHas m k = true ↔ otherPeg i k ∈ H) :
    sumMaskW wFn i m false = ∑ p ∈ H, wFn i p := by
  have hL : sumMaskW wFn i m false = ∑ k : Fin 4, if otherPeg i k ∈ H then wFn i (otherPeg i k) else 0 := by
    unfold sumMaskW
    rw [← Fin.sum_univ_def]
    refine Finset.sum_congr rfl ?_
    intro k _
    cases hmk : maskHas m k with
    | false =>
      have : otherPeg i k ∉ H := fun h => by rw [(hm k).mpr h] at hmk; cases hmk
      simp [this]
    | true =>
      have : otherPeg i k ∈ H := (hm k).mp hmk
      simp [this]
  rw [hL, ← Finset.sum_filter]
  refine Finset.sum_bij (fun k _ => otherPeg i k) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro k hk
    exact (Finset.mem_filter.mp hk).2
  · intro k₁ _ k₂ _ h
    exact otherPeg_injective i h
  · intro p hp
    have hpi : p ≠ i := fun h => hi (h ▸ hp)
    obtain ⟨k, hk⟩ := otherPeg_surj i p hpi
    exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk.symm ▸ hp⟩, hk⟩

private theorem sum_mask_true_eq (wFn : Fin 5 → Fin 5 → ℕ) (i : Fin 5)
    (H : Finset (Fin 5)) (m : Fin 16)
    (hm : ∀ k : Fin 4, maskHas m k = true ↔ otherPeg i k ∈ H) :
    sumMaskW wFn i m true = ∑ p ∈ (Finset.univ.erase i) \ H, wFn i p := by
  have hL : sumMaskW wFn i m true = ∑ k : Fin 4, if otherPeg i k ∉ H then wFn i (otherPeg i k) else 0 := by
    unfold sumMaskW
    rw [← Fin.sum_univ_def]
    refine Finset.sum_congr rfl ?_
    intro k _
    cases hmk : maskHas m k with
    | false =>
      have : otherPeg i k ∉ H := fun h => by rw [(hm k).mpr h] at hmk; cases hmk
      simp [this]
    | true =>
      have : otherPeg i k ∈ H := (hm k).mp hmk
      simp [this]
  rw [hL, ← Finset.sum_filter]
  refine Finset.sum_bij (fun k _ => otherPeg i k) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro k hk
    have hnot : otherPeg i k ∉ H := (Finset.mem_filter.mp hk).2
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨otherPeg_ne i k, Finset.mem_univ _⟩, hnot⟩
  · intro k₁ _ k₂ _ h
    exact otherPeg_injective i h
  · intro p hp
    rcases Finset.mem_sdiff.mp hp with ⟨hpe, hpH⟩
    have hpi : p ≠ i := (Finset.mem_erase.mp hpe).1
    obtain ⟨k, hk⟩ := otherPeg_surj i p hpi
    exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk.symm ▸ hpH⟩, hk⟩

def table5Own (idx : Fin 31) : Own5 :=
  let e := table5 idx
  have hchk : checkEntry e = true := by
    have hall := List.all_eq_true.mp table5_all_check
    exact hall idx (List.mem_finRange idx)
  have hOwn :
      ∀ p r : Fin 5, p ≠ r → e.ownFn p r = e.ownFn r p ∧ e.ownFn p r ≠ p ∧ e.ownFn p r ≠ r := by
    intro p r hpr
    have h1 := ((Bool.and_eq_true _ _).mp
      ((Bool.and_eq_true _ _).mp
        ((Bool.and_eq_true _ _).mp
          ((Bool.and_eq_true _ _).mp hchk).1).1).1).1
    have h2 := List.all_eq_true.mp (List.all_eq_true.mp h1 p (List.mem_finRange p)) r (List.mem_finRange r)
    simp only [hpr, decide_false, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at h2
    exact h2
  { fn := e.ownFn
    symm := fun p r => by
      by_cases hpr : p = r
      · subst hpr; rfl
      · exact (hOwn p r hpr).1
    ne_left := fun p r hpr => (hOwn p r hpr).2.1
    ne_right := fun p r hpr => (hOwn p r hpr).2.2 }

theorem table5_validPrices (idx : Fin 31) :
    ValidPrices (table5Own idx) 40 (table5 idx).hFn (table5 idx).wFn := by
  set e := table5 idx
  have hchk : checkEntry e = true :=
    (List.all_eq_true.mp table5_all_check) idx (List.mem_finRange idx)
  have hPart := (Bool.and_eq_true _ _).mp hchk
  have hCycle := hPart.2
  have hPart2 := (Bool.and_eq_true _ _).mp hPart.1
  have hCS := hPart2.2
  have hPart3 := (Bool.and_eq_true _ _).mp hPart2.1
  have hLarge := hPart3.2
  have hTotal := ((Bool.and_eq_true _ _).mp hPart3.1).2
  refine validPrices_of_star_cycle (by omega) ?_ ?_ ?_ ?_ ?_
  · intro i H hH
    obtain ⟨m, hm⟩ := exists_mask_of_subset i H
    have hcm : checkCliqueMask e.ownFn i m = true := by
      unfold checkCliqueMask
      rw [List.all_eq_true]
      intro k₁ _
      rw [List.all_eq_true]
      intro k₂ _
      split_ifs with hcond
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
        have hp₁ : otherPeg i k₁ ∈ H := (hm k₁).mp hcond.1.1
        have hp₂ : otherPeg i k₂ ∈ H := (hm k₂).mp hcond.1.2
        have hne : otherPeg i k₁ ≠ otherPeg i k₂ := fun h => hcond.2 (otherPeg_injective i h)
        exact decide_eq_true (hH.2 _ hp₁ _ hp₂ hne)
      · rfl
    have hi := List.all_eq_true.mp hCS i (List.mem_finRange i)
    have hm' := List.all_eq_true.mp hi m (List.mem_finRange m)
    simp only [hcm, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hm'
    rw [← sum_mask_true_eq e.wFn i H m hm]
    exact hm'.1
  · intro v S hS j hjv
    obtain ⟨m, hm⟩ := exists_mask_of_subset v S
    have hcm : checkCliqueMask e.ownFn v m = true := by
      unfold checkCliqueMask
      rw [List.all_eq_true]
      intro k₁ _
      rw [List.all_eq_true]
      intro k₂ _
      split_ifs with hcond
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
        have hp₁ : otherPeg v k₁ ∈ S := (hm k₁).mp hcond.1.1
        have hp₂ : otherPeg v k₂ ∈ S := (hm k₂).mp hcond.1.2
        have hne : otherPeg v k₁ ≠ otherPeg v k₂ := fun h => hcond.2 (otherPeg_injective v h)
        exact decide_eq_true (hS.2 _ hp₁ _ hp₂ hne)
      · rfl
    have hv := List.all_eq_true.mp hCS v (List.mem_finRange v)
    have hm' := List.all_eq_true.mp hv m (List.mem_finRange m)
    simp only [hcm, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hm'
    obtain ⟨kj, hkj⟩ := otherPeg_surj v j hjv
    have hw_le : e.wFn j v ≤ ((List.finRange 4).map fun k => e.wFn (otherPeg v k) v).foldl Nat.max 0 := by
      apply foldl_max_ge
      exact List.mem_map.mpr ⟨kj, List.mem_finRange kj, by rw [hkj]⟩
    rw [← sum_mask_false_eq e.wFn v S hS.1 m hm]
    exact Nat.le_trans (Nat.add_le_add_left hw_le _) hm'.2
  · intro a b c hab hbc hca
    have ha := List.all_eq_true.mp hCycle a (List.mem_finRange a)
    have hb := List.all_eq_true.mp ha b (List.mem_finRange b)
    have hc := List.all_eq_true.mp hb c (List.mem_finRange c)
    have hcond : decide (a ≠ b ∧ b ≠ c ∧ c ≠ a) = true := decide_eq_true ⟨hab, hbc, hca⟩
    rw [hcond] at hc
    exact decide_eq_true_eq.mp hc
  · intro i p hpi
    have hi := List.all_eq_true.mp hLarge i (List.mem_finRange i)
    have hp := List.all_eq_true.mp hi p (List.mem_finRange p)
    simp only [hpi, decide_false, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hp
    exact hp
  · have ht : 23 * 40 ≤ 8 * (e.h0 + e.h1 + e.h2 + e.h3 + e.h4) := decide_eq_true_eq.mp hTotal
    have hsum : ∑ i : Fin 5, e.hFn i = e.h0 + e.h1 + e.h2 + e.h3 + e.h4 := by
      rw [Fin.sum_univ_five]
      rfl
    rw [hsum]
    exact ht

/-! ## Checking the 9 derangements and 81 two-triangle assignments -/

def checkWitnessMatch (ownFn : Fin 5 → Fin 5 → Fin 5) (rw : RelabelWitness) : Bool :=
  let okInv :=
    (List.finRange 5).all fun x =>
      decide (rw.inv (rw.apply x) = x ∧ rw.apply (rw.inv x) = x)
  let okPairs :=
    (List.finRange 5).all fun p =>
      (List.finRange 5).all fun r =>
        if decide (p = r) then true
        else decide (rw.apply (ownFn (rw.inv p) (rw.inv r)) = (table5 rw.idx).ownFn p r)
  okInv && okPairs

theorem validPrices_of_witness {own : Own5} {rw : RelabelWitness}
    (hchk : checkWitnessMatch own.fn rw = true) :
    ∃ b h w, ValidPrices own b h w := by
  have hParts := (Bool.and_eq_true _ _).mp hchk
  have hInv := List.all_eq_true.mp hParts.1
  have hPairs := hParts.2
  let e : Equiv.Perm (Fin 5) :=
    { toFun := rw.apply
      invFun := rw.inv
      left_inv := fun x => (decide_eq_true_eq.mp (hInv x (List.mem_finRange x))).1
      right_inv := fun x => (decide_eq_true_eq.mp (hInv x (List.mem_finRange x))).2 }
  have hAg : (own.permute e).AgreeOnPairs (table5Own rw.idx) := by
    intro p r hpr
    have hp := List.all_eq_true.mp hPairs p (List.mem_finRange p)
    have hr := List.all_eq_true.mp hp r (List.mem_finRange r)
    simp only [hpr, decide_false, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hr
    exact hr
  have hV' : ValidPrices (own.permute e) 40 (table5 rw.idx).hFn (table5 rw.idx).wFn :=
    (table5_validPrices rw.idx).of_agreeOnPairs hAg
  exact ⟨40, _, _, hV'.unpermute e⟩

def derangOwnFn (o01 o02 o03 o04 : Fin 5) (p r : Fin 5) : Fin 5 :=
  match p.val, r.val with
  | 0, 1 | 1, 0 => o01
  | 0, 2 | 2, 0 => o02
  | 0, 3 | 3, 0 => o03
  | 0, 4 | 4, 0 => o04
  | _, _ => 0

def checkDerangements : Bool :=
  (List.finRange 5).all fun o01 =>
    (List.finRange 5).all fun o02 =>
      (List.finRange 5).all fun o03 =>
        (List.finRange 5).all fun o04 =>
          let isDerang :=
            decide (o01 ≠ 0 ∧ o01 ≠ 1 ∧ o02 ≠ 0 ∧ o02 ≠ 2 ∧ o03 ≠ 0 ∧ o03 ≠ 3 ∧ o04 ≠ 0 ∧ o04 ≠ 4) &&
            decide (o01 ≠ o02 ∧ o01 ≠ o03 ∧ o01 ≠ o04 ∧ o02 ≠ o03 ∧ o02 ≠ o04 ∧ o03 ≠ o04)
          if isDerang then
            match derangementWitness o01 o02 o03 o04 with
            | none => false
            | some rw => checkWitnessMatch (derangOwnFn o01 o02 o03 o04) rw
          else true

theorem derangements_all_check : checkDerangements = true := by
  decide

def twoTriOwnFn (o01 o03 o14 o34 : Fin 5) (p r : Fin 5) : Fin 5 :=
  match p.val, r.val with
  | 0, 1 | 1, 0 => o01
  | 0, 2 | 2, 0 => 1
  | 0, 3 | 3, 0 => o03
  | 0, 4 | 4, 0 => 1
  | 1, 2 | 2, 1 => 0
  | 1, 3 | 3, 1 => 0
  | 1, 4 | 4, 1 => o14
  | 2, 3 | 3, 2 => 0
  | 2, 4 | 4, 2 => 1
  | 3, 4 | 4, 3 => o34
  | _, _ => 0

def rawHasClique4 (f : Fin 5 → Fin 5 → Fin 5) (i : Fin 5) : Bool :=
  (List.finRange 5).all fun p =>
    (List.finRange 5).all fun r =>
      if decide (p ≠ i ∧ r ≠ i ∧ p ≠ r) then decide (f p r = i) else true

def rawHasClique3 (f : Fin 5 → Fin 5 → Fin 5) (i : Fin 5) : Bool :=
  (List.finRange 5).any fun x =>
    (List.finRange 5).any fun y =>
      (List.finRange 5).any fun z =>
        decide (x ≠ i ∧ y ≠ i ∧ z ≠ i ∧ x ≠ y ∧ y ≠ z ∧ x ≠ z ∧
          f x y = i ∧ f y z = i ∧ f x z = i)

def rawHasClique2 (f : Fin 5 → Fin 5 → Fin 5) (i : Fin 5) : Bool :=
  (List.finRange 5).any fun x =>
    (List.finRange 5).any fun y =>
      decide (x ≠ i ∧ y ≠ i ∧ x ≠ y ∧ f x y = i)

def rawElemH (f : Fin 5 → Fin 5 → Fin 5) (i : Fin 5) : ℕ :=
  let k := if rawHasClique4 f i then 4 else if rawHasClique3 f i then 3
           else if rawHasClique2 f i then 2 else 1
  (4 - k) * perType k

def rawSumH (f : Fin 5 → Fin 5 → Fin 5) : ℕ :=
  rawElemH f 0 + rawElemH f 1 + rawElemH f 2 + rawElemH f 3 + rawElemH f 4

def checkTwoTriangles : Bool :=
  (List.finRange 5).all fun o01 =>
    (List.finRange 5).all fun o03 =>
      (List.finRange 5).all fun o14 =>
        (List.finRange 5).all fun o34 =>
          let valid :=
            decide (o01 ≠ 0 ∧ o01 ≠ 1 ∧ o03 ≠ 0 ∧ o03 ≠ 3 ∧
              o14 ≠ 1 ∧ o14 ≠ 4 ∧ o34 ≠ 3 ∧ o34 ≠ 4)
          if valid then
            let f := twoTriOwnFn o01 o03 o14 o34
            if decide (26 ≤ rawSumH f) then true
            else
              match twoTriangleWitness o01 o03 o14 o34 with
              | none => false
              | some rw => checkWitnessMatch f rw
          else true

theorem twoTriangles_all_check : checkTwoTriangles = true := by
  decide

private theorem rawSumH_eq (own : Own5) (f : Fin 5 → Fin 5 → Fin 5)
    (hf : ∀ p r : Fin 5, p ≠ r → own.fn p r = f p r) :
    rawSumH f = ∑ i : Fin 5, own.elemH i := by
  have h4 : ∀ i : Fin 5, rawHasClique4 f i = true ↔ own.HasClique4 i := by
    intro i
    unfold rawHasClique4 Own5.HasClique4
    simp only [List.all_eq_true, List.mem_finRange, true_implies]
    constructor
    · intro h p r hpi hri hpr
      have h1 := h p r
      have hc : decide (p ≠ i ∧ r ≠ i ∧ p ≠ r) = true := decide_eq_true ⟨hpi, hri, hpr⟩
      rw [hc] at h1
      rw [hf p r hpr]; exact decide_eq_true_eq.mp h1
    · intro h p r
      split_ifs with hc
      · simp only [decide_eq_true_eq] at hc ⊢
        rw [← hf p r hc.2.2]
        exact h p r hc.1 hc.2.1 hc.2.2
      · rfl
  have h3 : ∀ i : Fin 5, rawHasClique3 f i = true ↔ own.HasClique3 i := by
    intro i
    unfold rawHasClique3 Own5.HasClique3
    simp only [List.any_eq_true, List.mem_finRange, true_and, decide_eq_true_eq]
    constructor
    · rintro ⟨x, y, z, hxi, hyi, hzi, hxy, hyz, hxz, h1, h2, h3'⟩
      exact ⟨x, y, z, hxi, hyi, hzi, hxy, hyz, hxz,
        by rw [hf x y hxy]; exact h1,
        by rw [hf y z hyz]; exact h2,
        by rw [hf x z hxz]; exact h3'⟩
    · rintro ⟨x, y, z, hxi, hyi, hzi, hxy, hyz, hxz, h1, h2, h3'⟩
      exact ⟨x, y, z, hxi, hyi, hzi, hxy, hyz, hxz,
        by rw [← hf x y hxy]; exact h1,
        by rw [← hf y z hyz]; exact h2,
        by rw [← hf x z hxz]; exact h3'⟩
  have h2 : ∀ i : Fin 5, rawHasClique2 f i = true ↔ own.HasClique2 i := by
    intro i
    unfold rawHasClique2 Own5.HasClique2
    simp only [List.any_eq_true, List.mem_finRange, true_and, decide_eq_true_eq]
    constructor
    · rintro ⟨x, y, hxi, hyi, hxy, h1⟩
      exact ⟨x, y, hxi, hyi, hxy, by rw [hf x y hxy]; exact h1⟩
    · rintro ⟨x, y, hxi, hyi, hxy, h1⟩
      exact ⟨x, y, hxi, hyi, hxy, by rw [← hf x y hxy]; exact h1⟩
  have helem : ∀ i : Fin 5, rawElemH f i = own.elemH i := by
    intro i
    unfold rawElemH Own5.elemH Own5.maxClique
    by_cases c4 : own.HasClique4 i
    · simp [c4, (h4 i).mpr c4]
    · have c4' : rawHasClique4 f i = false := by
        cases h : rawHasClique4 f i
        · rfl
        · exact False.elim (c4 ((h4 i).mp h))
      by_cases c3 : own.HasClique3 i
      · simp [c4, c4', c3, (h3 i).mpr c3]
      · have c3' : rawHasClique3 f i = false := by
          cases h : rawHasClique3 f i
          · rfl
          · exact False.elim (c3 ((h3 i).mp h))
        by_cases c2 : own.HasClique2 i
        · simp [c4, c4', c3, c3', c2, (h2 i).mpr c2]
        · have c2' : rawHasClique2 f i = false := by
            cases h : rawHasClique2 f i
            · rfl
            · exact False.elim (c2 ((h2 i).mp h))
          simp [c4, c4', c3, c3', c2, c2']
  rw [Fin.sum_univ_five]
  unfold rawSumH
  simp [helem]

/-! ## Structural reduction and main Lemma 7.1 theorem -/

private theorem perm_of_five_distinct (a b x y c : Fin 5)
    (hab : a ≠ b) (hax : a ≠ x) (hay : a ≠ y) (hac : a ≠ c)
    (hbx : b ≠ x) (hby : b ≠ y) (hbc : b ≠ c)
    (hxy : x ≠ y) (hxc : x ≠ c) (hyc : y ≠ c) :
    ∃ e : Equiv.Perm (Fin 5), e a = 0 ∧ e b = 1 ∧ e x = 2 ∧ e y = 3 ∧ e c = 4 := by
  let g : Fin 5 → Fin 5 := fun k =>
    match k.val with
    | 0 => a
    | 1 => b
    | 2 => x
    | 3 => y
    | _ => c
  have hginj : Function.Injective g := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [g] at hij ⊢
    all_goals first
      | exact False.elim (hab hij) | exact False.elim (hab hij.symm)
      | exact False.elim (hax hij) | exact False.elim (hax hij.symm)
      | exact False.elim (hay hij) | exact False.elim (hay hij.symm)
      | exact False.elim (hac hij) | exact False.elim (hac hij.symm)
      | exact False.elim (hbx hij) | exact False.elim (hbx hij.symm)
      | exact False.elim (hby hij) | exact False.elim (hby hij.symm)
      | exact False.elim (hbc hij) | exact False.elim (hbc hij.symm)
      | exact False.elim (hxy hij) | exact False.elim (hxy hij.symm)
      | exact False.elim (hxc hij) | exact False.elim (hxc hij.symm)
      | exact False.elim (hyc hij) | exact False.elim (hyc hij.symm)
  let eg : Equiv.Perm (Fin 5) := Equiv.ofBijective g (Finite.injective_iff_bijective.mp hginj)
  refine ⟨eg.symm, ?_, ?_, ?_, ?_, ?_⟩
  · exact eg.symm_apply_eq.mpr rfl
  · exact eg.symm_apply_eq.mpr rfl
  · exact eg.symm_apply_eq.mpr rfl
  · exact eg.symm_apply_eq.mpr rfl
  · exact eg.symm_apply_eq.mpr rfl

private theorem card_four_distinct {α : Type*} [DecidableEq α] {a b c d : α}
    (hc : ({a, b, c, d} : Finset α).card = 4) :
    a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
  have h1 : a ∉ ({b, c, d} : Finset α) := by
    intro h; rw [Finset.insert_eq_of_mem h] at hc
    have : ({b, c, d} : Finset α).card ≤ 3 :=
      le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ Finset.card_le_two)
    omega
  rw [Finset.card_insert_of_notMem h1] at hc
  have h2 : b ∉ ({c, d} : Finset α) := by
    intro h; rw [Finset.insert_eq_of_mem h] at hc
    have : ({c, d} : Finset α).card ≤ 2 := Finset.card_le_two
    omega
  rw [Finset.card_insert_of_notMem h2] at hc
  have h3 : c ≠ d := by
    rintro rfl; simp at hc
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h1 h2
  exact ⟨h1.1, h1.2.1, h1.2.2, h2.1, h2.2, h3⟩

private theorem checkWitnessMatch_congr {f₁ f₂ : Fin 5 → Fin 5 → Fin 5} {rw : RelabelWitness}
    (hf : ∀ p r : Fin 5, p ≠ r → f₁ p r = f₂ p r)
    (hchk : checkWitnessMatch f₂ rw = true) :
    checkWitnessMatch f₁ rw = true := by
  unfold checkWitnessMatch at hchk ⊢
  have hP := (Bool.and_eq_true _ _).mp hchk
  rw [Bool.and_eq_true]
  refine ⟨hP.1, ?_⟩
  rw [List.all_eq_true]
  intro p _
  rw [List.all_eq_true]
  intro r _
  by_cases hpr : p = r
  · simp [hpr]
  · have hInv := List.all_eq_true.mp hP.1
    have hne' : rw.inv p ≠ rw.inv r := by
      intro heq
      have h1 := (decide_eq_true_eq.mp (hInv p (List.mem_finRange p))).2
      have h2 := (decide_eq_true_eq.mp (hInv r (List.mem_finRange r))).2
      exact hpr (h1.symm.trans ((congrArg rw.apply heq).trans h2))
    have hr := List.all_eq_true.mp (List.all_eq_true.mp hP.2 p (List.mem_finRange p)) r (List.mem_finRange r)
    simp only [hpr, decide_false, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hr ⊢
    rw [hf (rw.inv p) (rw.inv r) hne']
    exact hr

private theorem exists_validPrices_clique4 (own : Own5)
    (hsum : ∑ i : Fin 5, own.elemH i < 26)
    (a : Fin 5) (ha : own.HasClique4 a) :
    ∃ (b : ℕ) (h : Fin 5 → ℕ) (w : Fin 5 → Fin 5 → ℕ), ValidPrices own b h w := by
  let e : Equiv.Perm (Fin 5) := Equiv.swap a 0
  let own' : Own5 := own.permute e
  have h4_0 : own'.HasClique4 0 := by
    have := (own.hasClique4_permute e a).mpr ha
    simpa [e, own'] using this
  have hsum' : ∑ i : Fin 5, own'.elemH i < 26 := by
    rw [own.sum_elemH_permute e]; exact hsum
  have hno3 : ∀ j : Fin 5, j ≠ 0 → ¬ own'.HasClique3 j := by
    intro j hj0 ⟨x, y, z, _, _, _, hxy, hyz, hxz, h1, h2, h3⟩
    by_cases hx0 : x = 0
    · have hy0 : y ≠ 0 := by omega
      have hz0 : z ≠ 0 := by omega
      exact hj0 (h2.symm.trans (h4_0 y z hy0 hz0 hyz))
    · by_cases hy0 : y = 0
      · have hz0 : z ≠ 0 := by omega
        exact hj0 (h3.symm.trans (h4_0 x z hx0 hz0 hxz))
      · exact hj0 (h1.symm.trans (h4_0 x y hx0 hy0 hxy))
  have hno4 : ∀ j : Fin 5, j ≠ 0 → ¬ own'.HasClique4 j := by
    intro j hj0 h4j
    apply hno3 j hj0
    obtain ⟨s, hs_sub, hs_card⟩ :=
      Finset.exists_subset_card_eq (s := Finset.univ.erase j) (by simp : 3 ≤ (Finset.univ.erase j).card)
    rcases Finset.card_eq_three.mp hs_card with ⟨x, y, z, hxy, hxz, hyz, rfl⟩
    have hx : x ≠ j := (Finset.mem_erase.mp (hs_sub (by simp))).1
    have hy : y ≠ j := (Finset.mem_erase.mp (hs_sub (by simp))).1
    have hz : z ≠ j := (Finset.mem_erase.mp (hs_sub (by simp))).1
    exact ⟨x, y, z, hx, hy, hz, hxy, hyz, hxz,
      h4j x y hx hy hxy, h4j y z hy hz hyz, h4j x z hx hz hxz⟩
  have hhas2 : ∀ j : Fin 5, j ≠ 0 → own'.HasClique2 j := by
    intro j hj0
    by_contra hnot2
    have helem_ge6 : ∀ i : Fin 5, i ≠ 0 → 6 ≤ own'.elemH i := by
      intro i hi0
      unfold Own5.elemH Own5.maxClique perType
      simp [hno4 i hi0, hno3 i hi0]
      split_ifs <;> omega
    have helem_j : own'.elemH j = 9 := by
      unfold Own5.elemH Own5.maxClique perType
      simp [hno4 j hj0, hno3 j hj0, hnot2]
    have htot : 27 ≤ ∑ i : Fin 5, own'.elemH i := by
      have hmem0 : (0 : Fin 5) ∈ Finset.univ := Finset.mem_univ 0
      have hmemj : j ∈ Finset.univ.erase (0 : Fin 5) :=
        Finset.mem_erase.mpr ⟨hj0, Finset.mem_univ j⟩
      have hsplit1 : ∑ i : Fin 5, own'.elemH i =
          own'.elemH 0 + ∑ i ∈ Finset.univ.erase 0, own'.elemH i :=
        (Finset.add_sum_erase _ _ hmem0).symm
      have hsplit2 : ∑ i ∈ Finset.univ.erase 0, own'.elemH i =
          own'.elemH j + ∑ i ∈ (Finset.univ.erase 0).erase j, own'.elemH i :=
        (Finset.add_sum_erase _ _ hmemj).symm
      have hrem : 18 ≤ ∑ i ∈ (Finset.univ.erase 0).erase j, own'.elemH i := by
        calc
          18 = ((Finset.univ.erase (0 : Fin 5)).erase j).card * 6 := by
            rw [Finset.card_erase_of_mem hmemj, Finset.card_erase_of_mem hmem0]; simp
          _ = ∑ _i ∈ (Finset.univ.erase (0 : Fin 5)).erase j, 6 := by
            rw [Finset.sum_const, smul_eq_mul]
          _ ≤ ∑ i ∈ (Finset.univ.erase 0).erase j, own'.elemH i := by
            refine Finset.sum_le_sum ?_
            intro i hi
            exact helem_ge6 i (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
      omega
    omega
  have hsurj : ∀ j : Fin 5, j ≠ 0 → ∃ x : Fin 5, x ≠ 0 ∧ own'.fn 0 x = j := by
    intro j hj0
    rcases hhas2 j hj0 with ⟨x, y, _, _, hxy, hown⟩
    by_cases hx0 : x = 0
    · subst hx0; exact ⟨y, hxy.symm, hown⟩
    · by_cases hy0 : y = 0
      · subst hy0; exact ⟨x, hxy, by rw [own'.symm]; exact hown⟩
      · exact False.elim (hj0 (hown.symm.trans (h4_0 x y hx0 hy0 hxy)))
  let o01 := own'.fn 0 1
  let o02 := own'.fn 0 2
  let o03 := own'.fn 0 3
  let o04 := own'.fn 0 4
  have hne01 : o01 ≠ 0 ∧ o01 ≠ 1 := ⟨own'.ne_left 0 1 (by decide), own'.ne_right 0 1 (by decide)⟩
  have hne02 : o02 ≠ 0 ∧ o02 ≠ 2 := ⟨own'.ne_left 0 2 (by decide), own'.ne_right 0 2 (by decide)⟩
  have hne03 : o03 ≠ 0 ∧ o03 ≠ 3 := ⟨own'.ne_left 0 3 (by decide), own'.ne_right 0 3 (by decide)⟩
  have hne04 : o04 ≠ 0 ∧ o04 ≠ 4 := ⟨own'.ne_left 0 4 (by decide), own'.ne_right 0 4 (by decide)⟩
  have hcard_img : ({o01, o02, o03, o04} : Finset (Fin 5)) = Finset.univ.erase 0 := by
    ext j
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_erase, Finset.mem_univ, and_true]
    constructor
    · rintro (rfl | rfl | rfl | rfl)
      · exact hne01.1
      · exact hne02.1
      · exact hne03.1
      · exact hne04.1
    · intro hj0
      rcases hsurj j hj0 with ⟨x, hx0, hxj⟩
      fin_cases x
      · exact False.elim (hx0 rfl)
      · left; exact hxj.symm
      · right; left; exact hxj.symm
      · right; right; left; exact hxj.symm
      · right; right; right; exact hxj.symm
  have hdist : o01 ≠ o02 ∧ o01 ≠ o03 ∧ o01 ≠ o04 ∧ o02 ≠ o03 ∧ o02 ≠ o04 ∧ o03 ≠ o04 :=
    card_four_distinct (by rw [hcard_img]; simp)
  have hder := List.all_eq_true.mp derangements_all_check o01 (List.mem_finRange o01)
  have hder := List.all_eq_true.mp hder o02 (List.mem_finRange o02)
  have hder := List.all_eq_true.mp hder o03 (List.mem_finRange o03)
  have hder := List.all_eq_true.mp hder o04 (List.mem_finRange o04)
  have hcond :
      (decide (o01 ≠ 0 ∧ o01 ≠ 1 ∧ o02 ≠ 0 ∧ o02 ≠ 2 ∧ o03 ≠ 0 ∧ o03 ≠ 3 ∧ o04 ≠ 0 ∧ o04 ≠ 4) &&
        decide (o01 ≠ o02 ∧ o01 ≠ o03 ∧ o01 ≠ o04 ∧ o02 ≠ o03 ∧ o02 ≠ o04 ∧ o03 ≠ o04)) = true := by
    simp [hne01, hne02, hne03, hne04, hdist]
  dsimp only at hder
  rw [hcond] at hder
  simp only [↓reduceIte] at hder
  cases hdw : derangementWitness o01 o02 o03 o04 with
  | none => simp [hdw] at hder
  | some rw =>
    simp only [hdw] at hder
    have hAgFn : ∀ p r : Fin 5, p ≠ r → own'.fn p r = derangOwnFn o01 o02 o03 o04 p r := by
      intro p r hpr
      fin_cases p <;> fin_cases r
      all_goals first
        | exact False.elim (hpr rfl)
        | rfl
        | exact own'.symm _ _
        | exact h4_0 _ _ (by decide) (by decide) (by decide)
    obtain ⟨b, h, w, hV'⟩ := validPrices_of_witness (checkWitnessMatch_congr hAgFn hder)
    exact ⟨b, _, _, hV'.unpermute e⟩

private theorem exists_validPrices_noClique4 (own : Own5)
    (hsum : ∑ i : Fin 5, own.elemH i < 26)
    (h4 : ∀ a : Fin 5, ¬ own.HasClique4 a) :
    ∃ (b : ℕ) (h : Fin 5 → ℕ) (w : Fin 5 → Fin 5 → ℕ), ValidPrices own b h w := by
  have htwo3 : ∃ a b : Fin 5, a ≠ b ∧ own.HasClique3 a ∧ own.HasClique3 b := by
    by_contra hnot
    push Not at hnot
    have hge : ∀ i : Fin 5, (own.HasClique3 i → 2 ≤ own.elemH i) ∧
        (¬ own.HasClique3 i → 6 ≤ own.elemH i) := by
      intro i
      constructor
      · intro h3
        unfold Own5.elemH Own5.maxClique perType
        simp [h4 i, h3]
      · intro hn3
        unfold Own5.elemH Own5.maxClique perType
        simp [h4 i, hn3]
        split_ifs <;> omega
    by_cases hex : ∃ a : Fin 5, own.HasClique3 a
    · rcases hex with ⟨a, ha⟩
      have hoth : ∀ i : Fin 5, i ≠ a → 6 ≤ own.elemH i := fun i hia =>
        (hge i).2 (hnot a i hia.symm ha)
      have ha2 : 2 ≤ own.elemH a := (hge a).1 ha
      have htot : 26 ≤ ∑ i : Fin 5, own.elemH i := by
        have hsplit : ∑ i : Fin 5, own.elemH i =
            own.elemH a + ∑ i ∈ Finset.univ.erase a, own.elemH i :=
          (Finset.add_sum_erase _ _ (Finset.mem_univ a)).symm
        have hrem : 24 ≤ ∑ i ∈ Finset.univ.erase a, own.elemH i := by
          calc
            24 = (Finset.univ.erase a).card * 6 := by simp
            _ = ∑ _i ∈ Finset.univ.erase a, 6 := by rw [Finset.sum_const, smul_eq_mul]
            _ ≤ ∑ i ∈ Finset.univ.erase a, own.elemH i :=
              Finset.sum_le_sum fun i hi => hoth i (Finset.mem_erase.mp hi).1
        omega
      omega
    · push Not at hex
      have htot : 26 ≤ ∑ i : Fin 5, own.elemH i := by
        rw [Fin.sum_univ_five]
        have := (hge 0).2 (hex 0); have := (hge 1).2 (hex 1)
        have := (hge 2).2 (hex 2); have := (hge 3).2 (hex 3)
        have := (hge 4).2 (hex 4); omega
      omega
  rcases htwo3 with ⟨a, b, hab, h3a, h3b⟩
  rcases h3a with ⟨u₁, u₂, u₃, hu₁a, hu₂a, hu₃a, hu₁₂, hu₂₃, hu₁₃, ha₁₂, ha₂₃, ha₁₃⟩
  rcases h3b with ⟨v₁, v₂, v₃, hv₁b, hv₂b, hv₃b, hv₁₂, hv₂₃, hv₁₃, hb₁₂, hb₂₃, hb₁₃⟩
  let Ta : Finset (Fin 5) := {u₁, u₂, u₃}
  let Tb : Finset (Fin 5) := {v₁, v₂, v₃}
  have hTa_card : Ta.card = 3 := Finset.card_eq_three.mpr ⟨u₁, u₂, u₃, hu₁₂, hu₁₃, hu₂₃, rfl⟩
  have hTb_card : Tb.card = 3 := Finset.card_eq_three.mpr ⟨v₁, v₂, v₃, hv₁₂, hv₁₃, hv₂₃, rfl⟩
  have hTa_own : ∀ p ∈ Ta, ∀ r ∈ Ta, p ≠ r → own.fn p r = a := by
    intro p hp r hr hpr
    simp only [Ta, Finset.mem_insert, Finset.mem_singleton] at hp hr
    rcases hp with rfl | rfl | rfl <;> rcases hr with rfl | rfl | rfl
    all_goals first
      | exact False.elim (hpr rfl)
      | exact ha₁₂ | exact ha₂₃ | exact ha₁₃
      | (rw [own.symm]; exact ha₁₂)
      | (rw [own.symm]; exact ha₂₃)
      | (rw [own.symm]; exact ha₁₃)
  have hTb_own : ∀ p ∈ Tb, ∀ r ∈ Tb, p ≠ r → own.fn p r = b := by
    intro p hp r hr hpr
    simp only [Tb, Finset.mem_insert, Finset.mem_singleton] at hp hr
    rcases hp with rfl | rfl | rfl <;> rcases hr with rfl | rfl | rfl
    all_goals first
      | exact False.elim (hpr rfl)
      | exact hb₁₂ | exact hb₂₃ | exact hb₁₃
      | (rw [own.symm]; exact hb₁₂)
      | (rw [own.symm]; exact hb₂₃)
      | (rw [own.symm]; exact hb₁₃)
  have ha_not_Ta : a ∉ Ta := by simp [Ta, hu₁a.symm, hu₂a.symm, hu₃a.symm]
  have hb_not_Tb : b ∉ Tb := by simp [Tb, hv₁b.symm, hv₂b.symm, hv₃b.symm]
  have hinter_le1 : (Ta ∩ Tb).card ≤ 1 := by
    by_contra hgt
    push Not at hgt
    obtain ⟨p, hp, r, hr, hpr⟩ := Finset.one_lt_card.mp hgt
    have h1 := hTa_own p (Finset.mem_inter.mp hp).1 r (Finset.mem_inter.mp hr).1 hpr
    have h2 := hTb_own p (Finset.mem_inter.mp hp).2 r (Finset.mem_inter.mp hr).2 hpr
    exact hab (h1.symm.trans h2)
  have hunion_le5 : (Ta ∪ Tb).card ≤ 5 := by
    calc (Ta ∪ Tb).card ≤ (Finset.univ : Finset (Fin 5)).card := Finset.card_le_univ _
      _ = 5 := by simp
  have hcap_eq1 : (Ta ∩ Tb).card = 1 := by
    have := Finset.card_union_add_card_inter Ta Tb; omega
  have hunion_eq5 : (Ta ∪ Tb).card = 5 := by
    have := Finset.card_union_add_card_inter Ta Tb; omega
  have huniv_eq : Ta ∪ Tb = Finset.univ :=
    Finset.eq_univ_of_card _ (by simpa using hunion_eq5)
  rcases Finset.card_eq_one.mp hcap_eq1 with ⟨x, hx_inter⟩
  have hx_Ta : x ∈ Ta := (Finset.mem_inter.mp (hx_inter ▸ Finset.mem_singleton_self x)).1
  have hx_Tb : x ∈ Tb := (Finset.mem_inter.mp (hx_inter ▸ Finset.mem_singleton_self x)).2
  have ha_Tb : a ∈ Tb := by
    have hmem : a ∈ Ta ∪ Tb := huniv_eq ▸ Finset.mem_univ a
    rcases Finset.mem_union.mp hmem with h | h
    · exact False.elim (ha_not_Ta h)
    · exact h
  have hb_Ta : b ∈ Ta := by
    have hmem : b ∈ Ta ∪ Tb := huniv_eq ▸ Finset.mem_univ b
    rcases Finset.mem_union.mp hmem with h | h
    · exact h
    · exact False.elim (hb_not_Tb h)
  have hax : a ≠ x := fun h => ha_not_Ta (h ▸ hx_Ta)
  have hbx : b ≠ x := fun h => hb_not_Tb (h ▸ hx_Tb)
  have hTa_rem : (Ta \ {b, x}).card = 1 := by
    have hsub : ({b, x} : Finset (Fin 5)) ⊆ Ta := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
    rw [Finset.card_sdiff_of_subset hsub, Finset.card_pair hbx, hTa_card]
  rcases Finset.card_eq_one.mp hTa_rem with ⟨y, hy_rem⟩
  have hy_mem : y ∈ Ta \ {b, x} := hy_rem ▸ Finset.mem_singleton_self y
  have hy_Ta : y ∈ Ta := (Finset.mem_sdiff.mp hy_mem).1
  have hby : b ≠ y := fun h => (Finset.mem_sdiff.mp hy_mem).2 (by simp [h])
  have hxy : x ≠ y := fun h => (Finset.mem_sdiff.mp hy_mem).2 (by simp [h])
  have hay : a ≠ y := fun h => ha_not_Ta (h ▸ hy_Ta)
  have hTb_rem : (Tb \ {a, x}).card = 1 := by
    have hsub : ({a, x} : Finset (Fin 5)) ⊆ Tb := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
    rw [Finset.card_sdiff_of_subset hsub, Finset.card_pair hax, hTb_card]
  rcases Finset.card_eq_one.mp hTb_rem with ⟨c, hc_rem⟩
  have hc_mem : c ∈ Tb \ {a, x} := hc_rem ▸ Finset.mem_singleton_self c
  have hc_Tb : c ∈ Tb := (Finset.mem_sdiff.mp hc_mem).1
  have hac : a ≠ c := fun h => (Finset.mem_sdiff.mp hc_mem).2 (by simp [h])
  have hxc : x ≠ c := fun h => (Finset.mem_sdiff.mp hc_mem).2 (by simp [h])
  have hbc : b ≠ c := fun h => hb_not_Tb (h ▸ hc_Tb)
  have hyc : y ≠ c := by
    rintro rfl
    have hy_inter : y ∈ Ta ∩ Tb := Finset.mem_inter.mpr ⟨hy_Ta, hc_Tb⟩
    rw [hx_inter, Finset.mem_singleton] at hy_inter
    exact hxy hy_inter.symm
  obtain ⟨e, hea, heb, hex, hey, hec⟩ :=
    perm_of_five_distinct a b x y c hab hax hay hac hbx hby hbc hxy hxc hyc
  let own' : Own5 := own.permute e
  have hsum' : ∑ i : Fin 5, own'.elemH i < 26 := by
    rw [own.sum_elemH_permute e]; exact hsum
  have h12 : own'.fn 1 2 = 0 := by
    rw [← heb, ← hex, own.permute_apply, hTa_own b hb_Ta x hx_Ta hbx, hea]
  have h13 : own'.fn 1 3 = 0 := by
    rw [← heb, ← hey, own.permute_apply, hTa_own b hb_Ta y hy_Ta hby, hea]
  have h23 : own'.fn 2 3 = 0 := by
    rw [← hex, ← hey, own.permute_apply, hTa_own x hx_Ta y hy_Ta hxy, hea]
  have h02 : own'.fn 0 2 = 1 := by
    rw [← hea, ← hex, own.permute_apply, hTb_own a ha_Tb x hx_Tb hax, heb]
  have h04 : own'.fn 0 4 = 1 := by
    rw [← hea, ← hec, own.permute_apply, hTb_own a ha_Tb c hc_Tb hac, heb]
  have h24 : own'.fn 2 4 = 1 := by
    rw [← hex, ← hec, own.permute_apply, hTb_own x hx_Tb c hc_Tb hxc, heb]
  let o01 := own'.fn 0 1
  let o03 := own'.fn 0 3
  let o14 := own'.fn 1 4
  let o34 := own'.fn 3 4
  have hAgFn : ∀ p r : Fin 5, p ≠ r → own'.fn p r = twoTriOwnFn o01 o03 o14 o34 p r := by
    intro p r hpr
    fin_cases p <;> fin_cases r
    all_goals first
      | exact False.elim (hpr rfl)
      | rfl
      | exact own'.symm _ _
      | exact h12 | exact (own'.symm _ _).trans h12
      | exact h13 | exact (own'.symm _ _).trans h13
      | exact h23 | exact (own'.symm _ _).trans h23
      | exact h02 | exact (own'.symm _ _).trans h02
      | exact h04 | exact (own'.symm _ _).trans h04
      | exact h24 | exact (own'.symm _ _).trans h24
  have hrawSum : rawSumH (twoTriOwnFn o01 o03 o14 o34) < 26 := by
    rw [rawSumH_eq own' (twoTriOwnFn o01 o03 o14 o34) hAgFn]
    exact hsum'
  have hval :
      o01 ≠ 0 ∧ o01 ≠ 1 ∧ o03 ≠ 0 ∧ o03 ≠ 3 ∧ o14 ≠ 1 ∧ o14 ≠ 4 ∧ o34 ≠ 3 ∧ o34 ≠ 4 :=
    ⟨own'.ne_left 0 1 (by decide), own'.ne_right 0 1 (by decide),
     own'.ne_left 0 3 (by decide), own'.ne_right 0 3 (by decide),
     own'.ne_left 1 4 (by decide), own'.ne_right 1 4 (by decide),
     own'.ne_left 3 4 (by decide), own'.ne_right 3 4 (by decide)⟩
  have htt := List.all_eq_true.mp twoTriangles_all_check o01 (List.mem_finRange o01)
  have htt := List.all_eq_true.mp htt o03 (List.mem_finRange o03)
  have htt := List.all_eq_true.mp htt o14 (List.mem_finRange o14)
  have htt := List.all_eq_true.mp htt o34 (List.mem_finRange o34)
  have hnot26 : ¬ (26 ≤ rawSumH (twoTriOwnFn o01 o03 o14 o34)) := by omega
  have hval_b : decide (o01 ≠ 0 ∧ o01 ≠ 1 ∧ o03 ≠ 0 ∧ o03 ≠ 3 ∧
      o14 ≠ 1 ∧ o14 ≠ 4 ∧ o34 ≠ 3 ∧ o34 ≠ 4) = true := decide_eq_true hval
  have hnot26_b : decide (26 ≤ rawSumH (twoTriOwnFn o01 o03 o14 o34)) = false :=
    decide_eq_false hnot26
  dsimp only at htt
  rw [hval_b, hnot26_b] at htt
  simp only [↓reduceIte, Bool.false_eq_true] at htt
  cases htw : twoTriangleWitness o01 o03 o14 o34 with
  | none => simp [htw] at htt
  | some rw =>
    simp only [htw] at htt
    obtain ⟨b', h', w', hV'⟩ := validPrices_of_witness (checkWitnessMatch_congr hAgFn htt)
    exact ⟨b', _, _, hV'.unpermute e⟩

/-- **Lemma 7.1**: Every ownership assignment on five pegs admits valid prices
satisfying Eq. (7) and `23 * b ≤ 8 * ∑ i, h i`. -/
theorem exists_validPrices (own : Own5) :
    ∃ (b : ℕ) (h : Fin 5 → ℕ) (w : Fin 5 → Fin 5 → ℕ), ValidPrices own b h w := by
  by_cases hsum : 26 ≤ ∑ i : Fin 5, own.elemH i
  · exact ⟨9, own.elemH, own.elemW, own.elem_validPrices hsum⟩
  push Not at hsum
  by_cases h4 : ∃ a : Fin 5, own.HasClique4 a
  · rcases h4 with ⟨a, ha⟩
    exact exists_validPrices_clique4 own hsum a ha
  · push Not at h4
    exact exists_validPrices_noClique4 own hsum h4

end Hamming.D5Bounds
