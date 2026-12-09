module

public import Hamming.SpecGate
public import Hamming.Contracts
public import Hamming.D5Bounds.ThreeMatchingBlock
public import Hamming.D5Bounds.TwoMatchingBlock
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Five-Factor Upper Bound (`c_5 ≤ 228 / 125`)

Combines the 3-matching affine-line block (`q = 36`) and the lifted 2-matching block
(`q = 6g`) across the five coordinate types of Table 4 (`h* = (17, 17, 16, 13, 13)`) via
`CoreContract.union_family_repeatable` to obtain a repeatable diagonal 5-factor board on
`a = 1500 * g ≥ 2` colors and `q = 2736 * g` rows, yielding `c_5 ≤ 2736 / 1500 = 228 / 125`.
-/

namespace Hamming.D5Bounds

open Hamming.SpecGate Hamming.Contracts

/-! ## Transport of `FullPalette` and `SignatureSet` under `Board.permutePegs` -/

private theorem val_congr_dep {d : ℕ} {a : Fin d → ℕ} (x : HammingVertex d a)
    {p q : Fin d} (h : p = q) : (x p).val = (x q).val := by
  subst h; rfl

theorem permutePegs_fullPalette {d : ℕ} {a : Fin d → ℕ} {q : ℕ}
    (e : Equiv.Perm (Fin d)) {B : Board d a q} (hFull : B.FullPalette) :
    (B.permutePegs e).FullPalette := by
  intro p c
  obtain ⟨r, hr⟩ := hFull (e p) c
  refine ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
  exact (Finset.mem_filter.mp hr).2

private theorem mem_of_mem_map_perm {d : ℕ} (e : Equiv.Perm (Fin d))
    {S : Finset (Fin d)} {p : Fin d} (hp : p ∈ S.map e.toEmbedding) :
    e.symm p ∈ S := by
  rcases Finset.mem_map.mp hp with ⟨q, hq, hqp⟩
  have : e.symm p = q := by rw [← hqp]; exact Equiv.symm_apply_apply e q
  exact this ▸ hq

theorem permutePegs_hasPartialRel {d : ℕ} {a : Fin d → ℕ} {q : ℕ}
    (e : Equiv.Perm (Fin d)) {B : Board d a q} {M N : Finset (Fin d)}
    (h : (B.permutePegs e).HasPartialRel M N) :
    B.HasPartialRel (M.map e.toEmbedding) (N.map e.toEmbedding) := by
  rcases h with ⟨f, g, hne, hdiff, hsum⟩
  let f' : ∀ p : Fin d, p ∈ M.map e.toEmbedding → Fin (a p) :=
    fun p hp => Fin.cast (by simp only [Function.comp_apply, Equiv.apply_symm_apply])
      (f (e.symm p) (mem_of_mem_map_perm e hp))
  let g' : ∀ p : Fin d, p ∈ N.map e.toEmbedding → Fin (a p) :=
    fun p hp => Fin.cast (by simp only [Function.comp_apply, Equiv.apply_symm_apply])
      (g (e.symm p) (mem_of_mem_map_perm e hp))
  refine ⟨f', g', by simpa using hne, ?_, ?_⟩
  · intro p hpM hpN heq
    apply hdiff (e.symm p) (mem_of_mem_map_perm e hpM) (mem_of_mem_map_perm e hpN)
    have hval := congrArg Fin.val heq
    simp only [f', g', Fin.val_cast] at hval
    exact Fin.ext hval
  · intro r
    have hL :
        ∑ p ∈ (M.map e.toEmbedding).attach, B.colorInd p.1 (f' p.1 p.2) r =
          ∑ p ∈ M.attach, (B.permutePegs e).colorInd p.1 (f p.1 p.2) r := by
      refine Finset.sum_bij (fun p _ => ⟨e.symm p.1, mem_of_mem_map_perm e p.2⟩)
        (fun _ _ => Finset.mem_attach _ _) ?_ ?_ ?_
      · intro p₁ _ p₂ _ h
        exact Subtype.ext (e.symm.injective (congrArg Subtype.val h))
      · intro p _
        refine ⟨⟨e p.1, Finset.mem_map.mpr ⟨p.1, p.2, rfl⟩⟩, Finset.mem_attach _ _,
          Subtype.ext (Equiv.symm_apply_apply e p.1)⟩
      · intro p _
        unfold Board.colorInd Board.permutePegs
        have hcond :
            B r p.1 = f' p.1 p.2 ↔
              B r (e (e.symm p.1)) = f (e.symm p.1) (mem_of_mem_map_perm e p.2) := by
          constructor <;> intro h <;> apply Fin.ext
          · have hv := congrArg Fin.val h
            simp only [f', Fin.val_cast] at hv
            rw [val_congr_dep (B r) (e.apply_symm_apply p.1)]
            exact hv
          · have hv := congrArg Fin.val h
            simp only [f', Fin.val_cast]
            rw [← val_congr_dep (B r) (e.apply_symm_apply p.1)]
            exact hv
        simp [hcond]
    have hR :
        ∑ p ∈ (N.map e.toEmbedding).attach, B.colorInd p.1 (g' p.1 p.2) r =
          ∑ p ∈ N.attach, (B.permutePegs e).colorInd p.1 (g p.1 p.2) r := by
      refine Finset.sum_bij (fun p _ => ⟨e.symm p.1, mem_of_mem_map_perm e p.2⟩)
        (fun _ _ => Finset.mem_attach _ _) ?_ ?_ ?_
      · intro p₁ _ p₂ _ h
        exact Subtype.ext (e.symm.injective (congrArg Subtype.val h))
      · intro p _
        refine ⟨⟨e p.1, Finset.mem_map.mpr ⟨p.1, p.2, rfl⟩⟩, Finset.mem_attach _ _,
          Subtype.ext (Equiv.symm_apply_apply e p.1)⟩
      · intro p _
        unfold Board.colorInd Board.permutePegs
        have hcond :
            B r p.1 = g' p.1 p.2 ↔
              B r (e (e.symm p.1)) = g (e.symm p.1) (mem_of_mem_map_perm e p.2) := by
          constructor <;> intro h <;> apply Fin.ext
          · have hv := congrArg Fin.val h
            simp only [g', Fin.val_cast] at hv
            rw [val_congr_dep (B r) (e.apply_symm_apply p.1)]
            exact hv
          · have hv := congrArg Fin.val h
            simp only [g', Fin.val_cast]
            rw [← val_congr_dep (B r) (e.apply_symm_apply p.1)]
            exact hv
        simp [hcond]
    rw [hL, hR]
    exact hsum r

theorem permutePegs_signatureSet_transfer {a : Fin 5 → ℕ} {q : ℕ}
    (e : Equiv.Perm (Fin 5)) {B : Board 5 a q} {S : Finset (Fin 5)}
    (hsub : B.SignatureSet ⊆ TransferSet 0 S) :
    (B.permutePegs e).SignatureSet ⊆ TransferSet (e.symm 0) (S.map e.symm.toEmbedding) := by
  rintro ⟨M, N⟩ hMN
  have hB : (M.map e.toEmbedding, N.map e.toEmbedding) ∈ TransferSet 0 S :=
    hsub (permutePegs_hasPartialRel e hMN)
  rcases hB with ⟨p, hp, r, hr, hpr, hEq⟩
  have hMmap : M.map e.toEmbedding = {0, p} := congrArg Prod.fst hEq
  have hNmap : N.map e.toEmbedding = {0, r} := congrArg Prod.snd hEq
  have hM : M = {e.symm 0, e.symm p} := by
    ext x
    have : x ∈ M ↔ e x ∈ M.map e.toEmbedding := by simp
    rw [this, hMmap]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (h | h)
      · left; rw [← h, Equiv.symm_apply_apply]
      · right; rw [← h, Equiv.symm_apply_apply]
    · rintro (rfl | rfl)
      · left; exact e.apply_symm_apply 0
      · right; exact e.apply_symm_apply p
  have hN : N = {e.symm 0, e.symm r} := by
    ext x
    have : x ∈ N ↔ e x ∈ N.map e.toEmbedding := by simp
    rw [this, hNmap]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (h | h)
      · left; rw [← h, Equiv.symm_apply_apply]
      · right; rw [← h, Equiv.symm_apply_apply]
    · rintro (rfl | rfl)
      · left; exact e.apply_symm_apply 0
      · right; exact e.apply_symm_apply r
  exact ⟨e.symm p, Finset.mem_map.mpr ⟨p, hp, rfl⟩,
    e.symm r, Finset.mem_map.mpr ⟨r, hr, rfl⟩,
    fun h => hpr (e.symm.injective h), by rw [hM, hN]⟩

/-! ## Table 4 mixture signature closure -/

def mixMatch (i : Fin 5) : Finset (Fin 5) :=
  match i.val with
  | 0 => {1, 2, 3}
  | 1 => {0, 2, 4}
  | 2 => {3, 4}
  | 3 => {1, 4}
  | _ => {0, 3}

def mixSignatures : Set (Finset (Fin 5) × Finset (Fin 5)) :=
  { mn | ∃ i : Fin 5, mn ∈ TransferSet i (mixMatch i) }

private theorem mixMatch_not_self : ∀ i : Fin 5, i ∉ mixMatch i := by decide

private theorem mixMatch_pair_unique :
    ∀ i₁ i₂ p r : Fin 5,
      p ∈ mixMatch i₁ → r ∈ mixMatch i₁ → p ≠ r →
      p ∈ mixMatch i₂ → r ∈ mixMatch i₂ → i₁ = i₂ := by decide

private theorem mixSignatures_card_two {P N : Finset (Fin 5)} (h : (P, N) ∈ mixSignatures) :
    P.card = 2 ∧ N.card = 2 := by
  rcases h with ⟨i, p, hp, r, hr, _, hEq⟩
  have hP : P = {i, p} := congrArg Prod.fst hEq
  have hN : N = {i, r} := congrArg Prod.snd hEq
  have hip : i ≠ p := fun h => mixMatch_not_self i (h ▸ hp)
  have hir : i ≠ r := fun h => mixMatch_not_self i (h ▸ hr)
  rw [hP, hN, Finset.card_pair hip, Finset.card_pair hir]
  exact ⟨rfl, rfl⟩

private theorem signatureClosure_mix_shape {L R : Finset (Fin 5)}
    (h : SignatureClosure mixSignatures (L, R)) :
    (L = ∅ ∧ R = ∅) ∨
    (L, R) ∈ mixSignatures ∨
    (∃ P₁ N₁ P₂ N₂ : Finset (Fin 5),
      (P₁, N₁) ∈ mixSignatures ∧ (P₂, N₂) ∈ mixSignatures ∧
      Disjoint P₁ P₂ ∧ Disjoint N₁ N₂ ∧ L = P₁ ∪ P₂ ∧ R = N₁ ∪ N₂) := by
  generalize hS : (L, R) = S at h
  induction h generalizing L R with
  | zero =>
    rcases Prod.mk.inj hS with ⟨rfl, rfl⟩
    exact Or.inl ⟨rfl, rfl⟩
  | @step L₀ R₀ P N _ hPN hdisjL hdisjR ih =>
    rcases Prod.mk.inj hS with ⟨rfl, rfl⟩
    rcases ih rfl with ⟨rfl, rfl⟩ | h1 | ⟨P₁, N₁, P₂, N₂, h1, h2, hdP, hdN, rfl, rfl⟩
    · simp only [Finset.empty_union]
      exact Or.inr (Or.inl hPN)
    · exact Or.inr (Or.inr ⟨L₀, R₀, P, N, h1, hPN, hdisjL, hdisjR, rfl, rfl⟩)
    · exfalso
      have hc1 := (mixSignatures_card_two h1).1
      have hc2 := (mixSignatures_card_two h2).1
      have hcP := (mixSignatures_card_two hPN).1
      have hcard6 : ((P₁ ∪ P₂) ∪ P).card = 6 := by
        rw [Finset.card_union_of_disjoint hdisjL, Finset.card_union_of_disjoint hdP]
        omega
      have hle5 : ((P₁ ∪ P₂) ∪ P).card ≤ 5 :=
        le_trans (Finset.card_le_univ _) (by simp)
      omega

theorem signatureClosure_mix_no_balanced (L : Finset (Fin 5)) (hL : L.Nonempty) :
    ¬ SignatureClosure mixSignatures (L, L) := by
  intro hcl
  rcases signatureClosure_mix_shape hcl with ⟨h0, _⟩ | h1 | ⟨P₁, N₁, P₂, N₂, h1, h2, hdP, hdN, hLP, hLN⟩
  · exact hL.ne_empty h0
  · rcases h1 with ⟨i, hi⟩
    exact transferSet_no_diag i (mixMatch i) (mixMatch_not_self i) L hL hi
  · rcases h1 with ⟨i₁, p₁, hp₁, r₁, hr₁, hpr₁, hEq₁⟩
    rcases h2 with ⟨i₂, p₂, hp₂, r₂, hr₂, hpr₂, hEq₂⟩
    have hP₁ : P₁ = {i₁, p₁} := congrArg Prod.fst hEq₁
    have hN₁ : N₁ = {i₁, r₁} := congrArg Prod.snd hEq₁
    have hP₂ : P₂ = {i₂, p₂} := congrArg Prod.fst hEq₂
    have hN₂ : N₂ = {i₂, r₂} := congrArg Prod.snd hEq₂
    have hi_ne : i₁ ≠ i₂ := by
      rintro rfl
      exact Finset.disjoint_left.mp hdP (show i₁ ∈ P₁ by rw [hP₁]; simp) (show i₁ ∈ P₂ by rw [hP₂]; simp)
    have hp₁_ne_i₁ : p₁ ≠ i₁ := fun h => mixMatch_not_self i₁ (h ▸ hp₁)
    have hr₁_ne_i₁ : r₁ ≠ i₁ := fun h => mixMatch_not_self i₁ (h ▸ hr₁)
    -- `p₁ ∈ P₁ ⊆ L = N₁ ∪ N₂`, `p₁ ∉ N₁`, `p₁ ≠ i₂` → `p₁ = r₂`.
    have hp₁_eq_r₂ : p₁ = r₂ := by
      have hmem : p₁ ∈ N₁ ∪ N₂ := by rw [← hLN, hLP, hP₁]; simp
      rcases Finset.mem_union.mp hmem with h | h
      · rw [hN₁] at h; simp only [Finset.mem_insert, Finset.mem_singleton] at h
        rcases h with h | h
        · exact False.elim (hp₁_ne_i₁ h)
        · exact False.elim (hpr₁ h)
      · rw [hN₂] at h; simp only [Finset.mem_insert, Finset.mem_singleton] at h
        rcases h with rfl | h
        · exact False.elim (Finset.disjoint_left.mp hdP
            (show p₁ ∈ P₁ by rw [hP₁]; simp) (show p₁ ∈ P₂ by rw [hP₂]; simp))
        · exact h
    -- `r₁ ∈ N₁ ⊆ L = P₁ ∪ P₂`, `r₁ ∉ P₁`, `r₁ ≠ i₂` → `r₁ = p₂`.
    have hr₁_eq_p₂ : r₁ = p₂ := by
      have hmem : r₁ ∈ P₁ ∪ P₂ := by rw [← hLP, hLN, hN₁]; simp
      rcases Finset.mem_union.mp hmem with h | h
      · rw [hP₁] at h; simp only [Finset.mem_insert, Finset.mem_singleton] at h
        rcases h with h | h
        · exact False.elim (hr₁_ne_i₁ h)
        · exact False.elim (hpr₁ h.symm)
      · rw [hP₂] at h; simp only [Finset.mem_insert, Finset.mem_singleton] at h
        rcases h with rfl | h
        · exact False.elim (Finset.disjoint_left.mp hdN
            (show r₁ ∈ N₁ by rw [hN₁]; simp) (show r₁ ∈ N₂ by rw [hN₂]; simp))
        · exact h
    exact hi_ne (mixMatch_pair_unique i₁ i₂ p₁ r₁ hp₁ hr₁ hpr₁ (hp₁_eq_r₂ ▸ hr₂) (hr₁_eq_p₂ ▸ hp₂))

/-! ## The five coordinate permutations for Table 4 -/

private def permFromFns (f finv : Fin 5 → Fin 5)
    (hl : ∀ x : Fin 5, finv (f x) = x) (hr : ∀ x : Fin 5, f (finv x) = x) :
    Equiv.Perm (Fin 5) :=
  { toFun := f, invFun := finv, left_inv := hl, right_inv := hr }

private def e0 : Equiv.Perm (Fin 5) := Equiv.refl (Fin 5)

private def e1 : Equiv.Perm (Fin 5) :=
  permFromFns
    (fun x => match x.val with | 0 => 1 | 1 => 0 | 2 => 2 | 3 => 4 | _ => 3)
    (fun x => match x.val with | 0 => 1 | 1 => 0 | 2 => 2 | 3 => 4 | _ => 3)
    (by decide) (by decide)

private def e2 : Equiv.Perm (Fin 5) :=
  permFromFns
    (fun x => match x.val with | 0 => 3 | 1 => 4 | 2 => 0 | 3 => 1 | _ => 2)
    (fun x => match x.val with | 0 => 2 | 1 => 3 | 2 => 4 | 3 => 0 | _ => 1)
    (by decide) (by decide)

private def e3 : Equiv.Perm (Fin 5) :=
  permFromFns
    (fun x => match x.val with | 0 => 3 | 1 => 1 | 2 => 4 | 3 => 0 | _ => 2)
    (fun x => match x.val with | 0 => 3 | 1 => 1 | 2 => 4 | 3 => 0 | _ => 2)
    (by decide) (by decide)

private def e4 : Equiv.Perm (Fin 5) :=
  permFromFns
    (fun x => match x.val with | 0 => 1 | 1 => 3 | 2 => 4 | 3 => 2 | _ => 0)
    (fun x => match x.val with | 0 => 4 | 1 => 0 | 2 => 3 | 3 => 1 | _ => 2)
    (by decide) (by decide)

private theorem transfer_e0_sub :
    TransferSet (e0.symm 0) (({1, 2, 3} : Finset (Fin 5)).map e0.symm.toEmbedding) ⊆ mixSignatures := by
  rintro mn hmn; exact ⟨0, by simpa [e0, mixMatch] using hmn⟩

private theorem transfer_e1_sub :
    TransferSet (e1.symm 0) (({1, 2, 3} : Finset (Fin 5)).map e1.symm.toEmbedding) ⊆ mixSignatures := by
  have hS : ({1, 2, 3} : Finset (Fin 5)).map e1.symm.toEmbedding = mixMatch 1 := by decide
  have h0 : e1.symm 0 = 1 := by decide
  rintro mn hmn; rw [h0, hS] at hmn; exact ⟨1, hmn⟩

private theorem transfer_e2_sub :
    TransferSet (e2.symm 0) (({1, 2} : Finset (Fin 5)).map e2.symm.toEmbedding) ⊆ mixSignatures := by
  have hS : ({1, 2} : Finset (Fin 5)).map e2.symm.toEmbedding = mixMatch 2 := by decide
  have h0 : e2.symm 0 = 2 := by decide
  rintro mn hmn; rw [h0, hS] at hmn; exact ⟨2, hmn⟩

private theorem transfer_e3_sub :
    TransferSet (e3.symm 0) (({1, 2} : Finset (Fin 5)).map e3.symm.toEmbedding) ⊆ mixSignatures := by
  have hS : ({1, 2} : Finset (Fin 5)).map e3.symm.toEmbedding = mixMatch 3 := by decide
  have h0 : e3.symm 0 = 3 := by decide
  rintro mn hmn; rw [h0, hS] at hmn; exact ⟨3, hmn⟩

private theorem transfer_e4_sub :
    TransferSet (e4.symm 0) (({1, 2} : Finset (Fin 5)).map e4.symm.toEmbedding) ⊆ mixSignatures := by
  have hS : ({1, 2} : Finset (Fin 5)).map e4.symm.toEmbedding = mixMatch 4 := by decide
  have h0 : e4.symm 0 = 4 := by decide
  rintro mn hmn; rw [h0, hS] at hmn; exact ⟨4, hmn⟩

/-! ## Piecewise 5-interval sum helper -/

private theorem sum_fin_piecewise5 (n0 n1 n2 n3 n4 v0 v1 v2 v3 v4 : ℕ) :
    (∑ k : Fin (n0 + n1 + n2 + n3 + n4),
      if k.val < n0 then v0
      else if k.val < n0 + n1 then v1
      else if k.val < n0 + n1 + n2 then v2
      else if k.val < n0 + n1 + n2 + n3 then v3
      else v4) =
    n0 * v0 + n1 * v1 + n2 * v2 + n3 * v3 + n4 * v4 := by
  have hsplit : ∀ (m : ℕ) (f : Fin m → ℕ),
      ∀ (a b : ℕ) (h : m = a + b),
        (∑ k : Fin m, f k) =
          (∑ i : Fin a, f ⟨i.val, by omega⟩) + (∑ j : Fin b, f ⟨a + j.val, by omega⟩) := by
    intro m f a b hm
    subst hm
    rw [Fin.sum_univ_add]
    rfl
  rw [hsplit _ _ (n0 + n1 + n2 + n3) n4 rfl]
  rw [hsplit _ _ (n0 + n1 + n2) n3 rfl]
  rw [hsplit _ _ (n0 + n1) n2 rfl]
  rw [hsplit _ _ n0 n1 rfl]
  have s0 : (∑ i : Fin n0,
      if i.val < n0 then v0 else if i.val < n0 + n1 then v1
      else if i.val < n0 + n1 + n2 then v2 else if i.val < n0 + n1 + n2 + n3 then v3 else v4) = n0 * v0 := by
    have : ∀ i : Fin n0, (if i.val < n0 then v0 else if i.val < n0 + n1 then v1
      else if i.val < n0 + n1 + n2 then v2 else if i.val < n0 + n1 + n2 + n3 then v3 else v4) = v0 :=
      fun i => by simp [i.isLt]
    simp_rw [this]; simp
  have s1 : (∑ j : Fin n1,
      if n0 + j.val < n0 then v0 else if n0 + j.val < n0 + n1 then v1
      else if n0 + j.val < n0 + n1 + n2 then v2 else if n0 + j.val < n0 + n1 + n2 + n3 then v3 else v4) = n1 * v1 := by
    have : ∀ j : Fin n1, (if n0 + j.val < n0 then v0 else if n0 + j.val < n0 + n1 then v1
      else if n0 + j.val < n0 + n1 + n2 then v2 else if n0 + j.val < n0 + n1 + n2 + n3 then v3 else v4) = v1 := by
      intro j
      have h1 : ¬ (n0 + j.val < n0) := by omega
      have h2 : n0 + j.val < n0 + n1 := by omega
      simp [h1, h2]
    simp_rw [this]; simp
  have s2 : (∑ j : Fin n2,
      if n0 + n1 + j.val < n0 then v0 else if n0 + n1 + j.val < n0 + n1 then v1
      else if n0 + n1 + j.val < n0 + n1 + n2 then v2 else if n0 + n1 + j.val < n0 + n1 + n2 + n3 then v3 else v4) = n2 * v2 := by
    have : ∀ j : Fin n2, (if n0 + n1 + j.val < n0 then v0 else if n0 + n1 + j.val < n0 + n1 then v1
      else if n0 + n1 + j.val < n0 + n1 + n2 then v2 else if n0 + n1 + j.val < n0 + n1 + n2 + n3 then v3 else v4) = v2 := by
      intro j
      have h1 : ¬ (n0 + n1 + j.val < n0) := by omega
      have h2 : ¬ (n0 + n1 + j.val < n0 + n1) := by omega
      have h3 : n0 + n1 + j.val < n0 + n1 + n2 := by omega
      simp [h1, h2, h3]
    simp_rw [this]; simp
  have s3 : (∑ j : Fin n3,
      if n0 + n1 + n2 + j.val < n0 then v0 else if n0 + n1 + n2 + j.val < n0 + n1 then v1
      else if n0 + n1 + n2 + j.val < n0 + n1 + n2 then v2 else if n0 + n1 + n2 + j.val < n0 + n1 + n2 + n3 then v3 else v4) = n3 * v3 := by
    have : ∀ j : Fin n3, (if n0 + n1 + n2 + j.val < n0 then v0 else if n0 + n1 + n2 + j.val < n0 + n1 then v1
      else if n0 + n1 + n2 + j.val < n0 + n1 + n2 then v2 else if n0 + n1 + n2 + j.val < n0 + n1 + n2 + n3 then v3 else v4) = v3 := by
      intro j
      have h1 : ¬ (n0 + n1 + n2 + j.val < n0) := by omega
      have h2 : ¬ (n0 + n1 + n2 + j.val < n0 + n1) := by omega
      have h3 : ¬ (n0 + n1 + n2 + j.val < n0 + n1 + n2) := by omega
      have h4 : n0 + n1 + n2 + j.val < n0 + n1 + n2 + n3 := by omega
      simp [h1, h2, h3, h4]
    simp_rw [this]; simp
  have s4 : (∑ j : Fin n4,
      if n0 + n1 + n2 + n3 + j.val < n0 then v0 else if n0 + n1 + n2 + n3 + j.val < n0 + n1 then v1
      else if n0 + n1 + n2 + n3 + j.val < n0 + n1 + n2 then v2 else if n0 + n1 + n2 + n3 + j.val < n0 + n1 + n2 + n3 then v3 else v4) = n4 * v4 := by
    have : ∀ j : Fin n4, (if n0 + n1 + n2 + n3 + j.val < n0 then v0 else if n0 + n1 + n2 + n3 + j.val < n0 + n1 then v1
      else if n0 + n1 + n2 + n3 + j.val < n0 + n1 + n2 then v2 else if n0 + n1 + n2 + n3 + j.val < n0 + n1 + n2 + n3 then v3 else v4) = v4 := by
      intro j
      have h1 : ¬ (n0 + n1 + n2 + n3 + j.val < n0) := by omega
      have h2 : ¬ (n0 + n1 + n2 + n3 + j.val < n0 + n1) := by omega
      have h3 : ¬ (n0 + n1 + n2 + n3 + j.val < n0 + n1 + n2) := by omega
      have h4 : ¬ (n0 + n1 + n2 + n3 + j.val < n0 + n1 + n2 + n3) := by omega
      simp [h1, h2, h3, h4]
    simp_rw [this]; simp
  simp only [s0, s1, s2, s3, s4]

/-! ## Five-factor diagonal upper bound `c_5 ≤ 228 / 125` -/

private def castBoard {d : ℕ} {a₁ a₂ : Fin d → ℕ} {q₁ q₂ : ℕ}
    (ha : a₁ = a₂) (hq : q₁ = q₂) (B : Board d a₁ q₁) : Board d a₂ q₂ :=
  ha ▸ hq ▸ B

private theorem castBoard_ok {d : ℕ} {a₁ a₂ : Fin d → ℕ} {q₁ q₂ : ℕ}
    (ha : a₁ = a₂) (hq : q₁ = q₂) (B : Board d a₁ q₁)
    {S : Set (Finset (Fin d) × Finset (Fin d))}
    (hf : B.FullPalette) (hr : B.Resolves) (hs : B.SignatureSet ⊆ S) :
    (castBoard ha hq B).FullPalette ∧
    (castBoard ha hq B).Resolves ∧
    (castBoard ha hq B).SignatureSet ⊆ S := by
  subst ha; subst hq; exact ⟨hf, hr, hs⟩

/-- Five-factor diagonal upper bound: `c_5 ≤ 228 / 125`. -/
theorem d5_upper_bound (hCore : CoreContract) (hWord : WordGroupContract)
    {c5 : ℝ} (hc5 : HasDiagLimit 5 c5) :
    c5 ≤ 228 / 125 := by
  obtain ⟨g, hg_pos, B2, hB2_full, hB2_res, hB2_sig⟩ := exists_block2 hWord
  let n0 := 17 * g
  let n1 := 17 * g
  let n2 := 96
  let n3 := 78
  let n4 := 78
  let m := n0 + n1 + n2 + n3 + n4
  have hm_pos : 0 < m := by omega
  let aFam : Fin m → Fin 5 → ℕ := fun k =>
    if k.val < n0 then block3Orders ∘ e0
    else if k.val < n0 + n1 then block3Orders ∘ e1
    else if k.val < n0 + n1 + n2 then block2Orders g ∘ e2
    else if k.val < n0 + n1 + n2 + n3 then block2Orders g ∘ e3
    else block2Orders g ∘ e4
  let qFam : Fin m → ℕ := fun k =>
    if k.val < n0 then 36
    else if k.val < n0 + n1 then 36
    else 6 * g
  let Bs : ∀ k : Fin m, Board 5 (aFam k) (qFam k) := fun k =>
    if h0 : k.val < n0 then
      castBoard (by simp [aFam, h0]) (by simp [qFam, h0]) (block3.permutePegs e0)
    else if h1 : k.val < n0 + n1 then
      castBoard (by simp [aFam, h0, h1]) (by simp [qFam, h0, h1]) (block3.permutePegs e1)
    else if h2 : k.val < n0 + n1 + n2 then
      castBoard (by simp [aFam, h0, h1, h2]) (by simp [qFam, h0, h1]) (B2.permutePegs e2)
    else if h3 : k.val < n0 + n1 + n2 + n3 then
      castBoard (by simp [aFam, h0, h1, h2, h3]) (by simp [qFam, h0, h1]) (B2.permutePegs e3)
    else
      castBoard (by simp [aFam, h0, h1, h2, h3]) (by simp [qFam, h0, h1]) (B2.permutePegs e4)
  have hBs_ok : ∀ k : Fin m,
      (Bs k).FullPalette ∧ (Bs k).Resolves ∧ (Bs k).SignatureSet ⊆ mixSignatures := by
    intro k
    dsimp only [Bs]
    by_cases h0 : k.val < n0
    · simp only [h0, ↓reduceDIte]
      exact castBoard_ok _ _ (block3.permutePegs e0)
        (permutePegs_fullPalette e0 block3_fullPalette)
        ((Board.permutePegs_resolves_iff e0 block3).mpr block3_resolves)
        ((permutePegs_signatureSet_transfer e0 block3_signatureSet).trans transfer_e0_sub)
    · simp only [h0, ↓reduceDIte]
      by_cases h1 : k.val < n0 + n1
      · simp only [h1, ↓reduceDIte]
        exact castBoard_ok _ _ (block3.permutePegs e1)
          (permutePegs_fullPalette e1 block3_fullPalette)
          ((Board.permutePegs_resolves_iff e1 block3).mpr block3_resolves)
          ((permutePegs_signatureSet_transfer e1 block3_signatureSet).trans transfer_e1_sub)
      · simp only [h1, ↓reduceDIte]
        by_cases h2 : k.val < n0 + n1 + n2
        · simp only [h2, ↓reduceDIte]
          exact castBoard_ok _ _ (B2.permutePegs e2)
            (permutePegs_fullPalette e2 hB2_full)
            ((Board.permutePegs_resolves_iff e2 B2).mpr hB2_res)
            ((permutePegs_signatureSet_transfer e2 hB2_sig).trans transfer_e2_sub)
        · simp only [h2, ↓reduceDIte]
          by_cases h3 : k.val < n0 + n1 + n2 + n3
          · simp only [h3, ↓reduceDIte]
            exact castBoard_ok _ _ (B2.permutePegs e3)
              (permutePegs_fullPalette e3 hB2_full)
              ((Board.permutePegs_resolves_iff e3 B2).mpr hB2_res)
              ((permutePegs_signatureSet_transfer e3 hB2_sig).trans transfer_e3_sub)
          · simp only [h3, ↓reduceDIte]
            exact castBoard_ok _ _ (B2.permutePegs e4)
              (permutePegs_fullPalette e4 hB2_full)
              ((Board.permutePegs_resolves_iff e4 B2).mpr hB2_res)
              ((permutePegs_signatureSet_transfer e4 hB2_sig).trans transfer_e4_sub)
  obtain ⟨Bmix, _, hBmix_rep⟩ :=
    hCore.union_family_repeatable Bs mixSignatures hm_pos hBs_ok signatureClosure_mix_no_balanced
  have hQ_eq : (∑ k : Fin m, qFam k) = 2736 * g := by
    have hrew : ∀ k : Fin m, qFam k =
        if k.val < n0 then 36
        else if k.val < n0 + n1 then 36
        else if k.val < n0 + n1 + n2 then 6 * g
        else if k.val < n0 + n1 + n2 + n3 then 6 * g
        else 6 * g := by
      intro k; dsimp only [qFam]; split_ifs <;> rfl
    simp_rw [hrew]
    rw [sum_fin_piecewise5 n0 n1 n2 n3 n4 36 36 (6 * g) (6 * g) (6 * g)]
    dsimp [n0, n1, n2, n3, n4]; ring
  have hA_eq : (fun p : Fin 5 => ∑ k : Fin m, aFam k p) = (fun _ : Fin 5 => 1500 * g) := by
    funext p
    have hsum :
        (∑ k : Fin m, aFam k p) =
          n0 * (block3Orders (e0 p)) + n1 * (block3Orders (e1 p)) +
          n2 * (block2Orders g (e2 p)) + n3 * (block2Orders g (e3 p)) +
          n4 * (block2Orders g (e4 p)) := by
      have hrew : ∀ k : Fin m, aFam k p =
          if k.val < n0 then block3Orders (e0 p)
          else if k.val < n0 + n1 then block3Orders (e1 p)
          else if k.val < n0 + n1 + n2 then block2Orders g (e2 p)
          else if k.val < n0 + n1 + n2 + n3 then block2Orders g (e3 p)
          else block2Orders g (e4 p) := by
        intro k; dsimp only [aFam]; split_ifs <;> rfl
      simp_rw [hrew]
      exact sum_fin_piecewise5 n0 n1 n2 n3 n4 _ _ _ _ _
    rw [hsum]
    have hv3 : (3 : Fin 5).val = 3 := rfl
    have hv4 : (4 : Fin 5).val = 4 := rfl
    fin_cases p <;>
      (simp only [n0, n1, n2, n3, n4, e0, e1, e2, e3, e4, permFromFns, block3Orders, block2Orders,
        Equiv.refl_apply, Equiv.coe_fn_mk, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
        hv3, hv4]; ring)
  have hEx : ∃ B : Board 5 (fun _ => 1500 * g) (2736 * g), B.IsRepeatable := by
    have h0 : ∃ B : Board 5 (fun p => ∑ k : Fin m, aFam k p) (∑ k : Fin m, qFam k), B.IsRepeatable :=
      ⟨Bmix, hBmix_rep⟩
    rw [hA_eq, hQ_eq] at h0
    exact h0
  have hle : c5 ≤ ((2736 * g : ℕ) : ℝ) / ((1500 * g : ℕ) : ℝ) :=
    hCore.diag_limit_le_of_repeatable (d := 5) (a := 1500 * g) (q := 2736 * g)
      (by decide) (by omega) hc5 hEx
  have hratio : ((2736 * g : ℕ) : ℝ) / ((1500 * g : ℕ) : ℝ) = 228 / 125 := by
    have hgR : (g : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp [hgR]
    norm_num
  exact hratio ▸ hle

end Hamming.D5Bounds
