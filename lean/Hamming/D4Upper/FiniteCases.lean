module
public import Hamming.D4Upper.Seeds
public import Hamming.D4Upper.Cones

@[expose] public section

namespace Hamming.D4Upper

open Hamming.Contracts Hamming.SpecGate

/-- Exact scaled integer value `1482 * Phi4 s u v A` for `s ≤ u ≤ v ≤ A`. -/
def phi4Scaled (s u v A : ℕ) : ℕ :=
  let pScaled := max (1482 * A) (max (988 * (v + A)) (741 * (u + v + A)))
  let lScaled := 114 * (4 * A + 6 * (s + u + v))
  let mNat := min (3 * s - (A + u)) (3 * u - (A + v))
  max pScaled (lScaled - 12 * mNat)

private theorem cast_sub_zero_max (a b : ℕ) :
    ((a - b : ℕ) : ℝ) = max (0 : ℝ) ((a : ℝ) - (b : ℝ)) := by
  by_cases h : b ≤ a
  · rw [Nat.cast_sub h, max_eq_right]
    have hr : (b : ℝ) ≤ (a : ℝ) := Nat.cast_le.mpr h
    linarith
  · have hlt : a ≤ b := Nat.le_of_not_ge h
    rw [Nat.sub_eq_zero_of_le hlt, Nat.cast_zero, max_eq_left]
    have hr : (a : ℝ) ≤ (b : ℝ) := Nat.cast_le.mpr hlt
    linarith

private theorem phi4Scaled_eq (s u v A : ℕ) :
    (phi4Scaled s u v A : ℝ) = 1482 * Phi4 s u v A := by
  unfold phi4Scaled Phi4 P4 L4 m4
  have hm_le : 12 * min (3 * s - (A + u)) (3 * u - (A + v)) ≤
      114 * (4 * A + 6 * (s + u + v)) := by
    have h1 : min (3 * s - (A + u)) (3 * u - (A + v)) ≤ 3 * s :=
      le_trans (min_le_left _ _) (Nat.sub_le _ _)
    omega
  have hm_real :
      ((min (3 * s - (A + u)) (3 * u - (A + v)) : ℕ) : ℝ) =
        max (0 : ℝ) (min (3 * (s : ℝ) - (A : ℝ) - (u : ℝ)) (3 * (u : ℝ) - (A : ℝ) - (v : ℝ))) := by
    rw [Nat.cast_min, cast_sub_zero_max, cast_sub_zero_max]
    push_cast
    rw [← max_min_distrib_left]
    congr 1
    ring_nf
  rw [Nat.cast_max, Nat.cast_max, Nat.cast_max, Nat.cast_sub hm_le]
  rw [Nat.cast_mul 12, hm_real]
  push_cast
  have h1 : (1482 : ℝ) * max (A : ℝ) (max (2 * ((v : ℝ) + (A : ℝ)) / 3) (((u : ℝ) + (v : ℝ) + (A : ℝ)) / 2)) =
      max (1482 * (A : ℝ)) (max (988 * ((v : ℝ) + (A : ℝ))) (741 * ((u : ℝ) + (v : ℝ) + (A : ℝ)))) := by
    rw [mul_max_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1482),
        mul_max_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1482)]
    congr 1
    congr 1 <;> ring
  have h2 : (1482 : ℝ) * ((4 * (A : ℝ) + 6 * ((s : ℝ) + (u : ℝ) + (v : ℝ))) / 13 -
      2 * max 0 (min (3 * (s : ℝ) - (A : ℝ) - (u : ℝ)) (3 * (u : ℝ) - (A : ℝ) - (v : ℝ))) / 247) =
      114 * (4 * (A : ℝ) + 6 * ((s : ℝ) + (u : ℝ) + (v : ℝ))) -
      12 * max 0 (min (3 * (s : ℝ) - (A : ℝ) - (u : ℝ)) (3 * (u : ℝ) - (A : ℝ) - (v : ℝ))) := by
    ring
  rw [mul_max_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1482), h1, h2]

/-- A certified palette `(c0, c1, c2, c3, q)` covering orders `![c0, c1, c2, c3]` in `q` rows. -/
abbrev Palette := ℕ × ℕ × ℕ × ℕ × ℕ

/-- Twelve certified palettes that cover all 2,092 finite `⌊n*⌋ = 0` tuples within `383/64`. -/
def finitePalettes : List Palette :=
  [ (12, 6, 6, 6, 12),
    (18, 15, 14, 11, 24),
    (8, 4, 4, 4, 8),
    (15, 12, 9, 8, 18),
    (21, 17, 17, 17, 30),
    (11, 10, 7, 6, 14),
    (2, 2, 2, 2, 4),
    (22, 17, 16, 13, 28),
    (12, 12, 12, 12, 21),
    (20, 10, 10, 10, 20),
    (20, 22, 20, 14, 32),
    (14, 14, 14, 14, 24) ]

def paletteCost (pal : Palette) (s u v A : ℕ) : ℕ :=
  let (c0, c1, c2, c3, q) := pal
  q + guardCost c0 A + guardCost c1 v + guardCost c2 u + guardCost c3 s

def checkTuple (s u v A : ℕ) : Bool :=
  let rhs := 64 * phi4Scaled s u v A + 383 * 1482
  finitePalettes.any fun pal => Nat.ble (94848 * paletteCost pal s u v A) rhs

/-- Check all `1 ≤ s ≤ u ≤ v ≤ A ≤ 12` with `2 ≤ A`. -/
def checkAllFiniteTrans : Bool :=
  (List.range 13).all fun A =>
    if A < 2 then true
    else (List.range (A + 1)).all fun v =>
      if v < 1 then true
      else (List.range (v + 1)).all fun u =>
        if u < 1 then true
        else (List.range (u + 1)).all fun s =>
          if s < 1 then true
          else checkTuple s u v A

/-- Check all `2 ≤ s ≤ u ≤ v ≤ A ≤ 20` with `A + u < 3 * s` and `A + v < 3 * u`. -/
def checkAllFiniteCyclic : Bool :=
  (List.range 21).all fun A =>
    if A < 2 then true
    else (List.range (A + 1)).all fun v =>
      if v < 2 then true
      else (List.range (v + 1)).all fun u =>
        if u < 2 || !(A + v < 3 * u) then true
        else (List.range (u + 1)).all fun s =>
          if s < 2 || !(A + u < 3 * s) then true
          else checkTuple s u v A

section
set_option maxRecDepth 200000
set_option maxHeartbeats 4000000

theorem finiteTrans_ok : checkAllFiniteTrans = true := by decide
theorem finiteCyclic_ok : checkAllFiniteCyclic = true := by decide

end

private theorem trans_pal_exists (cc : CoreContract) (n0 n1 n2 n3 : ℕ)
    (hne : 0 < n0 + n1 + n2 + n3) (c0 c1 c2 c3 q : ℕ)
    (h0 : 4 * n0 + 3 * n1 + 3 * n2 + 3 * n3 = c0)
    (h1 : 2 * n0 + 6 * n1 + 3 * n2 + 6 * n3 = c1)
    (h2 : 2 * n0 + 3 * n1 + 6 * n2 + 2 * n3 = c2)
    (h3 : 2 * n0 + 2 * n1 + 2 * n2 + 3 * n3 = c3)
    (hq : 4 * n0 + 6 * n1 + 6 * n2 + 6 * n3 = q) :
    ∃ B : Board 4 ![c0, c1, c2, c3] q, B.Resolves := by
  let n : Fin 4 → ℕ := ![n0, n1, n2, n3]
  have hn : 0 < ∑ j : Fin 4, n j := by simp [n, Fin.sum_univ_four]; omega
  obtain ⟨B, _, hrep⟩ := trans_combo_resolves cc n hn
  have ha : (fun p => ∑ j : Fin 4, trMat p j * n j) = ![c0, c1, c2, c3] := by
    funext p
    fin_cases p <;> simp [trMat, n, Fin.sum_univ_four] <;> omega
  have hq' : (∑ j : Fin 4, trCost j * n j) = q := by
    simp [trCost, n, Fin.sum_univ_four]
    omega
  have h := (⟨B, hrep.1⟩ : ∃ B : Board 4 (fun p => ∑ j : Fin 4, trMat p j * n j)
      (∑ j : Fin 4, trCost j * n j), B.Resolves)
  rw [ha, hq'] at h
  exact h

private theorem cyc_pal_exists (cc : CoreContract) (n0 n1 n2 n3 n4 : ℕ)
    (hne : 0 < n0 + n1 + n2 + n3 + n4) (c0 c1 c2 c3 q : ℕ)
    (h0 : 4 * n0 + 11 * n1 + 3 * n2 + 3 * n3 + 3 * n4 = c0)
    (h1 : 2 * n0 + 15 * n1 + 6 * n2 + 2 * n3 + 3 * n4 = c1)
    (h2 : 2 * n0 + 15 * n1 + 3 * n2 + 6 * n3 + 2 * n4 = c2)
    (h3 : 2 * n0 + 15 * n1 + 2 * n2 + 3 * n3 + 6 * n4 = c3)
    (hq : 4 * n0 + 24 * n1 + 6 * n2 + 6 * n3 + 6 * n4 = q) :
    ∃ B : Board 4 ![c0, c1, c2, c3] q, B.Resolves := by
  let n : Fin 5 → ℕ := ![n0, n1, n2, n3, n4]
  have hn : 0 < ∑ j : Fin 5, n j := by simp [n, Fin.sum_univ_five]; omega
  obtain ⟨B, _, hrep⟩ := cyclic_combo_resolves cc n hn
  have ha : (fun p => ∑ j : Fin 5, cyMat p j * n j) = ![c0, c1, c2, c3] := by
    funext p
    fin_cases p <;> simp [cyMat, n, Fin.sum_univ_five] <;> omega
  have hq' : (∑ j : Fin 5, cyCost j * n j) = q := by
    simp [cyCost, n, Fin.sum_univ_five]
    omega
  have h := (⟨B, hrep.1⟩ : ∃ B : Board 4 (fun p => ∑ j : Fin 5, cyMat p j * n j)
      (∑ j : Fin 5, cyCost j * n j), B.Resolves)
  rw [ha, hq'] at h
  exact h

private theorem seed_pal_exists {a q : ℕ} (B : Board 4 (diagDims a) q) (hres : B.Resolves) :
    ∃ B' : Board 4 ![a, a, a, a] q, B'.Resolves := by
  have ha : diagDims a = ![a, a, a, a] := by
    funext p
    fin_cases p <;> rfl
  have h : ∃ B' : Board 4 (diagDims a) q, B'.Resolves := ⟨B, hres⟩
  rw [ha] at h
  exact h

private theorem palette_valid (cc : CoreContract) (pal : Palette) (hmem : pal ∈ finitePalettes) :
    let (c0, c1, c2, c3, q) := pal
    1 ≤ c0 ∧ 1 ≤ c1 ∧ 1 ≤ c2 ∧ 1 ≤ c3 ∧ 1 ≤ q ∧
      ∃ B : Board 4 ![c0, c1, c2, c3] q, B.Resolves := by
  simp only [finitePalettes, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by decide, by decide, by decide, by decide, by decide,
      trans_pal_exists cc 3 0 0 0 (by decide) 12 6 6 6 12 rfl rfl rfl rfl rfl⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide,
      trans_pal_exists cc 3 0 1 1 (by decide) 18 15 14 11 24 rfl rfl rfl rfl rfl⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide,
      trans_pal_exists cc 2 0 0 0 (by decide) 8 4 4 4 8 rfl rfl rfl rfl rfl⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide,
      trans_pal_exists cc 3 1 0 0 (by decide) 15 12 9 8 18 rfl rfl rfl rfl rfl⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide,
      cyc_pal_exists cc 3 0 1 1 1 (by decide) 21 17 17 17 30 rfl rfl rfl rfl rfl⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide,
      trans_pal_exists cc 2 1 0 0 (by decide) 11 10 7 6 14 rfl rfl rfl rfl rfl⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide,
      seed_pal_exists boardX2 boardX2_ok.2.1⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide,
      trans_pal_exists cc 4 0 1 1 (by decide) 22 17 16 13 28 rfl rfl rfl rfl rfl⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide,
      seed_pal_exists boardX12 boardX12_ok.2.1⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide,
      trans_pal_exists cc 5 0 0 0 (by decide) 20 10 10 10 20 rfl rfl rfl rfl rfl⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide,
      trans_pal_exists cc 2 0 2 2 (by decide) 20 22 20 14 32 rfl rfl rfl rfl rfl⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide,
      seed_pal_exists boardX14 boardX14_ok.2.1⟩

private theorem d4_le_of_checkTuple (cc : CoreContract) {s u v A : ℕ}
    (hs : 1 ≤ s) (hu : 1 ≤ u) (hv : 1 ≤ v) (hA : 1 ≤ A)
    (hchk : checkTuple s u v A = true) :
    (D4 s u v A : ℝ) - Phi4 s u v A ≤ 383 / 64 := by
  unfold checkTuple at hchk
  obtain ⟨pal, hmem, hle⟩ := List.any_eq_true.mp hchk
  rcases pal with ⟨c0, c1, c2, c3, q⟩
  obtain ⟨hc0, hc1, hc2, hc3, hq, hB⟩ := palette_valid cc (c0, c1, c2, c3, q) hmem
  have hrev : ![s, u, v, A] ∘ revPerm = ![A, v, u, s] := by
    funext p
    fin_cases p <;> simp [revPerm]
  have hd_eq : D4 s u v A = D 4 ![A, v, u, s] := by
    unfold D4
    rw [← hrev, D_comp_perm]
  have hch := cc.change_alphabets (d := 4)
    (c := ![c0, c1, c2, c3]) (a := ![A, v, u, s])
    (fun p => by fin_cases p <;> assumption)
    (fun p => by fin_cases p <;> assumption) hB
  have hq0 : (if q = 0 then 1 else 0) = 0 := by simp [show q ≠ 0 by omega]
  have hsum : (∑ p : Fin 4, guardCost (![c0, c1, c2, c3] p) (![A, v, u, s] p)) =
      guardCost c0 A + guardCost c1 v + guardCost c2 u + guardCost c3 s := by
    simp [Fin.sum_univ_four]
  have hd_le : D4 s u v A ≤ paletteCost (c0, c1, c2, c3, q) s u v A := by
    rw [hd_eq]
    simp only [paletteCost]
    rw [hq0, add_zero, hsum] at hch
    omega
  have hnat : 94848 * paletteCost (c0, c1, c2, c3, q) s u v A ≤
      64 * phi4Scaled s u v A + 383 * 1482 := Nat.le_of_ble_eq_true hle
  have hreal_d : (D4 s u v A : ℝ) ≤ (paletteCost (c0, c1, c2, c3, q) s u v A : ℝ) :=
    Nat.cast_le.mpr hd_le
  have hreal_n : (94848 : ℝ) * (paletteCost (c0, c1, c2, c3, q) s u v A : ℝ) ≤
      64 * (phi4Scaled s u v A : ℝ) + 383 * 1482 := by exact_mod_cast hnat
  rw [phi4Scaled_eq] at hreal_n
  linarith

theorem d4_upper_finite_trans (cc : CoreContract) (s u v A : ℕ)
    (hs : 1 ≤ s) (hsu : s ≤ u) (huv : u ≤ v) (hvA : v ≤ A) (hA2 : 2 ≤ A) (hA12 : A ≤ 12) :
    (D4 s u v A : ℝ) - Phi4 s u v A ≤ 383 / 64 := by
  have h1 := List.all_eq_true.mp finiteTrans_ok A (List.mem_range.mpr (by omega))
  have hA' : ¬ A < 2 := by omega
  simp only [hA', ite_false] at h1
  have h2 := List.all_eq_true.mp h1 v (List.mem_range.mpr (by omega))
  have hv' : ¬ v < 1 := by omega
  simp only [hv', ite_false] at h2
  have h3 := List.all_eq_true.mp h2 u (List.mem_range.mpr (by omega))
  have hu' : ¬ u < 1 := by omega
  simp only [hu', ite_false] at h3
  have h4 := List.all_eq_true.mp h3 s (List.mem_range.mpr (by omega))
  have hs' : ¬ s < 1 := by omega
  simp only [hs', ite_false] at h4
  exact d4_le_of_checkTuple cc hs (by omega) (by omega) (by omega) h4

theorem d4_upper_finite_cyclic (cc : CoreContract) (s u v A : ℕ)
    (hs : 2 ≤ s) (hsu : s ≤ u) (huv : u ≤ v) (hvA : v ≤ A) (hA20 : A ≤ 20)
    (hc1 : A + u < 3 * s) (hc2 : A + v < 3 * u) :
    (D4 s u v A : ℝ) - Phi4 s u v A ≤ 383 / 64 := by
  have h1 := List.all_eq_true.mp finiteCyclic_ok A (List.mem_range.mpr (by omega))
  have hA' : ¬ A < 2 := by omega
  simp only [hA', ite_false] at h1
  have h2 := List.all_eq_true.mp h1 v (List.mem_range.mpr (by omega))
  have hv' : ¬ v < 2 := by omega
  simp only [hv', ite_false] at h2
  have h3 := List.all_eq_true.mp h2 u (List.mem_range.mpr (by omega))
  have hu' : (decide (u < 2) || !decide (A + v < 3 * u)) = false := by
    simp [show ¬ u < 2 by omega, hc2]
  simp only [hu', Bool.false_eq_true, ite_false] at h3
  have h4 := List.all_eq_true.mp h3 s (List.mem_range.mpr (by omega))
  have hs' : (decide (s < 2) || !decide (A + u < 3 * s)) = false := by
    simp [show ¬ s < 2 by omega, hc1]
  simp only [hs', Bool.false_eq_true, ite_false] at h4
  exact d4_le_of_checkTuple cc (by omega) (by omega) (by omega) (by omega) h4

end Hamming.D4Upper
