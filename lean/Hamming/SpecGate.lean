module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Combinatorics.SimpleGraph.Prod
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Topology.Algebra.Order.Floor

@[expose] public section

/-!
# Spec-Gate for *The metric dimension of Hamming graphs with growing alphabets* (`v1.2.0`)

This module states every main theorem, corollary, and threshold proposition of `v1.2.0`
directly on Mathlib's `SimpleGraph` and `SimpleGraph.dist`, with zero internal proof
dependencies.

It also proves directly in pure Mathlib that:
1. Shortest-path graph distance `(hammingGraph d a).dist x y` equals the Hamming distance
   `hammingDist x y = |{i : Fin d | x i ≠ y i}|`;
2. In four factors, `hammingGraph 4 ![s, u, v, A]` is graph-isomorphic to the iterated
   Mathlib Cartesian (box) product of complete graphs
   `(⊤ : SimpleGraph (Fin s)) □ (⊤ : SimpleGraph (Fin u)) □ (⊤ : SimpleGraph (Fin v)) □ (⊤ : SimpleGraph (Fin A))`.
-/

namespace Hamming.SpecGate

open SimpleGraph Filter Topology

/-! ## Core graph-theoretic definitions -/

/-- Vertices of the `d`-factor Hamming graph `K_{a_0} □ ⋯ □ K_{a_{d-1}}`. -/
abbrev HammingVertex (d : ℕ) (a : Fin d → ℕ) : Type :=
  ∀ i : Fin d, Fin (a i)

/-- Hamming distance between two vertices: the number of coordinates where they differ. -/
def hammingDist {d : ℕ} {a : Fin d → ℕ} (x y : HammingVertex d a) : ℕ :=
  (Finset.univ.filter (fun i : Fin d => x i ≠ y i)).card

/-- The Hamming graph `K_{a_0} □ ⋯ □ K_{a_{d-1}}`: two vertices are adjacent iff they
differ in exactly one coordinate. -/
def hammingGraph (d : ℕ) (a : Fin d → ℕ) : SimpleGraph (HammingVertex d a) where
  Adj x y := hammingDist x y = 1
  symm := ⟨fun _ _ h => by simpa [hammingDist, ne_comm] using h⟩
  loopless := ⟨fun x h => by simp [hammingDist] at h⟩

/-- A finite vertex subset `Q` of a simple graph `G` is *resolving* if the vector of
shortest-path graph distances `(G.dist x r)_{r ∈ Q}` distinguishes all vertices `x`. -/
def IsResolvingSet {V : Type*} (G : SimpleGraph V) (Q : Finset V) : Prop :=
  ∀ x y : V, (∀ r ∈ Q, G.dist x r = G.dist y r) → x = y

/-- The metric dimension `β(G)` of a finite simple graph `G`: the minimum cardinality
of a resolving set. -/
noncomputable def metricDim {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | ∃ Q : Finset V, Q.card = k ∧ IsResolvingSet G Q}

/-- Metric dimension `D_d(a_0, …, a_{d-1}) = dim(K_{a_0} □ ⋯ □ K_{a_{d-1}})`. -/
noncomputable def D (d : ℕ) (a : Fin d → ℕ) : ℕ :=
  metricDim (hammingGraph d a)

/-- Four-factor metric dimension `D_4(s, u, v, A)`. -/
noncomputable def D4 (s u v A : ℕ) : ℕ :=
  D 4 ![s, u, v, A]

/-- Diagonal Hamming graph metric dimension `dim H(d, a) = D_d(a, …, a)`. -/
noncomputable def Hdim (d a : ℕ) : ℕ :=
  D d (fun _ => a)

/-! ## Equivalence of graph distance with Hamming distance & box product -/

theorem hammingDist_self {d : ℕ} {a : Fin d → ℕ} (x : HammingVertex d a) :
    hammingDist x x = 0 := by
  simp [hammingDist]

theorem hammingDist_comm {d : ℕ} {a : Fin d → ℕ} (x y : HammingVertex d a) :
    hammingDist x y = hammingDist y x := by
  simp [hammingDist, ne_comm]

theorem hammingDist_eq_zero_iff {d : ℕ} {a : Fin d → ℕ} {x y : HammingVertex d a} :
    hammingDist x y = 0 ↔ x = y := by
  simp only [hammingDist, Finset.card_eq_zero, Finset.filter_eq_empty_iff,
    Finset.mem_univ, true_implies, not_not, funext_iff]

private theorem hammingDist_triangle {d : ℕ} {a : Fin d → ℕ}
    (x y z : HammingVertex d a) :
    hammingDist x z ≤ hammingDist x y + hammingDist y z := by
  classical
  have hsub :
      Finset.univ.filter (fun i : Fin d => x i ≠ z i) ⊆
        Finset.univ.filter (fun i : Fin d => x i ≠ y i) ∪
          Finset.univ.filter (fun i : Fin d => y i ≠ z i) := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hi ⊢
    by_cases hxy : x i = y i
    · exact Or.inr (hxy ▸ hi)
    · exact Or.inl hxy
  exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)

private theorem hammingDist_le_walk_length {d : ℕ} {a : Fin d → ℕ}
    {x y : HammingVertex d a} (w : (hammingGraph d a).Walk x y) :
    hammingDist x y ≤ w.length := by
  induction w with
  | nil => simp [hammingDist_self]
  | @cons u v z huv w ih =>
    have hstep : hammingDist u v = 1 := huv
    have htri := hammingDist_triangle u v z
    simp only [SimpleGraph.Walk.length_cons]
    omega

private theorem exists_walk_length_eq_hammingDist {d : ℕ} {a : Fin d → ℕ} :
    ∀ n : ℕ, ∀ x y : HammingVertex d a, hammingDist x y = n →
      ∃ w : (hammingGraph d a).Walk x y, w.length = n := by
  intro n
  induction n with
  | zero =>
    intro x y h
    have hxy : x = y := hammingDist_eq_zero_iff.mp h
    subst hxy
    exact ⟨.nil, rfl⟩
  | succ k ih =>
    intro x y h
    classical
    have hne : (Finset.univ.filter (fun i : Fin d => x i ≠ y i)).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      simp [hammingDist, hemp] at h
    obtain ⟨i₀, hi₀⟩ := hne
    have hxi₀ : x i₀ ≠ y i₀ := (Finset.mem_filter.mp hi₀).2
    let x' : HammingVertex d a := Function.update x i₀ (y i₀)
    have hadj : (hammingGraph d a).Adj x x' := by
      change hammingDist x x' = 1
      have hset : Finset.univ.filter (fun i : Fin d => x i ≠ x' i) = {i₀} := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, x']
        by_cases hi : i = i₀
        · subst hi; simp [hxi₀]
        · simp [hi]
      simp [hammingDist, hset]
    have hfilt :
        Finset.univ.filter (fun i : Fin d => x' i ≠ y i) =
          (Finset.univ.filter (fun i : Fin d => x i ≠ y i)).erase i₀ := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, x']
      by_cases hi : i = i₀
      · subst hi; simp
      · simp [hi]
    have hdist' : hammingDist x' y = k := by
      unfold hammingDist at h ⊢
      rw [hfilt, Finset.card_erase_of_mem hi₀]
      omega
    obtain ⟨w, hw⟩ := ih x' y hdist'
    exact ⟨.cons hadj w, by simp [hw]⟩

theorem hammingGraph_reachable (d : ℕ) (a : Fin d → ℕ) (x y : HammingVertex d a) :
    (hammingGraph d a).Reachable x y := by
  obtain ⟨w, _⟩ := exists_walk_length_eq_hammingDist (hammingDist x y) x y rfl
  exact ⟨w⟩

/-- Shortest-path graph distance in `hammingGraph d a` equals Hamming distance. -/
theorem hammingGraph_dist_eq (d : ℕ) (a : Fin d → ℕ) (x y : HammingVertex d a) :
    (hammingGraph d a).dist x y = hammingDist x y := by
  apply le_antisymm
  · obtain ⟨w, hw⟩ := exists_walk_length_eq_hammingDist (hammingDist x y) x y rfl
    exact hw ▸ SimpleGraph.dist_le w
  · obtain ⟨w, hw⟩ := (hammingGraph_reachable d a x y).exists_walk_length_eq_dist
    exact hw ▸ hammingDist_le_walk_length w

/-- Graph isomorphisms preserve resolving sets. -/
theorem IsResolvingSet.map_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (iso : G ≃g H) {Q : Finset V} (hQ : IsResolvingSet G Q) :
    IsResolvingSet H (Q.map iso.toEquiv.toEmbedding) := by
  intro x y hxy
  have hdist : ∀ a b : V, H.dist (iso a) (iso b) = G.dist a b := by
    intro a b
    have hed : H.edist (iso a) (iso b) = G.edist a b := by
      apply le_antisymm
      · rw [SimpleGraph.edist_eq_sInf, SimpleGraph.edist_eq_sInf]
        refine le_sInf ?_
        rintro _ ⟨w, rfl⟩
        exact sInf_le ⟨w.map iso.toHom, by simp⟩
      · rw [SimpleGraph.edist_eq_sInf, SimpleGraph.edist_eq_sInf]
        refine le_sInf ?_
        rintro _ ⟨w, rfl⟩
        exact sInf_le ⟨(w.map iso.symm.toHom).copy (iso.symm_apply_apply a) (iso.symm_apply_apply b),
          by simp⟩
    simp [SimpleGraph.dist, hed]
  have hpre : iso.symm x = iso.symm y := by
    apply hQ
    intro r hr
    have hrm : iso r ∈ Q.map iso.toEquiv.toEmbedding :=
      Finset.mem_map.mpr ⟨r, hr, rfl⟩
    have h := hxy (iso r) hrm
    rw [← hdist (iso.symm x) r, ← hdist (iso.symm y) r,
      iso.apply_symm_apply, iso.apply_symm_apply]
    exact h
  exact iso.symm.injective hpre

/-- Graph isomorphisms preserve metric dimension. -/
theorem metricDim_congr {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (iso : G ≃g H) :
    metricDim G = metricDim H := by
  have hset :
      {k : ℕ | ∃ Q : Finset V, Q.card = k ∧ IsResolvingSet G Q} =
        {k : ℕ | ∃ Q : Finset W, Q.card = k ∧ IsResolvingSet H Q} := by
    ext k
    constructor
    · rintro ⟨Q, hcard, hres⟩
      exact ⟨Q.map iso.toEquiv.toEmbedding, by simpa using hcard, hres.map_iso iso⟩
    · rintro ⟨Q, hcard, hres⟩
      exact ⟨Q.map iso.symm.toEquiv.toEmbedding, by simpa using hcard, hres.map_iso iso.symm⟩
  simp [metricDim, hset]

/-- The 4-factor Hamming graph `hammingGraph 4 ![s, u, v, A]` is isomorphic to the
iterated Mathlib box product `K_s □ K_u □ K_v □ K_A`. -/
def hammingGraph4_boxProd_iso (s u v A : ℕ) :
    hammingGraph 4 ![s, u, v, A] ≃g
      ((((⊤ : SimpleGraph (Fin s)) □ (⊤ : SimpleGraph (Fin u))) □
        (⊤ : SimpleGraph (Fin v))) □ (⊤ : SimpleGraph (Fin A))) where
  toFun x := (((⟨(x 0).val, (x 0).isLt⟩, ⟨(x 1).val, (x 1).isLt⟩),
      ⟨(x 2).val, (x 2).isLt⟩), ⟨(x 3).val, (x 3).isLt⟩)
  invFun y i := match i with
    | ⟨0, _⟩ => y.1.1.1
    | ⟨1, _⟩ => y.1.1.2
    | ⟨2, _⟩ => y.1.2
    | ⟨3, _⟩ => y.2
  left_inv x := by
    ext i
    fin_cases i <;> rfl
  right_inv y := by
    rcases y with ⟨⟨⟨a, b⟩, c⟩, d⟩
    rfl
  map_rel_iff' := by
    intro x y
    have hcard :
        hammingDist x y =
          (if (x 0).val = (y 0).val then 0 else 1) +
          (if (x 1).val = (y 1).val then 0 else 1) +
          (if (x 2).val = (y 2).val then 0 else 1) +
          (if (x 3).val = (y 3).val then 0 else 1) := by
      unfold hammingDist
      rw [Finset.card_filter, Fin.sum_univ_four]
      simp only [ne_eq, ite_not, Fin.ext_iff]
    change ((((⊤ : SimpleGraph (Fin s)) □ (⊤ : SimpleGraph (Fin u))) □
        (⊤ : SimpleGraph (Fin v))) □ (⊤ : SimpleGraph (Fin A))).Adj
        (((⟨(x 0).val, (x 0).isLt⟩, ⟨(x 1).val, (x 1).isLt⟩),
          ⟨(x 2).val, (x 2).isLt⟩), ⟨(x 3).val, (x 3).isLt⟩)
        (((⟨(y 0).val, (y 0).isLt⟩, ⟨(y 1).val, (y 1).isLt⟩),
          ⟨(y 2).val, (y 2).isLt⟩), ⟨(y 3).val, (y 3).isLt⟩) ↔
      hammingDist x y = 1
    rw [hcard]
    simp only [SimpleGraph.boxProd_adj, SimpleGraph.top_adj, Prod.mk.injEq, Fin.ext_iff, ne_eq]
    by_cases h0 : (x 0).val = (y 0).val <;> by_cases h1 : (x 1).val = (y 1).val <;>
      by_cases h2 : (x 2).val = (y 2).val <;> by_cases h3 : (x 3).val = (y 3).val <;>
      simp [h0, h1, h2, h3]

/-- `D4 s u v A` equals the metric dimension of the Mathlib box product `K_s □ K_u □ K_v □ K_A`. -/
theorem D4_eq_metricDim_boxProd (s u v A : ℕ) :
    D4 s u v A =
      metricDim ((((⊤ : SimpleGraph (Fin s)) □ (⊤ : SimpleGraph (Fin u))) □
        (⊤ : SimpleGraph (Fin v))) □ (⊤ : SimpleGraph (Fin A))) :=
  metricDim_congr (hammingGraph4_boxProd_iso s u v A)

/-- Every Hamming graph admits a resolving set (`Finset.univ`). -/
theorem hammingGraph_exists_resolving (d : ℕ) (a : Fin d → ℕ) :
    ∃ Q : Finset (HammingVertex d a), IsResolvingSet (hammingGraph d a) Q := by
  refine ⟨Finset.univ, fun x y hxy => ?_⟩
  have h0 := hxy x (Finset.mem_univ x)
  rw [SimpleGraph.dist_self] at h0
  exact ((hammingGraph_reachable d a y x).dist_eq_zero_iff.mp h0.symm).symm

theorem D_le_of_resolving {d : ℕ} {a : Fin d → ℕ}
    {Q : Finset (HammingVertex d a)} (hQ : IsResolvingSet (hammingGraph d a) Q) :
    D d a ≤ Q.card :=
  Nat.sInf_le ⟨Q, rfl, hQ⟩

theorem le_D_of_forall_resolving {d : ℕ} {a : Fin d → ℕ} {k : ℕ}
    (hk : ∀ Q : Finset (HammingVertex d a), IsResolvingSet (hammingGraph d a) Q → k ≤ Q.card) :
    k ≤ D d a := by
  obtain ⟨Q₀, hQ₀⟩ := hammingGraph_exists_resolving d a
  refine le_csInf ⟨Q₀.card, Q₀, rfl, hQ₀⟩ ?_
  rintro m ⟨Q, rfl, hQ⟩
  exact hk Q hQ

theorem exists_resolving_card_eq_D (d : ℕ) (a : Fin d → ℕ) :
    ∃ Q : Finset (HammingVertex d a), Q.card = D d a ∧ IsResolvingSet (hammingGraph d a) Q := by
  obtain ⟨Q₀, hQ₀⟩ := hammingGraph_exists_resolving d a
  have hne : {k : ℕ | ∃ Q : Finset (HammingVertex d a), Q.card = k ∧
      IsResolvingSet (hammingGraph d a) Q}.Nonempty :=
    ⟨Q₀.card, Q₀, rfl, hQ₀⟩
  exact Nat.sInf_mem hne

/-! ## Scaling limits and explicit four-factor piecewise-linear function `Φ₄` -/

/-- `L` is the ray limit `Φ_d(x)` of `D_d(max 1 ⌊t x_0⌋, …, max 1 ⌊t x_{d-1}⌋) / t`
as `t → +∞` over `ℝ`. -/
def HasRayLimit (d : ℕ) (x : Fin d → ℝ) (L : ℝ) : Prop :=
  Tendsto (fun t : ℝ => (D d (fun i => max 1 ⌊t * x i⌋₊) : ℝ) / t) atTop (nhds L)

/-- `L` is the diagonal limit `c_d`: both the real-scaled ray limit `Φ_d(1, …, 1)` and
the sequential limit `lim_{a → ∞} dim H(d, a) / a`. -/
def HasDiagLimit (d : ℕ) (L : ℝ) : Prop :=
  HasRayLimit d (fun _ => 1) L ∧
    Tendsto (fun a : ℕ => (Hdim d a : ℝ) / (a : ℝ)) atTop (nhds L)

/-- The real-scaled ray limit along `(1, …, 1)` implies the sequential diagonal limit. -/
theorem HasRayLimit.to_diagLimit {d : ℕ} {L : ℝ} (h : HasRayLimit d (fun _ => 1) L) :
    HasDiagLimit d L := by
  refine ⟨h, ?_⟩
  have hcomp : Tendsto (fun a : ℕ => (D d (fun _ => max 1 ⌊(a : ℝ) * 1⌋₊) : ℝ) / (a : ℝ))
      atTop (nhds L) :=
    h.comp tendsto_natCast_atTop_atTop
  refine hcomp.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with a ha
  simp [Hdim, max_eq_right ha]

/-- Leading proper-subproduct form `P = max(A, 2(v+A)/3, (u+v+A)/2)`. -/
noncomputable def P4 (u v A : ℝ) : ℝ :=
  max A (max (2 * (v + A) / 3) ((u + v + A) / 2))

/-- Transitive four-factor linear form `L = (4A + 6(s+u+v)) / 13`. -/
noncomputable def L4 (s u v A : ℝ) : ℝ :=
  (4 * A + 6 * (s + u + v)) / 13

/-- Cyclic correction term `m = max(0, min(3s - A - u, 3u - A - v))`. -/
noncomputable def m4 (s u v A : ℝ) : ℝ :=
  max 0 (min (3 * s - A - u) (3 * u - A - v))

/-- Explicit four-factor leading function `Φ₄(s, u, v, A) = max(P, L - 2m/247)`. -/
noncomputable def Phi4 (s u v A : ℝ) : ℝ :=
  max (P4 u v A) (L4 s u v A - 2 * m4 s u v A / 247)

/-! ## Statements of all main theorems of `v1.2.0` -/

/-- **Theorem 1 (Four factors)**:
1. For all `0 ≤ s ≤ u ≤ v ≤ A`, the ray limit `Φ₄(s, u, v, A)` exists and equals `Phi4 s u v A`.
2. For all integers `1 ≤ s ≤ u ≤ v ≤ A`, `-40/13 ≤ D_4(s,u,v,A) - Φ₄(s,u,v,A) ≤ 383/64`.
3. On the diagonal, `c_4 = 32/19`.
4. For all integers `a ≥ 1`, `-151/57 ≤ D_4(a,a,a,a) - 32a/19 ≤ 20/19`.
5. For all integers `a ≥ 1` with `a % 19 ≠ 16`, `D_4(a,a,a,a) ≤ ⌈32a/19⌉` (and `D_4(19k,…) ≤ 32k`). -/
def Theorem1_FourFactorsStmt : Prop :=
  (∀ s u v A : ℝ, 0 ≤ s → s ≤ u → u ≤ v → v ≤ A →
      HasRayLimit 4 ![s, u, v, A] (Phi4 s u v A)) ∧
  (∀ s u v A : ℕ, 1 ≤ s → s ≤ u → u ≤ v → v ≤ A →
      -(40 : ℝ) / 13 ≤ (D4 s u v A : ℝ) - Phi4 s u v A ∧
      (D4 s u v A : ℝ) - Phi4 s u v A ≤ 383 / 64) ∧
  HasDiagLimit 4 (32 / 19) ∧
  (∀ a : ℕ, 1 ≤ a →
      -(151 : ℝ) / 57 ≤ (Hdim 4 a : ℝ) - 32 * (a : ℝ) / 19 ∧
      (Hdim 4 a : ℝ) - 32 * (a : ℝ) / 19 ≤ 20 / 19) ∧
  (∀ a : ℕ, 1 ≤ a → a % 19 ≠ 16 →
      Hdim 4 a ≤ ⌈(32 * (a : ℝ)) / 19⌉₊) ∧
  (∀ k : ℕ, 1 ≤ k → Hdim 4 (19 * k) ≤ 32 * k)

/-- **Theorem 2 (The diagonal in arbitrary dimension)**:
For every fixed `d ≥ 2`, the diagonal limit `c_d` exists and `c_d < 2`, and as `d → ∞`,
`log(1 / (2 - c_d)) = Θ(d log d)`. -/
def Theorem2_HighDimGapStmt : Prop :=
  ∃ c : ℕ → ℝ,
    (∀ d : ℕ, 2 ≤ d → HasDiagLimit d (c d) ∧ c d < 2) ∧
    (∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∃ D₀ : ℕ, ∀ d : ℕ, D₀ ≤ d →
      C₁ * ((d : ℝ) * Real.log (d : ℝ)) ≤ Real.log (1 / (2 - c d)) ∧
      Real.log (1 / (2 - c d)) ≤ C₂ * ((d : ℝ) * Real.log (d : ℝ)))

/-- **Theorem 3 (Five factors)**:
The five-factor diagonal limit `c_5` exists and satisfies `126/71 ≤ c_5 ≤ 228/125`. -/
def Theorem3_FiveFactorsStmt : Prop :=
  ∃ c5 : ℝ, HasDiagLimit 5 c5 ∧ (126 : ℝ) / 71 ≤ c5 ∧ c5 ≤ 228 / 125

/-- **Corollary 1.1 (Unequal slices and nonconvexity)**:
Explicit formulas for `Φ₄(s,A,A,A)`, `Φ₄(s,s,A,A)`, `Φ₄(b,b,b,A) = max(A, (6A+26b)/19)`,
and nonconvexity witnessed at `s = 2A/3` (`Φ₄(8,12,12,12) - (Φ₄(7,12,12,12) + Φ₄(9,12,12,12))/2 = 3/247`). -/
def Cor1_SlicesNonconvexStmt : Prop :=
  (∀ s A : ℝ, 0 ≤ s → s ≤ A →
      Phi4 s A A A =
        if s ≤ 7 * A / 12 then 3 * A / 2
        else if s ≤ 2 * A / 3 then (16 * A + 6 * s) / 13
        else (308 * A + 108 * s) / 247) ∧
  (∀ s A : ℝ, 0 ≤ s → s ≤ A →
      Phi4 s s A A =
        if s ≤ 11 * A / 18 then 4 * A / 3
        else if s ≤ 2 * A / 3 then (10 * A + 12 * s) / 13
        else (194 * A + 222 * s) / 247) ∧
  (∀ b A : ℝ, 0 ≤ b → b ≤ A →
      Phi4 b b b A = max A ((6 * A + 26 * b) / 19)) ∧
  (Phi4 8 12 12 12 - (Phi4 7 12 12 12 + Phi4 9 12 12 12) / 2 = 3 / 247)

/-- **Corollary 6.1 & finite `(b,b,b,A)` strict-excess threshold**:
Exact characterization of the proper-subproduct equality locus `Φ₄ = P`, together with
strict excess over `⌊(A + 2b)/2⌋` on `(b,b,b,A)` whenever `2b - A = 15` or `2b - A ≥ 17`. -/
def Cor6_LocusAndSliceStmt : Prop :=
  (∀ s u v A : ℝ, 0 ≤ s → s ≤ u → u ≤ v → v ≤ A →
      (P4 u v A = A → Phi4 s u v A = P4 u v A) ∧
      (P4 u v A = 2 * (A + v) / 3 → (Phi4 s u v A = P4 u v A ↔ s + u ≤ (2 * P4 u v A + A) / 3)) ∧
      (P4 u v A = (A + v + u) / 2 → (Phi4 s u v A = P4 u v A ↔ 6 * s ≤ P4 u v A + 2 * A))) ∧
  (∀ b A : ℕ, 2 ≤ b → b ≤ A → A < 2 * b →
      (2 * b - A = 15 ∨ 17 ≤ 2 * b - A) → (A + 2 * b) / 2 < D4 b b b A)

/-- **Proposition 6.2 (Dominant factor & sharpness)**:
For all `1 ≤ s ≤ u ≤ v ≤ A`, `A ≥ 2v + 1` implies `D_4(s, u, v, A) = A - 1`.
Moreover `D_4(3, 3, 3, 6) = 6`, so the additive constant `+1` is best possible. -/
def Prop6_DominantFactorStmt : Prop :=
  (∀ s u v A : ℕ, 1 ≤ s → s ≤ u → u ≤ v → 2 * v + 1 ≤ A → D4 s u v A = A - 1) ∧
  D4 3 3 3 6 = 6 ∧
  (∀ C : ℤ,
    (∀ s u v A : ℕ, 1 ≤ s → s ≤ u → u ≤ v → 2 * (v : ℤ) + C ≤ (A : ℤ) → D4 s u v A = A - 1) →
    1 ≤ C)

/-- **Proposition 9.1 (Failure of monotonicity)**:
Increasing one factor can decrease the metric dimension: `D_4(2, 2, 2, 3) = 3 < 4 = D_4(2, 2, 2, 2)`. -/
def Prop9_NonMonotoneStmt : Prop :=
  D4 2 2 2 3 = 3 ∧ D4 2 2 2 2 = 4

/-- Complete conjunction of all main theorems, corollaries, and thresholds of `v1.2.0`. -/
def AllMainTheoremsStmt : Prop :=
  Theorem1_FourFactorsStmt ∧
  Theorem2_HighDimGapStmt ∧
  Theorem3_FiveFactorsStmt ∧
  Cor1_SlicesNonconvexStmt ∧
  Cor6_LocusAndSliceStmt ∧
  Prop6_DominantFactorStmt ∧
  Prop9_NonMonotoneStmt

end Hamming.SpecGate
