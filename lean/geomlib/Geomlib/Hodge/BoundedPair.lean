/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Hodge.L2Cohomology
import Geomlib.Operators.Exhaustion

/-!
# Contractions of the complex of `L²` forms onto a finite-dimensional cohomology

Let `O` be an open set in a manifold on which the `L²` cohomology has finite dimension in every
degree. Then the exact forms are closed subspaces, and there is a contraction of the complex of the
`L²` forms onto the harmonic forms, with maps which are bounded in `L²`. The boundary of `O` does
not matter, and the metric need not be complete.

For a pair `O ⊆ O'` of such sets, where a form on `O'` is restricted to `O`, there is a contraction
onto a finite-dimensional space of closed forms on `O` whose classes are the image of the
cohomology of `O'` in the cohomology of `O`. So the classes on `O` which do not extend to `O'` do
not occur.

## Main results

* `LpForm.isClosed_l2Exact_of_finiteDimensional`: finite dimension implies that the exact forms are
  closed.
* `LpForm.exists_isHomotopy_of_finiteDimensional`: the contraction for one set.
* `LpForm.exists_contraction_pair`: the contraction for a pair.
-/

open Set Filter MeasureTheory Module Bundle
open scoped Manifold Topology ENNReal NNReal InnerProductSpace

local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [MeasurableSpace M] [BorelSpace M]
  [IsManifold I ∞ M] [BoundarylessManifold I M] [SecondCountableTopology M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  {𝕜 : Type*} [RCLike 𝕜] [InnerProductSpace 𝕜 F] [IsScalarTower ℝ 𝕜 F] {μ : Measure M}
  {O O' : Set M}

namespace LpForm

/-- If the `L²` cohomology in degree `n` has finite dimension, then the exact forms of degree `n`
are a closed subspace of `L²`. -/
theorem isClosed_l2Exact_of_finiteDimensional (hμ : IsLocallyHaarOn I O μ) :
    ∀ n, FiniteDimensional 𝕜 (L2Cohomology I F μ O 𝕜 n) →
      IsClosed (l2Exact I F μ O 𝕜 n : Set (LpForm I F n 2 μ))
  | 0, _ => isClosed_singleton
  | n + 1, h => by
    have h1 : (extDeriv I F (n + 1) 2 μ O 𝕜).ker.CountableMod
        (extDeriv I F n 2 μ O 𝕜).toFun.range := by
      rw [← l2Closed_eq_ker hμ, ← l2Exact_succ_eq_range hμ,
        Submodule.countableMod_iff_rank_quotient]
      exact (Module.rank_lt_aleph0 𝕜 _).le
    rw [l2Exact_succ_eq_range hμ]
    exact LinearPMap.isClosed_range_of_countableMod (isClosed_extDeriv hμ) (isClosed_extDeriv hμ)
      (extDeriv_mem_ker_extDeriv hμ) h1

variable [T2Space M]

/-- If the exact forms are closed, then a closed form differs from its harmonic part by an exact
form. -/
theorem sub_starProjection_mem_l2Exact (hμ : IsLocallyHaarOn I O μ) {n : ℕ}
    [(harmonic I F μ O 𝕜 n).HasOrthogonalProjection]
    (h : IsClosed (l2Exact I F μ O 𝕜 n : Set (LpForm I F n 2 μ))) {u : LpForm I F n 2 μ}
    (hu : u ∈ l2Closed I F μ O 𝕜 n) :
    u - (harmonic I F μ O 𝕜 n).starProjection u ∈ l2Exact I F μ O 𝕜 n := by
  rw [← harmonic_sup_l2Exact hμ, h.submodule_topologicalClosure_eq] at hu
  obtain ⟨a, ha, e, he, rfl⟩ := Submodule.mem_sup.1 hu
  rw [map_add, Submodule.starProjection_eq_self_iff.2 ha,
    (harmonic I F μ O 𝕜 n).starProjection_apply_eq_zero_iff.2
      (Submodule.isOrtho_iff_le.1 (isOrtho_harmonic_l2Exact hμ n).symm he), add_zero,
    add_sub_cancel_left]
  exact he

/-- **Finite-dimensional cohomology gives a contraction that is bounded in `L²`**, onto the harmonic
forms: `u - h u = d (T u) + T (d u)` with the orthogonal projection `h`. The numbers `a n` are the
constants for primitives. The hypothesis holds on compact manifolds, see
`LpForm.finiteDimensional_l2Cohomology`. -/
theorem exists_isHomotopy_of_finiteDimensional (hμ : IsLocallyHaarOn I O μ)
    (h : ∀ n, FiniteDimensional 𝕜 (L2Cohomology I F μ O 𝕜 n)) :
    ∃ (_ : ∀ n, FiniteDimensional 𝕜 (harmonic I F μ O 𝕜 n)) (a : ℕ → ℝ)
      (T : ∀ n, LpForm I F (n + 1) 2 μ →L[𝕜] LpForm I F n 2 μ), (∀ n, ‖T n‖ ≤ a n) ∧
      IsHomotopy (fun n => weakGraph I F n 2 μ O 𝕜) (fun n => weakGraph I F n 2 μ O 𝕜) T
        fun n => ContinuousLinearMap.id 𝕜 _ - (harmonic I F μ O 𝕜 n).starProjection := by
  have h1 (n : ℕ) := isClosed_l2Exact_of_finiteDimensional hμ n (h n)
  have h2 (n : ℕ) : FiniteDimensional 𝕜 (harmonic I F μ O 𝕜 n) :=
    (harmonicEquivL2 F n 𝕜 hμ (h1 n)).symm.finiteDimensional
  choose a ha ha' using fun n => exists_primitive_of_isClosed_l2Exact hμ (h1 (n + 1))
  obtain ⟨T, hT, -, -, hT'⟩ := exists_isHomotopy_harmonic (𝕜 := 𝕜) hμ ha ha'
  exact ⟨h2, a, T, hT, hT'⟩

/-- **The contraction for a pair** `O ⊆ O'` of open sets on which the `L²` cohomology has finite
dimension. The forms on `O'` are restricted to `O`, and `u - P u = d (T u) + T (d u)` on `O`, with
maps that are bounded in `L²`. The values of `P` are in a finite-dimensional space `V n` of closed
forms on `O`. No form in `V n` except zero is exact, and the classes of the forms in `V n` are the
classes of the closed forms on `O'`. -/
theorem exists_contraction_pair (hO : IsLocallyHaarOn I O (μ.restrict O))
    (hO' : IsLocallyHaarOn I O' (μ.restrict O')) (hOO' : O ⊆ O')
    (h : ∀ n, FiniteDimensional 𝕜 (L2Cohomology I F (μ.restrict O) O 𝕜 n))
    (h' : ∀ n, FiniteDimensional 𝕜 (L2Cohomology I F (μ.restrict O') O' 𝕜 n)) :
    ∃ (V : ∀ n, Submodule 𝕜 (LpForm I F n 2 (μ.restrict O)))
      (P : ∀ n, LpForm I F n 2 (μ.restrict O') →L[𝕜] LpForm I F n 2 (μ.restrict O))
      (T : ∀ n, LpForm I F (n + 1) 2 (μ.restrict O') →L[𝕜] LpForm I F n 2 (μ.restrict O)),
      (∀ n, FiniteDimensional 𝕜 (V n)) ∧ (∀ n, V n ≤ l2Closed I F (μ.restrict O) O 𝕜 n) ∧
      (∀ n, V n ⊓ l2Exact I F (μ.restrict O) O 𝕜 n = ⊥) ∧
      (∀ n, V n ⊔ l2Exact I F (μ.restrict O) O 𝕜 n =
        (l2Closed I F (μ.restrict O') O' 𝕜 n).map
          (ofMeasureLE 𝕜 (Measure.restrict_mono hOO' le_rfl)).toLinearMap ⊔
            l2Exact I F (μ.restrict O) O 𝕜 n) ∧
      (∀ n u, P n u ∈ V n) ∧
      IsHomotopy (fun n => weakGraph I F n 2 (μ.restrict O') O' 𝕜)
        (fun n => weakGraph I F n 2 (μ.restrict O) O 𝕜) T
        fun n => ofMeasureLE 𝕜 (Measure.restrict_mono hOO' le_rfl) - P n := by
  obtain ⟨hf, -, T, -, hT⟩ := exists_isHomotopy_of_finiteDimensional hO h
  obtain ⟨hf', -, T', -, hT'⟩ := exists_isHomotopy_of_finiteDimensional hO' h'
  -- the restriction, the projection to the harmonic forms on `O`, and the space `V`
  let r (n : ℕ) : LpForm I F n 2 (μ.restrict O') →L[𝕜] LpForm I F n 2 (μ.restrict O) :=
    ofMeasureLE 𝕜 (Measure.restrict_mono hOO' le_rfl)
  let p (n : ℕ) := (harmonic I F (μ.restrict O) O 𝕜 n).starProjection
  let V (n : ℕ) : Submodule 𝕜 (LpForm I F n 2 (μ.restrict O)) :=
    (l2Closed I F (μ.restrict O') O' 𝕜 n).map (p n ∘L r n).toLinearMap
  have hr (n : ℕ) (u) (hu : u ∈ weakGraph I F n 2 (μ.restrict O') O' 𝕜) :
      (r n u.1, r (n + 1) u.2) ∈ weakGraph I F n 2 (μ.restrict O) O 𝕜 :=
    ofMeasureLE_mem_weakGraph hO' hO hOO' _ hu
  have hrc (n : ℕ) (u) (hu : u ∈ l2Closed I F (μ.restrict O') O' 𝕜 n) :
      r n u ∈ l2Closed I F (μ.restrict O) O 𝕜 n := by
    rw [l2Closed, Submodule.mem_relKer_iff] at hu ⊢
    simpa using hr n _ hu
  have hp (n : ℕ) (u) : p n u ∈ harmonic I F (μ.restrict O) O 𝕜 n :=
    Submodule.starProjection_apply_mem _ u
  have hpr (n : ℕ) (u) (hu : u ∈ l2Closed I F (μ.restrict O') O' 𝕜 n) :
      r n u - p n (r n u) ∈ l2Exact I F (μ.restrict O) O 𝕜 n :=
    sub_starProjection_mem_l2Exact hO (isClosed_l2Exact_of_finiteDimensional hO n (h n))
      (hrc n u hu)
  have hV (n : ℕ) : V n ≤ harmonic I F (μ.restrict O) O 𝕜 n := by
    rintro _ ⟨u, -, rfl⟩
    exact hp n _
  have hVf (n : ℕ) : FiniteDimensional 𝕜 (V n) := Submodule.finiteDimensional_of_le (hV n)
  -- the projection to the part of the harmonic forms which does not extend to `O'`
  let q (n : ℕ) := p n - (V n).starProjection
  have hq (n : ℕ) (u) (hu : u ∈ l2Closed I F (μ.restrict O') O' 𝕜 n) : q n (r n u) = 0 := by
    have h1 : p n (r n u) ∈ V n := ⟨u, hu, rfl⟩
    have h2 : (V n).starProjection (r n u - p n (r n u)) = 0 := by
      refine (V n).starProjection_apply_eq_zero_iff.2 (Submodule.orthogonal_le (hV n) ?_)
      exact Submodule.sub_starProjection_mem_orthogonal _
    rw [map_sub, Submodule.starProjection_eq_self_iff.2 h1, sub_eq_zero] at h2
    change p n (r n u) - (V n).starProjection (r n u) = 0
    rw [h2, sub_self]
  have hqh (n : ℕ) (u) : q n u ∈ harmonic I F (μ.restrict O) O 𝕜 n :=
    sub_mem (hp n u) (hV n (Submodule.starProjection_apply_mem _ u))
  let p' (n : ℕ) := (harmonic I F (μ.restrict O') O' 𝕜 n).starProjection
  have hh' (n : ℕ) (u) : p' n u ∈
      l2Closed I F (μ.restrict O') O' 𝕜 n :=
    ((harmonic_eq_l2Closed_inf hO' n).le (Submodule.starProjection_apply_mem _ u)).1
  refine ⟨V, fun n => (V n).starProjection ∘L r n,
    fun n => T n ∘L r (n + 1) + q n ∘L r n ∘L T' n, hVf, fun n => (hV n).trans
      ((harmonic_eq_l2Closed_inf hO n).le.trans inf_le_left), fun n => ?_, fun n => ?_,
    fun n u => Submodule.starProjection_apply_mem _ _, ⟨fun u hu => ?_, fun n u hu => ?_⟩⟩
  · exact ((isOrtho_harmonic_l2Exact hO n).mono_left (hV n)).disjoint.eq_bot
  · refine le_antisymm (sup_le ?_ le_sup_right) (sup_le ?_ le_sup_right)
    · rintro _ ⟨u, hu, rfl⟩
      refine Submodule.mem_sup.2 ⟨r n u, ⟨u, hu, rfl⟩, _, neg_mem (hpr n u hu), ?_⟩
      change r n u + -(r n u - p n (r n u)) = p n (r n u)
      abel
    · rintro _ ⟨u, hu, rfl⟩
      exact Submodule.mem_sup.2 ⟨p n (r n u), ⟨u, hu, rfl⟩, _, hpr n u hu, add_sub_cancel _ _⟩
  · have h1 := hT.zero _ (hr 0 u hu)
    have h2 := hT'.zero u hu
    have h3 := hq 0 _ (hh' 0 u.1)
    change T 0 (r 1 u.2) + q 0 (r 0 (T' 0 u.2)) = r 0 u.1 - (V 0).starProjection (r 0 u.1)
    rw [h1, h2]
    change r 0 u.1 - p 0 (r 0 u.1) + q 0 (r 0 (u.1 - p' 0 u.1)) = _
    rw [map_sub, map_sub, h3, sub_zero]
    change _ + (p 0 (r 0 u.1) - (V 0).starProjection (r 0 u.1)) = _
    abel
  · have h1 := hT.succ n _ (hr (n + 1) u hu)
    have h2 := hq (n + 1) _ (l2Exact_le_l2Closed hO' (n + 1) ⟨_, hT'.succ n u hu, rfl⟩)
    have h3 := hq (n + 1) _ (hh' (n + 1) u.1)
    have h4 : (q n (r n (T' n u.1)), (0 : LpForm I F (n + 1) 2 (μ.restrict O))) ∈
        weakGraph I F n 2 (μ.restrict O) O 𝕜 := by
      have h5 := ((harmonic_eq_l2Closed_inf hO n).le (hqh n (r n (T' n u.1)))).1
      rwa [SetLike.mem_coe, l2Closed, Submodule.mem_relKer_iff] at h5
    have h5 := add_mem h1 h4
    refine Set.mem_of_eq_of_mem ?_ h5
    refine Prod.ext rfl ?_
    change r (n + 1) u.1 - (V (n + 1)).starProjection (r (n + 1) u.1) -
      (T (n + 1) (r (n + 2) u.2) + q (n + 1) (r (n + 1) (T' (n + 1) u.2))) =
        r (n + 1) u.1 - p (n + 1) (r (n + 1) u.1) - T (n + 1) (r (n + 2) u.2) + 0
    change q (n + 1) (r (n + 1) (u.1 - p' (n + 1) u.1 - T' (n + 1) u.2)) = 0 at h2
    rw [map_sub, map_sub, map_sub, map_sub, h3, sub_zero] at h2
    rw [← sub_eq_zero.1 h2]
    change _ - (_ + (p (n + 1) (r (n + 1) u.1) - (V (n + 1)).starProjection (r (n + 1) u.1))) = _
    abel

end LpForm
