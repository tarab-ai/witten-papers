/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Analysis.GradientKernel
import Geomlib.Manifold.Riemannian.Comparison
import Geomlib.Manifold.Riemannian.CurvatureIdentities

/-!
# The mean of `|∇T|²` round a maximum of `|T|`

On a complete manifold with `Ric ≥ 0` let `T` be a smooth tensor with `-⟪ΔT, T⟫ ≤ G`, whose norm is
maximal at `p`. Green's formula for `|T(p)|² - |T|²` bounds the means of `|∇T|²` over the distance
spheres round `p`.

## Main statements

* `laplaceAt_const_sub_mul`: `Δ(a - c f) = -c Δf`.
* `HasCutLocus.intervalIntegrable_rayMean`: the mean of a continuous function is integrable.
* `HasCutLocus.integral_cube_sub_mul_sqrt_rayMean_le`:
  `∫₀ᵗ (t³ - u³) √(mean of h) ≤ (3/4) t⁴ √C`, if `Δf ≤ C - h`, `f ≥ 0`, `f(p) = 0`.
* `HasCutLocus.integral_cube_sub_mul_sqrt_rayMean_nabla_le`: the same with `h = |∇T|²`.
-/

open MeasureTheory Set Filter Metric Module Bundle CovariantDerivative MetricMeasure
open scoped Manifold Topology ContDiff

noncomputable section

section laplace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]

/-- `Δ(a - c f) = -c Δf`. -/
theorem laplaceAt_const_sub_mul {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (a c : ℝ) (x : M) :
    laplaceAt I (fun y => a - c * f y) x = -c * laplaceAt I f x := by
  have h1 : gradAt I (fun y => a - c * f y) = (-c) • gradAt I f := by
    funext y
    have hd : MDiffAt f y := (hf y).mdifferentiableAt (by simp)
    refine ext_inner_right ℝ fun v => ?_
    have hc : MDiffAt (fun y => c * f y) y := mdifferentiableAt_const.mul hd
    rw [Pi.smul_apply, inner_gradAt, real_inner_smul_left, inner_gradAt,
      mvfderiv_fun_sub mdifferentiableAt_const hc, mvfderiv_const,
      mvfderiv_fun_mul mdifferentiableAt_const hd, mvfderiv_const]
    simp
  have h2 := (leviCivitaConnection I M).isCovariantDerivativeOn (s := univ)
    |>.smul_const (σ := gradAt I f) (x := x) (-c) (mdiffAt_vectorField (contMDiffAt_gradAt (hf x)))
  simp only [laplaceAt, hessAt, h1, h2, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => real_inner_smul_left _ _ _

end laplace

/-- A continuous function on a complete Riemannian manifold is bounded on the balls. -/
theorem exists_forall_abs_le_of_dist_le (n : ℕ) {M : Type*} [MetricSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [RiemannianBundle fun x : M => TangentSpace (𝓡 n) x] [IsRiemannianManifold (𝓡 n) M]
    [CompleteSpace M] (p : M) {f : M → ℝ} (hf : Continuous f) (t : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ x, dist x p ≤ t → |f x| ≤ C := by
  have := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin n)) M
  have := (IsRiemannianManifold.hasIntermediatePoints (𝓡 n) M).properSpace
  obtain ⟨C, hC⟩ := (isCompact_closedBall p t).exists_bound_of_continuousOn hf.continuousOn
  exact ⟨max C 0, le_max_right _ _, fun x hx => (hC x hx).trans (le_max_left _ _)⟩

variable {n : ℕ} {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [RiemannianBundle fun x : M => TangentSpace (𝓡 n) x]
  [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    fun x : M => TangentSpace (𝓡 n) x] [IsRiemannianManifold (𝓡 n) M]
  [MeasurableSpace M] [BorelSpace M] [CompleteSpace M]
  {p : M} {e : TangentSpace (𝓡 n) p → M}
  (ι : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] TangentSpace (𝓡 n) p)

/-- **The mean of a continuous function over the distance spheres** is integrable. -/
theorem HasCutLocus.intervalIntegrable_rayMean (hc : HasCutLocus e) (he : IsExpAt (𝓡 n) p e)
    (hn : 3 ≤ n) (hR : HasRiccati e) (hRic : RicciNonneg (𝓡 n) M) {f : M → ℝ} (hf : Continuous f)
    {t : ℝ} (ht : 0 < t) : IntervalIntegrable (rayMean e ι f) volume 0 t := by
  obtain ⟨C, hC0, hC⟩ := exists_forall_abs_le_of_dist_le n p hf t
  have hn2 : (0 : ℝ) < n - 2 := by
    have : (3 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  -- the mean is bounded
  have h1 : ∀ u ∈ Ioo 0 t, ‖rayMean e ι f u‖ ≤ C := fun u hu => by
    have h2 : ∀ v : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ‖(segmentDomain e).indicator
        (fun w => f (e w) * jacobianAt (𝓡 n) e w) (u • ι v)‖ ≤ C := fun v => by
      have hv : ‖ι v‖ = 1 := by simp
      by_cases hd : u • ι v ∈ segmentDomain e
      · have h3 := hc.indicator_jacobianAt_le_one he hR hRic hv hu.1
        rw [indicator_of_mem hd] at h3
        have h4 : dist (e (u • ι v)) p ≤ t := by
          rw [dist_comm, he.dist_eq hd, norm_smul, hv, mul_one, Real.norm_of_nonneg hu.1.le]
          exact hu.2.le
        rw [indicator_of_mem hd, norm_mul, Real.norm_of_nonneg (jacobianAt_nonneg e _)]
        calc _ ≤ C * 1 := mul_le_mul (hC _ h4) h3 (jacobianAt_nonneg e _) hC0
          _ = C := mul_one C
      · rw [indicator_of_notMem hd, norm_zero]
        exact hC0
    rw [rayMean, average_eq, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 measureReal_nonneg)]
    calc _ ≤ _ := mul_le_mul_of_nonneg_left (norm_integral_le_of_norm_le_const (.of_forall h2))
          (inv_nonneg.2 measureReal_nonneg)
      _ = C * ((volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.real univ *
            ((volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.real univ)⁻¹) := by ring
      _ ≤ C * 1 := mul_le_mul_of_nonneg_left mul_inv_le_one hC0
      _ = C := mul_one C
  -- it is measurable, because its product with the kernel of Green's formula is integrable
  have h3 := (hc.integral_truncGreen_mul ι he hn hR hRic hf ht).1
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le ht.le] at h3 ⊢
  let k : ℝ → ℝ := fun u => (u - u ^ (n - 1) / t ^ (n - 2)) / (n - 2)
  have hk : Continuous k := by fun_prop
  have h4 : ∀ u ∈ Ioo 0 t, k u ≠ 0 := fun u hu => by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
    have h5 : u ^ (m + 1) < t ^ (m + 1) := pow_lt_pow_left₀ hu.2 hu.1.le (by omega)
    have h6 : 0 < t ^ (m + 1) := pow_pos ht _
    refine (div_pos (sub_pos.2 ?_) hn2).ne'
    rw [show m + 3 - 1 = m + 1 + 1 by omega, show m + 3 - 2 = m + 1 by omega, div_lt_iff₀ h6,
      pow_succ, mul_comm]
    exact mul_lt_mul_of_pos_left h5 hu.1
  refine ⟨?_, HasFiniteIntegral.of_bounded (C := C)
    ((ae_restrict_iff' measurableSet_Ioo).2 (.of_forall h1))⟩
  refine (hk.measurable.inv.aestronglyMeasurable.mul h3.aestronglyMeasurable).congr
    ((ae_restrict_iff' measurableSet_Ioo).2 (.of_forall fun u hu => ?_))
  exact inv_mul_cancel_left₀ (h4 u hu) _

/-- **The one-variable form of Green's formula.** If `f ≥ 0` is smooth, `f(p) = 0` and
`Δf ≤ C - h` with a continuous `h ≥ 0`, the square roots of the means of `h` over the distance
spheres round `p` are bounded in the mean by `√C`. -/
theorem HasCutLocus.integral_cube_sub_mul_sqrt_rayMean_le (hc : HasCutLocus e)
    (he : IsExpAt (𝓡 n) p e) (hn : 3 ≤ n) (hR : HasRiccati e) (hRic : RicciNonneg (𝓡 n) M)
    {f h : M → ℝ} {C : ℝ} (hf : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) (h0 : ∀ x, 0 ≤ f x) (hp : f p = 0)
    (hh : Continuous h) (hh0 : ∀ x, 0 ≤ h x) (hC : 0 ≤ C)
    (hL : ∀ x, laplaceAt (𝓡 n) f x ≤ C - h x) {t : ℝ} (ht : 0 < t) :
    ∫ u in (0 : ℝ)..t, (t ^ 3 - u ^ 3) * √(rayMean e ι h u) ≤ 3 / 4 * t ^ 4 * √C :=
  integral_cube_sub_mul_sqrt_le hn ht (rayMean_nonneg ι hh0)
    (hc.intervalIntegrable_rayMean ι he hn hR hRic hh ht) fun _ hs =>
      hc.integral_kernel_mul_rayMean_le ι he hn hR hRic hf h0 hp hh hC hL hs.1

/-- **The mean of `|∇T|²`** round a maximum of `|T|`, if `-⟪ΔT, T⟫ ≤ G`. -/
theorem HasCutLocus.integral_cube_sub_mul_sqrt_rayMean_nabla_le (hc : HasCutLocus e)
    (he : IsExpAt (𝓡 n) p e) (hn : 3 ≤ n) (hR : HasRiccati e) (hRic : RicciNonneg (𝓡 n) M)
    {k : ℕ} {T : ∀ x : M, (Fin k → TangentSpace (𝓡 n) x) → ℝ} (hT : IsSmoothTensor T) {G : ℝ}
    (hmax : ∀ x, tensorInner (𝓡 n) x (T x) (T x) ≤ tensorInner (𝓡 n) p (T p) (T p)) (hG0 : 0 ≤ G)
    (hG : ∀ x, -tensorInner (𝓡 n) x (roughLaplacianAt (𝓡 n) T x) (T x) ≤ G) {t : ℝ}
    (ht : 0 < t) : ∫ u in (0 : ℝ)..t, (t ^ 3 - u ^ 3) * √(rayMean e ι (fun x =>
      tensorInner (𝓡 n) x (nablaAt (𝓡 n) T x) (nablaAt (𝓡 n) T x)) u) ≤
        3 / 4 * t ^ 4 * √G := by
  have hf : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ fun x => tensorInner (𝓡 n) x (T x) (T x) :=
    contMDiffAt_tensorInner hT hT
  refine hc.integral_cube_sub_mul_sqrt_rayMean_le ι he hn hR hRic
    (f := fun x => 1 / 2 * tensorInner (𝓡 n) p (T p) (T p) -
      1 / 2 * tensorInner (𝓡 n) x (T x) (T x))
    (contMDiff_const.sub (contMDiff_const.mul hf)) (fun x => ?_) (sub_self _)
    (ContMDiff.continuous (contMDiffAt_tensorInner hT.nablaAt hT.nablaAt))
    (fun x => tensorInner_self_nonneg _) hG0 (fun x => ?_) ht
  · have := hmax x
    linarith
  · rw [laplaceAt_const_sub_mul hf, laplaceAt_tensorInner hT]
    have := hG x
    linarith

end
