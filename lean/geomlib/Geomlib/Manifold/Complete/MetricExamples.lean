/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Manifold.Complete.Harmonic
import Geomlib.Manifold.Riemannian.Examples
import Mathlib.MeasureTheory.Group.Circle

/-!
# Examples of manifolds with small cut-offs

The theorems of this directory for the metrics of `Geomlib.Manifold.Riemannian.Examples`. The
examples show the ways of the section "Which distance" in `Geomlib.Manifold.Complete.Core`.

* Compact manifolds: spheres, the circle and the torus. No distance is needed. The circle has a
  distance in Mathlib, that of the plane, which is not the Riemannian distance; it does not disturb.
* `hasSmallCutoffs_paraboloid`: the paraboloid, by the exhaustion function `|x|²`.
* The half-line `(0, ∞)` with the metric `dx² / x²`: `Geomlib.Manifold.Complete.HalfLine`. Its type
  has the distance of the line, which is not the Riemannian distance.
-/

open MeasureTheory Set Filter Bundle Module
open scoped Manifold Topology ENNReal

local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace MetricExamples

/-! ### Compact manifolds -/

/-- On the circle the smooth forms are a core of the exterior derivative. -/
theorem extDerivMin_eq_extDeriv_circle (n : ℕ) :
    LpForm.extDerivMin (𝓡 1) ℂ n 2 (riemannianVolume (𝓡 1) Circle) univ ℂ =
      LpForm.extDeriv (𝓡 1) ℂ n 2 (riemannianVolume (𝓡 1) Circle) univ ℂ :=
  LpForm.extDerivMin_eq_extDeriv_of_hasSmallCutoffs hasSmallCutoffs_of_compactSpace
    isLocallyHaarOn_riemannianVolume ENNReal.ofNat_ne_top

/-- The Hodge Laplacian of the circle on forms of degree `n + 1` is self-adjoint. -/
theorem isSelfAdjoint_hodgeLaplacian_circle (n : ℕ) : IsSelfAdjoint (LinearPMap.hodgeLaplacian
    (LpForm.extDeriv (𝓡 1) ℂ n 2 (riemannianVolume (𝓡 1) Circle) univ ℂ)
    (LpForm.extDeriv (𝓡 1) ℂ (n + 1) 2 (riemannianVolume (𝓡 1) Circle) univ ℂ)) :=
  LpForm.isSelfAdjoint_hodgeLaplacian isLocallyHaarOn_riemannianVolume

/-- The same on the unit sphere of a Euclidean space of dimension `d + 1`. -/
theorem extDerivMin_eq_extDeriv_sphere {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {d : ℕ}
    [Fact (finrank ℝ V = d + 1)] (n : ℕ) :
    LpForm.extDerivMin (𝓡 d) ℝ n 2 (riemannianVolume (𝓡 d) (Metric.sphere (0 : V) 1)) univ ℝ =
      LpForm.extDeriv (𝓡 d) ℝ n 2 (riemannianVolume (𝓡 d) (Metric.sphere (0 : V) 1)) univ ℝ :=
  LpForm.extDerivMin_eq_extDeriv_of_hasSmallCutoffs hasSmallCutoffs_of_compactSpace
    isLocallyHaarOn_riemannianVolume ENNReal.ofNat_ne_top

/-- The same on the flat torus. -/
theorem extDerivMin_eq_extDeriv_torus (n : ℕ) :
    LpForm.extDerivMin ((𝓡 1).prod (𝓡 1)) ℝ n 2
        (riemannianVolume ((𝓡 1).prod (𝓡 1)) (Circle × Circle)) univ ℝ =
      LpForm.extDeriv ((𝓡 1).prod (𝓡 1)) ℝ n 2
        (riemannianVolume ((𝓡 1).prod (𝓡 1)) (Circle × Circle)) univ ℝ :=
  LpForm.extDerivMin_eq_extDeriv_of_hasSmallCutoffs hasSmallCutoffs_of_compactSpace
    isLocallyHaarOn_riemannianVolume ENNReal.ofNat_ne_top

section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-! ### The paraboloid -/

omit [FiniteDimensional ℝ V] in
/-- The derivative of `|x|²` on the paraboloid is `v ↦ 2 ⟪x, v⟫`. -/
theorem mvfderiv_norm_sq_base (x : Paraboloid V) (v : V) :
    mvfderiv 𝓘(ℝ, V) (fun x : Paraboloid V => ‖x.base‖ ^ 2) x (v : TangentSpace 𝓘(ℝ, V) x) =
      2 * inner ℝ x.base v := by
  have h2 : mfderiv 𝓘(ℝ, V) 𝓘(ℝ, ℝ) (fun x : Paraboloid V => ‖x.base‖ ^ 2) x = _ :=
    (hasStrictFDerivAt_norm_sq x.base).hasFDerivAt.hasMFDerivAt.mfderiv
  refine (DFunLike.congr_fun h2 v).trans ?_
  change (2 • innerSL ℝ x.base) v = _
  rw [_root_.smul_apply, innerSL_apply_apply, two_smul, two_mul]

/-- **The paraboloid has small cut-offs**, by the exhaustion function `|x|²`: its derivative
`v ↦ 2 ⟪x, v⟫` has norm at most `1` for the metric `|v|² + 4 ⟪x, v⟫²`. -/
theorem hasSmallCutoffs_paraboloid : HasSmallCutoffs 𝓘(ℝ, V) (Paraboloid V) := by
  refine hasSmallCutoffs_of_exhaustion (ρ := fun x : Paraboloid V => ‖x.base‖ ^ 2) (C := 1)
    (contDiff_norm_sq ℝ (n := 1) (E := V)).contMDiff (fun x => ?_) fun R => ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
    rw [one_mul]
    refine (congrArg norm (mvfderiv_norm_sq_base x v)).trans_le ?_
    rw [Real.norm_eq_abs, norm_eq_sqrt_real_inner]
    refine Real.abs_le_sqrt (le_of_le_of_eq ?_ (inner_paraboloid x v v).symm)
    nlinarith [real_inner_self_nonneg (F := V) (x := v)]
  · have := FiniteDimensional.proper_real V
    refine (isCompact_closedBall (0 : V) (√(max R 0))).of_isClosed_subset
      (isClosed_le (contDiff_norm_sq ℝ (n := 1) (E := V)).continuous continuous_const)
      fun x hx => ?_
    rw [mem_closedBall_zero_iff]
    exact Real.le_sqrt_of_sq_le (le_trans hx (le_max_left _ _))

variable [MeasurableSpace V] [BorelSpace V]

theorem extDerivMin_eq_extDeriv_paraboloid (n : ℕ) :
    LpForm.extDerivMin 𝓘(ℝ, V) ℂ n 2 (riemannianVolume 𝓘(ℝ, V) (Paraboloid V)) univ ℂ =
      LpForm.extDeriv 𝓘(ℝ, V) ℂ n 2 (riemannianVolume 𝓘(ℝ, V) (Paraboloid V)) univ ℂ :=
  LpForm.extDerivMin_eq_extDeriv_of_hasSmallCutoffs hasSmallCutoffs_paraboloid
    isLocallyHaarOn_riemannianVolume ENNReal.ofNat_ne_top

/-- The same theorem by the Riemannian distance, if the paraboloid is complete for it. The type
`Paraboloid V` has no other distance, so the Riemannian distance can be made an instance. -/
example (n : ℕ) (h : @CompleteSpace (Paraboloid V)
    (PseudoEMetricSpace.ofRiemannianMetric 𝓘(ℝ, V) (Paraboloid V)).toUniformSpace) :
    LpForm.extDerivMin 𝓘(ℝ, V) ℝ n 2 (riemannianVolume 𝓘(ℝ, V) (Paraboloid V)) univ ℝ =
      LpForm.extDeriv 𝓘(ℝ, V) ℝ n 2 (riemannianVolume 𝓘(ℝ, V) (Paraboloid V)) univ ℝ := by
  let _ : EMetricSpace (Paraboloid V) := .ofRiemannianMetric 𝓘(ℝ, V) (Paraboloid V)
  have : CompleteSpace (Paraboloid V) := h
  have : IsRiemannianManifold 𝓘(ℝ, V) (Paraboloid V) := ⟨fun _ _ => rfl⟩
  exact LpForm.extDerivMin_eq_extDeriv isLocallyHaarOn_riemannianVolume ENNReal.ofNat_ne_top

end

end MetricExamples
