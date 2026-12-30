/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Mathlib.Geometry.Manifold.Riemannian.Basic

/-!
# Maps with bounded differential are Lipschitz for the Riemannian distance

`M` and `N` are manifolds with Riemannian metrics whose distances are the infima of the lengths of
paths (Mathlib's `IsRiemannianManifold`).

## Main statements

* `lipschitzWith_of_norm_mfderiv_le`: a map of class `C^1` with `|df(v)| ≤ C |v|` for all tangent
  vectors `v` is Lipschitz with the constant `C ≠ 0`. For `C = 0` this is false if there are
  infinite distances: `f` may have different values on the components of `M`, but `0 * ∞ = 0`.
* `lipschitzWith_one_of_norm_mfderiv_eq`: a map of class `C^1` whose differential preserves the
  norms does not increase distances.
-/

open Set Manifold Bundle MeasureTheory
open scoped ENNReal NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [PseudoEMetricSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M => TangentSpace I x)] [IsRiemannianManifold I M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {N : Type*} [PseudoEMetricSpace N] [ChartedSpace H' N]
  [RiemannianBundle (fun x : N => TangentSpace J x)] [IsRiemannianManifold J N]
  {f : M → N}

/-- **A map with `|df(v)| ≤ C |v|` is Lipschitz with the constant `C`,** if `C ≠ 0`. -/
theorem lipschitzWith_of_norm_mfderiv_le (hf : ContMDiff I J 1 f) {C : ℝ≥0} (hC : C ≠ 0)
    (h : ∀ (x : M) (v : TangentSpace I x), ‖mfderiv I J f x v‖ ≤ C * ‖v‖) : LipschitzWith C f := by
  have key : ∀ (γ : ℝ → M), CMDiff[Icc 0 1] 1 γ →
      pathELength J (f ∘ γ) 0 1 ≤ C * pathELength I γ 0 1 := fun γ hγ => by
    rw [pathELength_eq_lintegral_mfderivWithin_Icc, pathELength_eq_lintegral_mfderivWithin_Icc,
      ← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
    refine setLIntegral_mono' measurableSet_Icc fun t ht => ?_
    have h1 := hγ.mdifferentiableOn one_ne_zero t ht
    rw [mfderiv_comp_mfderivWithin t (hf.mdifferentiable one_ne_zero (γ t)) h1
      ((uniqueDiffOn_Icc zero_lt_one).uniqueMDiffOn t ht)]
    refine (ofReal_norm _).symm.trans_le ((ENNReal.ofReal_le_ofReal (h (γ t) _)).trans_eq ?_)
    rw [ENNReal.ofReal_mul C.coe_nonneg, ENNReal.ofReal_coe_nnreal, ofReal_norm]
    rfl
  intro x y
  rw [IsRiemannianManifold.out (I := I) x y, IsRiemannianManifold.out (I := J) (f x) (f y),
    ← ENNReal.inv_mul_le_iff (ENNReal.coe_ne_zero.2 hC) ENNReal.coe_ne_top]
  refine le_of_forall_gt_imp_ge_of_dense fun r hr => ?_
  obtain ⟨γ, h0, h1, hγ, hl⟩ := exists_lt_of_riemannianEDist_lt hr
  rw [ENNReal.inv_mul_le_iff (ENNReal.coe_ne_zero.2 hC) ENNReal.coe_ne_top]
  exact (riemannianEDist_le_pathELength (hf.comp_contMDiffOn hγ) (congrArg f h0) (congrArg f h1)
    zero_le_one).trans ((key γ hγ).trans (mul_le_mul_right hl.le _))

/-- A map whose differential preserves the norms does not increase distances. -/
theorem lipschitzWith_one_of_norm_mfderiv_eq (hf : ContMDiff I J 1 f)
    (h : ∀ (x : M) (v : TangentSpace I x), ‖mfderiv I J f x v‖ = ‖v‖) : LipschitzWith 1 f :=
  lipschitzWith_of_norm_mfderiv_le hf one_ne_zero fun x v => by rw [h, NNReal.coe_one, one_mul]

/-- A linear map between Euclidean spaces that preserves the norms does not increase the Riemannian
distances. -/
example {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] (A : V →ₗᵢ[ℝ] W) : LipschitzWith 1 A :=
  lipschitzWith_one_of_norm_mfderiv_eq (I := 𝓘(ℝ, V)) (J := 𝓘(ℝ, W))
    A.toContinuousLinearMap.contDiff.contMDiff fun x v => by
      have h : fderiv ℝ A x = A.toContinuousLinearMap := A.toContinuousLinearMap.fderiv
      rw [mfderiv_eq_fderiv, h, norm_tangentSpace_vectorSpace, norm_tangentSpace_vectorSpace]
      exact A.norm_map _
