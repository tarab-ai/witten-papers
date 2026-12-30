/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Manifold.Star.StarForm

/-!
# Linear maps of the coefficients

A continuous linear map `T : F → F'` maps forms with values in `F` to forms with values in `F'`: the
form `T ω` is `fun x => T.compContinuousAlternatingMap (ω x)`. The two most important examples are
the inclusion of the real numbers in the complex numbers, which makes a real form a complex one, and
complex conjugation. The operation commutes with the exterior derivative, also in the weak sense,
and with the star operator.

* `mextDeriv_clm_comp`, `MHasWeakExtDeriv.clm_comp`: `d(T ω) = T dω`.
* `hodgeStar_clm_comp`, `formStar_clm_comp`: `*(T ω) = T *ω`.
* `formNorm_clm_comp_le`, `formNorm_linearIsometry_comp`: `|T ω| ≤ ‖T‖ |ω|`, with equality for an
  isometry.
* `ContMDiffFormOn.clm_comp`, `MemLpForm.clm_comp`, `LocMemLpFormOn.clm_comp`: smoothness and `L^p`.
-/

open Set Filter Module Bundle MeasureTheory
open scoped Manifold Topology ManifoldOrientation ENNReal

local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

section linear

variable {V F F' : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup F'] [NormedSpace ℝ F'] {k l d n : ℕ}

/-- The contraction commutes with linear maps of the values. -/
theorem formContract_clm_comp (T : F →L[ℝ] F') : ∀ (k : ℕ) (α : V [⋀^Fin k]→L[ℝ] F)
    (τ : V [⋀^Fin (l + k)]→L[ℝ] ℝ), formContract k (T.compContinuousAlternatingMap α) τ =
      T.compContinuousAlternatingMap (formContract k α τ)
  | 0, α, τ => by
    ext v
    exact (map_smul T (τ v) (α 0)).symm
  | k + 1, α, τ => by
    ext v
    have h (u : V) : (T.compContinuousAlternatingMap α).curryLeft u =
      T.compContinuousAlternatingMap (α.curryLeft u) := rfl
    simp [formContract, h, formContract_clm_comp T k]

/-- The star operator commutes with linear maps of the values. -/
theorem hodgeStar_clm_comp [Fact (finrank ℝ V = d)] (o : Orientation ℝ V (Fin d)) (h : l + k = d)
    (T : F →L[ℝ] F') (α : V [⋀^Fin k]→L[ℝ] F) :
    hodgeStar o h (T.compContinuousAlternatingMap α) =
      T.compContinuousAlternatingMap (hodgeStar o h α) := formContract_clm_comp T k _ _

/-- `|T α| ≤ ‖T‖ |α|`. -/
theorem formNorm_clm_comp_le (T : F →L[ℝ] F') (α : V [⋀^Fin n]→L[ℝ] F) :
    formNorm (T.compContinuousAlternatingMap α) ≤ ‖T‖ * formNorm α := by
  rw [formNorm, formNorm, ← Real.sqrt_sq (norm_nonneg T), ← Real.sqrt_mul (sq_nonneg _)]
  refine Real.sqrt_le_sqrt ?_
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (T.le_opNorm _) 2

/-- `|T α| = |α|` for an isometry `T`. -/
theorem formNorm_linearIsometry_comp (T : F →ₗᵢ[ℝ] F') (α : V [⋀^Fin n]→L[ℝ] F) :
    formNorm (T.toContinuousLinearMap.compContinuousAlternatingMap α) = formNorm α := by
  simp [formNorm]

end linear

section manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F F' : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup F'] [NormedSpace ℝ F']
  {k l n : ℕ} {O : Set M} {x : M}

/-! ### Derivatives -/

section deriv

variable {ω : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F}
  {η : ∀ x : M, TangentSpace I x [⋀^Fin (n + 1)]→L[ℝ] F}

theorem ContMDiffFormOn.clm_comp {r : WithTop ℕ∞} (h : ContMDiffFormOn I r ω O) (T : F →L[ℝ] F') :
    ContMDiffFormOn I r (fun x => T.compContinuousAlternatingMap (ω x)) O := fun e he =>
  (ContinuousLinearMap.compContinuousAlternatingMapCLM ℝ E F F' (Fin n) T).contDiff.comp_contDiffOn
    (h e he)

/-- `d(T ω) = T dω` on a vector space. -/
theorem extDeriv_clm_comp {ω : E → E [⋀^Fin n]→L[ℝ] F} {y : E} (h : DifferentiableAt ℝ ω y)
    (T : F →L[ℝ] F') : extDeriv (fun x => T.compContinuousAlternatingMap (ω x)) y =
      T.compContinuousAlternatingMap (extDeriv ω y) := by
  have h1 : HasFDerivAt (fun x => T.compContinuousAlternatingMap (ω x))
      (ContinuousLinearMap.compContinuousAlternatingMapCLM ℝ E F F' (Fin n) T ∘L fderiv ℝ ω y) y :=
    ((ContinuousLinearMap.compContinuousAlternatingMapCLM ℝ E F F' (Fin n) T).hasFDerivAt
      (x := ω y)).comp y h.hasFDerivAt
  ext v
  rw [extDeriv, HasFDerivAt.fderiv h1]
  simp [extDeriv, ContinuousAlternatingMap.alternatizeUncurryFin_apply, map_sum]

/-- **`d(T ω) = T dω`.** -/
theorem mextDeriv_clm_comp [IsManifold I ∞ M] [BoundarylessManifold I M]
    (h : MDifferentiableFormAt I ω x) (T : F →L[ℝ] F') :
    mextDeriv I (fun x => T.compContinuousAlternatingMap (ω x)) x =
      T.compContinuousAlternatingMap (mextDeriv I ω x) := by
  have hx := mem_interiorChartAt_source (I := I) x
  have hg := isSmoothChart_interiorChartAt (I := I) x
  have hy := (interiorChartAt I x).map_source hx
  refine (mextDeriv_eq_iff
    (η := fun x => T.compContinuousAlternatingMap (mextDeriv I ω x)) hg hx).2 ?_
  refine (extDeriv_clm_comp (E := E) h T).trans ?_
  rw [← formInChart_mextDeriv hg _ hy]
  rfl

/-- The weak exterior derivative of `T ω` is `T η`, if `η` is that of `ω`. -/
theorem MHasWeakExtDeriv.clm_comp [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    [CompleteSpace F] [CompleteSpace F'] (h : MHasWeakExtDeriv I O ω η) (T : F →L[ℝ] F') :
    MHasWeakExtDeriv I O (fun x => T.compContinuousAlternatingMap (ω x))
      fun x => T.compContinuousAlternatingMap (η x) :=
  ⟨h.isOpen, fun e he => (h.inChart e he).clm_comp T⟩

end deriv

/-! ### The star operator and `L^p` -/

variable [FiniteDimensional ℝ E] [RiemannianBundle (fun x : M => TangentSpace I x)]

/-- `*(T ω) = T *ω`. -/
theorem formStar_clm_comp {o : ∀ x : M, Orientation ℝ (TangentSpace I x) (Fin (finrank ℝ E))}
    (h : l + k = finrank ℝ E) (T : F →L[ℝ] F')
    (ω : ∀ x : M, TangentSpace I x [⋀^Fin k]→L[ℝ] F) (x : M) :
    formStar o h (fun x => T.compContinuousAlternatingMap (ω x)) x =
      T.compContinuousAlternatingMap (formStar o h ω x) := hodgeStar_clm_comp (o x) h T (ω x)

end manifold

section Lp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [MeasurableSpace M] {F F' : Type*} [NormedAddCommGroup F] [NormedAddCommGroup F']
  {n : ℕ} {O : Set M} {μ : Measure M} {p : ℝ≥0∞}

theorem AEStronglyMeasurableForm.clm_comp [NormedSpace ℝ F] [NormedSpace ℝ F']
    {ω : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F}
    (h : AEStronglyMeasurableForm I ω μ) (T : F →L[ℝ] F') :
    AEStronglyMeasurableForm I (fun x => T.compContinuousAlternatingMap (ω x)) μ := fun e he =>
  (ContinuousLinearMap.compContinuousAlternatingMapCLM ℝ E F F'
    (Fin n) T).continuous.comp_aestronglyMeasurable (h e he)

variable [InnerProductSpace ℝ F] [InnerProductSpace ℝ F']
  [FiniteDimensional ℝ E] [RiemannianBundle (fun x : M => TangentSpace I x)]
  {ω : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F}

variable [BorelSpace M] [IsManifold I ∞ M] [BoundarylessManifold I M] [SecondCountableTopology M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]

theorem MemLpForm.clm_comp (h : MemLpForm I ω p μ) (T : F →L[ℝ] F') :
    MemLpForm I (fun x => T.compContinuousAlternatingMap (ω x)) p μ :=
  h.of_le_mul (h.aestronglyMeasurable.clm_comp T)
    (Eventually.of_forall fun x => formNorm_clm_comp_le T (ω x))

theorem LocMemLpFormOn.clm_comp (h : LocMemLpFormOn I ω p μ O) (T : F →L[ℝ] F') :
    LocMemLpFormOn I (fun x => T.compContinuousAlternatingMap (ω x)) p μ O :=
  fun K hK hKc => (h K hK hKc).clm_comp T

end Lp
