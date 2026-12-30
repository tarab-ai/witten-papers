/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Hodge.ConvexFactor
import Geomlib.Hodge.DeRhamExamples
import Geomlib.Hodge.ProductWedge
import Geomlib.Manifold.Complete.Examples
import Geomlib.Manifold.L2.Pullback

/-!
# Examples for a convex factor: the circle times an interval

The factor is `Ω = (-1, 1)`, and the means are taken over `B = [-1/2, 1/2]`. Let `ω` be a form of
degree 1 in `L²` on the circle, for example `dθ`.

* `ConvexFactorExamples.fibreMean_coordWedge`, `coneProd_coordWedge`: the mean and the cone operator
  are zero at the form `x ω`.
* `ConvexFactorExamples.coneProd_dxWedge`: the cone operator maps `ω ∧ dx` to `-x ω`. The form `x ω`
  is not zero if `ω ≠ 0`, since `‖x ω‖² = 2/3 ‖ω‖²` (`norm_sq_coordWedge`).
* `ConvexFactorExamples.exists_pullbackFst_not_exact`: there is a closed form of degree 1 on the
  circle whose pullback to the product is not exact in `L²`.
* `ConvexFactorExamples.finrank_l2Cohomology_cylinder`: the dimensions of the `L²` cohomology of the
  product are 1, 1 and 0.
* `ConvexFactorExamples.exists_primitive_cylinder`: the theorem `exists_homotopy_of_convex` for this
  pair, with the constant `2 √6`.
* `ConvexFactorExamples.weak_pullbackFst_coordLp`: `d (pr₁^* x) = pr₁^* dx` on a square.
* `ConvexFactorExamples.prodMap_reflectLp`: the reflection `S` of the interval gives a chain map
  `1 ⊗ S` of norm 1 on the product, and it maps `ω ∧ dx` to `-ω ∧ dx`.
-/

open Set Filter MeasureTheory Module Bundle
open scoped Manifold Topology ENNReal NNReal
open FormExamples MetricExamples LpForm

local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)
local notation "vol₁" => riemannianVolume (𝓡 1) Circle
local notation "Ω₁" => Ioo (-1 : ℝ) 1
local notation "B₁" => Icc (-1 / 2 : ℝ) (1 / 2)
local notation "𝓒" => ModelWithCorners.prod (𝓡 1) 𝓘(ℝ, ℝ)

namespace ConvexFactorExamples

/-- The product metric on the product of the circle and the line. -/
noncomputable local instance instCylinderMetric :
    RiemannianBundle (fun z : Circle × ℝ => TangentSpace 𝓒 z) :=
  (exists_isProdMetric (𝓡 1) Circle 𝓘(ℝ, ℝ) ℝ).choose

theorem isProdMetric_cylinder : IsProdMetric (𝓡 1) Circle 𝓘(ℝ, ℝ) ℝ :=
  (exists_isProdMetric (𝓡 1) Circle 𝓘(ℝ, ℝ) ℝ).choose_spec.1

local instance : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 1) × ℝ)
    (fun z : Circle × ℝ => TangentSpace 𝓒 z) :=
  (exists_isProdMetric (𝓡 1) Circle 𝓘(ℝ, ℝ) ℝ).choose_spec.2

theorem isLocallyHaarOn_circle : IsLocallyHaarOn (𝓡 1) univ vol₁ :=
  isLocallyHaarOn_riemannianVolume

/-! ### The interval -/

theorem volume_half : volume B₁ = 1 := by
  rw [Real.volume_Icc]
  norm_num

/-- The mean over `[-1/2, 1/2]` in the interval `(-1, 1)`. -/
theorem isConvexMean_interval : IsConvexMean (ProbabilityTheory.cond volume B₁) Ω₁ B₁ 1 2 := by
  have h := isConvexMean_cond (R := 2) (isOpen_Ioo (a := (-1 : ℝ)) (b := 1)) (convex_Ioo _ _)
    (isCompact_Icc (a := (-1 / 2 : ℝ)) (b := 1 / 2)) (Icc_subset_Ioo (by norm_num) (by norm_num))
    (by rw [volume_half]; exact one_ne_zero) fun x hx y hy => by
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> norm_num <;> linarith [hx.1, hx.2, hy.1, hy.2]
  rwa [volume_half, ENNReal.toNNReal_one, inv_one] at h

/-- The function `x` on `(-1, 1)` as a form of degree 0. -/
noncomputable def coordField (x : ℝ) : TangentSpace 𝓘(ℝ, ℝ) x [⋀^Fin 0]→L[ℝ] ℝ := const ℝ x

/-- The form `dx`. -/
noncomputable def dxField (x : ℝ) : TangentSpace 𝓘(ℝ, ℝ) x [⋀^Fin 1]→L[ℝ] ℝ := (1 : ℝ) • dt

theorem memLp_id : MemLp (fun x : ℝ => x) 2 (volume.restrict Ω₁) := by
  refine MemLp.of_bound continuous_id.aestronglyMeasurable 1 ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  exact abs_le.2 ⟨hx.1.le, hx.2.le⟩

theorem memLpForm_coordField : MemLpForm 𝓘(ℝ, ℝ) coordField 2 (volume.restrict Ω₁) :=
  memLpForm_const_comp memLp_id

theorem memLpForm_dxField : MemLpForm 𝓘(ℝ, ℝ) dxField 2 (volume.restrict Ω₁) :=
  memLpForm_smul_dt (memLp_const 1)

/-- The function `x` in `L²` on `(-1, 1)`. -/
noncomputable def coordLp : LpForm 𝓘(ℝ, ℝ) ℝ 0 2 (volume.restrict Ω₁) := memLpForm_coordField.toLp

/-- The form `dx` in `L²` on `(-1, 1)`. -/
noncomputable def dxLp : LpForm 𝓘(ℝ, ℝ) ℝ 1 2 (volume.restrict Ω₁) := memLpForm_dxField.toLp

theorem weak_coordLp : MHasWeakExtDeriv 𝓘(ℝ, ℝ) Ω₁ coordLp dxLp := by
  have h : MHasWeakExtDeriv 𝓘(ℝ, ℝ) univ coordField dxField :=
    (mhasWeakExtDeriv_const_comp contDiff_id).congr (fun _ _ => rfl) fun x _ =>
      congrArg (· • dt) (deriv_id x)
  refine (h.mono (subset_univ _) isOpen_Ioo).congr_ae isConvexMean_interval.isLocallyHaarOn
    subset_rfl ?_ ?_
  · exact (coeFn_toLp memLpForm_coordField).mono fun x hx _ => hx.symm
  · exact (coeFn_toLp memLpForm_dxField).mono fun x hx _ => hx.symm

/-- The mean of the function `x` over `[-1/2, 1/2]` is 0. -/
theorem meanLp_coordLp : isConvexMean_interval.meanLp ℝ ℝ coordLp = 0 := by
  rw [IsConvexMean.meanLp_apply]
  have h1 : ∀ᵐ y ∂ProbabilityTheory.cond volume B₁, coordLp.flat y ![] = y :=
    (isConvexMean_interval.ae_of_ae (flat_toLp memLpForm_coordField)).mono fun y hy =>
      congrArg (fun T : ℝ [⋀^Fin 0]→L[ℝ] ℝ => T ![]) hy
  rw [integral_congr_ae h1, ProbabilityTheory.cond, volume_half, inv_one, one_smul,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num), integral_id]
  norm_num

/-- The cone operator maps `dx` to `x`, since the mean of `x` is 0. -/
theorem coneLp_dxLp : isConvexMean_interval.coneLp ℝ 0 ℝ dxLp = coordLp := by
  have h1 := (isConvexMean_interval.isHomotopy_coneLp (F := ℝ) (𝕜 := ℝ)).zero (coordLp, dxLp)
    ((mem_weakGraph_iff isConvexMean_interval.isLocallyHaarOn).2 weak_coordLp)
  refine h1.trans ?_
  change coordLp - isConvexMean_interval.constLp ℝ ℝ (isConvexMean_interval.meanLp ℝ ℝ coordLp) = _
  rw [meanLp_coordLp, map_zero, sub_zero]

/-- `‖x‖² = 2/3` on `(-1, 1)`. -/
theorem norm_sq_coordLp : ‖coordLp‖ ^ 2 = 2 / 3 := by
  rw [← real_inner_self_eq_norm_sq, coordLp, LpForm.inner_toLp]
  have h (x : ℝ) : formInner ℝ (coordField x) (coordField x) = x * x :=
    (formInner_tangentSpace coordField coordField x).trans (formInner_const x x)
  simp only [h]
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num)]
  simp only [← sq]
  rw [integral_pow]
  norm_num

/-! ### The circle times the interval -/

/-- There is a closed form of degree 1 on the circle that is not exact in `L²`, for example `dθ`. -/
theorem exists_closed_not_exact : ∃ ω ∈ l2Closed (𝓡 1) ℝ vol₁ (univ : Set Circle) ℝ 1,
    ω ∉ l2Exact (𝓡 1) ℝ vol₁ (univ : Set Circle) ℝ 1 := by
  by_contra! h
  have : Subsingleton (L2Cohomology (𝓡 1) ℝ vol₁ (univ : Set Circle) ℝ 1) := by
    refine subsingleton_of_forall_eq 0 fun c => ?_
    obtain ⟨u, hu, rfl⟩ := L2Cohomology.exists_mk c
    exact (L2Cohomology.mk_eq_zero hu).2 (h u hu)
  have h1 := finrank_l2Cohomology (F := ℝ) (𝕜 := ℝ) isLocallyHaarOn_circle 1
  rw [HodgeExamples.finrank_deRham_circle_one, finrank_zero_of_subsingleton] at h1
  exact zero_ne_one h1

section

variable (ω : LpForm (𝓡 1) ℝ 1 2 vol₁)

/-- The form `x ω` on the product of the circle and `(-1, 1)`. -/
noncomputable def coordWedge : LpForm 𝓒 ℝ 1 2 ((vol₁).prod (volume.restrict Ω₁)) :=
  wedgeProd isProdMetric_cylinder isLocallyHaarOn_circle isConvexMean_interval.isLocallyHaarOn ω
    coordLp

/-- The form `ω ∧ dx` on the product of the circle and `(-1, 1)`. -/
noncomputable def dxWedge : LpForm 𝓒 ℝ 2 2 ((vol₁).prod (volume.restrict Ω₁)) :=
  wedgeProd isProdMetric_cylinder isLocallyHaarOn_circle isConvexMean_interval.isLocallyHaarOn ω
    dxLp

/-- **The mean of `x ω` over the convex factor is 0.** -/
theorem fibreMean_coordWedge : isConvexMean_interval.fibreMean ℝ 1 ℝ isProdMetric_cylinder
    isLocallyHaarOn_circle (coordWedge ω) = 0 := by
  refine (congrArg (mapValues (isConvexMean_interval.meanLp ℝ ℝ))
    (component_wedgeProd (hg := isProdMetric_cylinder) (hν := isLocallyHaarOn_circle)
      (hμ := isConvexMean_interval.isLocallyHaarOn) ω coordLp)).trans ?_
  rw [← mapValues_comp]
  have h : isConvexMean_interval.meanLp ℝ ℝ ∘L ContinuousLinearMap.toSpanSingleton ℝ coordLp =
      (0 : ℝ →L[ℝ] ℝ) := ContinuousLinearMap.ext fun c =>
    ((isConvexMean_interval.meanLp ℝ ℝ).map_smul c coordLp).trans (by
      rw [meanLp_coordLp, smul_zero, _root_.zero_apply])
  have h1 := mapValues_smul_apply (0 : ℝ) (0 : ℝ →L[ℝ] ℝ) ω
  rwa [smul_zero, zero_smul, ← h] at h1

/-- **The cone operator maps `x ω` to 0**: this form has no `dx`. -/
theorem coneProd_coordWedge : isConvexMean_interval.coneProd ℝ 0 ℝ isProdMetric_cylinder
    isLocallyHaarOn_circle (coordWedge ω) = 0 := by
  refine ext_component (𝕜 := ℝ) (hg := isProdMetric_cylinder) (hν := isLocallyHaarOn_circle)
    (hμ := isConvexMean_interval.isLocallyHaarOn) fun q p h => ?_
  rw [IsConvexMean.coneProd, component_prodHomotopy, coordWedge,
    component_wedgeProd_of_ne ω coordLp (by lia), map_zero, smul_zero, map_zero]

/-- **The cone operator maps `ω ∧ dx` to `-x ω`**, that is, `dx ∧ ω` to `x ω`. -/
theorem coneProd_dxWedge : isConvexMean_interval.coneProd ℝ 1 ℝ isProdMetric_cylinder
    isLocallyHaarOn_circle (dxWedge ω) = -coordWedge ω := by
  refine ext_component (𝕜 := ℝ) (hg := isProdMetric_cylinder) (hν := isLocallyHaarOn_circle)
    (hμ := isConvexMean_interval.isLocallyHaarOn) fun q p h => ?_
  rw [IsConvexMean.coneProd, component_prodHomotopy, map_neg]
  by_cases hq : q = 1
  · subst hq
    obtain rfl : p = 0 := by lia
    have h1 : isConvexMean_interval.coneLp ℝ 0 ℝ ∘L ContinuousLinearMap.toSpanSingleton ℝ dxLp =
        ContinuousLinearMap.toSpanSingleton ℝ coordLp := ContinuousLinearMap.ext fun c =>
      ((isConvexMean_interval.coneLp ℝ 0 ℝ).map_smul c dxLp).trans (by
        rw [coneLp_dxLp, ContinuousLinearMap.toSpanSingleton_apply])
    rw [dxWedge, coordWedge, component_wedgeProd, component_wedgeProd, ← mapValues_comp, h1,
      pow_one, neg_one_smul]
  · rw [dxWedge, coordWedge, component_wedgeProd_of_ne _ _ hq, component_wedgeProd_of_ne _ _ hq,
      map_zero, smul_zero, neg_zero]

/-- The square of the norm of `x ω` is `2/3 ‖ω‖²`. -/
theorem norm_sq_coordWedge : ‖coordWedge ω‖ ^ 2 = 2 / 3 * ‖ω‖ ^ 2 := by
  rw [coordWedge, norm_wedgeProd, mul_pow, norm_sq_coordLp, mul_comm]

/-- **The pullback of a form on the circle is exact on the product with the interval if and only if
the form is exact on the circle.** -/
theorem pullbackFst_mem_l2Exact_iff (hω : ω ∈ l2Closed (𝓡 1) ℝ vol₁ (univ : Set Circle) ℝ 1) :
    isConvexMean_interval.pullbackFst ℝ 1 ℝ isProdMetric_cylinder isLocallyHaarOn_circle ω ∈
      l2Exact 𝓒 ℝ ((vol₁).prod (volume.restrict Ω₁)) (univ ×ˢ Ω₁) ℝ 1 ↔
        ω ∈ l2Exact (𝓡 1) ℝ vol₁ (univ : Set Circle) ℝ 1 := by
  rw [isConvexMean_interval.mem_l2Exact_iff_fibreMean isProdMetric_cylinder isLocallyHaarOn_circle
    (isConvexMean_interval.pullbackFst_mem_l2Closed isProdMetric_cylinder isLocallyHaarOn_circle
      hω), IsConvexMean.fibreMean_pullbackFst]

end

/-- **A closed form on the product of the circle and the interval that is not exact in `L²`**: the
pullback of a form on the circle. -/
theorem exists_pullbackFst_not_exact : ∃ ω ∈ l2Closed (𝓡 1) ℝ vol₁ (univ : Set Circle) ℝ 1,
    isConvexMean_interval.pullbackFst ℝ 1 ℝ isProdMetric_cylinder isLocallyHaarOn_circle ω ∉
      l2Exact 𝓒 ℝ ((vol₁).prod (volume.restrict Ω₁)) (univ ×ˢ Ω₁) ℝ 1 := by
  obtain ⟨ω, h1, h2⟩ := exists_closed_not_exact
  exact ⟨ω, h1, (pullbackFst_mem_l2Exact_iff ω h1).not.2 h2⟩

/-- **The dimensions of the `L²` cohomology of the product of the circle and `(-1, 1)`** are 1, 1
and 0 in the degrees 0, 1 and 2. -/
theorem finrank_l2Cohomology_cylinder : (fun n : Fin 3 => finrank ℝ (L2Cohomology 𝓒 ℝ
    ((vol₁).prod (volume.restrict Ω₁)) ((univ : Set Circle) ×ˢ Ω₁) ℝ n)) = ![1, 1, 0] := by
  funext n
  refine ((isConvexMean_interval.l2CohomologyEquiv ℝ n ℝ isProdMetric_cylinder
    isLocallyHaarOn_circle).finrank_eq.trans
      (finrank_l2Cohomology (F := ℝ) (𝕜 := ℝ) isLocallyHaarOn_circle n)).trans ?_
  fin_cases n
  · exact HodgeExamples.finrank_deRham_circle_zero
  · exact HodgeExamples.finrank_deRham_circle_one
  · have : Subsingleton (DeRhamCohomology (𝓡 1) Circle ℝ 2 ℝ) :=
      DeRhamCohomologyOn.subsingleton_of_finrank_lt (by simp) isOpen_univ
    exact finrank_zero_of_subsingleton

/-- **The final theorem for this pair, with numbers**: `R = 2`, `|B| = 1`, `|Ω| = 2`, so the norm of
the homotopy is at most `2 √(2 (1 + 2)) = 2 √6`. A closed form of degree `n + 1` on the product with
the mean 0 along the interval has a primitive `w` with `‖w‖ ≤ 2 √6 ‖u‖`. -/
theorem exists_primitive_cylinder {n : ℕ}
    (u : LpForm 𝓒 ℝ (n + 1) 2 ((vol₁).prod (volume.restrict Ω₁)))
    (hu : MHasWeakExtDeriv 𝓒 (univ ×ˢ Ω₁) u fun _ => 0)
    (hP : ∀ᵐ y ∂vol₁, ∀ b : Fin (n + 1) → TangentSpace (𝓡 1) y, ⨍ x in B₁, u (y, x)
      (fun k => (show TangentSpace 𝓒 (y, x) from ((b k, 0) : EuclideanSpace ℝ (Fin 1) × ℝ))) = 0) :
    ∃ w : LpForm 𝓒 ℝ n 2 ((vol₁).prod (volume.restrict Ω₁)),
      MHasWeakExtDeriv 𝓒 (univ ×ˢ Ω₁) w u ∧ ‖w‖ ≤ 2 * √6 * ‖u‖ := by
  have hO := isLocallyHaarOn_circle.prod isConvexMean_interval.isLocallyHaarOn
  have := isConvexMean_interval.isFiniteMeasure
  obtain ⟨T, P, Q, hT, -, hP1, hQ, -, hd, -⟩ := exists_homotopy_of_convex (F := ℝ) (𝕜 := ℝ) (R := 2)
    isConvexMean_interval.isOpen isConvexMean_interval.convex isConvexMean_interval.isCompact
    isConvexMean_interval.subset (by rw [volume_half]; exact one_ne_zero)
    isConvexMean_interval.norm_sub_le isProdMetric_cylinder isLocallyHaarOn_circle
  have h1 : P (n + 1) u = 0 := by
    refine LpForm.ext ?_
    filter_upwards [hP1 (n + 1) u, hP, LpForm.coeFn_zero (I := 𝓡 1) (F := ℝ) (n := n + 1) (p := 2)
      (μ := vol₁)] with y h2 h3 h4
    exact (ContinuousAlternatingMap.ext fun b => (h2 b).trans (h3 b)).trans h4.symm
  have h2 : Q (n + 1) (P (n + 1) u) = 0 := by
    rw [h1]
    refine LpForm.ext ?_
    have h3 : ∀ᵐ y ∂vol₁, (0 : LpForm (𝓡 1) ℝ (n + 1) 2 vol₁) y = 0 := LpForm.coeFn_zero
    filter_upwards [hQ (n + 1) 0, Measure.quasiMeasurePreserving_fst.ae h3,
      LpForm.coeFn_zero (I := 𝓒) (F := ℝ) (n := n + 1) (p := 2)
        (μ := (vol₁).prod (volume.restrict Ω₁))] with z h4 h5 h6
    refine h4.trans (Eq.trans ?_ h6.symm)
    rw [mpullbackForm_fst_apply, h5]
    rfl
  refine ⟨T n u, ?_, ?_⟩
  · have h3 := hd n u 0 (hu.congr_ae hO subset_rfl (.of_forall fun _ _ => rfl)
      (LpForm.coeFn_zero.mono fun _ hx _ => hx.symm))
    rwa [h2, map_zero, sub_zero, sub_zero] at h3
  · refine ((T n).le_opNorm u).trans (mul_le_mul_of_nonneg_right ((hT n).trans_eq ?_)
      (norm_nonneg u))
    rw [volume_half, Real.volume_Ioo, finrank_self]
    norm_num

/-! ### The derivative of a pullback -/

/-- The product metric on the product of two lines. -/
noncomputable local instance instPlaneMetric : RiemannianBundle
    (fun z : ℝ × ℝ => TangentSpace (ModelWithCorners.prod 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ)) z) :=
  (exists_isProdMetric 𝓘(ℝ, ℝ) ℝ 𝓘(ℝ, ℝ) ℝ).choose

theorem isProdMetric_plane : IsProdMetric 𝓘(ℝ, ℝ) ℝ 𝓘(ℝ, ℝ) ℝ :=
  (exists_isProdMetric 𝓘(ℝ, ℝ) ℝ 𝓘(ℝ, ℝ) ℝ).choose_spec.1

local instance : IsContinuousRiemannianBundle (ℝ × ℝ)
    (fun z : ℝ × ℝ => TangentSpace (ModelWithCorners.prod 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ)) z) :=
  (exists_isProdMetric 𝓘(ℝ, ℝ) ℝ 𝓘(ℝ, ℝ) ℝ).choose_spec.2

theorem dxLp_ne_zero : dxLp ≠ 0 := by
  intro h
  have h1 : coordLp = 0 := by rw [← coneLp_dxLp, h, map_zero]
  have h2 := norm_sq_coordLp
  rw [h1, norm_zero] at h2
  norm_num at h2

/-- **`d (pr₁^* x) = pr₁^* dx`** on the square `(-1, 1) × (-1, 1)`, and this form is not zero: its
mean over the second factor is `dx`. -/
theorem weak_pullbackFst_coordLp :
    let Q (n : ℕ) := isConvexMean_interval.pullbackFst ℝ n ℝ isProdMetric_plane
      isConvexMean_interval.isLocallyHaarOn
    MHasWeakExtDeriv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (Ω₁ ×ˢ Ω₁) (Q 0 coordLp) (Q 1 dxLp) ∧
      Q 1 dxLp ≠ 0 := by
  intro Q
  refine ⟨isConvexMean_interval.mhasWeakExtDeriv_pullbackFst isProdMetric_plane
    isConvexMean_interval.isLocallyHaarOn weak_coordLp, fun h => dxLp_ne_zero ?_⟩
  rw [← isConvexMean_interval.fibreMean_pullbackFst (𝕜 := ℝ) isProdMetric_plane
    isConvexMean_interval.isLocallyHaarOn dxLp]
  exact (congrArg _ h).trans (map_zero _)

/-! ### A chain map: the reflection of the interval -/

/-- The reflection `x ↦ -x` of the line. -/
noncomputable def reflect : ℝ ≃ₘ^∞⟮𝓘(ℝ, ℝ), 𝓘(ℝ, ℝ)⟯ ℝ :=
  (ContinuousLinearEquiv.neg ℝ : ℝ ≃L[ℝ] ℝ).toDiffeomorph

theorem mfderiv_reflect (x v : ℝ) : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) reflect x v = -v :=
  congrArg (fun T : ℝ →L[ℝ] ℝ => T v)
    (ContinuousLinearEquiv.neg ℝ : ℝ ≃L[ℝ] ℝ).hasFDerivAt.hasMFDerivAt.mfderiv

theorem norm_mfderiv_reflect (x : ℝ) (v : TangentSpace 𝓘(ℝ, ℝ) x) :
    ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) reflect x v‖ = ‖v‖ := by
  have h : inner ℝ (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) reflect x v) (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) reflect x v) =
      inner ℝ v v := by
    refine Eq.trans ?_ (inner_neg_neg (E := ℝ) (𝕜 := ℝ) v v)
    exact congrArg (fun w : ℝ => inner ℝ w w) (mfderiv_reflect x v)
  exact (norm_eq_sqrt_real_inner _).trans
    ((congrArg Real.sqrt h).trans (norm_eq_sqrt_real_inner v).symm)

theorem preimage_reflect : reflect ⁻¹' Ω₁ = Ω₁ := by
  ext x
  change -x ∈ Ω₁ ↔ x ∈ Ω₁
  rw [mem_Ioo, mem_Ioo]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

theorem map_reflect : (volume.restrict Ω₁).map reflect = volume.restrict Ω₁ := by
  have h := ((Measure.measurePreserving_neg (volume : Measure ℝ)).restrict_preimage
    (measurableSet_Ioo (a := (-1 : ℝ)) (b := 1))).map_eq
  have h1 : (fun x : ℝ => -x) ⁻¹' Ω₁ = Ω₁ := preimage_reflect
  rwa [h1] at h

/-- The pullback under the reflection, on the forms on `(-1, 1)`. -/
noncomputable def reflectLp (p : ℕ) : LpForm 𝓘(ℝ, ℝ) ℝ p 2 (volume.restrict Ω₁) →L[ℝ]
    LpForm 𝓘(ℝ, ℝ) ℝ p 2 (volume.restrict Ω₁) :=
  (LpForm.pullback (F := ℝ) (n := p) (p := 2) ℝ reflect norm_mfderiv_reflect
    map_reflect).toLinearIsometry.toContinuousLinearMap

theorem reflectLp_apply {p : ℕ} (u : LpForm 𝓘(ℝ, ℝ) ℝ p 2 (volume.restrict Ω₁)) : reflectLp p u =
    LpForm.pullback ℝ reflect norm_mfderiv_reflect map_reflect u := rfl

theorem norm_reflectLp_le (p : ℕ) : ‖reflectLp p‖ ≤ 1 :=
  LinearIsometry.norm_toContinuousLinearMap_le _

/-- The reflection maps `dx` to `-dx`. -/
theorem reflectLp_dxLp : reflectLp 1 dxLp = -dxLp := by
  rw [reflectLp_apply]
  refine LpForm.ext ?_
  have h1 : ∀ᵐ x ∂volume.restrict Ω₁, dxLp x = dxField x := coeFn_toLp _
  have h2 : ∀ᵐ x ∂volume.restrict Ω₁, dxLp (reflect x) = dxField (reflect x) :=
    (⟨reflect.continuous.measurable, map_reflect⟩ :
      MeasurePreserving reflect (volume.restrict Ω₁) _).quasiMeasurePreserving.ae h1
  filter_upwards [LpForm.coeFn_pullback (𝕜 := ℝ) norm_mfderiv_reflect map_reflect dxLp, h1, h2,
    LpForm.coeFn_neg dxLp] with x h3 h4 h5 h6
  refine h3.trans (Eq.trans ?_ h6.symm)
  rw [h4]
  refine ContinuousAlternatingMap.ext fun v => ?_
  refine (congrArg (fun T : ℝ [⋀^Fin 1]→L[ℝ] ℝ =>
    T fun i => mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) reflect x (v i)) h5).trans ?_
  have h7 (w : Fin 1 → ℝ) : ((1 : ℝ) • dt) w = 1 * w 0 := congrArg (1 * ·) (dt_apply w)
  refine (h7 _).trans (Eq.trans ?_ (congrArg Neg.neg (h7 v)).symm)
  exact (congrArg (fun r : ℝ => 1 * r) (mfderiv_reflect x (v 0))).trans (mul_neg (1 : ℝ) _)

/-- **The reflection of the second factor of the product of the circle and the interval.** The map
`1 ⊗ S` commutes with the weak derivative, it maps `ω ∧ dx` to `-ω ∧ dx`, and its norm is 1. -/
theorem prodMap_reflectLp {ω : LpForm (𝓡 1) ℝ 1 2 vol₁} (hω : ω ≠ 0) :
    let R (n : ℕ) := prodMap (F := ℝ) n isProdMetric_cylinder isLocallyHaarOn_circle
      isConvexMean_interval.isLocallyHaarOn isConvexMean_interval.isLocallyHaarOn reflectLp
    (∀ (n : ℕ) (u : LpForm 𝓒 ℝ n 2 ((vol₁).prod (volume.restrict Ω₁)))
      (v : LpForm 𝓒 ℝ (n + 1) 2 ((vol₁).prod (volume.restrict Ω₁))),
      MHasWeakExtDeriv 𝓒 (univ ×ˢ Ω₁) u v → MHasWeakExtDeriv 𝓒 (univ ×ˢ Ω₁) (R n u) (R (n + 1) v)) ∧
      R 2 (dxWedge ω) = -dxWedge ω ∧ ‖R 2‖ = 1 := by
  intro R
  have hμ := isConvexMean_interval.isLocallyHaarOn
  have h1 : R 2 (dxWedge ω) = -dxWedge ω := by
    refine ext_component (𝕜 := ℝ) (hg := isProdMetric_cylinder) (hν := isLocallyHaarOn_circle)
      (hμ := hμ) fun q p h => ?_
    rw [component_prodMap, map_neg, dxWedge]
    by_cases hq : q = 1
    · subst hq
      obtain rfl : p = 1 := by lia
      have h2 : reflectLp 1 ∘L ContinuousLinearMap.toSpanSingleton ℝ dxLp =
          (-1 : ℝ) • ContinuousLinearMap.toSpanSingleton ℝ dxLp := ContinuousLinearMap.ext fun c =>
        ((reflectLp 1).map_smul c dxLp).trans (by
          rw [reflectLp_dxLp, smul_neg, _root_.smul_apply, neg_one_smul,
            ContinuousLinearMap.toSpanSingleton_apply])
      rw [component_wedgeProd, ← mapValues_comp, h2, mapValues_smul_apply, neg_one_smul]
    · rw [component_wedgeProd_of_ne _ _ hq, map_zero, neg_zero]
  refine ⟨fun n u v h => ?_, h1, le_antisymm ?_ ?_⟩
  · refine mhasWeakExtDeriv_prodMap (𝕜 := ℝ) isProdMetric_cylinder isLocallyHaarOn_circle hμ hμ
      (fun p u v h => ?_) h
    have h2 := (LpForm.mem_graph_extDeriv_pullback_iff (𝕜 := ℝ) (O := Ω₁)
      (preimage_reflect.symm ▸ hμ) hμ norm_mfderiv_reflect map_reflect).2
        ((graph_extDeriv (𝕜 := ℝ) hμ).ge ((mem_weakGraph_iff hμ).2 h))
    rw [preimage_reflect, graph_extDeriv hμ, mem_weakGraph_iff hμ] at h2
    exact h2
  · exact norm_prodMap_le reflectLp zero_le_one fun p _ => norm_reflectLp_le p
  · have h2 := (R 2).le_opNorm (dxWedge ω)
    have h3 : 0 < ‖dxWedge ω‖ := by
      rw [dxWedge, norm_wedgeProd]
      exact mul_pos (norm_pos_iff.2 hω) (norm_pos_iff.2 dxLp_ne_zero)
    rw [h1, norm_neg] at h2
    exact le_of_mul_le_mul_right (by rwa [one_mul]) h3

end ConvexFactorExamples
