/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Hodge.ProductWedge
import Geomlib.Manifold.Complete.Examples

/-!
# The components of a form on a rectangle, with numbers

On the rectangle `(0, 1) × (0, 2)` with the coordinates `(t, x)` the form `3 dx ∧ dt` is given by
its values, `(v, w) ↦ 3 (v₂ w₁ - v₁ w₂)`. These examples test the signs and the constants in
`LpForm.prodEquiv`:

* `ProductNumbers.coeFn_component_areaField`: the component of bidegree `(1, 1)` is `-3 dt ⊗ dx`,
  that is, the values at `b ∂_t` and `a ∂_x` are `-3 b a`.
* `ProductNumbers.norm_sq_areaLp`: the square of the norm of the form is `9 * 2 = 18`, computed from
  the definition with an orthonormal basis of the tangent space.
* `ProductNumbers.numbers`: the components of bidegree `(0, 2)` and `(2, 0)` are zero, and the
  square of the norm of the component of bidegree `(1, 1)` is `(9 * 1) * (1 * 2)`, computed from the
  norms of `-3 dt` on `(0, 1)` and of `dx` on `(0, 2)`.
* `ProductNumbers.areaField_eq_mwedge`: the form is `(-3 dt) ∧ dx` for the wedge product `mwedge`.
* `ProductNumbers.weak_wedgeProd_linearLp`: `d (-3 t dx) = 3 dx ∧ dt`, with the squares of the norms
  6 and 18.
* `ProductNumbers.mapValuesEquiv_conj`: complex conjugation of the values.
-/

open Set Filter MeasureTheory Module Bundle
open scoped Manifold Topology ENNReal NNReal InnerProductSpace
open FormExamples ContinuousAlternatingMap

local notation "𝓡²" => ModelWithCorners.prod 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ)

namespace ProductNumbers

/-- The product metric on `ℝ × ℝ`. -/
noncomputable local instance instPlaneMetric :
    RiemannianBundle (fun z : ℝ × ℝ => TangentSpace 𝓡² z) :=
  (exists_isProdMetric 𝓘(ℝ, ℝ) ℝ 𝓘(ℝ, ℝ) ℝ).choose

theorem isProdMetric_plane : IsProdMetric 𝓘(ℝ, ℝ) ℝ 𝓘(ℝ, ℝ) ℝ :=
  (exists_isProdMetric 𝓘(ℝ, ℝ) ℝ 𝓘(ℝ, ℝ) ℝ).choose_spec.1

local instance : IsContinuousRiemannianBundle (ℝ × ℝ) (fun z : ℝ × ℝ => TangentSpace 𝓡² z) :=
  (exists_isProdMetric 𝓘(ℝ, ℝ) ℝ 𝓘(ℝ, ℝ) ℝ).choose_spec.2

/-- The form `3 dx ∧ dt = - 3 dt ∧ dx` on `ℝ × ℝ` with the coordinates `(t, x)`. -/
noncomputable def areaForm : (ℝ × ℝ) [⋀^Fin 2]→L[ℝ] ℝ :=
  (3 : ℝ) • oneWedge (ContinuousLinearMap.snd ℝ ℝ ℝ)
    (oneWedge (ContinuousLinearMap.fst ℝ ℝ ℝ) (constOfIsEmpty ℝ _ (Fin 0) 1))

theorem areaForm_apply (v : Fin 2 → ℝ × ℝ) :
    areaForm v = 3 * ((v 0).2 * (v 1).1 - (v 0).1 * (v 1).2) := by
  simp [areaForm, oneWedge_apply, Fin.sum_univ_two, Fin.removeNth_apply]
  ring

/-- The lengths of the two intervals are 1 and 2. -/
noncomputable def interval (k : ℕ) : Measure ℝ := volume.restrict (Ioo 0 k)

instance (k : ℕ) : IsFiniteMeasure (interval k) :=
  ⟨by rw [interval, Measure.restrict_apply_univ]; exact measure_Ioo_lt_top⟩

theorem isLocallyHaarOn_interval (k : ℕ) : IsLocallyHaarOn 𝓘(ℝ, ℝ) (Ioo 0 (k : ℝ)) (interval k) :=
  (isLocallyHaarOn_univ_of_isAddHaar volume).restrict isOpen_Ioo (subset_univ _)

/-- The standard basis `(1, 0)`, `(0, 1)` of the tangent space. -/
noncomputable def stdBasis (z : ℝ × ℝ) : Basis (Fin 2) ℝ (TangentSpace 𝓡² z) :=
  Basis.finTwoProd ℝ

theorem stdBasis_apply (z : ℝ × ℝ) (i : Fin 2) :
    stdBasis z i = ((![1, 0] i, ![0, 1] i) : ℝ × ℝ) := by
  fin_cases i
  · exact Basis.finTwoProd_zero ℝ
  · exact Basis.finTwoProd_one ℝ

/-- The standard basis is orthonormal for the product metric. -/
theorem orthonormal_stdBasis (z : ℝ × ℝ) : Orthonormal ℝ (stdBasis z) := by
  refine orthonormal_iff_ite.2 fun i j => ?_
  rw [stdBasis_apply, stdBasis_apply]
  refine (isProdMetric_plane z.1 z.2 _ _ _ _).trans ?_
  change ![(1 : ℝ), 0] j * ![(1 : ℝ), 0] i + ![(0 : ℝ), 1] j * ![(0 : ℝ), 1] i = _
  fin_cases i <;> fin_cases j <;> simp

/-- The form `3 dx ∧ dt` at every point. -/
noncomputable def areaField (z : ℝ × ℝ) : TangentSpace 𝓡² z [⋀^Fin 2]→L[ℝ] ℝ := areaForm

/-- The norm of the form at a point, computed in the standard basis: `(9 + 9) / 2 = 3²`. -/
theorem formNorm_areaField (z : ℝ × ℝ) : formNorm (areaField z) = 3 := by
  let b := (stdBasis z).toOrthonormalBasis (orthonormal_stdBasis z)
  have hb (i : Fin 2 → Fin 2) : areaField z (b ∘ i) =
      3 * (![0, 1] (i 0) * ![1, 0] (i 1) - ![1, 0] (i 0) * ![0, 1] (i 1)) := by
    have h (k : Fin 2) : b (i k) = ((![1, 0] (i k), ![0, 1] (i k)) : ℝ × ℝ) :=
      (congrFun (Basis.coe_toOrthonormalBasis _ _) (i k)).trans (stdBasis_apply z (i k))
    refine (areaForm_apply _).trans ?_
    rw [Function.comp_apply, Function.comp_apply, h, h]
  rw [← sq_eq_sq₀ (formNorm_nonneg _) (by norm_num), formNorm_sq_eq ℝ b]
  simp_rw [hb]
  rw [← (piFinTwoEquiv fun _ => Fin 2).symm.sum_comp, Fintype.sum_prod_type]
  simp [Fin.sum_univ_two]
  norm_num

/-- The form `c dt` at every point of the line. -/
noncomputable def lineField (c x : ℝ) : TangentSpace 𝓘(ℝ, ℝ) x [⋀^Fin 1]→L[ℝ] ℝ := c • dt

/-- `3 dx ∧ dt = (-3 dt) ∧ dx`: the wedge product of the library, for the forms on the factors. -/
theorem areaField_eq_mwedge : areaField = mwedge
    (mpullbackForm 𝓡² 𝓘(ℝ, ℝ) Prod.fst (lineField (-3)))
    (mpullbackForm 𝓡² 𝓘(ℝ, ℝ) Prod.snd (lineField 1)) := by
  funext z
  refine ContinuousAlternatingMap.ext fun (v : Fin 2 → ℝ × ℝ) => (areaForm_apply v).trans ?_
  refine Eq.trans ?_ (congrArg₂ (fun (α β : (ℝ × ℝ) [⋀^Fin 1]→L[ℝ] ℝ) => wedge α β v)
    (mpullbackForm_fst_apply (J := 𝓘(ℝ, ℝ)) (I := 𝓘(ℝ, ℝ)) (lineField (-3)) z)
    (mpullbackForm_snd_apply (J := 𝓘(ℝ, ℝ)) (I := 𝓘(ℝ, ℝ)) (lineField 1) z)).symm
  refine Eq.trans ?_ (wedge_one_apply _ _ v).symm
  have h1 (w : Fin 1 → ℝ × ℝ) : ((-3 : ℝ) • dt).compContinuousLinearMap
      (ContinuousLinearMap.fst ℝ ℝ ℝ) w = -3 * (w 0).1 := congrArg (-3 * ·) (dt_apply _)
  have h2 (w : Fin 1 → ℝ × ℝ) : ((1 : ℝ) • dt).compContinuousLinearMap
      (ContinuousLinearMap.snd ℝ ℝ ℝ) w = 1 * (w 0).2 := congrArg (1 * ·) (dt_apply _)
  rw [Fin.sum_univ_two]
  refine Eq.trans ?_ (congrArg₂ (· + ·) (congrArg₂ (fun r s : ℝ => (-1) ^ 0 • r • s)
    (h1 ![v 0]) (h2 _)) (congrArg₂ (fun r s : ℝ => (-1) ^ 1 • r • s) (h1 ![v 1]) (h2 _))).symm
  simp [Fin.removeNth_apply]
  ring

theorem memLpForm_lineField (k : ℕ) (c : ℝ) : MemLpForm 𝓘(ℝ, ℝ) (lineField c) 2 (interval k) :=
  memLpForm_smul_dt (memLp_const c)

/-- The form `c dt` in `L²` on the interval `(0, k)`. -/
noncomputable def lineLp (k : ℕ) (c : ℝ) : LpForm 𝓘(ℝ, ℝ) ℝ 1 2 (interval k) :=
  (memLpForm_lineField k c).toLp

theorem memLpForm_areaField :
    MemLpForm 𝓡² areaField 2 ((interval 1).prod (interval 2)) := by
  constructor
  · rw [areaField_eq_mwedge]
    exact ((memLpForm_lineField 1 (-3)).aestronglyMeasurable.mpullbackForm_fst).mwedge
      (memLpForm_lineField 2 1).aestronglyMeasurable.mpullbackForm_snd
  · simp only [formNorm_areaField]
    exact memLp_const 3

/-- The form `3 dx ∧ dt` in `L²` on the rectangle `(0, 1) × (0, 2)`. -/
noncomputable def areaLp : LpForm 𝓡² ℝ 2 2 ((interval 1).prod (interval 2)) :=
  memLpForm_areaField.toLp

/-- `‖3 dx ∧ dt‖² = 9 * 1 * 2`, computed from the definition of the norm. -/
theorem norm_sq_areaLp : ‖areaLp‖ ^ 2 = 18 := by
  rw [← real_inner_self_eq_norm_sq, areaLp, LpForm.inner_toLp]
  have h (z : ℝ × ℝ) : formInner ℝ (areaField z) (areaField z) = 9 := by
    refine (formInner_self (𝕜 := ℝ) (areaField z)).trans ?_
    rw [formNorm_areaField]
    norm_num
  simp only [h]
  rw [integral_const, ← univ_prod_univ, measureReal_prod_prod, measureReal_def, measureReal_def,
    interval, interval, Measure.restrict_apply_univ, Measure.restrict_apply_univ, Real.volume_Ioo,
    Real.volume_Ioo]
  norm_num

theorem coeFn_component_areaField : ∀ᵐ t ∂interval 1, ∀ b : Fin 1 → ℝ, ∀ᵐ x ∂interval 2,
    ∀ a : Fin 1 → ℝ, (LpForm.prodEquiv ℝ 2 ℝ isProdMetric_plane (isLocallyHaarOn_interval 1)
      (isLocallyHaarOn_interval 2) areaLp ⟨(1, 1), by simp⟩ t b :
        LpForm 𝓘(ℝ, ℝ) ℝ 1 2 (interval 2)) x a = -3 * (b 0 * a 0) := by
  have h : ∀ᵐ z ∂(interval 1).prod (interval 2), areaLp z = areaField z := LpForm.coeFn_toLp _
  filter_upwards [LpForm.coeFn_prodEquiv (𝕜 := ℝ) isProdMetric_plane (isLocallyHaarOn_interval 1)
    (isLocallyHaarOn_interval 2) areaLp ⟨(1, 1), by simp⟩, Measure.ae_ae_of_ae_prod h]
      with t h1 h2 b
  filter_upwards [h1 b, h2] with x h3 h4 a
  refine (congrArg (fun T : ℝ [⋀^Fin 1]→L[ℝ] ℝ => T a) h3).trans ?_
  refine (formBidegree_apply _ _ _ _ _ _).trans ?_
  refine (congrArg (fun T : (ℝ × ℝ) [⋀^Fin 2]→L[ℝ] ℝ => T _) h4).trans ?_
  refine (areaForm_apply _).trans ?_
  change 3 * ((0 : ℝ) * 0 - b 0 * a 0) = _
  ring

private theorem formInner_of_eq_smul_dt {ω : ∀ x : ℝ, TangentSpace 𝓘(ℝ, ℝ) x [⋀^Fin 1]→L[ℝ] ℝ}
    {c x : ℝ} (h : ω x = c • dt) : formInner ℝ (ω x) (ω x) = c * c :=
  (formInner_tangentSpace ω ω x).trans ((congrArg (fun a : ℝ [⋀^Fin 1]→L[ℝ] ℝ =>
    formInner ℝ a a) h).trans (formInner_smul_dt c c))

/-- `‖c dt‖² = c² k` on the interval `(0, k)`. -/
theorem norm_sq_lineLp (k : ℕ) (c : ℝ) : ‖lineLp k c‖ ^ 2 = c ^ 2 * k := by
  have h (x : ℝ) : formInner ℝ (lineField c x) (lineField c x) = c * c :=
    formInner_of_eq_smul_dt rfl
  rw [← real_inner_self_eq_norm_sq, lineLp, LpForm.inner_toLp]
  simp only [h]
  rw [integral_const, measureReal_def, interval, Measure.restrict_apply_univ, Real.volume_Ioo,
    sub_zero, ENNReal.toReal_ofReal k.cast_nonneg, smul_eq_mul, mul_comm, sq]

/-- The form on the rectangle is the product of `-3 dt` and `dx`. -/
theorem areaLp_eq_wedgeProd : areaLp = LpForm.wedgeProd isProdMetric_plane
    (isLocallyHaarOn_interval 1) (isLocallyHaarOn_interval 2) (lineLp 1 (-3)) (lineLp 2 1) := by
  refine LpForm.ext ?_
  have h1 : ∀ᵐ t ∂interval 1, lineLp 1 (-3) t = lineField (-3) t := LpForm.coeFn_toLp _
  have h2 : ∀ᵐ x ∂interval 2, lineLp 2 1 x = lineField 1 x := LpForm.coeFn_toLp _
  filter_upwards [LpForm.coeFn_toLp memLpForm_areaField, LpForm.coeFn_wedgeProd (𝕜 := ℝ)
    (hg := isProdMetric_plane) (hν := isLocallyHaarOn_interval 1)
    (hμ := isLocallyHaarOn_interval 2) (lineLp 1 (-3)) (lineLp 2 1),
    Measure.quasiMeasurePreserving_fst.ae h1, Measure.quasiMeasurePreserving_snd.ae h2]
      with z h3 h4 h5 h6
  refine h3.trans (Eq.trans ?_ h4.symm)
  refine (congrFun areaField_eq_mwedge z).trans ?_
  refine congrArg₂ (fun (α β : (ℝ × ℝ) [⋀^Fin 1]→L[ℝ] ℝ) => wedge α β) ?_ ?_
  · rw [mpullbackForm_fst_apply, mpullbackForm_fst_apply, h5]
  · rw [mpullbackForm_snd_apply, mpullbackForm_snd_apply, h6]

/-- **The components of `3 dx ∧ dt` and their norms.** The component of bidegree `(1, 1)` is
`-3 dt ⊗ dx`; the other two are zero. The square of the norm of `-3 dt ⊗ dx`, a form on `(0, 1)`
with values in the `L²` forms on `(0, 2)`, is `(9 * 1) * (1 * 2)`, by the norms of the two factors.
This agrees with the square of the norm of the form on the rectangle. -/
theorem numbers :
    let c (q p : ℕ) := LpForm.component ℝ isProdMetric_plane (isLocallyHaarOn_interval 1)
      (isLocallyHaarOn_interval 2) q p areaLp
    c 0 2 = 0 ∧ c 2 0 = 0 ∧ ‖c 1 1‖ ^ 2 = (9 * 1) * (1 * 2) ∧
      ‖areaLp‖ ^ 2 = 0 + (9 * 1) * (1 * 2) + 0 := by
  intro c
  have h1 : c 1 1 = LpForm.mapValues (ContinuousLinearMap.toSpanSingleton ℝ (lineLp 2 1))
      (lineLp 1 (-3)) := by
    rw [← LpForm.component_wedgeProd (hg := isProdMetric_plane)
      (hν := isLocallyHaarOn_interval 1) (hμ := isLocallyHaarOn_interval 2), ← areaLp_eq_wedgeProd]
  refine ⟨?_, ?_, ?_, by rw [norm_sq_areaLp]; norm_num⟩
  · exact (congrArg _ areaLp_eq_wedgeProd).trans (LpForm.component_wedgeProd_of_ne _ _ (by simp))
  · exact (congrArg _ areaLp_eq_wedgeProd).trans (LpForm.component_wedgeProd_of_ne _ _ (by simp))
  · rw [h1, LpForm.norm_mapValues_toSpanSingleton, mul_pow, norm_sq_lineLp, norm_sq_lineLp]
    norm_num

/-! ### The derivative of a product -/

/-- The function `c t` on the line, as a form of degree 0. -/
noncomputable def linearField (c t : ℝ) : TangentSpace 𝓘(ℝ, ℝ) t [⋀^Fin 0]→L[ℝ] ℝ :=
  FormExamples.const ℝ (c * t)

theorem memLpForm_linearField (k : ℕ) (c : ℝ) :
    MemLpForm 𝓘(ℝ, ℝ) (linearField c) 2 (interval k) := by
  refine memLpForm_const_comp (MemLp.of_bound (by fun_prop) (|c| * k) ?_)
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos ht.1]
  gcongr
  exact ht.2.le

/-- The function `c t` in `L²` on the interval `(0, k)`. -/
noncomputable def linearLp (k : ℕ) (c : ℝ) : LpForm 𝓘(ℝ, ℝ) ℝ 0 2 (interval k) :=
  (memLpForm_linearField k c).toLp

/-- `d (c t) = c dt`. -/
theorem weak_linearLp (k : ℕ) (c : ℝ) :
    MHasWeakExtDeriv 𝓘(ℝ, ℝ) (Ioo 0 (k : ℝ)) (linearLp k c) (lineLp k c) := by
  have h : MHasWeakExtDeriv 𝓘(ℝ, ℝ) univ (linearField c) (lineField c) :=
    (mhasWeakExtDeriv_const_comp (u := fun t => c * t) (by fun_prop)).congr (fun _ _ => rfl)
      fun t _ => congrArg (· • dt) (by simp)
  refine (h.mono (subset_univ _) isOpen_Ioo).congr_ae (isLocallyHaarOn_interval k) subset_rfl ?_ ?_
  · exact (LpForm.coeFn_toLp (memLpForm_linearField k c)).mono fun t ht _ => ht.symm
  · exact (LpForm.coeFn_toLp (memLpForm_lineField k c)).mono fun t ht _ => ht.symm

/-- `‖c t‖² = c² k³ / 3` on the interval `(0, k)`. -/
theorem norm_sq_linearLp (k : ℕ) (c : ℝ) : ‖linearLp k c‖ ^ 2 = c ^ 2 * (k ^ 3 / 3) := by
  rw [← real_inner_self_eq_norm_sq, linearLp, LpForm.inner_toLp]
  have h (t : ℝ) : formInner ℝ (linearField c t) (linearField c t) = c ^ 2 * t ^ 2 :=
    ((formInner_tangentSpace (linearField c) (linearField c) t).trans (formInner_const _ _)).trans
      (by ring)
  simp only [h]
  rw [interval, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le k.cast_nonneg,
    intervalIntegral.integral_const_mul, integral_pow]
  norm_num

/-- **`d (-3 t dx) = -3 dt ∧ dx = 3 dx ∧ dt`** on the rectangle, by the rule for the product with a
closed form. The square of the norm of `-3 t dx` is `(9 * 1 / 3) * 2 = 6`, and that of the
derivative is 18. -/
theorem weak_wedgeProd_linearLp :
    let u : LpForm 𝓡² ℝ 1 2 ((interval 1).prod (interval 2)) :=
      LpForm.wedgeProd isProdMetric_plane (isLocallyHaarOn_interval 1) (isLocallyHaarOn_interval 2)
        (linearLp 1 (-3)) (lineLp 2 1)
    MHasWeakExtDeriv 𝓡² (Ioo 0 ((1 : ℕ) : ℝ) ×ˢ Ioo 0 ((2 : ℕ) : ℝ)) u areaLp ∧ ‖u‖ ^ 2 = 6 := by
  intro u
  have h : MHasWeakExtDeriv 𝓘(ℝ, ℝ) (Ioo 0 ((2 : ℕ) : ℝ)) (lineLp 2 1) fun _ => 0 :=
    (weak_linearLp 2 1).weak_dd
  constructor
  · rw [areaLp_eq_wedgeProd]
    exact LpForm.mhasWeakExtDeriv_wedgeProd isProdMetric_plane _ _ (weak_linearLp 1 (-3))
      ((LpForm.mem_l2Closed_iff (𝕜 := ℝ) (isLocallyHaarOn_interval 2)).2 h)
  · rw [LpForm.norm_wedgeProd, mul_pow, norm_sq_linearLp, norm_sq_lineLp]
    norm_num

/-! ### Values: an isometry of the coefficients -/

/-- **Complex conjugation of the values** is an isometry of the `L²` forms with values in `ℂ`. It
maps `i dt` to `-i dt`; the norm of `i dt` on the interval of length 4 is 2. -/
theorem mapValuesEquiv_conj :
    let u : LpForm 𝓘(ℝ, ℝ) ℂ 1 2 (interval 4) :=
      LpForm.mapValues (ContinuousLinearMap.toSpanSingleton ℝ Complex.I) (lineLp 4 1)
    LpForm.mapValuesEquiv Complex.conjLIE u = -u ∧ ‖u‖ = 2 := by
  intro u
  constructor
  · rw [LpForm.mapValuesEquiv_apply, ← LpForm.mapValues_comp, ← neg_one_smul ℝ u,
      ← LpForm.mapValues_smul_apply]
    refine congrArg (LpForm.mapValues · _) (ContinuousLinearMap.ext fun c => ?_)
    change (starRingEnd ℂ) (c • Complex.I) = (-1 : ℝ) • c • Complex.I
    simp
  · refine (LpForm.norm_mapValues_toSpanSingleton _ _).trans ?_
    rw [Complex.norm_I, mul_one, ← sq_eq_sq₀ (norm_nonneg _) zero_le_two, norm_sq_lineLp]
    norm_num

end ProductNumbers
