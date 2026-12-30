/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Hodge.HomotopyLp
import Geomlib.Manifold.L2.Comparison

/-!
# Dilations of a Euclidean space, acting on forms in `L²`

Let `V` be a Euclidean space of dimension `d`, `s > 0`, and let `O`, `O'` be sets with `O' = s O`.
The dilation `(D_s u) (x) = s ^ (d / 2) u (s x)` maps forms on `O'` to forms on `O`. The factor
does not depend on the degree, so `D_s` is unitary in all degrees at once, and `d D_s = s D_s d`.

* `LpForm.dilation`: `D_s` as a linear isometry from the forms in `L²(O')` onto those in `L²(O)`.
  Its inverse is the dilation by `s⁻¹`: `LpForm.dilation_dilation_inv`.
* `MHasWeakExtDeriv.dilateForm`, `LpForm.mhasWeakExtDeriv_dilation`: **`d (D_s u) = s D_s (du)`**
  for the weak exterior derivative.
* `isLocalDiffeoHomotopyOn_dilation`: on an open set `Q` with `r Q ⊆ Q` for all `r > 0` the
  dilations are homotopic to the identity through local diffeomorphisms.
* `LpForm.dilation_sub_mem_locExact`: **the action on classes.** If `u` on `O' ⊆ Q` has the class of
  a closed form `ω` on `Q`, then `D_s u` has on `O` the class of `s ^ (d / 2 - n) ω`, where `n` is
  the degree.

In dimension 4 the factor in the degree `n` is `s ^ (2 - n)`: see the examples at the end.

The same dilation for functions on all of `V`, together with the operators of first order, is
`MeasureTheory.Lp.dilation` in `Geomlib.Operators.FirstOrderSymmetry`. As there, the factor
`s ^ (d / 2)` is written as `√(s ^ d)`.
-/

open Set Filter MeasureTheory Module Bundle
open scoped Manifold Topology ENNReal

local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {n : ℕ} {s : ℝ} {O O' Q : Set V}

/-! ### The dilation of forms -/

/-- `(D_s u) (x) = s ^ (d / 2) u (s x)`, where `d` is the dimension of `V`. -/
noncomputable def dilateForm (s : ℝ) (u : V → V [⋀^Fin n]→L[ℝ] F) (x : V) : V [⋀^Fin n]→L[ℝ] F :=
  √(s ^ finrank ℝ V) • u (s • x)

theorem mfderiv_const_smul_id (s : ℝ) (x : V) :
    (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (s • · : V → V) x : V →L[ℝ] V) = s • ContinuousLinearMap.id ℝ V :=
  ((hasFDerivAt_id (𝕜 := ℝ) x).const_smul s).hasMFDerivAt.mfderiv

theorem bijective_mfderiv_const_smul_id (hs : s ≠ 0) (x : V) :
    Function.Bijective (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (s • · : V → V) x) := by
  have h1 : Function.Bijective (s • ContinuousLinearMap.id ℝ V) := MulAction.bijective₀ hs
  rw [← mfderiv_const_smul_id s x] at h1
  exact h1

/-- The pullback of a form of degree `n` under `x ↦ s x` is `x ↦ s ^ n u (s x)`. -/
theorem mpullbackForm_const_smul (s : ℝ) (u : V → V [⋀^Fin n]→L[ℝ] F) (x : V) :
    (mpullbackForm 𝓘(ℝ, V) 𝓘(ℝ, V) (s • ·) u x : V [⋀^Fin n]→L[ℝ] F) = s ^ n • u (s • x) := by
  refine ContinuousAlternatingMap.ext fun v => ?_
  refine (congrArg (u (s • x)) (funext fun i =>
    congrArg (fun L : V →L[ℝ] V => L (v i)) (mfderiv_const_smul_id s x))).trans ?_
  refine ((u (s • x)).toAlternatingMap.toMultilinearMap.map_smul_univ (fun _ => s) v).trans ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rfl

/-- The dilation and the pullback differ by a factor which depends on the degree. -/
theorem dilateForm_eq_smul_mpullbackForm (hs : s ≠ 0) (u : V → V [⋀^Fin n]→L[ℝ] F) (x : V) :
    dilateForm s u x = (√(s ^ finrank ℝ V) * (s ^ n)⁻¹) •
      (mpullbackForm 𝓘(ℝ, V) 𝓘(ℝ, V) (s • ·) u x : V [⋀^Fin n]→L[ℝ] F) := by
  rw [mpullbackForm_const_smul]
  refine Eq.trans ?_ (smul_smul _ (s ^ n) (u (s • x) : V [⋀^Fin n]→L[ℝ] F)).symm
  rw [inv_mul_cancel_right₀ (pow_ne_zero n hs)]
  rfl

theorem dilateForm_dilateForm_inv (hs : 0 < s) (u : V → V [⋀^Fin n]→L[ℝ] F) (x : V) :
    dilateForm s (dilateForm s⁻¹ u) x = u x := by
  rw [dilateForm, dilateForm, inv_smul_smul₀ hs.ne', smul_smul, ← Real.sqrt_mul (by positivity),
    ← mul_pow, mul_inv_cancel₀ hs.ne', one_pow, Real.sqrt_one, one_smul]

/-! ### The weak exterior derivative -/

section deriv

variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [CompleteSpace F]

/-- **`d (D_s u) = s D_s (du)`** for the weak exterior derivative. -/
theorem MHasWeakExtDeriv.dilateForm {u : V → V [⋀^Fin n]→L[ℝ] F}
    {v : V → V [⋀^Fin (n + 1)]→L[ℝ] F} (h : MHasWeakExtDeriv 𝓘(ℝ, V) O' u v) (hs : 0 < s)
    (hO : IsOpen O) (hOO : ∀ x ∈ O, s • x ∈ O') :
    MHasWeakExtDeriv 𝓘(ℝ, V) O (dilateForm s u) (fun x => s • dilateForm s v x) := by
  have h1 := (h.pullback (I := 𝓘(ℝ, V)) (f := (s • ·)) hO
    (contDiff_const_smul s).contMDiff.contMDiffOn hOO fun x _ =>
      bijective_mfderiv_const_smul_id hs.ne' x).const_smul (√(s ^ finrank ℝ V) * (s ^ n)⁻¹)
  refine h1.congr (fun x _ => (dilateForm_eq_smul_mpullbackForm hs.ne' u x).symm) fun x _ => ?_
  refine Eq.trans ?_ (congrArg (s • ·) (dilateForm_eq_smul_mpullbackForm hs.ne' v x)).symm
  refine Eq.trans ?_ (smul_smul s _ (mpullbackForm 𝓘(ℝ, V) 𝓘(ℝ, V) (s • ·) v x :
    V [⋀^Fin (n + 1)]→L[ℝ] F)).symm
  refine congrArg (· • (mpullbackForm 𝓘(ℝ, V) 𝓘(ℝ, V) (s • ·) v x : V [⋀^Fin (n + 1)]→L[ℝ] F)) ?_
  field_simp
  ring

end deriv

/-! ### Forms in `L²` -/

section lp

variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

local notation "ν" => riemannianVolume 𝓘(ℝ, V) V

/-- The image of the volume on `O` under the dilation. -/
theorem map_const_smul_restrict (hs : 0 < s) (h : ∀ x, x ∈ O ↔ s • x ∈ O') :
    ((ν).restrict O).map (s • ·) = ENNReal.ofReal (s ^ finrank ℝ V)⁻¹ • (ν).restrict O' := by
  have h1 : O = (s • ·) ⁻¹' O' := Set.ext h
  rw [riemannianVolume_eq_volume, h1, ← (measurableEmbedding_const_smul₀ hs.ne').restrict_map,
    Measure.map_addHaar_smul _ hs.ne', Measure.restrict_smul, abs_of_pos (by positivity)]

theorem ae_const_smul_restrict (hs : 0 < s) (h : ∀ x, x ∈ O ↔ s • x ∈ O') {P : V → Prop}
    (hP : ∀ᵐ x ∂(ν).restrict O', P x) : ∀ᵐ x ∂(ν).restrict O, P (s • x) := by
  refine ae_of_ae_map (measurable_const_smul s).aemeasurable ?_
  rw [map_const_smul_restrict hs h]
  exact Measure.ae_smul_measure hP _

private theorem eLpNorm_formNorm_tangentSpace {μ : Measure V} {u : V → V [⋀^Fin n]→L[ℝ] F}
    (hu : MemLpForm 𝓘(ℝ, V) u 2 μ) :
    eLpNorm (fun x : V => formNorm (V := TangentSpace 𝓘(ℝ, V) x) (u x)) 2 μ =
      eLpNorm (fun x => (FormFibre.equivL V F n).symm (u x)) 2 μ :=
  (congrArg (eLpNorm · 2 μ) (funext (formNorm_tangentSpace u))).trans
    (eLpNorm_norm _ (memLpForm_iff_memLp.1 hu).aestronglyMeasurable)

private theorem dilateForm_aux (hs : 0 < s) (h : ∀ x, x ∈ O ↔ s • x ∈ O')
    {u : V → V [⋀^Fin n]→L[ℝ] F} (hu : MemLpForm 𝓘(ℝ, V) u 2 ((ν).restrict O')) :
    MemLpForm 𝓘(ℝ, V) (dilateForm s u) 2 ((ν).restrict O) ∧
      eLpNorm (fun x => (FormFibre.equivL V F n).symm (dilateForm s u x)) 2 ((ν).restrict O) =
        eLpNorm (fun x => (FormFibre.equivL V F n).symm (u x)) 2 ((ν).restrict O') := by
  let g (y : V) := (FormFibre.equivL V F n).symm (u y)
  have hg : MemLp g 2 ((ν).restrict O') := memLpForm_iff_memLp.1 hu
  have h1 : (fun x => (FormFibre.equivL V F n).symm (dilateForm s u x)) =
      √(s ^ finrank ℝ V) • (g ∘ (s • ·)) := funext fun x => map_smul _ _ _
  have hg' : MemLp g 2 (((ν).restrict O).map (s • ·)) := by
    rw [map_const_smul_restrict hs h]
    exact hg.smul_measure (by simp)
  have h2 : MemLp (g ∘ (s • ·)) 2 ((ν).restrict O) :=
    (memLp_map_measure_iff hg'.aestronglyMeasurable (measurable_const_smul s).aemeasurable).1 hg'
  have h4 := h2.const_smul (√(s ^ finrank ℝ V))
  rw [← h1] at h4
  refine ⟨memLpForm_iff_memLp.2 h4, ?_⟩
  rw [h1, eLpNorm_const_smul, ← eLpNorm_map_measure hg'.aestronglyMeasurable
      (measurable_const_smul s).aemeasurable, map_const_smul_restrict hs h,
    eLpNorm_smul_measure_of_ne_top (by simp) _ _ hg.aestronglyMeasurable,
    ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat,
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), ← Real.sqrt_eq_rpow, smul_eq_mul,
    ← mul_assoc, Real.eNorm_of_nonneg (by positivity), ← ENNReal.ofReal_mul (by positivity),
    Real.sqrt_inv, mul_inv_cancel₀ (by positivity), ENNReal.ofReal_one, one_mul]

theorem MemLpForm.dilateForm {u : V → V [⋀^Fin n]→L[ℝ] F}
    (hu : MemLpForm 𝓘(ℝ, V) u 2 ((ν).restrict O')) (hs : 0 < s) (h : ∀ x, x ∈ O ↔ s • x ∈ O') :
    MemLpForm 𝓘(ℝ, V) (dilateForm s u) 2 ((ν).restrict O) := (dilateForm_aux hs h hu).1

variable {𝕜 : Type*} [RCLike 𝕜] [InnerProductSpace 𝕜 F] [IsScalarTower ℝ 𝕜 F]

namespace LpForm

variable (𝕜 n F) in
private noncomputable def dilationAux (hs : 0 < s) (h : ∀ x, x ∈ O ↔ s • x ∈ O') :
    LpForm 𝓘(ℝ, V) F n 2 ((ν).restrict O') →ₗᵢ[𝕜] LpForm 𝓘(ℝ, V) F n 2 ((ν).restrict O) where
  toFun u := (u.memLpForm.dilateForm hs h).toLp
  map_add' u v := by
    refine LpForm.ext ?_
    filter_upwards [coeFn_toLp ((u + v).memLpForm.dilateForm hs h),
      coeFn_add (u.memLpForm.dilateForm hs h).toLp (v.memLpForm.dilateForm hs h).toLp,
      coeFn_toLp (u.memLpForm.dilateForm hs h), coeFn_toLp (v.memLpForm.dilateForm hs h),
      ae_const_smul_restrict hs h (coeFn_add u v)] with x h1 h2 h3 h4 h5
    rw [h1, h2, h3, h4]
    exact (congrArg (√(s ^ finrank ℝ V) • ·) h5).trans (smul_add _ _ _)
  map_smul' c u := by
    refine LpForm.ext ?_
    filter_upwards [coeFn_toLp ((c • u).memLpForm.dilateForm hs h),
      coeFn_smul c (u.memLpForm.dilateForm hs h).toLp, coeFn_toLp (u.memLpForm.dilateForm hs h),
      ae_const_smul_restrict hs h (coeFn_smul c u)] with x h1 h2 h3 h5
    rw [RingHom.id_apply, h1, h2, h3]
    exact (congrArg (√(s ^ finrank ℝ V) • ·) h5).trans
      (smul_comm (√(s ^ finrank ℝ V)) c (u (s • x) : V [⋀^Fin n]→L[ℝ] F))
  norm_map' u := by
    have h1 := dilateForm_aux hs h u.memLpForm
    rw [LpForm.norm_def u]
    refine (LpForm.norm_toLp _).trans (congrArg _ ?_)
    exact (eLpNorm_formNorm_tangentSpace h1.1).trans
      (h1.2.trans (eLpNorm_formNorm_tangentSpace u.memLpForm).symm)

private theorem coeFn_dilationAux (hs : 0 < s) (h : ∀ x, x ∈ O ↔ s • x ∈ O')
    (u : LpForm 𝓘(ℝ, V) F n 2 ((ν).restrict O')) :
    ∀ᵐ x ∂(ν).restrict O, dilationAux F n 𝕜 hs h u x = dilateForm s u x := coeFn_toLp _

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem mem_iff_inv_smul_mem (hs : 0 < s) (h : ∀ x, x ∈ O ↔ s • x ∈ O') (x : V) :
    x ∈ O' ↔ s⁻¹ • x ∈ O := by rw [h, smul_inv_smul₀ hs.ne']

private theorem dilationAux_inv (hs : 0 < s) (h : ∀ x, x ∈ O ↔ s • x ∈ O')
    (h' : ∀ x, x ∈ O' ↔ s⁻¹ • x ∈ O) (u : LpForm 𝓘(ℝ, V) F n 2 ((ν).restrict O)) :
    dilationAux F n 𝕜 hs h (dilationAux F n 𝕜 (inv_pos.2 hs) h' u) = u := by
  refine LpForm.ext ?_
  filter_upwards [coeFn_dilationAux (𝕜 := 𝕜) hs h (dilationAux F n 𝕜 (inv_pos.2 hs) h' u),
    ae_const_smul_restrict hs h (coeFn_dilationAux (𝕜 := 𝕜) (inv_pos.2 hs) h' u)] with x h1 h2
  exact h1.trans ((congrArg (√(s ^ finrank ℝ V) • ·) h2).trans (dilateForm_dilateForm_inv hs _ x))

variable (𝕜 n F) in
/-- **The dilation** `D_s`, `(D_s u) (x) = s ^ (d / 2) u (s x)`, as a unitary map from the forms in
`L²(O')` to the forms in `L²(O)`, where `O' = s O`. -/
noncomputable def dilation (hs : 0 < s) (h : ∀ x, x ∈ O ↔ s • x ∈ O') :
    LpForm 𝓘(ℝ, V) F n 2 ((ν).restrict O') ≃ₗᵢ[𝕜] LpForm 𝓘(ℝ, V) F n 2 ((ν).restrict O) where
  toLinearEquiv := .ofLinearMap (dilationAux F n 𝕜 hs h).toLinearMap
    (dilationAux F n 𝕜 (inv_pos.2 hs) (mem_iff_inv_smul_mem hs h)).toLinearMap
    (LinearMap.ext (dilationAux_inv hs h _)) (LinearMap.ext fun u => by
      have h1 := dilationAux_inv (F := F) (n := n) (𝕜 := 𝕜) (inv_pos.2 hs)
        (mem_iff_inv_smul_mem hs h) (fun x => by rw [inv_inv]; exact h x) u
      simp only [inv_inv] at h1
      exact h1)
  norm_map' := (dilationAux F n 𝕜 hs h).norm_map

theorem coeFn_dilation (hs : 0 < s) (h : ∀ x, x ∈ O ↔ s • x ∈ O')
    (u : LpForm 𝓘(ℝ, V) F n 2 ((ν).restrict O')) :
    ∀ᵐ x ∂(ν).restrict O, dilation F n 𝕜 hs h u x = dilateForm s u x := coeFn_toLp _

/-- The inverse of `D_s` is the dilation by `s⁻¹`. -/
theorem dilation_dilation_inv (hs : 0 < s) (h : ∀ x, x ∈ O ↔ s • x ∈ O')
    (h' : ∀ x, x ∈ O' ↔ s⁻¹ • x ∈ O) (u : LpForm 𝓘(ℝ, V) F n 2 ((ν).restrict O)) :
    dilation F n 𝕜 hs h (dilation F n 𝕜 (inv_pos.2 hs) h' u) = u := dilationAux_inv hs h h' u

/-- **`d (D_s u) = s D_s (du)`** for forms in `L²` with a weak exterior derivative in `L²`. -/
theorem mhasWeakExtDeriv_dilation [CompleteSpace F] (hs : 0 < s) (h : ∀ x, x ∈ O ↔ s • x ∈ O')
    (hO : IsOpen O)
    {u : LpForm 𝓘(ℝ, V) F n 2 ((ν).restrict O')} {v : LpForm 𝓘(ℝ, V) F (n + 1) 2 ((ν).restrict O')}
    (hu : MHasWeakExtDeriv 𝓘(ℝ, V) O' u v) : MHasWeakExtDeriv 𝓘(ℝ, V) O (dilation F n 𝕜 hs h u)
      (((s : 𝕜) • dilation F (n + 1) 𝕜 hs h v :) :
        LpForm 𝓘(ℝ, V) F (n + 1) 2 ((ν).restrict O)) := by
  refine (hu.dilateForm hs hO fun x hx => (h x).1 hx).congr_ae isLocallyHaarOn_riemannianVolume
    (subset_univ _) ((ae_restrict_iff' hO.measurableSet).1
      ((coeFn_dilation (𝕜 := 𝕜) hs h u).mono fun _ hx => hx.symm))
    ((ae_restrict_iff' hO.measurableSet).1 ?_)
  filter_upwards [coeFn_smul (s : 𝕜) (dilation F (n + 1) 𝕜 hs h v),
    coeFn_dilation (𝕜 := 𝕜) hs h v] with x h1 h2
  rw [h1, h2]
  exact (algebraMap_smul 𝕜 s (dilateForm s v x : V [⋀^Fin (n + 1)]→L[ℝ] F)).symm

/-! ### The action on classes -/

section classes

variable [CompleteSpace F]

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- On an open set `Q` with `r Q ⊆ Q` for all `r > 0`, for example `V` or `V ∖ {0}`, the dilations
are homotopic to the identity through local diffeomorphisms. -/
theorem _root_.isLocalDiffeoHomotopyOn_dilation (hs : 0 < s) (hQo : IsOpen Q)
    (hQ : ∀ r : ℝ, 0 < r → ∀ x ∈ Q, r • x ∈ Q) : IsLocalDiffeoHomotopyOn 𝓘(ℝ, V) 𝓘(ℝ, V)
      (fun p : ℝ × V => (1 + p.1 * (s - 1)) • p.2) Q Q := by
  have h1 (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : 0 < 1 + t * (s - 1) := by
    nlinarith [ht.1, ht.2, mul_nonneg ht.1 hs.le]
  have h2 : ContDiff ℝ 2 fun p : ℝ × V => (1 + p.1 * (s - 1)) • p.2 := by fun_prop
  exact
    { isOpen_source := hQo
      isOpen_target := hQo
      exists_contMDiffOn := ⟨univ, isOpen_univ, subset_univ _,
        (h2.contMDiff.comp (contMDiff_fst.prodMk_space contMDiff_snd)).contMDiffOn⟩
      mapsTo := fun p hp => hQ (1 + p.1 * (s - 1)) (h1 p.1 hp.1) p.2 hp.2
      bijective := fun t ht x _ => bijective_mfderiv_const_smul_id (h1 t ht).ne' x }

variable {u ω : ∀ x : V, TangentSpace 𝓘(ℝ, V) x [⋀^Fin n]→L[ℝ] F} {hO : IsOpen O} {hO' : IsOpen O'}
  {hQ : IsOpen Q}

theorem mpullbackForm_const_smul_mem_locClosed (hs : 0 < s) (h : ∀ x ∈ O, s • x ∈ O')
    (hu : u ∈ locClosed 𝓘(ℝ, V) F n (ν) 𝕜 hO') :
    mpullbackForm 𝓘(ℝ, V) 𝓘(ℝ, V) (s • ·) u ∈ locClosed 𝓘(ℝ, V) F n (ν) 𝕜 hO :=
  ⟨hu.1.mpullbackForm isLocallyHaarOn_riemannianVolume hO' (subset_univ _)
    isLocallyHaarOn_riemannianVolume hO (subset_univ _)
    (contDiff_const_smul s).contMDiff.contMDiffOn h
      (fun x _ => bijective_mfderiv_const_smul_id hs.ne' x) one_le_two,
    (hu.2.pullback hO (contDiff_const_smul s).contMDiff.contMDiffOn h
      fun x _ => bijective_mfderiv_const_smul_id hs.ne' x).congr (fun _ _ => rfl) fun _ _ => rfl⟩

theorem mpullbackForm_const_smul_mem_locExact (hs : 0 < s) (h : ∀ x, x ∈ O ↔ s • x ∈ O')
    (hu : u ∈ locExact 𝓘(ℝ, V) F (ν) 𝕜 hO' n) :
    mpullbackForm 𝓘(ℝ, V) 𝓘(ℝ, V) (s • ·) u ∈ locExact 𝓘(ℝ, V) F (ν) 𝕜 hO n := by
  cases n with
  | zero =>
    have h1 := ae_const_smul_restrict hs h ((ae_restrict_iff' hO'.measurableSet).2 hu)
    refine ((ae_restrict_iff' hO.measurableSet).1 h1).mono fun x hx hxO => ?_
    refine (mpullbackForm_const_smul s u x).trans ?_
    exact (congrArg ((s ^ 0) • ·) (hx hxO)).trans (smul_zero (A := V [⋀^Fin 0]→L[ℝ] F) (s ^ 0))
  | succ n =>
    obtain ⟨h1, v, h2, h3⟩ := hu
    have h0 := (contDiff_const_smul (𝕜 := ℝ) (F := V) (n := 1) s).contMDiff.contMDiffOn (s := O)
    have h4 {k : ℕ} {w : V → V [⋀^Fin k]→L[ℝ] F} (hw : LocMemLpFormOn 𝓘(ℝ, V) w 2 (ν) O') :=
      hw.mpullbackForm isLocallyHaarOn_riemannianVolume hO' (subset_univ _)
        isLocallyHaarOn_riemannianVolume hO (subset_univ _) h0 (fun x hx => (h x).1 hx)
        (fun x _ => bijective_mfderiv_const_smul_id hs.ne' x) one_le_two
    exact ⟨h4 h1, _, h4 h2, h3.pullback hO (contDiff_const_smul s).contMDiff.contMDiffOn
      (fun x hx => (h x).1 hx) fun x _ => bijective_mfderiv_const_smul_id hs.ne' x⟩

/-- The pullback under a dilation has the same class: if `u` on `O'` has the class of the closed
form `ω` on `Q`, then so has the pullback of `u` on `O`. -/
theorem mpullbackForm_const_smul_sub_mem_locExact (hs : 0 < s) (h : ∀ x, x ∈ O ↔ s • x ∈ O')
    (hQs : ∀ r : ℝ, 0 < r → ∀ x ∈ Q, r • x ∈ Q) (hOQ : O ⊆ Q)
    (hω : ω ∈ locClosed 𝓘(ℝ, V) F n (ν) 𝕜 hQ)
    (hu : u - ω ∈ locExact 𝓘(ℝ, V) F (ν) 𝕜 hO' n) :
    mpullbackForm 𝓘(ℝ, V) 𝓘(ℝ, V) (s • ·) u - ω ∈ locExact 𝓘(ℝ, V) F (ν) 𝕜 hO n := by
  have h1 := (isLocalDiffeoHomotopyOn_dilation hs hQ hQs).mpullbackForm_sub_mem_locExact
    isLocallyHaarOn_riemannianVolume (subset_univ _) isLocallyHaarOn_riemannianVolume
    (subset_univ _) hω
  simp only [one_mul, zero_mul, add_zero, add_sub_cancel, one_smul] at h1
  rw [show mpullbackForm 𝓘(ℝ, V) 𝓘(ℝ, V) (fun x : V => x) ω = ω from mpullbackForm_id _] at h1
  have h2 := add_mem (mpullbackForm_const_smul_mem_locExact (hO := hO) hs h hu)
    (locExact_mono hO hOQ n h1)
  rwa [show mpullbackForm 𝓘(ℝ, V) 𝓘(ℝ, V) (s • ·) (u - ω) =
    mpullbackForm 𝓘(ℝ, V) 𝓘(ℝ, V) (s • ·) u - mpullbackForm 𝓘(ℝ, V) 𝓘(ℝ, V) (s • ·) ω from rfl,
    sub_add_sub_cancel] at h2

/-- **The class of `D_s u`.** Let `Q` be an open set with `r Q ⊆ Q` for all `r > 0`, and let `u`
have on `O' ⊆ Q` the class of the closed form `ω` on `Q`. Then `D_s u` has on `O = s⁻¹ O'` the class
of `s ^ (d / 2 - n) ω`, where `d` is the dimension and `n` the degree. -/
theorem dilation_sub_mem_locExact (hs : 0 < s) (h : ∀ x, x ∈ O ↔ s • x ∈ O')
    (hQs : ∀ r : ℝ, 0 < r → ∀ x ∈ Q, r • x ∈ Q) (hOQ : O ⊆ Q)
    (hω : ω ∈ locClosed 𝓘(ℝ, V) F n (ν) 𝕜 hQ) (u : LpForm 𝓘(ℝ, V) F n 2 ((ν).restrict O'))
    (hu : (u : ∀ x : V, TangentSpace 𝓘(ℝ, V) x [⋀^Fin n]→L[ℝ] F) - ω ∈
      locExact 𝓘(ℝ, V) F (ν) 𝕜 hO' n) :
    (dilation F n 𝕜 hs h u : ∀ x : V, TangentSpace 𝓘(ℝ, V) x [⋀^Fin n]→L[ℝ] F) -
      ((√(s ^ finrank ℝ V) * (s ^ n)⁻¹ : ℝ) : 𝕜) • ω ∈ locExact 𝓘(ℝ, V) F (ν) 𝕜 hO n := by
  set c : ℝ := √(s ^ finrank ℝ V) * (s ^ n)⁻¹
  have h1 := Submodule.smul_mem _ (c : 𝕜)
    (mpullbackForm_const_smul_sub_mem_locExact (hO := hO) hs h hQs hOQ hω hu)
  have h2 : (dilation F n 𝕜 hs h u : ∀ x : V, TangentSpace 𝓘(ℝ, V) x [⋀^Fin n]→L[ℝ] F) -
      (c : 𝕜) • mpullbackForm 𝓘(ℝ, V) 𝓘(ℝ, V) (s • ·) u ∈ locExact 𝓘(ℝ, V) F (ν) 𝕜 hO n := by
    refine mem_locExact_of_ae_eq_zero isLocallyHaarOn_riemannianVolume (subset_univ _) ?_
    refine ((ae_restrict_iff' hO.measurableSet).1 (coeFn_dilation (𝕜 := 𝕜) hs h u)).mono
      fun x hx hxO => sub_eq_zero.2 ((hx hxO).trans ?_)
    exact (dilateForm_eq_smul_mpullbackForm hs.ne' _ x).trans (algebraMap_smul 𝕜 c
      (mpullbackForm 𝓘(ℝ, V) 𝓘(ℝ, V) (s • ·) u x : V [⋀^Fin n]→L[ℝ] F)).symm
  have h3 := add_mem h2 h1
  rwa [smul_sub, sub_add_sub_cancel] at h3

/-! ### Dimension 4 -/

omit [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] in
/-- In dimension 4 the factor in the degree `n` is `s ^ (2 - n)`. -/
theorem _root_.Real.sqrt_pow_four_mul_inv (hs : 0 < s) (n : ℕ) :
    √(s ^ 4) * (s ^ n)⁻¹ = s ^ (2 - (n : ℤ)) := by
  rw [show s ^ 4 = (s ^ 2) ^ 2 by ring, Real.sqrt_sq (by positivity), zpow_sub₀ hs.ne',
    zpow_natCast, div_eq_mul_inv]
  norm_cast

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- Dilations of shells. -/
theorem _root_.mem_shell_iff_smul_mem (hs : 0 < s) (a b : ℝ) (x : V) :
    x ∈ {x : V | a < ‖x‖ ∧ ‖x‖ < b} ↔ s • x ∈ {x : V | a * s < ‖x‖ ∧ ‖x‖ < b * s} := by
  rw [mem_ofPred_eq, mem_ofPred_eq, norm_smul, Real.norm_of_nonneg hs.le, mul_comm s,
    mul_lt_mul_iff_left₀ hs, mul_lt_mul_iff_left₀ hs]

/-- **Example**: closed forms of degree 3 on shells in dimension 4, `Q = V ∖ {0}`. If `u` on
`{a s < |x| < b s}` has the class of `ω`, then `D_s u` has on `{a < |x| < b}` the class of `s⁻¹ ω`.
So the infimum of the norms of all `u` with the class of `ω` is `s⁻¹` times a number that does not
depend on `s`. For the existence of `ω` with a class that is not 0 see `Geomlib.Hodge.Shell`. -/
example (hV : finrank ℝ V = 4) (hs : 0 < s) {a b : ℝ} (ha : 0 ≤ a)
    {hO : IsOpen {x : V | a < ‖x‖ ∧ ‖x‖ < b}} {hO' : IsOpen {x : V | a * s < ‖x‖ ∧ ‖x‖ < b * s}}
    {ω : ∀ x : V, TangentSpace 𝓘(ℝ, V) x [⋀^Fin 3]→L[ℝ] F}
    (hω : ω ∈ locClosed 𝓘(ℝ, V) F 3 (ν) 𝕜 (isOpen_compl_singleton (x := (0 : V))))
    (u : LpForm 𝓘(ℝ, V) F 3 2 ((ν).restrict {x : V | a * s < ‖x‖ ∧ ‖x‖ < b * s}))
    (hu : (u : ∀ x : V, TangentSpace 𝓘(ℝ, V) x [⋀^Fin 3]→L[ℝ] F) - ω ∈
      locExact 𝓘(ℝ, V) F (ν) 𝕜 hO' 3) :
    (dilation F 3 𝕜 hs (mem_shell_iff_smul_mem hs a b) u :
      ∀ x : V, TangentSpace 𝓘(ℝ, V) x [⋀^Fin 3]→L[ℝ] F) - ((s⁻¹ : ℝ) : 𝕜) • ω ∈
        locExact 𝓘(ℝ, V) F (ν) 𝕜 hO 3 := by
  have h1 := dilation_sub_mem_locExact (Q := {0}ᶜ) (hO := hO) hs (mem_shell_iff_smul_mem hs a b)
    (fun r hr x hx => smul_ne_zero hr.ne' hx)
    (fun x hx => norm_pos_iff.1 (ha.trans_lt hx.1)) hω u hu
  rwa [hV, Real.sqrt_pow_four_mul_inv hs, show (2 - ((3 : ℕ) : ℤ)) = -1 by norm_num,
    zpow_neg_one] at h1

end classes

end LpForm

end lp
