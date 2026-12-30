/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Manifold.Examples
import Geomlib.Manifold.Star.Euclidean
import Geomlib.Manifold.Star.Sphere

/-!
# Tests of the signs: Stokes, `δ* = ± *d`, harmonic forms

The theorems on oriented manifolds are applied to forms on the line, the plane and the spheres for
which `d`, `*` and `δ` can be computed by hand. The formulas that come out are known independently.

* `FormExamples.integral_deriv_eq_zero_of_stokes`: `∫ u' = 0` on the line;
  `FormExamples.integral_deriv_eq_zero_of_divergence`: the same from the divergence theorem.
* `FormExamples.integral_curl_eq_zero`: `∫ (∂₁q - ∂₂p) = 0` on the plane, from `p dx + q dy`.
* `FormExamples.mem_graph_codiff_smul_dy`: `δ(u dy) = -∂₂u` on the plane, from
  `*(u dx) = u dy` and `d(u dx) = -∂₂u dx ∧ dy`; `FormExamples.flatCodiff_smul_dy` is the same
  without the star operator.
* `MetricExamples.closed_and_coclosed_of_harmonic_sphere`: a form on a sphere with `δdω + dδω = 0`
  satisfies `dω = 0` and `δω = 0`; `MetricExamples.harmonic_sphereForm`: the volume form of the
  sphere, for the circle the form `dθ`, is such a form.
* `MetricExamples.toLp_mem_graph_hodgeLaplacian_sphere`: on forms of class `C^2` on a sphere the
  closed Laplacian of `L²` is `δd + dδ`.
-/

open Set Filter Module Bundle MeasureTheory
open ContinuousAlternatingMap (oneWedge)
open scoped Manifold Topology ManifoldOrientation

local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace FormExamples

/-! ### The line -/

/-- **`∫ u' = 0`** on the line, for `u` of class `C^1` with `u` and `u'` integrable, from Stokes'
theorem for integrable forms. -/
theorem integral_deriv_eq_zero_of_stokes {u : ℝ → ℝ} (hu : ContDiff ℝ 1 u) (h1 : MemLp u 1)
    (h2 : MemLp (deriv u) 1) : ∫ x, deriv u x = 0 := by
  have h : 0 + (0 + 1) = finrank ℝ ℝ := by simp
  let o : Orientation ℝ ℝ (Fin (finrank ℝ ℝ)) := (finBasis ℝ ℝ).orientation
  have hs : (volForm o fun _ => 1) ≠ 0 := left_ne_zero_of_mul_eq_one (volForm_one_mul_self o h)
  have hc : HasSmallCutoffs 𝓘(ℝ, ℝ) ℝ := hasSmallCutoffs_of_completeSpace
  have h1' : MemLpForm 𝓘(ℝ, ℝ) (fun x => const ℝ (u x)) 1 (riemannianVolume 𝓘(ℝ, ℝ) ℝ) := by
    rw [riemannianVolume_eq_volume]
    exact memLpForm_const_comp h1
  have h2' : MemLpForm 𝓘(ℝ, ℝ) (fun x => deriv u x • dt) 1 (riemannianVolume 𝓘(ℝ, ℝ) ℝ) := by
    rw [riemannianVolume_eq_volume]
    exact memLpForm_smul_dt h2
  have h3 := (mhasWeakExtDeriv_const_comp hu).integral_formStar_eq_zero_of_hasSmallCutoffs hc
    (ManifoldOrientation.const o).isOrientationOn h1' h2' h
  rw [riemannianVolume_eq_volume] at h3
  have h4 : ∀ x, formStar (I := 𝓘(ℝ, ℝ)) (ManifoldOrientation.const o).toFun h
      (fun x => deriv u x • dt) x 0 = deriv u x * volForm o fun _ => 1 := fun x =>
    congrArg (fun β : ℝ [⋀^Fin 0]→L[ℝ] ℝ => β 0)
      ((formStar_tangentSpace o h (fun x => deriv u x • dt) x).trans
        (hodgeStar_smul_dt o h (deriv u x)))
  have h5 : (∫ x, deriv u x * volForm o fun _ => 1) = 0 :=
    (integral_congr_ae (Eventually.of_forall h4)).symm.trans h3
  rw [integral_mul_const] at h5
  exact (mul_eq_zero.1 h5).resolve_right hs

/-- **`∫ u' = 0`** on the line a second time, from the divergence theorem for the form `u dt` and
`δ(u dt) = -u'`. The line is complete and not compact, and `u` need not have compact support. -/
theorem integral_deriv_eq_zero_of_divergence {u : ℝ → ℝ} (hu : ContDiff ℝ 1 u) (h1 : MemLp u 1)
    (h2 : MemLp (deriv u) 1) : ∫ x, deriv u x = 0 := by
  have h3 := weakCodiff_smul_dt hu
  rw [← riemannianVolume_eq_volume] at h3
  have h4 := h3.integral_eq_zero_of_hasSmallCutoffs hasSmallCutoffs_of_completeSpace
    (by rw [riemannianVolume_eq_volume]; exact memLpForm_smul_dt h1)
    (by rw [riemannianVolume_eq_volume]; exact memLpForm_const_comp h2.neg)
  rw [riemannianVolume_eq_volume] at h4
  exact neg_eq_zero.1 ((integral_neg _).symm.trans h4)

/-! ### The plane -/

section plane

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  (b : OrthonormalBasis (Fin 2) ℝ V) {u p q : V → ℝ}

private theorem dual_dual_self {k : ℕ} (i : Fin 2) (α : V [⋀^Fin k]→L[ℝ] ℝ) :
    dual b i (dual b i α) = 0 := by
  have h : (2 : ℝ) • dual b i (dual b i α) = 0 := by
    rw [two_smul]
    exact eq_neg_iff_add_eq_zero.1 (dual_dual_comm b i i α)
  exact (smul_eq_zero.1 h).resolve_left two_ne_zero

/-- `du ∧ α = ∂₁u dx ∧ α + ∂₂u dy ∧ α`. -/
private theorem extDeriv_smul_const {k : ℕ} (hu : ContDiff ℝ 1 u) (α : V [⋀^Fin k]→L[ℝ] ℝ) (x : V) :
    extDeriv (fun x => u x • α) x =
      fderiv ℝ u x (b 0) • dual b 0 α + fderiv ℝ u x (b 1) • dual b 1 α := by
  have h1 : fderiv ℝ u x = fderiv ℝ u x (b 0) • innerSL ℝ (b 0) +
      fderiv ℝ u x (b 1) • innerSL ℝ (b 1) := by
    ext v
    conv_lhs => rw [← b.sum_repr v]
    simp [b.repr_apply_apply, mul_comm]
  have h2 : extDeriv (fun _ : V => α) x = 0 := by
    rw [extDeriv, fderiv_fun_const]
    exact _root_.map_zero (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ V ℝ)
  rw [extDeriv_smul_of_differentiableAt (hu.differentiable one_ne_zero x)
    (differentiableAt_const α), h2, smul_zero, add_zero]
  conv_lhs => rw [h1]
  rw [ContinuousAlternatingMap.add_oneWedge, ContinuousAlternatingMap.smul_oneWedge,
    ContinuousAlternatingMap.smul_oneWedge]
  rfl

/-- **`d(u dx) = -∂₂u dx ∧ dy`.** -/
theorem extDeriv_smul_dx (hu : ContDiff ℝ 1 u) (x : V) :
    extDeriv (fun x => u x • dual b 0 (one V)) x =
      -fderiv ℝ u x (b 1) • dual b 0 (dual b 1 (one V)) := by
  rw [extDeriv_smul_const b hu, dual_dual_self, dual_dual_comm b 1 0, smul_neg, neg_smul]
  simp

/-- **`d(u dy) = ∂₁u dx ∧ dy`.** -/
theorem extDeriv_smul_dy (hu : ContDiff ℝ 1 u) (x : V) :
    extDeriv (fun x => u x • dual b 1 (one V)) x =
      fderiv ℝ u x (b 0) • dual b 0 (dual b 1 (one V)) := by
  rw [extDeriv_smul_const b hu, dual_dual_self]
  simp

variable [FiniteDimensional ℝ V]

/-- **`δ(u dy) = -∂₂u`**, by the formula `δ = -∑ ι_i ∂_i`, without the star operator. -/
theorem flatCodiff_smul_dy (hu : ContDiff ℝ 1 u) (x : V) :
    flatCodiff (fun x => u x • dual b 1 (one V)) x = -fderiv ℝ u x (b 1) • one V := by
  have h1 : HasFDerivAt (fun x => u x • dual b 1 (one V))
      ((fderiv ℝ u x).smulRight (dual b 1 (one V))) x :=
    (hu.differentiable one_ne_zero x).hasFDerivAt.smul_const _
  have h2 : ∀ i, ((fderiv ℝ u x).smulRight (dual b 1 (one V)) (b i)).curryLeft (b i) =
      fderiv ℝ u x (b i) • (dual b 1 (one V)).curryLeft (b i) := fun _ => rfl
  rw [flatCodiff_eq b, h1.fderiv, Fin.sum_univ_two, h2, h2, curryLeft_dual_one, curryLeft_dual_one]
  simp

variable [MeasurableSpace V] [BorelSpace V]

/-- A function in `L²` times a constant form. -/
private theorem memLpForm_smul_const {k : ℕ} (hu : MemLp u 2) (α : V [⋀^Fin k]→L[ℝ] ℝ) :
    MemLpForm 𝓘(ℝ, V) (fun x => u x • α) 2 (riemannianVolume 𝓘(ℝ, V) V) := by
  rw [riemannianVolume_eq_volume]
  refine memLpForm_iff_memLp.2 ?_
  have h : (fun x => (FormFibre.equivL V ℝ k).symm (u x • α)) =
      fun x => u x • (FormFibre.equivL V ℝ k).symm α := funext fun x => _root_.map_smul _ _ _
  rw [h]
  exact ((ContinuousLinearMap.toSpanSingleton ℝ
    ((FormFibre.equivL V ℝ k).symm α)).comp_memLp' hu)

variable [Fact (finrank ℝ V = 2)]

/-- The orientation of the plane for which `b` is positive. -/
private noncomputable abbrev planeOrientation : ManifoldOrientation 𝓘(ℝ, V) V :=
  .const b.toBasis.orientation.toFinrank

/-- **Green's formula** `∫ (∂₁q - ∂₂p) = 0` for smooth functions `p`, `q` with compact support, from
Stokes' theorem for the form `p dx + q dy`. -/
theorem integral_curl_eq_zero (hp : ContDiff ℝ ∞ p) (hq : ContDiff ℝ ∞ q)
    (hpc : HasCompactSupport p) (hqc : HasCompactSupport q) :
    ∫ x, (fderiv ℝ q x (b 0) - fderiv ℝ p x (b 1)) = 0 := by
  have h : 0 + (0 + 1 + 1) = finrank ℝ V := (Fact.out : finrank ℝ V = 2).symm
  let v : V → V [⋀^Fin (0 + 1)]→L[ℝ] ℝ := fun x => p x • dual b 0 (one V) + q x • dual b 1 (one V)
  have hv : IsTestForm 𝓘(ℝ, V) univ v := isTestForm_iff.2
    ⟨(hp.smul contDiff_const).add (hq.smul contDiff_const),
      (hpc.smul_right).add (hqc.smul_right), subset_univ _⟩
  have h1 := IsTestForm.integral_formStar_mextDeriv (planeOrientation b).isOrientationOn h hv
  have h2 : mextDeriv 𝓘(ℝ, V) v = fun x =>
      (fderiv ℝ q x (b 0) - fderiv ℝ p x (b 1)) • dual b 0 (dual b 1 (one V)) := by
    funext x
    have h3 : ∀ {u : V → ℝ}, ContDiff ℝ ∞ u → ∀ i,
        DifferentiableAt ℝ (fun x => u x • dual b i (one V)) x := fun hu i =>
      (hu.differentiable (by simp) x).smul_const _
    rw [mextDeriv_eq_extDeriv]
    refine (extDeriv_fun_add (h3 hp 0) (h3 hq 1)).trans ?_
    rw [extDeriv_smul_dx b (hp.of_le (by simp)), extDeriv_smul_dy b (hq.of_le (by simp)), sub_smul,
      neg_smul]
    exact neg_add_eq_sub _ _
  have h4 : ∀ x, formStar (planeOrientation b).toFun h (mextDeriv 𝓘(ℝ, V) v) x 0 =
      fderiv ℝ q x (b 0) - fderiv ℝ p x (b 1) := fun x => by
    rw [h2]
    have h5 := (formStar_const_toFinrank b.toBasis.orientation h (fun x =>
      (fderiv ℝ q x (b 0) - fderiv ℝ p x (b 1)) • dual b 0 (dual b 1 (one V))) x).trans
        ((hodgeStar_smul _ _ _ _).trans (congrArg _ (star_plane_dx_dy b rfl)))
    exact (congrArg (fun β : V [⋀^Fin 0]→L[ℝ] ℝ => β 0) h5).trans (mul_one _)
  rw [riemannianVolume_eq_volume] at h1
  exact (integral_congr_ae (Eventually.of_forall h4)).symm.trans h1

/-- **`δ(u dy) = -∂₂u` for the closed operator `δ` on `L²`** of the plane, for `u` of class `C^1`
with `u` and `∂₂u` in `L²`. This is `LpForm.hodgeStar_mem_graph_codiff_iff_of_hasSmallCutoffs` for
the form `u dx`, where `*(u dx) = u dy` and `d(u dx) = -∂₂u dx ∧ dy`. The result agrees with
`flatCodiff_smul_dy`. -/
theorem mem_graph_codiff_smul_dy (hu : ContDiff ℝ 1 u) (h0 : MemLp u 2)
    (h1 : MemLp (fun x => -fderiv ℝ u x (b 1)) 2) :
    ((memLpForm_smul_const h0 (dual b 1 (one V))).toLp, (memLpForm_smul_const h1 (one V)).toLp) ∈
      (LpForm.codiff 𝓘(ℝ, V) ℝ 0 (riemannianVolume 𝓘(ℝ, V) V) univ ℝ).graph := by
  have h : 0 + 1 + 1 = finrank ℝ V := (Fact.out : finrank ℝ V = 2).symm
  have hc : HasSmallCutoffs 𝓘(ℝ, V) V := hasSmallCutoffs_of_completeSpace
  -- the form `u dx` is in the domain of `d`
  have h2 : ContMDiffFormOn 𝓘(ℝ, V) 1 (fun x => u x • dual b 0 (one V)) univ :=
    (contMDiffFormOn_iff_contDiffOn isOpen_univ (by simp)).2 (hu.smul contDiff_const).contDiffOn
  have h3 : MHasWeakExtDeriv 𝓘(ℝ, V) univ (fun x => u x • dual b 0 (one V))
      fun x => -fderiv ℝ u x (b 1) • dual b 0 (dual b 1 (one V)) :=
    (MHasWeakExtDeriv.of_contMDiffFormOn isOpen_univ h2).congr (fun _ _ => rfl) fun x _ =>
      (congrFun (mextDeriv_eq_extDeriv _) x).trans (extDeriv_smul_dx b hu x)
  -- so the form `*(u dx) = u dy` is in the domain of `δ`
  have h4 := (LpForm.hodgeStar_mem_graph_codiff_iff_of_hasSmallCutoffs (𝕜 := ℝ) hc
    (planeOrientation b).isOrientationOn h).2 (LpForm.toLp_mem_graph_extDeriv (𝕜 := ℝ)
      isLocallyHaarOn_riemannianVolume h3 (memLpForm_smul_const h0 _) (memLpForm_smul_const h1 _))
  have h5 : LpForm.hodgeStar ℝ (planeOrientation b).isOrientationOn (by simp) h
      (memLpForm_smul_const h0 (dual b 0 (one V))).toLp =
        (memLpForm_smul_const h0 (dual b 1 (one V))).toLp :=
    (LpForm.hodgeStar_toLp _ _ _ _).trans ((MemLpForm.toLp_eq_toLp_iff _ _).2
      (Eventually.of_forall fun x => formStar_plane_smul_dx b h u x))
  have h6 : (-1 : ℝ) ^ (0 + 1 + 1) • LpForm.hodgeStar ℝ (planeOrientation b).isOrientationOn
      (by simp) (l := 0) (by omega)
        (memLpForm_smul_const h1 (dual b 0 (dual b 1 (one V)))).toLp =
          (memLpForm_smul_const h1 (one V)).toLp := by
    rw [show (-1 : ℝ) ^ (0 + 1 + 1) = 1 by norm_num, one_smul]
    exact (LpForm.hodgeStar_toLp _ _ _ _).trans ((MemLpForm.toLp_eq_toLp_iff _ _).2
      (Eventually.of_forall fun x => (formStar_const_toFinrank b.toBasis.orientation _ _ x).trans
        ((hodgeStar_smul _ _ _ _).trans (congrArg _ (star_plane_dx_dy b rfl)))))
  exact congrArg₂ Prod.mk h5 h6 ▸ h4

end plane

end FormExamples

namespace MetricExamples

/-! ### The volume form of a sphere is harmonic -/

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {n : ℕ}
  [Fact (finrank ℝ V = n + 1 + 1)] (o : Orientation ℝ V (Fin (n + 1 + 1)))

private theorem hodgeStar_degCast_volForm {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] {d m : ℕ} [Fact (finrank ℝ W = d)] (o : Orientation ℝ W (Fin d))
    (h : 0 + m = d) (h' : d = m) (w : Fin 0 → W) :
    hodgeStar o h (degCast h' (volForm o)) w = 1 := by
  subst h'
  rw [degCast_rfl]
  exact hodgeStar_volForm o h w

omit [FiniteDimensional ℝ V] in
/-- The volume form of the sphere `S^(n + 1)`, for `n = 0` the form `dθ` on the circle, satisfies
`dω = 0`. -/
theorem mextDeriv_sphereForm (x : Metric.sphere (0 : V) 1) :
    mextDeriv (𝓡 (n + 1)) (sphereForm (n := n + 1) o) x = 0 :=
  ContinuousAlternatingMap.eq_zero_of_finrank_lt (V := TangentSpace (𝓡 (n + 1)) x)
    (by
      change finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) < n + 1 + 1
      simp) _

/-- The star of the volume form of the sphere is the function `1`; so this form is not zero. -/
theorem formStar_sphereForm (h : 0 + (n + 1) = finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)))) :
    formStar (sphereOrientation (n := n + 1) o).toFun h (sphereForm (n := n + 1) o) =
      mzeroForm (𝓡 (n + 1)) fun _ => 1 := by
  funext y
  ext w
  have h1 : sphereForm (n := n + 1) o y = degCast finrank_euclideanSpace_fin
      (riemannianVolumeForm (sphereOrientation (n := n + 1) o).toFun y) := by
    rw [riemannianVolumeForm_sphereOrientation]
    ext
    simp
  rw [formStar, h1]
  exact hodgeStar_degCast_volForm _ h _ w

/-- The volume form of the sphere satisfies `δω = 0`. -/
theorem mcodiff_sphereForm (x : Metric.sphere (0 : V) 1) :
    mcodiff (𝓡 (n + 1)) (sphereForm (n := n + 1) o) x = 0 := by
  have hd : 0 + (n + 1) = finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) := by simp
  rw [mcodiff_eq_starDStar (sphereOrientation (n := n + 1) o).isOrientationOn hd (mem_univ x),
    starDStar, formStar_sphereForm]
  have h1 : mextDeriv (𝓡 (n + 1)) (mzeroForm (𝓡 (n + 1)) fun _ : Metric.sphere (0 : V) 1 =>
      (1 : ℝ)) = fun _ => 0 := by
    rw [mextDeriv_mzeroForm]
    funext x
    ext w
    simp [moneForm, mvfderiv]
  rw [h1]
  exact (congrArg _ (hodgeStar_zero _ _)).trans (smul_zero _)

/-- **The volume form of a sphere is harmonic**: `δdω + dδω = 0`, the hypothesis of
`closed_and_coclosed_of_harmonic`. -/
theorem harmonic_sphereForm (x : Metric.sphere (0 : V) 1) :
    mcodiff (𝓡 (n + 1)) (mextDeriv (𝓡 (n + 1)) (sphereForm (n := n + 1) o)) x +
      mextDeriv (𝓡 (n + 1)) (mcodiff (𝓡 (n + 1)) (sphereForm (n := n + 1) o)) x = 0 := by
  have h1 : mextDeriv (𝓡 (n + 1)) (mcodiff (𝓡 (n + 1)) (sphereForm (n := n + 1) o)) x = 0 := by
    rw [show mcodiff (𝓡 (n + 1)) (sphereForm (n := n + 1) o) = fun _ => 0 from
      funext (mcodiff_sphereForm o)]
    exact mextDeriv_zero
  rw [h1, mcodiff_of_finrank_lt (by simp), add_zero]

variable {d : ℕ} [Fact (finrank ℝ V = d + 1)] {F : Type*} [NormedAddCommGroup F]
  [InnerProductSpace ℝ F] [CompleteSpace F] [MeasurableSpace (Metric.sphere (0 : V) 1)]
  [BorelSpace (Metric.sphere (0 : V) 1)]
  {ω : ∀ x : Metric.sphere (0 : V) 1, TangentSpace (𝓡 d) x [⋀^Fin (n + 1)]→L[ℝ] F}

omit [Fact (finrank ℝ V = n + 1 + 1)] in
private theorem toLp_mem_graph_codiff_sphere (hω : ContMDiffFormOn (𝓡 d) 1 ω univ)
    (h : MemLpForm (𝓡 d) ω 2 (riemannianVolume (𝓡 d) (Metric.sphere (0 : V) 1)))
    (h' : MemLpForm (𝓡 d) (mcodiff (𝓡 d) ω) 2
      (riemannianVolume (𝓡 d) (Metric.sphere (0 : V) 1))) :
    (h.toLp, h'.toLp) ∈
      (LpForm.codiff (𝓡 d) F n (riemannianVolume (𝓡 d) (Metric.sphere (0 : V) 1)) univ ℝ).graph :=
  (LpForm.mem_graph_codiff_iff_of_hasSmallCutoffs hasSmallCutoffs_of_compactSpace
    isLocallyHaarOn_riemannianVolume).2
      ((hω.mhasWeakCodiff_mcodiff isOpen_univ
        (isContDiffMetric_sphere.of_le (by simp))).congr_ae
          ((LpForm.coeFn_toLp h).mono fun _ hx _ => hx.symm)
          ((LpForm.coeFn_toLp h').mono fun _ hx _ => hx.symm))

omit [Fact (finrank ℝ V = n + 1 + 1)] in
/-- **The Laplacian of a form of class `C^2` on a sphere** is `δdω + dδω`, also for the closed
operator on `L²`, by the description `LpForm.mem_graph_hodgeLaplacian_iff` of its domain. -/
theorem toLp_mem_graph_hodgeLaplacian_sphere (hω : ContMDiffFormOn (𝓡 d) 2 ω univ) :
    let μ := riemannianVolume (𝓡 d) (Metric.sphere (0 : V) 1)
    ∃ (h : MemLpForm (𝓡 d) ω 2 μ) (h' : MemLpForm (𝓡 d) (fun x =>
        mcodiff (𝓡 d) (mextDeriv (𝓡 d) ω) x + mextDeriv (𝓡 d) (mcodiff (𝓡 d) ω) x) 2 μ),
      (h.toLp, h'.toLp) ∈ (LinearPMap.hodgeLaplacian (LpForm.extDeriv (𝓡 d) F n 2 μ univ ℝ)
        (LpForm.extDeriv (𝓡 d) F (n + 1) 2 μ univ ℝ)).graph := by
  intro μ
  have hμ : IsLocallyHaarOn (𝓡 d) univ μ := isLocallyHaarOn_riemannianVolume
  have hg : IsContDiffMetric (𝓡 d) (Metric.sphere (0 : V) 1) 1 :=
    isContDiffMetric_sphere.of_le (by simp)
  have h0 : ContMDiffFormOn (𝓡 d) 1 ω univ := hω.of_le (by norm_num)
  have h1 : ContMDiffFormOn (𝓡 d) 1 (mextDeriv (𝓡 d) ω) univ :=
    hω.mextDeriv isOpen_univ (by norm_num)
  have h2 : ContMDiffFormOn (𝓡 d) 1 (mcodiff (𝓡 d) ω) univ :=
    hω.mcodiff isOpen_univ (isContDiffMetric_sphere.of_le (by simp)) (by norm_num) (by simp)
  have m0 : MemLpForm (𝓡 d) ω 2 μ := (h0.of_le (by simp)).memLpForm_of_compactSpace 2
  have m1 : MemLpForm (𝓡 d) (mextDeriv (𝓡 d) ω) 2 μ :=
    (h1.of_le (by simp)).memLpForm_of_compactSpace 2
  have m2 : MemLpForm (𝓡 d) (mcodiff (𝓡 d) ω) 2 μ :=
    (h2.of_le (by simp)).memLpForm_of_compactSpace 2
  have h3 : ContMDiffFormOn (𝓡 d) 0 (mcodiff (𝓡 d) (mextDeriv (𝓡 d) ω)) univ :=
    h1.mcodiff isOpen_univ hg (by simp) (by simp)
  have h4 : ContMDiffFormOn (𝓡 d) 0 (mextDeriv (𝓡 d) (mcodiff (𝓡 d) ω)) univ :=
    h2.mextDeriv isOpen_univ (by simp)
  have m3 : MemLpForm (𝓡 d) (mcodiff (𝓡 d) (mextDeriv (𝓡 d) ω)) 2 μ :=
    h3.memLpForm_of_compactSpace 2
  have m4 : MemLpForm (𝓡 d) (mextDeriv (𝓡 d) (mcodiff (𝓡 d) ω)) 2 μ :=
    h4.memLpForm_of_compactSpace 2
  refine ⟨m0, m3.add m4, (LpForm.mem_graph_hodgeLaplacian_iff hμ).2
    ⟨m1.toLp, m2.toLp, m3.toLp, m4.toLp, ?_, ?_, ?_, ?_, rfl⟩⟩
  · exact (LpForm.mem_graph_extDeriv_iff (𝕜 := ℝ) hμ).1
      (LpForm.toLp_mem_graph_extDeriv hμ (.of_contMDiffFormOn isOpen_univ h0) m0 m1)
  · exact toLp_mem_graph_codiff_sphere h0 m0 m2
  · exact toLp_mem_graph_codiff_sphere h1 m1 m3
  · exact (LpForm.mem_graph_extDeriv_iff (𝕜 := ℝ) hμ).1
      (LpForm.toLp_mem_graph_extDeriv hμ (.of_contMDiffFormOn isOpen_univ h2) m2 m4)

omit [Fact (finrank ℝ V = n + 1 + 1)] in
/-- **A harmonic form on a sphere is closed and coclosed**: if `ω` is of class `C^2` and
`δdω + dδω = 0`, then `dω = 0` and `δω = 0` almost everywhere. By `harmonic_sphereForm` and
`formStar_sphereForm` there are such forms that are not zero. -/
theorem closed_and_coclosed_of_harmonic_sphere (hω : ContMDiffFormOn (𝓡 d) 2 ω univ)
    (h : ∀ x, mcodiff (𝓡 d) (mextDeriv (𝓡 d) ω) x + mextDeriv (𝓡 d) (mcodiff (𝓡 d) ω) x = 0) :
    (∀ᵐ x ∂riemannianVolume (𝓡 d) (Metric.sphere (0 : V) 1), mextDeriv (𝓡 d) ω x = 0) ∧
      ∀ᵐ x ∂riemannianVolume (𝓡 d) (Metric.sphere (0 : V) 1), mcodiff (𝓡 d) ω x = 0 := by
  have hg : IsContDiffMetric (𝓡 d) (Metric.sphere (0 : V) 1) 1 :=
    isContDiffMetric_sphere.of_le (by simp)
  have h1 : ContMDiffFormOn (𝓡 d) 1 (mextDeriv (𝓡 d) ω) univ :=
    hω.mextDeriv isOpen_univ (by norm_num)
  have h2 : ContMDiffFormOn (𝓡 d) 1 (mcodiff (𝓡 d) ω) univ :=
    hω.mcodiff isOpen_univ (isContDiffMetric_sphere.of_le (by simp)) (by norm_num) (by simp)
  have h3 : ContMDiffFormOn (𝓡 d) 1 ω univ := hω.of_le (by norm_num)
  have h4 : ∀ {k : ℕ} {η : ∀ x : Metric.sphere (0 : V) 1, TangentSpace (𝓡 d) x [⋀^Fin k]→L[ℝ] F},
      ContMDiffFormOn (𝓡 d) 0 η univ → LocMemLpFormOn (𝓡 d) η 2
        (riemannianVolume (𝓡 d) (Metric.sphere (0 : V) 1)) univ :=
    fun hη => hη.locMemLpFormOn isOpen_univ 2
  exact MHasWeakExtDeriv.closed_and_coclosed_of_harmonic hasSmallCutoffs_of_compactSpace
    isLocallyHaarOn_riemannianVolume (.of_contMDiffFormOn isOpen_univ h3)
    (h3.mhasWeakCodiff_mcodiff isOpen_univ hg)
    ((hω.of_le (by simp)).memLpForm_of_compactSpace 2) (h4 (h1.of_le (by simp)))
    (h4 (h2.of_le (by simp))) (h1.mhasWeakCodiff_mcodiff isOpen_univ hg)
    (.of_contMDiffFormOn isOpen_univ h2)
    (h4 (h1.mcodiff isOpen_univ hg (by simp) (by simp))) (Eventually.of_forall h)

/-- **Example.** The star operator commutes with the Laplacian of the forms `ω = du` of degree `1`
on the sphere of dimension `2`: `*ω` is in the domain of the Laplacian, with the value
`*(δdω + dδω)`. -/
example [Fact (finrank ℝ V = 2 + 1)] (o : Orientation ℝ V (Fin (2 + 1)))
    {u : Metric.sphere (0 : V) 1 → F} (hu : ContMDiff (𝓡 2) 𝓘(ℝ, F) 3 u)
    (hd : 0 + 1 + (0 + 1) = finrank ℝ (EuclideanSpace ℝ (Fin 2))) :
    let μ := riemannianVolume (𝓡 2) (Metric.sphere (0 : V) 1)
    let ω := mextDeriv (𝓡 2) (mzeroForm (𝓡 2) u)
    ∃ (h : MemLpForm (𝓡 2) ω 2 μ) (h' : MemLpForm (𝓡 2) (fun x =>
        mcodiff (𝓡 2) (mextDeriv (𝓡 2) ω) x + mextDeriv (𝓡 2) (mcodiff (𝓡 2) ω) x) 2 μ),
      (LpForm.hodgeStar ℝ (sphereOrientation o).isOrientationOn (by simp) hd h.toLp,
        LpForm.hodgeStar ℝ (sphereOrientation o).isOrientationOn (by simp) hd h'.toLp) ∈
      (LinearPMap.hodgeLaplacian (LpForm.extDeriv (𝓡 2) F 0 2 μ univ ℝ)
        (LpForm.extDeriv (𝓡 2) F 1 2 μ univ ℝ)).graph := by
  intro μ ω
  have h1 : ContMDiffFormOn (𝓡 2) 3 (mzeroForm (𝓡 2) u) univ :=
    (contMDiffFormOn_mzeroForm_iff isOpen_univ (by norm_cast)).2 hu.contMDiffOn
  obtain ⟨h, h', h2⟩ := toLp_mem_graph_hodgeLaplacian_sphere (n := 0)
    (h1.mextDeriv (k := 2) isOpen_univ (by norm_num))
  exact ⟨h, h', (LpForm.hodgeStar_mem_graph_hodgeLaplacian_iff_of_hasSmallCutoffs
    hasSmallCutoffs_of_compactSpace _ hd).2 h2⟩

end MetricExamples
