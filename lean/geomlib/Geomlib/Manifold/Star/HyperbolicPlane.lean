/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Forms.Examples
import Geomlib.Manifold.Riemannian.Construct
import Geomlib.Manifold.Star.CodiffChart

/-!
# The codifferential of the metric `dx² + e^{2x} dy²`

This is the metric of the hyperbolic plane, in coordinates on `ℝ²`. The formula for the
codifferential in a chart, `ContMDiffFormOn.formInLinearChart_mcodiff`, is evaluated by hand: the
density is a multiple of `e^x` and the inverse of the metric is `diag (1, e^{-2x})`. This tests the
powers of the density and of the metric in the formula, in degree `1` and in degree `2`.

* `HyperbolicPlane.mcodiff_one`: `δ (p dx + q dy) = -(∂ₓ p + p) - e^{-2x} ∂_y q`.
* `HyperbolicPlane.mcodiff_two`: `δ (f dx ∧ dy) = e^{-2x} ∂_y f dx + (f - ∂ₓ f) dy`.
-/

open Set Filter Module Bundle MeasureTheory
open ContinuousAlternatingMap (oneWedge)
open scoped Manifold Topology

local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-- The plane with the topology and the charts of `ℝ²`, but without its distance. -/
def HyperbolicPlane : Type := EuclideanSpace ℝ (Fin 2)

namespace HyperbolicPlane

instance : TopologicalSpace HyperbolicPlane := inferInstanceAs (TopologicalSpace ℝ²)
instance : T2Space HyperbolicPlane := inferInstanceAs (T2Space ℝ²)
instance : ChartedSpace ℝ² HyperbolicPlane := inferInstanceAs (ChartedSpace ℝ² ℝ²)
instance : MeasurableSpace HyperbolicPlane := inferInstanceAs (MeasurableSpace ℝ²)
instance : BorelSpace HyperbolicPlane := inferInstanceAs (BorelSpace ℝ²)
instance : SecondCountableTopology HyperbolicPlane :=
  inferInstanceAs (SecondCountableTopology ℝ²)
instance : IsManifold 𝓘(ℝ, ℝ²) ∞ HyperbolicPlane := inferInstanceAs (IsManifold 𝓘(ℝ, ℝ²) ∞ ℝ²)

/-! ### The metric -/

/-- The first coordinate. -/
noncomputable def coordX : ℝ² →L[ℝ] ℝ := EuclideanSpace.proj 0

/-- The second coordinate. -/
noncomputable def coordY : ℝ² →L[ℝ] ℝ := EuclideanSpace.proj 1

theorem coordX_apply (v : ℝ²) : coordX v = v 0 := rfl

theorem coordY_apply (v : ℝ²) : coordY v = v 1 := rfl

/-- The bilinear form `dx² + e^{2x} dy²`. -/
noncomputable def bilin (p : ℝ²) : ℝ² →L[ℝ] ℝ² →L[ℝ] ℝ :=
  coordX.smulRight coordX + Real.exp (2 * p 0) • coordY.smulRight coordY

theorem bilin_apply (p u w : ℝ²) :
    bilin p u w = u 0 * w 0 + Real.exp (2 * p 0) * (u 1 * w 1) := rfl

theorem bilin_symm (p u w : ℝ²) : bilin p u w = bilin p w u := by
  rw [bilin_apply, bilin_apply]
  ring

theorem bilin_pos (p u : ℝ²) (hu : u ≠ 0) : 0 < bilin p u u := by
  rw [bilin_apply]
  have h1 := Real.exp_pos (2 * p 0)
  by_cases h : u 0 = 0
  · have h2 : u 1 ≠ 0 := fun h3 => hu (by
      ext i
      fin_cases i
      exacts [h, h3])
    have h3 := mul_pos h1 (mul_self_pos.2 h2)
    nlinarith [mul_self_nonneg (u 0)]
  · have h2 := mul_self_pos.2 h
    nlinarith [mul_nonneg h1.le (mul_self_nonneg (u 1))]

theorem contDiff_bilin : ContDiff ℝ ∞ bilin :=
  contDiff_const.add
    ((Real.contDiff_exp.comp (contDiff_const.mul coordX.contDiff)).smul contDiff_const)

/-- The identity as a map to `ℝ²`. -/
def toPlane (x : HyperbolicPlane) : ℝ² := x

theorem mfderiv_toPlane (x : HyperbolicPlane) :
    mfderiv 𝓘(ℝ, ℝ²) 𝓘(ℝ, ℝ²) toPlane x = ContinuousLinearMap.id ℝ ℝ² :=
  (show HasMFDerivAt 𝓘(ℝ, ℝ²) 𝓘(ℝ, ℝ²) toPlane x (ContinuousLinearMap.id ℝ ℝ²) from
    (hasFDerivAt_id (𝕜 := ℝ) (E := ℝ²) x).hasMFDerivAt).mfderiv

/-- **The metric `dx² + e^{2x} dy²`.** -/
noncomputable def metric : ContMDiffRiemannianMetric 𝓘(ℝ, ℝ²) ∞ ℝ²
    (TangentSpace 𝓘(ℝ, ℝ²) : HyperbolicPlane → Type _) where
  inner x := (bilin x : ℝ² →L[ℝ] ℝ² →L[ℝ] ℝ)
  symm x := bilin_symm x
  pos x v hv := bilin_pos x v hv
  isVonNBounded x := ContinuousLinearMap.isVonNBounded_of_pos (E := ℝ²) _ (bilin_pos x)
  contMDiff x₀ := by
    have h1 : ContMDiffAt 𝓘(ℝ, ℝ²) 𝓘(ℝ, ℝ²) ∞ toPlane x₀ :=
      (contDiff_id (𝕜 := ℝ) (E := ℝ²)).contMDiff.contMDiffAt
    have h2 : ContMDiffAt 𝓘(ℝ, ℝ²) 𝓘(ℝ, ℝ² →L[ℝ] ℝ² →L[ℝ] ℝ) ∞
        (fun x : HyperbolicPlane => bilin x) x₀ := contDiff_bilin.contMDiff.contMDiffAt
    refine (contMDiffAt_bilinearComp_mfderiv (k := ∞) (r := ∞) h1 (by simp)
      h2).congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)
    simp only [mfderiv_toPlane]
    rfl

noncomputable instance : RiemannianBundle (fun x : HyperbolicPlane => TangentSpace 𝓘(ℝ, ℝ²) x) :=
  ⟨metric.toRiemannianMetric⟩

instance : IsContinuousRiemannianBundle ℝ²
    (fun x : HyperbolicPlane => TangentSpace 𝓘(ℝ, ℝ²) x) :=
  metric.isContinuousRiemannianBundle

theorem isContDiffMetric : IsContDiffMetric 𝓘(ℝ, ℝ²) HyperbolicPlane ∞ :=
  isContDiffMetric_of_isContMDiffRiemannianBundle le_rfl

/-! ### The metric in the chart -/

/-- The identity as a chart. -/
def chart : OpenPartialHomeomorph HyperbolicPlane ℝ² := OpenPartialHomeomorph.refl ℝ²

theorem isSmoothChart_chart : IsSmoothChart 𝓘(ℝ, ℝ²) chart := IsSmoothChart.refl

theorem chartDerivSymm_chart (y : ℝ²) :
    (chartDerivSymm 𝓘(ℝ, ℝ²) chart y : ℝ² →L[ℝ] ℝ²) = ContinuousLinearMap.id ℝ ℝ² := by
  have h : HasMFDerivAt 𝓘(ℝ, ℝ²) 𝓘(ℝ, ℝ²) (chart.symm : ℝ² → HyperbolicPlane) y
      (ContinuousLinearMap.id ℝ ℝ²) := (hasFDerivAt_id (𝕜 := ℝ) y).hasMFDerivAt
  exact h.mfderiv

theorem metricInChart_chart (y u w : ℝ²) :
    metricInChart 𝓘(ℝ, ℝ²) chart y u w = bilin y u w := by
  refine Eq.trans ?_
    (rfl : inner ℝ (E := TangentSpace 𝓘(ℝ, ℝ²) (chart.symm y)) u w = bilin y u w)
  exact congrArg₂ (fun a b : ℝ² => inner ℝ (E := TangentSpace 𝓘(ℝ, ℝ²) (chart.symm y)) a b)
    (DFunLike.congr_fun (chartDerivSymm_chart y) u) (DFunLike.congr_fun (chartDerivSymm_chart y) w)

/-- **The density of the volume is a multiple of `e^x`.** The constant depends on the basis of `ℝ²`
that is used for `chartDensity`. -/
theorem exists_chartDensity_eq :
    ∃ a : ℝ, 0 < a ∧ ∀ y : ℝ², chartDensity 𝓘(ℝ, ℝ²) chart y = a * Real.exp (y 0) := by
  have hf : finrank ℝ ℝ² = 2 := by simp
  let b := (finBasis ℝ ℝ²).reindex (finCongr hf)
  let b₀ := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  let T : ℝ² ≃L[ℝ] ℝ² := (b₀.equiv b (Equiv.refl _)).toContinuousLinearEquiv
  have hT : ∀ i, T (b₀ i) = b i := fun i => by simp [T]
  have hdet : (T : ℝ² →L[ℝ] ℝ²).det ≠ 0 := (LinearEquiv.isUnit_det' T.toLinearEquiv).ne_zero
  refine ⟨|(T : ℝ² →L[ℝ] ℝ²).det|, abs_pos.2 hdet, fun y => ?_⟩
  have h1 : chartDensity 𝓘(ℝ, ℝ²) chart y = (metricInChart 𝓘(ℝ, ℝ²) chart y).gramDensity b := by
    have h2 := ContinuousLinearMap.gramDensity_comp_equiv (metricInChart 𝓘(ℝ, ℝ²) chart y)
      (finBasis ℝ ℝ²) (finCongr hf).symm
    rw [chartDensity, ← h2]
    congr 1
    funext i
    simp [b]
  have h3 : (b : Fin 2 → ℝ²) = fun i => (T : ℝ² →L[ℝ] ℝ²) (b₀ i) := funext fun i => (hT i).symm
  have hb : ∀ i j : Fin 2, b₀ i j = if j = i then 1 else 0 := fun i j => by simp [b₀]
  rw [h1, h3, ContinuousLinearMap.gramDensity_comp]
  congr 1
  rw [ContinuousLinearMap.gramDensity, Matrix.det_fin_two]
  simp only [Matrix.of_apply, metricInChart_chart, bilin_apply, hb]
  norm_num
  rw [two_mul, Real.exp_add, Real.sqrt_mul_self (Real.exp_pos _).le]

/-- **The inverse of the metric is `diag (1, e^{-2x})`.** -/
theorem chartCometric_chart (y u : ℝ²) :
    chartCometric 𝓘(ℝ, ℝ²) chart (.refl ℝ ℝ²) y u = !₂[u 0, Real.exp (-2 * y 0) * u 1] := by
  have h : ∀ w : ℝ², bilin y (chartCometric 𝓘(ℝ, ℝ²) chart (.refl ℝ ℝ²) y u) w = inner ℝ u w :=
    fun w => (metricInChart_chart _ _ _).symm.trans (metricInChart_chartCometric
      (I := 𝓘(ℝ, ℝ²)) (e := chart) (A := .refl ℝ ℝ²) isSmoothChart_chart (mem_univ y) u w)
  obtain ⟨q, hq⟩ : ∃ q, q = chartCometric 𝓘(ℝ, ℝ²) chart (.refl ℝ ℝ²) y u := ⟨_, rfl⟩
  rw [← hq] at h ⊢
  have h0 := h (EuclideanSpace.single 0 1)
  have h1 := h (EuclideanSpace.single 1 1)
  rw [bilin_apply] at h0 h1
  have h2 : q 0 = u 0 := by simpa [PiLp.inner_apply] using h0
  have h3 : Real.exp (2 * y 0) * q 1 = u 1 := by simpa [PiLp.inner_apply] using h1
  have h4 : Real.exp (-2 * y 0) * Real.exp (2 * y 0) = 1 := by
    rw [← Real.exp_add]
    simp
  ext i
  fin_cases i
  · exact h2
  · change q 1 = Real.exp (-2 * y 0) * u 1
    rw [← h3, ← mul_assoc, h4, one_mul]

theorem inverse_chartCometric_chart (y u : ℝ²) :
    (chartCometric 𝓘(ℝ, ℝ²) chart (.refl ℝ ℝ²) y).inverse u =
      !₂[u 0, Real.exp (2 * y 0) * u 1] := by
  have h := fun w : ℝ² =>
    inner_inverse_chartCometric (A := .refl ℝ ℝ²) isSmoothChart_chart (mem_univ y) u w
  simp only [metricInChart_chart, ContinuousLinearEquiv.coe_refl', id, bilin_apply] at h
  ext i
  have h1 := h (EuclideanSpace.single i 1)
  fin_cases i <;> simpa [PiLp.inner_apply] using h1

/-! ### Forms on the plane -/

/-- The form `dx`. -/
noncomputable def dx : ℝ² [⋀^Fin 1]→L[ℝ] ℝ := oneWedge coordX (FormExamples.const ℝ² 1)

/-- The form `dy`. -/
noncomputable def dy : ℝ² [⋀^Fin 1]→L[ℝ] ℝ := oneWedge coordY (FormExamples.const ℝ² 1)

/-- The form `dx ∧ dy`. -/
noncomputable def dxdy : ℝ² [⋀^Fin 2]→L[ℝ] ℝ := oneWedge coordX dy

theorem dx_apply (v : Fin 1 → ℝ²) : dx v = v 0 0 := by
  simp [dx, FormExamples.const, ContinuousAlternatingMap.oneWedge_apply, coordX_apply]

theorem dy_apply (v : Fin 1 → ℝ²) : dy v = v 0 1 := by
  simp [dy, FormExamples.const, ContinuousAlternatingMap.oneWedge_apply, coordY_apply]

theorem dxdy_apply (v : Fin 2 → ℝ²) : dxdy v = v 0 0 * v 1 1 - v 0 1 * v 1 0 := by
  simp [dxdy, ContinuousAlternatingMap.oneWedge_apply, Fin.sum_univ_two, dy_apply, coordX_apply,
    Fin.removeNth]
  ring

/-- A form on `ℝ²` as a form on the manifold. -/
def toForm {n : ℕ} (w : ℝ² → ℝ² [⋀^Fin n]→L[ℝ] ℝ) (x : HyperbolicPlane) :
    TangentSpace 𝓘(ℝ, ℝ²) x [⋀^Fin n]→L[ℝ] ℝ := w x

theorem formInLinearChart_toForm {n : ℕ} (w : ℝ² → ℝ² [⋀^Fin n]→L[ℝ] ℝ) :
    formInLinearChart 𝓘(ℝ, ℝ²) chart (.refl ℝ ℝ²) (toForm w) = w := by
  have h : formInChart 𝓘(ℝ, ℝ²) chart (toForm w) = w := by
    funext y
    ext v
    change w y (fun i => (chartDerivSymm 𝓘(ℝ, ℝ²) chart y : ℝ² →L[ℝ] ℝ²) (v i)) = _
    rw [chartDerivSymm_chart]
    rfl
  funext z
  ext v
  rw [formInLinearChart, h]
  rfl

theorem contMDiffFormOn_toForm {n : ℕ} {w : ℝ² → ℝ² [⋀^Fin n]→L[ℝ] ℝ} (hw : ContDiff ℝ 1 w) :
    ContMDiffFormOn 𝓘(ℝ, ℝ²) 1 (toForm w) univ := by
  have h := (contMDiffFormOn_iff_contDiffOn (V := ℝ²) (z := w) isOpen_univ (k := 1) (by simp)).2
    hw.contDiffOn
  exact h

private theorem exp_neg_eq (t : ℝ) : Real.exp (-t) = Real.exp t * Real.exp (-2 * t) := by
  rw [← Real.exp_add]
  ring_nf

section weighted

variable {a : ℝ} (ha : ∀ y : ℝ², chartDensity 𝓘(ℝ, ℝ²) chart y = a * Real.exp (y 0))

include ha

/-- `ρ G (p dx + q dy) = a e^x p dx + a e^{-x} q dy`. -/
private theorem weighted_one (p q : ℝ² → ℝ) :
    weightedFormInChart 𝓘(ℝ, ℝ²) chart (.refl ℝ ℝ²) (toForm fun z => p z • dx + q z • dy) =
      fun z => (a * Real.exp (z 0) * p z) • dx + (a * Real.exp (-z 0) * q z) • dy := by
  funext z
  ext v
  rw [weightedFormInChart, formInLinearChart_toForm]
  change chartDensity 𝓘(ℝ, ℝ²) chart z *
    (p z * dx (fun i => chartCometric 𝓘(ℝ, ℝ²) chart (.refl ℝ ℝ²) z (v i)) +
      q z * dy (fun i => chartCometric 𝓘(ℝ, ℝ²) chart (.refl ℝ ℝ²) z (v i))) = _ * dx v + _ * dy v
  rw [dx_apply, dy_apply, dx_apply, dy_apply, chartCometric_chart, ha, exp_neg_eq]
  simp
  ring

/-- `ρ G (f dx ∧ dy) = a e^{-x} f dx ∧ dy`. -/
private theorem weighted_two (f : ℝ² → ℝ) :
    weightedFormInChart 𝓘(ℝ, ℝ²) chart (.refl ℝ ℝ²) (toForm fun z => f z • dxdy) =
      fun z => (a * Real.exp (-z 0) * f z) • dxdy := by
  funext z
  ext v
  rw [weightedFormInChart, formInLinearChart_toForm]
  change chartDensity 𝓘(ℝ, ℝ²) chart z *
    (f z * dxdy (fun i => chartCometric 𝓘(ℝ, ℝ²) chart (.refl ℝ ℝ²) z (v i))) = _ * dxdy v
  rw [dxdy_apply, dxdy_apply, chartCometric_chart, chartCometric_chart, ha, exp_neg_eq]
  simp
  ring

end weighted

/-- `δ₀ (h₁ dx + h₂ dy) = -∂ₓ h₁ - ∂_y h₂` for the flat metric. -/
theorem flatCodiff_one {h₁ h₂ : ℝ² → ℝ} {z : ℝ²} {h₁' h₂' : ℝ² →L[ℝ] ℝ}
    (d1 : HasFDerivAt h₁ h₁' z) (d2 : HasFDerivAt h₂ h₂' z) (v : Fin 0 → ℝ²) :
    flatCodiff (fun z => h₁ z • dx + h₂ z • dy) z v =
      -(h₁' (EuclideanSpace.single 0 1) + h₂' (EuclideanSpace.single 1 1)) := by
  have d3 : HasFDerivAt (fun z => h₁ z • dx + h₂ z • dy) (h₁'.smulRight dx + h₂'.smulRight dy) z :=
    (d1.smul_const dx).add (d2.smul_const dy)
  have h : ∀ i : Fin 2, ((h₁'.smulRight dx + h₂'.smulRight dy)
      (EuclideanSpace.single i 1)).curryLeft (EuclideanSpace.single i 1) v =
        h₁' (EuclideanSpace.single i 1) * (EuclideanSpace.single i (1 : ℝ) : ℝ²) 0 +
          h₂' (EuclideanSpace.single i 1) * (EuclideanSpace.single i (1 : ℝ) : ℝ²) 1 := fun i => by
    rw [ContinuousAlternatingMap.curryLeft_apply_apply, _root_.add_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.smulRight_apply, _root_.add_apply,
      _root_.smul_apply, _root_.smul_apply, dx_apply, dy_apply]
    rfl
  rw [flatCodiff_eq (EuclideanSpace.basisFun (Fin 2) ℝ), d3.fderiv, Fin.sum_univ_two]
  simp only [EuclideanSpace.basisFun_apply]
  rw [_root_.neg_apply, _root_.add_apply, h, h]
  simp

/-- `δ₀ (h dx ∧ dy) = ∂_y h dx - ∂ₓ h dy` for the flat metric. -/
theorem flatCodiff_two {h : ℝ² → ℝ} {z : ℝ²} {h' : ℝ² →L[ℝ] ℝ} (d : HasFDerivAt h h' z) :
    flatCodiff (fun z => h z • dxdy) z =
      h' (EuclideanSpace.single 1 1) • dx - h' (EuclideanSpace.single 0 1) • dy := by
  rw [flatCodiff_eq (EuclideanSpace.basisFun (Fin 2) ℝ), (d.smul_const dxdy).fderiv,
    Fin.sum_univ_two]
  simp only [EuclideanSpace.basisFun_apply]
  ext v
  change -((h' (EuclideanSpace.single 0 1) * dxdy _) + (h' (EuclideanSpace.single 1 1) * dxdy _)) =
    h' (EuclideanSpace.single 1 1) * dx v - h' (EuclideanSpace.single 0 1) * dy v
  simp [dxdy_apply, dx_apply, dy_apply]
  ring

/-! ### The codifferential -/

private theorem hasFDerivAt_exp_coord (z : ℝ²) :
    HasFDerivAt (fun z : ℝ² => Real.exp (z 0)) (Real.exp (z 0) • coordX) z :=
  (show HasFDerivAt (fun z : ℝ² => z 0) coordX z from coordX.hasFDerivAt).exp

private theorem hasFDerivAt_exp_neg_coord (z : ℝ²) :
    HasFDerivAt (fun z : ℝ² => Real.exp (-z 0)) (Real.exp (-z 0) • -coordX) z :=
  (show HasFDerivAt (fun z : ℝ² => z 0) coordX z from coordX.hasFDerivAt).neg.exp

/-- The formula for `δ` in the chart. -/
private theorem mcodiff_toForm {n : ℕ} {w : ℝ² → ℝ² [⋀^Fin (n + 1)]→L[ℝ] ℝ}
    (hw : ContDiff ℝ 1 w) : mcodiff 𝓘(ℝ, ℝ²) (toForm w) = toForm fun z =>
      (chartDensity 𝓘(ℝ, ℝ²) chart z)⁻¹ •
        (flatCodiff (weightedFormInChart 𝓘(ℝ, ℝ²) chart (.refl ℝ ℝ²) (toForm w))
          z).compContinuousLinearMap (chartCometric 𝓘(ℝ, ℝ²) chart (.refl ℝ ℝ²) z).inverse := by
  funext z
  have h1 := (contMDiffFormOn_toForm hw).formInLinearChart_mcodiff (A := .refl ℝ ℝ²) isOpen_univ
    (isContDiffMetric.of_le (by simp)) isSmoothChart_chart (y := toPlane z)
    ⟨mem_univ _, mem_univ _⟩
  have h2 := congrFun (formInLinearChart_toForm
    (mcodiff (M := HyperbolicPlane) 𝓘(ℝ, ℝ²) (toForm w))) (toPlane z)
  exact h2.symm.trans h1

/-- **For the metric `dx² + e^{2x} dy²`: `δ (p dx + q dy) = -(∂ₓ p + p) - e^{-2x} ∂_y q`.** -/
theorem mcodiff_one {p q : ℝ² → ℝ} (hp : ContDiff ℝ 1 p) (hq : ContDiff ℝ 1 q) :
    mcodiff 𝓘(ℝ, ℝ²) (toForm fun z => p z • dx + q z • dy) = toForm fun z =>
      FormExamples.const ℝ² (-(fderiv ℝ p z (EuclideanSpace.single 0 1) + p z) -
        Real.exp (-2 * z 0) * fderiv ℝ q z (EuclideanSpace.single 1 1)) := by
  obtain ⟨a, ha0, ha⟩ := exists_chartDensity_eq
  rw [mcodiff_toForm (w := fun z => p z • dx + q z • dy)
    ((hp.smul contDiff_const).add (hq.smul contDiff_const)), weighted_one ha]
  congr 1
  funext z
  ext v
  have d1 : HasFDerivAt (fun z : ℝ² => a * Real.exp (z 0) * p z) _ z :=
    ((hasFDerivAt_exp_coord z).const_mul a).mul (hp.differentiable one_ne_zero z).hasFDerivAt
  have d2 : HasFDerivAt (fun z : ℝ² => a * Real.exp (-z 0) * q z) _ z :=
    ((hasFDerivAt_exp_neg_coord z).const_mul a).mul (hq.differentiable one_ne_zero z).hasFDerivAt
  change _ * flatCodiff _ z _ = -(fderiv ℝ p z (EuclideanSpace.single 0 1) + p z) -
    Real.exp (-2 * z 0) * fderiv ℝ q z (EuclideanSpace.single 1 1)
  rw [flatCodiff_one d1 d2, ha]
  have e1 : Real.exp (-2 * z 0) = (Real.exp (z 0))⁻¹ * (Real.exp (z 0))⁻¹ := by
    rw [← Real.exp_neg, ← Real.exp_add]
    ring_nf
  have e2 := Real.exp_pos (z 0)
  simp only [_root_.add_apply, _root_.smul_apply, _root_.neg_apply, coordX_apply, smul_eq_mul, e1,
    Real.exp_neg]
  simp
  field_simp
  ring

/-- **For the metric `dx² + e^{2x} dy²`: `δ (f dx ∧ dy) = e^{-2x} ∂_y f dx + (f - ∂ₓ f) dy`.** -/
theorem mcodiff_two {f : ℝ² → ℝ} (hf : ContDiff ℝ 1 f) :
    mcodiff 𝓘(ℝ, ℝ²) (toForm fun z => f z • dxdy) = toForm fun z =>
      (Real.exp (-2 * z 0) * fderiv ℝ f z (EuclideanSpace.single 1 1)) • dx +
        (f z - fderiv ℝ f z (EuclideanSpace.single 0 1)) • dy := by
  obtain ⟨a, ha0, ha⟩ := exists_chartDensity_eq
  rw [mcodiff_toForm (w := fun z => f z • dxdy) (hf.smul contDiff_const), weighted_two ha]
  congr 1
  funext z
  ext v
  have d1 : HasFDerivAt (fun z : ℝ² => a * Real.exp (-z 0) * f z) _ z :=
    ((hasFDerivAt_exp_neg_coord z).const_mul a).mul (hf.differentiable one_ne_zero z).hasFDerivAt
  rw [ha, flatCodiff_two d1]
  change _ * (_ * dx _ - _ * dy _) = _ * dx v + _ * dy v
  rw [dx_apply, dy_apply, dx_apply, dy_apply]
  simp only [ContinuousLinearMap.coe_coe, inverse_chartCometric_chart]
  have e1 : Real.exp (-2 * z 0) = (Real.exp (z 0))⁻¹ * (Real.exp (z 0))⁻¹ := by
    rw [← Real.exp_neg, ← Real.exp_add]
    ring_nf
  have e2 : Real.exp (2 * z 0) = Real.exp (z 0) * Real.exp (z 0) := by
    rw [← Real.exp_add]
    ring_nf
  have e3 := Real.exp_pos (z 0)
  simp only [_root_.add_apply, _root_.smul_apply, _root_.neg_apply, coordX_apply, smul_eq_mul, e1,
    e2, Real.exp_neg]
  simp
  field_simp
  ring

end HyperbolicPlane
