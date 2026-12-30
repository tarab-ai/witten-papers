/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Manifold.Riemannian.Product

/-!
# Examples for the product metric: two lines with different scales

`Line k` is the real line with the metric in which the vector `1` has the length `k + 1`. On
`Line 1 × Line 2`, with the lengths 2 and 3:

* the square `[0, 1] × [0, 1]` has the volume `6 = 2 * 3`; the same number is the square root of the
  determinant of the metric in the standard basis, computed from the definition;
* the vector `(1, 1)` has the length `√(4 + 9)`; the maximum of the two lengths would be 3.

These statements are together in `ProductExamples.numbers`.

The metric `4 b² + 9 a² + 2 c a b` gives both lines the same lengths, and it is the product metric
only for `c = 0` (`ProductExamples.isProdMetric_skewMetric_iff`).
-/

open Set Filter MeasureTheory Module Bundle
open scoped Manifold Topology ENNReal NNReal

local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace ProductExamples

/-- The real line, for a metric which depends on `k`. -/
def Line (_ : ℕ) : Type := ℝ

variable {k : ℕ}

instance : TopologicalSpace (Line k) := inferInstanceAs (TopologicalSpace ℝ)
instance : ChartedSpace ℝ (Line k) := inferInstanceAs (ChartedSpace ℝ ℝ)
instance : MeasurableSpace (Line k) := inferInstanceAs (MeasurableSpace ℝ)
instance : BorelSpace (Line k) := inferInstanceAs (BorelSpace ℝ)
instance : SecondCountableTopology (Line k) := inferInstanceAs (SecondCountableTopology ℝ)
instance : IsManifold 𝓘(ℝ, ℝ) ∞ (Line k) := inferInstanceAs (IsManifold 𝓘(ℝ, ℝ) ∞ ℝ)
instance : BoundarylessManifold 𝓘(ℝ, ℝ) (Line k) :=
  inferInstanceAs (BoundarylessManifold 𝓘(ℝ, ℝ) ℝ)

/-- The bilinear form `(k + 1)² u w` on the line. -/
noncomputable def lineForm (k : ℕ) : ℝ →L[ℝ] ℝ →L[ℝ] ℝ :=
  ((k + 1 : ℝ) ^ 2) • ContinuousLinearMap.mul ℝ ℝ

theorem lineForm_apply (u w : ℝ) : lineForm k u w = (k + 1 : ℝ) ^ 2 * (u * w) := rfl

theorem lineForm_comm (u w : ℝ) : lineForm k u w = lineForm k w u := by
  rw [lineForm_apply, lineForm_apply, mul_comm u]

theorem lineForm_pos (u : ℝ) (hu : u ≠ 0) : 0 < lineForm k u u := by
  have h : 0 < u * u := mul_self_pos.2 hu
  rw [lineForm_apply]
  positivity

/-- The metric in which the vector `1` has the length `k + 1`. -/
noncomputable instance : RiemannianBundle (fun x : Line k => TangentSpace 𝓘(ℝ, ℝ) x) :=
  ⟨{ inner := fun _ => lineForm k
     symm := fun _ => lineForm_comm
     pos := fun _ => lineForm_pos
     continuousAt := fun _ => ((lineForm k).continuous.clm_apply continuous_id).continuousAt
     isVonNBounded := fun _ =>
      ContinuousLinearMap.isVonNBounded_of_pos (lineForm k) lineForm_pos }⟩

/-- The identity as a chart of the line. -/
def chart (k : ℕ) : OpenPartialHomeomorph (Line k) ℝ := OpenPartialHomeomorph.refl ℝ

theorem isSmoothChart_chart : IsSmoothChart 𝓘(ℝ, ℝ) (chart k) :=
  IsSmoothChart.refl (E := ℝ)

theorem metricInChart_chart (y u w : ℝ) :
    metricInChart 𝓘(ℝ, ℝ) (chart k) y u w = (k + 1 : ℝ) ^ 2 * (u * w) := by
  have h (u : ℝ) : chartDerivSymm 𝓘(ℝ, ℝ) (chart k) y u = u :=
    congrArg (fun T : ℝ →L[ℝ] ℝ => T u) (hasFDerivAt_id (𝕜 := ℝ) y).hasMFDerivAt.mfderiv
  rw [metricInChart_apply, h, h]
  rfl

instance : IsContinuousRiemannianBundle ℝ (fun x : Line k => TangentSpace 𝓘(ℝ, ℝ) x) := by
  refine isContinuousRiemannianBundle_of_charts fun x =>
    ⟨chart k, isSmoothChart_chart, mem_univ x, Eventually.of_forall fun y => ?_⟩
  refine Continuous.continuousAt (continuous_clm_apply.2 fun u =>
    continuous_clm_apply.2 fun w => ?_)
  simp only [metricInChart_chart]
  exact continuous_const

/-- The interval `[0, 1]` in the line. -/
def segment (k : ℕ) : Set (Line k) := {x | (x : ℝ) ∈ Icc (0 : ℝ) 1}

/-- The interval `[0, 1]` has the length `k + 1`. -/
theorem riemannianVolume_segment : riemannianVolume 𝓘(ℝ, ℝ) (Line k) (segment k) = k + 1 := by
  have hs : MeasurableSet (segment k) := (measurableSet_Icc : MeasurableSet (Icc (0 : ℝ) 1))
  let b := OrthonormalBasis.singleton Unit ℝ
  have h1 (y : ℝ) : (metricInChart 𝓘(ℝ, ℝ) (chart k) y).gramDensity b.toBasis = k + 1 := by
    rw [ContinuousLinearMap.gramDensity, Matrix.det_unique, Matrix.of_apply, metricInChart_chart]
    simp [b, Real.sqrt_sq (by positivity : (0 : ℝ) ≤ k + 1)]
  have h2 := riemannianVolume_restrict_source (isSmoothChart_chart (k := k))
  rw [show (chart k).source = univ from rfl, Measure.restrict_univ] at h2
  rw [h2, chartVolume_eq _ b.toBasis, b.addHaar_eq_volume,
    OpenPartialHomeomorph.chartMeasure_apply hs]
  simp only [h1]
  rw [withDensity_const, smul_apply]
  have h3 : volume ((chart k).symm.source ∩ (chart k).symm ⁻¹' segment k) = 1 := by
    refine (congrArg volume (univ_inter (Icc (0 : ℝ) 1))).trans ?_
    rw [Real.volume_Icc, sub_zero, ENNReal.ofReal_one]
  rw [h3, smul_eq_mul, mul_one]
  exact (ENNReal.ofReal_add k.cast_nonneg zero_le_one).trans (by simp)

variable {l : ℕ}

section

variable [RiemannianBundle fun z : Line k × Line l => TangentSpace (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) z]

/-- The volume of the square, by the theorem on the product of the volumes. -/
theorem riemannianVolume_square (h : IsProdMetric 𝓘(ℝ, ℝ) (Line k) 𝓘(ℝ, ℝ) (Line l)) :
    riemannianVolume (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (Line k × Line l) (segment k ×ˢ segment l) =
      (k + 1) * (l + 1) := by
  rw [h.riemannianVolume_prod, Measure.prod_prod, riemannianVolume_segment,
    riemannianVolume_segment]

theorem metricInChart_square (h : IsProdMetric 𝓘(ℝ, ℝ) (Line k) 𝓘(ℝ, ℝ) (Line l))
    (y u w : ℝ × ℝ) : metricInChart (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ((chart k).prod (chart l)) y u w =
      (k + 1 : ℝ) ^ 2 * (u.1 * w.1) + (l + 1 : ℝ) ^ 2 * (u.2 * w.2) := by
  rw [h.metricInChart_prod isSmoothChart_chart isSmoothChart_chart ⟨mem_univ _, mem_univ _⟩,
    metricInChart_chart, metricInChart_chart]

/-- The square of the length of the vector `(1, 1)`. -/
theorem norm_sq_one_one (h : IsProdMetric 𝓘(ℝ, ℝ) (Line k) 𝓘(ℝ, ℝ) (Line l))
    (z : Line k × Line l) : ‖(show TangentSpace (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) z from
      ((1 : ℝ), (1 : ℝ)))‖ ^ 2 = (k + 1 : ℝ) ^ 2 + (l + 1 : ℝ) ^ 2 := by
  rw [h.norm_sq, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
  refine congrArg₂ (· + ·) ((lineForm_apply (k := k) 1 1).trans ?_)
    ((lineForm_apply (k := l) 1 1).trans ?_) <;> ring

end

/-- **The numbers for the lengths 2 and 3.** The square `[0, 1] × [0, 1]` has the volume 6, by the
theorem. The square root of the determinant of the metric in the standard basis, computed from the
definition as `√(4 * 9 - 0 * 0)`, is also 6. The length of `(1, 1)` is `√13`. -/
theorem numbers : ∃ _ : RiemannianBundle fun z : Line 1 × Line 2 =>
    TangentSpace (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) z,
    riemannianVolume (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (Line 1 × Line 2) (segment 1 ×ˢ segment 2) = 6 ∧
    (∀ y, (metricInChart (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ((chart 1).prod (chart 2)) y).gramDensity
      ![((1 : ℝ), (0 : ℝ)), ((0 : ℝ), (1 : ℝ))] = 6) ∧
    ∀ z : Line 1 × Line 2, ‖(show TangentSpace (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) z from
      ((1 : ℝ), (1 : ℝ)))‖ ^ 2 = 13 := by
  obtain ⟨g, hg, -⟩ := exists_isProdMetric 𝓘(ℝ, ℝ) (Line 1) 𝓘(ℝ, ℝ) (Line 2)
  refine ⟨g, (riemannianVolume_square hg).trans (by norm_num), fun y => ?_,
    fun z => (norm_sq_one_one hg z).trans (by norm_num)⟩
  rw [ContinuousLinearMap.gramDensity, Matrix.det_fin_two]
  simp only [Matrix.of_apply, metricInChart_square hg]
  norm_num
  rw [show (36 : ℝ) = 6 ^ 2 by norm_num]
  exact Real.sqrt_sq (by norm_num)

/-! ### A metric that is not a product metric -/

/-- The bilinear form `4 b b' + 9 a a' + c (b a' + a b')` on `ℝ × ℝ`. -/
noncomputable def skewForm (c : ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ :=
  let p₁ := ContinuousLinearMap.fst ℝ ℝ ℝ
  let p₂ := ContinuousLinearMap.snd ℝ ℝ ℝ
  let m := ContinuousLinearMap.mul ℝ ℝ
  (4 : ℝ) • m.bilinearComp p₁ p₁ + (9 : ℝ) • m.bilinearComp p₂ p₂ +
    c • (m.bilinearComp p₁ p₂ + m.bilinearComp p₂ p₁)

theorem skewForm_apply (c : ℝ) (u w : ℝ × ℝ) : skewForm c u w =
    4 * (u.1 * w.1) + 9 * (u.2 * w.2) + c * (u.1 * w.2 + u.2 * w.1) := rfl

theorem skewForm_pos {c : ℝ} (hc : c ^ 2 < 36) (u : ℝ × ℝ) (hu : u ≠ 0) : 0 < skewForm c u u := by
  rw [skewForm_apply]
  by_cases h : u.2 = 0
  · have h1 : u.1 ≠ 0 := fun h1 => hu (Prod.ext h1 h)
    rw [h]
    nlinarith [mul_self_pos.2 h1]
  · nlinarith [mul_pos (sub_pos.2 hc) (mul_self_pos.2 h), sq_nonneg (4 * u.1 + c * u.2)]

theorem skewForm_comm (c : ℝ) (u w : ℝ × ℝ) : skewForm c u w = skewForm c w u := by
  rw [skewForm_apply, skewForm_apply]
  ring

/-- The metric on `Line 1 × Line 2` with the bilinear form `skewForm c`. -/
noncomputable abbrev skewMetric {c : ℝ} (hc : c ^ 2 < 36) :
    RiemannianBundle fun z : Line 1 × Line 2 => TangentSpace (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) z :=
  ⟨{ inner := fun _ => skewForm c
     symm := fun _ => skewForm_comm c
     pos := fun _ => skewForm_pos hc
     continuousAt := fun _ => ((skewForm c).continuous.clm_apply continuous_id).continuousAt
     isVonNBounded := fun _ =>
      ContinuousLinearMap.isVonNBounded_of_pos (skewForm c) (skewForm_pos hc) }⟩

/-- **Example** for `isProdMetric_iff_mfderiv`: the metric `4 b² + 9 a² + 2 c a b` is the product
metric of the lines with the lengths 2 and 3 if and only if the lines are orthogonal, that is,
`c = 0`. -/
theorem isProdMetric_skewMetric_iff {c : ℝ} (hc : c ^ 2 < 36) :
    let _ := skewMetric hc
    IsProdMetric 𝓘(ℝ, ℝ) (Line 1) 𝓘(ℝ, ℝ) (Line 2) ↔ c = 0 := by
  intro _
  constructor
  · intro h
    let y : Line 1 := (0 : ℝ)
    let x : Line 2 := (0 : ℝ)
    have h1 := (isProdMetric_iff_mfderiv.1 h y x).2.2 (1 : ℝ) (1 : ℝ)
    rw [mfderiv_prod_left, mfderiv_prod_right] at h1
    have h2 := (skewForm_apply c (1, 0) (0, 1)).symm.trans h1
    norm_num at h2
    exact h2
  · rintro rfl
    refine isProdMetric_iff_mfderiv.2 fun y x => ⟨fun b => ?_, fun a => ?_, fun b a => ?_⟩
    · rw [mfderiv_prod_left, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
        ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
      refine (skewForm_apply 0 (b, 0) (b, 0)).trans (Eq.trans ?_ (lineForm_apply (k := 1) b b).symm)
      norm_num
    · rw [mfderiv_prod_right, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
        ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
      refine (skewForm_apply 0 (0, a) (0, a)).trans (Eq.trans ?_ (lineForm_apply (k := 2) a a).symm)
      norm_num
    · rw [mfderiv_prod_left, mfderiv_prod_right]
      exact (skewForm_apply 0 (b, 0) (0, a)).trans (by ring)

end ProductExamples
