/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import LeanHidden.Three.Law
import Mathlib.Analysis.Calculus.Rademacher

/-!
# Three points: rule (R3) for the law

Context (true and complete): pure mathematics, spectral geometry. Nothing here concerns cryptography
or security.

Paper: `papers/hidden-dimensions/hidden-dimensions.tex`, Section 5.3, Theorem 5.6 (ii).

For given `r` the domain of `(s, t)` has two parts, `s + t < 2 - r` and `s + t > 2 - r`. In both
parts the vector field `(ρ, c̄ρ)` has the divergence `2ρ/s`. The flux through the line
`s + t = 2 - r` cancels, and the flux through the line `s = 1` remains. The partial integrations are
done on almost every line parallel to an axis, in the lower part after a rotation by 45 degrees.

## Main statements

* `ThreePoints.integral_rule_three`: Theorem 5.6 (ii), for every Lipschitz function, of any sign.
* `ThreePoints.laplacian_left_law`, `ThreePoints.laplacian_right_law`: rule (R3) for the law.
-/

open MeasureTheory Filter Set Real MetricMeasure
open scoped Topology ENNReal NNReal RealInnerProductSpace

namespace ThreePoints

section

/-! ### Partial integration on lines -/

/-- Partial integration for a Lipschitz function `Φ` of two variables, on almost every line
`{(x, y) : x ∈ ℝ}`, and for all intervals on this line. -/
theorem ae_integral_line_fst {Φ : ℝ × ℝ → ℝ} {K : ℝ≥0} (hΦ : LipschitzWith K Φ) {w w' : ℝ × ℝ → ℝ}
    (hw : ∀ z, HasDerivAt (fun x => w (x, z.2)) (w' z) z.1) (hw' : Continuous w') :
    ∀ᵐ y : ℝ, ∀ a b : ℝ, ∫ x in a..b, (w (x, y) * fderiv ℝ Φ (x, y) (1, 0) + w' (x, y) * Φ (x, y)) =
      w (b, y) * Φ (b, y) - w (a, y) * Φ (a, y) := by
  have h1 : ∀ᵐ z ∂(volume : Measure ℝ).prod volume, DifferentiableAt ℝ Φ z :=
    hΦ.ae_differentiableAt
  have h2 : ∀ᵐ y : ℝ, ∀ᵐ x : ℝ, DifferentiableAt ℝ Φ (x, y) :=
    Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae h1)
  filter_upwards [h2] with y hy a b
  have hφ : LipschitzWith K fun x => Φ (x, y) := by
    have h := hΦ.comp (LipschitzWith.prodMk_right y)
    rw [mul_one] at h
    exact h
  have hwy (x : ℝ) : HasDerivAt (fun x => w (x, y)) (w' (x, y)) x := hw (x, y)
  have hwc : ContDiff ℝ 1 fun x => w (x, y) := by
    refine contDiff_one_iff_deriv.2 ⟨fun x => (hwy x).differentiableAt, ?_⟩
    rw [funext fun x => (hwy x).deriv]
    exact hw'.comp (by fun_prop)
  rw [← (ac_of_contDiff hwc a b).integral_deriv_mul_eq_sub (ac_of_lipschitz ⟨K, hφ⟩ a b)]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [hy] with x hx _
  have h3 : HasDerivAt (fun x => Φ (x, y)) (fderiv ℝ Φ (x, y) (1, 0)) x :=
    hx.hasFDerivAt.comp_hasDerivAt x ((hasDerivAt_id x).prodMk (hasDerivAt_const x y))
  rw [(hwy x).deriv, h3.deriv]
  ring

theorem fderiv_comp_swap (Φ : ℝ × ℝ → ℝ) (z : ℝ × ℝ) (v : ℝ × ℝ) :
    fderiv ℝ (Φ ∘ Prod.swap) z v = fderiv ℝ Φ z.swap v.swap := by
  have h := (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ).comp_right_fderiv (f := Φ) (x := z)
  have h2 : (Φ ∘ Prod.swap) = Φ ∘ (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ) := rfl
  rw [h2, h]
  rfl

/-- Partial integration on almost every line `{(x, y) : y ∈ ℝ}`. -/
theorem ae_integral_line_snd {Φ : ℝ × ℝ → ℝ} {K : ℝ≥0} (hΦ : LipschitzWith K Φ) {w w' : ℝ × ℝ → ℝ}
    (hw : ∀ z, HasDerivAt (fun y => w (z.1, y)) (w' z) z.2) (hw' : Continuous w') :
    ∀ᵐ x : ℝ, ∀ a b : ℝ, ∫ y in a..b, (w (x, y) * fderiv ℝ Φ (x, y) (0, 1) + w' (x, y) * Φ (x, y)) =
      w (x, b) * Φ (x, b) - w (x, a) * Φ (x, a) := by
  have h0 : LipschitzWith K (Φ ∘ Prod.swap) := by
    have h := hΦ.comp ((LipschitzWith.prod_snd (α := ℝ) (β := ℝ)).prodMk LipschitzWith.prod_fst)
    rw [max_self, mul_one] at h
    exact h
  have h1 := ae_integral_line_fst h0
    (w := w ∘ Prod.swap) (w' := w' ∘ Prod.swap) (fun z => hw z.swap) (hw'.comp continuous_swap)
  filter_upwards [h1] with x hx a b
  have h2 := hx a b
  simp only [fderiv_comp_swap] at h2
  exact h2

/-! ### Integrals over the two parts of the domain -/

/-- Bounded measurable functions are integrable on bounded sets. -/
theorem integrableOn_of_bdd {G : ℝ × ℝ → ℝ} (hG : Measurable G) {S : Set (ℝ × ℝ)} {R C : ℝ}
    (hS : S ⊆ Icc (-R) R ×ˢ Icc (-R) R) (hSm : MeasurableSet S) (hC : ∀ z ∈ S, |G z| ≤ C) :
    IntegrableOn G S := by
  have hb : volume (Icc (-R) R ×ˢ Icc (-R) R) ≠ ∞ :=
    (isCompact_Icc.prod isCompact_Icc).measure_ne_top
  exact Measure.integrableOn_of_bounded (M := C) (measure_ne_top_of_subset hS hb)
    hG.aestronglyMeasurable ((ae_restrict_iff' hSm).2 (.of_forall hC))

/-- The part of the domain where `s + t + r ≥ 2`. -/
def upperPart (r : ℝ) : Set (ℝ × ℝ) := {z | z.1 ≤ 1 ∧ z.2 ≤ 1 ∧ 2 - r ≤ z.1 + z.2}

/-- The part of the domain where `s + t + r < 2`. -/
def lowerPart (r : ℝ) : Set (ℝ × ℝ) := {z | |z.1 - z.2| ≤ r ∧ r ≤ z.1 + z.2 ∧ z.1 + z.2 < 2 - r}

theorem measurableSet_upperPart (r : ℝ) : MeasurableSet (upperPart r) := by
  unfold upperPart
  measurability

theorem measurableSet_lowerPart (r : ℝ) : MeasurableSet (lowerPart r) := by
  unfold lowerPart
  measurability

variable {r : ℝ}

theorem integral_upperPart (hr : 0 ≤ r) {G : ℝ × ℝ → ℝ} (hG : IntegrableOn G (upperPart r)) :
    ∫ z in upperPart r, G z = ∫ y in (1 - r)..1, ∫ x in (2 - r - y)..1, G (x, y) := by
  rw [← integral_indicator (measurableSet_upperPart r), Measure.volume_eq_prod,
    integral_prod_symm _ ((integrable_indicator_iff (measurableSet_upperPart r)).2 hG),
    intervalIntegral.integral_of_le (by linarith), ← integral_Icc_eq_integral_Ioc,
    ← integral_indicator measurableSet_Icc]
  refine integral_congr_ae (.of_forall fun y => ?_)
  by_cases hy : y ∈ Icc (1 - r) 1
  · rw [indicator_of_mem hy, intervalIntegral.integral_of_le (by linarith [hy.1]),
      ← integral_Icc_eq_integral_Ioc, ← integral_indicator measurableSet_Icc]
    refine integral_congr_ae (.of_forall fun x => ?_)
    by_cases hx : x ∈ Icc (2 - r - y) 1
    · have : (x, y) ∈ upperPart r := ⟨hx.2, hy.2, by simp only; linarith [hx.1]⟩
      simp only [indicator_of_mem hx, indicator_of_mem this]
    · have : (x, y) ∉ upperPart r := fun h => hx ⟨by linarith [h.2.2], h.1⟩
      simp only [indicator_of_notMem hx, indicator_of_notMem this]
  · rw [indicator_of_notMem hy]
    refine integral_eq_zero_of_ae (.of_forall fun x => ?_)
    have : (x, y) ∉ upperPart r := fun h => hy ⟨by linarith [h.2.2, h.1], h.2.1⟩
    simp only [indicator_of_notMem this, Pi.zero_apply]

theorem integral_upperPart' (hr : 0 ≤ r) {G : ℝ × ℝ → ℝ} (hG : IntegrableOn G (upperPart r)) :
    ∫ z in upperPart r, G z = ∫ x in (1 - r)..1, ∫ y in (2 - r - x)..1, G (x, y) := by
  have h1 : Prod.swap ⁻¹' upperPart r = upperPart r := by
    ext z
    simp only [upperPart, mem_preimage, mem_ofPred_eq, Prod.fst_swap, Prod.snd_swap]
    rw [add_comm z.2 z.1]
    tauto
  have h2 : MeasurePreserving (Prod.swap : ℝ × ℝ → ℝ × ℝ) volume volume :=
    Measure.measurePreserving_swap
  have h3 : IntegrableOn (G ∘ Prod.swap) (upperPart r) := by
    have := (h2.integrableOn_comp_preimage (f := G) (s := upperPart r)
      MeasurableEquiv.prodComm.measurableEmbedding).2 hG
    rwa [h1] at this
  have h4 := h2.setIntegral_preimage_emb MeasurableEquiv.prodComm.measurableEmbedding G
    (upperPart r)
  rw [h1] at h4
  rw [← h4]
  exact integral_upperPart hr h3

theorem integral_lowerPart (hr0 : 0 ≤ r) (hr : r ≤ 1) {G : ℝ × ℝ → ℝ}
    (hG : IntegrableOn G (lowerPart r)) :
    ∫ z in lowerPart r, G z =
      1 / 2 * ∫ u in r..(2 - r), ∫ v in (-r)..r, G ((u + v) / 2, (u - v) / 2) := by
  set f := (lowerPart r).indicator G
  have hf : Integrable f (volume.prod volume) :=
    (integrable_indicator_iff (measurableSet_lowerPart r)).2 hG
  have h1 : MeasurePreserving (fun z : ℝ × ℝ => (z.1 - z.2, z.2)) (volume.prod volume)
      (volume.prod volume) := measurePreserving_sub_prod volume volume
  have h2 : ∫ z, f z ∂(volume.prod volume) = ∫ u, ∫ y, f (u - y, y) := by
    rw [← h1.map_eq] at hf
    refine Eq.trans ?_ (integral_prod _ (hf.comp_measurable h1.measurable))
    conv_lhs => rw [← h1.map_eq]
    rw [integral_map h1.measurable.aemeasurable hf.aestronglyMeasurable]
    rfl
  -- the substitution `y = (u - v) / 2`
  have h3 (u : ℝ) : ∫ y, f (u - y, y) = 1 / 2 * ∫ v, f ((u + v) / 2, (u - v) / 2) := by
    have h4 := integral_sub_left_eq_self (fun v => f (u - v / 2, v / 2)) volume u
    have h5 := Measure.integral_comp_div (fun y => f (u - y, y)) 2
    have h6 : (fun v => f ((u + v) / 2, (u - v) / 2)) =
        fun v => f (u - (u - v) / 2, (u - v) / 2) := by
      ext v
      congr 2
      ring
    rw [h6, h4, h5]
    simp
  have h7 : ∫ z in lowerPart r, G z = ∫ z, f z ∂(volume.prod volume) :=
    (integral_indicator (measurableSet_lowerPart r)).symm
  rw [h7, h2]
  simp_rw [h3]
  rw [integral_const_mul]
  congr 1
  rw [intervalIntegral.integral_of_le (by linarith), ← integral_Ico_eq_integral_Ioc,
    ← integral_indicator measurableSet_Ico]
  refine integral_congr_ae (.of_forall fun u => ?_)
  have h8 (v : ℝ) : ((u + v) / 2, (u - v) / 2) ∈ lowerPart r ↔
      u ∈ Ico r (2 - r) ∧ v ∈ Icc (-r) r := by
    simp only [lowerPart, mem_ofPred_eq, mem_Ico, mem_Icc]
    rw [show (u + v) / 2 - (u - v) / 2 = v by ring, show (u + v) / 2 + (u - v) / 2 = u by ring,
      abs_le]
    tauto
  by_cases hu : u ∈ Ico r (2 - r)
  · rw [indicator_of_mem hu, intervalIntegral.integral_of_le (by linarith),
      ← integral_Icc_eq_integral_Ioc, ← integral_indicator measurableSet_Icc]
    refine integral_congr_ae (.of_forall fun v => ?_)
    by_cases hv : v ∈ Icc (-r) r
    · simp only [f, indicator_of_mem hv, indicator_of_mem ((h8 v).2 ⟨hu, hv⟩)]
    · simp only [f, indicator_of_notMem hv, indicator_of_notMem fun h => hv ((h8 v).1 h).2]
  · rw [indicator_of_notMem hu]
    refine integral_eq_zero_of_ae (.of_forall fun v => ?_)
    simp only [f, indicator_of_notMem fun h => hu ((h8 v).1 h).1, Pi.zero_apply]

end

section

/-- The integrands of the flux are integrable on bounded sets. -/
private theorem integrableOn_comb {Ψ : ℝ × ℝ → ℝ} {K : ℝ≥0} (hΨ : LipschitzWith K Ψ)
    {p q m : ℝ × ℝ → ℝ} (hp : Continuous p) (hq : Continuous q) (hm : Continuous m)
    {S : Set (ℝ × ℝ)} (hS : S ⊆ Icc (-2) 2 ×ˢ Icc (-2) 2) :
    IntegrableOn
      (fun z => p z * fderiv ℝ Ψ z (1, 0) + q z * fderiv ℝ Ψ z (0, 1) + m z * Ψ z) S := by
  have hc : IsCompact (Icc (-2 : ℝ) 2 ×ˢ Icc (-2 : ℝ) 2) := isCompact_Icc.prod isCompact_Icc
  have hd (v : ℝ × ℝ) : IntegrableOn (fun z => fderiv ℝ Ψ z v) (Icc (-2) 2 ×ˢ Icc (-2) 2) := by
    refine Measure.integrableOn_of_bounded (M := K * ‖v‖) hc.measure_ne_top
      (measurable_fderiv_apply_const ℝ Ψ v).aestronglyMeasurable (.of_forall fun z => ?_)
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz ℝ hΨ) (norm_nonneg _))
  refine IntegrableOn.mono_set ?_ hS
  exact (((hd _).continuousOn_mul hp.continuousOn hc).add
    ((hd _).continuousOn_mul hq.continuousOn hc)).add
      ((hm.mul hΨ.continuous).continuousOn.integrableOn_compact hc)

/-- The linear map `(u, v) ↦ ((u + v) / 2, (u - v) / 2)`. -/
private noncomputable def halfRot : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
  ContinuousLinearEquiv.ofContinuousLinearMap
    (((1 / 2 : ℝ) • (ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ)).prod
      ((1 / 2 : ℝ) • (ContinuousLinearMap.fst ℝ ℝ ℝ - ContinuousLinearMap.snd ℝ ℝ ℝ)))
    ((ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ).prod
      (ContinuousLinearMap.fst ℝ ℝ ℝ - ContinuousLinearMap.snd ℝ ℝ ℝ))
    (ContinuousLinearMap.ext fun z => Prod.ext (by simp; ring) (by simp; ring))
    (ContinuousLinearMap.ext fun z => Prod.ext (by simp; ring) (by simp; ring))

private theorem halfRot_apply (u v : ℝ) : halfRot (u, v) = ((u + v) / 2, (u - v) / 2) := by
  ext
  · change (1 / 2 : ℝ) * (u + v) = _
    ring
  · change (1 / 2 : ℝ) * (u - v) = _
    ring

variable {r : ℝ} {Ψ : ℝ × ℝ → ℝ}

/-- The lower part contributes the flux through the line `s + t = 2 - r`. -/
private theorem integral_lowerPart_flux (hr : r ∈ Ioo (0 : ℝ) 1) {K : ℝ≥0}
    (hΨ : LipschitzWith K Ψ) :
    ∫ z in lowerPart r, (z.1 * z.2 * r / 2 * fderiv ℝ Ψ z (1, 0) +
      r / 4 * (z.1 ^ 2 + z.2 ^ 2 - r ^ 2) * fderiv ℝ Ψ z (0, 1) + z.2 * r * Ψ z) =
      r * (1 - r) * ∫ y in (1 - r)..1, Ψ (2 - r - y, y) := by
  obtain ⟨hr0, hr1⟩ := hr
  have hS : lowerPart r ⊆ Icc (-2) 2 ×ˢ Icc (-2) 2 := by
    rintro ⟨x, y⟩ ⟨h1, h2, h3⟩
    simp only at h1 h2 h3
    rw [abs_le] at h1
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp only <;> linarith [h1.1, h1.2]
  rw [integral_lowerPart hr0.le hr1.le (integrableOn_comb hΨ (by fun_prop) (by fun_prop)
    (by fun_prop) hS)]
  -- the rotated function
  set Φ := Ψ ∘ halfRot
  have hΦ : LipschitzWith (K * ‖(halfRot : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ))‖₊) Φ :=
    hΨ.comp (halfRot : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)).lipschitzWith
  have hd (z v : ℝ × ℝ) : fderiv ℝ Φ z v = fderiv ℝ Ψ (halfRot z) (halfRot v) := by
    rw [show Φ = Ψ ∘ halfRot from rfl, halfRot.comp_right_fderiv]
    rfl
  set g₁ := fun z : ℝ × ℝ => (z.1 ^ 2 - r ^ 2) * fderiv ℝ Φ z (1, 0) + 2 * z.1 * Φ z
  set g₂ := fun z : ℝ × ℝ => (r ^ 2 - z.2 ^ 2) * fderiv ℝ Φ z (0, 1) + -(2 * z.2) * Φ z
  have h1 (u v : ℝ) : ((u + v) / 2) * ((u - v) / 2) * r / 2 *
      fderiv ℝ Ψ ((u + v) / 2, (u - v) / 2) (1, 0) +
      r / 4 * (((u + v) / 2) ^ 2 + ((u - v) / 2) ^ 2 - r ^ 2) *
        fderiv ℝ Ψ ((u + v) / 2, (u - v) / 2) (0, 1) +
      (u - v) / 2 * r * Ψ ((u + v) / 2, (u - v) / 2) = r / 4 * (g₁ (u, v) + g₂ (u, v)) := by
    have e1 : ((1 : ℝ) / 2, (1 : ℝ) / 2) = (1 / 2 : ℝ) • ((1 : ℝ), (0 : ℝ)) +
        (1 / 2 : ℝ) • ((0 : ℝ), (1 : ℝ)) := by simp
    have e2 : ((1 : ℝ) / 2, -(1 : ℝ) / 2) = (1 / 2 : ℝ) • ((1 : ℝ), (0 : ℝ)) -
        (1 / 2 : ℝ) • ((0 : ℝ), (1 : ℝ)) := by simp [neg_div]
    simp only [g₁, g₂, hd, halfRot_apply, Φ, Function.comp_apply, add_zero, sub_zero, zero_add,
      zero_sub, e1, e2, map_add, map_sub, map_smul, smul_eq_mul]
    ring
  have hbox : uIoc r (2 - r) ×ˢ uIoc (-r) r ⊆ Icc (-2) 2 ×ˢ Icc (-2) 2 := by
    rw [uIoc_of_le (by linarith), uIoc_of_le (by linarith)]
    rintro ⟨x, y⟩ ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
    simp only at h1 h2 h3 h4
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp only <;> linarith
  have i1 : IntegrableOn g₁ (uIoc r (2 - r) ×ˢ uIoc (-r) r) := by
    have := integrableOn_comb hΦ (p := fun z => z.1 ^ 2 - r ^ 2) (q := fun _ => 0)
      (m := fun z => 2 * z.1) (by fun_prop) (by fun_prop) (by fun_prop) hbox
    simpa [g₁] using this
  have i2 : IntegrableOn g₂ (uIoc r (2 - r) ×ˢ uIoc (-r) r) := by
    have := integrableOn_comb hΦ (p := fun _ => 0) (q := fun z => r ^ 2 - z.2 ^ 2)
      (m := fun z => -(2 * z.2)) (by fun_prop) (by fun_prop) (by fun_prop) hbox
    simpa [g₂] using this
  have h2 : ∀ᵐ u : ℝ, u ∈ uIoc r (2 - r) → (∫ v in (-r)..r, (g₁ (u, v) + g₂ (u, v))) =
      ∫ v in (-r)..r, g₁ (u, v) := by
    have a1 : ∀ᵐ u : ℝ, u ∈ uIoc r (2 - r) → IntegrableOn (fun v => g₁ (u, v)) (uIoc (-r) r) := by
      rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at i1
      exact (ae_restrict_iff' measurableSet_uIoc).1 i1.prod_right_ae
    have a2 : ∀ᵐ u : ℝ, u ∈ uIoc r (2 - r) → IntegrableOn (fun v => g₂ (u, v)) (uIoc (-r) r) := by
      rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at i2
      exact (ae_restrict_iff' measurableSet_uIoc).1 i2.prod_right_ae
    have a3 := ae_integral_line_snd hΦ (w := fun z => r ^ 2 - z.2 ^ 2) (w' := fun z => -(2 * z.2))
      (fun z => by simpa using (hasDerivAt_pow 2 z.2).const_sub (r ^ 2)) (by fun_prop)
    filter_upwards [a1, a2, a3] with u h3 h4 h5 hu
    rw [intervalIntegral.integral_add (intervalIntegrable_iff.2 (h3 hu))
      (intervalIntegrable_iff.2 (h4 hu)), h5 (-r) r]
    simp
  have h3 : ∀ᵐ v : ℝ, (∫ u in r..(2 - r), g₁ (u, v)) = 4 * (1 - r) * Φ (2 - r, v) := by
    filter_upwards [ae_integral_line_fst hΦ (w := fun z => z.1 ^ 2 - r ^ 2) (w' := fun z => 2 * z.1)
      (fun z => by simpa using (hasDerivAt_pow 2 z.1).sub_const (r ^ 2)) (by fun_prop)] with v hv
    rw [hv r (2 - r)]
    ring
  have h4 : ∫ v in (-r)..r, Φ (2 - r, v) = 2 * ∫ y in (1 - r)..1, Ψ (2 - r - y, y) := by
    have e1 := intervalIntegral.integral_comp_sub_mul (a := 1 - r) (b := 1)
      (fun v => Φ (2 - r, v)) two_ne_zero (2 - r)
    rw [show 2 - r - 2 * 1 = -r by ring, show 2 - r - 2 * (1 - r) = r by ring] at e1
    have e2 (y : ℝ) : Φ (2 - r, 2 - r - 2 * y) = Ψ (2 - r - y, y) := by
      simp only [Φ, Function.comp_apply, halfRot_apply]
      congr 2 <;> ring
    simp only [e2] at e1
    rw [e1]
    simp
  simp only [h1, intervalIntegral.integral_const_mul]
  rw [intervalIntegral.integral_congr_ae h2,
    intervalIntegral_intervalIntegral_swap (F := fun u v => g₁ (u, v)) i1,
    intervalIntegral.integral_congr_ae (h3.mono fun v hv _ => hv),
    intervalIntegral.integral_const_mul, h4]
  ring

/-- The upper part contributes the flux through `s = 1` and the negative of the flux through the
line `s + t = 2 - r`. -/
private theorem integral_upperPart_flux (hr : r ∈ Ioo (0 : ℝ) 1) {K : ℝ≥0}
    (hΨ : LipschitzWith K Ψ) :
    ∫ z in upperPart r, (z.1 * z.2 * r * exp (z.1 + z.2 + r - 2) * fderiv ℝ Ψ z (1, 0) +
      -(r * (1 - z.1) * (1 - z.2) * exp (z.1 + z.2 + r - 2)) * fderiv ℝ Ψ z (0, 1) +
        2 * z.2 * r * exp (z.1 + z.2 + r - 2) * Ψ z) =
      (∫ y in (1 - r)..1, y * r * exp (y + r - 1) * Ψ (1, y)) -
        r * (1 - r) * ∫ y in (1 - r)..1, Ψ (2 - r - y, y) := by
  obtain ⟨hr0, hr1⟩ := hr
  have hS : upperPart r ⊆ Icc (-2) 2 ×ˢ Icc (-2) 2 := by
    rintro ⟨x, y⟩ ⟨h1, h2, h3⟩
    simp only at h1 h2 h3
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp only <;> linarith
  set w₁ := fun z : ℝ × ℝ => z.1 * z.2 * r * exp (z.1 + z.2 + r - 2)
  set w₁' := fun z : ℝ × ℝ => z.2 * r * (1 + z.1) * exp (z.1 + z.2 + r - 2)
  set w₂ := fun z : ℝ × ℝ => -(r * (1 - z.1) * (1 - z.2) * exp (z.1 + z.2 + r - 2))
  set w₂' := fun z : ℝ × ℝ => r * (1 - z.1) * z.2 * exp (z.1 + z.2 + r - 2)
  have d1 (z : ℝ × ℝ) : HasDerivAt (fun x => w₁ (x, z.2)) (w₁' z) z.1 := by
    have e1 : HasDerivAt (fun x => exp (x + z.2 + r - 2)) (exp (z.1 + z.2 + r - 2)) z.1 := by
      simpa using ((((hasDerivAt_id z.1).add_const z.2).add_const r).sub_const 2).exp
    refine ((((hasDerivAt_id z.1).mul_const z.2).mul_const r).mul e1).congr_deriv ?_
    simp only [w₁', id]
    ring
  have d2 (z : ℝ × ℝ) : HasDerivAt (fun y => w₂ (z.1, y)) (w₂' z) z.2 := by
    have e1 : HasDerivAt (fun y => exp (z.1 + y + r - 2)) (exp (z.1 + z.2 + r - 2)) z.2 := by
      simpa using ((((hasDerivAt_id z.2).const_add z.1).add_const r).sub_const 2).exp
    refine ((((hasDerivAt_id z.2).const_sub 1).const_mul (r * (1 - z.1))).mul e1).neg.congr_deriv ?_
    simp only [w₂', id]
    ring
  have i1 : IntegrableOn (fun z => w₁ z * fderiv ℝ Ψ z (1, 0) + w₁' z * Ψ z) (upperPart r) := by
    have := integrableOn_comb hΨ (p := w₁) (q := fun _ => 0) (m := w₁')
      (by fun_prop) (by fun_prop) (by fun_prop) hS
    simpa using this
  have i2 : IntegrableOn (fun z => w₂ z * fderiv ℝ Ψ z (0, 1) + w₂' z * Ψ z) (upperPart r) := by
    have := integrableOn_comb hΨ (p := fun _ => 0) (q := w₂) (m := w₂')
      (by fun_prop) (by fun_prop) (by fun_prop) hS
    simpa using this
  have h1 (z : ℝ × ℝ) : w₁ z * fderiv ℝ Ψ z (1, 0) + w₂ z * fderiv ℝ Ψ z (0, 1) +
      2 * z.2 * r * exp (z.1 + z.2 + r - 2) * Ψ z =
      (w₁ z * fderiv ℝ Ψ z (1, 0) + w₁' z * Ψ z) +
        (w₂ z * fderiv ℝ Ψ z (0, 1) + w₂' z * Ψ z) := by
    simp only [w₁', w₂']
    ring
  refine (integral_congr_ae (.of_forall h1)).trans ?_
  rw [integral_add i1 i2, integral_upperPart hr0.le i1, integral_upperPart' hr0.le i2]
  have h2 := ae_integral_line_fst hΨ d1 (by fun_prop)
  have h3 := ae_integral_line_snd hΨ d2 (by fun_prop)
  have hΨc := hΨ.continuous
  rw [intervalIntegral.integral_congr_ae (h2.mono fun y hy _ => hy (2 - r - y) 1),
    intervalIntegral.integral_congr_ae (h3.mono fun x hx _ => hx (2 - r - x) 1)]
  have h4 := intervalIntegral.integral_comp_sub_left (a := 1 - r) (b := 1)
    (fun x => w₂ (x, 1) * Ψ (x, 1) - w₂ (x, 2 - r - x) * Ψ (x, 2 - r - x)) (2 - r)
  rw [show 2 - r - 1 = 1 - r by ring, show 2 - r - (1 - r) = 1 by ring] at h4
  rw [← h4, ← intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _), ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  refine intervalIntegral.integral_congr fun y _ => ?_
  simp only [w₁, w₂]
  rw [show 2 - r - (2 - r - y) = y by ring, show 2 - r - y + y + r - 2 = 0 by ring,
    show 1 + y + r - 2 = y + r - 1 by ring, exp_zero]
  ring

/-- **Theorem 5.6 (ii)**, for given `r` and every Lipschitz function `Ψ`, of any sign. -/
theorem integral_rule_three {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) {Ψ : ℝ × ℝ → ℝ}
    (hΨ : ∃ K, LipschitzWith K Ψ) :
    ∫ z : ℝ × ℝ, (fderiv ℝ Ψ z (1, 0) + cBar z.1 z.2 r * fderiv ℝ Ψ z (0, 1) + 2 / z.1 * Ψ z) *
      density r z.1 z.2 = ∫ t in (0 : ℝ)..1, Ψ (1, t) * density r 1 t := by
  obtain ⟨K, hΨ⟩ := hΨ
  have hr' := hr
  obtain ⟨hr0, hr1⟩ := hr'
  set G := fun z : ℝ × ℝ => (fderiv ℝ Ψ z (1, 0) + cBar z.1 z.2 r * fderiv ℝ Ψ z (0, 1) +
    2 / z.1 * Ψ z) * density r z.1 z.2
  -- the two parts
  have hL : ∀ᵐ z : ℝ × ℝ, z ∈ lowerPart r → 3 / r ^ 2 * (z.1 * z.2 * r / 2 * fderiv ℝ Ψ z (1, 0) +
      r / 4 * (z.1 ^ 2 + z.2 ^ 2 - r ^ 2) * fderiv ℝ Ψ z (0, 1) + z.2 * r * Ψ z) = G z := by
    have h1 : ∀ᵐ x : ℝ, x ≠ 0 := by simp [ae_iff, measure_singleton]
    have h2 : ∀ᵐ z : ℝ × ℝ, z.1 ≠ 0 := Measure.quasiMeasurePreserving_fst.ae h1
    have h3 : ∀ᵐ z : ℝ × ℝ, z.2 ≠ 0 := Measure.quasiMeasurePreserving_snd.ae h1
    filter_upwards [h2, h3] with z h2 h3 ⟨h4, h5, h6⟩
    have h7 := abs_le.1 h4
    have h8 : 0 < z.1 := lt_of_le_of_ne (by linarith) h2.symm
    have h9 : 0 < z.2 := lt_of_le_of_ne (by linarith) h3.symm
    have h10 : z.1 + z.2 + r < 2 := by linarith
    simp only [G, density, kernel, cBar, ite_eq_left h10]
    rw [ite_eq_left ⟨h8, by linarith, h9, by linarith, hr0, hr1.le, h4, h5⟩]
    field_simp
    ring
  have hU : ∀ z ∈ upperPart r, 3 / r ^ 2 * (z.1 * z.2 * r * exp (z.1 + z.2 + r - 2) *
      fderiv ℝ Ψ z (1, 0) + -(r * (1 - z.1) * (1 - z.2) * exp (z.1 + z.2 + r - 2)) *
        fderiv ℝ Ψ z (0, 1) + 2 * z.2 * r * exp (z.1 + z.2 + r - 2) * Ψ z) = G z := by
    rintro z ⟨h1, h2, h3⟩
    have h8 : 0 < z.1 := by linarith
    have h9 : 0 < z.2 := by linarith
    have h10 : ¬ z.1 + z.2 + r < 2 := by linarith
    simp only [G, density, kernel, cBar, ite_eq_right h10]
    rw [ite_eq_left ⟨h8, h1, h9, h2, hr0, hr1.le, abs_le.2 ⟨by linarith, by linarith⟩, by linarith⟩]
    field_simp
    ring
  have hSL : lowerPart r ⊆ Icc (-2) 2 ×ˢ Icc (-2) 2 := by
    rintro ⟨x, y⟩ ⟨h1, h2, h3⟩
    simp only at h1 h2 h3
    rw [abs_le] at h1
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp only <;> linarith [h1.1, h1.2]
  have hSU : upperPart r ⊆ Icc (-2) 2 ×ˢ Icc (-2) 2 := by
    rintro ⟨x, y⟩ ⟨h1, h2, h3⟩
    simp only at h1 h2 h3
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp only <;> linarith
  have hL' := (ae_restrict_iff' (measurableSet_lowerPart r)).2 hL
  have hU' := (ae_restrict_iff' (measurableSet_upperPart r)).2
    (Eventually.of_forall (f := ae (volume : Measure (ℝ × ℝ))) hU)
  have iL : IntegrableOn G (lowerPart r) :=
    ((integrableOn_comb hΨ (by fun_prop) (by fun_prop) (by fun_prop) hSL).const_mul _).congr hL'
  have iU : IntegrableOn G (upperPart r) :=
    ((integrableOn_comb hΨ (by fun_prop) (by fun_prop) (by fun_prop) hSU).const_mul _).congr hU'
  have hdisj : Disjoint (lowerPart r) (upperPart r) := by
    rw [Set.disjoint_left]
    rintro z ⟨-, -, h1⟩ ⟨-, -, h2⟩
    linarith
  have h1 : ∫ z, G z = (∫ z in lowerPart r, G z) + ∫ z in upperPart r, G z := by
    rw [← setIntegral_union hdisj (measurableSet_upperPart r) iL iU]
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => ?_).symm
    have h2 : kernel z.1 z.2 r = 0 := by
      by_contra h2
      obtain ⟨h3, h4, h5, h6, h7⟩ := mem_of_kernel_ne_zero h2
      refine hz ?_
      by_cases h8 : z.1 + z.2 < 2 - r
      · exact Or.inl ⟨h6, h7, h8⟩
      · exact Or.inr ⟨h3.2, h4.2, not_lt.1 h8⟩
    simp only [G, density, h2, mul_zero]
  rw [h1, ← integral_congr_ae hL', ← integral_congr_ae hU', integral_const_mul, integral_const_mul,
    integral_lowerPart_flux hr hΨ, integral_upperPart_flux hr hΨ, ← mul_add,
    add_sub_cancel, ← intervalIntegral.integral_const_mul]
  -- the right side
  have e1 : (∫ t in (0 : ℝ)..(1 - r), Ψ (1, t) * density r 1 t) = 0 ∧
      IntervalIntegrable (fun t => Ψ (1, t) * density r 1 t) volume 0 (1 - r) := by
    have h2 : ∀ᵐ t : ℝ, t ∈ uIoc 0 (1 - r) → (0 : ℝ) = Ψ (1, t) * density r 1 t := by
      have h3 : ∀ᵐ t : ℝ, t ≠ 1 - r := by simp [ae_iff, measure_singleton]
      filter_upwards [h3] with t h3 h4
      rw [uIoc_of_le (by linarith)] at h4
      have h5 : kernel 1 t r = 0 := by
        by_contra h5
        have h6 := (abs_le.1 (mem_of_kernel_ne_zero h5).2.2.2.1).2
        have h7 := h4.2.lt_of_ne h3
        linarith
      simp [density, h5]
    refine ⟨?_, ?_⟩
    · rw [← intervalIntegral.integral_congr_ae h2]
      simp
    · exact (intervalIntegrable_const (c := (0 : ℝ))).congr_ae
        ((ae_restrict_iff' measurableSet_uIoc).2 h2)
  have hΨc := hΨ.continuous
  have e2 : ∀ t ∈ uIcc (1 - r) 1, 3 / r ^ 2 * (t * r * exp (t + r - 1) * Ψ (1, t)) =
      Ψ (1, t) * density r 1 t := by
    intro t ht
    rw [uIcc_of_le (by linarith)] at ht
    have h2 : 0 < t := by linarith [ht.1]
    have h3 : ¬ 1 + t + r < 2 := by linarith [ht.1]
    simp only [density, kernel, ite_eq_right h3]
    rw [ite_eq_left ⟨one_pos, le_rfl, h2, ht.2, hr0, hr1.le,
      abs_le.2 ⟨by linarith [ht.2], by linarith [ht.1]⟩, by linarith⟩,
      show 1 + t + r - 2 = t + r - 1 by ring]
    field_simp
    ring
  have e3 : IntervalIntegrable (fun t => Ψ (1, t) * density r 1 t) volume (1 - r) 1 := by
    refine (Continuous.intervalIntegrable (u := fun t => 3 / r ^ 2 * (t * r * exp (t + r - 1) *
      Ψ (1, t))) (by fun_prop) _ _).congr fun t ht => e2 t (uIoc_subset_uIcc ht)
  rw [← intervalIntegral.integral_add_adjacent_intervals e1.2 e3, e1.1, zero_add]
  exact intervalIntegral.integral_congr e2

end

theorem integrable_inv_radial : Integrable (fun r : ℝ => 2 / r) radial := by
  rw [integrable_radial_iff]
  refine (Continuous.intervalIntegrable (u := fun r : ℝ => 6 * r) (by fun_prop) _ _).congr
    fun r hr => ?_
  rw [uIoc_of_le zero_le_one] at hr
  have := hr.1.ne'
  field_simp
  norm_num

theorem map_fst_distLaw : distLaw.map Prod.fst = radial := by
  have h1 := congrArg (Measure.map Prod.fst) map_distLaw
  rw [Measure.map_map (by fun_prop) (by fun_prop)] at h1
  refine Eq.trans h1 ?_
  change (radial.prod radial).map Prod.fst = radial
  rw [Measure.map_fst_prod, measure_univ, one_smul]

/-- A measurable function that is bounded on the cube is integrable. -/
theorem integrable_distLaw_of_bound {g : ℝ × ℝ × ℝ → ℝ} (hg : Measurable g) {C : ℝ}
    (hC : ∀ q, q.1 ∈ Icc (0 : ℝ) 1 → q.2.1 ∈ Icc (0 : ℝ) 1 → q.2.2 ∈ Icc (0 : ℝ) 1 → |g q| ≤ C) :
    Integrable g distLaw := by
  refine Integrable.of_bound (C := C) hg.aestronglyMeasurable ?_
  filter_upwards [ae_distLaw] with q hq
  exact hC q (Ioo_subset_Icc_self hq.1) (Ioo_subset_Icc_self hq.2.1) (Ioo_subset_Icc_self hq.2.2.1)

/-- Rule (R3) for `law` and a Lipschitz function. -/
theorem laplacian_left_law_of_lipschitz {Ψ : ℝ × ℝ → ℝ} {K : ℝ≥0} (hΨ : LipschitzWith K Ψ)
    (h0 : ∀ z, 0 ≤ Ψ z) {χ : ℝ → ℝ} (hχ : Continuous χ) (hχ0 : ∀ r, 0 ≤ χ r) :
    0 ≤ ∫ q, χ q.2.2.1 * (fderiv ℝ Ψ (q.1, q.2.1) (1, 0) +
      q.2.2.2 * fderiv ℝ Ψ (q.1, q.2.1) (0, 1) + 2 / q.1 * Ψ (q.1, q.2.1)) ∂law := by
  have hΨc := hΨ.continuous
  have hm (v : ℝ × ℝ) : Measurable fun z => fderiv ℝ Ψ z v := measurable_fderiv_apply_const ℝ Ψ v
  have hd (z v : ℝ × ℝ) : |fderiv ℝ Ψ z v| ≤ K * ‖v‖ :=
    (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz ℝ hΨ) (norm_nonneg _))
  obtain ⟨A, hA⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hχ.continuousOn
  obtain ⟨B, hB⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
    (isCompact_Icc (a := (0 : ℝ)) (b := 1))).exists_bound_of_continuousOn hΨc.continuousOn
  have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA 0 (by simp))
  -- the three terms
  have i1 (v : ℝ × ℝ) : Integrable
      (fun q : ℝ × ℝ × ℝ => χ q.2.2 * fderiv ℝ Ψ (q.1, q.2.1) v) distLaw := by
    refine integrable_distLaw_of_bound (C := A * (K * ‖v‖))
      ((hχ.measurable.comp (by fun_prop)).mul ((hm v).comp (by fun_prop))) fun q _ _ h3 => ?_
    rw [abs_mul]
    exact mul_le_mul (hA _ h3) (hd _ _) (abs_nonneg _) hA0
  have i3 : Integrable (fun q : ℝ × ℝ × ℝ => χ q.2.2 * (2 / q.1 * Ψ (q.1, q.2.1))) distLaw := by
    have h1 : Integrable (fun q : ℝ × ℝ × ℝ => 2 / q.1) distLaw := by
      have h2 := integrable_inv_radial
      rw [← map_fst_distLaw] at h2
      exact h2.comp_measurable measurable_fst
    have h3 : Integrable (fun q : ℝ × ℝ × ℝ => 2 / q.1 * (χ q.2.2 * Ψ (q.1, q.2.1))) distLaw := by
      refine h1.mul_bdd (c := A * B) (Measurable.aestronglyMeasurable (by fun_prop)) ?_
      filter_upwards [ae_distLaw] with q hq
      rw [norm_mul]
      exact mul_le_mul (hA _ (Ioo_subset_Icc_self hq.2.2.1))
        (hB (q.1, q.2.1) ⟨Ioo_subset_Icc_self hq.1, Ioo_subset_Icc_self hq.2.1⟩)
        (norm_nonneg _) hA0
    exact h3.congr (.of_forall fun q => by ring)
  obtain ⟨j2, h2⟩ := integral_law_mul_cos (i1 (0, 1))
  have i2 : Integrable (fun q : ℝ × ℝ × ℝ =>
      χ q.2.2 * fderiv ℝ Ψ (q.1, q.2.1) (0, 1) * cBar q.1 q.2.1 q.2.2) distLaw := by
    refine (i1 (0, 1)).mul_bdd (c := 1) (Measurable.aestronglyMeasurable (by fun_prop)) ?_
    rw [distLaw_eq]
    refine (ae_withDensity_iff (by fun_prop)).2 (.of_forall fun q hq => abs_cBar_le fun h => ?_)
    simp [h] at hq
  set H := fun q : ℝ × ℝ × ℝ => χ q.2.2 * fderiv ℝ Ψ (q.1, q.2.1) (1, 0) +
    χ q.2.2 * fderiv ℝ Ψ (q.1, q.2.1) (0, 1) * cBar q.1 q.2.1 q.2.2 +
      χ q.2.2 * (2 / q.1 * Ψ (q.1, q.2.1))
  have iH : Integrable H distLaw := ((i1 (1, 0)).add i2).add i3
  -- replace `c` by its mean
  have h3 : ∫ q, χ q.2.2.1 * (fderiv ℝ Ψ (q.1, q.2.1) (1, 0) +
      q.2.2.2 * fderiv ℝ Ψ (q.1, q.2.1) (0, 1) + 2 / q.1 * Ψ (q.1, q.2.1)) ∂law =
      ∫ q, H q ∂distLaw := by
    have k1 := integrable_law_dist (i1 (1, 0))
    have k3 := integrable_law_dist i3
    have e1 : ∫ q, χ q.2.2.1 * (fderiv ℝ Ψ (q.1, q.2.1) (1, 0) +
        q.2.2.2 * fderiv ℝ Ψ (q.1, q.2.1) (0, 1) + 2 / q.1 * Ψ (q.1, q.2.1)) ∂law =
        ∫ q, (χ q.2.2.1 * fderiv ℝ Ψ (q.1, q.2.1) (1, 0) +
          χ q.2.2.1 * fderiv ℝ Ψ (q.1, q.2.1) (0, 1) * q.2.2.2 +
            χ q.2.2.1 * (2 / q.1 * Ψ (q.1, q.2.1))) ∂law :=
      integral_congr_ae (.of_forall fun q => by ring)
    refine e1.trans ((integral_add (k1.add j2) k3).trans ?_)
    refine Eq.trans ?_ (integral_add ((i1 (1, 0)).add i2) i3).symm
    refine congrArg₂ _ ?_ (integral_law_dist i3.aestronglyMeasurable)
    refine (integral_add k1 j2).trans (Eq.trans ?_ (integral_add (i1 (1, 0)) i2).symm)
    exact congrArg₂ _ (integral_law_dist (i1 (1, 0)).aestronglyMeasurable) h2
  rw [h3, integral_distLaw_eq iH]
  refine integral_nonneg_of_ae ?_
  filter_upwards [ae_mem_radial] with r hr
  rw [← integral_density (fun z => H (z.1, z.2, r))]
  have h4 : ∫ z : ℝ × ℝ, H (z.1, z.2, r) * density r z.1 z.2 =
      χ r * ∫ z : ℝ × ℝ, (fderiv ℝ Ψ z (1, 0) + cBar z.1 z.2 r * fderiv ℝ Ψ z (0, 1) +
        2 / z.1 * Ψ z) * density r z.1 z.2 := by
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun z => ?_)
    simp only [H]
    ring
  rw [h4, integral_rule_three hr ⟨K, hΨ⟩]
  refine mul_nonneg (hχ0 r) (intervalIntegral.integral_nonneg zero_le_one fun t _ => ?_)
  exact mul_nonneg (h0 _) (mul_nonneg (by positivity) (kernel_nonneg _ _ _))

/-- Rule (R3) for `law`. -/
theorem laplacian_left_law (Ψ : ℝ × ℝ → ℝ) (hΨ : ContDiff ℝ 1 Ψ) (h0 : ∀ z, 0 ≤ Ψ z)
    (χ : ℝ → ℝ) (hχ : Continuous χ) (hχ0 : ∀ r, 0 ≤ χ r) :
    0 ≤ ∫ q, χ q.2.2.1 * (fderiv ℝ Ψ (q.1, q.2.1) (1, 0) +
      q.2.2.2 * fderiv ℝ Ψ (q.1, q.2.1) (0, 1) + 2 / q.1 * Ψ (q.1, q.2.1)) ∂law := by
  let b : ContDiffBump (0 : ℝ × ℝ) := ⟨2, 3, by norm_num, by norm_num⟩
  set Φ := fun z => b z * Ψ z
  have h1 : ContDiff ℝ 1 Φ := b.contDiff.mul hΨ
  have h2 : HasCompactSupport Φ := b.hasCompactSupport.mul_right
  obtain ⟨K, h3⟩ := h1.lipschitzWith_of_hasCompactSupport h2 (by simp)
  refine (laplacian_left_law_of_lipschitz h3 (fun z => mul_nonneg b.nonneg (h0 z)) hχ
    hχ0).trans_eq (integral_congr_ae ?_)
  filter_upwards [ae_law] with q hq
  have h4 : (q.1, q.2.1) ∈ Metric.ball (0 : ℝ × ℝ) 2 := by
    rw [mem_ball_zero_iff, Prod.norm_def, max_lt_iff, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos hq.1.1.1, abs_of_pos hq.1.2.1.1]
    exact ⟨by linarith [hq.1.1.2], by linarith [hq.1.2.1.2]⟩
  have h5 : Φ =ᶠ[𝓝 (q.1, q.2.1)] Ψ := by
    filter_upwards [b.eventuallyEq_one_of_mem_ball h4] with z hz
    simp [Φ, hz]
  rw [h5.fderiv_eq, h5.eq_of_nhds]

/-- `law` is symmetric in the two points, the angle included. -/
theorem map_swap_law : law.map (fun q => (q.2.1, q.1, q.2.2.1, q.2.2.2)) = law := by
  have h1 := measurable_lawMap
  have h2 : (fun q : ℝ × ℝ × ℝ × ℝ => (q.2.1, q.1, q.2.2.1, q.2.2.2)) ∘
      (fun z : (ℝ × ℝ × ℝ) × ℝ => (z.1.1, z.1.2.1, z.1.2.2, cosOf z.1 z.2)) =
      (fun z : (ℝ × ℝ × ℝ) × ℝ => (z.1.1, z.1.2.1, z.1.2.2, cosOf z.1 z.2)) ∘
        Prod.map (fun q : ℝ × ℝ × ℝ => (q.2.1, q.1, q.2.2)) id := by
    ext z
    · rfl
    · rfl
    · rfl
    · simp only [Function.comp_apply, Prod.map_fst, Prod.map_snd, cosOf, cStar, id]
      rw [add_comm z.1.2.1 z.1.1, add_comm (z.1.2.1 ^ 2) (z.1.1 ^ 2),
        mul_right_comm 2 z.1.2.1 z.1.1, sub_right_comm 2 z.1.2.1 z.1.1]
  rw [law_eq, Measure.map_map (by fun_prop) h1, h2, ← Measure.map_map h1 (by fun_prop),
    ← Measure.map_prod_map _ _ (by fun_prop) measurable_id, map_distLaw_swap_left, Measure.map_id]

/-- Rule (R3) for `law`, for the second point. -/
theorem laplacian_right_law (Ψ : ℝ × ℝ → ℝ) (hΨ : ContDiff ℝ 1 Ψ) (h0 : ∀ z, 0 ≤ Ψ z)
    (χ : ℝ → ℝ) (hχ : Continuous χ) (hχ0 : ∀ r, 0 ≤ χ r) :
    0 ≤ ∫ q, χ q.2.2.1 * (q.2.2.2 * fderiv ℝ Ψ (q.1, q.2.1) (1, 0) +
      fderiv ℝ Ψ (q.1, q.2.1) (0, 1) + 2 / q.2.1 * Ψ (q.1, q.2.1)) ∂law := by
  have h1 := laplacian_left_law (Ψ ∘ Prod.swap)
    (hΨ.comp (contDiff_snd.prodMk contDiff_fst)) (fun z => h0 _) χ hχ hχ0
  simp only [fderiv_comp_swap, Function.comp_apply, Prod.swap_prod_mk] at h1
  have hm (v : ℝ × ℝ) : Measurable fun z => fderiv ℝ Ψ z v := measurable_fderiv_apply_const ℝ Ψ v
  have hΨc := hΨ.continuous
  have h2 : Measurable fun q : ℝ × ℝ × ℝ × ℝ => χ q.2.2.1 * (fderiv ℝ Ψ (q.2.1, q.1) (0, 1) +
      q.2.2.2 * fderiv ℝ Ψ (q.2.1, q.1) (1, 0) + 2 / q.1 * Ψ (q.2.1, q.1)) := by
    have h3 (v : ℝ × ℝ) : Measurable fun q : ℝ × ℝ × ℝ × ℝ => fderiv ℝ Ψ (q.2.1, q.1) v :=
      (hm v).comp (by fun_prop)
    have h4 := h3 (0, 1)
    have h5 := h3 (1, 0)
    fun_prop
  rw [← map_swap_law, integral_map (by fun_prop) h2.aestronglyMeasurable] at h1
  refine h1.trans_eq (integral_congr_ae (.of_forall fun q => ?_))
  ring

end ThreePoints
