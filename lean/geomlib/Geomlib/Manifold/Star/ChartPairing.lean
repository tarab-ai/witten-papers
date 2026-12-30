/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Manifold.Star.StarForm

/-!
# The pairing `∫ ⟨α, *v⟩` in a chart

Let `α` have degree `l` and `v` degree `k`, where `l + k = dim M`. For scalar forms
`⟨α, *v⟩ vol = ± α ∧ v`, and this does not contain the metric. So in a chart the integrand
`√det g ⟨α, *v⟩` is, up to a constant sign, a bilinear map with constant coefficients of the
expressions of `α` and `v` in the chart. This is what makes `δ = ± * d *` true for a metric that is
only continuous.

## Main definitions and statements

* `starPairing F h`: the bilinear map with constant coefficients, `⟨a, *c⟩` on `E` with the inner
  product for which `finBasis ℝ E` is orthonormal.
* `starPairing_oneWedge`: `B(ℓ ∧ a, c) = (-1)^k B(a, ℓ ∧ c)`, where `k = deg c`.
* `eq_zero_of_forall_starPairing`: the pairing is not degenerate.
* `starPairing_formInChart`: `B(α, v) = ± √det g ⟨α, *v⟩`, with the sign of
  `IsOrientationOn.exists_sign`.
* `integral_formInner_formStar`: the integral over `M` of `⟨α, *v⟩`, for `α` that vanishes outside
  the domain of a chart.
-/

open Set Filter MeasureTheory Module Bundle
open ContinuousAlternatingMap (oneWedge)
open scoped Manifold Topology ENNReal ManifoldOrientation

local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

section flat

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {k l : ℕ}

variable (E) in
/-- The linear map from the Euclidean space onto `E` that carries the standard basis to
`finBasis ℝ E`. -/
noncomputable def finBasisEquiv : EuclideanSpace ℝ (Fin (finrank ℝ E)) ≃L[ℝ] E :=
  ((EuclideanSpace.basisFun (Fin (finrank ℝ E)) ℝ).toBasis.equiv (finBasis ℝ E)
    (Equiv.refl _)).toContinuousLinearEquiv

variable (E) in
/-- The standard orientation of the Euclidean space of the dimension of `E`. -/
noncomputable def stdOrientation :
    Orientation ℝ (EuclideanSpace ℝ (Fin (finrank ℝ E))) (Fin (finrank ℝ E)) :=
  (EuclideanSpace.basisFun (Fin (finrank ℝ E)) ℝ).toBasis.orientation

theorem basisDet_comp_finBasisEquiv : (basisDet E).compContinuousLinearMap
    (finBasisEquiv E : EuclideanSpace ℝ (Fin (finrank ℝ E)) →L[ℝ] E) =
      volForm (stdOrientation E) := by
  have h1 := (stdOrientation E).volumeForm_robust
    (EuclideanSpace.basisFun (Fin (finrank ℝ E)) ℝ) rfl
  have h2 : (finBasis ℝ E) = (EuclideanSpace.basisFun (Fin (finrank ℝ E)) ℝ).toBasis.map
      (finBasisEquiv E).toLinearEquiv := by
    refine Basis.eq_of_apply_eq fun i => ?_
    simp [finBasisEquiv]
  ext v
  rw [volForm_apply, h1]
  change (finBasis ℝ E).det (fun i => finBasisEquiv E (v i)) = _
  rw [h2, Basis.det_map]
  refine congrArg _ (funext fun i => ?_)
  exact (finBasisEquiv E).symm_apply_apply (v i)

variable (F) in
/-- **The pairing `⟨a, *c⟩` on `E`** with the inner product for which `finBasis ℝ E` is orthonormal:
a bilinear map with constant coefficients. -/
noncomputable def starPairing (h : l + k = finrank ℝ E) :
    (E [⋀^Fin l]→L[ℝ] F) →L[ℝ] (E [⋀^Fin k]→L[ℝ] F) →L[ℝ] ℝ :=
  let V := EuclideanSpace ℝ (Fin (finrank ℝ E))
  let T : ∀ n : ℕ, (E [⋀^Fin n]→L[ℝ] F) →L[ℝ] FormFibre V F n := fun n =>
    (FormFibre.equivL V F n).symm.toContinuousLinearMap ∘L
      ContinuousAlternatingMap.compContinuousLinearMapCLM (finBasisEquiv E : V →L[ℝ] E)
  (isBoundedBilinearMap_inner (𝕜 := ℝ) (E := FormFibre V F l)).toContinuousLinearMap.bilinearComp
    (T l) ((hodgeStarₗᵢ (stdOrientation E) ℝ F h).toContinuousLinearEquiv.toContinuousLinearMap ∘L
      T k)

theorem starPairing_apply (h : l + k = finrank ℝ E) (a : E [⋀^Fin l]→L[ℝ] F)
    (c : E [⋀^Fin k]→L[ℝ] F) : starPairing F h a c =
      formInner ℝ (a.compContinuousLinearMap (finBasisEquiv E : _ →L[ℝ] E))
        (hodgeStar (stdOrientation E) h
          (c.compContinuousLinearMap (finBasisEquiv E : _ →L[ℝ] E))) := rfl

/-- **`B(ℓ ∧ a, c) = (-1)^k B(a, ℓ ∧ c)`**, where `k = deg c`. -/
theorem starPairing_oneWedge (h : l + 1 + k = finrank ℝ E) (h' : l + (k + 1) = finrank ℝ E)
    (ℓ : E →L[ℝ] ℝ) (a : E [⋀^Fin l]→L[ℝ] F) (c : E [⋀^Fin k]→L[ℝ] F) :
    starPairing F h (oneWedge ℓ a) c = (-1 : ℝ) ^ k • starPairing F h' a (oneWedge ℓ c) := by
  rw [starPairing_apply, starPairing_apply,
    ContinuousAlternatingMap.oneWedge_compContinuousLinearMap,
    ContinuousAlternatingMap.oneWedge_compContinuousLinearMap, formInner_oneWedge_hodgeStar _ h h']
  rfl

/-- **The pairing is not degenerate.** -/
theorem eq_zero_of_forall_starPairing (h : l + k = finrank ℝ E) {c : E [⋀^Fin k]→L[ℝ] F}
    (hc : ∀ a, starPairing F h a c = 0) : c = 0 := by
  let V := EuclideanSpace ℝ (Fin (finrank ℝ E))
  let L : V ≃L[ℝ] E := finBasisEquiv E
  let c' := c.compContinuousLinearMap (L : V →L[ℝ] E)
  have h1 := hc ((hodgeStar (stdOrientation E) h c').compContinuousLinearMap (L.symm : E →L[ℝ] V))
  have h2 : ∀ {n : ℕ} (β : V [⋀^Fin n]→L[ℝ] F),
      (β.compContinuousLinearMap (L.symm : E →L[ℝ] V)).compContinuousLinearMap (L : V →L[ℝ] E) =
        β := fun β => by
    ext v
    simp [Function.comp_def]
  rw [starPairing_apply, h2, formInner_self] at h1
  have h3 : hodgeStar (stdOrientation E) h c' = 0 := formNorm_eq_zero_iff.1 (by simpa using h1)
  have h4 : c' = 0 := hodgeStar_injective (stdOrientation E) h (h3.trans (hodgeStar_zero _ h).symm)
  ext v
  have h5 := DFunLike.congr_fun h4 fun i => L.symm (v i)
  simpa [c', Function.comp_def] using h5

end flat

/-! ### In a chart of a manifold -/

section manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {k l : ℕ} {W : Set M}
  {o : ∀ x : M, Orientation ℝ (TangentSpace I x) (Fin (finrank ℝ E))}
  {e : OpenPartialHomeomorph M E} {s : ℝ} {x : M}

/-- **The pairing in a chart**: `B(α, v) = ± √det g ⟨α, *v⟩`. The hypothesis is the conclusion of
`IsOrientationOn.exists_sign`. -/
theorem starPairing_formInChart (he : IsSmoothChart I e) (hx : x ∈ e.source)
    (hs : formInChart I e (riemannianVolumeForm o) (e x) =
      (s * chartDensity I e (e x)) • basisDet E) (h : l + k = finrank ℝ E)
    (α : ∀ x : M, TangentSpace I x [⋀^Fin l]→L[ℝ] F)
    (v : ∀ x : M, TangentSpace I x [⋀^Fin k]→L[ℝ] F) :
    starPairing F h (formInChart I e α (e x)) (formInChart I e v (e x)) =
      s * chartDensity I e (e x) * formInner ℝ (α x) (formStar o h v x) := by
  let L : EuclideanSpace ℝ (Fin (finrank ℝ E)) →L[ℝ] TangentSpace I x :=
    ((he.mfderivEquiv hx).symm : E →L[ℝ] TangentSpace I x) ∘L
      (finBasisEquiv E : EuclideanSpace ℝ (Fin (finrank ℝ E)) →L[ℝ] E)
  have hL : (volForm (o x)).compContinuousLinearMap L =
      (s * chartDensity I e (e x)) • volForm (stdOrientation E) := by
    rw [formInChart_apply_chart he hx] at hs
    rw [← basisDet_comp_finBasisEquiv]
    exact congrArg (fun β => ContinuousAlternatingMap.compContinuousLinearMap β
      (finBasisEquiv E : EuclideanSpace ℝ (Fin (finrank ℝ E)) →L[ℝ] E)) hs
  rw [starPairing_apply, formInChart_apply_chart he hx, formInChart_apply_chart he hx]
  exact formInner_comp_hodgeStar_comp (𝕜 := ℝ) (o x) hL l h (α x) (v x)

variable [MeasurableSpace M] [BorelSpace M] [MeasurableSpace E] [BorelSpace E] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [SecondCountableTopology M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]

/-- **The integral of `⟨α, *v⟩` in a chart**, for `α` that vanishes outside an open set on which the
orientation has the constant sign `s` in the chart. -/
theorem integral_formInner_formStar (he : IsSmoothChart I e) (hsq : s = 1 ∨ s = -1)
    (hW : W ⊆ e.source) (hs : ∀ x ∈ W, formInChart I e (riemannianVolumeForm o) (e x) =
      (s * chartDensity I e (e x)) • basisDet E) (h : l + k = finrank ℝ E)
    {α : ∀ x : M, TangentSpace I x [⋀^Fin l]→L[ℝ] F} (hα : ∀ x ∉ W, α x = 0)
    (v : ∀ x : M, TangentSpace I x [⋀^Fin k]→L[ℝ] F) :
    ∫ x, formInner ℝ (α x) (formStar o h v x) ∂riemannianVolume I M =
      s * ∫ y in e.target, starPairing F h (formInChart I e α y) (formInChart I e v y)
        ∂(finBasis ℝ E).addHaar := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := e.source) fun x hx => by
    rw [hα x fun h => hx (hW h), formInner_zero_left], setIntegral_riemannianVolume he,
    ← integral_const_mul]
  refine setIntegral_congr_fun e.open_target.measurableSet fun y hy => ?_
  by_cases hyW : e.symm y ∈ W
  · have h1 := starPairing_formInChart he (e.map_target hy) (hs _ hyW) h α v
    rw [e.right_inv hy] at h1
    rw [h1, smul_eq_mul]
    rcases hsq with rfl | rfl <;> ring
  · rw [(formInChart_eq_zero_iff he hy).2 (hα _ hyW), hα _ hyW, formInner_zero_left,
      _root_.map_zero, _root_.zero_apply, smul_zero, mul_zero]

end manifold
