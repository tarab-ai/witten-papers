/-
Copyright (c) 2027 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Manifold.Riemannian.Volume

/-!
# The volumes of two metrics with a constant ratio

Let `g₁` and `g₂` be two Riemannian metrics on `M` such that at every point `x` there is a basis of
the tangent space that is orthonormal for `g₁` and orthogonal for `g₂`, with
`g₂ (bᵢ, bᵢ) = dᵢ`, where the numbers `dᵢ` do not depend on `x`. Then
`vol(g₂) = √(∏ dᵢ) vol(g₁)`. The volumes are measures, and `M` need not be orientable.

## Main statements

* `ContinuousLinearMap.gramDensity_ratio`: the quotient of the densities of two bilinear forms does
  not depend on the basis.
* `riemannianVolume_eq_smul_of_gramDensity`: a constant quotient of the densities.
* `riemannianVolume_eq_smul_of_diagonal`: **two metrics that are diagonal in the same bases**.
-/

open Set MeasureTheory Module Bundle
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace ContinuousLinearMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {ι κ : Type*} [Fintype ι]
  [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- **The quotient of the densities of two bilinear forms does not depend on the basis**, and it
does not change if both forms are composed with a linear map `T`. -/
theorem gramDensity_ratio {g₁ g₂ : E →L[ℝ] E →L[ℝ] ℝ} {c : ℝ} (b : Basis ι ℝ E)
    (h : g₂.gramDensity b = c * g₁.gramDensity b) (b' : Basis κ ℝ E) (T : E →L[ℝ] E) :
    g₂.gramDensity (fun i => T (b' i)) = c * g₁.gramDensity fun i => T (b' i) := by
  have := b.finiteDimensional_of_finite
  let σ : ι ≃ κ := b.indexEquiv b'
  let B : E ≃L[ℝ] E := (b.equiv b' σ).toContinuousLinearEquiv
  let A : E →L[ℝ] E := T.comp (B : E →L[ℝ] E)
  have hA : ∀ g : E →L[ℝ] E →L[ℝ] ℝ,
      g.gramDensity (fun i => T (b' i)) = |A.det| * g.gramDensity b := fun g => by
    rw [← gramDensity_comp, ← gramDensity_comp_equiv g (fun i => T (b' i)) σ]
    congr 1
    funext i
    simp [A, B]
  rw [hA, hA, h]
  ring

end ContinuousLinearMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Two metrics with a constant quotient of the densities have proportional volumes.** -/
theorem riemannianVolume_eq_smul_of_gramDensity
    (g₁ g₂ : RiemannianBundle (fun x : M => TangentSpace I x)) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ x : M, ∃ b : Basis ι ℝ E,
      (show E →L[ℝ] E →L[ℝ] ℝ from g₂.g.inner x).gramDensity b =
        c * (show E →L[ℝ] E →L[ℝ] ℝ from g₁.g.inner x).gramDensity b) :
    @riemannianVolume E _ _ H _ I M _ _ g₂ _ _ _ _ _ _ _ _ =
      ENNReal.ofReal c • @riemannianVolume E _ _ H _ I M _ _ g₁ _ _ _ _ _ _ _ _ := by
  have h1 : ∀ (e : OpenPartialHomeomorph M E) (y : E),
      @chartDensity E _ _ H _ I M _ _ g₂ _ e y = c * @chartDensity E _ _ H _ I M _ _ g₁ _ e y :=
    fun e y => by
      obtain ⟨b, hb⟩ := h (e.symm y)
      exact ContinuousLinearMap.gramDensity_ratio b hb (finBasis ℝ E) (chartDerivSymm I e y)
  refine ((@eq_riemannianVolume_iff E _ _ H _ I M _ _ g₂ _ _ _ _ _ _ _ _ _).2
    fun e he => ?_).symm
  rw [Measure.restrict_smul, @riemannianVolume_restrict_source E _ _ H _ I M _ _ g₁ e _ _ _ _ _ _ _
    _ he]
  ext s hs
  rw [_root_.smul_apply, @chartVolume_apply E _ _ H _ I M _ _ g₁ _ _ _ _ _ e s hs,
    @chartVolume_apply E _ _ H _ I M _ _ g₂ _ _ _ _ _ e s hs, smul_eq_mul,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun y => ?_
  rw [h1, ENNReal.ofReal_mul hc]

/-- **Two metrics that are diagonal in the same bases**: if at every point there is a basis that is
orthonormal for `g₁` and orthogonal for `g₂`, with the numbers `d i` as the squares of the lengths,
then `vol(g₂) = √(∏ dᵢ) vol(g₁)`. -/
theorem riemannianVolume_eq_smul_of_diagonal
    (g₁ g₂ : RiemannianBundle (fun x : M => TangentSpace I x)) (d : ι → ℝ)
    (h : ∀ x : M, ∃ b : Basis ι ℝ E, (∀ i j, g₁.g.inner x (b i) (b j) = if i = j then 1 else 0) ∧
      ∀ i j, g₂.g.inner x (b i) (b j) = if i = j then d i else 0) :
    @riemannianVolume E _ _ H _ I M _ _ g₂ _ _ _ _ _ _ _ _ =
      ENNReal.ofReal √(∏ i, d i) • @riemannianVolume E _ _ H _ I M _ _ g₁ _ _ _ _ _ _ _ _ := by
  refine riemannianVolume_eq_smul_of_gramDensity (ι := ι) g₁ g₂ (Real.sqrt_nonneg _) fun x => ?_
  obtain ⟨b, h1, h2⟩ := h x
  refine ⟨b, ?_⟩
  have e1 : (Matrix.of fun i j => (show E →L[ℝ] E →L[ℝ] ℝ from g₁.g.inner x) (b i) (b j)) = 1 := by
    ext i j
    exact (h1 i j).trans (Matrix.one_apply ..).symm
  have e2 : (Matrix.of fun i j => (show E →L[ℝ] E →L[ℝ] ℝ from g₂.g.inner x) (b i) (b j)) =
      Matrix.diagonal d := by
    ext i j
    exact (h2 i j).trans (Matrix.diagonal_apply ..).symm
  refine (congrArg (fun A : Matrix ι ι ℝ => √(Matrix.det A)) e2).trans ?_
  refine Eq.trans ?_ (congrArg (fun A : Matrix ι ι ℝ => √(∏ i, d i) * √(Matrix.det A)) e1).symm
  rw [Matrix.det_one, Matrix.det_diagonal, Real.sqrt_one, mul_one]

end
