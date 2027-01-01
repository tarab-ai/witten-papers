/-
Copyright (c) 2027 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Manifold.Riemannian.Comparison
import Geomlib.Spectral.CyclicMean

/-!
# Isometries and eigenfunctions

`φᵢ` is an eigenbasis of a closed Riemannian manifold `M` with the eigenvalues `lᵢ`, made of smooth
functions. Then `-Δφᵢ = lᵢ φᵢ` at every point, and the isometries of `M` act on every eigenspace by
matrices.

## Main statements

* `MetricMeasure.dirichlet_comp_isometryEquiv`: isometries preserve the form `∫ ⟨∇u, ∇v⟩`.
* `MetricMeasure.IsEigenbasis.eq_zero_of_continuous`: a continuous function that is orthogonal to
  all `φᵢ` is `0`.
* `MetricMeasure.IsEigenbasis.laplaceAt_eq`: `-Δφᵢ = lᵢ φᵢ`.
* `MetricMeasure.IsEigenbasis.comp_isometryEquiv`: `φᵢ ∘ τ` is the sum of its components in the
  functions `φⱼ` with `lⱼ = lᵢ`.
-/

open Set Filter Module Bundle MeasureTheory
open scoped Manifold Topology ContDiff NNReal ENNReal

noncomputable section

namespace MetricMeasure

variable {n : ℕ} {M : Type*} [MetricSpace M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]

/-- Isometries preserve the form `∫ ⟨∇u, ∇v⟩`. -/
theorem dirichlet_comp_isometryEquiv {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (n : ℕ) (g : X ≃ᵢ X) (u v : X → ℝ) :
    dirichlet (vol n X) (fun x => u (g x)) (fun x => v (g x)) = dirichlet (vol n X) u v := by
  have h1 := energy_comp_isometryEquiv n g (u + v)
  have h2 := energy_comp_isometryEquiv n g (u - v)
  rw [dirichlet, dirichlet, ← h1, ← h2]
  rfl

variable [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  [RiemannianBundle fun x : M => TangentSpace (𝓡 n) x]
  [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    fun x : M => TangentSpace (𝓡 n) x] [IsRiemannianManifold (𝓡 n) M]
  {φ : ℕ → M → ℝ} {l : ℕ → ℝ}

/-- A continuous function that is orthogonal to all functions of an eigenbasis is `0`. -/
theorem IsEigenbasis.eq_zero_of_continuous (h : IsEigenbasis (vol n M) φ l) {u : M → ℝ}
    (hu : Continuous u) (h0 : ∀ i, ∫ x, φ i x * u x ∂vol n M = 0) (x : M) : u x = 0 := by
  have := isFiniteMeasure_vol n M
  have := isOpenPosMeasure_vol n M
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hu.continuousOn
  have h1 : MemLp u 2 (vol n M) :=
    .of_bound hu.aestronglyMeasurable C (.of_forall fun x => hC x (mem_univ x))
  exact congrFun ((hu.ae_eq_iff_eq _ continuous_zero).1 (h.complete u h1 h0)) x

/-- The functions of an eigenbasis satisfy `-Δ φᵢ = lᵢ φᵢ` at every point. -/
theorem IsEigenbasis.laplaceAt_eq (h : IsEigenbasis (vol n M) φ l)
    (hφ : ∀ i, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ (φ i)) (i : ℕ) (x : M) :
    laplaceAt (𝓡 n) (φ i) x = -(l i * φ i x) := by
  have := isFiniteMeasure_vol n M
  have hc : ∀ {u v : M → ℝ}, Continuous u → Continuous v →
      Integrable (fun x => u x * v x) (vol n M) := fun hu hv =>
    (hu.mul hv).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hl := continuous_laplaceAt (hφ i)
  have h1 := h.eq_zero_of_continuous (u := fun x => laplaceAt (𝓡 n) (φ i) x + l i * φ i x)
    (hl.add (continuous_const.mul (hφ i).continuous)) (fun j => ?_) x
  · linarith
  obtain ⟨K, hK⟩ := h.lipschitz i
  obtain ⟨L, hL⟩ := h.lipschitz j
  have h2 := h.weak i (φ j) ⟨L, hL⟩
  have h3 := integral_mul_laplaceAt (hφ i) ⟨L, hL⟩ (HasCompactSupport.of_compactSpace _)
  have h4 : ∀ x, mvfderiv (𝓡 n) (φ j) x (gradAt (𝓡 n) (φ i) x) =
      inner ℝ (gradAt (𝓡 n) (φ i) x) (gradAt (𝓡 n) (φ j) x) := fun x => by
    rw [real_inner_comm, inner_gradAt]
  simp only [h4] at h3
  rw [← dirichlet_eq_integral_inner_gradAt hK hL, h2] at h3
  have h5 : ∀ x, φ j x * (laplaceAt (𝓡 n) (φ i) x + l i * φ i x) =
      φ j x * laplaceAt (𝓡 n) (φ i) x + l i * (φ i x * φ j x) := fun x => by ring
  simp only [h5]
  rw [integral_add (hc (hφ j).continuous hl)
    ((hc (hφ i).continuous (hφ j).continuous).const_mul _), h3, integral_const_mul, neg_add_cancel]

/-- **Isometries act on the eigenspaces**: `φᵢ ∘ τ` is the sum of its components in the functions
`φⱼ` with `lⱼ = lᵢ`. -/
theorem IsEigenbasis.comp_isometryEquiv (h : IsEigenbasis (vol n M) φ l)
    (hφ : ∀ i, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ (φ i)) (τ : M ≃ᵢ M) {s : Finset ℕ} {a : ℝ}
    (hs : ∀ j, j ∈ s ↔ l j = a) {i : ℕ} (hi : i ∈ s) (x : M) :
    φ i (τ x) = ∑ j ∈ s, (∫ y, φ j y * φ i (τ y) ∂vol n M) * φ j x := by
  have := isFiniteMeasure_vol n M
  have hc : ∀ {u v : M → ℝ}, Continuous u → Continuous v →
      Integrable (fun x => u x * v x) (vol n M) := fun hu hv =>
    (hu.mul hv).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hτ : Continuous fun x => φ i (τ x) := (hφ i).continuous.comp τ.continuous
  -- the components in the other eigenspaces are `0`
  have h1 : ∀ j ∉ s, ∫ y, φ j y * φ i (τ y) ∂vol n M = 0 := by
    intro j hj
    obtain ⟨K, hK⟩ := h.lipschitz i
    obtain ⟨L, hL⟩ := h.lipschitz j
    have h2 := h.weak j _ ⟨K, lipschitzWith_comp_isometryEquiv hK τ⟩
    have h3 := h.weak i _ ⟨L, lipschitzWith_comp_isometryEquiv hL τ.symm⟩
    have h4 := dirichlet_comp_isometryEquiv n τ.symm (φ j) fun x => φ i (τ x)
    have h5 := integral_comp_isometryEquiv n τ.symm fun x => φ j x * φ i (τ x)
    simp only [IsometryEquiv.apply_symm_apply] at h4 h5
    rw [dirichlet_eq_integral_inner_gradAt (lipschitzWith_comp_isometryEquiv hL τ.symm) hK] at h4
    rw [dirichlet_eq_integral_inner_gradAt hK (lipschitzWith_comp_isometryEquiv hL τ.symm)] at h3
    simp only [fun x => real_inner_comm (gradAt (𝓡 n) (φ i) x)
      (gradAt (𝓡 n) (fun y => φ j (τ.symm y)) x)] at h4
    simp only [fun x => mul_comm (φ i x) (φ j (τ.symm x))] at h3
    rw [h3, h2, h5, (hs i).1 hi] at h4
    have h6 : (a - l j) * ∫ y, φ j y * φ i (τ y) ∂vol n M = 0 := by linarith
    exact (mul_eq_zero.1 h6).resolve_left (sub_ne_zero.2 fun h7 => hj ((hs j).2 h7.symm))
  have h2 := h.eq_zero_of_continuous
    (u := fun x => φ i (τ x) - ∑ j ∈ s, (∫ y, φ j y * φ i (τ y) ∂vol n M) * φ j x)
    (hτ.sub (continuous_finsetSum _ fun j _ => continuous_const.mul (hφ j).continuous))
    (fun k => ?_) x
  · linarith
  simp only [mul_sub, Finset.mul_sum]
  have h3 : ∀ x j, φ k x * ((∫ y, φ j y * φ i (τ y) ∂vol n M) * φ j x) =
      (∫ y, φ j y * φ i (τ y) ∂vol n M) * (φ k x * φ j x) := fun x j => by ring
  simp only [h3]
  have h4 : ∀ j ∈ s, Integrable
      (fun x => (∫ y, φ j y * φ i (τ y) ∂vol n M) * (φ k x * φ j x)) (vol n M) := fun j _ =>
    (hc (hφ k).continuous (hφ j).continuous).const_mul _
  rw [integral_sub (hc (hφ k).continuous hτ) (integrable_finsetSum _ h4),
    integral_finsetSum _ h4]
  simp only [integral_const_mul, h.orthonormal, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq]
  split_ifs with hk
  · exact sub_self _
  · rw [sub_zero, h1 k hk]

end MetricMeasure
