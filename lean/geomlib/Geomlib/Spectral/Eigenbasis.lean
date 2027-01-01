/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Spectral.FirstEigenvalue
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

/-!
# Eigenbases of a metric measure space

* `MetricMeasure.dirichlet`: the form `∫ ⟨∇u, ∇v⟩`, by polarisation of the energy.
* `MetricMeasure.IsEigenbasis`: Lipschitz eigenfunctions which form an orthonormal basis of `L²`.
-/

open MeasureTheory

namespace MetricMeasure

variable {X : Type*} [MetricSpace X] [MeasurableSpace X]

/-- `∫ ⟨∇u, ∇v⟩`, by polarisation. -/
noncomputable def dirichlet (μ : Measure X) (u v : X → ℝ) : ℝ :=
  (energy μ (u + v) - energy μ (u - v)) / 4

/-- Eigenfunctions `φ i` with the eigenvalues `l i` which form an orthonormal basis of `L²`. -/
structure IsEigenbasis (μ : Measure X) (φ : ℕ → X → ℝ) (l : ℕ → ℝ) : Prop where
  lipschitz : ∀ i, ∃ K, LipschitzWith K (φ i)
  orthonormal : ∀ i k, ∫ x, φ i x * φ k x ∂μ = if i = k then 1 else 0
  weak : ∀ i, ∀ u : X → ℝ, (∃ K, LipschitzWith K u) →
    dirichlet μ (φ i) u = l i * ∫ x, φ i x * u x ∂μ
  complete : ∀ u : X → ℝ, MemLp u 2 μ → (∀ i, ∫ x, φ i x * u x ∂μ = 0) → u =ᵐ[μ] 0

end MetricMeasure
