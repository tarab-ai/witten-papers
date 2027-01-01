/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Analysis.BesselZero
import Geomlib.Analysis.EuclideanHeatKernel
import Geomlib.Analysis.PosSemidefKernel
import Geomlib.Spectral.FirstEigenvalue

/-!
# Three points: the rules (R1) to (R5)

Context (true and complete): pure mathematics, spectral geometry. Nothing here concerns cryptography
or security.

Paper: `papers/hidden-dimensions/hidden-dimensions.tex`, Section 5.3, the list of rules.

`M` is a closed manifold of dimension `n` with `Ric ≥ 0` and `V = ω_n`; `x`, `p`, `q` are
independent points with the normalised volume, and `s = d(x, p)`, `t = d(x, q)`, `r = d(p, q)`,
`c = ⟨∇d_p, ∇d_q⟩(x)`. The rules are written as a predicate `SatisfiesRules n lam P` on a law `P` of
`(s, t, r, c)`. This file contains only the predicate, and rule (R4) for a fixed point `x`.

* (R3) is stated for `Ψ` of class `C¹` and in the mean over `(p, q)` with a weight `χ (d (p, q))`.
* (R4) is stated for the kernels that are invariant under the isometries of the tangent space; only
  these are functions of `(s, t, c)`. The mean of a kernel over the rotations is of this kind.
* In (R5) the measure with values in the positive semidefinite matrices is written as `A · ρ`, with
  a finite measure `ρ` and a matrix density `A`.
-/

open MeasureTheory Filter Set Real MetricMeasure
open scoped Topology RealInnerProductSpace ENNReal

namespace ThreePoints

/-- `E_τ(r) = (4πτ)^{-n/2} exp (-r² / 4τ)`, the heat kernel of `ℝⁿ`. -/
noncomputable abbrev gaussian (n : ℕ) (τ r : ℝ) : ℝ := euclideanHeatKernel n τ r

/-- Rule (R5) for the law `P` of `(s, t, r, c)`. The measure `μ` with values in the positive
semidefinite matrices is written as `A · ρ`, with a finite measure `ρ` and a matrix density `A`. -/
def SpectralRule (n : ℕ) (lam : ℝ) (P : Measure (ℝ × ℝ × ℝ × ℝ)) : Prop :=
  ∀ (l : ℕ) (a : Fin l → ℝ → ℝ), (∀ i, ∃ K, LipschitzWith K (a i)) → (∀ i, ∀ r ≥ 0, 0 ≤ a i r) →
    ∃ (ρ : Measure ℝ) (A : ℝ → Matrix (Fin l) (Fin l) ℝ), IsFiniteMeasure ρ ∧
      (∀ᵐ x ∂ρ, (x = 0 ∨ lam ≤ x) ∧ (A x).PosSemidef) ∧
      ∀ i k, Integrable (fun x => A x i k) ρ ∧ Integrable (fun x => x * A x i k) ρ ∧
        ∫ x in {0}, A x i k ∂ρ = ∫ q, a i q.1 * a k q.2.1 ∂P ∧
        ∫ x, A x i k ∂ρ = ∫ q, a i q.1 * a k q.1 ∂P ∧
        ∫ x, x * A x i k ∂ρ = ∫ q, deriv (a i) q.1 * deriv (a k) q.1 ∂P ∧
        ∀ τ > 0, omega n * ∫ q, a i q.1 * a k q.2.1 * gaussian n τ q.2.2.1 ∂P ≤
          ∫ x, exp (-(τ * x)) * A x i k ∂ρ

/-- The rules (R1) to (R5) for a law `P` of `(s, t, r, c)`, in dimension `n`, with the value `lam`
in the place of `λ₁`. The volume is normalised to `V = ω_n`. -/
structure SatisfiesRules (n : ℕ) (lam : ℝ) (P : Measure (ℝ × ℝ × ℝ × ℝ)) : Prop where
  isProbabilityMeasure : IsProbabilityMeasure P
  /-- (R1) -/
  symm_left : P.map (fun q => (q.2.1, q.1, q.2.2.1)) = P.map (fun q => (q.1, q.2.1, q.2.2.1))
  symm_right : P.map (fun q => (q.1, q.2.2.1, q.2.1)) = P.map (fun q => (q.1, q.2.1, q.2.2.1))
  triangle : ∀ᵐ q ∂P, |q.1 - q.2.1| ≤ q.2.2.1 ∧ q.2.2.1 ≤ q.1 + q.2.1 ∧ |q.2.2.2| ≤ 1
  /-- (R2) -/
  profile : ∃ θ : ℝ → ℝ, AntitoneOn θ (Ioi 0) ∧ Tendsto θ (𝓝[>] 0) (𝓝 1) ∧
    P.map Prod.fst = (volume.restrict (Ioi 0)).withDensity
      fun r => ENNReal.ofReal (n * r ^ (n - 1) * θ r)
  /-- (R3), in the mean over `(p, q)` with a weight `χ (d (p, q))`. -/
  laplacian_left : ∀ Ψ : ℝ × ℝ → ℝ, ContDiff ℝ 1 Ψ → (∀ z, 0 ≤ Ψ z) →
    ∀ χ : ℝ → ℝ, Continuous χ → (∀ r, 0 ≤ χ r) →
      0 ≤ ∫ q, χ q.2.2.1 * (fderiv ℝ Ψ (q.1, q.2.1) (1, 0) +
        q.2.2.2 * fderiv ℝ Ψ (q.1, q.2.1) (0, 1) + (n - 1) / q.1 * Ψ (q.1, q.2.1)) ∂P
  laplacian_right : ∀ Ψ : ℝ × ℝ → ℝ, ContDiff ℝ 1 Ψ → (∀ z, 0 ≤ Ψ z) →
    ∀ χ : ℝ → ℝ, Continuous χ → (∀ r, 0 ≤ χ r) →
      0 ≤ ∫ q, χ q.2.2.1 * (q.2.2.2 * fderiv ℝ Ψ (q.1, q.2.1) (1, 0) +
        fderiv ℝ Ψ (q.1, q.2.1) (0, 1) + (n - 1) / q.2.1 * Ψ (q.1, q.2.1)) ∂P
  /-- (R4), for the kernels that are invariant under the isometries of the tangent space. -/
  positive : ∀ f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ,
    Continuous (Function.uncurry f) → (∃ C, ∀ u v, |f u v| ≤ C) → IsPosSemidefKernel f →
    (∀ (e : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) u v, f (e u) (e v) = f u v) →
    ∀ e₀ e₁ : EuclideanSpace ℝ (Fin n), ‖e₀‖ = 1 → ‖e₁‖ = 1 → ⟪e₀, e₁⟫ = 0 →
      0 ≤ ∫ q, f (q.1 • e₀) (q.2.1 • (q.2.2.2 • e₀ + √(1 - q.2.2.2 ^ 2) • e₁)) ∂P
  /-- (R5) -/
  spectral : SpectralRule n lam P

/-- **Rule (R4) for a fixed point `x`.** It holds for every measurable map `w`, so in particular for
the inverse of the exponential map at `x`. -/
theorem rule_four {M V : Type*} [MeasurableSpace M] (μ : Measure M) [IsFiniteMeasure μ]
    [TopologicalSpace V] [SecondCountableTopology V] [MeasurableSpace V] [BorelSpace V] {w : M → V}
    (hw : Measurable w) {f : V → V → ℝ} (hf : Continuous (Function.uncurry f))
    (hb : ∃ C, ∀ u v, |f u v| ≤ C) (hpos : IsPosSemidefKernel f) :
    0 ≤ ∫ p, ∫ q, f (w p) (w q) ∂μ ∂μ := by
  obtain ⟨C, hC⟩ := hb
  exact (hpos.comp w).integral_integral_nonneg μ
    (hf.measurable.comp ((hw.comp measurable_fst).prodMk (hw.comp measurable_snd)))
    ⟨C, fun u v => hC _ _⟩

end ThreePoints
