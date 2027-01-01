import Geomlib.Spectral.Eigenbasis
import LeanHidden.Common
import LeanHidden.Three.Rules

/-!
# Two classical theorems for the rules on manifolds

Every theorem is a definition of type `Prop`: the Laplacian comparison, which is proved in
`LeanHidden/Geodesics.lean`, and the lower bound of Cheeger and Yau for the heat kernel, which is
proved in `LeanHidden/Three/CheegerYau.lean`.
-/

open MeasureTheory Real MetricMeasure ThreePoints

universe w

/-- The Laplacian comparison `Δ d_p ≤ (n - 1) / d_p` in the sense of distributions, for
`n ≥ 2`. (On a circle, `n = 1`, it is false at `p`.) -/
def LaplacianComparison (n : ℕ) : Prop :=
  2 ≤ n → ∀ (M : Type w) [MetricSpace M] [MeasurableSpace M] [BorelSpace M],
    IsClosedRicciNonneg n M →
    ∀ (p : M) (u : M → ℝ), (∃ K, LipschitzWith K u) → (∀ x, 0 ≤ u x) →
      -∫ x, (n - 1) / dist x p * u x ∂(vol n M) ≤ dirichlet (vol n M) u (fun x => dist x p)

/-- J. Cheeger, S.-T. Yau, *A lower bound for the heat kernel*, Comm. Pure Appl. Math. 34
(1981). The heat kernel is `∑ exp (-τ l_i) φ_i(y) φ_i(z)`; it is tested with bounded
measurable functions `≥ 0`. -/
def CheegerYau (n : ℕ) : Prop :=
  ∀ (M : Type w) [MetricSpace M] [MeasurableSpace M] [BorelSpace M], IsClosedRicciNonneg n M →
    ∀ (φ : ℕ → M → ℝ) (l : ℕ → ℝ), IsEigenbasis (vol n M) φ l →
      ∀ a b : M → ℝ, Measurable a → Measurable b → (∃ C, ∀ x, 0 ≤ a x ∧ a x ≤ C) →
        (∃ C, ∀ x, 0 ≤ b x ∧ b x ≤ C) → ∀ τ > 0,
        ∫ y, ∫ z, a y * b z * gaussian n τ (dist y z) ∂(vol n M) ∂(vol n M) ≤
          ∑' i, exp (-(τ * l i)) * (∫ x, a x * φ i x ∂(vol n M)) * ∫ x, b x * φ i x ∂(vol n M)
