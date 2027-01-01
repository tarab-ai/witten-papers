import LeanHidden.Geodesics
import Geomlib.Manifold.Riemannian.GeodesicUnique
import Geomlib.Manifold.Riemannian.GradientMean
import LeanHidden.RicciFlat.CurvatureAlgebra

/-!
# Lemma 6.9: the mean of `|∇Rm|²` round a maximum of `|Rm|`

Context: pure mathematics (spectral geometry). Section 6 of the paper "One limit for the hidden
dimensions": closed Ricci-flat 7-manifolds.

* `polarMean`: the mean over the distance spheres, in polar coordinates.
* `lemma_6_9_of_le`: Lemma 6.9 with a free constant: `-⟨ΔRm, Rm⟩ ≤ G` in place of `≤ g₀ K³`.
* `lemma_6_9`: **Lemma 6.9**.
-/

open MeasureTheory Set Filter Metric Bundle Manifold
open scoped ENNReal NNReal Topology Manifold ContDiff RealInnerProductSpace

noncomputable section

universe w

namespace RicciFlat

variable {M : Type w} [MetricSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 7)) M]
  [IsManifold (𝓡 7) ∞ M] [RiemannianBundle fun x : M => TangentSpace (𝓡 7) x]
  [IsContMDiffRiemannianBundle (𝓡 7) ∞ (EuclideanSpace ℝ (Fin 7))
    fun x : M => TangentSpace (𝓡 7) x]

/-- The mean over the unit sphere of `f(exp_p(t v)) J(v, t) / t^{n-1}`, extended by `0` beyond the
cut point: for `f = 1` this is `θ_p(t)`, formula (2.1); for `f = |∇Rm|²` it is `g(t)` of
Section 6.4. -/
def polarMean {p : M} (e : TangentSpace (𝓡 7) p → M)
    (ι : EuclideanSpace ℝ (Fin 7) ≃ₗᵢ[ℝ] TangentSpace (𝓡 7) p) (f : M → ℝ) (t : ℝ) : ℝ :=
  ⨍ v : sphere (0 : EuclideanSpace ℝ (Fin 7)) 1,
    (segmentDomain e).indicator (fun w => f (e w) * jacobianAt (𝓡 7) e w) (t • ι v)
      ∂(volume : Measure (EuclideanSpace ℝ (Fin 7))).toSphere

theorem polarMean_eq_rayMean {p : M} (e : TangentSpace (𝓡 7) p → M)
    (ι : EuclideanSpace ℝ (Fin 7) ≃ₗᵢ[ℝ] TangentSpace (𝓡 7) p) (f : M → ℝ) :
    polarMean e ι f = rayMean e ι f := rfl

theorem ricciNonneg_of_ricciFlat (hRic : RicciFlat (𝓡 7) M) : RicciNonneg (𝓡 7) M :=
  fun x v => (hRic x v v).ge

variable [IsRiemannianManifold (𝓡 7) M] [MeasurableSpace M] [BorelSpace M] [CompleteSpace M]
  [ConnectedSpace M]

omit [ConnectedSpace M] in
/-- Lemma 6.9 with a free constant `G`. -/
theorem lemma_6_9_of_le (hRic : RicciFlat (𝓡 7) M) {p₀ : M} {e : TangentSpace (𝓡 7) p₀ → M}
    (he : IsExpAt (𝓡 7) p₀ e) (hc : HasCutLocus e) (hR : HasRiccati e)
    (hmax : ∀ x : M, riemannNorm (𝓡 7) x ≤ riemannNorm (𝓡 7) p₀)
    (ι : EuclideanSpace ℝ (Fin 7) ≃ₗᵢ[ℝ] TangentSpace (𝓡 7) p₀) {G : ℝ} (hG0 : 0 ≤ G)
    (hG : ∀ x : M, -tensorInner (𝓡 7) x (roughLaplacianAt (𝓡 7) (riemannAt (𝓡 7)) x)
      (riemannAt (𝓡 7) x) ≤ G) {t : ℝ} (ht : 0 < t) :
    ∫ u in (0 : ℝ)..t, (t ^ 3 - u ^ 3) *
        √(polarMean e ι (fun x : M => nablaRiemannNorm (𝓡 7) x ^ 2) u) ≤
      3 / 4 * t ^ 4 * √G := by
  simp only [nablaRiemannNorm_sq]
  refine hc.integral_cube_sub_mul_sqrt_rayMean_nabla_le ι he (by norm_num) hR
    (ricciNonneg_of_ricciFlat hRic) isSmoothTensor_riemannAt (fun x => ?_) hG0 hG ht
  rw [← riemannNorm_sq, ← riemannNorm_sq]
  exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (hmax x) 2

/-- **Lemma 6.9.** -/
theorem lemma_6_9 (hRic : RicciFlat (𝓡 7) M) {p₀ : M}
    (hK : 0 < riemannNorm (𝓡 7) p₀) (hmax : ∀ x : M, riemannNorm (𝓡 7) x ≤ riemannNorm (𝓡 7) p₀)
    {e : TangentSpace (𝓡 7) p₀ → M} (he : IsExpAt (𝓡 7) p₀ e)
    (ι : EuclideanSpace ℝ (Fin 7) ≃ₗᵢ[ℝ] TangentSpace (𝓡 7) p₀) {t : ℝ} (ht : 0 < t) :
    ∫ u in (0 : ℝ)..t, (t ^ 3 - u ^ 3) *
        √(polarMean e ι (fun x : M => nablaRiemannNorm (𝓡 7) x ^ 2) u) ≤
      3 / 4 * t ^ 4 * √(g₀ * riemannNorm (𝓡 7) p₀ ^ 3) := by
  have hc := he.hasCutLocus
  have hR := he.hasRiccati
  have hg := g₀_pos
  refine lemma_6_9_of_le hRic he hc hR hmax ι (by positivity) (fun x => ?_) ht
  refine (neg_tensorInner_roughLaplacianAt_le hRic x).trans ?_
  have := hmax x
  have : 0 ≤ riemannNorm (𝓡 7) x := Real.sqrt_nonneg _
  gcongr

end RicciFlat
