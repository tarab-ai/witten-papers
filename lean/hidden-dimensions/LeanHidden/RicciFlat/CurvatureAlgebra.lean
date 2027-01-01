import Geomlib.LinearAlgebra.JacobiMean
import Geomlib.Manifold.Riemannian.CurvatureFrame
import LeanHidden.RicciFlat.DefectBound

/-!
# Section 6: the algebra of the curvature tensor for `Ric = 0`

Context: pure mathematics (spectral geometry). Section 6 of the paper "One limit for the hidden
dimensions": closed Ricci-flat 7-manifolds.

* `bilinNormSq`: `|b|²` for a bilinear form on a tangent space.
* `bilinNormSq_jacobiAt`, `bilinNormSq_nablaJacobiAt`: it can be computed in every orthonormal
  basis.
* `lemma_6_8`: **Lemma 6.8**.
-/

open MeasureTheory Set Filter Metric Bundle Manifold CurvatureAlgebra Module
open scoped ENNReal NNReal Topology Manifold ContDiff RealInnerProductSpace

noncomputable section

namespace RicciFlat

/-! ### Arrays over `Fin 7` -/

section arrays

variable {R : Fin 7 → Fin 7 → Fin 7 → Fin 7 → ℝ}

private theorem array_jacobi (h : IsWeylArray R) : ∑ a, ∑ b, R 0 a 0 b ^ 2 ≤ normSq R / 5 := by
  have h1 := h.jacobi_sq_le (m := 6) (by norm_num)
  push_cast at h1
  linarith

private theorem array_sectional (h : IsWeylArray R) : R 0 1 0 1 ^ 2 ≤ normSq R / 6 := by
  have h1 := h.sectional_sq_le (m := 6) (by norm_num) 1
  push_cast at h1
  linarith

private theorem array_nabla {Z : Fin 7 → Fin 7 → Fin 7 → Fin 7 → Fin 7 → ℝ}
    (h1 : ∀ m i j k l, Z m j i k l = -Z m i j k l) (h3 : ∀ m i j k l, Z m k l i j = Z m i j k l)
    (htr : ∀ m j l, ∑ i, Z m i j i l = 0) (hdiv : ∀ j k l, ∑ m, Z m m j k l = 0) :
    ∑ a, ∑ b, Z 0 0 a 0 b ^ 2 ≤ 3 / 20 * ∑ p, normSq (Z p) := by
  have h := nabla_jacobi_sq_le (m := 6) h1 h3 htr hdiv (by norm_num)
  push_cast at h
  linarith

private theorem array_cubic (h : IsWeylArray R) :
    alpha₁ R + 4 * alpha₂ R ≤ g₀ * √(normSq R) ^ 3 := h.cubic_le_seven

end arrays

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 7)) M]
  [IsManifold (𝓡 7) ∞ M] [RiemannianBundle (fun x : M => TangentSpace (𝓡 7) x)]
  [IsContMDiffRiemannianBundle (𝓡 7) ∞ (EuclideanSpace ℝ (Fin 7))
    (fun x : M => TangentSpace (𝓡 7) x)]

/-- `|b|²` for a bilinear form on a tangent space. -/
def bilinNormSq {x : M} (b : TangentSpace (𝓡 7) x → TangentSpace (𝓡 7) x → ℝ) : ℝ :=
  ∑ i, ∑ j, b (stdOrthonormalBasis ℝ (TangentSpace (𝓡 7) x) i)
    (stdOrthonormalBasis ℝ (TangentSpace (𝓡 7) x) j) ^ 2

variable {x : M}

/-- `|R_v|²` in any orthonormal basis. -/
theorem bilinNormSq_jacobiAt (v : TangentSpace (𝓡 7) x) {d : ℕ}
    (b : OrthonormalBasis (Fin d) ℝ (TangentSpace (𝓡 7) x)) :
    bilinNormSq (jacobiAt (𝓡 7) x v) = ∑ i, ∑ j, jacobiAt (𝓡 7) x v (b i) (b j) ^ 2 :=
  sum_jacobiAt_sq_eq _ b v

/-- `|∇_v R_v|²` in any orthonormal basis. -/
theorem bilinNormSq_nablaJacobiAt [T2Space M] (v : TangentSpace (𝓡 7) x) {d : ℕ}
    (b : OrthonormalBasis (Fin d) ℝ (TangentSpace (𝓡 7) x)) :
    bilinNormSq (nablaJacobiAt (𝓡 7) x v) =
      ∑ i, ∑ j, nablaJacobiAt (𝓡 7) x v (b i) (b j) ^ 2 :=
  sum_nablaJacobiAt_sq_eq _ b v

/-- `|R_v|²` is a polynomial in the coordinates of `v`. -/
theorem bilinNormSq_jacobiAt_map (ι : EuclideanSpace ℝ (Fin 7) ≃ₗᵢ[ℝ] TangentSpace (𝓡 7) x)
    (v : EuclideanSpace ℝ (Fin 7)) : bilinNormSq (jacobiAt (𝓡 7) x (ι v)) =
      ∑ a, ∑ c, (∑ i, ∑ j, curvatureArray ((EuclideanSpace.basisFun (Fin 7) ℝ).map ι) i a j c *
        v i * v j) ^ 2 := by
  let b := (EuclideanSpace.basisFun (Fin 7) ℝ).map ι
  rw [bilinNormSq_jacobiAt _ b]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => congrArg (· ^ 2) ?_
  have h3 : ι v = ∑ i, v i • b i := by
    have := congrArg ι ((EuclideanSpace.basisFun (Fin 7) ℝ).sum_repr v)
    rw [← this, map_sum]
    simp [b]
  rw [jacobiAt, h3, riemannAt_sum_smul b]
  rfl

/-- The first part of Lemma 6.8 (a): the mean of `|R_v|²`. -/
theorem average_bilinNormSq_jacobiAt (hRic : RicciFlat (𝓡 7) M) (x : M)
    (ι : EuclideanSpace ℝ (Fin 7) ≃ₗᵢ[ℝ] TangentSpace (𝓡 7) x) :
    ⨍ v : sphere (0 : EuclideanSpace ℝ (Fin 7)) 1, bilinNormSq (jacobiAt (𝓡 7) x (ι v))
        ∂(volume : Measure (EuclideanSpace ℝ (Fin 7))).toSphere =
      riemannNorm (𝓡 7) x ^ 2 / 42 := by
  have h1 := (isWeylArray_curvatureArray ((EuclideanSpace.basisFun (Fin 7) ℝ).map ι)
    hRic).average_jacobi_sq
  rw [normSq_curvatureArray] at h1
  simp only [bilinNormSq_jacobiAt_map]
  rw [h1]
  norm_num
  ring

private theorem finrank_seven : finrank ℝ (EuclideanSpace ℝ (Fin 7)) = 7 := by simp

/-- The second part of Lemma 6.8 (a): `|R_v|² ≤ |Rm|²/5`. -/
theorem bilinNormSq_jacobiAt_le (hRic : RicciFlat (𝓡 7) M) {v : TangentSpace (𝓡 7) x}
    (hv : ‖v‖ = 1) : bilinNormSq (jacobiAt (𝓡 7) x v) ≤ riemannNorm (𝓡 7) x ^ 2 / 5 := by
  obtain ⟨b, hb⟩ := exists_orthonormalBasis_zero_eq finrank_seven hv
  have h := array_jacobi (isWeylArray_curvatureArray b hRic)
  simp only [normSq_curvatureArray, curvatureArray, hb] at h
  exact (bilinNormSq_jacobiAt v b).trans_le h

/-- Lemma 6.8 (b): `|∇_v R_v|² ≤ (3/20) |∇Rm|²`. -/
theorem bilinNormSq_nablaJacobiAt_le [T2Space M] (hRic : RicciFlat (𝓡 7) M)
    {v : TangentSpace (𝓡 7) x} (hv : ‖v‖ = 1) :
    bilinNormSq (nablaJacobiAt (𝓡 7) x v) ≤ 3 / 20 * nablaRiemannNorm (𝓡 7) x ^ 2 := by
  obtain ⟨b, hb⟩ := exists_orthonormalBasis_zero_eq finrank_seven hv
  have h := array_nabla (nablaArray_swap b) (nablaArray_pair b) (sum_nablaArray_trace b hRic)
    (sum_nablaArray_div b hRic)
  rw [sum_normSq_nablaArray] at h
  simp only [nablaArray, hb] at h
  exact (bilinNormSq_nablaJacobiAt v b).trans_le h

/-- Lemma 6.8 (c): the sectional curvatures. -/
theorem abs_riemannAt_le (hRic : RicciFlat (𝓡 7) M) (u v : TangentSpace (𝓡 7) x) :
    |riemannAt (𝓡 7) x ![u, v, u, v]| ≤
      riemannNorm (𝓡 7) x / √6 * (‖u‖ ^ 2 * ‖v‖ ^ 2 - inner ℝ u v ^ 2) := by
  obtain ⟨b, α, β, γ, rfl, rfl⟩ := exists_orthonormalBasis_pair (m := 5) (by simp) u v
  have h3 : |curvatureArray b 0 1 0 1| ≤ riemannNorm (𝓡 7) x / √6 := by
    have h := array_sectional (isWeylArray_curvatureArray b hRic)
    rw [normSq_curvatureArray] at h
    refine abs_le_of_sq_le_sq ?_ (div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    rw [div_pow, Real.sq_sqrt (by norm_num)]
    exact h
  have h4 := real_inner_mul_inner_self_le (α • b 0) (β • b 0 + γ • b 1)
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, ← pow_two] at h4
  rw [riemannAt_eq_mul_curvatureArray, abs_mul, abs_of_nonneg (sub_nonneg.2 h4), mul_comm]
  exact mul_le_mul_of_nonneg_right h3 (sub_nonneg.2 h4)

/-- Lemma 6.8 (d): `-⟨ΔRm, Rm⟩ ≤ g₀ |Rm|³`. -/
theorem neg_tensorInner_roughLaplacianAt_le [T2Space M] (hRic : RicciFlat (𝓡 7) M) (x : M) :
    -tensorInner (𝓡 7) x (roughLaplacianAt (𝓡 7) (riemannAt (𝓡 7)) x) (riemannAt (𝓡 7) x) ≤
      g₀ * riemannNorm (𝓡 7) x ^ 3 := by
  let b := stdOrthonormalBasis ℝ (TangentSpace (𝓡 7) x)
  obtain ⟨b⟩ : Nonempty (OrthonormalBasis (Fin 7) ℝ (TangentSpace (𝓡 7) x)) :=
    ⟨b.reindex (finCongr (show finrank ℝ (EuclideanSpace ℝ (Fin 7)) = 7 by simp))⟩
  have h := array_cubic (isWeylArray_curvatureArray b hRic)
  rw [normSq_curvatureArray, Real.sqrt_sq (show 0 ≤ riemannNorm (𝓡 7) x from
    Real.sqrt_nonneg _)] at h
  rw [tensorInner_roughLaplacianAt_riemannAt b hRic, neg_neg]
  exact h

/-- **Lemma 6.8** for a Riemannian manifold with `Ric = 0`. The mean is over the unit sphere,
carried to the tangent space by any linear isometry `ι`. -/
theorem lemma_6_8 [T2Space M] (hRic : RicciFlat (𝓡 7) M) (x : M)
    (ι : EuclideanSpace ℝ (Fin 7) ≃ₗᵢ[ℝ] TangentSpace (𝓡 7) x) :
    -- (a)
    ⨍ v : sphere (0 : EuclideanSpace ℝ (Fin 7)) 1, bilinNormSq (jacobiAt (𝓡 7) x (ι v))
        ∂(volume : Measure (EuclideanSpace ℝ (Fin 7))).toSphere = riemannNorm (𝓡 7) x ^ 2 / 42 ∧
    (∀ v, ‖v‖ = 1 → bilinNormSq (jacobiAt (𝓡 7) x v) ≤ riemannNorm (𝓡 7) x ^ 2 / 5) ∧
    -- (b)
    (∀ v, ‖v‖ = 1 → bilinNormSq (nablaJacobiAt (𝓡 7) x v) ≤
      3 / 20 * nablaRiemannNorm (𝓡 7) x ^ 2) ∧
    -- (c)
    (∀ u v : TangentSpace (𝓡 7) x, |riemannAt (𝓡 7) x ![u, v, u, v]| ≤
      riemannNorm (𝓡 7) x / √6 * (‖u‖ ^ 2 * ‖v‖ ^ 2 - inner ℝ u v ^ 2)) ∧
    -- (d)
    -tensorInner (𝓡 7) x (roughLaplacianAt (𝓡 7) (riemannAt (𝓡 7)) x) (riemannAt (𝓡 7) x) ≤
      g₀ * riemannNorm (𝓡 7) x ^ 3 :=
  ⟨average_bilinNormSq_jacobiAt hRic x ι, fun _ => bilinNormSq_jacobiAt_le hRic,
    fun _ => bilinNormSq_nablaJacobiAt_le hRic, abs_riemannAt_le hRic,
    neg_tensorInner_roughLaplacianAt_le hRic x⟩

end RicciFlat
