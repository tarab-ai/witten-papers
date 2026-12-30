/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Hodge.Kunneth

/-!
# De Rham cohomology of a product of compact manifolds

The formula of Künneth for the dimensions of the de Rham cohomology. The statement contains no
metric and no measure; for the proof both manifolds get a metric, the product gets the product
metric, and the formula is the one for `L²` cohomology, `LpForm.finrank_l2Cohomology_prod`.

## Main results

* `DeRhamCohomology.finrank_prod`: **`b_n(N × M) = ∑ b_q(N) b_p(M)`**, the sum over `q + p = n`.
-/

open Set Filter MeasureTheory Module Bundle
open scoped Manifold Topology ENNReal NNReal

local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] (J : ModelWithCorners ℝ E' H') (N : Type*) [TopologicalSpace N]
  [ChartedSpace H' N] [IsManifold J ∞ N] [BoundarylessManifold J N] [T2Space N] [CompactSpace N]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M] [T2Space M] [CompactSpace M]

namespace DeRhamCohomology

private theorem finrank_prod_of_innerProductSpace (F : Type*) [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] (n : ℕ) (𝕜 : Type*) [RCLike 𝕜] [InnerProductSpace 𝕜 F]
    [IsScalarTower ℝ 𝕜 F] [FiniteDimensional 𝕜 F] :
    finrank 𝕜 (DeRhamCohomology (J.prod I) (N × M) F n 𝕜) = ∑ x ∈ Finset.antidiagonal n,
      finrank 𝕜 (DeRhamCohomology J N 𝕜 x.1 𝕜) * finrank 𝕜 (DeRhamCohomology I M F x.2 𝕜) := by
  obtain ⟨gN⟩ := ContMDiffRiemannianMetric.nonempty J N
  obtain ⟨gM⟩ := ContMDiffRiemannianMetric.nonempty I M
  let : RiemannianBundle (fun y : N => TangentSpace J y) := ⟨gN.toRiemannianMetric⟩
  let : RiemannianBundle (fun x : M => TangentSpace I x) := ⟨gM.toRiemannianMetric⟩
  have := gN.isContinuousRiemannianBundle
  have := gM.isContinuousRiemannianBundle
  obtain ⟨_, hg, _⟩ := exists_isProdMetric J N I M
  have := J.secondCountableTopology
  have := I.secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact H' N
  have := ChartedSpace.secondCountable_of_sigmaCompact H M
  have := FiniteDimensional.completeSpace 𝕜 F
  borelize E' N E M
  have hν := isLocallyHaarOn_riemannianVolume (I := J) (M := N)
  have hμ := isLocallyHaarOn_riemannianVolume (I := I) (M := M)
  have hνμ := hν.prod hμ
  have h1 := LpForm.finiteDimensional_l2Cohomology (F := 𝕜) (𝕜 := 𝕜) hν
  have := LpForm.finiteDimensional_harmonic (F := F) (𝕜 := 𝕜) hμ
  have h2 := LpForm.finrank_l2Cohomology_prod (F := F) (𝕜 := 𝕜) hg hν hμ
    (LpForm.isClosed_l2Exact hμ) n
  rw [univ_prod_univ] at h2 hνμ
  rw [← LpForm.finrank_l2Cohomology hνμ, h2]
  exact Finset.sum_congr rfl fun x _ => by
    rw [LpForm.finrank_l2Cohomology hν, LpForm.finrank_l2Cohomology hμ]

/-- **Künneth's formula for the Betti numbers** of a product of two compact manifolds: the dimension
of `Hⁿ(N × M; F)` is the sum over `q + p = n` of the products of the dimensions of `H^q(N; 𝕜)` and
`H^p(M; F)`. Here `𝕜 = ℝ` or `ℂ`, and `F` has finite dimension over `𝕜`. The dimensions are finite,
see `DeRhamCohomology.finiteDimensional`. -/
theorem finrank_prod (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] (n : ℕ) (𝕜 : Type*)
    [RCLike 𝕜] [NormedSpace 𝕜 F] [IsScalarTower ℝ 𝕜 F] [FiniteDimensional 𝕜 F] :
    finrank 𝕜 (DeRhamCohomology (J.prod I) (N × M) F n 𝕜) = ∑ x ∈ Finset.antidiagonal n,
      finrank 𝕜 (DeRhamCohomology J N 𝕜 x.1 𝕜) * finrank 𝕜 (DeRhamCohomology I M F x.2 𝕜) := by
  let L : F ≃L[𝕜] EuclideanSpace 𝕜 (Fin (finrank 𝕜 F)) := .ofFinrankEq (by simp)
  have h1 := finrank_prod_of_innerProductSpace J N I M
    (EuclideanSpace 𝕜 (Fin (finrank 𝕜 F))) n 𝕜
  rw [← (DeRhamCohomologyOn.equivCoeff L).finrank_eq] at h1
  rw [h1]
  exact Finset.sum_congr rfl fun x _ => by rw [(DeRhamCohomologyOn.equivCoeff L).finrank_eq]

end DeRhamCohomology
