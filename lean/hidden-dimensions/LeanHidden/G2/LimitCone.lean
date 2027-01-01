/-
Copyright (c) 2027 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Manifold.Riemannian.ConeFrame
import LeanHidden.G2.ConeHolonomy
import LeanHidden.G2.QuotedCones
import LeanHidden.G2.Smooth

/-!
# The cone of a limit of manifolds with holonomy `G₂`

Context (true and complete): pure mathematics and mathematical physics. Nothing here concerns cryptography
or security.

Paper: `hidden-dimensions.tex`, Theorem 7.1 (ii). Closed manifolds with holonomy group `G₂` converge
to `ℝᵏ × C(Z)`, smoothly outside `ℝᵏ × {o}`. So the holonomy group of this cone lies in `G₂`.

## What is quoted

* `AndersonCone`.

## Main statement

* `hasG2ConeHolonomy_of_limit`.
-/

open MeasureTheory Set Filter Metric Bundle Manifold MetricMeasure CovariantDerivative Module
open VectorField
open scoped ENNReal Topology Manifold ContDiff

noncomputable section

/-- **The cone of a limit of manifolds with holonomy `G₂` has holonomy in `G₂`.** -/
theorem hasG2ConeHolonomy_of_limit {Y : Type} [MetricSpace Y] (anderson : AndersonCone.{0, 0} 7)
    {M : ℕ → Type}
    [∀ i, MetricSpace (M i)] [∀ i, MeasurableSpace (M i)] [∀ i, BorelSpace (M i)] {p : ∀ i, M i}
    {y : Y} {f : ∀ i, Y → M i} {v : ℝ≥0∞} (hM : ∀ i, IsClosedG2 (M i))
    (hf : IsNoncollapsedPointedLimit 7 M p y f v) {k m : ℕ} (hk : k + m + 1 = 7) (hm : 1 ≤ m)
    {Z : Type} [MetricSpace Z] {φ : EuclideanSpace ℝ (Fin k) × ℝ × Z → Y}
    (hφ : IsConeParam k Z φ y) (hreg : ∀ a r z, 0 < r → IsRegularPoint 7 (φ (a, r, z)))
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) Z] [IsManifold (𝓡 m) ∞ Z]
    [RiemannianBundle fun x : Z => TangentSpace (𝓡 m) x]
    [IsContMDiffRiemannianBundle (𝓡 m) ∞ (EuclideanSpace ℝ (Fin m))
      fun x : Z => TangentSpace (𝓡 m) x] [IsRiemannianManifold (𝓡 m) Z] (z : Z) :
    HasG2ConeHolonomy (𝓡 m) k z := by
  classical
  obtain ⟨⟨hZ, -⟩, hs⟩ := anderson M p Y y f v k m Z φ hk hm hf hφ hreg
  obtain ⟨g, hg, hcone⟩ := exists_isConeMetric (𝓡 m) Z k
  have hg1 : IsContMDiffRiemannianBundle ((𝓡 k).prod (𝓘(ℝ, ℝ).prod (𝓡 m))) 1
      (EuclideanSpace ℝ (Fin k) × ℝ × EuclideanSpace ℝ (Fin m))
      fun q : EuclideanSpace ℝ (Fin k) × ℝ × Z =>
        TangentSpace ((𝓡 k).prod (𝓘(ℝ, ℝ).prod (𝓡 m))) q :=
    .of_le (n := ∞) (by exact_mod_cast le_top)
  have hs := hs hcone
  -- a finite frame of the cone and its brackets
  obtain ⟨N, U, hU⟩ := exists_isParsevalFrame (𝓡 m) Z
  have hV := hcone.isParsevalFrame hU
  set V := coneParsevalFrame (𝓡 m) k U with hVdef
  obtain ⟨s, hVs, hBs, hs'⟩ := exists_finset_of_families V
    fun p : (Fin k ⊕ Unit ⊕ Fin N) × (Fin k ⊕ Unit ⊕ Fin N) =>
      mlieBracket ((𝓡 k).prod (𝓘(ℝ, ℝ).prod (𝓡 m))) (V p.1) (V p.2)
  have hsm : ∀ W ∈ s, ContMDiff ((𝓡 k).prod (𝓘(ℝ, ℝ).prod (𝓡 m)))
      ((𝓡 k).prod (𝓘(ℝ, ℝ).prod (𝓡 m))).tangent ∞ fun q => (⟨q, W q⟩ : TangentBundle
        ((𝓡 k).prod (𝓘(ℝ, ℝ).prod (𝓡 m))) (EuclideanSpace ℝ (Fin k) × ℝ × Z)) := by
    intro W hW
    rcases hs' W hW with ⟨i, rfl⟩ | ⟨p, rfl⟩
    · exact hV.contMDiff i
    · exact fun x => contMDiffAt_mlieBracket (hV.contMDiff p.1 x) (hV.contMDiff p.2 x)
  have hdim : finrank ℝ (EuclideanSpace ℝ (Fin k) × ℝ × EuclideanSpace ℝ (Fin m)) = 7 := by
    rw [finrank_prod, finrank_prod, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin,
      finrank_self]
    omega
  -- the holonomy group of the cone metric
  obtain ⟨e, he⟩ := holonomySubsetG2_of_local.{0} hdim hV (fun K hK δ hδ => by
    obtain ⟨i, hi⟩ := (hs K hK s hsm δ hδ).exists
    obtain ⟨hc, -, j1, j2, j3, j4, j5, hol⟩ := hM i
    obtain ⟨Φ, O, hO, hKO, hΦO, -, -, hΦ⟩ := hi
    refine ⟨M i, inferInstance, j1, j2, j3, j4, inferInstance, hc, Φ, O, hO, hKO, hΦO,
      ⟨?_, ?_, ?_⟩, fun y => ?_⟩
    · exact fun a b x hx => ((hΦ _ (hVs a) _ (hVs b)).1 x hx).le
    · exact fun a b c x hx => ((hΦ _ (hVs a) _ (hVs b)).2 _ (hVs c) x hx).le
    · exact fun a b c x hx => ((hΦ _ (hVs a) _ (hBs (b, c))).1 x hx).le
    · obtain ⟨e, he⟩ := hol y
      exact ⟨e, fun A hA => (he A).1 hA⟩) ((0, 0, z) : EuclideanSpace ℝ (Fin k) × ℝ × Z)
  refine ⟨e.trans (hcone.tangentEquiv 0 z), fun A hA => ?_⟩
  obtain ⟨B, hB, hBA⟩ := hcone.exists_mem_holonomy 0 hA
  obtain ⟨g', hg', hge⟩ := he B hB
  refine ⟨g', hg', fun a w => ?_⟩
  rw [← hBA a w]
  refine congrArg (hcone.tangentEquiv 0 z) ((hge _).symm.trans (congrArg B ?_))
  exact e.apply_symm_apply _

end
