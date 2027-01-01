/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Analysis.Blichfeldt
import Geomlib.Manifold.Riemannian.PathLift
import Geomlib.Manifold.Riemannian.PolarCoordinates

/-!
# The preimages of a point under the exponential map

If the integral of a weight over a ball of a tangent space, with the Jacobian of the exponential
map, is larger than the volume of the manifold, there is a point such that the sum of the weights of
its preimages is larger than `1`. With the argument of Blichfeldt this gives two preimages near each
other.

## Main statements

* `IsGaussMap.setLIntegral_jacobianAt_le`: the formula for the change of variables for a map that is
  not injective.
* `IsGaussMap.exists_norm_sub_lt`: two preimages of one point with a distance less than `√2 b`.
-/

open Set Filter Module Bundle MeasureTheory Metric MetricMeasure
open scoped Manifold Topology ContDiff ENNReal

noncomputable section

variable {n : ℕ} {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [RiemannianBundle fun x : M => TangentSpace (𝓡 n) x]
  [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    fun x : M => TangentSpace (𝓡 n) x] [IsRiemannianManifold (𝓡 n) M] [MeasurableSpace M]
  [BorelSpace M] {p : M} {e : TangentSpace (𝓡 n) p → M} {R : ℝ}
  (ι : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] TangentSpace (𝓡 n) p)

private theorem finset_sum_lintegral_le {α κ : Type*} [MeasurableSpace α] (μ : Measure α)
    (s : Finset κ) (f : κ → α → ℝ≥0∞) : ∑ k ∈ s, ∫⁻ x, f k x ∂μ ≤ ∫⁻ x, ∑ k ∈ s, f k x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (add_le_add le_rfl ih).trans (le_lintegral_add _ _)

/-- **The change of variables for a map that is not injective**: if the sum of the weights of the
preimages of each point is at most `1`, the integral of the weight is at most the volume. -/
theorem IsGaussMap.setLIntegral_jacobianAt_le (h : IsGaussMap n e R)
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS : MeasurableSet S) (hSR : ∀ w ∈ S, ‖w‖ < R)
    {φ : EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    (hφ : ∀ (x : M) (s : Finset (EuclideanSpace ℝ (Fin n))),
      (∀ w ∈ s, w ∈ S ∧ e (ι w) = x) → ∑ w ∈ s, φ w ≤ 1) :
    ∫⁻ w in S, ENNReal.ofReal (jacobianAt (𝓡 n) e (ι w)) * φ w ≤ vol n M univ := by
  classical
  have := IsRiemannianManifold.secondCountableTopology (𝓡 n) M
  have hψ : Continuous (e ∘ ι) := h.contMDiff.continuous.comp ι.continuous
  -- a countable cover by open sets on which the map is injective
  have h1 : ∀ w : EuclideanSpace ℝ (Fin n), ∃ U : Set (EuclideanSpace ℝ (Fin n)), IsOpen U ∧
      (‖w‖ < R → w ∈ U) ∧ InjOn (e ∘ ι) U := fun w => by
    by_cases hw : ‖w‖ < R
    · obtain ⟨Φ, h1, h2, -⟩ := h.exists_openPartialHomeomorph (w := ι w) (by simpa using hw)
      refine ⟨ι ⁻¹' Φ.source, Φ.open_source.preimage ι.continuous, fun _ => h1, ?_⟩
      intro u hu v hv huv
      refine ι.injective (Φ.injOn hu hv ?_)
      rw [← h2 hu, ← h2 hv]
      exact huv
    · exact ⟨∅, isOpen_empty, fun h => absurd h hw, injOn_empty _⟩
  choose U hUo hUw hUi using h1
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp
  obtain ⟨t, htS, htc, hcov⟩ := TopologicalSpace.countable_cover_nhdsWithin (f := U) (s := S)
    fun w hw => mem_nhdsWithin_of_mem_nhds ((hUo w).mem_nhds (hUw w (hSR w hw)))
  have htne : t.Nonempty := by
    obtain ⟨w, hw⟩ := hne
    obtain ⟨u, hu, -⟩ := mem_iUnion₂.1 (hcov hw)
    exact ⟨u, hu⟩
  obtain ⟨u, rfl⟩ := htc.exists_eq_range htne
  let T : ℕ → Set (EuclideanSpace ℝ (Fin n)) := fun k => S ∩ disjointed (fun k => U (u k)) k
  have hTm : ∀ k, MeasurableSet (T k) := fun k =>
    hS.inter (MeasurableSet.disjointed (fun k => (hUo (u k)).measurableSet) k)
  have hTd : Pairwise (Function.onFun Disjoint T) := fun i j hij =>
    (disjoint_disjointed (fun k => U (u k)) hij).mono inter_subset_right inter_subset_right
  have hTi : ∀ k, InjOn (e ∘ ι) (T k) := fun k =>
    (hUi (u k)).mono (inter_subset_right.trans (disjointed_subset _ k))
  have hTU : ⋃ k, T k = S := by
    rw [← inter_iUnion, iUnion_disjointed, inter_eq_left]
    refine hcov.trans ?_
    rw [biUnion_range]
  rw [← hTU, lintegral_iUnion hTm hTd]
  -- one part
  let A : ℕ → Set M := fun k => (e ∘ ι) '' T k
  let g : ℕ → M → ℝ≥0∞ := fun k => (A k).indicator (φ ∘ Function.invFunOn (e ∘ ι) (T k))
  have hAm : ∀ k, MeasurableSet (A k) := fun k =>
    (hTm k).image_of_continuousOn_injOn hψ.continuousOn (hTi k)
  have h2 : ∀ k, ∫⁻ w in T k, ENNReal.ofReal (jacobianAt (𝓡 n) e (ι w)) * φ w =
      ∫⁻ x, g k x ∂vol n M := fun k => by
    rw [lintegral_indicator (hAm k), vol_eq_riemannianVolume,
      lintegral_image_jacobianAt h.contMDiff (hTm k) (hTi k)]
    refine setLIntegral_congr_fun (hTm k) fun w hw => ?_
    rw [Function.comp_apply, show e (ι w) = (e ∘ ι) w from rfl,
      (hTi k).leftInvOn_invFunOn hw]
  simp only [h2]
  rw [tsum_eq_iSup_sum]
  refine iSup_le fun F => (finset_sum_lintegral_le _ F g).trans ?_
  rw [← lintegral_one]
  refine lintegral_mono fun x => ?_
  -- the preimages of `x` in the parts are different
  have h3 : ∀ k, x ∈ A k → Function.invFunOn (e ∘ ι) (T k) x ∈ T k ∧
      e (ι (Function.invFunOn (e ∘ ι) (T k) x)) = x := fun k hk =>
    ⟨Function.invFunOn_mem hk, Function.invFunOn_eq hk⟩
  have h4 : InjOn (fun k => Function.invFunOn (e ∘ ι) (T k) x) (F.filter fun k => x ∈ A k) := by
    intro i hi j hj hij
    by_contra hne'
    have h5 := (h3 i (Finset.mem_filter.1 hi).2).1
    have h6 := (h3 j (Finset.mem_filter.1 hj).2).1
    beta_reduce at hij
    rw [hij] at h5
    exact (hTd hne').notMem_of_mem_left h5 h6
  calc ∑ k ∈ F, g k x = ∑ k ∈ F with x ∈ A k, φ (Function.invFunOn (e ∘ ι) (T k) x) := by
        rw [Finset.sum_filter]
        rfl
    _ = ∑ w ∈ (F.filter fun k => x ∈ A k).image fun k => Function.invFunOn (e ∘ ι) (T k) x,
        φ w := (Finset.sum_image h4).symm
    _ ≤ 1 := by
      refine hφ x _ fun w hw => ?_
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hw
      have h5 := h3 k (Finset.mem_filter.1 hk).2
      exact ⟨inter_subset_left h5.1, h5.2⟩

/-- **Two preimages near each other** (Blichfeldt): if the weight `1 - |w|²/b²` on the ball of
radius `b` has a larger integral than the volume, there are two different vectors `w₁`, `w₂` with
the same image `x`. In each image under maps `ρ x` that preserve the norms of the preimages of `x`,
for example the identity, the distance of some two such vectors is less than `√2 b`. -/
theorem IsGaussMap.exists_norm_sub_lt (h : IsGaussMap n e R) {b : ℝ} (hb : 0 < b) (hbR : b ≤ R)
    {V : M → Type*} [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
    (ρ : ∀ x, TangentSpace (𝓡 n) p → V x) (hρ : ∀ w, ‖ρ (e w) w‖ = ‖w‖)
    (hV : vol n M univ < ∫⁻ w in ball (0 : EuclideanSpace ℝ (Fin n)) b,
      ENNReal.ofReal (jacobianAt (𝓡 n) e (ι w)) * ENNReal.ofReal (1 - ‖w‖ ^ 2 / b ^ 2)) :
    ∃ (x : M) (w₁ w₂ : TangentSpace (𝓡 n) p), w₁ ≠ w₂ ∧ e w₁ = x ∧ e w₂ = x ∧ ‖w₁‖ < b ∧
      ‖w₂‖ < b ∧ ‖ρ x w₂ - ρ x w₁‖ ^ 2 < 2 * b ^ 2 := by
  by_contra hcon
  push Not at hcon
  refine hV.not_ge (h.setLIntegral_jacobianAt_le ι measurableSet_ball
    (fun w hw => (mem_ball_zero_iff.1 hw).trans_le hbR) fun x s hs => ?_)
  have h1 : ∀ w ∈ s, 0 ≤ 1 - ‖w‖ ^ 2 / b ^ 2 := fun w hw => by
    have h2 := mem_ball_zero_iff.1 (hs w hw).1
    rw [sub_nonneg, div_le_one (by positivity)]
    gcongr
  have h2 : ∀ w ∈ s, 1 - ‖w‖ ^ 2 / b ^ 2 = 1 - ‖ρ x (ι w)‖ ^ 2 / b ^ 2 := fun w hw => by
    rw [← (hs w hw).2, hρ, ι.norm_map]
  rw [← ENNReal.ofReal_sum_of_nonneg h1, ENNReal.ofReal_le_one, Finset.sum_congr rfl h2]
  refine sum_one_sub_norm_sq_div_le_one s (fun w => ρ x (ι w)) hb fun v hv w hw hvw => ?_
  exact hcon x (ι w) (ι v) (fun h4 => hvw (ι.injective h4).symm) (hs w hw).2 (hs v hv).2
    (by simpa using mem_ball_zero_iff.1 (hs w hw).1)
    (by simpa using mem_ball_zero_iff.1 (hs v hv).1)

end
