/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Forms.Weak
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Test functions of product type for the weak exterior derivative

## Main results

* `HasWeakExtDeriv.of_approximate_identity`: the equation of the weak exterior derivative can be
  tested with the translates of the kernels of an approximate identity.
* `HasWeakExtDeriv.of_prod`: on a product `O × B` it can be tested with the products `χ(s) φ(t)` of
  test functions on `O` and on `B`.
-/

open MeasureTheory Set Filter Metric Function
open ContinuousAlternatingMap (oneWedge oneWedgeL oneWedgeL_apply)
open scoped Topology ENNReal Convolution

local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ} {U : Set E}
  {μ : Measure E}

omit [BorelSpace E] [NormedSpace ℝ F] in
/-- A locally integrable function of the first variable is locally integrable on the product. -/
theorem MeasureTheory.LocallyIntegrableOn.comp_fst_univ [IsLocallyFiniteMeasure μ] {f : E → F}
    (hf : LocallyIntegrableOn f U μ) :
    LocallyIntegrableOn (fun p : E × E => f p.1) (U ×ˢ univ) (μ.prod μ) := by
  rintro ⟨z, t⟩ ⟨hz, -⟩
  obtain ⟨s, hs, hi⟩ := hf z hz
  obtain ⟨S, hS, hS'⟩ := μ.finiteAt_nhds t
  refine ⟨s ×ˢ S, ?_, ?_⟩
  · rw [nhdsWithin_prod_eq, nhdsWithin_univ]
    exact prod_mem_prod hs hS
  · have : IsFiniteMeasure (μ.restrict S) := ⟨by simpa using hS'⟩
    rw [IntegrableOn, ← Measure.prod_restrict]
    exact Integrable.comp_fst hi _

namespace HasWeakExtDeriv

variable [μ.IsAddHaarMeasure] {ω : E → E [⋀^Fin n]→L[ℝ] F} {η : E → E [⋀^Fin (n + 1)]→L[ℝ] F}

omit [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
/-- The products in the next proof are integrable. -/
private theorem integrable_prod_bilin [FiniteDimensional ℝ E] [IsLocallyFiniteMeasure μ]
    {G H W : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H]
    [NormedSpace ℝ H] [NormedAddCommGroup W] [NormedSpace ℝ W] (B : G →L[ℝ] H →L[ℝ] W)
    {g : E × E → G} {f : E → H} (hf : LocallyIntegrableOn f U μ) (hg : Continuous g)
    {K S : Set E} (hK : IsCompact K) (hKU : K ⊆ U) (hS : IsCompact S)
    (h0 : ∀ p, g p ≠ 0 → p.1 ∈ K ∧ p.2 ∈ S) :
    Integrable (fun p : E × E => B (g p) (f p.1)) (μ.prod μ) := by
  have h1 : tsupport g ⊆ K ×ˢ S :=
    closure_minimal (fun p hp => h0 p hp) (hK.prod hS).isClosed
  exact hf.comp_fst_univ.integrable_bilin B hg ((hK.prod hS).of_isClosed_subset
    (isClosed_tsupport g) h1) (h1.trans (prod_mono hKU (subset_univ _)))

/-- The convolution of a test function with a kernel satisfies the equation of the weak derivative,
if the translates of the kernel do. -/
private theorem integral_convolution [CompleteSpace F] (hω : LocallyIntegrableOn ω U μ)
    (hη : LocallyIntegrableOn η U μ)
    {κ ψ : E → ℝ} (hκ : ContDiff ℝ ∞ κ) (hκc : HasCompactSupport κ) (hψ : Continuous ψ)
    (hψc : HasCompactSupport ψ) {K : Set E} (hK : IsCompact K) (hKU : K ⊆ U)
    (hs : ∀ z t, t ∈ tsupport ψ → z - t ∈ tsupport κ → z ∈ K)
    (h : ∀ t, IsTestFunction U (fun z => κ (z - t)) → ∫ z, κ (z - t) • η z ∂μ =
      -∫ z, oneWedge (fderiv ℝ (fun z => κ (z - t)) z) (ω z) ∂μ) :
    ∫ z, (∫ t, κ (z - t) • ψ t ∂μ) • η z ∂μ =
      -∫ z, oneWedge (∫ t, ψ t • fderiv ℝ κ (z - t) ∂μ) (ω z) ∂μ := by
  have hd : Continuous (fderiv ℝ κ) := hκ.continuous_fderiv (by simp)
  have hsub : Continuous fun p : E × E => p.1 - p.2 := continuous_fst.sub continuous_snd
  have h1 (p : E × E) (hp : κ (p.1 - p.2) * ψ p.2 ≠ 0) : p.1 ∈ K ∧ p.2 ∈ tsupport ψ := by
    have h3 := subset_tsupport ψ (right_ne_zero_of_mul hp)
    exact ⟨hs _ _ h3 (subset_tsupport κ (left_ne_zero_of_mul hp)), h3⟩
  have h2 (p : E × E) (hp : ψ p.2 • fderiv ℝ κ (p.1 - p.2) ≠ 0) :
      p.1 ∈ K ∧ p.2 ∈ tsupport ψ := by
    have h3 := subset_tsupport ψ (smul_ne_zero_iff.1 hp).1
    exact ⟨hs _ _ h3 (tsupport_fderiv_subset ℝ (subset_tsupport _ (smul_ne_zero_iff.1 hp).2)), h3⟩
  have i1 := integrable_prod_bilin (ContinuousLinearMap.lsmul ℝ ℝ) hη
    (g := fun p : E × E => κ (p.1 - p.2) * ψ p.2)
    ((hκ.continuous.comp hsub).mul (hψ.comp continuous_snd)) hK hKU hψc h1
  have i2 := integrable_prod_bilin (oneWedgeL E F n) hω
    (g := fun p : E × E => ψ p.2 • fderiv ℝ κ (p.1 - p.2))
    ((hψ.comp continuous_snd).smul (hd.comp hsub)) hK hKU hψc h2
  have e1 (z : E) : (∫ t, κ (z - t) • ψ t ∂μ) • η z = ∫ t, (κ (z - t) * ψ t) • η z ∂μ :=
    (integral_smul_const _ _).symm
  have e2 (z : E) : oneWedge (∫ t, ψ t • fderiv ℝ κ (z - t) ∂μ) (ω z) =
      ∫ t, oneWedge (ψ t • fderiv ℝ κ (z - t)) (ω z) ∂μ := by
    have hi : Integrable (fun t => ψ t • fderiv ℝ κ (z - t)) μ :=
      (hψ.smul (hd.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
        hψc.smul_right
    exact (((oneWedgeL E F n).flip (ω z)).integral_comp_comm hi).symm
  simp only [e1, e2]
  refine (integral_integral_swap i1).trans
    (Eq.trans ?_ (congrArg Neg.neg (integral_integral_swap i2)).symm)
  rw [← integral_neg]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  have e3 : ∫ z, (κ (z - t) * ψ t) • η z ∂μ = ψ t • ∫ z, κ (z - t) • η z ∂μ := by
    rw [← integral_smul]
    exact integral_congr_ae (ae_of_all _ fun z => by simp only [mul_comm _ (ψ t), mul_smul])
  have e4 : ∫ z, oneWedge (ψ t • fderiv ℝ κ (z - t)) (ω z) ∂μ =
      ψ t • ∫ z, oneWedge (fderiv ℝ (fun z => κ (z - t)) z) (ω z) ∂μ := by
    rw [← integral_smul]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp only [ContinuousAlternatingMap.smul_oneWedge, fderiv_comp_sub]
  change ∫ z, (κ (z - t) * ψ t) • η z ∂μ = -∫ z, oneWedge (ψ t • fderiv ℝ κ (z - t)) (ω z) ∂μ
  rw [e3, e4]
  by_cases ht : t ∈ tsupport ψ
  · rw [h t ⟨hκ.comp (contDiff_id.sub contDiff_const),
      hκc.comp_homeomorph (Homeomorph.subRight t), fun z hz => hKU (hs z t ht ?_)⟩, smul_neg]
    exact (tsupport_comp_subset_preimage κ (Homeomorph.subRight t).continuous) hz
  · rw [image_eq_zero_of_notMem_tsupport ht, zero_smul, zero_smul, neg_zero]

/-- The convolutions of a continuous function `φ` with compact support in `U` with the kernels
converge to `φ`, also after integration against a locally integrable function on `U`. -/
private theorem tendsto_integral_kernel {G H W : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [CompleteSpace G] [NormedAddCommGroup H] [NormedSpace ℝ H] [NormedAddCommGroup W]
    [NormedSpace ℝ W] (T : G →L[ℝ] H →L[ℝ] W) (hU : IsOpen U) {f : E → H}
    (hf : LocallyIntegrableOn f U μ) {κ : ℕ → E → ℝ} (hκ : ∀ i, Continuous (κ i))
    (hκc : ∀ i, HasCompactSupport (κ i)) (h0 : ∀ i z, 0 ≤ κ i z) (h1 : ∀ i, ∫ z, κ i z ∂μ = 1)
    (hs : Tendsto (fun i => support (κ i)) atTop (𝓝 0).smallSets) {φ : E → G} (hφ : Continuous φ)
    (hφc : HasCompactSupport φ) (hφU : tsupport φ ⊆ U) :
    Tendsto (fun i => ∫ z, T (∫ t, κ i t • φ (z - t) ∂μ) (f z) ∂μ) atTop
      (𝓝 (∫ z, T (φ z) (f z) ∂μ)) := by
  obtain ⟨δ, hδ, hδU⟩ := hφc.isCompact.exists_cthickening_subset_open hU hφU
  set K := cthickening δ (tsupport φ) with hKdef
  have hK : IsCompact K := hφc.isCompact.cthickening
  obtain ⟨C, hC⟩ := hφ.bounded_above_of_compact_support hφc
  have hint (i : ℕ) : Integrable (κ i) μ := (hκ i).integrable_of_hasCompactSupport (hκc i)
  have hbound (i : ℕ) (z : E) : ‖∫ t, κ i t • φ (z - t) ∂μ‖ ≤ C := by
    refine (norm_integral_le_of_norm_le ((hint i).mul_const C) (ae_of_all _ fun t => ?_)).trans_eq
      (by rw [integral_mul_const, h1, one_mul])
    rw [norm_smul, Real.norm_of_nonneg (h0 i t)]
    exact mul_le_mul_of_nonneg_left (hC _) (h0 i t)
  have hzero : ∀ᶠ i in atTop, ∀ z ∉ K, ∫ t, κ i t • φ (z - t) ∂μ = 0 := by
    filter_upwards [tendsto_smallSets_iff.1 hs _ (closedBall_mem_nhds 0 hδ)] with i hi z hz
    refine integral_eq_zero_of_ae (ae_of_all _ fun t => ?_)
    by_contra hne
    obtain ⟨h2, h3⟩ := smul_ne_zero_iff.1 hne
    refine hz (mem_cthickening_of_dist_le _ _ _ _ (subset_tsupport _ h3) ?_)
    simpa [dist_eq_norm] using hi h2
  have hlim (z : E) : Tendsto (fun i => ∫ t, κ i t • φ (z - t) ∂μ) atTop (𝓝 (φ z)) :=
    convolution_tendsto_right (φ := κ) (g := fun _ => φ) (k := fun _ => z) (μ := μ)
      (Eventually.of_forall h0) (Eventually.of_forall h1) hs
      (Eventually.of_forall fun _ => hφ.aestronglyMeasurable)
      ((hφ.tendsto z).comp tendsto_snd) tendsto_const_nhds
  have hcont (i : ℕ) : Continuous fun z => ∫ t, κ i t • φ (z - t) ∂μ :=
    (hκc i).continuous_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ) (hκ i)
      hφ.locallyIntegrable
  have hfK : IntegrableOn f K μ := hf.integrableOn_compact_subset hδU hK
  have hE {g : E → G} (hg : ∀ z ∉ K, g z = 0) : ∫ z, T (g z) (f z) ∂μ =
      ∫ z in K, T (g z) (f z) ∂μ :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => by simp [hg z hz]).symm
  rw [hE fun z hz => image_eq_zero_of_notMem_tsupport fun h =>
    hz (self_subset_cthickening _ h)]
  refine Tendsto.congr' (hzero.mono fun i hi => (hE hi).symm) ?_
  refine tendsto_integral_of_dominated_convergence (fun z => ‖T‖ * C * ‖f z‖) (fun i => ?_)
    (hfK.norm.const_mul _) (fun i => ae_of_all _ fun z => ?_) (ae_of_all _ fun z => ?_)
  · exact T.aestronglyMeasurable_comp₂ (hcont i).aestronglyMeasurable hfK.aestronglyMeasurable
  · exact (T.le_opNorm₂ _ _).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hbound i z) (norm_nonneg T)) (norm_nonneg _))
  · exact ((T.flip (f z)).continuous.tendsto _).comp (hlim z)

/-- **The equation of the weak exterior derivative can be tested with an approximate identity**:
with the translates of smooth kernels `κ i ≥ 0` of integral 1 with compact supports that shrink to
the origin. -/
theorem of_approximate_identity [CompleteSpace F] (hU : IsOpen U) (hω : LocallyIntegrableOn ω U μ)
    (hη : LocallyIntegrableOn η U μ) {κ : ℕ → E → ℝ} (hκ : ∀ i, ContDiff ℝ ∞ (κ i))
    (hκc : ∀ i, HasCompactSupport (κ i)) (h0 : ∀ i z, 0 ≤ κ i z) (h1 : ∀ i, ∫ z, κ i z ∂μ = 1)
    (hs : Tendsto (fun i => support (κ i)) atTop (𝓝 0).smallSets)
    (h : ∀ i t, IsTestFunction U (fun z => κ i (z - t)) → ∫ z, κ i (z - t) • η z ∂μ =
      -∫ z, oneWedge (fderiv ℝ (fun z => κ i (z - t)) z) (ω z) ∂μ) :
    HasWeakExtDeriv U ω η μ := by
  refine ⟨hU, hω, hη, fun ψ hψ => ?_⟩
  have hψ1 : ContDiff ℝ 1 ψ := hψ.contDiff.of_le (by simp)
  have hκ1 (i : ℕ) : ContDiff ℝ 1 (κ i) := (hκ i).of_le (by simp)
  have hψc := hψ.contDiff.continuous
  have hdψ : Continuous (fderiv ℝ ψ) := hψ.contDiff.continuous_fderiv (by simp)
  obtain ⟨δ, hδ, hδU⟩ := hψ.hasCompactSupport.isCompact.exists_cthickening_subset_open hU
    hψ.tsupport_subset
  have hf (i : ℕ) (z : E) : ∫ t, κ i (z - t) • ψ t ∂μ = ∫ t, κ i t • ψ (z - t) ∂μ :=
    (convolution_lsmul_swap (μ := μ) (f := κ i) (g := ψ) (x := z)).symm
  have hg (i : ℕ) (z : E) : ∫ t, ψ t • fderiv ℝ (κ i) (z - t) ∂μ =
      ∫ t, κ i t • fderiv ℝ ψ (z - t) ∂μ := by
    have h2 := (hκc i).hasFDerivAt_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ) (hκ1 i)
      (hψc.locallyIntegrable (μ := μ)) z
    have h3 := hψ.hasCompactSupport.hasFDerivAt_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ)
      ((hκ i).continuous.locallyIntegrable (μ := μ)) hψ1 z
    refine Eq.trans ?_ ((h2.unique h3).trans ?_)
    · rw [convolution_eq_swap]
      refine integral_congr_ae (ae_of_all _ fun t => ?_)
      ext v
      simp [mul_comm]
    · refine integral_congr_ae (ae_of_all _ fun t => ?_)
      ext v
      simp
  have l1 := tendsto_integral_kernel (ContinuousLinearMap.lsmul ℝ ℝ) hU hη
    (fun i => (hκ i).continuous) hκc h0 h1 hs hψc hψ.hasCompactSupport hψ.tsupport_subset
  have l2 := tendsto_integral_kernel (oneWedgeL E F n) hU hω
    (fun i => (hκ i).continuous) hκc h0 h1 hs hdψ (hψ.hasCompactSupport.fderiv ℝ)
    ((tsupport_fderiv_subset ℝ).trans hψ.tsupport_subset)
  refine tendsto_nhds_unique (l1.congr' ?_) l2.neg
  filter_upwards [tendsto_smallSets_iff.1 hs _ (closedBall_mem_nhds 0 hδ)] with i hi
  have h2 := integral_convolution hω hη (hκ i) (hκc i) hψc hψ.hasCompactSupport
    hψ.hasCompactSupport.isCompact.cthickening hδU (fun z t ht hz =>
      mem_cthickening_of_dist_le _ _ _ _ ht (by
        simpa [dist_eq_norm] using closure_minimal hi isClosed_closedBall hz)) (h i)
  simp only [hf, hg] at h2
  exact h2

/-- **Products of test functions are enough** for the weak exterior derivative on a product. -/
theorem of_prod {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    [MeasurableSpace E'] [BorelSpace E'] [CompleteSpace F] {O : Set E'} {B : Set E}
    (hO : IsOpen O) (hB : IsOpen B) {lam : Measure (E' × E)} [lam.IsAddHaarMeasure]
    {ω : E' × E → (E' × E) [⋀^Fin n]→L[ℝ] F} {η : E' × E → (E' × E) [⋀^Fin (n + 1)]→L[ℝ] F}
    (hω : LocallyIntegrableOn ω (O ×ˢ B) lam) (hη : LocallyIntegrableOn η (O ×ˢ B) lam)
    (h : ∀ (χ : E' → ℝ) (φ : E → ℝ), IsTestFunction O χ → IsTestFunction B φ →
      ∫ z, (χ z.1 * φ z.2) • η z ∂lam =
        -∫ z, oneWedge (fderiv ℝ (fun z : E' × E => χ z.1 * φ z.2) z) (ω z) ∂lam) :
    HasWeakExtDeriv (O ×ˢ B) ω η lam := by
  have hδ (i : ℕ) : (0 : ℝ) < 1 / (i + 1) := Nat.one_div_pos_of_nat
  let β (i : ℕ) : ContDiffBump (0 : E') := ⟨1 / (i + 1) / 2, 1 / (i + 1), half_pos (hδ i),
    half_lt_self (hδ i)⟩
  let γ (i : ℕ) : ContDiffBump (0 : E) := ⟨1 / (i + 1) / 2, 1 / (i + 1), half_pos (hδ i),
    half_lt_self (hδ i)⟩
  let κ (i : ℕ) (z : E' × E) : ℝ := β i z.1 * γ i z.2
  have hκ (i : ℕ) : ContDiff ℝ ∞ (κ i) :=
    ((β i).contDiff.comp contDiff_fst).mul ((γ i).contDiff.comp contDiff_snd)
  have hprod (χ : E' → ℝ) (φ : E → ℝ) :
      support (fun z : E' × E => χ z.1 * φ z.2) = support χ ×ˢ support φ := by
    ext z
    simp
  have hsupp (i : ℕ) : support (κ i) = ball (0 : E' × E) (1 / (i + 1)) := by
    rw [hprod, (β i).support_eq, (γ i).support_eq, ball_prod_same]
    rfl
  have hκc (i : ℕ) : HasCompactSupport (κ i) :=
    (isCompact_closedBall (0 : E' × E) (1 / (i + 1))).of_isClosed_subset (isClosed_tsupport _)
      (closure_minimal ((hsupp i).trans_subset ball_subset_closedBall) isClosed_closedBall)
  have h0 (i : ℕ) (z : E' × E) : 0 ≤ κ i z := mul_nonneg (β i).nonneg (γ i).nonneg
  let c (i : ℕ) : ℝ := ∫ z, κ i z ∂lam
  have hc (i : ℕ) : 0 < c i := by
    refine (hκ i).continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero (hκc i) (h0 i)
      (x := 0) ?_
    have h2 : (0 : E' × E) ∈ support (κ i) := by
      rw [hsupp]
      exact mem_ball_self (hδ i)
    exact h2
  refine of_approximate_identity (κ := fun i z => (c i)⁻¹ * κ i z) (hO.prod hB) hω hη
    (fun i => contDiff_const.mul (hκ i)) (fun i => (hκc i).mul_left)
    (fun i z => mul_nonneg (inv_nonneg.2 (hc i).le) (h0 i z)) (fun i => ?_) ?_ fun i t ht => ?_
  · rw [integral_const_mul]
    exact inv_mul_cancel₀ (hc i).ne'
  · rw [tendsto_smallSets_iff]
    intro s hs
    obtain ⟨ε, hε, hεs⟩ := Metric.mem_nhds_iff.1 hs
    filter_upwards [(tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually_lt_const hε]
      with i hi
    refine ((support_mul_subset_right _ _).trans ((hsupp i).trans_subset ?_)).trans hεs
    exact ball_subset_ball hi.le
  · let χ (s : E') : ℝ := (c i)⁻¹ * β i (s - t.1)
    let φ (x : E) : ℝ := γ i (x - t.2)
    have h2 : (fun z : E' × E => (c i)⁻¹ * κ i (z - t)) = fun z => χ z.1 * φ z.2 := by
      funext z
      simp only [χ, φ, κ, Prod.fst_sub, Prod.snd_sub, mul_assoc]
    have h3 : tsupport (fun z : E' × E => χ z.1 * φ z.2) = tsupport χ ×ˢ tsupport φ := by
      rw [tsupport, hprod, closure_prod_eq]
      rfl
    have h4 := h2 ▸ ht.tsupport_subset
    rw [h3] at h4
    have h5 : t.1 ∈ tsupport χ := subset_tsupport _ <| mul_ne_zero (inv_ne_zero (hc i).ne') <| by
      rw [sub_self, ← mem_support, (β i).support_eq]
      exact mem_ball_self (β i).rOut_pos
    have h6 : t.2 ∈ tsupport φ := subset_tsupport _ <| by
      change t.2 - t.2 ∈ support (γ i)
      rw [sub_self, (γ i).support_eq]
      exact mem_ball_self (γ i).rOut_pos
    have hχ : IsTestFunction O χ :=
      ⟨contDiff_const.mul ((β i).contDiff.comp (contDiff_id.sub contDiff_const)),
        ((β i).hasCompactSupport.comp_homeomorph (Homeomorph.subRight t.1)).mul_left,
        fun s hs => (h4 (mk_mem_prod hs h6)).1⟩
    have hφ : IsTestFunction B φ :=
      ⟨(γ i).contDiff.comp (contDiff_id.sub contDiff_const),
        (γ i).hasCompactSupport.comp_homeomorph (Homeomorph.subRight t.2),
        fun s hs => (h4 (mk_mem_prod h5 hs)).2⟩
    have h7 := h χ φ hχ hφ
    rw [← h2] at h7
    refine Eq.trans (integral_congr_ae (ae_of_all _ fun z => ?_)) h7
    exact congrArg (· • η z) (congrFun h2 z)

end HasWeakExtDeriv
