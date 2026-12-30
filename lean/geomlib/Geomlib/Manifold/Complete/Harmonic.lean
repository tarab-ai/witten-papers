/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Manifold.Complete.Gaffney
import Geomlib.Manifold.L2.Comparison

/-!
# Harmonic forms in `L²` on a complete manifold

On a complete manifold a form `ω` in `L²(μ)` with `d δ ω + δ d ω = 0` is closed and coclosed:
`d ω = 0` and `δ ω = 0`. The derivatives are weak derivatives, and `d ω` and `δ ω` need not be in
`L²(μ)`, only locally. As in the rest of this directory completeness enters through
`HasSmallCutoffs I M`.

The proof is the usual one: test the equation with `χ² ω` for cut-off functions `χ` with small
derivative.

## Main statements

* `MHasWeakExtDeriv.ae_eq_zero_of_mhasWeakCodiff_zero`: `δ d ω = 0` implies `d ω = 0`.
* `MHasWeakExtDeriv.ae_eq_zero_of_forall_integral_add`: the theorem for weakly harmonic forms.
* `MHasWeakExtDeriv.closed_and_coclosed_of_harmonic`: the theorem for `d δ ω + δ d ω = 0`.
* `MHasWeakFDeriv.exists_ae_eq_const_of_harmonic`: a harmonic function in `L²` on a complete and
  connected manifold is constant.
* `MHasWeakFDeriv.ae_eq_zero_of_harmonic`: it is zero if the manifold has infinite volume.
-/

open Set Filter MeasureTheory Module Bundle
open ContinuousAlternatingMap (oneWedge oneWedge_smul)
open scoped Manifold Topology ENNReal

local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {n : ℕ}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)] [IsManifold I ∞ M] [BoundarylessManifold I M]
  [SecondCountableTopology M] [T2Space M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)] {μ : Measure M}

/-! ### Two lemmas -/

/-- The pointwise estimate: `⟨2 χ β + χ² α, α⟩ ≥ χ² |α|² / 2 - 2 |β|²`. -/
private theorem half_sq_sub_le_formInner {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {m : ℕ} (α β : V [⋀^Fin m]→L[ℝ] F) (c : ℝ) {r : ℝ}
    (hβ : formNorm β ≤ r) :
    c ^ 2 * formNorm α ^ 2 / 2 - 2 * r ^ 2 ≤ formInner ℝ (c • β + c • (β + c • α)) α := by
  have h1 : formInner ℝ (c • β + c • (β + c • α)) α =
      2 * c * formInner ℝ β α + c ^ 2 * formNorm α ^ 2 := by
    have h2 : formInner ℝ α α = formNorm α ^ 2 := formInner_self α
    simp only [formInner_add_left, formInner_smul_left, h2, conj_trivial]
    ring
  have h3 : |formInner ℝ β α| ≤ formNorm β * formNorm α :=
    norm_formInner_le (𝕜 := ℝ) β α
  have h4 : |c * formInner ℝ β α| ≤ r * (|c| * formNorm α) := by
    rw [abs_mul]
    calc |c| * |formInner ℝ β α| ≤ |c| * (r * formNorm α) := by
          gcongr
          exact h3.trans (mul_le_mul_of_nonneg_right hβ (formNorm_nonneg _))
      _ = _ := by ring
  have h5 : c ^ 2 * formNorm α ^ 2 = (|c| * formNorm α) ^ 2 := by rw [mul_pow, sq_abs]
  have h6 := neg_le_of_abs_le h4
  rw [h1, h5]
  nlinarith [sq_nonneg (|c| * formNorm α - 2 * r)]

omit [MeasurableSpace E] [BorelSpace E]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)] in
/-- A function `g ≥ 0`, integrable on compact sets, is zero if `∫ χ² g ≤ C ε²` for all cut-off
functions `χ` whose derivative is at most `ε`. -/
private theorem ae_eq_zero_of_forall_isCutoff (h : HasSmallCutoffs I M) {g : M → ℝ}
    (hg0 : ∀ x, 0 ≤ g x) (hg : ∀ K : Set M, IsCompact K → IntegrableOn g K μ) {C : ℝ}
    (hC : ∀ (K : Set M) (ε : ℝ) (χ : M → ℝ), 0 < ε → IsCutoff I K ε χ →
      ∫ x, χ x ^ 2 * g x ∂μ ≤ C * ε ^ 2) : ∀ᵐ x ∂μ, g x = 0 := by
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  have : SigmaCompactSpace M := inferInstance
  have key : ∀ K : Set M, IsCompact K → ∀ᵐ x ∂μ, x ∈ K → g x = 0 := by
    intro K hK
    have h1 : ∀ ε : ℝ, 0 < ε → ∫ x in K, g x ∂μ ≤ C * ε ^ 2 := by
      intro ε hε
      obtain ⟨χ, hχ⟩ := h K hK ε hε
      refine le_trans ?_ (hC K ε χ hε hχ)
      have hc : Continuous χ := continuousOn_univ.1 hχ.mlocallyLipschitzOn.continuousOn
      have h2 : Integrable (fun x => χ x ^ 2 * g x) μ := by
        refine IntegrableOn.integrable_of_forall_notMem_eq_zero (s := tsupport χ) ?_ fun x hx => ?_
        · refine (hg _ hχ.hasCompactSupport).bdd_mul (c := 1) (hc.pow 2).aestronglyMeasurable
            (Eventually.of_forall fun x => ?_)
          rw [norm_pow]
          exact pow_le_one₀ (norm_nonneg _) (hχ.norm_le_one x)
        · rw [image_eq_zero_of_notMem_tsupport hx]
          simp
      calc ∫ x in K, g x ∂μ = ∫ x in K, χ x ^ 2 * g x ∂μ :=
            setIntegral_congr_fun hK.measurableSet fun x hx => by simp [hχ.eq_one x hx]
        _ ≤ ∫ x, χ x ^ 2 * g x ∂μ := setIntegral_le_integral h2
            (Eventually.of_forall fun x => mul_nonneg (sq_nonneg _) (hg0 x))
    have h3 : ∫ x in K, g x ∂μ ≤ 0 := by
      have h4 : Tendsto (fun ε : ℝ => C * ε ^ 2) (𝓝[>] 0) (𝓝 0) := by
        have : Tendsto (fun ε : ℝ => C * ε ^ 2) (𝓝 0) (𝓝 (C * 0 ^ 2)) :=
          (continuous_const.mul (continuous_pow 2)).tendsto 0
        simpa using this.mono_left nhdsWithin_le_nhds
      exact ge_of_tendsto h4 (eventually_mem_nhdsWithin.mono fun ε hε => h1 ε hε)
    have h5 := (setIntegral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall hg0) (hg K hK)).1
      (le_antisymm h3 (integral_nonneg hg0))
    exact (ae_restrict_iff' hK.measurableSet).1 h5
  filter_upwards [ae_all_iff.2 fun k => key (compactCovering M k) (isCompact_compactCovering M k)]
    with x hx
  obtain ⟨k, hk⟩ := exists_mem_compactCovering x
  exact hx k hk

omit [MeasurableSpace E] [BorelSpace E] in
/-- The estimate for the test form `χ² ω`. Here `α` is `d ω` or `δ ω`, and `β` is `dχ ∧ ω` or
`-ι_{∇χ} ω`. -/
private theorem cutoff_estimate {m : ℕ} {ω : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F}
    {α β : ∀ x : M, TangentSpace I x [⋀^Fin m]→L[ℝ] F} (hω : MemLpForm I ω 2 μ)
    (hα : LocMemLpFormOn I α 2 μ univ) (hβ : MemLpForm I β 2 μ) {K : Set M} {ε : ℝ} {χ : M → ℝ}
    (hχ : IsCutoff I K ε χ) (hle : ∀ x, formNorm (β x) ≤ ε * formNorm (ω x)) :
    MemLpForm I (fun x => χ x • β x + χ x • (β x + χ x • α x)) 2 μ ∧
      Integrable (fun x => χ x ^ 2 * formNorm (α x) ^ 2) μ ∧
      (∫ x, χ x ^ 2 * formNorm (α x) ^ 2 ∂μ) / 2 - 2 * ε ^ 2 * ∫ x, formNorm (ω x) ^ 2 ∂μ ≤
        ∫ x, formInner ℝ (χ x • β x + χ x • (β x + χ x • α x)) (α x) ∂μ := by
  have hc := hχ.mlocallyLipschitzOn.continuousOn
  have hβ' := hβ.locMemLpFormOn univ
  have h0 : ∀ x ∉ tsupport χ, χ x = 0 := fun x hx => image_eq_zero_of_notMem_tsupport hx
  have h1 : MemLpForm I (fun x => χ x • β x + χ x • (β x + χ x • α x)) 2 μ :=
    ((hβ'.smul hc).add ((hβ'.add (hα.smul hc)).smul hc)).memLpForm hχ.hasCompactSupport
      (subset_univ _) (Eventually.of_forall fun x hx => by simp only [h0 x hx, zero_smul, add_zero])
  have h2 : MemLpForm I (fun x => χ x • α x) 2 μ :=
    (hα.smul hc).memLpForm hχ.hasCompactSupport (subset_univ _)
      (Eventually.of_forall fun x hx => by simp only [h0 x hx, zero_smul])
  have h3 : Integrable (fun x => χ x ^ 2 * formNorm (α x) ^ 2) μ := by
    refine h2.memLp_formNorm.integrable_sq.congr (Eventually.of_forall fun x => ?_)
    simp only [formNorm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  have h4 := hω.memLp_formNorm.integrable_sq
  refine ⟨h1, h3, ?_⟩
  have h5 : Integrable (fun x => formInner ℝ (χ x • β x + χ x • (β x + χ x • α x)) (α x)) μ :=
    hα.integrable_formInner ℝ h1 hχ.hasCompactSupport (subset_univ _)
      (Eventually.of_forall fun x hx => by simp only [h0 x hx, zero_smul, add_zero])
  rw [← integral_div, ← integral_const_mul, ← integral_sub (h3.div_const 2) (h4.const_mul _)]
  refine integral_mono ((h3.div_const 2).sub (h4.const_mul _)) h5 fun x => ?_
  refine le_trans (le_of_eq ?_) (half_sq_sub_le_formInner (α x) (β x) (χ x) (hle x))
  ring

/-! ### Forms with `δ d ω = 0` -/

variable {ω : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F}
  {η : ∀ x : M, TangentSpace I x [⋀^Fin (n + 1)]→L[ℝ] F}

/-- Let `ω` be in `L²(μ)` with a weak exterior derivative `η` that is locally in `L²`, on a manifold
with small cut-offs. If `∫ ⟨dα, η⟩ dμ = 0` for all `α` in `L²(μ)` with compact support and with `dα`
in `L²(μ)`, then `η = 0`. -/
theorem MHasWeakExtDeriv.ae_eq_zero_of_forall_integral (h : HasSmallCutoffs I M)
    (hd : MHasWeakExtDeriv I univ ω η) (hω : MemLpForm I ω 2 μ) (hη : LocMemLpFormOn I η 2 μ univ)
    (h0 : ∀ α β, MHasWeakExtDeriv I univ α β → HasCompactFormSupport α → MemLpForm I α 2 μ →
      MemLpForm I β 2 μ → ∫ x, formInner ℝ (β x) (η x) ∂μ = 0) : ∀ᵐ x ∂μ, η x = 0 := by
  have h1 := ae_eq_zero_of_forall_isCutoff h (μ := μ) (g := fun x => formNorm (η x) ^ 2)
    (C := 4 * ∫ x, formNorm (ω x) ^ 2 ∂μ) (fun x => sq_nonneg _)
    (fun K hK => (hη K (subset_univ _) hK).memLp_formNorm.integrable_sq) fun K ε χ hε hχ => ?_
  · exact h1.mono fun x hx => formNorm_eq_zero_iff.1 (pow_eq_zero_iff two_ne_zero |>.1 hx)
  have hB : ∀ᵐ x ∂μ, ‖mvfderiv I χ x‖ ≤ ε := Eventually.of_forall hχ.norm_mvfderiv_le
  have hA : ∀ᵐ x ∂μ, ‖χ x‖ ≤ 1 := Eventually.of_forall hχ.norm_le_one
  have hm : AEStronglyMeasurable χ μ :=
    (continuousOn_univ.1 hχ.mlocallyLipschitzOn.continuousOn).aestronglyMeasurable
  obtain ⟨h2, -, h3⟩ := cutoff_estimate hω hη (hω.oneWedge_mvfderiv hB) hχ fun x =>
    (formNorm_oneWedge_le ℝ _ _).trans
      (mul_le_mul_of_nonneg_right (hχ.norm_mvfderiv_le x) (formNorm_nonneg _))
  have h4 := (hd.lipschitz_smul hχ.mlocallyLipschitzOn).lipschitz_smul hχ.mlocallyLipschitzOn
  simp only [oneWedge_smul] at h4
  rw [h0 _ _ h4 ?_ ((hω.bdd_smul hm hA).bdd_smul hm hA) h2] at h3
  · linarith
  · refine IsCompact.of_isClosed_subset hχ.hasCompactSupport (isClosed_formSupport _)
      ((formSupport_subset_iff (isClosed_tsupport χ)).2 fun x hx => ?_)
    rw [image_eq_zero_of_notMem_tsupport hx, zero_smul]

/-- **`δ d ω = 0` implies `d ω = 0`.** Let `ω` be in `L²(μ)` with a weak exterior derivative `η`
that is locally in `L²`, on a manifold with small cut-offs, for example a complete manifold. If the
weak codifferential of `η` is `0`, then `η = 0`. -/
theorem MHasWeakExtDeriv.ae_eq_zero_of_mhasWeakCodiff_zero [CompleteSpace F]
    (h : HasSmallCutoffs I M) (hμ : IsLocallyHaarOn I univ μ) (hd : MHasWeakExtDeriv I univ ω η)
    (hω : MemLpForm I ω 2 μ) (hη : LocMemLpFormOn I η 2 μ univ)
    (hδ : MHasWeakCodiff I univ μ η fun _ => 0) : ∀ᵐ x ∂μ, η x = 0 := by
  refine hd.ae_eq_zero_of_forall_integral h hω hη fun α β hαβ hα hα2 hβ2 => ?_
  rw [hδ.integral_eq_of_memLpForm hμ hη .zero hαβ hα2 hβ2 hα (subset_univ _)
    (Eventually.of_forall fun x hx => eq_zero_of_notMem_formSupport hx)]
  simp only [formInner_zero_right, integral_zero]

/-! ### Harmonic forms -/

section harmonic

variable [CompleteSpace F] {ω : ∀ x : M, TangentSpace I x [⋀^Fin (n + 1)]→L[ℝ] F}
  {η : ∀ x : M, TangentSpace I x [⋀^Fin (n + 2)]→L[ℝ] F}
  {ζ : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F}

/-- **Weakly harmonic forms in `L²` are closed and coclosed.** Let `ω` be in `L²(μ)` with a weak
exterior derivative `η` and a weak codifferential `ζ`, both locally in `L²`, on a manifold with
small cut-offs. If `∫ ⟨dα, η⟩ dμ + ∫ ⟨δα, ζ⟩ dμ = 0` for all `α` in `L²(μ)` with compact support
and with `dα` and `δα` in `L²(μ)`, then `η = 0` and `ζ = 0`. -/
theorem MHasWeakExtDeriv.ae_eq_zero_of_forall_integral_add (h : HasSmallCutoffs I M)
    (hμ : IsLocallyHaarOn I univ μ) (hd : MHasWeakExtDeriv I univ ω η)
    (hδ : MHasWeakCodiff I univ μ ω ζ) (hω : MemLpForm I ω 2 μ) (hη : LocMemLpFormOn I η 2 μ univ)
    (hζ : LocMemLpFormOn I ζ 2 μ univ)
    (h0 : ∀ α β γ, MHasWeakExtDeriv I univ α β → MHasWeakCodiff I univ μ α γ →
      HasCompactFormSupport α → MemLpForm I α 2 μ → MemLpForm I β 2 μ → MemLpForm I γ 2 μ →
      ∫ x, formInner ℝ (β x) (η x) ∂μ + ∫ x, formInner ℝ (γ x) (ζ x) ∂μ = 0) :
    (∀ᵐ x ∂μ, η x = 0) ∧ ∀ᵐ x ∂μ, ζ x = 0 := by
  have h1 := ae_eq_zero_of_forall_isCutoff h (μ := μ)
    (g := fun x => formNorm (η x) ^ 2 + formNorm (ζ x) ^ 2)
    (C := 8 * ∫ x, formNorm (ω x) ^ 2 ∂μ) (fun x => add_nonneg (sq_nonneg _) (sq_nonneg _))
    (fun K hK => (hη K (subset_univ _) hK).memLp_formNorm.integrable_sq.add
      (hζ K (subset_univ _) hK).memLp_formNorm.integrable_sq) fun K ε χ hε hχ => ?_
  · constructor
    · refine h1.mono fun x hx => formNorm_eq_zero_iff.1 ?_
      nlinarith [sq_nonneg (formNorm (η x)), sq_nonneg (formNorm (ζ x))]
    · refine h1.mono fun x hx => formNorm_eq_zero_iff.1 ?_
      nlinarith [sq_nonneg (formNorm (η x)), sq_nonneg (formNorm (ζ x))]
  have hB : ∀ᵐ x ∂μ, ‖mvfderiv I χ x‖ ≤ ε := Eventually.of_forall hχ.norm_mvfderiv_le
  have hA : ∀ᵐ x ∂μ, ‖χ x‖ ≤ 1 := Eventually.of_forall hχ.norm_le_one
  have hc := hχ.mlocallyLipschitzOn.continuousOn
  have hm : AEStronglyMeasurable χ μ := (continuousOn_univ.1 hc).aestronglyMeasurable
  have hω' := hω.locMemLpFormOn univ
  obtain ⟨h2, h2', h3⟩ := cutoff_estimate hω hη (hω.oneWedge_mvfderiv hB) hχ fun x =>
    (formNorm_oneWedge_le ℝ _ _).trans
      (mul_le_mul_of_nonneg_right (hχ.norm_mvfderiv_le x) (formNorm_nonneg _))
  obtain ⟨h4, h4', h5⟩ := cutoff_estimate hω hζ (hω.curryLeft_mvfderiv hB).neg hχ fun x => by
    rw [formNorm_neg]
    exact (formNorm_curryLeft_le ℝ _ _).trans (mul_le_mul_of_nonneg_right
      ((norm_oneFormSharp _).trans_le (hχ.norm_mvfderiv_le x)) (formNorm_nonneg _))
  have h6 := (hd.lipschitz_smul hχ.mlocallyLipschitzOn).lipschitz_smul hχ.mlocallyLipschitzOn
  simp only [oneWedge_smul] at h6
  have h7 := (hδ.lipschitz_smul hμ hω' hζ hχ.mlocallyLipschitzOn).lipschitz_smul hμ (hω'.smul hc)
    ((hζ.smul hc).sub (hω'.curryLeft_mvfderiv hχ.mlocallyLipschitzOn isOpen_univ))
    hχ.mlocallyLipschitzOn
  have h8 := h7.congr_ae (Eventually.of_forall fun _ _ => rfl) (ζ' := fun x =>
    χ x • -(ω x).curryLeft (oneFormSharp (mvfderiv I χ x)) +
      χ x • (-(ω x).curryLeft (oneFormSharp (mvfderiv I χ x)) + χ x • ζ x))
    (Eventually.of_forall fun x _ => by
      have h9 : (χ x • ω x).curryLeft (oneFormSharp (mvfderiv I χ x)) =
          χ x • (ω x).curryLeft (oneFormSharp (mvfderiv I χ x)) := rfl
      rw [h9, smul_neg, neg_add_eq_sub, ← sub_eq_neg_add])
  have h9 := h0 _ _ _ h6 h8 ?_ ((hω.bdd_smul hm hA).bdd_smul hm hA) h2 h4
  · simp only [mul_add]
    rw [integral_add h2' h4']
    linarith
  · refine IsCompact.of_isClosed_subset hχ.hasCompactSupport (isClosed_formSupport _)
      ((formSupport_subset_iff (isClosed_tsupport χ)).2 fun x hx => ?_)
    rw [image_eq_zero_of_notMem_tsupport hx, zero_smul]

/-- **Harmonic forms in `L²` are closed and coclosed.** Let `ω` be in `L²(μ)` on a manifold with
small cut-offs, for example a complete manifold, with `d ω = η`, `δ ω = ζ`, `δ η = ξ` and
`d ζ = ξ'` in the weak sense, with `η`, `ζ` and `ξ` locally in `L²`. If
`δ d ω + d δ ω = ξ + ξ' = 0`, then `d ω = 0` and `δ ω = 0`. -/
theorem MHasWeakExtDeriv.closed_and_coclosed_of_harmonic (h : HasSmallCutoffs I M)
    (hμ : IsLocallyHaarOn I univ μ) (hd : MHasWeakExtDeriv I univ ω η)
    (hδ : MHasWeakCodiff I univ μ ω ζ) (hω : MemLpForm I ω 2 μ) (hη : LocMemLpFormOn I η 2 μ univ)
    (hζ : LocMemLpFormOn I ζ 2 μ univ)
    {ξ ξ' : ∀ x : M, TangentSpace I x [⋀^Fin (n + 1)]→L[ℝ] F} (hδη : MHasWeakCodiff I univ μ η ξ)
    (hdζ : MHasWeakExtDeriv I univ ζ ξ') (hξ : LocMemLpFormOn I ξ 2 μ univ)
    (h0 : ∀ᵐ x ∂μ, ξ x + ξ' x = 0) : (∀ᵐ x ∂μ, η x = 0) ∧ ∀ᵐ x ∂μ, ζ x = 0 := by
  have hξ' : LocMemLpFormOn I ξ' 2 μ univ :=
    hξ.neg.congr_ae (h0.mono fun x hx _ => neg_eq_of_add_eq_zero_right hx)
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  refine hd.ae_eq_zero_of_forall_integral_add h hμ hδ hω hη hζ
    fun α β γ hαβ hαγ hα hα2 hβ2 hγ2 => ?_
  have hα0 : ∀ᵐ x ∂μ, x ∉ formSupport α → α x = 0 :=
    Eventually.of_forall fun x hx => eq_zero_of_notMem_formSupport hx
  have hγ0 := hαγ.ae_eq_zero_of_notMem hμ (isClosed_formSupport α) hα0
  -- the first integral
  rw [hδη.integral_eq_of_memLpForm hμ hη hξ hαβ hα2 hβ2 hα (subset_univ _) hα0]
  -- the second integral, with the test form `χ ζ`, where `χ = 1` near the support of `α`
  obtain ⟨K, hK, hKα⟩ := exists_compact_superset hα
  obtain ⟨χ, hχ⟩ := h K hK 1 one_pos
  have hc := hχ.mlocallyLipschitzOn.continuousOn
  have hs : ∀ x ∉ tsupport χ, χ x = 0 := fun x hx => image_eq_zero_of_notMem_tsupport hx
  have h1 : MemLpForm I (fun x => χ x • ζ x) 2 μ :=
    (hζ.smul hc).memLpForm hχ.hasCompactSupport (subset_univ _)
      (Eventually.of_forall fun x hx => by simp only [hs x hx, zero_smul])
  have h2 : MemLpForm I (fun x => oneWedge (mvfderiv I χ x) (ζ x) + χ x • ξ' x) 2 μ :=
    ((hζ.oneWedge_mvfderiv hχ.mlocallyLipschitzOn isOpen_univ).add (hξ'.smul hc)).memLpForm
      hχ.hasCompactSupport (subset_univ _) (Eventually.of_forall fun x hx => by
        rw [hs x hx, mvfderiv_eq_zero_of_notMem_tsupport hx, zero_smul, add_zero]
        exact ContinuousAlternatingMap.zero_oneWedge _)
  have h3 := hαγ.integral_eq_of_memLpForm hμ (hα2.locMemLpFormOn univ) (hγ2.locMemLpFormOn univ)
    (hdζ.lipschitz_smul hχ.mlocallyLipschitzOn) h1 h2 hχ.hasCompactSupport (subset_univ _)
    (Eventually.of_forall fun x hx => by simp only [hs x hx, zero_smul])
  have h4 : ∫ x, formInner ℝ (γ x) (ζ x) ∂μ = ∫ x, formInner ℝ (α x) (ξ' x) ∂μ := by
    have h5 : ∫ x, formInner ℝ (γ x) (ζ x) ∂μ = ∫ x, formInner ℝ (χ x • ζ x) (γ x) ∂μ := by
      refine integral_congr_ae (hγ0.mono fun x hx => ?_)
      dsimp only
      by_cases hxα : x ∈ formSupport α
      · rw [hχ.eq_one x (interior_subset (hKα hxα)), one_smul]
        exact (formInner_conj_symm (𝕜 := ℝ) _ _).symm
      · rw [hx hxα, formInner_zero_left, formInner_zero_right]
    rw [h5, ← h3]
    refine integral_congr_ae (hα0.mono fun x hx => ?_)
    dsimp only
    by_cases hxα : x ∈ formSupport α
    · have h6 : K ∈ 𝓝 x := mem_interior_iff_mem_nhds.1 (hKα hxα)
      rw [hχ.eq_one x (mem_of_mem_nhds h6), hχ.mvfderiv_eq_zero h6, one_smul]
      refine Eq.trans ?_ (formInner_conj_symm (𝕜 := ℝ) _ _)
      rw [ContinuousAlternatingMap.zero_oneWedge, zero_add]
      rfl
    · rw [hx hxα, formInner_zero_left, formInner_zero_right]
  rw [h4, ← integral_add (hξ.integrable_formInner ℝ hα2 hα (subset_univ _) hα0)
    (hξ'.integrable_formInner ℝ hα2 hα (subset_univ _) hα0)]
  refine integral_eq_zero_of_ae (h0.mono fun x hx => ?_)
  dsimp only [Pi.zero_apply]
  rw [← formInner_add_right, hx, formInner_zero_right]

end harmonic

/-- **A harmonic function in `L²`** on a connected manifold with small cut-offs, for example a
connected complete manifold, is constant almost everywhere. The function `u` has the weak derivative
`u'`, locally in `L²`, and `δ (du) = 0` in the weak sense. -/
theorem MHasWeakFDeriv.exists_ae_eq_const_of_harmonic [CompleteSpace F] [PreconnectedSpace M]
    (h : HasSmallCutoffs I M) (hμ : IsLocallyHaarOn I univ μ) {u : M → F}
    {u' : ∀ x : M, TangentSpace I x →L[ℝ] F} (hd : MHasWeakFDeriv I univ u u') (hu : MemLp u 2 μ)
    (hu' : LocMemLpFormOn I (moneForm I u') 2 μ univ)
    (hδ : MHasWeakCodiff I univ μ (moneForm I u') fun _ => 0) : ∃ c, ∀ᵐ x ∂μ, u x = c := by
  have h1 := MHasWeakExtDeriv.ae_eq_zero_of_mhasWeakCodiff_zero h hμ hd
    (memLpForm_mzeroForm_iff.2 hu) hu' hδ
  have h2 : ∀ᵐ x ∂μ, x ∈ univ → u' x = 0 := h1.mono fun x hx _ =>
    ContinuousLinearMap.ext fun v => DFunLike.congr_fun hx ![v]
  obtain ⟨c, hc⟩ := hd.exists_ae_eq_const hμ subset_rfl h2 isPreconnected_univ
  exact ⟨c, hc.mono fun x hx => hx (mem_univ x)⟩

/-- **A harmonic function in `L²` on a manifold of infinite volume is zero.** The manifold is
connected with small cut-offs, for example connected and complete; the function `u` has the weak
derivative `u'`, locally in `L²`, and `δ (du) = 0` in the weak sense. -/
theorem MHasWeakFDeriv.ae_eq_zero_of_harmonic [CompleteSpace F] [PreconnectedSpace M]
    (h : HasSmallCutoffs I M) (hμ : IsLocallyHaarOn I univ μ) (hinf : μ univ = ⊤) {u : M → F}
    {u' : ∀ x : M, TangentSpace I x →L[ℝ] F} (hd : MHasWeakFDeriv I univ u u') (hu : MemLp u 2 μ)
    (hu' : LocMemLpFormOn I (moneForm I u') 2 μ univ)
    (hδ : MHasWeakCodiff I univ μ (moneForm I u') fun _ => 0) : ∀ᵐ x ∂μ, u x = 0 := by
  obtain ⟨c, hc⟩ := hd.exists_ae_eq_const_of_harmonic h hμ hu hu' hδ
  rcases (memLp_const_iff ENNReal.ofNat_ne_top).1 ((memLp_congr_ae hc).1 hu) with h1 | h1
  · exact hc.mono fun x hx => hx.trans h1
  · exact absurd hinf h1.ne
