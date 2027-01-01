/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Analysis.SphericalHarmonics

/-!
# A point is removable for bounded solutions of Poisson's equation

Context (true and complete): pure mathematics, analysis on `ℝⁿ`. Nothing here concerns cryptography
or security.

Let `φ` be bounded and of class `C²` on an open set `U` without the point `0`, in dimension `≥ 3`,
with `Δφ = f` there, where `f` is continuous on `U`. Then `Δφ = f` on all of `U` in the sense of
distributions. The proof uses a cutoff `η(x/ε)`; only values of `φ` occur, no derivatives.

## Main statements

* `integral_mul_laplacian_of_contDiffOn`: Green's formula `∫ φ Δθ = ∫ Δφ θ`, where `φ` is of class
  `C²` near the support of `θ`.
* `integral_mul_laplacian_of_bounded`: the theorem.
-/

open MeasureTheory Set Metric Filter Module SphericalHarmonics
open scoped Topology Laplacian ContDiff

variable {ι : Type*} [Fintype ι]

local notation "E" => EuclideanSpace ℝ ι

/-- A partial derivative of a function with compact support has compact support. -/
theorem HasCompactSupport.partialDeriv {θ : E → ℝ} (h : HasCompactSupport θ) (i : ι) :
    HasCompactSupport (SphericalHarmonics.partialDeriv i θ) := h.fderiv_apply ℝ _

/-- The support of a partial derivative lies in the support of the function. -/
theorem tsupport_partialDeriv_subset (θ : E → ℝ) (i : ι) :
    tsupport (partialDeriv i θ) ⊆ tsupport θ := tsupport_fderiv_apply_subset ℝ _

/-- The Laplacian of a function vanishes outside its support. -/
theorem laplacian_eq_zero_of_notMem_tsupport {θ : E → ℝ} {x : E} (hx : x ∉ tsupport θ) :
    Δ θ x = 0 := by
  have h := (InnerProductSpace.laplacian_congr_nhds
    (notMem_tsupport_iff_eventuallyEq.1 hx)).self_of_nhds
  rw [h]
  exact congrFun (InnerProductSpace.laplacian_const (c := (0 : ℝ))) x

/-- The support of the Laplacian lies in the support of the function. -/
theorem tsupport_laplacian_subset (θ : E → ℝ) : tsupport (Δ θ) ⊆ tsupport θ :=
  closure_minimal (fun _ hx => by
    by_contra h
    exact hx (laplacian_eq_zero_of_notMem_tsupport h)) (isClosed_tsupport _)

/-- The Laplacian of a function of class `C²` on an open set is continuous there. -/
theorem ContDiffOn.continuousOn_laplacian {φ : E → ℝ} {U : Set E} (hφ : ContDiffOn ℝ 2 φ U)
    (hU : IsOpen U) : ContinuousOn (Δ φ) U := by
  have h : EqOn (Δ φ) (fun x => ∑ i, partialDeriv i (partialDeriv i φ) x) U :=
    fun x hx => laplacian_eq_sum (hφ.contDiffAt (hU.mem_nhds hx))
  refine ContinuousOn.congr (continuousOn_finsetSum _ fun i _ x hx => ?_) h
  exact (((hφ.contDiffAt (hU.mem_nhds hx)).partialDeriv (m := 1) (by norm_num) i).partialDeriv
    (m := 0) (by norm_num) i).continuousAt.continuousWithinAt

/-- The Laplacian of a function of class `C²` is continuous. -/
theorem continuous_laplacian {θ : E → ℝ} (hθ : ContDiff ℝ 2 θ) : Continuous (Δ θ) :=
  continuousOn_univ.1 (hθ.contDiffOn.continuousOn_laplacian isOpen_univ)

/-- **Green's formula** for a function `θ` with compact support in `U` and a function `φ` of class
`C²` on `U`. -/
theorem integral_mul_laplacian_of_contDiffOn {U : Set E} (hU : IsOpen U) {φ θ : E → ℝ}
    (hφ : ContDiffOn ℝ 2 φ U) (hθ : ContDiff ℝ 2 θ) (hc : HasCompactSupport θ)
    (hs : tsupport θ ⊆ U) : ∫ x, φ x * Δ θ x = ∫ x, Δ φ x * θ x := by
  let W (i : ι) (x : E) : ℝ := φ x * partialDeriv i θ x - θ x * partialDeriv i φ x
  have hzero : ∀ x ∉ tsupport θ, ∀ i, W i =ᶠ[𝓝 x] fun _ => 0 := fun x hx i => by
    filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hx,
      (notMem_tsupport_iff_eventuallyEq.1 hx).partialDeriv i] with y hy hy'
    have h1 : partialDeriv i (0 : E → ℝ) y = 0 := by simp [partialDeriv]
    simp only [W, hy, hy', h1, Pi.zero_apply, mul_zero, zero_mul, sub_zero]
  have hin : ∀ x ∈ U, ∀ i, ContDiffAt ℝ 1 (W i) x := fun x hx i =>
    (((hφ.contDiffAt (hU.mem_nhds hx)).of_le (by norm_num)).mul
      (hθ.contDiffAt.partialDeriv (by norm_num) i)).sub
    ((hθ.contDiffAt.of_le (by norm_num)).mul
      ((hφ.contDiffAt (hU.mem_nhds hx)).partialDeriv (by norm_num) i))
  have hW (i : ι) : ContDiff ℝ 1 (W i) := contDiff_iff_contDiffAt.2 fun x => by
    by_cases hx : x ∈ tsupport θ
    · exact hin x (hs hx) i
    · exact contDiffAt_const.congr_of_eventuallyEq (hzero x hx i)
  have hWc (i : ι) : HasCompactSupport (W i) := hc.isCompact.of_isClosed_subset
    (isClosed_tsupport _) (closure_minimal (fun x hx => by
      by_contra h
      exact hx (hzero x h i).self_of_nhds) (isClosed_tsupport _))
  have h1 (x : E) : ∑ i, partialDeriv i (W i) x = φ x * Δ θ x - Δ φ x * θ x := by
    by_cases hx : x ∈ tsupport θ
    · have hφ2 := hφ.contDiffAt (hU.mem_nhds (hs hx))
      have hθ2 := hθ.contDiffAt (x := x)
      have hφ3 := hφ2.differentiableAt two_ne_zero
      have hθ3 := hθ2.differentiableAt two_ne_zero
      have h2 (i : ι) : partialDeriv i (W i) x = φ x * partialDeriv i (partialDeriv i θ) x -
          θ x * partialDeriv i (partialDeriv i φ) x := by
        have hφ4 := (hφ2.partialDeriv (m := 1) (by norm_num) i).differentiableAt one_ne_zero
        have hθ4 := (hθ2.partialDeriv (m := 1) (by norm_num) i).differentiableAt one_ne_zero
        rw [partialDeriv, ((hφ3.hasFDerivAt.fun_mul hθ4.hasFDerivAt).fun_sub
          (hθ3.hasFDerivAt.fun_mul hφ4.hasFDerivAt)).fderiv]
        simp [partialDeriv, -EuclideanSpace.basisFun_apply]
        ring
      simp only [h2, Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [laplacian_eq_sum hφ2, laplacian_eq_sum hθ2]
      ring
    · rw [laplacian_eq_zero_of_notMem_tsupport hx, image_eq_zero_of_notMem_tsupport hx]
      simp only [mul_zero, sub_zero]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [((hzero x hx i).partialDeriv i).self_of_nhds]
      simp [partialDeriv]
  have h2 : ∫ x, (φ x * Δ θ x - Δ φ x * θ x) = 0 := by
    simp only [← h1]
    rw [integral_finsetSum]
    · exact Finset.sum_eq_zero fun i _ => integral_partialDeriv_eq_zero (hW i) (hWc i) i
    · intro i _
      exact (((hW i).continuous_fderiv one_ne_zero).clm_apply
        continuous_const).integrable_of_hasCompactSupport ((hWc i).fderiv_apply ℝ _)
  have h3 : Integrable fun x => Δ φ x * θ x := by
    have h5 : tsupport (fun x => Δ φ x * θ x) ⊆ tsupport θ := tsupport_mul_subset_right
    refine Continuous.integrable_of_hasCompactSupport ?_ hc.mul_left
    refine ContinuousOn.continuous_of_tsupport_subset (ContinuousOn.mul ?_
      hθ.continuous.continuousOn) hU (h5.trans hs)
    exact hφ.continuousOn_laplacian hU
  have h4 : Integrable fun x => φ x * Δ θ x := by
    have h5 : tsupport (fun x => φ x * Δ θ x) ⊆ tsupport θ :=
      tsupport_mul_subset_right.trans (tsupport_laplacian_subset θ)
    refine Continuous.integrable_of_hasCompactSupport ?_ (hc.of_isClosed_subset
      (isClosed_tsupport _) h5)
    exact ContinuousOn.continuous_of_tsupport_subset (hφ.continuousOn.mul
      (continuous_laplacian hθ).continuousOn) hU (h5.trans hs)
  rwa [integral_sub h4 h3, sub_eq_zero] at h2

/-- A function that is bounded and continuous on `U` outside one point and vanishes outside a
compact subset of `U` is integrable. -/
theorem integrable_of_bounded_of_isCompact {U K : Set E} [Nonempty ι]
    (hK : IsCompact K) (hKU : K ⊆ U) {g : E → ℝ} (hg : ContinuousOn g (U \ {0})) {C : ℝ}
    (hC : ∀ x ∈ U \ {0}, |g x| ≤ C) (h0 : ∀ x ∉ K, g x = 0) : Integrable g := by
  have hm : MeasurableSet (K \ {0}) := hK.measurableSet.diff (measurableSet_singleton _)
  have h1 : IntegrableOn g (K \ {0}) := by
    refine IntegrableOn.of_bound ((measure_mono sdiff_subset).trans_lt hK.measure_lt_top)
      ((hg.mono (sdiff_subset_sdiff_left hKU)).aestronglyMeasurable hm) C ?_
    filter_upwards [ae_restrict_mem hm] with x hx using hC x ⟨hKU hx.1, hx.2⟩
  refine (integrable_indicator_iff hm |>.2 h1).congr ?_
  filter_upwards [Measure.ae_ne volume (0 : E)] with x hx
  by_cases hxK : x ∈ K
  · rw [indicator_of_mem (show x ∈ K \ {0} from ⟨hxK, hx⟩)]
  · rw [indicator_of_notMem (show x ∉ K \ {0} from fun h => hxK h.1), h0 x hxK]

private theorem partialDeriv_comp_smul (κ : E → ℝ) (a : ℝ) (i : ι) (x : E) :
    partialDeriv i (fun y => κ (a • y)) x = a * partialDeriv i κ (a • x) := by
  rw [partialDeriv, fderiv_comp_smul]
  rfl

private theorem laplacian_comp_smul {κ : E → ℝ} (hκ : ContDiff ℝ 2 κ) (a : ℝ) (x : E) :
    Δ (fun y => κ (a • y)) x = a ^ 2 * Δ κ (a • x) := by
  have h1 : ContDiff ℝ 2 fun y => κ (a • y) := hκ.comp (contDiff_const_smul a)
  rw [laplacian_eq_sum h1.contDiffAt, laplacian_eq_sum hκ.contDiffAt, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h2 : partialDeriv i (fun y => κ (a • y)) = a • fun y => partialDeriv i κ (a • y) :=
    funext fun y => partialDeriv_comp_smul κ a i y
  rw [h2, partialDeriv, fderiv_const_smul_field]
  change a * partialDeriv i (fun y => partialDeriv i κ (a • y)) x = _
  rw [partialDeriv_comp_smul]
  ring

/-- **A point is removable for bounded solutions of Poisson's equation** in dimension `≥ 3`. -/
theorem integral_mul_laplacian_of_bounded (hn : 3 ≤ Fintype.card ι) {U : Set E} (hU : IsOpen U)
    {φ f θ : E → ℝ} (hφ : ContDiffOn ℝ 2 φ (U \ {0})) {B : ℝ} (hB : ∀ x ∈ U \ {0}, |φ x| ≤ B)
    (hf : ContinuousOn f U) (hφf : ∀ x ∈ U \ {0}, Δ φ x = f x) (hθ : ContDiff ℝ 2 θ)
    (hc : HasCompactSupport θ) (hs : tsupport θ ⊆ U) :
    ∫ x, φ x * Δ θ x = ∫ x, f x * θ x := by
  have : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  let κ : ContDiffBump (0 : E) := ⟨1, 2, one_pos, one_lt_two⟩
  have hκ : ContDiff ℝ 2 κ := κ.contDiff
  have hκc : HasCompactSupport κ := κ.hasCompactSupport
  -- bounds
  have bd : ∀ g : E → ℝ, Continuous g → HasCompactSupport g → ∃ C, ∀ x, |g x| ≤ C :=
    fun g h1 h2 => h2.exists_bound_of_continuous h1
  have hp : ∀ {h : E → ℝ}, ContDiff ℝ 2 h → ∀ i, Continuous (partialDeriv i h) := fun hh i =>
    (hh.continuous_fderiv two_ne_zero).clm_apply continuous_const
  have hpu : ∀ {h : E → ℝ}, ContDiff ℝ 2 h → HasCompactSupport h →
      ∃ C, ∀ i x, |partialDeriv i h x| ≤ C := fun {h} h1 h2 => by
    choose C hC using fun i => bd _ (hp h1 i) (h2.partialDeriv i)
    exact ⟨∑ i, |C i|, fun i x => (hC i x).trans ((le_abs_self _).trans
      (Finset.single_le_sum (f := fun i => |C i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)))⟩
  obtain ⟨K₁, hK₁⟩ := hpu hκ hκc
  obtain ⟨K₂, hK₂⟩ := bd _ (continuous_laplacian hκ)
    (hκc.of_isClosed_subset (isClosed_tsupport _) (tsupport_laplacian_subset κ))
  obtain ⟨T₀, hT₀⟩ := bd _ hθ.continuous hc
  obtain ⟨T₁, hT₁⟩ := hpu hθ hc
  obtain ⟨T₂, hT₂⟩ := bd _ (continuous_laplacian hθ)
    (hc.of_isClosed_subset (isClosed_tsupport _) (tsupport_laplacian_subset θ))
  have hfθ : Continuous fun x => f x * θ x := ContinuousOn.continuous_of_tsupport_subset
    (hf.mul hθ.continuous.continuousOn) hU (tsupport_mul_subset_right.trans hs)
  obtain ⟨F₀, hF₀⟩ := bd _ hfθ hc.mul_left
  have hT₀' : 0 ≤ T₀ := (abs_nonneg _).trans (hT₀ 0)
  have hT₂' : 0 ≤ T₂ := (abs_nonneg _).trans (hT₂ 0)
  have hK₂' : 0 ≤ K₂ := (abs_nonneg _).trans (hK₂ 0)
  have hF₀' : 0 ≤ F₀ := (abs_nonneg _).trans (hF₀ 0)
  set N : ℝ := ((Fintype.card ι : ℕ) : ℝ) with hN
  have hKT : 0 ≤ K₁ * T₁ := by
    obtain ⟨i⟩ := ‹Nonempty ι›
    exact mul_nonneg ((abs_nonneg _).trans (hK₁ i 0)) ((abs_nonneg _).trans (hT₁ i 0))
  set A : ℝ := T₂ + 2 * (N * (K₁ * T₁)) + K₂ * T₀ with hA
  have hA0 : 0 ≤ A := by positivity
  have hφθ : Integrable fun x => φ x * Δ θ x := by
    refine integrable_of_bounded_of_isCompact (C := |B| * T₂) hc.isCompact hs
      (hφ.continuousOn.mul (continuous_laplacian hθ).continuousOn) (fun x hx => ?_) fun x hx => ?_
    · rw [abs_mul]
      exact mul_le_mul ((hB x hx).trans (le_abs_self B)) (hT₂ x) (abs_nonneg _) (abs_nonneg _)
    · rw [laplacian_eq_zero_of_notMem_tsupport hx, mul_zero]
  have hfi : Integrable fun x => f x * θ x := hfθ.integrable_of_hasCompactSupport hc.mul_left
  -- the error for the cutoff of size `ε`
  set V : ℝ := volume.real (ball (0 : E) 1) with hV
  set D : ℝ := (|B| * A + F₀) * (2 ^ Fintype.card ι * V) with hD
  have key : ∀ ε : ℝ, 0 < ε → ε ≤ 1 → |(∫ x, φ x * Δ θ x) - ∫ x, f x * θ x| ≤ D * ε := by
    intro ε hε hε1
    have hε' : 0 < ε⁻¹ := inv_pos.2 hε
    let k : E → ℝ := fun x => κ (ε⁻¹ • x)
    have hk : ContDiff ℝ 2 k := hκ.comp (contDiff_const_smul _)
    have hk1 : ∀ x, ‖x‖ < ε → k x = 1 := fun x hx => by
      refine κ.one_of_mem_closedBall ?_
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hε'.le, inv_mul_le_one₀ hε]
      exact hx.le
    have hk0 : ∀ x, 2 * ε < ‖x‖ → k =ᶠ[𝓝 x] fun _ => 0 := fun x hx => by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hx] with y hy
      refine κ.zero_of_le_dist ?_
      rw [dist_zero_right, norm_smul, Real.norm_of_nonneg hε'.le]
      change 2 ≤ _
      rw [inv_mul_eq_div, le_div_iff₀ hε]
      exact hy.le
    have hk01 : ∀ x, |k x| ≤ 1 := fun x => by
      rw [abs_of_nonneg κ.nonneg]
      exact κ.le_one
    -- the product `k θ`
    have hkθ : ContDiff ℝ 2 fun x => k x * θ x := hk.mul hθ
    have hLk : ∀ x, |Δ (fun x => k x * θ x) x| ≤ A / ε ^ 2 := fun x => by
      have h1 := laplacian_smul_fun (hk.contDiffAt (x := x)) (hθ.contDiffAt (x := x))
      simp only [smul_eq_mul] at h1
      have h2 : ∀ i, partialDeriv i k x = ε⁻¹ * partialDeriv i κ (ε⁻¹ • x) := fun i =>
        partialDeriv_comp_smul _ _ i x
      have h3 : Δ k x = ε⁻¹ ^ 2 * Δ (κ : E → ℝ) (ε⁻¹ • x) := laplacian_comp_smul hκ _ x
      have h4 : 1 ≤ ε⁻¹ := (one_le_inv₀ hε).2 hε1
      have h5 : ε⁻¹ ≤ ε⁻¹ ^ 2 := by nlinarith
      have h6 : |∑ i, partialDeriv i k x * partialDeriv i θ x| ≤ N * (ε⁻¹ ^ 2 * (K₁ * T₁)) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        refine (Finset.sum_le_card_nsmul _ _ (ε⁻¹ ^ 2 * (K₁ * T₁)) fun i _ => ?_).trans ?_
        · rw [h2, abs_mul, abs_mul, abs_of_pos hε', mul_assoc]
          refine mul_le_mul h5 (mul_le_mul (hK₁ i _) (hT₁ i x) (abs_nonneg _)
            ((abs_nonneg _).trans (hK₁ i 0))) (by positivity) (by positivity)
        · rw [nsmul_eq_mul, Finset.card_univ]
      have h7 : |k x * Δ θ x| ≤ ε⁻¹ ^ 2 * T₂ := by
        rw [abs_mul]
        exact mul_le_mul ((hk01 x).trans (h4.trans h5)) (hT₂ x) (abs_nonneg _) (by positivity)
      have h8 : |Δ k x * θ x| ≤ ε⁻¹ ^ 2 * (K₂ * T₀) := by
        rw [h3, abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ ε⁻¹ ^ 2), mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul (hK₂ _) (hT₀ x) (abs_nonneg _) hK₂')
          (by positivity)
      rw [h1]
      refine (abs_add_three _ _ _).trans ?_
      have h9 : |2 * ∑ i, partialDeriv i k x * partialDeriv i θ x| ≤
          2 * (N * (ε⁻¹ ^ 2 * (K₁ * T₁))) := by
        rw [abs_mul, abs_two]
        exact mul_le_mul_of_nonneg_left h6 zero_le_two
      refine (add_le_add (add_le_add h7 h9) h8).trans (le_of_eq ?_)
      rw [hA, inv_pow]
      ring
    -- Green's formula away from `0`
    have hs1 : tsupport (fun x => θ x - k x * θ x) ⊆ U \ {0} := by
      have h1 : tsupport (fun x => θ x - k x * θ x) ⊆ tsupport θ :=
        closure_mono fun x hx => by
          by_contra h
          rw [Function.notMem_support] at h
          exact hx (by simp [h])
      intro x hx
      refine ⟨hs (h1 hx), fun h0 => ?_⟩
      rw [mem_singleton_iff] at h0
      subst h0
      refine notMem_tsupport_iff_eventuallyEq.2 ?_ hx
      filter_upwards [ball_mem_nhds (0 : E) hε] with y hy
      rw [hk1 y (by simpa using hy), one_mul, sub_self]
      rfl
    have hkc : HasCompactSupport fun x => k x * θ x := hc.mul_left
    have h1 := integral_mul_laplacian_of_contDiffOn (hU.sdiff isClosed_singleton) hφ
      (hθ.sub hkθ) (hc.sub hkc) hs1
    have h2 : ∀ x, Δ (fun x => θ x - k x * θ x) x = Δ θ x - Δ (fun x => k x * θ x) x := fun x =>
      hθ.contDiffAt.laplacian_sub hkθ.contDiffAt
    have hsk : tsupport (fun x => k x * θ x) ⊆ tsupport θ := tsupport_mul_subset_right
    have i1 : Integrable fun x => φ x * Δ (fun x => k x * θ x) x := by
      refine integrable_of_bounded_of_isCompact (C := |B| * (A / ε ^ 2)) hc.isCompact hs
        (hφ.continuousOn.mul (continuous_laplacian hkθ).continuousOn) (fun x hx => ?_)
        fun x hx => ?_
      · rw [abs_mul]
        exact mul_le_mul ((hB x hx).trans (le_abs_self B)) (hLk x) (abs_nonneg _) (abs_nonneg _)
      · rw [laplacian_eq_zero_of_notMem_tsupport fun h => hx (hsk h), mul_zero]
    have i2 : Integrable fun x => k x * (f x * θ x) :=
      (hk.continuous.mul hfθ).integrable_of_hasCompactSupport hc.mul_left.mul_left
    have h3 : (∫ x, φ x * Δ θ x) - ∫ x, f x * θ x =
        ∫ x, (φ x * Δ (fun x => k x * θ x) x - k x * (f x * θ x)) := by
      have h4 : ∫ x, Δ φ x * (θ x - k x * θ x) = ∫ x, (f x * θ x - k x * (f x * θ x)) := by
        refine integral_congr_ae ?_
        filter_upwards [Measure.ae_ne volume (0 : E)] with x hx
        by_cases hxU : x ∈ U
        · rw [hφf x ⟨hxU, hx⟩]
          ring
        · rw [image_eq_zero_of_notMem_tsupport fun h => hxU (hs h)]
          ring
      have h5 : ∫ x, φ x * Δ (fun x => θ x - k x * θ x) x =
          (∫ x, φ x * Δ θ x) - ∫ x, φ x * Δ (fun x => k x * θ x) x := by
        rw [← integral_sub hφθ i1]
        refine integral_congr_ae (.of_forall fun x => ?_)
        simp only [h2]
        ring
      rw [h5, h4, integral_sub hfi i2] at h1
      rw [integral_sub i1 i2]
      linarith
    -- the estimate
    have h6 : ∀ x ∉ closedBall (0 : E) (2 * ε),
        φ x * Δ (fun x => k x * θ x) x - k x * (f x * θ x) = 0 := fun x hx => by
      rw [mem_closedBall_zero_iff, not_le] at hx
      have h7 := hk0 x hx
      have h8 : x ∉ tsupport fun x => k x * θ x := by
        rw [notMem_tsupport_iff_eventuallyEq]
        filter_upwards [h7] with y hy
        rw [hy, zero_mul]
        rfl
      rw [laplacian_eq_zero_of_notMem_tsupport h8, h7.self_of_nhds]
      ring
    rw [h3, ← setIntegral_eq_integral_of_forall_compl_eq_zero h6, ← Real.norm_eq_abs]
    have h9 : 1 ≤ 1 / ε ^ 2 := by
      rw [le_div_iff₀ (by positivity), one_mul]
      exact pow_le_one₀ hε.le hε1
    refine (norm_setIntegral_le_of_norm_le_const_ae' (C := (|B| * A + F₀) * (1 / ε ^ 2))
      (isCompact_closedBall _ _).measure_lt_top ?_).trans ?_
    · filter_upwards [Measure.ae_ne volume (0 : E)] with x hx _
      have h10 : |φ x * Δ (fun x => k x * θ x) x| ≤ |B| * A * (1 / ε ^ 2) := by
        by_cases hxU : x ∈ U
        · rw [abs_mul, mul_assoc, mul_one_div]
          exact mul_le_mul ((hB x ⟨hxU, hx⟩).trans (le_abs_self B)) (hLk x) (abs_nonneg _)
            (abs_nonneg _)
        · rw [laplacian_eq_zero_of_notMem_tsupport fun h => hxU (hs (hsk h)), mul_zero, abs_zero]
          positivity
      have h11 : |k x * (f x * θ x)| ≤ F₀ * (1 / ε ^ 2) := by
        rw [abs_mul, mul_comm]
        exact mul_le_mul (hF₀ x) ((hk01 x).trans h9) (abs_nonneg _) hF₀'
      rw [Real.norm_eq_abs, add_mul]
      exact (abs_sub _ _).trans (add_le_add h10 h11)
    · rw [Measure.addHaar_real_closedBall _ _ (by positivity), finrank_euclideanSpace, hD, mul_pow]
      have h12 : ε ^ Fintype.card ι ≤ ε ^ 3 := pow_le_pow_of_le_one hε.le hε1 hn
      have h13 : 1 / ε ^ 2 * ε ^ Fintype.card ι ≤ ε := by
        refine (mul_le_mul_of_nonneg_left h12 (by positivity)).trans (le_of_eq ?_)
        field_simp
      have h14 : 0 ≤ (|B| * A + F₀) * (2 ^ Fintype.card ι * V) := by positivity
      calc (|B| * A + F₀) * (1 / ε ^ 2) * (2 ^ Fintype.card ι * ε ^ Fintype.card ι * V)
          = (|B| * A + F₀) * (2 ^ Fintype.card ι * V) * (1 / ε ^ 2 * ε ^ Fintype.card ι) := by
            ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h13 h14
  -- the limit
  have h1 : Tendsto (fun ε : ℝ => D * ε) (𝓝[>] 0) (𝓝 0) := by
    have : Continuous fun ε : ℝ => D * ε := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  have h2 : |(∫ x, φ x * Δ θ x) - ∫ x, f x * θ x| ≤ 0 := by
    refine ge_of_tendsto h1 ?_
    filter_upwards [Ioc_mem_nhdsGT one_pos] with ε hε using key ε hε.1 hε.2
  exact sub_eq_zero.1 (abs_nonpos_iff.1 h2)
