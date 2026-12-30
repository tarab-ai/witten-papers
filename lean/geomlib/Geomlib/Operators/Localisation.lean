/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Operators.Count
import Geomlib.Operators.DiracType
import Mathlib.Analysis.Calculus.Rademacher

/-!
# Localisation for operators of first order

Let `D` be a differential operator of first order with constant symbol `σ`, and `χ` a bounded
Lipschitz function. Then `D (χ u) = χ D u + σ(dχ) u` for all `u` in the domain of the closed
operator. For functions `χ j` with `∑ j, χ j ^ 2 = 1` this gives the localisation formula (IMS
formula) `∑ j, |D (χ j u)|² = |D u|² + ∑ j, |σ(dχ j) u|²`.

## Main statements

* `FirstOrder.smul_mem_graph_closedOp`: the product rule for the closed operator.
* `IsQuadraticPartition`: families of functions with `∑ j, χ j ^ 2 = 1`.
* `FirstOrder.tsum_lintegral_eNorm_sq_smul`: the localisation formula, with a weight.
* `FirstOrder.count_closedOp_le_sum`: localised counting of eigenvalues.
* `FirstOrder.IsElliptic.integral_inner_commutator_eq_zero`: a cut-off argument for zero vectors.

## References

* H. L. Cycon, R. G. Froese, W. Kirsch, B. Simon, *Schrödinger operators*, chapter 3.
-/

open MeasureTheory Set Filter Metric
open scoped Topology ContDiff ENNReal NNReal InnerProductSpace
open ContinuousLinearMap (adjoint)

variable {𝕜 E F F' : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [NormedSpace ℝ F] [IsScalarTower ℝ 𝕜 F]
  [NormedAddCommGroup F'] [InnerProductSpace 𝕜 F'] [MeasurableSpace E]
  [NormedSpace ℝ F'] [IsScalarTower ℝ 𝕜 F'] [FiniteDimensional ℝ E] [CompleteSpace F]
  [CompleteSpace F'] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

namespace FirstOrder

variable {D : FirstOrder 𝕜 E F F'}

/-! ### The product rule for the closed operator -/

omit [MeasurableSpace E] [BorelSpace E] [NormedSpace ℝ F'] [IsScalarTower ℝ 𝕜 F']
  [FiniteDimensional ℝ E] [CompleteSpace F] [CompleteSpace F'] in
theorem continuous_symbolAt (D : FirstOrder 𝕜 E F F') : Continuous D.symbolAt := by
  refine LipschitzWith.continuous (K := ‖D.symbol‖₊) (LipschitzWith.of_dist_le_mul fun ξ η => ?_)
  rw [dist_eq_norm, dist_eq_norm, sub_eq_add_neg, ← symbolAt_neg, ← symbolAt_add,
    ← sub_eq_add_neg]
  exact D.norm_symbolAt_le _

omit [NormedSpace ℝ F'] [IsScalarTower ℝ 𝕜 F'] [CompleteSpace F] [CompleteSpace F']
  [μ.IsAddHaarMeasure] in
/-- The field of linear maps `σ(dχ)` for a Lipschitz function `χ` is bounded. -/
theorem memLp_symbolAt_fderiv (D : FirstOrder 𝕜 E F F') {χ : E → ℝ} {C : ℝ≥0}
    (hχ : LipschitzWith C χ) : MemLp (fun x => D.symbolAt (fderiv ℝ χ x)) ∞ μ := by
  refine memLp_top_of_bound (D.continuous_symbolAt.comp_aestronglyMeasurable
    (measurable_fderiv ℝ χ).aestronglyMeasurable) (‖D.symbol‖ * C)
    (Eventually.of_forall fun x => (D.norm_symbolAt_le _).trans ?_)
  gcongr
  exact norm_fderiv_le_of_lipschitz ℝ hχ

/-- **The product rule for the closed operator**: `D (χ u) = χ D u + σ(dχ) u` for every element `u`
of the domain and every bounded Lipschitz function `χ`. -/
theorem smulLp_mem_graph_closedOp (hD : D.IsLocallyBounded μ) {u : Lp F 2 μ} {w : Lp F' 2 μ}
    (h : (u, w) ∈ (D.closedOp μ).graph) {χ : E → ℝ} {C : ℝ≥0} (hχ : LipschitzWith C χ)
    (hb : MemLp χ ∞ μ) :
    (smulLp 𝕜 χ hb u, smulLp 𝕜 χ hb w + multLp _ (D.memLp_symbolAt_fderiv hχ) u) ∈
      (D.closedOp μ).graph := by
  let Φ : Lp F 2 μ × Lp F' 2 μ → Lp F 2 μ × Lp F' 2 μ := fun p =>
    (smulLp 𝕜 χ hb p.1, smulLp 𝕜 χ hb p.2 + multLp _ (D.memLp_symbolAt_fderiv hχ) p.1)
  have hΦ : Continuous Φ := by fun_prop
  have hcl : IsClosed (Φ ⁻¹' ((D.closedOp μ).graph : Set (Lp F 2 μ × Lp F' 2 μ))) :=
    IsClosed.preimage hΦ (isClosed_closedOp hD)
  have h0 : (u, w) ∈ closure ((D.testOp μ).graph : Set (Lp F 2 μ × Lp F' 2 μ)) := by
    rw [← Submodule.topologicalClosure_coe,
      (isClosable_testOp hD).graph_closure_eq_closure_graph]
    exact h
  refine closure_minimal (fun p hp => ?_) hcl h0
  obtain ⟨φ, hφ, hφc, h1, h2⟩ := mem_graph_testOp_iff.1 hp
  refine mem_graph_closedOp_of_hasWeakFDeriv hD
    ((HasWeakFDeriv.of_contDiff (hφ.of_le (by simp))).lipschitz_smul
      hχ.locallyLipschitz.locallyLipschitzOn) ?_ ?_
  · filter_upwards [coeFn_smulLp 𝕜 hb p.1, h1] with x h3 h4
    rw [h3, h4]
  · filter_upwards [Lp.coeFn_add (smulLp 𝕜 χ hb p.2) (multLp _ (D.memLp_symbolAt_fderiv hχ) p.1),
      coeFn_smulLp 𝕜 hb p.2, coeFn_multLp (D.memLp_symbolAt_fderiv hχ) p.1, h1, h2]
      with x h3 h4 h5 h6 h7
    rw [h3, Pi.add_apply, h4, h5, h6, h7, applyWith_smul]
    rfl

/-- The product rule for the closed operator, for any representatives. -/
theorem smul_mem_graph_closedOp (hD : D.IsLocallyBounded μ) {u u₁ : Lp F 2 μ} {w w₁ : Lp F' 2 μ}
    (h : (u, w) ∈ (D.closedOp μ).graph) {χ : E → ℝ} {C : ℝ≥0} (hχ : LipschitzWith C χ)
    (hb : MemLp χ ∞ μ) (hu : u₁ =ᵐ[μ] fun x => χ x • u x)
    (hw : w₁ =ᵐ[μ] fun x => χ x • w x + D.symbolAt (fderiv ℝ χ x) (u x)) :
    (u₁, w₁) ∈ (D.closedOp μ).graph := by
  convert smulLp_mem_graph_closedOp hD h hχ hb using 2
  · exact Lp.ext (hu.trans (coeFn_smulLp 𝕜 hb u).symm)
  · refine Lp.ext (hw.trans ?_)
    filter_upwards [Lp.coeFn_add (smulLp 𝕜 χ hb w) (multLp _ (D.memLp_symbolAt_fderiv hχ) u),
      coeFn_smulLp 𝕜 hb w, coeFn_multLp (D.memLp_symbolAt_fderiv hχ) u] with x h3 h4 h5
    rw [h3, Pi.add_apply, h4, h5]

/-- The operator depends only on the values of the potential on the function `u`. -/
theorem mem_graph_closedOp_congr {D' : FirstOrder 𝕜 E F F'} (hD : D.IsLocallyBounded μ)
    (hD' : D'.IsLocallyBounded μ) (hs : D'.symbol = D.symbol) {u : Lp F 2 μ} {w : Lp F' 2 μ}
    (hV : ∀ᵐ x ∂μ, D'.potential x (u x) = D.potential x (u x))
    (h : (u, w) ∈ (D.closedOp μ).graph) : (u, w) ∈ (D'.closedOp μ).graph := by
  rw [mem_graph_closedOp_iff hD] at h
  refine (mem_graph_closedOp_iff hD').2 fun ψ hψ hψc => (h ψ hψ hψc).trans ?_
  refine integral_congr_ae (hV.mono fun x hx => ?_)
  have h1 : D'.formalAdjoint.symbol = D.formalAdjoint.symbol := by
    simp only [formalAdjoint, symbolAt, hs]
  simp only [apply_apply, inner_add_left, formalAdjoint_potential, h1,
    ContinuousLinearMap.adjoint_inner_left, hx]

end FirstOrder

/-! ### Quadratic partitions of unity -/

/-- The real functions `χ j` form a quadratic partition of unity on the open set `U`: the family is
locally finite on `U`, and `∑ j, χ j ^ 2 = 1` there. -/
structure IsQuadraticPartition {ι X : Type*} [TopologicalSpace X] (χ : ι → X → ℝ) (U : Set X) :
    Prop where
  isOpen : IsOpen U
  locallyFinite : ∀ x ∈ U, ∃ t ∈ 𝓝 x, {j | ∃ y ∈ t, χ j y ≠ 0}.Finite
  finsum_sq : ∀ x ∈ U, ∑ᶠ j, χ j x ^ 2 = 1

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
/-- At a point where all functions of a quadratic partition are differentiable,
`∑ j, χ j • dχ j = 0`. -/
theorem IsQuadraticPartition.exists_finset {ι : Type*} {χ : ι → E → ℝ} {U : Set E}
    (h : IsQuadraticPartition χ U) {x : E} (hx : x ∈ U) (hd : ∀ j, DifferentiableAt ℝ (χ j) x) :
    ∃ s : Finset ι, (∀ j ∉ s, χ j x = 0 ∧ fderiv ℝ (χ j) x = 0) ∧ ∑ j ∈ s, χ j x ^ 2 = 1 ∧
      ∑ j ∈ s, χ j x • fderiv ℝ (χ j) x = 0 := by
  obtain ⟨t, ht, hfin⟩ := h.locallyFinite x hx
  set s := hfin.toFinset
  have hs (y : E) (hy : y ∈ t) (j : ι) (hj : j ∉ s) : χ j y = 0 := by
    by_contra h0
    exact hj (hfin.mem_toFinset.2 ⟨y, hy, h0⟩)
  have hsum (y : E) (hy : y ∈ t) (hyU : y ∈ U) : ∑ j ∈ s, χ j y ^ 2 = 1 := by
    rw [← h.finsum_sq y hyU]
    refine (finsum_eq_sum_of_support_subset _ fun j hj => ?_).symm
    by_contra h0
    exact hj (by simp [hs y hy j h0])
  refine ⟨s, fun j hj => ⟨hs x (mem_of_mem_nhds ht) j hj, ?_⟩, hsum x (mem_of_mem_nhds ht) hx, ?_⟩
  · have h1 : χ j =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [ht] with y hy using hs y hy j hj
    rw [h1.fderiv_eq]
    exact fderiv_const_apply _
  · have h1 : (fun y => ∑ j ∈ s, χ j y ^ 2) =ᶠ[𝓝 x] fun _ => 1 := by
      filter_upwards [ht, h.isOpen.mem_nhds hx] with y hy hyU using hsum y hy hyU
    have h2 : HasFDerivAt (fun y => ∑ j ∈ s, χ j y ^ 2)
        (∑ j ∈ s, (2 * χ j x) • fderiv ℝ (χ j) x) x := by
      refine HasFDerivAt.fun_sum fun j _ => ?_
      simpa using (hd j).hasFDerivAt.pow 2
    have h3 := h2.unique ((hasFDerivAt_const (1 : ℝ) x).congr_of_eventuallyEq h1)
    have h4 : (2 : ℝ) • ∑ j ∈ s, χ j x • fderiv ℝ (χ j) x = 0 := by
      rw [← h3, Finset.smul_sum]
      exact Finset.sum_congr rfl fun j _ => smul_smul _ _ _
    exact (smul_eq_zero.1 h4).resolve_left two_ne_zero

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [NormedSpace ℝ E] in
/-- The functions of a quadratic partition are bounded by `1`. -/
theorem IsQuadraticPartition.norm_le_one {ι : Type*} {χ : ι → E → ℝ} {U : Set E}
    (h : IsQuadraticPartition χ U) {x : E} (hx : x ∈ U) (j : ι) : ‖χ j x‖ ≤ 1 := by
  obtain ⟨t, ht, hfin⟩ := h.locallyFinite x hx
  have h1 : (Function.support fun j => χ j x ^ 2).Finite :=
    hfin.subset fun j hj => ⟨x, mem_of_mem_nhds ht, fun h0 => hj (by simp [h0])⟩
  have h2 := single_le_finsum j h1 fun j => sq_nonneg (χ j x)
  rw [h.finsum_sq x hx, ← sq_abs] at h2
  exact (sq_le_one_iff₀ (abs_nonneg _)).1 h2

omit [FiniteDimensional ℝ E] [NormedSpace ℝ E] [μ.IsAddHaarMeasure] in
theorem IsQuadraticPartition.memLp_top {ι : Type*} {χ : ι → E → ℝ}
    {U : Set E} (h : IsQuadraticPartition χ U) (hU : ∀ᵐ x ∂μ, x ∈ U) (hχ : ∀ j, Continuous (χ j))
    (j : ι) : MemLp (χ j) ∞ μ :=
  memLp_top_of_bound (hχ j).aestronglyMeasurable 1 (hU.mono fun _ hx => h.norm_le_one hx j)

namespace FirstOrder

variable {D : FirstOrder 𝕜 E F F'}

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [CompleteSpace F]
  [CompleteSpace F'] in
/-- The localisation formula at one point. -/
theorem sum_norm_sq_smul_add {ι : Type*} (D : FirstOrder 𝕜 E F F') {s : Finset ι} {a : ι → ℝ}
    {ξ : ι → E →L[ℝ] ℝ} (h1 : ∑ j ∈ s, a j ^ 2 = 1) (h2 : ∑ j ∈ s, a j • ξ j = 0) (v : F) (w : F') :
    ∑ j ∈ s, ‖a j • w + D.symbolAt (ξ j) v‖ ^ 2 = ‖w‖ ^ 2 + ∑ j ∈ s, ‖D.symbolAt (ξ j) v‖ ^ 2 := by
  have h3 : ∑ j ∈ s, RCLike.re ⟪a j • w, D.symbolAt (ξ j) v⟫_𝕜 = 0 := by
    have h4 : ∑ j ∈ s, ⟪a j • w, D.symbolAt (ξ j) v⟫_𝕜 =
        ⟪w, D.symbolAt (∑ j ∈ s, a j • ξ j) v⟫_𝕜 := by
      rw [symbolAt_sum, sum_apply, inner_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [symbolAt_smul, smul_apply, inner_smul_right, RCLike.real_smul_eq_coe_smul (K := 𝕜),
        inner_smul_left, RCLike.conj_ofReal]
    rw [← map_sum, h4, h2, symbolAt_zero, zero_apply, inner_zero_right, map_zero]
  simp only [norm_add_sq (𝕜 := 𝕜), norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, h1, ← Finset.mul_sum, h3]
  ring

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [CompleteSpace F]
  [CompleteSpace F'] in
/-- The localisation formula at one point, for a quadratic partition of unity. -/
theorem tsum_eNorm_sq_smul_add {ι : Type*} (D : FirstOrder 𝕜 E F F') {χ : ι → E → ℝ} {U : Set E}
    (h : IsQuadraticPartition χ U) {x : E} (hx : x ∈ U) (hd : ∀ j, DifferentiableAt ℝ (χ j) x)
    (v : F) (w : F') :
    ∑' j, ‖χ j x • w + D.symbolAt (fderiv ℝ (χ j) x) v‖ₑ ^ 2 =
      ‖w‖ₑ ^ 2 + ∑' j, ‖D.symbolAt (fderiv ℝ (χ j) x) v‖ₑ ^ 2 := by
  obtain ⟨s, hs, h1, h2⟩ := h.exists_finset hx hd
  have e1 (a : F') : ‖a‖ₑ ^ 2 = ENNReal.ofReal (‖a‖ ^ 2) := by
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  rw [tsum_eq_sum (s := s) fun j hj => by simp [hs j hj],
    tsum_eq_sum (s := s) fun j hj => by simp [hs j hj]]
  simp only [e1]
  rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity,
    ← ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity,
    ← ENNReal.ofReal_add (by positivity) (by positivity), D.sum_norm_sq_smul_add h1 h2]

omit [NormedSpace ℝ F'] [IsScalarTower ℝ 𝕜 F'] [CompleteSpace F] [CompleteSpace F']
  [μ.IsAddHaarMeasure] in
theorem aestronglyMeasurable_symbolAt_fderiv (D : FirstOrder 𝕜 E F F') (χ : E → ℝ) {u : E → F}
    (hu : AEStronglyMeasurable u μ) :
    AEStronglyMeasurable (fun x => D.symbolAt (fderiv ℝ χ x) (u x)) μ :=
  (measurable_fderiv ℝ χ).aestronglyMeasurable.symbolAt D hu

omit [CompleteSpace F] [CompleteSpace F'] in
/-- **The localisation formula** (IMS formula) with a weight `g`. By
`FirstOrder.smul_mem_graph_closedOp` the terms on the left are the integrals of `g |D (χ j u)|²` if
`u` is in the domain and `D u = w`. -/
theorem tsum_lintegral_eNorm_sq_smul {ι : Type*} [Countable ι] (D : FirstOrder 𝕜 E F F')
    {χ : ι → E → ℝ} {U : Set E} (h : IsQuadraticPartition χ U) (hU : ∀ᵐ x ∂μ, x ∈ U)
    (hχ : ∀ j, ∃ C, LipschitzWith C (χ j)) {g : E → ℝ≥0∞} (hg : AEMeasurable g μ) {u : E → F}
    {w : E → F'} (hu : AEStronglyMeasurable u μ) (hw : AEStronglyMeasurable w μ) :
    ∑' j, ∫⁻ x, g x * ‖χ j x • w x + D.symbolAt (fderiv ℝ (χ j) x) (u x)‖ₑ ^ 2 ∂μ =
      ∫⁻ x, g x * ‖w x‖ₑ ^ 2 ∂μ +
        ∑' j, ∫⁻ x, g x * ‖D.symbolAt (fderiv ℝ (χ j) x) (u x)‖ₑ ^ 2 ∂μ := by
  have hd : ∀ᵐ x ∂μ, ∀ j, DifferentiableAt ℝ (χ j) x :=
    ae_all_iff.2 fun j => (hχ j).choose_spec.ae_differentiableAt
  have m1 (j) := D.aestronglyMeasurable_symbolAt_fderiv (χ j) hu
  have m2 (j) : AEStronglyMeasurable (fun x => χ j x • w x +
      D.symbolAt (fderiv ℝ (χ j) x) (u x)) μ :=
    ((hχ j).choose_spec.continuous.aestronglyMeasurable.smul hw).add (m1 j)
  have m3 (j) : AEMeasurable (fun x => g x * ‖χ j x • w x +
      D.symbolAt (fderiv ℝ (χ j) x) (u x)‖ₑ ^ 2) μ := hg.mul ((m2 j).eNorm.pow_const 2)
  have m4 (j) : AEMeasurable (fun x => g x * ‖D.symbolAt (fderiv ℝ (χ j) x) (u x)‖ₑ ^ 2) μ :=
    hg.mul ((m1 j).eNorm.pow_const 2)
  have m5 : AEMeasurable (fun x => g x * ‖w x‖ₑ ^ 2) μ := hg.mul (hw.eNorm.pow_const 2)
  rw [← lintegral_tsum m3, ← lintegral_tsum m4, ← lintegral_add_left' m5]
  refine lintegral_congr_ae ?_
  filter_upwards [hU, hd] with x hx hdx
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_left, D.tsum_eNorm_sq_smul_add h hx hdx, mul_add]

omit [CompleteSpace F] [CompleteSpace F'] in
/-- The localisation formula for a finite partition:
`∑ j, ‖D (χ j u)‖² = ‖D u‖² + ∑ j, ‖σ(dχ j) u‖²` in `L²`. -/
theorem sum_norm_sq_smulLp {ι : Type*} [Fintype ι] (D : FirstOrder 𝕜 E F F') {χ : ι → E → ℝ}
    {U : Set E} (h : IsQuadraticPartition χ U) (hU : ∀ᵐ x ∂μ, x ∈ U) {C : ι → ℝ≥0}
    (hχ : ∀ j, LipschitzWith (C j) (χ j)) (hb : ∀ j, MemLp (χ j) ∞ μ) (u : Lp F 2 μ)
    (w : Lp F' 2 μ) :
    ∑ j, ‖smulLp 𝕜 (χ j) (hb j) w + multLp _ (D.memLp_symbolAt_fderiv (hχ j)) u‖ ^ 2 =
      ‖w‖ ^ 2 + ∑ j, ‖multLp _ (D.memLp_symbolAt_fderiv (μ := μ) (hχ j)) u‖ ^ 2 := by
  have h1 := D.tsum_lintegral_eNorm_sq_smul h hU (fun j => ⟨C j, hχ j⟩) (g := fun _ => 1)
    aemeasurable_const (Lp.aestronglyMeasurable u) (Lp.aestronglyMeasurable w)
  have e1 {G : Type _} [NormedAddCommGroup G] (v : Lp G 2 μ) :
      ENNReal.ofReal (‖v‖ ^ 2) = ∫⁻ x, 1 * ‖v x‖ₑ ^ 2 ∂μ := by
    simp only [one_mul]
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, Lp.eNorm_def,
      eLpNorm_two_sq (Lp.aestronglyMeasurable v)]
  have e2 (j) : ENNReal.ofReal
      (‖smulLp 𝕜 (χ j) (hb j) w + multLp _ (D.memLp_symbolAt_fderiv (hχ j)) u‖ ^ 2) =
        ∫⁻ x, 1 * ‖χ j x • w x + D.symbolAt (fderiv ℝ (χ j) x) (u x)‖ₑ ^ 2 ∂μ := by
    rw [e1]
    refine lintegral_congr_ae ?_
    filter_upwards [Lp.coeFn_add (smulLp 𝕜 (χ j) (hb j) w)
      (multLp _ (D.memLp_symbolAt_fderiv (hχ j)) u), coeFn_smulLp 𝕜 (hb j) w,
      coeFn_multLp (D.memLp_symbolAt_fderiv (hχ j)) u] with x h3 h4 h5
    rw [h3, Pi.add_apply, h4, h5]
  have e3 (j) : ENNReal.ofReal (‖multLp _ (D.memLp_symbolAt_fderiv (μ := μ) (hχ j)) u‖ ^ 2) =
        ∫⁻ x, 1 * ‖D.symbolAt (fderiv ℝ (χ j) x) (u x)‖ₑ ^ 2 ∂μ := by
    rw [e1]
    refine lintegral_congr_ae ?_
    filter_upwards [coeFn_multLp (D.memLp_symbolAt_fderiv (hχ j)) u] with x h5
    rw [h5]
  simp only [← e1, ← e2, ← e3, tsum_fintype] at h1
  rwa [← ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity,
    ← ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity,
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_eq_ofReal_iff (by positivity) (by positivity)] at h1

/-- **Localised counting.** Let `χ j` be a finite quadratic partition of unity of Lipschitz
functions with `∑ j, |σ(dχ j) v|² ≤ C |v|²`, and `D' j` operators with the symbol of `D`, whose
potentials agree with that of `D` where `χ j ≠ 0`. Then the number of eigenvalues of `D† D` below
`Λ` is at most the sum of the numbers for `D' j` and `Λ + C`. -/
theorem count_closedOp_le_sum {ι : Type*} [Fintype ι] (hD : D.IsLocallyBounded μ)
    {χ : ι → E → ℝ} {U : Set E} (h : IsQuadraticPartition χ U) (hU : ∀ᵐ x ∂μ, x ∈ U)
    (hχ : ∀ j, ∃ C, LipschitzWith C (χ j)) {D' : ι → FirstOrder 𝕜 E F F'}
    (hD' : ∀ j, (D' j).IsLocallyBounded μ) (hs : ∀ j, (D' j).symbol = D.symbol)
    (hV : ∀ j x, χ j x ≠ 0 → (D' j).potential x = D.potential x) {C : ℝ}
    (hC : ∀ᵐ x ∂μ, ∀ v, ∑ j, ‖D.symbolAt (fderiv ℝ (χ j) x) v‖ ^ 2 ≤ C * ‖v‖ ^ 2) (Λ : ℝ) :
    (D.closedOp μ).count Λ ≤ ∑ j, ((D' j).closedOp μ).count (Λ + C) := by
  choose L hL using hχ
  have hb (j) := h.memLp_top hU (fun j => (hL j).continuous) j
  set J : ι → Lp F 2 μ →L[𝕜] Lp F 2 μ := fun j => smulLp 𝕜 (χ j) (hb j)
  -- the localised elements of the domain
  have hgr (u : (D.closedOp μ).domain) (j : ι) : (J j u, smulLp 𝕜 (χ j) (hb j) (D.closedOp μ u) +
      multLp _ (D.memLp_symbolAt_fderiv (hL j)) (u : Lp F 2 μ)) ∈ ((D' j).closedOp μ).graph := by
    refine mem_graph_closedOp_congr hD (hD' j) (hs j) ?_
      (smulLp_mem_graph_closedOp hD (LinearPMap.mem_graph _ u) (hL j) (hb j))
    filter_upwards [coeFn_smulLp 𝕜 (hb j) (u : Lp F 2 μ)] with x hx
    rw [hx]
    by_cases h0 : χ j x = 0
    · simp [h0]
    · rw [hV j x h0]
  have hdom (u : (D.closedOp μ).domain) (j : ι) : J j u ∈ ((D' j).closedOp μ).domain :=
    LinearPMap.mem_domain_of_mem_graph (hgr u j)
  have hval (u : (D.closedOp μ).domain) (j : ι) : (D' j).closedOp μ ⟨J j u, hdom u j⟩ =
      smulLp 𝕜 (χ j) (hb j) (D.closedOp μ u) +
        multLp _ (D.memLp_symbolAt_fderiv (hL j)) (u : Lp F 2 μ) :=
    LinearPMap.mem_graph_snd_inj _ (LinearPMap.mem_graph _ ⟨J j u, hdom u j⟩) (hgr u j) rfl
  refine LinearPMap.count_le_sum (fun j => (D' j).closedOp μ) (fun j => (J j).toLinearMap) C
    (fun u => ?_) hdom fun u => ?_
  · simp only [ContinuousLinearMap.coe_coe, ← Lp.integral_norm_sq_eq]
    rw [← integral_finsetSum _ fun j _ => Lp.integrable_norm_sq _]
    refine integral_congr_ae ?_
    filter_upwards [hU, ae_all_iff.2 fun j => coeFn_smulLp 𝕜 (hb j) (u : Lp F 2 μ)] with x hx hx'
    simp only [J, hx', norm_smul, mul_pow, ← Finset.sum_mul, Real.norm_eq_abs, sq_abs]
    rw [← finsum_eq_sum_of_fintype, h.finsum_sq x hx, one_mul]
  · simp only [ContinuousLinearMap.coe_coe, hval]
    rw [D.sum_norm_sq_smulLp h hU hL hb]
    gcongr
    simp only [← Lp.integral_norm_sq_eq]
    rw [← integral_finsetSum _ fun j _ => Lp.integrable_norm_sq _, ← integral_const_mul]
    refine integral_mono_ae (integrable_finsetSum _ fun j _ => Lp.integrable_norm_sq _)
      ((Lp.integrable_norm_sq (u : Lp F 2 μ)).const_mul C) ?_
    filter_upwards [hC, ae_all_iff.2 fun j => coeFn_multLp
      (D.memLp_symbolAt_fderiv (μ := μ) (hL j)) (u : Lp F 2 μ)] with x hx hx'
    simpa only [hx'] using hx ((u : Lp F 2 μ) x)

/-! ### A cut-off argument for zero vectors -/

/-- **Cut-off argument.** Let `η` be in the domain of the adjoint with `D† η = 0`, and `v` a
function with a weak derivative such that `|v x| ≤ C (1 + |x|) |g x|` with `g` in `L²`. If `D v` is
square integrable on bounded sets and `⟪η, D v⟫` is integrable, then `∫ ⟪η, D v⟫ = 0`. -/
theorem integral_inner_applyWith_eq_zero (hD : D.IsLocallyBounded μ) {η : Lp F' 2 μ}
    (hη : (η, 0) ∈ (D.formalAdjoint.closedOp μ).graph) {v : E → F} {v' : E → E →L[ℝ] F}
    (hv : HasWeakFDeriv univ v v' μ) {G : Type*} [NormedAddCommGroup G] {g : E → G}
    (hg : MemLp g 2 μ) {C : ℝ≥0} (hvg : ∀ᵐ x ∂μ, ‖v x‖ ≤ C * (1 + ‖x‖) * ‖g x‖)
    (hw : ∀ k : ℕ, MemLp (D.applyWith v v') 2 (μ.restrict (ball 0 (k + 1))))
    (hi : Integrable (fun x => ⟪η x, D.applyWith v v' x⟫_𝕜) μ) :
    ∫ x, ⟪η x, D.applyWith v v' x⟫_𝕜 ∂μ = 0 := by
  obtain ⟨χ, B, hχ, hχc, hχI, hχ1, hχ0, hχd⟩ := exists_cutoff_seq E
  have hvm : AEStronglyMeasurable v μ := by
    rw [← Measure.restrict_univ (μ := μ)]
    exact hv.locallyIntegrableOn.aestronglyMeasurable
  have hwm : AEStronglyMeasurable (D.applyWith v v') μ := by
    rw [← Measure.restrict_univ (μ := μ)]
    exact (hD.locallyIntegrableOn_applyWith hv).aestronglyMeasurable
  have hdm (k : ℕ) : AEStronglyMeasurable (fun x => D.symbolAt (fderiv ℝ (χ k) x) (v x)) μ :=
    D.aestronglyMeasurable_symbolAt_fderiv _ hvm
  -- the bound of the term with the derivative
  have hbd : ∀ᵐ x ∂μ, ∀ k : ℕ, ‖D.symbolAt (fderiv ℝ (χ k) x) (v x)‖ ≤
      ‖D.symbol‖ * C * (3 * B) * ‖g x‖ := by
    filter_upwards [hvg] with x hx k
    calc ‖D.symbolAt (fderiv ℝ (χ k) x) (v x)‖
        ≤ ‖D.symbol‖ * ‖fderiv ℝ (χ k) x‖ * ‖v x‖ := D.norm_symbolAt_apply_le _ _
      _ ≤ ‖D.symbol‖ * ‖fderiv ℝ (χ k) x‖ * (C * (1 + ‖x‖) * ‖g x‖) := by gcongr
      _ = ‖D.symbol‖ * C * ((1 + ‖x‖) * ‖fderiv ℝ (χ k) x‖) * ‖g x‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (mul_norm_fderiv_cutoff_le hχ0 hχd k x) (by positivity)) (norm_nonneg _)
  -- the products with the cut-off functions are in the domain
  have m1 (k : ℕ) : MemLp (fun x => χ k x • v x) 2 μ := by
    refine hg.of_le_mul (c := C * (1 + 2 * (k + 1)))
      ((hχ k).continuous.aestronglyMeasurable.smul hvm) ?_
    filter_upwards [hvg] with x hx
    rcases lt_or_ge (2 * ((k : ℝ) + 1)) ‖x‖ with h1 | h1
    · rw [hχ0 k x h1.le, zero_smul, norm_zero]
      positivity
    · rw [norm_smul, Real.norm_of_nonneg (hχI k x).1]
      refine (mul_le_of_le_one_left (norm_nonneg _) (hχI k x).2).trans (hx.trans ?_)
      gcongr
  have m2 (k : ℕ) : MemLp (fun x => χ k x • D.applyWith v v' x) 2 μ := by
    have h1 : (fun x => χ k x • D.applyWith v v' x) =
        (ball (0 : E) ((2 * k + 2 : ℕ) + 1)).indicator fun x => χ k x • D.applyWith v v' x := by
      refine (indicator_eq_self.2 fun x hx => ?_).symm
      rw [mem_ball_zero_iff]
      by_contra h2
      push_cast at h2
      exact hx (by simp only [hχ0 k x (by linarith), zero_smul])
    rw [h1, memLp_indicator_iff_restrict measurableSet_ball.nullMeasurableSet]
    refine (hw (2 * k + 2)).of_le_mul (c := 1)
      ((hχ k).continuous.aestronglyMeasurable.smul (hw _).aestronglyMeasurable)
      (Eventually.of_forall fun x => ?_)
    rw [norm_smul, Real.norm_of_nonneg (hχI k x).1]
    gcongr
    exact (hχI k x).2
  have m3 (k : ℕ) : MemLp (fun x => D.symbolAt (fderiv ℝ (χ k) x) (v x)) 2 μ :=
    hg.of_le_mul (hdm k) (hbd.mono fun x hx => hx k)
  have h0 (k : ℕ) : ∫ x, ⟪η x, χ k x • D.applyWith v v' x +
      D.symbolAt (fderiv ℝ (χ k) x) (v x)⟫_𝕜 ∂μ = 0 := by
    have h1 : ((m1 k).toLp _, ((m2 k).add (m3 k)).toLp _) ∈ (D.closedOp μ).graph := by
      refine mem_graph_closedOp_of_hasWeakFDeriv hD (hv.smooth_smul (hχ k)) (m1 k).coeFn_toLp ?_
      filter_upwards [((m2 k).add (m3 k)).coeFn_toLp] with x hx
      rw [hx, applyWith_smul]
      rfl
    have h2 : ⟪η, ((m2 k).add (m3 k)).toLp _⟫_𝕜 = 0 := by
      rw [← inner_conj_symm, inner_eq_inner_of_mem_graph hD h1 hη, inner_zero_right, map_zero]
    rw [L2.inner_def] at h2
    refine Eq.trans (integral_congr_ae ?_) h2
    filter_upwards [((m2 k).add (m3 k)).coeFn_toLp] with x hx
    rw [hx]
    rfl
  -- the limit
  have hηg : Integrable (fun x => ‖η x‖ * (‖D.symbol‖ * C * (3 * B) * ‖g x‖)) μ :=
    MemLp.integrable_mul (Lp.memLp η).norm (hg.norm.const_mul _)
  have hlim := tendsto_integral_of_dominated_convergence (μ := μ)
    (F := fun k x => ⟪η x, χ k x • D.applyWith v v' x + D.symbolAt (fderiv ℝ (χ k) x) (v x)⟫_𝕜)
    (f := fun x => ⟪η x, D.applyWith v v' x⟫_𝕜) _
    (fun k => (Lp.aestronglyMeasurable η).inner (((hχ k).continuous.aestronglyMeasurable.smul
      hwm).add (hdm k))) (hi.norm.add hηg) (fun k => ?_) (Eventually.of_forall fun x => ?_)
  · simp only [h0] at hlim
    exact tendsto_nhds_unique hlim tendsto_const_nhds
  · filter_upwards [hbd] with x hx
    rw [inner_add_right]
    refine (norm_add_le _ _).trans (add_le_add ?_ ((norm_inner_le_norm _ _).trans ?_))
    · rw [RCLike.real_smul_eq_coe_smul (K := 𝕜), inner_smul_right, norm_mul, RCLike.norm_ofReal,
        abs_of_nonneg (hχI k x).1]
      exact mul_le_of_le_one_left (norm_nonneg _) (hχI k x).2
    · exact mul_le_mul_of_nonneg_left (hx k) (norm_nonneg _)
  · refine tendsto_const_nhds.congr' ?_
    obtain ⟨N, hN⟩ := exists_nat_gt ‖x‖
    filter_upwards [eventually_ge_atTop N] with k hk
    have h1 : ‖x‖ < k + 1 := hN.trans ((Nat.cast_le.2 hk).trans_lt (lt_add_one _))
    rw [hχ1 k x h1.le, fderiv_cutoff_eq_zero hχ1 h1, one_smul, symbolAt_zero, zero_apply, add_zero]

/-- The cut-off argument for `v = M u` with `D u = 0`, `D` elliptic and a field `M` of linear maps
of class `C¹` with `|M x| ≤ C (1 + |x|)`. Because of `D u = 0`, the function `D (M u)` is the
commutator of `D` and `M`, applied to `u`. -/
theorem IsElliptic.integral_inner_commutator_eq_zero {K : ℝ≥0} (h : D.IsElliptic K μ)
    (hD : D.IsLocallyBounded μ) {u : Lp F 2 μ} (hu : (u, 0) ∈ (D.closedOp μ).graph) {η : Lp F' 2 μ}
    (hη : (η, 0) ∈ (D.formalAdjoint.closedOp μ).graph) {M : E → F →L[𝕜] F} (hM : ContDiff ℝ 1 M)
    {C : ℝ≥0} (hMC : ∀ x, ‖M x‖ ≤ C * (1 + ‖x‖)) :
    ∃ v', HasWeakFDeriv univ (fun x => M x (u x)) v' μ ∧
      (Integrable (fun x => ⟪η x, D.applyWith (fun x => M x (u x)) v' x⟫_𝕜) μ →
        ∫ x, ⟪η x, D.applyWith (fun x => M x (u x)) v' x⟫_𝕜 ∂μ = 0) := by
  obtain ⟨u', hu', -, hloc⟩ := h.exists_hasWeakFDeriv hD hu
  have hMR : ContDiff ℝ 1 fun x => (M x).restrictScalars ℝ :=
    (ContinuousLinearMap.restrictScalarsL 𝕜 F F ℝ ℝ).contDiff.comp hM
  have hv := hu'.clm_apply hMR
  refine ⟨_, hv, integral_inner_applyWith_eq_zero hD hη hv (Lp.memLp u) (C := C)
    (Eventually.of_forall fun x => ?_) fun k => ?_⟩
  · refine ((M x).le_opNorm _).trans ?_
    gcongr
    exact hMC x
  · have := FiniteDimensional.proper_real E
    have hK := isCompact_closedBall (0 : E) (k + 1)
    obtain ⟨A, hA⟩ := hK.exists_bound_of_continuousOn hMR.continuous.continuousOn
    obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn
      (hMR.continuous_fderiv one_ne_zero).continuousOn
    have hu2 : MemLp u 2 (μ.restrict (ball 0 (k + 1))) := (Lp.memLp u).restrict _
    have hmem := (ae_restrict_mem (μ := μ) (measurableSet_ball (x := (0 : E))
      (ε := (k : ℝ) + 1))).mono fun x hx => ball_subset_closedBall hx
    refine hD.memLp_applyWith_restrict hK measurableSet_ball ball_subset_closedBall ?_
      (MemLp.add ?_ ?_)
    · refine hu2.of_le_mul (c := A)
        ((ContinuousLinearMap.id 𝕜 (F →L[𝕜] F)).aestronglyMeasurable_comp₂
          hM.continuous.aestronglyMeasurable hu2.aestronglyMeasurable) (hmem.mono fun x hx => ?_)
      exact ContinuousLinearMap.le_of_opNorm_le _ (hA x hx) _
    · refine (hloc k).of_le_mul (c := A)
        ((ContinuousLinearMap.compL ℝ E F F).aestronglyMeasurable_comp₂
          hMR.continuous.aestronglyMeasurable (hloc k).aestronglyMeasurable)
        (hmem.mono fun x hx => ?_)
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      gcongr
      exact hA x hx
    · refine hu2.of_le_mul (c := B) ((ContinuousLinearMap.id ℝ
        (F →L[ℝ] E →L[ℝ] F)).aestronglyMeasurable_comp₂ ((ContinuousLinearMap.flipₗᵢ ℝ E F
          F).continuous.comp (hMR.continuous_fderiv one_ne_zero)).aestronglyMeasurable
            hu2.aestronglyMeasurable) (hmem.mono fun x hx => ?_)
      refine ContinuousLinearMap.le_of_opNorm_le _ ?_ _
      rw [ContinuousLinearMap.opNorm_flip]
      exact hB x hx

end FirstOrder
