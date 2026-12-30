/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Operators.CliffordSupercharge
import Geomlib.Operators.HarmonicExample
import Geomlib.Operators.Localisation

/-!
# Inequalities between quadratic forms: from test functions to the form domain

Let `D i` be a finite family of differential operators of first order. The quadratic form
`φ ↦ ∑ i, ‖D i φ‖²` on a set `T` of smooth functions with compact support has a closure: its domain
consists of the functions `u` for which there is a pair `(u, w)` in `FirstOrder.formGraph D T μ`,
the closure of the set of the pairs `(φ, (D i φ))` with `φ ∈ T`. The value at `u` is
`∑ i, ‖w i‖²`.

Let `P` be an operator with the same symbol as one of the operators `D i`, and `a`, `b`
nonnegative continuous functions. We show that an inequality
`c ‖P φ‖² + ∫ a ‖φ‖² ≤ κ ∑ i, ‖D i φ‖² + ∫ b ‖φ‖²` for `φ ∈ T` holds for all `u` in the domain of
the closed form with `∫ b ‖u‖² < ∞`. In particular `u` is in the domain of the closure of `P` and
`∫ a ‖u‖² < ∞`. The functions `a`, `b` and the potentials may be unbounded, and there is no
condition on their growth. The set `T` must be invariant under the multiplication by the smooth
functions with compact support that are invariant under all linear isometries. In dimension 1 these
functions are even, so `T` can be the set of the odd functions.

## Main definitions

* `FirstOrder.formGraph`: the closure of the pairs `(φ, (D i φ))`.

## Main statements

* `FirstOrder.exists_mem_formGraph`: the functions in `T` are in the domain of the closed form.
* `FirstOrder.mem_graph_closedOp_of_mem_formGraph`: the domain of the closed form is contained in
  the domains of the closures of the operators `D i`.
* `FirstOrder.mem_formGraph_univ_iff`: the case of one operator and all test functions.
* `FirstOrder.mem_graph_closedOp_change_potential`: operators with the same symbol.
* `FirstOrder.form_inequality_of_test`: the inequality on the domain of the closed form.
* `MeasureTheory.integrable_of_tendsto_of_integral_le`: a form of Fatou's lemma.
* `FirstOrder.norm_sq_deriv_add_le_oscillator`: the example of the harmonic oscillator on the line.
-/

open MeasureTheory Set Filter Metric
open scoped Topology ContDiff ENNReal NNReal InnerProductSpace
open ContinuousLinearMap (adjoint)

/-- **Fatou's lemma** for real functions: the limit of nonnegative functions with bounded integrals
is integrable. -/
theorem MeasureTheory.integrable_of_tendsto_of_integral_le {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {G : ℕ → α → ℝ} {g : α → ℝ} {R : ℕ → ℝ} {r : ℝ}
    (hG : ∀ k, Integrable (G k) μ) (h0 : ∀ k x, 0 ≤ G k x)
    (hg : ∀ᵐ x ∂μ, Tendsto (fun k => G k x) atTop (𝓝 (g x))) (hR : ∀ k, ∫ x, G k x ∂μ ≤ R k)
    (hr : Tendsto R atTop (𝓝 r)) : Integrable g μ ∧ ∫ x, g x ∂μ ≤ r := by
  have g0 : 0 ≤ᵐ[μ] g := hg.mono fun x hx => ge_of_tendsto' hx fun k => h0 k x
  have gm : AEStronglyMeasurable g μ :=
    aestronglyMeasurable_of_tendsto_ae _ (fun k => (hG k).aestronglyMeasurable) hg
  have r0 : 0 ≤ r := ge_of_tendsto' hr fun k => (integral_nonneg (h0 k)).trans (hR k)
  have h1 : ∫⁻ x, ENNReal.ofReal (g x) ∂μ ≤ ENNReal.ofReal r := by
    calc ∫⁻ x, ENNReal.ofReal (g x) ∂μ
        = ∫⁻ x, liminf (fun k => ENNReal.ofReal (G k x)) atTop ∂μ :=
          lintegral_congr_ae (hg.mono fun x hx =>
            ((ENNReal.continuous_ofReal.tendsto _).comp hx).liminf_eq.symm)
      _ ≤ liminf (fun k => ∫⁻ x, ENNReal.ofReal (G k x) ∂μ) atTop :=
          lintegral_liminf_le' fun k => (hG k).aestronglyMeasurable.aemeasurable.ennreal_ofReal
      _ ≤ liminf (fun k => ENNReal.ofReal (R k)) atTop := by
          refine liminf_le_liminf (Eventually.of_forall fun k => ?_)
          rw [← ofReal_integral_eq_lintegral_ofReal (hG k) (.of_forall (h0 k))]
          exact ENNReal.ofReal_le_ofReal (hR k)
      _ = ENNReal.ofReal r := ((ENNReal.continuous_ofReal.tendsto _).comp hr).liminf_eq
  refine ⟨⟨gm, ?_⟩, ?_⟩
  · rw [hasFiniteIntegral_iff_ofReal g0]
    exact h1.trans_lt ENNReal.ofReal_lt_top
  · rw [integral_eq_lintegral_of_nonneg_ae g0 gm]
    exact ENNReal.toReal_le_of_le_ofReal r0 h1

/-- The square of the norm of an element of `L²` which is given by a function. -/
private theorem norm_sq_eq_integral {α G : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup G] {v : Lp G 2 μ} {f : α → G} (h : v =ᵐ[μ] f) :
    ‖v‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  rw [← Lp.integral_norm_sq_eq]
  exact integral_congr_ae (h.mono fun x hx => by simp only [hx])

namespace FirstOrder

section closure

variable {𝕜 E F F' ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [NormedSpace ℝ F] [IsScalarTower ℝ 𝕜 F]
  [NormedAddCommGroup F'] [InnerProductSpace 𝕜 F'] [MeasurableSpace E]

/-- The closure of the pairs `(φ, (D i φ))` in `L²`, for the smooth functions `φ` with compact
support in the set `T`. A function `u` is in the domain of the closure of the quadratic form
`φ ↦ ∑ i, ‖D i φ‖²` if `(u, w)` belongs to this set for some `w`, and the value of the form is then
`∑ i, ‖w i‖²`. -/
noncomputable def formGraph (D : ι → FirstOrder 𝕜 E F F') (T : Set (E → F)) (μ : Measure E) :
    Set (Lp F 2 μ × (ι → Lp F' 2 μ)) :=
  closure {p : Lp F 2 μ × (ι → Lp F' 2 μ) | ∃ φ ∈ T, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧
    p.1 =ᵐ[μ] φ ∧ ∀ i, p.2 i =ᵐ[μ] (D i).apply φ}

variable [NormedSpace ℝ F'] [IsScalarTower ℝ 𝕜 F'] [FiniteDimensional ℝ E] [CompleteSpace F]
  [CompleteSpace F'] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {D : ι → FirstOrder 𝕜 E F F'} {T : Set (E → F)}

omit [NormedSpace ℝ F'] [IsScalarTower ℝ 𝕜 F'] [CompleteSpace F] [CompleteSpace F']
  [FiniteDimensional ℝ E] in
/-- A test function in `T` belongs to the domain of the closed form. -/
theorem exists_mem_formGraph (hD : ∀ i, (D i).IsLocallyBounded μ) {φ : E → F} (hT : φ ∈ T)
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    ∃ p ∈ formGraph D T μ, p.1 =ᵐ[μ] φ ∧ ∀ i, p.2 i =ᵐ[μ] (D i).apply φ := by
  have h1 : MemLp φ 2 μ := hφ.continuous.memLp_of_hasCompactSupport hc
  have h2 (i : ι) := (hD i).memLp_apply (hφ.of_le (by simp)) hc 2
  exact ⟨(h1.toLp φ, fun i => (h2 i).toLp _), subset_closure ⟨φ, hT, hφ, hc, h1.coeFn_toLp,
    fun i => (h2 i).coeFn_toLp⟩, h1.coeFn_toLp, fun i => (h2 i).coeFn_toLp⟩

/-- The domain of the closed form is contained in the domains of the closures of the operators. -/
theorem mem_graph_closedOp_of_mem_formGraph {i : ι} (hD : (D i).IsLocallyBounded μ)
    {p : Lp F 2 μ × (ι → Lp F' 2 μ)} (hp : p ∈ formGraph D T μ) :
    (p.1, p.2 i) ∈ ((D i).closedOp μ).graph := by
  have h1 : IsClosed ((fun q : Lp F 2 μ × (ι → Lp F' 2 μ) => (q.1, q.2 i)) ⁻¹'
      (((D i).closedOp μ).graph : Set (Lp F 2 μ × Lp F' 2 μ))) :=
    IsClosed.preimage (by fun_prop) (isClosed_closedOp hD)
  refine closure_minimal ?_ h1 hp
  rintro q ⟨φ, -, hφ, hc, h2, h3⟩
  exact LinearPMap.le_graph_of_le (LinearPMap.le_closure _)
    (mem_graph_testOp_iff.2 ⟨φ, hφ, hc, h2, h3 i⟩)

/-- For a single operator and all test functions, the domain of the closed form is the domain of the
closure of the operator. -/
theorem mem_formGraph_univ_iff [Unique ι] (hD : (D default).IsLocallyBounded μ)
    {p : Lp F 2 μ × (ι → Lp F' 2 μ)} :
    p ∈ formGraph D univ μ ↔ (p.1, p.2 default) ∈ ((D default).closedOp μ).graph := by
  refine ⟨mem_graph_closedOp_of_mem_formGraph hD, fun h => ?_⟩
  have h1 : (p.1, p.2 default) ∈
      closure (((D default).testOp μ).graph : Set (Lp F 2 μ × Lp F' 2 μ)) := by
    rw [← Submodule.topologicalClosure_coe,
      (isClosable_testOp hD).graph_closure_eq_closure_graph]
    exact h
  have h2 : Continuous fun q : Lp F 2 μ × Lp F' 2 μ => (q.1, fun _ : ι => q.2) := by fun_prop
  have h3 := map_mem_closure h2 h1 (t := {p : Lp F 2 μ × (ι → Lp F' 2 μ) | ∃ φ ∈ univ,
    ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ p.1 =ᵐ[μ] φ ∧ ∀ i, p.2 i =ᵐ[μ] (D i).apply φ})
    fun q hq => by
      obtain ⟨φ, hφ, hc, h4, h5⟩ := mem_graph_testOp_iff.1 hq
      exact ⟨φ, mem_univ _, hφ, hc, h4, fun i => by rwa [Unique.eq_default i]⟩
  have h4 : p = (p.1, fun _ : ι => p.2 default) :=
    Prod.ext rfl (funext fun i => by rw [Unique.eq_default i])
  rw [h4]
  exact h3

/-- Two operators with the same symbol: if `D u = w` and the function `w + (V' - V) u` is square
integrable, then `u` is in the domain of the closure of `D'` and `D' u = w + (V' - V) u`. -/
theorem mem_graph_closedOp_change_potential {D D' : FirstOrder 𝕜 E F F'}
    (hD : D.IsLocallyBounded μ) (hD' : D'.IsLocallyBounded μ) (hs : D'.symbol = D.symbol)
    {u : Lp F 2 μ} {w w' : Lp F' 2 μ} (h : (u, w) ∈ (D.closedOp μ).graph)
    (hw : w' =ᵐ[μ] fun x => w x + (D'.potential x - D.potential x) (u x)) :
    (u, w') ∈ (D'.closedOp μ).graph := by
  have := FiniteDimensional.proper_real E
  rw [mem_graph_closedOp_iff hD] at h
  refine (mem_graph_closedOp_iff hD').2 fun ψ hψ hψc => ?_
  have h1 : D'.formalAdjoint.symbol = D.formalAdjoint.symbol := by
    simp only [formalAdjoint, symbolAt, hs]
  have hψ2 : MemLp ψ 2 μ := hψ.continuous.memLp_of_hasCompactSupport hψc
  have i1 := hψ2.integrable_inner 𝕜 (Lp.memLp w)
  have i2 := hψ2.integrable_inner 𝕜 (Lp.memLp w')
  have i3 := (hD.formalAdjoint.memLp_apply (hψ.of_le (by simp)) hψc 2).integrable_inner 𝕜
    (Lp.memLp u)
  have h2 : ∀ᵐ x ∂μ, ⟪D'.formalAdjoint.apply ψ x, u x⟫_𝕜 =
      ⟪D.formalAdjoint.apply ψ x, u x⟫_𝕜 + (⟪ψ x, w' x⟫_𝕜 - ⟪ψ x, w x⟫_𝕜) := by
    filter_upwards [hw] with x hx
    simp only [apply_apply, inner_add_left, formalAdjoint_potential, h1,
      ContinuousLinearMap.adjoint_inner_left, hx, inner_add_right, _root_.sub_apply,
      inner_sub_right]
    ring
  have h3 := (integral_congr_ae h2).trans (integral_add i3 (i2.sub i1))
  have h4 := integral_sub i2 i1
  rw [h3.trans (congrArg _ h4), ← h ψ hψ hψc]
  ring

end closure

/-! ### The inequality with a cut-off function -/

section cutoff

variable {𝕜 E F F' ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [NormedSpace ℝ F] [IsScalarTower ℝ 𝕜 F]
  [NormedAddCommGroup F'] [InnerProductSpace 𝕜 F'] [MeasurableSpace E]
  [NormedSpace ℝ F'] [IsScalarTower ℝ 𝕜 F'] [FiniteDimensional ℝ E]
  [BorelSpace E] {μ : Measure E}

/-- The function `χ w + σ(dχ) u` in `L²`; it is `D (χ u)` if `w = D u`. -/
private noncomputable def cutLp (D : FirstOrder 𝕜 E F F') {χ : E → ℝ} {C : ℝ≥0}
    (hχ : LipschitzWith C χ) (hb : MemLp χ ∞ μ) (u : Lp F 2 μ) (w : Lp F' 2 μ) : Lp F' 2 μ :=
  smulLp 𝕜 χ hb w + multLp _ (D.memLp_symbolAt_fderiv hχ) u

private theorem coeFn_cutLp (D : FirstOrder 𝕜 E F F') {χ : E → ℝ} {C : ℝ≥0}
    (hχ : LipschitzWith C χ) (hb : MemLp χ ∞ μ) (u : Lp F 2 μ) (w : Lp F' 2 μ) :
    cutLp D hχ hb u w =ᵐ[μ] fun x => χ x • w x + D.symbolAt (fderiv ℝ χ x) (u x) := by
  filter_upwards [Lp.coeFn_add (smulLp 𝕜 χ hb w) (multLp _ (D.memLp_symbolAt_fderiv hχ) u),
    coeFn_smulLp 𝕜 hb w, coeFn_multLp (D.memLp_symbolAt_fderiv hχ) u] with x h1 h2 h3
  rw [cutLp, h1, Pi.add_apply, h2, h3]

private theorem norm_cutLp_le (D : FirstOrder 𝕜 E F F') {χ : E → ℝ} {C : ℝ≥0}
    (hχ : LipschitzWith C χ) (hb : MemLp χ ∞ μ) (h1 : ∀ x, χ x ∈ Icc (0 : ℝ) 1) {δ : ℝ}
    (hδ : ∀ x, ‖fderiv ℝ χ x‖ ≤ δ) (u : Lp F 2 μ) (w : Lp F' 2 μ) :
    ‖cutLp D hχ hb u w‖ ≤ ‖w‖ + ‖D.symbol‖ * δ * ‖u‖ := by
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (norm_smulLp_apply_le 𝕜 hb (C := 1) (.of_forall fun x => ?_) w).trans_eq (one_mul _)
    rw [Real.norm_of_nonneg (h1 x).1]
    exact (h1 x).2
  · exact norm_multLp_apply_le _ (.of_forall fun x => (D.norm_symbolAt_le _).trans (by
      gcongr
      exact hδ x)) u

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
private theorem norm_sqrt_mul_smul_sq {a : ℝ} (ha : 0 ≤ a) (c : ℝ) (v : F) :
    ‖(√a * c) • v‖ ^ 2 = a * ‖c • v‖ ^ 2 := by
  rw [mul_smul, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, Real.sq_sqrt ha]

/-- The function `χ (w + (V' - V) u) + σ(dχ) u`; it is `P (χ u)` if `w = D u` and `P` has the
symbol of `D` and the potential `V'`. -/
private noncomputable def cutVal (P D : FirstOrder 𝕜 E F F') (χ : E → ℝ) (u : E → F) (w : E → F')
    (x : E) : F' :=
  χ x • (w x + (P.potential x - D.potential x) (u x)) + P.symbolAt (fderiv ℝ χ x) (u x)

omit [FiniteDimensional ℝ E] in
private theorem memLp_smul_potential {P D : FirstOrder 𝕜 E F F'} (hP : P.IsLocallyBounded μ)
    (hD : D.IsLocallyBounded μ) {χ : E → ℝ} (hχ : Continuous χ) (hc : HasCompactSupport χ) :
    MemLp (fun x => χ x • (P.potential x - D.potential x)) ∞ μ := by
  obtain ⟨M, hM⟩ := hχ.bounded_above_of_compact_support hc
  obtain ⟨C₁, h1⟩ := hP.exists_bound _ hc
  obtain ⟨C₂, h2⟩ := hD.exists_bound _ hc
  refine memLp_top_of_bound (hχ.aestronglyMeasurable.smul
    (hP.aestronglyMeasurable.sub hD.aestronglyMeasurable)) (|M| * (|C₁| + |C₂|))
    (.of_forall fun x => ?_)
  by_cases hx : x ∈ tsupport χ
  · rw [norm_smul]
    exact mul_le_mul ((hM x).trans (le_abs_self _)) ((norm_sub_le _ _).trans (add_le_add
      ((h1 x hx).trans (le_abs_self _)) ((h2 x hx).trans (le_abs_self _)))) (norm_nonneg _)
      (abs_nonneg _)
  · rw [image_eq_zero_of_notMem_tsupport hx, zero_smul, norm_zero]
    positivity

variable [Fintype ι] {D : ι → FirstOrder 𝕜 E F F'} {P : FirstOrder 𝕜 E F F'} 
  {T : Set (E → F)} {a b : E → ℝ} {c κ : ℝ}

/-- The inequality for `χ u`, for an element `u` of the domain of the closed form. -/
private theorem cutoff_inequality {i₀ : ι} (hs : P.symbol = (D i₀).symbol)
    (hD : ∀ i, (D i).IsLocallyBounded μ) (hP : P.IsLocallyBounded μ) (ha : Continuous a)
    (hb : Continuous b) (ha0 : ∀ x, 0 ≤ a x) (hb0 : ∀ x, 0 ≤ b x)
    (h : ∀ φ ∈ T, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      c * ∫ x, ‖P.apply φ x‖ ^ 2 ∂μ + ∫ x, a x * ‖φ x‖ ^ 2 ∂μ ≤
        κ * ∑ i, ∫ x, ‖(D i).apply φ x‖ ^ 2 ∂μ + ∫ x, b x * ‖φ x‖ ^ 2 ∂μ)
    {χ : E → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (hχT : ∀ φ ∈ T, ContDiff ℝ ∞ φ → (fun x => χ x • φ x) ∈ T) {C : ℝ≥0}
    (hL : LipschitzWith C χ) (hχb : MemLp χ ∞ μ) {p : Lp F 2 μ × (ι → Lp F' 2 μ)}
    (hp : p ∈ formGraph D T μ) :
    Integrable (fun x => c * ‖cutVal P (D i₀) χ p.1 (p.2 i₀) x‖ ^ 2 +
      a x * ‖χ x • p.1 x‖ ^ 2) μ ∧
    ∫ x, (c * ‖cutVal P (D i₀) χ p.1 (p.2 i₀) x‖ ^ 2 + a x * ‖χ x • p.1 x‖ ^ 2) ∂μ ≤
      κ * ∑ i, ‖cutLp (D i) hL hχb p.1 (p.2 i)‖ ^ 2 + ∫ x, b x * ‖χ x • p.1 x‖ ^ 2 ∂μ := by
  have hB := memLp_smul_potential (μ := μ) hP (hD i₀) hχ.continuous hχc
  have hm {a : E → ℝ} (ha : Continuous a) : MemLp (fun x => √(a x) * χ x) ∞ μ :=
    (ha.sqrt.mul hχ.continuous).memLp_top_of_hasCompactSupport hχc.mul_left μ
  -- the four functions of `p` as elements of `L²`
  let L : Lp F 2 μ × (ι → Lp F' 2 μ) → Lp F' 2 μ := fun q =>
    cutLp P hL hχb q.1 (q.2 i₀) + multLp _ hB q.1
  let W {a : E → ℝ} (ha : Continuous a) : Lp F 2 μ → Lp F 2 μ := fun u => smulLp 𝕜 _ (hm ha) u
  have eL (q : Lp F 2 μ × (ι → Lp F' 2 μ)) :
      L q =ᵐ[μ] cutVal P (D i₀) χ q.1 (q.2 i₀) := by
    filter_upwards [Lp.coeFn_add (cutLp P hL hχb q.1 (q.2 i₀)) (multLp _ hB q.1),
      coeFn_cutLp P hL hχb q.1 (q.2 i₀), coeFn_multLp hB q.1] with x h1 h2 h3
    rw [h1, Pi.add_apply, h2, h3, cutVal, _root_.smul_apply, smul_add]
    abel
  have eW {a : E → ℝ} (ha : Continuous a) (ha0 : ∀ x, 0 ≤ a x) (u : Lp F 2 μ) :
      (fun x => ‖W ha u x‖ ^ 2) =ᵐ[μ] fun x => a x * ‖χ x • u x‖ ^ 2 := by
    filter_upwards [coeFn_smulLp 𝕜 (hm ha) u] with x h1
    rw [h1, norm_sqrt_mul_smul_sq (ha0 x)]
  have nW {a : E → ℝ} (ha : Continuous a) (ha0 : ∀ x, 0 ≤ a x) (u : Lp F 2 μ) :
      ‖W ha u‖ ^ 2 = ∫ x, a x * ‖χ x • u x‖ ^ 2 ∂μ := by
    rw [← Lp.integral_norm_sq_eq]
    exact integral_congr_ae (eW ha ha0 u)
  have i1 : Integrable (fun x => c * ‖cutVal P (D i₀) χ p.1 (p.2 i₀) x‖ ^ 2) μ :=
    ((Lp.integrable_norm_sq (L p)).congr ((eL p).mono fun x hx => by simp only [hx])).const_mul c
  have i2 : Integrable (fun x => a x * ‖χ x • p.1 x‖ ^ 2) μ :=
    (Lp.integrable_norm_sq (W ha p.1)).congr (eW ha ha0 p.1)
  refine ⟨i1.add i2, ?_⟩
  rw [integral_add i1 i2, integral_const_mul, ← norm_sq_eq_integral (eL p), ← nW ha ha0,
    ← nW hb hb0]
  have hcl : IsClosed {q : Lp F 2 μ × (ι → Lp F' 2 μ) | c * ‖L q‖ ^ 2 + ‖W ha q.1‖ ^ 2 ≤
      κ * ∑ i, ‖cutLp (D i) hL hχb q.1 (q.2 i)‖ ^ 2 + ‖W hb q.1‖ ^ 2} := by
    have hL' (D : FirstOrder 𝕜 E F F') (i : ι) :
        Continuous fun q : Lp F 2 μ × (ι → Lp F' 2 μ) => cutLp D hL hχb q.1 (q.2 i) := by
      unfold cutLp
      fun_prop
    refine isClosed_le ?_ ?_
    · exact ((((hL' P i₀).add (by fun_prop)).norm.pow 2).const_mul c).add
        ((((smulLp 𝕜 _ (hm ha)).continuous.comp continuous_fst).norm).pow 2)
    · exact ((continuous_finsetSum _ fun i _ => (hL' (D i) i).norm.pow 2).const_mul κ).add
        ((((smulLp 𝕜 _ (hm hb)).continuous.comp continuous_fst).norm).pow 2)
  refine closure_minimal (fun q hq => ?_) hcl hp
  obtain ⟨φ, hφT, hφ, hφc, h1, h2⟩ := hq
  have dχ (x : E) : DifferentiableAt ℝ χ x := hχ.differentiable (by simp) x
  have dφ (x : E) : DifferentiableAt ℝ φ x := hφ.differentiable (by simp) x
  have h3 := h _ (hχT φ hφT hφ) (hχ.smul hφ) hφc.smul_left
  change c * ‖L q‖ ^ 2 + ‖W ha q.1‖ ^ 2 ≤
    κ * ∑ i, ‖cutLp (D i) hL hχb q.1 (q.2 i)‖ ^ 2 + ‖W hb q.1‖ ^ 2
  have e1 : L q =ᵐ[μ] P.apply fun x => χ x • φ x := by
    filter_upwards [eL q, h1, h2 i₀] with x h4 h5 h6
    rw [h4, cutVal, h5, h6, P.apply_fun_smul (dχ x) (dφ x), apply_apply, apply_apply, hs,
      _root_.sub_apply]
    congr 2
    abel
  have e2 (i : ι) : cutLp (D i) hL hχb q.1 (q.2 i) =ᵐ[μ] (D i).apply fun x => χ x • φ x := by
    filter_upwards [coeFn_cutLp (D i) hL hχb q.1 (q.2 i), h1, h2 i] with x h4 h5 h6
    rw [h4, h5, h6, (D i).apply_fun_smul (dχ x) (dφ x)]
  have e3 {a : E → ℝ} : ∫ x, a x * ‖χ x • q.1 x‖ ^ 2 ∂μ = ∫ x, a x * ‖χ x • φ x‖ ^ 2 ∂μ :=
    integral_congr_ae (h1.mono fun x hx => by simp only [hx])
  rw [norm_sq_eq_integral e1, nW ha ha0, nW hb hb0, e3, e3,
    Finset.sum_congr rfl fun i _ => norm_sq_eq_integral (e2 i)]
  exact h3

end cutoff

section form

variable {𝕜 E F F' ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [NormedSpace ℝ F] [IsScalarTower ℝ 𝕜 F]
  [NormedAddCommGroup F'] [InnerProductSpace 𝕜 F'] [MeasurableSpace E]
  [NormedSpace ℝ F'] [IsScalarTower ℝ 𝕜 F'] [FiniteDimensional ℝ E] [CompleteSpace F]
  [CompleteSpace F'] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] [Fintype ι]
  {D : ι → FirstOrder 𝕜 E F F'} {P : FirstOrder 𝕜 E F F'} {T : Set (E → F)} {a b : E → ℝ}
  {c κ : ℝ}

/-- **An inequality between quadratic forms** for test functions holds on the domain of the closed
form. Let `P` have the symbol of one of the operators `D i`, let `a, b ≥ 0` be continuous, and let
`T` be invariant under the multiplication by smooth functions `χ` with compact support and with
`χ (U x) = χ x` for all linear isometries `U`. (Then the derivative of `χ` vanishes on the vector
fields `A x` with skew `A`; this is added for convenience.) If
`c ‖P φ‖² + ∫ a ‖φ‖² ≤ κ ∑ i, ‖D i φ‖² + ∫ b ‖φ‖²` for all test functions `φ ∈ T`, and `u` is in the
domain of the closed form with `∫ b ‖u‖² < ∞`, then `u` is in the domain of the closure of `P`, the
integral `∫ a ‖u‖²` is finite, and the inequality holds for `u`. -/
theorem form_inequality_of_test (hc : 0 < c) (hκ : 0 ≤ κ) {i₀ : ι}
    (hs : P.symbol = (D i₀).symbol) (hD : ∀ i, (D i).IsLocallyBounded μ)
    (hP : P.IsLocallyBounded μ) (ha : Continuous a) (hb : Continuous b) (ha0 : ∀ x, 0 ≤ a x)
    (hb0 : ∀ x, 0 ≤ b x)
    (hT : ∀ φ ∈ T, ContDiff ℝ ∞ φ → ∀ χ : E → ℝ, ContDiff ℝ ∞ χ → HasCompactSupport χ →
      (∀ x (A : E →L[ℝ] E), adjoint A = -A → fderiv ℝ χ x (A x) = 0) →
        (∀ (U : E ≃ₗᵢ[ℝ] E) x, χ (U x) = χ x) → (fun x => χ x • φ x) ∈ T)
    (h : ∀ φ ∈ T, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      c * ∫ x, ‖P.apply φ x‖ ^ 2 ∂μ + ∫ x, a x * ‖φ x‖ ^ 2 ∂μ ≤
        κ * ∑ i, ∫ x, ‖(D i).apply φ x‖ ^ 2 ∂μ + ∫ x, b x * ‖φ x‖ ^ 2 ∂μ)
    {p : Lp F 2 μ × (ι → Lp F' 2 μ)} (hp : p ∈ formGraph D T μ)
    (hbp : Integrable (fun x => b x * ‖p.1 x‖ ^ 2) μ) :
    Integrable (fun x => a x * ‖p.1 x‖ ^ 2) μ ∧ ∃ w : Lp F' 2 μ, (p.1, w) ∈ (P.closedOp μ).graph ∧
      c * ‖w‖ ^ 2 + ∫ x, a x * ‖p.1 x‖ ^ 2 ∂μ ≤
        κ * ∑ i, ‖p.2 i‖ ^ 2 + ∫ x, b x * ‖p.1 x‖ ^ 2 ∂μ := by
  obtain ⟨χ, C, hχ, hχc, hχ1, hχ2, -, hχ4, hrad, hiso⟩ := exists_isometry_invariant_cutoff_seq E
  have hL (k : ℕ) : ∃ K, LipschitzWith K (χ k) :=
    (hχ k).lipschitzWith_of_hasCompactSupport (hχc k) (by simp)
  choose K hK using hL
  have hχb (k : ℕ) : MemLp (χ k) ∞ μ :=
    (hχ k).continuous.memLp_top_of_hasCompactSupport (hχc k) μ
  set f : E → F' := fun x => p.2 i₀ x + (P.potential x - (D i₀).potential x) (p.1 x) with hf
  have key (k : ℕ) := cutoff_inequality hs hD hP ha hb ha0 hb0 h (hχ k) (hχc k)
    (fun φ hφT hφ => hT φ hφT hφ _ (hχ k) (hχc k) (hrad k) (hiso k)) (hK k) (hχb k) hp
  have hR (k : ℕ) : κ * ∑ i, ‖cutLp (D i) (hK k) (hχb k) p.1 (p.2 i)‖ ^ 2 +
      ∫ x, b x * ‖χ k x • p.1 x‖ ^ 2 ∂μ ≤
        κ * ∑ i, (‖p.2 i‖ + ‖(D i).symbol‖ * (C / (k + 1)) * ‖p.1‖) ^ 2 +
          ∫ x, b x * ‖p.1 x‖ ^ 2 ∂μ := by
    refine add_le_add (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) hκ) ?_
    · exact pow_le_pow_left₀ (norm_nonneg _)
        (norm_cutLp_le (D i) (hK k) (hχb k) (hχ1 k) (hχ4 k) p.1 (p.2 i)) 2
    · refine integral_mono_of_nonneg (.of_forall fun x => mul_nonneg (hb0 x) (by positivity)) hbp
        (.of_forall fun x => mul_le_mul_of_nonneg_left ?_ (hb0 x))
      refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
      rw [norm_smul, Real.norm_of_nonneg (hχ1 k x).1]
      exact mul_le_of_le_one_left (norm_nonneg _) (hχ1 k x).2
  have hlim : Tendsto (fun k : ℕ => κ * ∑ i, (‖p.2 i‖ + ‖(D i).symbol‖ * (C / ((k : ℝ) + 1)) *
      ‖p.1‖) ^ 2 + ∫ x, b x * ‖p.1 x‖ ^ 2 ∂μ) atTop
      (𝓝 (κ * ∑ i, ‖p.2 i‖ ^ 2 + ∫ x, b x * ‖p.1 x‖ ^ 2 ∂μ)) := by
    have h1 : Tendsto (fun k : ℕ => C / ((k : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have h2 : Continuous fun t : ℝ => κ * ∑ i, (‖p.2 i‖ + ‖(D i).symbol‖ * t * ‖p.1‖) ^ 2 +
        ∫ x, b x * ‖p.1 x‖ ^ 2 ∂μ := by fun_prop
    exact (h2.tendsto' 0 _ (by simp)).comp h1
  have hpt (x : E) : Tendsto (fun k => c * ‖cutVal P (D i₀) (χ k) p.1 (p.2 i₀) x‖ ^ 2 +
      a x * ‖χ k x • p.1 x‖ ^ 2) atTop (𝓝 (c * ‖f x‖ ^ 2 + a x * ‖p.1 x‖ ^ 2)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop ⌈‖x‖⌉₊] with k hk
    have h1 : ‖x‖ < k + 1 := (Nat.ceil_le.1 hk).trans_lt (lt_add_one _)
    have h2 : χ k =ᶠ[𝓝 x] fun _ => 1 := by
      filter_upwards [continuous_norm.continuousAt.eventually_lt_const h1] with y hy
      exact hχ2 k y hy.le
    have h3 : fderiv ℝ (χ k) x = 0 := by rw [h2.fderiv_eq, fderiv_const_apply]
    rw [cutVal, h2.eq_of_nhds, h3, symbolAt_zero, _root_.zero_apply, one_smul, one_smul, add_zero]
  obtain ⟨hint, hle⟩ := integrable_of_tendsto_of_integral_le (fun k => (key k).1)
    (fun k x => add_nonneg (mul_nonneg hc.le (by positivity)) (mul_nonneg (ha0 x) (by positivity)))
    (.of_forall hpt) (fun k => (key k).2.trans (hR k)) hlim
  have hfm : AEStronglyMeasurable f μ :=
    (Lp.aestronglyMeasurable _).add (((hP.aestronglyMeasurable_potential le_rfl
      (Lp.aestronglyMeasurable p.1)).sub ((hD i₀).aestronglyMeasurable_potential le_rfl
        (Lp.aestronglyMeasurable p.1))))
  have i1 : Integrable (fun x => c * ‖f x‖ ^ 2) μ :=
    hint.mono' ((hfm.norm.pow 2).const_mul c) (.of_forall fun x => by
      rw [Real.norm_of_nonneg (mul_nonneg hc.le (by positivity))]
      exact le_add_of_nonneg_right (mul_nonneg (ha0 x) (by positivity)))
  have i2 : Integrable (fun x => a x * ‖p.1 x‖ ^ 2) μ :=
    hint.mono' (ha.aestronglyMeasurable.mul ((Lp.aestronglyMeasurable p.1).norm.pow 2))
      (.of_forall fun x => by
        rw [Real.norm_of_nonneg (mul_nonneg (ha0 x) (by positivity))]
        exact le_add_of_nonneg_left (mul_nonneg hc.le (by positivity)))
  have hf2 : MemLp f 2 μ := (memLp_two_iff_integrable_sq_norm hfm).2
    ((i1.const_mul c⁻¹).congr (.of_forall fun x => inv_mul_cancel_left₀ hc.ne' _))
  refine ⟨i2, hf2.toLp f, ?_, ?_⟩
  · exact mem_graph_closedOp_change_potential (hD i₀) hP hs
      (mem_graph_closedOp_of_mem_formGraph (hD i₀) hp) hf2.coeFn_toLp
  · rw [integral_add i1 i2, integral_const_mul] at hle
    rwa [norm_sq_eq_integral hf2.coeFn_toLp]

end form

/-! ### Examples -/

/-- The set `T` of the odd functions on the line satisfies the hypothesis of
`form_inequality_of_test` on the products `χ φ`: the function `χ` is even, since `x ↦ -x` is an
isometry. -/
example {φ χ : ℝ → ℝ} (hφ : ∀ x, φ (-x) = -φ x) (hχ : ∀ (U : ℝ ≃ₗᵢ[ℝ] ℝ) x, χ (U x) = χ x)
    (x : ℝ) : χ (-x) • φ (-x) = -(χ x • φ x) := by
  rw [show χ (-x) = χ x from hχ (LinearIsometryEquiv.neg ℝ) x, hφ, smul_neg]

/-- The harmonic oscillator on the line: if `u` is in the domain of the closure of `d/dx + x`, then
`u'` and `x u` are square integrable, and `‖u'‖² + ‖x u‖² ≤ ‖u' + x u‖² + ‖u‖²`. -/
theorem norm_sq_deriv_add_le_oscillator {u w : Lp ℝ 2 (volume : Measure ℝ)}
    (h : (u, w) ∈ ((oscillator ℝ 1).closedOp volume).graph) :
    Integrable (fun x => x ^ 2 * ‖u x‖ ^ 2) ∧ ∃ v : Lp ℝ 2 (volume : Measure ℝ),
      (u, v) ∈ ((⟨(oscillator ℝ 1).symbol, 0⟩ : FirstOrder ℝ ℝ ℝ ℝ).closedOp volume).graph ∧
        ‖v‖ ^ 2 + ∫ x, x ^ 2 * ‖u x‖ ^ 2 ≤ ‖w‖ ^ 2 + ‖u‖ ^ 2 := by
  have hO : (oscillator ℝ 1).IsLocallyBounded (volume : Measure ℝ) :=
    isLocallyBounded_oscillator 1
  have h1 : (u, fun _ : Unit => w) ∈ formGraph (fun _ : Unit => oscillator ℝ 1) univ volume :=
    (mem_formGraph_univ_iff hO).2 h
  have h2 := form_inequality_of_test (P := ⟨(oscillator ℝ 1).symbol, 0⟩) (c := 1) (κ := 1)
    (a := fun x => x ^ 2) (b := fun _ => 1) one_pos zero_le_one (i₀ := ()) rfl (fun _ => hO)
    (.of_continuous _ continuous_const) (by fun_prop) continuous_const (fun x => by positivity)
    (fun _ => zero_le_one) (fun _ _ _ _ _ _ _ _ => mem_univ _) (fun φ _ hφ hc => ?_) h1
    (by simpa using Lp.integrable_norm_sq u)
  · simpa only [one_mul, Finset.univ_unique, Finset.sum_singleton, Lp.integral_norm_sq_eq] using h2
  -- the inequality for a test function: integrate `(x φ²)' = φ² + 2 x φ φ'`
  have hφ' : Continuous (deriv φ) := hφ.continuous_deriv (by simp)
  have h0 := hφ.continuous
  have hint {g : ℝ → ℝ} (hg : Continuous g) (h : ∀ x, φ x = 0 → deriv φ x = 0 → g x = 0) :
      Integrable g := by
    refine hg.integrable_of_hasCompactSupport (hc.mono' fun x hx => ?_)
    by_contra h'
    exact hx (h x (image_eq_zero_of_notMem_tsupport h') (image_eq_zero_of_notMem_tsupport
      fun h'' => h' (tsupport_deriv_subset h'')))
  have h3 : ∫ x, (φ x ^ 2 + 2 * (x * φ x * deriv φ x)) = 0 := by
    refine integral_eq_zero_of_hasDerivAt_of_integrable (f := fun x => x * φ x ^ 2) (fun x => ?_)
      (hint (by fun_prop) fun x h1 h2 => by simp [h1])
      (hint (by fun_prop) fun x h1 h2 => by simp [h1])
    have h4 := (hasDerivAt_id x).mul
      (((hφ.differentiable (by simp) x).hasDerivAt).pow 2)
    refine h4.congr_deriv ?_
    simp
    ring
  have h4 (x : ℝ) : ‖(oscillator ℝ 1).apply φ x‖ ^ 2 =
      deriv φ x ^ 2 + x ^ 2 * φ x ^ 2 + 2 * (x * φ x * deriv φ x) := by
    rw [oscillator_apply, Real.norm_eq_abs, sq_abs]
    simp
    ring
  have h5 (x : ℝ) : ‖(⟨(oscillator ℝ 1).symbol, 0⟩ : FirstOrder ℝ ℝ ℝ ℝ).apply φ x‖ ^ 2 =
      deriv φ x ^ 2 := by
    have h6 : (⟨(oscillator ℝ 1).symbol, 0⟩ : FirstOrder ℝ ℝ ℝ ℝ).apply φ x =
        (oscillator ℝ 1).apply φ x - x * φ x := by
      rw [apply_apply, apply_apply]
      simp [oscillator]
    rw [h6, oscillator_apply, Real.norm_eq_abs, sq_abs]
    simp
  simp only [h4, h5, one_mul, Finset.univ_unique, Finset.sum_singleton]
  simp only [Real.norm_eq_abs, sq_abs]
  have j1 : Integrable fun x => deriv φ x ^ 2 := hint (by fun_prop) fun x h1 h2 => by simp [h2]
  have j2 : Integrable fun x => x ^ 2 * φ x ^ 2 := hint (by fun_prop) fun x h1 h2 => by simp [h1]
  have j3 : Integrable fun x => 2 * (x * φ x * deriv φ x) :=
    hint (by fun_prop) fun x h1 h2 => by simp [h1]
  have j4 : Integrable fun x => φ x ^ 2 := hint (by fun_prop) fun x h1 h2 => by simp [h1]
  rw [integral_add j4 j3] at h3
  have e1 := integral_add (j1.add j2) j3
  have e2 := integral_add j1 j2
  simp only [Pi.add_apply] at e1
  rw [e1, e2]
  linarith

end FirstOrder
