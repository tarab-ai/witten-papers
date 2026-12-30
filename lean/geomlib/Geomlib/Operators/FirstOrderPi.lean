/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Operators.FormInequality
import Mathlib.MeasureTheory.SpecificCodomains.WithLp

/-!
# Test functions are a common core of finitely many operators of first order

Let `D i` be finitely many differential operators of first order, with possibly different symbols,
and `u` a function in `L²` in the domains of all their closures. We show that there is one sequence
of test functions `φ k` with `φ k → u` and `D i (φ k) → D i u` for all `i` at once. For this we
consider the operators `D i` as the components of a single operator `FirstOrder.pi D`.

## Main statements

* `FirstOrder.mem_formGraph_univ_iff_forall`: a pair `(u, w)` is in the closure of the pairs
  `(φ, (D i φ))` if and only if `(u, w i)` is in the graph of the closure of `D i` for all `i`.
* `FirstOrder.exists_testFunction_seq`: the common sequence of test functions.
-/

open MeasureTheory Set Filter
open scoped Topology ContDiff ENNReal InnerProductSpace
open ContinuousLinearMap (adjoint)

variable {𝕜 E F F' ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [NormedSpace ℝ F] [IsScalarTower ℝ 𝕜 F]
  [NormedAddCommGroup F'] [InnerProductSpace 𝕜 F'] [Fintype ι]

namespace FirstOrder

/-- The map `v ↦ (T i v)ᵢ` to the Hilbert sum. -/
private noncomputable def piCLM (T : ι → F →L[𝕜] F') : F →L[𝕜] PiLp 2 fun _ : ι => F' :=
  ((PiLp.continuousLinearEquiv 2 𝕜 fun _ : ι => F').symm : (ι → F') →L[𝕜] _) ∘L
    ContinuousLinearMap.pi T

open Classical in
/-- The inclusion of the component `i`. -/
private noncomputable def singleCLM (i : ι) : F' →L[𝕜] PiLp 2 fun _ : ι => F' :=
  piCLM fun j => if j = i then ContinuousLinearMap.id 𝕜 F' else 0

omit [NormedSpace ℝ F] [IsScalarTower ℝ 𝕜 F] in
private theorem piCLM_eq_sum (T : ι → F →L[𝕜] F') :
    piCLM T = ∑ i, singleCLM (𝕜 := 𝕜) i ∘L T i := by
  classical
  ext v j
  have h1 (i : ι) : (singleCLM (𝕜 := 𝕜) i ∘L T i) v j = if j = i then T i v else 0 := by
    change (if j = i then ContinuousLinearMap.id 𝕜 F' else 0) (T i v) = _
    split_ifs <;> rfl
  rw [_root_.sum_apply, WithLp.ofLp_sum, Finset.sum_apply]
  simp only [h1, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rfl

omit [NormedSpace ℝ F] [IsScalarTower ℝ 𝕜 F] in
private theorem adjoint_piCLM [CompleteSpace F] [CompleteSpace F'] (T : ι → F →L[𝕜] F')
    (y : PiLp 2 fun _ : ι => F') : adjoint (piCLM T) y = ∑ i, adjoint (T i) (y i) := by
  refine ext_inner_left 𝕜 fun v => ?_
  rw [ContinuousLinearMap.adjoint_inner_right, PiLp.inner_apply, inner_sum]
  exact Finset.sum_congr rfl fun i _ => (ContinuousLinearMap.adjoint_inner_right (T i) _ _).symm

/-- The operator `u ↦ (D i u)ᵢ`. -/
noncomputable def pi (D : ι → FirstOrder 𝕜 E F F') : FirstOrder 𝕜 E F (PiLp 2 fun _ : ι => F') where
  symbol := ((PiLp.continuousLinearEquiv 2 𝕜 fun _ : ι => F').symm : (ι → F') →L[𝕜] _) ∘L
    ContinuousLinearMap.pi fun i => (D i).symbol
  potential x := piCLM fun i => (D i).potential x

variable {D : ι → FirstOrder 𝕜 E F F'}

@[simp]
theorem pi_apply (φ : E → F) (x : E) (i : ι) : (pi D).apply φ x i = (D i).apply φ x := rfl

theorem IsLocallyBounded.pi [MeasurableSpace E] {μ : Measure E}
    (hD : ∀ i, (D i).IsLocallyBounded μ) : (FirstOrder.pi D).IsLocallyBounded μ := by
  have h1 (x : E) : (FirstOrder.pi D).potential x =
      ∑ i, singleCLM (𝕜 := 𝕜) i ∘L (D i).potential x := piCLM_eq_sum _
  refine ⟨?_, fun K hK => ?_⟩
  · simp only [funext h1]
    exact Finset.aestronglyMeasurable_fun_sum _ fun i _ =>
      (ContinuousLinearMap.compL 𝕜 F F' _ (singleCLM i)).continuous.comp_aestronglyMeasurable
        (hD i).aestronglyMeasurable
  · choose C hC using fun i => (hD i).exists_bound K hK
    refine ⟨∑ i, ‖(singleCLM i : F' →L[𝕜] PiLp 2 fun _ : ι => F')‖ * C i, fun x hx => ?_⟩
    rw [h1]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_left (hC i x hx) (norm_nonneg _))

variable [NormedSpace ℝ F'] [IsScalarTower ℝ 𝕜 F'] [FiniteDimensional ℝ E] [CompleteSpace F]
  [CompleteSpace F']

theorem pi_formalAdjoint_apply {ψ : E → PiLp 2 fun _ : ι => F'} (hψ : Differentiable ℝ ψ) (x : E) :
    (pi D).formalAdjoint.apply ψ x = ∑ i, (D i).formalAdjoint.apply (fun y => ψ y i) x := by
  set b := Module.finBasis ℝ E
  have h1 (i : ι) (v : E) : fderiv ℝ (fun y => ψ y i) x v = fderiv ℝ ψ x v i := by
    have h2 := ((PiLp.proj 2 (𝕜 := ℝ) (fun _ : ι => F') i).hasFDerivAt.comp x
      (hψ x).hasFDerivAt).fderiv
    exact congr($h2 v)
  simp only [apply_apply, formalAdjoint_symbol_apply _ b, formalAdjoint_potential, h1,
    Finset.sum_add_distrib, Finset.sum_neg_distrib]
  rw [Finset.sum_comm]
  congr 1
  · exact congrArg _ (Finset.sum_congr rfl fun j _ =>
      adjoint_piCLM (fun i => (D i).symbolAt (coordCLM b j)) _)
  · exact adjoint_piCLM _ _

variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-- **Test functions are a common core.** If `D i u = w i` for all `i`, there is one sequence of
test functions which converges to `u` in the graph norms of all `D i`. -/
theorem exists_testFunction_seq (hD : ∀ i, (D i).IsLocallyBounded μ) {u : Lp F 2 μ}
    {w : ι → Lp F' 2 μ} (h : ∀ i, (u, w i) ∈ ((D i).closedOp μ).graph) :
    ∃ φ : ℕ → E → F, (∀ k, ContDiff ℝ ∞ (φ k)) ∧ (∀ k, HasCompactSupport (φ k)) ∧
      Tendsto (fun k => eLpNorm (φ k - (u : E → F)) 2 μ) atTop (𝓝 0) ∧
      ∀ i, Tendsto (fun k => eLpNorm ((D i).apply (φ k) - (w i : E → F')) 2 μ) atTop (𝓝 0) := by
  have h1 : MemLp (fun x => WithLp.toLp 2 fun i => w i x : E → PiLp 2 fun _ : ι => F') 2 μ :=
    .of_eval_piLp fun i => Lp.memLp (w i)
  have h2 : (u, h1.toLp _) ∈ ((FirstOrder.pi D).closedOp μ).graph := by
    refine (mem_graph_closedOp_iff (.pi hD)).2 fun ψ hψ hc => ?_
    have h3 (i : ι) : MemLp (fun x => ψ x i) 2 μ :=
      (hψ.continuous.memLp_of_hasCompactSupport hc).eval_piLp i
    have h4 (i : ι) : ContDiff ℝ ∞ fun x => ψ x i :=
      (PiLp.proj 2 (𝕜 := ℝ) (fun _ : ι => F') i).contDiff.comp hψ
    have h5 (i : ι) : HasCompactSupport fun x => ψ x i :=
      hc.comp_left (g := fun y : PiLp 2 fun _ : ι => F' => y i) rfl
    calc ∫ x, ⟪ψ x, h1.toLp _ x⟫_𝕜 ∂μ = ∫ x, ∑ i, ⟪ψ x i, w i x⟫_𝕜 ∂μ :=
          integral_congr_ae (h1.coeFn_toLp.mono fun x hx => by
            simp only [hx, PiLp.inner_apply])
      _ = ∑ i, ∫ x, ⟪(D i).formalAdjoint.apply (fun y => ψ y i) x, u x⟫_𝕜 ∂μ := by
          rw [integral_finsetSum _ fun i _ => MemLp.integrable_inner 𝕜 (h3 i) (Lp.memLp (w i))]
          exact Finset.sum_congr rfl fun i _ =>
            (mem_graph_closedOp_iff (hD i)).1 (h i) _ (h4 i) (h5 i)
      _ = _ := by
          rw [← integral_finsetSum _ fun i _ => MemLp.integrable_inner 𝕜
            ((hD i).formalAdjoint.memLp_apply ((h4 i).of_le (by simp)) (h5 i) 2) (Lp.memLp u)]
          refine integral_congr_ae (.of_forall fun x => ?_)
          simp only [pi_formalAdjoint_apply (hψ.differentiable (by simp)), sum_inner]
  obtain ⟨φ, hφ, hc, h3, h4⟩ := exists_testFunction_seq_of_mem_graph (.pi hD) h2
  refine ⟨φ, hφ, hc, h3, fun i => ?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h4 (fun _ => zero_le)
    fun k => eLpNorm_mono_ae (((hD i).memLp_apply ((hφ k).of_le (by simp)) (hc k)
      2).aestronglyMeasurable.sub (Lp.aestronglyMeasurable _)) ?_
  filter_upwards [h1.coeFn_toLp] with x hx
  rw [Pi.sub_apply, Pi.sub_apply, hx]
  exact PiLp.norm_apply_le ((FirstOrder.pi D).apply (φ k) x - WithLp.toLp 2 fun i => w i x) i

/-- The domain of the closed form of a finite family is the intersection of the domains of the
closed operators. -/
theorem mem_formGraph_univ_iff_forall (hD : ∀ i, (D i).IsLocallyBounded μ)
    {p : Lp F 2 μ × (ι → Lp F' 2 μ)} :
    p ∈ formGraph D univ μ ↔ ∀ i, (p.1, p.2 i) ∈ ((D i).closedOp μ).graph := by
  refine ⟨fun h i => mem_graph_closedOp_of_mem_formGraph (hD i) h, fun h => ?_⟩
  obtain ⟨φ, hφ, hc, h1, h2⟩ := exists_testFunction_seq hD h
  have h3 (k : ℕ) : MemLp (φ k) 2 μ := (hφ k).continuous.memLp_of_hasCompactSupport (hc k)
  have h4 (k : ℕ) (i : ι) := (hD i).memLp_apply ((hφ k).of_le (by simp)) (hc k) 2
  refine mem_closure_of_tendsto (f := fun k => ((h3 k).toLp _, fun i => (h4 k i).toLp _))
    (b := atTop) (Prod.mk.eta (p := p) ▸ Tendsto.prodMk_nhds ?_ (tendsto_pi_nhds.2 fun i => ?_))
    (.of_forall fun k => ⟨φ k, mem_univ _, hφ k, hc k, (h3 k).coeFn_toLp,
      fun i => (h4 k i).coeFn_toLp⟩)
  · refine (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).2 (h1.congr fun k => ?_)
    exact eLpNorm_congr_ae ((h3 k).coeFn_toLp.symm.sub (ae_eq_refl _))
  · refine (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).2 ((h2 i).congr fun k => ?_)
    exact eLpNorm_congr_ae ((h4 k i).coeFn_toLp.symm.sub (ae_eq_refl _))

end FirstOrder
