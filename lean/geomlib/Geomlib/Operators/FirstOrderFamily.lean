/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Operators.FirstOrderClosed
import Geomlib.Operators.Gap

/-!
# Continuous families of operators of first order

All closed operators of first order have the smooth functions with compact support as a common core.
So the graphs of `D x` converge to the graph of `D₀` if the differences `D x - D₀` on this core are
bounded relatively to `D₀` with bounds which tend to zero. Consequently the index of a continuous
family of Fredholm operators over a connected space is constant.

## Main statements

* `FirstOrder.tendsto_graphProj_closedOp`: convergence of the graphs.
* `FirstOrder.index_closedOp_eq`: the index is constant.
-/

open MeasureTheory Set Filter
open scoped Topology ContDiff ENNReal NNReal InnerProductSpace

variable {𝕜 E F F' : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [NormedSpace ℝ F] [IsScalarTower ℝ 𝕜 F]
  [NormedAddCommGroup F'] [InnerProductSpace 𝕜 F'] {μ : Measure E} [μ.IsAddHaarMeasure]

namespace FirstOrder

variable {D D' : FirstOrder 𝕜 E F F'}

omit [FiniteDimensional ℝ E] in
theorem mem_domain_testOp_iff (hD : D.IsLocallyBounded μ) {u : Lp F 2 μ} :
    u ∈ (D.testOp μ).domain ↔ ∃ φ : E → F, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ u =ᵐ[μ] φ := by
  constructor
  · intro hu
    obtain ⟨φ, h1, h2, h3, -⟩ := mem_graph_testOp_iff.1 ((D.testOp μ).mem_graph ⟨u, hu⟩)
    exact ⟨φ, h1, h2, h3⟩
  · rintro ⟨φ, h1, h2, h3⟩
    have h4 : MemLp (D.apply φ) 2 μ := hD.memLp_apply (h1.of_le (by simp)) h2 2
    exact LinearPMap.mem_domain_of_mem_graph
      (mem_graph_testOp_iff.2 ⟨φ, h1, h2, h3, h4.coeFn_toLp⟩)

omit [FiniteDimensional ℝ E] in
theorem domain_testOp_eq (hD : D.IsLocallyBounded μ) (hD' : D'.IsLocallyBounded μ) :
    (D.testOp μ).domain = (D'.testOp μ).domain := by
  ext u
  rw [mem_domain_testOp_iff hD, mem_domain_testOp_iff hD']

variable [CompleteSpace F] [CompleteSpace F'] [NormedSpace ℝ F'] [IsScalarTower ℝ 𝕜 F']

/-- **Convergence of the graphs** for relatively bounded changes, tested on smooth functions with
compact support. The symbols and the potentials may both change. -/
theorem tendsto_graphProj_closedOp {ι : Type*} {l : Filter ι} {D : ι → FirstOrder 𝕜 E F F'}
    {D₀ : FirstOrder 𝕜 E F F'} (hD : ∀ i, (D i).IsLocallyBounded μ) (hD₀ : D₀.IsLocallyBounded μ)
    {ε : ι → ℝ} (hε : ∀ i, 0 ≤ ε i) (hlim : Tendsto ε l (𝓝 0))
    (h : ∀ᶠ i in l, ∀ φ : E → F, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      eLpNorm ((D i).apply φ - D₀.apply φ) 2 μ ≤
        ENNReal.ofReal (ε i) * (eLpNorm φ 2 μ + eLpNorm (D₀.apply φ) 2 μ)) :
    Tendsto (fun i => ((D i).closedOp μ).graphProj) l (𝓝 (D₀.closedOp μ).graphProj) := by
  have h1 (i) := isClosed_closedOp (hD i)
  have h2 := isClosed_closedOp hD₀
  have h3 : (D₀.closedOp μ).HasCore (D₀.testOp μ).domain := LinearPMap.closureHasCore _
  have h4 (i) : ((D i).closedOp μ).HasCore (D₀.testOp μ).domain := by
    rw [← domain_testOp_eq (hD i) hD₀]
    exact LinearPMap.closureHasCore _
  refine LinearPMap.tendsto_graphProj_of_relBounded (T := fun i => (D i).closedOp μ)
    (T₀ := D₀.closedOp μ) h1 h2 h4 h3 hε hlim ?_
  filter_upwards [h] with i hi u hu
  obtain ⟨φ, hφ, hφc, h5⟩ := (mem_domain_testOp_iff hD₀).1 hu
  -- the values of the closed operators on test functions
  have key {D' : FirstOrder 𝕜 E F F'} (hD' : D'.IsLocallyBounded μ)
      (hu' : u ∈ (D'.closedOp μ).domain) : D'.closedOp μ ⟨u, hu'⟩ =ᵐ[μ] D'.apply φ := by
    have h6 : MemLp (D'.apply φ) 2 μ := hD'.memLp_apply (hφ.of_le (by simp)) hφc 2
    have h7 : (u, h6.toLp _) ∈ (D'.closedOp μ).graph :=
      LinearPMap.le_graph_of_le (D'.testOp μ).le_closure
        (mem_graph_testOp_iff.2 ⟨φ, hφ, hφc, h5, h6.coeFn_toLp⟩)
    have h8 := (D'.closedOp μ).mem_graph_snd_inj ((D'.closedOp μ).mem_graph ⟨u, hu'⟩) h7 rfl
    rw [show D'.closedOp μ ⟨u, hu'⟩ = h6.toLp _ from h8]
    exact h6.coeFn_toLp
  have h9 := key (hD i) ((h4 i).le_domain hu)
  have h10 := key hD₀ (h3.le_domain hu)
  have h11 := hi φ hφ hφc
  have e1 : ‖(D i).closedOp μ ⟨u, (h4 i).le_domain hu⟩ - D₀.closedOp μ ⟨u, h3.le_domain hu⟩‖ₑ =
      eLpNorm ((D i).apply φ - D₀.apply φ) 2 μ := by
    rw [Lp.eNorm_def]
    exact eLpNorm_congr_ae ((Lp.coeFn_sub _ _).trans (h9.sub h10))
  have e2 : ‖u‖ₑ = eLpNorm φ 2 μ := by
    rw [Lp.eNorm_def, eLpNorm_congr_ae h5]
  have e3 : ‖D₀.closedOp μ ⟨u, h3.le_domain hu⟩‖ₑ = eLpNorm (D₀.apply φ) 2 μ := by
    rw [Lp.eNorm_def, eLpNorm_congr_ae h10]
  rw [← e1, ← e2, ← e3, ← ofReal_norm, ← ofReal_norm, ← ofReal_norm,
    ← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _), ← ENNReal.ofReal_mul (hε i)] at h11
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (hε i) (by positivity))).1 h11

/-- **The index is constant along continuous families** of Fredholm operators of first order over a
connected space. Continuity is assumed in the form of relatively bounded changes on smooth functions
with compact support. -/
theorem index_closedOp_eq {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    {D : X → FirstOrder 𝕜 E F F'} (hD : ∀ x, (D x).IsLocallyBounded μ)
    (hF : ∀ x, ((D x).closedOp μ).IsFredholm) {ε : X → X → ℝ} (hε : ∀ x₀ x, 0 ≤ ε x₀ x)
    (hlim : ∀ x₀, Tendsto (ε x₀) (𝓝 x₀) (𝓝 0))
    (h : ∀ x₀, ∀ᶠ x in 𝓝 x₀, ∀ φ : E → F, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      eLpNorm ((D x).apply φ - (D x₀).apply φ) 2 μ ≤
        ENNReal.ofReal (ε x₀ x) * (eLpNorm φ 2 μ + eLpNorm ((D x₀).apply φ) 2 μ)) (x y : X) :
    ((D x).closedOp μ).index = ((D y).closedOp μ).index :=
  LinearPMap.index_eq_of_preconnectedSpace (T := fun x => (D x).closedOp μ) hF
    (continuous_iff_continuousAt.2 fun x₀ =>
      tendsto_graphProj_closedOp hD (hD x₀) (hε x₀) (hlim x₀) (h x₀)) x y

end FirstOrder
