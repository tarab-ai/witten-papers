/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Analysis.L2Integral
import Geomlib.Operators.FirstOrderClosed

/-!
# Sums of differential operators of first order

The closed operator of a sum `D + D'` contains the sum of the closed operators, but its domain can
be larger than the intersection of the two domains. The two agree if `D` and `D'` anticommute, that
is `D* D' + D'* D = 0`. An example with operators which act on different variables is in
`Geomlib.Operators.AnticommutingExample`.

## Main definitions

* The vector space structure on operators of first order: finite sums and multiples.
* `FirstOrder.IsOrthogonal`: the identity `‖(D + D') φ‖² = ‖D φ‖² + ‖D' φ‖²` for test functions.

## Main statements

* `FirstOrder.mem_graph_closedOp_add_iff`: if `‖(D + D') φ‖² = ‖D φ‖² + ‖D' φ‖²` for test functions,
  then the domain of the closed operator of `D + D'` is the intersection of the two domains.
* `FirstOrder.IsOrthogonal.of_anticommute`: the hypothesis holds if `D* D' + D'* D = 0`.
-/

open MeasureTheory Set Filter
open scoped Topology ContDiff ENNReal NNReal InnerProductSpace

variable {𝕜 E F F' : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [NormedSpace ℝ F] [IsScalarTower ℝ 𝕜 F]
  [NormedAddCommGroup F'] [InnerProductSpace 𝕜 F']

namespace FirstOrder

/-! ### Sums -/

noncomputable instance : Add (FirstOrder 𝕜 E F F') :=
  ⟨fun D D' => ⟨D.symbol + D'.symbol, fun x => D.potential x + D'.potential x⟩⟩

variable {D D' : FirstOrder 𝕜 E F F'}

@[simp]
theorem add_symbol : (D + D').symbol = D.symbol + D'.symbol := rfl

@[simp]
theorem add_potential (x : E) : (D + D').potential x = D.potential x + D'.potential x := rfl

@[simp]
theorem add_symbolAt (ξ : E →L[ℝ] ℝ) : (D + D').symbolAt ξ = D.symbolAt ξ + D'.symbolAt ξ := rfl

protected theorem add_apply (φ : E → F) : (D + D').apply φ = D.apply φ + D'.apply φ := by
  funext x
  change (D.symbol _ + D'.symbol _) + (D.potential x _ + D'.potential x _) = _
  rw [Pi.add_apply, apply_apply, apply_apply]
  abel

noncomputable instance : Zero (FirstOrder 𝕜 E F F') := ⟨⟨0, fun _ => 0⟩⟩

noncomputable instance : Neg (FirstOrder 𝕜 E F F') :=
  ⟨fun D => ⟨-D.symbol, fun x => -D.potential x⟩⟩

noncomputable instance : SMul 𝕜 (FirstOrder 𝕜 E F F') :=
  ⟨fun c D => ⟨c • D.symbol, fun x => c • D.potential x⟩⟩

@[simp]
theorem zero_symbol : (0 : FirstOrder 𝕜 E F F').symbol = 0 := rfl

@[simp]
theorem zero_potential (x : E) : (0 : FirstOrder 𝕜 E F F').potential x = 0 := rfl

@[simp]
theorem neg_symbol : (-D).symbol = -D.symbol := rfl

@[simp]
theorem neg_potential (x : E) : (-D).potential x = -D.potential x := rfl

@[simp]
theorem smul_symbol (c : 𝕜) : (c • D).symbol = c • D.symbol := rfl

@[simp]
theorem smul_potential (c : 𝕜) (x : E) : (c • D).potential x = c • D.potential x := rfl

private theorem eq_of (h1 : D.symbol = D'.symbol) (h2 : ∀ x, D.potential x = D'.potential x) :
    D = D' := by
  cases D
  cases D'
  exact congrArg₂ _ h1 (funext h2)

noncomputable instance : AddCommGroup (FirstOrder 𝕜 E F F') where
  add_assoc _ _ _ := eq_of (add_assoc _ _ _) fun _ => add_assoc _ _ _
  zero_add _ := eq_of (zero_add _) fun _ => zero_add _
  add_zero _ := eq_of (add_zero _) fun _ => add_zero _
  add_comm _ _ := eq_of (add_comm _ _) fun _ => add_comm _ _
  neg_add_cancel _ := eq_of (neg_add_cancel _) fun _ => neg_add_cancel _
  nsmul := nsmulRec
  zsmul := zsmulRec

noncomputable instance : Module 𝕜 (FirstOrder 𝕜 E F F') where
  one_smul _ := eq_of (one_smul _ _) fun _ => one_smul _ _
  mul_smul _ _ _ := eq_of (mul_smul _ _ _) fun _ => mul_smul _ _ _
  smul_zero _ := eq_of (smul_zero _) fun _ => smul_zero _
  smul_add _ _ _ := eq_of (smul_add _ _ _) fun _ => smul_add _ _ _
  add_smul _ _ _ := eq_of (add_smul _ _ _) fun _ => add_smul _ _ _
  zero_smul _ := eq_of (zero_smul _ _) fun _ => zero_smul _ _

@[simp]
theorem zero_symbolAt (ξ : E →L[ℝ] ℝ) : (0 : FirstOrder 𝕜 E F F').symbolAt ξ = 0 := rfl

@[simp]
theorem neg_symbolAt (ξ : E →L[ℝ] ℝ) : (-D).symbolAt ξ = -D.symbolAt ξ := rfl

@[simp]
theorem smul_symbolAt (c : 𝕜) (ξ : E →L[ℝ] ℝ) : (c • D).symbolAt ξ = c • D.symbolAt ξ := rfl

protected theorem zero_apply (φ : E → F) : (0 : FirstOrder 𝕜 E F F').apply φ = 0 :=
  funext fun _ => add_zero _

protected theorem neg_apply (φ : E → F) : (-D).apply φ = -D.apply φ :=
  funext fun _ => (neg_add _ _).symm

protected theorem smul_apply (c : 𝕜) (φ : E → F) : (c • D).apply φ = c • D.apply φ :=
  funext fun _ => (smul_add _ _ _).symm

@[simp]
theorem sub_symbol : (D - D').symbol = D.symbol - D'.symbol := by
  rw [sub_eq_add_neg, sub_eq_add_neg, add_symbol, neg_symbol]

@[simp]
theorem sub_potential (x : E) : (D - D').potential x = D.potential x - D'.potential x := by
  rw [sub_eq_add_neg, sub_eq_add_neg, add_potential, neg_potential]

@[simp]
theorem sub_symbolAt (ξ : E →L[ℝ] ℝ) : (D - D').symbolAt ξ = D.symbolAt ξ - D'.symbolAt ξ := by
  rw [sub_eq_add_neg, sub_eq_add_neg, add_symbolAt, neg_symbolAt]

protected theorem sub_apply (φ : E → F) : (D - D').apply φ = D.apply φ - D'.apply φ := by
  rw [sub_eq_add_neg, sub_eq_add_neg, FirstOrder.add_apply, FirstOrder.neg_apply]

section sum

variable {ι : Type*} (s : Finset ι) (P : ι → FirstOrder 𝕜 E F F')

theorem sum_symbolAt (ξ : E →L[ℝ] ℝ) : (∑ i ∈ s, P i).symbolAt ξ = ∑ i ∈ s, (P i).symbolAt ξ :=
  map_sum (⟨⟨fun D => D.symbolAt ξ, rfl⟩, fun _ _ => rfl⟩ : FirstOrder 𝕜 E F F' →+ F →L[𝕜] F') P s

theorem sum_potential (x : E) : (∑ i ∈ s, P i).potential x = ∑ i ∈ s, (P i).potential x :=
  map_sum (⟨⟨fun D => D.potential x, rfl⟩, fun _ _ => rfl⟩ :
    FirstOrder 𝕜 E F F' →+ F →L[𝕜] F') P s

protected theorem sum_apply (φ : E → F) : (∑ i ∈ s, P i).apply φ = ∑ i ∈ s, (P i).apply φ :=
  map_sum (⟨⟨fun D => D.apply φ, FirstOrder.zero_apply φ⟩, fun _ _ => FirstOrder.add_apply φ⟩ :
    FirstOrder 𝕜 E F F' →+ E → F') P s

end sum

variable [MeasurableSpace E] {μ : Measure E}

variable (D D' μ) in
/-- The theorem of Pythagoras `‖(D + D') φ‖² = ‖D φ‖² + ‖D' φ‖²` for smooth functions with compact
support. -/
def IsOrthogonal : Prop :=
  ∀ φ : E → F, ContDiff ℝ ∞ φ → HasCompactSupport φ → ∫ x, ‖(D + D').apply φ x‖ ^ 2 ∂μ =
    (∫ x, ‖D.apply φ x‖ ^ 2 ∂μ) + ∫ x, ‖D'.apply φ x‖ ^ 2 ∂μ

theorem IsLocallyBounded.add (hD : D.IsLocallyBounded μ) (hD' : D'.IsLocallyBounded μ) :
    (D + D').IsLocallyBounded μ := by
  refine ⟨hD.aestronglyMeasurable.add hD'.aestronglyMeasurable, fun K hK => ?_⟩
  obtain ⟨C, hC⟩ := hD.exists_bound K hK
  obtain ⟨C', hC'⟩ := hD'.exists_bound K hK
  exact ⟨C + C', fun x hx => (norm_add_le _ _).trans (add_le_add (hC x hx) (hC' x hx))⟩

theorem IsLocallyBounded.zero : (0 : FirstOrder 𝕜 E F F').IsLocallyBounded μ :=
  ⟨aestronglyMeasurable_const, fun _ _ => ⟨0, fun _ _ => norm_zero.le⟩⟩

theorem IsLocallyBounded.const_smul (hD : D.IsLocallyBounded μ) (c : 𝕜) :
    (c • D).IsLocallyBounded μ := by
  refine ⟨hD.aestronglyMeasurable.const_smul c, fun K hK => ?_⟩
  obtain ⟨C, hC⟩ := hD.exists_bound K hK
  exact ⟨‖c‖ * C, fun x hx => (norm_smul_le _ _).trans (by gcongr; exact hC x hx)⟩

theorem IsLocallyBounded.neg (hD : D.IsLocallyBounded μ) : (-D).IsLocallyBounded μ :=
  ⟨hD.aestronglyMeasurable.neg, fun K hK =>
    (hD.exists_bound K hK).imp fun _ hC x hx => (norm_neg _).trans_le (hC x hx)⟩

theorem IsLocallyBounded.sum {ι : Type*} {s : Finset ι} {P : ι → FirstOrder 𝕜 E F F'}
    (h : ∀ i ∈ s, (P i).IsLocallyBounded μ) : (∑ i ∈ s, P i).IsLocallyBounded μ :=
  Finset.sum_induction P (IsLocallyBounded · μ) (fun _ _ => .add) .zero h

private theorem norm_sq_add_of_mem_testGraph [μ.IsOpenPosMeasure]
    (h : IsOrthogonal D D' μ)
    {u : Lp F 2 μ} {a b : Lp F' 2 μ} (ha : (u, a) ∈ D.testGraph μ) (hb : (u, b) ∈ D'.testGraph μ) :
    ‖a + b‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
  obtain ⟨φ, hφ, hφc, h1, h2⟩ := ha
  obtain ⟨ψ, hψ, -, h3, h4⟩ := hb
  obtain rfl : φ = ψ := (hφ.continuous.ae_eq_iff_eq μ hψ.continuous).1 (h1.symm.trans h3)
  have h5 : (a + b : Lp F' 2 μ) =ᵐ[μ] (D + D').apply φ := by
    filter_upwards [h2, h4, Lp.coeFn_add a b] with x e1 e2 e3
    rw [e3, Pi.add_apply, e1, e2, FirstOrder.add_apply, Pi.add_apply]
  rw [← Lp.integral_norm_sq_eq, ← Lp.integral_norm_sq_eq, ← Lp.integral_norm_sq_eq,
    integral_congr_ae (h5.mono fun x hx => congrArg (‖·‖ ^ 2) hx),
    integral_congr_ae (h2.mono fun x hx => congrArg (‖·‖ ^ 2) hx),
    integral_congr_ae (h4.mono fun x hx => congrArg (‖·‖ ^ 2) hx)]
  exact h φ hφ hφc

variable [FiniteDimensional ℝ E] [BorelSpace E]

omit [FiniteDimensional ℝ E] in
theorem exists_of_mem_testGraph_add [IsFiniteMeasureOnCompacts μ] (hD : D.IsLocallyBounded μ)
    (hD' : D'.IsLocallyBounded μ)
    {p : Lp F 2 μ × Lp F' 2 μ} (hp : p ∈ (D + D').testGraph μ) : ∃ w₁ w₂ : Lp F' 2 μ,
      (p.1, w₁) ∈ D.testGraph μ ∧ (p.1, w₂) ∈ D'.testGraph μ ∧ p.2 = w₁ + w₂ := by
  obtain ⟨φ, hφ, hφc, h1, h2⟩ := hp
  have m1 := hD.memLp_apply (hφ.of_le (by simp)) hφc 2
  have m2 := hD'.memLp_apply (hφ.of_le (by simp)) hφc 2
  refine ⟨m1.toLp _, m2.toLp _, ⟨φ, hφ, hφc, h1, m1.coeFn_toLp⟩, ⟨φ, hφ, hφc, h1, m2.coeFn_toLp⟩,
    Lp.ext ?_⟩
  filter_upwards [h2, m1.coeFn_toLp, m2.coeFn_toLp, Lp.coeFn_add (m1.toLp _) (m2.toLp _)]
    with x e1 e2 e3 e4
  rw [e1, e4, Pi.add_apply, e2, e3, FirstOrder.add_apply, Pi.add_apply]

omit [FiniteDimensional ℝ E] in
/-- Operators with orthogonal values. -/
theorem IsOrthogonal.of_inner_eq_zero [IsFiniteMeasureOnCompacts μ]
    (hD : D.IsLocallyBounded μ) (hD' : D'.IsLocallyBounded μ)
    (h : ∀ φ : E → F, ContDiff ℝ ∞ φ → ∀ x, ⟪D.apply φ x, D'.apply φ x⟫_𝕜 = 0) :
    IsOrthogonal D D' μ := by
  intro φ hφ hφc
  have m1 := hD.memLp_apply (hφ.of_le (by simp)) hφc 2
  have m2 := hD'.memLp_apply (hφ.of_le (by simp)) hφc 2
  have i1 : Integrable (fun x => ‖D.apply φ x‖ ^ 2) μ := m1.integrable_norm_pow two_ne_zero
  have i2 : Integrable (fun x => ‖D'.apply φ x‖ ^ 2) μ := m2.integrable_norm_pow two_ne_zero
  refine Eq.trans (integral_congr_ae (Eventually.of_forall fun x => ?_)) (integral_add i1 i2)
  dsimp only
  rw [FirstOrder.add_apply, Pi.add_apply, norm_add_sq (𝕜 := 𝕜), h φ hφ x, map_zero, mul_zero,
    add_zero]

section closed

variable [NormedSpace ℝ F'] [IsScalarTower ℝ 𝕜 F'] [CompleteSpace F] [CompleteSpace F']

omit [MeasurableSpace E] [BorelSpace E] in
theorem formalAdjoint_add :
    (D + D').formalAdjoint = D.formalAdjoint + D'.formalAdjoint := by
  refine ext_symbolAt (fun ξ => ?_) (funext fun x => ?_)
  · rw [add_symbolAt, symbolAt_formalAdjoint, symbolAt_formalAdjoint, symbolAt_formalAdjoint,
      add_symbolAt, map_add, neg_add]
  · rw [add_potential, formalAdjoint_potential, formalAdjoint_potential, formalAdjoint_potential,
      add_potential, map_add]

omit [MeasurableSpace E] [BorelSpace E] in
theorem formalAdjoint_smul (c : 𝕜) :
    (c • D).formalAdjoint = starRingEnd 𝕜 c • D.formalAdjoint := by
  refine ext_symbolAt (fun ξ => ?_) (funext fun x => ?_)
  · rw [smul_symbolAt, symbolAt_formalAdjoint, symbolAt_formalAdjoint, smul_symbolAt, map_smulₛₗ,
      smul_neg]
  · rw [smul_potential, formalAdjoint_potential, formalAdjoint_potential, smul_potential,
      map_smulₛₗ]

omit [MeasurableSpace E] [BorelSpace E] in
theorem formalAdjoint_sum {ι : Type*} (s : Finset ι) (P : ι → FirstOrder 𝕜 E F F') :
    (∑ i ∈ s, P i).formalAdjoint = ∑ i ∈ s, (P i).formalAdjoint := by
  refine ext_symbolAt (fun ξ => ?_) (funext fun x => ?_)
  · simp only [sum_symbolAt, symbolAt_formalAdjoint, map_sum, Finset.sum_neg_distrib]
  · simp only [sum_potential, formalAdjoint_potential, map_sum]

variable [μ.IsAddHaarMeasure]

/-- The sum of the closed operators is contained in the closed operator of the sum. -/
theorem add_mem_graph_closedOp (hD : D.IsLocallyBounded μ) (hD' : D'.IsLocallyBounded μ)
    {u : Lp F 2 μ} {w w' : Lp F' 2 μ} (h : (u, w) ∈ (D.closedOp μ).graph)
    (h' : (u, w') ∈ (D'.closedOp μ).graph) : (u, w + w') ∈ ((D + D').closedOp μ).graph := by
  rw [closedOp_eq_maxOp (hD.add hD'), maxOp, formalAdjoint_add, LinearPMap.mem_graph_adjoint_iff
    (hD.formalAdjoint.add hD'.formalAdjoint).dense_domain_testOp]
  intro x
  have h1 := (D.formalAdjoint + D'.formalAdjoint).testOp μ |>.mem_graph x
  rw [graph_testOp] at h1
  obtain ⟨z, z', h2, h3, h4⟩ := exists_of_mem_testGraph_add hD.formalAdjoint hD'.formalAdjoint h1
  rw [← graph_testOp] at h2 h3
  have h5 := inner_eq_inner_of_mem_graph hD h
    (LinearPMap.le_graph_of_le (LinearPMap.le_closure _) h2)
  have h6 := inner_eq_inner_of_mem_graph hD' h'
    (LinearPMap.le_graph_of_le (LinearPMap.le_closure _) h3)
  dsimp only at h4 h5 h6
  rw [h4, inner_add_left, inner_add_right, ← inner_conj_symm z u, ← h5, inner_conj_symm,
    ← inner_conj_symm z' u, ← h6, inner_conj_symm]

private theorem cauchySeq_of_norm_sub_le {G G' : Type*} [NormedAddCommGroup G]
    [NormedAddCommGroup G'] {a : ℕ → G} {b : ℕ → G'} (hb : CauchySeq b)
    (h : ∀ m n, ‖a m - a n‖ ≤ ‖b m - b n‖) : CauchySeq a := by
  rw [Metric.cauchySeq_iff] at hb ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := hb ε hε
  refine ⟨N, fun m hm n hn => ?_⟩
  rw [dist_eq_norm]
  exact (h m n).trans_lt (by simpa only [dist_eq_norm] using hN m hm n hn)

/-- **Orthogonal sums.** If `‖(D + D') φ‖² = ‖D φ‖² + ‖D' φ‖²` for smooth functions with compact
support, then the closed operator of `D + D'` is the sum of the closed operators on the intersection
of the domains, and the same identity holds there. -/
theorem mem_graph_closedOp_add_iff (hD : D.IsLocallyBounded μ) (hD' : D'.IsLocallyBounded μ)
    (h : IsOrthogonal D D' μ)
    {u : Lp F 2 μ} {w : Lp F' 2 μ} : (u, w) ∈ ((D + D').closedOp μ).graph ↔
      ∃ w₁ w₂ : Lp F' 2 μ, (u, w₁) ∈ (D.closedOp μ).graph ∧ (u, w₂) ∈ (D'.closedOp μ).graph ∧
        w = w₁ + w₂ ∧ ‖w‖ ^ 2 = ‖w₁‖ ^ 2 + ‖w₂‖ ^ 2 := by
  constructor
  swap
  · rintro ⟨w₁, w₂, h1, h2, rfl, -⟩
    exact add_mem_graph_closedOp hD hD' h1 h2
  intro huw
  have h0 : (u, w) ∈ closure (((D + D').testOp μ).graph : Set (Lp F 2 μ × Lp F' 2 μ)) := by
    rw [← Submodule.topologicalClosure_coe,
      (isClosable_testOp (hD.add hD')).graph_closure_eq_closure_graph]
    exact huw
  obtain ⟨p, hp, hlim⟩ := mem_closure_iff_seq_limit.1 h0
  have h1 (n : ℕ) := exists_of_mem_testGraph_add hD hD' (p := p n) (by
    rw [← graph_testOp]
    exact hp n)
  choose a b ha hb hab using h1
  have key (m n : ℕ) : ‖(p m).2 - (p n).2‖ ^ 2 = ‖a m - a n‖ ^ 2 + ‖b m - b n‖ ^ 2 := by
    rw [hab, hab, add_sub_add_comm]
    exact norm_sq_add_of_mem_testGraph h ((D.testGraph μ).sub_mem (ha m) (ha n))
      ((D'.testGraph μ).sub_mem (hb m) (hb n))
  have l1 := hlim.fst_nhds
  have l2 := hlim.snd_nhds
  obtain ⟨w₁, hw₁⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_norm_sub_le (a := a) l2.cauchySeq
    fun m n => (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by rw [key]; nlinarith))
  obtain ⟨w₂, hw₂⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_norm_sub_le (a := b) l2.cauchySeq
    fun m n => (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by rw [key]; nlinarith))
  have hw : w = w₁ + w₂ :=
    tendsto_nhds_unique l2 ((hw₁.add hw₂).congr fun n => (hab n).symm)
  have c1 : IsClosed ((D.closedOp μ).graph : Set (Lp F 2 μ × Lp F' 2 μ)) := isClosed_closedOp hD
  have c2 : IsClosed ((D'.closedOp μ).graph : Set (Lp F 2 μ × Lp F' 2 μ)) := isClosed_closedOp hD'
  refine ⟨w₁, w₂, c1.mem_of_tendsto (l1.prodMk_nhds hw₁) (Eventually.of_forall fun n => ?_),
    c2.mem_of_tendsto (l1.prodMk_nhds hw₂) (Eventually.of_forall fun n => ?_), hw, ?_⟩
  · refine LinearPMap.le_graph_of_le (LinearPMap.le_closure _) ?_
    rw [graph_testOp]
    exact ha n
  · refine LinearPMap.le_graph_of_le (LinearPMap.le_closure _) ?_
    rw [graph_testOp]
    exact hb n
  · refine tendsto_nhds_unique (l2.norm.pow 2) (((hw₁.norm.pow 2).add (hw₂.norm.pow 2)).congr
      fun n => ?_)
    rw [hab, norm_sq_add_of_mem_testGraph h (ha n) (hb n)]

/-- If `D* D' φ + D'* D φ = 0`, then `‖(D + D') φ‖² = ‖D φ‖² + ‖D' φ‖²`. -/
theorem integral_norm_sq_apply_add (hD : D.IsLocallyBounded μ) (hD' : D'.IsLocallyBounded μ)
    {φ : E → F} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) (h1 : ContDiff ℝ 1 (D.apply φ))
    (h1' : ContDiff ℝ 1 (D'.apply φ))
    (h : D.formalAdjoint.apply (D'.apply φ) + D'.formalAdjoint.apply (D.apply φ) = 0) :
    ∫ x, ‖(D + D').apply φ x‖ ^ 2 ∂μ =
      (∫ x, ‖D.apply φ x‖ ^ 2 ∂μ) + ∫ x, ‖D'.apply φ x‖ ^ 2 ∂μ := by
  have c (D : FirstOrder 𝕜 E F F') : HasCompactSupport (D.apply φ) := by
    refine hφc.mono' fun x hx => ?_
    by_contra h2
    have h3 : fderiv ℝ φ x = 0 := image_eq_zero_of_notMem_tsupport
      fun h4 => h2 (tsupport_fderiv_subset ℝ h4)
    exact hx (by rw [apply_apply, h3, image_eq_zero_of_notMem_tsupport h2, map_zero, map_zero,
      add_zero])
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by simp)
  have g1 := integral_inner_apply hD hφ1 h1' (c D')
  have g2 := integral_inner_apply hD' hφ1 h1 (c D)
  have m1 := h1.continuous.memLp_of_hasCompactSupport (p := 2) (μ := μ) (c D)
  have m2 := h1'.continuous.memLp_of_hasCompactSupport (p := 2) (μ := μ) (c D')
  have m0 := hφ.continuous.memLp_of_hasCompactSupport (p := 2) (μ := μ) hφc
  have m3 := hD.formalAdjoint.memLp_apply h1' (c D') 2
  have m4 := hD'.formalAdjoint.memLp_apply h1 (c D) 2
  have g3 : (∫ x, ⟪D.apply φ x, D'.apply φ x⟫_𝕜 ∂μ) +
      ∫ x, ⟪D'.apply φ x, D.apply φ x⟫_𝕜 ∂μ = 0 := by
    rw [g1, g2, ← integral_add (m0.integrable_inner 𝕜 m3) (m0.integrable_inner 𝕜 m4)]
    refine integral_eq_zero_of_ae (Eventually.of_forall fun x => ?_)
    dsimp only
    rw [← inner_add_right, ← Pi.add_apply (D.formalAdjoint.apply _), h, Pi.zero_apply,
      inner_zero_right, Pi.zero_apply]
  have i1 : Integrable (fun x => ‖D.apply φ x‖ ^ 2) μ := m1.integrable_norm_pow two_ne_zero
  have i2 : Integrable (fun x => ‖D'.apply φ x‖ ^ 2) μ := m2.integrable_norm_pow two_ne_zero
  have i3 := (m1.integrable_inner 𝕜 m2).add (m2.integrable_inner 𝕜 m1)
  have i4 := i3.re
  have g4 (x : E) : ‖(D + D').apply φ x‖ ^ 2 = ‖D.apply φ x‖ ^ 2 + ‖D'.apply φ x‖ ^ 2 +
      RCLike.re (⟪D.apply φ x, D'.apply φ x⟫_𝕜 + ⟪D'.apply φ x, D.apply φ x⟫_𝕜) := by
    rw [FirstOrder.add_apply, Pi.add_apply, map_add, inner_re_symm (𝕜 := 𝕜) (D'.apply φ x),
      norm_add_sq (𝕜 := 𝕜)]
    ring
  have g5 : ∫ x, RCLike.re (⟪D.apply φ x, D'.apply φ x⟫_𝕜 + ⟪D'.apply φ x, D.apply φ x⟫_𝕜) ∂μ =
      0 := by
    refine (integral_re i3).trans ?_
    refine (congrArg RCLike.re ((integral_add (m1.integrable_inner 𝕜 m2)
      (m2.integrable_inner 𝕜 m1)).trans g3)).trans (map_zero _)
  rw [integral_congr_ae (Eventually.of_forall g4)]
  refine (integral_add (i1.add i2) i4).trans ?_
  refine (congrArg₂ (· + ·) (integral_add i1 i2) g5).trans (add_zero _)

/-- **Anticommuting operators.** If `D* D' + D'* D = 0` on smooth functions with compact support,
then `‖(D + D') φ‖² = ‖D φ‖² + ‖D' φ‖²`. -/
theorem IsOrthogonal.of_anticommute (hD : D.IsLocallyBounded μ) (hD' : D'.IsLocallyBounded μ)
    (h1 : ContDiff ℝ 1 D.potential) (h1' : ContDiff ℝ 1 D'.potential)
    (h : ∀ φ : E → F, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      D.formalAdjoint.apply (D'.apply φ) + D'.formalAdjoint.apply (D.apply φ) = 0) :
    IsOrthogonal D D' μ := by
  have key {D : FirstOrder 𝕜 E F F'} (h1 : ContDiff ℝ 1 D.potential) {φ : E → F}
      (hφ : ContDiff ℝ ∞ φ) : ContDiff ℝ 1 (D.apply φ) := by
    have h2 : ContDiff ℝ 1 (fderiv ℝ φ) := (hφ.fderiv_right (m := ∞) (by simp)).of_le (by simp)
    have h3 : ContDiff ℝ 1 fun x => D.potential x (φ x) :=
      ((ContinuousLinearMap.restrictScalarsL 𝕜 F F' ℝ ℝ).contDiff.comp h1).clm_apply
        (hφ.of_le (by simp))
    exact ((D.symbol.restrictScalars ℝ).contDiff.comp h2).add h3
  exact fun φ hφ hφc => integral_norm_sq_apply_add hD hD' hφ hφc (key h1 hφ) (key h1' hφ)
    (h φ hφ hφc)

end closed

end FirstOrder
