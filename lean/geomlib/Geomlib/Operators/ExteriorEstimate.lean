/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Operators.FirstOrderFamily
import Geomlib.Operators.FirstOrderSum
import Geomlib.Operators.Tight

/-!
# The Fredholm property and the behaviour near infinity

An elliptic operator `D` of first order is Fredholm if and only if `D` and its adjoint satisfy
estimates `‖D u‖ ≥ c ‖u‖` for the functions `u` which vanish on a large ball. One direction is
`FirstOrder.IsElliptic.isFredholm_of_exterior_estimate`. The other direction holds for all Fredholm
operators in `L²`: the projection of `u` onto the finite-dimensional kernel is small if `u` vanishes
on a large ball.

So the Fredholm property depends only on the coefficients outside a ball, and by the invariance of
the index along continuous families the same is true for the index.

## Main statements

* `LinearPMap.IsFredholm.exists_exterior_estimate`: the estimate for all Fredholm operators.
* `FirstOrder.IsElliptic.isFredholm_iff_exterior_estimate`: the characterisation.
* `FirstOrder.IsElliptic.isFredholm_and_index_eq_of_potential_eq`: **changes of the potential inside
  a ball** preserve the Fredholm property and the index.

An example with the index one is `FirstOrder.index_lineOp_of_eq_tanh`.
-/

open MeasureTheory Set Filter Metric
open scoped Topology ContDiff ENNReal NNReal InnerProductSpace

/-! ### Functions which vanish on a large ball -/

section general

variable {𝕜 E F K : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F] {μ : Measure E}

omit [CompleteSpace F] in
/-- The inner product with a function `f` in `L²` is small for the functions which vanish on a large
ball. -/
theorem exists_norm_inner_le_of_eq_zero_on_ball (f : Lp F 2 μ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ R : ℝ in atTop, ∀ u : Lp F 2 μ, (∀ᵐ x ∂μ, ‖x‖ < R → u x = 0) →
      ‖⟪f, u⟫_𝕜‖ ≤ ε * ‖u‖ := by
  obtain ⟨n, hn⟩ := (((Lp.memLp f).tendsto_eLpNorm_compl_closedBall two_ne_zero
    ENNReal.ofNat_ne_top).eventually (ge_mem_nhds (ENNReal.ofReal_pos.2 hε))).exists
  filter_upwards [eventually_gt_atTop (n : ℝ)] with R hR u hu
  let A : Set E := (closedBall 0 n)ᶜ
  have hA : MeasurableSet A := measurableSet_closedBall.compl
  have hg : MemLp (A.indicator f) 2 μ := (Lp.memLp f).indicator hA.nullMeasurableSet
  have h2 : ⟪f, u⟫_𝕜 = ⟪hg.toLp, u⟫_𝕜 := by
    rw [L2.inner_def, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hg.coeFn_toLp, hu] with x h3 h4
    rw [h3]
    by_cases hx : x ∈ A
    · rw [indicator_of_mem hx]
    · have h5 : ‖x‖ ≤ n := by simpa [A] using hx
      rw [h4 (h5.trans_lt hR), inner_zero_right, inner_zero_right]
  rw [h2]
  refine (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  rw [Lp.norm_toLp, eLpNorm_indicator_eq_eLpNorm_restrict hA.nullMeasurableSet]
  exact ENNReal.toReal_le_of_le_ofReal hε.le hn

omit [CompleteSpace F] in
/-- The projection onto a finite-dimensional subspace of `L²` is small on the functions which vanish
on a large ball. -/
theorem exists_norm_starProjection_le_of_eq_zero_on_ball (M : Submodule 𝕜 (Lp F 2 μ))
    [FiniteDimensional 𝕜 M] {ε : ℝ} (hε : 0 < ε) : ∀ᶠ R : ℝ in atTop, ∀ u : Lp F 2 μ,
      (∀ᵐ x ∂μ, ‖x‖ < R → u x = 0) → ‖M.starProjection u‖ ≤ ε * ‖u‖ := by
  let b := stdOrthonormalBasis 𝕜 M
  have hη : 0 < ε / (Module.finrank 𝕜 M + 1) := by positivity
  filter_upwards [eventually_all.2 fun i =>
    exists_norm_inner_le_of_eq_zero_on_ball (𝕜 := 𝕜) (b i : Lp F 2 μ) hη] with R hR u hu
  have h1 : M.starProjection u = ((M.orthogonalProjectionOnto u : M) : Lp F 2 μ) := rfl
  rw [h1, Submodule.norm_coe, b.orthogonalProjectionOnto_apply_eq_sum]
  calc ‖∑ i, ⟪(b i : Lp F 2 μ), u⟫_𝕜 • b i‖ ≤ ∑ i, ‖⟪(b i : Lp F 2 μ), u⟫_𝕜 • b i‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _i : Fin (Module.finrank 𝕜 M), ε / (Module.finrank 𝕜 M + 1) * ‖u‖ := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [norm_smul, b.orthonormal.norm_eq_one, mul_one]
        exact hR i u hu
    _ = Module.finrank 𝕜 M / (Module.finrank 𝕜 M + 1) * ε * ‖u‖ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
    _ ≤ 1 * ε * ‖u‖ := by
        gcongr
        exact (div_le_one (by positivity)).2 (by linarith)
    _ = ε * ‖u‖ := by rw [one_mul]

variable [NormedAddCommGroup K] [InnerProductSpace 𝕜 K] [CompleteSpace K]

/-- **The estimate near infinity for a Fredholm operator** `T` in `L²`: there are `c > 0` and `R`
such that `c ‖u‖ ≤ ‖T u‖` for all `u` in the domain which vanish on the ball of radius `R`. -/
theorem LinearPMap.IsFredholm.exists_exterior_estimate {T : Lp F 2 μ →ₗ.[𝕜] K} (hT : T.IsFredholm) :
    ∃ c R : ℝ, 0 < c ∧ ∀ (u : Lp F 2 μ) (w : K), (u, w) ∈ T.graph →
      (∀ᵐ x ∂μ, ‖x‖ < R → u x = 0) → c * ‖u‖ ≤ ‖w‖ := by
  have := hT.finiteDimensional_ker
  obtain ⟨δ, hδ, hgap⟩ := hT.exists_gap
  obtain ⟨R, hR⟩ := (exists_norm_starProjection_le_of_eq_zero_on_ball T.ker one_half_pos).exists
  refine ⟨δ / 2, R, half_pos hδ, fun u w huw hu => ?_⟩
  have h1 : (T.ker.starProjection u, (0 : K)) ∈ T.graph :=
    LinearPMap.mem_ker_iff_mem_graph.1 (T.ker.starProjection_apply_mem u)
  have h2 := T.graph.sub_mem huw h1
  rw [Prod.mk_sub_mk, sub_zero] at h2
  obtain ⟨y, hy1, hy2⟩ := (LinearPMap.mem_graph_iff _).1 h2
  dsimp only at hy1 hy2
  have h3 := hgap y (hy1 ▸ T.ker.sub_starProjection_mem_orthogonal u)
  rw [hy1, hy2] at h3
  have h4 : ‖u‖ ≤ ‖u - T.ker.starProjection u‖ + ‖T.ker.starProjection u‖ := by
    simpa using norm_add_le (u - T.ker.starProjection u) (T.ker.starProjection u)
  have h5 : ‖u‖ / 2 ≤ ‖u - T.ker.starProjection u‖ := by linarith [hR u hu]
  calc δ / 2 * ‖u‖ = δ * (‖u‖ / 2) := by ring
    _ ≤ ‖w‖ := (mul_le_mul_of_nonneg_left h5 hδ.le).trans h3

end general

/-! ### Operators of first order -/

namespace FirstOrder

variable {𝕜 E F F' : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [NormedSpace ℝ F] [IsScalarTower ℝ 𝕜 F]
  [NormedAddCommGroup F'] [InnerProductSpace 𝕜 F'] [MeasurableSpace E] [NormedSpace ℝ F']
  [IsScalarTower ℝ 𝕜 F'] [FiniteDimensional ℝ E] [FiniteDimensional 𝕜 F] [FiniteDimensional 𝕜 F']
  [CompleteSpace F] [CompleteSpace F'] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {D D₀ : FirstOrder 𝕜 E F F'} {K K' : ℝ≥0}

/-- **Fredholm operators of first order.** If `D` and its formal adjoint are elliptic, then the
closed operator is Fredholm if and only if `‖D u‖ ≥ c ‖u‖` for the functions `u` which vanish on a
large ball, and the same holds for the formal adjoint. -/
theorem IsElliptic.isFredholm_iff_exterior_estimate (h : D.IsElliptic K μ)
    (h' : D.formalAdjoint.IsElliptic K' μ) (hD : D.IsLocallyBounded μ) :
    (D.closedOp μ).IsFredholm ↔
      (∃ c R : ℝ, 0 < c ∧ ∀ (u : Lp F 2 μ) (w : Lp F' 2 μ), (u, w) ∈ (D.closedOp μ).graph →
        (∀ᵐ x ∂μ, ‖x‖ < R → u x = 0) → c * ‖u‖ ≤ ‖w‖) ∧
      ∃ c R : ℝ, 0 < c ∧ ∀ (u : Lp F' 2 μ) (w : Lp F 2 μ),
        (u, w) ∈ (D.formalAdjoint.closedOp μ).graph → (∀ᵐ x ∂μ, ‖x‖ < R → u x = 0) →
          c * ‖u‖ ≤ ‖w‖ := by
  refine ⟨fun hF => ⟨hF.exists_exterior_estimate, ?_⟩, fun ⟨⟨c, R, hc, he⟩, c', R', hc', he'⟩ =>
    h.isFredholm_of_exterior_estimate h' hD hc he hc' he'⟩
  rw [← adjoint_closedOp hD]
  exact (hF.adjoint (dense_domain_closedOp hD)).exists_exterior_estimate

omit [MeasurableSpace E] [FiniteDimensional 𝕜 F] [FiniteDimensional 𝕜 F'] [BorelSpace E] in
private theorem formalAdjoint_symbol_congr (hs : D₀.symbol = D.symbol) :
    D₀.formalAdjoint.symbol = D.formalAdjoint.symbol := by
  simp only [formalAdjoint, symbolAt, hs]

omit [FiniteDimensional 𝕜 F] [FiniteDimensional 𝕜 F'] in
/-- An estimate near infinity for `D₀` gives one for an operator `D` with the same symbol and the
same potential outside a ball. -/
private theorem exterior_estimate_congr (hD : D.IsLocallyBounded μ) (hD₀ : D₀.IsLocallyBounded μ)
    (hs : D₀.symbol = D.symbol) {R : ℝ} (hV : ∀ x, R ≤ ‖x‖ → D₀.potential x = D.potential x)
    (h : ∃ c R : ℝ, 0 < c ∧ ∀ (u : Lp F 2 μ) (w : Lp F' 2 μ), (u, w) ∈ (D₀.closedOp μ).graph →
      (∀ᵐ x ∂μ, ‖x‖ < R → u x = 0) → c * ‖u‖ ≤ ‖w‖) :
    ∃ c R : ℝ, 0 < c ∧ ∀ (u : Lp F 2 μ) (w : Lp F' 2 μ), (u, w) ∈ (D.closedOp μ).graph →
      (∀ᵐ x ∂μ, ‖x‖ < R → u x = 0) → c * ‖u‖ ≤ ‖w‖ := by
  obtain ⟨c, R₀, hc, he⟩ := h
  refine ⟨c, max R R₀, hc, fun u w huw hu => he u w (mem_graph_closedOp_congr hD hD₀ hs
    (hu.mono fun x hx => ?_) huw) (hu.mono fun x hx h1 => hx (h1.trans_le (le_max_right _ _)))⟩
  rcases lt_or_ge ‖x‖ R with h1 | h1
  · rw [hx (h1.trans_le (le_max_left _ _)), map_zero, map_zero]
  · rw [hV x h1]

private theorem isFredholm_of_potential_eq (h : D.IsElliptic K μ)
    (h' : D.formalAdjoint.IsElliptic K' μ) (hD : D.IsLocallyBounded μ)
    (hD₀ : D₀.IsLocallyBounded μ) (hs : D₀.symbol = D.symbol) {R : ℝ}
    (hV : ∀ x, R ≤ ‖x‖ → D₀.potential x = D.potential x) (hF : (D₀.closedOp μ).IsFredholm) :
    (D.closedOp μ).IsFredholm := by
  have h1 := hF.adjoint (dense_domain_closedOp hD₀)
  rw [adjoint_closedOp hD₀] at h1
  exact (h.isFredholm_iff_exterior_estimate h' hD).2
    ⟨exterior_estimate_congr hD hD₀ hs hV hF.exists_exterior_estimate,
      exterior_estimate_congr hD.formalAdjoint hD₀.formalAdjoint (formalAdjoint_symbol_congr hs)
        (fun x hx => by rw [formalAdjoint_potential, formalAdjoint_potential, hV x hx])
        h1.exists_exterior_estimate⟩

/-- **The Fredholm property and the index depend only on the potential near infinity.** Let `D` and
its formal adjoint be elliptic, and let `D₀` be an operator with the same symbol whose potential
agrees with that of `D` outside a ball. If the closed operator of `D₀` is Fredholm, then so is that
of `D`, and the two have the same index. -/
theorem IsElliptic.isFredholm_and_index_eq_of_potential_eq (h : D.IsElliptic K μ)
    (h' : D.formalAdjoint.IsElliptic K' μ) (hD : D.IsLocallyBounded μ)
    (hD₀ : D₀.IsLocallyBounded μ) (hs : D₀.symbol = D.symbol) {R : ℝ}
    (hV : ∀ x, R ≤ ‖x‖ → D₀.potential x = D.potential x) (hF : (D₀.closedOp μ).IsFredholm) :
    (D.closedOp μ).IsFredholm ∧ (D.closedOp μ).index = (D₀.closedOp μ).index := by
  refine ⟨isFredholm_of_potential_eq h h' hD hD₀ hs hV hF, ?_⟩
  have := FiniteDimensional.proper_real E
  -- the potentials differ by a bounded function
  obtain ⟨C, hC⟩ := (hD₀.add hD.neg).exists_bound _ (isCompact_closedBall (0 : E) R)
  have hC' (x : E) : ‖(D₀ - D).potential x‖ ≤ max C 0 := by
    rcases le_total R ‖x‖ with hx | hx
    · rw [sub_potential, hV x hx, sub_self, norm_zero]
      exact le_max_right _ _
    · rw [sub_eq_add_neg]
      exact (hC x (by simpa using hx)).trans (le_max_left _ _)
  -- the segment from `D` to `D₀`
  let P (t : ℝ) : FirstOrder 𝕜 E F F' := D + (t : 𝕜) • (D₀ - D)
  have p1 (t : ℝ) : (P t).symbol = D.symbol := by simp [P, hs]
  have p2 (t : ℝ) : (P t).IsLocallyBounded μ := by
    refine hD.add (IsLocallyBounded.const_smul ?_ _)
    rw [sub_eq_add_neg]
    exact hD₀.add hD.neg
  have p3 (t : ℝ) : ((P t).closedOp μ).IsFredholm := by
    refine isFredholm_of_potential_eq (D := P t) (K := K) (K' := K') (fun φ hφ hφc => ?_)
      (fun φ hφ hφc => ?_) (p2 t) hD₀ (hs.trans (p1 t).symm) (R := R) (fun x hx => ?_) hF
    · rw [p1]
      exact h φ hφ hφc
    · rw [formalAdjoint_symbol_congr (p1 t)]
      exact h' φ hφ hφc
    · simp [P, hV x hx]
  have h1 : ((P 0).closedOp μ).index = ((P 1).closedOp μ).index := by
    refine index_closedOp_eq (D := P) p2 p3 (ε := fun t₀ t => |t - t₀| * max C 0)
      (fun t₀ t => by positivity) (fun t₀ => Continuous.tendsto' (by fun_prop) _ _ (by simp))
      (fun t₀ => Eventually.of_forall fun t φ hφ hφc => ?_) 0 1
    have m1 (s : ℝ) := ((p2 s).memLp_apply (hφ.of_le (by simp)) hφc 2).aestronglyMeasurable
    refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul ((m1 t).sub (m1 t₀))
      (Eventually.of_forall fun x => ?_) 2).trans (by gcongr; exact le_self_add)
    have h2 : ((P t).apply φ - (P t₀).apply φ) x =
        ((t - t₀ : ℝ) : 𝕜) • (D₀ - D).potential x (φ x) := by
      rw [Pi.sub_apply, apply_apply, apply_apply, p1, p1, add_sub_add_left_eq_sub]
      simp only [P, add_potential, smul_potential, _root_.add_apply, _root_.smul_apply, sub_smul,
        RCLike.ofReal_sub, add_sub_add_left_eq_sub]
    rw [h2, norm_smul, RCLike.norm_ofReal, mul_assoc]
    gcongr
    exact ContinuousLinearMap.le_of_opNorm_le _ (hC' x) _
  have e0 : P 0 = D := by simp [P]
  have e1 : P 1 = D₀ := by simp [P]
  rwa [e0, e1] at h1

end FirstOrder
