/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Operators.FirstOrderClosed
import Geomlib.Operators.CompactEmbedding
import Geomlib.Sobolev.Rellich

/-!
# Elliptic operators of first order: local estimates and compactness

An operator `D` of first order with constant symbol is called elliptic with the constant `K` if
`‖φ'‖ ≤ K ‖σ(φ')‖` in `L²` for all smooth functions `φ` with compact support, where `σ` is the
symbol.

## Main statements

* `FirstOrder.IsElliptic.of_pointwise`: ellipticity from an estimate of the symbol;
  `FirstOrder.IsElliptic.of_isAddHaarMeasure`: independence of the Haar measure.
* `FirstOrder.IsElliptic.exists_hasWeakFDeriv`: the elements of the domain of the closed operator
  have a weak derivative, and `D u = σ(u') + V u`.
* `FirstOrder.exists_eLpNorm_restrict_le`: bounds of the derivative on compact sets, with constants
  which depend only on `K`, the norm of the symbol, and bounds of the potential on a compact set.
* `FirstOrder.exists_subseq_tendsto_of_tight`: a sequence with bounded graph norms and no loss of
  mass at infinity has a convergent subsequence; also for a sequence of operators.
* `FirstOrder.IsElliptic.hasCompactEmbedding_closedOp`: compact embedding, if the graph norm
  controls `∫ W |u|²` for a function `W` which tends to infinity;
  `FirstOrder.IsElliptic.hasCompactEmbedding_of_isometry`: a version for sectors.
-/

open MeasureTheory Set Filter Metric
open scoped Topology ContDiff ENNReal NNReal InnerProductSpace
open ContinuousLinearMap (adjoint)

variable {𝕜 E F F' : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [NormedSpace ℝ F] [IsScalarTower ℝ 𝕜 F]
  [NormedAddCommGroup F'] [InnerProductSpace 𝕜 F'] [MeasurableSpace E]

namespace FirstOrder

/-- The operator `D` is elliptic with the constant `K` : `‖φ'‖ ≤ K ‖σ(φ')‖` in `L²` for all smooth
functions `φ` with compact support. This is a property of the symbol `σ`.

The definition is an estimate in `L²`, not at every point: the estimate `‖T‖ ≤ K ‖σ T‖` for all
linear maps `T : E → F` is sufficient (`FirstOrder.IsElliptic.of_pointwise`), but it is much
stronger. The gradient satisfies it. If `E` has dimension at least two and `F` and `F'` have the
same finite dimension, not zero, then no symbol satisfies it, since `σ` is not injective on the
linear maps; for instance the operators of Dirac type from `F` to `F` do not. The usual definition
is that `σ ξ` is injective for all covectors `ξ ≠ 0`. This is necessary, as one sees with the
functions `χ x cos (t ξ x) v` for large `t`; if `F` has finite dimension, it is also sufficient for
some `K`, by the theorem of Plancherel; see `FirstOrder.exists_isElliptic_of_injective`. -/
def IsElliptic (D : FirstOrder 𝕜 E F F') (K : ℝ≥0) (μ : Measure E) : Prop :=
  ∀ φ : E → F, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    eLpNorm (fderiv ℝ φ) 2 μ ≤ K * eLpNorm (fun x => D.symbol (fderiv ℝ φ x)) 2 μ

variable {D : FirstOrder 𝕜 E F F'} {μ : Measure E} {K : ℝ≥0}

/-- An estimate of the symbol for all linear maps `T : E → F` gives ellipticity. -/
theorem IsElliptic.of_pointwise [FiniteDimensional ℝ E] [BorelSpace E]
    (h : ∀ T : E →L[ℝ] F, ‖T‖ ≤ K * ‖D.symbol T‖) : D.IsElliptic K μ := fun φ hφ _ =>
  (eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul
    (hφ.continuous_fderiv (by simp)).aestronglyMeasurable
    (Eventually.of_forall fun x => h (fderiv ℝ φ x)) 2).trans
      (by rw [ENNReal.smul_def, smul_eq_mul])

/-- Ellipticity does not depend on the choice of the Haar measure. -/
theorem IsElliptic.of_isAddHaarMeasure [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure]
    (h : D.IsElliptic K μ) (ν : Measure E) [ν.IsAddHaarMeasure] : D.IsElliptic K ν := by
  intro φ hφ hc
  have h1 : Continuous (fderiv ℝ φ) := hφ.continuous_fderiv (by simp)
  have h2 : AEStronglyMeasurable (fun x => D.symbol (fderiv ℝ φ x)) μ :=
    (D.symbol.continuous.comp h1).aestronglyMeasurable
  have h3 : ν = (ν.addHaarScalarFactor μ : ℝ≥0∞) • μ := Measure.isAddLeftInvariant_eq_smul ν μ
  rw [h3, eLpNorm_smul_measure_of_ne_top (by simp) _ _ h1.aestronglyMeasurable,
    eLpNorm_smul_measure_of_ne_top (by simp) _ _ h2, smul_eq_mul, smul_eq_mul, mul_left_comm]
  gcongr
  exact h φ hφ hc

section elliptic

variable [NormedSpace ℝ F'] [IsScalarTower ℝ 𝕜 F'] [FiniteDimensional ℝ E] [CompleteSpace F]
  [CompleteSpace F'] [BorelSpace E] [μ.IsAddHaarMeasure]

/-- The estimate for elements of the domain with compact support. -/
theorem IsElliptic.exists_memH1 (h : D.IsElliptic K μ) (hD : D.IsLocallyBounded μ) {u : Lp F 2 μ}
    {w : Lp F' 2 μ} (huw : (u, w) ∈ (D.closedOp μ).graph) {v : E → F} (huv : u =ᵐ[μ] v)
    (hv : HasCompactSupport v) : ∃ v', MemH1 v v' μ ∧ w =ᵐ[μ] D.applyWith v v' ∧
      eLpNorm v' 2 μ ≤ K * eLpNorm (fun x => w x - D.potential x (v x)) 2 μ := by
  have hv2 : MemLp v 2 μ := (memLp_congr_ae huv).1 (Lp.memLp u)
  obtain ⟨φ, hφ, hφc, l1, -, l3⟩ := exists_seq_tendsto_apply_of_hasCompactSupport hD hv2
    (Lp.memLp w) hv fun ψ hψ hψc => ((mem_graph_closedOp_iff hD).1 huw ψ hψ hψc).trans
      (integral_congr_ae (huv.mono fun x hx => congrArg (⟪D.formalAdjoint.apply ψ x, ·⟫_𝕜) hx))
  have hg : MemLp (fun x => w x - D.potential x (v x)) 2 μ :=
    (Lp.memLp w).sub (hD.memLp_potential hv.isCompact hv2 fun x hx =>
      image_eq_zero_of_notMem_tsupport hx)
  have hd (k : ℕ) : MemLp (fderiv ℝ (φ k)) 2 μ :=
    ((hφ k).continuous_fderiv (by simp)).memLp_of_hasCompactSupport ((hφc k).fderiv ℝ)
  set d : ℕ → Lp (E →L[ℝ] F) 2 μ := fun k => (hd k).toLp _
  let S : Lp (E →L[ℝ] F) 2 μ →L[𝕜] Lp F' 2 μ := D.symbol.compLpL 2 μ
  have hS (k : ℕ) : S (d k) =ᵐ[μ] fun x => D.symbol (fderiv ℝ (φ k) x) := by
    filter_upwards [D.symbol.coeFn_compLpL (d k), (hd k).coeFn_toLp] with x h1 h2
    rw [h1, h2]
  have hlim : Tendsto (fun k => S (d k)) atTop (𝓝 (hg.toLp _)) := by
    rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
    exact l3.congr fun k => eLpNorm_congr_ae ((hS k).symm.sub hg.coeFn_toLp.symm)
  -- the estimate for the approximations and their differences
  have hb {ψ : E → F} (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) {e : Lp (E →L[ℝ] F) 2 μ}
      (he : e =ᵐ[μ] fderiv ℝ ψ) : ‖e‖ ≤ K * ‖S e‖ := by
    have h1 := h ψ hψ hψc
    have h2 : S e =ᵐ[μ] fun x => D.symbol (fderiv ℝ ψ x) := by
      filter_upwards [D.symbol.coeFn_compLpL e, he] with x h1 h2
      rw [h1, h2]
    rw [← eLpNorm_congr_ae he, ← eLpNorm_congr_ae h2] at h1
    rw [Lp.norm_def, Lp.norm_def, ← ENNReal.coe_toReal, ← ENNReal.toReal_mul]
    exact ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top (Lp.eLpNorm_ne_top _)) h1
  have hcauchy : CauchySeq d := by
    refine cauchySeq_iff_tendsto_dist_atTop_0.2 ?_
    have h1 := (cauchySeq_iff_tendsto_dist_atTop_0.1 hlim.cauchySeq).const_mul (K : ℝ)
    rw [mul_zero] at h1
    refine squeeze_zero (fun _ => dist_nonneg) (fun p => ?_) h1
    rw [dist_eq_norm, dist_eq_norm, ← map_sub]
    refine hb ((hφ p.1).sub (hφ p.2)) ((hφc p.1).sub (hφc p.2)) ?_
    filter_upwards [Lp.coeFn_sub (d p.1) (d p.2), (hd p.1).coeFn_toLp, (hd p.2).coeFn_toLp]
      with x h1 h2 h3
    rw [h1, Pi.sub_apply, h2, h3]
    exact (fderiv_sub ((hφ p.1).differentiable (by simp) x)
      ((hφ p.2).differentiable (by simp) x)).symm
  obtain ⟨d₀, hd₀⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hS₀ : S d₀ = hg.toLp _ := tendsto_nhds_unique ((S.continuous.tendsto d₀).comp hd₀) hlim
  have hw' : HasWeakFDeriv univ v d₀ μ := by
    refine HasWeakFDeriv.of_tendsto_eLpNorm (l := atTop) one_le_two
      (fun k => HasWeakFDeriv.of_contDiff ((hφ k).of_le (by simp))) (fun L _ _ => ?_)
      fun L _ _ => ?_
    · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds l1 (fun _ => zero_le)
        fun k => eLpNorm_mono_measure _ Measure.restrict_le_self
    · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        ((Lp.tendsto_toLp_iff hd).1 hd₀) (fun _ => zero_le)
        fun k => eLpNorm_mono_measure _ Measure.restrict_le_self
  refine ⟨d₀, ⟨hw', hv2, Lp.memLp d₀⟩, ?_, ?_⟩
  · have h1 : S d₀ =ᵐ[μ] fun x => w x - D.potential x (v x) := by
      rw [hS₀]
      exact hg.coeFn_toLp
    filter_upwards [h1, D.symbol.coeFn_compLpL d₀] with x h1 h2
    rw [applyWith, ← h2]
    exact (sub_eq_iff_eq_add.1 h1.symm)
  · have h1 : ‖d₀‖ ≤ K * ‖hg.toLp _‖ :=
      le_of_tendsto_of_tendsto' hd₀.norm (hlim.norm.const_mul _) fun k =>
        hb (hφ k) (hφc k) (hd k).coeFn_toLp
    rw [Lp.norm_def, Lp.norm_toLp, ← ENNReal.coe_toReal, ← ENNReal.toReal_mul,
      ENNReal.toReal_le_toReal (Lp.eLpNorm_ne_top _)
        (ENNReal.mul_ne_top ENNReal.coe_ne_top hg.eLpNorm_ne_top)] at h1
    exact h1

/-- The product of an element of the domain and a smooth function with compact support: there is a
derivative in `L²` of the product, with a bound. -/
theorem IsElliptic.exists_memH1_smul (h : D.IsElliptic K μ) (hD : D.IsLocallyBounded μ)
    {u : Lp F 2 μ} {w : Lp F' 2 μ} (huw : (u, w) ∈ (D.closedOp μ).graph) {χ : E → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ) :
    ∃ v', MemH1 (fun x => χ x • u x) v' μ ∧
      (∀ᵐ x ∂μ, χ x • w x + D.symbolAt (fderiv ℝ χ x) (u x) =
        D.symbol (v' x) + D.potential x (χ x • u x)) ∧
      eLpNorm v' 2 μ ≤ K * eLpNorm (fun x => χ x • w x + D.symbolAt (fderiv ℝ χ x) (u x) -
        D.potential x (χ x • u x)) 2 μ := by
  obtain ⟨A, hA⟩ := hχ.continuous.bounded_above_of_compact_support hχc
  obtain ⟨B, hB⟩ := (hχ.continuous_fderiv (by simp)).bounded_above_of_compact_support
    (hχc.fderiv ℝ)
  have m1 : MemLp (fun x => χ x • u x) 2 μ :=
    (Lp.memLp u).of_le_mul (c := A) (hχ.continuous.aestronglyMeasurable.smul
      (Lp.aestronglyMeasurable u)) (Eventually.of_forall fun x => by
        rw [norm_smul]
        gcongr
        exact hA x)
  have m2 : MemLp (fun x => χ x • w x) 2 μ :=
    (Lp.memLp w).of_le_mul (c := A) (hχ.continuous.aestronglyMeasurable.smul
      (Lp.aestronglyMeasurable w)) (Eventually.of_forall fun x => by
        rw [norm_smul]
        gcongr
        exact hA x)
  have m3 : MemLp (fun x => D.symbolAt (fderiv ℝ χ x) (u x)) 2 μ :=
    (Lp.memLp u).of_le_mul (c := ‖D.symbol‖ * B)
      ((hχ.continuous_fderiv (by simp)).aestronglyMeasurable.symbolAt D
        (Lp.aestronglyMeasurable u)) (Eventually.of_forall fun x =>
          (D.norm_symbolAt_apply_le _ _).trans (by gcongr; exact hB x))
  have m4 := m2.add m3
  have h1 : (m1.toLp _, m4.toLp _) ∈ (D.closedOp μ).graph := by
    rw [closedOp_eq_maxOp hD] at huw ⊢
    exact smul_mem_graph_maxOp hD huw hχ m1.coeFn_toLp m4.coeFn_toLp
  obtain ⟨v', hv', h2, h3⟩ := h.exists_memH1 hD h1 m1.coeFn_toLp hχc.smul_right
  refine ⟨v', hv', ?_, h3.trans_eq (congrArg _ (eLpNorm_congr_ae ?_))⟩
  · filter_upwards [h2, m4.coeFn_toLp] with x hx hx'
    have h4 := hx.symm
    rw [hx', Pi.add_apply] at h4
    exact h4.symm
  · filter_upwards [m4.coeFn_toLp] with x hx
    rw [hx, Pi.add_apply]

/-- **Local regularity**: for an elliptic operator every element of the domain of the closed
operator has a weak derivative `u'`, which is square integrable on bounded sets, and
`D u = σ(u') + V u`. -/
theorem IsElliptic.exists_hasWeakFDeriv (h : D.IsElliptic K μ) (hD : D.IsLocallyBounded μ)
    {u : Lp F 2 μ} {w : Lp F' 2 μ} (huw : (u, w) ∈ (D.closedOp μ).graph) :
    ∃ u', HasWeakFDeriv univ u u' μ ∧ w =ᵐ[μ] D.applyWith u u' ∧
      ∀ k : ℕ, MemLp u' 2 (μ.restrict (ball 0 (k + 1))) := by
  obtain ⟨χ, -, hχ, hχc, -, hχe, -, -⟩ := exists_cutoff_seq E
  have h1 (k : ℕ) (x : E) (hx : x ∈ ball (0 : E) (k + 1)) :
      χ k x = 1 ∧ fderiv ℝ (χ k) x = 0 := by
    have h2 : χ k =ᶠ[𝓝 x] fun _ => 1 := by
      filter_upwards [isOpen_ball.mem_nhds hx] with y hy
      exact hχe k y (mem_ball_zero_iff.1 hy).le
    exact ⟨h2.self_of_nhds, by rw [h2.fderiv_eq]; exact fderiv_const_apply _⟩
  choose v hv hvw _ using fun k => h.exists_memH1_smul hD huw (hχ k) (hχc k)
  have h3 (k : ℕ) : HasWeakFDeriv (ball (0 : E) (k + 1)) u (v k) μ :=
    ((hv k).hasWeakFDeriv.mono (subset_univ _) isOpen_ball).congr
      (fun x hx => by simp only [(h1 k x hx).1, one_smul]) fun _ _ => rfl
  obtain ⟨u', hu'⟩ := HasWeakFDeriv.exists_of_forall_ball fun k => ⟨v k, h3 k⟩
  have h4 : ∀ᵐ x ∂μ, ∀ k : ℕ, x ∈ ball (0 : E) (k + 1) → u' x = v k x :=
    ae_all_iff.2 fun k => (hu'.mono (subset_univ _) isOpen_ball).unique (h3 k)
  refine ⟨u', hu', ?_, fun k => ((hv k).memLp_deriv.restrict _).ae_eq
    ((ae_restrict_iff' measurableSet_ball).2 (h4.mono fun x hx hxk => (hx k hxk).symm))⟩
  filter_upwards [h4, ae_all_iff.2 hvw] with x hx hx'
  obtain ⟨k, hk⟩ := exists_nat_gt ‖x‖
  have hxk : x ∈ ball (0 : E) (k + 1) := mem_ball_zero_iff.2 (hk.trans (lt_add_one _))
  have h5 := hx' k
  rw [(h1 k x hxk).1, (h1 k x hxk).2, one_smul, one_smul, symbolAt_zero, zero_apply,
    add_zero] at h5
  rw [h5, applyWith, hx k hxk]

variable (F F' μ) in
/-- **Bounds of the derivative on compact sets.** For every compact set `L` there are a compact set
`L'` and a number `B` such that for all elliptic operators and all elements of the domain
`‖u'‖_L ≤ K (‖D u‖ + (‖σ‖ B + M) ‖u‖)`, where `M` is a bound of the potential on `L'`. -/
theorem exists_eLpNorm_restrict_le {L : Set E} (hL : IsCompact L) :
    ∃ (L' : Set E) (B : ℝ), IsCompact L' ∧ 0 ≤ B ∧
      ∀ (D : FirstOrder 𝕜 E F F') (K : ℝ≥0) (M : ℝ), D.IsElliptic K μ → D.IsLocallyBounded μ →
      0 ≤ M → (∀ x ∈ L', ‖D.potential x‖ ≤ M) →
      ∀ (u : Lp F 2 μ) (w : Lp F' 2 μ) (u' : E → E →L[ℝ] F), (u, w) ∈ (D.closedOp μ).graph →
        HasWeakFDeriv univ u u' μ → eLpNorm u' 2 (μ.restrict L) ≤
          K * (eLpNorm w 2 μ + ENNReal.ofReal (‖D.symbol‖ * B + M) * eLpNorm u 2 μ) := by
  have := FiniteDimensional.proper_real E
  obtain ⟨L₁, hL₁, hLL₁, -⟩ := exists_compact_between hL isOpen_univ (subset_univ L)
  obtain ⟨χ, hχ, hχ1, hχb⟩ := exists_isTestFunction_eq_one hL₁ isOpen_univ (subset_univ L₁)
  obtain ⟨B, hB⟩ := (hχ.contDiff.continuous_fderiv (by simp)).bounded_above_of_compact_support
    (hχ.hasCompactSupport.fderiv ℝ)
  refine ⟨tsupport χ, B, hχ.hasCompactSupport, (norm_nonneg _).trans (hB 0),
    fun D K M h hD hM0 hM u w u' huw hu' => ?_⟩
  obtain ⟨v', hv', -, hvb⟩ := h.exists_memH1_smul hD huw hχ.contDiff hχ.hasCompactSupport
  have h1 : ∀ᵐ x ∂μ, x ∈ interior L₁ → u' x = v' x := by
    refine (hu'.mono (subset_univ _) isOpen_interior).unique
      ((hv'.hasWeakFDeriv.mono (subset_univ _) isOpen_interior).congr (fun x hx => ?_)
        fun _ _ => rfl)
    simp only [hχ1 x (interior_subset hx), one_smul]
  have h2 : eLpNorm u' 2 (μ.restrict L) = eLpNorm v' 2 (μ.restrict L) := by
    refine eLpNorm_congr_ae ?_
    filter_upwards [ae_restrict_of_ae h1, ae_restrict_mem hL.measurableSet] with x hx hxL
    exact hx (hLL₁ hxL)
  have hχb' (x : E) : ‖χ x‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (hχb x).1]
    exact (hχb x).2
  have hχm : AEStronglyMeasurable χ μ := hχ.contDiff.continuous.aestronglyMeasurable
  have m1 : AEStronglyMeasurable (fun x => D.symbolAt (fderiv ℝ χ x) (u x)) μ :=
    (hχ.contDiff.continuous_fderiv (by simp)).aestronglyMeasurable.symbolAt D
      (Lp.aestronglyMeasurable u)
  have m2 : AEStronglyMeasurable (fun x => D.potential x (χ x • u x)) μ :=
    hD.aestronglyMeasurable_potential le_rfl (hχm.smul (Lp.aestronglyMeasurable u))
  rw [h2]
  refine (eLpNorm_mono_measure _ Measure.restrict_le_self).trans (hvb.trans ?_)
  gcongr
  have h3 : (fun x => χ x • w x + D.symbolAt (fderiv ℝ χ x) (u x) - D.potential x (χ x • u x)) =
      (fun x => χ x • w x) + fun x => D.symbolAt (fderiv ℝ χ x) (u x) -
        D.potential x (χ x • u x) := by
    funext x
    simp only [Pi.add_apply]
    abel
  rw [h3]
  refine (eLpNorm_add_le one_le_two).trans (add_le_add ?_ ?_)
  · refine eLpNorm_mono (hχm.smul (Lp.aestronglyMeasurable w)) fun x => ?_
    rw [norm_smul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hχb' x)
  · refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul (m1.sub m2) (Eventually.of_forall fun x => ?_) 2
    rw [add_mul]
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · exact (D.norm_symbolAt_apply_le _ _).trans (by gcongr; exact hB x)
    · by_cases hx : x ∈ tsupport χ
      · refine ((D.potential x).le_of_opNorm_le (hM x hx) _).trans ?_
        gcongr
        rw [norm_smul]
        exact mul_le_of_le_one_left (norm_nonneg _) (hχb' x)
      · simp only [image_eq_zero_of_notMem_tsupport hx, zero_smul, map_zero, norm_zero]
        positivity

/-! ### Compactness -/

/-- **Local compactness for a sequence of operators.** Let the operators `D k` be elliptic with the
same constant, with bounded symbols, and with potentials which are bounded on every compact set by a
number which does not depend on `k`. If the graph norms of `u k` are bounded, then a subsequence of
`u k` converges weakly, and in `L²` of every ball. -/
theorem exists_subseq_tendsto_restrict [FiniteDimensional 𝕜 F] {D : ℕ → FirstOrder 𝕜 E F F'}
    (h : ∀ k, (D k).IsElliptic K μ) (hD : ∀ k, (D k).IsLocallyBounded μ) {s : ℝ}
    (hs : ∀ k, ‖(D k).symbol‖ ≤ s)
    (hV : ∀ L, IsCompact L → ∃ M, ∀ k, ∀ x ∈ L, ‖(D k).potential x‖ ≤ M) {u : ℕ → Lp F 2 μ}
    {w : ℕ → Lp F' 2 μ} (huw : ∀ k, (u k, w k) ∈ ((D k).closedOp μ).graph) {C : ℝ}
    (hu : ∀ k, ‖u k‖ ≤ C) (hw : ∀ k, ‖w k‖ ≤ C) :
    ∃ (u₀ : Lp F 2 μ) (n : ℕ → ℕ), StrictMono n ∧ ‖u₀‖ ≤ C ∧
      (∀ y, Tendsto (fun k => ⟪y, u (n k)⟫_𝕜) atTop (𝓝 ⟪y, u₀⟫_𝕜)) ∧
      ∀ R : ℝ, Tendsto (fun k => eLpNorm (u (n k) - u₀ : E → F) 2 (μ.restrict (closedBall 0 R)))
        atTop (𝓝 0) := by
  have := FiniteDimensional.proper_real E
  obtain ⟨u₀, n, hn, hu₀, hlim⟩ := exists_subseq_weaklyTendsto (𝕜 := 𝕜) hu
  refine ⟨u₀, n, hn, hu₀, hlim, fun R => ?_⟩
  choose u' hu' _ _ using fun k => (h k).exists_hasWeakFDeriv (hD k) (huw k)
  refine tendsto_eLpNorm_restrict_of_weaklyTendsto (𝕜 := 𝕜) isOpen_univ (fun k => hu' (n k))
    (fun L _ hL => ?_) hlim (isCompact_closedBall 0 R) (subset_univ _)
  obtain ⟨L', B, hL', hB, hb⟩ := exists_eLpNorm_restrict_le (𝕜 := 𝕜) F F' μ hL
  obtain ⟨M, hM⟩ := hV L' hL'
  have hs0 : 0 ≤ s := (norm_nonneg _).trans (hs 0)
  refine ⟨K * (C.toNNReal + (s * B + |M|).toNNReal * C.toNNReal), fun k => ?_⟩
  refine (hb (D (n k)) K |M| (h _) (hD _) (abs_nonneg M)
    (fun x hx => (hM _ x hx).trans (le_abs_self M)) _ _ _ (huw (n k)) (hu' (n k))).trans ?_
  push_cast
  gcongr
  · rw [← Lp.eNorm_def, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hw _)
  · refine ENNReal.ofReal_le_ofReal ?_
    gcongr
    exact hs _
  · rw [← Lp.eNorm_def, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hu _)

/-- **Compactness for a sequence of operators**: if in addition the mass of `u k` outside large
balls is uniformly small, then a subsequence of `u k` converges in `L²`. -/
theorem exists_subseq_tendsto_of_tight [FiniteDimensional 𝕜 F] {D : ℕ → FirstOrder 𝕜 E F F'}
    (h : ∀ k, (D k).IsElliptic K μ) (hD : ∀ k, (D k).IsLocallyBounded μ) {s : ℝ}
    (hs : ∀ k, ‖(D k).symbol‖ ≤ s)
    (hV : ∀ L, IsCompact L → ∃ M, ∀ k, ∀ x ∈ L, ‖(D k).potential x‖ ≤ M) {u : ℕ → Lp F 2 μ}
    {w : ℕ → Lp F' 2 μ} (huw : ∀ k, (u k, w k) ∈ ((D k).closedOp μ).graph) {C : ℝ}
    (hu : ∀ k, ‖u k‖ ≤ C) (hw : ∀ k, ‖w k‖ ≤ C)
    (ht : ∀ ε : ℝ≥0∞, 0 < ε → ∃ R : ℝ, ∀ᶠ k in atTop,
      eLpNorm (u k) 2 (μ.restrict (closedBall 0 R)ᶜ) ≤ ε) :
    ∃ (u₀ : Lp F 2 μ) (n : ℕ → ℕ), StrictMono n ∧ Tendsto (fun k => u (n k)) atTop (𝓝 u₀) := by
  obtain ⟨u₀, n, hn, -, -, hlim⟩ := exists_subseq_tendsto_restrict h hD hs hV huw hu hw
  exact ⟨u₀, n, hn, tendsto_of_tendsto_restrict_of_tight hlim
    fun ε hε => (ht ε hε).imp fun R hR => hn.tendsto_atTop.eventually hR⟩

/-- **Confinement gives compact embedding**, for a closed operator `T` whose Hilbert space is
embedded in `L²` by an isometry `J`, for example the restriction to a sector of a symmetry group: it
is enough that the graph norm of `T` controls on a core the graph norm of an elliptic operator `D`
and `∫ W |J u|²`, where `W` tends to infinity. In the integral only the positive part of `W`
counts. -/
theorem IsElliptic.hasCompactEmbedding_of_isometry [FiniteDimensional 𝕜 F]
    (h : D.IsElliptic K μ) (hD : D.IsLocallyBounded μ) {H H' : Type*} [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H] [NormedAddCommGroup H'] [InnerProductSpace 𝕜 H']
    {T : H →ₗ.[𝕜] H'} (hT : T.IsClosed) {S : Submodule 𝕜 H} (hS : T.HasCore S)
    (J : H →ₗᵢ[𝕜] Lp F 2 μ) {W : E → ℝ} (hW : Tendsto W (cocompact E) atTop) (C : ℝ≥0)
    (hJ : ∀ u : T.domain, (u : H) ∈ S → ∃ w, (J u, w) ∈ (D.closedOp μ).graph ∧
      ‖w‖ ≤ C * (‖(u : H)‖ + ‖T u‖) ∧
      ∫⁻ x, ENNReal.ofReal (W x) * ‖J u x‖ₑ ^ 2 ∂μ ≤ C * (‖(u : H)‖ₑ ^ 2 + ‖T u‖ₑ ^ 2)) :
    T.HasCompactEmbedding := by
  refine LinearPMap.hasCompactEmbedding_of_hasCore hT hS fun u A hu h1 h2 => ?_
  choose w hw hw1 hw2 using fun k => hJ (u k) (hu k)
  have hA : 0 ≤ A := (norm_nonneg _).trans (h1 0)
  have e1 (k : ℕ) : ‖(u k : H)‖ₑ ≤ A.toNNReal := by
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (h1 k)
  have e2 (k : ℕ) : ‖T (u k)‖ₑ ≤ A.toNNReal := by
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (h2 k)
  obtain ⟨u₀, n, hn, hlim⟩ := exists_subseq_tendsto_of_tight (D := fun _ => D) (fun _ => h)
    (fun _ => hD) (fun _ => le_rfl) (fun L hL => (hD.exists_bound L hL).imp fun M hM _ => hM) hw
    (C := max A (C * (A + A))) (fun k => (J.norm_map _).trans_le ((h1 k).trans (le_max_left _ _)))
    (fun k => (hw1 k).trans (le_trans (by gcongr; exacts [h1 k, h2 k]) (le_max_right _ _)))
    fun ε hε => by
      obtain ⟨R, hR⟩ := exists_eLpNorm_compl_closedBall_le (μ := μ) hW
        (C * (A.toNNReal ^ 2 + A.toNNReal ^ 2)) hε
      refine ⟨R, Eventually.of_forall fun k => hR (Lp.aestronglyMeasurable _) ((hw2 k).trans ?_)⟩
      push_cast
      gcongr
      exacts [e1 k, e2 k]
  have h3 : CauchySeq fun k => (u (n k) : H) :=
    (J.cauchySeq_comp_iff (u := fun k => (u (n k) : H))).1 hlim.cauchySeq
  obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete h3
  exact ⟨v, n, hn, hv⟩

/-- **Confinement gives compact embedding** for the closed operator itself: it is enough to have
`∫ W |φ|² ≤ C (‖φ‖² + ‖D φ‖²)` for smooth functions `φ` with compact support, where `W` tends to
infinity. In the integral only the positive part of `W` counts. -/
theorem IsElliptic.hasCompactEmbedding_closedOp [FiniteDimensional 𝕜 F] (h : D.IsElliptic K μ)
    (hD : D.IsLocallyBounded μ) {W : E → ℝ} (hW : Tendsto W (cocompact E) atTop) (C : ℝ≥0)
    (hb : ∀ φ : E → F, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∫⁻ x, ENNReal.ofReal (W x) * ‖φ x‖ₑ ^ 2 ∂μ ≤
        C * (eLpNorm φ 2 μ ^ 2 + eLpNorm (D.apply φ) 2 μ ^ 2)) :
    (D.closedOp μ).HasCompactEmbedding := by
  have hcore : (D.closedOp μ).HasCore (D.testOp μ).domain :=
    LinearPMap.closureHasCore (D.testOp μ)
  refine h.hasCompactEmbedding_of_isometry hD (isClosed_closedOp hD) hcore LinearIsometry.id hW
    (max 1 C) fun u hu => ?_
  have hgr : ((u : Lp F 2 μ), D.closedOp μ u) ∈ (D.closedOp μ).graph := LinearPMap.mem_graph _ u
  refine ⟨D.closedOp μ u, hgr, ?_, ?_⟩
  · have h1 : (1 : ℝ) ≤ (max 1 C : ℝ≥0) := by exact_mod_cast le_max_left _ _
    calc ‖D.closedOp μ u‖ ≤ 1 * (‖(u : Lp F 2 μ)‖ + ‖D.closedOp μ u‖) := by
          rw [one_mul]
          exact le_add_of_nonneg_left (norm_nonneg _)
      _ ≤ _ := by gcongr
  · have h1 : ((u : Lp F 2 μ), D.closedOp μ u) ∈ (D.testOp μ).graph := by
      have h2 := (D.testOp μ).mem_graph ⟨u, hu⟩
      have h3 : D.testOp μ ⟨u, hu⟩ = D.closedOp μ u := (D.testOp μ).le_closure.2 rfl
      rwa [h3] at h2
    obtain ⟨φ, hφ, hφc, e1, e2⟩ := mem_graph_testOp_iff.1 h1
    have h4 := hb φ hφ hφc
    rw [← eLpNorm_congr_ae e1, ← eLpNorm_congr_ae e2, ← Lp.eNorm_def, ← Lp.eNorm_def] at h4
    refine le_trans (le_of_eq (lintegral_congr_ae ?_)) (h4.trans ?_)
    · filter_upwards [e1] with x hx
      rw [LinearIsometry.id_apply, hx]
    · gcongr
      exact le_max_right _ _

end elliptic

end FirstOrder
