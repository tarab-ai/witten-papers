/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Analysis.LengthSpace
import Geomlib.Manifold.Complete.Distance
import Geomlib.Spectral.BishopGromovLimit
import Geomlib.Spectral.Eigenbasis
import Geomlib.Spectral.Smooth

/-!
# Gradients of Lipschitz functions on a compact Riemannian manifold

The forms `energy` and `dirichlet` of a metric measure space are defined with the slope of Lipschitz
functions. On a compact Riemannian manifold with its volume they are integrals of the gradients,
which exist almost everywhere.

## Main statements

* `energy_eq_integral_gradAt`, `dirichlet_eq_integral_inner_gradAt`: the energy is `∫ |∇u|²`, and
  the form is `∫ ⟪∇u, ∇v⟫`.
* `gradAt_add`, `gradAt_neg`, `gradAt_sub`, `gradAt_comp`, `gradAt_comp_prodMk`: rules for the
  gradient, with the chain rule for functions of one and of two functions.
* `lipAt_dist_eq_one`: the slope of the distance to a point is `1` in a space with intermediate
  points.
* `ae_norm_gradAt_dist_eq_one`: the gradient of the distance to a point has norm `1` almost
  everywhere.
* `measurable_lipAt_uncurry`: the slope of a continuous family of functions is a Borel function of
  the point and the parameter.
-/

open Set Filter MeasureTheory Metric Bundle
open scoped Manifold Topology NNReal ENNReal RealInnerProductSpace

local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

noncomputable section

namespace MetricMeasure

/-! ### The slope of a family of functions -/

/-- The slope of a continuous family of functions is a Borel function of the point and the
parameter. -/
theorem measurable_lipAt_uncurry {X Y : Type*} [MetricSpace X] [TopologicalSpace Y]
    [MeasurableSpace (X × Y)] [OpensMeasurableSpace (X × Y)] {u : Y → X → ℝ}
    (hu : Continuous (Function.uncurry u)) : Measurable fun z : X × Y => lipAt (u z.2) z.1 := by
  let g : ℕ → X × Y → ℝ≥0∞ := fun k z =>
    ⨆ y ∈ {y | y ≠ z.1 ∧ dist y z.1 < 1 / (k + 1 : ℝ)}, ‖u z.2 y - u z.2 z.1‖ₑ / edist y z.1
  have hg : ∀ k, Measurable (g k) := by
    intro k
    refine LowerSemicontinuous.measurable fun z a ha => ?_
    simp only [g, lt_iSup_iff] at ha
    obtain ⟨y, ⟨hy, hd⟩, hay⟩ := ha
    have h1 : ContinuousAt (fun z : X × Y => ‖u z.2 y - u z.2 z.1‖ₑ / edist y z.1) z := by
      refine ENNReal.Tendsto.div ?_ (Or.inr ?_) ?_ (Or.inr ?_)
      · have h2 : Continuous fun z : X × Y => u z.2 y - u z.2 z.1 :=
          (hu.comp (continuous_snd.prodMk continuous_const)).sub
            (hu.comp (continuous_snd.prodMk continuous_fst))
        exact (continuous_eNorm.comp h2).continuousAt
      · simpa using hy
      · exact (continuous_const.edist continuous_fst).continuousAt
      · simp
    have h2 : ∀ᶠ z in 𝓝 z, y ≠ z.1 := ((continuous_fst.tendsto z).eventually_ne hy.symm).mono
      fun z hz => hz.symm
    have h3 : ∀ᶠ z in 𝓝 z, dist y z.1 < 1 / (k + 1 : ℝ) :=
      (continuous_const.dist continuous_fst).continuousAt.eventually_lt continuousAt_const hd
    filter_upwards [h1.eventually_const_lt hay, h2, h3] with z hz1 hz2 hz3
    exact hz1.trans_le (le_iSup₂ (f := fun y (_ : y ∈ {y | y ≠ z.1 ∧ dist y z.1 < 1 / (k + 1 : ℝ)})
      => ‖u z.2 y - u z.2 z.1‖ₑ / edist y z.1) y ⟨hz2, hz3⟩)
  have h : (fun z : X × Y => lipAt (u z.2) z.1) = fun z => ⨅ k, g k z := by
    funext z
    have hb : (𝓝[≠] z.1).HasBasis (fun _ : ℕ => True)
        fun k => {y | y ≠ z.1 ∧ dist y z.1 < 1 / (k + 1 : ℝ)} := by
      have := (nhdsWithin_hasBasis nhds_basis_ball_inv_nat_succ {z.1}ᶜ (a := z.1))
      convert this using 2 with k
      ext y
      simp [and_comm]
    rw [lipAt, hb.limsup_eq_iInf_iSup]
    simp [g]
  rw [h]
  exact Measurable.iInf hg

/-- In a space with intermediate points the slope of the distance to `p` is `1` at every point
`x ≠ p`. -/
theorem lipAt_dist_eq_one {X : Type*} [MetricSpace X] (h : HasIntermediatePoints X) {x p : X}
    (hx : x ≠ p) : lipAt (fun y => dist y p) x = 1 := by
  refine le_antisymm (by simpa using lipAt_le (LipschitzWith.dist_left p) x) ?_
  have hd : 0 < dist x p := dist_pos.2 hx
  -- for every `η > 0` there are points close to `x` where the quotient is at least `1 - η`
  have key : ∀ η : ℝ, 0 < η → η < 1 → ENNReal.ofReal (1 - η) ≤ lipAt (fun y => dist y p) x := by
    intro η hη hη1
    refine le_limsup_of_frequently_le ?_ (by isBoundedDefault)
    refine frequently_nhdsWithin_iff.2 (Metric.nhds_basis_ball.frequently_iff.2 fun r hr => ?_)
    -- a point `y` with `d(x, y) ≤ a` and `d(y, p) ≤ d(x, p) - (1 - η) a`
    set a := min (r / 2) (dist x p / 2) with ha
    have ha0 : 0 < a := lt_min (by positivity) (by positivity)
    have ha1 : a < r := (min_le_left _ _).trans_lt (half_lt_self hr)
    have ha2 : a < dist x p := (min_le_right _ _).trans_lt (half_lt_self hd)
    have h1 : 0 ≤ dist x p - (1 - η) * a := by nlinarith
    obtain ⟨y, hy1, hy2⟩ := @h x p (ENNReal.ofReal a) (ENNReal.ofReal (dist x p - (1 - η) * a)) (by
      rw [edist_dist, ← ENNReal.ofReal_add ha0.le h1]
      exact (ENNReal.ofReal_lt_ofReal_iff (by nlinarith)).2 (by nlinarith))
    rw [edist_dist, ENNReal.ofReal_le_ofReal_iff ha0.le] at hy1
    rw [edist_dist, ENNReal.ofReal_le_ofReal_iff h1] at hy2
    have h2 : (1 - η) * dist x y ≤ dist x p - dist y p := by
      have : (1 - η) * dist x y ≤ (1 - η) * a := by
        gcongr
      linarith
    have hyx : y ≠ x := by
      rintro rfl
      have : 0 < (1 - η) * a := mul_pos (by linarith) ha0
      linarith
    refine ⟨y, by rw [mem_ball, dist_comm]; exact hy1.trans_lt ha1, ?_, hyx⟩
    rw [ENNReal.le_div_iff_mul_le (Or.inl (edist_pos.2 hyx).ne') (Or.inl (edist_ne_top _ _)),
      edist_dist, ← ENNReal.ofReal_mul (by linarith), ← ofReal_norm]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [dist_comm y x, Real.norm_eq_abs, abs_sub_comm]
    exact h2.trans (le_abs_self _)
  have h1 : Tendsto (fun η : ℝ => ENNReal.ofReal (1 - η)) (𝓝[>] 0) (𝓝 1) := by
    have h2 : Continuous fun η : ℝ => ENNReal.ofReal (1 - η) :=
      ENNReal.continuous_ofReal.comp (by fun_prop)
    simpa using (h2.tendsto 0).mono_left nhdsWithin_le_nhds
  refine le_of_tendsto h1 ?_
  filter_upwards [Ioo_mem_nhdsGT one_pos] with η hη using key η hη.1 hη.2

/-! ### Rules for the gradient -/

section rules

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I 2 M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  {u v : M → ℝ} {x : M}

/-- The gradient of a sum. -/
theorem gradAt_add (hu : MDifferentiableAt I 𝓘(ℝ, ℝ) u x) (hv : MDifferentiableAt I 𝓘(ℝ, ℝ) v x) :
    gradAt I (u + v) x = gradAt I u x + gradAt I v x := by
  have h : mvfderiv I (u + v) x = mvfderiv I u x + mvfderiv I v x := mvfderiv_add hu hv
  exact (congrArg (InnerProductSpace.toDual ℝ (TangentSpace I x)).symm h).trans (map_add _ _ _)

/-- The gradient of `-v`. No condition is necessary. -/
theorem gradAt_neg : gradAt I (-v) x = -gradAt I v x := by
  have h : mvfderiv I (-v) x = -mvfderiv I v x := mvfderiv_neg
  exact (congrArg (InnerProductSpace.toDual ℝ (TangentSpace I x)).symm h).trans (map_neg _ _)

/-- The gradient of a difference. -/
theorem gradAt_sub (hu : MDifferentiableAt I 𝓘(ℝ, ℝ) u x) (hv : MDifferentiableAt I 𝓘(ℝ, ℝ) v x) :
    gradAt I (u - v) x = gradAt I u x - gradAt I v x := by
  rw [sub_eq_add_neg, gradAt_add hu hv.neg, gradAt_neg, sub_eq_add_neg]

/-- The inner product of two gradients, by the norms of the gradients of the sum and the
difference. -/
theorem inner_gradAt_gradAt (hu : MDifferentiableAt I 𝓘(ℝ, ℝ) u x)
    (hv : MDifferentiableAt I 𝓘(ℝ, ℝ) v x) :
    ⟪gradAt I u x, gradAt I v x⟫ =
      (‖gradAt I (u + v) x‖ ^ 2 - ‖gradAt I (u - v) x‖ ^ 2) / 4 := by
  rw [gradAt_add hu hv, gradAt_sub hu hv, norm_add_sq_real, norm_sub_sq_real]
  ring

end rules

section chain

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M]
  [RiemannianBundle (fun x : M => TangentSpace I x)] {u v : M → ℝ} {x : M}

/-- **Chain rule** for a function of two functions. -/
theorem gradAt_comp_prodMk {Ψ : ℝ × ℝ → ℝ} (hΨ : DifferentiableAt ℝ Ψ (u x, v x))
    (hu : MDifferentiableAt I 𝓘(ℝ, ℝ) u x) (hv : MDifferentiableAt I 𝓘(ℝ, ℝ) v x) :
    gradAt I (fun y => Ψ (u y, v y)) x =
      fderiv ℝ Ψ (u x, v x) (1, 0) • gradAt I u x +
        fderiv ℝ Ψ (u x, v x) (0, 1) • gradAt I v x := by
  set e := interiorChartAt I x
  have hx : x ∈ e.source := mem_interiorChartAt_source x
  have he : IsSmoothChart I e := isSmoothChart_interiorChartAt x
  have hd {w : M → ℝ} (hw : MDifferentiableAt I 𝓘(ℝ, ℝ) w x) :
      DifferentiableAt ℝ (w ∘ e.symm) (e x) :=
    (mdifferentiableAt_iff_comp_chart_symm he w (e.map_source hx)).1 (by rwa [e.left_inv hx])
  have h1 : fderiv ℝ ((fun y => Ψ (u y, v y)) ∘ e.symm) (e x) =
      fderiv ℝ Ψ (u x, v x) (1, 0) • fderiv ℝ (u ∘ e.symm) (e x) +
        fderiv ℝ Ψ (u x, v x) (0, 1) • fderiv ℝ (v ∘ e.symm) (e x) := by
    have h2 : HasFDerivAt Ψ (fderiv ℝ Ψ (u x, v x))
        ((u ∘ e.symm) (e x), (v ∘ e.symm) (e x)) := by
      simp only [Function.comp, e.left_inv hx]
      exact hΨ.hasFDerivAt
    refine (h2.comp (e x) ((hd hu).hasFDerivAt.prodMk (hd hv).hasFDerivAt)).fderiv.trans ?_
    ext w
    have h3 (T : ℝ × ℝ →L[ℝ] ℝ) (a b : ℝ) : T (a, b) = T (1, 0) * a + T (0, 1) * b := by
      have h4 : ((a, b) : ℝ × ℝ) = a • (1, 0) + b • (0, 1) := by simp
      rw [h4, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm, mul_comm b]
    exact h3 _ _ _
  have h2 : mvfderiv I (fun y => Ψ (u y, v y)) x =
      fderiv ℝ Ψ (u x, v x) (1, 0) • mvfderiv I u x +
        fderiv ℝ Ψ (u x, v x) (0, 1) • mvfderiv I v x := by
    rw [mvfderiv_eq_fderiv_comp he _ hx, h1, mvfderiv_eq_fderiv_comp he u hx,
      mvfderiv_eq_fderiv_comp he v hx]
    rfl
  refine (congrArg (InnerProductSpace.toDual ℝ (TangentSpace I x)).symm h2).trans ?_
  rw [map_add, LinearIsometryEquiv.map_smulₛₗ, LinearIsometryEquiv.map_smulₛₗ]
  rfl

/-- **Chain rule** for a function of one function. -/
theorem gradAt_comp {a : ℝ → ℝ} (ha : DifferentiableAt ℝ a (u x))
    (hu : MDifferentiableAt I 𝓘(ℝ, ℝ) u x) :
    gradAt I (fun y => a (u y)) x = deriv a (u x) • gradAt I u x := by
  have h1 : HasFDerivAt (fun z : ℝ × ℝ => a z.1)
      (deriv a (u x) • ContinuousLinearMap.fst ℝ ℝ ℝ) (u x, u x) :=
    HasDerivAt.comp_hasFDerivAt (h₂ := a) (f := Prod.fst) (u x, u x) ha.hasDerivAt hasFDerivAt_fst
  have h2 := gradAt_comp_prodMk (Ψ := fun z => a z.1) h1.differentiableAt hu hu
  rw [h1.fderiv] at h2
  simpa using h2

end chain

/-! ### Riemannian manifolds with their volume -/

variable {n : ℕ} {M : Type*} [MetricSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x)]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) fun x : M => TangentSpace (𝓡 n) x]
  [IsRiemannianManifold (𝓡 n) M] {K L : ℝ≥0} {u v : M → ℝ}

variable (n) in
/-- A Lipschitz function on a Riemannian manifold is locally Lipschitz in charts. -/
theorem _root_.LipschitzWith.mlocallyLipschitzOn_univ (hu : LipschitzWith K u) :
    MLocallyLipschitzOn (𝓡 n) univ u :=
  hu.locallyLipschitz.locallyLipschitzOn.mlocallyLipschitzOn

variable (n) in
/-- The gradient of a Lipschitz function is bounded by the Lipschitz constant. -/
theorem _root_.LipschitzWith.norm_gradAt_le (hu : LipschitzWith K u) (x : M) :
    ‖gradAt (𝓡 n) u x‖ ≤ K := by
  rw [norm_gradAt]
  exact hu.norm_mvfderiv_le x

/-- The slope of a differentiable function is the norm of its gradient. -/
theorem toReal_lipAt {x : M} (hu : MDifferentiableAt (𝓡 n) 𝓘(ℝ, ℝ) u x) :
    (lipAt u x).toReal = ‖gradAt (𝓡 n) u x‖ := by
  rw [lipAt_eq_enorm_mfderiv hu, toReal_eNorm]

/-- The gradient of the distance to `p` has norm `1` at every point `x ≠ p` where the distance is
differentiable. -/
theorem norm_gradAt_dist_eq_one {x p : M} (hx : x ≠ p)
    (h : MDifferentiableAt (𝓡 n) 𝓘(ℝ, ℝ) (fun y => dist y p) x) :
    ‖gradAt (𝓡 n) (fun y => dist y p) x‖ = 1 := by
  rw [← toReal_lipAt h, lipAt_dist_eq_one (IsRiemannianManifold.hasIntermediatePoints (𝓡 n) M) hx,
    ENNReal.toReal_one]

variable [MeasurableSpace M] [BorelSpace M]

variable (n M) in
/-- The volume is comparable with Haar measure in charts. -/
theorem isLocallyHaarOn_vol : IsLocallyHaarOn (𝓡 n) univ (vol n M) := by
  have := IsRiemannianManifold.secondCountableTopology (𝓡 n) M
  rw [vol_eq_riemannianVolume]
  exact isLocallyHaarOn_riemannianVolume

/-- **Rademacher's theorem**: a Lipschitz function is differentiable almost everywhere. -/
theorem _root_.LipschitzWith.ae_mdifferentiableAt_vol (hu : LipschitzWith K u) :
    ∀ᵐ x ∂vol n M, MDifferentiableAt (𝓡 n) 𝓘(ℝ, ℝ) u x := by
  have := IsRiemannianManifold.secondCountableTopology (𝓡 n) M
  exact ((isLocallyHaarOn_vol n M).ae_mdifferentiableAt isOpen_univ
    (hu.mlocallyLipschitzOn_univ n)).mono fun x hx => hx (mem_univ x)

/-- **The gradient of the distance to a point has norm `1`** almost everywhere. -/
theorem ae_norm_gradAt_dist_eq_one (hn : 0 < n) (p : M) :
    ∀ᵐ x ∂vol n M, ‖gradAt (𝓡 n) (fun y => dist y p) x‖ = 1 := by
  have := nullSingletonClass_vol hn M
  have h : ∀ᵐ x ∂vol n M, x ≠ p := by simp [ae_iff]
  filter_upwards [h, (LipschitzWith.dist_left p).ae_mdifferentiableAt_vol (n := n)] with x h1 h2
    using norm_gradAt_dist_eq_one h1 h2

/-- The norm of the gradient of a Lipschitz function is measurable. -/
theorem _root_.LipschitzWith.aestronglyMeasurable_norm_gradAt (hu : LipschitzWith K u) :
    AEStronglyMeasurable (fun x => ‖gradAt (𝓡 n) u x‖) (vol n M) :=
  (measurable_lipAt hu.continuous).ennreal_toReal.aestronglyMeasurable.congr
    (hu.ae_mdifferentiableAt_vol.mono fun _ hx => toReal_lipAt hx)

/-- The inner product of the gradients of two Lipschitz functions is measurable. -/
theorem _root_.LipschitzWith.aestronglyMeasurable_inner_gradAt (hu : LipschitzWith K u)
    (hv : LipschitzWith L v) :
    AEStronglyMeasurable (fun x => ⟪gradAt (𝓡 n) u x, gradAt (𝓡 n) v x⟫) (vol n M) := by
  have h1 := (((hu.add hv).aestronglyMeasurable_norm_gradAt (n := n)).pow 2).sub
    (((hu.sub hv).aestronglyMeasurable_norm_gradAt (n := n)).pow 2)
  refine (h1.mul_const 4⁻¹).congr ?_
  filter_upwards [hu.ae_mdifferentiableAt_vol (n := n), hv.ae_mdifferentiableAt_vol (n := n)]
    with x hx1 hx2
  exact (inner_gradAt_gradAt hx1 hx2).symm

/-- The energy of a Lipschitz function is the integral of the square of its gradient. -/
theorem energy_eq_integral_gradAt (hu : LipschitzWith K u) :
    energy (vol n M) u = ∫ x, ‖gradAt (𝓡 n) u x‖ ^ 2 ∂vol n M :=
  energy_eq_integral_of_aestronglyMeasurable (𝓡 n) hu.ae_mdifferentiableAt_vol
    hu.aestronglyMeasurable_norm_gradAt

variable [CompactSpace M]

/-- The square of the gradient of a Lipschitz function is integrable. -/
theorem _root_.LipschitzWith.integrable_norm_gradAt_sq (hu : LipschitzWith K u) :
    Integrable (fun x => ‖gradAt (𝓡 n) u x‖ ^ 2) (vol n M) := by
  have := isFiniteMeasure_vol n M
  refine Integrable.of_bound (hu.aestronglyMeasurable_norm_gradAt.pow 2) ((K : ℝ) ^ 2)
    (Eventually.of_forall fun x => ?_)
  rw [norm_pow, norm_norm]
  gcongr
  exact hu.norm_gradAt_le n x

/-- The inner product of the gradients of two Lipschitz functions is integrable. -/
theorem _root_.LipschitzWith.integrable_inner_gradAt (hu : LipschitzWith K u)
    (hv : LipschitzWith L v) :
    Integrable (fun x => ⟪gradAt (𝓡 n) u x, gradAt (𝓡 n) v x⟫) (vol n M) := by
  have := isFiniteMeasure_vol n M
  refine Integrable.of_bound (hu.aestronglyMeasurable_inner_gradAt hv) (K * L)
    (Eventually.of_forall fun x => (norm_inner_le_norm _ _).trans ?_)
  gcongr
  · exact hu.norm_gradAt_le n x
  · exact hv.norm_gradAt_le n x

/-- **The form `dirichlet` is `∫ ⟪∇u, ∇v⟫`** for Lipschitz functions. -/
theorem dirichlet_eq_integral_inner_gradAt (hu : LipschitzWith K u) (hv : LipschitzWith L v) :
    dirichlet (vol n M) u v = ∫ x, ⟪gradAt (𝓡 n) u x, gradAt (𝓡 n) v x⟫ ∂vol n M := by
  have h1 : LipschitzWith (K + L) (u + v) := hu.add hv
  have h2 : LipschitzWith (K + L) (u - v) := hu.sub hv
  rw [dirichlet, energy_eq_integral_gradAt h1, energy_eq_integral_gradAt h2,
    ← integral_sub h1.integrable_norm_gradAt_sq h2.integrable_norm_gradAt_sq, ← integral_div]
  refine integral_congr_ae ?_
  filter_upwards [hu.ae_mdifferentiableAt_vol (n := n), hv.ae_mdifferentiableAt_vol (n := n)]
    with x hx1 hx2
  exact (inner_gradAt_gradAt hx1 hx2).symm

/-- The quadratic form of `dirichlet` is the energy. -/
theorem dirichlet_self_eq_energy (hu : LipschitzWith K u) :
    dirichlet (vol n M) u u = energy (vol n M) u := by
  rw [dirichlet_eq_integral_inner_gradAt hu hu, energy_eq_integral_gradAt hu]
  exact integral_congr_ae (Eventually.of_forall fun x => real_inner_self_eq_norm_sq _)

end MetricMeasure
