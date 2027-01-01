/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Analysis.LocalMaxSecondDeriv
import Geomlib.Manifold.Riemannian.Comparison
import Geomlib.Manifold.Riemannian.HopfRinow
import Geomlib.MeasureTheory.RadialNull

/-!
# The cut locus of a complete Riemannian manifold

`e` is the exponential map at `p`, and `segmentDomain e` is the domain inside the cut locus.

## Main statements

* `IsExpAt.exists_barrier`: near a point inside the cut locus the distance to `p` is bounded from
  below by a smooth function with gradient of length `≤ 1`, with equality along the geodesic.
* `IsExpAt.eq_of_mem_segmentDomain`: a point inside the cut locus is reached by one minimal geodesic
  only.
* `laplaceAt_le_of_eventually_le`: the comparison of the Laplacians of two functions that touch.
* `pos_of_neg_le_deriv_log`: a positive function whose logarithm has a derivative that is bounded
  from below does not tend to `0`.
* `IsExpAt.jacobianAt_pos`: there is no conjugate point inside the cut locus (Jacobi).
* `IsExpAt.isOpen_segmentDomain`, `IsExpAt.measure_compl_segmentDomain`: the domain is open, and the
  cut locus has measure `0`.
* `IsExpAt.hasCutLocus`: these statements together.

## The proof that there is no conjugate point

The textbooks use the second variation of the length. Here the barrier `ψ` bounds the Laplacian of
`½ |e⁻¹|²` from below along the geodesic, and this Laplacian is the derivative of `log J`. So `J`
cannot tend to `0` before the cut point.
-/

open Set Filter Module Bundle MeasureTheory Metric MetricMeasure CovariantDerivative
open scoped Manifold Topology ContDiff ENNReal NNReal

noncomputable section

variable {n : ℕ} {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [RiemannianBundle fun x : M => TangentSpace (𝓡 n) x]
  [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    fun x : M => TangentSpace (𝓡 n) x]
  {p : M} {e : TangentSpace (𝓡 n) p → M}

/-! ### Preparations -/

/-- A continuous function `J` with `J(a) > 0` stays positive on `[a, b]`, if near its first zero the
derivative of `log J` is bounded from below. -/
theorem pos_of_neg_le_deriv_log {J : ℝ → ℝ} (hJ : Continuous J) {a b : ℝ} (hab : a ≤ b)
    (ha : 0 < J a) (h : ∀ t₀ ∈ Ioc a b, (∀ t ∈ Ico a t₀, 0 < J t) → ∃ K : ℝ, ∀ᶠ t in 𝓝[<] t₀,
      ∃ d : ℝ, HasDerivAt (fun τ => Real.log (J τ)) d t ∧ -K ≤ d) : 0 < J b := by
  by_contra h0
  -- the first zero of `J`
  let Z : Set ℝ := Icc a b ∩ J ⁻¹' Iic 0
  have hZ : IsClosed Z := isClosed_Icc.inter (isClosed_Iic.preimage hJ)
  have hZb : BddBelow Z := ⟨a, fun t ht => ht.1.1⟩
  obtain ⟨⟨h1, h2⟩, h3⟩ := hZ.csInf_mem ⟨b, ⟨hab, le_rfl⟩, not_lt.1 h0⟩ hZb
  set t₀ := sInf Z
  have h4 : a < t₀ := h1.lt_of_ne fun h => (h ▸ h3 : J a ≤ 0).not_gt ha
  have hpos : ∀ t ∈ Ico a t₀, 0 < J t := fun t ht => by
    by_contra h
    exact ht.2.not_ge (csInf_le hZb ⟨⟨ht.1, ht.2.le.trans h2⟩, not_lt.1 h⟩)
  obtain ⟨K, hK⟩ := h t₀ ⟨h4, h2⟩ hpos
  obtain ⟨t₁, ht₁, ht₁'⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' h4).1 hK
  set c := max t₁ a with hc
  have hct : c < t₀ := max_lt ht₁ h4
  -- `log J(t) + K t` does not decrease
  have hmono : MonotoneOn (fun t => Real.log (J t) + K * t) (Ioo c t₀) := by
    have hd : ∀ t ∈ Ioo c t₀, ∃ d, HasDerivAt (fun t => Real.log (J t) + K * t) d t ∧ 0 ≤ d := by
      intro t ht
      obtain ⟨d, hd, hd'⟩ := ht₁' ⟨(le_max_left _ _).trans_lt ht.1, ht.2⟩
      exact ⟨d + K * 1, hd.add ((hasDerivAt_id t).const_mul K), by linarith⟩
    refine monotoneOn_of_deriv_nonneg (convex_Ioo _ _) (fun t ht => ?_) (fun t ht => ?_)
      fun t ht => ?_
    · obtain ⟨d, hd, -⟩ := hd t ht
      exact hd.continuousAt.continuousWithinAt
    · obtain ⟨d, hd, -⟩ := hd t (interior_subset ht)
      exact hd.differentiableAt.differentiableWithinAt
    · obtain ⟨d, hd, hd'⟩ := hd t (interior_subset ht)
      rwa [hd.deriv]
  obtain ⟨r, hcr, hrt⟩ := exists_between hct
  have hlim : Tendsto (fun t => Real.exp (Real.log (J r) + K * r - K * t)) (𝓝[<] t₀)
      (𝓝 (Real.exp (Real.log (J r) + K * r - K * t₀))) :=
    ((by fun_prop : Continuous fun t => Real.exp (Real.log (J r) + K * r - K * t)).tendsto
      t₀).mono_left nhdsWithin_le_nhds
  have hle : Real.exp (Real.log (J r) + K * r - K * t₀) ≤ J t₀ := by
    refine le_of_tendsto_of_tendsto hlim (hJ.continuousAt.mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [Ioo_mem_nhdsLT hrt] with t ht
    have h5 : Real.log (J r) + K * r ≤ Real.log (J t) + K * t :=
      hmono ⟨hcr, hrt⟩ ⟨hcr.trans ht.1, ht.2⟩ ht.1.le
    rw [← Real.exp_log (hpos t ⟨(le_max_right _ _).trans (hcr.trans ht.1).le, ht.2⟩)]
    exact Real.exp_le_exp.2 (by linarith)
  exact (Real.exp_pos _).not_ge (hle.trans h3)

variable [IsRiemannianManifold (𝓡 n) M] [CompleteSpace M]

/-! ### The barrier, and the uniqueness of minimal geodesics -/

/-- **The lower barrier**: near a point inside the cut locus the distance to `p` is bounded from
below by a smooth function `ψ` with `|∇ψ| ≤ 1`, with equality along the geodesic from `p`. -/
theorem IsExpAt.exists_barrier (he : IsExpAt (𝓡 n) p e) {w : TangentSpace (𝓡 n) p} (hw : w ≠ 0)
    (hd : w ∈ segmentDomain e) : ∃ ψ : M → ℝ, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ ψ ∧
      (∀ᶠ y in 𝓝 (e w), ψ y ≤ dist p y ∧ ‖mvfderiv (𝓡 n) ψ y‖ ≤ 1) ∧
        ∀ᶠ t in 𝓝 (1 : ℝ), ψ (e (t • w)) = t * ‖w‖ := by
  obtain ⟨s, hs, hsw⟩ := hd
  have hw0 : 0 < ‖w‖ := norm_pos_iff.2 hw
  obtain ⟨r, hr, hball⟩ := exists_normal_ball (n := n) (e w)
  -- a point `q` on the geodesic, a little behind `e w`
  have hδ : 0 < min (s - 1) (r / (2 * ‖w‖)) := lt_min (by linarith) (by positivity)
  set δ := min (s - 1) (r / (2 * ‖w‖)) with hδd
  have hδs : 1 + δ ≤ s := by linarith [min_le_left (s - 1) (r / (2 * ‖w‖))]
  have hδr : δ * ‖w‖ < r := by
    have h1 : δ * ‖w‖ ≤ r / (2 * ‖w‖) * ‖w‖ :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) hw0.le
    have h2 : r / (2 * ‖w‖) * ‖w‖ = r / 2 := by field_simp
    linarith
  set q := e ((1 + δ) • w) with hq
  have hpt : ∀ t ∈ Icc 0 (1 + δ), dist p (e (t • w)) = t * ‖w‖ := fun t ht =>
    he.dist_eq_of_le ht.1 (ht.2.trans hδs) hsw
  have hqt : ∀ t ∈ Icc 0 (1 + δ), dist (e (t • w)) q = (1 + δ) * ‖w‖ - t * ‖w‖ := fun t ht => by
    have h1 := he.dist_le w ht.2
    have h2 := dist_triangle p (e (t • w)) q
    rw [hpt t ht, hpt (1 + δ) ⟨by linarith, le_rfl⟩] at h2
    rw [← hq] at h1
    linarith
  have hxq : dist (e w) q = δ * ‖w‖ := by
    have h1 := hqt 1 ⟨zero_le_one, by linarith⟩
    rw [one_smul] at h1
    rw [h1]
    ring
  have hqb : q ∈ ball (e w) r := by
    rw [mem_ball, dist_comm, hxq]
    exact hδr
  have hU : IsOpen (ball (e w) r \ {q}) := isOpen_ball.sdiff isClosed_singleton
  have hxU : e w ∈ ball (e w) r \ {q} := ⟨mem_ball_self hr, fun h4 => by
    rw [mem_singleton_iff] at h4
    rw [← h4, dist_self] at hxq
    exact (mul_pos hδ hw0).ne hxq⟩
  let f : M → ℝ := fun y => (1 + δ) * ‖w‖ - dist y q
  have hf : ContMDiffOn (𝓡 n) 𝓘(ℝ, ℝ) ∞ f (ball (e w) r \ {q}) :=
    contMDiffOn_const.sub (hball q hqb).1
  have hfL : LipschitzWith 1 f := LipschitzWith.of_dist_le_mul fun y z => by
    rw [NNReal.coe_one, one_mul, Real.dist_eq]
    have h1 := abs_dist_sub_le z y q
    simp only [f]
    rw [dist_comm y z]
    refine le_trans (le_of_eq ?_) h1
    congr 1
    ring
  obtain ⟨ψ, hψ, hψf⟩ := hf.exists_contMDiff_eventuallyEq (hU.mem_nhds hxU)
  refine ⟨ψ, hψ, ?_, ?_⟩
  · filter_upwards [eventually_eventually_nhds.2 hψf] with y hy
    constructor
    · have h1 := dist_triangle p y q
      rw [hpt (1 + δ) ⟨by linarith, le_rfl⟩] at h1
      rw [hy.self_of_nhds]
      simp only [f]
      linarith
    · have h1 : mvfderiv (𝓡 n) ψ y = mvfderiv (𝓡 n) f y := by
        ext v
        exact mvfderiv_congr_of_eventuallyEq hy v
      rw [h1]
      exact hfL.norm_mvfderiv_le (I := 𝓡 n) y
  · have hc : Continuous fun t : ℝ => e (t • w) := he.contMDiff.continuous.comp (by fun_prop)
    have h1 : Tendsto (fun t : ℝ => e (t • w)) (𝓝 1) (𝓝 (e w)) := by
      simpa using hc.tendsto 1
    filter_upwards [h1.eventually hψf, Ioo_mem_nhds zero_lt_one (by linarith : 1 < 1 + δ)]
      with t ht ht'
    rw [ht]
    simp only [f]
    rw [hqt t (Ioo_subset_Icc_self ht')]
    ring

/-- **A point inside the cut locus is reached by one minimal geodesic only.** -/
theorem IsExpAt.eq_of_mem_segmentDomain (he : IsExpAt (𝓡 n) p e) {w w' : TangentSpace (𝓡 n) p}
    (hw : w ∈ segmentDomain e) (h : e w' = e w) (hn : ‖w'‖ = ‖w‖) : w' = w := by
  rcases eq_or_ne w 0 with rfl | hw0
  · simpa using hn
  obtain ⟨ψ, hψ, h1, h2⟩ := he.exists_barrier hw0 hw
  -- the velocity at the time `1` is `|w| ∇ψ` for both geodesics
  have key : ∀ u : TangentSpace (𝓡 n) p, e u = e w → ‖u‖ = ‖w‖ →
      velocity (𝓡 n) (fun t : ℝ => e (t • u)) 1 =
        ‖w‖ • gradAt (𝓡 n) ψ (e ((1 : ℝ) • u)) := by
    intro u hu hun
    have hγ : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 n) (fun t : ℝ => e (t • u)) 1 :=
      (he.isGeodesic u).1.mdifferentiableAt (by simp)
    have hψ1 : MDifferentiableAt (𝓡 n) 𝓘(ℝ, ℝ) ψ (e ((1 : ℝ) • u)) :=
      hψ.mdifferentiableAt (by simp)
    have h3 := hasDerivAt_comp_velocity (γ := fun t : ℝ => e (t • u)) hψ1 hγ
    have h4 : ((1 : ℝ) • ‖w‖) = ‖w‖ := one_smul _ _
    have hu1 : e ((1 : ℝ) • u) = e w := by rw [one_smul, hu]
    have h5 : IsLocalMin (fun t : ℝ => t * ‖w‖ - ψ (e (t • u))) 1 := by
      have h6 : Tendsto (fun t : ℝ => e (t • u)) (𝓝 1) (𝓝 (e w)) := by
        rw [← hu1]
        exact hγ.continuousAt
      have h7 := h2.self_of_nhds
      rw [one_smul, one_mul] at h7
      filter_upwards [h6.eventually h1, lt_mem_nhds (zero_lt_one (α := ℝ))] with t ht ht0
      have h8 := he.dist_le_norm (t • u)
      rw [norm_smul, Real.norm_of_nonneg ht0.le, hun] at h8
      rw [hu1, h7]
      linarith [ht.1]
    have h6 := h5.hasDerivAt_eq_zero (((hasDerivAt_id (1 : ℝ)).mul_const ‖w‖).sub h3)
    rw [one_mul, sub_eq_zero] at h6
    rw [← h6] at h3
    refine velocity_eq_smul_gradAt hγ hψ1 ?_ ((he.norm_velocity u 1).trans hun).le
      uniqueDiffWithinAt_univ h3.hasDerivWithinAt
    rw [hu1]
    exact h1.self_of_nhds.2
  have hg : ∀ {a b : M}, a = b →
      (show EuclideanSpace ℝ (Fin n) from ‖w‖ • gradAt (𝓡 n) ψ a) =
        (show EuclideanSpace ℝ (Fin n) from ‖w‖ • gradAt (𝓡 n) ψ b) := by
    rintro a _ rfl
    rfl
  have hp : e ((1 : ℝ) • w') = e ((1 : ℝ) • w) := by rw [one_smul, one_smul, h]
  have h3 := (he.isGeodesic w').eq_comp_const_add (he.isGeodesic w) (a := 1) (b := 1) hp
    (Eq.trans (key w' h hn) ((hg hp).trans (Eq.symm (key w rfl rfl))))
  have h4 : (fun t : ℝ => e (t • w')) = fun t : ℝ => e (t • w) := funext fun t => by
    simpa using h3 (t - 1)
  exact (he.velocity_zero w').symm.trans ((congrArg (fun γ : ℝ → M =>
    (show EuclideanSpace ℝ (Fin n) from velocity (𝓡 n) γ 0)) h4).trans (he.velocity_zero w))

/-! ### No conjugate point inside the cut locus -/

/-- **Two functions that touch at a point**: the larger one has the larger Laplacian. -/
theorem laplaceAt_le_of_eventually_le {f g : M → ℝ} (hf : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f)
    (hg : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ g) {x : M} (h : ∀ᶠ y in 𝓝 x, g y ≤ f y) (hx : g x = f x) :
    laplaceAt (𝓡 n) g x ≤ laplaceAt (𝓡 n) f x := by
  obtain ⟨E, hE⟩ := exists_isExpAt (n := n) x
  refine Finset.sum_le_sum fun i _ => ?_
  generalize stdOrthonormalBasis ℝ (TangentSpace (𝓡 n) x) i = u
  have hγ := hE.isGeodesic u
  set γ : ℝ → M := fun t => E (t • u) with hγd
  have hγ0 : γ 0 = x := by rw [hγd]; simp [hE.map_zero]
  -- the first and the second derivative along the geodesic
  have h1 : ∀ {k : M → ℝ}, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ k → ∀ t, HasDerivAt (fun r => k (γ r))
      (inner ℝ (velocity (𝓡 n) γ t) (gradAt (𝓡 n) k (γ t))) t := fun {k} hk t => by
    rw [real_inner_comm, inner_gradAt]
    exact hasDerivAt_comp_velocity (hk.mdifferentiableAt (by simp))
      (hγ.1.mdifferentiableAt (by simp))
  have h2 : ∀ {k : M → ℝ}, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ k → HasDerivAt (fun t =>
      (inner ℝ (velocity (𝓡 n) γ t) (gradAt (𝓡 n) k (γ t)) : ℝ)) (hessAt (𝓡 n) k x u u) 0 := by
    intro k hk
    refine ((hγ.2 _ hk.gradAt 0 (mem_univ 0)).hasDerivAt univ_mem).congr_deriv ?_
    have h3 : ∀ {a : M} (_ : a = x) (v : EuclideanSpace ℝ (Fin n)),
        (inner ℝ (E := TangentSpace (𝓡 n) a) v
          (leviCivitaConnection (𝓡 n) M (gradAt (𝓡 n) k) a v) : ℝ) =
        inner ℝ (E := TangentSpace (𝓡 n) x) v
          (leviCivitaConnection (𝓡 n) M (gradAt (𝓡 n) k) x v) := by
      rintro a rfl v
      rfl
    refine (h3 hγ0 (velocity (𝓡 n) γ 0)).trans ?_
    rw [hessAt, real_inner_comm]
    exact congrArg (fun v : EuclideanSpace ℝ (Fin n) => (inner ℝ (E := TangentSpace (𝓡 n) x) v
      (leviCivitaConnection (𝓡 n) M (gradAt (𝓡 n) k) x v) : ℝ)) (hE.velocity_zero u)
  have h3 : IsLocalMin (fun t => f (γ t) - g (γ t)) 0 := by
    have h4 : Tendsto γ (𝓝 0) (𝓝 x) := by
      have := hγ.1.continuous.tendsto 0
      rwa [hγ0] at this
    filter_upwards [h4.eventually h] with t ht
    rw [hγ0, hx, sub_self]
    linarith
  linarith [h3.nonneg_of_hasDerivAt_of_hasDerivAt
    (.of_forall fun t => (h1 hf t).sub (h1 hg t)) ((h2 hf).sub (h2 hg))]

/-- Near the first zero `t₀` of `J` on the ray the derivative of `log J` is bounded from below. -/
private theorem IsExpAt.exists_le_deriv_log (he : IsExpAt (𝓡 n) p e) {w : TangentSpace (𝓡 n) p}
    (hw0 : w ≠ 0) (hw : w ∈ segmentDomain e) {t₀ : ℝ} (ht₀ : t₀ ∈ Ioc 0 1)
    (h : ∀ t ∈ Ioo 0 t₀, 0 < jacobianAt (𝓡 n) e (t • w)) : ∃ K : ℝ, ∀ᶠ t in 𝓝[<] t₀,
      ∃ d : ℝ, HasDerivAt (fun τ : ℝ => Real.log (jacobianAt (𝓡 n) e (τ • w))) d t ∧ -K ≤ d := by
  have h0 : t₀ • w ≠ 0 := smul_ne_zero ht₀.1.ne' hw0
  obtain ⟨ψ, hψ, h1, h2⟩ := he.exists_barrier h0 (he.smul_mem_segmentDomain hw ht₀.1.le ht₀.2)
  -- the function `½ ψ²` and its Laplacian
  let g : M → ℝ := fun y => ψ y ^ 2 / 2
  have hg : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ g := by
    have h3 : ContDiff ℝ ∞ fun s : ℝ => s ^ 2 / 2 := by fun_prop
    exact h3.contMDiff.comp hψ
  set L := laplaceAt (𝓡 n) g (e (t₀ • w)) - 1 - n with hL
  have hγ : Tendsto (fun t : ℝ => e (t • w)) (𝓝 t₀) (𝓝 (e (t₀ • w))) :=
    (he.contMDiff.continuous.comp (by fun_prop : Continuous fun t : ℝ => t • w)).tendsto t₀
  have hψ0 : 0 < ψ (e (t₀ • w)) := by
    have h3 := h2.self_of_nhds
    rw [one_smul, one_mul] at h3
    rw [h3]
    exact norm_pos_iff.2 h0
  have hdiv : Tendsto (fun t : ℝ => t / t₀) (𝓝 t₀) (𝓝 1) := by
    have h3 : Continuous fun t : ℝ => t / t₀ := by fun_prop
    simpa [div_self ht₀.1.ne'] using h3.tendsto t₀
  refine ⟨2 * |L| / t₀, ?_⟩
  filter_upwards [nhdsWithin_le_nhds (hγ.eventually (eventually_eventually_nhds.2 h1)),
    nhdsWithin_le_nhds (hγ.eventually (eventually_eventually_nhds.2
      (hψ.continuous.continuousAt.eventually (lt_mem_nhds hψ0)))),
    nhdsWithin_le_nhds (hγ.eventually ((continuous_laplaceAt hg).continuousAt.eventually
      (lt_mem_nhds (sub_one_lt (laplaceAt (𝓡 n) g (e (t₀ • w))))))),
    nhdsWithin_le_nhds (hdiv.eventually h2),
    Ioo_mem_nhdsLT (show t₀ / 2 < t₀ by linarith [ht₀.1])] with t ht1 ht2 ht3 ht4 ht5
  have ht0 : 0 < t := by linarith [ht5.1, ht₀.1]
  have hJ := h t ⟨ht0, ht5.2⟩
  obtain ⟨f, hf⟩ := he.exists_isHalfSq hJ
  -- `½ ψ² ≤ ½ d² ≤ f` near `e (t w)`, with equality at this point
  have h3 : laplaceAt (𝓡 n) g (e (t • w)) ≤ laplaceAt (𝓡 n) f (e (t • w)) := by
    refine laplaceAt_le_of_eventually_le hf.1 hg (he.eventually_of_eventually_comp hJ ?_) ?_
    · have hc : Tendsto e (𝓝 (t • w)) (𝓝 (e (t • w))) :=
        he.contMDiff.continuous.continuousAt
      filter_upwards [hf.2, hc.eventually ht1,
        hc.eventually (p := fun x => 0 < ψ x) ht2] with y hy hy1 hy2
      change ψ (e y) ^ 2 / 2 ≤ f (e y)
      rw [hy]
      have h4 : ψ (e y) ^ 2 ≤ ‖y‖ ^ 2 :=
        pow_le_pow_left₀ (le_of_lt hy2) (hy1.1.trans (he.dist_le_norm y)) 2
      linarith
    · rw [hf.2.self_of_nhds]
      change ψ (e (t • w)) ^ 2 / 2 = _
      rw [smul_smul, div_mul_cancel₀ _ ht₀.1.ne'] at ht4
      rw [ht4, norm_smul, norm_smul, Real.norm_of_nonneg ht₀.1.le, Real.norm_of_nonneg ht0.le,
        ← mul_assoc, div_mul_cancel₀ _ ht₀.1.ne']
  have h4 := hf.hasDerivAt_log_jacobianAt he hJ
  have h5 : HasDerivAt (fun τ : ℝ => τ / t) (1 / t) t := (hasDerivAt_id t).div_const t
  have h6 : t / t = 1 := div_self ht0.ne'
  rw [← h6] at h4
  have h7 := HasDerivAt.comp (h := fun τ : ℝ => τ / t) t h4 h5
  refine ⟨_, h7.congr_of_eventuallyEq (.of_forall fun τ => ?_), ?_⟩
  · simp only [Function.comp, smul_smul, div_mul_cancel₀ _ ht0.ne']
  · have h8 : L ≤ laplaceAt (𝓡 n) f (e (t • w)) - n := by
      rw [hL]
      linarith
    have h9 : -|L| ≤ laplaceAt (𝓡 n) f (e (t • w)) - n := (neg_abs_le L).trans h8
    have h10 : |L| * (1 / t) ≤ 2 * |L| / t₀ := by
      rw [mul_one_div, div_le_div_iff₀ ht0 ht₀.1]
      nlinarith [abs_nonneg L, ht5.1]
    have h11 := mul_le_mul_of_nonneg_right h9 (one_div_pos.2 ht0).le
    linarith

/-- **No conjugate point inside the cut locus** (Jacobi). -/
theorem IsExpAt.jacobianAt_pos (he : IsExpAt (𝓡 n) p e) {w : TangentSpace (𝓡 n) p}
    (hw : w ∈ segmentDomain e) : 0 < jacobianAt (𝓡 n) e w := by
  rcases eq_or_ne w 0 with rfl | hw0
  · rw [he.jacobianAt_zero]
    exact one_pos
  have hJ : Continuous fun t : ℝ => jacobianAt (𝓡 n) e (t • w) :=
    (continuous_jacobianAt he.contMDiff).comp (by fun_prop)
  have h := pos_of_neg_le_deriv_log hJ zero_le_one
    (by rw [zero_smul, he.jacobianAt_zero]; exact one_pos) fun t₀ ht₀ hpos =>
      he.exists_le_deriv_log hw0 hw ht₀ fun t ht => hpos t ⟨ht.1.le, ht.2⟩
  rwa [one_smul] at h

/-! ### The domain is open, and the rest has measure `0` -/

/-- **The domain inside the cut locus is open.** -/
theorem IsExpAt.isOpen_segmentDomain (he : IsExpAt (𝓡 n) p e) : IsOpen (segmentDomain e) := by
  have := FiniteDimensional.proper_real (TangentSpace (𝓡 n) p)
  refine isOpen_iff_mem_nhds.2 fun w hw => ?_
  by_contra hn
  have hn' : ∃ᶠ v in 𝓝 w, v ∉ segmentDomain e := fun h =>
    hn (h.mono fun v hv => not_not.1 hv)
  obtain ⟨v, hv, hvn⟩ := exists_seq_forall_of_frequently hn'
  -- the points `(1 + 1/k) v_k` are reached by shorter geodesics
  let s : ℕ → ℝ := fun k => 1 + 1 / ((k : ℝ) + 1)
  have hs : ∀ k, 1 < s k := fun k => by
    have : 0 < 1 / ((k : ℝ) + 1) := by positivity
    simp only [s]
    linarith
  have hs1 : Tendsto s atTop (𝓝 1) := by
    simpa [s] using tendsto_one_div_add_atTop_nhds_zero_nat.const_add (1 : ℝ)
  have hx : Tendsto (fun k => s k • v k) atTop (𝓝 w) := by simpa using hs1.smul hv
  choose u hu hun using fun k => he.exists_norm_eq_dist (e (s k • v k))
  have hlt : ∀ k, ‖u k‖ < ‖s k • v k‖ := fun k => by
    rw [hun]
    refine (he.dist_le_norm _).lt_of_ne fun h => hvn k ⟨s k, hs k, ?_⟩
    rw [h, norm_smul, Real.norm_of_nonneg (by linarith [hs k])]
  have hec : Tendsto (fun k => e (s k • v k)) atTop (𝓝 (e w)) :=
    (he.contMDiff.continuous.tendsto w).comp hx
  -- a limit of the shorter geodesics
  have hb : ∃ᶠ k in atTop, u k ∈ closedBall (0 : TangentSpace (𝓡 n) p) (‖w‖ + 1) := by
    refine Eventually.frequently ?_
    filter_upwards [hx.norm.eventually (gt_mem_nhds (lt_add_one ‖w‖))] with k hk
    rw [mem_closedBall_zero_iff]
    exact ((hlt k).trans hk).le
  obtain ⟨u₀, -, φ, hφ, hu₀⟩ := (isCompact_closedBall (0 : TangentSpace (𝓡 n) p)
    (‖w‖ + 1)).tendsto_subseq' hb
  have h1 : e u₀ = e w := by
    refine tendsto_nhds_unique (((he.contMDiff.continuous.tendsto u₀).comp hu₀).congr fun k => ?_)
      (hec.comp hφ.tendsto_atTop)
    exact hu (φ k)
  have h2 : ‖u₀‖ = ‖w‖ := by
    rw [← he.dist_eq hw]
    refine tendsto_nhds_unique (hu₀.norm.congr fun k => ?_)
      ((tendsto_const_nhds.dist hec).comp hφ.tendsto_atTop)
    exact hun (φ k)
  rw [he.eq_of_mem_segmentDomain hw h1 h2] at hu₀
  -- but `e` is injective near `w`
  obtain ⟨U, hU, hinj⟩ := he.contMDiff.exists_injOn_of_jacobianAt_pos (he.jacobianAt_pos hw)
  obtain ⟨k, hk1, hk2⟩ := ((hu₀.eventually hU).and
    ((hx.comp hφ.tendsto_atTop).eventually hU)).exists
  exact (hlt (φ k)).ne (congrArg norm (hinj hk1 hk2 (hu (φ k))))

variable [MeasurableSpace M] [BorelSpace M]

/-- **The cut locus has measure `0`.** -/
theorem IsExpAt.measure_compl_segmentDomain (he : IsExpAt (𝓡 n) p e) :
    vol n M (e '' segmentDomain e)ᶜ = 0 := by
  have := IsRiemannianManifold.secondCountableTopology (𝓡 n) M
  obtain ⟨ι⟩ := nonempty_tangentSpace_linearIsometryEquiv (n := n) p
  -- the vectors that belong to cut points
  let Z : Set (TangentSpace (𝓡 n) p) := {w | dist p (e w) = ‖w‖} \ segmentDomain e
  have hZ : MeasurableSet (ι ⁻¹' Z) := by
    have h1 : IsClosed {w | dist p (e w) = ‖w‖} :=
      isClosed_eq (continuous_const.dist he.contMDiff.continuous) continuous_norm
    exact (h1.preimage ι.continuous).measurableSet.diff
      (he.isOpen_segmentDomain.preimage ι.continuous).measurableSet
  have hZ0 : (Measure.addHaar : Measure (EuclideanSpace ℝ (Fin n))) (ι ⁻¹' Z) = 0 := by
    refine addHaar_eq_zero_of_forall_smul_notMem _ hZ fun w hw c hc hc1 h => h.2 ?_
    have hw1 : dist p (e (ι w)) = ‖ι w‖ := hw.1
    refine ⟨c⁻¹, (one_lt_inv₀ hc).2 hc1, ?_⟩
    rw [map_smul, inv_smul_smul₀ hc.ne', hw1, norm_smul, Real.norm_of_nonneg hc.le,
      inv_mul_cancel_left₀ hc.ne']
  have hloc : IsLocallyHaarOn (𝓡 n) univ (vol n M) := by
    rw [vol_eq_riemannianVolume]
    exact isLocallyHaarOn_riemannianVolume
  have key : ∀ᵐ x ∂vol n M, x ∉ e '' Z := by
    refine hloc.ae_iff_forall_chart.2 fun c hc => ?_
    let S : Set (EuclideanSpace ℝ (Fin n)) := ι ⁻¹' Z ∩ (e ∘ ι) ⁻¹' c.source
    have h1 : (Measure.addHaar : Measure (EuclideanSpace ℝ (Fin n))) ((c ∘ e ∘ ι) '' S) = 0 := by
      refine addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero _ (fun w hw => ?_)
        (measure_mono_null inter_subset_left hZ0)
      exact ((contDiffAt_chart_comp he.contMDiff hc hw.2).differentiableAt
        (by simp)).differentiableWithinAt
    refine ae_iff.2 (measure_mono_null (fun y hy => ?_) h1)
    simp only [mem_ofPred_eq, Classical.not_imp, not_not] at hy
    obtain ⟨hyc, w, hw, hwy⟩ := hy
    have hyt : y ∈ c.target := chartSet_subset_target c univ hyc
    have h2 : e (ι (ι.symm w)) = c.symm y := by rw [ι.apply_symm_apply, hwy]
    refine ⟨ι.symm w, ⟨by simpa using hw, ?_⟩, ?_⟩
    · rw [mem_preimage, Function.comp_apply, h2]
      exact c.map_target hyt
    · simp only [Function.comp_apply]
      rw [h2, c.right_inv hyt]
  refine measure_mono_null (fun x hx => ?_) (ae_iff.1 key)
  obtain ⟨w, rfl, hw⟩ := he.exists_norm_eq_dist x
  simp only [mem_ofPred_eq, not_not]
  exact ⟨w, ⟨hw.symm, fun h => hx ⟨w, h, rfl⟩⟩, rfl⟩

/-- **The cut locus of a complete Riemannian manifold.** The exponential map is an injective local
diffeomorphism of the open domain inside the cut locus, and the rest of the manifold has measure
`0`. -/
theorem IsExpAt.hasCutLocus (he : IsExpAt (𝓡 n) p e) : HasCutLocus e where
  isOpen := he.isOpen_segmentDomain
  injOn w hw w' hw' h := he.eq_of_mem_segmentDomain hw' h (by
    rw [← he.dist_eq hw, ← he.dist_eq hw', h])
  jacobian_pos _ hw := he.jacobianAt_pos hw
  measure_compl := he.measure_compl_segmentDomain

/-- Example: the map `v ↦ q + v` of a Euclidean space. -/
example (q : EuclideanSpace ℝ (Fin n)) :
    HasCutLocus (n := n) (M := EuclideanSpace ℝ (Fin n)) (expVectorSpace q) :=
  (isExpAt_vectorSpace q).hasCutLocus

end
