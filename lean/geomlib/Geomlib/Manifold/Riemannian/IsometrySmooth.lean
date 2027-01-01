/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Manifold.Riemannian.HopfRinow

/-!
# Isometries of Riemannian manifolds are smooth

A bijection between complete Riemannian manifolds that preserves the distances is smooth, and its
derivative is an isometry of the tangent spaces.

The proof uses distances as coordinates. For a unit vector `u` at `y` and a point `q` at a small
distance on the geodesic with the direction `u`, the distance to `q` is smooth at `y` and has the
gradient `-u`. So the distances to `n` such points are coordinates near `y = f(x)`. The functions
`x ↦ d(f(x), q) = d(x, f⁻¹(q))` are smooth, so `f` is smooth.

## Main statements

* `exists_gradAt_dist_eq_neg`: a point `q` with `∇ d(·, q) = -u`.
* `IsometryEquiv.contMDiff_riemannian`: **isometries are smooth** (Myers and Steenrod).
* `IsometryEquiv.inner_mfderiv`: the derivative preserves the inner product.

## References

* S. B. Myers and N. E. Steenrod, *The group of isometries of a Riemannian manifold*, Annals of
  Mathematics 40 (1939), 400-416. The proof there uses the same coordinates.
-/

open Set Filter Module Bundle Metric
open scoped Manifold Topology ContDiff

noncomputable section

variable {n : ℕ} {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [RiemannianBundle fun x : M => TangentSpace (𝓡 n) x]
  [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    fun x : M => TangentSpace (𝓡 n) x] [IsRiemannianManifold (𝓡 n) M] [CompleteSpace M]

/-- Short geodesics from `p` are minimal. -/
theorem IsExpAt.exists_dist_eq_norm {p : M} {e : TangentSpace (𝓡 n) p → M}
    (he : IsExpAt (𝓡 n) p e) : ∃ δ > 0, ∀ u, ‖u‖ < δ → dist p (e u) = ‖u‖ := by
  obtain ⟨r, hr, hball⟩ := exists_normal_ball (n := n) p
  obtain ⟨ι⟩ := nonempty_tangentSpace_linearIsometryEquiv (n := n) p
  obtain ⟨b, -, h0, hb⟩ := he.exists_normalChart ι (w := 0) (by
    have h0 : ι 0 = 0 := ι.toLinearEquiv.map_zero
    rw [h0, he.jacobianAt_zero]
    exact one_pos)
  obtain ⟨ε, hε, h1⟩ := Metric.mem_nhds_iff.1 (b.open_target.mem_nhds h0)
  have h2 : ∀ u, ‖u‖ < ε → ι.symm u ∈ b.target := fun u hu =>
    h1 (mem_ball_zero_iff.2 (by rwa [ι.symm.norm_map]))
  refine ⟨min r ε, lt_min hr hε, fun u hu => ?_⟩
  have h3 := he.dist_le_norm u
  obtain ⟨w, hw, hwd⟩ := (hball p (mem_ball_self hr)).2 e he (e u) (by
    rw [mem_ball, dist_comm]
    exact h3.trans_lt (hu.trans_le (min_le_left _ _)))
  have hu' := hu.trans_le (min_le_right _ _)
  have h4 : ι.symm w = ι.symm u := by
    refine b.symm.injOn (h2 w ((hwd.trans_le h3).trans_lt hu')) (h2 u hu') ?_
    rw [hb _ (h2 w ((hwd.trans_le h3).trans_lt hu')), hb _ (h2 u hu'), ι.apply_symm_apply,
      ι.apply_symm_apply, hw]
  rw [← hwd, ι.symm.injective h4]

/-- **The distance to a point near `y` in the direction of the unit vector `u`** has the gradient
`-u` at `y`. -/
theorem exists_gradAt_dist_eq_neg (y : M) {u : TangentSpace (𝓡 n) y} (hu : ‖u‖ = 1) {r : ℝ}
    (hr : 0 < r) : ∃ q ∈ ball y r, q ≠ y ∧
      (∃ U, IsOpen U ∧ y ∈ U ∧ ContMDiffOn (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun z => dist z q) U) ∧
        gradAt (𝓡 n) (fun z => -dist z q) y = u := by
  obtain ⟨e, he⟩ := exists_isExpAt (n := n) y
  obtain ⟨δ, hδ, h1⟩ := he.exists_dist_eq_norm
  obtain ⟨r', hr', hball⟩ := exists_normal_ball (n := n) y
  set ε := min δ (min r r') / 2 with hε
  have h0 : 0 < min δ (min r r') := lt_min hδ (lt_min hr hr')
  have hε0 : 0 < ε := half_pos h0
  have hε1 : ε < min δ (min r r') := half_lt_self h0
  have hd : ∀ t ∈ Icc 0 ε, dist y (e (t • u)) = t := fun t ht => by
    have h2 : ‖t • u‖ = t := by rw [norm_smul, hu, mul_one, Real.norm_of_nonneg ht.1]
    rw [h1 _ (h2.trans_lt ((ht.2.trans_lt hε1).trans_le (min_le_left _ _))), h2]
  have hq := hd ε ⟨hε0.le, le_rfl⟩
  have hqr : e (ε • u) ∈ ball y (min r r') := by
    rw [mem_ball, dist_comm, hq]
    exact hε1.trans_le (min_le_right _ _)
  have hne : e (ε • u) ≠ y := fun h => by
    rw [h, dist_self] at hq
    exact hε0.ne hq
  have hs' := (hball _ (ball_subset_ball (min_le_right _ _) hqr)).1
  have ho : IsOpen (ball y r' \ {e (ε • u)}) := isOpen_ball.sdiff isClosed_singleton
  have hs := hs'.contMDiffAt (ho.mem_nhds ⟨mem_ball_self hr', hne.symm⟩)
  refine ⟨e (ε • u), ball_subset_ball (min_le_left _ _) hqr, hne,
    ⟨_, ho, ⟨mem_ball_self hr', hne.symm⟩, hs'⟩, ?_⟩
  -- the distance along the geodesic
  have h2 : ∀ t ∈ Icc 0 ε, -dist (e (t • u)) (e (ε • u)) = t - ε := fun t ht => by
    have h3 := he.dist_le u ht.2
    rw [hu, mul_one] at h3
    have h4 := dist_triangle y (e (t • u)) (e (ε • u))
    rw [hq, hd t ht] at h4
    linarith
  have hz : e ((0 : ℝ) • u) = y := by rw [zero_smul, he.map_zero]
  have key : ∀ z : M, e ((0 : ℝ) • u) = z →
      ContMDiffAt (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun z => dist z (e (ε • u))) z →
      (show EuclideanSpace ℝ (Fin n) from velocity (𝓡 n) (fun t : ℝ => e (t • u)) 0) =
        (show EuclideanSpace ℝ (Fin n) from
          gradAt (𝓡 n) (fun z => -dist z (e (ε • u))) z) := by
    rintro z rfl hz
    have h5 : MDifferentiableAt (𝓡 n) 𝓘(ℝ, ℝ) (fun z => -dist z (e (ε • u))) (e ((0 : ℝ) • u)) :=
      (hz.mdifferentiableAt (by simp)).neg
    refine velocity_eq_gradAt (n := n) (s := Icc 0 ε) (γ := fun t : ℝ => e (t • u))
      ((he.isGeodesic u).1.mdifferentiableAt (by simp)) h5 ?_ (he.norm_velocity u 0 ▸ hu.le)
      (uniqueDiffOn_Icc hε0 0 ⟨le_rfl, hε0.le⟩)
      (((hasDerivAt_id (0 : ℝ)).sub_const ε).hasDerivWithinAt.congr h2
        (h2 0 ⟨le_rfl, hε0.le⟩))
    have h6 : LipschitzWith 1 fun z : M => -dist z (e (ε • u)) :=
      (LipschitzWith.dist_left (e (ε • u))).neg
    simpa using h6.norm_mvfderiv_le (I := 𝓡 n) (e ((0 : ℝ) • u))
  exact ((key y hz hs).symm.trans (he.velocity_zero u))

namespace IsometryEquiv

variable {M' : Type*} [MetricSpace M'] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M']
  [IsManifold (𝓡 n) ∞ M'] [RiemannianBundle fun x : M' => TangentSpace (𝓡 n) x]
  [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    fun x : M' => TangentSpace (𝓡 n) x] [IsRiemannianManifold (𝓡 n) M'] [CompleteSpace M']

/-- **Isometries are smooth** (Myers and Steenrod). -/
theorem contMDiff_riemannian (f : M ≃ᵢ M') : ContMDiff (𝓡 n) (𝓡 n) ∞ f := by
  intro x
  obtain ⟨r, hr, hball⟩ := exists_normal_ball (n := n) x
  let b := stdOrthonormalBasis ℝ (TangentSpace (𝓡 n) (f x))
  choose q hqr hqne hqU hqg using
    fun i => exists_gradAt_dist_eq_neg (f x) (b.orthonormal.1 i) hr
  choose U hU hxU hqs using hqU
  -- the coordinates
  let φ : M' → Fin (finrank ℝ (TangentSpace (𝓡 n) (f x))) → ℝ := fun z i => -dist z (q i)
  have hφ : ContMDiffOn (𝓡 n) 𝓘(ℝ, Fin (finrank ℝ (TangentSpace (𝓡 n) (f x))) → ℝ) ∞ φ
      (⋂ i, U i) :=
    contMDiffOn_pi_module_iff.2 fun i => ((hqs i).mono (iInter_subset _ i)).neg
  have hφf : ContMDiffAt (𝓡 n) 𝓘(ℝ, Fin (finrank ℝ (TangentSpace (𝓡 n) (f x))) → ℝ) ∞
      (fun z => φ (f z)) x := by
    refine contMDiffAt_pi_module_iff.2 fun i => ?_
    have h1 : (fun z => φ (f z) i) = fun z => -dist z (f.symm (q i)) := funext fun z => by
      rw [← f.dist_eq z, f.apply_symm_apply]
    have h2 : f.symm (q i) ∈ ball x r := by
      rw [mem_ball, ← f.dist_eq, f.apply_symm_apply]
      exact hqr i
    have h3 : x ≠ f.symm (q i) := fun h => hqne i (by rw [h, f.apply_symm_apply])
    rw [h1]
    exact (((hball _ h2).1).contMDiffAt
      ((isOpen_ball.sdiff isClosed_singleton).mem_nhds ⟨mem_ball_self hr, h3⟩)).neg
  -- a chart
  have hc := isSmoothChart_interiorChartAt (I := 𝓡 n) (f x)
  have hxc := mem_interiorChartAt_source (I := 𝓡 n) (f x)
  generalize interiorChartAt (𝓡 n) (f x) = c at hc hxc
  have hy₀ : c (f x) ∈ c.target := c.map_source hxc
  have hUo : IsOpen (⋂ i, U i) := isOpen_iInter_of_finite hU
  have hxU' : c.symm (c (f x)) ∈ ⋂ i, U i := by rw [c.left_inv hxc]; exact mem_iInter.2 hxU
  have hF : ContDiffOn ℝ ∞ (fun y => φ (c.symm y)) (chartSet c (⋂ i, U i)) :=
    contMDiffOn_iff_contDiffOn.1
      (hφ.comp (hc.contMDiffOn_symm.mono inter_subset_left) fun y hy => hy.2)
  have hd : (fderiv ℝ (fun y => φ (c.symm y)) (c (f x))).IsInvertible := by
    have h1 : ∀ a, (∀ i, mvfderiv (𝓡 n) (fun z => -dist z (q i)) (c.symm (c (f x)))
        (chartDerivSymm (𝓡 n) c (c (f x)) a) = 0) → a = 0 := by
      have h2 : ∀ z, z = f x → ∀ v : EuclideanSpace ℝ (Fin n),
          (∀ i, mvfderiv (𝓡 n) (fun z => -dist z (q i)) z v = 0) → v = 0 := by
        rintro _ rfl v hv
        refine b.repr.injective (a₁ := (show TangentSpace (𝓡 n) (f x) from v)) (a₂ := 0) ?_
        ext i
        rw [map_zero, PiLp.zero_apply, b.repr_apply_apply, ← hqg i, inner_gradAt]
        exact hv i
      intro a ha
      exact (hc.bijective_chartDerivSymm hy₀).injective
        ((h2 _ (c.left_inv hxc) _ ha).trans (map_zero _).symm)
    have h2 := (hF.contDiffAt ((isOpen_chartSet c hUo).mem_nhds ⟨hy₀, hxU'⟩)).differentiableAt
      (by simp)
    have h3 : Function.Injective (fderiv ℝ (fun y => φ (c.symm y)) (c (f x))) := by
      refine (injective_iff_map_eq_zero _).2 fun a ha => h1 a fun i => ?_
      have h4 : MDifferentiableAt (𝓡 n) 𝓘(ℝ, ℝ) (fun z => -dist z (q i)) (c.symm (c (f x))) :=
        (((hqs i).contMDiffAt ((hU i).mem_nhds (mem_iInter.1 hxU' i))).mdifferentiableAt
          (by simp)).neg
      have h5 := h4.hasMFDerivAt.comp (c (f x)) (hc.mdifferentiableAt_symm hy₀).hasMFDerivAt
      have h6 := hasMFDerivAt_unique h5 (hasFDerivAt_pi'.1 h2.hasFDerivAt i).hasMFDerivAt
      have h7 := congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ => L a) h6
      exact h7.trans (congrFun ha i)
    refine ⟨(LinearEquiv.ofInjectiveOfFinrankEq
      (fderiv ℝ (fun y => φ (c.symm y)) (c (f x))).toLinearMap h3 ?_).toContinuousLinearEquiv, ?_⟩
    · rw [finrank_fin_fun]
      rfl
    · rfl
  obtain ⟨Φ, hΦ0, -, hΦ, -, hΦs⟩ := hF.exists_openPartialHomeomorph
    (isOpen_chartSet c hUo) ⟨hy₀, hxU'⟩ hd
  have h1 : (fun z => c.symm (Φ.symm (φ (f z)))) =ᶠ[𝓝 x] f := by
    have h2 : ∀ᶠ z in 𝓝 x, f z ∈ c.source := f.continuous.continuousAt (c.open_source.mem_nhds hxc)
    have h3 : ∀ᶠ z in 𝓝 x, c (f z) ∈ Φ.source :=
      ((c.continuousAt hxc).comp f.continuous.continuousAt) (Φ.open_source.mem_nhds hΦ0)
    filter_upwards [h2, h3] with z hz hz'
    have h4 : φ (f z) = Φ (c (f z)) := by rw [hΦ, c.left_inv hz]
    rw [h4, Φ.left_inv hz', c.left_inv hz]
  refine ContMDiffAt.congr_of_eventuallyEq ?_ h1.symm
  have h2 : φ (f x) = Φ (c (f x)) := by rw [hΦ, c.left_inv hxc]
  have h3 : ContMDiffAt 𝓘(ℝ, Fin (finrank ℝ (TangentSpace (𝓡 n) (f x))) → ℝ)
      𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ Φ.symm (φ (f x)) :=
    (hΦs.contDiffAt (Φ.open_target.mem_nhds (h2 ▸ Φ.map_source hΦ0))).contMDiffAt
  have h4 : Φ.symm (φ (f x)) = c (f x) := by rw [h2, Φ.left_inv hΦ0]
  have h5 : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡 n) ∞ c.symm (Φ.symm (φ (f x))) :=
    h4 ▸ hc.contMDiffOn_symm.contMDiffAt (c.open_target.mem_nhds hy₀)
  exact h5.comp x (h3.comp x hφf)

/-- The derivative of an isometry does not increase the norms. -/
private theorem norm_mfderiv_le (f : M ≃ᵢ M') (x : M) (v : TangentSpace (𝓡 n) x) :
    ‖mfderiv (𝓡 n) (𝓡 n) f x v‖ ≤ ‖v‖ := by
  set w := mfderiv (𝓡 n) (𝓡 n) f x v with hw
  rcases eq_or_ne w 0 with h0 | h0
  · rw [h0, norm_zero]
    exact norm_nonneg v
  have h1 : ‖‖w‖⁻¹ • w‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 h0)]
  obtain ⟨q, -, -, ⟨U, hU, hxU, hq⟩, hg⟩ := exists_gradAt_dist_eq_neg (f x) h1 one_pos
  have h2 : MDifferentiableAt (𝓡 n) 𝓘(ℝ, ℝ) (fun z => -dist z q) (f x) :=
    ((hq.contMDiffAt (hU.mem_nhds hxU)).mdifferentiableAt (by simp)).neg
  have h3 := ((contMDiff_riemannian (n := n) f x).mdifferentiableAt (by simp)).hasMFDerivAt
  have h4 : mvfderiv (𝓡 n) (fun z => -dist (f z) q) x v = ‖w‖ := by
    have h5 := (h2.hasMFDerivAt.comp x h3).mfderiv
    have h6 : mvfderiv (𝓡 n) (fun z => -dist z q) (f x) w = ‖w‖ := by
      rw [← inner_gradAt, hg, real_inner_smul_left, real_inner_self_eq_norm_sq, sq,
        inv_mul_cancel_left₀ (norm_ne_zero_iff.2 h0)]
    rw [← h6]
    exact congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ => L v) h5
  have h5 : LipschitzWith 1 fun z : M => -dist (f z) q := by
    have h7 := (LipschitzWith.dist_left q).neg.comp f.isometry.lipschitzWith
    rwa [mul_one] at h7
  have h6 := h5.norm_mvfderiv_le (I := 𝓡 n) x
  rw [← h4]
  refine (le_abs_self _).trans ?_
  have h7 := ContinuousLinearMap.le_opNorm (mvfderiv (𝓡 n) (fun z => -dist (f z) q) x) v
  exact h7.trans (mul_le_of_le_one_left (norm_nonneg v) (by simpa using h6))

/-- **The derivative of an isometry is an isometry** of the tangent spaces. -/
theorem inner_mfderiv (f : M ≃ᵢ M') (x : M) (u v : TangentSpace (𝓡 n) x) :
    (inner ℝ (mfderiv (𝓡 n) (𝓡 n) f x u) (mfderiv (𝓡 n) (𝓡 n) f x v) : ℝ) = inner ℝ u v := by
  have h1 : ∀ v, ‖mfderiv (𝓡 n) (𝓡 n) f x v‖ = ‖v‖ := fun v => by
    refine le_antisymm (norm_mfderiv_le f x v) ?_
    have h2 := norm_mfderiv_le f.symm (f x) (mfderiv (𝓡 n) (𝓡 n) f x v)
    have h3 := ((contMDiff_riemannian (n := n) f.symm (f x)).mdifferentiableAt
      (by simp)).hasMFDerivAt.comp x
        ((contMDiff_riemannian (n := n) f x).mdifferentiableAt (by simp)).hasMFDerivAt
    have h4 : (f.symm ∘ f : M → M) = id := funext f.symm_apply_apply
    rw [h4] at h3
    have h5 : (show EuclideanSpace ℝ (Fin n) from mfderiv (𝓡 n) (𝓡 n) f.symm (f x)
        (mfderiv (𝓡 n) (𝓡 n) f x v)) = (show EuclideanSpace ℝ (Fin n) from v) :=
      congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) => L v)
        (hasMFDerivAt_unique h3 (hasMFDerivAt_id x))
    have h6 : ∀ (z : M) (_ : z = x) (a : EuclideanSpace ℝ (Fin n)),
        ‖(show TangentSpace (𝓡 n) z from a)‖ = ‖(show TangentSpace (𝓡 n) x from a)‖ := by
      rintro _ rfl a
      rfl
    refine Eq.trans_le ?_ h2
    refine Eq.trans ?_ (h6 _ (f.symm_apply_apply x) _).symm
    exact congrArg (fun a : EuclideanSpace ℝ (Fin n) => ‖(show TangentSpace (𝓡 n) x from a)‖)
      h5.symm
  let L : TangentSpace (𝓡 n) x →ₗᵢ[ℝ] TangentSpace (𝓡 n) (f x) :=
    ⟨(mfderiv (𝓡 n) (𝓡 n) f x).toLinearMap, h1⟩
  exact L.inner_map_map u v

end IsometryEquiv

end
