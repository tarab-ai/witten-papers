/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Manifold.Complete.Cutoff
import Geomlib.Manifold.Riemannian.GeodesicUnique
import Geomlib.Manifold.Riemannian.NormalBall

/-!
# Minimal geodesics: the theorem of Hopf and Rinow

## Main statements

* `HasIntermediatePoints.exists_dist_eq`: in a proper length space there is a point at every
  distance between two points.
* `velocity_eq_smul_gradAt`, `velocity_eq_gradAt`: a curve of speed `≤ c` along which a function
  with gradient of length `≤ 1` grows with speed `c` has `c` times the gradient as velocity.
* `IsGeodesic.eq_comp_const_add`: two geodesics with the same point and velocity at two times are
  the same up to a translation of the time.
* `IsExpAt.exists_norm_eq_dist`: on a complete Riemannian manifold every point is reached from `p`
  by a geodesic of minimal length.

## References

* M. P. do Carmo, *Riemannian Geometry*, Chapter 7. The step at the end of the minimal geodesic
  uses here the gradient of the distance to a point that lies a little before, in place of the
  corner of a broken geodesic.
-/

open Set Filter Module Bundle Metric MetricMeasure
open scoped Manifold Topology ContDiff ENNReal NNReal

noncomputable section

/-- In a proper length space there is a point at every distance between two points. -/
theorem HasIntermediatePoints.exists_dist_eq {X : Type*} [MetricSpace X] [ProperSpace X]
    (h : HasIntermediatePoints X) {x y : X} {a : ℝ} (h0 : 0 ≤ a) (ha : a ≤ dist x y) :
    ∃ z, dist x z = a ∧ dist z y = dist x y - a := by
  -- the point where `max (d(x, z) - a) (d(z, y) - (d(x, y) - a))` is minimal
  have hc : Continuous fun z => max (dist x z - a) (dist z y - (dist x y - a)) := by fun_prop
  obtain ⟨z, -, hz⟩ := (isCompact_closedBall x (a + 1)).exists_isMinOn
    ⟨x, mem_closedBall_self (by linarith)⟩ hc.continuousOn
  have key : max (dist x z - a) (dist z y - (dist x y - a)) ≤ 0 := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have hε' : 0 < min ε 1 := lt_min hε one_pos
    have h1 : edist x y < ENNReal.ofReal (a + min ε 1) +
        ENNReal.ofReal (dist x y - a + min ε 1) := by
      rw [← ENNReal.ofReal_add (by linarith) (by linarith), edist_dist]
      exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith)
    obtain ⟨u, hu1, hu2⟩ := h h1
    rw [edist_dist, ENNReal.ofReal_le_ofReal_iff (by linarith)] at hu1 hu2
    have h2 : u ∈ closedBall x (a + 1) := by
      rw [mem_closedBall, dist_comm]
      linarith [min_le_right ε 1]
    have h3 : max (dist x z - a) (dist z y - (dist x y - a)) ≤
        max (dist x u - a) (dist u y - (dist x y - a)) := hz h2
    refine h3.trans (max_le ?_ ?_) <;> linarith [min_le_left ε 1]
  have h1 := (le_max_left _ _).trans key
  have h2 := (le_max_right _ _).trans key
  have h3 := dist_triangle x z y
  exact ⟨z, by linarith, by linarith⟩

variable {n : ℕ} {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [RiemannianBundle fun x : M => TangentSpace (𝓡 n) x]
  [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    fun x : M => TangentSpace (𝓡 n) x]
  {p : M} {e : TangentSpace (𝓡 n) p → M}

omit [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    fun x : M => TangentSpace (𝓡 n) x] in
/-- A curve of speed `≤ c` along which a function with gradient of length `≤ 1` grows with speed
`c` has the velocity `c ∇ψ`. -/
theorem velocity_eq_smul_gradAt {γ : ℝ → M} {t c : ℝ}
    (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 n) γ t)
    {ψ : M → ℝ} (hψ : MDifferentiableAt (𝓡 n) 𝓘(ℝ, ℝ) ψ (γ t))
    (h1 : ‖mvfderiv (𝓡 n) ψ (γ t)‖ ≤ 1) (hs : ‖velocity (𝓡 n) γ t‖ ≤ c) {s : Set ℝ}
    (hu : UniqueDiffWithinAt ℝ s t) (h : HasDerivWithinAt (fun r => ψ (γ r)) c s t) :
    velocity (𝓡 n) γ t = c • gradAt (𝓡 n) ψ (γ t) := by
  have hc : 0 ≤ c := (norm_nonneg _).trans hs
  have h2 := hu.eq_deriv s h (hasDerivAt_comp_velocity hψ hγ).hasDerivWithinAt
  rw [← inner_gradAt] at h2
  rw [← norm_gradAt] at h1
  generalize gradAt (𝓡 n) ψ (γ t) = g at h1 h2
  generalize velocity (𝓡 n) γ t = v at hs h2
  rw [← sub_eq_zero, ← norm_eq_zero, ← sq_eq_zero_iff]
  refine le_antisymm ?_ (sq_nonneg _)
  rw [norm_sub_sq_real, inner_smul_right, real_inner_comm, ← h2, norm_smul,
    Real.norm_of_nonneg hc]
  have h3 : ‖v‖ ^ 2 ≤ c ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hs 2
  have h4 : (c * ‖g‖) ^ 2 ≤ c ^ 2 :=
    pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_right hc h1) 2
  nlinarith

omit [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    fun x : M => TangentSpace (𝓡 n) x] in
/-- A curve of speed `≤ 1` along which a function with gradient of length `≤ 1` grows with speed `1`
has the gradient as velocity. -/
theorem velocity_eq_gradAt {γ : ℝ → M} {t : ℝ} (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 n) γ t)
    {ψ : M → ℝ} (hψ : MDifferentiableAt (𝓡 n) 𝓘(ℝ, ℝ) ψ (γ t))
    (h1 : ‖mvfderiv (𝓡 n) ψ (γ t)‖ ≤ 1) (hs : ‖velocity (𝓡 n) γ t‖ ≤ 1) {s : Set ℝ}
    (hu : UniqueDiffWithinAt ℝ s t) (h : HasDerivWithinAt (fun r => ψ (γ r)) 1 s t) :
    velocity (𝓡 n) γ t = gradAt (𝓡 n) ψ (γ t) := by
  simpa using velocity_eq_smul_gradAt hγ hψ h1 hs hu h

/-- **Two geodesics with the same point and the same velocity**, `γ₁` at the time `a` and `γ₂` at
the time `b`, are the same up to a translation of the time. -/
theorem IsGeodesic.eq_comp_const_add {γ₁ γ₂ : ℝ → M} (h₁ : IsGeodesic (𝓡 n) γ₁)
    (h₂ : IsGeodesic (𝓡 n) γ₂) {a b : ℝ} (hp : γ₁ a = γ₂ b)
    (hv : (show EuclideanSpace ℝ (Fin n) from velocity (𝓡 n) γ₁ a) =
      (show EuclideanSpace ℝ (Fin n) from velocity (𝓡 n) γ₂ b)) (t : ℝ) :
    γ₁ (a + t) = γ₂ (b + t) := by
  have h3 : ∀ {γ : ℝ → M}, IsGeodesic (𝓡 n) γ → ∀ a : ℝ,
      (show EuclideanSpace ℝ (Fin n) from velocity (𝓡 n) (fun r => γ (1 * r + a)) 0) =
        (show EuclideanSpace ℝ (Fin n) from velocity (𝓡 n) γ a) := fun {γ} hγ a => by
    have h4 := velocity_comp_affine (n := n) (γ := γ) (a := 1) (b := a) (t := 0)
      (hγ.1.mdifferentiableAt (by simp))
    rw [one_smul] at h4
    have h5 : ∀ {r s : ℝ}, r = s → (show EuclideanSpace ℝ (Fin n) from velocity (𝓡 n) γ r) =
        (show EuclideanSpace ℝ (Fin n) from velocity (𝓡 n) γ s) := by
      rintro r _ rfl
      rfl
    exact Eq.trans h4 (h5 (by ring))
  have h6 := congrFun ((h₁.comp_affine 1 a).eq_of_velocity_eq (h₂.comp_affine 1 b)
    (by simpa using hp) ((h3 h₁ a).trans (hv.trans (h3 h₂ b).symm))) t
  simpa [add_comm] using h6

variable [IsRiemannianManifold (𝓡 n) M]

variable (n M) in
include n in
omit [IsManifold (𝓡 n) ∞ M] [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    fun x : M => TangentSpace (𝓡 n) x] in
/-- A complete Riemannian manifold is a proper space. -/
private theorem properSpace' [CompleteSpace M] : ProperSpace M :=
  have := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin n)) M
  (IsRiemannianManifold.hasIntermediatePoints (𝓡 n) M).properSpace

/-- The derivative of the distance to a point has norm at most `1`. -/
private theorem norm_mvfderiv_dist_le' (q x : M) : ‖mvfderiv (𝓡 n) (fun y => dist y q) x‖ ≤ 1 :=
  norm_mvfderiv_dist_le (I := 𝓡 n) q x

/-- A geodesic of speed `1` along which the distance to a point `q` grows with speed `1`: its
velocity is the gradient of this distance. -/
private theorem velocity_eq_gradAt_dist {γ : ℝ → M} {t : ℝ} (hγ : IsGeodesic (𝓡 n) γ) {q : M}
    (hq : MDifferentiableAt (𝓡 n) 𝓘(ℝ, ℝ) (fun y => dist y q) (γ t))
    (hs : ‖velocity (𝓡 n) γ t‖ ≤ 1) {s : Set ℝ} (hts : t ∈ s) (hu : UniqueDiffWithinAt ℝ s t)
    {c : ℝ} (h : ∀ r ∈ s, dist (γ r) q = r - c) :
    velocity (𝓡 n) γ t = gradAt (𝓡 n) (fun y => dist y q) (γ t) := by
  refine velocity_eq_gradAt (hγ.1.mdifferentiableAt (by simp)) hq (norm_mvfderiv_dist_le' q _) hs
    hu ?_
  exact ((hasDerivAt_id t).sub_const c).hasDerivWithinAt.congr h (h t hts)

variable [CompleteSpace M]

/-- **A minimal geodesic can be continued towards a point.** If `d(p, y) = d` and `t ↦ e(t v)` has
at the time `t₀` the distance `d - t₀` to `y`, then the same holds for a short time after `t₀`. -/
private theorem IsExpAt.exists_continue (he : IsExpAt (𝓡 n) p e) {y : M}
    {v : TangentSpace (𝓡 n) p} (hv : ‖v‖ = 1) {t₀ : ℝ} (h0 : 0 < t₀) (h1 : t₀ < dist p y)
    (h : dist (e (t₀ • v)) y = dist p y - t₀) :
    ∃ δ > 0, ∀ τ ∈ Icc 0 δ, dist (e ((t₀ + τ) • v)) y = dist p y - (t₀ + τ) := by
  have := properSpace' n M
  set d := dist p y with hd
  set x := e (t₀ • v) with hx
  -- the distance from `p` along the first geodesic
  have hpt : ∀ t ∈ Icc 0 t₀, dist p (e (t • v)) = t := fun t ht => by
    have h2 := he.dist_le_norm (t • v)
    rw [norm_smul, hv, mul_one, Real.norm_of_nonneg ht.1] at h2
    have h3 := he.dist_le v ht.2
    rw [hv, mul_one, ← hx] at h3
    have h4 := dist_triangle4 p (e (t • v)) x y
    linarith
  obtain ⟨r, hr, hball⟩ := exists_normal_ball (n := n) x
  -- a point at a small distance from `x` in the direction of `y`
  have hδ : 0 < min (r / 2) (d - t₀) := lt_min (by linarith) (by linarith)
  set δ := min (r / 2) (d - t₀) with hδd
  have hδr : δ < r := (min_le_left _ _).trans_lt (by linarith)
  have hδd' : δ ≤ d - t₀ := min_le_right _ _
  obtain ⟨m, hm1, hm2⟩ := (IsRiemannianManifold.hasIntermediatePoints (𝓡 n) M).exists_dist_eq
    (x := x) (y := y) hδ.le (by rw [h]; exact hδd')
  rw [h] at hm2
  obtain ⟨f, hf⟩ := exists_isExpAt (n := n) x
  obtain ⟨w, hwm, hw⟩ := (hball x (mem_ball_self hr)).2 f hf m (by
    rw [mem_ball, dist_comm, hm1]
    exact hδr)
  rw [hm1] at hw
  set u := δ⁻¹ • w with hu
  have hu1 : ‖u‖ = 1 := by
    rw [hu, norm_smul, hw, norm_inv, Real.norm_of_nonneg hδ.le, inv_mul_cancel₀ hδ.ne']
  have hum : f (δ • u) = m := by rw [hu, smul_inv_smul₀ hδ.ne', hwm]
  -- the distance to `q`, a point a little before `x`
  have hs : 0 < min (r / 2) t₀ := lt_min (by linarith) h0
  set s := min (r / 2) t₀ with hsd
  have hsr : s < r := (min_le_left _ _).trans_lt (by linarith)
  have hst : s ≤ t₀ := min_le_right _ _
  set q := e ((t₀ - s) • v) with hq
  have hpq : dist p q = t₀ - s := hpt _ ⟨by linarith, by linarith⟩
  have hγq : ∀ t ∈ Icc (t₀ - s) t₀, dist (e (t • v)) q = t - (t₀ - s) := fun t ht => by
    have h2 := he.dist_le v ht.1
    rw [hv, mul_one, ← hq, dist_comm] at h2
    have h3 := dist_triangle p q (e (t • v))
    rw [hpq, hpt t ⟨by linarith [ht.1], ht.2⟩, dist_comm q] at h3
    linarith
  have hxq : dist x q = s := by
    rw [hx, hγq t₀ ⟨by linarith, le_rfl⟩]
    ring
  have hσq : ∀ τ ∈ Icc 0 δ, dist (f (τ • u)) q = τ - (-s) := fun τ hτ => by
    have h2 := hf.dist_le u hτ.1
    rw [zero_smul, hf.map_zero, hu1, mul_one, dist_comm] at h2
    have h3 := hf.dist_le u hτ.2
    rw [hu1, mul_one, hum] at h3
    have h4 := dist_triangle (f (τ • u)) x q
    have h5 := dist_triangle4 p q (f (τ • u)) m
    have h6 := dist_triangle p m y
    rw [dist_comm q] at h5
    linarith
  have hqd : MDifferentiableAt (𝓡 n) 𝓘(ℝ, ℝ) (fun y => dist y q) x := by
    have h2 : q ∈ ball x r := by
      rw [mem_ball, dist_comm, hxq]
      exact hsr
    have h3 : x ∈ ball x r \ {q} := ⟨mem_ball_self hr, fun h4 => by
      rw [mem_singleton_iff] at h4
      rw [← h4, dist_self] at hxq
      exact hs.ne hxq⟩
    exact ((hball q h2).1.contMDiffAt
      ((isOpen_ball.sdiff isClosed_singleton).mem_nhds h3)).mdifferentiableAt (by simp)
  -- both geodesics have the gradient of this distance as velocity at `x`
  have hv1 : velocity (𝓡 n) (fun t : ℝ => e (t • v)) t₀ =
      gradAt (𝓡 n) (fun y => dist y q) x :=
    velocity_eq_gradAt_dist (he.isGeodesic v) hqd ((he.norm_velocity v t₀).trans hv).le
      (right_mem_Icc.2 (by linarith)) (uniqueDiffOn_Icc (by linarith) t₀
        (right_mem_Icc.2 (by linarith))) hγq
  have hf0 : f ((0 : ℝ) • u) = x := by rw [zero_smul, hf.map_zero]
  have hv2 : velocity (𝓡 n) (fun t : ℝ => f (t • u)) 0 =
      gradAt (𝓡 n) (fun y => dist y q) (f ((0 : ℝ) • u)) :=
    velocity_eq_gradAt_dist (hf.isGeodesic u) (by rw [hf0]; exact hqd)
      ((hf.norm_velocity u 0).trans hu1).le (left_mem_Icc.2 hδ.le)
      (uniqueDiffOn_Icc hδ 0 (left_mem_Icc.2 hδ.le)) hσq
  have h7 : ∀ {a b : M}, a = b →
      (show EuclideanSpace ℝ (Fin n) from gradAt (𝓡 n) (fun y => dist y q) a) =
        (show EuclideanSpace ℝ (Fin n) from gradAt (𝓡 n) (fun y => dist y q) b) := by
    rintro a _ rfl
    rfl
  have key := (he.isGeodesic v).eq_comp_const_add (hf.isGeodesic u) (a := t₀) (b := 0) hf0.symm
    (Eq.trans hv1 ((h7 hf0.symm).trans (Eq.symm hv2)))
  refine ⟨δ, hδ, fun τ hτ => ?_⟩
  have h8 : e ((t₀ + τ) • v) = f (τ • u) := by simpa using key τ
  have h3 := hf.dist_le u hτ.2
  rw [hu1, mul_one, hum, ← h8] at h3
  have h4 := dist_triangle (e ((t₀ + τ) • v)) m y
  have h5 := he.dist_le_norm ((t₀ + τ) • v)
  rw [norm_smul, hv, mul_one, Real.norm_of_nonneg (by linarith [hτ.1])] at h5
  have h6 := dist_triangle p (e ((t₀ + τ) • v)) y
  linarith

/-- **Hopf and Rinow**: every point is reached by a geodesic from `p` of minimal length. -/
theorem IsExpAt.exists_norm_eq_dist (he : IsExpAt (𝓡 n) p e) (y : M) :
    ∃ w : TangentSpace (𝓡 n) p, e w = y ∧ ‖w‖ = dist p y := by
  have := properSpace' n M
  rcases eq_or_ne p y with rfl | hpy
  · exact ⟨0, he.map_zero, by simp⟩
  have hd : 0 < dist p y := dist_pos.2 hpy
  -- the first direction
  obtain ⟨r, hr, hball⟩ := exists_normal_ball (n := n) p
  have hδ : 0 < min (r / 2) (dist p y) := lt_min (by linarith) hd
  set δ := min (r / 2) (dist p y) with hδd
  obtain ⟨m, hm1, hm2⟩ := (IsRiemannianManifold.hasIntermediatePoints (𝓡 n) M).exists_dist_eq
    (x := p) (y := y) hδ.le (min_le_right _ _)
  obtain ⟨w, hwm, hw⟩ := (hball p (mem_ball_self hr)).2 e he m (by
    rw [mem_ball, dist_comm, hm1]
    exact (min_le_left _ _).trans_lt (by linarith))
  rw [hm1] at hw
  have hv1 : ‖δ⁻¹ • w‖ = 1 := by
    rw [norm_smul, hw, norm_inv, Real.norm_of_nonneg hδ.le, inv_mul_cancel₀ hδ.ne']
  -- the times with `d(e(t v), y) = d(p, y) - t`
  have hc : Continuous fun t : ℝ => e (t • δ⁻¹ • w) :=
    he.contMDiff.continuous.comp (by fun_prop)
  have key : Icc δ (dist p y) ⊆ {t | dist (e (t • δ⁻¹ • w)) y = dist p y - t} := by
    refine IsClosed.Icc_subset_of_forall_mem_nhdsWithin ?_ ?_ fun t ht => ?_
    · exact (isClosed_eq (hc.dist continuous_const) (by fun_prop)).inter isClosed_Icc
    · change dist (e (δ • δ⁻¹ • w)) y = _
      rw [smul_inv_smul₀ hδ.ne', hwm, hm2]
    · obtain ⟨η, hη, h⟩ := he.exists_continue hv1 (hδ.trans_le ht.2.1) ht.2.2 ht.1
      filter_upwards [Ioo_mem_nhdsGT (show t < t + η by linarith)] with s hs
      have h2 := h (s - t) ⟨by linarith [hs.1], by linarith [hs.2]⟩
      rwa [add_sub_cancel] at h2
  have h1 : dist (e (dist p y • δ⁻¹ • w)) y = dist p y - dist p y :=
    key (right_mem_Icc.2 (min_le_right _ _))
  rw [sub_self, dist_eq_zero] at h1
  exact ⟨_, h1, by rw [norm_smul, hv1, mul_one, Real.norm_of_nonneg dist_nonneg]⟩

end
