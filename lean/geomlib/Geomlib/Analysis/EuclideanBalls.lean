/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Analysis.LengthSpace
import Geomlib.Manifold.Riemannian.HausdorffVolume
import Geomlib.Spectral.LimitSpaces

/-!
# Compact spaces whose small balls are Euclidean

Let `X` be a compact length space of dimension `n ≥ 2` in which all balls of radius `R / 2` are
isometric to Euclidean balls and all balls of radius `R` have the volume `ω Rⁿ`. Then the volume of
`X` is not `ω Rⁿ`: no ball of radius `R` fills `X` up to a null set. For `n = 1` the circle of
length `2R` is a counterexample.

For the proof suppose that the ball of radius `R` round `p` is dense. The function `f = d(p, ·)` is
near every point with `f < R` the distance to a point `c` of the Euclidean chart, and `c` does not
change inside the ball of radius `R` round `c`. A point `q` with `f q = R` exists. In the chart at
`q` the set `{f < R}` is a disjoint union of balls of radius `R`, whose centres have at least the
distance `R` from `0`. It is dense near `0`, so one centre `c` has the distance `R` from `0`, and
points orthogonal to `c` give a centre different from `c` and `-c`. The balls round two such centres
meet, a contradiction.

## Main statements

* `exists_dist_eq_of_isometric_ball`: the distance to a point, seen by an isometric map of a ball.
* `vol_univ_ne_of_isEuclideanBall`: the theorem.
-/

open MeasureTheory Set Filter Metric Module MetricMeasure
open scoped ENNReal NNReal Topology

section euclidean

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Two points with the same distances to the points of a nonempty open set are equal. -/
theorem eq_of_eventually_dist_eq {c c' z : V} (h : ∀ᶠ w in 𝓝 z, dist w c = dist w c') : c = c' := by
  by_contra hne
  have h0 : 0 < ‖c' - c‖ := norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm hne))
  have h1 : Tendsto (fun t : ℝ => z + t • (c' - c)) (𝓝[>] 0) (𝓝 z) := by
    have h2 : Continuous fun t : ℝ => z + t • (c' - c) := by fun_prop
    simpa using (h2.tendsto 0).mono_left nhdsWithin_le_nhds
  obtain ⟨t, ht, ht0⟩ := ((h1.eventually h).and self_mem_nhdsWithin).exists
  have h3 := h.self_of_nhds
  have ht0' : 0 < t := ht0
  have key : ∀ d : V, dist (z + t • (c' - c)) d ^ 2 =
      dist z d ^ 2 + 2 * t * inner ℝ (z - d) (c' - c) + t ^ 2 * ‖c' - c‖ ^ 2 := fun d => by
    rw [dist_eq_norm, dist_eq_norm, add_sub_right_comm, norm_add_sq_real, inner_smul_right,
      norm_smul, Real.norm_of_nonneg ht0'.le]
    ring
  have h4 := key c
  have h5 := key c'
  rw [ht, h3] at h4
  have h6 : inner ℝ (z - c) (c' - c) - inner ℝ (z - c') (c' - c) = ‖c' - c‖ ^ 2 := by
    rw [← inner_sub_left, sub_sub_sub_cancel_left, real_inner_self_eq_norm_sq]
  have h7 : 2 * t * ‖c' - c‖ ^ 2 = 0 := by
    rw [← h6]
    linarith
  exact (by positivity : 2 * t * ‖c' - c‖ ^ 2 ≠ 0) h7

variable [FiniteDimensional ℝ V]

/-- **The distance to a point, seen by an isometric map of a ball**: if `ψ` preserves the distances
on a ball of the Euclidean space `V`, then `z ↦ d(ψ z, a)` is on this ball the distance to a point
of `V`. -/
theorem exists_dist_eq_of_isometric_ball {ψ : V → V} {z₀ : V} {δ : ℝ} (hδ : 0 < δ)
    (h : ∀ z ∈ ball z₀ δ, ∀ w ∈ ball z₀ δ, dist (ψ z) (ψ w) = dist z w) (a : V) :
    ∃ c, ∀ z ∈ ball z₀ δ, dist (ψ z) a = dist z c := by
  have h0 : z₀ ∈ ball z₀ δ := mem_ball_self hδ
  -- `ψ` preserves the inner products of the differences
  have h1 : ∀ z ∈ ball z₀ δ, ∀ w ∈ ball z₀ δ,
      inner ℝ (ψ z - ψ z₀) (ψ w - ψ z₀) = inner ℝ (z - z₀) (w - z₀) := by
    intro z hz w hw
    rw [real_inner_eq_norm_mul_self_add_norm_mul_self_sub_norm_sub_mul_self_div_two,
      real_inner_eq_norm_mul_self_add_norm_mul_self_sub_norm_sub_mul_self_div_two,
      sub_sub_sub_cancel_right, sub_sub_sub_cancel_right, ← dist_eq_norm, ← dist_eq_norm,
      ← dist_eq_norm, ← dist_eq_norm, ← dist_eq_norm, ← dist_eq_norm, h z hz z₀ h0, h w hw z₀ h0,
      h z hz w hw]
  let b := stdOrthonormalBasis ℝ V
  have h2 : (0 : ℝ) < δ / 2 := half_pos hδ
  let p : Fin (finrank ℝ V) → V := fun i => z₀ + (δ / 2) • b i
  have hp : ∀ i, p i ∈ ball z₀ δ := fun i => by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, b.norm_eq_one, mul_one,
      Real.norm_of_nonneg h2.le]
    linarith
  have hpz : ∀ i, p i - z₀ = (δ / 2) • b i := fun i => add_sub_cancel_left _ _
  -- the image of the basis
  let v : Fin (finrank ℝ V) → V := fun i => (δ / 2)⁻¹ • (ψ (p i) - ψ z₀)
  have hv : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]
    intro i j
    rw [inner_smul_left, inner_smul_right, h1 _ (hp i) _ (hp j), hpz, hpz, inner_smul_left,
      inner_smul_right, orthonormal_iff_ite.1 b.orthonormal i j]
    simp only [conj_trivial]
    field_simp
  let b' : OrthonormalBasis (Fin (finrank ℝ V)) ℝ V :=
    OrthonormalBasis.mk hv (hv.linearIndependent.span_eq_top_of_card_eq_finrank' (by simp)).ge
  have hb' : ∀ i, b' i = v i := fun i => by simp [b']
  let L : V ≃ₗᵢ[ℝ] V := b.equiv b' (Equiv.refl _)
  have hL : ∀ z ∈ ball z₀ δ, ψ z - ψ z₀ = L (z - z₀) := by
    intro z hz
    refine InnerProductSpace.ext_inner_left_basis (𝕜 := ℝ) b'.toBasis fun i => ?_
    have h3 : L (b i) = b' i := by simp [L]
    rw [b'.coe_toBasis, ← h3, L.inner_map_map, h3, hb', inner_smul_left, h1 _ (hp i) z hz, hpz,
      inner_smul_left]
    simp only [conj_trivial]
    field_simp
  refine ⟨z₀ + L.symm (a - ψ z₀), fun z hz => ?_⟩
  have h3 : ψ z - a = L (z - (z₀ + L.symm (a - ψ z₀))) := by
    rw [← sub_sub, map_sub, ← hL z hz, L.apply_symm_apply, sub_sub_sub_cancel_right]
  rw [dist_eq_norm, dist_eq_norm, h3, L.norm_map]

end euclidean

/-! ### Spaces with Euclidean balls -/

section space

variable {n : ℕ} {X : Type*} [MetricSpace X] {R : ℝ}

/-- The data of the proof: the space, a point `p` whose ball of radius `R` is dense, and isometric
charts on the balls of radius `R / 2`. -/
private structure Setting (n : ℕ) (X : Type*) [MetricSpace X] (R : ℝ) (p : X)
    (φ : X → EuclideanSpace ℝ (Fin n) → X) : Prop where
  pos : 0 < R
  hasIntermediatePoints : HasIntermediatePoints X
  map_zero : ∀ q, φ q 0 = q
  image_ball : ∀ q, φ q '' ball 0 (R / 2) = ball q (R / 2)
  dist_eq : ∀ q, ∀ x ∈ ball 0 (R / 2), ∀ y ∈ ball 0 (R / 2), dist (φ q x) (φ q y) = dist x y
  dense : Dense (ball p R)

namespace Setting

variable {p q : X} {φ : X → EuclideanSpace ℝ (Fin n) → X} (S : Setting n X R p φ)

include S

theorem continuousAt {z : EuclideanSpace ℝ (Fin n)} (hz : z ∈ ball 0 (R / 2)) :
    ContinuousAt (φ q) z := by
  have h1 : LipschitzOnWith 1 (φ q) (ball 0 (R / 2)) :=
    LipschitzOnWith.of_dist_le_mul fun x hx y hy => by
      rw [S.dist_eq q x hx y hy, NNReal.coe_one, one_mul]
  exact h1.continuousOn.continuousAt (isOpen_ball.mem_nhds hz)

/-- Near a point with distance less than `R` from `p`, the distance from `p` is in a chart the
distance from a point of the Euclidean space. -/
theorem exists_center {z₀ : EuclideanSpace ℝ (Fin n)} (hz₀ : z₀ ∈ ball 0 (R / 2))
    (h : dist p (φ q z₀) < R) : ∃ c, ∀ᶠ z in 𝓝 z₀, dist p (φ q z) = dist z c := by
  -- a point `m` whose chart contains `p` and `φ q z₀`
  obtain ⟨m, hm1, hm2⟩ : ∃ m, dist p m < R / 2 ∧ dist m (φ q z₀) < R / 2 := by
    obtain ⟨s, hs, hsR⟩ := exists_between h
    have hs0 : 0 < s := dist_nonneg.trans_lt hs
    obtain ⟨m, h1, h2⟩ := S.hasIntermediatePoints (x := p) (y := φ q z₀)
      (a := ENNReal.ofReal (s / 2)) (b := ENNReal.ofReal (s / 2)) (by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves, edist_dist]
        exact (ENNReal.ofReal_lt_ofReal_iff hs0).2 hs)
    rw [edist_dist, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h1 h2
    exact ⟨m, h1.trans_lt (by linarith), h2.trans_lt (by linarith)⟩
  have hinv : ∀ y ∈ ball m (R / 2), ∃ w ∈ ball 0 (R / 2), φ m w = y := fun y hy => by
    rw [← S.image_ball m] at hy
    exact hy
  choose! ψ hψ hφψ using hinv
  have hp : p ∈ ball m (R / 2) := hm1
  have h1 : ∀ᶠ z in 𝓝 z₀, z ∈ ball 0 (R / 2) ∧ φ q z ∈ ball m (R / 2) :=
    (isOpen_ball.eventually_mem hz₀).and ((S.continuousAt hz₀).eventually
      (isOpen_ball.eventually_mem (by rw [mem_ball, dist_comm]; exact hm2)))
  obtain ⟨δ, hδ, h2⟩ := Metric.eventually_nhds_iff_ball.1 h1
  obtain ⟨c, hc⟩ := exists_dist_eq_of_isometric_ball (ψ := fun z => ψ (φ q z)) hδ
    (fun z hz w hw => by
      rw [← S.dist_eq m _ (hψ _ (h2 z hz).2) _ (hψ _ (h2 w hw).2), hφψ _ (h2 z hz).2,
        hφψ _ (h2 w hw).2, S.dist_eq q _ (h2 z hz).1 _ (h2 w hw).1]) (ψ p)
  refine ⟨c, Metric.eventually_nhds_iff_ball.2 ⟨δ, hδ, fun z hz => ?_⟩⟩
  rw [← hc z hz, ← S.dist_eq m _ (hψ _ (h2 z hz).2) _ (hψ _ hp), hφψ _ (h2 z hz).2, hφψ _ hp,
    dist_comm]

/-- The point `c` of `exists_center` is the same in the whole ball of radius `R` round `c`. -/
theorem dist_eq_of_mem_ball {c z₁ : EuclideanSpace ℝ (Fin n)} (hz₁ : z₁ ∈ ball 0 (R / 2))
    (hz₁c : z₁ ∈ ball c R) (h : ∀ᶠ z in 𝓝 z₁, dist p (φ q z) = dist z c)
    {z : EuclideanSpace ℝ (Fin n)} (hz : z ∈ ball 0 (R / 2)) (hzc : z ∈ ball c R) :
    ∀ᶠ w in 𝓝 z, dist p (φ q w) = dist w c := by
  let T : Set (EuclideanSpace ℝ (Fin n)) := {z | ∀ᶠ w in 𝓝 z, dist p (φ q w) = dist w c}
  have hT : IsOpen T := isOpen_iff_mem_nhds.2 fun x hx => eventually_eventually_nhds.2 hx
  have hW : IsPreconnected (ball (0 : EuclideanSpace ℝ (Fin n)) (R / 2) ∩ ball c R) :=
    ((convex_ball _ _).inter (convex_ball _ _)).isPreconnected
  refine hW.subset_of_closure_inter_subset hT ⟨z₁, ⟨hz₁, hz₁c⟩, h⟩ ?_ ⟨hz, hzc⟩
  rintro x ⟨hxT, hx, hxc⟩
  have h1 : dist p (φ q x) = dist x c := by
    have h2 : ContinuousAt (fun w => dist p (φ q w) - dist w c) x :=
      (continuousAt_const.dist (S.continuousAt hx)).sub (continuousAt_id.dist continuousAt_const)
    have h3 := mem_closure_iff_frequently.1 hxT
    by_contra hne
    refine h3 ((h2.eventually_ne (sub_ne_zero.2 hne)).mono fun w hw hwT => ?_)
    have hwT' : ∀ᶠ y in 𝓝 w, dist p (φ q y) = dist y c := hwT
    exact hw (sub_eq_zero.2 hwT'.self_of_nhds)
  obtain ⟨c', hc'⟩ := S.exists_center hx (h1.trans_lt hxc)
  -- both centres agree at points of `T` near `x`
  obtain ⟨w, hw1, hw2⟩ := ((mem_closure_iff_frequently.1 hxT).and_eventually
    (eventually_eventually_nhds.2 hc')).exists
  have hcc : c = c' := eq_of_eventually_dist_eq
    ((show ∀ᶠ y in 𝓝 w, _ from hw1).and hw2 |>.mono fun y hy => hy.1.symm.trans hy.2)
  change ∀ᶠ y in 𝓝 x, dist p (φ q y) = dist y c
  rw [hcc]
  exact hc'

/-- The points with distance less than `R` from `p` are dense in every chart. -/
theorem exists_mem_dist_lt {O : Set (EuclideanSpace ℝ (Fin n))} (hO : IsOpen O)
    (h : (O ∩ ball 0 (R / 2)).Nonempty) : ∃ z ∈ O ∩ ball 0 (R / 2), dist p (φ q z) < R := by
  obtain ⟨z₁, hz₁⟩ := h
  obtain ⟨δ, hδ, h1⟩ := Metric.isOpen_iff.1 (hO.inter isOpen_ball) z₁ hz₁
  have h2 : φ q z₁ ∈ ball q (R / 2) := by
    rw [← S.image_ball q]
    exact mem_image_of_mem _ hz₁.2
  obtain ⟨y, hy, hyp⟩ := S.dense.inter_open_nonempty (ball (φ q z₁) δ ∩ ball q (R / 2))
    (isOpen_ball.inter isOpen_ball) ⟨φ q z₁, mem_ball_self hδ, h2⟩
  obtain ⟨w, hw, rfl⟩ : y ∈ φ q '' ball 0 (R / 2) := by
    rw [S.image_ball q]
    exact hy.2
  have h3 : w ∈ ball z₁ δ := by
    rw [mem_ball, ← S.dist_eq q w hw z₁ hz₁.2]
    exact hy.1
  exact ⟨w, h1 h3, by rw [dist_comm]; exact hyp⟩

/-- For a chart round a point `q` with `d(p, q) = R` and points `z k → 0` with distance less than
`R` from `p` there is a centre `c` with `|c| = R` whose ball contains points `z k`. -/
theorem exists_center_of_tendsto (hq : dist p q = R) {z : ℕ → EuclideanSpace ℝ (Fin n)}
    (hz : ∀ k, z k ∈ ball 0 (R / 2)) (hzR : ∀ k, dist p (φ q (z k)) < R)
    (h0 : Tendsto z atTop (𝓝 0)) :
    ∃ c : EuclideanSpace ℝ (Fin n), ‖c‖ = R ∧ (∃ k, dist (z k) c < R) ∧
      ∀ w ∈ ball 0 (R / 2), w ∈ ball c R → ∀ᶠ y in 𝓝 w, dist p (φ q y) = dist y c := by
  have hR := S.pos
  choose c hc using fun k => S.exists_center (hz k) (hzR k)
  have hcz : ∀ k, dist (z k) (c k) = dist p (φ q (z k)) := fun k => (hc k).self_of_nhds.symm
  have hcb : ∀ k, z k ∈ ball (c k) R := fun k => by
    rw [mem_ball, hcz]
    exact hzR k
  have hball : ∀ k, ∀ w ∈ ball 0 (R / 2), w ∈ ball (c k) R →
      ∀ᶠ y in 𝓝 w, dist p (φ q y) = dist y (c k) := fun k w hw hwc =>
    S.dist_eq_of_mem_ball (hz k) (hcb k) (hc k) hw hwc
  -- a convergent subsequence of the centres
  have hbdd : ∀ k, c k ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) (2 * R) := fun k => by
    rw [mem_closedBall]
    have h1 := dist_triangle_left (c k) 0 (z k)
    have h2 : dist (z k) (c k) < R := hcb k
    have h3 : dist (z k) 0 < R / 2 := hz k
    linarith
  obtain ⟨a, -, σ, hσ, hlim⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n))
    (2 * R)).tendsto_subseq hbdd
  have hzσ : Tendsto (z ∘ σ) atTop (𝓝 0) := h0.comp hσ.tendsto_atTop
  have h00 : (0 : EuclideanSpace ℝ (Fin n)) ∈ ball 0 (R / 2) := mem_ball_self (half_pos hR)
  have ha : dist 0 a = R := by
    have h1 : Tendsto (fun k => dist (z (σ k)) (c (σ k))) atTop (𝓝 (dist 0 a)) := hzσ.dist hlim
    have h2 : Tendsto (fun k => dist p (φ q (z (σ k)))) atTop (𝓝 (dist p (φ q 0))) :=
      tendsto_const_nhds.dist ((S.continuousAt h00).tendsto.comp hzσ)
    simp only [hcz] at h1
    rw [tendsto_nhds_unique h1 h2, S.map_zero, hq]
  have ha' : ‖a‖ = R := by rw [← ha, dist_zero_left]
  -- the balls round the centres near `a` contain a common point
  obtain ⟨J, hJ⟩ := Filter.eventually_atTop.1 ((Metric.tendsto_nhds.1 hlim) (R / 4) (by linarith))
  let y : EuclideanSpace ℝ (Fin n) := (1 / 4 : ℝ) • a
  have hy : y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (R / 2) := by
    rw [mem_ball, dist_zero_right, norm_smul, ha', Real.norm_of_nonneg (by norm_num)]
    linarith
  have hya : dist y a = 3 / 4 * R := by
    have h1 : y - a = (-(3 / 4) : ℝ) • a := by
      simp only [y]
      module
    rw [dist_eq_norm, h1, norm_smul, ha', norm_neg, Real.norm_of_nonneg (by norm_num)]
  have hyc : ∀ k ≥ J, y ∈ ball (c (σ k)) R := fun k hk => by
    have h1 := dist_triangle_right y (c (σ k)) a
    have h2 : dist (c (σ k)) a < R / 4 := hJ k hk
    rw [mem_ball]
    linarith
  have hconst : ∀ k ≥ J, c (σ k) = c (σ J) := fun k hk =>
    eq_of_eventually_dist_eq (((hball _ y hy (hyc k hk)).and (hball _ y hy (hyc J le_rfl))).mono
      fun w hw => hw.1.symm.trans hw.2)
  have haJ : a = c (σ J) := tendsto_nhds_unique hlim
    (tendsto_const_nhds.congr' (Filter.eventually_atTop.2 ⟨J, fun k hk => (hconst k hk).symm⟩))
  refine ⟨a, ha', ⟨σ J, ?_⟩, ?_⟩
  · rw [haJ]
    exact hcb _
  · rw [haJ]
    exact hball _

/-- There is no point with distance `R` from `p` if the dimension is at least `2`. -/
theorem dist_ne (hn : 2 ≤ n) (q : X) : dist p q ≠ R := by
  intro hq
  have hR := S.pos
  -- in every open set near `0` there is a point with distance less than `R` from `p`
  have hseq : ∀ O : Set (EuclideanSpace ℝ (Fin n)), IsOpen O →
      (∀ ε : ℝ, 0 < ε → (O ∩ ball 0 ε).Nonempty) →
      ∃ c : EuclideanSpace ℝ (Fin n), ‖c‖ = R ∧ (∃ z ∈ O, dist z c < R) ∧
        ∀ w ∈ ball 0 (R / 2), w ∈ ball c R → ∀ᶠ y in 𝓝 w, dist p (φ q y) = dist y c := by
    intro O hO h
    have h1 : ∀ k : ℕ, ∃ z ∈ O ∩ ball 0 (1 / ((k : ℝ) + 1)) ∩ ball 0 (R / 2),
        dist p (φ q z) < R := fun k => by
      refine S.exists_mem_dist_lt (hO.inter isOpen_ball) ?_
      obtain ⟨x, hx1, hx2⟩ := h (min (1 / ((k : ℝ) + 1)) (R / 2)) (by positivity)
      exact ⟨x, ⟨hx1, ball_subset_ball (min_le_left _ _) hx2⟩,
        ball_subset_ball (min_le_right _ _) hx2⟩
    choose z hz hzR using h1
    have h2 : Tendsto z atTop (𝓝 0) := by
      refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg)
        (fun k => (hz k).1.2.le) tendsto_one_div_add_atTop_nhds_zero_nat)
    obtain ⟨c, hc1, ⟨k, hk⟩, hc2⟩ := S.exists_center_of_tendsto hq (fun k => (hz k).2) hzR h2
    exact ⟨c, hc1, ⟨z k, (hz k).1.1, hk⟩, hc2⟩
  obtain ⟨c, hc, -, hcb⟩ := hseq univ isOpen_univ fun ε hε => ⟨0, mem_univ _, mem_ball_self hε⟩
  -- a vector orthogonal to `c`
  obtain ⟨v, hv0, hv⟩ : ∃ v : EuclideanSpace ℝ (Fin n), v ≠ 0 ∧ inner ℝ c v = 0 := by
    have h1 : finrank ℝ (ℝ ∙ c) < finrank ℝ (EuclideanSpace ℝ (Fin n)) := by
      rw [finrank_euclideanSpace_fin]
      exact (finrank_span_le_card ({c} : Set (EuclideanSpace ℝ (Fin n)))).trans_lt (by
        simpa using (by omega : 1 < n))
    have h2 : (ℝ ∙ c)ᗮ ≠ ⊥ := fun h => by
      rw [Submodule.orthogonal_eq_bot_iff] at h
      rw [h, finrank_top] at h1
      exact lt_irrefl _ h1
    obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h2
    exact ⟨v, hv0, Submodule.mem_orthogonal_singleton_iff_inner_right.1 hv⟩
  obtain ⟨c', hc', ⟨z, hz, hzc⟩, hcb'⟩ := hseq ({z | R < dist z c} ∩ {z | R < dist z (-c)})
    ((isOpen_lt continuous_const (continuous_id.dist continuous_const)).inter
      (isOpen_lt continuous_const (continuous_id.dist continuous_const))) fun ε hε => by
      have hvn : 0 < ‖v‖ := norm_pos_iff.2 hv0
      have ht : 0 < ε / (2 * ‖v‖) := by positivity
      have h1 : ‖(ε / (2 * ‖v‖)) • v‖ = ε / 2 := by
        rw [norm_smul, Real.norm_of_nonneg ht.le]
        field_simp
      have h2 : ∀ d : EuclideanSpace ℝ (Fin n), ‖d‖ = R → inner ℝ d v = 0 →
          R < dist ((ε / (2 * ‖v‖)) • v) d := fun d hd hdv => by
        have h3 : dist ((ε / (2 * ‖v‖)) • v) d ^ 2 = (ε / 2) ^ 2 + R ^ 2 := by
          rw [dist_eq_norm, norm_sub_sq_real, real_inner_smul_left, real_inner_comm, hdv, h1, hd]
          ring
        refine lt_of_pow_lt_pow_left₀ 2 dist_nonneg ?_
        rw [h3]
        have : 0 < (ε / 2) ^ 2 := by positivity
        linarith
      refine ⟨(ε / (2 * ‖v‖)) • v, ⟨h2 c hc hv, h2 (-c) (by rw [norm_neg, hc])
        (by rw [inner_neg_left, hv, neg_zero])⟩, ?_⟩
      rw [mem_ball, dist_zero_right, h1]
      linarith
  have hne : c' ≠ c := fun h => (hz.1.trans (h ▸ hzc)).false
  have hne' : c + c' ≠ 0 := fun h => by
    rw [eq_neg_of_add_eq_zero_right h] at hzc
    exact (hzc.trans hz.2).false
  -- a common point of the balls round `c` and `c'`
  let y : EuclideanSpace ℝ (Fin n) := (1 / 8 : ℝ) • (c + c')
  have hs : 0 < ‖c + c'‖ := norm_pos_iff.2 hne'
  have hy : y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (R / 2) := by
    rw [mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (by norm_num)]
    have := norm_add_le c c'
    rw [hc, hc'] at this
    linarith
  have h3 : ‖c + c'‖ ^ 2 = 2 * R ^ 2 + 2 * inner ℝ c c' := by
    rw [norm_add_sq_real, hc, hc']
    ring
  have hyd : ∀ d : EuclideanSpace ℝ (Fin n), ‖d‖ = R →
      inner ℝ (c + c') d = R ^ 2 + inner ℝ c c' → y ∈ ball d R := fun d hd hid => by
    rw [mem_ball]
    refine lt_of_pow_lt_pow_left₀ 2 hR.le ?_
    rw [dist_eq_norm, norm_sub_sq_real, norm_smul, real_inner_smul_left, hd, hid,
      Real.norm_of_nonneg (by norm_num)]
    have : 0 < ‖c + c'‖ ^ 2 := by positivity
    nlinarith
  have hyc : y ∈ ball c R := hyd c hc (by
    rw [inner_add_left, real_inner_self_eq_norm_sq, hc, real_inner_comm])
  have hyc' : y ∈ ball c' R := hyd c' hc' (by
    rw [inner_add_left, real_inner_self_eq_norm_sq, hc', add_comm])
  exact hne (eq_of_eventually_dist_eq (((hcb' y hy hyc').and (hcb y hy hyc)).mono
    fun w hw => hw.1.symm.trans hw.2))

end Setting

/-- Balls that are Euclidean have a positive volume. -/
private theorem vol_ball_pos [MeasurableSpace X] [BorelSpace X] {q : X} {ρ : ℝ}
    (h : IsEuclideanBall n q ρ) {δ : ℝ} (hδ : 0 < δ) (hδρ : δ ≤ ρ) : 0 < vol n X (ball q δ) := by
  obtain ⟨φ, h0, -, hd⟩ := h
  have hsub := ball_subset_ball hδρ (x := (0 : EuclideanSpace ℝ (Fin n)))
  have hinj : InjOn φ (ball 0 δ) := fun x hx y hy hxy => by
    rw [← dist_eq_zero, ← hd x (hsub hx) y (hsub hy), hxy, dist_self]
  let ψ : X → EuclideanSpace ℝ (Fin n) := Function.invFunOn φ (ball 0 δ)
  have hψ : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) δ, ψ (φ x) = x :=
    fun x hx => hinj.leftInvOn_invFunOn hx
  have hL : LipschitzOnWith 1 ψ (φ '' ball 0 δ) := LipschitzOnWith.of_dist_le_mul (by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rw [hψ x hx, hψ y hy, hd x (hsub hx) y (hsub hy), NNReal.coe_one, one_mul])
  have h1 := hL.euclideanHausdorffMeasure_image_le n
  have h2 : ψ '' (φ '' ball 0 δ) = ball 0 δ := by
    rw [image_image]
    exact (image_congr hψ).trans (image_id' _)
  rw [h2, EuclideanSpace.euclideanHausdorffMeasure_eq_volume, ENNReal.coe_one, one_pow,
    one_mul] at h1
  have h3 : φ '' ball 0 δ ⊆ ball q δ := by
    rintro _ ⟨x, hx, rfl⟩
    rw [mem_ball, ← h0, hd x (hsub hx) 0 (mem_ball_self (hδ.trans_le hδρ))]
    exact hx
  exact ((measure_ball_pos volume _ hδ).trans_le h1).trans_le (measure_mono h3)

/-- **A compact length space whose balls of radius `R / 2` are Euclidean, and whose balls of radius
`R` have the volume `ω Rⁿ`, has a volume different from `ω Rⁿ`**, if `n ≥ 2`. -/
theorem vol_univ_ne_of_isEuclideanBall (hn : 2 ≤ n) [CompactSpace X] [Nonempty X]
    [MeasurableSpace X] [BorelSpace X] (hX : HasIntermediatePoints X) (hR : 0 < R)
    (h : ∀ p : X, IsEuclideanBall n p (R / 2))
    (h' : ∀ p : X, (vol n X).real (ball p R) = omega n * R ^ n) :
    (vol n X).real univ ≠ omega n * R ^ n := by
  intro hV
  obtain ⟨p⟩ := ‹Nonempty X›
  have hω : 0 < omega n * R ^ n :=
    mul_pos (ENNReal.toReal_pos (measure_ball_pos volume _ one_pos).ne' measure_ball_lt_top.ne)
      (pow_pos hR n)
  have hfin : IsFiniteMeasure (vol n X) := ⟨lt_top_iff_ne_top.2 fun htop => by
    rw [measureReal_def, htop, ENNReal.toReal_top] at hV
    exact hω.ne hV⟩
  -- the ball of radius `R` round `p` is dense
  have hdense : Dense (ball p R) := by
    refine dense_iff_inter_open.2 fun O hO ⟨q, hq⟩ => ?_
    by_contra hne
    obtain ⟨δ, hδ, hδO⟩ := Metric.isOpen_iff.1 hO q hq
    have h1 : 0 < vol n X (ball q (min δ (R / 2))) :=
      vol_ball_pos (h q) (lt_min hδ (half_pos hR)) (min_le_right _ _)
    have h2 : ball q (min δ (R / 2)) ⊆ (ball p R)ᶜ := fun x hx hxp =>
      hne ⟨x, hδO (ball_subset_ball (min_le_left _ _) hx), hxp⟩
    have h3 : (vol n X).real (ball p R)ᶜ = 0 := by
      rw [measureReal_compl measurableSet_ball, hV, h' p, sub_self]
    rw [measureReal_eq_zero_iff] at h3
    exact h1.ne' (measure_mono_null h2 h3)
  choose φ hφ0 hφb hφd using h
  have S : Setting n X R p φ := ⟨hR, hX, hφ0, hφb, hφd, hdense⟩
  -- a point with maximal distance from `p`
  obtain ⟨q, -, hq⟩ := isCompact_univ.exists_isMaxOn univ_nonempty
    (continuous_const.dist continuous_id : Continuous fun x : X => dist p x).continuousOn
  have hq' : ∀ x, dist p x ≤ dist p q := fun x => hq (mem_univ x)
  have hle : dist p q ≤ R := by
    have h1 : closure (ball p R) ⊆ closedBall p R := closure_ball_subset_closedBall
    have h2 : q ∈ closedBall p R := h1 (hdense q)
    rwa [mem_closedBall, dist_comm] at h2
  refine S.dist_ne hn q (le_antisymm hle ?_)
  -- the distance from a point of the Euclidean space has no local maximum
  by_contra! hlt
  have h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ ball 0 (R / 2) := mem_ball_self (half_pos hR)
  obtain ⟨c, hc⟩ := S.exists_center (q := q) h0 (by rwa [hφ0])
  have hmax : ∀ᶠ z in 𝓝 (0 : EuclideanSpace ℝ (Fin n)), dist z c ≤ ‖c‖ := by
    have h1 : dist p (φ q 0) = dist 0 c := hc.self_of_nhds
    rw [hφ0, dist_zero_left] at h1
    filter_upwards [hc] with z hz
    rw [← hz, ← h1]
    exact hq' _
  obtain ⟨v, hv0, hv⟩ : ∃ v : EuclideanSpace ℝ (Fin n), v ≠ 0 ∧ inner ℝ v c ≤ 0 := by
    have : Nontrivial (EuclideanSpace ℝ (Fin n)) := by
      refine Module.nontrivial_of_finrank_pos (R := ℝ) ?_
      rw [finrank_euclideanSpace_fin]
      omega
    obtain ⟨v, hv⟩ := exists_ne (0 : EuclideanSpace ℝ (Fin n))
    rcases le_total (inner ℝ v c) 0 with h1 | h1
    · exact ⟨v, hv, h1⟩
    · exact ⟨-v, neg_ne_zero.2 hv, by rw [inner_neg_left]; linarith⟩
  have hlim : Tendsto (fun t : ℝ => t • v) (𝓝[>] 0) (𝓝 0) := by
    have h2 : Continuous fun t : ℝ => t • v := by fun_prop
    simpa using (h2.tendsto 0).mono_left nhdsWithin_le_nhds
  obtain ⟨t, ht, ht0⟩ := ((hlim.eventually hmax).and self_mem_nhdsWithin).exists
  have ht0' : 0 < t := ht0
  have h1 : dist (t • v) c ^ 2 = t ^ 2 * ‖v‖ ^ 2 - 2 * t * inner ℝ v c + ‖c‖ ^ 2 := by
    rw [dist_eq_norm, norm_sub_sq_real, norm_smul, real_inner_smul_left,
      Real.norm_of_nonneg ht0'.le]
    ring
  have h2 : dist (t • v) c ^ 2 ≤ ‖c‖ ^ 2 := pow_le_pow_left₀ dist_nonneg ht 2
  have h3 : 0 < t ^ 2 * ‖v‖ ^ 2 := by
    have := norm_pos_iff.2 hv0
    positivity
  have h4 : 0 ≤ -(2 * t * inner ℝ v c) := by
    have := mul_nonneg ht0'.le (neg_nonneg.2 hv)
    linarith
  linarith

end space
