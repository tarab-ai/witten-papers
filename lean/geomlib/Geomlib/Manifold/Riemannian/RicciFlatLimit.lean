/-
Copyright (c) 2027 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Manifold.Riemannian.BishopGromov
import Geomlib.Manifold.Riemannian.ConeVolume
import Geomlib.Manifold.Riemannian.RescaleRicciFlat
import Geomlib.Metric.TangentCone

/-!
# Pointed limits of complete Ricci-flat manifolds: base points, scales, tangent cones

Context (true and complete): pure mathematics, Riemannian geometry.

## Main statements

* `IsRegularPoint.hasDensityAt_vol`: a regular point of a metric space has the density `1`.
* `IsPointedLimit.of_point`: the base point of a pointed limit can be changed.
* `IsPointedLimit.exists_rescaled`: a tangent cone of a pointed limit of `M i` is a pointed limit
  of the spaces `Rescaled (r j)⁻¹ (M (i j))`.
* `IsCompleteRicciFlat.card_le`: the number of disjoint balls of radius `ρ` in a ball of radius `T`
  is at most `(2 T / ρ)^n`.
* `IsPointedLimit.exists_isTangentCone`: a pointed limit of complete Ricci-flat manifolds has a
  tangent cone at every point.

## References

* J. Cheeger, T. Colding, *On the structure of spaces with Ricci curvature bounded below. I*,
  J. Differential Geom. 46 (1997).
-/

open Set Filter Metric Bundle Manifold MeasureTheory MetricMeasure
open scoped Topology Manifold ContDiff ENNReal

noncomputable section

universe w w'

/-! ### Volumes and isometries -/

section isometry

variable {n : ℕ} {X Y : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [MetricSpace Y]
  [MeasurableSpace Y] [BorelSpace Y] {φ : X → Y}

/-- A map that preserves the distances of the points of `s` preserves the volume of `s`. -/
theorem vol_image_of_dist_eq (n : ℕ) {s : Set X}
    (h : ∀ a ∈ s, ∀ b ∈ s, dist (φ a) (φ b) = dist a b) : vol n Y (φ '' s) = vol n X s := by
  have h1 : Isometry fun x : s => φ x := Isometry.of_dist_eq fun x y => h x x.2 y y.2
  have h2 := h1.euclideanHausdorffMeasure_image (d := n) univ
  have h3 := (isometry_subtypeVal (s := s)).euclideanHausdorffMeasure_image (d := n) univ
  rw [image_univ, Subtype.range_coe] at h3
  rw [image_univ, range_comp' φ Subtype.val, Subtype.range_coe] at h2
  rw [vol, vol, h2, h3]

/-- If `φ` maps the ball round `q` isometrically onto the ball round `φ q`, the quotients of the
volumes of small balls are the same. -/
theorem ballRatio_eq_of_dist_eq {q : X} {r : ℝ} (h1 : φ '' ball q r = ball (φ q) r)
    (h2 : ∀ a ∈ ball q r, ∀ b ∈ ball q r, dist (φ a) (φ b) = dist a b) {s : ℝ} (hs : 0 < s)
    (hsr : s < r) : ballRatio n (vol n Y) (φ q) s = ballRatio n (vol n X) q s := by
  have hq : q ∈ ball q r := mem_ball_self (hs.trans hsr)
  have h3 : φ '' closedBall q s = closedBall (φ q) s := by
    ext y
    constructor
    · rintro ⟨a, ha, rfl⟩
      rw [mem_closedBall, h2 a (closedBall_subset_ball hsr ha) q hq]
      exact ha
    · intro hy
      obtain ⟨a, ha, rfl⟩ := h1.symm ▸ closedBall_subset_ball hsr hy
      rw [mem_closedBall, h2 a ha q hq] at hy
      exact ⟨a, hy, rfl⟩
  rw [ballRatio, ballRatio, measureReal_def, measureReal_def, ← h3, vol_image_of_dist_eq n
    fun a ha b hb => h2 a (closedBall_subset_ball hsr ha) b (closedBall_subset_ball hsr hb)]

/-- The density does not change under such a map. -/
theorem MetricMeasure.HasDensityAt.of_dist_eq {q : X} {r d : ℝ} (hr : 0 < r)
    (h1 : φ '' ball q r = ball (φ q) r)
    (h2 : ∀ a ∈ ball q r, ∀ b ∈ ball q r, dist (φ a) (φ b) = dist a b)
    (h : HasDensityAt n (vol n X) q d) : HasDensityAt n (vol n Y) (φ q) d := by
  refine (hasDensityAt_iff.1 h).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hr] with s hs
  exact (ballRatio_eq_of_dist_eq h1 h2 hs.1 hs.2).symm

/-- A space with a map to `ℝʲ` that preserves the distances has no `n`-dimensional volume for
`j < n`. -/
theorem Isometry.vol_eq_zero {j n : ℕ} (hj : j < n) {ψ : X → EuclideanSpace ℝ (Fin j)}
    (hψ : Isometry ψ) (s : Set X) : vol n X s = 0 := by
  rw [vol, ← hψ.euclideanHausdorffMeasure_image]
  exact measure_mono_null (subset_univ _) (euclideanHausdorffMeasure_euclideanSpace_eq_zero hj)

end isometry

/-- **A regular point has the density `1`.** -/
theorem IsRegularPoint.hasDensityAt_vol {n : ℕ} {X : Type w} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] {x : X} (h : IsRegularPoint n x) : HasDensityAt n (vol n X) x 1 := by
  obtain ⟨N, _, _, _, _, _, _, q, r, φ, hr, rfl, h1, h2⟩ := h
  let : MeasurableSpace N := borel N
  have : BorelSpace N := ⟨rfl⟩
  exact (_root_.hasDensityAt_vol n q).of_dist_eq hr h1 h2

/-- If all quotients of volumes round a regular point are equal, they are equal to `1`. -/
theorem IsRegularPoint.eq_one_of_ballRatio {n : ℕ} {X : Type w} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] {x : X} (h : IsRegularPoint n x) {d : ℝ}
    (hd : ∀ r > 0, ballRatio n (vol n X) x r = d) : d = 1 := by
  refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) (hasDensityAt_iff.1 h.hasDensityAt_vol)
  filter_upwards [self_mem_nhdsWithin] with r hr using (hd r hr).symm

/-- The volumes of balls round different points, if the volume of the large ball is finite. -/
theorem MetricMeasure.ballRatio_mul_le {X : Type*} [MetricSpace X] [MeasurableSpace X]
    {μ : Measure X} (n : ℕ) {p q : X} {r s : ℝ} (hr : 0 < r) (hrs : r + dist p q ≤ s)
    (hq : μ (closedBall q s) ≠ ⊤) : ballRatio n μ p r * (r / s) ^ n ≤ ballRatio n μ q s := by
  have hs : 0 < s := lt_of_lt_of_le (by positivity) hrs
  have hω := omega_pos n
  have h1 : μ.real (closedBall p r) ≤ μ.real (closedBall q s) :=
    measureReal_mono (closedBall_subset_closedBall' hrs) hq
  rw [ballRatio, ballRatio, div_pow, div_mul_div_comm, div_le_div_iff₀ (by positivity)
    (by positivity)]
  calc _ = μ.real (closedBall p r) * (omega n * r ^ n * s ^ n) := by ring
    _ ≤ μ.real (closedBall q s) * (omega n * r ^ n * s ^ n) := by gcongr
    _ = _ := by ring

/-! ### The base point and the scale of a pointed limit -/

section limit

variable {M : ℕ → Type w} [∀ i, MetricSpace (M i)] {p : ∀ i, M i} {X : Type w'} [MetricSpace X]
  {x : X} {f : ∀ i, X → M i}

/-- The distances of the images of two points converge. -/
theorem IsPointedLimit.tendsto_dist (hf : IsPointedLimit M p x f) (a b : X) :
    Tendsto (fun i => dist (f i a) (f i b)) atTop (𝓝 (dist a b)) := by
  refine Metric.tendsto_atTop'.2 fun ε hε => ?_
  have hR : 0 < max (dist a x) (dist b x) + 1 :=
    add_pos_of_nonneg_of_pos (le_max_of_le_left dist_nonneg) one_pos
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hf.2.2 _ hR ε hε)
  refine ⟨N, fun i hi => (hN i hi.le).1 a (mem_ball.2 ?_) b (mem_ball.2 ?_)⟩
  · exact (le_max_left _ _).trans_lt (lt_add_one _)
  · exact (le_max_right _ _).trans_lt (lt_add_one _)

/-- **Change of the base point.** -/
theorem IsPointedLimit.of_point (hf : IsPointedLimit M p x f) (z : X) :
    IsPointedLimit M (fun i => f i z) z f := by
  refine ⟨hf.1, fun _ => rfl, fun R hR ε hε => ?_⟩
  have hδ : 0 < min (ε / 3) 1 := lt_min (by positivity) one_pos
  have hd : 0 ≤ dist z x := dist_nonneg
  have hδ1 := min_le_right (ε / 3) 1
  have hδ2 := min_le_left (ε / 3) 1
  filter_upwards [hf.2.2 (R + dist z x + 4) (by positivity) _ hδ,
    hf.2.2 (R + dist z x + 2) (by positivity) _ hδ] with i h1 h2
  have hz : z ∈ ball x (R + dist z x + 4) := by
    rw [mem_ball]
    linarith
  have hsub : ∀ a ∈ ball z R, a ∈ ball x (R + dist z x + 4) := fun a ha => by
    rw [mem_ball] at ha ⊢
    linarith [dist_triangle a z x]
  refine ⟨fun a ha b hb => (h1.1 a (hsub a ha) b (hsub b hb)).trans_le (by linarith),
    fun c hc => ?_⟩
  rw [mem_ball] at hc
  have h3 := (abs_lt.1 (h1.1 z hz x (mem_ball_self (by positivity)))).2
  rw [hf.2.1 i] at h3
  obtain ⟨a, ha, hac⟩ := h2.2 c (by
    rw [mem_ball]
    linarith [dist_triangle c (f i z) (p i)])
  refine ⟨a, ?_, hac.trans_le (by linarith)⟩
  have h4 := (abs_lt.1 (h1.1 a (ball_subset_ball (by linarith) ha) z hz)).1
  rw [mem_ball]
  linarith [dist_triangle (f i a) c (f i z)]

/-- **A tangent cone of a pointed limit is a pointed limit** of the spaces `M (i j)` with the
distance divided by `r j`. If a property `P j i` holds for every `j` and all large `i`, the
subsequence can be chosen with `P j (i j)`. -/
theorem IsPointedLimit.exists_rescaled (hf : IsPointedLimit M p x f) {z : X} {Y : Type w'}
    [MetricSpace Y] [ProperSpace Y] {y : Y} {r : ℕ → ℝ} [hr : ∀ j, Fact (0 < (r j)⁻¹)]
    {h : ℕ → Y → X} (hh : IsTangentSequence z y r h) {P : ℕ → ℕ → Prop}
    (hP : ∀ j, ∀ᶠ i in atTop, P j i) :
    ∃ i : ℕ → ℕ, StrictMono i ∧ (∀ j, P j (i j)) ∧
      IsPointedLimit (fun j => Rescaled (r j)⁻¹ (M (i j)))
        (fun j => toRescaled (r j)⁻¹ (M (i j)) (f (i j) z)) y
        fun j b => toRescaled (r j)⁻¹ (M (i j)) (f (i j) (h j b)) := by
  obtain ⟨i, hi, hiP, h1⟩ := hf.exists_diagonal hh hP
  refine ⟨i, hi, hiP, inferInstance, fun j => congrArg _ (congrArg _ (hh.map_base j)),
    fun R hR ε hε => ?_⟩
  filter_upwards [h1 R hR ε hε] with j hj
  have hrj := hh.pos j
  refine ⟨fun a ha b hb => ?_, fun c hc => ?_⟩
  · rw [Rescaled.dist_eq, inv_mul_eq_div]
    exact hj.1 a ha b hb
  · obtain ⟨c, rfl⟩ := (toRescaled (r j)⁻¹ (M (i j))).surjective c
    rw [mem_ball, Rescaled.dist_eq, inv_mul_eq_div, div_lt_iff₀' hrj] at hc
    obtain ⟨a, ha, hac⟩ := hj.2 c hc
    refine ⟨a, ha, ?_⟩
    rwa [Rescaled.dist_eq, inv_mul_eq_div, div_lt_iff₀ hrj]

end limit

/-! ### Complete Ricci-flat manifolds -/

namespace IsCompleteRicciFlat

variable {n : ℕ} {M : Type w} [MetricSpace M] [MeasurableSpace M] [BorelSpace M]

/-- Balls have a positive volume. -/
theorem ballRatio_pos (hM : IsCompleteRicciFlat n M) (p : M) {r : ℝ} (hr : 0 < r) :
    0 < ballRatio n (vol n M) p r := by
  have h1 := hM.vol_closedBall_ne_top p r
  have hω := omega_pos n
  obtain ⟨_, _, _, _, _, _, _, -⟩ := hM
  have := IsRiemannianManifold.properSpace (𝓡 n) M
  have := isOpenPosMeasure_vol n M
  have h2 : 0 < vol n M (closedBall p r) :=
    (isOpen_ball.measure_pos _ ⟨p, mem_ball_self hr⟩).trans_le (measure_mono ball_subset_closedBall)
  exact div_pos (ENNReal.toReal_pos h2.ne' h1) (by positivity)

/-- A lower bound for the quotient of volumes gives one for the volume of the unit ball. -/
theorem le_vol_ball (hM : IsCompleteRicciFlat n M) (hn : 0 < n) {p : M} {δ : ℝ}
    (h : δ ≤ ballRatio n (vol n M) p 1) :
    ENNReal.ofReal (δ * (omega n * (1 / 2) ^ n)) ≤ vol n M (ball p 1) := by
  have hω := omega_pos n
  have h1 : δ ≤ ballRatio n (vol n M) p (1 / 2) :=
    h.trans (hM.antitoneOn_ballRatio hn p (mem_Ioi.2 (by norm_num)) (mem_Ioi.2 one_pos)
      (by norm_num))
  refine le_trans ?_ (measure_mono (closedBall_subset_ball (show (1 / 2 : ℝ) < 1 by norm_num)))
  rw [hM.vol_closedBall_eq p (by norm_num)]
  gcongr

/-- A lower bound for the volume of the unit ball gives one for the quotient of volumes. -/
theorem le_ballRatio (hM : IsCompleteRicciFlat n M) {p : M} {v : ℝ≥0∞}
    (h : v ≤ vol n M (ball p 1)) : v.toReal / omega n ≤ ballRatio n (vol n M) p 1 := by
  have h1 := h.trans (measure_mono ball_subset_closedBall)
  rw [ballRatio, one_pow, mul_one]
  exact div_le_div_of_nonneg_right (ENNReal.toReal_mono (hM.vol_closedBall_ne_top p 1) h1)
    (omega_pos n).le

/-- **Lower bounds for the volumes of balls** at different points and scales. -/
theorem mul_le_ballRatio (hM : IsCompleteRicciFlat n M) (hn : 0 < n) {p q : M} {r s R : ℝ}
    (hr : 0 < r) (hR : r + dist p q ≤ R) (hs : 0 < s) (hsR : s ≤ R) :
    ballRatio n (vol n M) p r * (r / R) ^ n ≤ ballRatio n (vol n M) q s :=
  (hM.ballRatio_mul_le hr hR).trans (hM.antitoneOn_ballRatio hn q hs (hs.trans_le hsR) hsR)

/-- **The number of disjoint balls of radius `ρ` in a ball of radius `T`** is at most
`(2 T / ρ)^n`. -/
theorem card_le (hM : IsCompleteRicciFlat n M) (hn : 0 < n) {c : M} {T ρ : ℝ} (hρ : 0 < ρ)
    (hρT : ρ ≤ T) (s : Finset M) (hs : ∀ a ∈ s, dist a c + ρ ≤ T)
    (hsep : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → 2 * ρ < dist a b) : (s.card : ℝ) ≤ (2 * T / ρ) ^ n := by
  have hT : 0 < T := hρ.trans_le hρT
  have hω := omega_pos n
  have h0 := hM.ballRatio_pos c hT
  -- every small ball has a fixed part of the volume of the large ball
  have h1 : ∀ a ∈ s, (vol n M).real (closedBall c T) * (ρ / (2 * T)) ^ n ≤
      (vol n M).real (closedBall a ρ) := fun a ha => by
    have h2 := hM.mul_le_ballRatio hn (p := c) (q := a) (r := T) (s := ρ) (R := 2 * T) hT
      (by linarith [hs a ha, dist_comm a c]) hρ (by linarith)
    rw [← ballRatio_mul n _ c hT, ← ballRatio_mul n _ a hρ]
    have h3 : T / (2 * T) = 1 / 2 := by field_simp
    have h4 : (ρ / (2 * T)) ^ n * T ^ n = (1 / 2) ^ n * ρ ^ n := by
      rw [← mul_pow, ← mul_pow]
      congr 1
      field_simp
    rw [h3] at h2
    calc _ = ballRatio n (vol n M) c T * omega n * ((ρ / (2 * T)) ^ n * T ^ n) := by ring
      _ = ballRatio n (vol n M) c T * (1 / 2) ^ n * (omega n * ρ ^ n) := by rw [h4]; ring
      _ ≤ _ := by gcongr
  have h2 : ∑ a ∈ s, (vol n M).real (closedBall a ρ) ≤ (vol n M).real (closedBall c T) := by
    rw [← measureReal_biUnion_finset ?_ (fun a _ => measurableSet_closedBall)
      fun a _ => hM.vol_closedBall_ne_top a ρ]
    · refine measureReal_mono (iUnion₂_subset fun a ha => ?_) (hM.vol_closedBall_ne_top c T)
      exact closedBall_subset_closedBall' (by linarith [hs a ha])
    · intro a ha b hb hab
      exact closedBall_disjoint_closedBall (by linarith [hsep a ha b hb hab])
  have h3 : 0 < (vol n M).real (closedBall c T) := by
    rw [← ballRatio_mul n _ c hT]
    positivity
  have h4 : (s.card : ℝ) * (ρ / (2 * T)) ^ n ≤ 1 := by
    refine le_of_mul_le_mul_left ?_ h3
    calc _ = ∑ a ∈ s, (vol n M).real (closedBall c T) * (ρ / (2 * T)) ^ n := by
          rw [Finset.sum_const, nsmul_eq_mul]
          ring
      _ ≤ _ := (Finset.sum_le_sum h1).trans (h2.trans_eq (mul_one _).symm)
  rwa [← inv_div, inv_pow, ← one_div, le_div_iff₀ (by positivity)]

end IsCompleteRicciFlat

/-- A complete Ricci-flat manifold is the pointed limit of the constant sequence. -/
theorem IsCompleteRicciFlat.isPointedLimit_const {n : ℕ} {M : Type w} [MetricSpace M]
    (hM : IsCompleteRicciFlat n M) (x : M) :
    IsPointedLimit (fun _ => M) (fun _ => x) x fun _ => id := by
  obtain ⟨_, _, _, _, _, _, _, -⟩ := hM
  have := IsRiemannianManifold.properSpace (𝓡 n) M
  exact _root_.isPointedLimit_const x

/-- **Tangent cones exist** at every point of a pointed limit of complete Ricci-flat manifolds of
dimension `n > 0`. -/
theorem IsPointedLimit.exists_isTangentCone {n : ℕ} (hn : 0 < n) {M : ℕ → Type w}
    [∀ i, MetricSpace (M i)] {p : ∀ i, M i} {X : Type w'} [MetricSpace X] {x : X}
    {f : ∀ i, X → M i} (hM : ∀ i, IsCompleteRicciFlat n (M i)) (hf : IsPointedLimit M p x f)
    (z : X) : ∃ (Y : Type w') (_ : MetricSpace Y) (y : Y), IsTangentCone z y := by
  have := hf.1
  refine _root_.exists_isTangentCone z fun R hR ε hε =>
    ⟨⌊(2 * ((R + ε / 2) / (ε / 4))) ^ n⌋₊, fun r hr s hs hsep => Nat.le_floor ?_⟩
  have hη : 0 < r * ε / 8 := by have := hr.1; positivity
  obtain ⟨i, hi⟩ := ((hf.of_point z).2.2 (r * R) (mul_pos hr.1 hR) _ hη).exists
  let : MeasurableSpace (M i) := borel (M i)
  have : BorelSpace (M i) := ⟨rfl⟩
  have hz : z ∈ ball z (r * R) := mem_ball_self (mul_pos hr.1 hR)
  have h1 : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → 2 * (r * ε / 4) < dist (f i a) (f i b) :=
    fun a ha b hb hab => by
      linarith [(abs_lt.1 (hi.1 a (hs ha) b (hs hb))).1, hsep a ha b hb hab]
  have hinj : InjOn (f i) s := fun a ha b hb hab => by
    by_contra h2
    have h3 := h1 a ha b hb h2
    rw [hab, dist_self] at h3
    linarith
  classical
  have h2 := (hM i).card_le hn (c := f i z) (T := r * (R + ε / 2)) (ρ := r * ε / 4)
    (by linarith) (by nlinarith [hr.1]) (s.image (f i)) (fun a ha => by
      obtain ⟨a, ha', rfl⟩ := Finset.mem_image.1 ha
      have h3 := (abs_lt.1 (hi.1 a (hs ha') z hz)).2
      have h4 : dist a z < r * R := hs ha'
      linarith) fun a ha b hb hab => by
      obtain ⟨a, ha', rfl⟩ := Finset.mem_image.1 ha
      obtain ⟨b, hb', rfl⟩ := Finset.mem_image.1 hb
      exact h1 a ha' b hb' fun h => hab (by rw [h])
  rw [Finset.card_image_of_injOn hinj] at h2
  refine h2.trans_eq ?_
  have := hr.1.ne'
  congr 1
  field_simp

end
