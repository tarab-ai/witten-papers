/-
Copyright (c) 2027 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import LeanHidden.G2.LastCone
import LeanHidden.G2.Limits

/-!
# Theorem 7.1, the last sentence: limits that are flat outside the singular set

Context (true and complete): pure mathematics, Riemannian geometry. Nothing here concerns
cryptography or security.

Paper: `papers/hidden-dimensions/hidden-dimensions.tex`, Theorem 7.1, last sentence, and Section 8.2, the
row "singular limits". If a singular limit of closed manifolds with holonomy group `G₂` is flat
outside its singular set, the density of every singular point is at most `1/2`, and `m < 7.9011`.

## What is quoted

* `ColdingVolumePointed`, `CheegerColdingEigenvalue`, `AndersonRegular`, `AndersonFlat`,
  `AndersonCone`, `TangentConeIsCone`, `CheegerNaber`.

## Main statements

* `IsG2Limit.isFlatOutsideSingular_of_isTangentCone`: flatness outside the singular set passes to
  tangent cones.
* `IsG2Limit.density_le_half`: the density of a singular point is at most `1/2`.
* `IsSingularG2Limit.massNumber_le_rpow`: `m ≤ m*₇ d^{1/7}` for the density `d` of every point of a
  compact limit.
* `IsSingularG2Limit.massNumber_lt_of_flat`: the last sentence of Theorem 7.1.
-/

open MeasureTheory Set Filter Metric Bundle Manifold MetricMeasure
open scoped ENNReal Topology Manifold ContDiff

noncomputable section

variable {X Y : Type} [MetricSpace X] [MetricSpace Y]

/-! ### Tangent cones of limits that are flat outside the singular set -/

/-- **A tangent cone of a limit that is flat outside its singular set has this property too.** -/
theorem IsG2Limit.isFlatOutsideSingular_of_isTangentCone (colding : ColdingVolumePointed.{0, 0} 7)
    (regular : AndersonRegular.{0, 0} 7) (flat : AndersonFlat.{0, 0} 7) {x z : X}
    (h : IsG2Limit X x) (hX : IsFlatOutsideSingular 7 X) {y : Y} (hY : IsTangentCone z y) :
    IsFlatOutsideSingular 7 Y := by
  intro b hb
  let : MeasurableSpace X := borel X
  have : BorelSpace X := ⟨rfl⟩
  let : MeasurableSpace Y := borel Y
  have : BorelSpace Y := ⟨rfl⟩
  have h7 : 0 < 7 := by norm_num
  have hreg := h.exists_hasDensityAt colding regular
  obtain ⟨M, _, _, _, p, f, v, hM, h1⟩ := h
  obtain ⟨_, r, g, hg⟩ := hY
  have hr : ∀ j, Fact (0 < (r j)⁻¹) := fun j => ⟨inv_pos.2 (hg.pos j)⟩
  have hgap := gap_pos
  have hgap1 := gap_lt_one
  -- a radius `ρ` with a large quotient at `b`
  obtain ⟨ρ, h2, hρ⟩ := (((hasDensityAt_iff.1 hb.hasDensityAt_vol).eventually_const_lt
    (show 1 - gap / 2 < 1 by linarith)).and self_mem_nhdsWithin).exists
  have hρ : 0 < ρ := hρ
  -- a radius `s` such that the quotient is large at the points near `b`
  obtain ⟨s, hs, hs0⟩ : ∃ s : ℝ, 1 - gap < (1 - gap / 2) * (ρ / (ρ + s)) ^ 7 ∧ 0 < s := by
    have h3 : Tendsto (fun s : ℝ => (1 - gap / 2) * (ρ / (ρ + s)) ^ 7) (𝓝[>] 0)
        (𝓝 ((1 - gap / 2) * (ρ / (ρ + 0)) ^ 7)) := by
      have h4 : ContinuousAt (fun s : ℝ => (1 - gap / 2) * (ρ / (ρ + s)) ^ 7) 0 := by
        have : ρ + 0 ≠ 0 := by positivity
        fun_prop (disch := assumption)
      exact h4.tendsto.mono_left nhdsWithin_le_nhds
    rw [add_zero, div_self hρ.ne', one_pow, mul_one] at h3
    exact ((h3.eventually_const_lt (by linarith)).and self_mem_nhdsWithin).exists
  -- all points near `g j b` are regular for large `j`
  have h3 : ∀ᶠ j in atTop, ∀ c ∈ closedBall (g j b) (s * r j), ∃ t > 0, IsEuclideanBall 7 c t := by
    have h4 := (h1.tendsto_ballRatio_tangentSequence h7 colding hg b hρ).eventually_const_lt h2
    filter_upwards [h4] with j hj c hc
    have hrj := hg.pos j
    refine hX c ?_
    obtain ⟨d, hd, -, hd'⟩ := hreg c
    by_contra hc'
    have hR : 0 < (ρ + s) * r j := by positivity
    have h5 := MetricMeasure.ballRatio_mul_le (μ := vol 7 X) 7 (p := g j b) (q := c)
      (r := ρ * r j) (s := (ρ + s) * r j) (by positivity) (by
        rw [mem_closedBall, dist_comm] at hc
        linarith) (h1.vol_closedBall_ne_top h7 colding c hR)
    have h6 := ballRatio_le_of_hasDensityAt (h1.antitoneOn_ballRatio h7 colding c) hd hR
    rw [mul_div_mul_right _ _ hrj.ne'] at h5
    have h8 : (1 - gap / 2) * (ρ / (ρ + s)) ^ 7 ≤
        ballRatio 7 (vol 7 X) (g j b) (ρ * r j) * (ρ / (ρ + s)) ^ 7 :=
      mul_le_mul_of_nonneg_right hj.le (by positivity)
    linarith [hd' hc']
  -- so the curvature of the manifolds is small there
  obtain ⟨J, hJ⟩ := eventually_atTop.1 h3
  obtain ⟨i, v', -, h4, h5⟩ := h1.exists_rescaled h7 hg (P := fun j i => J ≤ j →
      IsCompleteRicciFlatWithBound 7 (M i) (ball (f i (g j b)) (s * r j))
        (1 / (j + 1 : ℝ) * (r j)⁻¹ ^ 2)) fun j => by
    by_cases hj : J ≤ j
    · have hrj := hg.pos j
      exact ((flat M p X x f v h1 (g j b) (s * r j) (mul_pos hs0 hrj)).1 (hJ j hj) _
        (by positivity)).mono fun i hi _ => hi
    · exact .of_forall fun i h => absurd h hj
  refine (flat _ _ Y y _ v' h5 b s hs0).2 fun ε hε => ?_
  filter_upwards [eventually_ge_atTop J,
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually_lt_const hε] with j hj hjε
  have hrj := hg.pos j
  refine ((h4 j hj).rescaled (c := (r j)⁻¹)).mono (fun c hc => ?_) ?_
  · obtain ⟨c, rfl⟩ := (toRescaled (r j)⁻¹ (M (i j))).surjective c
    rw [mem_ball, Rescaled.dist_eq, inv_mul_eq_div, div_lt_iff₀ hrj] at hc
    exact hc
  · rw [mul_div_cancel_right₀ _ (by positivity)]
    exact hjε.le

/-- The same after several steps. -/
theorem IsG2Limit.isFlatOutsideSingular_of_isIteratedCone
    (colding : ColdingVolumePointed.{0, 0} 7) (regular : AndersonRegular.{0, 0} 7)
    (flat : AndersonFlat.{0, 0} 7) {x : X} (h : IsG2Limit X x) (hX : IsFlatOutsideSingular 7 X)
    {y : Y} (hY : IsIteratedCone x Y y) : IsFlatOutsideSingular 7 Y := by
  induction hY with
  | tangent h1 => exact h.isFlatOutsideSingular_of_isTangentCone colding regular flat hX h1
  | step h1 h2 ih =>
    exact (h.of_isIteratedCone h1).isFlatOutsideSingular_of_isTangentCone colding regular flat ih h2

/-! ### The density -/

/-- **The link of a flat cone has curvature `1`**: let `ℝᵏ × C(Z)` be a non-collapsed limit, and let
all points outside `ℝᵏ × {o}` have Euclidean balls. Then `Z` has curvature `1`. -/
theorem AndersonCone.hasCurvatureOne {n : ℕ} (anderson : AndersonCone.{0, 0} n)
    (flat : AndersonFlat.{0, 0} n) {M : ℕ → Type} [∀ i, MetricSpace (M i)]
    [∀ i, MeasurableSpace (M i)] [∀ i, BorelSpace (M i)] {p : ∀ i, M i} {y : Y}
    {f : ∀ i, Y → M i} {v : ℝ≥0∞} (hf : IsNoncollapsedPointedLimit n M p y f v) {k m : ℕ}
    (hk : k + m + 1 = n) (hm : 2 ≤ m) {Z : Type} [MetricSpace Z]
    {φ : EuclideanSpace ℝ (Fin k) × ℝ × Z → Y} (hφ : IsConeParam k Z φ y)
    (hflat : ∀ a r z, 0 < r → ∃ s > 0, IsEuclideanBall n (φ (a, r, z)) s)
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) Z] [IsManifold (𝓡 m) ∞ Z]
    [RiemannianBundle fun x : Z => TangentSpace (𝓡 m) x]
    [IsContMDiffRiemannianBundle (𝓡 m) ∞ (EuclideanSpace ℝ (Fin m))
      fun x : Z => TangentSpace (𝓡 m) x] [IsRiemannianManifold (𝓡 m) Z]
    (hRic : HasLinkRicci m Z) : HasCurvatureOne m Z := by
  have hreg : ∀ a r z, 0 < r → IsRegularPoint n (φ (a, r, z)) := fun a r z hr => by
    obtain ⟨s, hs, h⟩ := hflat a r z hr
    exact h.isRegularPoint hs
  obtain ⟨_, hmet⟩ := exists_riemannianBundle_isConeMetric (𝓡 m) Z k
  have h1 := (anderson M p Y y f v k m Z φ hk (by omega) hf hφ hreg).2 hmet
  intro z u u'
  -- the points near `φ (0, 1, z)` have Euclidean balls
  have h2 : ∀ c ∈ closedBall (φ (0, 1, z)) (1 / 2), ∃ s > 0, IsEuclideanBall n c s := by
    intro c hc
    obtain ⟨a, r, z', hr, rfl⟩ := hφ.exists_eq c
    refine hflat a r z' (hr.lt_of_ne fun hr0 => ?_)
    subst hr0
    have h3 := hφ.dist_sq a 0 0 1 z' z le_rfl zero_le_one
    have h4 := pow_le_pow_left₀ dist_nonneg (mem_closedBall.1 hc) 2
    nlinarith [sq_nonneg (dist a 0)]
  have h3 := (flat M p Y y f v hf (φ (0, 1, z)) (1 / 2) (by norm_num)).1 h2
  -- the norm of the curvature tends to `0`, and to the norm of `W`
  have h4 : √(traceFreeNormSq (𝓡 m) 1 z) ≤ 0 := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have hδ : 0 < min (ε / 2) (1 / 2) := lt_min (by positivity) (by norm_num)
    obtain ⟨i, hi1, hi2⟩ := ((h1 {(0, 0, z)} isCompact_singleton ∅ (by simp) _ hδ).and
      (h3 (ε / 2) (by positivity))).exists
    obtain ⟨-, -, _, _, _, _, _, -, hi3⟩ := hi2
    obtain ⟨Φ, O, -, -, -, h5, h6, -⟩ := hi1
    have h7 := h5 _ rfl
    have h8 := (abs_lt.1 (h6 _ rfl)).1
    simp only [Real.exp_zero, mul_zero, one_mul] at h7 h8
    have h9 := hi3 _ (mem_ball.2 (h7.trans_le (min_le_right _ _)))
    linarith [min_le_left (ε / 2) (1 / 2)]
  have h5 : traceFreeNormSq (𝓡 m) 1 z = 0 :=
    le_antisymm (Real.sqrt_eq_zero'.1 (le_antisymm h4 (Real.sqrt_nonneg _)))
      (tensorInner_self_nonneg _)
  have h6 := riemannAt_eq_of_traceFreeNormSq (I := 𝓡 m) (m := m - 1) (κ := 1)
    (finrank_euclideanSpace_fin.trans (by omega)) (by omega) (fun u v => by
      rw [hRic z u v, Nat.cast_sub (by omega), Nat.cast_one, mul_one]) h5 u u'
  rw [h6, one_mul]

/-- **Theorem 7.1, the last sentence**, for the density: it is at most `1/2` at a singular point
of a limit that is flat outside its singular set. The group `G₂` is not used. -/
theorem IsG2Limit.density_le_half (colding : ColdingVolumePointed.{0, 0} 7)
    (regular : AndersonRegular.{0, 0} 7) (cone : TangentConeIsCone.{0, 0} 7)
    (cheeger_naber : CheegerNaber.{0, 0} 7) (anderson : AndersonCone.{0, 0} 7)
    (flat : AndersonFlat.{0, 0} 7) {x₀ x : X}
    [MeasurableSpace X] [BorelSpace X] (h : IsG2Limit X x₀) (hX : IsFlatOutsideSingular 7 X)
    (hx : ¬ IsRegularPoint 7 x) {d : ℝ} (hd : HasDensityAt 7 (vol 7 X) x d) : d ≤ 1 / 2 := by
  obtain ⟨k, Y, _, _, _, y, Z, _, φ, d', hk, h1, h2, h3, h4, h5, h6, h7⟩ :=
    h.exists_last_cone colding regular cone cheeger_naber hx hd
  have hY := (h.of_point x).isFlatOutsideSingular_of_isIteratedCone colding regular flat hX h1
  let : MeasurableSpace Z := borel Z
  have : BorelSpace Z := ⟨rfl⟩
  obtain ⟨M, _, _, _, p, f, v, hM, h8⟩ := (h.of_point x).of_isIteratedCone h1
  obtain ⟨m, hm, hkm⟩ : ∃ m, 3 ≤ m ∧ k + m + 1 = 7 := ⟨6 - k, by omega, by omega⟩
  obtain ⟨_, _, _, _, _, _, i5, hRic⟩ :=
    (anderson M p Y y f v k m Z φ hkm (by omega) h8 h2 h4).1
  have h9 := anderson.hasCurvatureOne flat h8 hkm (by omega) h2
    (fun a r z hr => hY _ (h4 a r z hr)) hRic
  have hlink : linkRatio m Z = d' := by
    rw [← h5 1 one_pos]
    exact (IsConeParam.ballRatio_eq hkm (by omega)
      ⟨inferInstance, inferInstance, inferInstance, inferInstance, i5, trivial⟩ h2 one_pos).symm
  have h10 := h9.linkRatio_le_half (by omega)
    (hlink.trans_lt (by linarith [gap_pos]))
  linarith

/-! ### Compact limits -/

namespace IsSingularG2Limit

/-- A singular limit as a pointed limit, for every base point, and the inequality
`m ≤ m*₇ d^{1/7}` for the density of the point. -/
theorem isG2Limit_and_massNumber_le (colding : ColdingVolumePointed.{0, 0} 7)
    (cheeger_colding : CheegerColdingEigenvalue.{0, 0} 7) [MeasurableSpace X] [BorelSpace X]
    (h : IsSingularG2Limit X) (x : X) : IsG2Limit X x ∧ ∀ d, HasDensityAt 7 (vol 7 X) x d →
      massNumber 7 X ≤ massBound 7 * d ^ (1 / 7 : ℝ) := by
  obtain ⟨_, -, M, _, _, _, f, ε, hM, hV, hε, hf⟩ := h
  have h7 : 0 < 7 := by norm_num
  have hflat : ∀ i, IsClosedRicciFlat 7 (M i) := fun i =>
    bonanTorsionFree _ (hM i).isClosedTorsionFreeG2
  -- the diameters are bounded
  obtain ⟨E, hE⟩ := hε.bddAbove_range
  obtain ⟨D, hD1, hD⟩ : ∃ D : ℝ, 1 ≤ D ∧ ∀ i, ∀ a b : M i, dist a b ≤ D := by
    refine ⟨max 1 (diam (univ : Set X) + E), le_max_left _ _, fun i a b => ?_⟩
    have h1 := (abs_le.1 ((hf i).abs_dist_sub_le a b)).1
    have h2 := dist_le_diam_of_mem isCompact_univ.isBounded (mem_univ (f i a)) (mem_univ (f i b))
    have h3 : ε i ≤ E := hE (mem_range_self i)
    exact le_max_of_le_right (by linarith)
  obtain ⟨hpt, -, -, hBG⟩ := compact_limit h7 colding cheeger_colding hflat hV hD1 hD hε hf
  obtain ⟨g, hg⟩ := hpt x
  refine ⟨⟨M, inferInstance, inferInstance, inferInstance, _, g, _, hM,
    fun i => (hflat i).isCompleteRicciFlat, hg, ENNReal.ofReal_pos.2 (by positivity),
    fun i => (hflat i).le_vol_ball h7 (hV i) hD1 (hD i) _⟩, fun d hd => ?_⟩
  exact_mod_cast massNumber_le_of_isBishopGromovAt h7 (hBG x) hd

/-- **The last sentence of Theorem 7.1.** -/
theorem massNumber_lt_of_flat (colding : ColdingVolumePointed.{0, 0} 7)
    (cheeger_colding : CheegerColdingEigenvalue.{0, 0} 7) (regular : AndersonRegular.{0, 0} 7)
    (cone : TangentConeIsCone.{0, 0} 7) (cheeger_naber : CheegerNaber.{0, 0} 7)
    (anderson : AndersonCone.{0, 0} 7) (flat : AndersonFlat.{0, 0} 7)
    [MeasurableSpace X] [BorelSpace X]
    (h : IsSingularG2Limit X) (hX : IsFlatOutsideSingular 7 X) : massNumber 7 X < 7.9011 := by
  obtain ⟨x, hx⟩ := h.2.1
  obtain ⟨h1, h2⟩ := h.isG2Limit_and_massNumber_le colding cheeger_colding x
  obtain ⟨d, hd, hd0, -⟩ := h1.exists_hasDensityAt colding regular x
  have h3 := h1.density_le_half colding regular cone cheeger_naber anderson flat hX hx
    hd
  refine (h2 d hd).trans_lt (lt_of_le_of_lt ?_ table_numbers.1)
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hd0.le h3 (by norm_num))
    (massBound_pos (by norm_num)).le

end IsSingularG2Limit

end
