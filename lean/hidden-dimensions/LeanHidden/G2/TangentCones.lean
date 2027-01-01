/-
Copyright (c) 2027 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Manifold.Riemannian.RicciFlatLimit
import LeanHidden.G2.Bonan
import LeanHidden.G2.QuotedCones
import LeanHidden.G2.Rescale
import LeanHidden.RicciFlat.LocalEstimate

/-!
# Tangent cones of limits of closed manifolds with holonomy `G₂`

Context (true and complete): pure mathematics, Riemannian geometry. Nothing here concerns
cryptography or security.

Paper: `papers/hidden-dimensions/hidden-dimensions.tex`, Theorem 7.1 (ii), the first part of the proof: a
tangent cone of a non-collapsed limit is again such a limit, of the rescaled manifolds; the density
of the point is the quotient of volumes of the tangent cone, and it is the smallest density of the
cone. The process of repeated tangent cones ends with a cone `ℝᵏ × C(Z)`, `k ≤ 3`.

## What is quoted

* `ColdingVolumePointed` for the volumes; `AndersonRegular`, `TangentConeIsCone`, `CheegerNaber` for
  the last cone.

## Main statements

* `IsNoncollapsedPointedLimit.of_point`, `IsNoncollapsedPointedLimit.exists_rescaled`: change of the
  base point, and passage to a tangent cone, for limits of complete Ricci-flat manifolds.
* `IsNoncollapsedPointedLimit.tendsto_ballRatio_tangentSequence`,
  `IsNoncollapsedPointedLimit.ballRatio_tangentCone`, `IsNoncollapsedPointedLimit.le_density`: the
  densities.
* `IsG2Limit.of_point`, `IsG2Limit.of_isTangentCone`, `IsG2Limit.of_isIteratedCone`,
  `IsG2Limit.exists_isTangentCone`, `IsG2Limit.ballRatio_tangentCone`, `IsG2Limit.le_density`: the
  same for limits of closed manifolds with holonomy group `G₂`.
* `IsG2Limit.exists_last_cone`: **the last cone** `ℝᵏ × C(Z)`, `k ≤ 3`, with a singular vertex and
  without singular points outside `ℝᵏ × {o}`.
-/

open MeasureTheory Set Filter Metric MetricMeasure
open scoped ENNReal Topology

noncomputable section

universe w w'

/-! ### Limits of complete Ricci-flat manifolds -/

section limit

variable {n : ℕ} {M : ℕ → Type w} [∀ i, MetricSpace (M i)] [∀ i, MeasurableSpace (M i)]
  [∀ i, BorelSpace (M i)] {p : ∀ i, M i} {X : Type w'} [MetricSpace X] {x : X} {f : ∀ i, X → M i}
  {v : ℝ≥0∞}

/-- A pointed limit is non-collapsed if the quotients of volumes are bounded below. -/
theorem IsPointedLimit.exists_isNoncollapsed (hn : 0 < n) (hM : ∀ i, IsCompleteRicciFlat n (M i))
    (hf : IsPointedLimit M p x f) {δ : ℝ} (hδ : 0 < δ)
    (h : ∀ i, δ ≤ ballRatio n (vol n (M i)) (p i) 1) :
    ∃ v, IsNoncollapsedPointedLimit n M p x f v := by
  have hω := omega_pos n
  exact ⟨_, hM, hf, ENNReal.ofReal_pos.2 (by positivity), fun i => (hM i).le_vol_ball hn (h i)⟩

/-- A complete Ricci-flat manifold is a non-collapsed limit, of the constant sequence. -/
theorem IsCompleteRicciFlat.exists_isNoncollapsed {M : Type w} [MetricSpace M] [MeasurableSpace M]
    [BorelSpace M] (hM : IsCompleteRicciFlat n M) (hn : 0 < n) (x : M) :
    ∃ v, IsNoncollapsedPointedLimit n (fun _ => M) (fun _ => x) x (fun _ => id) v :=
  (hM.isPointedLimit_const x).exists_isNoncollapsed hn (fun _ => hM) (hM.ballRatio_pos x one_pos)
    fun _ => le_rfl

namespace IsNoncollapsedPointedLimit

/-- The quotients of volumes are bounded below. -/
theorem exists_le_ballRatio (h : IsNoncollapsedPointedLimit n M p x f v) :
    ∃ δ > 0, ∀ i, δ ≤ ballRatio n (vol n (M i)) (p i) 1 := by
  refine ⟨v.toReal / omega n, div_pos (ENNReal.toReal_pos h.pos.ne' fun hv => ?_) (omega_pos n),
    fun i => (h.ricciFlat i).le_ballRatio (h.le_vol i)⟩
  have h1 := (h.le_vol 0).trans (measure_mono ball_subset_closedBall)
  exact (h.ricciFlat 0).vol_closedBall_ne_top (p 0) 1 (top_le_iff.1 (hv ▸ h1))

/-- The quotients of volumes at the images of a point are bounded below, for all radii `≤ R`. -/
theorem exists_forall_le_ballRatio (h : IsNoncollapsedPointedLimit n M p x f v) (hn : 0 < n) (z : X)
    (R : ℝ) : ∃ δ > 0, ∀ i, ∀ s ∈ Ioc 0 R, δ ≤ ballRatio n (vol n (M i)) (f i z) s := by
  obtain ⟨δ, hδ, h1⟩ := h.exists_le_ballRatio
  obtain ⟨D, hD⟩ := (h.isPointedLimit.tendsto_dist x z).bddAbove_range
  have hD' : ∀ i, dist (p i) (f i z) ≤ D := fun i =>
    (h.isPointedLimit.2.1 i) ▸ hD (mem_range_self i)
  have hS : 0 < max (1 + D) R := lt_max_of_lt_left
    (add_pos_of_pos_of_nonneg one_pos (dist_nonneg.trans (hD' 0)))
  refine ⟨δ * (1 / max (1 + D) R) ^ n, by positivity, fun i s hs => le_trans ?_
    ((h.ricciFlat i).mul_le_ballRatio hn (p := p i) one_pos
      ((add_le_add_right (hD' i) 1).trans (le_max_left _ R)) hs.1 (hs.2.trans (le_max_right _ _)))⟩
  gcongr
  exact h1 i

/-- **Change of the base point.** -/
theorem of_point (h : IsNoncollapsedPointedLimit n M p x f v) (hn : 0 < n) (z : X) :
    ∃ v', IsNoncollapsedPointedLimit n M (fun i => f i z) z f v' := by
  obtain ⟨δ, hδ, h1⟩ := h.exists_forall_le_ballRatio hn z 1
  exact (h.isPointedLimit.of_point z).exists_isNoncollapsed hn h.ricciFlat hδ fun i =>
    h1 i 1 (right_mem_Ioc.2 one_pos)

/-- **A tangent cone of a non-collapsed limit is a non-collapsed limit** of the manifolds `M (i j)`
with the distance divided by `r j`. If a property `P j i` holds for every `j` and all large `i`, the
subsequence can be chosen with `P j (i j)`. -/
theorem exists_rescaled (h : IsNoncollapsedPointedLimit n M p x f v) (hn : 0 < n) {z : X}
    {Y : Type w'} [MetricSpace Y] [ProperSpace Y] {y : Y} {r : ℕ → ℝ}
    [∀ j, Fact (0 < (r j)⁻¹)] {g : ℕ → Y → X} (hg : IsTangentSequence z y r g) {P : ℕ → ℕ → Prop}
    (hP : ∀ j, ∀ᶠ i in atTop, P j i) :
    ∃ (i : ℕ → ℕ) (v' : ℝ≥0∞), StrictMono i ∧ (∀ j, P j (i j)) ∧
      IsNoncollapsedPointedLimit n (fun j => Rescaled (r j)⁻¹ (M (i j)))
        (fun j => toRescaled (r j)⁻¹ (M (i j)) (f (i j) z)) y
        (fun j b => toRescaled (r j)⁻¹ (M (i j)) (f (i j) (g j b))) v' := by
  obtain ⟨i, hi, hiP, h1⟩ := h.isPointedLimit.exists_rescaled hg hP
  obtain ⟨R, hR⟩ := hg.tendsto_zero.bddAbove_range
  obtain ⟨δ, hδ, h2⟩ := h.exists_forall_le_ballRatio hn z R
  obtain ⟨v', h3⟩ := h1.exists_isNoncollapsed hn (fun j => (h.ricciFlat (i j)).rescaled) hδ
    fun j => by
      rw [Rescaled.ballRatio_eq_div, one_div, inv_inv]
      exact h2 (i j) (r j) ⟨hg.pos j, hR (mem_range_self j)⟩
  exact ⟨i, v', hi, hiP, h3⟩

variable [MeasurableSpace X] [BorelSpace X]

/-- The quotients of volumes converge. -/
theorem tendsto_ballRatio (h : IsNoncollapsedPointedLimit n M p x f v) (hn : 0 < n)
    (colding : ColdingVolumePointed.{w, w'} n) (z : X) {r : ℝ} (hr : 0 < r) :
    Tendsto (fun i => ballRatio n (vol n (M i)) (f i z) r) atTop
      (𝓝 (ballRatio n (vol n X) z r)) :=
  (tendsto_ballRatio_of_isPointedLimit hn colding h.ricciFlat h.isPointedLimit h.pos h.le_vol z
    hr).2

/-- The volumes of balls of the limit are finite. -/
theorem vol_closedBall_ne_top (h : IsNoncollapsedPointedLimit n M p x f v) (hn : 0 < n)
    (colding : ColdingVolumePointed.{w, w'} n) (z : X) {r : ℝ} (hr : 0 < r) :
    vol n X (closedBall z r) ≠ ⊤ :=
  (tendsto_ballRatio_of_isPointedLimit hn colding h.ricciFlat h.isPointedLimit h.pos h.le_vol z
    hr).1

/-- The quotient of volumes does not increase, also in the limit. -/
theorem antitoneOn_ballRatio (h : IsNoncollapsedPointedLimit n M p x f v) (hn : 0 < n)
    (colding : ColdingVolumePointed.{w, w'} n) (z : X) :
    AntitoneOn (ballRatio n (vol n X) z) (Ioi 0) := fun _ hr _ hs hrs =>
  le_of_tendsto_of_tendsto' (h.tendsto_ballRatio hn colding z hs)
    (h.tendsto_ballRatio hn colding z hr) fun i =>
      (h.ricciFlat i).antitoneOn_ballRatio hn (f i z) hr hs hrs

/-- **The quotients of volumes of a tangent cone** are the limits of those of the space, for the
points `g j b` that converge to `b` and the radii `ρ r j`. -/
theorem tendsto_ballRatio_tangentSequence (h : IsNoncollapsedPointedLimit n M p x f v) (hn : 0 < n)
    (colding : ColdingVolumePointed.{w, w'} n) {z : X} {Y : Type w'} [MetricSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] [ProperSpace Y] {y : Y} {r : ℕ → ℝ} {g : ℕ → Y → X}
    (hg : IsTangentSequence z y r g) (b : Y) {ρ : ℝ} (hρ : 0 < ρ) :
    Tendsto (fun j => ballRatio n (vol n X) (g j b) (ρ * r j)) atTop
      (𝓝 (ballRatio n (vol n Y) b ρ)) := by
  have : ∀ j, Fact (0 < (r j)⁻¹) := fun j => ⟨inv_pos.2 (hg.pos j)⟩
  obtain ⟨i, v', -, h1, h2⟩ := h.exists_rescaled hn hg
    (P := fun j i => dist (ballRatio n (vol n (M i)) (f i (g j b)) (ρ * r j))
      (ballRatio n (vol n X) (g j b) (ρ * r j)) < 1 / (j + 1 : ℝ)) fun j =>
    (h.tendsto_ballRatio hn colding (g j b) (mul_pos hρ (hg.pos j))).eventually_mem
      (ball_mem_nhds _ (show (0 : ℝ) < 1 / (j + 1 : ℝ) by positivity))
  have h3 := h2.tendsto_ballRatio hn colding b hρ
  simp only [Rescaled.ballRatio_eq_div, div_inv_eq_mul] at h3
  exact tendsto_of_tendsto_of_dist h3 (squeeze_zero (fun _ => dist_nonneg)
    (fun j => (h1 j).le) tendsto_one_div_add_atTop_nhds_zero_nat)

/-- **The quotient of volumes of a tangent cone, round its vertex, is the density.** -/
theorem ballRatio_tangentCone (h : IsNoncollapsedPointedLimit n M p x f v) (hn : 0 < n)
    (colding : ColdingVolumePointed.{w, w'} n) {z : X} {Y : Type w'} [MetricSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] {y : Y} (hY : IsTangentCone z y) {d : ℝ}
    (hd : HasDensityAt n (vol n X) z d) {r : ℝ} (hr : 0 < r) :
    ballRatio n (vol n Y) y r = d := by
  obtain ⟨_, s, g, hg⟩ := hY
  have h1 := h.tendsto_ballRatio_tangentSequence hn colding hg y hr
  simp only [hg.map_base] at h1
  have h2 : Tendsto (fun j => r * s j) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, .of_forall fun j => mul_pos hr (hg.pos j)⟩
    simpa using hg.tendsto_zero.const_mul r
  exact tendsto_nhds_unique h1 ((hasDensityAt_iff.1 hd).comp h2)

/-- Every point of a non-collapsed limit has a positive density. -/
theorem density_pos (h : IsNoncollapsedPointedLimit n M p x f v) (hn : 0 < n)
    (colding : ColdingVolumePointed.{w, w'} n) {z : X} {d : ℝ}
    (hd : HasDensityAt n (vol n X) z d) : 0 < d := by
  obtain ⟨δ, hδ, h1⟩ := h.exists_forall_le_ballRatio hn z 1
  have h2 : δ ≤ ballRatio n (vol n X) z 1 :=
    ge_of_tendsto' (h.tendsto_ballRatio hn colding z one_pos) fun i =>
      h1 i 1 (right_mem_Ioc.2 one_pos)
  exact hδ.trans_le (h2.trans
    (ballRatio_le_of_hasDensityAt (h.antitoneOn_ballRatio hn colding z) hd one_pos))

/-- **The density of the vertex is the smallest one**, if the quotient of volumes round `z` is
constant. -/
theorem le_density (h : IsNoncollapsedPointedLimit n M p x f v) (hn : 0 < n)
    (colding : ColdingVolumePointed.{w, w'} n) {z c : X} {d d' : ℝ}
    (hd : ∀ r > 0, ballRatio n (vol n X) z r = d) (hc : HasDensityAt n (vol n X) c d') :
    d ≤ d' := by
  have h1 : Tendsto (fun s : ℝ => d * (s / (s + dist z c)) ^ n) atTop (𝓝 (d * 1 ^ n)) := by
    refine tendsto_const_nhds.mul (Tendsto.pow ?_ n)
    have h2 : Tendsto (fun s : ℝ => 1 - dist z c / (s + dist z c)) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop
        (tendsto_atTop_add_const_right _ _ tendsto_id))
    rw [sub_zero] at h2
    refine h2.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with s hs
    have h3 : s + dist z c ≠ 0 := (add_pos_of_pos_of_nonneg hs dist_nonneg).ne'
    field_simp
    ring
  rw [one_pow, mul_one] at h1
  refine le_of_tendsto h1 ?_
  filter_upwards [eventually_gt_atTop 0] with s hs
  have hs' : 0 < s + dist z c := add_pos_of_pos_of_nonneg hs dist_nonneg
  have h2 := MetricMeasure.ballRatio_mul_le n (p := z) (q := c) hs le_rfl
    (h.vol_closedBall_ne_top hn colding c hs')
  rw [hd s hs] at h2
  exact h2.trans (ballRatio_le_of_hasDensityAt (h.antitoneOn_ballRatio hn colding c) hc hs')

end IsNoncollapsedPointedLimit

end limit

/-! ### Limits of closed manifolds with holonomy `G₂` -/

variable {X Y : Type} [MetricSpace X] [MetricSpace Y]

/-- The density of a regular point is `1`. -/
theorem IsRegularPoint.hasDensityAt {n : ℕ} (_ : 0 < n) [MeasurableSpace X] [BorelSpace X] {x : X}
    (h : IsRegularPoint n x) : HasDensityAt n (vol n X) x 1 := h.hasDensityAt_vol

/-- A closed manifold with holonomy group `G₂` is such a limit, of the constant sequence. -/
theorem IsClosedG2.isG2Limit (h : IsClosedG2 X) (x : X) : IsG2Limit X x := by
  let : MeasurableSpace X := borel X
  have : BorelSpace X := ⟨rfl⟩
  obtain ⟨v, hv⟩ := (bonanTorsionFree X h.isClosedTorsionFreeG2).isCompleteRicciFlat
    |>.exists_isNoncollapsed (by norm_num) x
  exact ⟨_, _, _, inferInstance, _, _, v, fun _ => h, hv⟩

/-- The base point can be changed. -/
theorem IsG2Limit.of_point {x : X} (h : IsG2Limit X x) (z : X) : IsG2Limit X z := by
  obtain ⟨M, _, _, _, p, f, v, hM, h1⟩ := h
  obtain ⟨v', h2⟩ := h1.of_point (by norm_num) z
  exact ⟨M, inferInstance, inferInstance, inferInstance, _, f, v', hM, h2⟩

/-- **A tangent cone of a limit is a limit**, of the rescaled manifolds. -/
theorem IsG2Limit.of_isTangentCone {x z : X} (h : IsG2Limit X x) {y : Y} (hY : IsTangentCone z y) :
    IsG2Limit Y y := by
  obtain ⟨M, _, _, _, p, f, v, hM, h1⟩ := h
  obtain ⟨_, r, g, hg⟩ := hY
  have : ∀ j, Fact (0 < (r j)⁻¹) := fun j => ⟨inv_pos.2 (hg.pos j)⟩
  obtain ⟨i, v', -, -, h2⟩ := h1.exists_rescaled (by norm_num) hg (P := fun _ _ => True)
    fun _ => .of_forall fun _ => trivial
  exact ⟨_, inferInstance, inferInstance, inferInstance, _, _, v', fun j => (hM (i j)).rescaled, h2⟩

/-- The same after several steps. -/
theorem IsG2Limit.of_isIteratedCone {x : X} (h : IsG2Limit X x) {y : Y}
    (hY : IsIteratedCone x Y y) : IsG2Limit Y y := by
  induction hY with
  | tangent h1 => exact h.of_isTangentCone h1
  | step _ h2 ih => exact ih.of_isTangentCone h2

/-- Tangent cones exist. -/
theorem IsG2Limit.exists_isTangentCone {x : X} (h : IsG2Limit X x) (z : X) :
    ∃ (Y : Type) (_ : MetricSpace Y) (y : Y), IsTangentCone z y := by
  obtain ⟨M, _, _, _, p, f, v, hM, h1⟩ := h
  exact h1.isPointedLimit.exists_isTangentCone (by norm_num) h1.ricciFlat z

section volume

variable [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]

/-- **The quotient of volumes of a tangent cone, round its vertex, is the density.** -/
theorem IsG2Limit.ballRatio_tangentCone (colding : ColdingVolumePointed.{0, 0} 7) {x z : X}
    (h : IsG2Limit X x) {y : Y} (hY : IsTangentCone z y) {d : ℝ}
    (hd : HasDensityAt 7 (vol 7 X) z d) {r : ℝ} (hr : 0 < r) : ballRatio 7 (vol 7 Y) y r = d := by
  obtain ⟨M, _, _, _, p, f, v, hM, h1⟩ := h
  exact h1.ballRatio_tangentCone (by norm_num) colding hY hd hr

/-- **The density of the vertex is the smallest one.** -/
theorem IsG2Limit.le_density (colding : ColdingVolumePointed.{0, 0} 7) {y : Y}
    (h : IsG2Limit Y y) {d d' : ℝ} (hd : ∀ r > 0, ballRatio 7 (vol 7 Y) y r = d) {c : Y}
    (hc : HasDensityAt 7 (vol 7 Y) c d') : d ≤ d' := by
  obtain ⟨M, _, _, _, p, f, v, hM, h1⟩ := h
  exact h1.le_density (by norm_num) colding hd hc

/-- Every point of a limit has a positive density, and it is at most `1 - 2.9·10⁻⁷` if the point is
singular. -/
theorem IsG2Limit.exists_hasDensityAt (colding : ColdingVolumePointed.{0, 0} 7)
    (regular : AndersonRegular.{0, 0} 7) {x : X} (h : IsG2Limit X x) (z : X) :
    ∃ d, HasDensityAt 7 (vol 7 X) z d ∧ 0 < d ∧ (¬ IsRegularPoint 7 z → d ≤ 1 - gap) := by
  obtain ⟨M, _, _, _, p, f, v, hM, h1⟩ := h
  obtain ⟨d, hd, h2⟩ := corollary_6_13_b colding regular h1.ricciFlat h1.isPointedLimit h1.pos
    h1.le_vol z
  exact ⟨d, hd, h1.density_pos (by norm_num) colding hd, h2⟩

/-! ### The last cone -/

/-- **A tangent cone at a singular point** `z`: it is a metric cone, its vertex is singular, and the
quotients of volumes round the vertex are the density of `z`. -/
theorem IsG2Limit.exists_singular_tangentCone (colding : ColdingVolumePointed.{0, 0} 7)
    (regular : AndersonRegular.{0, 0} 7) (cone : TangentConeIsCone.{0, 0} 7) {x z : X}
    (h : IsG2Limit X x) (hz : ¬ IsRegularPoint 7 z) {d : ℝ}
    (hd : HasDensityAt 7 (vol 7 X) z d) :
    ∃ (T : Type) (_ : MetricSpace T) (_ : MeasurableSpace T) (_ : BorelSpace T) (t : T) (W : Type)
      (_ : MetricSpace W), IsTangentCone z t ∧ IsConeProduct 0 W t ∧ ¬ IsRegularPoint 7 t ∧
        ∀ r > 0, ballRatio 7 (vol 7 T) t r = d := by
  obtain ⟨T, _, t, ht⟩ := h.exists_isTangentCone z
  let : MeasurableSpace T := borel T
  have : BorelSpace T := ⟨rfl⟩
  have h1 : ∀ r > 0, ballRatio 7 (vol 7 T) t r = d := fun r hr =>
    h.ballRatio_tangentCone colding ht hd hr
  have h2 : ¬ IsRegularPoint 7 t := fun h2 => by
    obtain ⟨d', hd', -, h3⟩ := h.exists_hasDensityAt colding regular z
    have h4 := tendsto_nhds_unique hd hd'
    have h5 := h2.eq_one_of_ballRatio h1
    linarith [h3 hz, gap_pos]
  obtain ⟨M, _, _, _, p, f, v, hM, h3⟩ := h
  obtain ⟨W, _, hW⟩ := cone (by norm_num) M p X x f v h3 z T t ht
  exact ⟨T, inferInstance, inferInstance, inferInstance, t, W, inferInstance, ht, hW, h2, h1⟩

/-- `k` is at most `3` for a limit `ℝᵏ × C(Z)` with a singular vertex. -/
theorem IsG2Limit.le_three (cheeger_naber : CheegerNaber.{0, 0} 7) {y : Y} (h : IsG2Limit Y y)
    (hy : ¬ IsRegularPoint 7 y) {k : ℕ} {Z : Type} [MetricSpace Z]
    {φ : EuclideanSpace ℝ (Fin k) × ℝ × Z → Y} (hφ : IsConeParam k Z φ y) : k ≤ 3 := by
  obtain ⟨M, _, _, _, p, f, v, hM, h1⟩ := h
  have h2 := (hφ.le_dimH_singular hy).trans (cheeger_naber M p Y y f v h1)
  exact_mod_cast h2

/-- **One more line splits off**: if `ℝᵏ × C(Z)` is a limit and `c = φ (a, r, z)`, `r > 0`, is a
singular point, a tangent cone at `c` is `ℝᵏ⁺¹ × C(Z')` with a singular vertex. -/
theorem IsG2Limit.exists_succ (colding : ColdingVolumePointed.{0, 0} 7)
    (regular : AndersonRegular.{0, 0} 7) (cone : TangentConeIsCone.{0, 0} 7)
    (cheeger_naber : CheegerNaber.{0, 0} 7) {y : Y} (h : IsG2Limit Y y)
    (hy : ¬ IsRegularPoint 7 y) {k : ℕ} {Z : Type} [MetricSpace Z]
    {φ : EuclideanSpace ℝ (Fin k) × ℝ × Z → Y} (hφ : IsConeParam k Z φ y)
    {a : EuclideanSpace ℝ (Fin k)} {r : ℝ} (hr : 0 < r) {z : Z}
    (hc : ¬ IsRegularPoint 7 (φ (a, r, z))) {d : ℝ}
    (hd : HasDensityAt 7 (vol 7 Y) (φ (a, r, z)) d) :
    ∃ (T : Type) (_ : MetricSpace T) (_ : MeasurableSpace T) (_ : BorelSpace T) (t : T) (Z' : Type)
      (_ : MetricSpace Z') (φ' : EuclideanSpace ℝ (Fin (k + 1)) × ℝ × Z' → T),
      IsTangentCone (φ (a, r, z)) t ∧ IsConeParam (k + 1) Z' φ' t ∧ ¬ IsRegularPoint 7 t ∧
        ∀ r > 0, ballRatio 7 (vol 7 T) t r = d := by
  obtain ⟨T, _, _, _, t, W, _, ht, hW, hsing, h1⟩ :=
    h.exists_singular_tangentCone colding regular cone hc hd
  obtain ⟨S, _, s, e, he, hb, hdist⟩ := hφ.exists_prod_of_isTangentCone hr ht
  rcases hW.of_prod he hb hdist with ⟨Z', _, φ', h2⟩ | h2
  · exact ⟨T, inferInstance, inferInstance, inferInstance, t, Z', inferInstance, φ', ht, h2, hsing,
      h1⟩
  · -- `T = ℝᵏ⁺¹` has no `7`-dimensional volume
    have h3 : Isometry fun b => (e b).1 := Isometry.of_dist_eq fun b b' => by
      rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, hdist, Subsingleton.elim (e b).2 (e b').2, dist_self]
      ring
    have h4 := h.le_three cheeger_naber hy hφ
    have h5 := h1 1 one_pos
    obtain ⟨d', hd', h6, -⟩ := h.exists_hasDensityAt colding regular (φ (a, r, z))
    rw [ballRatio, measureReal_def, h3.vol_eq_zero (by omega), ENNReal.toReal_zero, zero_div,
      tendsto_nhds_unique hd hd'] at h5
    exact absurd h5 h6.ne

/-- **The last cone.** From a singular point one reaches a cone `ℝᵏ × C(Z)`, `k ≤ 3`, that has
no singular points outside `ℝᵏ × {o}`, and whose vertex is singular and has at least the density of
the point. The proof takes the greatest `k`. -/
theorem IsG2Limit.exists_last_cone (colding : ColdingVolumePointed.{0, 0} 7)
    (regular : AndersonRegular.{0, 0} 7) (cone : TangentConeIsCone.{0, 0} 7)
    (cheeger_naber : CheegerNaber.{0, 0} 7) {x₀ x : X} (h : IsG2Limit X x₀)
    (hx : ¬ IsRegularPoint 7 x) {d : ℝ} (hd : HasDensityAt 7 (vol 7 X) x d) :
    ∃ (k : ℕ) (Y : Type) (_ : MetricSpace Y) (_ : MeasurableSpace Y) (_ : BorelSpace Y) (y : Y)
      (Z : Type) (_ : MetricSpace Z) (φ : EuclideanSpace ℝ (Fin k) × ℝ × Z → Y) (d' : ℝ),
      k ≤ 3 ∧ IsIteratedCone x Y y ∧ IsConeParam k Z φ y ∧ ¬ IsRegularPoint 7 y ∧
      (∀ a r z, 0 < r → IsRegularPoint 7 (φ (a, r, z))) ∧
      (∀ r > 0, ballRatio 7 (vol 7 Y) y r = d') ∧ d ≤ d' ∧ d' ≤ 1 - gap := by
  -- the numbers `k` of the cones that are reached
  let P : Set ℕ := {k | ∃ (Y : Type) (_ : MetricSpace Y) (_ : MeasurableSpace Y)
    (_ : BorelSpace Y) (y : Y) (Z : Type) (_ : MetricSpace Z)
    (φ : EuclideanSpace ℝ (Fin k) × ℝ × Z → Y) (d' : ℝ), IsIteratedCone x Y y ∧
      IsConeParam k Z φ y ∧ ¬ IsRegularPoint 7 y ∧ (∀ r > 0, ballRatio 7 (vol 7 Y) y r = d') ∧
      d ≤ d'}
  have h' := h.of_point x
  have h0 : 0 ∈ P := by
    obtain ⟨T, _, _, _, t, W, _, ht, ⟨φ, hW⟩, h1, h2⟩ :=
      h.exists_singular_tangentCone colding regular cone hx hd
    exact ⟨T, inferInstance, inferInstance, inferInstance, t, W, inferInstance, φ, d, .tangent ht,
      hW, h1, h2, le_rfl⟩
  have h3 : ∀ k ∈ P, k ≤ 3 := by
    rintro k ⟨Y, _, _, _, y, Z, _, φ, d', h1, h2, h3, -, -⟩
    exact (h'.of_isIteratedCone h1).le_three cheeger_naber h3 h2
  have hbdd : BddAbove P := ⟨3, h3⟩
  have hk := Nat.sSup_mem ⟨0, h0⟩ hbdd
  obtain ⟨Y, _, _, _, y, Z, _, φ, d', h4, h5, h6, h7, h8⟩ := hk
  have hY := h'.of_isIteratedCone h4
  have hy : HasDensityAt 7 (vol 7 Y) y d' := by
    refine hasDensityAt_iff.2 (tendsto_const_nhds.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with r hr using (h7 r hr).symm
  refine ⟨sSup P, Y, inferInstance, inferInstance, inferInstance, y, Z, inferInstance, φ, d',
    h3 _ (Nat.sSup_mem ⟨0, h0⟩ hbdd), h4, h5, h6, fun a r z hr => ?_, h7, h8, ?_⟩
  · by_contra hc
    obtain ⟨d'', hd'', -, -⟩ := hY.exists_hasDensityAt colding regular (φ (a, r, z))
    obtain ⟨T, _, _, _, t, Z', _, φ', h9, h10, h11, h12⟩ :=
      hY.exists_succ colding regular cone cheeger_naber h6 h5 hr hc hd''
    have h13 : sSup P + 1 ∈ P := ⟨T, inferInstance, inferInstance, inferInstance, t, Z',
      inferInstance, φ', d'', h4.step h9, h10, h11, h12, h8.trans (hY.le_density colding h7 hd'')⟩
    exact absurd (le_csSup hbdd h13) (by omega)
  · obtain ⟨e, he, -, h9⟩ := hY.exists_hasDensityAt colding regular y
    exact (tendsto_nhds_unique hy he).trans_le (h9 h6)

end volume

end
