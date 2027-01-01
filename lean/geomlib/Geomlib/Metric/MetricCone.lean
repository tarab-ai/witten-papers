/-
Copyright (c) 2027 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Metric.TangentCone
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Metric cones

The metric cone `C(Z)` over a metric space `Z` of diameter at most `π` has the points `(r, z)`,
`r ≥ 0`, and the distance `d² = r² + r'² - 2 r r' cos d(z, z')`. We describe the products
`ℝᵏ × C(Z)` by coordinates and prove what is needed for the process of repeated tangent cones.

## Main definitions

* `IsConeParam k Z φ y`: the space `Y` is `ℝᵏ × C(Z)` with the vertex `y` and the coordinates `φ`.
* `IsConeProduct k Z y`: there are such coordinates.

## Main statements

* `IsConeParam.compactSpace`: if `ℝᵏ × C(Z)` is proper, `Z` is compact.
* `IsConeParam.exists_isometryEquiv`: the points of the factor `ℝᵏ` are equivalent under isometries.
* `IsConeParam.le_dimH_singular`: if the vertex is singular, the singular set has at least the
  dimension `k`.
* `IsTangentSequence.exists_tendsto`: points near `x` have a limit in the tangent cone.
* `IsConeParam.exists_prod_of_isTangentCone`: a tangent cone at a point outside the factor `ℝᵏ` is a
  product `ℝᵏ⁺¹ × S`.
* `IsConeProduct.of_prod`: a metric cone that is a product `ℝʲ × S`, with the vertex at `(0, s)`, is
  `ℝʲ × C(Z')`, or `S` is a point.

The example `ℝᵏ × ℝᵐ⁺¹ = ℝᵏ × C(Sᵐ)` is `UnitSphere.isConeParam` in
`Geomlib/Manifold/Riemannian/ConeVolume.lean`.

## References

* D. Burago, Yu. Burago, S. Ivanov, *A Course in Metric Geometry*, Section 3.6.
-/

open Set Filter Metric
open scoped ENNReal NNReal Topology

noncomputable section

universe w w'

/-- **`Y = ℝᵏ × C(Z)`** with the vertex `y` and the coordinates `φ`: the points are `φ (a, r, z)`,
`r ≥ 0`, with `d² = |a - a'|² + r² + r'² - 2 r r' cos d(z, z')`. The condition `d ≤ π` on `Z` is a
part of the definition: greater distances of `Z` are not seen by the cone. -/
structure IsConeParam (k : ℕ) (Z : Type*) [MetricSpace Z] {Y : Type*} [MetricSpace Y]
    (φ : EuclideanSpace ℝ (Fin k) × ℝ × Z → Y) (y : Y) : Prop where
  dist_le_pi : ∀ z z' : Z, dist z z' ≤ Real.pi
  exists_eq : ∀ c, ∃ a r z, 0 ≤ r ∧ φ (a, r, z) = c
  map_zero : ∀ z, φ (0, 0, z) = y
  dist_sq : ∀ a a' r r' z z', 0 ≤ r → 0 ≤ r' → dist (φ (a, r, z)) (φ (a', r', z')) ^ 2 =
    dist a a' ^ 2 + r ^ 2 + r' ^ 2 - 2 * r * r' * Real.cos (dist z z')

/-- **`Y = ℝᵏ × C(Z)`** with the vertex `y`. -/
def IsConeProduct (k : ℕ) (Z : Type*) [MetricSpace Z] {Y : Type*} [MetricSpace Y] (y : Y) : Prop :=
  ∃ φ : EuclideanSpace ℝ (Fin k) × ℝ × Z → Y, IsConeParam k Z φ y

/-! ### The distance in coordinates -/

namespace IsConeParam

variable {k : ℕ} {Z Y : Type*} [MetricSpace Z] [MetricSpace Y]
  {φ : EuclideanSpace ℝ (Fin k) × ℝ × Z → Y} {y : Y} {a a' : EuclideanSpace ℝ (Fin k)}
  {r r' : ℝ} {z z' : Z}

/-- The distance as a sum of three terms that are not negative. -/
theorem dist_sq_eq (h : IsConeParam k Z φ y) (hr : 0 ≤ r) (hr' : 0 ≤ r') :
    dist (φ (a, r, z)) (φ (a', r', z')) ^ 2 =
      dist a a' ^ 2 + (r - r') ^ 2 + 2 * (r * r') * (1 - Real.cos (dist z z')) := by
  rw [h.dist_sq a a' r r' z z' hr hr']
  ring

theorem dist_zero_one_sq (h : IsConeParam k Z φ y) :
    dist (φ (a, 1, z)) (φ (a, 1, z')) ^ 2 = 2 * (1 - Real.cos (dist z z')) := by
  rw [h.dist_sq_eq zero_le_one zero_le_one, dist_self]
  ring

/-- The distance in terms of the points `φ (0, 1, z)`, the copy of `Z` with the distance of
chords. -/
theorem dist_sq_eq_chord (h : IsConeParam k Z φ y) (hr : 0 ≤ r) (hr' : 0 ≤ r') :
    dist (φ (a, r, z)) (φ (a', r', z')) ^ 2 = dist a a' ^ 2 + (r - r') ^ 2 +
      r * r' * dist (φ (0, 1, z)) (φ (0, 1, z')) ^ 2 := by
  rw [h.dist_sq_eq hr hr', h.dist_zero_one_sq]
  ring

/-- The distance from the vertex. -/
theorem dist_vertex_sq (h : IsConeParam k Z φ y) (hr : 0 ≤ r) :
    dist (φ (a, r, z)) y ^ 2 = ‖a‖ ^ 2 + r ^ 2 := by
  rw [← h.map_zero z, h.dist_sq_eq hr le_rfl, dist_zero_right]
  ring

/-- Chord and arc: `d(φ(a, 1, z), φ(a, 1, z')) = 2 sin (d(z, z') / 2)`. -/
theorem dist_one_eq (h : IsConeParam k Z φ y) :
    dist (φ (a, 1, z)) (φ (a, 1, z')) = 2 * Real.sin (dist z z' / 2) := by
  have h1 : 0 ≤ Real.sin (dist z z' / 2) := Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
    (by linarith [h.dist_le_pi z z', Real.pi_pos])
  have h2 := Real.cos_two_mul (dist z z' / 2)
  rw [mul_div_cancel₀ _ (two_ne_zero' ℝ)] at h2
  rw [← sq_eq_sq₀ dist_nonneg (by positivity), h.dist_zero_one_sq, h2, mul_pow, Real.sin_sq]
  ring

theorem eq_of_cos_dist (h : IsConeParam k Z φ y) (hz : Real.cos (dist z z') = 1) : z = z' := by
  have h1 := Real.injOn_cos ⟨dist_nonneg, h.dist_le_pi z z'⟩ ⟨le_rfl, Real.pi_pos.le⟩
    (hz.trans Real.cos_zero.symm)
  exact dist_eq_zero.1 h1

/-- The coordinates `a` and `r` are unique. -/
theorem eq_and_eq (h : IsConeParam k Z φ y) (hr : 0 ≤ r) (hr' : 0 ≤ r')
    (he : φ (a, r, z) = φ (a', r', z')) : a = a' ∧ r = r' := by
  have h1 := h.dist_sq_eq (a := a) (a' := a') (z := z) (z' := z') hr hr'
  rw [he, dist_self] at h1
  have h2 := mul_nonneg (mul_nonneg zero_le_two (mul_nonneg hr hr'))
    (sub_nonneg.2 (Real.cos_le_one (dist z z')))
  have h3 := sq_nonneg (dist a a')
  have h4 := sq_nonneg (r - r')
  constructor
  · exact dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (by linarith))
  · exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (by linarith))

/-- Outside the factor `ℝᵏ` all coordinates are unique. -/
theorem eq_and_eq_and_eq (h : IsConeParam k Z φ y) (hr : 0 < r) (hr' : 0 ≤ r')
    (he : φ (a, r, z) = φ (a', r', z')) : a = a' ∧ r = r' ∧ z = z' := by
  obtain ⟨rfl, rfl⟩ := h.eq_and_eq hr.le hr' he
  refine ⟨rfl, rfl, h.eq_of_cos_dist ?_⟩
  have h1 := h.dist_sq_eq (a := a) (a' := a) (z := z) (z' := z') hr.le hr.le
  rw [he, dist_self, dist_self, sub_self] at h1
  have h2 : 0 < r * r := mul_pos hr hr
  nlinarith

/-- On the factor `ℝᵏ` the coordinate `z` plays no role. -/
theorem apply_zero (h : IsConeParam k Z φ y) (a : EuclideanSpace ℝ (Fin k)) (z z' : Z) :
    φ (a, 0, z) = φ (a, 0, z') := by
  rw [← dist_eq_zero, ← sq_eq_zero_iff, h.dist_sq_eq le_rfl le_rfl, dist_self]
  ring

/-- The factor `ℝᵏ` is embedded isometrically. -/
theorem isometry_apply_zero (h : IsConeParam k Z φ y) (z : Z) :
    Isometry fun a : EuclideanSpace ℝ (Fin k) => φ (a, 0, z) := by
  refine Isometry.of_dist_eq fun a a' => ?_
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, h.dist_sq_eq le_rfl le_rfl]
  ring

/-- `Z` is not empty. -/
theorem nonempty (h : IsConeParam k Z φ y) : Nonempty Z := by
  obtain ⟨_, _, z, _⟩ := h.exists_eq y
  exact ⟨z⟩

/-- The copy `φ (0, 1, z)` of `Z` is at most `1`-Lipschitz … -/
theorem dist_one_le (h : IsConeParam k Z φ y) :
    dist (φ (a, 1, z)) (φ (a, 1, z')) ≤ dist z z' := by
  rw [h.dist_one_eq]
  linarith [Real.sin_le (x := dist z z' / 2) (by positivity)]

/-- … and its inverse is `π / 2`-Lipschitz. -/
theorem dist_le_dist_one (h : IsConeParam k Z φ y) :
    dist z z' ≤ Real.pi / 2 * dist (φ (a, 1, z)) (φ (a, 1, z')) := by
  rw [h.dist_one_eq]
  have h1 := Real.mul_le_sin (x := dist z z' / 2) (by positivity)
    (by linarith [h.dist_le_pi z z'])
  have h2 := mul_le_mul_of_nonneg_left h1 Real.pi_pos.le
  rw [← mul_assoc, mul_div_cancel₀ _ Real.pi_pos.ne'] at h2
  linarith

end IsConeParam

/-! ### The space `Z` -/

/-- The space `Z` of a proper cone is compact. -/
theorem IsConeParam.compactSpace {k : ℕ} {Z Y : Type*} [MetricSpace Z] [MetricSpace Y]
    [ProperSpace Y] {φ : EuclideanSpace ℝ (Fin k) × ℝ × Z → Y} {y : Y} (h : IsConeParam k Z φ y) :
    CompactSpace Z := by
  have h1 : LipschitzWith 1 fun z : Z => φ (0, 1, z) := 
    LipschitzWith.mk_one fun z z' => h.dist_one_le
  have h2 : AntilipschitzWith ⟨Real.pi / 2, by positivity⟩ fun z : Z => φ (0, 1, z) :=
    AntilipschitzWith.of_le_mul_dist fun z z' => h.dist_le_dist_one
  have h3 : IsClosed (range fun z : Z => φ (0, 1, z)) := by
    refine isClosed_of_closure_subset fun c hc => ?_
    obtain ⟨a, r, z, hr, rfl⟩ := h.exists_eq c
    have h4 : ∀ ε > 0, ‖a‖ ^ 2 + (r - 1) ^ 2 < ε ^ 2 := fun ε hε => by
      obtain ⟨_, ⟨z', rfl⟩, h5⟩ := Metric.mem_closure_iff.1 hc ε hε
      have h6 := h.dist_sq_eq (a := a) (a' := 0) (z := z) (z' := z') hr zero_le_one
      have h7 := pow_lt_pow_left₀ h5 dist_nonneg two_ne_zero
      have h8 := mul_nonneg (mul_nonneg zero_le_two (mul_nonneg hr zero_le_one))
        (sub_nonneg.2 (Real.cos_le_one (dist z z')))
      rw [dist_zero_right] at h6
      linarith
    have h5 : ‖a‖ ^ 2 + (r - 1) ^ 2 = 0 := by
      refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (by positivity)
      have h6 := h4 √ε (Real.sqrt_pos.2 hε)
      rw [Real.sq_sqrt hε.le] at h6
      linarith
    have h6 : ‖a‖ = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by nlinarith [sq_nonneg (r - 1)])
    have h7 : r - 1 = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by nlinarith [sq_nonneg ‖a‖])
    exact ⟨z, by rw [norm_eq_zero.1 h6, sub_eq_zero.1 h7]⟩
  have h4 : Topology.IsClosedEmbedding fun z : Z => φ (0, 1, z) :=
    ⟨(h2.isUniformEmbedding h1.uniformContinuous).isEmbedding, h3⟩
  refine ⟨?_⟩
  have h5 := h4.isCompact_preimage (isCompact_closedBall y 1)
  convert h5
  refine (eq_univ_of_forall fun z => ?_).symm
  rw [mem_preimage, mem_closedBall, ← sq_le_sq₀ dist_nonneg zero_le_one,
    h.dist_vertex_sq zero_le_one]
  simp

/-! ### Translations -/

/-- The points `φ (a, 0, z)` of the factor `ℝᵏ` are all equivalent: there is an isometry that
moves `y` to such a point. -/
theorem IsConeParam.exists_isometryEquiv {k : ℕ} {Z Y : Type*} [MetricSpace Z] [MetricSpace Y]
    {φ : EuclideanSpace ℝ (Fin k) × ℝ × Z → Y} {y : Y} (h : IsConeParam k Z φ y)
    (a : EuclideanSpace ℝ (Fin k)) (z : Z) : ∃ e : Y ≃ᵢ Y, e y = φ (a, 0, z) := by
  choose A R W hR hφ using h.exists_eq
  let E : EuclideanSpace ℝ (Fin k) → Y → Y := fun b c => φ (A c + b, R c, W c)
  have hE : ∀ (b a' : EuclideanSpace ℝ (Fin k)) (r' : ℝ) (z' : Z), 0 ≤ r' →
      E b (φ (a', r', z')) = φ (a' + b, r', z') := by
    intro b a' r' z' hr'
    have h1 := h.dist_sq_eq (a := A (φ (a', r', z'))) (a' := a') (z := W (φ (a', r', z')))
      (z' := z') (hR (φ (a', r', z'))) hr'
    rw [hφ, dist_self] at h1
    rw [← dist_eq_zero, ← sq_eq_zero_iff, h.dist_sq_eq (hR _) hr', dist_add_right, ← h1]
    ring
  have hd : ∀ b, Isometry (E b) := fun b => Isometry.of_dist_eq fun c c' => by
    rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, h.dist_sq_eq (hR c) (hR c'), dist_add_right]
    conv_rhs => rw [← hφ c, ← hφ c', h.dist_sq_eq (hR c) (hR c')]
  have hi : ∀ b c, E (-b) (E b c) = c := fun b c => by
    rw [hE _ _ _ _ (hR c), add_neg_cancel_right, hφ]
  refine ⟨⟨⟨E a, E (-a), hi a, fun c => ?_⟩, hd a⟩, ?_⟩
  · simpa using hi (-a) c
  · change E a y = _
    rw [← h.map_zero z, hE _ _ _ _ le_rfl, zero_add]

/-- Isometries preserve regular points. -/
theorem IsRegularPoint.map_isometryEquiv {n : ℕ} {X Y : Type w} [MetricSpace X] [MetricSpace Y]
    {x : X} (h : IsRegularPoint n x) (e : X ≃ᵢ Y) : IsRegularPoint n (e x) := by
  obtain ⟨N, i1, i2, i3, i4, i5, i6, q, r, φ, hr, h1, h2, h3⟩ := h
  refine ⟨N, i1, i2, i3, i4, i5, i6, q, r, e ∘ φ, hr, congrArg e h1, ?_, fun a ha b hb => ?_⟩
  · rw [image_comp, h2, e.image_ball]
  · rw [Function.comp_apply, Function.comp_apply, e.dist_eq, h3 a ha b hb]

/-- If the vertex of `ℝᵏ × C(Z)` is singular, the singular set has at least the dimension
`k`. -/
theorem IsConeParam.le_dimH_singular {k n : ℕ} {Z Y : Type w} [MetricSpace Z] [MetricSpace Y]
    {φ : EuclideanSpace ℝ (Fin k) × ℝ × Z → Y} {y : Y} (h : IsConeParam k Z φ y)
    (hy : ¬ IsRegularPoint n y) : (k : ℝ≥0∞) ≤ dimH {c : Y | ¬ IsRegularPoint n c} := by
  obtain ⟨z⟩ := h.nonempty
  have h1 : (fun a : EuclideanSpace ℝ (Fin k) => φ (a, 0, z)) '' univ ⊆
      {c : Y | ¬ IsRegularPoint n c} := by
    rintro _ ⟨a, -, rfl⟩ hc
    obtain ⟨e, he⟩ := h.exists_isometryEquiv a z
    have h2 : IsRegularPoint n (e.symm (φ (a, 0, z))) := hc.map_isometryEquiv e.symm
    rw [← he, e.symm_apply_apply] at h2
    exact hy h2
  have h2 := dimH_mono h1
  rwa [(h.isometry_apply_zero z).dimH_image, Real.dimH_univ_eq_finrank,
    finrank_euclideanSpace_fin] at h2

/-! ### Tangent sequences along an ultrafilter -/

namespace IsTangentSequence

variable {X : Type w} {T : Type w'} [MetricSpace X] [MetricSpace T] {x : X} {t : T} {r : ℕ → ℝ}
  {h : ℕ → T → X}

/-- The rescaled distances converge. -/
theorem tendsto_dist (hh : IsTangentSequence x t r h) (b b' : T) :
    Tendsto (fun i => dist (h i b) (h i b') / r i) atTop (𝓝 (dist b b')) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hh.approx (max (dist b t) (dist b' t) + 1) (by positivity) ε hε] with i hi
  exact hi.1 b (mem_ball.2 (by linarith [le_max_left (dist b t) (dist b' t)])) b'
    (mem_ball.2 (by linarith [le_max_right (dist b t) (dist b' t)]))

/-- **Points of `X` near `x` have a limit in the tangent cone**, along an ultrafilter: if
`dist (c i) x ≤ C r i`, there is a point `b` with `dist (h i b) (c i) / r i → 0`. -/
theorem exists_tendsto [ProperSpace T] (hh : IsTangentSequence x t r h) {𝒰 : Ultrafilter ℕ}
    (h𝒰 : (𝒰 : Filter ℕ) ≤ atTop) {c : ℕ → X} {C : ℝ} (hc : ∀ᶠ i in 𝒰, dist (c i) x ≤ C * r i) :
    ∃ b : T, Tendsto (fun i => dist (h i b) (c i) / r i) 𝒰 (𝓝 0) := by
  set R : ℝ := |C| + 1 with hR
  have hR0 : 0 < R := by positivity
  -- points that are nearly as near to `c i` as possible
  have h1 : ∀ i, ∃ b ∈ ball t (R + 1), ∀ b' ∈ ball t (R + 1),
      dist (h i b) (c i) < dist (h i b') (c i) + r i / (i + 1) := by
    intro i
    have h2 : ((fun b => dist (h i b) (c i)) '' ball t (R + 1)).Nonempty :=
      ⟨_, mem_image_of_mem _ (mem_ball_self (by positivity))⟩
    have h3 : BddBelow ((fun b => dist (h i b) (c i)) '' ball t (R + 1)) :=
      ⟨0, by rintro _ ⟨b, -, rfl⟩; exact dist_nonneg⟩
    have h4 : 0 < r i / (i + 1) := div_pos (hh.pos i) (by positivity)
    obtain ⟨_, ⟨b, hb, rfl⟩, h5⟩ := Real.lt_sInf_add_pos h2 h4
    exact ⟨b, hb, fun b' hb' => h5.trans_le
      (add_le_add_left (csInf_le h3 (mem_image_of_mem _ hb')) _)⟩
  choose b hb hbmin using h1
  have h2 : Tendsto (fun i => dist (h i (b i)) (c i) / r i) 𝒰 (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    set δ : ℝ := min (ε / 2) 1 with hδ
    have hδ0 : 0 < δ := by positivity
    have h3 : ∀ᶠ i : ℕ in 𝒰, 1 / ((i : ℝ) + 1) < ε / 2 := h𝒰
      (tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const (half_pos hε))
    filter_upwards [hc, h𝒰 (hh.approx R hR0 δ hδ0), h3] with i hi1 hi2 hi3
    have hr := hh.pos i
    obtain ⟨b', hb', h4⟩ := hi2.2 (c i) (mem_ball.2 (by
      have := mul_le_mul_of_nonneg_right (le_abs_self C) hr.le
      rw [hR]
      linarith))
    have h5 := hbmin i b' (ball_subset_ball (by linarith [min_le_right (ε / 2) 1]) hb')
    rw [Real.dist_0_eq_abs, abs_of_nonneg (by positivity), div_lt_iff₀ hr]
    have h6 : r i / (i + 1) < ε / 2 * r i := by
      rw [div_eq_mul_one_div, mul_comm]
      gcongr
    have h7 : δ * r i ≤ ε / 2 * r i := by
      gcongr
      exact min_le_left _ _
    linarith
  -- the limit of these points
  obtain ⟨b₀, hb₀, h3⟩ := (isCompact_closedBall t (R + 1)).ultrafilter_le_nhds'
    (𝒰.map b)
    (.of_forall fun i => ball_subset_closedBall (hb i) : ∀ᶠ i in 𝒰, b i ∈ closedBall t (R + 1))
  have h4 : Tendsto b 𝒰 (𝓝 b₀) := h3
  refine ⟨b₀, ?_⟩
  have h5 : Tendsto (fun i => dist (h i b₀) (h i (b i)) / r i) 𝒰 (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [h𝒰 (hh.approx (R + 2) (by positivity) (ε / 2) (half_pos hε)),
      (Metric.tendsto_nhds.1 h4) (ε / 2) (half_pos hε)] with i hi1 hi2
    have h6 := hi1.1 b₀ (mem_ball.2 (by linarith [mem_closedBall.1 hb₀])) (b i)
      (ball_subset_ball (by linarith) (hb i))
    have hr := hh.pos i
    rw [Real.dist_0_eq_abs, abs_of_nonneg (by positivity)]
    rw [dist_comm] at hi2
    linarith [(abs_lt.1 h6).2]
  refine squeeze_zero (fun i => div_nonneg dist_nonneg (hh.pos i).le) (fun i => ?_)
    (by simpa using h5.add h2)
  rw [← add_div]
  exact div_le_div_of_nonneg_right (dist_triangle _ _ _) (hh.pos i).le

end IsTangentSequence

/-! ### The tangent cone outside the factor `ℝᵏ` -/

/-- **A criterion for products.** Let `u : T → V` and `D` be such that `d² = d(u, u')² + D²`, where
`D` satisfies the triangle inequality, and such that every `b` can be moved to every value of `u`
without changing `D`. Then `T = V × S`, where `S` is a fibre of `u`. -/
theorem exists_prod_of_dist_sq_eq {T V : Type*} [MetricSpace T] [MetricSpace V] {u : T → V}
    {D : T → T → ℝ} (h0 : ∀ b b', 0 ≤ D b b') (htri : ∀ b b' c, D b c ≤ D b b' + D b' c)
    (hd : ∀ b b', dist b b' ^ 2 = dist (u b) (u b') ^ 2 + D b b' ^ 2)
    (hu : ∀ b v, ∃ b', u b' = v ∧ D b b' = 0) (t : T) :
    ∃ π : T → {b // u b = u t}, π t = ⟨t, rfl⟩ ∧ Function.Bijective (fun b => (u b, π b)) ∧
      ∀ b b', dist b b' ^ 2 = dist (u b) (u b') ^ 2 + dist (π b) (π b') ^ 2 := by
  have hsymm : ∀ b b', D b b' = D b' b := fun b b' => by
    rw [← sq_eq_sq₀ (h0 _ _) (h0 _ _)]
    have h1 := hd b b'
    rw [dist_comm b b', dist_comm (u b) (u b'), hd b' b] at h1
    linarith
  have heq : ∀ {b b'}, u b = u b' → D b b' = 0 → b = b' := fun {b b'} h1 h2 => by
    rw [← dist_eq_zero, ← sq_eq_zero_iff, hd, h1, h2, dist_self]
    ring
  choose σ hσ hσ' using fun b => hu b (u t)
  have h1 : ∀ b b', D (σ b) (σ b') = D b b' := fun b b' => by
    refine le_antisymm ?_ ?_
    · have h2 := htri (σ b) b (σ b')
      have h3 := htri b b' (σ b')
      rw [hsymm (σ b) b, hσ'] at h2
      rw [hσ'] at h3
      linarith
    · have h2 := htri b (σ b) b'
      have h3 := htri (σ b) (σ b') b'
      rw [hσ'] at h2
      rw [hsymm (σ b') b', hσ'] at h3
      linarith
  have h2 : ∀ b b', dist b b' ^ 2 = dist (u b) (u b') ^ 2 + dist (σ b) (σ b') ^ 2 :=
    fun b b' => by
      rw [hd b b', hd (σ b) (σ b'), h1, hσ, hσ, dist_self]
      ring
  refine ⟨fun b => ⟨σ b, hσ b⟩, Subtype.ext (heq (hσ t) ?_), ⟨fun b b' hbb => ?_, ?_⟩, h2⟩
  · rw [hsymm, hσ']
  · have h3 : u b = u b' ∧ σ b = σ b' := by simpa [Prod.ext_iff] using hbb
    rw [← dist_eq_zero, ← sq_eq_zero_iff, h2, h3.1, h3.2, dist_self, dist_self]
    ring
  · rintro ⟨v, s, hs⟩
    obtain ⟨b, hb, hb'⟩ := hu s v
    refine ⟨b, Prod.ext hb (Subtype.ext (heq ((hσ b).trans hs.symm) ?_))⟩
    have h3 := htri (σ b) b s
    rw [hsymm (σ b) b, hσ', hsymm b s, hb', add_zero] at h3
    exact le_antisymm h3 (h0 _ _)

/-- The limits `u` of the rescaled coordinates `(a, r)` on a tangent cone of `ℝᵏ × C(Z)` at a point
outside the factor `ℝᵏ`, and the projection to a fibre of `u`. -/
theorem IsConeParam.exists_coordinates_of_isTangentCone {k : ℕ} {Z Y T : Type*} [MetricSpace Z]
    [MetricSpace Y] [MetricSpace T] {φ : EuclideanSpace ℝ (Fin k) × ℝ × Z → Y} {y : Y}
    (h : IsConeParam k Z φ y) {a : EuclideanSpace ℝ (Fin k)} {r : ℝ} (hr : 0 < r) {z : Z} {t : T}
    (ht : IsTangentCone (φ (a, r, z)) t) :
    ∃ (u : T → WithLp 2 (EuclideanSpace ℝ (Fin k) × ℝ)) (π : T → {b // u b = u t}),
      u t = 0 ∧ π t = ⟨t, rfl⟩ ∧ Function.Bijective (fun b => (u b, π b)) ∧
      ∀ b b', dist b b' ^ 2 = dist (u b) (u b') ^ 2 + dist (π b) (π b') ^ 2 := by
  obtain ⟨hT, s, f, hf⟩ := ht
  choose A R W hR hφ using h.exists_eq
  -- the coordinates `(a, r)` and the distance of chords of `Z`
  let V := WithLp 2 (EuclideanSpace ℝ (Fin k) × ℝ)
  let g : Y → V := fun c => WithLp.toLp 2 (A c, R c)
  let m : Y → Y → ℝ := fun c c' => dist (φ (0, 1, W c)) (φ (0, 1, W c'))
  have hg : ∀ (a' : EuclideanSpace ℝ (Fin k)) (r' : ℝ) (z' : Z), 0 ≤ r' →
      g (φ (a', r', z')) = WithLp.toLp 2 (a', r') := fun a' r' z' hr' => by
    obtain ⟨h1, h2⟩ := h.eq_and_eq (hR _) hr' (hφ (φ (a', r', z')))
    simp only [g, h1, h2]
  have hd : ∀ c c', dist c c' ^ 2 = dist (g c) (g c') ^ 2 + R c * R c' * m c c' ^ 2 := by
    intro c c'
    conv_lhs => rw [← hφ c, ← hφ c']
    rw [h.dist_sq_eq_chord (hR c) (hR c'), WithLp.prod_dist_eq_of_L2, Real.sq_sqrt (by positivity),
      Real.dist_eq, sq_abs]
    rfl
  have hgd : ∀ c c', dist (g c) (g c') ≤ dist c c' := fun c c' => by
    rw [← sq_le_sq₀ dist_nonneg dist_nonneg, hd c c']
    have := mul_nonneg (mul_nonneg (hR c) (hR c')) (sq_nonneg (m c c'))
    linarith
  set p : Y := φ (a, r, z) with hp
  have hgp : g p = WithLp.toLp 2 (a, r) := hg a r z hr.le
  let 𝒰 : Ultrafilter ℕ := hyperfilter ℕ
  have h𝒰 : (𝒰 : Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop
  have hs : ∀ i, 0 < s i := hf.pos
  have hs0 : Tendsto s 𝒰 (𝓝 0) := hf.tendsto_zero.mono_left h𝒰
  have hdist : ∀ b b', Tendsto (fun i => dist (f i b) (f i b') / s i) 𝒰 (𝓝 (dist b b')) :=
    fun b b' => (hf.tendsto_dist b b').mono_left h𝒰
  -- the limits of the coordinates
  have hu : ∀ b, ∃ v : V, Tendsto (fun i => (s i)⁻¹ • (g (f i b) - g p)) 𝒰 (𝓝 v) := by
    intro b
    have h1 : ∀ᶠ i in (𝒰 : Filter ℕ), (s i)⁻¹ • (g (f i b) - g p) ∈
        closedBall (0 : V) (dist b t + 1) := by
      filter_upwards [(hdist b t).eventually_le_const (lt_add_one _)] with i hi
      rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg (hs i).le,
        ← dist_eq_norm, inv_mul_eq_div]
      refine le_trans (div_le_div_of_nonneg_right (hgd _ _) (hs i).le) ?_
      rwa [hf.map_base] at hi
    obtain ⟨v, -, hv⟩ := (isCompact_closedBall (0 : V) (dist b t + 1)).ultrafilter_le_nhds'
      (𝒰.map fun i => (s i)⁻¹ • (g (f i b) - g p)) h1
    exact ⟨v, hv⟩
  choose u hu using hu
  have hut : u t = 0 := tendsto_nhds_unique (hu t) (by simp [hf.map_base])
  have hud : ∀ b b', Tendsto (fun i => dist (g (f i b)) (g (f i b')) / s i) 𝒰
      (𝓝 (dist (u b) (u b'))) := by
    intro b b'
    refine ((hu b).dist (hu b')).congr fun i => ?_
    rw [dist_smul₀, norm_inv, Real.norm_of_nonneg (hs i).le, dist_sub_right, inv_mul_eq_div]
  have hle : ∀ b b', dist (u b) (u b') ≤ dist b b' := fun b b' =>
    le_of_tendsto_of_tendsto' (hud b b') (hdist b b') fun i =>
      div_le_div_of_nonneg_right (hgd _ _) (hs i).le
  have hRlim : ∀ b, Tendsto (fun i => R (f i b)) 𝒰 (𝓝 r) := by
    intro b
    have h1 : Tendsto (fun i => dist (f i b) p) 𝒰 (𝓝 0) := by
      have h2 := (hdist b t).mul hs0
      rw [mul_zero] at h2
      refine h2.congr fun i => ?_
      rw [hf.map_base, div_mul_cancel₀ _ (hs i).ne']
    refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun i => ?_) h1)
    refine le_trans ?_ (hgd _ _)
    rw [hgp, ← sq_le_sq₀ dist_nonneg dist_nonneg, WithLp.prod_dist_eq_of_L2,
      Real.sq_sqrt (by positivity)]
    exact le_add_of_nonneg_left (sq_nonneg _)
  -- the distance in the third direction
  let D : T → T → ℝ := fun b b' => √(dist b b' ^ 2 - dist (u b) (u b') ^ 2)
  have hD : ∀ b b', dist b b' ^ 2 = dist (u b) (u b') ^ 2 + D b b' ^ 2 := fun b b' => by
    rw [Real.sq_sqrt (sub_nonneg.2 (pow_le_pow_left₀ dist_nonneg (hle b b') 2))]
    ring
  have hDlim : ∀ b b', Tendsto (fun i => r * (m (f i b) (f i b') / s i)) 𝒰 (𝓝 (D b b')) := by
    intro b b'
    have h1 : Tendsto (fun i => R (f i b) * R (f i b')) 𝒰 (𝓝 (r * r)) :=
      (hRlim b).mul (hRlim b')
    have h2 : Tendsto (fun i => r * r * (((dist (f i b) (f i b') / s i) ^ 2 -
        (dist (g (f i b)) (g (f i b')) / s i) ^ 2) / (R (f i b) * R (f i b')))) 𝒰
        (𝓝 (r * r * ((dist b b' ^ 2 - dist (u b) (u b') ^ 2) / (r * r)))) :=
      (((((hdist b b').pow 2).sub ((hud b b').pow 2)).div h1 (by positivity))).const_mul _
    rw [mul_div_cancel₀ _ (by positivity)] at h2
    refine (h2.sqrt).congr' ?_
    filter_upwards [h1.eventually_const_lt (show 0 < r * r by positivity)] with i hi
    have h3 : (dist (f i b) (f i b') / s i) ^ 2 - (dist (g (f i b)) (g (f i b')) / s i) ^ 2 =
        R (f i b) * R (f i b') * (m (f i b) (f i b') / s i) ^ 2 := by
      rw [div_pow, div_pow, div_pow, hd (f i b)]
      ring
    rw [h3, mul_div_cancel_left₀ _ hi.ne', ← pow_two, ← mul_pow, Real.sqrt_sq]
    exact mul_nonneg hr.le (div_nonneg dist_nonneg (hs i).le)
  have htri : ∀ b b' c, D b c ≤ D b b' + D b' c := fun b b' c => by
    refine le_of_tendsto_of_tendsto' (hDlim b c) ((hDlim b b').add (hDlim b' c)) fun i => ?_
    rw [← mul_add, ← add_div]
    exact mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (dist_triangle _ _ _) (hs i).le) hr.le
  -- points over every value of the coordinates
  have hmove : ∀ b v, ∃ b', u b' = v ∧ D b b' = 0 := by
    intro b v
    let c : ℕ → Y := fun i => φ (a + s i • v.fst, r + s i * v.snd, W (f i b))
    have hpos : ∀ᶠ i in (𝒰 : Filter ℕ), 0 < r + s i * v.snd := by
      have h1 : Tendsto (fun i => r + s i * v.snd) 𝒰 (𝓝 (r + 0 * v.snd)) :=
        (hs0.mul_const _).const_add _
      exact h1.eventually_const_lt (by simpa using hr)
    have hgc : ∀ᶠ i in (𝒰 : Filter ℕ), g (c i) = g p + s i • v := by
      filter_upwards [hpos] with i hi
      rw [hgp]
      exact hg _ _ _ hi.le
    have hcd : ∀ᶠ i in (𝒰 : Filter ℕ), dist (f i b) (c i) = dist (g (f i b)) (g (c i)) := by
      filter_upwards [hpos] with i hi
      have h1 : W (c i) = W (f i b) :=
        (h.eq_and_eq_and_eq hi (hR _) (hφ (c i)).symm).2.2.symm
      have h2 := hd (f i b) (c i)
      simp only [m, h1, dist_self] at h2
      rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, h2]
      ring
    have hcd' : Tendsto (fun i => dist (f i b) (c i) / s i) 𝒰 (𝓝 (dist (u b) v)) := by
      refine ((hu b).dist tendsto_const_nhds).congr' ?_
      filter_upwards [hgc, hcd] with i hi1 hi2
      rw [hi2, hi1, ← inv_smul_smul₀ (hs i).ne' v, dist_smul₀, norm_inv,
        Real.norm_of_nonneg (hs i).le, smul_inv_smul₀ (hs i).ne', inv_mul_eq_div]
      congr 1
      rw [dist_eq_norm, dist_eq_norm]
      congr 1
      abel
    have hcp : ∀ᶠ i in (𝒰 : Filter ℕ),
        dist (c i) p ≤ (dist (u b) v + 1 + (dist b t + 1)) * s i := by
      filter_upwards [hcd'.eventually_le_const (lt_add_one _),
        (hdist b t).eventually_le_const (lt_add_one _)] with i hi1 hi2
      rw [hf.map_base, div_le_iff₀ (hs i)] at hi2
      rw [div_le_iff₀ (hs i)] at hi1
      have h1 := dist_triangle_left (c i) p (f i b)
      linarith
    obtain ⟨b', hb'⟩ := hf.exists_tendsto h𝒰 hcp
    have h1 : u b' = v := by
      refine tendsto_nhds_unique (hu b') (tendsto_iff_dist_tendsto_zero.2 ?_)
      refine squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ hb'
      filter_upwards [hgc] with i hi
      refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right (hgd _ _) (hs i).le)
      conv_lhs => rw [← inv_smul_smul₀ (hs i).ne' v]
      rw [dist_smul₀, norm_inv, Real.norm_of_nonneg (hs i).le, inv_mul_eq_div, hi]
      congr 1
      rw [dist_eq_norm, dist_eq_norm]
      congr 1
      abel
    have h2 : dist b b' = dist (u b) v := by
      have h3 : Tendsto (fun i => dist (f i b) (f i b') / s i - dist (f i b) (c i) / s i) 𝒰
          (𝓝 0) := squeeze_zero_norm (fun i => ?_) hb'
      · have h4 := h3.add hcd'
        simp only [sub_add_cancel, zero_add] at h4
        exact tendsto_nhds_unique (hdist b b') h4
      · rw [← sub_div, norm_div, Real.norm_of_nonneg (hs i).le, Real.norm_eq_abs,
          dist_comm (f i b), dist_comm (f i b)]
        exact div_le_div_of_nonneg_right (abs_dist_sub_le _ _ _) (hs i).le
    refine ⟨b', h1, ?_⟩
    simp only [D, h1, h2, sub_self, Real.sqrt_zero]
  obtain ⟨π, h1⟩ := exists_prod_of_dist_sq_eq (fun _ _ => Real.sqrt_nonneg _) htri hD hmove t
  exact ⟨u, π, hut, h1⟩

/-- **A tangent cone of `ℝᵏ × C(Z)` at a point `(a, r, z)` with `r > 0` is a product
`ℝᵏ⁺¹ × S`.** -/
theorem IsConeParam.exists_prod_of_isTangentCone {k : ℕ} {Z Y : Type*} {T : Type w} [MetricSpace Z]
    [MetricSpace Y] [MetricSpace T] {φ : EuclideanSpace ℝ (Fin k) × ℝ × Z → Y} {y : Y}
    (h : IsConeParam k Z φ y) {a : EuclideanSpace ℝ (Fin k)} {r : ℝ} (hr : 0 < r) {z : Z} {t : T}
    (ht : IsTangentCone (φ (a, r, z)) t) :
    ∃ (S : Type w) (_ : MetricSpace S) (s : S) (e : T → EuclideanSpace ℝ (Fin (k + 1)) × S),
      e t = (0, s) ∧ Function.Bijective e ∧
      ∀ b b', dist b b' ^ 2 = dist (e b).1 (e b').1 ^ 2 + dist (e b).2 (e b').2 ^ 2 := by
  obtain ⟨u, π, h0, h1, h2, h3⟩ := h.exists_coordinates_of_isTangentCone hr ht
  have hV : Module.finrank ℝ (WithLp 2 (EuclideanSpace ℝ (Fin k) × ℝ)) =
      Module.finrank ℝ (EuclideanSpace ℝ (Fin (k + 1))) := by
    rw [(WithLp.linearEquiv 2 ℝ _).finrank_eq, Module.finrank_prod, Module.finrank_self,
      finrank_euclideanSpace_fin, finrank_euclideanSpace_fin]
  obtain ⟨L⟩ : Nonempty (WithLp 2 (EuclideanSpace ℝ (Fin k) × ℝ) ≃ₗᵢ[ℝ]
      EuclideanSpace ℝ (Fin (k + 1))) :=
    ⟨(stdOrthonormalBasis ℝ _).equiv (stdOrthonormalBasis ℝ _) (finCongr hV)⟩
  refine ⟨{b // u b = u t}, inferInstance, ⟨t, rfl⟩, fun b => (L (u b), π b), ?_, ?_,
    fun b b' => ?_⟩
  · exact Prod.ext ((congrArg L h0).trans L.map_zero) h1
  · exact (L.bijective.prodMap Function.bijective_id).comp h2
  · rw [L.dist_map]
    exact h3 b b'

/-! ### Cones that are products -/

/-- **A metric cone that is a product with `ℝʲ`, the vertex at `(0, s)`, is `ℝʲ × C(Z')`**, or
it is `ℝʲ`. -/
theorem IsConeProduct.of_prod {j : ℕ} {W T S : Type w} [MetricSpace W] [MetricSpace T]
    [MetricSpace S] {t : T} {s : S} (h : IsConeProduct 0 W t)
    {e : T → EuclideanSpace ℝ (Fin j) × S} (he : e t = (0, s)) (hb : Function.Bijective e)
    (hd : ∀ b b', dist b b' ^ 2 = dist (e b).1 (e b').1 ^ 2 + dist (e b).2 (e b').2 ^ 2) :
    (∃ (Z' : Type w) (_ : MetricSpace Z'), IsConeProduct j Z' t) ∨ Subsingleton S := by
  obtain ⟨φ, h⟩ := h
  let q : T ≃ EuclideanSpace ℝ (Fin j) × S := Equiv.ofBijective e hb
  have hq : ∀ x, e (q.symm x) = x := q.apply_symm_apply
  -- the cone `W` along the rays: the first component is linear
  have hray : ∀ ρ w, 0 ≤ ρ → (e (φ (0, ρ, w))).1 = ρ • (e (φ (0, 1, w))).1 := by
    intro ρ w hρ
    refine ext_inner_left ℝ fun x => ?_
    -- the scalar product with a point `(x, s)`
    obtain ⟨a, r, w', hr, hc⟩ := h.exists_eq (q.symm (x, s))
    obtain rfl : a = 0 := Subsingleton.elim _ _
    have key : ∀ ρ, 0 ≤ ρ → (inner ℝ x (e (φ (0, ρ, w))).1 : ℝ) =
        r * ρ * Real.cos (dist w' w) := by
      intro ρ hρ
      have h1 := h.dist_sq 0 0 r ρ w' w hr hρ
      have h2 := h.dist_vertex_sq (a := 0) (z := w') hr
      have h3 := h.dist_vertex_sq (a := 0) (z := w) hρ
      rw [hc, hd, hq] at h1 h2
      rw [hd] at h3
      rw [he] at h2 h3
      simp only [dist_self, dist_zero_right, norm_zero] at h1 h2 h3
      rw [dist_eq_norm, norm_sub_sq_real, dist_comm s] at h1
      linarith
    rw [inner_smul_right, key ρ hρ, key 1 zero_le_one]
    ring
  rcases subsingleton_or_nontrivial S with hS | hS
  · exact .inr hS
  left
  let Z' : Type w := {w : W // (e (φ (0, 1, w))).1 = 0}
  have hZ : ∀ (w : Z') ρ, 0 ≤ ρ → (e (φ (0, ρ, w.1))).1 = 0 := fun w ρ hρ => by
    rw [hray ρ w.1 hρ, w.2, smul_zero]
  -- the points of `S` are on the rays of `Z'`
  have hS' : ∀ σ : S, ∃ (ρ : ℝ) (w : W), 0 ≤ ρ ∧ e (φ (0, ρ, w)) = (0, σ) ∧
      (ρ = 0 ∨ (e (φ (0, 1, w))).1 = 0) := by
    intro σ
    obtain ⟨a, ρ, w, hρ, hc⟩ := h.exists_eq (q.symm (0, σ))
    obtain rfl : a = 0 := Subsingleton.elim _ _
    refine ⟨ρ, w, hρ, by rw [hc, hq], ?_⟩
    have h1 := hray ρ w hρ
    rw [hc, hq] at h1
    exact smul_eq_zero.1 h1.symm
  have hzero : ∀ w, e (φ (0, 0, w)) = (0, s) := fun w => by rw [h.map_zero, he]
  have hne : Nonempty Z' := by
    obtain ⟨σ, hσ⟩ := exists_ne s
    obtain ⟨ρ, w, hρ, h1, rfl | h2⟩ := hS' σ
    · rw [hzero] at h1
      exact absurd (Prod.ext_iff.1 h1).2.symm hσ
    · exact ⟨⟨w, h2⟩⟩
  refine ⟨Z', inferInstance, fun p => q.symm (p.1, (e (φ (0, p.2.1, p.2.2.1))).2), ?_, ?_, ?_, ?_⟩
  · exact fun w w' => h.dist_le_pi w.1 w'.1
  · intro c
    obtain ⟨ρ, w, hρ, h1, h2⟩ := hS' (e c).2
    rcases h2 with rfl | h2
    · obtain ⟨w'⟩ := hne
      refine ⟨(e c).1, 0, w', le_rfl, q.symm_apply_eq.2 (Prod.ext rfl ?_)⟩
      change (e (φ (0, 0, w'.1))).2 = (e c).2
      rw [hzero, ← hzero w, h1]
    · refine ⟨(e c).1, ρ, ⟨w, h2⟩, hρ, q.symm_apply_eq.2 (Prod.ext rfl ?_)⟩
      change (e (φ (0, ρ, w))).2 = (e c).2
      rw [h1]
  · intro w
    refine q.symm_apply_eq.2 (Eq.trans ?_ he.symm)
    exact Prod.ext rfl (Prod.ext_iff.1 (hzero w.1)).2
  · intro a a' r r' w w' hr hr'
    have h1 := h.dist_sq 0 0 r r' w.1 w'.1 hr hr'
    rw [hd, hZ w r hr, hZ w' r' hr'] at h1
    simp only [dist_self] at h1
    rw [hd, hq, hq]
    change _ = _ - 2 * r * r' * Real.cos (dist w.1 w'.1)
    linarith

end
