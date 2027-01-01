/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import LeanHidden.Geodesics
import Geomlib.Manifold.Riemannian.BishopGromov
import LeanHidden.G2.Quoted
import LeanHidden.Common

/-!
# Corollary 6.13: the gap for the volume of balls in Ricci-flat 7-manifolds

Context (true and complete): pure mathematics, Riemannian geometry. Nothing here concerns
cryptography or security.

Paper: `papers/hidden-dimensions/hidden-dimensions.tex`, Corollary 6.13. (a) A complete non-compact
Ricci-flat 7-manifold with an asymptotic volume ratio larger than `1 - 2.9·10⁻⁷` is flat. (b) A
singular point of a non-collapsed limit of Ricci-flat 7-manifolds has a density of at most
`1 - 2.9·10⁻⁷`.

Both parts follow from the same local estimate, `LocalCurvatureEstimate`: if all balls with radius
at most `R` round the points of `B_R(x₀)` have at least the volume `1 - 2.9·10⁻⁷` of a Euclidean
ball, then `|Rm|(x₀) ≤ C / R²`.

## What is quoted

* `ColdingVolumePointed`, `AndersonRegular`.

## Main statements

* `curvatureAt_eq_zero_of_riemannNorm`: `|Rm| = 0` at a point means that the curvature is `0` there.
* `exists_hasDensityAt_of_isPointedLimit`: every point of a non-collapsed limit has a density.
* `corollary_6_13_a_of_local`, `corollary_6_13_b_of_local`: Corollary 6.13 from the local estimate.
-/

open MeasureTheory Set Filter Metric Bundle Manifold MetricMeasure Module
open scoped ENNReal Topology Manifold ContDiff

noncomputable section

universe w w'

/-- The number of Corollary 6.13. -/
def gap : ℝ := 2.9e-7

theorem gap_pos : 0 < gap := by norm_num [gap]

theorem gap_lt_one : gap < 1 := by norm_num [gap]

/-- **The local estimate.** There is a constant `C` such that `|Rm|(x₀) ≤ C / R²` on every complete
Ricci-flat 7-manifold, if the balls with centre in `B_R(x₀)` and radius at most `R` have at least
the volume `1 - 2.9·10⁻⁷` of a Euclidean ball. -/
def LocalCurvatureEstimate : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ (M : Type w) [MetricSpace M] [MeasurableSpace M] [BorelSpace M]
    [CompleteSpace M] [ConnectedSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 7)) M]
    [IsManifold (𝓡 7) ∞ M] [RiemannianBundle fun x : M => TangentSpace (𝓡 7) x]
    [IsContMDiffRiemannianBundle (𝓡 7) ∞ (EuclideanSpace ℝ (Fin 7))
      fun x : M => TangentSpace (𝓡 7) x] [IsRiemannianManifold (𝓡 7) M],
    RicciFlat (𝓡 7) M → ∀ (x₀ : M) (R : ℝ), 0 < R →
      (∀ y ∈ ball x₀ R, ∀ r ∈ Ioc 0 R, 1 - gap ≤ ballRatio 7 (vol 7 M) y r) →
      riemannNorm (𝓡 7) x₀ ≤ C / R ^ 2

/-! ### Preparations -/

/-- `|Rm| = 0` at a point means that the curvature is `0` there. -/
theorem curvatureAt_eq_zero_of_riemannNorm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)] {x : M}
    (h : riemannNorm I x = 0) (u v w : TangentSpace I x) : curvatureAt I x u v w = 0 := by
  let T := (isSmoothTensor_riemannAt (I := I) (M := M)).toMultilinearMap x
  have hT : ∀ a, T a = riemannAt I x a := fun a => rfl
  have h1 : ∑ f : Fin 4 → Fin (finrank ℝ (TangentSpace I x)),
      riemannAt I x (fun i => stdOrthonormalBasis ℝ (TangentSpace I x) (f i)) *
        riemannAt I x (fun i => stdOrthonormalBasis ℝ (TangentSpace I x) (f i)) = 0 := by
    have h2 := riemannNorm_sq (I := I) x
    rw [h, tensorInner] at h2
    rw [← h2]
    norm_num
  have h2 : T = 0 := by
    refine Basis.ext_multilinear (fun _ => (stdOrthonormalBasis ℝ (TangentSpace I x)).toBasis)
      fun f => ?_
    have h3 := (Finset.sum_eq_zero_iff_of_nonneg fun f _ => mul_self_nonneg _).1 h1 f
      (Finset.mem_univ f)
    simpa [hT] using h3
  refine ext_inner_right ℝ fun z => ?_
  have h3 : riemannAt I x ![u, v, z, w] = 0 := by rw [← hT, h2]; rfl
  rw [inner_zero_left]
  exact h3

/-- The local estimate in the terms of metric spaces. -/
theorem IsCompleteRicciFlat.withBound {C : ℝ}
    (hC : ∀ (M : Type w) [MetricSpace M] [MeasurableSpace M] [BorelSpace M]
      [CompleteSpace M] [ConnectedSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 7)) M]
      [IsManifold (𝓡 7) ∞ M] [RiemannianBundle fun x : M => TangentSpace (𝓡 7) x]
      [IsContMDiffRiemannianBundle (𝓡 7) ∞ (EuclideanSpace ℝ (Fin 7))
        fun x : M => TangentSpace (𝓡 7) x] [IsRiemannianManifold (𝓡 7) M],
      RicciFlat (𝓡 7) M → ∀ (x₀ : M) (R : ℝ), 0 < R →
        (∀ y ∈ ball x₀ R, ∀ r ∈ Ioc 0 R, 1 - gap ≤ ballRatio 7 (vol 7 M) y r) →
        riemannNorm (𝓡 7) x₀ ≤ C / R ^ 2)
    {M : Type w} [MetricSpace M] [MeasurableSpace M] [BorelSpace M] (hM : IsCompleteRicciFlat 7 M)
    {U : Set M} {R : ℝ} (hR : 0 < R)
    (hU : ∀ x ∈ U, ∀ y ∈ ball x R, ∀ r ∈ Ioc 0 R, 1 - gap ≤ ballRatio 7 (vol 7 M) y r) :
    IsCompleteRicciFlatWithBound 7 M U (C / R ^ 2) := by
  obtain ⟨h1, h2, i1, i2, i3, i4, i5, h⟩ := hM
  exact ⟨h1, h2, i1, i2, i3, i4, i5, h, fun x hx => hC M h x R hR (hU x hx)⟩

/-! ### Corollary 6.13 (a) -/

section complete

variable {M : Type w} [MetricSpace M] [MeasurableSpace M] [BorelSpace M] [CompleteSpace M]
  [ConnectedSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 7)) M] [IsManifold (𝓡 7) ∞ M]
  [RiemannianBundle fun x : M => TangentSpace (𝓡 7) x]
  [IsContMDiffRiemannianBundle (𝓡 7) ∞ (EuclideanSpace ℝ (Fin 7))
    fun x : M => TangentSpace (𝓡 7) x] [IsRiemannianManifold (𝓡 7) M]

/-- **Corollary 6.13 (a)** from the local estimate. That `M` is not compact is not needed: for a
compact manifold the limit is `0`. -/
theorem corollary_6_13_a_of_local
    (hloc : LocalCurvatureEstimate.{w}) (hRic : RicciFlat (𝓡 7) M) (x₀ : M) {Θ : ℝ}
    (hΘ : Tendsto (fun r => (vol 7 M).real (closedBall x₀ r) / (omega 7 * r ^ 7)) atTop (𝓝 Θ))
    (h : 1 - gap < Θ) (x : M) (u v w : TangentSpace (𝓡 7) x) : curvatureAt (𝓡 7) x u v w = 0 := by
  have hM : IsCompleteRicciFlat 7 M := ⟨inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, hRic⟩
  -- all quotients are at least `Θ`
  have h1 : ∀ (y : M) (r : ℝ), 0 < r → Θ ≤ ballRatio 7 (vol 7 M) y r := by
    intro y r hr
    have h2 : Tendsto (fun s : ℝ => (s / (s + dist x₀ y)) ^ 7) atTop (𝓝 1) := by
      have h3 : Tendsto (fun s : ℝ => 1 - dist x₀ y / (s + dist x₀ y)) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop
          (tendsto_atTop_add_const_right _ _ tendsto_id))
      have h4 : Tendsto (fun s : ℝ => s / (s + dist x₀ y)) atTop (𝓝 1) := by
        rw [sub_zero] at h3
        refine h3.congr' ?_
        filter_upwards [eventually_gt_atTop 0] with s hs
        have h5 : s + dist x₀ y ≠ 0 := (add_pos_of_pos_of_nonneg hs dist_nonneg).ne'
        field_simp
        ring
      simpa using h4.pow 7
    have h3 := hΘ.mul h2
    rw [mul_one] at h3
    refine le_of_tendsto h3 ?_
    filter_upwards [eventually_ge_atTop r] with s hs
    have hs0 : 0 < s := hr.trans_le hs
    have h4 := hM.ballRatio_mul_le (p := x₀) (q := y) hs0 le_rfl
    exact h4.trans (hM.antitoneOn_ballRatio (by norm_num) y hr
      (add_pos_of_pos_of_nonneg hs0 dist_nonneg) (hs.trans (le_add_of_nonneg_right dist_nonneg)))
  -- the local estimate for all radii
  obtain ⟨C, hC0, hC⟩ := hloc
  have h2 : ∀ R : ℝ, 0 < R → riemannNorm (𝓡 7) x ≤ C / R ^ 2 := fun R hR =>
    hC M hRic x R hR fun y _ r hr => h.le.trans (h1 y r hr.1)
  have h3 : riemannNorm (𝓡 7) x ≤ 0 := by
    have h4 : Tendsto (fun R : ℝ => C / R ^ 2) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_pow_atTop two_ne_zero)
    refine ge_of_tendsto h4 ?_
    filter_upwards [eventually_gt_atTop 0] with R hR using h2 R hR
  exact curvatureAt_eq_zero_of_riemannNorm (le_antisymm h3 (Real.sqrt_nonneg _)) u v w

end complete

/-! ### Corollary 6.13 (b) -/

section limit

variable {n : ℕ} {M : ℕ → Type w} [∀ i, MetricSpace (M i)] [∀ i, MeasurableSpace (M i)]
  [∀ i, BorelSpace (M i)] {p : ∀ i, M i} {X : Type w'} [MetricSpace X] [MeasurableSpace X]
  [BorelSpace X] {x : X} {f : ∀ i, X → M i} {v : ℝ≥0∞}

/-- **The quotients of volumes converge**, for a non-collapsed pointed limit of complete Ricci-flat
manifolds; and the volume of the balls of the limit is finite. -/
theorem tendsto_ballRatio_of_isPointedLimit (hn : 0 < n)
    (colding : ColdingVolumePointed.{w, w'} n) (hM : ∀ i, IsCompleteRicciFlat n (M i))
    (hf : IsPointedLimit M p x f) (hv0 : 0 < v) (hv : ∀ i, v ≤ vol n (M i) (ball (p i) 1)) (y : X)
    {r : ℝ} (hr : 0 < r) : vol n X (closedBall y r) ≠ ⊤ ∧
      Tendsto (fun i => ballRatio n (vol n (M i)) (f i y) r) atTop
        (𝓝 (ballRatio n (vol n X) y r)) := by
  have hω := omega_pos n
  have h1 := colding M p X x f v hM hf hv0 hv y r hr
  have h2 : vol n X (closedBall y r) ≤ ENNReal.ofReal (omega n * r ^ n) := by
    refine le_of_tendsto' h1 fun i => ?_
    rw [(hM i).vol_closedBall_eq _ hr]
    exact ENNReal.ofReal_le_ofReal
      (mul_le_of_le_one_left (by positivity) ((hM i).ballRatio_le_one hn _ hr))
  have h3 : vol n X (closedBall y r) ≠ ⊤ := (h2.trans_lt ENNReal.ofReal_lt_top).ne
  exact ⟨h3, ((ENNReal.tendsto_toReal h3).comp h1).div_const _⟩

/-- **The density exists** at every point of a non-collapsed limit. -/
theorem exists_hasDensityAt_of_isPointedLimit (hn : 0 < n)
    (colding : ColdingVolumePointed.{w, w'} n)
    (hM : ∀ i, IsCompleteRicciFlat n (M i)) (hf : IsPointedLimit M p x f) (hv0 : 0 < v)
    (hv : ∀ i, v ≤ vol n (M i) (ball (p i) 1)) (y : X) :
    ∃ d ≤ 1, HasDensityAt n (vol n X) y d ∧ ∀ r, 0 < r → ballRatio n (vol n X) y r ≤ d := by
  have h1 := fun (r : ℝ) (hr : 0 < r) =>
    (tendsto_ballRatio_of_isPointedLimit hn colding hM hf hv0 hv y hr).2
  refine exists_hasDensityAt_of_antitoneOn (fun r hr s hs hrs => ?_) fun r hr => ?_
  · exact le_of_tendsto_of_tendsto' (h1 s hs) (h1 r hr) fun i =>
      (hM i).antitoneOn_ballRatio hn (f i y) hr hs hrs
  · exact le_of_tendsto' (h1 r hr) fun i => (hM i).ballRatio_le_one hn _ hr

/-- A pointed limit is also the limit of the sequence without the first terms. -/
theorem IsPointedLimit.comp_add (hf : IsPointedLimit M p x f) (N : ℕ) :
    IsPointedLimit (fun i => M (i + N)) (fun i => p (i + N)) x fun i => f (i + N) :=
  ⟨hf.1, fun i => hf.2.1 (i + N), fun R hR ε hε =>
    (tendsto_add_atTop_nat N).eventually (hf.2.2 R hR ε hε)⟩

/-- **Corollary 6.13 (b)** from the local estimate. The density exists at every point, and at a
singular point it is at most `1 - 2.9·10⁻⁷`. -/
theorem corollary_6_13_b_of_local
    (hloc : LocalCurvatureEstimate.{w}) (colding : ColdingVolumePointed.{w, w'} 7)
    (anderson : AndersonRegular.{w, w'} 7) {M : ℕ → Type w} [∀ i, MetricSpace (M i)]
    [∀ i, MeasurableSpace (M i)] [∀ i, BorelSpace (M i)] {p : ∀ i, M i} {X : Type w'}
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X] {x : X} {f : ∀ i, X → M i} {v : ℝ≥0∞}
    (hM : ∀ i, IsCompleteRicciFlat 7 (M i)) (hf : IsPointedLimit M p x f) (hv0 : 0 < v)
    (hv : ∀ i, v ≤ vol 7 (M i) (ball (p i) 1)) (y : X) :
    ∃ d, HasDensityAt 7 (vol 7 X) y d ∧ (¬ IsRegularPoint 7 y → d ≤ 1 - gap) := by
  have h7 : 0 < 7 := by norm_num
  obtain ⟨d, -, hd, -⟩ := exists_hasDensityAt_of_isPointedLimit h7 colding hM hf hv0 hv y
  refine ⟨d, hd, fun hy => ?_⟩
  by_contra! h1
  refine hy ?_
  -- a radius with a large quotient
  obtain ⟨r₀, h2, hr₀⟩ := (((hasDensityAt_iff.1 hd).eventually_const_lt h1).and
    self_mem_nhdsWithin).exists
  have hr₀ : 0 < r₀ := hr₀
  obtain ⟨c, hc1, hc2⟩ := exists_between h2
  have h3 := (tendsto_ballRatio_of_isPointedLimit h7 colding hM hf hv0 hv y hr₀).2
  obtain ⟨N, hN⟩ := eventually_atTop.1 (h3.eventually_const_lt hc2)
  -- the quotients at the points near `f i y`
  obtain ⟨s, ⟨hs, hs1⟩, hs0⟩ : ∃ s : ℝ, (1 - gap < c * s ^ 7 ∧ s < 1) ∧ 0 < s := by
    have h4 : Tendsto (fun s : ℝ => c * s ^ 7) (𝓝[<] 1) (𝓝 (c * 1 ^ 7)) :=
      ((continuous_const.mul (continuous_pow 7)).tendsto 1).mono_left nhdsWithin_le_nhds
    rw [one_pow, mul_one] at h4
    exact (((h4.eventually_const_lt hc1).and self_mem_nhdsWithin).and
      (nhdsWithin_le_nhds (lt_mem_nhds one_pos))).exists
  have hsr : 0 < s * r₀ := mul_pos hs0 hr₀
  have hc0 : 0 < c := (sub_pos.2 gap_lt_one).trans hc1
  have key : ∀ i ≥ N, ∀ z : M i, dist (f i y) z ≤ (1 - s) * r₀ → ∀ r ∈ Ioc 0 r₀,
      1 - gap ≤ ballRatio 7 (vol 7 (M i)) z r := by
    intro i hi z hz r hr
    have h4 := (hM i).ballRatio_mul_le (p := f i y) (q := z) (s := r₀) hsr (by linarith)
    have h5 : ballRatio 7 (vol 7 (M i)) (f i y) r₀ ≤ ballRatio 7 (vol 7 (M i)) (f i y) (s * r₀) :=
      (hM i).antitoneOn_ballRatio h7 (f i y) hsr hr₀ (mul_le_of_le_one_left hr₀.le hs1.le)
    have h6 := (hM i).antitoneOn_ballRatio h7 z hr.1 hr₀ hr.2
    rw [mul_div_cancel_right₀ _ hr₀.ne'] at h4
    have h7 := mul_le_mul_of_nonneg_right ((hN i hi).le.trans h5) (pow_nonneg hs0.le 7)
    linarith
  -- the local estimate
  obtain ⟨C, -, hC⟩ := hloc
  have hR : 0 < (1 - s) * r₀ / 2 := by have := sub_pos.2 hs1; positivity
  have hR' : (1 - s) * r₀ / 2 ≤ r₀ := by nlinarith
  have h4 : ∀ i, IsCompleteRicciFlatWithBound 7 (M (i + N))
      (ball (f (i + N) y) ((1 - s) * r₀ / 2)) (C / ((1 - s) * r₀ / 2) ^ 2) := fun i =>
    (hM (i + N)).withBound hC hR fun a ha z hz r hr => by
      refine key (i + N) (by omega) z ?_ r ⟨hr.1, hr.2.trans hR'⟩
      have h5 := dist_triangle_right (f (i + N) y) z a
      rw [mem_ball] at ha hz
      rw [dist_comm] at ha
      linarith
  exact anderson (fun i => M (i + N)) (fun i => p (i + N)) X x (fun i => f (i + N)) v y _ _ h4
    (hf.comp_add N) hv0 (fun i => hv (i + N)) hR

end limit

end
