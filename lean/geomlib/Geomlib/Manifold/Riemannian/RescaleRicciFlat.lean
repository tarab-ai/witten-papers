/-
Copyright (c) 2027 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Manifold.Riemannian.CurvatureFrame
import Geomlib.Manifold.Riemannian.PointedLimit
import Geomlib.Manifold.Riemannian.Rescale
import Geomlib.Spectral.BallRatio

/-!
# Change of scale: volumes of balls, the norm of the curvature, Ricci-flat manifolds

Context (true and complete): pure mathematics, Riemannian geometry.

`Rescaled c M` is `M` with the metric `c² g` and the distance `c * dist`.

## Main statements

* `Rescaled.ballRatio_eq`: the quotient `vol (B_{c r}) / (ω (c r)^n)` in `Rescaled c M` is the
  quotient `vol (B_r) / (ω r^n)` in `M`.
* `Rescaled.isRegularPoint_iff`: the points that have a ball which is isometric to a ball of a
  Riemannian manifold are the same.
* `IsApproxIsometry.rescaled`: approximations between two spaces with different changes of scale.
* `Rescaled.riemannNorm_eq`: `|Rm|` is divided by `c²`.
* `IsCompleteRicciFlat.rescaled`, `IsCompleteRicciFlatWithBound.rescaled`: the metric `c² g` is
  complete and Ricci-flat if `g` is, and a bound for `|Rm|` is divided by `c²`.
-/

open Set Filter Module Bundle Manifold MeasureTheory Metric MetricMeasure CurvatureAlgebra
open scoped Manifold ContDiff ENNReal Topology

noncomputable section

namespace Rescaled

section volume

variable {c : ℝ} {M : Type*}

/-- The measurable sets do not change with the scale. -/
instance [MeasurableSpace M] : MeasurableSpace (Rescaled c M) := inferInstanceAs (MeasurableSpace M)

/-- The Borel sets do not change with the scale. -/
instance [TopologicalSpace M] [MeasurableSpace M] [h : BorelSpace M] : BorelSpace (Rescaled c M) :=
  h

variable [hc : Fact (0 < c)] [MetricSpace M]

/-- The balls of `Rescaled c M`. -/
theorem preimage_closedBall (p : M) (r : ℝ) :
    toRescaled c M ⁻¹' closedBall (toRescaled c M p) (c * r) = closedBall p r := by
  ext x
  rw [mem_preimage, mem_closedBall, mem_closedBall, dist_eq, mul_le_mul_iff_right₀ hc.out]

variable [MeasurableSpace M] [BorelSpace M]

/-- The volume of a ball after a change of scale. -/
theorem vol_closedBall (n : ℕ) (p : M) (r : ℝ) :
    vol n (Rescaled c M) (closedBall (toRescaled c M p) (c * r)) =
      ENNReal.ofReal c ^ n * vol n M (closedBall p r) := by
  rw [vol_eq_smul_map_of_homothety (toRescaled c M) hc.out dist_eq, smul_apply, smul_eq_mul,
    Measure.map_apply (show Measurable (toRescaled c M) from measurable_id)
      measurableSet_closedBall, preimage_closedBall]

/-- **The quotient of volumes after a change of scale.** -/
theorem ballRatio_eq (n : ℕ) (p : M) (r : ℝ) :
    ballRatio n (vol n (Rescaled c M)) (toRescaled c M p) (c * r) = ballRatio n (vol n M) p r := by
  have h1 : c ^ n ≠ 0 := pow_ne_zero n hc.out.ne'
  rw [ballRatio, ballRatio, measureReal_def, vol_closedBall, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hc.out.le, mul_pow, mul_left_comm (omega n), mul_div_mul_left _ _ h1,
    measureReal_def]

/-- The same with the radius of the ball of `Rescaled c M`. -/
theorem ballRatio_eq_div (n : ℕ) (p : M) (r : ℝ) :
    ballRatio n (vol n (Rescaled c M)) (toRescaled c M p) r = ballRatio n (vol n M) p (r / c) := by
  rw [← ballRatio_eq (c := c) n p, mul_div_cancel₀ _ hc.out.ne']

end volume

/-- If `e` multiplies the distances by `c`, then `e x` is a regular point if `x` is one. -/
private theorem isRegularPoint_of_homothety.{w} {c : ℝ} [hc : Fact (0 < c)] {n : ℕ} {X Y : Type w}
    [MetricSpace X] [MetricSpace Y] (e : X ≃ Y) (he : ∀ x y, dist (e x) (e y) = c * dist x y)
    {x : X} (h : IsRegularPoint n x) : IsRegularPoint n (e x) := by
  obtain ⟨N, _, _, _, _, _, _, q, r, φ, hr, hq, h1, h2⟩ := h
  have hb : ∀ {A B : Type w} [MetricSpace A] [MetricSpace B] (g : A ≃ B)
      (_ : ∀ x y, dist (g x) (g y) = c * dist x y) (a b : A),
      g b ∈ ball (g a) (c * r) ↔ b ∈ ball a r := fun g hg a b => by
    rw [mem_ball, mem_ball, hg, mul_lt_mul_iff_right₀ hc.out]
  refine ⟨Rescaled c N, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, toRescaled c N q, c * r, fun a => e (φ ((toRescaled c N).symm a)),
    mul_pos hc.out hr, congrArg e hq, ?_, ?_⟩
  · ext y
    obtain ⟨y, rfl⟩ := e.surjective y
    rw [hb e he, ← h1]
    constructor
    · rintro ⟨a, ha, h3⟩
      obtain ⟨a, rfl⟩ := (toRescaled c N).surjective a
      exact ⟨a, (hb _ dist_eq q a).1 ha, e.injective h3⟩
    · rintro ⟨a, ha, rfl⟩
      exact ⟨toRescaled c N a, (hb _ dist_eq q a).2 ha, rfl⟩
  · intro a ha b hb'
    obtain ⟨a, rfl⟩ := (toRescaled c N).surjective a
    obtain ⟨b, rfl⟩ := (toRescaled c N).surjective b
    rw [dist_eq]
    refine (he _ _).trans (congrArg (c * ·) ?_)
    exact h2 a ((hb _ dist_eq q a).1 ha) b ((hb _ dist_eq q b).1 hb')

/-- **The regular points do not change with the scale.** -/
theorem isRegularPoint_iff.{w} {c : ℝ} [hc : Fact (0 < c)] {n : ℕ} {X : Type w} [MetricSpace X]
    {x : X} : IsRegularPoint n (toRescaled c X x) ↔ IsRegularPoint n x := by
  refine ⟨fun h => ?_, isRegularPoint_of_homothety _ dist_eq⟩
  have : Fact (0 < c⁻¹) := ⟨inv_pos.2 hc.out⟩
  refine isRegularPoint_of_homothety (c := c⁻¹) (toRescaled c X).symm (fun a b => ?_) h
  obtain ⟨a, rfl⟩ := (toRescaled c X).surjective a
  obtain ⟨b, rfl⟩ := (toRescaled c X).surjective b
  rw [dist_eq, inv_mul_cancel_left₀ hc.out.ne', Equiv.symm_apply_apply, Equiv.symm_apply_apply]

/-- **An approximation after a change of both scales**: if `f : A → B` is an `ε`-approximation and
the distances of `B` are at most `D`, then `f` is a `(c ε + |c - a| (D + ε))`-approximation for the
distances `a * dist` on `A` and `c * dist` on `B`. -/
theorem _root_.IsApproxIsometry.rescaled {A B : Type*} [MetricSpace A] [MetricSpace B] {ε D : ℝ}
    {f : A → B} (hf : IsApproxIsometry ε f) (hD : ∀ b b' : B, dist b b' ≤ D) (a c : ℝ)
    [Fact (0 < a)] [hc : Fact (0 < c)] : IsApproxIsometry (c * ε + |c - a| * (D + ε))
      fun x : Rescaled a A => toRescaled c B (f ((toRescaled a A).symm x)) := by
  have hc := hc.out
  constructor
  · intro x y
    obtain ⟨x, rfl⟩ := (toRescaled a A).surjective x
    obtain ⟨y, rfl⟩ := (toRescaled a A).surjective y
    have h1 := hf.abs_dist_sub_le x y
    have h2 : dist x y ≤ D + ε := by linarith [(abs_le.1 h1).1, hD (f x) (f y)]
    simp only [Equiv.symm_apply_apply, dist_eq]
    calc |c * dist (f x) (f y) - a * dist x y|
        = |c * (dist (f x) (f y) - dist x y) + (c - a) * dist x y| := by ring_nf
      _ ≤ |c * (dist (f x) (f y) - dist x y)| + |(c - a) * dist x y| := abs_add_le _ _
      _ ≤ c * ε + |c - a| * (D + ε) := by
        rw [abs_mul, abs_mul, abs_of_pos hc, abs_of_nonneg (dist_nonneg (x := x) (y := y))]
        gcongr
  · intro b
    obtain ⟨b, rfl⟩ := (toRescaled c B).surjective b
    obtain ⟨x, hx⟩ := hf.exists_dist_le b
    refine ⟨toRescaled a A x, ?_⟩
    have h1 : 0 ≤ D + ε :=
      add_nonneg (dist_nonneg.trans (hD b b)) (dist_nonneg.trans hx)
    simp only [Equiv.symm_apply_apply, dist_eq]
    have h2 := mul_le_mul_of_nonneg_left hx hc.le
    linarith [mul_nonneg (abs_nonneg (c - a)) h1]

section curvature

variable {c : ℝ} [hc : Fact (0 < c)] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)] [FiniteDimensional ℝ E]

/-- The tensor `⟪R(u, v) w, z⟫` is multiplied by `c²`. -/
theorem riemannAt_eq (x : M) (a : Fin 4 → TangentSpace I x) :
    riemannAt I (toRescaled c M x) (fun i => vector c (a i)) = c ^ 2 * riemannAt I x a :=
  (congrArg (fun u => (inner ℝ u (vector c (a 2)) : ℝ))
    (curvatureAt_eq (c := c) x (a 0) (a 1) (a 3))).trans (inner_eq x _ _)

/-- **`|Rm|` is divided by `c²`.** -/
theorem riemannNorm_eq (x : M) :
    riemannNorm I (toRescaled c M x) = riemannNorm I x / c ^ 2 := by
  have hc0 : c ≠ 0 := hc.out.ne'
  -- the orthonormal basis `c⁻¹ b`
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  let L : TangentSpace I x →ₗ[ℝ] TangentSpace I (toRescaled c M x) :=
    c⁻¹ • (LinearMap.id : TangentSpace I x →ₗ[ℝ] TangentSpace I x)
  have hL : ∀ u, L u = vector c (c⁻¹ • u) := fun u => rfl
  have hLn : ∀ u, ‖L u‖ = ‖u‖ := fun u => by
    rw [hL, norm_eq, norm_smul, Real.norm_of_nonneg (inv_pos.2 hc.out).le,
      mul_inv_cancel_left₀ hc0]
  let e : TangentSpace I x ≃ₗᵢ[ℝ] TangentSpace I (toRescaled c M x) :=
    LinearIsometry.toLinearIsometryEquiv ⟨L, hLn⟩ rfl
  have h1 : curvatureArray (b.map e) = fun i j k l => (c ^ 2)⁻¹ * curvatureArray b i j k l := by
    funext i j k l
    have h2 := riemannAt_eq (c := c) x fun m => c⁻¹ • ![b i, b j, b k, b l] m
    have h3 := (isSmoothTensor_riemannAt.toMultilinearMap x).map_smul_univ (fun _ => c⁻¹)
      ![b i, b j, b k, b l]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h3
    have h4 : riemannAt I x (fun m => c⁻¹ • ![b i, b j, b k, b l] m) =
        c⁻¹ ^ 4 * riemannAt I x ![b i, b j, b k, b l] := h3
    rw [h4] at h2
    have h5 : curvatureArray (b.map e) i j k l = riemannAt I (toRescaled c M x)
        fun m => vector c (c⁻¹ • ![b i, b j, b k, b l] m) := by
      refine congrArg (riemannAt I (toRescaled c M x)) (funext fun m => ?_)
      fin_cases m <;> rfl
    rw [h5, h2, curvatureArray]
    field_simp
  have h2 := normSq_curvatureArray (b.map e)
  have h3 := normSq_curvatureArray b
  rw [h1] at h2
  have h4 : 0 ≤ riemannNorm I (toRescaled c M x) := Real.sqrt_nonneg _
  have h5 : 0 ≤ riemannNorm I x := Real.sqrt_nonneg _
  refine (sq_eq_sq₀ h4 (by positivity)).1 ?_
  rw [← h2, div_pow, ← h3, normSq, normSq, eq_div_iff (by positivity)]
  simp only [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  field_simp

end curvature

end Rescaled

/-! ### Complete Ricci-flat manifolds -/

/-- A smaller set and a greater constant. -/
theorem IsCompleteRicciFlatWithBound.mono {n : ℕ} {M : Type*} [MetricSpace M] {U V : Set M}
    {C D : ℝ} (h : IsCompleteRicciFlatWithBound n M U C) (hVU : V ⊆ U) (hCD : C ≤ D) :
    IsCompleteRicciFlatWithBound n M V D := by
  obtain ⟨h1, h2, i1, i2, i3, i4, i5, h3, h4⟩ := h
  exact ⟨h1, h2, i1, i2, i3, i4, i5, h3, fun y hy => (h4 y (hVU hy)).trans hCD⟩

section complete

variable {n : ℕ} {M : Type*} [MetricSpace M] {c : ℝ} [hc : Fact (0 < c)]

/-- A complete space stays complete after a change of scale. -/
instance Rescaled.completeSpace [h : CompleteSpace M] : CompleteSpace (Rescaled c M) := h

/-- **Change of scale** for complete Ricci-flat manifolds with a bound for the curvature. -/
theorem IsCompleteRicciFlatWithBound.rescaled {U : Set M} {C : ℝ}
    (h : IsCompleteRicciFlatWithBound n M U C) :
    IsCompleteRicciFlatWithBound n (Rescaled c M) ((toRescaled c M).symm ⁻¹' U) (C / c ^ 2) := by
  obtain ⟨h1, h2, _, _, _, _, _, h3, h4⟩ := h
  have h5 : ∀ (x : M) (v w : TangentSpace (𝓡 n) x), ricciAt (𝓡 n) (toRescaled c M x)
      (Rescaled.vector c v) (Rescaled.vector c w) = 0 := fun x v w => by
    rw [Rescaled.ricciAt_eq]
    exact h3 x v w
  have h6 : ∀ x ∈ U, riemannNorm (𝓡 n) (toRescaled c M x) ≤ C / c ^ 2 := fun x hx => by
    rw [Rescaled.riemannNorm_eq]
    exact div_le_div_of_nonneg_right (h4 x hx) (sq_nonneg c)
  exact ⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, h5, h6⟩

/-- **Change of scale** for complete Ricci-flat manifolds. -/
theorem IsCompleteRicciFlat.rescaled (h : IsCompleteRicciFlat n M) :
    IsCompleteRicciFlat n (Rescaled c M) := by
  obtain ⟨h1, h2, _, _, _, _, _, h3⟩ := h
  have h5 : ∀ (x : M) (v w : TangentSpace (𝓡 n) x), ricciAt (𝓡 n) (toRescaled c M x)
      (Rescaled.vector c v) (Rescaled.vector c w) = 0 := fun x v w => by
    rw [Rescaled.ricciAt_eq]
    exact h3 x v w
  exact ⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, h5⟩

end complete

end
