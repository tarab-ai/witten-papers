/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Manifold.Riemannian.Comparison
import Geomlib.Manifold.Riemannian.PathLift
import Geomlib.Manifold.Riemannian.Rauch
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# The exponential map of a manifold with bounded sectional curvature

Let `|K| ≤ L` for the sectional curvature `K`. By the comparison theorem of Rauch the exponential
map has no critical point in the ball of radius `π/√L`, and its derivative there is bounded by the
derivative for the curvature `-L`.

## Main definitions

* `SectionalBound n M L`: all sectional curvatures are between `-L` and `L`.

## Main statements

* `jacobianAt_pos_of_injective`: the Jacobian at a point that is not critical.
* `SectionalBound.isGaussMap`: no critical points in the ball of radius `π/√L`.
* `SectionalBound.sq_norm_mfderiv_le`, `SectionalBound.norm_mfderiv_le`: the upper
  bounds for the derivative.
-/

open Set Filter Module Bundle Metric
open scoped Manifold Topology ContDiff

noncomputable section

universe w

/-- **All sectional curvatures are between `-L` and `L`.** -/
def SectionalBound (n : ℕ) (M : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    [RiemannianBundle fun x : M => TangentSpace (𝓡 n) x]
    [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      fun x : M => TangentSpace (𝓡 n) x] (L : ℝ) : Prop :=
  ∀ (x : M) (u v : TangentSpace (𝓡 n) x), |riemannAt (𝓡 n) x ![u, v, u, v]| ≤
    L * (‖u‖ ^ 2 * ‖v‖ ^ 2 - inner ℝ u v ^ 2)

/-- `sinh x / x` increases. -/
theorem Real.sinh_div_le_sinh_div {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    Real.sinh x / x ≤ Real.sinh y / y := by
  have h1 : ConvexOn ℝ (Ici (0 : ℝ)) Real.sinh := by
    refine MonotoneOn.convexOn_of_deriv (convex_Ici 0) Real.continuous_sinh.continuousOn
      Real.differentiable_sinh.differentiableOn ?_
    rw [interior_Ici, Real.deriv_sinh]
    exact fun a ha b _ hab => Real.cosh_le_cosh.2 (by
      rwa [abs_of_pos ha, abs_of_pos (ha.trans_le hab)])
  simpa using h1.secant_mono (a := 0) self_mem_Ici hx.le (hx.trans_le hxy).le hx.ne'
    (hx.trans_le hxy).ne' hxy

section model

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {sn : ℝ → ℝ} {w u : V}

private theorem inner_div_sq_le (hw : w ≠ 0) (u : V) : (inner ℝ u w / ‖w‖) ^ 2 ≤ ‖u‖ ^ 2 := by
  have h2 : 0 < ‖w‖ := norm_pos_iff.2 hw
  rw [div_pow, div_le_iff₀ (by positivity), ← mul_pow, sq_le_sq,
    abs_of_nonneg (by positivity : 0 ≤ ‖u‖ * ‖w‖)]
  exact abs_real_inner_le_norm u w

private theorem eq_zero_of_modelNormSq_le (hw : w ≠ 0) (hs : 0 < sn ‖w‖)
    (h : modelNormSq sn w u ≤ 0) : u = 0 := by
  rw [modelNormSq] at h
  have h2 : 0 < ‖w‖ := norm_pos_iff.2 hw
  have h5 : 0 < (sn ‖w‖ / ‖w‖) ^ 2 := by positivity
  have h6 := inner_div_sq_le hw u
  have h8 := sq_nonneg (inner ℝ u w / ‖w‖)
  have h9 := mul_nonneg h5.le (sub_nonneg.2 h6)
  have h10 : (sn ‖w‖ / ‖w‖) ^ 2 * (‖u‖ ^ 2 - (inner ℝ u w / ‖w‖) ^ 2) = 0 := by linarith
  have h7 : ‖u‖ ^ 2 = 0 := by
    rcases mul_eq_zero.1 h10 with h | h
    · exact absurd h h5.ne'
    · linarith
  exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h7)

private theorem inner_le_of_modelNormSq_le (hw : w ≠ 0) {a : ℝ} (ha : 0 ≤ a)
    (h : modelNormSq sn w u ≤ a ^ 2) : inner ℝ w u ≤ ‖w‖ * a := by
  rw [modelNormSq] at h
  have h2 : 0 < ‖w‖ := norm_pos_iff.2 hw
  have h7 := mul_nonneg (sq_nonneg (sn ‖w‖ / ‖w‖)) (sub_nonneg.2 (inner_div_sq_le hw u))
  have h9 : (inner ℝ u w / ‖w‖) ^ 2 ≤ a ^ 2 := by linarith
  have h8 := (abs_le.1 (abs_le_of_sq_le_sq h9 ha)).2
  rwa [div_le_iff₀ h2, real_inner_comm, mul_comm] at h8

private theorem modelNormSq_le {c : ℝ} (h1 : 1 ≤ sn ‖w‖ / ‖w‖)
    (h2 : sn ‖w‖ / ‖w‖ ≤ c) : modelNormSq sn w u ≤ (c * ‖u‖) ^ 2 := by
  rw [modelNormSq]
  have h3 : (1 : ℝ) ≤ (sn ‖w‖ / ‖w‖) ^ 2 := one_le_pow₀ h1
  have h4 : (sn ‖w‖ / ‖w‖) ^ 2 ≤ c ^ 2 := pow_le_pow_left₀ (zero_le_one.trans h1) h2 2
  calc (inner ℝ u w / ‖w‖) ^ 2 + (sn ‖w‖ / ‖w‖) ^ 2 * (‖u‖ ^ 2 - (inner ℝ u w / ‖w‖) ^ 2)
      ≤ (sn ‖w‖ / ‖w‖) ^ 2 * ‖u‖ ^ 2 := by nlinarith [sq_nonneg (inner ℝ u w / ‖w‖)]
    _ ≤ c ^ 2 * ‖u‖ ^ 2 := by gcongr
    _ = _ := by ring

end model

section jacobian

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [RiemannianBundle fun x : M => TangentSpace (𝓡 n) x] {p : M} {e : TangentSpace (𝓡 n) p → M}

/-- The Jacobian is positive at a point where the derivative is injective. -/
theorem jacobianAt_pos_of_injective {w : TangentSpace (𝓡 n) p}
    (h : Function.Injective (mfderiv 𝓘(ℝ, TangentSpace (𝓡 n) p) (𝓡 n) e w)) :
    0 < jacobianAt (𝓡 n) e w := by
  have h1 : LinearIndependent ℝ fun i => mfderiv 𝓘(ℝ, TangentSpace (𝓡 n) p) (𝓡 n) e w
      (stdOrthonormalBasis ℝ (TangentSpace (𝓡 n) p) i) :=
    (stdOrthonormalBasis ℝ (TangentSpace (𝓡 n) p)).toBasis.linearIndependent.map'
      (mfderiv 𝓘(ℝ, TangentSpace (𝓡 n) p) (𝓡 n) e w).toLinearMap (LinearMap.ker_eq_bot.2 h)
  exact Real.sqrt_pos.2 (Matrix.posDef_gram_of_linearIndependent (𝕜 := ℝ) h1).det_pos

end jacobian

section rauch

variable {n : ℕ} {M : Type w} [MetricSpace M] [CompleteSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  [RiemannianBundle fun x : M => TangentSpace (𝓡 n) x]
  [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    fun x : M => TangentSpace (𝓡 n) x] [IsRiemannianManifold (𝓡 n) M] {p : M}
  {e : TangentSpace (𝓡 n) p → M} {L : ℝ}

omit [CompleteSpace M] [ConnectedSpace M] [IsRiemannianManifold (𝓡 n) M] in
/-- The derivative of the exponential map at the origin is an isometry. -/
theorem IsExpAt.norm_mfderiv_zero (he : IsExpAt (𝓡 n) p e) (u : TangentSpace (𝓡 n) p) :
    ‖mfderiv 𝓘(ℝ, TangentSpace (𝓡 n) p) (𝓡 n) e 0 u‖ = ‖u‖ := by
  have h1 := he.norm_velocity u 0
  have h2 : HasDerivAt (fun t : ℝ => t • u) u 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const u
  rw [velocity_comp (he.contMDiff.mdifferentiableAt (by simp)) h2] at h1
  have h3 : ∀ w : TangentSpace (𝓡 n) p, w = 0 →
      ‖mfderiv 𝓘(ℝ, TangentSpace (𝓡 n) p) (𝓡 n) e w u‖ =
        ‖mfderiv 𝓘(ℝ, TangentSpace (𝓡 n) p) (𝓡 n) e 0 u‖ := by
    rintro w rfl
    rfl
  rw [← h3 _ (zero_smul ℝ u)]
  exact h1

theorem SectionalBound.sq_norm_mfderiv_ge (hs : SectionalBound n M L) (hL : 0 < L)
    (he : IsExpAt (𝓡 n) p e) {w : TangentSpace (𝓡 n) p} (h0 : w ≠ 0) (hw : ‖w‖ < Real.pi / √L)
    (u : TangentSpace (𝓡 n) p) : modelNormSq (fun r => Real.sin (√L * r) / √L) w u ≤
      ‖mfderiv 𝓘(ℝ, TangentSpace (𝓡 n) p) (𝓡 n) e w u‖ ^ 2 :=
  (rauch n M p e he L hL).2 (fun x u v => (abs_le.1 (hs x u v)).2) w h0 hw u

/-- **No critical points in the ball of radius `π/√L`**, and the lemma of Gauss. -/
theorem SectionalBound.isGaussMap (hs : SectionalBound n M L) (hL : 0 < L)
    (he : IsExpAt (𝓡 n) p e) : IsGaussMap n e (Real.pi / √L) where
  contMDiff := he.contMDiff
  finrank_eq := finrank_euclideanSpace_fin
  injective w hw := by
    refine (injective_iff_map_eq_zero _).2 fun u hu => ?_
    rcases eq_or_ne w 0 with rfl | h0
    · have h1 := he.norm_mfderiv_zero u
      rw [hu, norm_zero] at h1
      exact norm_eq_zero.1 h1.symm
    have h1 := hs.sq_norm_mfderiv_ge hL he h0 hw u
    rw [hu, norm_zero, zero_pow two_ne_zero] at h1
    have h2 : 0 < ‖w‖ := norm_pos_iff.2 h0
    have h3 : 0 < √L := Real.sqrt_pos.2 hL
    refine eq_zero_of_modelNormSq_le h0 ?_ h1
    refine div_pos (Real.sin_pos_of_pos_of_lt_pi (mul_pos h3 h2) ?_) h3
    rwa [mul_comm, ← lt_div_iff₀ h3]
  inner_le w hw u := by
    rcases eq_or_ne w 0 with rfl | h0
    · simp
    exact inner_le_of_modelNormSq_le h0 (norm_nonneg _) (hs.sq_norm_mfderiv_ge hL he h0 hw u)

/-- **The upper bound for the derivative of the exponential map** in the ball of radius `π/√L`. -/
theorem SectionalBound.sq_norm_mfderiv_le (hs : SectionalBound n M L) (hL : 0 < L)
    (he : IsExpAt (𝓡 n) p e) {w : TangentSpace (𝓡 n) p} (h0 : w ≠ 0) (hw : ‖w‖ < Real.pi / √L)
    (u : TangentSpace (𝓡 n) p) : ‖mfderiv 𝓘(ℝ, TangentSpace (𝓡 n) p) (𝓡 n) e w u‖ ^ 2 ≤
      modelNormSq (fun r => Real.sinh (√L * r) / √L) w u := by
  refine (rauch n M p e he L hL).1 (fun x u v => ?_) w h0 (fun t ht => ?_) u
  · rw [neg_mul]
    exact (abs_le.1 (hs x u v)).1
  · refine jacobianAt_pos_of_injective ((hs.isGaussMap hL he).injective _ ?_)
    rw [norm_smul, Real.norm_of_nonneg ht.1.le]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2.le).trans_lt hw

theorem SectionalBound.norm_mfderiv_le (hs : SectionalBound n M L) (hL : 0 < L)
    (he : IsExpAt (𝓡 n) p e) {w : TangentSpace (𝓡 n) p} {r : ℝ} (h0 : 0 < r) (hr : r < Real.pi / √L)
    (hw : ‖w‖ ≤ r) (u : TangentSpace (𝓡 n) p) :
    ‖mfderiv 𝓘(ℝ, TangentSpace (𝓡 n) p) (𝓡 n) e w u‖ ≤
      Real.sinh (√L * r) / (√L * r) * ‖u‖ := by
  have h3 : 0 < √L := Real.sqrt_pos.2 hL
  have h1 : 1 ≤ Real.sinh (√L * r) / (√L * r) := by
    rw [one_le_div (by positivity)]
    exact Real.self_le_sinh_iff.2 (by positivity)
  rcases eq_or_ne w 0 with rfl | hw0
  · rw [he.norm_mfderiv_zero]
    exact le_mul_of_one_le_left (norm_nonneg _) h1
  have h2 : 0 < ‖w‖ := norm_pos_iff.2 hw0
  refine (abs_le_of_sq_le_sq' ((hs.sq_norm_mfderiv_le hL he hw0 (hw.trans_lt hr) u).trans
    (modelNormSq_le ?_ ?_)) (mul_nonneg (zero_le_one.trans h1) (norm_nonneg _))).2
  · rw [div_div, one_le_div (by positivity)]
    exact Real.self_le_sinh_iff.2 (by positivity)
  · rw [div_div]
    exact Real.sinh_div_le_sinh_div (by positivity) (mul_le_mul_of_nonneg_left hw h3.le)

end rauch

end
