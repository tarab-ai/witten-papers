/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Manifold.Riemannian.RauchBall
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathlib.Analysis.SpecialFunctions.Arsinh

/-!
# Segments of the hyperbolic space in geodesic polar coordinates

On a Euclidean space `V` consider the metric `dr² + (sinh(kr)/k)² dθ²` of the curvature `-k²`. The
segment between two points `z`, `w` with `⟪z, w⟫ > 0` is given by an explicit formula, which comes
from the model on the hyperboloid.

## Main definitions

* `hyperbolicPoint k x`: the point of `V` that belongs to the point `(x, √(1 + |x|²))` of the
  hyperboloid.

## Main statements

* `modelNormSq_hyperbolicPoint`: the norm of the derivative of a curve on the hyperboloid.
* `exists_hyperbolic_segment`: the segment between two points.
* `SectionalBound.dist_le`: the comparison of distances with the space of curvature `-L`, in a
  manifold with sectional curvature between `-L` and `L`.
* `SectionalBound.dist_lt`: near a loop the geodesics are not minimal.
-/

open Set Bundle MeasureTheory Metric
open scoped RealInnerProductSpace ContDiff Manifold

noncomputable section

universe w

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The point with the direction of `x` and the distance `r` from the origin, `sinh(kr) = |x|`. -/
def hyperbolicPoint (k : ℝ) (x : V) : V := (Real.arsinh ‖x‖ / k / ‖x‖) • x

theorem norm_hyperbolicPoint {k : ℝ} (hk : 0 < k) (x : V) :
    ‖hyperbolicPoint k x‖ = Real.arsinh ‖x‖ / k := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [hyperbolicPoint]
  have h1 : 0 < ‖x‖ := norm_pos_iff.2 hx
  have h2 : 0 ≤ Real.arsinh ‖x‖ := Real.arsinh_nonneg_iff.2 h1.le
  rw [hyperbolicPoint, norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ h1.ne']

/-- The point on the hyperboloid that belongs to `z`. -/
theorem hyperbolicPoint_sinh {k : ℝ} (hk : 0 < k) {z : V} (hz : z ≠ 0) :
    hyperbolicPoint k ((Real.sinh (k * ‖z‖) / ‖z‖) • z) = z := by
  have h1 : 0 < ‖z‖ := norm_pos_iff.2 hz
  have h2 : 0 < Real.sinh (k * ‖z‖) := Real.sinh_pos_iff.2 (by positivity)
  have h3 : ‖(Real.sinh (k * ‖z‖) / ‖z‖) • z‖ = Real.sinh (k * ‖z‖) := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ h1.ne']
  rw [hyperbolicPoint, h3, Real.arsinh_sinh, smul_smul]
  have h4 : k * ‖z‖ / k / Real.sinh (k * ‖z‖) * (Real.sinh (k * ‖z‖) / ‖z‖) = 1 := by
    field_simp
  rw [h4, one_smul]

/-- **The norm of the derivative of a curve on the hyperboloid** `T² = 1 + |X|²`, in polar
coordinates. -/
theorem modelNormSq_hyperbolicPoint {k : ℝ} (hk : 0 < k) {X : ℝ → V} {X' : V} {T T' τ : ℝ}
    (hX : HasDerivAt X X' τ) (h0 : X τ ≠ 0) (hT : 0 < T) (h1 : T ^ 2 = 1 + ‖X τ‖ ^ 2)
    (h2 : ⟪X τ, X'⟫ = T * T') (h3 : ‖X'‖ ^ 2 = 1 + T' ^ 2) :
    ∃ y' : V, HasDerivAt (fun τ => hyperbolicPoint k (X τ)) y' τ ∧
      modelNormSq (fun r => Real.sinh (k * r) / k) (hyperbolicPoint k (X τ)) y' = 1 / k ^ 2 := by
  set ρ := ‖X τ‖ with hρ
  have hρ0 : 0 < ρ := norm_pos_iff.2 h0
  have hr0 : 0 < Real.arsinh ρ := Real.arsinh_pos_iff.2 hρ0
  have hd1 : HasDerivAt (fun τ => ‖X τ‖) (T * T' / ρ) τ := by
    have h4 := (hX.norm_sq).sqrt (by positivity)
    simp only [Real.sqrt_sq (norm_nonneg _)] at h4
    refine h4.congr_deriv ?_
    rw [h2, ← hρ]
    field_simp
  have hTs : √(1 + ρ ^ 2) = T := by rw [← h1, Real.sqrt_sq hT.le]
  have hd2 : HasDerivAt (fun τ => Real.arsinh ‖X τ‖ / k) (T' / ρ / k) τ := by
    refine (hd1.arsinh.div_const k).congr_deriv ?_
    rw [← hρ, hTs, smul_eq_mul]
    field_simp
  have hd := (hd2.fun_div hd1 hρ0.ne').fun_smul hX
  set r := Real.arsinh ρ / k with hr
  have hr1 : 0 < r := div_pos hr0 hk
  have hy : ‖hyperbolicPoint k (X τ)‖ = r := norm_hyperbolicPoint hk _
  have hs : Real.sinh (k * r) = ρ := by
    rw [hr, mul_div_cancel₀ _ hk.ne', Real.sinh_arsinh]
  have h4 : ⟪X', X τ⟫ = T * T' := by rw [real_inner_comm, h2]
  have h5 : ⟪X τ, X τ⟫ = ρ ^ 2 := real_inner_self_eq_norm_sq _
  have h6 : ⟪X', X'⟫ = 1 + T' ^ 2 := by rw [real_inner_self_eq_norm_sq, h3]
  set q := (T' / ρ / k * ρ - r * (T * T' / ρ)) / ρ ^ 2 with hq
  refine ⟨(r / ρ) • X' + q • X τ, hd, ?_⟩
  have h7 : ⟪(r / ρ) • X' + q • X τ, hyperbolicPoint k (X τ)⟫ / r = T' / (k * ρ) := by
    rw [show hyperbolicPoint k (X τ) = (r / ρ) • X τ from rfl]
    simp only [inner_add_left, inner_smul_left, inner_smul_right, h4, h5, conj_trivial]
    rw [hq]
    field_simp
    ring
  have h8 : ‖(r / ρ) • X' + q • X τ‖ ^ 2 = (r / ρ) ^ 2 * (1 + T' ^ 2) +
      2 * (r / ρ) * q * (T * T') + q ^ 2 * ρ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, h2, h4, h5, h6,
      conj_trivial]
    ring
  have h9 : ‖(r / ρ) • X' + q • X τ‖ ^ 2 - (T' / (k * ρ)) ^ 2 =
      (r / ρ) ^ 2 * (1 - T' ^ 2 / ρ ^ 2) := by
    have h10 : (r / ρ) * (T * T') / ρ + q * ρ = T' / (k * ρ) := by
      rw [hq]
      field_simp
      ring
    rw [h8, ← h10]
    have h11 : T ^ 2 * T' ^ 2 = T' ^ 2 + ρ ^ 2 * T' ^ 2 := by rw [h1]; ring
    field_simp
    linear_combination -r ^ 2 * h11
  rw [modelNormSq, hy, hs, h7, h9]
  field_simp
  ring

/-- **The segment between two points of the hyperbolic space** of the curvature `-k²`, in polar
coordinates with an origin that is not between the points. Its length is `ℓ / k`, where `ℓ` is
given by the cosine theorem. -/
theorem exists_hyperbolic_segment {k : ℝ} (hk : 0 < k) {z w : V} (hzw : 0 < ⟪z, w⟫) {ℓ : ℝ}
    (hℓ : 0 < ℓ) (hcos : Real.cosh ℓ = Real.cosh (k * ‖z‖) * Real.cosh (k * ‖w‖) -
      Real.sinh (k * ‖z‖) * Real.sinh (k * ‖w‖) * (⟪z, w⟫ / (‖z‖ * ‖w‖))) :
    ∃ y : ℝ → V, y 0 = z ∧ y ℓ = w ∧ ∀ τ ∈ Icc 0 ℓ, ContDiffAt ℝ ∞ y τ ∧ y τ ≠ 0 ∧
      ‖y τ‖ ≤ max ‖z‖ ‖w‖ ∧ ∃ y' : V, HasDerivAt y y' τ ∧
        modelNormSq (fun r => Real.sinh (k * r) / k) (y τ) y' = 1 / k ^ 2 := by
  have hz : z ≠ 0 := by
    rintro rfl
    simp at hzw
  have hw : w ≠ 0 := by
    rintro rfl
    simp at hzw
  have hz0 : 0 < ‖z‖ := norm_pos_iff.2 hz
  have hw0 : 0 < ‖w‖ := norm_pos_iff.2 hw
  set A := Real.cosh (k * ‖z‖) with hA
  set C := Real.cosh (k * ‖w‖) with hC
  set a : V := (Real.sinh (k * ‖z‖) / ‖z‖) • z with ha
  set c : V := (Real.sinh (k * ‖w‖) / ‖w‖) • w with hc
  have hsz : 0 < Real.sinh (k * ‖z‖) := Real.sinh_pos_iff.2 (by positivity)
  have hsw : 0 < Real.sinh (k * ‖w‖) := Real.sinh_pos_iff.2 (by positivity)
  have haa : ⟪a, a⟫ = A ^ 2 - 1 := by
    rw [ha, inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq, conj_trivial, hA,
      Real.cosh_sq]
    field_simp
    ring
  have hcc : ⟪c, c⟫ = C ^ 2 - 1 := by
    rw [hc, inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq, conj_trivial, hC,
      Real.cosh_sq]
    field_simp
    ring
  have hac : ⟪a, c⟫ = A * C - Real.cosh ℓ := by
    rw [hcos, ha, hc, inner_smul_left, inner_smul_right, conj_trivial]
    field_simp
    ring
  have hS : 0 < Real.sinh ℓ := Real.sinh_pos_iff.2 hℓ
  let X : ℝ → V := fun τ => (Real.sinh ℓ)⁻¹ • (Real.sinh (ℓ - τ) • a + Real.sinh τ • c)
  let X' : ℝ → V := fun τ => (Real.sinh ℓ)⁻¹ • (-Real.cosh (ℓ - τ) • a + Real.cosh τ • c)
  let T : ℝ → ℝ := fun τ => (Real.sinh ℓ)⁻¹ * (Real.sinh (ℓ - τ) * A + Real.sinh τ * C)
  let T' : ℝ → ℝ := fun τ => (Real.sinh ℓ)⁻¹ * (-Real.cosh (ℓ - τ) * A + Real.cosh τ * C)
  have hX : ∀ τ, HasDerivAt X (X' τ) τ := fun τ => by
    have h1 : HasDerivAt (fun τ => Real.sinh (ℓ - τ)) (-Real.cosh (ℓ - τ)) τ := by
      simpa using ((hasDerivAt_id τ).const_sub ℓ).sinh
    exact ((h1.smul_const a).fun_add ((Real.hasDerivAt_sinh τ).smul_const c)).const_smul _
  have hKS : Real.cosh ℓ ^ 2 = Real.sinh ℓ ^ 2 + 1 := Real.cosh_sq ℓ
  have hXX : ∀ τ, T τ ^ 2 = 1 + ‖X τ‖ ^ 2 := fun τ => by
    have h1 := Real.cosh_sq τ
    rw [← real_inner_self_eq_norm_sq]
    simp only [X, T, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, haa, hcc,
      hac, real_inner_comm a c, conj_trivial, Real.sinh_sub]
    field_simp
    linear_combination Real.sinh ℓ ^ 2 * h1 - Real.sinh τ ^ 2 * hKS
  have hXX' : ∀ τ, ⟪X τ, X' τ⟫ = T τ * T' τ := fun τ => by
    have h1 := Real.cosh_sq τ
    simp only [X, X', T, T', inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      haa, hcc, hac, real_inner_comm a c, conj_trivial, Real.sinh_sub, Real.cosh_sub]
    field_simp
    linear_combination Real.cosh τ * Real.sinh τ * hKS
  have hX'X' : ∀ τ, ‖X' τ‖ ^ 2 = 1 + T' τ ^ 2 := fun τ => by
    have h1 := Real.cosh_sq τ
    rw [← real_inner_self_eq_norm_sq]
    simp only [X', T', inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, haa, hcc,
      hac, real_inner_comm a c, conj_trivial, Real.cosh_sub]
    field_simp
    linear_combination Real.cosh τ ^ 2 * hKS + Real.sinh ℓ ^ 2 * h1
  have hpos : ∀ τ ∈ Icc 0 ℓ, 0 ≤ Real.sinh (ℓ - τ) ∧ 0 ≤ Real.sinh τ ∧
      0 < Real.sinh (ℓ - τ) + Real.sinh τ := fun τ hτ => by
    have h1 : 0 ≤ Real.sinh (ℓ - τ) := Real.sinh_nonneg_iff.2 (sub_nonneg.2 hτ.2)
    have h2 : 0 ≤ Real.sinh τ := Real.sinh_nonneg_iff.2 hτ.1
    refine ⟨h1, h2, ?_⟩
    rcases hτ.1.eq_or_lt with rfl | h3
    · simpa using hS
    · exact add_pos_of_nonneg_of_pos h1 (Real.sinh_pos_iff.2 h3)
  have hX0 : ∀ τ ∈ Icc 0 ℓ, X τ ≠ 0 := fun τ hτ h0 => by
    obtain ⟨h1, h2, h3⟩ := hpos τ hτ
    have h4 : ⟪X τ, w⟫ = (Real.sinh ℓ)⁻¹ * (Real.sinh (ℓ - τ) *
        (Real.sinh (k * ‖z‖) / ‖z‖ * ⟪z, w⟫) + Real.sinh τ * (Real.sinh (k * ‖w‖) * ‖w‖)) := by
      simp only [X, a, c, inner_add_left, inner_smul_left, conj_trivial, real_inner_self_eq_norm_sq]
      field_simp
    have h5 : 0 < Real.sinh (k * ‖z‖) / ‖z‖ * ⟪z, w⟫ := by positivity
    have h6 : 0 < Real.sinh (k * ‖w‖) * ‖w‖ := by positivity
    rw [h0, inner_zero_left] at h4
    have h7 : 0 < Real.sinh (ℓ - τ) * (Real.sinh (k * ‖z‖) / ‖z‖ * ⟪z, w⟫) +
        Real.sinh τ * (Real.sinh (k * ‖w‖) * ‖w‖) := by
      rcases h2.eq_or_lt with h8 | h8
      · rw [← h8, add_zero] at h3
        exact add_pos_of_pos_of_nonneg (mul_pos h3 h5) (mul_nonneg h2 h6.le)
      · exact add_pos_of_nonneg_of_pos (mul_nonneg h1 h5.le) (mul_pos h8 h6)
    exact (mul_pos (inv_pos.2 hS) h7).ne h4
  have hA0 : 0 < A := Real.cosh_pos _
  have hC0 : 0 < C := Real.cosh_pos _
  have hT : ∀ τ ∈ Icc 0 ℓ, 0 < T τ := fun τ hτ => by
    obtain ⟨h1, h2, h3⟩ := hpos τ hτ
    refine mul_pos (inv_pos.2 hS) ?_
    rcases h2.eq_or_lt with h8 | h8
    · rw [← h8, add_zero] at h3
      exact add_pos_of_pos_of_nonneg (mul_pos h3 hA0) (mul_nonneg h2 hC0.le)
    · exact add_pos_of_nonneg_of_pos (mul_nonneg h1 hA0.le) (mul_pos h8 hC0)
  refine ⟨fun τ => hyperbolicPoint k (X τ), ?_, ?_, fun τ hτ => ⟨?_, ?_, ?_, ?_⟩⟩
  · have h1 : X 0 = a := by simp [X, hS.ne']
    beta_reduce
    rw [h1, ha, hyperbolicPoint_sinh hk hz]
  · have h1 : X ℓ = c := by simp [X, hS.ne']
    beta_reduce
    rw [h1, hc, hyperbolicPoint_sinh hk hw]
  · have h1 : ContDiff ℝ ∞ X := by
      have h2 : ContDiff ℝ ∞ fun τ => Real.sinh (ℓ - τ) :=
        Real.contDiff_sinh.comp (contDiff_const.sub contDiff_id)
      exact ((h2.smul contDiff_const).add (Real.contDiff_sinh.smul contDiff_const)).const_smul _
    have h3 : ContDiffAt ℝ ∞ (fun τ => ‖X τ‖) τ := h1.contDiffAt.norm ℝ (hX0 τ hτ)
    exact ((h3.arsinh.div_const k).div h3 (norm_ne_zero_iff.2 (hX0 τ hτ))).smul h1.contDiffAt
  · rw [← norm_pos_iff, norm_hyperbolicPoint hk]
    exact div_pos (Real.arsinh_pos_iff.2 (norm_pos_iff.2 (hX0 τ hτ))) hk
  · obtain ⟨h1, h2, -⟩ := hpos τ hτ
    set m := max ‖z‖ ‖w‖
    have hm0 : 0 ≤ m := hz0.le.trans (le_max_left _ _)
    rw [norm_hyperbolicPoint hk, div_le_iff₀ hk, mul_comm]
    have h3 : Real.cosh (Real.arsinh ‖X τ‖) = T τ := by
      rw [Real.cosh_arsinh, ← hXX, Real.sqrt_sq (hT τ hτ).le]
    have h4 : A ≤ Real.cosh (k * m) := Real.cosh_le_cosh.2 (by
      rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (le_max_left _ _) hk.le)
    have h5 : C ≤ Real.cosh (k * m) := Real.cosh_le_cosh.2 (by
      rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (le_max_right _ _) hk.le)
    have h6 : Real.sinh (ℓ - τ) + Real.sinh τ ≤ Real.sinh ℓ := by
      have h7 := Real.sinh_add (ℓ - τ) τ
      rw [sub_add_cancel] at h7
      rw [h7]
      exact add_le_add (le_mul_of_one_le_right h1 (Real.one_le_cosh _))
        (le_mul_of_one_le_left h2 (Real.one_le_cosh _))
    have h7 : T τ ≤ Real.cosh (k * m) := by
      calc T τ ≤ (Real.sinh ℓ)⁻¹ * (Real.sinh ℓ * Real.cosh (k * m)) := by
            refine mul_le_mul_of_nonneg_left ?_ (inv_pos.2 hS).le
            refine le_trans ?_ (mul_le_mul_of_nonneg_right h6 (Real.cosh_pos _).le)
            rw [add_mul]
            gcongr
        _ = Real.cosh (k * m) := inv_mul_cancel_left₀ hS.ne' _
    rw [← h3, Real.cosh_le_cosh, abs_of_nonneg (Real.arsinh_nonneg_iff.2 (norm_nonneg _)),
      abs_of_nonneg (by positivity)] at h7
    exact h7
  · exact modelNormSq_hyperbolicPoint hk (hX τ) (hX0 τ hτ) (hT τ hτ) (hXX τ) (hXX' τ) (hX'X' τ)

/-! ### The distance in a manifold with bounded sectional curvature -/

section rauch

variable {n : ℕ} {M : Type w} [MetricSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [RiemannianBundle fun x : M => TangentSpace (𝓡 n) x]
  [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    fun x : M => TangentSpace (𝓡 n) x] [IsRiemannianManifold (𝓡 n) M]

omit [IsManifold (𝓡 n) ∞ M] [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    fun x : M => TangentSpace (𝓡 n) x] in
/-- The distance between the end points of a curve whose speed is bounded. -/
theorem dist_le_of_norm_velocity_le {γ : ℝ → M} {a b C : ℝ} (hab : a ≤ b)
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 n) 1 γ (Icc a b))
    (hC : ∀ t ∈ Icc a b, ‖velocity (𝓡 n) γ t‖ ≤ C) : dist (γ a) (γ b) ≤ C * (b - a) := by
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC a (left_mem_Icc.2 hab))
  have h1 : edist (γ a) (γ b) ≤ ENNReal.ofReal (C * (b - a)) := by
    rw [IsRiemannianManifold.out (I := 𝓡 n)]
    refine (Manifold.riemannianEDist_le_pathELength hγ rfl rfl hab).trans ?_
    rw [Manifold.pathELength_eq_lintegral_mfderiv_Icc, ENNReal.ofReal_mul hC0, ← Real.volume_Icc,
      ← setLIntegral_const]
    refine setLIntegral_mono measurable_const fun t ht => ?_
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hC t ht)
  rw [edist_dist] at h1
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC0 (sub_nonneg.2 hab))).1 h1

variable [CompleteSpace M] [ConnectedSpace M] {p : M} {e : TangentSpace (𝓡 n) p → M} {L : ℝ}

/-- **The distance is at most the distance in the space of the curvature `-L`**, for two points in
the ball of radius `π/√L` of a tangent space. -/
theorem SectionalBound.dist_le (hs : SectionalBound n M L) (hL : 0 < L)
    (he : IsExpAt (𝓡 n) p e) {z w : TangentSpace (𝓡 n) p} (hz : ‖z‖ < Real.pi / √L)
    (hw : ‖w‖ < Real.pi / √L) (hzw : 0 < inner ℝ z w) {ℓ : ℝ} (hℓ : 0 < ℓ)
    (hcos : Real.cosh ℓ = Real.cosh (√L * ‖z‖) * Real.cosh (√L * ‖w‖) -
      Real.sinh (√L * ‖z‖) * Real.sinh (√L * ‖w‖) * (inner ℝ z w / (‖z‖ * ‖w‖))) :
    dist (e z) (e w) ≤ ℓ / √L := by
  have hk : 0 < √L := Real.sqrt_pos.2 hL
  obtain ⟨y, h0, h1, h2⟩ := exists_hyperbolic_segment hk hzw hℓ hcos
  have h3 := dist_le_of_norm_velocity_le (n := n) (γ := fun τ => e (y τ)) (C := 1 / √L) hℓ.le
    (fun τ hτ => (((he.contMDiff (y τ)).of_le (by simp)).comp τ
      ((h2 τ hτ).1.of_le (by simp)).contMDiffAt).contMDiffWithinAt) fun τ hτ => ?_
  · rw [h0, h1, sub_zero, one_div_mul_eq_div] at h3
    exact h3
  · obtain ⟨-, h4, h5, y', h6, h7⟩ := h2 τ hτ
    rw [velocity_comp (he.contMDiff.mdifferentiableAt (by simp)) h6]
    have h8 := hs.sq_norm_mfderiv_le hL he h4 (h5.trans_lt (max_lt hz hw)) y'
    rw [h7, ← one_div_pow] at h8
    exact (abs_le_of_sq_le_sq' h8 (by positivity)).2

/-- **Points near a loop**: let `e z = p`. In a direction whose angle with `z` is so small that the
point `s v` is closer to `z` than to the origin, the geodesic from `p` is not minimal. -/
theorem SectionalBound.dist_lt (hs : SectionalBound n M L) (hL : 0 < L)
    (he : IsExpAt (𝓡 n) p e) {z v : TangentSpace (𝓡 n) p} (hz0 : z ≠ 0) (hep : e z = p)
    (hz : ‖z‖ < Real.pi / √L) (hv : ‖v‖ = 1) {s : ℝ} (h0 : 0 < s) (h1 : s < Real.pi / √L)
    (h : Real.tanh (√L * (‖z‖ / 2)) / Real.tanh (√L * s) < inner ℝ z v / ‖z‖) :
    dist p (e (s • v)) < s := by
  have hk : 0 < √L := Real.sqrt_pos.2 hL
  have ha : 0 < ‖z‖ := norm_pos_iff.2 hz0
  set c := inner ℝ z v / ‖z‖ with hc
  have hA : 0 < √L * ‖z‖ := mul_pos hk ha
  have hB : 0 < √L * s := mul_pos hk h0
  have hsA := Real.sinh_pos_iff.2 hA
  have hsB := Real.sinh_pos_iff.2 hB
  have hcB := Real.cosh_pos (√L * s)
  have htB : 0 < Real.tanh (√L * s) := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_pos hsB hcB
  -- the double of an angle
  have hhalf : Real.sinh (√L * ‖z‖) * Real.tanh (√L * (‖z‖ / 2)) =
      Real.cosh (√L * ‖z‖) - 1 := by
    have h2 : √L * ‖z‖ = 2 * (√L * (‖z‖ / 2)) := by ring
    have h3 := (Real.cosh_pos (√L * (‖z‖ / 2))).ne'
    rw [h2, Real.sinh_two_mul, Real.cosh_two_mul, Real.cosh_sq, Real.tanh_eq_sinh_div_cosh]
    field_simp
    ring
  have h2 : Real.tanh (√L * (‖z‖ / 2)) < c * Real.tanh (√L * s) := (div_lt_iff₀ htB).1 h
  have hc0 : 0 < c := by
    refine lt_of_le_of_lt (div_nonneg ?_ htB.le) h
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_nonneg (Real.sinh_nonneg_iff.2 (by positivity)) (Real.cosh_pos _).le
  have hin : 0 < inner ℝ z v := by
    have h3 := mul_pos hc0 ha
    rwa [hc, div_mul_cancel₀ _ ha.ne'] at h3
  have hc1 : c ≤ 1 := by
    rw [hc, div_le_one ha]
    simpa [hv] using real_inner_le_norm z v
  have hsv : ‖s • v‖ = s := by rw [norm_smul, hv, mul_one, Real.norm_of_nonneg h0.le]
  have hin' : inner ℝ z (s • v) / (‖z‖ * ‖s • v‖) = c := by
    rw [inner_smul_right, hsv, hc]
    field_simp
  set N := Real.cosh (√L * ‖z‖) * Real.cosh (√L * s) -
    Real.sinh (√L * ‖z‖) * Real.sinh (√L * s) * c with hN
  have hNB : N < Real.cosh (√L * s) := by
    have h3 := mul_lt_mul_of_pos_left h2 (mul_pos hsA hcB)
    have h4 : Real.tanh (√L * s) * Real.cosh (√L * s) = Real.sinh (√L * s) := by
      rw [Real.tanh_eq_sinh_div_cosh, div_mul_cancel₀ _ hcB.ne']
    have h5 : Real.sinh (√L * ‖z‖) * Real.cosh (√L * s) * (c * Real.tanh (√L * s)) =
        Real.sinh (√L * ‖z‖) * Real.sinh (√L * s) * c := by
      rw [← h4]
      ring
    have h6 : Real.sinh (√L * ‖z‖) * Real.cosh (√L * s) * Real.tanh (√L * (‖z‖ / 2)) =
        (Real.cosh (√L * ‖z‖) - 1) * Real.cosh (√L * s) := by
      rw [← hhalf]
      ring
    rw [h5, h6] at h3
    rw [hN]
    linarith
  have hN1 : Real.cosh (√L * ‖z‖ - √L * s) ≤ N := by
    rw [Real.cosh_sub, hN]
    exact sub_le_sub_left (mul_le_of_le_one_right (mul_pos hsA hsB).le hc1) _
  rcases ((Real.one_le_cosh _).trans hN1).eq_or_lt with h3 | h3
  · -- the point `s v` is `z`
    rw [← h3] at hN1
    have h4 : √L * ‖z‖ - √L * s = 0 := by
      by_contra h5
      exact hN1.not_gt (Real.one_lt_cosh.2 h5)
    have h5 : ‖z‖ = s := mul_left_cancel₀ hk.ne' (sub_eq_zero.1 h4)
    have h6 : c = 1 := by
      have h7 : Real.sinh (√L * ‖z‖) * Real.sinh (√L * s) * c =
          Real.sinh (√L * ‖z‖) * Real.sinh (√L * s) := by
        have h8 := Real.cosh_sub (√L * ‖z‖) (√L * s)
        rw [h4, Real.cosh_zero] at h8
        linarith
      exact mul_left_cancel₀ (mul_pos hsA hsB).ne' (h7.trans (mul_one _).symm)
    have h7 : z = s • v := by
      have h8 : inner ℝ z v = ‖z‖ * ‖v‖ := by
        rw [hv, mul_one]
        exact (div_eq_one_iff_eq ha.ne').1 h6
      have h9 := inner_eq_norm_mul_iff_real.1 h8
      rwa [hv, one_smul, h5] at h9
    rw [← h7, hep, dist_self]
    exact h0
  · have h4 : Real.cosh (Real.arcosh N) = N := Real.cosh_arcosh h3.le
    have h5 := hs.dist_le hL he hz (by rwa [hsv]) (by
      rw [inner_smul_right]
      exact mul_pos h0 hin) (Real.arcosh_pos h3) (by rw [h4, hin', hsv])
    rw [hep] at h5
    refine h5.trans_lt ?_
    rw [← h4, Real.cosh_lt_cosh, abs_of_nonneg (Real.arcosh_nonneg h3.le), abs_of_pos hB] at hNB
    rwa [div_lt_iff₀ hk, mul_comm]

end rauch

end
