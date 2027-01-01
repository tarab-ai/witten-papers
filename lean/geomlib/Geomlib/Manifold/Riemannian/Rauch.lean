/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Analysis.RiccatiComparison
import Geomlib.Manifold.Riemannian.Comparison
import Geomlib.Manifold.Riemannian.GeodesicExamples
import Geomlib.Manifold.Riemannian.HessianRiccati
import Geomlib.Manifold.Riemannian.NormalChart

/-!
# Rauch's comparison theorem

Let `e` be the exponential map at `p`, and `v` a unit vector. As long as there is no conjugate
point on the geodesic `t ↦ e(t v)`, the coordinates `y(t)` of `de_{tv} u` in a parallel frame
satisfy `y' = S y`, where `S` is the solution of the equation of Riccati. For curvature `≥ -L` and
for curvature `≤ L` the quotient `⟪S y, y⟫ / |y|²` is compared with the solution of the scalar
equation with constant curvature. No Jacobi fields and no index form are used, and the manifold need
not be complete.

## Main statements

* `IsRiccati.dotProduct_le_coth`, `IsRiccati.cot_le_dotProduct`: the comparison for `S`.
* `IsExpAt.norm_mfderiv_le`: `|de_{tv} u| ≤ sinh(√L t) / (√L t) |u|` for curvature `≥ -L`, before
  the first conjugate point.
* `IsExpAt.jacobianAt_pos_of_le`: there is no conjugate point before `π / √L` for curvature `≤ L`.
* `IsExpAt.le_norm_mfderiv`: `|de_{tv} u| ≥ sin(√L t) / (√L t) |u|` for curvature `≤ L`.
* `IsExpAt.norm_mfderiv_sq`: the radial and the orthogonal part, from the lemma of Gauss.
* `rauch`: the statement `Rauch n` for all `n`.
-/

open Set Filter Module Bundle Metric CovariantDerivative
open scoped Manifold Topology ContDiff Matrix

noncomputable section

universe w

/-! ### Two lemmas on real functions and matrices -/

/-- If `N' = 2 Q` and `Q ≤ (sn'/sn - 1/t) N`, then `N (t / sn)²` does not increase. -/
private theorem le_sq_mul_of_hasDerivAt {N Q sn sn' : ℝ → ℝ} {T N₀ : ℝ}
    (hsn : ∀ t ∈ Ioo 0 T, HasDerivAt sn (sn' t) t) (hpos : ∀ t ∈ Ioo 0 T, 0 < sn t)
    (h1 : Tendsto (fun t => sn t / t) (𝓝[>] 0) (𝓝 1))
    (hN : ∀ t ∈ Ioo 0 T, HasDerivAt N (2 * Q t) t)
    (hQ : ∀ t ∈ Ioo 0 T, Q t ≤ (sn' t / sn t - 1 / t) * N t)
    (h0 : Tendsto N (𝓝[>] 0) (𝓝 N₀)) {t : ℝ} (ht : t ∈ Ioo 0 T) : N t ≤ (sn t / t) ^ 2 * N₀ := by
  have hG : ∀ s ∈ Ioo 0 T, HasDerivAt (fun s => N s * (s / sn s) ^ 2)
      (2 * (s / sn s) ^ 2 * (Q s - (sn' s / sn s - 1 / s) * N s)) s := fun s hs => by
    have h2 := (hpos s hs).ne'
    have h3 := hs.1.ne'
    refine ((hN s hs).mul (((hasDerivAt_id s).div (hsn s hs) h2).fun_pow 2)).congr_deriv ?_
    simp only [id, Pi.div_apply]
    push_cast
    field_simp
    ring
  have hanti : AntitoneOn (fun s => N s * (s / sn s) ^ 2) (Ioo 0 T) :=
    antitoneOn_of_deriv_nonpos (convex_Ioo 0 T)
      (fun s hs => (hG s hs).continuousAt.continuousWithinAt)
      (fun s hs => (hG s (interior_subset hs)).differentiableAt.differentiableWithinAt)
      fun s hs => by
        have hs1 := interior_subset hs
        rw [(hG s hs1).deriv]
        exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.2 (hQ s hs1))
  have hlim : Tendsto (fun s => N s * (s / sn s) ^ 2) (𝓝[>] 0) (𝓝 N₀) := by
    have h2 := h0.mul ((h1.inv₀ one_ne_zero).pow 2)
    simpa only [inv_div, inv_one, one_pow, mul_one] using h2
  have hle : N t * (t / sn t) ^ 2 ≤ N₀ := by
    refine ge_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsGT ht.1] with s hs
    exact hanti ⟨hs.1, hs.2.trans ht.2⟩ ht hs.2.le
  have h2 := hpos t ht
  have h3 := ht.1
  calc N t = (sn t / t) ^ 2 * (N t * (t / sn t) ^ 2) := by field_simp
    _ ≤ _ := by gcongr

/-- The inequality of Cauchy and Schwarz for `dotProduct`. -/
private theorem dotProduct_sq_le {ι : Type*} [Fintype ι] (y z : ι → ℝ) :
    (y ⬝ᵥ z) ^ 2 ≤ (y ⬝ᵥ y) * (z ⬝ᵥ z) := by
  simpa only [dotProduct, ← sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ y z

/-- The quotient of a quadratic form by the norm goes to `0` with its matrix. -/
private theorem tendsto_quad_div {ι : Type*} [Fintype ι] {S : ℝ → Matrix ι ι ℝ} (y : ℝ → ι → ℝ)
    {l : Filter ℝ} (h : ∀ i j, Tendsto (fun t => S t i j) l (𝓝 0)) :
    Tendsto (fun t => (y t ⬝ᵥ S t *ᵥ y t) / (y t ⬝ᵥ y t)) l (𝓝 0) := by
  have h1 : ∀ t, (y t ⬝ᵥ S t *ᵥ y t) / (y t ⬝ᵥ y t) =
      ∑ i, ∑ j, S t i j * (y t i * y t j / (y t ⬝ᵥ y t)) := fun t => by
    simp only [dotProduct, Matrix.mulVec, Finset.sum_div, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have h2 : ∀ t i, |y t i| ≤ √(y t ⬝ᵥ y t) := fun t i => by
    refine Real.abs_le_sqrt ?_
    simp only [dotProduct, ← sq]
    exact Finset.single_le_sum (f := fun i => y t i ^ 2) (fun i _ => sq_nonneg _)
      (Finset.mem_univ i)
  have h0 : ∀ t, 0 ≤ y t ⬝ᵥ y t := fun t => Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have h3 : ∀ t i j, ‖y t i * y t j / (y t ⬝ᵥ y t)‖ ≤ 1 := fun t i j => by
    rw [norm_div, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_of_nonneg (h0 t)]
    refine div_le_one_of_le₀ ?_ (h0 t)
    calc |y t i| * |y t j| ≤ √(y t ⬝ᵥ y t) * √(y t ⬝ᵥ y t) := by
          gcongr <;> exact h2 t _
      _ = _ := Real.mul_self_sqrt (h0 t)
  simp only [h1]
  rw [← Finset.sum_const_zero (s := (Finset.univ : Finset ι))]
  refine tendsto_finsetSum _ fun i _ => ?_
  rw [← Finset.sum_const_zero (s := (Finset.univ : Finset ι))]
  refine tendsto_finsetSum _ fun j _ => ?_
  exact (h i j).zero_mul_isBoundedUnder_le ⟨1, eventually_map.2 (.of_forall fun t => h3 t i j)⟩

/-- The derivative of a quadratic form for a symmetric solution of the equation of Riccati. -/
private theorem hasDerivAt_quad {ι : Type*} [Fintype ι] {S : ℝ → Matrix ι ι ℝ} {K : Matrix ι ι ℝ}
    {t : ℝ} (hsymm : (S t).IsSymm)
    (hS : ∀ i j, HasDerivAt (fun t => S t i j) (-(2 / t) * S t i j - (S t * S t) i j - K i j) t)
    {y : ℝ → ι → ℝ} {y' : ι → ℝ} (hy : ∀ i, HasDerivAt (fun t => y t i) (y' i) t) :
    HasDerivAt (fun t => y t ⬝ᵥ S t *ᵥ y t) (2 * (y' ⬝ᵥ S t *ᵥ y t) -
      2 / t * (y t ⬝ᵥ S t *ᵥ y t) - (S t *ᵥ y t) ⬝ᵥ (S t *ᵥ y t) - y t ⬝ᵥ K *ᵥ y t) t := by
  have h1 : (fun t => y t ⬝ᵥ S t *ᵥ y t) = fun t => ∑ i, ∑ j, y t i * (S t i j * y t j) := by
    funext t
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  have h2 : ∀ (a b : ι → ℝ) (A : Matrix ι ι ℝ),
      ∑ i, ∑ j, a i * (A i j * b j) = a ⬝ᵥ A *ᵥ b := fun a b A => by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  rw [h1]
  refine (HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ =>
    (hy i).fun_mul ((hS i j).fun_mul (hy j))).congr_deriv ?_
  have h3 : y t ⬝ᵥ S t *ᵥ y' = y' ⬝ᵥ S t *ᵥ y t := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hsymm.eq, dotProduct_comm]
  have h4 : y t ⬝ᵥ (S t * S t) *ᵥ y t = (S t *ᵥ y t) ⬝ᵥ (S t *ᵥ y t) := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hsymm.eq]
  calc _ = (∑ i, ∑ j, y' i * (S t i j * y t j)) + (∑ i, ∑ j, y t i * (S t i j * y' j)) -
        2 / t * (∑ i, ∑ j, y t i * (S t i j * y t j)) -
          (∑ i, ∑ j, y t i * ((S t * S t) i j * y t j)) - ∑ i, ∑ j, y t i * (K i j * y t j) := by
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    _ = _ := by
        rw [h2, h2, h2, h2, h2, h3, h4]
        ring

/-- The derivative of `|y|²` for a solution of `y' = S y`. -/
private theorem hasDerivAt_dotProduct_self {ι : Type*} [Fintype ι] {S : Matrix ι ι ℝ} {t : ℝ}
    {y : ℝ → ι → ℝ} (hy : ∀ i, HasDerivAt (fun t => y t i) ((S *ᵥ y t) i) t) :
    HasDerivAt (fun t => y t ⬝ᵥ y t) (2 * (y t ⬝ᵥ S *ᵥ y t)) t := by
  refine (HasDerivAt.fun_sum fun i _ => (hy i).fun_mul (hy i)).congr_deriv ?_
  rw [dotProduct, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

variable {n : ℕ} {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [RiemannianBundle fun x : M => TangentSpace (𝓡 n) x]
  [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    fun x : M => TangentSpace (𝓡 n) x]
  {p : M} {e : TangentSpace (𝓡 n) p → M} {L T : ℝ} {v u : TangentSpace (𝓡 n) p}

/-! ### The differential of a smooth map from a tangent space -/

omit [IsManifold (𝓡 n) ∞ M] [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    fun x : M => TangentSpace (𝓡 n) x] in
private theorem jacobianAt_pos_iff {w : TangentSpace (𝓡 n) p} :
    0 < jacobianAt (𝓡 n) e w ↔ ∀ u : TangentSpace (𝓡 n) p,
      mfderiv 𝓘(ℝ, TangentSpace (𝓡 n) p) (𝓡 n) e w u = 0 → u = 0 :=
  (jacobianAt_pos_iff_injective e w).trans (injective_iff_map_eq_zero _)

/-- The length of the image of a fixed vector is a continuous function. -/
private theorem continuous_norm_mfderiv (he : IsExpAt (𝓡 n) p e) (u : TangentSpace (𝓡 n) p) :
    Continuous fun w => ‖mfderiv 𝓘(ℝ, TangentSpace (𝓡 n) p) (𝓡 n) e w u‖ := by
  have h1 := contDiff_inner_mfderiv he.contMDiff (A := fun _ => u) (B := fun _ => u)
    contDiff_const contDiff_const
  simpa only [real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)] using h1.continuous.sqrt

private theorem norm_mfderiv_zero (he : IsExpAt (𝓡 n) p e) (u : TangentSpace (𝓡 n) p) :
    ‖mfderiv 𝓘(ℝ, TangentSpace (𝓡 n) p) (𝓡 n) e 0 u‖ = ‖u‖ := by
  have h1 := he.inner_mfderiv_zero u u
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h1
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h1

/-! ### The quadratic form of the equation of Riccati -/

/-- The Jacobi operator as a quadratic form in a frame. -/
private theorem jacobiAt_sum_smul {ι : Type*} [Fintype ι] (x : M) (g : TangentSpace (𝓡 n) x)
    (a : ι → TangentSpace (𝓡 n) x) (z : ι → ℝ) :
    z ⬝ᵥ (Matrix.of fun i j => jacobiAt (𝓡 n) x g (a i) (a j)) *ᵥ z =
      jacobiAt (𝓡 n) x g (∑ i, z i • a i) (∑ i, z i • a i) := by
  let B : TangentSpace (𝓡 n) x →ₗ[ℝ] TangentSpace (𝓡 n) x →ₗ[ℝ] ℝ :=
    LinearMap.mk₂ ℝ (jacobiAt (𝓡 n) x g)
      (fun a a' b => by simp [jacobiAt, riemannAt, curvatureAt_add_middle, inner_add_left])
      (fun c a b => by simp [jacobiAt, riemannAt, curvatureAt_smul_middle, real_inner_smul_left])
      (fun a b b' => by simp [jacobiAt, riemannAt, curvatureAt_add_right, inner_add_left])
      (fun c a b => by simp [jacobiAt, riemannAt, curvatureAt_smul_right, real_inner_smul_left])
  have h1 : B (∑ i, z i • a i) (∑ i, z i • a i) =
      ∑ i, ∑ j, z i * (B (a i) (a j) * z j) := by
    simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  change _ = B (∑ i, z i • a i) (∑ i, z i • a i)
  rw [h1]
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Matrix.of_apply]
  rfl

section quadratic

variable {P : Fin n → ∀ t : ℝ, TangentSpace (𝓡 n) (e (t • v))}
  {S : ℝ → Matrix (Fin n) (Fin n) ℝ}

/-- The square of the length of a combination of the vectors of the frame. -/
private theorem IsRiccati.norm_sum_sq (h : IsRiccati (𝓡 n) e v T P S) {t : ℝ} (ht : t ∈ Ico 0 T)
    (z : Fin n → ℝ) : ‖∑ i, z i • P i t‖ ^ 2 = z ⬝ᵥ z := by
  rw [← real_inner_self_eq_norm_sq, (h.orthonormal t ht).inner_sum]
  rfl

/-- The derivative of the quadratic form of `S` along a curve of coordinates. -/
private theorem IsRiccati.hasDerivAt_dotProduct (h : IsRiccati (𝓡 n) e v T P S) {t : ℝ}
    (ht : t ∈ Ioo 0 T) {y : ℝ → Fin n → ℝ} {y' : Fin n → ℝ}
    (hy : ∀ i, HasDerivAt (fun t => y t i) (y' i) t) :
    HasDerivAt (fun t => y t ⬝ᵥ S t *ᵥ y t) (2 * (y' ⬝ᵥ S t *ᵥ y t) -
      2 / t * (y t ⬝ᵥ S t *ᵥ y t) - (S t *ᵥ y t) ⬝ᵥ (S t *ᵥ y t) -
        jacobiAt (𝓡 n) (e (t • v)) (velocity (𝓡 n) (fun t : ℝ => e (t • v)) t)
          (∑ i, y t i • P i t) (∑ i, y t i • P i t)) t := by
  rw [← jacobiAt_sum_smul]
  exact hasDerivAt_quad (h.isSymm t ht) (fun i j => h.hasDerivAt t ht i j) hy

/-- **The comparison for curvature `≥ -L`**: `S ≤ √L coth(√L t) - 1/t`. -/
theorem IsRiccati.dotProduct_le_coth (h : IsRiccati (𝓡 n) e v T P S) (he : IsExpAt (𝓡 n) p e)
    (hv : ‖v‖ = 1) (hL : 0 < L)
    (hK : ∀ (x : M) (u v : TangentSpace (𝓡 n) x),
      -L * (‖u‖ ^ 2 * ‖v‖ ^ 2 - inner ℝ u v ^ 2) ≤ riemannAt (𝓡 n) x ![u, v, u, v])
    {t : ℝ} (ht : t ∈ Ioo 0 T) (z : Fin n → ℝ) : z ⬝ᵥ S t *ᵥ z ≤
      (√L * (Real.cosh (√L * t) / Real.sinh (√L * t)) - 1 / t) * (z ⬝ᵥ z) := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  have hN : 0 < z ⬝ᵥ z := (Finset.sum_nonneg fun i _ => mul_self_nonneg (z i)).lt_of_ne'
    (dotProduct_self_eq_zero.not.2 hz)
  have hq : ∀ s ∈ Ioo 0 T, HasDerivAt (fun s => (z ⬝ᵥ S s *ᵥ z) / (z ⬝ᵥ z)) _ s := fun s hs =>
    (h.hasDerivAt_dotProduct hs (y := fun _ => z) (y' := 0)
      fun i => hasDerivAt_const s (z i)).div_const _
  have key := riccati_le_coth hL hq (fun s hs => ?_) (tendsto_quad_div (fun _ => z) h.tendsto) ht
  · have h1 := (div_le_iff₀ hN).1 (le_sub_iff_add_le'.2 key)
    exact h1
  · have hs' : s ∈ Ico 0 T := ⟨hs.1.le, hs.2⟩
    have h1 := hK (e (s • v)) (velocity (𝓡 n) (fun t : ℝ => e (t • v)) s) (∑ i, z i • P i s)
    rw [he.norm_velocity, hv, h.norm_sum_sq hs'] at h1
    have h2 : -L * (z ⬝ᵥ z) ≤ jacobiAt (𝓡 n) (e (s • v))
        (velocity (𝓡 n) (fun t : ℝ => e (t • v)) s) (∑ i, z i • P i s) (∑ i, z i • P i s) := by
      refine le_trans ?_ h1
      nlinarith [sq_nonneg (inner ℝ (velocity (𝓡 n) (fun t : ℝ => e (t • v)) s)
        (∑ i, z i • P i s) : ℝ)]
    have h3 := dotProduct_sq_le z (S s *ᵥ z)
    set Q := z ⬝ᵥ S s *ᵥ z
    set N := z ⬝ᵥ z
    set W := S s *ᵥ z ⬝ᵥ S s *ᵥ z
    rw [zero_dotProduct, mul_zero, zero_sub, div_le_iff₀ hN]
    have h4 : (-(2 / s) * (Q / N) - (Q / N) ^ 2 + L) * N = -(2 / s * Q) - Q ^ 2 / N + L * N := by
      field_simp
    have h5 : Q ^ 2 / N ≤ W := (div_le_iff₀' hN).2 h3
    rw [h4]
    linarith

/-- **The comparison for curvature `≤ L`**: `⟪S y, y⟫ ≥ (√L cot(√L t) - 1/t) |y|²` for the solutions
of `y' = S y`. -/
theorem IsRiccati.cot_le_dotProduct (h : IsRiccati (𝓡 n) e v T P S) (he : IsExpAt (𝓡 n) p e)
    (hv : ‖v‖ = 1) (hL : 0 < L) (hT : T ≤ Real.pi / √L)
    (hK : ∀ (x : M) (u v : TangentSpace (𝓡 n) x),
      riemannAt (𝓡 n) x ![u, v, u, v] ≤ L * (‖u‖ ^ 2 * ‖v‖ ^ 2 - inner ℝ u v ^ 2))
    {y : ℝ → Fin n → ℝ}
    (hy : ∀ t ∈ Ioo 0 T, ∀ i, HasDerivAt (fun t => y t i) ((S t *ᵥ y t) i) t)
    (hy0 : ∀ t ∈ Ioo 0 T, y t ≠ 0) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    (√L * (Real.cos (√L * t) / Real.sin (√L * t)) - 1 / t) * (y t ⬝ᵥ y t) ≤
      y t ⬝ᵥ S t *ᵥ y t := by
  have hN : ∀ s ∈ Ioo 0 T, 0 < y s ⬝ᵥ y s := fun s hs =>
    (Finset.sum_nonneg fun i _ => mul_self_nonneg (y s i)).lt_of_ne'
      (dotProduct_self_eq_zero.not.2 (hy0 s hs))
  have hN' : ∀ s ∈ Ioo 0 T, HasDerivAt (fun s => y s ⬝ᵥ y s) (2 * (y s ⬝ᵥ S s *ᵥ y s)) s :=
    fun s hs => hasDerivAt_dotProduct_self (hy s hs)
  have hq : ∀ s ∈ Ioo 0 T, HasDerivAt (fun s => (y s ⬝ᵥ S s *ᵥ y s) / (y s ⬝ᵥ y s)) _ s :=
    fun s hs => (h.hasDerivAt_dotProduct hs (hy s hs)).fun_div (hN' s hs) (hN s hs).ne'
  have key := cot_le_riccati hL hT hq (fun s hs => ?_) (tendsto_quad_div y h.tendsto) ht
  · exact (le_div_iff₀ (hN t ht)).1 (sub_le_iff_le_add'.2 key)
  · have hs' : s ∈ Ico 0 T := ⟨hs.1.le, hs.2⟩
    have hNs := hN s hs
    have h1 := hK (e (s • v)) (velocity (𝓡 n) (fun t : ℝ => e (t • v)) s) (∑ i, y s i • P i s)
    rw [he.norm_velocity, hv, h.norm_sum_sq hs'] at h1
    have h2 : jacobiAt (𝓡 n) (e (s • v)) (velocity (𝓡 n) (fun t : ℝ => e (t • v)) s)
        (∑ i, y s i • P i s) (∑ i, y s i • P i s) ≤ L * (y s ⬝ᵥ y s) := by
      refine h1.trans ?_
      nlinarith [sq_nonneg (inner ℝ (velocity (𝓡 n) (fun t : ℝ => e (t • v)) s)
        (∑ i, y s i • P i s) : ℝ)]
    have h3 := dotProduct_sq_le (y s) (S s *ᵥ y s)
    set Q := y s ⬝ᵥ S s *ᵥ y s
    set N := y s ⬝ᵥ y s
    set W := S s *ᵥ y s ⬝ᵥ S s *ᵥ y s
    have h5 : Q ^ 2 / N ≤ W := (div_le_iff₀' hNs).2 h3
    rw [le_div_iff₀ (by positivity)]
    have h4 : (-(2 / s) * (Q / N) - (Q / N) ^ 2 - L) * N ^ 2 =
        (-(2 / s * Q) - Q ^ 2 / N - L * N) * N := by
      field_simp
    have h6 : Q * (2 * Q) = 2 * (Q ^ 2 / N) * N := by field_simp
    rw [h4, h6, ← sub_mul]
    refine mul_le_mul_of_nonneg_right ?_ hNs.le
    linarith

end quadratic

/-! ### The differential of the exponential map -/

/-- The square of the length of the image of `u`, in the coordinates of the frame. -/
theorem IsRiccati.norm_mfderiv_sq_eq {P : Fin n → ∀ t : ℝ, TangentSpace (𝓡 n) (e (t • v))}
    {S : ℝ → Matrix (Fin n) (Fin n) ℝ} (h : IsRiccati (𝓡 n) e v T P S) {t : ℝ} (ht : t ∈ Ico 0 T)
    (a : TangentSpace (𝓡 n) (e (t • v))) :
    ‖a‖ ^ 2 = (fun i => inner ℝ (P i t) a) ⬝ᵥ fun i => (inner ℝ (P i t) a : ℝ) := by
  have h1 := (h.basis ht).sum_sq_norm_inner_right a
  simp only [h.basis_apply ht, Real.norm_eq_abs, sq_abs] at h1
  rw [← h1]
  exact Finset.sum_congr rfl fun i _ => sq _

/-- For `t → 0` the image of `u` has the length of `u`. -/
theorem IsExpAt.tendsto_norm_mfderiv_sq (he : IsExpAt (𝓡 n) p e)
    (v u : TangentSpace (𝓡 n) p) :
    Tendsto (fun t : ℝ => ‖mfderiv 𝓘(ℝ, TangentSpace (𝓡 n) p) (𝓡 n) e (t • v) u‖ ^ 2) (𝓝[>] 0)
      (𝓝 (‖u‖ ^ 2)) := by
  have h1 : Continuous fun t : ℝ => t • v := by fun_prop
  have h2 := ((continuous_norm_mfderiv he u).comp h1).pow 2
  have h3 : ‖mfderiv 𝓘(ℝ, TangentSpace (𝓡 n) p) (𝓡 n) e ((0 : ℝ) • v) u‖ ^ 2 = ‖u‖ ^ 2 := by
    have h4 := congrArg (fun w => ‖mfderiv 𝓘(ℝ, TangentSpace (𝓡 n) p) (𝓡 n) e w u‖ ^ 2)
      (zero_smul ℝ v)
    exact h4.trans (congrArg (· ^ 2) (norm_mfderiv_zero he u))
  rw [← h3]
  exact (h2.tendsto 0).mono_left nhdsWithin_le_nhds

/-- The length of the image of `u` is continuous from the left along the geodesic. -/
private theorem IsExpAt.continuousWithinAt_norm_mfderiv (he : IsExpAt (𝓡 n) p e)
    (v u : TangentSpace (𝓡 n) p) (T : ℝ) :
    Tendsto (fun t : ℝ => ‖mfderiv 𝓘(ℝ, TangentSpace (𝓡 n) p) (𝓡 n) e (t • v) u‖) (𝓝[<] T)
      (𝓝 ‖mfderiv 𝓘(ℝ, TangentSpace (𝓡 n) p) (𝓡 n) e (T • v) u‖) := by
  have h1 : Continuous fun t : ℝ => t • v := by fun_prop
  exact (((continuous_norm_mfderiv he u).comp h1).tendsto T).mono_left
    nhdsWithin_le_nhds

/-- **Curvature `≥ -L`**: an upper bound for the differential of the exponential map, before the
first conjugate point. -/
theorem IsExpAt.norm_mfderiv_le (he : IsExpAt (𝓡 n) p e) (hL : 0 < L)
    (hK : ∀ (x : M) (u v : TangentSpace (𝓡 n) x),
      -L * (‖u‖ ^ 2 * ‖v‖ ^ 2 - inner ℝ u v ^ 2) ≤ riemannAt (𝓡 n) x ![u, v, u, v])
    (hv : ‖v‖ = 1) (h : ∀ t ∈ Ioo 0 T, 0 < jacobianAt (𝓡 n) e (t • v))
    (u : TangentSpace (𝓡 n) p) {t : ℝ} (ht : t ∈ Ioc 0 T) :
    ‖mfderiv 𝓘(ℝ, TangentSpace (𝓡 n) p) (𝓡 n) e (t • v) u‖ ≤
      Real.sinh (√L * t) / √L / t * ‖u‖ := by
  have hT : 0 < T := ht.1.trans_le ht.2
  have ha : 0 < √L := Real.sqrt_pos.2 hL
  obtain ⟨P, S, hS, hd⟩ := he.exists_isRiccati hv hT h
  have key : ∀ t ∈ Ioo 0 T, ‖mfderiv 𝓘(ℝ, TangentSpace (𝓡 n) p) (𝓡 n) e (t • v) u‖ ≤
      Real.sinh (√L * t) / √L / t * ‖u‖ := by
    intro t ht
    let y : ℝ → Fin n → ℝ := fun t i =>
      inner ℝ (P i t) (mfderiv 𝓘(ℝ, TangentSpace (𝓡 n) p) (𝓡 n) e (t • v) u)
    have hy : ∀ t ∈ Ioo 0 T, ∀ i, HasDerivAt (fun t => y t i) ((S t *ᵥ y t) i) t := fun t ht i =>
      hd t ht u i
    have hyN : ∀ t ∈ Ico 0 T,
        ‖mfderiv 𝓘(ℝ, TangentSpace (𝓡 n) p) (𝓡 n) e (t • v) u‖ ^ 2 = y t ⬝ᵥ y t :=
      fun t ht => hS.norm_mfderiv_sq_eq ht _
    have hN : ∀ s ∈ Ioo 0 T, HasDerivAt (fun s => y s ⬝ᵥ y s) (2 * (y s ⬝ᵥ S s *ᵥ y s)) s :=
      fun s hs => hasDerivAt_dotProduct_self (hy s hs)
    have hN0 : Tendsto (fun s => y s ⬝ᵥ y s) (𝓝[>] 0) (𝓝 (‖u‖ ^ 2)) := by
      refine (he.tendsto_norm_mfderiv_sq v u).congr' ?_
      filter_upwards [Ioo_mem_nhdsGT hT] with s hs using hyN s ⟨hs.1.le, hs.2⟩
    have hsn : ∀ s, HasDerivAt (fun s => Real.sinh (√L * s) / √L) (Real.cosh (√L * s)) s :=
      fun s => by
        have h1 : HasDerivAt (fun s => √L * s) √L s := by
          simpa using (hasDerivAt_id s).const_mul √L
        exact (h1.sinh.div_const √L).congr_deriv (mul_div_cancel_right₀ _ ha.ne')
    have hpos : ∀ s ∈ Ioo 0 T, 0 < Real.sinh (√L * s) / √L := fun s hs =>
      div_pos (Real.sinh_pos_iff.2 (mul_pos ha hs.1)) ha
    have h1 : Tendsto (fun s => Real.sinh (√L * s) / √L / s) (𝓝[>] 0) (𝓝 1) := by
      have := (hsn 0).tendsto_slope_zero_right
      simpa [div_eq_inv_mul] using this
    have h2 := le_sq_mul_of_hasDerivAt (fun s _ => hsn s) hpos h1 hN (fun s hs => ?_) hN0 ht
    · rw [← hyN t ⟨ht.1.le, ht.2⟩, ← mul_pow] at h2
      have h3 := (hpos t ht).le
      have h4 := ht.1.le
      exact le_of_sq_le_sq h2 (by positivity)
    · have h3 := hS.dotProduct_le_coth he hv hL hK hs (y s)
      rwa [← mul_div_assoc, ← div_div_eq_mul_div, div_div_eq_mul_div, mul_comm √L,
        ← div_div_eq_mul_div] at h3
  rcases ht.2.lt_or_eq with h1 | rfl
  · exact key t ⟨ht.1, h1⟩
  · refine le_of_tendsto_of_tendsto (he.continuousWithinAt_norm_mfderiv v u t)
      (g := fun t => Real.sinh (√L * t) / √L / t * ‖u‖) ?_ ?_
    · have h2 : ContinuousAt (fun t => Real.sinh (√L * t) / √L / t * ‖u‖) t :=
        ((Continuous.continuousAt (by fun_prop)).div continuousAt_id ht.1.ne').mul
          continuousAt_const
      exact h2.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsLT ht.1] with s hs using key s hs

/-- **Curvature `≤ L`**: a lower bound for the differential of the exponential map, before the first
conjugate point. -/
private theorem IsExpAt.le_norm_mfderiv_of_pos (he : IsExpAt (𝓡 n) p e) (hL : 0 < L)
    (hK : ∀ (x : M) (u v : TangentSpace (𝓡 n) x),
      riemannAt (𝓡 n) x ![u, v, u, v] ≤ L * (‖u‖ ^ 2 * ‖v‖ ^ 2 - inner ℝ u v ^ 2))
    (hv : ‖v‖ = 1) (hTL : T ≤ Real.pi / √L)
    (h : ∀ t ∈ Ioo 0 T, 0 < jacobianAt (𝓡 n) e (t • v)) (u : TangentSpace (𝓡 n) p) {t : ℝ}
    (ht : t ∈ Ioc 0 T) : Real.sin (√L * t) / √L / t * ‖u‖ ≤
      ‖mfderiv 𝓘(ℝ, TangentSpace (𝓡 n) p) (𝓡 n) e (t • v) u‖ := by
  rcases eq_or_ne u 0 with rfl | hu
  · rw [norm_zero, mul_zero]
    exact norm_nonneg _
  have hT : 0 < T := ht.1.trans_le ht.2
  have ha : 0 < √L := Real.sqrt_pos.2 hL
  obtain ⟨P, S, hS, hd⟩ := he.exists_isRiccati hv hT h
  have key : ∀ t ∈ Ioo 0 T, Real.sin (√L * t) / √L / t * ‖u‖ ≤
      ‖mfderiv 𝓘(ℝ, TangentSpace (𝓡 n) p) (𝓡 n) e (t • v) u‖ := by
    intro t ht
    let y : ℝ → Fin n → ℝ := fun t i =>
      inner ℝ (P i t) (mfderiv 𝓘(ℝ, TangentSpace (𝓡 n) p) (𝓡 n) e (t • v) u)
    have hy : ∀ t ∈ Ioo 0 T, ∀ i, HasDerivAt (fun t => y t i) ((S t *ᵥ y t) i) t := fun t ht i =>
      hd t ht u i
    have hyN : ∀ t ∈ Ico 0 T,
        ‖mfderiv 𝓘(ℝ, TangentSpace (𝓡 n) p) (𝓡 n) e (t • v) u‖ ^ 2 = y t ⬝ᵥ y t :=
      fun t ht => hS.norm_mfderiv_sq_eq ht _
    have hy0 : ∀ s ∈ Ioo 0 T, y s ≠ 0 := fun s hs hs0 => by
      have h1 := hyN s ⟨hs.1.le, hs.2⟩
      rw [hs0, dotProduct_zero, sq_eq_zero_iff, norm_eq_zero] at h1
      exact hu (jacobianAt_pos_iff.1 (h s hs) u h1)
    have hN : ∀ s ∈ Ioo 0 T, HasDerivAt (fun s => -(y s ⬝ᵥ y s)) (2 * -(y s ⬝ᵥ S s *ᵥ y s)) s :=
      fun s hs => (hasDerivAt_dotProduct_self (hy s hs)).fun_neg.congr_deriv (by ring)
    have hN0 : Tendsto (fun s => -(y s ⬝ᵥ y s)) (𝓝[>] 0) (𝓝 (-‖u‖ ^ 2)) := by
      refine ((he.tendsto_norm_mfderiv_sq v u).congr' ?_).neg
      filter_upwards [Ioo_mem_nhdsGT hT] with s hs using hyN s ⟨hs.1.le, hs.2⟩
    have hsn : ∀ s, HasDerivAt (fun s => Real.sin (√L * s) / √L) (Real.cos (√L * s)) s :=
      fun s => by
        have h1 : HasDerivAt (fun s => √L * s) √L s := by
          simpa using (hasDerivAt_id s).const_mul √L
        exact (h1.sin.div_const √L).congr_deriv (mul_div_cancel_right₀ _ ha.ne')
    have hpos : ∀ s ∈ Ioo 0 T, 0 < Real.sin (√L * s) / √L := fun s hs =>
      div_pos (Real.sin_pos_of_pos_of_lt_pi (mul_pos ha hs.1) (by
        have := (lt_div_iff₀ ha).1 (hs.2.trans_le hTL)
        linarith)) ha
    have h1 : Tendsto (fun s => Real.sin (√L * s) / √L / s) (𝓝[>] 0) (𝓝 1) := by
      have := (hsn 0).tendsto_slope_zero_right
      simpa [div_eq_inv_mul] using this
    have h2 := le_sq_mul_of_hasDerivAt (fun s _ => hsn s) hpos h1 hN (fun s hs => ?_) hN0 ht
    · rw [← hyN t ⟨ht.1.le, ht.2⟩, mul_neg, neg_le_neg_iff, ← mul_pow] at h2
      exact le_of_sq_le_sq h2 (norm_nonneg _)
    · have h3 := hS.cot_le_dotProduct he hv hL hTL hK hy hy0 hs
      rw [← mul_div_assoc, ← div_div_eq_mul_div, div_div_eq_mul_div, mul_comm √L,
        ← div_div_eq_mul_div] at h3
      linarith
  rcases ht.2.lt_or_eq with h1 | rfl
  · exact key t ⟨ht.1, h1⟩
  · refine le_of_tendsto_of_tendsto (f := fun t => Real.sin (√L * t) / √L / t * ‖u‖) ?_
      (he.continuousWithinAt_norm_mfderiv v u t) ?_
    · have h2 : ContinuousAt (fun t => Real.sin (√L * t) / √L / t * ‖u‖) t :=
        ((Continuous.continuousAt (by fun_prop)).div continuousAt_id ht.1.ne').mul
          continuousAt_const
      exact h2.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsLT ht.1] with s hs using key s hs

/-- **Curvature `≤ L`**: there is no conjugate point before `π / √L`. -/
theorem IsExpAt.jacobianAt_pos_of_le (he : IsExpAt (𝓡 n) p e) (hL : 0 < L)
    (hK : ∀ (x : M) (u v : TangentSpace (𝓡 n) x),
      riemannAt (𝓡 n) x ![u, v, u, v] ≤ L * (‖u‖ ^ 2 * ‖v‖ ^ 2 - inner ℝ u v ^ 2))
    (hv : ‖v‖ = 1) {t : ℝ} (ht : t ∈ Ico 0 (Real.pi / √L)) :
    0 < jacobianAt (𝓡 n) e (t • v) := by
  have ha : 0 < √L := Real.sqrt_pos.2 hL
  have hcont : Continuous fun s : ℝ => jacobianAt (𝓡 n) e (s • v) :=
    (continuous_jacobianAt he.contMDiff).comp (by fun_prop)
  by_contra hneg
  have h0 : jacobianAt (𝓡 n) e (t • v) = 0 := le_antisymm (not_lt.1 hneg) (jacobianAt_nonneg e _)
  -- the first zero
  set Z : Set ℝ := Icc 0 t ∩ {s | jacobianAt (𝓡 n) e (s • v) = 0} with hZ
  have hZc : IsCompact Z := isCompact_Icc.inter_right (isClosed_singleton.preimage hcont)
  have hZn : Z.Nonempty := ⟨t, ⟨ht.1, le_rfl⟩, h0⟩
  set r := sInf Z
  obtain ⟨hr, hr0⟩ : r ∈ Z := hZc.sInf_mem hZn
  have hr1 : 0 < r := by
    refine lt_of_le_of_ne hr.1 fun h1 => ?_
    have h2 : 0 < jacobianAt (𝓡 n) e (r • v) := by
      rw [← h1, zero_smul, he.jacobianAt_zero]
      exact one_pos
    exact h2.ne' hr0
  have hrL : r < Real.pi / √L := hr.2.trans_lt ht.2
  have hpos : ∀ s ∈ Ioo 0 r, 0 < jacobianAt (𝓡 n) e (s • v) := fun s hs =>
    (jacobianAt_nonneg e _).lt_of_ne' fun h1 =>
      notMem_of_lt_csInf hs.2 hZc.bddBelow ⟨⟨hs.1.le, hs.2.le.trans hr.2⟩, h1⟩
  refine (jacobianAt_pos_iff.2 fun u hu => ?_).ne' hr0
  have h1 := he.le_norm_mfderiv_of_pos hL hK hv hrL.le hpos u ⟨hr1, le_rfl⟩
  rw [hu, norm_zero] at h1
  have h2 : 0 < Real.sin (√L * r) := Real.sin_pos_of_pos_of_lt_pi (mul_pos ha hr1) (by
    have := (lt_div_iff₀ ha).1 hrL
    linarith)
  exact norm_eq_zero.1 (le_antisymm (nonpos_of_mul_nonpos_right h1 (by positivity)) (norm_nonneg u))

/-- **Curvature `≤ L`**: a lower bound for the differential of the exponential map. -/
theorem IsExpAt.le_norm_mfderiv (he : IsExpAt (𝓡 n) p e) (hL : 0 < L)
    (hK : ∀ (x : M) (u v : TangentSpace (𝓡 n) x),
      riemannAt (𝓡 n) x ![u, v, u, v] ≤ L * (‖u‖ ^ 2 * ‖v‖ ^ 2 - inner ℝ u v ^ 2))
    (hv : ‖v‖ = 1) (u : TangentSpace (𝓡 n) p) {t : ℝ} (ht : t ∈ Ioo 0 (Real.pi / √L)) :
    Real.sin (√L * t) / √L / t * ‖u‖ ≤
      ‖mfderiv 𝓘(ℝ, TangentSpace (𝓡 n) p) (𝓡 n) e (t • v) u‖ :=
  he.le_norm_mfderiv_of_pos hL hK hv le_rfl
    (fun _ hs => he.jacobianAt_pos_of_le hL hK hv ⟨hs.1.le, hs.2⟩) u ⟨ht.1, ht.2.le⟩

/-- **The radial and the orthogonal part** of the differential of the exponential map, from the
lemma of Gauss. -/
theorem IsExpAt.norm_mfderiv_sq (he : IsExpAt (𝓡 n) p e) (hv : ‖v‖ = 1) {t : ℝ} (ht : 0 < t)
    (u : TangentSpace (𝓡 n) p) :
    ‖mfderiv 𝓘(ℝ, TangentSpace (𝓡 n) p) (𝓡 n) e (t • v) u‖ ^ 2 = inner ℝ u v ^ 2 +
      ‖mfderiv 𝓘(ℝ, TangentSpace (𝓡 n) p) (𝓡 n) e (t • v)
        (u - (inner ℝ u v : ℝ) • v)‖ ^ 2 := by
  have ht0 : t ≠ 0 := ht.ne'
  let A : TangentSpace (𝓡 n) p →L[ℝ] TangentSpace (𝓡 n) (e (t • v)) :=
    mfderiv 𝓘(ℝ, TangentSpace (𝓡 n) p) (𝓡 n) e (t • v)
  set u' := u - (inner ℝ u v : ℝ) • v with hu'
  have h1 : ∀ z : TangentSpace (𝓡 n) p, (inner ℝ (A v) (A z) : ℝ) = inner ℝ v z := fun z => by
    have h : (inner ℝ (A (t • v)) (A z) : ℝ) = inner ℝ (t • v) z := he.inner_mfderiv (t • v) z
    have h2 : A (t • v) = t • A v := A.map_smul t v
    rw [h2, real_inner_smul_left, real_inner_smul_left] at h
    exact mul_left_cancel₀ ht0 h
  have h3 : A u = (inner ℝ u v : ℝ) • A v + A u' := by
    rw [← A.map_smul, ← A.map_add]
    congr 1
    simp [hu']
  have h4 : (inner ℝ v u' : ℝ) = 0 := by
    rw [hu', inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hv,
      real_inner_comm]
    ring
  have h5 : ‖A v‖ ^ 2 = 1 := by
    have := h1 v
    rwa [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hv, one_pow] at this
  change ‖A u‖ ^ 2 = inner ℝ u v ^ 2 + ‖A u'‖ ^ 2
  rw [h3, norm_add_sq_real, real_inner_smul_left, h1, h4, norm_smul, mul_pow, h5, Real.norm_eq_abs,
    sq_abs]
  ring

/-- **Rauch's comparison theorem** for the differential of the exponential map. -/
theorem rauch (n : ℕ) : Rauch.{w} n := by
  intro M _ _ _ _ _ _ _ _ p e he L hL
  have hdec : ∀ (w u : TangentSpace (𝓡 n) p), w ≠ 0 → ∃ (t : ℝ) (v : TangentSpace (𝓡 n) p),
      0 < t ∧ ‖w‖ = t ∧ ‖v‖ = 1 ∧ w = t • v ∧ inner ℝ u w / ‖w‖ = inner ℝ u v ∧
        ‖u - (inner ℝ u v : ℝ) • v‖ ^ 2 = ‖u‖ ^ 2 - inner ℝ u v ^ 2 := by
    intro w u hw
    have h0 : 0 < ‖w‖ := norm_pos_iff.2 hw
    have h1 : ‖(‖w‖⁻¹ • w : TangentSpace (𝓡 n) p)‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h0.ne']
    refine ⟨‖w‖, ‖w‖⁻¹ • w, h0, rfl, h1, ?_, ?_, ?_⟩
    · rw [smul_smul, mul_inv_cancel₀ h0.ne', one_smul]
    · rw [real_inner_smul_right, div_eq_inv_mul]
    · rw [norm_sub_sq_real, norm_smul, h1, real_inner_smul_right, Real.norm_eq_abs, mul_one, sq_abs]
      ring
  refine ⟨fun hK w hw hJ u => ?_, fun hK w hw hwL u => ?_⟩
  · obtain ⟨t, v, ht, hwt, hv, rfl, h1, h3⟩ := hdec w u hw
    have hJ' : ∀ s ∈ Ioo 0 t, 0 < jacobianAt (𝓡 n) e (s • v) := fun s hs => by
      have h := hJ (s / t) ⟨div_pos hs.1 ht, (div_lt_one ht).2 hs.2⟩
      rwa [smul_smul, div_mul_cancel₀ _ ht.ne'] at h
    have h4 := he.norm_mfderiv_le hL hK hv hJ' (u - (inner ℝ u v : ℝ) • v) ⟨ht, le_rfl⟩
    rw [he.norm_mfderiv_sq hv ht u, modelNormSq, h1, hwt, ← h3]
    gcongr
    refine (pow_le_pow_left₀ (norm_nonneg _) h4 2).trans_eq ?_
    ring
  · obtain ⟨t, v, ht, hwt, hv, rfl, h1, h3⟩ := hdec w u hw
    have hL0 : 0 < √L := Real.sqrt_pos.2 hL
    rw [hwt] at hwL
    have h4 := he.le_norm_mfderiv hL hK hv (u - (inner ℝ u v : ℝ) • v) ⟨ht, hwL⟩
    have h5 : 0 ≤ Real.sin (√L * t) := Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
      (by rw [lt_div_iff₀ hL0] at hwL; linarith)
    rw [he.norm_mfderiv_sq hv ht u, modelNormSq, h1, hwt, ← h3]
    gcongr
    refine Eq.trans_le ?_ (pow_le_pow_left₀ (by positivity) h4 2)
    ring

private theorem mfderiv_apply_of_hasFDerivAt {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {f : W → V} {A : W →L[ℝ] V} {w : W}
    (h : HasFDerivAt f A w) (v : W) : (mfderiv 𝓘(ℝ, W) 𝓘(ℝ, V) f w v : V) = A v :=
  congrArg (fun A : W →L[ℝ] V => A v) h.hasMFDerivAt.mfderiv

/-- The hypotheses in a Euclidean space, where the curvature is `0`: `|u|²` is between the values
for the curvatures `L` and `-L`. -/
example {n : ℕ} (p : EuclideanSpace ℝ (Fin n)) {L : ℝ} (hL : 0 < L)
    (w u : TangentSpace (𝓡 n) p) (hw : w ≠ 0) (hwL : ‖w‖ < Real.pi / √L) :
    modelNormSq (fun r => Real.sin (√L * r) / √L) w u ≤ ‖u‖ ^ 2 ∧
      ‖u‖ ^ 2 ≤ modelNormSq (fun r => Real.sinh (√L * r) / √L) w u := by
  have h0 : ∀ (x : EuclideanSpace ℝ (Fin n)) (u v : TangentSpace (𝓡 n) x),
      riemannAt (𝓡 n) x ![u, v, u, v] = 0 := fun x u v => by
    simp [riemannAt, curvatureAt_vectorSpace]
  have h1 : ∀ (x : EuclideanSpace ℝ (Fin n)) (u v : TangentSpace (𝓡 n) x),
      0 ≤ L * (‖u‖ ^ 2 * ‖v‖ ^ 2 - inner ℝ u v ^ 2) := fun x u v => by
    have h2 := abs_real_inner_le_norm u v
    have h3 := pow_le_pow_left₀ (abs_nonneg _) h2 2
    rw [sq_abs, mul_pow] at h3
    exact mul_nonneg hL.le (sub_nonneg.2 h3)
  have h2 := rauch n (EuclideanSpace ℝ (Fin n)) p (expVectorSpace p) (isExpAt_vectorSpace p) L hL
  have h3 : ‖mfderiv 𝓘(ℝ, TangentSpace (𝓡 n) p) (𝓡 n) (expVectorSpace p) w u‖ = ‖u‖ := by
    have h4 := congrArg (norm : EuclideanSpace ℝ (Fin n) → ℝ)
      (mfderiv_apply_of_hasFDerivAt (hasFDerivAt_expVectorSpace p w) u)
    exact (norm_tangentSpace_vectorSpace.trans h4).trans ((tangentIsometry p).norm_map u)
  have h4 := h2.1 (fun x u v => by rw [h0]; linarith [h1 x u v]) w hw (fun t _ => ?_) u
  · have h5 := h2.2 (fun x u v => by rw [h0]; exact h1 x u v) w hw hwL u
    rw [h3] at h4 h5
    exact ⟨h5, h4⟩
  · rw [jacobianAt_vectorSpace]
    exact one_pos

end
