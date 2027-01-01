/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Manifold.Riemannian.CurvatureFrame
import Geomlib.Manifold.Riemannian.NearlyKaehler
import Geomlib.Manifold.Riemannian.RauchBall

/-!
# The exponential map of a manifold of curvature 1

Context (true and complete): pure mathematics, Riemannian geometry.

If all sectional curvatures are equal to `1`, the differential of the exponential map in the ball of
radius `π` is the same as for the unit sphere. Proof: in a parallel frame the coordinates `y` of
`de_{tv} u`, `u ⊥ v`, satisfy `(t y)'' = -(t y)`, so `t y = sin t · c`.

## Main statements

* `HasCurvatureOne.jacobiAt_eq`: `⟪R(a, v) v, b⟫ = |v|² ⟪a, b⟫ - ⟪v, a⟫ ⟪v, b⟫`.
* `HasCurvatureOne.sectionalBound`: the sectional curvatures are between `-1` and `1`.
* `HasCurvatureOne.sq_norm_mfderiv`: `|de_w u|² = modelNormSq sin w u` for `0 < |w| < π`.
* `HasCurvatureOne.norm_mfderiv_eq`: two exponential maps, in two manifolds of curvature `1`.
-/

open Set Filter Module Bundle
open scoped Manifold Topology ContDiff Matrix

noncomputable section

universe w

variable {n : ℕ} {M : Type w} [MetricSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [RiemannianBundle fun x : M => TangentSpace (𝓡 n) x]
  [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    fun x : M => TangentSpace (𝓡 n) x]
  {p : M} {e : TangentSpace (𝓡 n) p → M}

/-- The Jacobi operator for curvature `1`. -/
theorem HasCurvatureOne.jacobiAt_eq (h : HasCurvatureOne n M) (x : M)
    (v a b : TangentSpace (𝓡 n) x) :
    jacobiAt (𝓡 n) x v a b = ‖v‖ ^ 2 * inner ℝ a b - inner ℝ v a * inner ℝ v b := by
  have h1 : ∀ a, jacobiAtₗ (I := 𝓡 n) v a a = ‖v‖ ^ 2 * ‖a‖ ^ 2 - inner ℝ v a ^ 2 := fun a => by
    rw [jacobiAtₗ_apply]
    exact h x v a
  have h2 : jacobiAtₗ (I := 𝓡 n) v b a = jacobiAtₗ (I := 𝓡 n) v a b := by
    rw [jacobiAtₗ_apply, jacobiAtₗ_apply]
    exact riemannAt_pair_symm x v a v b
  have h3 := h1 (a + b)
  rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, h1, h1, h2, norm_add_sq_real,
    inner_add_right] at h3
  rw [← jacobiAtₗ_apply]
  linarith

theorem HasCurvatureOne.sectionalBound (h : HasCurvatureOne n M) : SectionalBound n M 1 := by
  intro x u v
  rw [h x u v, one_mul, abs_of_nonneg]
  have h1 := abs_real_inner_le_norm u v
  have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
  rw [sq_abs, mul_pow] at h2
  linarith

/-- The orthogonal part: `|de_{tv} u| = (sin t / t) |u|` for a unit vector `v` and `u ⊥ v`. -/
private theorem HasCurvatureOne.sq_norm_mfderiv_of_orthogonal (h : HasCurvatureOne n M)
    (he : IsExpAt (𝓡 n) p e) {v u : TangentSpace (𝓡 n) p} (hv : ‖v‖ = 1)
    (hvu : inner ℝ v u = (0 : ℝ)) {t : ℝ} (ht : t ∈ Ioo 0 Real.pi) :
    ‖mfderiv 𝓘(ℝ, TangentSpace (𝓡 n) p) (𝓡 n) e (t • v) u‖ ^ 2 =
      (Real.sin t / t) ^ 2 * ‖u‖ ^ 2 := by
  have hJ : ∀ s ∈ Ioo 0 Real.pi, 0 < jacobianAt (𝓡 n) e (s • v) := fun s hs =>
    he.jacobianAt_pos_of_le one_pos (fun x u v => by rw [h x u v, one_mul]) hv
      (by rw [Real.sqrt_one, div_one]; exact ⟨hs.1.le, hs.2⟩)
  obtain ⟨P, S, hS, hd⟩ := he.exists_isRiccati hv Real.pi_pos hJ
  let y : ℝ → Fin n → ℝ := fun t i =>
    inner ℝ (P i t) (mfderiv 𝓘(ℝ, TangentSpace (𝓡 n) p) (𝓡 n) e (t • v) u)
  have hy : ∀ t ∈ Ioo 0 Real.pi, ∀ i, HasDerivAt (fun t => y t i) (∑ j, S t i j * y t j) t :=
    fun t ht i => hd t ht u i
  have hyN : ∀ t ∈ Ico 0 Real.pi,
      ‖mfderiv 𝓘(ℝ, TangentSpace (𝓡 n) p) (𝓡 n) e (t • v) u‖ ^ 2 = y t ⬝ᵥ y t :=
    fun t ht => hS.norm_mfderiv_sq_eq ht _
  have hlim : Tendsto (fun s => y s ⬝ᵥ y s) (𝓝[>] 0) (𝓝 (‖u‖ ^ 2)) := by
    refine (he.tendsto_norm_mfderiv_sq v u).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with s hs using hyN s ⟨hs.1.le, hs.2⟩
  -- the curvature in the direction of `y`
  have hR : ∀ s ∈ Ioo 0 Real.pi, ∀ i, ∑ j, jacobiAt (𝓡 n) (e (s • v))
      (velocity (𝓡 n) (fun t : ℝ => e (t • v)) s) (P i s) (P j s) * y s j = y s i := by
    intro s hs i
    have hs' : s ∈ Ico 0 Real.pi := ⟨hs.1.le, hs.2⟩
    set g := velocity (𝓡 n) (fun t : ℝ => e (t • v)) s with hg
    set Y : TangentSpace (𝓡 n) (e (s • v)) :=
      mfderiv 𝓘(ℝ, TangentSpace (𝓡 n) p) (𝓡 n) e (s • v) u with hY
    have h1 : ‖g‖ = 1 := (he.norm_velocity v s).trans hv
    have h2 : (inner ℝ g Y : ℝ) = 0 := by
      have h3 : HasDerivAt (fun t : ℝ => t • v) v s := by
        simpa using (hasDerivAt_id s).smul_const v
      have h4 : g = mfderiv 𝓘(ℝ, TangentSpace (𝓡 n) p) (𝓡 n) e (s • v) v :=
        velocity_comp (he.contMDiff.mdifferentiableAt (by simp)) h3
      have h5 := he.inner_mfderiv (s • v) u
      have h6 : mfderiv 𝓘(ℝ, TangentSpace (𝓡 n) p) (𝓡 n) e (s • v) (s • v) = s • g :=
        ((mfderiv 𝓘(ℝ, TangentSpace (𝓡 n) p) (𝓡 n) e (s • v)).map_smul s v).trans
          (congrArg (s • ·) h4.symm)
      rw [h6, real_inner_smul_left, real_inner_smul_left, hvu, mul_zero] at h5
      exact (mul_eq_zero.1 h5).resolve_left hs.1.ne'
    have h6 : ∀ a b : TangentSpace (𝓡 n) (e (s • v)),
        ∑ j, (inner ℝ a (P j s) : ℝ) * inner ℝ (P j s) b = inner ℝ a b := fun a b => by
      have h7 := (hS.basis hs').sum_inner_mul_inner a b
      simpa only [hS.basis_apply hs'] using h7
    simp only [h.jacobiAt_eq, h1, one_pow, one_mul, sub_mul, Finset.sum_sub_distrib, mul_assoc,
      ← Finset.mul_sum]
    change ∑ j, (inner ℝ (P i s) (P j s) : ℝ) * inner ℝ (P j s) Y -
      inner ℝ g (P i s) * ∑ j, (inner ℝ g (P j s) : ℝ) * inner ℝ (P j s) Y = inner ℝ (P i s) Y
    rw [h6, h6, h2, mul_zero, sub_zero]
  -- the equation of second order for `f = t y`
  let f : Fin n → ℝ → ℝ := fun i s => s * y s i
  let g : Fin n → ℝ → ℝ := fun i s => y s i + s * ∑ j, S s i j * y s j
  have hf : ∀ i, ∀ s ∈ Ioo 0 Real.pi, HasDerivAt (f i) (g i s) s := fun i s hs => by
    refine ((hasDerivAt_id s).mul (hy s hs i)).congr_deriv ?_
    simp [g]
  have hg : ∀ i, ∀ s ∈ Ioo 0 Real.pi, HasDerivAt (g i) (-f i s) s := fun i s hs => by
    have hs0 : s ≠ 0 := hs.1.ne'
    have h1 : HasDerivAt (fun s => ∑ j, S s i j * y s j) _ s :=
      HasDerivAt.fun_sum (u := Finset.univ) fun j _ => (hS.hasDerivAt s hs i j).mul (hy s hs j)
    refine ((hy s hs i).add ((hasDerivAt_id s).mul h1)).congr_deriv ?_
    have h2 : ∑ j, S s i j * ∑ k, S s j k * y s k = ∑ j, (S s * S s) i j * y s j := by
      simp only [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul, ← mul_assoc]
      exact Finset.sum_comm
    simp only [id, one_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib, hR s hs i, h2,
      mul_assoc, ← Finset.mul_sum, f]
    field_simp
    ring
  -- a function that tends to `0`, times `y`
  have hy0 : ∀ (φ : ℝ → ℝ), Tendsto φ (𝓝[>] 0) (𝓝 0) → ∀ i,
      Tendsto (fun s => φ s * y s i) (𝓝[>] 0) (𝓝 0) := fun φ hφ i => by
    have h1 : Tendsto (fun s => |φ s| * √(y s ⬝ᵥ y s)) (𝓝[>] 0) (𝓝 0) := by
      simpa using hφ.abs.mul hlim.sqrt
    refine squeeze_zero_norm (fun s => ?_) h1
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left (Real.abs_le_sqrt ?_) (abs_nonneg _)
    rw [sq]
    exact Finset.single_le_sum (f := fun i => y s i * y s i)
      (fun j _ => mul_self_nonneg _) (Finset.mem_univ i)
  have hid : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hsin : Tendsto Real.sin (𝓝[>] 0) (𝓝 0) := by
    simpa using (Real.continuous_sin.tendsto 0).mono_left nhdsWithin_le_nhds
  have hcos : Tendsto Real.cos (𝓝[>] 0) (𝓝 1) := by
    simpa using (Real.continuous_cos.tendsto 0).mono_left nhdsWithin_le_nhds
  have hconst : ∀ A : ℝ → ℝ, (∀ s ∈ Ioo 0 Real.pi, HasDerivAt A 0 s) →
      ∀ a ∈ Ioo 0 Real.pi, ∀ b ∈ Ioo 0 Real.pi, A a = A b := fun A hA a ha b hb =>
    isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun r hr => (hA r hr).differentiableAt.differentiableWithinAt) (fun r hr => (hA r hr).deriv)
      ha hb
  -- the first integral `f cos - g sin`
  have h1 : ∀ i, ∀ s ∈ Ioo 0 Real.pi, f i s * Real.cos s = g i s * Real.sin s := by
    intro i s hs
    have h2 : Tendsto (fun s => f i s * Real.cos s - g i s * Real.sin s) (𝓝[>] 0) (𝓝 0) := by
      have h3 : Tendsto (fun s => ∑ j, (Real.sin s * s * S s i j) * y s j) (𝓝[>] 0) (𝓝 0) := by
        have h4 := tendsto_finsetSum (Finset.univ : Finset (Fin n)) fun j _ =>
          hy0 (fun s => Real.sin s * s * S s i j)
            (by simpa using (hsin.mul hid).mul (hS.tendsto i j)) j
        simpa using h4
      have h5 := ((hy0 _ hid i).mul hcos).sub ((hy0 _ hsin i).add h3)
      simp only [zero_mul, add_zero, sub_zero] at h5
      refine h5.congr fun s => ?_
      simp only [f, g, mul_assoc, ← Finset.mul_sum]
      ring
    have h3 := hconst (fun s => f i s * Real.cos s - g i s * Real.sin s) fun r hr =>
      (((hf i r hr).mul (Real.hasDerivAt_cos r)).sub
        ((hg i r hr).mul (Real.hasDerivAt_sin r))).congr_deriv (by ring)
    have h4 : Tendsto (fun _ : ℝ => f i s * Real.cos s - g i s * Real.sin s) (𝓝[>] 0) (𝓝 0) := by
      refine h2.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with r hr using h3 r hr s hs
    exact sub_eq_zero.1 (tendsto_nhds_unique tendsto_const_nhds h4)
  have h2 : ∀ i, ∀ s ∈ Ioo 0 Real.pi, f i s / Real.sin s = f i t / Real.sin t := fun i s hs =>
    hconst (fun s => f i s / Real.sin s) (fun r hr => by
      have h3 := (Real.sin_pos_of_pos_of_lt_pi hr.1 hr.2).ne'
      refine ((hf i r hr).div (Real.hasDerivAt_sin r) h3).congr_deriv ?_
      rw [h1 i r hr, sub_self, zero_div]) s hs t ht
  have h3 : ∀ s ∈ Ioo 0 Real.pi,
      y s ⬝ᵥ y s = (Real.sin s / s) ^ 2 * ∑ i, (f i t / Real.sin t) ^ 2 := fun s hs => by
    rw [dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← h2 i s hs]
    have h4 := (Real.sin_pos_of_pos_of_lt_pi hs.1 hs.2).ne'
    have h5 : s ≠ 0 := hs.1.ne'
    simp only [f]
    field_simp
  have h4 : Tendsto (fun s => Real.sin s / s) (𝓝[>] 0) (𝓝 1) := by
    simpa [div_eq_inv_mul] using (Real.hasDerivAt_sin 0).tendsto_slope_zero_right
  have h5 : ∑ i, (f i t / Real.sin t) ^ 2 = ‖u‖ ^ 2 := by
    refine tendsto_nhds_unique ?_ hlim
    have h6 := (h4.pow 2).mul_const (∑ i, (f i t / Real.sin t) ^ 2)
    rw [one_pow, one_mul] at h6
    refine h6.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with s hs using (h3 s hs).symm
  rw [hyN t ⟨ht.1.le, ht.2⟩, h3 t ht, h5]

/-- **The differential of the exponential map for curvature `1`** in the ball of radius `π`:
`|de_w u|² = ⟪u, w/|w|⟫² + (sin |w| / |w|)² (|u|² - ⟪u, w/|w|⟫²)`. -/
theorem HasCurvatureOne.sq_norm_mfderiv (h : HasCurvatureOne n M) (he : IsExpAt (𝓡 n) p e)
    {w : TangentSpace (𝓡 n) p} (h0 : w ≠ 0) (hw : ‖w‖ < Real.pi) (u : TangentSpace (𝓡 n) p) :
    ‖mfderiv 𝓘(ℝ, TangentSpace (𝓡 n) p) (𝓡 n) e w u‖ ^ 2 = modelNormSq Real.sin w u := by
  have h1 : 0 < ‖w‖ := norm_pos_iff.2 h0
  obtain ⟨t, v, ht, hv, rfl⟩ : ∃ (t : ℝ) (v : TangentSpace (𝓡 n) p), 0 < t ∧ ‖v‖ = 1 ∧ w = t • v :=
    ⟨‖w‖, ‖w‖⁻¹ • w, h1, by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h1.ne'],
      by rw [smul_smul, mul_inv_cancel₀ h1.ne', one_smul]⟩
  have h2 : ‖t • v‖ = t := by rw [norm_smul, hv, mul_one, Real.norm_of_nonneg ht.le]
  rw [h2] at hw
  have h3 : (inner ℝ v (u - (inner ℝ u v : ℝ) • v) : ℝ) = 0 := by
    rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hv, real_inner_comm]
    ring
  rw [he.norm_mfderiv_sq hv ht u, h.sq_norm_mfderiv_of_orthogonal he hv h3 ⟨ht, hw⟩, modelNormSq,
    h2, real_inner_smul_right, mul_div_cancel_left₀ _ ht.ne', norm_sub_sq_real, norm_smul, hv,
    real_inner_smul_right, Real.norm_eq_abs, mul_one, sq_abs]
  ring

/-- **Two exponential maps in manifolds of curvature `1`**: with a linear isometry `L` of the
tangent spaces, `|de'_{L w} (L u)| = |de_w u|` in the ball of radius `π`. -/
theorem HasCurvatureOne.norm_mfderiv_eq (h : HasCurvatureOne n M) (he : IsExpAt (𝓡 n) p e)
    {M' : Type*} [MetricSpace M'] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M']
    [IsManifold (𝓡 n) ∞ M'] [RiemannianBundle fun x : M' => TangentSpace (𝓡 n) x]
    [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      fun x : M' => TangentSpace (𝓡 n) x] {p' : M'} {e' : TangentSpace (𝓡 n) p' → M'}
    (h' : HasCurvatureOne n M') (he' : IsExpAt (𝓡 n) p' e')
    (L : TangentSpace (𝓡 n) p ≃ₗᵢ[ℝ] TangentSpace (𝓡 n) p') {w : TangentSpace (𝓡 n) p}
    (hw : ‖w‖ < Real.pi) (u : TangentSpace (𝓡 n) p) :
    ‖mfderiv 𝓘(ℝ, TangentSpace (𝓡 n) p') (𝓡 n) e' (L w) (L u)‖ =
      ‖mfderiv 𝓘(ℝ, TangentSpace (𝓡 n) p) (𝓡 n) e w u‖ := by
  rcases eq_or_ne w 0 with rfl | h0
  · rw [map_zero, he.norm_mfderiv_zero, he'.norm_mfderiv_zero, L.norm_map]
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [h.sq_norm_mfderiv he h0 hw, h'.sq_norm_mfderiv he' (by simpa using h0)
    (by rwa [L.norm_map]), modelNormSq, modelNormSq, L.norm_map, L.norm_map, L.inner_map_map]

end
