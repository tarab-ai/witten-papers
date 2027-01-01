/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Spectral.ZonalKernel

/-!
# The reproducing property of the zonal harmonics

The zonal harmonic `C_k ⟪x, y⟫` of degree `k` on the round sphere is, up to a constant, the kernel
of a projection: its square, as a kernel, is a multiple of it.

## Main statements

* `UnitSphere.exists_integral_zonalMap_mul`: `∫ C_k ⟪z, x⟫ C_k ⟪z, y⟫ dz = a C_k ⟪x, y⟫`.
* `UnitSphere.sum_zonal_eq_zero`: if the sums of `C_k ⟪x, g x⟫` over a finite group of isometries
  vanish, the sums of `C_k ⟪x, g y⟫` vanish.
-/

open Set Filter Module Bundle Manifold MeasureTheory Metric InnerProductGeometry MetricMeasure
open scoped Manifold Topology ContDiff NNReal ENNReal MetricExamples

noncomputable section

/-- `(k + 1) C_{k+1} (1) = (k + n - 1) C_k (1)`. -/
theorem mul_zonal_succ_one (n k : ℕ) : (k + 1) * zonal n (k + 1) 1 = (k + n - 1) * zonal n k 1 := by
  have h := one_sub_sq_mul_deriv_zonal n k 1
  linarith

theorem zonal_at_one_pos {n : ℕ} (hn : 2 ≤ n) (k : ℕ) : 0 < zonal n k 1 := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : 0 < (k + n - 1 : ℝ) * zonal n k 1 :=
      mul_pos (by linarith [k.cast_nonneg (α := ℝ)]) ih
    rw [← mul_zonal_succ_one] at h1
    exact (mul_pos_iff_of_pos_left (by positivity)).1 h1

namespace UnitSphere

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {n k : ℕ}

/-- For two points `x`, `x'` with the same distance from `y` there is an isometry which fixes `y`
and maps `x` to `x'`. -/
theorem exists_isometry {x x' y : UnitSphere V} (h : (inner ℝ x.1 y.1 : ℝ) = inner ℝ x'.1 y.1) :
    ∃ g : UnitSphere V ≃ᵢ UnitSphere V, g x = x' ∧ g y = y := by
  refine ⟨map (ℝ ∙ (x.1 - x'.1))ᗮ.reflection, Subtype.ext ?_, Subtype.ext ?_⟩
  · exact Submodule.reflection_sub (by rw [norm_coe, norm_coe])
  · refine Submodule.reflection_mem_subspace_eq_self
      (Submodule.mem_orthogonal_singleton_iff_inner_right.2 ?_)
    rw [inner_sub_left, h, sub_self]

/-- For two points `x`, `y` there is an isometry which maps `x` to `y`. -/
theorem exists_isometry_apply_eq (x y : UnitSphere V) :
    ∃ g : UnitSphere V ≃ᵢ UnitSphere V, g x = y :=
  ⟨map (ℝ ∙ (x.1 - y.1))ᗮ.reflection, Subtype.ext
    (Submodule.reflection_sub (by rw [norm_coe, norm_coe]))⟩

variable [hV : Fact (finrank ℝ V = n + 1)] [FiniteDimensional ℝ V]

/-- A continuous function of `⟪x, y⟫` that is orthogonal to all zonal functions with the pole `y`
vanishes. -/
theorem eq_zero_of_orthogonal_zonalMap (hn : 2 ≤ n) {y : UnitSphere V} {D : UnitSphere V → ℝ}
    (hD : Continuous D) (h : ∀ x x' : UnitSphere V, (inner ℝ x.1 y.1 : ℝ) = inner ℝ x'.1 y.1 →
      D x = D x') (h0 : ∀ j, ∫ x, D x * zonalMap n j y x ∂vol n (UnitSphere V) = 0) :
    D = 0 := by
  have hn0 : 0 < n := by omega
  have := isRiemannianManifold (V := V) hn0
  have := isOpenPosMeasure_vol n (UnitSphere V)
  let ℓ : C(UnitSphere V, ℝ) :=
    ⟨fun x => (inner ℝ x.1 y.1 : ℝ), continuous_coe.inner continuous_const⟩
  -- `D` is orthogonal to the polynomials in `⟪x, y⟫`
  have h1 : ∀ p : Polynomial ℝ,
      ∫ x, D x * p.eval (inner ℝ x.1 y.1) ∂vol n (UnitSphere V) = 0 := by
    intro p
    have h2 : Polynomial.aeval ℓ p ∈ Submodule.span ℝ (range fun k => zonalMap n k y) := by
      rw [Polynomial.aeval_eq_sum_range]
      exact Submodule.sum_mem _ fun m _ => Submodule.smul_mem _ _ (inner_pow_mem hn y m)
    have h3 := integral_mul_eq_zero_of_mem_span hn0 hD (by rintro _ ⟨j, rfl⟩; exact h0 j) h2
    simp only [Polynomial.aeval_continuousMap_apply] at h3
    exact h3
  -- `D` is a continuous function of `⟪x, y⟫`
  obtain ⟨e, he, hye⟩ := exists_orthogonal hn0 y
  let ν : ℝ → ℝ := fun t => D (greatCircle y e he hye (Real.arccos t))
  have hν : Continuous ν :=
    hD.comp ((contMDiff_greatCircle n).continuous.comp Real.continuous_arccos)
  have hDν : ∀ x, D x = ν (inner ℝ x.1 y.1) := by
    intro x
    refine h _ _ ?_
    have h2 := abs_le.1 ((abs_real_inner_le_norm x.1 y.1).trans_eq
      (by rw [norm_coe, norm_coe, one_mul]))
    change _ = (inner ℝ (Real.cos _ • y.1 + Real.sin _ • e) y.1 : ℝ)
    have h3 : (inner ℝ e y.1 : ℝ) = 0 := (real_inner_comm _ _).trans hye
    rw [inner_add_left, inner_smul_left, inner_smul_left, real_inner_self_eq_norm_sq, norm_coe,
      h3, Real.cos_arccos h2.1 h2.2]
    simp
  have hI : ∀ {f : UnitSphere V → ℝ}, Continuous f → Integrable f (vol n (UnitSphere V)) :=
    fun hf => integrable_vol hn0 hf
  have h2 : ∀ ε > 0, ∫ x, D x ^ 2 ∂vol n (UnitSphere V) ≤
      ε * ∫ x, |D x| ∂vol n (UnitSphere V) := by
    intro ε hε
    obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn (-1) 1 ν hν.continuousOn ε hε
    have hpc : Continuous fun x : UnitSphere V => p.eval (inner ℝ x.1 y.1 : ℝ) :=
      p.continuous.comp ℓ.continuous
    have i1 : Integrable (fun x => D x ^ 2) (vol n (UnitSphere V)) := hI (hD.pow 2)
    have i2 : Integrable (fun x => D x * p.eval (inner ℝ x.1 y.1)) (vol n (UnitSphere V)) :=
      hI (hD.mul hpc)
    rw [← sub_zero (∫ x, D x ^ 2 ∂_), ← h1 p, ← integral_sub i1 i2,
      ← integral_const_mul]
    refine integral_mono (hI ((hD.pow 2).sub (hD.mul hpc))) (hI (continuous_const.mul hD.abs))
      fun x => ?_
    have h3 := abs_le.1 ((abs_real_inner_le_norm x.1 y.1).trans_eq
      (by rw [norm_coe, norm_coe, one_mul]))
    have h4 := (hp _ h3).le
    rw [← hDν, abs_sub_comm] at h4
    calc D x ^ 2 - D x * p.eval (inner ℝ x.1 y.1) = D x * (D x - p.eval (inner ℝ x.1 y.1)) := by
          ring
      _ ≤ |D x| * |D x - p.eval (inner ℝ x.1 y.1)| := by
          rw [← abs_mul]
          exact le_abs_self _
      _ ≤ |D x| * ε := by gcongr
      _ = ε * |D x| := mul_comm _ _
  have h3 : ∫ x, D x ^ 2 ∂vol n (UnitSphere V) = 0 := by
    refine le_antisymm ?_ (integral_nonneg fun x => sq_nonneg _)
    have h4 : Tendsto (fun ε : ℝ => ε * ∫ x, |D x| ∂vol n (UnitSphere V)) (𝓝[>] 0)
        (𝓝 (0 * ∫ x, |D x| ∂vol n (UnitSphere V))) :=
      (Continuous.tendsto (by fun_prop) 0).mono_left nhdsWithin_le_nhds
    rw [zero_mul] at h4
    exact ge_of_tendsto h4 (by filter_upwards [self_mem_nhdsWithin] with ε hε using h2 ε hε)
  rw [integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg _) (hI (hD.pow 2))] at h3
  have h4 := (Continuous.ae_eq_iff_eq _ (hD.pow 2) continuous_zero).1 h3
  funext x
  exact pow_eq_zero_iff two_ne_zero |>.1 (congrFun h4 x)

/-- **The reproducing property.** -/
theorem exists_integral_zonalMap_mul (hn : 2 ≤ n) : ∃ a : ℝ, ∀ x y : UnitSphere V,
    ∫ z, zonalMap n k x z * zonalMap n k y z ∂vol n (UnitSphere V) = a * zonalMap n k y x := by
  have hn0 : 0 < n := by omega
  have := isRiemannianManifold (V := V) hn0
  have := isFiniteMeasure_vol n (UnitSphere V)
  have hI : ∀ {f : UnitSphere V → ℝ}, Continuous f → Integrable f (vol n (UnitSphere V)) :=
    fun hf => integrable_vol hn0 hf
  let R : UnitSphere V → UnitSphere V → ℝ := fun x y =>
    ∫ z, zonalMap n k x z * zonalMap n k y z ∂vol n (UnitSphere V)
  have hR : ∀ (g : UnitSphere V ≃ᵢ UnitSphere V) x y, R (g x) (g y) = R x y := by
    intro g x y
    simp only [R]
    rw [← integral_comp_isometry g]
    simp only [zonalMap_map]
  have hc : Continuous fun p : UnitSphere V × UnitSphere V => zonalMap n k p.1 p.2 :=
    (contDiff_zonal n k (m := 0)).continuous.comp
      ((continuous_coe.comp continuous_snd).inner (continuous_coe.comp continuous_fst))
  have hRc : ∀ y, Continuous fun x => R x y := by
    intro y
    have h1 := continuous_parametric_integral_of_continuous (μ := vol n (UnitSphere V))
      (f := fun x z : UnitSphere V => zonalMap n k x z * zonalMap n k y z)
      (hc.mul ((zonalMap n k y).continuous.comp continuous_snd)) isCompact_univ
    simpa only [Measure.restrict_univ] using h1
  have h1 : 0 < zonal n k 1 := zonal_at_one_pos hn k
  have hone : ∀ y : UnitSphere V, zonalMap n k y y = zonal n k 1 := fun y => by
    rw [zonalMap_apply, real_inner_self_eq_norm_sq, norm_coe, one_pow]
  -- for a fixed pole
  have key : ∀ y, ∀ x, R x y = R y y / zonal n k 1 * zonalMap n k y x := by
    intro y
    set Z : C(UnitSphere V, ℝ) := zonalMap n k y with hZ
    set b : ℝ := (∫ x, R x y * Z x ∂vol n (UnitSphere V)) / ∫ x, Z x * Z x ∂vol n (UnitSphere V)
      with hb
    have hZ0 : ∫ x, Z x * Z x ∂vol n (UnitSphere V) ≠ 0 := by
      have := isOpenPosMeasure_vol n (UnitSphere V)
      intro h2
      rw [integral_eq_zero_iff_of_nonneg (fun x => mul_self_nonneg _)
        (hI (Z.continuous.mul Z.continuous))] at h2
      have h3 := congrFun ((Continuous.ae_eq_iff_eq _ (Z.continuous.mul Z.continuous)
        continuous_zero).1 h2) y
      have h4 : zonal n k 1 * zonal n k 1 = 0 := by rw [← hone y]; exact h3
      exact (mul_pos h1 h1).ne' h4
    have h2 := eq_zero_of_orthogonal_zonalMap hn (y := y) (D := fun x => R x y - b * Z x)
      ((hRc y).sub (continuous_const.mul Z.continuous)) (fun x x' hxx' => ?_) fun j => ?_
    · have h3 : ∀ x, R x y = b * Z x := fun x => sub_eq_zero.1 (congrFun h2 x)
      have h4 : R y y = b * zonal n k 1 := by rw [h3 y, hZ, hone]
      intro x
      rw [h3, h4, mul_div_cancel_right₀ _ h1.ne']
    · obtain ⟨g, hg, hgy⟩ := exists_isometry hxx'
      have h3 := hR g x y
      have h4 := zonalMap_map (n := n) (k := k) g x y
      rw [hg, hgy] at h3 h4
      change R x y - b * zonalMap n k y x = R x' y - b * zonalMap n k y x'
      rw [h3, h4]
    · have h3 : ∀ x, (R x y - b * Z x) * zonalMap n j y x =
          R x y * zonalMap n j y x - b * (Z x * zonalMap n j y x) := fun x => by ring
      have i1 : Integrable (fun x => R x y * zonalMap n j y x) (vol n (UnitSphere V)) :=
        hI ((hRc y).mul (zonalMap n j y).continuous)
      have i2 : Integrable (fun x => b * (Z x * zonalMap n j y x)) (vol n (UnitSphere V)) :=
        hI (continuous_const.mul (Z.continuous.mul (zonalMap n j y).continuous))
      simp only [h3]
      rw [integral_sub i1 i2, integral_const_mul]
      rcases eq_or_ne k j with rfl | hkj
      · rw [← hZ, hb, div_mul_cancel₀ _ hZ0, sub_self]
      · rw [integral_mul_of_mem_zonalSpan hn0 hkj (zonalMap_mem n k y) (zonalMap_mem n j y),
          mul_zero, sub_zero]
        simp only [R, ← integral_mul_const]
        rw [integral_integral_swap]
        · refine integral_eq_zero_of_ae (.of_forall fun z => ?_)
          have h4 : ∀ x, zonalMap n k x z * zonalMap n k y z * zonalMap n j y x =
              zonalMap n k y z * (zonalMap n k z x * zonalMap n j y x) := fun x => by
            rw [zonalMap_comm n k z x]
            ring
          simp only [h4]
          rw [integral_const_mul, integral_mul_of_mem_zonalSpan hn0 hkj (zonalMap_mem n k z)
            (zonalMap_mem n j y), mul_zero]
          rfl
        · refine Continuous.integrable_of_hasCompactSupport ?_
            (HasCompactSupport.of_compactSpace _)
          exact (hc.mul ((zonalMap n k y).continuous.comp continuous_snd)).mul
            ((zonalMap n j y).continuous.comp continuous_fst)
  rcases isEmpty_or_nonempty (UnitSphere V) with h2 | ⟨⟨y₀⟩⟩
  · exact ⟨0, fun x => h2.elim x⟩
  · refine ⟨R y₀ y₀ / zonal n k 1, fun x y => (key y x).trans ?_⟩
    obtain ⟨g, hg⟩ := exists_isometry_apply_eq y₀ y
    rw [← hR g y₀ y₀, hg]

/-- If the sums of `C_k ⟪x, g x⟫` over a finite group of isometries vanish for all `x`, the sums of
`C_k ⟪x, g y⟫` vanish for all `x` and `y`. -/
theorem sum_zonal_eq_zero (hn : 2 ≤ n) {G : Subgroup (UnitSphere V ≃ᵢ UnitSphere V)} [Fintype G]
    (h : ∀ x : UnitSphere V, ∑ g : G, zonal n k (inner ℝ x.1 (g.1 x).1) = 0)
    (x y : UnitSphere V) : ∑ g : G, zonal n k (inner ℝ x.1 (g.1 y).1) = 0 := by
  have hn0 : 0 < n := by omega
  have := isRiemannianManifold (V := V) hn0
  have := isOpenPosMeasure_vol n (UnitSphere V)
  obtain ⟨a, ha⟩ := exists_integral_zonalMap_mul (V := V) (k := k) hn
  have hI : ∀ {f : UnitSphere V → ℝ}, Continuous f → Integrable f (vol n (UnitSphere V)) :=
    fun hf => integrable_vol hn0 hf
  -- the kernel as a function of the first point
  let F : UnitSphere V → ℝ := fun x => ∑ g : G, zonalMap n k (g.1 y) x
  have hF : Continuous F := continuous_finsetSum _ fun g _ => (zonalMap n k (g.1 y)).continuous
  have h1 : ∫ x, F x ^ 2 ∂vol n (UnitSphere V) = 0 := by
    have h2 : ∀ x, F x ^ 2 = ∑ g : G, ∑ h : G,
        zonalMap n k (g.1 y) x * zonalMap n k (h.1 y) x := fun x => by
      rw [sq, Finset.sum_mul_sum]
    simp only [h2]
    rw [integral_finsetSum _ fun g _ => hI (continuous_finsetSum _ fun h _ =>
      (zonalMap n k (g.1 y)).continuous.mul (zonalMap n k (h.1 y)).continuous)]
    refine Finset.sum_eq_zero fun g _ => ?_
    have i1 : ∀ h ∈ (Finset.univ : Finset G), Integrable
        (fun x => zonalMap n k (g.1 y) x * zonalMap n k (h.1 y) x) (vol n (UnitSphere V)) :=
      fun h _ => hI ((zonalMap n k (g.1 y)).continuous.mul (zonalMap n k (h.1 y)).continuous)
    rw [integral_finsetSum _ i1]
    simp only [ha]
    rw [← Finset.mul_sum]
    have h3 : ∑ h : G, zonalMap n k (h.1 y) (g.1 y) = 0 := by
      rw [← h (g.1 y)]
      refine Fintype.sum_equiv (Equiv.mulRight g⁻¹) _ _ fun h => ?_
      rw [zonalMap_apply]
      congr 3
      change h.1 y = (h.1 * g.1⁻¹) (g.1 y)
      rw [IsometryEquiv.mul_apply, IsometryEquiv.inv_apply_self]
    rw [h3, mul_zero]
  rw [integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg _) (hI (hF.pow 2))] at h1
  have h4 := congrFun ((Continuous.ae_eq_iff_eq _ (hF.pow 2) continuous_zero).1 h1) x
  exact pow_eq_zero_iff two_ne_zero |>.1 h4

end UnitSphere
