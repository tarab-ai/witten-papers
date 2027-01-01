/-
Copyright (c) 2027 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Manifold.Riemannian.FermiVolume
import Geomlib.Spectral.RoundSphereVolume

/-!
# Minimal hypersurfaces of the round sphere

Let `M` be a closed manifold of dimension `n ≥ 2` with `Ric ≥ (n - 1) k`, `k > 0`, and `S` a closed
minimal hypersurface that is not empty. By the inequality of Heintze and Karcher the volume of `M`
is at most `2 |S| (√k)⁻¹ ∫ cos ^ (n - 1)`, with the integral over `(0, π / 2)`. This is
`|S| |Sⁿ| / (√k |Sⁿ⁻¹|)`. For the unit sphere it says that `S` has at least the area of a great
sphere.

## Main statements

* `MetricMeasure.omega_add_two`, `MetricMeasure.add_two_mul_omega_add_two`: the volumes of the unit
  balls, and `vol Sᵈ⁺¹ = vol Sᵈ · 2 ∫ cos ^ d`.
* `IsHypersurface.sqrt_mul_vol_mul_le`: `√k |M| |Sⁿ⁻¹| ≤ |S| |Sⁿ|`.
* `UnitSphere.vol_real_greatSphere`: the area of a great sphere.
* `UnitSphere.isDomainWithBoundary_hemisphere`: a great sphere is the boundary of a hemisphere.
* `UnitSphere.vol_greatSphere_le`: **a great sphere has the smallest area** among the closed minimal
  hypersurfaces.

## References

* E. Heintze, H. Karcher, *A general comparison theorem with applications to volume estimates for
  submanifolds*, Ann. Sci. École Norm. Sup. 11 (1978).
-/

open Set Filter Module Bundle Manifold MeasureTheory Metric MetricMeasure
open scoped Manifold Topology ContDiff NNReal ENNReal MetricExamples

noncomputable section

/-! ### The volumes of the unit balls -/

/-- `ω_{n+2} = 2π ω_n / (n + 2)`. -/
theorem MetricMeasure.omega_add_two (n : ℕ) :
    omega (n + 2) = 2 * Real.pi / (n + 2) * omega n := by
  have h1 : (0 : ℝ) < n / 2 + 1 := by positivity
  have h2 : ((n + 2 : ℕ) : ℝ) / 2 = n / 2 + 1 := by push_cast; ring
  have h3 := (Real.Gamma_pos_of_pos h1).ne'
  rw [omega_eq, omega_eq, h2, Real.Gamma_add_one h1.ne', Real.rpow_add_one Real.pi_pos.ne']
  field_simp

/-- **The volumes of the spheres** `Sᵈ⁺¹` and `Sᵈ` have the quotient `2 ∫ cos ^ d`, with the
integral over `(0, π / 2)`. Here `vol Sⁿ = (n + 1) ω_{n+1}`. -/
theorem MetricMeasure.add_two_mul_omega_add_two (d : ℕ) : (d + 2) * omega (d + 2) =
    (d + 1) * omega (d + 1) * (2 * ∫ t in 0..Real.pi / 2, Real.cos t ^ d) := by
  induction d using Nat.twoStepInduction with
  | zero =>
    have h1 := omega_two_mul 1
    norm_num at h1 ⊢
    rw [h1, omega_one]
    ring
  | one =>
    have h1 := omega_two_mul 1
    have h2 := omega_add_two 1
    norm_num at h1 h2 ⊢
    rw [h2, h1, omega_one]
    ring
  | more d h _ =>
    have h1 : (d : ℝ) + 1 ≠ 0 := by positivity
    have h2 : (d : ℝ) + 2 ≠ 0 := by positivity
    have h3 : (d : ℝ) + 3 ≠ 0 := by positivity
    have h4 : (d : ℝ) + 4 ≠ 0 := by positivity
    have h5 := omega_add_two (d + 2)
    have h6 := omega_add_two (d + 1)
    push_cast at h5 h6 ⊢
    rw [show d + 2 + 1 = d + 1 + 2 by ring, h5, h6, integral_cos_pow]
    simp only [Real.cos_pi_div_two, Real.sin_zero, mul_zero, sub_zero, zero_div, zero_add,
      zero_mul, zero_pow (Nat.succ_ne_zero d)]
    have h7 : ((d : ℝ) + 2 + 2) * (2 * Real.pi / (d + 2 + 2) * omega (d + 2)) =
        2 * Real.pi / (d + 2) * ((d + 2) * omega (d + 2)) := by
      rw [show (d : ℝ) + 2 + 2 = d + 4 by ring]
      field_simp
    rw [h7, h, show (d : ℝ) + 1 + 2 = d + 3 by ring, show (d : ℝ) + 2 + 1 = d + 3 by ring]
    field_simp

/-- The integral of `cos ^ d` over `(0, π / 2)` is positive. -/
theorem integral_cos_pow_pos (d : ℕ) : 0 < ∫ t in 0..Real.pi / 2, Real.cos t ^ d :=
  intervalIntegral.intervalIntegral_pos_of_pos_on
    ((by fun_prop : Continuous fun t => Real.cos t ^ d).intervalIntegrable _ _)
    (fun t ht => pow_pos (Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1, Real.pi_pos], ht.2⟩) d)
    Real.pi_div_two_pos

/-- **The area of a minimal hypersurface** of a closed manifold `M` of dimension `d + 1 ≥ 2` with
`Ric ≥ d k`, `k > 0`, compared with a great sphere of the unit sphere:
`√k |M| |Sᵈ| ≤ |S| |Sᵈ⁺¹|`. -/
theorem IsHypersurface.sqrt_mul_vol_mul_le {d : ℕ} {M : Type*} [MetricSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin (d + 1))) M] [IsManifold (𝓡 (d + 1)) ∞ M]
    [RiemannianBundle fun x : M => TangentSpace (𝓡 (d + 1)) x]
    [IsContMDiffRiemannianBundle (𝓡 (d + 1)) ∞ (EuclideanSpace ℝ (Fin (d + 1)))
      fun x : M => TangentSpace (𝓡 (d + 1)) x]
    [IsRiemannianManifold (𝓡 (d + 1)) M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
    {S : Set M} (hS : IsHypersurface (𝓡 (d + 1)) S) (hmin : IsMinimal (𝓡 (d + 1)) S)
    (hne : S.Nonempty) (hd : 0 < d) {k : ℝ} (hk : 0 < k)
    (hRic : ∀ (x : M) (v : TangentSpace (𝓡 (d + 1)) x),
      d * k * ‖v‖ ^ 2 ≤ ricciAt (𝓡 (d + 1)) x v v) :
    √k * (vol (d + 1) M).real univ * ((d + 1) * omega (d + 1)) ≤
      (vol d M).real S * ((d + 2) * omega (d + 2)) := by
  have h1 : 0 < √k := Real.sqrt_pos.2 hk
  have h2 := integral_cos_pow_pos d
  have h3 : vol d M S ≠ ⊤ :=
    (hS.euclideanHausdorffMeasure_lt_top finrank_euclideanSpace_fin).ne
  have h4 := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.mul_ne_top (by simp) h3)
    ENNReal.ofReal_ne_top) (hS.vol_univ_le_cos hmin hne hd hk hRic)
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
    ← measureReal_def, ← measureReal_def, ENNReal.toReal_ofNat] at h4
  have h5 := omega_pos (d + 1)
  rw [add_two_mul_omega_add_two]
  calc _ ≤ √k * (2 * (vol d M).real S * ((√k)⁻¹ * ∫ t in 0..Real.pi / 2, Real.cos t ^ d)) *
        ((d + 1) * omega (d + 1)) := by gcongr
    _ = _ := by field_simp

namespace UnitSphere

/-! ### Great spheres -/

section greatSphere

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {e : V}

/-- **A great sphere is the boundary of a hemisphere.** -/
theorem isDomainWithBoundary_hemisphere {n : ℕ} [Fact (finrank ℝ V = n + 1)] (he : ‖e‖ = 1) :
    IsDomainWithBoundary (𝓡 n) {x : UnitSphere V | (inner ℝ x.1 e : ℝ) ≤ 0} (greatSphere e) := by
  have hc : Continuous fun x : UnitSphere V => (inner ℝ x.1 e : ℝ) :=
    continuous_coe.inner continuous_const
  refine ⟨isClosed_le hc continuous_const, ?_, fun x hx => ⟨_, _, by simp [mem_greatSphere.1 hx],
    isLocalEquation_greatSphere he, fun y _ => Iff.rfl⟩⟩
  refine subset_antisymm (frontier_le_subset_eq hc continuous_const) fun x hx => ?_
  have hxe : (inner ℝ x.1 e : ℝ) = 0 := hx
  rw [(isClosed_le hc continuous_const).frontier_eq]
  refine ⟨hxe.le, fun h => ?_⟩
  -- the great circle from `x` in the direction `e`
  have h1 : ∀ᶠ t in 𝓝 (0 : ℝ), greatCircle x e he hxe t ∈
      {x : UnitSphere V | (inner ℝ x.1 e : ℝ) ≤ 0} :=
    (contMDiff_greatCircle n).continuous.continuousAt.eventually
      (by rw [greatCircle_zero]; exact mem_interior_iff_mem_nhds.1 h)
  obtain ⟨t, h2, h3⟩ := ((h1.filter_mono nhdsWithin_le_nhds).and
    (Ioo_mem_nhdsGT Real.pi_pos)).exists
  have h4 : (inner ℝ (greatCircle x e he hxe t).1 e : ℝ) = Real.sin t := by
    refine (congrArg (fun v => (inner ℝ v e : ℝ)) (coe_greatCircle t)).trans ?_
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, hxe,
      real_inner_self_eq_norm_sq, he]
    ring
  exact (h4 ▸ h2 : Real.sin t ≤ 0).not_gt (Real.sin_pos_of_pos_of_lt_pi h3.1 h3.2)

variable {d : ℕ} [FiniteDimensional ℝ V] [Fact (finrank ℝ V = d + 1 + 1)]

/-- **The area of a great sphere** of `Sᵈ⁺¹` is the volume `(d + 1) ω_{d+1}` of `Sᵈ`. -/
theorem vol_real_greatSphere (hd : 0 < d) (he : ‖e‖ = 1) :
    (vol d (UnitSphere V)).real (greatSphere e) = (d + 1) * omega (d + 1) := by
  borelize V
  have hW : Fact (finrank ℝ (ℝ ∙ e)ᗮ = d + 1) :=
    ⟨Submodule.finrank_orthogonal_span_singleton (norm_ne_zero_iff.1 (by simp [he]))⟩
  have h1 : (coe '' (greatSphere e : Set (UnitSphere V)) : Set V) =
      (ℝ ∙ e)ᗮ.subtypeₗᵢ '' (coe '' (univ : Set (UnitSphere (ℝ ∙ e)ᗮ))) := by
    ext v
    constructor
    · rintro ⟨x, hx, rfl⟩
      have h2 : x.1 ∈ (ℝ ∙ e)ᗮ := Submodule.mem_orthogonal_singleton_iff_inner_left.2 hx
      exact ⟨⟨x.1, h2⟩, ⟨⟨⟨x.1, h2⟩, by simpa using x.norm_coe⟩, mem_univ _, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨x, -, rfl⟩, rfl⟩
      exact ⟨⟨x.1.1, by simpa using x.norm_coe⟩,
        Submodule.mem_orthogonal_singleton_iff_inner_left.1 x.1.2, rfl⟩
  have h2 : vol d (UnitSphere V) (greatSphere e) = vol d (UnitSphere (ℝ ∙ e)ᗮ) univ := by
    rw [← euclideanHausdorffMeasure_image_coe d, h1,
      (ℝ ∙ e)ᗮ.subtypeₗᵢ.isometry.euclideanHausdorffMeasure_image,
      euclideanHausdorffMeasure_image_coe]
  rw [measureReal_def, h2, ← measureReal_def, vol_real_univ _ hd]

/-- **A great sphere has the smallest area** among the closed minimal hypersurfaces of the unit
sphere of dimension `d + 1 ≥ 2` that are not empty. -/
theorem vol_greatSphere_le (hd : 0 < d) (he : ‖e‖ = 1) {S : Set (UnitSphere V)}
    (hS : IsHypersurface (𝓡 (d + 1)) S) (hmin : IsMinimal (𝓡 (d + 1)) S) (hne : S.Nonempty) :
    vol d (UnitSphere V) (greatSphere e) ≤ vol d (UnitSphere V) S := by
  borelize V
  have := isRiemannianManifold (V := V) (n := d + 1) d.succ_pos
  have h1 := hS.sqrt_mul_vol_mul_le hmin hne hd one_pos fun x v => by
    rw [ricciAt_eq, real_inner_self_eq_norm_sq]
    simp
  have h2 : ((d + 1 : ℕ) + 1 : ℝ) * omega (d + 1 + 1) = (d + 2) * omega (d + 2) := by
    push_cast
    ring
  have h3 : 0 < (d + 2) * omega (d + 2) := mul_pos (by positivity) (omega_pos _)
  rw [vol_real_univ V d.succ_pos, h2, Real.sqrt_one, one_mul, mul_comm] at h1
  refine (ENNReal.toReal_le_toReal ?_ ?_).1 ?_
  · exact ((isHypersurface_greatSphere he).euclideanHausdorffMeasure_lt_top
      finrank_euclideanSpace_fin).ne
  · exact (hS.euclideanHausdorffMeasure_lt_top finrank_euclideanSpace_fin).ne
  · exact (vol_real_greatSphere hd he).trans_le (le_of_mul_le_mul_right h1 h3)

end greatSphere

end UnitSphere

/-- Example: in `S²` a closed minimal curve that is not empty has at least the length `2π`, and the
equator has this length. -/
example : letI : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 1 + 1 + 1) := ⟨by simp⟩
    (∀ S : Set (RoundSphere 2), IsHypersurface (𝓡 2) S → IsMinimal (𝓡 2) S → S.Nonempty →
      ENNReal.ofReal (2 * Real.pi) ≤ vol 1 (RoundSphere 2) S) ∧
    ∃ S : Set (RoundSphere 2), IsHypersurface (𝓡 2) S ∧ IsMinimal (𝓡 2) S ∧ S.Nonempty ∧
      (vol 1 (RoundSphere 2)).real S = 2 * Real.pi := by
  let : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 1 + 1 + 1) := ⟨by simp⟩
  let e : RoundSphere 2 := ⟨EuclideanSpace.single 0 1, by simp⟩
  have h1 : (vol 1 (RoundSphere 2)).real (UnitSphere.greatSphere e.1) = 2 * Real.pi := by
    have h2 := UnitSphere.vol_real_greatSphere (d := 1) one_pos e.norm_coe
    have h3 := omega_two_mul 1
    norm_num at h2 h3
    rw [h2, h3]
  refine ⟨fun S hS hmin hne => ?_, UnitSphere.greatSphere e.1,
    UnitSphere.isHypersurface_greatSphere e.norm_coe, UnitSphere.isMinimal_greatSphere e.1,
    UnitSphere.nonempty_greatSphere two_pos e, h1⟩
  rw [← h1]
  exact (ENNReal.ofReal_toReal_le).trans
    (UnitSphere.vol_greatSphere_le (d := 1) one_pos e.norm_coe hS hmin hne)
