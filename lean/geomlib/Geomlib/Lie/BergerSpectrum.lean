/-
Copyright (c) 2027 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Lie.BergerNormal
import Geomlib.Lie.NormalCosetSpectrum
import Geomlib.Lie.SoFiveRepresentation

/-!
# The Einstein constant and the first eigenvalue of the Berger space

`P = SO(5) / SO(3)` is the Berger space with the normal homogeneous metric of scale `c`, for the
Frobenius norm on `so(5)`. The metric of minus the Killing form is the case `c = √3`, with the
Einstein constant `9/20` and the first eigenvalue `8/3`.

The lower bound of the first eigenvalue: the first eigenspace is a representation of `SO(5)` with a
vector `v ≠ 0` that is fixed by `SO(3)`, and its Casimir operator is `c² λ₁`. Such a representation
with `0 < c² λ₁ < 8` does not exist (`Matrix.eq_zero_of_symSqDeriv_mulVec`). The upper bound comes
from an explicit eigenfunction (`IsNormalCoset.firstEigenvalue_le`).

## Main statements

* `Matrix.IsBergerSpace.isClosedEinstein`: **`P` is a closed Einstein manifold with the constant
  `27 / (20 c²)`**.
* `Matrix.IsBergerSpace.firstEigenvalue_eq`: **the first eigenvalue of `P` is `8 / c²`**.
-/

open Set Module Manifold MeasureTheory NormedSpace MetricMeasure
open scoped NNReal Matrix.Norms.Frobenius

noncomputable section

namespace Matrix

/-- The Berger space is connected, because `SO(5)` is connected. -/
theorem IsBergerSpace.connectedSpace {c : ℝ≥0} (hc : 0 < c) {P : Type*} [MetricSpace P]
    (hP : IsBergerSpace c P) : ConnectedSpace P := by
  obtain ⟨𝔪, ι, hG, q, Ad, br, -, hN, -⟩ := hP.exists_isNormalCoset hc
  have : ConnectedSpace (fixing (∅ : Set (Fin 5))) :=
    isConnected_iff_connectedSpace.1 (isPathConnected_fixing ∅).isConnected
  exact hN.surjective.connectedSpace (hN.isCosetMap.continuous hN.isIsometricGroup hG
    hN.isExpChart' irreducibleSO3_le)

/-- The Berger space has more than one point. -/
theorem IsBergerSpace.nontrivial {c : ℝ≥0} (hc : 0 < c) {P : Type*} [MetricSpace P]
    (hP : IsBergerSpace c P) : Nontrivial P := by
  obtain ⟨𝔪, ι, hG, q, Ad, br, hd, hN, -⟩ := hP.exists_isNormalCoset hc
  obtain ⟨r, hr, h⟩ := hN.isCosetMap.similar 2 one_lt_two
  have : Nontrivial 𝔪 := nontrivial_of_finrank_pos (R := ℝ) (by rw [hd]; norm_num)
  obtain ⟨x, hx⟩ := exists_norm_eq 𝔪 (half_pos hr).le
  have h1 := (h x (by rw [mem_ball_zero_iff, hx]; linarith) 0 (Metric.mem_ball_self hr)).1
  rw [sub_zero, hx] at h1
  have h2 : 0 < (c : ℝ) * (r / 2) := by positivity
  exact ⟨_, _, dist_pos.1 (by linarith)⟩

/-- **The Berger space is a closed Einstein manifold**, with the constant `27 / (20 c²)`. -/
theorem IsBergerSpace.isClosedEinstein {c : ℝ≥0} (hc : 0 < c) {P : Type*} [MetricSpace P]
    (hP : IsBergerSpace c P) : IsClosedEinstein 7 (27 / (20 * c ^ 2)) P := by
  have := hP.compactSpace hc
  have := hP.connectedSpace hc
  obtain ⟨𝔪, ι, hG, q, Ad, br, hd, hN, hι, hy⟩ := hP.exists_isNormalCoset hc
  have hbr := hN.isAdjoint.apply_br
  have h1 := hN.isClosedEinstein hd (by norm_num) (sum_norm_br_inr_inl hbr hι hy)
    (sum_norm_br_sq hbr hι)
  convert h1 using 1
  rw [div_eq_div_iff (by positivity) (by positivity)]
  ring

/-- **The first eigenvalue of the Berger space** is `8 / c²`. -/
theorem IsBergerSpace.firstEigenvalue_eq {c : ℝ≥0} (hc : 0 < c) {P : Type*} [MetricSpace P]
    [MeasurableSpace P] [BorelSpace P] (hP : IsBergerSpace c P) :
    firstEigenvalue (vol 7 P) = 8 / c ^ 2 := by
  have := hP.compactSpace hc
  have := hP.connectedSpace hc
  have := hP.nontrivial hc
  obtain ⟨𝔪, ι, hG, q, Ad, br, hd, hN, hι, hy⟩ := hP.exists_isNormalCoset hc
  have hbr := hN.isAdjoint.apply_br
  have hc2 : (0 : ℝ) < c ^ 2 := by positivity
  refine le_antisymm ?_ (not_lt.1 fun hlt => ?_)
  · refine (hN.firstEigenvalue_le hd (by norm_num) (sum_norm_br_inr_inl hbr hι hy)
      (sum_norm_br_inr_inr hbr hι hy) (sum_norm_br_sq hbr hι) (by norm_num)).trans_eq ?_
    norm_num
  obtain ⟨h0, s, S, v, hv, h1, h2, h3, h4, h5⟩ := hN.exists_representation hd (by norm_num)
    (sum_norm_br_inr_inl hbr hι hy) (sum_norm_br_sq hbr hι)
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective ι.toLinearMap
    (LinearMap.ker_eq_bot.2 ι.injective)
  have hg' : ∀ z, g (ι z) = z := fun z => LinearMap.congr_fun hg z
  have hsk : ∀ X : Matrix (Fin 5) (Fin 5) ℝ, Xᵀ = -X → ι (g X) = X := fun X hX => by
    obtain ⟨z, rfl⟩ := (hι X).1 hX
    rw [hg']
  refine hv (eq_zero_of_symSqDeriv_mulVec (S := S ∘ₗ g) (fun X _ => h1 _) (fun X Y hX hY => ?_)
    (fun X hX he => h3 _ (by rw [hsk X hX]; exact he))
    (C := 2 * (c ^ 2 * firstEigenvalue (vol 7 P)))
    (by positivity) ?_ ?_ fun Y hY => ?_)
  · change S (g _) = S (g X) * S (g Y) - S (g Y) * S (g X)
    rw [← h2]
    congr 1
    refine ι.injective ?_
    rw [hsk, hbr, hsk X hX, hsk Y hY]
    rw [transpose_sub, transpose_mul, transpose_mul, hX, hY]
    noncomm_ring
  · rw [lt_div_iff₀ hc2] at hlt
    linarith
  · obtain ⟨b, hb⟩ := exists_orthonormalBasis_skewUnit hι
    have e := h5 b
    have e1 : ∀ p : {p : Fin 5 × Fin 5 // p.1 < p.2}, b p = g ((√2)⁻¹ • skewUnit p.1.1 p.1.2) :=
      fun p => by rw [← hb, hg']
    have t : (√2 : ℝ) * √2 = 2 := Real.mul_self_sqrt (by norm_num)
    have e2 : ∀ p : {p : Fin 5 × Fin 5 // p.1 < p.2},
        (S ∘ₗ g) (skewUnit p.1.1 p.1.2) * (S ∘ₗ g) (skewUnit p.1.1 p.1.2) =
          (2 : ℝ) • (S (b p) * S (b p)) := fun p => by
      rw [e1, map_smul, map_smul, smul_mul_smul_comm, smul_smul, ← mul_inv, t,
        mul_inv_cancel₀ two_ne_zero, one_smul]
      rfl
    rw [sum_sum_eq_two_nsmul _ (fun i j => ?_) fun i => ?_, Finset.sum_congr rfl fun p _ => e2 p,
      ← Finset.smul_sum, e, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, smul_smul]
    · congr 1
      push_cast
      ring
    · have : skewUnit j i = -skewUnit i j := by rw [skewUnit, skewUnit, neg_sub]
      rw [this, map_neg, neg_mul_neg]
    · rw [skewUnit, sub_self, map_zero, mul_zero]
  · obtain ⟨y, hy'⟩ := exists_skewThree_eq hY
    have e := h4 (√5 • y)
    have e1 : g (symSqDeriv Y) = l2Inr 𝔪 (EuclideanSpace ℝ (Fin 3)) (√5 • y) := by
      refine ι.injective ?_
      rw [hsk _ (symSqDeriv_transpose hY), hy, symSqChart_apply, smul_smul,
        inv_mul_cancel₀ (by positivity), one_smul, hy']
    change S (g _) *ᵥ v = 0
    rw [e1, e]

end Matrix
