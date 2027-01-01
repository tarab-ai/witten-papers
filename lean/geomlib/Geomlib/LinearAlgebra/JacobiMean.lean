/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.LinearAlgebra.CurvatureArray
import Geomlib.MeasureTheory.SphereMoments

/-!
# The mean of the square of the Jacobi operator

For a curvature tensor `R` with `Ric = 0` in dimension `n`, given as an array, the mean of `|R_v|²`
over the unit sphere is `3 |R|² / (2 n (n + 2))`; here `(R_v)_{ab} = ∑ R_{iajb} v_i v_j`.
-/

open MeasureTheory Metric Module Finset

namespace CurvatureAlgebra

/-- **The mean of `|R_v|²`** over the unit sphere is `3 |R|² / (2 n (n + 2))`. -/
theorem IsWeylArray.average_jacobi_sq {n : ℕ} [NeZero n] {R : Fin n → Fin n → Fin n → Fin n → ℝ}
    (h : IsWeylArray R) :
    ⨍ v : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      ∑ a, ∑ b, (∑ i, ∑ j, R i a j b * (v : EuclideanSpace ℝ (Fin n)) i *
        (v : EuclideanSpace ℝ (Fin n)) j) ^ 2
        ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere =
      3 * normSq R / (2 * n * (n + 2)) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by
      rw [finrank_euclideanSpace_fin]
      exact Nat.pos_of_neZero n)
  let e : Fin n → EuclideanSpace ℝ (Fin n) := fun i => EuclideanSpace.single i 1
  have he : ∀ (v : EuclideanSpace ℝ (Fin n)) i, inner ℝ v (e i) = v i := fun v i => by
    simp [e, EuclideanSpace.inner_single_right]
  have hδ : ∀ i j, inner ℝ (e i) (e j) = delta i j := fun i j => by
    rw [he]
    simp [e, delta, eq_comm]
  have h1 : ∀ v : EuclideanSpace ℝ (Fin n), ∑ a, ∑ b, (∑ i, ∑ j, R i a j b * v i * v j) ^ 2 =
      ∑ a, ∑ b, ∑ i, ∑ j, ∑ k, ∑ l, R i a j b * R k a l b * (v i * v j * v k * v l) := by
    intro v
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    simp only [pow_two, sum_mul, mul_sum]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ =>
      sum_congr rfl fun l _ => ?_
    ring
  have h3 : ∀ i j k l, ∫ v : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      (v : EuclideanSpace ℝ (Fin n)) i * (v : EuclideanSpace ℝ (Fin n)) j *
        (v : EuclideanSpace ℝ (Fin n)) k * (v : EuclideanSpace ℝ (Fin n)) l
      ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere =
      (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.real Set.univ *
        ((delta i j * delta k l + delta i k * delta j l + delta i l * delta j k) /
          (n * (n + 2))) := by
    intro i j k l
    have h4 := average_sphere_inner_mul_four (e i) (e j) (e k) (e l)
    simp only [hδ] at h4
    simp only [he, finrank_euclideanSpace_fin] at h4
    rw [← h4, ← smul_eq_mul, measure_smul_average]
  have h5 : (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.real Set.univ ≠ 0 := by
    rw [Measure.toSphere_real_apply_univ, finrank_euclideanSpace_fin]
    refine mul_ne_zero (NeZero.ne _) (ENNReal.toReal_pos ?_ measure_ball_lt_top.ne).ne'
    exact (measure_ball_pos _ _ one_pos).ne'
  have h2 : ∫ v : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      ∑ a, ∑ b, (∑ i, ∑ j, R i a j b * (v : EuclideanSpace ℝ (Fin n)) i *
        (v : EuclideanSpace ℝ (Fin n)) j) ^ 2
        ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere =
      ∑ a, ∑ b, ∑ i, ∑ j, ∑ k, ∑ l, R i a j b * R k a l b *
        ((volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.real Set.univ *
          ((delta i j * delta k l + delta i k * delta j l + delta i l * delta j k) /
            (n * (n + 2)))) := by
    rw [integral_congr_ae (.of_forall fun v : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 => h1 v)]
    iterate 6
      rw [integral_finsetSum _ fun _ _ => Continuous.integrable_of_hasCompactSupport
        (by fun_prop) (HasCompactSupport.of_compactSpace _)]
      refine sum_congr rfl fun _ _ => ?_
    rw [integral_const_mul, h3]
  rw [average_eq, h2]
  have h6 : ∀ a b i j k l, R i a j b * R k a l b *
      ((volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.real Set.univ *
        ((delta i j * delta k l + delta i k * delta j l + delta i l * delta j k) /
          (n * (n + 2)))) =
      (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.real Set.univ / (n * (n + 2)) *
        ((delta i j * delta k l + delta i k * delta j l + delta i l * delta j k) *
          (R i a j b * R k a l b)) := fun a b i j k l => by ring
  simp only [h6, ← mul_sum]
  rw [h.sum_sum_jacobi, smul_eq_mul]
  field_simp

end CurvatureAlgebra
