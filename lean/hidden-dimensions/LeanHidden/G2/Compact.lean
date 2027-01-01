/-
Copyright (c) 2027 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.LinearAlgebra.CrossProductForm
import LeanHidden.Holonomy

/-!
# The group `g2` is compact

Context (true and complete): pure mathematics, Riemannian geometry. Nothing here concerns
cryptography or security.

Paper: `papers/hidden-dimensions/hidden-dimensions.tex`, Section 7, where `G₂` is the holonomy group of a
closed manifold, a compact group. `LeanHidden/Holonomy.lean` defines `g2` as the set of the linear
maps that preserve the `3`-form `φ`. Here it is proved that these maps are isometries, so `g2` is
compact. For the form with the other sign of `246` this is false. Nothing is quoted.

## Main statements

* `g2Form_eq_sum`: the form in terms of its coefficients `g2Coeff`.
* `isCrossProductForm_g2Coeff`: `φ` is the form of a cross product.
* `norm_apply_of_mem_g2`: the elements of `g2` are isometries.
* `isCompact_g2`: `g2` is compact.
-/

open Finset Matrix

private theorem sum_delta (a b c : Fin 7) (u v w : Fin 7 → ℝ) :
    ∑ i, ∑ j, ∑ k, ((if a = i then 1 else 0) * (if b = j then 1 else 0) *
      (if c = k then 1 else 0) : ℝ) * (u i * v j * w k) = u a * v b * w c := by
  simp only [ite_mul, mul_ite, one_mul, zero_mul, mul_one, mul_zero, sum_ite_eq, mem_univ, ite_true]

private theorem triple_eq_sum (a b c : Fin 7) (s : ℤ) (u v w : Fin 7 → ℝ) :
    (s : ℝ) * Matrix.det !![u a, u b, u c; v a, v b, v c; w a, w b, w c] =
      ∑ i, ∑ j, ∑ k, ((s * Matrix.det
        !![if a = i then 1 else 0, if b = i then 1 else 0, if c = i then 1 else 0;
          if a = j then 1 else 0, if b = j then 1 else 0, if c = j then 1 else 0;
          if a = k then 1 else 0, if b = k then 1 else 0, if c = k then 1 else 0] : ℤ) : ℝ) *
            (u i * v j * w k) := by
  let D (a i : Fin 7) : ℝ := if a = i then 1 else 0
  let T (a b c : Fin 7) (i j k : Fin 7) : ℝ := D a i * D b j * D c k * (u i * v j * w k)
  have h1 (a b c : Fin 7) : ∑ i, ∑ j, ∑ k, T a b c i j k = u a * v b * w c := sum_delta a b c u v w
  have h2 (i j k : Fin 7) : ((s * Matrix.det
        !![if a = i then 1 else 0, if b = i then 1 else 0, if c = i then 1 else 0;
          if a = j then 1 else 0, if b = j then 1 else 0, if c = j then 1 else 0;
          if a = k then 1 else 0, if b = k then 1 else 0, if c = k then 1 else 0] : ℤ) : ℝ) *
            (u i * v j * w k) = s * (T a b c i j k - T a c b i j k - T b a c i j k + T b c a i j k +
              T c a b i j k - T c b a i j k) := by
    simp only [det_fin_three, of_apply, Matrix.cons_val, T, D]
    push_cast
    ring
  simp only [h2, ← mul_sum, sum_add_distrib, sum_sub_distrib, h1]
  simp only [det_fin_three, of_apply, Matrix.cons_val]

/-- The form in terms of its coefficients. -/
theorem g2Form_eq_sum (u v w : EuclideanSpace ℝ (Fin 7)) :
    g2Form u v w = ∑ i, ∑ j, ∑ k, (g2Coeff i j k : ℝ) * (u i * v j * w k) := by
  rw [g2Form]
  unfold g2Coeff
  induction g2Triples with
  | nil => simp
  | cons z L ih =>
    simp only [List.map_cons, List.sum_cons, Int.cast_add, add_mul, sum_add_distrib]
    rw [ih, triple_eq_sum z.1 z.2.1 z.2.2.1 z.2.2.2 u v w]

/-- The `3`-form of `g2` is the form of a cross product. -/
theorem isCrossProductForm_g2Coeff : IsCrossProductForm fun i j k => (g2Coeff i j k : ℝ) where
  swap_left i j k := by
    have h : ∀ i j k, g2Coeff j i k = -g2Coeff i j k := by decide +kernel
    exact_mod_cast h i j k
  swap_right i j k := by
    have h : ∀ i j k, g2Coeff i k j = -g2Coeff i j k := by decide +kernel
    exact_mod_cast h i j k
  cross i j k l := by
    have h := congrArg (Int.cast : ℤ → ℝ) (g2Coeff_cross i j k l)
    push_cast at h
    exact h

/-- **The elements of `g2` are isometries** of the Euclidean metric. -/
theorem norm_apply_of_mem_g2 {A : EuclideanSpace ℝ (Fin 7) →L[ℝ] EuclideanSpace ℝ (Fin 7)}
    (hA : A ∈ g2) (u : EuclideanSpace ℝ (Fin 7)) : ‖A u‖ = ‖u‖ := by
  let a : Matrix (Fin 7) (Fin 7) ℝ := (Matrix.toEuclideanLin (𝕜 := ℝ)).symm A.toLinearMap
  have h1 (u : EuclideanSpace ℝ (Fin 7)) : (A u).ofLp = a *ᵥ u.ofLp := by
    have h2 : Matrix.toEuclideanLin a = A.toLinearMap := LinearEquiv.apply_symm_apply _ _
    exact congrArg WithLp.ofLp (LinearMap.congr_fun h2 u).symm
  have h2 : aᵀ * a = 1 := by
    refine isCrossProductForm_g2Coeff.transpose_mul_self_eq_one (Fintype.card_fin 7)
      fun u v w => ?_
    have h3 := hA (WithLp.toLp 2 u) (WithLp.toLp 2 v) (WithLp.toLp 2 w)
    rw [g2Form_eq_sum, g2Form_eq_sum, sum_eq_crossMatrix, sum_eq_crossMatrix, h1, h1, h1] at h3
    exact h3
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct,
    EuclideanSpace.inner_eq_star_dotProduct, star_trivial, star_trivial, h1]
  nth_rewrite 1 [← vecMul_transpose]
  rw [← dotProduct_mulVec, mulVec_mulVec, h2, one_mulVec]

/-- **`g2` is compact.** -/
theorem isCompact_g2 : IsCompact g2 := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · have h1 : g2 = ⋂ (u) (v) (w), {A | g2Form (A u) (A v) (A w) = g2Form u v w} := by
      ext A
      simp [g2]
    rw [h1]
    refine isClosed_iInter fun u => isClosed_iInter fun v => isClosed_iInter fun w => ?_
    simp only [g2Form_eq_sum]
    refine isClosed_eq ?_ continuous_const
    fun_prop
  · refine (Metric.isBounded_closedBall (x := 0) (r := 1)).subset fun A hA => ?_
    rw [mem_closedBall_zero_iff]
    exact A.opNorm_le_bound zero_le_one fun u => by rw [norm_apply_of_mem_g2 hA, one_mul]
