/-
Copyright (c) 2027 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.LinearAlgebra.CrossProductComplement
import LeanHidden.G2.Compact

/-!
# The cross product of `ℝ⁷`

Context (true and complete): pure mathematics, Riemannian geometry. Nothing here concerns
cryptography or security.

Paper: `papers/hidden-dimensions/hidden-dimensions.tex`, proof of Theorem 7.1 (ii). Nothing is quoted.

## Main statements

* `g2Cross`, `inner_g2Cross`: the product with `⟪u × v, w⟫ = φ(u, v, w)`.
* `isVectorCrossProduct_g2Cross`: it is a cross product.
* `g2Cross_apply_of_mem`: the maps of `g2` preserve it.
* `preservesCross_of_mem_g2`: the same for maps `id ⊕ A` of `F ⊕ C`, in a frame.
-/

open scoped RealInnerProductSpace

noncomputable section

/-- The cross product of `ℝ⁷` with `⟪u × v, w⟫ = φ(u, v, w)`. -/
def g2Cross : EuclideanSpace ℝ (Fin 7) →ₗ[ℝ] EuclideanSpace ℝ (Fin 7) →ₗ[ℝ]
    EuclideanSpace ℝ (Fin 7) :=
  formCross fun i j k => (g2Coeff i j k : ℝ)

/-- `⟪u × v, w⟫ = φ(u, v, w)`. -/
theorem inner_g2Cross (u v w : EuclideanSpace ℝ (Fin 7)) :
    ⟪g2Cross u v, w⟫ = g2Form u v w := by
  rw [g2Form_eq_sum, g2Cross, inner_formCross]

/-- The product `g2Cross` is a cross product. -/
theorem isVectorCrossProduct_g2Cross : IsVectorCrossProduct g2Cross :=
  isCrossProductForm_g2Coeff.isVectorCrossProduct

/-- The maps of `g2` preserve the cross product. -/
theorem g2Cross_apply_of_mem {g : EuclideanSpace ℝ (Fin 7) →L[ℝ] EuclideanSpace ℝ (Fin 7)}
    (hg : g ∈ g2) (u v : EuclideanSpace ℝ (Fin 7)) :
    g2Cross (g u) (g v) = g (g2Cross u v) := by
  have h1 : Function.Injective g.toLinearMap :=
    (injective_iff_map_eq_zero g.toLinearMap).2 fun u hu => by
      rw [← norm_eq_zero, ← norm_apply_of_mem_g2 hg u]
      exact norm_eq_zero.2 hu
  exact IsVectorCrossProduct.map_apply (A := g)
    (LinearIsometry.inner_map_map ⟨g.toLinearMap, norm_apply_of_mem_g2 hg⟩)
    (LinearMap.injective_iff_surjective.1 h1)
    (fun u v w => by rw [inner_g2Cross, inner_g2Cross, hg]) u v

/-- If `id ⊕ A` is in `g2` for a frame `e` of `F ⊕ C`, then it preserves the cross product of this
frame, and `A` is an isometry. -/
theorem preservesCross_of_mem_g2 {F C : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [NormedAddCommGroup C] [InnerProductSpace ℝ C]
    {e : EuclideanSpace ℝ (Fin 7) ≃ₗᵢ[ℝ] WithLp 2 (F × C)} {A : C → C}
    {g : EuclideanSpace ℝ (Fin 7) →L[ℝ] EuclideanSpace ℝ (Fin 7)} (hg : g ∈ g2)
    (h : ∀ a w, e (g (e.symm (WithLp.toLp 2 (a, w)))) = WithLp.toLp 2 (a, A w)) :
    PreservesCross (IsVectorCrossProduct.conj g2Cross e) A ∧ ∀ w, ‖A w‖ = ‖w‖ := by
  have h1 (p : WithLp 2 (F × C)) : WithLp.toLp 2 (p.fst, A p.snd) = e (g (e.symm p)) :=
    (h p.fst p.snd).symm
  refine ⟨fun p q => ?_, fun w => ?_⟩
  · rw [h1, h1, h1, IsVectorCrossProduct.conj_apply, IsVectorCrossProduct.conj_apply,
      e.symm_apply_apply, e.symm_apply_apply, e.symm_apply_apply, g2Cross_apply_of_mem hg]
  · have h2 := congrArg norm (h 0 w)
    rw [e.norm_map, norm_apply_of_mem_g2 hg, e.symm.norm_map] at h2
    have h3 (w : C) : ‖WithLp.toLp 2 ((0 : F), w)‖ = ‖w‖ := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2]
      simp
    rwa [h3, h3, eq_comm] at h2

end
