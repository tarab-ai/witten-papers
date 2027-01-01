/-
Copyright (c) 2027 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.LinearAlgebra.ComplexVolumeForm
import Geomlib.LinearAlgebra.QuaternionFrame
import Geomlib.LinearAlgebra.VectorCrossProduct
import Mathlib.Analysis.InnerProductSpace.ProdL2

/-!
# Maps that preserve a cross product and fix a subspace

Context (true and complete): pure mathematics. Nothing here concerns cryptography or security.

`F ⊕ C` is an orthogonal sum of Euclidean spaces with a cross product, and `A` is a linear map of
`C` such that `id ⊕ A` preserves the cross product. For a vector `a` of `F` the map `u ↦ a × u` of
`C` commutes with `A`.

* If `F` has dimension 1 and `C` has dimension 6, then `C = ℂ³` and the maps `A` are in `SU(3)`:
  the stabilizer of a unit vector in `G₂` is `SU(3)`.
* If `F` has two orthonormal vectors, `C` has dimension 4 and the maps `A` have no common fixed
  vector, then `C` is the space of the quaternions and the maps `A` are left multiplications with
  unit quaternions.

## Main definitions

* `crossLeft P a`: the part in `C` of `u ↦ a × u`.
* `PreservesCross P A`: the map `id ⊕ A` preserves the cross product `P`.
* `crossForm P`: the `3`-form `⟪u × v, w⟫` on `C`.

## Main statements

* `exists_specialUnitary_frame`: the group `SU(3)`.
* `exists_quaternion_of_preservesCross`: the unit quaternions.
-/

open Module WithLp
open scoped RealInnerProductSpace Quaternion

noncomputable section

variable {F C : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [NormedAddCommGroup C]
  [InnerProductSpace ℝ C]
  {P : WithLp 2 (F × C) →ₗ[ℝ] WithLp 2 (F × C) →ₗ[ℝ] WithLp 2 (F × C)}

/-- A vector of `C` as a vector of `F ⊕ C`. -/
private def inrₗ : C →ₗ[ℝ] WithLp 2 (F × C) where
  toFun u := toLp 2 (0, u)
  map_add' u v := by rw [← toLp_add, Prod.mk_add_mk, add_zero]
  map_smul' c u := by rw [RingHom.id_apply, ← toLp_smul, Prod.smul_mk, smul_zero]

private theorem inrₗ_apply (u : C) : inrₗ (F := F) u = toLp 2 (0, u) := rfl

private theorem inner_inr (u v : C) : ⟪toLp 2 ((0 : F), u), toLp 2 ((0 : F), v)⟫ = ⟪u, v⟫ := by
  rw [prod_inner_apply]
  simp

private theorem inner_inl (a b : F) : ⟪toLp 2 (a, (0 : C)), toLp 2 (b, (0 : C))⟫ = ⟪a, b⟫ := by
  rw [prod_inner_apply]
  simp

private theorem inner_inl_inr (a : F) (v : C) : ⟪toLp 2 (a, (0 : C)), toLp 2 ((0 : F), v)⟫ = 0 := by
  rw [prod_inner_apply]
  simp

private theorem inner_inr_right (p : WithLp 2 (F × C)) (v : C) :
    ⟪p, toLp 2 ((0 : F), v)⟫ = ⟪p.snd, v⟫ := by
  rw [prod_inner_apply]
  simp

private theorem inner_inl_right (p : WithLp 2 (F × C)) (a : F) :
    ⟪p, toLp 2 (a, (0 : C))⟫ = ⟪p.fst, a⟫ := by
  rw [prod_inner_apply]
  simp

/-- The part in `C` of `u ↦ a × u`. -/
def crossLeft (P : WithLp 2 (F × C) →ₗ[ℝ] WithLp 2 (F × C) →ₗ[ℝ] WithLp 2 (F × C)) (a : F) :
    C →ₗ[ℝ] C :=
  (WithLp.sndₗ 2 ℝ F C).comp ((P (toLp 2 (a, 0))).comp inrₗ)

/-- The value of `a × ·` on `C`. -/
theorem crossLeft_apply (a : F) (u : C) :
    crossLeft P a u = (P (toLp 2 (a, 0)) (toLp 2 (0, u))).snd := rfl

/-- The map `id ⊕ A` of `F ⊕ C` preserves the product `P`. -/
def PreservesCross (P : WithLp 2 (F × C) →ₗ[ℝ] WithLp 2 (F × C) →ₗ[ℝ] WithLp 2 (F × C))
    (A : C → C) : Prop :=
  ∀ p q : WithLp 2 (F × C), P (toLp 2 (p.fst, A p.snd)) (toLp 2 (q.fst, A q.snd)) =
    toLp 2 ((P p q).fst, A (P p q).snd)

/-- The `3`-form `⟪u × v, w⟫` on `C`. -/
def crossForm (P : WithLp 2 (F × C) →ₗ[ℝ] WithLp 2 (F × C) →ₗ[ℝ] WithLp 2 (F × C)) :
    C →ₗ[ℝ] C →ₗ[ℝ] C →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun u v => (innerₛₗ ℝ (P (toLp 2 (0, u)) (toLp 2 (0, v)))).comp inrₗ)
    (fun u u' v => by
      ext w
      simp [← inrₗ_apply])
    (fun c u v => by
      ext w
      simp [← inrₗ_apply])
    (fun u v v' => by
      ext w
      simp [← inrₗ_apply])
    (fun c u v => by
      ext w
      simp [← inrₗ_apply])

/-- The value of the `3`-form of `C`. -/
theorem crossForm_apply (u v w : C) :
    crossForm P u v w = ⟪P (toLp 2 (0, u)) (toLp 2 (0, v)), toLp 2 ((0 : F), w)⟫ := rfl

namespace PreservesCross

variable {A : C →ₗ[ℝ] C}

/-- `A` commutes with `u ↦ a × u`. -/
theorem crossLeft_apply (hA : PreservesCross P A) (a : F) (u : C) :
    crossLeft P a (A u) = A (crossLeft P a u) := by
  have h1 := hA (toLp 2 (a, 0)) (toLp 2 (0, u))
  simp only [toLp_fst, toLp_snd, map_zero] at h1
  rw [_root_.crossLeft_apply, h1]
  rfl

/-- `A` preserves the `3`-form of `C`. -/
theorem crossForm_apply (hA : PreservesCross P A) (hn : ∀ u, ‖A u‖ = ‖u‖) (u v w : C) :
    crossForm P (A u) (A v) (A w) = crossForm P u v w := by
  have h1 := hA (toLp 2 (0, u)) (toLp 2 (0, v))
  simp only [toLp_fst, toLp_snd] at h1
  rw [_root_.crossForm_apply, _root_.crossForm_apply, h1, inner_inr_right, inner_inr_right]
  exact LinearIsometry.inner_map_map ⟨A, hn⟩ _ _

/-- The part in `C` of the product of two vectors of `F` is fixed by `A`. -/
theorem apply_snd (hA : PreservesCross P A) (a b : F) :
    A (P (toLp 2 (a, 0)) (toLp 2 (b, 0))).snd = (P (toLp 2 (a, 0)) (toLp 2 (b, 0))).snd := by
  have h1 := hA (toLp 2 (a, 0)) (toLp 2 (b, 0))
  simp only [toLp_fst, toLp_snd, map_zero] at h1
  exact (congrArg WithLp.snd h1).symm

end PreservesCross

namespace IsVectorCrossProduct

variable (h : IsVectorCrossProduct P)

include h

/-- If `F` is closed under the product, then `a × u` is in `C` for `a` in `F` and `u` in `C`. -/
theorem apply_inl_inr {a : F} (ha : ∀ b : F, (P (toLp 2 (a, 0)) (toLp 2 (b, 0))).snd = 0) (u : C) :
    P (toLp 2 (a, 0)) (toLp 2 (0, u)) = toLp 2 (0, crossLeft P a u) := by
  have h1 : (P (toLp 2 (a, 0)) (toLp 2 (0, u))).fst = 0 := by
    refine ext_inner_right ℝ fun b => ?_
    rw [← inner_inl_right, h.inner_swap_right, inner_inr_right, ha, inner_zero_left, neg_zero,
      inner_zero_left]
  exact (congrArg (fun b => toLp 2 (b, crossLeft P a u)) h1 :)

/-- `|a × u| = |a| |u|`. -/
theorem norm_crossLeft {a : F} (ha : ∀ b : F, (P (toLp 2 (a, 0)) (toLp 2 (b, 0))).snd = 0)
    (u : C) : ‖crossLeft P a u‖ = ‖a‖ * ‖u‖ := by
  have h1 := h.norm_sq (toLp 2 (a, 0)) (toLp 2 (0, u))
  rw [h.apply_inl_inr ha, inner_inl_inr, ← real_inner_self_eq_norm_sq, inner_inr,
    ← real_inner_self_eq_norm_sq (toLp 2 (a, (0 : C))), inner_inl,
    ← real_inner_self_eq_norm_sq (toLp 2 ((0 : F), u)), inner_inr, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h1
  rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity), h1]
  ring

/-- `a × (b × u) + b × (a × u) = -2 ⟪a, b⟫ u`. -/
theorem crossLeft_crossLeft_add {a b : F}
    (ha : ∀ b : F, (P (toLp 2 (a, 0)) (toLp 2 (b, 0))).snd = 0)
    (hb : ∀ a : F, (P (toLp 2 (b, 0)) (toLp 2 (a, 0))).snd = 0) (u : C) :
    crossLeft P a (crossLeft P b u) + crossLeft P b (crossLeft P a u) =
      -(2 * ⟪a, b⟫) • u := by
  have h1 := h.apply_apply_add (toLp 2 (a, 0)) (toLp 2 (b, 0)) (toLp 2 (0, u))
  rw [h.apply_inl_inr ha, h.apply_inl_inr hb, h.apply_inl_inr ha, h.apply_inl_inr hb,
    inner_inl_inr, inner_inl_inr, inner_inl] at h1
  have h2 := congrArg WithLp.snd h1
  simpa using h2

/-- For a unit vector `a` the map `a × ·` is a complex structure on `C`. -/
theorem crossLeft_crossLeft {a : F} (ha : ∀ b : F, (P (toLp 2 (a, 0)) (toLp 2 (b, 0))).snd = 0)
    (h1 : ‖a‖ = 1) (u : C) : crossLeft P a (crossLeft P a u) = -u := by
  have h2 := h.crossLeft_crossLeft_add ha ha u
  rw [real_inner_self_eq_norm_sq, h1, ← two_smul ℝ] at h2
  refine smul_right_injective C (two_ne_zero (α := ℝ)) (h2.trans ?_)
  simp

/-- The `3`-form of `C` is antisymmetric in the first two places. -/
theorem crossForm_swap_left (u v w : C) : crossForm P v u w = -crossForm P u v w := by
  rw [crossForm_apply, h.swap, inner_neg_left, crossForm_apply]

/-- The `3`-form of `C` is antisymmetric in the last two places. -/
theorem crossForm_swap_right (u v w : C) : crossForm P u w v = -crossForm P u v w :=
  h.inner_swap_right _ _ _

/-- In the `3`-form of `C` the map `a × ·` can be moved from one place to another. -/
theorem crossForm_crossLeft {a : F} (ha : ∀ b : F, (P (toLp 2 (a, 0)) (toLp 2 (b, 0))).snd = 0)
    (u v w : C) : crossForm P u (crossLeft P a v) w = crossForm P (crossLeft P a u) v w := by
  have key (u v w : C) : crossForm P u (crossLeft P a v) w = crossForm P u v (crossLeft P a w) := by
    have h1 := congrArg (fun p => ⟪p, toLp 2 ((0 : F), w)⟫)
      (h.apply_apply_add (toLp 2 (a, 0)) (toLp 2 (0, u)) (toLp 2 (0, v)))
    simp only [inner_add_left, inner_sub_left, real_inner_smul_left, inner_inl_inr, mul_zero,
      zero_mul, add_zero, sub_zero, h.apply_inl_inr ha] at h1
    rw [crossForm_apply, crossForm_apply, ← h.apply_inl_inr ha w]
    have h2 := h.inner_apply_left (toLp 2 (a, 0)) (P (toLp 2 (0, u)) (toLp 2 (0, v)))
      (toLp 2 ((0 : F), w))
    linarith
  rw [key, h.crossForm_swap_left v (crossLeft P a u), key, h.crossForm_swap_left u v, neg_neg]

/-- If `F` is spanned by `a`, then the product of two vectors of `F` is `0`. -/
theorem snd_apply_inl_inl {a : F} (ha : ‖a‖ = 1) (hF : ∀ b : F, ⟪b, a⟫ = 0 → b = 0) (b : F) :
    (P (toLp 2 (a, 0)) (toLp 2 (b, 0))).snd = 0 := by
  have h1 : b = ⟪b, a⟫ • a := sub_eq_zero.1 (hF _ (by
    rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, ha]
    ring))
  have h2 : toLp 2 (b, (0 : C)) = ⟪b, a⟫ • toLp 2 (a, (0 : C)) := by
    rw [← toLp_smul, Prod.smul_mk, smul_zero, ← h1]
  rw [h2, map_smul, h.self, smul_zero]
  rfl

end IsVectorCrossProduct

/-- For fewer vectors than the dimension there is a unit vector that is orthogonal to them. -/
theorem exists_norm_eq_one_forall_inner_eq_zero [FiniteDimensional ℝ C] {n : ℕ} (f : Fin n → C)
    (hn : n < finrank ℝ C) : ∃ u : C, ‖u‖ = 1 ∧ ∀ i, ⟪f i, u⟫ = 0 := by
  have h1 := Submodule.finrank_add_finrank_orthogonal (𝕜 := ℝ) (Submodule.span ℝ (Set.range f))
  have h2 := finrank_range_le_card (R := ℝ) f
  rw [Set.finrank, Fintype.card_fin] at h2
  obtain ⟨u, hu, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (Submodule.one_le_finrank_iff.1 (show 1 ≤ finrank ℝ (Submodule.span ℝ (Set.range f))ᗮ by omega))
  refine ⟨‖u‖⁻¹ • u, ?_, fun i => ?_⟩
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hu0)]
  · rw [real_inner_smul_right, (Submodule.mem_orthogonal _ _).1 hu _
      (Submodule.subset_span ⟨i, rfl⟩), mul_zero]

/-- If `F` has dimension 1 and `C` has dimension at least 3, then the `3`-form of `C` is not `0`. -/
theorem IsVectorCrossProduct.exists_crossForm_ne_zero (h : IsVectorCrossProduct P) {a : F}
    (ha : ‖a‖ = 1) (hF : ∀ b : F, ⟪b, a⟫ = 0 → b = 0) (hC : 3 ≤ finrank ℝ C) :
    ∃ u v w, crossForm P u v w ≠ 0 := by
  have : FiniteDimensional ℝ C := FiniteDimensional.of_finrank_pos (by omega)
  obtain ⟨x, hx, -⟩ := exists_norm_eq_one_forall_inner_eq_zero (C := C) ![] (by omega)
  obtain ⟨y, hy, hy'⟩ := exists_norm_eq_one_forall_inner_eq_zero ![x, crossLeft P a x] (by omega)
  have y1 : ⟪x, y⟫ = 0 := hy' 0
  have y2 : ⟪crossLeft P a x, y⟫ = 0 := hy' 1
  let q := P (toLp 2 (0, x)) (toLp 2 (0, y))
  have h3 : q.fst = 0 := hF _ (by
    rw [← inner_inl_right, h.inner_cyclic, h.apply_inl_inr (h.snd_apply_inl_inl ha hF),
      inner_inr, y2])
  have h4 : q = toLp 2 (0, q.snd) := by rw [← h3]; rfl
  refine ⟨x, y, q.snd, ?_⟩
  rw [crossForm_apply, ← h4, real_inner_self_eq_norm_sq, h.norm_sq, inner_inr, y1,
    ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_inr, inner_inr,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hx, hy]
  norm_num

/-- **The stabilizer of a unit vector.** If `F` is spanned by the unit vector `a` and `C` has
dimension 6, then `C` is `ℂ³` with the complex structure `u ↦ a × u`, and the isometries `A` of `C`
for which `id ⊕ A` preserves the cross product are in `SU(3)`. -/
theorem exists_specialUnitary_frame (h : IsVectorCrossProduct P) (hC : finrank ℝ C = 6) {a : F}
    (ha : ‖a‖ = 1) (hF : ∀ b : F, ⟪b, a⟫ = 0 → b = 0) :
    ∃ e : EuclideanSpace ℂ (Fin 3) ≃ₗᵢ[ℝ] C, (∀ v, e (Complex.I • v) = crossLeft P a (e v)) ∧
      ∀ A : C →ₗ[ℝ] C, (∀ u, ‖A u‖ = ‖u‖) → PreservesCross P A →
        ∃ g ∈ Matrix.specialUnitaryGroup (Fin 3) ℂ, ∀ v, A (e v) =
          e (toLp 2 (g.mulVec v.ofLp)) := by
  have : FiniteDimensional ℝ C := FiniteDimensional.of_finrank_pos (by omega)
  have h0 := h.snd_apply_inl_inl ha hF
  let J := crossLeft P a
  have hJ : ∀ u, J (J u) = -u := h.crossLeft_crossLeft h0 ha
  have hJn : ∀ u, ‖J u‖ = ‖u‖ := fun u => by rw [h.norm_crossLeft h0, ha, one_mul]
  have hJi := inner_apply_eq_neg_of_sq_eq_neg hJ hJn
  have hJs (u : C) : ⟪u, J u⟫ = 0 := by linarith [hJi u u, real_inner_comm u (J u)]
  have hJJ (u v : C) : ⟪J u, J v⟫ = ⟪u, v⟫ := LinearIsometry.inner_map_map ⟨J, hJn⟩ u v
  -- a unitary frame
  obtain ⟨x, hx, -⟩ := exists_norm_eq_one_forall_inner_eq_zero (C := C) ![] (by omega)
  obtain ⟨y, hy, hy'⟩ := exists_norm_eq_one_forall_inner_eq_zero ![x, J x] (by omega)
  obtain ⟨z, hz, hz'⟩ := exists_norm_eq_one_forall_inner_eq_zero ![x, J x, y, J y] (by omega)
  have y1 : ⟪x, y⟫ = 0 := hy' 0
  have y2 : ⟪J x, y⟫ = 0 := hy' 1
  have z1 : ⟪x, z⟫ = 0 := hz' 0
  have z2 : ⟪J x, z⟫ = 0 := hz' 1
  have z3 : ⟪y, z⟫ = 0 := hz' 2
  have z4 : ⟪J y, z⟫ = 0 := hz' 3
  have y2' : ⟪x, J y⟫ = 0 := by linarith [hJi x y]
  have z2' : ⟪x, J z⟫ = 0 := by linarith [hJi x z]
  have z4' : ⟪y, J z⟫ = 0 := by linarith [hJi y z]
  have hf : Orthonormal ℝ ![x, y, z] := by
    refine ⟨fun i => ?_, fun i j hij => ?_⟩
    · fin_cases i <;> assumption
    · fin_cases i <;> fin_cases j <;> first
        | exact absurd rfl hij
        | assumption
        | rwa [real_inner_comm]
  have hfJ : ∀ i j, ⟪![x, y, z] i, J (![x, y, z] j)⟫ = 0 := by
    intro i j
    fin_cases i <;> fin_cases j <;> first
      | exact hJs _
      | assumption
      | rwa [real_inner_comm]
  obtain ⟨e, -, he⟩ := exists_unitary_frame (n := 3) (by omega) hJ hJn hf hfJ
  refine ⟨e, he, fun A hA hP => ?_⟩
  -- the real part of the volume form
  let ψ : EuclideanSpace ℂ (Fin 3) →ₗ[ℝ] EuclideanSpace ℂ (Fin 3) →ₗ[ℝ]
      EuclideanSpace ℂ (Fin 3) →ₗ[ℝ] ℝ :=
    LinearMap.mk₂ ℝ (fun u v => (crossForm P (e u) (e v)).comp e.toLinearEquiv.toLinearMap)
      (fun u u' v => by ext w; simp) (fun c u v => by ext w; simp)
      (fun u v v' => by ext w; simp) (fun c u v => by ext w; simp)
  have hψ (u v w) : ψ u v w = crossForm P (e u) (e v) (e w) := rfl
  have h1 : IsRealVolumeForm ψ :=
    ⟨fun u v w => h.crossForm_swap_left _ _ _, fun u v w => h.crossForm_swap_right _ _ _,
      fun u v w => by rw [hψ, hψ, he, he, h.crossForm_crossLeft h0]⟩
  have h2 : ∃ u v w, ψ u v w ≠ 0 := by
    obtain ⟨u, v, w, h3⟩ := h.exists_crossForm_ne_zero ha hF (by omega)
    exact ⟨e.symm u, e.symm v, e.symm w, by simpa only [hψ, e.apply_symm_apply] using h3⟩
  let A' : EuclideanSpace ℂ (Fin 3) →ₗ[ℝ] EuclideanSpace ℂ (Fin 3) :=
    e.symm.toLinearEquiv.toLinearMap.comp (A.comp e.toLinearEquiv.toLinearMap)
  have hA' (v) : A' v = e.symm (A (e v)) := rfl
  have hA'' (v) : e (A' v) = A (e v) := e.apply_symm_apply _
  obtain ⟨g, hg, hg'⟩ := exists_mem_specialUnitaryGroup (A := A')
    (fun v => by rw [hA', e.symm.norm_map, hA, e.norm_map])
    (fun v => by
      rw [← e.injective.eq_iff, he, hA'', hA'', he]
      exact (hP.crossLeft_apply a _).symm) h1 h2
    (fun u v w => by rw [hψ, hψ, hA'', hA'', hA'', hP.crossForm_apply hA])
  exact ⟨g, hg, fun v => by rw [← hg', hA'']⟩

/-- **The stabilizer of two orthonormal vectors.** Let `C` have dimension 4, and let `Γ` be a group
of isometries of `C` without common fixed vectors such that the maps `id ⊕ g` preserve the cross
product. Then `C` is the space of the quaternions, and `Γ` is a group of unit quaternions that acts
by left multiplication. -/
theorem exists_quaternion_of_preservesCross (h : IsVectorCrossProduct P) (hC : finrank ℝ C = 4)
    {a b : F} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : ⟪a, b⟫ = 0) (Γ : Subgroup (C ≃ₗᵢ[ℝ] C))
    (hΓ : ∀ v, (∀ g ∈ Γ, g v = v) → v = 0) (hP : ∀ g ∈ Γ, PreservesCross P g) :
    ∃ (L : C ≃ₗᵢ[ℝ] ℍ[ℝ]) (ρ : Γ →* unitary ℍ[ℝ]), Function.Injective ρ ∧
      ∀ (g : Γ) v, L (g.1 v) = (ρ g : ℍ[ℝ]) * L v := by
  have hP' (g) (hg : g ∈ Γ) : PreservesCross P g.toLinearEquiv.toLinearMap := hP g hg
  have h0 (a b : F) : (P (toLp 2 (a, 0)) (toLp 2 (b, 0))).snd = 0 :=
    hΓ _ fun g hg => (hP' g hg).apply_snd a b
  refine exists_quaternion_of_commute hC (h.crossLeft_crossLeft (h0 a) ha)
    (h.crossLeft_crossLeft (h0 b) hb) (fun v => ?_)
    (fun v => by rw [h.norm_crossLeft (h0 a), ha, one_mul])
    (fun v => by rw [h.norm_crossLeft (h0 b), hb, one_mul]) Γ
    (fun g hg v => ((hP' g hg).crossLeft_apply a v).symm)
    (fun g hg v => ((hP' g hg).crossLeft_apply b v).symm)
  have h1 := h.crossLeft_crossLeft_add (h0 a) (h0 b) v
  rw [hab, mul_zero, neg_zero, zero_smul] at h1
  exact eq_neg_of_add_eq_zero_left h1

end
