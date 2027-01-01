/-
Copyright (c) 2027 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# The real part of a complex volume form, and the group `SU(3)`

Context (true and complete): pure mathematics. Nothing here concerns cryptography or security.

Let `ψ` be an alternating real `3`-form on a complex vector space `E` of dimension 3 with
`ψ(i u, v, w) = ψ(u, i v, w) = ψ(u, v, i w)`. Then `ψ` is the real part of the complex volume form
`Ω(u, v, w) = ψ(u, v, w) - i ψ(i u, v, w)`. So a complex linear map that preserves `ψ ≠ 0` has the
determinant `1`.

## Main statements

* `complexVolumeForm`: the form `Ω`.
* `IsRealVolumeForm.det_eq_one`: a complex linear map that preserves `ψ` has determinant `1`.
* `exists_unitary_frame`: a Euclidean space with an orthogonal complex structure and a unitary
  frame is `ℂⁿ`.
* `exists_mem_specialUnitaryGroup`: a real linear isometry of `ℂ³` that commutes with `i` and
  preserves `ψ` is in `SU(3)`.
-/

open Module Complex
open scoped RealInnerProductSpace

noncomputable section

/-! ### The form -/

section form

variable {E : Type*} [AddCommGroup E] [Module ℂ E] [Module ℝ E] [IsScalarTower ℝ ℂ E]
  {ψ : E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] ℝ}

private theorem smul_eq_add (c : ℂ) (u : E) : c • u = c.re • u + c.im • (I • u) := by
  rw [← smul_assoc, ← algebraMap_smul ℂ c.re u, ← add_smul]
  congr 1
  apply Complex.ext <;> simp

private theorem I_smul_smul (c : ℂ) (u : E) : I • c • u = c.re • (I • u) - c.im • u := by
  rw [smul_smul, smul_eq_add (I * c), sub_eq_add_neg, add_comm, ← neg_smul]
  simp

/-- `ψ` is an alternating `3`-form with `ψ(i u, v, w) = ψ(u, i v, w) = ψ(u, v, i w)`: it is the real
part of a complex volume form, if the complex dimension is 3. -/
structure IsRealVolumeForm (ψ : E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] ℝ) : Prop where
  swap_left : ∀ u v w, ψ v u w = -ψ u v w
  swap_right : ∀ u v w, ψ u w v = -ψ u v w
  I_left : ∀ u v w, ψ u (I • v) w = ψ (I • u) v w

/-- `Ω(u, v, w) = ψ(u, v, w) - i ψ(i u, v, w)`. -/
private def volFun (ψ : E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (u v w : E) : ℂ :=
  ψ u v w - I * ψ (I • u) v w

omit [IsScalarTower ℝ ℂ E] in
private theorem volFun_add (u u' v w : E) :
    volFun ψ (u + u') v w = volFun ψ u v w + volFun ψ u' v w := by
  simp only [volFun, smul_add, map_add, LinearMap.add_apply, ofReal_add]
  ring

private theorem volFun_smul (c : ℂ) (u v w : E) :
    volFun ψ (c • u) v w = c * volFun ψ u v w := by
  rw [volFun, volFun, I_smul_smul, smul_eq_add c u]
  simp only [map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, smul_eq_mul, ofReal_add, ofReal_sub, ofReal_mul]
  nth_rewrite 5 [← re_add_im c]
  linear_combination ((c.im : ℂ) * ψ (I • u) v w) * I_sq

omit [IsScalarTower ℝ ℂ E] in
private theorem volFun_swap_left (h : IsRealVolumeForm ψ) (u v w : E) :
    volFun ψ v u w = -volFun ψ u v w := by
  rw [volFun, volFun, ← h.I_left v u w, h.swap_left u v, h.swap_left (I • u) v]
  push_cast
  ring

omit [IsScalarTower ℝ ℂ E] in
private theorem volFun_swap_right (h : IsRealVolumeForm ψ) (u v w : E) :
    volFun ψ u w v = -volFun ψ u v w := by
  rw [volFun, volFun, h.swap_right u v, h.swap_right (I • u) v]
  push_cast
  ring

omit [IsScalarTower ℝ ℂ E] in
private theorem volFun_rotate (h : IsRealVolumeForm ψ) (u v w : E) :
    volFun ψ u v w = volFun ψ w u v := by
  rw [volFun_swap_left h u w, volFun_swap_right h u v, neg_neg]

/-- The complex `3`-form `Ω(u, v, w) = ψ(u, v, w) - i ψ(i u, v, w)` with the real part `ψ`. -/
def complexVolumeForm (h : IsRealVolumeForm ψ) : E [⋀^Fin 3]→ₗ[ℂ] ℂ where
  toFun m := volFun ψ (m 0) (m 1) (m 2)
  map_update_add' := by
    intro inst m i x y
    obtain rfl := Subsingleton.elim inst (instDecidableEqFin 3)
    fin_cases i
    · exact volFun_add x y (m 1) (m 2)
    · change volFun ψ (m 0) (x + y) (m 2) = volFun ψ (m 0) x (m 2) + volFun ψ (m 0) y (m 2)
      rw [volFun_swap_left h, volFun_add, volFun_swap_left h x, volFun_swap_left h y]
      ring
    · change volFun ψ (m 0) (m 1) (x + y) = volFun ψ (m 0) (m 1) x + volFun ψ (m 0) (m 1) y
      simp only [volFun_rotate h (m 0) (m 1), volFun_add]
  map_update_smul' := by
    intro inst m i c x
    obtain rfl := Subsingleton.elim inst (instDecidableEqFin 3)
    fin_cases i
    · exact volFun_smul c x (m 1) (m 2)
    · change volFun ψ (m 0) (c • x) (m 2) = c * volFun ψ (m 0) x (m 2)
      rw [volFun_swap_left h, volFun_smul, volFun_swap_left h x]
      ring
    · change volFun ψ (m 0) (m 1) (c • x) = c * volFun ψ (m 0) (m 1) x
      simp only [volFun_rotate h (m 0) (m 1), volFun_smul]
  map_eq_zero_of_eq' := by
    intro m i j hij h1
    have h2 (u w : E) : volFun ψ u u w = 0 := self_eq_neg.1 (volFun_swap_left h u u w)
    have h3 (u w : E) : volFun ψ w u u = 0 := self_eq_neg.1 (volFun_swap_right h w u u)
    have h4 (u w : E) : volFun ψ u w u = 0 := by rw [volFun_swap_right h, h2, neg_zero]
    fin_cases i <;> fin_cases j <;> first
      | exact absurd rfl h1
      | (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hij
         simp only [hij, h2, h3, h4])

/-- The value of the complex volume form. -/
theorem complexVolumeForm_apply (h : IsRealVolumeForm ψ) (m : Fin 3 → E) :
    complexVolumeForm h m = ψ (m 0) (m 1) (m 2) - I * ψ (I • m 0) (m 1) (m 2) := rfl

/-- **A complex linear map that preserves the real part of a complex volume form has the
determinant `1`.** -/
theorem IsRealVolumeForm.det_eq_one (h : IsRealVolumeForm ψ) (b : Basis (Fin 3) ℂ E)
    (h0 : ∃ u v w, ψ u v w ≠ 0) {f : E →ₗ[ℂ] E}
    (hf : ∀ u v w, ψ (f u) (f v) (f w) = ψ u v w) : LinearMap.det f = 1 := by
  have h1 : complexVolumeForm h ≠ 0 := by
    obtain ⟨u, v, w, h1⟩ := h0
    intro h2
    have h3 := congrArg Complex.re (congrArg (fun F : E [⋀^Fin 3]→ₗ[ℂ] ℂ => F ![u, v, w]) h2)
    rw [complexVolumeForm_apply] at h3
    simp [h1] at h3
  have h2 : complexVolumeForm h b ≠ 0 := fun h3 => h1 (by
    rw [(complexVolumeForm h).eq_smul_basis_det b, h3, zero_smul])
  have h3 : complexVolumeForm h (f ∘ b) = complexVolumeForm h b := by
    simp only [complexVolumeForm_apply, Function.comp_apply, ← map_smul, hf]
  have h4 : complexVolumeForm h (f ∘ b) = LinearMap.det f * complexVolumeForm h b := by
    conv_lhs => rw [(complexVolumeForm h).eq_smul_basis_det b]
    rw [smul_apply, b.det_comp, b.det_self, smul_eq_mul, mul_one, mul_comm]
  rw [h4] at h3
  exact mul_right_cancel₀ h2 (h3.trans (one_mul _).symm)

end form

/-! ### Unitary frames -/

section frame

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] {n : ℕ} {J : W →ₗ[ℝ] W}

/-- **Unitary frames.** A Euclidean space `W` of dimension `2n` with an orthogonal complex structure
`J` and vectors `f₁, …, fₙ` such that the `fᵢ` and `J fᵢ` are orthonormal is `ℂⁿ`. -/
theorem exists_unitary_frame [FiniteDimensional ℝ W] (hW : finrank ℝ W = 2 * n)
    (hJ : ∀ v, J (J v) = -v) (hJn : ∀ v, ‖J v‖ = ‖v‖) {f : Fin n → W} (hf : Orthonormal ℝ f)
    (hfJ : ∀ i j, ⟪f i, J (f j)⟫ = 0) :
    ∃ e : EuclideanSpace ℂ (Fin n) ≃ₗᵢ[ℝ] W, (∀ i, e (EuclideanSpace.single i 1) = f i) ∧
      ∀ v, e (I • v) = J (e v) := by
  let F : EuclideanSpace ℂ (Fin n) →ₗ[ℝ] W :=
    { toFun := fun v => ∑ i, ((v i).re • f i + (v i).im • J (f i))
      map_add' := fun u v => by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by simp only [PiLp.add_apply, add_re, add_im]; module
      map_smul' := fun c v => by
        rw [Finset.smul_sum]
        exact Finset.sum_congr rfl fun i _ => by simp [smul_smul] }
  have hF (v : EuclideanSpace ℂ (Fin n)) : F v = ∑ i, ((v i).re • f i + (v i).im • J (f i)) := rfl
  have h1 (i j) : ⟪f i, f j⟫ = if i = j then 1 else 0 := orthonormal_iff_ite.1 hf i j
  have h2 (i j) : ⟪J (f i), J (f j)⟫ = if i = j then 1 else 0 :=
    (LinearIsometry.inner_map_map ⟨J, hJn⟩ (f i) (f j)).trans (h1 i j)
  have h3 (i j) : ⟪J (f i), f j⟫ = 0 := by rw [real_inner_comm, hfJ]
  have hn (v) : ‖F v‖ = ‖v‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq, hF,
      EuclideanSpace.norm_sq_eq, sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [inner_sum, inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right, h1, h2, h3, hfJ, mul_zero, add_zero, zero_add, mul_ite, mul_one,
      Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [Complex.sq_norm, normSq_apply]
  have hd : finrank ℝ (EuclideanSpace ℂ (Fin n)) = finrank ℝ W := by
    rw [hW, ← finrank_mul_finrank ℝ ℂ (EuclideanSpace ℂ (Fin n)), finrank_euclideanSpace_fin,
      finrank_real_complex]
  refine ⟨LinearIsometry.toLinearIsometryEquiv ⟨F, hn⟩ hd, fun i => ?_, fun v => ?_⟩
  · change F _ = _
    rw [hF, Finset.sum_eq_single i (fun j _ hj => by simp [hj]) (by simp)]
    simp
  · change F _ = J (F v)
    rw [hF, hF, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [hJ, add_comm]

/-- A real linear map of `ℂⁿ` that commutes with `i`, as a complex linear map. -/
def complexLinearOfCommute (A : EuclideanSpace ℂ (Fin n) →ₗ[ℝ] EuclideanSpace ℂ (Fin n))
    (h : ∀ v, A (I • v) = I • A v) : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin n) where
  toFun := A
  map_add' := A.map_add
  map_smul' c v := by
    rw [RingHom.id_apply, smul_eq_add c v, smul_eq_add c (A v), map_add, map_smul, map_smul, h]

/-- A real linear isometry of `ℂ³` that commutes with `i` and preserves the real part of a complex
volume form is in `SU(3)`. -/
theorem exists_mem_specialUnitaryGroup
    {A : EuclideanSpace ℂ (Fin 3) →ₗ[ℝ] EuclideanSpace ℂ (Fin 3)} (hA : ∀ v, ‖A v‖ = ‖v‖)
    (hI : ∀ v, A (I • v) = I • A v) {ψ : EuclideanSpace ℂ (Fin 3) →ₗ[ℝ]
      EuclideanSpace ℂ (Fin 3) →ₗ[ℝ] EuclideanSpace ℂ (Fin 3) →ₗ[ℝ] ℝ} (h : IsRealVolumeForm ψ)
    (h0 : ∃ u v w, ψ u v w ≠ 0) (hψ : ∀ u v w, ψ (A u) (A v) (A w) = ψ u v w) :
    ∃ g ∈ Matrix.specialUnitaryGroup (Fin 3) ℂ, ∀ v, A v = WithLp.toLp 2 (g.mulVec v.ofLp) := by
  let b := EuclideanSpace.basisFun (Fin 3) ℂ
  let f := complexLinearOfCommute A hI
  let f' : EuclideanSpace ℂ (Fin 3) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin 3) :=
    LinearIsometry.toLinearIsometryEquiv ⟨f, hA⟩ rfl
  refine ⟨LinearMap.toMatrix b.toBasis b.toBasis f, Matrix.mem_specialUnitaryGroup_iff.2
    ⟨f'.toMatrix_mem_unitaryGroup b b, ?_⟩, fun v => ?_⟩
  · rw [LinearMap.det_toMatrix]
    exact h.det_eq_one b.toBasis h0 hψ
  · ext i
    exact (congrFun (LinearMap.toMatrix_mulVec_repr b.toBasis b.toBasis f v) i).symm

end frame

end
