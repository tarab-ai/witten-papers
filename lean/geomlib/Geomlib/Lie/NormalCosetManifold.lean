/-
Copyright (c) 2027 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Analysis.OrthonormalTrace
import Geomlib.Lie.NormalCoset
import Geomlib.Manifold.Riemannian.ImmersedStructure
import Geomlib.Metric.InnerDistanceLocal
import Mathlib.Analysis.InnerProductSpace.TensorProduct

/-!
# Normal homogeneous spaces as Riemannian manifolds

`B = G / H` is a normal homogeneous space, `𝔤 = F₁ × F₂` is the Lie algebra of `G`, and `F₂` is the
Lie algebra of `H`. The group acts on `𝔤 ⊗ 𝔤` by `Ad ⊗ Ad`, and `H` fixes the tensor `∑ fₐ ⊗ fₐ`,
where `fₐ` is an orthonormal basis of `F₂`. If the Casimir operator of `H` on `F₁` is a number
`k₁ > 0`, then the orbit map `g H ↦ r (Ad g ⊗ Ad g) ∑ fₐ ⊗ fₐ` with `r = c / √(2 k₁)` is an
isometric immersion of `B` in the Euclidean space `𝔤 ⊗ 𝔤`. This gives `B` the structure of a
Riemannian manifold, whose distance is the given distance of `B`.

## Main definitions

* `tensorBr br z`: the action of `z ∈ 𝔤` on `𝔤 ⊗ 𝔤`.
* `isotropyTensor F₁ F₂`: the tensor `∑ fₐ ⊗ fₐ`.
* `IsOrbitMap q Ad r F`: `F` is the orbit map with the factor `r`.

## Main statements

* `IsNormalCoset.exists_isOrbitMap`: the orbit map exists.
* `IsOrbitMap.apply_mul_exp`: `F (g exp(z) H) = r (Ad g ⊗ Ad g) exp(z) ∑ fₐ ⊗ fₐ`.
* `IsNormalCoset.norm_tensorBr_inl`: `|x w|² = 2 k₁ |x|²` for `x ∈ F₁` and `w = ∑ fₐ ⊗ fₐ`.
* `IsNormalCoset.contMDiff_mul_exp`: the maps `z ↦ g exp(z) H` are smooth.
* `IsNormalCoset.isRiemannianManifold`: the Riemannian distance is the distance of `B`.
* `IsNormalCoset.exists_isIsometricImmersion`: all this together.
-/

open Set Filter Module Bundle Manifold NormedSpace TensorProduct
open scoped Manifold Topology ContDiff NNReal

noncomputable section

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A]
  {F₁ F₂ : Type*} [NormedAddCommGroup F₁] [InnerProductSpace ℝ F₁] [FiniteDimensional ℝ F₁]
  [NormedAddCommGroup F₂] [InnerProductSpace ℝ F₂] [FiniteDimensional ℝ F₂]
  {G H : Submonoid A} {ι : WithLp 2 (F₁ × F₂) →ₗᵢ[ℝ] A}
  {B : Type*} [MetricSpace B] {c : ℝ≥0} {q : G → B}

/-! ### The action on tensors -/

namespace TensorProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The product rule for `t ↦ f t ⊗ g t`, where `f t` and `g t` are linear maps. -/
theorem hasDerivAt_mapL {f g : ℝ → E →L[ℝ] E} {f' g' : E →L[ℝ] E} {t : ℝ}
    (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun t => mapL (f t) (g t)) (mapL f' (g t) + mapL (f t) g') t := by
  let R : (E →L[ℝ] E) →L[ℝ] (E ⊗[ℝ] E →L[ℝ] E ⊗[ℝ] E) :=
    LinearMap.mkContinuous ⟨⟨fun a => a.rTensor E, fun a b => by simp⟩, fun r a => by simp⟩ 1
      fun a => by rw [one_mul]; exact ContinuousLinearMap.norm_rTensor_le (G := E) a
  let L : (E →L[ℝ] E) →L[ℝ] (E ⊗[ℝ] E →L[ℝ] E ⊗[ℝ] E) :=
    LinearMap.mkContinuous ⟨⟨fun a => a.lTensor E, fun a b => by simp⟩, fun r a => by simp⟩ 1
      fun a => by rw [one_mul]; exact ContinuousLinearMap.norm_lTensor_le (G := E) a
  have h1 := (R.hasFDerivAt.comp_hasDerivAt t hf).clm_comp (L.hasFDerivAt.comp_hasDerivAt t hg)
  refine (h1.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun s => ?_)
  · change (f'.rTensor E).comp ((g t).lTensor E) + ((f t).rTensor E).comp (g'.lTensor E) = _
    simp
  · change _ = ((f s).rTensor E).comp ((g s).lTensor E)
    simp

end TensorProduct

/-! ### The orbit map -/

/-- The action of the Lie algebra on the tensors: `z (x ⊗ y) = [z, x] ⊗ y + x ⊗ [z, y]`. -/
def tensorBr (br : WithLp 2 (F₁ × F₂) →ₗ[ℝ] WithLp 2 (F₁ × F₂) →ₗ[ℝ] WithLp 2 (F₁ × F₂))
    (z : WithLp 2 (F₁ × F₂)) : WithLp 2 (F₁ × F₂) ⊗[ℝ] WithLp 2 (F₁ × F₂) →L[ℝ]
      WithLp 2 (F₁ × F₂) ⊗[ℝ] WithLp 2 (F₁ × F₂) :=
  LinearMap.toContinuousLinearMap
    (TensorProduct.map (br z) LinearMap.id + TensorProduct.map LinearMap.id (br z))

/-- The value of `tensorBr` on a product. -/
theorem tensorBr_tmul (br : WithLp 2 (F₁ × F₂) →ₗ[ℝ] WithLp 2 (F₁ × F₂) →ₗ[ℝ] WithLp 2 (F₁ × F₂))
    (z x y : WithLp 2 (F₁ × F₂)) :
    tensorBr br z (x ⊗ₜ[ℝ] y) = br z x ⊗ₜ[ℝ] y + x ⊗ₜ[ℝ] br z y := rfl

/-- `tensorBr` is additive in the element of the Lie algebra. -/
theorem tensorBr_add (br : WithLp 2 (F₁ × F₂) →ₗ[ℝ] WithLp 2 (F₁ × F₂) →ₗ[ℝ] WithLp 2 (F₁ × F₂))
    (z z' : WithLp 2 (F₁ × F₂)) : tensorBr br (z + z') = tensorBr br z + tensorBr br z' := by
  refine ContinuousLinearMap.coe_injective (TensorProduct.ext' fun x y => ?_)
  change tensorBr br (z + z') (x ⊗ₜ[ℝ] y) = tensorBr br z (x ⊗ₜ[ℝ] y) + tensorBr br z' (x ⊗ₜ[ℝ] y)
  simp only [tensorBr_tmul, map_add, LinearMap.add_apply, TensorProduct.add_tmul,
    TensorProduct.tmul_add]
  abel

/-- `tensorBr` is homogeneous in the element of the Lie algebra. -/
theorem tensorBr_smul (br : WithLp 2 (F₁ × F₂) →ₗ[ℝ] WithLp 2 (F₁ × F₂) →ₗ[ℝ] WithLp 2 (F₁ × F₂))
    (r : ℝ) (z : WithLp 2 (F₁ × F₂)) : tensorBr br (r • z) = r • tensorBr br z := by
  refine ContinuousLinearMap.coe_injective (TensorProduct.ext' fun x y => ?_)
  change tensorBr br (r • z) (x ⊗ₜ[ℝ] y) = r • tensorBr br z (x ⊗ₜ[ℝ] y)
  simp only [tensorBr_tmul, map_smul, LinearMap.smul_apply, smul_add, TensorProduct.smul_tmul',
    TensorProduct.tmul_smul]

variable (F₁ F₂) in
/-- The element `∑ fₐ ⊗ fₐ` for an orthonormal basis `fₐ` of `F₂`: the orthogonal projection onto
`F₂` as a tensor. -/
def isotropyTensor : WithLp 2 (F₁ × F₂) ⊗[ℝ] WithLp 2 (F₁ × F₂) :=
  ∑ a, l2Inr F₁ F₂ (stdOrthonormalBasis ℝ F₂ a) ⊗ₜ[ℝ] l2Inr F₁ F₂ (stdOrthonormalBasis ℝ F₂ a)

omit [FiniteDimensional ℝ F₁] in
/-- The element does not depend on the orthonormal basis. -/
theorem isotropyTensor_eq {κ : Type*} [Fintype κ] (f : OrthonormalBasis κ ℝ F₂) :
    isotropyTensor F₁ F₂ = ∑ a, l2Inr F₁ F₂ (f a) ⊗ₜ[ℝ] l2Inr F₁ F₂ (f a) :=
  (stdOrthonormalBasis ℝ F₂).sum_apply_apply_eq f
    ((TensorProduct.mk ℝ (WithLp 2 (F₁ × F₂)) (WithLp 2 (F₁ × F₂))).compl₁₂
      (l2Inr F₁ F₂).toLinearMap (l2Inr F₁ F₂).toLinearMap)

/-- `F : B → 𝔤 ⊗ 𝔤` is the orbit map `g H ↦ r · (Ad g ⊗ Ad g) ∑ fₐ ⊗ fₐ`. -/
def IsOrbitMap (q : G → B) (Ad : G → WithLp 2 (F₁ × F₂) →ₗᵢ[ℝ] WithLp 2 (F₁ × F₂)) (r : ℝ)
    (F : B → WithLp 2 (F₁ × F₂) ⊗[ℝ] WithLp 2 (F₁ × F₂)) : Prop :=
  ∀ g, F (q g) = r • TensorProduct.mapIsometry (Ad g) (Ad g) (isotropyTensor F₁ F₂)

namespace IsNormalCoset

variable {hG : IsExpChart G ι} {hHG : H ≤ G}
  {Ad : G → WithLp 2 (F₁ × F₂) →ₗᵢ[ℝ] WithLp 2 (F₁ × F₂)}
  {br : WithLp 2 (F₁ × F₂) →ₗ[ℝ] WithLp 2 (F₁ × F₂) →ₗ[ℝ] WithLp 2 (F₁ × F₂)}

omit [FiniteDimensional ℝ A] [FiniteDimensional ℝ F₁] [FiniteDimensional ℝ F₂] in
/-- `Ad (g g') ⊗ Ad (g g') = (Ad g ⊗ Ad g) (Ad g' ⊗ Ad g')`. -/
theorem mapIsometry_mul (h : IsNormalCoset hG hHG c q Ad br) (g g' : G)
    (w : WithLp 2 (F₁ × F₂) ⊗[ℝ] WithLp 2 (F₁ × F₂)) :
    mapIsometry (Ad (g * g')) (Ad (g * g')) w =
      mapIsometry (Ad g) (Ad g) (mapIsometry (Ad g') (Ad g') w) := by
  have h1 : Ad (g * g') = (Ad g).comp (Ad g') :=
    LinearIsometry.ext (h.isAdjoint.ad_mul_apply h.isIsometricGroup g g')
  rw [h1]
  simp only [mapIsometry_apply, TensorProduct.map_map]
  rfl

omit [FiniteDimensional ℝ A] [FiniteDimensional ℝ F₁] in
/-- The elements of `H` fix the tensor. -/
theorem mapIsometry_isotropyTensor (h : IsNormalCoset hG hHG c q Ad br) {g : G} (hg : (g : A) ∈ H) :
    mapIsometry (Ad g) (Ad g) (isotropyTensor F₁ F₂) = isotropyTensor F₁ F₂ := by
  have h1 : ∀ y, Ad g (l2Inr F₁ F₂ y) = l2Inr F₁ F₂ (Ad g (l2Inr F₁ F₂ y)).snd := fun y =>
    eq_l2Inr_of_fst_eq_zero (h.ad_inr ⟨g, hg⟩ y)
  let σ : F₂ →ₗᵢ[ℝ] F₂ :=
    { toLinearMap := (WithLp.sndL 2 ℝ F₁ F₂).toLinearMap ∘ₗ (Ad g).toLinearMap ∘ₗ
        (l2Inr F₁ F₂).toLinearMap
      norm_map' := fun y => by
        change ‖(Ad g (l2Inr F₁ F₂ y)).snd‖ = ‖y‖
        rw [← (l2Inr F₁ F₂).norm_map, ← h1, LinearIsometry.norm_map, LinearIsometry.norm_map] }
  conv_rhs => rw [isotropyTensor_eq
    ((stdOrthonormalBasis ℝ F₂).map (σ.toLinearIsometryEquiv rfl))]
  rw [isotropyTensor, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  change Ad g _ ⊗ₜ[ℝ] Ad g _ = _
  rw [h1]
  rfl

omit [FiniteDimensional ℝ F₁] in
/-- The orbit map exists: its value depends only on the coset. -/
theorem exists_isOrbitMap (h : IsNormalCoset hG hHG c q Ad br) (r : ℝ) :
    ∃ F, IsOrbitMap q Ad r F := by
  refine ⟨fun b => r • mapIsometry (Ad (Function.surjInv h.surjective b))
    (Ad (Function.surjInv h.surjective b)) (isotropyTensor F₁ F₂), fun g => ?_⟩
  obtain ⟨k, hk, hk1⟩ := (h.isCosetMap.eq_iff g (Function.surjInv h.surjective (q g))).1
    (Function.surjInv_eq h.surjective (q g)).symm
  have h1 : Function.surjInv h.surjective (q g) = g * ⟨k, hHG hk⟩ := Subtype.ext hk1
  change r • mapIsometry _ _ _ = _
  rw [h1, h.mapIsometry_mul, h.mapIsometry_isotropyTensor hk]

/-- The tensor product of `Ad (exp z)` with itself is the exponential of `tensorBr br z`. -/
theorem mapIsometry_map (h : IsNormalCoset hG hHG c q Ad br) (z : WithLp 2 (F₁ × F₂)) :
    (mapIsometry (Ad (hG.map z)) (Ad (hG.map z))).toContinuousLinearMap = exp (tensorBr br z) := by
  have h1 := eq_exp_smul_of_hasDerivAt
    (f := fun t : ℝ =>
      (mapIsometry (Ad (hG.map (t • z))) (Ad (hG.map (t • z)))).toContinuousLinearMap)
    (D := tensorBr br z) ?_ (fun s t => ?_) ?_ 1
  · simpa using h1
  · have h2 : Ad 1 = LinearIsometry.id := LinearIsometry.ext h.isAdjoint.ad_one
    ext w
    change mapIsometry (Ad (hG.map ((0 : ℝ) • z))) (Ad (hG.map ((0 : ℝ) • z))) w = w
    rw [zero_smul, hG.map_zero, h2, mapIsometry_id_id]
    rfl
  · ext w
    change mapIsometry (Ad (hG.map ((s + t) • z))) (Ad (hG.map ((s + t) • z))) w = _
    rw [hG.map_add_smul, h.mapIsometry_mul]
    rfl
  · have h2 := h.isAdjoint.hasDerivAt_ad hG z
    have h3 : (Ad (hG.map ((0 : ℝ) • z))).toContinuousLinearMap = ContinuousLinearMap.id ℝ _ := by
      ext w
      change Ad (hG.map ((0 : ℝ) • z)) w = w
      rw [zero_smul, hG.map_zero, h.isAdjoint.ad_one]
    simp only [toContinuousLinearMap_mapIsometry]
    refine (hasDerivAt_mapL h2 h2).congr_deriv ?_
    rw [h3]
    refine ContinuousLinearMap.coe_injective (TensorProduct.ext' fun x y => ?_)
    rfl

/-- `F (g exp z) = (Ad g ⊗ Ad g) exp(z) w`. -/
theorem _root_.IsOrbitMap.apply_mul_exp (h : IsNormalCoset hG hHG c q Ad br) {r : ℝ}
    {F : B → WithLp 2 (F₁ × F₂) ⊗[ℝ] WithLp 2 (F₁ × F₂)} (hF : IsOrbitMap q Ad r F) (g : G)
    (z : WithLp 2 (F₁ × F₂)) : F (q (g * hG.map z)) =
      r • TensorProduct.mapIsometry (Ad g) (Ad g) (exp (tensorBr br z) (isotropyTensor F₁ F₂)) := by
  rw [hF, h.mapIsometry_mul, ← h.mapIsometry_map]
  rfl

/-- The derivative at `0` of the action of `exp (t z)` on a tensor. -/
theorem hasDerivAt_exp_tensorBr (z : WithLp 2 (F₁ × F₂))
    (w : WithLp 2 (F₁ × F₂) ⊗[ℝ] WithLp 2 (F₁ × F₂)) :
    HasDerivAt (fun t : ℝ => exp (t • tensorBr br z) w) (tensorBr br z w) 0 := by
  have h1 := hasDerivAt_exp_smul_const (tensorBr br z) (0 : ℝ)
  simp only [zero_smul, exp_zero, one_mul] at h1
  exact (ContinuousLinearMap.apply ℝ _ w).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h1

/-- The Lie algebra of `H` annihilates the tensor. -/
theorem tensorBr_inr (h : IsNormalCoset hG hHG c q Ad br) (y : F₂) :
    tensorBr br (l2Inr F₁ F₂ y) (isotropyTensor F₁ F₂) = 0 := by
  refine (hasDerivAt_exp_tensorBr _ _).unique ((hasDerivAt_const (0 : ℝ)
    (isotropyTensor F₁ F₂)).congr_of_eventuallyEq (.of_forall fun t => ?_))
  change exp (t • tensorBr br (l2Inr F₁ F₂ y)) (isotropyTensor F₁ F₂) = isotropyTensor F₁ F₂
  rw [← tensorBr_smul, ← h.mapIsometry_map, ← map_smul (l2Inr F₁ F₂)]
  exact h.mapIsometry_isotropyTensor (h.isExpChart'.exp_mem (t • y))

/-- The action of `F₁` on the base point multiplies the norms by `√(2 k₁)`. -/
theorem norm_tensorBr_inl (h : IsNormalCoset hG hHG c q Ad br) {k₁ : ℝ}
    (hk : ∀ x : F₁, ∑ a, ‖br (l2Inr F₁ F₂ (stdOrthonormalBasis ℝ F₂ a)) (l2Inl F₁ F₂ x)‖ ^ 2 =
      k₁ * ‖x‖ ^ 2) (x : F₁) :
    ‖tensorBr br (l2Inl F₁ F₂ x) (isotropyTensor F₁ F₂)‖ ^ 2 = 2 * k₁ * ‖x‖ ^ 2 := by
  classical
  set f := stdOrthonormalBasis ℝ F₂
  have h1 : ∀ a, ∃ u : F₁, br (l2Inl F₁ F₂ x) (l2Inr F₁ F₂ (f a)) = l2Inl F₁ F₂ u ∧
      ‖u‖ = ‖br (l2Inr F₁ F₂ (f a)) (l2Inl F₁ F₂ x)‖ := fun a => by
    have h2 := eq_l2Inl_of_snd_eq_zero (h.br_inr_inl (f a) x)
    refine ⟨-(br (l2Inr F₁ F₂ (f a)) (l2Inl F₁ F₂ x)).fst, ?_, ?_⟩
    · rw [map_neg, ← h2, ← h.isAdjoint.br_swap]
    · rw [norm_neg, ← (l2Inl F₁ F₂).norm_map, ← h2]
  choose u hu hu1 using h1
  have h3 : tensorBr br (l2Inl F₁ F₂ x) (isotropyTensor F₁ F₂) =
      ∑ a, (l2Inl F₁ F₂ (u a) ⊗ₜ[ℝ] l2Inr F₁ F₂ (f a) +
        l2Inr F₁ F₂ (f a) ⊗ₜ[ℝ] l2Inl F₁ F₂ (u a)) := by
    rw [isotropyTensor, map_sum]
    exact Finset.sum_congr rfl fun a _ => by rw [tensorBr_tmul, hu]
  have h4 : ∀ a b, (inner ℝ (f a) (f b) : ℝ) = if a = b then 1 else 0 :=
    orthonormal_iff_ite.1 f.orthonormal
  rw [← real_inner_self_eq_norm_sq, h3]
  simp only [sum_inner, inner_sum, inner_add_left, inner_add_right, inner_tmul, inner_l2Inl_left,
    inner_l2Inr_left, l2Inl_fst, l2Inl_snd, l2Inr_fst, l2Inr_snd, inner_zero_right, h4]
  simp only [mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul, add_zero, zero_add,
    Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    real_inner_self_eq_norm_sq, hu1, hk]
  ring

/-! ### The orbit map in the exponential charts -/

/-- The derivative of the orbit map along `t ↦ a exp (t z) H`. -/
theorem _root_.IsOrbitMap.hasDerivAt (h : IsNormalCoset hG hHG c q Ad br) {r : ℝ}
    {F : B → WithLp 2 (F₁ × F₂) ⊗[ℝ] WithLp 2 (F₁ × F₂)} (hF : IsOrbitMap q Ad r F) (a : G)
    (z : WithLp 2 (F₁ × F₂)) (t : ℝ) :
    HasDerivAt (fun t : ℝ => F (q (a * hG.map (t • z))))
      (r • mapIsometry (Ad (a * hG.map (t • z))) (Ad (a * hG.map (t • z)))
        (tensorBr br z (isotropyTensor F₁ F₂))) t := by
  have h1 := (ContinuousLinearMap.apply ℝ _ (isotropyTensor F₁ F₂)).hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_exp_smul_const (tensorBr br z) t)
  have h2 := ((mapIsometry (Ad a) (Ad a)).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
    h1).const_smul r
  refine (h2.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun s => ?_)
  · rw [h.mapIsometry_mul]
    have h3 := congrArg (fun L => L (tensorBr br z (isotropyTensor F₁ F₂)))
      (h.mapIsometry_map (t • z))
    rw [tensorBr_smul] at h3
    exact congrArg (fun w => r • mapIsometry (Ad a) (Ad a) w) h3.symm
  · refine (hF.apply_mul_exp h a (s • z)).trans ?_
    rw [tensorBr_smul]
    rfl

/-- The speed of the curve `t ↦ a exp (t z) H`, measured by the orbit map, is `c |z₁|`, where `z₁`
is the component of `z` in `F₁`. -/
theorem norm_smul_mapIsometry (h : IsNormalCoset hG hHG c q Ad br) {k₁ : ℝ} (hk₁ : 0 < k₁)
    (hk : ∀ x : F₁, ∑ a, ‖br (l2Inr F₁ F₂ (stdOrthonormalBasis ℝ F₂ a)) (l2Inl F₁ F₂ x)‖ ^ 2 =
      k₁ * ‖x‖ ^ 2) (a : G) (z : WithLp 2 (F₁ × F₂)) :
    ‖(c / √(2 * k₁)) • mapIsometry (Ad a) (Ad a) (tensorBr br z (isotropyTensor F₁ F₂))‖ =
      c * ‖z.fst‖ := by
  have h1 : tensorBr br z (isotropyTensor F₁ F₂) =
      tensorBr br (l2Inl F₁ F₂ z.fst) (isotropyTensor F₁ F₂) := by
    conv_lhs => rw [← l2Inl_add_l2Inr z, tensorBr_add, add_apply,
      h.tensorBr_inr, add_zero]
  have h2 : ‖tensorBr br z (isotropyTensor F₁ F₂)‖ = √(2 * k₁) * ‖z.fst‖ := by
    rw [h1, ← Real.sqrt_sq (norm_nonneg (tensorBr br (l2Inl F₁ F₂ z.fst) (isotropyTensor F₁ F₂))),
      h.norm_tensorBr_inl hk, Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg _)]
  have h3 : √(2 * k₁) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  rw [norm_smul, LinearIsometry.norm_map, h2, Real.norm_of_nonneg (by positivity)]
  field_simp

/-- The orbit map is smooth in the coordinates `z ↦ a exp(z) H`. -/
theorem _root_.IsOrbitMap.contDiff (h : IsNormalCoset hG hHG c q Ad br) {r : ℝ}
    {F : B → WithLp 2 (F₁ × F₂) ⊗[ℝ] WithLp 2 (F₁ × F₂)} (hF : IsOrbitMap q Ad r F) (a : G) :
    ContDiff ℝ ∞ fun z => F (q (a * hG.map z)) := by
  let T : WithLp 2 (F₁ × F₂) →L[ℝ] (WithLp 2 (F₁ × F₂) ⊗[ℝ] WithLp 2 (F₁ × F₂) →L[ℝ]
      WithLp 2 (F₁ × F₂) ⊗[ℝ] WithLp 2 (F₁ × F₂)) :=
    LinearMap.toContinuousLinearMap ⟨⟨tensorBr br, tensorBr_add br⟩, tensorBr_smul br⟩
  have h1 : ContDiff ℝ ∞ (exp : (WithLp 2 (F₁ × F₂) ⊗[ℝ] WithLp 2 (F₁ × F₂) →L[ℝ]
      WithLp 2 (F₁ × F₂) ⊗[ℝ] WithLp 2 (F₁ × F₂)) → _) :=
    contDiff_iff_contDiffAt.2 fun x => (exp_analytic (𝕂 := ℝ) x).contDiffAt
  have h2 := (((mapIsometry (Ad a) (Ad a)).toContinuousLinearMap.contDiff (n := ∞)).comp
    ((ContinuousLinearMap.apply ℝ _ (isotropyTensor F₁ F₂)).contDiff.comp
      (h1.comp T.contDiff))).const_smul r
  exact (funext (hF.apply_mul_exp h a) : (fun z => F (q (a * hG.map z))) = _) ▸ h2

/-- The derivative of the orbit map in the coordinates `x ↦ a exp(x) H`, `x ∈ F₁`, multiplies the
norms by `c` at `0`. -/
theorem _root_.IsOrbitMap.norm_fderiv (h : IsNormalCoset hG hHG c q Ad br) {k₁ : ℝ} (hk₁ : 0 < k₁)
    (hk : ∀ x : F₁, ∑ a, ‖br (l2Inr F₁ F₂ (stdOrthonormalBasis ℝ F₂ a)) (l2Inl F₁ F₂ x)‖ ^ 2 =
      k₁ * ‖x‖ ^ 2) {F : B → WithLp 2 (F₁ × F₂) ⊗[ℝ] WithLp 2 (F₁ × F₂)}
    (hF : IsOrbitMap q Ad (c / √(2 * k₁)) F) (a : G) (x : F₁) :
    ‖fderiv ℝ (fun x => F (q (a * hG.map (l2Inl F₁ F₂ x)))) 0 x‖ = c * ‖x‖ := by
  have h1 : ContDiff ℝ ∞ fun x => F (q (a * hG.map (l2Inl F₁ F₂ x))) :=
    (hF.contDiff h a).comp (l2Inl F₁ F₂).toContinuousLinearMap.contDiff
  have h2 : HasDerivAt (fun t : ℝ => t • x) x 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const x
  have h3 := (h1.differentiable (by simp) ((0 : ℝ) • x)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h2
  have h4 := hF.hasDerivAt h a (l2Inl F₁ F₂ x) 0
  have h5 := h3.unique (h4.congr_of_eventuallyEq (.of_forall fun t => by
    change F (q (a * hG.map (l2Inl F₁ F₂ (t • x)))) = _
    rw [map_smul]))
  rw [zero_smul] at h5
  rw [h5, h.norm_smul_mapIsometry hk₁ hk, l2Inl_fst]

/-! ### The charts -/

/-- The points near `q a` have the form `a exp(x) H` with a small `x ∈ F₁`, uniformly in `a`. -/
theorem exists_eq_map (h : IsNormalCoset hG hHG c q Ad br) {r : ℝ} (hr : 0 < r) :
    ∃ δ > 0, ∀ (a : G) (y : B), dist y (q a) < δ →
      ∃ x ∈ Metric.ball (0 : F₁) r, y = q (a * hG.map (l2Inl F₁ F₂ x)) := by
  obtain ⟨δ, hδ, h1⟩ := h.isCosetMap.exists_eq_mul h.isIsometricGroup h.isIsometricGroup' hG
    h.isExpChart' hHG hr
  refine ⟨δ, hδ, fun a y hy => ?_⟩
  obtain ⟨b, rfl⟩ := h.surjective y
  obtain ⟨x, hx, k, hk, h2⟩ := h1 a b hy
  exact ⟨x, hx, ((h.isCosetMap.eq_iff _ _).2 ⟨k, hk, h2⟩).symm⟩

/-- The map `x ↦ a exp(x) H` is the inverse of a chart near `a H`. -/
theorem exists_chart (h : IsNormalCoset hG hHG c q Ad br) (a : G) {r : ℝ} (hr : 0 < r) :
    ∃ e : OpenPartialHomeomorph B F₁, q a ∈ e.source ∧ e.target ⊆ Metric.ball 0 r ∧
      ⇑e.symm = fun x => q (a * hG.map (l2Inl F₁ F₂ x)) := by
  have hc : 0 < (c : ℝ) := h.pos
  obtain ⟨s, hs, h1⟩ := h.isCosetMap.similar 2 one_lt_two
  obtain ⟨δ, hδ, h2⟩ := h.exists_eq_map (lt_min hr hs)
  have h3 : ∀ x ∈ Metric.ball (0 : F₁) (min r s), ∀ y ∈ Metric.ball (0 : F₁) (min r s),
      dist x y ≤ (2 * (c + c⁻¹) : ℝ≥0) * dist (q (a * hG.map (l2Inl F₁ F₂ x)))
          (q (a * hG.map (l2Inl F₁ F₂ y))) ∧
        dist (q (a * hG.map (l2Inl F₁ F₂ x))) (q (a * hG.map (l2Inl F₁ F₂ y))) ≤
          (2 * (c + c⁻¹) : ℝ≥0) * dist x y := fun x hx y hy => by
    obtain ⟨h4, h5⟩ := h1 x (Metric.ball_subset_ball (min_le_right _ _) hx) y
      (Metric.ball_subset_ball (min_le_right _ _) hy)
    rw [h.isCosetMap.dist_mul, dist_eq_norm x y]
    push_cast
    have h6 := norm_nonneg (x - y)
    have h7 := dist_nonneg (x := q (hG.map (l2Inl F₁ F₂ x))) (y := q (hG.map (l2Inl F₁ F₂ y)))
    have h8 : 0 < (c : ℝ)⁻¹ := inv_pos.2 hc
    constructor
    · calc ‖x - y‖ = (c : ℝ)⁻¹ * (c * ‖x - y‖) := by rw [inv_mul_cancel_left₀ hc.ne']
        _ ≤ (c : ℝ)⁻¹ * (2 * dist (q (hG.map (l2Inl F₁ F₂ x))) (q (hG.map (l2Inl F₁ F₂ y)))) := by
            gcongr
        _ ≤ _ := by nlinarith [mul_nonneg hc.le h7]
    · nlinarith [mul_nonneg h8.le h6]
  obtain ⟨e, he1, he2, he3, -⟩ := exists_openPartialHomeomorph_of_bilipschitz Metric.isOpen_ball
    (Metric.isOpen_ball (x := q a) (ε := δ)) (fun y hy => by
      obtain ⟨x, hx, hxy⟩ := h2 a y hy
      exact ⟨x, hx, hxy.symm⟩) h3
  refine ⟨e, ?_, ?_, he3⟩
  · rw [he1]
    exact Metric.mem_ball_self hδ
  · rw [he2]
    exact inter_subset_left.trans (Metric.ball_subset_ball (min_le_left _ _))

/-- The orbit map is an immersion in suitable charts. -/
theorem exists_chart_immersion (h : IsNormalCoset hG hHG c q Ad br) {n : ℕ}
    (hn : finrank ℝ F₁ = n) {k₁ : ℝ} (hk₁ : 0 < k₁)
    (hk : ∀ x : F₁, ∑ a, ‖br (l2Inr F₁ F₂ (stdOrthonormalBasis ℝ F₂ a)) (l2Inl F₁ F₂ x)‖ ^ 2 =
      k₁ * ‖x‖ ^ 2) {F : B → WithLp 2 (F₁ × F₂) ⊗[ℝ] WithLp 2 (F₁ × F₂)}
    (hF : IsOrbitMap q Ad (c / √(2 * k₁)) F) (b : B) :
    ∃ e : OpenPartialHomeomorph B (EuclideanSpace ℝ (Fin n)), b ∈ e.source ∧
      ∀ y ∈ e.target, ContDiffAt ℝ ∞ (F ∘ e.symm) y ∧
        Function.Injective (fderiv ℝ (F ∘ e.symm) y) := by
  obtain ⟨a, rfl⟩ := h.surjective b
  have hc : 0 < (c : ℝ) := h.pos
  set Φ : F₁ → WithLp 2 (F₁ × F₂) ⊗[ℝ] WithLp 2 (F₁ × F₂) :=
    fun x => F (q (a * hG.map (l2Inl F₁ F₂ x))) with hΦ
  have h1 : ContDiff ℝ ∞ Φ :=
    (hF.contDiff h a).comp (l2Inl F₁ F₂).toContinuousLinearMap.contDiff
  have h2 : ∀ᶠ x in 𝓝 (0 : F₁), Function.Injective (fderiv ℝ Φ x) := by
    refine (h1.continuous_fderiv (by simp)).continuousAt.eventually
      (ContinuousLinearMap.isOpen_injective.mem_nhds ?_)
    refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
    have h3 := hF.norm_fderiv h hk₁ hk a x
    rw [← hΦ, hx, norm_zero, eq_comm, mul_eq_zero] at h3
    exact norm_eq_zero.1 (h3.resolve_left hc.ne')
  obtain ⟨r, hr, h3⟩ := Metric.eventually_nhds_iff_ball.1 h2
  obtain ⟨e, he1, he2, he3⟩ := h.exists_chart a hr
  let U : F₁ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
    ((stdOrthonormalBasis ℝ F₁).reindex (finCongr hn)).repr
  refine ⟨e.trans U.toHomeomorph.toOpenPartialHomeomorph, by simpa using he1, fun y hy => ?_⟩
  have hy1 : U.symm y ∈ Metric.ball (0 : F₁) r := he2 (by simpa using hy)
  have h4 : F ∘ (e.trans U.toHomeomorph.toOpenPartialHomeomorph).symm = Φ ∘ U.symm := by
    funext z
    change F (e.symm (U.symm z)) = _
    rw [he3]
    rfl
  rw [h4]
  refine ⟨(h1.comp U.symm.toContinuousLinearEquiv.contDiff).contDiffAt, ?_⟩
  have h5 := ((h1.differentiable (by simp) (U.symm y)).hasFDerivAt.comp y
    U.symm.toContinuousLinearEquiv.hasFDerivAt).fderiv
  refine (congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] _ => Function.Injective L) h5).mpr ?_
  exact (h3 _ hy1).comp U.symm.injective

/-! ### The distance -/

section distance

variable {n : ℕ} [ChartedSpace (EuclideanSpace ℝ (Fin n)) B] [IsManifold (𝓡 n) ∞ B]
  [RiemannianBundle fun x : B => TangentSpace (𝓡 n) x]
  [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    fun x : B => TangentSpace (𝓡 n) x]
  {k₁ : ℝ} {F : B → WithLp 2 (F₁ × F₂) ⊗[ℝ] WithLp 2 (F₁ × F₂)}

omit [IsManifold (𝓡 n) ∞ B] [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
  fun x : B => TangentSpace (𝓡 n) x] in
/-- The maps `z ↦ a exp(z) H` are smooth. -/
theorem contMDiff_mul_exp (h : IsNormalCoset hG hHG c q Ad br) {r : ℝ}
    (hF : IsIsometricImmersion (𝓡 n) F) (hq : IsOrbitMap q Ad r F) (a : G) :
    ContMDiff 𝓘(ℝ, WithLp 2 (F₁ × F₂)) (𝓡 n) ∞ fun z => q (a * hG.map z) := fun z => by
  refine hF.contMDiffAt_of_comp (Continuous.continuousAt ?_)
    (hq.contDiff h a).contMDiff.contMDiffAt
  refine (h.isCosetMap.continuous h.isIsometricGroup hG h.isExpChart' hHG).comp ?_
  exact (continuous_const.mul (continuous_exp_comp ι)).subtype_mk _

omit [IsManifold (𝓡 n) ∞ B] [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
  fun x : B => TangentSpace (𝓡 n) x] in
/-- The Riemannian distance of `a H` and `a exp(z) H` is at most `c |z|`. -/
theorem riemannianEDist_le (h : IsNormalCoset hG hHG c q Ad br) (hk₁ : 0 < k₁)
    (hk : ∀ x : F₁, ∑ a, ‖br (l2Inr F₁ F₂ (stdOrthonormalBasis ℝ F₂ a)) (l2Inl F₁ F₂ x)‖ ^ 2 =
      k₁ * ‖x‖ ^ 2) (hF : IsIsometricImmersion (𝓡 n) F)
    (hq : IsOrbitMap q Ad (c / √(2 * k₁)) F) (a : G) (z : WithLp 2 (F₁ × F₂)) :
    riemannianEDist (𝓡 n) (q a) (q (a * hG.map z)) ≤ ENNReal.ofReal (c * ‖z‖) := by
  set γ : ℝ → B := fun t => q (a * hG.map (t • z)) with hγ
  have h1 : ContMDiff 𝓘(ℝ, ℝ) (𝓡 n) ∞ γ := (h.contMDiff_mul_exp hF hq a).comp
    (contDiff_id.smul contDiff_const : ContDiff ℝ ∞ fun t : ℝ => t • z).contMDiff
  have h2 : ∀ t : ℝ, ‖mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ t 1‖ ≤ c * ‖z‖ := fun t => by
    have h3 : HasFDerivAt (fun r => F (γ r))
        ((mvfderiv (𝓡 n) F (γ t)).comp (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ t) : ℝ →L[ℝ] _) t :=
      (((hF.contMDiff (γ t)).mdifferentiableAt (by simp)).hasMFDerivAt.comp t
        ((h1 t).mdifferentiableAt (by simp)).hasMFDerivAt).hasFDerivAt
    have h4 := h3.hasDerivAt.unique (hq.hasDerivAt h a z t)
    have h5 : ‖mvfderiv (𝓡 n) F (γ t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ t 1)‖ = c * ‖z.fst‖ :=
      (congrArg norm h4).trans (h.norm_smul_mapIsometry hk₁ hk _ z)
    have h6 := hF.inner_eq (γ t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ t 1) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ t 1)
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h6
    rw [← (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h6, h5]
    gcongr
    exact WithLp.norm_fst_le _ z
  refine (riemannianEDist_le_pathELength (γ := γ) (a := 0) (b := 1)
    (h1.of_le (by exact_mod_cast le_top)).contMDiffOn ?_ ?_ zero_le_one).trans ?_
  · rw [hγ]
    simp only [zero_smul, hG.map_zero, mul_one]
  · rw [hγ]
    simp only [one_smul]
  rw [pathELength_eq_lintegral_mfderiv_Icc]
  calc ∫⁻ t in Icc (0 : ℝ) 1, ‖mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ t 1‖ₑ
      ≤ ∫⁻ _ in Icc (0 : ℝ) 1, ENNReal.ofReal (c * ‖z‖) := by
        refine MeasureTheory.lintegral_mono fun t => ?_
        rw [← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal (h2 t)
    _ = _ := by simp

/-- **The Riemannian distance is the distance of `B`.** -/
theorem isRiemannianManifold (h : IsNormalCoset hG hHG c q Ad br) (hk₁ : 0 < k₁)
    (hk : ∀ x : F₁, ∑ a, ‖br (l2Inr F₁ F₂ (stdOrthonormalBasis ℝ F₂ a)) (l2Inl F₁ F₂ x)‖ ^ 2 =
      k₁ * ‖x‖ ^ 2) (hF : IsIsometricImmersion (𝓡 n) F)
    (hq : IsOrbitMap q Ad (c / √(2 * k₁)) F) : IsRiemannianManifold (𝓡 n) B := by
  have hc : 0 < (c : ℝ) := h.pos
  refine hF.isRiemannianManifold (fun x K hK => ?_) fun x y => ?_
  · -- near every point the distance is at most `K` times the chord
    obtain ⟨a, rfl⟩ := h.surjective x
    set L : ℝ := √K with hL
    have hL1 : 1 < L := by rw [hL, Real.lt_sqrt one_pos.le]; simpa using hK
    have hL0 : 0 < L := one_pos.trans hL1
    have hLK : L * L = K := Real.mul_self_sqrt K.coe_nonneg
    obtain ⟨r, hr, h1⟩ := h.isCosetMap.similar L hL1
    have h2 : ContDiff ℝ ∞ fun x => F (q (a * hG.map (l2Inl F₁ F₂ x))) :=
      (hq.contDiff h a).comp (l2Inl F₁ F₂).toContinuousLinearMap.contDiff
    obtain ⟨s, hs, h3⟩ := (h2.contDiffAt.hasStrictFDerivAt (x := 0)
      (h2.differentiable (by simp) 0).hasFDerivAt (by simp)).exists_bilipschitz hc
      (hq.norm_fderiv h hk₁ hk a) hL1
    obtain ⟨δ, hδ, h4⟩ := h.exists_eq_map (lt_min hr hs)
    filter_upwards [Metric.ball_mem_nhds (q a) hδ] with y hy
    obtain ⟨z, hz, rfl⟩ := h4 a y hy
    have h5 := (h1 z (Metric.ball_subset_ball (min_le_left _ _) hz) 0 (Metric.mem_ball_self hr)).2
    have h6 := (h3 z (Metric.ball_subset_ball (min_le_right _ _) hz) 0 (Metric.mem_ball_self hs)).1
    rw [map_zero, hG.map_zero, sub_zero] at h5
    simp only [map_zero, hG.map_zero, sub_zero, mul_one] at h6
    have h7 : dist (q (a * hG.map (l2Inl F₁ F₂ z))) (q a) ≤
        K * dist (F (q (a * hG.map (l2Inl F₁ F₂ z)))) (F (q a)) := by
      have h8 := h.isCosetMap.dist_mul a (hG.map (l2Inl F₁ F₂ z)) 1
      rw [mul_one] at h8
      rw [h8, dist_eq_norm (F _), ← hLK, mul_assoc]
      exact h5.trans (by gcongr)
    rw [eDist_nnDist, eDist_nnDist, ← ENNReal.coe_mul, ENNReal.coe_le_coe]
    exact h7
  · -- the Riemannian distance is at most the distance
    obtain ⟨a, rfl⟩ := h.surjective x
    obtain ⟨b, rfl⟩ := h.surjective y
    have h1 : ∀ (K : ℝ), 1 < K → ∀ a b : G, riemannianEDist (𝓡 n) (q a) (q b) ≤
        ENNReal.ofReal (c * K) * innerEDist a b := fun K hK => by
      have hK0 : 0 < K := one_pos.trans hK
      refine le_mul_innerEDist_of_eventually (d := fun a b => riemannianEDist (𝓡 n) (q a) (q b))
        (fun _ => riemannianEDist_self) (fun _ _ => riemannianEDist_comm)
        (fun _ _ _ => riemannianEDist_triangle) (ENNReal.ofReal_pos.2 (mul_pos hc hK0)).ne'
        ENNReal.ofReal_ne_top fun a => ?_
      obtain ⟨r, hr, h2⟩ := (hasStrictFDerivAt_exp_comp ι).exists_bilipschitz one_pos
        (fun x => (ι.norm_map x).trans (one_mul _).symm) hK
      obtain ⟨δ, hδ, h3⟩ := Metric.mem_nhdsWithin_iff.1
        (hG.image_mem _ (Metric.ball_mem_nhds 0 hr))
      obtain ⟨a', ha1, ha2⟩ := h.isIsometricGroup.exists_inv' a
      filter_upwards [Metric.ball_mem_nhds a hδ] with b hb
      have h4 : ‖((a' * b : G) : A) - 1‖ = dist a b := by
        rw [← dist_mul_left_of_mem h.isIsometricGroup a' a b, ha2, dist_comm, Subtype.dist_eq,
          dist_eq_norm]
        rfl
      obtain ⟨z, hz, hzb⟩ := h3 ⟨by
        rw [Metric.mem_ball, dist_eq_norm, h4, dist_comm]; exact hb, (a' * b).2⟩
      have h5 : b = a * hG.map z := by
        have h6 : hG.map z = a' * b := Subtype.ext hzb
        rw [h6, ← mul_assoc, ha1, one_mul]
      have h6 := (h2 z hz 0 (Metric.mem_ball_self hr)).1
      change exp (ι z) = ((a' * b : G) : A) at hzb
      rw [map_zero, exp_zero, sub_zero, one_mul, hzb, h4] at h6
      calc riemannianEDist (𝓡 n) (q a) (q b) ≤ ENNReal.ofReal (c * ‖z‖) := by
            rw [h5]
            exact h.riemannianEDist_le hk₁ hk hF hq a z
        _ ≤ ENNReal.ofReal (c * K * dist a b) := by
            refine ENNReal.ofReal_le_ofReal ?_
            rw [mul_assoc]
            gcongr
        _ = _ := by rw [ENNReal.ofReal_mul (by positivity), edist_dist]
    have h2 : ∀ k : H, riemannianEDist (𝓡 n) (q a) (q b) ≤
        ENNReal.ofReal (c * innerDist a (b * ⟨k, hHG k.2⟩)) := fun k => by
      have h3 : q (b * ⟨k, hHG k.2⟩) = q b := h.isCosetMap.map_mul_eq hG hHG b k.2
      have h4 : Tendsto (fun K : ℝ => ENNReal.ofReal (c * K) * innerEDist a (b * ⟨k, hHG k.2⟩))
          (𝓝[>] 1) (𝓝 (ENNReal.ofReal (c * 1) * innerEDist a (b * ⟨k, hHG k.2⟩))) :=
        (ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal (tendsto_id.const_mul _))
          (.inr (h.innerEDist_ne_top _ _))).mono_left nhdsWithin_le_nhds
      have h5 := ge_of_tendsto h4 (eventually_nhdsWithin_of_forall fun K hK =>
        h1 K hK a (b * ⟨k, hHG k.2⟩))
      rwa [h3, mul_one, ← ENNReal.ofReal_toReal (h.innerEDist_ne_top a (b * ⟨k, hHG k.2⟩)),
        ← ENNReal.ofReal_mul hc.le] at h5
    have h3 : riemannianEDist (𝓡 n) (q a) (q b) ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top (h2 1)
    rw [edist_dist, h.dist_eq, ← ENNReal.ofReal_toReal h3]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← div_le_iff₀' hc]
    refine le_ciInf fun k => ?_
    rw [div_le_iff₀' hc]
    exact ENNReal.toReal_le_of_le_ofReal (mul_nonneg hc.le ENNReal.toReal_nonneg) (h2 k)

end distance

/-- **A normal homogeneous space is a Riemannian manifold**, if the Casimir operator of `H` on `F₁`
is a positive number `k₁`. The orbit map in `𝔤 ⊗ 𝔤` is an isometric immersion. -/
theorem exists_isIsometricImmersion (h : IsNormalCoset hG hHG c q Ad br) {n : ℕ}
    (hn : finrank ℝ F₁ = n) {k₁ : ℝ} (hk₁ : 0 < k₁)
    (hk : ∀ x : F₁, ∑ a, ‖br (l2Inr F₁ F₂ (stdOrthonormalBasis ℝ F₂ a)) (l2Inl F₁ F₂ x)‖ ^ 2 =
      k₁ * ‖x‖ ^ 2) :
    ∃ (_ : ChartedSpace (EuclideanSpace ℝ (Fin n)) B) (_ : IsManifold (𝓡 n) ∞ B)
      (_ : RiemannianBundle fun x : B => TangentSpace (𝓡 n) x)
      (_ : IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
        fun x : B => TangentSpace (𝓡 n) x), IsRiemannianManifold (𝓡 n) B ∧
      ∃ F : B → WithLp 2 (F₁ × F₂) ⊗[ℝ] WithLp 2 (F₁ × F₂),
        IsIsometricImmersion (𝓡 n) F ∧ IsOrbitMap q Ad (c / √(2 * k₁)) F := by
  obtain ⟨F, hq⟩ := h.exists_isOrbitMap (c / √(2 * k₁))
  obtain ⟨_, _, _, _, hF⟩ := exists_isIsometricImmersion_of_charts
    (h.exists_chart_immersion hn hk₁ hk hq)
  exact ⟨_, ‹_›, _, ‹_›, h.isRiemannianManifold hk₁ hk hF hq, F, hF, hq⟩

end IsNormalCoset
