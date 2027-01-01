/-
Copyright (c) 2027 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Analysis.OrthonormalTrace
import Geomlib.Lie.NormalCosetManifold
import Geomlib.Manifold.Riemannian.ImmersedCurve
import Geomlib.Manifold.Riemannian.Rescale

/-!
# The Ricci curvature of a normal homogeneous space

`B = G / H` is a normal homogeneous space and `𝔤 = F₁ × F₂` is the Lie algebra of `G`, where `F₂` is
that of `H`. The orbit map `F : B → 𝔤 ⊗ 𝔤`, `g H ↦ (Ad g ⊗ Ad g) w`, is an isometric immersion, and
the curves `t ↦ g exp(t x) H`, `x ∈ F₁`, have normal second derivatives in `𝔤 ⊗ 𝔤`. So the second
fundamental form is `II(x, y) = (x y w + y x w) / 2`, and the equation of Gauss gives the curvature.

## Main definitions

* `IsIsotropicVector br σ w c`: a vector `w` of an orthogonal representation `σ` of `F₁ × F₂` that
  is killed by `F₂`, such that `x ↦ σ x w` is `c` times an isometry on `F₁`.

## Main statements

* `IsIsotropicVector.inner_apply_apply`: `⟪x y w, z w⟫ = (c² / 2) ⟪[x, y], z⟫` for `x, y, z ∈ F₁`.
* `IsIsotropicVector.sum_gauss`: the sum in the equation of Gauss.
* `IsNormalCoset.contMDiff_mul_exp_mul`: the maps `z ↦ g exp(z) g' H` are smooth.
* `IsNormalCoset.exists_tangentEquiv_hessAt`, `IsNormalCoset.exists_tangentEquiv`: the tangent space
  at `g H`, the second fundamental form and the Hessians.
* `IsNormalCoset.ricciAt_eq`: **`Ric = (k + 2 k₁) / (4 c²)`**, where `k` and `k₁` are the numbers by
  which the Casimir operators of `G` and `H` act on `𝔤` and on `F₁`.
-/

open Set Filter Module Bundle Manifold MeasureTheory NormedSpace TensorProduct
open scoped Manifold Topology ContDiff NNReal ENNReal

noncomputable section

/-! ### Algebra: the second fundamental form and the equation of Gauss on one orbit -/

section algebra

variable {F₁ F₂ : Type*} [NormedAddCommGroup F₁] [InnerProductSpace ℝ F₁]
  [NormedAddCommGroup F₂] [InnerProductSpace ℝ F₂]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- A vector `w` in an orthogonal representation `σ` of a Lie algebra `F₁ × F₂` with an invariant
inner product, such that `F₂` fixes `w` and `x ↦ σ x w` is `c` times an isometry on `F₁`. -/
structure IsIsotropicVector
    (br : WithLp 2 (F₁ × F₂) →ₗ[ℝ] WithLp 2 (F₁ × F₂) →ₗ[ℝ] WithLp 2 (F₁ × F₂))
    (σ : WithLp 2 (F₁ × F₂) → V →ₗ[ℝ] V) (w : V) (c : ℝ) : Prop where
  inner_br : ∀ x y z, (inner ℝ (br z x) y : ℝ) = -inner ℝ x (br z y)
  br_swap : ∀ x y, br x y = -br y x
  br_inr_inl : ∀ y x, (br (l2Inr F₁ F₂ y) (l2Inl F₁ F₂ x)).snd = 0
  map_add : ∀ x y, σ (x + y) = σ x + σ y
  map_smul : ∀ (r : ℝ) x, σ (r • x) = r • σ x
  inner_left : ∀ z v v', (inner ℝ (σ z v) v' : ℝ) = -inner ℝ v (σ z v')
  map_br : ∀ x y v, σ (br x y) v = σ x (σ y v) - σ y (σ x v)
  norm_inl : ∀ x, ‖σ (l2Inl F₁ F₂ x) w‖ = c * ‖x‖
  inr : ∀ y, σ (l2Inr F₁ F₂ y) w = 0

namespace IsIsotropicVector

variable {br : WithLp 2 (F₁ × F₂) →ₗ[ℝ] WithLp 2 (F₁ × F₂) →ₗ[ℝ] WithLp 2 (F₁ × F₂)}
  {σ : WithLp 2 (F₁ × F₂) → V →ₗ[ℝ] V} {w : V} {c : ℝ}

/-- Only the component in `F₁` acts on `w`. -/
theorem apply_eq (h : IsIsotropicVector br σ w c) (z : WithLp 2 (F₁ × F₂)) :
    σ z w = σ (l2Inl F₁ F₂ z.fst) w := by
  conv_lhs => rw [← l2Inl_add_l2Inr z]
  rw [h.map_add, LinearMap.add_apply, h.inr, add_zero]

/-- `⟪x w, y w⟫ = c² ⟪x, y⟫` for `x, y ∈ F₁`. -/
theorem inner_apply_inl (h : IsIsotropicVector br σ w c) (x y : F₁) :
    (inner ℝ (σ (l2Inl F₁ F₂ x) w) (σ (l2Inl F₁ F₂ y) w) : ℝ) = c ^ 2 * inner ℝ x y := by
  have h1 := h.norm_inl (x + y)
  rw [_root_.map_add, h.map_add, LinearMap.add_apply] at h1
  rw [real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two,
    real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two, h1, h.norm_inl,
    h.norm_inl]
  ring

/-- `⟪z w, x w⟫ = c² ⟪z, x⟫` for `x ∈ F₁`. -/
theorem inner_apply (h : IsIsotropicVector br σ w c) (z : WithLp 2 (F₁ × F₂)) (x : F₁) :
    (inner ℝ (σ z w) (σ (l2Inl F₁ F₂ x) w) : ℝ) = c ^ 2 * inner ℝ z (l2Inl F₁ F₂ x) := by
  rw [h.apply_eq, h.inner_apply_inl, inner_l2Inl_right]

/-- `⟪x y w, z w⟫ = (c² / 2) ⟪[x, y], z⟫` for `x, y, z ∈ F₁`: the difference of the two sides is
symmetric in `x, y` and skew in `y, z`. -/
theorem inner_apply_apply (h : IsIsotropicVector br σ w c) (x y z : F₁) :
    (inner ℝ (σ (l2Inl F₁ F₂ x) (σ (l2Inl F₁ F₂ y) w)) (σ (l2Inl F₁ F₂ z) w) : ℝ) =
      c ^ 2 / 2 * inner ℝ (br (l2Inl F₁ F₂ x) (l2Inl F₁ F₂ y)) (l2Inl F₁ F₂ z) := by
  let S : F₁ → F₁ → F₁ → ℝ := fun x y z =>
    (inner ℝ (σ (l2Inl F₁ F₂ x) (σ (l2Inl F₁ F₂ y) w)) (σ (l2Inl F₁ F₂ z) w) : ℝ) -
      c ^ 2 / 2 * inner ℝ (br (l2Inl F₁ F₂ x) (l2Inl F₁ F₂ y)) (l2Inl F₁ F₂ z)
  have h1 : ∀ x y z, S x y z = S y x z := fun x y z => by
    have h2 := h.inner_apply (br (l2Inl F₁ F₂ x) (l2Inl F₁ F₂ y)) z
    rw [h.map_br, inner_sub_left] at h2
    have h3 := h.br_swap (l2Inl F₁ F₂ y) (l2Inl F₁ F₂ x)
    simp only [S]
    rw [h3, inner_neg_left]
    linarith
  have h2 : ∀ x y z, S x y z = -S x z y := fun x y z => by
    simp only [S]
    rw [h.inner_left, h.inner_br, real_inner_comm (σ (l2Inl F₁ F₂ x) (σ (l2Inl F₁ F₂ z) w)),
      real_inner_comm (br (l2Inl F₁ F₂ x) (l2Inl F₁ F₂ z))]
    ring
  have h3 : S x y z = 0 := by
    linarith [h1 x y z, h2 y x z, h1 y z x, h2 z y x, h1 z x y, h2 x z y]
  simp only [S] at h3
  linarith

/-- The term of the vectors `e`, `x` in the Gauss equation, in the components of `[e, x]`. -/
theorem gauss_term (h : IsIsotropicVector br σ w c) (e x : F₁) :
    (inner ℝ (σ (l2Inl F₁ F₂ e) (σ (l2Inl F₁ F₂ e) w))
        (σ (l2Inl F₁ F₂ x) (σ (l2Inl F₁ F₂ x) w)) : ℝ) -
      ‖(1 / 2 : ℝ) • (σ (l2Inl F₁ F₂ e) (σ (l2Inl F₁ F₂ x) w) +
        σ (l2Inl F₁ F₂ x) (σ (l2Inl F₁ F₂ e) w))‖ ^ 2 =
      c ^ 2 * (‖(br (l2Inl F₁ F₂ e) (l2Inl F₁ F₂ x)).snd‖ ^ 2 +
        1 / 4 * ‖(br (l2Inl F₁ F₂ e) (l2Inl F₁ F₂ x)).fst‖ ^ 2) := by
  set X := l2Inl F₁ F₂ x with hX
  set Y := l2Inl F₁ F₂ e with hY
  set u := br Y X with hu
  have h0 := h.map_br Y X
  -- the square of the sum
  have h1 : ‖(1 / 2 : ℝ) • (σ Y (σ X w) + σ X (σ Y w))‖ ^ 2 =
      inner ℝ (σ Y (σ X w)) (σ X (σ Y w)) + 1 / 4 * ‖σ u w‖ ^ 2 := by
    rw [h0, norm_smul, mul_pow, norm_add_sq_real, norm_sub_sq_real]
    norm_num
    ring
  have h2 : ‖σ u w‖ ^ 2 = c ^ 2 * ‖u.fst‖ ^ 2 := by
    rw [h.apply_eq, h.norm_inl, mul_pow]
  -- the difference of the two products
  have h3 : (inner ℝ (σ Y (σ Y w)) (σ X (σ X w)) : ℝ) - inner ℝ (σ Y (σ X w)) (σ X (σ Y w)) =
      inner ℝ (σ u (σ Y w)) (σ X w) := by
    have e1 := h.inner_left X (σ Y (σ Y w)) (σ X w)
    have e2 := h.inner_left Y (σ X w) (σ X (σ Y w))
    rw [h0, inner_sub_left, real_inner_comm (σ X w) (σ Y (σ X (σ Y w)))]
    linarith
  have h4 : σ u (σ Y w) = σ (l2Inl F₁ F₂ u.fst) (σ Y w) + σ (br (l2Inr F₁ F₂ u.snd) Y) w := by
    conv_lhs => rw [← l2Inl_add_l2Inr u]
    rw [h.map_add, LinearMap.add_apply, h.map_br, h.inr, _root_.map_zero, sub_zero]
  have h5 : ∀ z, (inner ℝ (br z Y) X : ℝ) = inner ℝ u z := fun z => by
    rw [h.br_swap, inner_neg_left, h.inner_br, neg_neg, real_inner_comm]
  rw [h1, h2, ← sub_sub, h3, h4, inner_add_left, h.inner_apply_apply, h.inner_apply, ← hY, ← hX, h5,
    h5, inner_l2Inl_right, inner_l2Inr_right, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq]
  ring

/-- `∑ᵢ |[eᵢ, x]₂|² = ∑ₐ |[fₐ, x]|²`. -/
theorem sum_norm_snd (h : IsIsotropicVector br σ w c) {κ κ' : Type*} [Fintype κ] [Fintype κ']
    (e : OrthonormalBasis κ ℝ F₁) (f : OrthonormalBasis κ' ℝ F₂) (x : F₁) :
    ∑ i, ‖(br (l2Inl F₁ F₂ (e i)) (l2Inl F₁ F₂ x)).snd‖ ^ 2 =
      ∑ a, ‖br (l2Inr F₁ F₂ (f a)) (l2Inl F₁ F₂ x)‖ ^ 2 := by
  have h1 : ∀ i, ‖(br (l2Inl F₁ F₂ (e i)) (l2Inl F₁ F₂ x)).snd‖ ^ 2 =
      ∑ a, (inner ℝ (br (l2Inr F₁ F₂ (f a)) (l2Inl F₁ F₂ x)) (l2Inl F₁ F₂ (e i)) : ℝ) ^ 2 := by
    intro i
    rw [← f.sum_sq_norm_inner_left]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Real.norm_eq_abs, sq_abs, ← inner_l2Inr_right, h.br_swap, inner_neg_left, h.inner_br,
      neg_neg, h.br_swap, inner_neg_right, real_inner_comm, neg_sq]
  have h2 : ∀ a, ‖br (l2Inr F₁ F₂ (f a)) (l2Inl F₁ F₂ x)‖ ^ 2 =
      ∑ i, (inner ℝ (br (l2Inr F₁ F₂ (f a)) (l2Inl F₁ F₂ x)) (l2Inl F₁ F₂ (e i)) : ℝ) ^ 2 := by
    intro a
    rw [WithLp.prod_norm_sq_eq_of_L2, h.br_inr_inl, norm_zero, zero_pow two_ne_zero, add_zero,
      ← e.sum_sq_norm_inner_left]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Real.norm_eq_abs, sq_abs, inner_l2Inl_right]
  simp only [h1, h2]
  exact Finset.sum_comm

/-- **The sum in the Gauss equation.** With `II(x, y) = (x y w + y x w) / 2`,
`∑ᵢ ⟪II(eᵢ, eᵢ), II(x, x)⟫ - |II(eᵢ, x)|² = c² (∑ₐ |[fₐ, x]|² + ¼ ∑ᵢ |[eᵢ, x]₁|²)`. -/
theorem sum_gauss (h : IsIsotropicVector br σ w c) {κ κ' : Type*} [Fintype κ] [Fintype κ']
    (e : OrthonormalBasis κ ℝ F₁) (f : OrthonormalBasis κ' ℝ F₂) (x : F₁) :
    ∑ i, ((inner ℝ (σ (l2Inl F₁ F₂ (e i)) (σ (l2Inl F₁ F₂ (e i)) w))
          (σ (l2Inl F₁ F₂ x) (σ (l2Inl F₁ F₂ x) w)) : ℝ) -
        ‖(1 / 2 : ℝ) • (σ (l2Inl F₁ F₂ (e i)) (σ (l2Inl F₁ F₂ x) w) +
          σ (l2Inl F₁ F₂ x) (σ (l2Inl F₁ F₂ (e i)) w))‖ ^ 2) =
      c ^ 2 * (∑ a, ‖br (l2Inr F₁ F₂ (f a)) (l2Inl F₁ F₂ x)‖ ^ 2 +
        1 / 4 * ∑ i, ‖(br (l2Inl F₁ F₂ (e i)) (l2Inl F₁ F₂ x)).fst‖ ^ 2) := by
  simp only [h.gauss_term, ← Finset.mul_sum, Finset.sum_add_distrib, h.sum_norm_snd e f]

/-- If the Casimir operators of `F₁ × F₂` and of `F₂` are `k` and `k₁` on `F₁`, then
`∑ᵢ |[eᵢ, x]₁|² = (k - 2 k₁) |x|²`. -/
theorem sum_norm_fst (h : IsIsotropicVector br σ w c) {κ κ' κ'' : Type*} [Fintype κ] [Fintype κ']
    [Fintype κ''] (e : OrthonormalBasis κ ℝ F₁) (f : OrthonormalBasis κ' ℝ F₂)
    (b : OrthonormalBasis κ'' ℝ (WithLp 2 (F₁ × F₂))) {k k₁ : ℝ}
    (hk : ∀ z, ∑ i, ‖br (b i) z‖ ^ 2 = k * ‖z‖ ^ 2)
    (hk₁ : ∀ x, ∑ a, ‖br (l2Inr F₁ F₂ (f a)) (l2Inl F₁ F₂ x)‖ ^ 2 = k₁ * ‖x‖ ^ 2) (x : F₁) :
    ∑ i, ‖(br (l2Inl F₁ F₂ (e i)) (l2Inl F₁ F₂ x)).fst‖ ^ 2 = (k - 2 * k₁) * ‖x‖ ^ 2 := by
  have h1 := b.sum_apply_apply_eq (e.prod f)
    ((innerₗ (WithLp 2 (F₁ × F₂))).compl₁₂ (br.flip (l2Inl F₁ F₂ x)) (br.flip (l2Inl F₁ F₂ x)))
  simp only [LinearMap.compl₁₂_apply, LinearMap.flip_apply, innerₗ_apply_apply,
    real_inner_self_eq_norm_sq, hk, Fintype.sum_sum_type] at h1
  have h2 : ∀ i, (e.prod f) (.inl i) = l2Inl F₁ F₂ (e i) := fun i => by simp [l2Inl_apply]
  have h3 : ∀ a, (e.prod f) (.inr a) = l2Inr F₁ F₂ (f a) := fun i => by simp [l2Inr_apply]
  simp only [h2, h3, hk₁, LinearIsometry.norm_map] at h1
  have h4 : ∀ i, ‖br (l2Inl F₁ F₂ (e i)) (l2Inl F₁ F₂ x)‖ ^ 2 =
      ‖(br (l2Inl F₁ F₂ (e i)) (l2Inl F₁ F₂ x)).fst‖ ^ 2 +
        ‖(br (l2Inl F₁ F₂ (e i)) (l2Inl F₁ F₂ x)).snd‖ ^ 2 := fun i =>
    WithLp.prod_norm_sq_eq_of_L2 _
  simp only [h4, Finset.sum_add_distrib, h.sum_norm_snd e f, hk₁] at h1
  linarith

end IsIsotropicVector

end algebra

/-! ### The action of the Lie algebra on the tensors -/

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A]
  {F₁ F₂ : Type*} [NormedAddCommGroup F₁] [InnerProductSpace ℝ F₁] [FiniteDimensional ℝ F₁]
  [NormedAddCommGroup F₂] [InnerProductSpace ℝ F₂] [FiniteDimensional ℝ F₂]
  {G H : Submonoid A} {ι : WithLp 2 (F₁ × F₂) →ₗᵢ[ℝ] A}
  {B : Type*} [MetricSpace B] {c : ℝ≥0} {q : G → B}
  {hG : IsExpChart G ι} {hHG : H ≤ G}
  {Ad : G → WithLp 2 (F₁ × F₂) →ₗᵢ[ℝ] WithLp 2 (F₁ × F₂)}
  {br : WithLp 2 (F₁ × F₂) →ₗ[ℝ] WithLp 2 (F₁ × F₂) →ₗ[ℝ] WithLp 2 (F₁ × F₂)}

namespace IsNormalCoset

/-- The action of the Lie algebra is skew. -/
theorem inner_tensorBr_left (h : IsNormalCoset hG hHG c q Ad br) (z : WithLp 2 (F₁ × F₂))
    (v v' : WithLp 2 (F₁ × F₂) ⊗[ℝ] WithLp 2 (F₁ × F₂)) :
    (inner ℝ (tensorBr br z v) v' : ℝ) = -inner ℝ v (tensorBr br z v') := by
  induction v using TensorProduct.inductionOn with
  | add v w h h' => rw [_root_.map_add, inner_add_left, inner_add_left, h, h', neg_add]
  | tmul x y =>
    induction v' using TensorProduct.inductionOn with
    | add v w h h' => rw [_root_.map_add, inner_add_right, inner_add_right, h, h', neg_add]
    | tmul x' y' =>
      simp only [tensorBr_tmul, inner_add_left, inner_add_right, inner_tmul,
        h.isAdjoint.inner_br_left hG]
      ring

omit [FiniteDimensional ℝ A] in
/-- The action of a bracket is the commutator of the actions. -/
theorem tensorBr_br (h : IsNormalCoset hG hHG c q Ad br) (x y : WithLp 2 (F₁ × F₂))
    (v : WithLp 2 (F₁ × F₂) ⊗[ℝ] WithLp 2 (F₁ × F₂)) :
    tensorBr br (br x y) v =
      tensorBr br x (tensorBr br y v) - tensorBr br y (tensorBr br x v) := by
  induction v using TensorProduct.inductionOn with
  | add v w h h' =>
    simp only [_root_.map_add, h, h']
    abel
  | tmul a b =>
    simp only [tensorBr_tmul, _root_.map_add, h.isAdjoint.br_br, sub_tmul, tmul_sub]
    abel

/-- `(Ad (exp z) ⊗ Ad (exp z)) v` depends smoothly on `z`. -/
theorem contDiff_mapIsometry_ad (h : IsNormalCoset hG hHG c q Ad br)
    (v : WithLp 2 (F₁ × F₂) ⊗[ℝ] WithLp 2 (F₁ × F₂)) :
    ContDiff ℝ ∞ fun z => mapIsometry (Ad (hG.map z)) (Ad (hG.map z)) v := by
  have h1 : ∀ z, mapIsometry (Ad (hG.map z)) (Ad (hG.map z)) v = exp (tensorBr br z) v := fun z =>
    congrArg (fun L => L v) (h.mapIsometry_map z)
  have h2 : ContDiff ℝ ∞ (tensorBr br) := (IsLinearMap.mk' (tensorBr br)
    ⟨tensorBr_add br, tensorBr_smul br⟩).toContinuousLinearMap.contDiff
  have h3 : ContDiff ℝ ∞ (exp : (WithLp 2 (F₁ × F₂) ⊗[ℝ] WithLp 2 (F₁ × F₂) →L[ℝ]
      WithLp 2 (F₁ × F₂) ⊗[ℝ] WithLp 2 (F₁ × F₂)) → _) :=
    contDiff_iff_contDiffAt.2 fun x => (exp_analytic (𝕂 := ℝ) x).contDiffAt
  simp only [h1]
  exact (h3.comp h2).clm_apply contDiff_const

/-- The base point of the orbit in `𝔤 ⊗ 𝔤` is an isotropic vector. -/
theorem isIsotropicVector (h : IsNormalCoset hG hHG c q Ad br) {k₁ : ℝ} (hk₁ : 0 < k₁)
    (hk : ∀ x : F₁, ∑ a, ‖br (l2Inr F₁ F₂ (stdOrthonormalBasis ℝ F₂ a)) (l2Inl F₁ F₂ x)‖ ^ 2 =
      k₁ * ‖x‖ ^ 2) :
    IsIsotropicVector br (fun z => (tensorBr br z).toLinearMap)
      ((c / √(2 * k₁)) • isotropyTensor F₁ F₂) c where
  inner_br x y z := h.isAdjoint.inner_br_left hG x y z
  br_swap x y := h.isAdjoint.br_swap x y
  br_inr_inl y x := h.br_inr_inl y x
  map_add x y := by rw [tensorBr_add]; rfl
  map_smul r x := by rw [tensorBr_smul]; rfl
  inner_left z v v' := h.inner_tensorBr_left z v v'
  map_br x y v := h.tensorBr_br x y v
  norm_inl x := by
    have h1 : 0 < √(2 * k₁) := Real.sqrt_pos.2 (by positivity)
    have h2 : ‖tensorBr br (l2Inl F₁ F₂ x) (isotropyTensor F₁ F₂)‖ = √(2 * k₁) * ‖x‖ := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity), h.norm_tensorBr_inl hk, mul_pow,
        Real.sq_sqrt (by positivity)]
    change ‖tensorBr br (l2Inl F₁ F₂ x) ((c / √(2 * k₁)) • isotropyTensor F₁ F₂)‖ = c * ‖x‖
    rw [_root_.map_smul, norm_smul, h2, Real.norm_of_nonneg (by positivity)]
    field_simp
  inr y := by
    change tensorBr br (l2Inr F₁ F₂ y) ((c / √(2 * k₁)) • isotropyTensor F₁ F₂) = 0
    rw [_root_.map_smul, h.tensorBr_inr, smul_zero]

/-- The derivative of `t ↦ F (g exp(t z) H)`. -/
theorem hasDerivAt_orbitMap (h : IsNormalCoset hG hHG c q Ad br) {r : ℝ}
    {F : B → WithLp 2 (F₁ × F₂) ⊗[ℝ] WithLp 2 (F₁ × F₂)} (hq : IsOrbitMap q Ad r F) (g : G)
    (z : WithLp 2 (F₁ × F₂)) (t : ℝ) :
    HasDerivAt (fun t : ℝ => F (q (g * hG.map (t • z)))) (r • mapIsometry (Ad g) (Ad g)
      (exp (t • tensorBr br z) (tensorBr br z (isotropyTensor F₁ F₂)))) t := by
  simp only [IsOrbitMap.apply_mul_exp h hq, tensorBr_smul]
  have h1 := (ContinuousLinearMap.apply ℝ _ (isotropyTensor F₁ F₂)).hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_exp_smul_const (tensorBr br z) t)
  exact ((mapIsometry (Ad g) (Ad g)).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
    h1).const_smul r

omit [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] in
/-- The derivative of `t ↦ r (Ad g ⊗ Ad g) exp(t z) (v w)` at `0`, `w = ∑ fₐ ⊗ fₐ`. For `v = z` this
is the second derivative of `t ↦ F (g exp(t z) H)`. -/
theorem hasDerivAt_deriv_orbitMap (r : ℝ) (g : G) (z v : WithLp 2 (F₁ × F₂)) :
    HasDerivAt (fun t : ℝ => r • mapIsometry (Ad g) (Ad g)
        (exp (t • tensorBr br z) (tensorBr br v (isotropyTensor F₁ F₂))))
      (r • mapIsometry (Ad g) (Ad g) (tensorBr br z (tensorBr br v (isotropyTensor F₁ F₂)))) 0 :=
  ((mapIsometry (Ad g) (Ad g)).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
    (hasDerivAt_exp_tensorBr z _)).const_smul r

/-! ### Curves and tangent vectors -/

section manifold

variable {n : ℕ} [ChartedSpace (EuclideanSpace ℝ (Fin n)) B] [IsManifold (𝓡 n) ∞ B]
  [RiemannianBundle fun x : B => TangentSpace (𝓡 n) x]
  [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    fun x : B => TangentSpace (𝓡 n) x]
  {r k₁ k : ℝ} {F : B → WithLp 2 (F₁ × F₂) ⊗[ℝ] WithLp 2 (F₁ × F₂)}

omit [IsManifold (𝓡 n) ∞ B] [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    fun x : B => TangentSpace (𝓡 n) x] in
/-- The maps `z ↦ g exp(z) g' H` are smooth. -/
theorem contMDiff_mul_exp_mul (h : IsNormalCoset hG hHG c q Ad br)
    (hF : IsIsometricImmersion (𝓡 n) F) (hq : IsOrbitMap q Ad r F) (g g' : G) :
    ContMDiff 𝓘(ℝ, WithLp 2 (F₁ × F₂)) (𝓡 n) ∞ fun z => q (g * hG.map z * g') := by
  have hc : Continuous fun z => q (g * hG.map z * g') := by
    have h1 : Continuous hG.map := (continuous_exp_comp ι).subtype_mk _
    have h2 : Continuous fun z => g * hG.map z * g' := (h1.const_mul g).mul_const g'
    exact (h.isCosetMap.continuous h.isIsometricGroup hG h.isExpChart' hHG).comp h2
  refine fun z => hF.contMDiffAt_of_comp hc.continuousAt ?_
  have h1 : ∀ z, F (q (g * hG.map z * g')) = r • mapIsometry (Ad g) (Ad g)
      (mapIsometry (Ad (hG.map z)) (Ad (hG.map z))
        (mapIsometry (Ad g') (Ad g') (isotropyTensor F₁ F₂))) := fun z => by
    rw [hq, h.mapIsometry_mul, h.mapIsometry_mul]
  simp only [h1]
  exact (((mapIsometry (Ad g) (Ad g)).contDiff.comp
    (h.contDiff_mapIsometry_ad _)).const_smul r).contMDiff.contMDiffAt

/-- **Tangent vectors, the second fundamental form and the Hessian at `g H`.** `L x` is the velocity
of the curve `t ↦ g exp(t x) H`, `x ∈ F₁`. The second fundamental form is
`II(L x, L y) = (x y w + y x w) / 2`, moved by `g`, and the Hessian of a function `f` at
`(L x, L x)` is the second derivative of `f` along the curve. -/
theorem exists_tangentEquiv_hessAt (h : IsNormalCoset hG hHG c q Ad br) (hn : finrank ℝ F₁ = n)
    (hk₁ : 0 < k₁) (hk : ∀ x : F₁,
      ∑ a, ‖br (l2Inr F₁ F₂ (stdOrthonormalBasis ℝ F₂ a)) (l2Inl F₁ F₂ x)‖ ^ 2 = k₁ * ‖x‖ ^ 2)
    (hF : IsIsometricImmersion (𝓡 n) F) (hq : IsOrbitMap q Ad (c / √(2 * k₁)) F) (g : G) :
    ∃ L : F₁ ≃ₗ[ℝ] TangentSpace (𝓡 n) (q g),
      (∀ x y, (inner ℝ (L x) (L y) : ℝ) = c ^ 2 * inner ℝ x y) ∧
      (∀ x, mvfderiv (𝓡 n) F (q g) (L x) = (c / √(2 * k₁)) • mapIsometry (Ad g) (Ad g)
        (tensorBr br (l2Inl F₁ F₂ x) (isotropyTensor F₁ F₂))) ∧
      (∀ x y, secondFundamentalAt (𝓡 n) F (q g) (L x) (L y) =
        (c / √(2 * k₁)) • mapIsometry (Ad g) (Ad g) ((1 / 2 : ℝ) •
          (tensorBr br (l2Inl F₁ F₂ x) (tensorBr br (l2Inl F₁ F₂ y) (isotropyTensor F₁ F₂)) +
          tensorBr br (l2Inl F₁ F₂ y) (tensorBr br (l2Inl F₁ F₂ x) (isotropyTensor F₁ F₂))))) ∧
      ∀ f : B → ℝ, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f → ∀ (x : F₁) (f' : ℝ → ℝ) (b : ℝ),
        (∀ᶠ t in 𝓝 0, HasDerivAt (fun t : ℝ => f (q (g * hG.map (t • l2Inl F₁ F₂ x)))) (f' t) t) →
        HasDerivAt f' b 0 → hessAt (𝓡 n) f (q g) (L x) (L x) = b := by
  set r : ℝ := c / √(2 * k₁) with hr
  have hv := h.isIsotropicVector hk₁ hk
  rw [← hr] at hv
  set w₀ := isotropyTensor F₁ F₂
  let Ψ := mapIsometry (Ad g) (Ad g)
  -- the inner products of the vectors `x w` and `x y w`
  have e1 : ∀ x y : F₁, (inner ℝ (r • Ψ (tensorBr br (l2Inl F₁ F₂ x) w₀))
      (r • Ψ (tensorBr br (l2Inl F₁ F₂ y) w₀)) : ℝ) = c ^ 2 * inner ℝ x y := fun x y => by
    rw [← _root_.map_smul Ψ, ← _root_.map_smul Ψ, Ψ.inner_map_map,
      ← _root_.map_smul (tensorBr br _), ← _root_.map_smul (tensorBr br _)]
    exact hv.inner_apply_inl x y
  have e2 : ∀ x y : F₁, (inner ℝ
      (r • Ψ (tensorBr br (l2Inl F₁ F₂ x) (tensorBr br (l2Inl F₁ F₂ x) w₀)))
      (r • Ψ (tensorBr br (l2Inl F₁ F₂ y) w₀)) : ℝ) = 0 := fun x y => by
    rw [← _root_.map_smul Ψ, ← _root_.map_smul Ψ, Ψ.inner_map_map,
      ← _root_.map_smul (tensorBr br _), ← _root_.map_smul (tensorBr br _),
      ← _root_.map_smul (tensorBr br _)]
    refine (hv.inner_apply_apply x x y).trans ?_
    rw [h.isAdjoint.br_self, inner_zero_left, mul_zero]
  -- the map `ψ x = g exp(x) H`
  let ψ : F₁ → B := fun x => q (g * hG.map (l2Inl F₁ F₂ x))
  have hψ : ContMDiff 𝓘(ℝ, F₁) (𝓡 n) ∞ ψ := by
    have h1 := (h.contMDiff_mul_exp_mul hF hq g 1).comp
      (l2Inl F₁ F₂).toContinuousLinearMap.contDiff.contMDiff
    simpa only [mul_one] using! h1
  have hψd : ∀ y, MDifferentiableAt 𝓘(ℝ, F₁) (𝓡 n) ψ y := fun y =>
    (hψ y).mdifferentiableAt (by simp)
  have hp : ψ 0 = q g := by
    change q (g * hG.map (l2Inl F₁ F₂ 0)) = q g
    rw [_root_.map_zero, hG.map_zero, mul_one]
  have hl : ∀ (x : F₁) (t : ℝ), ψ (t • x) = q (g * hG.map (t • l2Inl F₁ F₂ x)) := fun x t => by
    change q (g * hG.map (l2Inl F₁ F₂ (t • x))) = _
    rw [_root_.map_smul]
  clear_value ψ
  -- the curve `t ↦ ψ (t x)`
  have key : ∀ x y : F₁, (0 : ℝ) • x = y →
      mvfderiv (𝓡 n) F (ψ y) (mfderiv 𝓘(ℝ, F₁) (𝓡 n) ψ y x) =
        r • Ψ (tensorBr br (l2Inl F₁ F₂ x) w₀) ∧
      ((∀ u : TangentSpace (𝓡 n) (ψ y), (inner ℝ
          (r • Ψ (tensorBr br (l2Inl F₁ F₂ x) (tensorBr br (l2Inl F₁ F₂ x) w₀)))
          (mvfderiv (𝓡 n) F (ψ y) u) : ℝ) = 0) →
        secondFundamentalAt (𝓡 n) F (ψ y) (mfderiv 𝓘(ℝ, F₁) (𝓡 n) ψ y x)
            (mfderiv 𝓘(ℝ, F₁) (𝓡 n) ψ y x) =
          r • Ψ (tensorBr br (l2Inl F₁ F₂ x) (tensorBr br (l2Inl F₁ F₂ x) w₀)) ∧
        ∀ f : B → ℝ, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f → ∀ (f' : ℝ → ℝ) (b : ℝ),
          (∀ᶠ t in 𝓝 0, HasDerivAt (fun t : ℝ => f (ψ (t • x))) (f' t) t) → HasDerivAt f' b 0 →
          hessAt (𝓡 n) f (ψ y) (mfderiv 𝓘(ℝ, F₁) (𝓡 n) ψ y x)
            (mfderiv 𝓘(ℝ, F₁) (𝓡 n) ψ y x) = b) := by
    rintro x _ rfl
    have h1 : ∀ t : ℝ, HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, F₁) (fun t : ℝ => t • x) t
        (ContinuousLinearMap.toSpanSingleton ℝ x) := fun t => by
      have h2 := ((hasDerivAt_id t).smul_const x).hasFDerivAt
      rw [one_smul] at h2
      exact h2.hasMFDerivAt
    have h2 : ∀ t : ℝ, HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 n) (fun t : ℝ => ψ (t • x)) t _ := fun t =>
      (hψd (t • x)).hasMFDerivAt.comp t (h1 t)
    have h3 : velocity (𝓡 n) (fun t : ℝ => ψ (t • x)) 0 =
        mfderiv 𝓘(ℝ, F₁) (𝓡 n) ψ ((0 : ℝ) • x) x := by
      rw [velocity, (h2 0).mfderiv]
      change mfderiv 𝓘(ℝ, F₁) (𝓡 n) ψ ((0 : ℝ) • x) ((1 : ℝ) • x) = _
      rw [one_smul]
    have h4 : ∀ t : ℝ, HasDerivAt (fun t : ℝ => F (ψ (t • x))) (r • Ψ
        (exp (t • tensorBr br (l2Inl F₁ F₂ x)) (tensorBr br (l2Inl F₁ F₂ x) w₀))) t := fun t => by
      simp only [hl]
      exact h.hasDerivAt_orbitMap hq g (l2Inl F₁ F₂ x) t
    have h5 := hasDerivAt_deriv_orbitMap (br := br) (Ad := Ad) r g (l2Inl F₁ F₂ x) (l2Inl F₁ F₂ x)
    have h6 : ∀ᶠ t in 𝓝 (0 : ℝ), MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 n) (fun t : ℝ => ψ (t • x)) t :=
      .of_forall fun t => (h2 t).mdifferentiableAt
    refine ⟨?_, fun hu => ⟨?_, fun f hf f' b hf' hb => ?_⟩⟩
    · have h7 : HasFDerivAt (fun t : ℝ => F (ψ (t • x))) ((mvfderiv (𝓡 n) F (ψ ((0 : ℝ) • x))).comp
          (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (fun t : ℝ => ψ (t • x)) 0) : ℝ →L[ℝ] _) 0 :=
        (((hF.contMDiff (ψ ((0 : ℝ) • x))).mdifferentiableAt (by simp)).hasMFDerivAt.comp (0 : ℝ)
          (h2 0).mdifferentiableAt.hasMFDerivAt).hasFDerivAt
      have h8 := h7.hasDerivAt.unique (h4 0)
      rw [zero_smul ℝ (tensorBr br _), exp_zero] at h8
      rw [← h3]
      exact h8
    · rw [← h3]
      exact hF.secondFundamentalAt_velocity h6 (.of_forall h4) h5 hu
    · rw [← h3]
      exact hF.hessAt_eq_of_curve h6 (.of_forall h4) h5 hu (hf _) hf' hb
  rw [← hp]
  let L₀ : F₁ →ₗ[ℝ] TangentSpace (𝓡 n) (ψ 0) := (mfderiv 𝓘(ℝ, F₁) (𝓡 n) ψ 0).toLinearMap
  have k1 : ∀ x, mvfderiv (𝓡 n) F (ψ 0) (L₀ x) = r • Ψ (tensorBr br (l2Inl F₁ F₂ x) w₀) :=
    fun x => (key x 0 (zero_smul ℝ x)).1
  have k2 : ∀ x y, (inner ℝ (L₀ x) (L₀ y) : ℝ) = c ^ 2 * inner ℝ x y := fun x y => by
    rw [← hF.inner_eq, k1, k1, e1]
  have hc : (0 : ℝ) < c := h.pos
  have k3 : Function.Injective L₀ := by
    refine (injective_iff_map_eq_zero L₀).2 fun x hx => ?_
    have h1 := k2 x x
    rw [hx, inner_zero_left, zero_eq_mul] at h1
    exact inner_self_eq_zero.1 (h1.resolve_left (by positivity))
  let L := L₀.linearEquivOfInjective k3 (hn.trans finrank_euclideanSpace_fin.symm)
  have k4 : ∀ (x : F₁) (u : TangentSpace (𝓡 n) (ψ 0)), (inner ℝ
      (r • Ψ (tensorBr br (l2Inl F₁ F₂ x) (tensorBr br (l2Inl F₁ F₂ x) w₀)))
      (mvfderiv (𝓡 n) F (ψ 0) u) : ℝ) = 0 := fun x u => by
    obtain ⟨y, rfl⟩ := L.surjective u
    exact (congrArg (inner ℝ _) (k1 y)).trans (e2 x y)
  have k5 := fun x => (key x 0 (zero_smul ℝ x)).2 (k4 x)
  refine ⟨L, k2, k1, fun x y => ?_, fun f hf x f' b hf' hb => ?_⟩
  · -- polarisation
    have a1 : ∀ u u' v : TangentSpace (𝓡 n) (ψ 0), secondFundamentalAt (𝓡 n) F (ψ 0) (u + u') v =
        secondFundamentalAt (𝓡 n) F (ψ 0) u v + secondFundamentalAt (𝓡 n) F (ψ 0) u' v :=
      fun u u' v => by
        simp only [secondFundamentalAt, _root_.map_add]
        abel
    have a2 : ∀ x, secondFundamentalAt (𝓡 n) F (ψ 0) (L x) (L x) =
        r • Ψ (tensorBr br (l2Inl F₁ F₂ x) (tensorBr br (l2Inl F₁ F₂ x) w₀)) := fun x => (k5 x).1
    have a3 := a2 (x + y)
    rw [_root_.map_add, a1, hF.secondFundamentalAt_comm _ (L x),
      hF.secondFundamentalAt_comm _ (L y), a1, a1, a2, a2,
      hF.secondFundamentalAt_comm _ (L y)] at a3
    simp only [_root_.map_add, tensorBr_add, _root_.add_apply, smul_add, _root_.map_smul] at a3 ⊢
    linear_combination (norm := module) (1 / 2 : ℝ) • a3
  · simp only [← hl] at hf'
    exact (k5 x).2 f hf f' b hf' hb

/-- **Tangent vectors and the second fundamental form at `g H`.** `L x` is the velocity of the curve
`t ↦ g exp(t x) H`, `x ∈ F₁`, and `II(L x, L y) = (x y w + y x w) / 2`, moved by `g`. -/
theorem exists_tangentEquiv (h : IsNormalCoset hG hHG c q Ad br) (hn : finrank ℝ F₁ = n)
    (hk₁ : 0 < k₁) (hk : ∀ x : F₁,
      ∑ a, ‖br (l2Inr F₁ F₂ (stdOrthonormalBasis ℝ F₂ a)) (l2Inl F₁ F₂ x)‖ ^ 2 = k₁ * ‖x‖ ^ 2)
    (hF : IsIsometricImmersion (𝓡 n) F) (hq : IsOrbitMap q Ad (c / √(2 * k₁)) F) (g : G) :
    ∃ L : F₁ ≃ₗ[ℝ] TangentSpace (𝓡 n) (q g),
      (∀ x y, (inner ℝ (L x) (L y) : ℝ) = c ^ 2 * inner ℝ x y) ∧
      (∀ x, mvfderiv (𝓡 n) F (q g) (L x) = (c / √(2 * k₁)) • TensorProduct.mapIsometry (Ad g) (Ad g)
        (tensorBr br (l2Inl F₁ F₂ x) (isotropyTensor F₁ F₂))) ∧
      ∀ x y, secondFundamentalAt (𝓡 n) F (q g) (L x) (L y) =
        (c / √(2 * k₁)) • TensorProduct.mapIsometry (Ad g) (Ad g) ((1 / 2 : ℝ) •
          (tensorBr br (l2Inl F₁ F₂ x) (tensorBr br (l2Inl F₁ F₂ y) (isotropyTensor F₁ F₂)) +
          tensorBr br (l2Inl F₁ F₂ y) (tensorBr br (l2Inl F₁ F₂ x) (isotropyTensor F₁ F₂)))) :=
  let ⟨L, h1, h2, h3, _⟩ := h.exists_tangentEquiv_hessAt hn hk₁ hk hF hq g
  ⟨L, h1, h2, h3⟩

/-! ### The Ricci curvature -/

omit [FiniteDimensional ℝ F₁] [IsManifold (𝓡 n) ∞ B] [IsContMDiffRiemannianBundle (𝓡 n) ∞
    (EuclideanSpace ℝ (Fin n)) fun x : B => TangentSpace (𝓡 n) x] in
/-- If a linear bijection `L` from `F₁` to a tangent space multiplies the inner product by `c²`,
then the vectors `c⁻¹ L eᵢ` are an orthonormal basis. -/
theorem exists_orthonormalBasis_tangent {c : ℝ} (hc : 0 < c) {x : B}
    (L : F₁ ≃ₗ[ℝ] TangentSpace (𝓡 n) x)
    (hL : ∀ u v, (inner ℝ (L u) (L v) : ℝ) = c ^ 2 * inner ℝ u v)
    {κ : Type*} [Fintype κ] (e : OrthonormalBasis κ ℝ F₁) :
    ∃ b : OrthonormalBasis κ ℝ (TangentSpace (𝓡 n) x), ∀ i, b i = c⁻¹ • L (e i) := by
  let L' : F₁ ≃ₗᵢ[ℝ] TangentSpace (𝓡 n) x :=
    (L.trans (LinearEquiv.smulOfNeZero ℝ _ c⁻¹ (inv_ne_zero hc.ne'))).isometryOfInner fun u v => by
      change (inner ℝ (c⁻¹ • L u) (c⁻¹ • L v) : ℝ) = _
      rw [real_inner_smul_left, real_inner_smul_right, hL]
      field_simp
  exact ⟨e.map L', fun i => e.map_apply L' i⟩

/-- **The Ricci curvature of a normal homogeneous space** whose Casimir operators are `k` for `G` on
`𝔤` and `k₁` for `H` on `F₁`: `Ric = (k + 2 k₁) / (4 c²)`. -/
theorem ricciAt_eq (h : IsNormalCoset hG hHG c q Ad br) (hn : finrank ℝ F₁ = n)
    (hk₁ : 0 < k₁) (hk : ∀ x : F₁,
      ∑ a, ‖br (l2Inr F₁ F₂ (stdOrthonormalBasis ℝ F₂ a)) (l2Inl F₁ F₂ x)‖ ^ 2 = k₁ * ‖x‖ ^ 2)
    (hk' : ∀ z, ∑ i, ‖br (stdOrthonormalBasis ℝ (WithLp 2 (F₁ × F₂)) i) z‖ ^ 2 = k * ‖z‖ ^ 2)
    (hF : IsIsometricImmersion (𝓡 n) F) (hq : IsOrbitMap q Ad (c / √(2 * k₁)) F) (x : B)
    (u v : TangentSpace (𝓡 n) x) :
    ricciAt (𝓡 n) x u v = (k + 2 * k₁) / (4 * c ^ 2) * inner ℝ u v := by
  obtain ⟨g, rfl⟩ := h.surjective x
  obtain ⟨L, h1, -, h3⟩ := h.exists_tangentEquiv hn hk₁ hk hF hq g
  have hv := h.isIsotropicVector hk₁ hk
  have hc : (0 : ℝ) < c := h.pos
  let e := stdOrthonormalBasis ℝ F₁
  obtain ⟨b, hb⟩ := exists_orthonormalBasis_tangent hc L h1 e
  -- the second fundamental form with the isotropic vector `w`
  set w := (c / √(2 * k₁) : ℝ) • isotropyTensor F₁ F₂ with hw
  have h3' : ∀ x y : F₁, secondFundamentalAt (𝓡 n) F (q g) (L x) (L y) = mapIsometry (Ad g) (Ad g)
      ((1 / 2 : ℝ) • (tensorBr br (l2Inl F₁ F₂ x) (tensorBr br (l2Inl F₁ F₂ y) w) +
        tensorBr br (l2Inl F₁ F₂ y) (tensorBr br (l2Inl F₁ F₂ x) w))) := fun x y => by
    rw [h3, hw]
    simp only [_root_.map_smul, smul_add, _root_.map_add]
    module
  have h3'' : ∀ x : F₁, secondFundamentalAt (𝓡 n) F (q g) (L x) (L x) = mapIsometry (Ad g) (Ad g)
      (tensorBr br (l2Inl F₁ F₂ x) (tensorBr br (l2Inl F₁ F₂ x) w)) := fun x => by
    rw [h3', ← two_smul ℝ, smul_smul]
    norm_num
  -- the diagonal, by the equation of Gauss
  have hself : ∀ x : F₁, ricciAt (𝓡 n) (q g) (L x) (L x) = (k + 2 * k₁) / 4 * ‖x‖ ^ 2 := by
    intro x
    have h4 : ∀ i, (inner ℝ (b i) (curvatureEnd (𝓡 n) (q g) (L x) (L x) (b i)) : ℝ) =
        ((c : ℝ) ^ 2)⁻¹ * ((inner ℝ (tensorBr br (l2Inl F₁ F₂ (e i))
            (tensorBr br (l2Inl F₁ F₂ (e i)) w))
          (tensorBr br (l2Inl F₁ F₂ x) (tensorBr br (l2Inl F₁ F₂ x) w)) : ℝ) -
          ‖(1 / 2 : ℝ) • (tensorBr br (l2Inl F₁ F₂ (e i)) (tensorBr br (l2Inl F₁ F₂ x) w) +
            tensorBr br (l2Inl F₁ F₂ x) (tensorBr br (l2Inl F₁ F₂ (e i)) w))‖ ^ 2) := fun i => by
      rw [hb, _root_.map_smul, real_inner_smul_left, real_inner_smul_right, real_inner_comm]
      change (c : ℝ)⁻¹ * ((c : ℝ)⁻¹ * inner ℝ (curvatureAt (𝓡 n) (q g) (L (e i)) (L x) (L x))
        (L (e i))) = _
      rw [hF.inner_curvatureAt, hF.secondFundamentalAt_comm _ (L x) (L (e i)), h3'', h3'', h3',
        LinearIsometry.inner_map_map, LinearIsometry.inner_map_map, real_inner_self_eq_norm_sq]
      ring
    rw [ricciAt_eq_trace, LinearMap.trace_eq_sum_inner _ b]
    simp only [h4, ← Finset.mul_sum]
    have h5 := hv.sum_gauss e (stdOrthonormalBasis ℝ F₂) x
    rw [hk, hv.sum_norm_fst e (stdOrthonormalBasis ℝ F₂)
      (stdOrthonormalBasis ℝ (WithLp 2 (F₁ × F₂))) hk' hk] at h5
    refine (congrArg _ h5).trans ?_
    field_simp
    ring
  -- polarisation
  have hself' : ∀ u : TangentSpace (𝓡 n) (q g), ricciAt (𝓡 n) (q g) u u =
      (k + 2 * k₁) / (4 * c ^ 2) * inner ℝ u u := fun u => by
    obtain ⟨x, rfl⟩ := L.surjective u
    rw [hself, h1, real_inner_self_eq_norm_sq]
    field_simp
  have h4 := hself' (u + v)
  have h5 : ricciAt (𝓡 n) (q g) (u + v) (u + v) = ricciAt (𝓡 n) (q g) u u +
      ricciAt (𝓡 n) (q g) v u + (ricciAt (𝓡 n) (q g) u v + ricciAt (𝓡 n) (q g) v v) := by
    simp only [ricciAt, curvatureAt_add_middle, curvatureAt_add_right, inner_add_left,
      Finset.sum_add_distrib]
  have h6 : ricciAt (𝓡 n) (q g) v u = ricciAt (𝓡 n) (q g) u v := Finset.sum_congr rfl fun i _ =>
    riemannAt_pair_symm (q g) (stdOrthonormalBasis ℝ (TangentSpace (𝓡 n) (q g)) i) u
      (stdOrthonormalBasis ℝ (TangentSpace (𝓡 n) (q g)) i) v
  rw [h5, h6, hself', hself', inner_add_right, inner_add_left, inner_add_left,
    real_inner_comm u v] at h4
  linarith

end manifold

end IsNormalCoset
