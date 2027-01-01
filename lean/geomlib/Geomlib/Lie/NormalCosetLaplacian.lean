/-
Copyright (c) 2027 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Lie.NormalCosetCurvature
import Geomlib.Manifold.Riemannian.Einstein
import Geomlib.Manifold.Riemannian.GradientMean
import Geomlib.Manifold.Riemannian.HessianRiccati
import Geomlib.Spectral.Smooth

/-!
# The Laplacian of a normal homogeneous space

`B = G / H` is a normal homogeneous space, and `𝔤 = F₁ × F₂` is the Lie algebra of `G`, where `F₂`
is that of `H`. The Laplacian of `B` is the Casimir operator of `G`: the sum of the second
derivatives in the directions of an orthonormal basis of `𝔤`. So the coefficients of the
representations of `G` are eigenfunctions. The square of the adjoint representation gives an upper
bound of the first eigenvalue.

## Main definitions

* `HasSecondDerivAtZero f a`: the function `f` of a real variable has the second derivative `a` at
  `0`.

## Main statements

* `IsNormalCoset.sq_mul_laplaceAt`: `c² Δf (g H) = ∑ᵢ d²/dt² f (g exp(t bᵢ) H)` at `t = 0`.
* `IsNormalCoset.exists_riemannianStructure`: the Riemannian structure of `B`, with the Ricci
  curvature, the Laplacian, and the smooth maps to `B` and from `B`.
* `IsNormalCoset.isClosedEinstein`: **a compact connected normal homogeneous space with scalar
  Casimir operators is a closed Einstein manifold**.
* `IsNormalCoset.firstEigenvalue_le`: **`λ₁ ≤ 2 (k + k₁ - k₂) / c²`**, where `k`, `k₁` and `k₂` are
  the numbers by which the Casimir operators of `G`, `H` and `H` act on `𝔤`, on `F₁` and on `F₂`.
-/

open Set Filter Module Bundle Manifold MeasureTheory NormedSpace TensorProduct MetricMeasure
open scoped Manifold Topology ContDiff NNReal ENNReal

noncomputable section

/-! ### The second derivative at `0` -/

/-- The function `f` of a real variable is differentiable near `0` and its derivative has the
derivative `a` at `0`. -/
def HasSecondDerivAtZero (f : ℝ → ℝ) (a : ℝ) : Prop :=
  ∃ f' : ℝ → ℝ, (∀ᶠ t in 𝓝 0, HasDerivAt f (f' t) t) ∧ HasDerivAt f' a 0

namespace HasSecondDerivAtZero

variable {f f₁ : ℝ → ℝ} {a b : ℝ}

/-- The number `a` is `f'' (0)`. -/
theorem deriv_deriv (h : HasSecondDerivAtZero f a) : deriv (deriv f) 0 = a := by
  obtain ⟨f', h1, h2⟩ := h
  exact (h2.congr_of_eventuallyEq (h1.mono fun t ht => ht.deriv)).deriv

/-- The second derivative is unique. -/
theorem unique (h : HasSecondDerivAtZero f a) (h' : HasSecondDerivAtZero f b) : a = b :=
  h.deriv_deriv.symm.trans h'.deriv_deriv

/-- The second derivative of a constant is `0`. -/
theorem const (b : ℝ) : HasSecondDerivAtZero (fun _ => b) 0 :=
  ⟨fun _ => 0, .of_forall fun t => hasDerivAt_const t b, hasDerivAt_const 0 0⟩

/-- The second derivative of `t ↦ a t²` is `2 a`. -/
theorem const_mul_sq (a : ℝ) : HasSecondDerivAtZero (fun t => a * t ^ 2) (2 * a) := by
  refine ⟨fun t => 2 * a * t, .of_forall fun t => ?_, ?_⟩
  · exact ((hasDerivAt_pow 2 t).const_mul a).congr_deriv (by norm_num; ring)
  · simpa using (hasDerivAt_id (0 : ℝ)).const_mul (2 * a)

end HasSecondDerivAtZero

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A]
  {F₁ F₂ : Type*} [NormedAddCommGroup F₁] [InnerProductSpace ℝ F₁] [FiniteDimensional ℝ F₁]
  [NormedAddCommGroup F₂] [InnerProductSpace ℝ F₂] [FiniteDimensional ℝ F₂]
  {G H : Submonoid A} {ι : WithLp 2 (F₁ × F₂) →ₗᵢ[ℝ] A}
  {B : Type*} [MetricSpace B] {c : ℝ≥0} {q : G → B}
  {hG : IsExpChart G ι} {hHG : H ≤ G}
  {Ad : G → WithLp 2 (F₁ × F₂) →ₗᵢ[ℝ] WithLp 2 (F₁ × F₂)}
  {br : WithLp 2 (F₁ × F₂) →ₗ[ℝ] WithLp 2 (F₁ × F₂) →ₗ[ℝ] WithLp 2 (F₁ × F₂)}

namespace IsNormalCoset

/-! ### The Laplacian -/

omit [FiniteDimensional ℝ F₁] [FiniteDimensional ℝ F₂] in
/-- The curves `t ↦ g exp(t y) H`, `y ∈ F₂`, are constant. -/
theorem apply_mul_exp_inr (h : IsNormalCoset hG hHG c q Ad br) (g : G) (t : ℝ) (y : F₂) :
    q (g * hG.map (t • l2Inr F₁ F₂ y)) = q g := by
  refine ((h.isCosetMap.eq_iff _ _).2 ⟨_, h.isExpChart'.exp_mem (t • y), ?_⟩).symm
  change (g : A) * exp (ι (t • l2Inr F₁ F₂ y)) = g * exp (ι (l2Inr F₁ F₂ (t • y)))
  rw [_root_.map_smul (l2Inr F₁ F₂)]

/-- **The Laplacian is the Casimir operator**: `c² Δf (g H)` is the sum of the second derivatives of
`t ↦ f (g exp(t bᵢ) H)` at `0` over an orthonormal basis `bᵢ` of the Lie algebra of `G`. -/
theorem sq_mul_laplaceAt {n : ℕ} [ChartedSpace (EuclideanSpace ℝ (Fin n)) B] [IsManifold (𝓡 n) ∞ B]
    [RiemannianBundle fun x : B => TangentSpace (𝓡 n) x]
    [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      fun x : B => TangentSpace (𝓡 n) x]
    {k₁ : ℝ} {F : B → WithLp 2 (F₁ × F₂) ⊗[ℝ] WithLp 2 (F₁ × F₂)}
    (h : IsNormalCoset hG hHG c q Ad br) (hn : finrank ℝ F₁ = n)
    (hk₁ : 0 < k₁) (hk : ∀ x : F₁,
      ∑ a, ‖br (l2Inr F₁ F₂ (stdOrthonormalBasis ℝ F₂ a)) (l2Inl F₁ F₂ x)‖ ^ 2 = k₁ * ‖x‖ ^ 2)
    (hF : IsIsometricImmersion (𝓡 n) F) (hq : IsOrbitMap q Ad (c / √(2 * k₁)) F) {f : B → ℝ}
    (hf : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) (g : G)
    (D : WithLp 2 (F₁ × F₂) →ₗ[ℝ] WithLp 2 (F₁ × F₂) →ₗ[ℝ] ℝ)
    (hD : ∀ z, HasSecondDerivAtZero (fun t => f (q (g * hG.map (t • z)))) (D z z))
    {κ : Type*} [Fintype κ] (b : OrthonormalBasis κ ℝ (WithLp 2 (F₁ × F₂))) :
    c ^ 2 * laplaceAt (𝓡 n) f (q g) = ∑ i, D (b i) (b i) := by
  have hc : (0 : ℝ) < c := h.pos
  obtain ⟨L, h1, -, -, h2⟩ := h.exists_tangentEquiv_hessAt hn hk₁ hk hF hq g
  let e := stdOrthonormalBasis ℝ F₁
  let f₂ := stdOrthonormalBasis ℝ F₂
  obtain ⟨b', hb'⟩ := exists_orthonormalBasis_tangent hc L h1 e
  have h3 : ∀ i, hessAt (𝓡 n) f (q g) (b' i) (b' i) =
      ((c : ℝ) ^ 2)⁻¹ * D (l2Inl F₁ F₂ (e i)) (l2Inl F₁ F₂ (e i)) := fun i => by
    obtain ⟨f', h4, h5⟩ := hD (l2Inl F₁ F₂ (e i))
    rw [← h2 f hf (e i) f' _ h4 h5, hb']
    simp only [hessAt, _root_.map_smul, real_inner_smul_left, real_inner_smul_right]
    ring
  have h4 : ∀ a, D (l2Inr F₁ F₂ (f₂ a)) (l2Inr F₁ F₂ (f₂ a)) = 0 := fun a => by
    have h5 := hD (l2Inr F₁ F₂ (f₂ a))
    simp only [h.apply_mul_exp_inr] at h5
    exact h5.unique (.const _)
  have h5 : ∀ i, (e.prod f₂) (.inl i) = l2Inl F₁ F₂ (e i) := fun i => by simp [l2Inl_apply]
  have h6 : ∀ a, (e.prod f₂) (.inr a) = l2Inr F₁ F₂ (f₂ a) := fun i => by simp [l2Inr_apply]
  rw [b.sum_apply_apply_eq (e.prod f₂) D, Fintype.sum_sum_type]
  simp only [h5, h6, h4, Finset.sum_const_zero, add_zero]
  rw [laplaceAt_eq_sum_hessAt f b', Finset.sum_congr rfl fun i _ => h3 i, ← Finset.mul_sum]
  field_simp

/-! ### The Riemannian structure -/

/-- **The Riemannian geometry of a normal homogeneous space**: the Riemannian structure for the
given distance, the Ricci curvature, the smooth maps `z ↦ g exp(z) g' H` and
`g H ↦ (Ad g ⊗ Ad g) ∑ fₐ ⊗ fₐ`, and the Laplacian as the Casimir operator. -/
theorem exists_riemannianStructure (h : IsNormalCoset hG hHG c q Ad br) {n : ℕ}
    (hn : finrank ℝ F₁ = n) {k k₁ : ℝ} (hk₁ : 0 < k₁) (hk : ∀ x : F₁,
      ∑ a, ‖br (l2Inr F₁ F₂ (stdOrthonormalBasis ℝ F₂ a)) (l2Inl F₁ F₂ x)‖ ^ 2 = k₁ * ‖x‖ ^ 2)
    (hk' : ∀ z, ∑ i, ‖br (stdOrthonormalBasis ℝ (WithLp 2 (F₁ × F₂)) i) z‖ ^ 2 = k * ‖z‖ ^ 2) :
    ∃ (_ : ChartedSpace (EuclideanSpace ℝ (Fin n)) B) (_ : IsManifold (𝓡 n) ∞ B)
      (_ : RiemannianBundle fun x : B => TangentSpace (𝓡 n) x)
      (_ : IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
        fun x : B => TangentSpace (𝓡 n) x), IsRiemannianManifold (𝓡 n) B ∧
      (∀ (x : B) (u v : TangentSpace (𝓡 n) x),
        ricciAt (𝓡 n) x u v = (k + 2 * k₁) / (4 * c ^ 2) * inner ℝ u v) ∧
      (∀ g g' : G, ContMDiff 𝓘(ℝ, WithLp 2 (F₁ × F₂)) (𝓡 n) ∞ fun z => q (g * hG.map z * g')) ∧
      (∃ F : B → WithLp 2 (F₁ × F₂) ⊗[ℝ] WithLp 2 (F₁ × F₂),
        ContMDiff (𝓡 n) 𝓘(ℝ, WithLp 2 (F₁ × F₂) ⊗[ℝ] WithLp 2 (F₁ × F₂)) ∞ F ∧
          IsOrbitMap q Ad 1 F) ∧
      ∀ f : B → ℝ, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f → ∀ (g : G)
        (D : WithLp 2 (F₁ × F₂) →ₗ[ℝ] WithLp 2 (F₁ × F₂) →ₗ[ℝ] ℝ),
        (∀ z, HasSecondDerivAtZero (fun t => f (q (g * hG.map (t • z)))) (D z z)) →
        c ^ 2 * laplaceAt (𝓡 n) f (q g) =
          ∑ i, D (stdOrthonormalBasis ℝ (WithLp 2 (F₁ × F₂)) i)
            (stdOrthonormalBasis ℝ (WithLp 2 (F₁ × F₂)) i) := by
  obtain ⟨i1, i2, i3, i4, i5, F, hF, hq⟩ := h.exists_isIsometricImmersion hn hk₁ hk
  have hc : (0 : ℝ) < c := h.pos
  have hr : (c / √(2 * k₁) : ℝ) ≠ 0 := (div_pos hc (Real.sqrt_pos.2 (by positivity))).ne'
  refine ⟨i1, i2, i3, i4, i5, h.ricciAt_eq hn hk₁ hk hk' hF hq, h.contMDiff_mul_exp_mul hF hq,
    ⟨fun p => (c / √(2 * k₁) : ℝ)⁻¹ • F p, ?_, fun g => ?_⟩, fun f hf g D hD =>
      h.sq_mul_laplaceAt hn hk₁ hk hF hq hf g D hD _⟩
  · exact (contDiff_const_smul _).contMDiff.comp hF.contMDiff
  · change (c / √(2 * k₁) : ℝ)⁻¹ • F (q g) = _
    rw [hq, smul_smul, inv_mul_cancel₀ hr]

/-- **A compact connected normal homogeneous space with scalar Casimir operators is a closed
Einstein manifold**, with the constant `(k + 2 k₁) / (4 c²)`. -/
theorem isClosedEinstein [CompactSpace B] [ConnectedSpace B]
    (h : IsNormalCoset hG hHG c q Ad br) {n : ℕ}
    (hn : finrank ℝ F₁ = n) {k k₁ : ℝ} (hk₁ : 0 < k₁) (hk : ∀ x : F₁,
      ∑ a, ‖br (l2Inr F₁ F₂ (stdOrthonormalBasis ℝ F₂ a)) (l2Inl F₁ F₂ x)‖ ^ 2 = k₁ * ‖x‖ ^ 2)
    (hk' : ∀ z, ∑ i, ‖br (stdOrthonormalBasis ℝ (WithLp 2 (F₁ × F₂)) i) z‖ ^ 2 = k * ‖z‖ ^ 2) :
    IsClosedEinstein n ((k + 2 * k₁) / (4 * c ^ 2)) B := by
  obtain ⟨i1, i2, i3, i4, i5, h1, -⟩ := h.exists_riemannianStructure hn hk₁ hk hk'
  exact ⟨inferInstance, inferInstance, i1, i2, i3, i4, i5, h1⟩

/-! ### An eigenfunction -/

omit [FiniteDimensional ℝ F₁] in
/-- The inner product of `∑ fₐ ⊗ fₐ` and `u ⊗ v` is that of the components of `u`, `v` in `F₂`. -/
theorem inner_isotropyTensor_tmul (u v : WithLp 2 (F₁ × F₂)) :
    (inner ℝ (isotropyTensor F₁ F₂) (u ⊗ₜ[ℝ] v) : ℝ) = inner ℝ u.snd v.snd := by
  rw [isotropyTensor, sum_inner, ← (stdOrthonormalBasis ℝ F₂).sum_inner_mul_inner]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [inner_tmul, inner_l2Inr_left, inner_l2Inr_left, real_inner_comm]

/-- `∑ᵢ |[bᵢ, z]₂|² = ∑ₐ |[fₐ, z]|²` for orthonormal bases `bᵢ` of `𝔤` and `fₐ` of `F₂`. -/
theorem sum_norm_br_snd (h : IsNormalCoset hG hHG c q Ad br) {κ κ' : Type*} [Fintype κ]
    [Fintype κ'] (b : OrthonormalBasis κ ℝ (WithLp 2 (F₁ × F₂))) (f : OrthonormalBasis κ' ℝ F₂)
    (z : WithLp 2 (F₁ × F₂)) :
    ∑ i, ‖(br (b i) z).snd‖ ^ 2 = ∑ a, ‖br (l2Inr F₁ F₂ (f a)) z‖ ^ 2 := by
  have h1 : ∀ i, ‖(br (b i) z).snd‖ ^ 2 =
      ∑ a, (inner ℝ (br (l2Inr F₁ F₂ (f a)) z) (b i) : ℝ) ^ 2 := fun i => by
    rw [← f.sum_sq_norm_inner_left]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Real.norm_eq_abs, sq_abs, ← inner_l2Inr_right, h.isAdjoint.inner_br_left hG,
      h.isAdjoint.inner_br_left hG, h.isAdjoint.br_swap (b i), inner_neg_right, neg_neg, neg_sq]
  have h2 : ∀ a, ‖br (l2Inr F₁ F₂ (f a)) z‖ ^ 2 =
      ∑ i, (inner ℝ (br (l2Inr F₁ F₂ (f a)) z) (b i) : ℝ) ^ 2 := fun a => by
    rw [← b.sum_sq_norm_inner_left]
    exact Finset.sum_congr rfl fun i _ => by rw [Real.norm_eq_abs, sq_abs]
  simp only [h1, h2]
  exact Finset.sum_comm

/-- The Casimir operator of `G` on the function `z ↦ |z₂|²`, where `z₂` is the component in
`F₂`. -/
theorem sum_inner_tensorBr (h : IsNormalCoset hG hHG c q Ad br) {k k₁ k₂ : ℝ} (hk : ∀ x : F₁,
      ∑ a, ‖br (l2Inr F₁ F₂ (stdOrthonormalBasis ℝ F₂ a)) (l2Inl F₁ F₂ x)‖ ^ 2 = k₁ * ‖x‖ ^ 2)
    (hk₂ : ∀ y : F₂, ∑ a, ‖br (l2Inr F₁ F₂ (stdOrthonormalBasis ℝ F₂ a)) (l2Inr F₁ F₂ y)‖ ^ 2 =
      k₂ * ‖y‖ ^ 2) {κ : Type*} [Fintype κ] (b : OrthonormalBasis κ ℝ (WithLp 2 (F₁ × F₂)))
    (hk' : ∀ z, ∑ i, ‖br (b i) z‖ ^ 2 = k * ‖z‖ ^ 2) (z : WithLp 2 (F₁ × F₂)) :
    ∑ i, (inner ℝ (tensorBr br (b i) (tensorBr br (b i) (isotropyTensor F₁ F₂))) (z ⊗ₜ[ℝ] z) : ℝ) =
      2 * (k₁ * ‖z.fst‖ ^ 2 + k₂ * ‖z.snd‖ ^ 2 - k * ‖z.snd‖ ^ 2) := by
  -- the Casimir operator of `G` as a bilinear form
  have h1 : ∀ z z' : WithLp 2 (F₁ × F₂), ∑ i, (inner ℝ (br (b i) z) (br (b i) z') : ℝ) =
      k * inner ℝ z z' := fun z z' => by
    have h2 := hk' (z + z')
    simp only [_root_.map_add, norm_add_sq_real, Finset.sum_add_distrib, hk', ← Finset.mul_sum]
      at h2
    linarith
  have h2 : ∀ i, (inner ℝ (tensorBr br (b i) (tensorBr br (b i) (isotropyTensor F₁ F₂)))
      (z ⊗ₜ[ℝ] z) : ℝ) = 2 * ‖(br (b i) z).snd‖ ^ 2 -
        2 * inner ℝ (br (b i) z) (br (b i) (l2Inr F₁ F₂ z.snd)) := fun i => by
    have h3 : (inner ℝ (br (b i) (br (b i) z)).snd z.snd : ℝ) =
        -inner ℝ (br (b i) z) (br (b i) (l2Inr F₁ F₂ z.snd)) := by
      rw [← inner_l2Inr_right, h.isAdjoint.inner_br_left hG]
    rw [h.inner_tensorBr_left, h.inner_tensorBr_left, neg_neg]
    simp only [tensorBr_tmul, _root_.map_add, inner_add_right, inner_isotropyTensor_tmul]
    rw [real_inner_comm (br (b i) (br (b i) z)).snd, h3, real_inner_self_eq_norm_sq]
    ring
  -- the Casimir operator of `H`
  have h3 : ∀ a, ‖br (l2Inr F₁ F₂ (stdOrthonormalBasis ℝ F₂ a)) z‖ ^ 2 =
      ‖br (l2Inr F₁ F₂ (stdOrthonormalBasis ℝ F₂ a)) (l2Inl F₁ F₂ z.fst)‖ ^ 2 +
        ‖br (l2Inr F₁ F₂ (stdOrthonormalBasis ℝ F₂ a)) (l2Inr F₁ F₂ z.snd)‖ ^ 2 := fun a => by
    have h4 : (inner ℝ (br (l2Inr F₁ F₂ (stdOrthonormalBasis ℝ F₂ a)) (l2Inl F₁ F₂ z.fst))
        (br (l2Inr F₁ F₂ (stdOrthonormalBasis ℝ F₂ a)) (l2Inr F₁ F₂ z.snd)) : ℝ) = 0 := by
      rw [eq_l2Inl_of_snd_eq_zero (h.br_inr_inl _ z.fst), inner_l2Inl_left, h.br_inr_inr,
        inner_zero_right]
    conv_lhs => rw [← l2Inl_add_l2Inr z, _root_.map_add, norm_add_sq_real, h4]
    ring
  simp only [h2, Finset.sum_sub_distrib, ← Finset.mul_sum, h1,
    h.sum_norm_br_snd b (stdOrthonormalBasis ℝ F₂), h3, Finset.sum_add_distrib, hk, hk₂,
    inner_l2Inr_right, real_inner_self_eq_norm_sq]
  ring

/-- **An upper bound for the first eigenvalue.** The function `g H ↦ |P (Ad g)⁻¹ z|² - a |z|²`,
where `P` is the orthogonal projection to `F₂`, is an eigenfunction with the eigenvalue
`2 (k + k₁ - k₂) / c²`, for the constant `a = k₁ / (k + k₁ - k₂)`. -/
theorem firstEigenvalue_le [CompactSpace B] [Nontrivial F₂] [MeasurableSpace B]
    [BorelSpace B] (h : IsNormalCoset hG hHG c q Ad br) {n : ℕ}
    (hn : finrank ℝ F₁ = n) {k k₁ k₂ : ℝ} (hk₁ : 0 < k₁) (hk : ∀ x : F₁,
      ∑ a, ‖br (l2Inr F₁ F₂ (stdOrthonormalBasis ℝ F₂ a)) (l2Inl F₁ F₂ x)‖ ^ 2 = k₁ * ‖x‖ ^ 2)
    (hk₂ : ∀ y : F₂, ∑ a, ‖br (l2Inr F₁ F₂ (stdOrthonormalBasis ℝ F₂ a)) (l2Inr F₁ F₂ y)‖ ^ 2 =
      k₂ * ‖y‖ ^ 2)
    (hk' : ∀ z, ∑ i, ‖br (stdOrthonormalBasis ℝ (WithLp 2 (F₁ × F₂)) i) z‖ ^ 2 = k * ‖z‖ ^ 2)
    (hlt : k₂ < k) :
    firstEigenvalue (vol n B) ≤ 2 * (k + k₁ - k₂) / c ^ 2 := by
  obtain ⟨i1, i2, i3, i4, i5, -, -, ⟨F, hF, hq⟩, hΔ⟩ := h.exists_riemannianStructure hn hk₁ hk hk'
  have hc : (0 : ℝ) < c := h.pos
  have hK : 0 < k + k₁ - k₂ := by linarith
  obtain ⟨y₀, hy₀⟩ := exists_ne (0 : F₂)
  set z₀ := l2Inr F₁ F₂ y₀ with hz₀
  have hz₀' : ‖z₀‖ = ‖y₀‖ := (l2Inr F₁ F₂).norm_map y₀
  let φ : B → ℝ := fun p => inner ℝ (F p) (z₀ ⊗ₜ[ℝ] z₀)
  have hφ : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ φ :=
    (contDiff_id.inner ℝ contDiff_const).contMDiff.comp hF
  -- the values of `φ` and of its Laplacian at `g H`, where `Ad g z = z₀`
  have h1 : ∀ (g : G) (z : WithLp 2 (F₁ × F₂)), Ad g z = z₀ → φ (q g) = ‖z.snd‖ ^ 2 := by
    intro g z hz
    change (inner ℝ (F (q g)) (z₀ ⊗ₜ[ℝ] z₀) : ℝ) = _
    have h2 : mapIsometry (Ad g) (Ad g) (z ⊗ₜ[ℝ] z) = z₀ ⊗ₜ[ℝ] z₀ := by
      rw [mapIsometry_apply, map_tmul, LinearIsometry.coe_toLinearMap, hz]
    rw [hq, one_smul, ← h2, LinearIsometry.inner_map_map, inner_isotropyTensor_tmul,
      real_inner_self_eq_norm_sq]
  have h2 : ∀ (g : G) (z : WithLp 2 (F₁ × F₂)), Ad g z = z₀ → c ^ 2 * laplaceAt (𝓡 n) φ (q g) =
      2 * (k₁ * ‖z.fst‖ ^ 2 + k₂ * ‖z.snd‖ ^ 2 - k * ‖z.snd‖ ^ 2) := by
    intro g z hz
    have h2 : mapIsometry (Ad g) (Ad g) (z ⊗ₜ[ℝ] z) = z₀ ⊗ₜ[ℝ] z₀ := by
      rw [mapIsometry_apply, map_tmul, LinearIsometry.coe_toLinearMap, hz]
    let D : WithLp 2 (F₁ × F₂) →ₗ[ℝ] WithLp 2 (F₁ × F₂) →ₗ[ℝ] ℝ := LinearMap.mk₂ ℝ
      (fun x y => inner ℝ (tensorBr br x (tensorBr br y (isotropyTensor F₁ F₂))) (z ⊗ₜ[ℝ] z))
      (fun x x' y => by rw [tensorBr_add, _root_.add_apply, inner_add_left])
      (fun r x y => by rw [tensorBr_smul, _root_.smul_apply, real_inner_smul_left, smul_eq_mul])
      (fun x y y' => by rw [tensorBr_add, _root_.add_apply, _root_.map_add, inner_add_left])
      (fun r x y => by
        rw [tensorBr_smul, _root_.smul_apply, _root_.map_smul, real_inner_smul_left, smul_eq_mul])
    have h3 : ∀ x, HasSecondDerivAtZero (fun t => φ (q (g * hG.map (t • x)))) (D x x) := by
      intro x
      have h4 : ∀ {f : ℝ → WithLp 2 (F₁ × F₂) ⊗[ℝ] WithLp 2 (F₁ × F₂)}
          {f' : WithLp 2 (F₁ × F₂) ⊗[ℝ] WithLp 2 (F₁ × F₂)} {t : ℝ}, HasDerivAt f f' t →
          HasDerivAt (fun t => (inner ℝ (f t) (z₀ ⊗ₜ[ℝ] z₀) : ℝ)) (inner ℝ f' (z₀ ⊗ₜ[ℝ] z₀)) t :=
        fun {f f' t} hf => by
          simpa using hf.inner ℝ (hasDerivAt_const t (z₀ ⊗ₜ[ℝ] z₀))
      refine ⟨_, .of_forall fun t => h4 (h.hasDerivAt_orbitMap hq g x t),
        (h4 (hasDerivAt_deriv_orbitMap 1 g x x)).congr_deriv ?_⟩
      rw [one_smul, ← h2, LinearIsometry.inner_map_map]
      rfl
    rw [hΔ φ hφ g D h3]
    exact h.sum_inner_tensorBr hk hk₂ (stdOrthonormalBasis ℝ (WithLp 2 (F₁ × F₂))) hk' z
  have h3 : ∀ p, c ^ 2 * laplaceAt (𝓡 n) φ p = 2 * (k₁ * ‖y₀‖ ^ 2 - (k + k₁ - k₂) * φ p) := by
    intro p
    obtain ⟨g, rfl⟩ := h.surjective p
    obtain ⟨g', hg, -⟩ := h.isIsometricGroup.exists_inv' g
    have h4 := h.isAdjoint.ad_ad_of_mul_eq_one h.isIsometricGroup hg z₀
    have h5 : ‖y₀‖ ^ 2 = ‖(Ad g' z₀).fst‖ ^ 2 + ‖(Ad g' z₀).snd‖ ^ 2 := by
      rw [← WithLp.prod_norm_sq_eq_of_L2, LinearIsometry.norm_map, hz₀']
    rw [h2 g _ h4, h1 g _ h4, h5]
    ring
  -- the eigenfunction
  have := IsContMDiffRiemannianBundle.of_le (IB := 𝓡 n) (F := EuclideanSpace ℝ (Fin n))
    (E := fun x : B => TangentSpace (𝓡 n) x) (n := ∞) (n' := 1) (by simp)
  refine firstEigenvalue_le_of_eigenfunction
    (u := fun p => k₁ / (k + k₁ - k₂) * ‖y₀‖ ^ 2 - 1 * φ p)
    (contMDiff_const.sub (contMDiff_const.mul hφ)) (by positivity) (fun p => ?_) fun h0 => ?_
  · rw [laplaceAt_const_sub_mul hφ]
    have h4 := h3 p
    field_simp
    linarith
  · have h4 := congrFun h0 (q 1)
    have h5 := h1 1 z₀ (h.isAdjoint.ad_one z₀)
    have h6 : 0 < ‖y₀‖ ^ 2 := by positivity
    rw [hz₀, l2Inr_snd] at h5
    simp only [h5, Pi.zero_apply] at h4
    have h7 : k₁ / (k + k₁ - k₂) < 1 := (div_lt_one hK).2 (by linarith)
    nlinarith

end IsNormalCoset
