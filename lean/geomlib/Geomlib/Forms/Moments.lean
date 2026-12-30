/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Forms.Bidegree
import Geomlib.Forms.ProductTest

/-!
# Moments of forms on a vector space

The *moment* of a form `α` on `E` with values in a Hilbert space `F` is the integral
`∫ k(y) ⟨f, α(y)(a₁, …, a_n)⟩ dy`, for a function `k`, vectors `a_i` of `E` and `f ∈ F`. The weak
exterior derivative is an equation between moments. On a product `E' × E` it is enough to use
functions `χ(s) φ(t)` and tuples of vectors `(b₁, 0), …, (b_q, 0), (0, a₁), …, (0, a_p)`.

## Main definitions

* `formMoment 𝕜 μ k a f α`: the moment.
* `prodTuple h b a`: the tuple `(b₁, 0), …, (b_q, 0), (0, a₁), …, (0, a_p)`.

## Main results

* `hasWeakExtDeriv_iff_formMoment`: the weak exterior derivative as an equation between moments; for
  scalar forms `hasWeakExtDeriv_iff_formMoment_one`.
* `hasWeakExtDeriv_iff_prod`: the same on a product, with functions `χ(s) φ(t)`.
* `integral_inner_oneWedge_left`, `integral_inner_oneWedge_right`: the two parts of the moment of
  `d(χφ) ∧ α`; the second part has the sign `(-1) ^ q`.
-/

open Set Filter MeasureTheory
open ContinuousAlternatingMap (oneWedge oneWedgeL)
open scoped Topology ENNReal InnerProductSpace ComplexConjugate

local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

/-! ### Moments -/

section flat

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] (𝕜 : Type*) [RCLike 𝕜] [InnerProductSpace 𝕜 F]
  {n : ℕ}

/-- The moment `∫ k(y) ⟨f, α(y)(a)⟩ dμ(y)` of a form `α`. -/
noncomputable def formMoment (μ : Measure E) (k : E → ℝ) (a : Fin n → E) (f : F)
    (α : E → E [⋀^Fin n]→L[ℝ] F) : 𝕜 :=
  ∫ y, k y • ⟪f, α y a⟫_𝕜 ∂μ

variable {𝕜} {μ : Measure E} {U : Set E} {k : E → ℝ} {f : F}

variable [IsScalarTower ℝ 𝕜 F] [OpensMeasurableSpace E]

variable (𝕜) in
/-- The functional `α ↦ ⟨f, α(a)⟩` as a continuous linear map over `ℝ`. -/
private noncomputable def evalInner (a : Fin n → E) (f : F) : (E [⋀^Fin n]→L[ℝ] F) →L[ℝ] 𝕜 :=
  ((innerSL 𝕜 f).restrictScalars ℝ) ∘L ContinuousAlternatingMap.apply ℝ E F a

omit [MeasurableSpace E] [OpensMeasurableSpace E] in
private theorem evalInner_apply (a : Fin n → E) (f : F) (α : E [⋀^Fin n]→L[ℝ] F) :
    evalInner 𝕜 a f α = ⟪f, α a⟫_𝕜 := rfl

theorem integrable_formMoment {α : E → E [⋀^Fin n]→L[ℝ] F} (hα : LocallyIntegrableOn α U μ)
    (hk : Continuous k) (hkc : HasCompactSupport k) (hkU : tsupport k ⊆ U) (a : Fin n → E) (f : F) :
    Integrable (fun y => k y • ⟪f, α y a⟫_𝕜) μ :=
  ((evalInner 𝕜 a f).integrable_comp
    (hα.integrable_bilin (ContinuousLinearMap.lsmul ℝ ℝ) hk hkc hkU)).congr
    (ae_of_all _ fun y => (evalInner 𝕜 a f).map_smul (k y) (α y))

/-- The moment of `dφ ∧ α`. -/
theorem integral_inner_oneWedge_fderiv {α : E → E [⋀^Fin n]→L[ℝ] F}
    (hα : LocallyIntegrableOn α U μ) {φ : E → ℝ} (hφ : IsTestFunction U φ) (a : Fin (n + 1) → E)
    (f : F) : ∫ y, ⟪f, oneWedge (fderiv ℝ φ y) (α y) a⟫_𝕜 ∂μ = ∑ i : Fin (n + 1),
      (-1 : 𝕜) ^ (i : ℕ) * formMoment 𝕜 μ (fun y => fderiv ℝ φ y (a i)) (i.removeNth a) f α := by
  have h1 (i : Fin (n + 1)) := integrable_formMoment (𝕜 := 𝕜) hα
    (hφ.fderiv_apply (a i)).contDiff.continuous (hφ.fderiv_apply (a i)).hasCompactSupport
    (hφ.fderiv_apply (a i)).tsupport_subset (i.removeNth a) f
  simp only [formMoment, ← integral_const_mul]
  rw [← integral_finsetSum _ fun i _ => (h1 i).const_mul _]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  change evalInner 𝕜 a f (oneWedge (fderiv ℝ φ y) (α y)) = _
  rw [evalInner_apply, ContinuousAlternatingMap.oneWedge_apply, inner_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h2 := (evalInner 𝕜 (i.removeNth a) f).map_smul (fderiv ℝ φ y (a i)) (α y)
  have h3 := map_zsmul (innerSL 𝕜 f) ((-1) ^ (i : ℕ))
    (fderiv ℝ φ y (a i) • α y (i.removeNth a))
  refine h3.trans ?_
  rw [zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]
  exact congrArg _ h2

variable [CompleteSpace F]

/-- **The weak exterior derivative is an equation between moments.** -/
theorem hasWeakExtDeriv_iff_formMoment [μ.IsAddHaarMeasure] {α : E → E [⋀^Fin n]→L[ℝ] F}
    {β : E → E [⋀^Fin (n + 1)]→L[ℝ] F} (hU : IsOpen U) (hα : LocallyIntegrableOn α U μ)
    (hβ : LocallyIntegrableOn β U μ) : HasWeakExtDeriv U α β μ ↔
      ∀ φ, IsTestFunction U φ → ∀ (a : Fin (n + 1) → E) (f : F), formMoment 𝕜 μ φ a f β =
        -∑ i : Fin (n + 1), (-1 : 𝕜) ^ (i : ℕ) *
          formMoment 𝕜 μ (fun y => fderiv ℝ φ y (a i)) (i.removeNth a) f α := by
  have h1 {φ : E → ℝ} (hφ : IsTestFunction U φ) (a : Fin (n + 1) → E) (f : F) :
      ⟪f, (∫ y, φ y • β y ∂μ) a⟫_𝕜 = formMoment 𝕜 μ φ a f β := by
    refine ((evalInner 𝕜 a f).integral_comp_comm (HasWeakExtDeriv.integrable_smul hβ hφ)).symm.trans
      (integral_congr_ae (ae_of_all _ fun y => ?_))
    exact (evalInner 𝕜 a f).map_smul (φ y) (β y)
  have h2 {φ : E → ℝ} (hφ : IsTestFunction U φ) (a : Fin (n + 1) → E) (f : F) :
      ⟪f, (∫ y, oneWedge (fderiv ℝ φ y) (α y) ∂μ) a⟫_𝕜 = ∑ i : Fin (n + 1), (-1 : 𝕜) ^ (i : ℕ) *
        formMoment 𝕜 μ (fun y => fderiv ℝ φ y (a i)) (i.removeNth a) f α := by
    rw [← integral_inner_oneWedge_fderiv hα hφ]
    exact ((evalInner 𝕜 a f).integral_comp_comm (HasWeakExtDeriv.integrable_oneWedge hα hφ)).symm
  constructor
  · intro h φ hφ a f
    rw [← h1 hφ, h.integral_smul_eq φ hφ, neg_apply, inner_neg_right,
      h2 hφ]
  · refine fun h => ⟨hU, hα, hβ, fun φ hφ => ?_⟩
    ext a
    refine ext_inner_left 𝕜 fun f => ?_
    rw [h1 hφ, h φ hφ, neg_apply, inner_neg_right, h2 hφ]

/-- A locally integrable form whose moments with test functions are zero is zero. -/
theorem ae_eq_zero_of_formMoment [BorelSpace E] [FiniteDimensional ℝ E]
    {α : E → E [⋀^Fin n]→L[ℝ] F} (hU : IsOpen U) (hα : LocallyIntegrableOn α U μ)
    (h : ∀ φ, IsTestFunction U φ → ∀ (a : Fin n → E) (f : F), formMoment 𝕜 μ φ a f α = 0) :
    ∀ᵐ y ∂μ, y ∈ U → α y = 0 := by
  refine hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero hα fun φ h1 h2 h3 => ?_
  have hφ : IsTestFunction U φ := ⟨h1, h2, h3⟩
  ext a
  refine ext_inner_left 𝕜 fun f => ?_
  rw [zero_apply, inner_zero_right, ← h φ hφ a f]
  refine ((evalInner 𝕜 a f).integral_comp_comm (HasWeakExtDeriv.integrable_smul hα hφ)).symm.trans
    (integral_congr_ae (ae_of_all _ fun y => ?_))
  exact (evalInner 𝕜 a f).map_smul (φ y) (α y)

omit [OpensMeasurableSpace E] in
/-- For scalar forms it is enough to take the vector `1`. -/
theorem formMoment_eq_mul_one {α : E → E [⋀^Fin n]→L[ℝ] 𝕜} (a : Fin n → E) (c : 𝕜) :
    formMoment 𝕜 μ k a c α = conj c * formMoment 𝕜 μ k a 1 α := by
  rw [formMoment, formMoment, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only [RCLike.inner_apply, map_one, mul_one, mul_smul_comm]
  rw [mul_comm]

/-- **The weak exterior derivative of scalar forms as an equation between moments.** -/
theorem hasWeakExtDeriv_iff_formMoment_one [μ.IsAddHaarMeasure] {α : E → E [⋀^Fin n]→L[ℝ] 𝕜}
    {β : E → E [⋀^Fin (n + 1)]→L[ℝ] 𝕜} (hU : IsOpen U) (hα : LocallyIntegrableOn α U μ)
    (hβ : LocallyIntegrableOn β U μ) : HasWeakExtDeriv U α β μ ↔
      ∀ φ, IsTestFunction U φ → ∀ a : Fin (n + 1) → E, formMoment 𝕜 μ φ a 1 β =
        -∑ i : Fin (n + 1), (-1 : 𝕜) ^ (i : ℕ) *
          formMoment 𝕜 μ (fun y => fderiv ℝ φ y (a i)) (i.removeNth a) 1 α := by
  rw [hasWeakExtDeriv_iff_formMoment (𝕜 := 𝕜) hU hα hβ]
  refine ⟨fun h φ hφ a => h φ hφ a 1, fun h φ hφ a c => ?_⟩
  rw [formMoment_eq_mul_one, h φ hφ a, mul_neg, Finset.mul_sum]
  refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
  rw [formMoment_eq_mul_one _ c, mul_left_comm]

end flat

/-! ### Moments on a product -/

section prod

variable {E' E F : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup E]
  [NormedSpace ℝ E] {n p q : ℕ}

/-- The tuple `(b₁, 0), …, (b_q, 0), (0, a₁), …, (0, a_p)` of vectors of `E' × E`. -/
def prodTuple (h : q + p = n) (b : Fin q → E') (a : Fin p → E) (l : Fin n) : E' × E :=
  Fin.append (fun i => ((b i, 0) : E' × E)) (fun i => ((0, a i) : E' × E)) (Fin.cast h.symm l)

variable [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem bidegree_inl_inr_apply (h : q + p = n) (α : (E' × E) [⋀^Fin n]→L[ℝ] F) (b : Fin q → E')
    (a : Fin p → E) : α.bidegree (ContinuousLinearMap.inl ℝ E' E) (ContinuousLinearMap.inr ℝ E' E)
      h b a = α (prodTuple h b a) :=
  ContinuousAlternatingMap.bidegree_apply_apply _ _ _ _ _ _

/-- A form on `E' × E` is determined by its values on the tuples `prodTuple h b a`. -/
theorem ext_prodTuple {α β : (E' × E) [⋀^Fin n]→L[ℝ] F}
    (h : ∀ q p (h : q + p = n) (b : Fin q → E') (a : Fin p → E),
      α (prodTuple h b a) = β (prodTuple h b a)) : α = β := by
  refine ContinuousAlternatingMap.ext_bidegree (j := ContinuousLinearMap.inl ℝ E' E)
    (i := ContinuousLinearMap.inr ℝ E' E) (fun u => ⟨u.1, u.2, by simp⟩) fun q p hqp => ?_
  ext b a
  rw [bidegree_inl_inr_apply, bidegree_inl_inr_apply, h]

/-- A linear form in the first variable. -/
theorem oneWedge_fst_prodTuple (ℓ : E' →L[ℝ] ℝ) (h : q + 1 + p = n + 1) (h' : q + p = n)
    (α : (E' × E) [⋀^Fin n]→L[ℝ] F) (b : Fin (q + 1) → E') (a : Fin p → E) :
    oneWedge (ℓ ∘L ContinuousLinearMap.fst ℝ E' E) α (prodTuple h b a) =
      ∑ i : Fin (q + 1), (-1) ^ (i : ℕ) • ℓ (b i) • α (prodTuple h' (i.removeNth b) a) := by
  rw [← bidegree_inl_inr_apply, ContinuousAlternatingMap.bidegree_oneWedge_left _ _ (by ext; simp)
    h h', ContinuousAlternatingMap.oneWedge_apply]
  have h1 := map_sum (ContinuousAlternatingMap.apply ℝ E F a) (fun i : Fin (q + 1) =>
    (-1) ^ (i : ℕ) • ((ℓ ∘L ContinuousLinearMap.fst ℝ E' E) ∘L ContinuousLinearMap.inl ℝ E' E)
      (b i) • α.bidegree (ContinuousLinearMap.inl ℝ E' E) (ContinuousLinearMap.inr ℝ E' E) h'
        (i.removeNth b)) Finset.univ
  refine h1.trans (Finset.sum_congr rfl fun i _ => ?_)
  rw [map_zsmul, map_smul]
  exact congrArg _ (congrArg _ (bidegree_inl_inr_apply h' α _ a))

theorem oneWedge_fst_prodTuple_zero (ℓ : E' →L[ℝ] ℝ) (h : 0 + p = n + 1)
    (α : (E' × E) [⋀^Fin n]→L[ℝ] F) (b : Fin 0 → E') (a : Fin p → E) :
    oneWedge (ℓ ∘L ContinuousLinearMap.fst ℝ E' E) α (prodTuple h b a) = 0 := by
  rw [← bidegree_inl_inr_apply,
    ContinuousAlternatingMap.bidegree_oneWedge_left_zero _ _ (by ext; simp)]
  rfl

/-- A linear form in the second variable: there is the sign `(-1) ^ q`. -/
theorem oneWedge_snd_prodTuple (ℓ : E →L[ℝ] ℝ) (h : q + (p + 1) = n + 1) (h' : q + p = n)
    (α : (E' × E) [⋀^Fin n]→L[ℝ] F) (b : Fin q → E') (a : Fin (p + 1) → E) :
    oneWedge (ℓ ∘L ContinuousLinearMap.snd ℝ E' E) α (prodTuple h b a) = (-1 : ℝ) ^ q •
      ∑ i : Fin (p + 1), (-1) ^ (i : ℕ) • ℓ (a i) • α (prodTuple h' b (i.removeNth a)) := by
  rw [← bidegree_inl_inr_apply, ContinuousAlternatingMap.bidegree_oneWedge_right _ _ (by ext; simp)
    h h', smul_apply, ContinuousAlternatingMap.oneWedge_apply]
  refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
  rw [bidegree_inl_inr_apply h' α b]
  rfl

theorem oneWedge_snd_prodTuple_zero (ℓ : E →L[ℝ] ℝ) (h : q + 0 = n + 1)
    (α : (E' × E) [⋀^Fin n]→L[ℝ] F) (b : Fin q → E') (a : Fin 0 → E) :
    oneWedge (ℓ ∘L ContinuousLinearMap.snd ℝ E' E) α (prodTuple h b a) = 0 := by
  rw [← bidegree_inl_inr_apply,
    ContinuousAlternatingMap.bidegree_oneWedge_right_zero _ _ (by ext; simp)]
  rfl

/-! ### Test functions of product type -/

variable {O : Set E'} {B : Set E} {χ : E' → ℝ} {φ : E → ℝ}

theorem IsTestFunction.prod (hχ : IsTestFunction O χ) (hφ : IsTestFunction B φ) :
    IsTestFunction (O ×ˢ B) fun z : E' × E => χ z.1 * φ z.2 := by
  have h1 : Function.support (fun z : E' × E => χ z.1 * φ z.2) =
      Function.support χ ×ˢ Function.support φ := by
    ext z
    simp
  have h2 : tsupport (fun z : E' × E => χ z.1 * φ z.2) = tsupport χ ×ˢ tsupport φ := by
    rw [tsupport, h1, closure_prod_eq]
    rfl
  refine ⟨(hχ.contDiff.comp contDiff_fst).mul (hφ.contDiff.comp contDiff_snd), ?_,
    h2 ▸ prod_mono hχ.tsupport_subset hφ.tsupport_subset⟩
  rw [HasCompactSupport, h2]
  exact hχ.hasCompactSupport.prod hφ.hasCompactSupport

theorem fderiv_mul_prod (hχ : IsTestFunction O χ) (hφ : IsTestFunction B φ) (z : E' × E) :
    fderiv ℝ (fun z : E' × E => χ z.1 * φ z.2) z =
      φ z.2 • (fderiv ℝ χ z.1 ∘L ContinuousLinearMap.fst ℝ E' E) +
        χ z.1 • (fderiv ℝ φ z.2 ∘L ContinuousLinearMap.snd ℝ E' E) := by
  have h1 := ((hχ.contDiff.differentiable (by simp)).differentiableAt (x := z.1)).hasFDerivAt.comp z
    (hasFDerivAt_fst (𝕜 := ℝ) (p := z))
  have h2 := ((hφ.contDiff.differentiable (by simp)).differentiableAt (x := z.2)).hasFDerivAt.comp z
    (hasFDerivAt_snd (𝕜 := ℝ) (p := z))
  rw [add_comm]
  exact (h1.mul h2).fderiv

end prod

section integral

variable {E' E F : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [MeasurableSpace E']
  [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] {n p q : ℕ}
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {𝕜 : Type*} [RCLike 𝕜] [InnerProductSpace 𝕜 F]
  [IsScalarTower ℝ 𝕜 F] [OpensMeasurableSpace (E' × E)] {O : Set E'} {B : Set E} {χ : E' → ℝ}
  {φ : E → ℝ} {lam : Measure (E' × E)} {α : E' × E → (E' × E) [⋀^Fin n]→L[ℝ] F}

omit [MeasurableSpace E'] [MeasurableSpace E] [OpensMeasurableSpace (E' × E)] in
private theorem inner_smul_sign_smul (f x : F) (i : ℕ) (r s : ℝ) :
    ⟪f, r • (-1) ^ i • s • x⟫_𝕜 = (-1 : 𝕜) ^ i * ((s * r) • ⟪f, x⟫_𝕜) := by
  have h1 := ((innerSL 𝕜 f).restrictScalars ℝ).map_smul (s * r) x
  have h2 := map_zsmul (innerSL 𝕜 f) ((-1) ^ i) ((s * r) • x)
  rw [smul_comm r, smul_smul, mul_comm r]
  refine h2.trans ?_
  rw [zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]
  exact congrArg _ h1

/-- **The first part of the moment of `d(χφ) ∧ α`**: the derivatives of `χ`. -/
theorem integral_inner_oneWedge_left (hα : LocallyIntegrableOn α (O ×ˢ B) lam)
    (hχ : IsTestFunction O χ) (hφ : IsTestFunction B φ) (h : q + 1 + p = n + 1) (h' : q + p = n)
    (b : Fin (q + 1) → E') (a : Fin p → E) (f : F) :
    ∫ z, ⟪f, oneWedge (φ z.2 • (fderiv ℝ χ z.1 ∘L ContinuousLinearMap.fst ℝ E' E)) (α z)
      (prodTuple h b a)⟫_𝕜 ∂lam = ∑ i : Fin (q + 1), (-1 : 𝕜) ^ (i : ℕ) *
        formMoment 𝕜 lam (fun z => fderiv ℝ χ z.1 (b i) * φ z.2)
          (prodTuple h' (i.removeNth b) a) f α := by
  have h1 (i : Fin (q + 1)) : Integrable (fun z => (fderiv ℝ χ z.1 (b i) * φ z.2) •
      ⟪f, α z (prodTuple h' (i.removeNth b) a)⟫_𝕜) lam :=
    have h2 := (hχ.fderiv_apply (b i)).prod hφ
    integrable_formMoment hα h2.contDiff.continuous h2.hasCompactSupport h2.tsupport_subset _ f
  simp only [formMoment, ← integral_const_mul]
  rw [← integral_finsetSum _ fun i _ => (h1 i).const_mul _]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only [ContinuousAlternatingMap.smul_oneWedge, smul_apply, oneWedge_fst_prodTuple _ h h',
    Finset.smul_sum, inner_sum]
  exact Finset.sum_congr rfl fun i _ => inner_smul_sign_smul f _ i _ _

omit [IsScalarTower ℝ 𝕜 F] [OpensMeasurableSpace (E' × E)] in
/-- For `q = 0` there is no derivative of `χ`. -/
theorem integral_inner_oneWedge_left_zero (h : 0 + p = n + 1) (b : Fin 0 → E') (a : Fin p → E)
    (f : F) : ∫ z, ⟪f, oneWedge (φ z.2 • (fderiv ℝ χ z.1 ∘L ContinuousLinearMap.fst ℝ E' E)) (α z)
      (prodTuple h b a)⟫_𝕜 ∂lam = 0 := by
  refine (integral_congr_ae (ae_of_all _ fun z => ?_)).trans (integral_zero _ _)
  simp only [ContinuousAlternatingMap.smul_oneWedge, smul_apply, oneWedge_fst_prodTuple_zero,
    smul_zero, inner_zero_right]

/-- **The second part of the moment of `d(χφ) ∧ α`**: the derivatives of `φ`, with the sign
`(-1) ^ q`. -/
theorem integral_inner_oneWedge_right (hα : LocallyIntegrableOn α (O ×ˢ B) lam)
    (hχ : IsTestFunction O χ) (hφ : IsTestFunction B φ) (h : q + (p + 1) = n + 1) (h' : q + p = n)
    (b : Fin q → E') (a : Fin (p + 1) → E) (f : F) :
    ∫ z, ⟪f, oneWedge (χ z.1 • (fderiv ℝ φ z.2 ∘L ContinuousLinearMap.snd ℝ E' E)) (α z)
      (prodTuple h b a)⟫_𝕜 ∂lam = (-1 : 𝕜) ^ q * ∑ i : Fin (p + 1), (-1 : 𝕜) ^ (i : ℕ) *
        formMoment 𝕜 lam (fun z => χ z.1 * fderiv ℝ φ z.2 (a i))
          (prodTuple h' b (i.removeNth a)) f α := by
  have h1 (i : Fin (p + 1)) : Integrable (fun z => (χ z.1 * fderiv ℝ φ z.2 (a i)) •
      ⟪f, α z (prodTuple h' b (i.removeNth a))⟫_𝕜) lam :=
    have h2 := hχ.prod (hφ.fderiv_apply (a i))
    integrable_formMoment hα h2.contDiff.continuous h2.hasCompactSupport h2.tsupport_subset _ f
  simp only [formMoment, ← integral_const_mul]
  rw [← integral_finsetSum _ fun i _ => (h1 i).const_mul _, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only [ContinuousAlternatingMap.smul_oneWedge, smul_apply, oneWedge_snd_prodTuple _ h h',
    smul_comm (χ z.1)]
  have h3 := ((innerSL 𝕜 f).restrictScalars ℝ).map_smul ((-1 : ℝ) ^ q) (χ z.1 •
    ∑ i : Fin (p + 1), (-1) ^ (i : ℕ) • fderiv ℝ φ z.2 (a i) •
      α z (prodTuple h' b (i.removeNth a)))
  refine h3.trans ?_
  rw [RCLike.real_smul_eq_coe_mul, RCLike.ofReal_pow, RCLike.ofReal_neg, RCLike.ofReal_one]
  refine congrArg _ ?_
  rw [Finset.smul_sum]
  refine (inner_sum _ _ _).trans (Finset.sum_congr rfl fun i _ => ?_)
  rw [mul_comm (χ z.1)]
  exact inner_smul_sign_smul f _ i _ _

omit [IsScalarTower ℝ 𝕜 F] [OpensMeasurableSpace (E' × E)] in
/-- For `p = 0` there is no derivative of `φ`. -/
theorem integral_inner_oneWedge_right_zero (h : q + 0 = n + 1) (b : Fin q → E') (a : Fin 0 → E)
    (f : F) : ∫ z, ⟪f, oneWedge (χ z.1 • (fderiv ℝ φ z.2 ∘L ContinuousLinearMap.snd ℝ E' E)) (α z)
      (prodTuple h b a)⟫_𝕜 ∂lam = 0 := by
  refine (integral_congr_ae (ae_of_all _ fun z => ?_)).trans (integral_zero _ _)
  simp only [ContinuousAlternatingMap.smul_oneWedge, smul_apply, oneWedge_snd_prodTuple_zero,
    smul_zero, inner_zero_right]

/-- The moment of `d(χφ) ∧ α` is the sum of the two parts. -/
theorem integral_inner_oneWedge_fderiv_mul (hα : LocallyIntegrableOn α (O ×ˢ B) lam)
    (hχ : IsTestFunction O χ) (hφ : IsTestFunction B φ) (v : Fin (n + 1) → E' × E) (f : F) :
    ∫ z, ⟪f, oneWedge (fderiv ℝ (fun z : E' × E => χ z.1 * φ z.2) z) (α z) v⟫_𝕜 ∂lam =
      ∫ z, ⟪f, oneWedge (φ z.2 • (fderiv ℝ χ z.1 ∘L ContinuousLinearMap.fst ℝ E' E))
        (α z) v⟫_𝕜 ∂lam +
      ∫ z, ⟪f, oneWedge (χ z.1 • (fderiv ℝ φ z.2 ∘L ContinuousLinearMap.snd ℝ E' E))
        (α z) v⟫_𝕜 ∂lam := by
  have hc : IsCompact (tsupport χ ×ˢ tsupport φ) := hχ.hasCompactSupport.prod hφ.hasCompactSupport
  have hU : tsupport χ ×ˢ tsupport φ ⊆ O ×ˢ B := prod_mono hχ.tsupport_subset hφ.tsupport_subset
  have h1 {g : E' × E → E' × E →L[ℝ] ℝ} (hg : Continuous g)
      (h0 : ∀ z, z ∉ tsupport χ ×ˢ tsupport φ → g z = 0) :
      Integrable (fun z => ⟪f, oneWedge (g z) (α z) v⟫_𝕜) lam :=
    have h2 : Function.support g ⊆ tsupport χ ×ˢ tsupport φ :=
      fun z hz => by_contra fun hz' => hz (h0 z hz')
    (evalInner 𝕜 v f).integrable_comp (hα.integrable_bilin (oneWedgeL (E' × E) F n) hg
      (HasCompactSupport.intro hc h0) ((closure_minimal h2 hc.isClosed).trans hU))
  have hd1 := hχ.contDiff.continuous_fderiv (by simp)
  have hd2 := hφ.contDiff.continuous_fderiv (by simp)
  rw [← integral_add]
  · refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp only [fderiv_mul_prod hχ hφ, ContinuousAlternatingMap.add_oneWedge, add_apply,
      inner_add_right]
  · refine h1 ((hφ.contDiff.continuous.comp continuous_snd).smul
      ((hd1.comp continuous_fst).clm_comp continuous_const)) fun z hz => ?_
    by_cases hz2 : z.2 ∈ tsupport φ
    · have h3 : fderiv ℝ χ z.1 = 0 := image_eq_zero_of_notMem_tsupport fun h =>
        hz ⟨tsupport_fderiv_subset ℝ h, hz2⟩
      rw [h3, ContinuousLinearMap.zero_comp, smul_zero]
    · rw [image_eq_zero_of_notMem_tsupport hz2, zero_smul]
  · refine h1 ((hχ.contDiff.continuous.comp continuous_fst).smul
      ((hd2.comp continuous_snd).clm_comp continuous_const)) fun z hz => ?_
    by_cases hz1 : z.1 ∈ tsupport χ
    · have h3 : fderiv ℝ φ z.2 = 0 := image_eq_zero_of_notMem_tsupport fun h =>
        hz ⟨hz1, tsupport_fderiv_subset ℝ h⟩
      rw [h3, ContinuousLinearMap.zero_comp, smul_zero]
    · rw [image_eq_zero_of_notMem_tsupport hz1, zero_smul]

/-- **The weak exterior derivative on a product is an equation between moments** with functions
`χ(s) φ(t)` and tuples `(b₁, 0), …, (b_q, 0), (0, a₁), …, (0, a_p)`. -/
theorem hasWeakExtDeriv_iff_prod [FiniteDimensional ℝ E'] [BorelSpace E'] [FiniteDimensional ℝ E]
    [BorelSpace E] [CompleteSpace F] [lam.IsAddHaarMeasure]
    {β : E' × E → (E' × E) [⋀^Fin (n + 1)]→L[ℝ] F} (hO : IsOpen O) (hB : IsOpen B)
    (hα : LocallyIntegrableOn α (O ×ˢ B) lam) (hβ : LocallyIntegrableOn β (O ×ˢ B) lam) :
    HasWeakExtDeriv (O ×ˢ B) α β lam ↔ ∀ χ φ, IsTestFunction O χ → IsTestFunction B φ →
      ∀ q p (h : q + p = n + 1) (b : Fin q → E') (a : Fin p → E) (f : F),
        formMoment 𝕜 lam (fun z => χ z.1 * φ z.2) (prodTuple h b a) f β =
          -∫ z, ⟪f, oneWedge (fderiv ℝ (fun z : E' × E => χ z.1 * φ z.2) z) (α z)
            (prodTuple h b a)⟫_𝕜 ∂lam := by
  constructor
  · intro h χ φ hχ hφ q p hqp b a f
    rw [integral_inner_oneWedge_fderiv hα (hχ.prod hφ)]
    exact (hasWeakExtDeriv_iff_formMoment (hO.prod hB) hα hβ).1 h _ (hχ.prod hφ) _ f
  · refine fun h => .of_prod hO hB hα hβ fun χ φ hχ hφ => ext_prodTuple fun q p hqp b a => ?_
    refine ext_inner_left 𝕜 fun f => ?_
    have h1 := (evalInner 𝕜 (prodTuple hqp b a) f).integral_comp_comm
      (HasWeakExtDeriv.integrable_smul hβ (hχ.prod hφ))
    have h2 := (evalInner 𝕜 (prodTuple hqp b a) f).integral_comp_comm
      (HasWeakExtDeriv.integrable_oneWedge hα (hχ.prod hφ))
    rw [neg_apply, inner_neg_right]
    refine h1.symm.trans (Eq.trans ?_ ((h χ φ hχ hφ q p hqp b a f).trans (congrArg _ h2)))
    exact integral_congr_ae (ae_of_all _ fun z => (evalInner 𝕜 _ f).map_smul _ _)

end integral
