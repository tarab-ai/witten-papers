/-
Copyright (c) 2027 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Lie.IrreducibleSO3

/-!
# Normal homogeneous spaces: the adjoint representation

`G` is a closed group in a finite-dimensional normed algebra `A`, such that the multiplications by
its elements preserve the norm, and `κ : E → A` is a linear isometry from a Euclidean space onto the
Lie algebra of `G`. In the coordinates `κ` the adjoint representation consists of isometries of `E`.

## Main definitions

* `IsAdjoint G κ Ad br`: `Ad` is the adjoint representation and `br` is the bracket.
* `IsNormalCoset hG hHG c q Ad br`: `q : G → B` is the quotient map to the space `G / H`, with `c`
  times the distance of the cosets, and `F₁ × F₂` is the Lie algebra of `G`, where `F₂` is the Lie
  algebra of `H` and `F₁` is its orthogonal complement.

## Main statements

* `IsAdjoint.ad_exp`: `Ad (exp z) = exp (br z)`.
* `IsAdjoint.inner_br_left`: `⟪[z, x], y⟫ = -⟪x, [z, y]⟫`.
* `IsAdjoint.br_br`: the identity of Jacobi.
* `IsNormalCoset.br_inr_inr`, `IsNormalCoset.br_inr_inl`: the bracket with `F₂` preserves `F₂` and
  `F₁`.
-/

open Set Filter Module NormedSpace
open scoped Topology NNReal ENNReal

noncomputable section

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A]
  {F₁ F₂ : Type*} [NormedAddCommGroup F₁] [InnerProductSpace ℝ F₁] [FiniteDimensional ℝ F₁]
  [NormedAddCommGroup F₂] [InnerProductSpace ℝ F₂] [FiniteDimensional ℝ F₂]
  {G H : Submonoid A} {ι : WithLp 2 (F₁ × F₂) →ₗᵢ[ℝ] A}
  {B : Type*} [MetricSpace B] {c : ℝ≥0} {q : G → B}

/-! ### The two factors -/

section factors

variable {F₁ F₂ : Type*} [NormedAddCommGroup F₁] [InnerProductSpace ℝ F₁] [NormedAddCommGroup F₂]
  [InnerProductSpace ℝ F₂]

/-- The first component of `(x, 0)`. -/
theorem l2Inl_fst (x : F₁) : (l2Inl F₁ F₂ x).fst = x := rfl

/-- The second component of `(x, 0)`. -/
theorem l2Inl_snd (x : F₁) : (l2Inl F₁ F₂ x).snd = 0 := rfl

/-- The first component of `(0, y)`. -/
theorem l2Inr_fst (y : F₂) : (l2Inr F₁ F₂ y).fst = 0 := rfl

/-- The second component of `(0, y)`. -/
theorem l2Inr_snd (y : F₂) : (l2Inr F₁ F₂ y).snd = y := rfl

/-- The inner product with `(x, 0)`. -/
theorem inner_l2Inl_left (x : F₁) (z : WithLp 2 (F₁ × F₂)) :
    (inner ℝ (l2Inl F₁ F₂ x) z : ℝ) = inner ℝ x z.fst := by
  rw [WithLp.prod_inner_apply]
  change inner ℝ x z.fst + inner ℝ (0 : F₂) z.snd = _
  rw [inner_zero_left, add_zero]

/-- The inner product with `(x, 0)`. -/
theorem inner_l2Inl_right (x : F₁) (z : WithLp 2 (F₁ × F₂)) :
    (inner ℝ z (l2Inl F₁ F₂ x) : ℝ) = inner ℝ z.fst x := by
  rw [real_inner_comm, inner_l2Inl_left, real_inner_comm]

/-- The inner product with `(0, y)`. -/
theorem inner_l2Inr_left (y : F₂) (z : WithLp 2 (F₁ × F₂)) :
    (inner ℝ (l2Inr F₁ F₂ y) z : ℝ) = inner ℝ y z.snd := by
  rw [WithLp.prod_inner_apply]
  change inner ℝ (0 : F₁) z.fst + inner ℝ y z.snd = _
  rw [inner_zero_left, zero_add]

/-- The inner product with `(0, y)`. -/
theorem inner_l2Inr_right (y : F₂) (z : WithLp 2 (F₁ × F₂)) :
    (inner ℝ z (l2Inr F₁ F₂ y) : ℝ) = inner ℝ z.snd y := by
  rw [real_inner_comm, inner_l2Inr_left, real_inner_comm]

/-- A point with the second component `0` belongs to the first factor. -/
theorem eq_l2Inl_of_snd_eq_zero {z : WithLp 2 (F₁ × F₂)} (h : z.snd = 0) :
    z = l2Inl F₁ F₂ z.fst := by
  conv_lhs => rw [← l2Inl_add_l2Inr z, h, map_zero, add_zero]

/-- A point with the first component `0` belongs to the second factor. -/
theorem eq_l2Inr_of_fst_eq_zero {z : WithLp 2 (F₁ × F₂)} (h : z.fst = 0) :
    z = l2Inr F₁ F₂ z.snd := by
  conv_lhs => rw [← l2Inl_add_l2Inr z, h, map_zero, zero_add]

end factors

/-! ### The adjoint representation in an exponential chart -/

/-- `Ad` is the adjoint representation of `G` and `br` is the bracket of its Lie algebra, in the
coordinates `ι` of the Lie algebra: `ι (Ad g z) = g (ι z) g⁻¹`, `ι (br x y) = [ι x, ι y]`. -/
structure IsAdjoint {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (G : Submonoid A)
    (ι : E →ₗᵢ[ℝ] A) (Ad : G → E →ₗᵢ[ℝ] E) (br : E →ₗ[ℝ] E →ₗ[ℝ] E) : Prop where
  ad_mul : ∀ (g : G) (z : E), ι (Ad g z) * g = g * ι z
  apply_br : ∀ x y : E, ι (br x y) = ι x * ι y - ι y * ι x

section map

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {κ : E →ₗᵢ[ℝ] A}

omit [FiniteDimensional ℝ A] in
/-- The exponential map at `0`. -/
theorem IsExpChart.map_zero (hG : IsExpChart G κ) : hG.map 0 = 1 := by
  refine Subtype.ext ?_
  change exp (κ 0) = 1
  rw [_root_.map_zero, exp_zero]

/-- `t ↦ exp (t z)` is a one-parameter group. -/
theorem IsExpChart.map_add_smul (hG : IsExpChart G κ) (s t : ℝ) (z : E) :
    hG.map ((s + t) • z) = hG.map (s • z) * hG.map (t • z) := by
  have := FiniteDimensional.completeSpace ℝ A
  let _ : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℝ A
  refine Subtype.ext ?_
  change exp (κ ((s + t) • z)) = exp (κ (s • z)) * exp (κ (t • z))
  rw [map_smul, map_smul, map_smul, add_smul]
  exact exp_add_of_commute (((Commute.refl (κ z)).smul_left s).smul_right t)

/-- `exp z exp (-z) = 1`. -/
theorem IsExpChart.map_mul_map_neg (hG : IsExpChart G κ) (z : E) :
    hG.map z * hG.map (-z) = 1 := by
  have h := hG.map_add_smul 1 (-1) z
  rwa [add_neg_cancel, zero_smul, hG.map_zero, one_smul, neg_one_smul, eq_comm] at h

end map

namespace IsAdjoint

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {κ : E →ₗᵢ[ℝ] A} {Ad : G → E →ₗᵢ[ℝ] E} {br : E →ₗ[ℝ] E →ₗ[ℝ] E}

omit [FiniteDimensional ℝ A] [FiniteDimensional ℝ E] in
/-- `Ad g z = g z g⁻¹`. -/
theorem apply_ad (h : IsAdjoint G κ Ad br) {g g' : G} (hg : g * g' = 1) (z : E) :
    κ (Ad g z) = g * κ z * g' := by
  have h1 : (g : A) * g' = 1 := congrArg Subtype.val hg
  rw [← h.ad_mul, mul_assoc, h1, mul_one]

omit [FiniteDimensional ℝ A] [FiniteDimensional ℝ E] in
/-- `Ad 1 = 1`. -/
theorem ad_one (h : IsAdjoint G κ Ad br) (z : E) : Ad 1 z = z := by
  refine κ.injective ?_
  rw [h.apply_ad (mul_one 1), Submonoid.coe_one, one_mul, mul_one]

omit [FiniteDimensional ℝ A] [FiniteDimensional ℝ E] in
/-- `Ad (g g') = Ad g (Ad g')`. -/
theorem ad_mul_apply (h : IsAdjoint G κ Ad br) (hG : IsIsometricGroup G) (g g' : G) (z : E) :
    Ad (g * g') z = Ad g (Ad g' z) := by
  obtain ⟨a, ha, -⟩ := hG.exists_inv' g
  obtain ⟨a', ha', -⟩ := hG.exists_inv' g'
  have h1 : g * g' * (a' * a) = 1 := by
    rw [mul_assoc, ← mul_assoc g', ha', one_mul, ha]
  refine κ.injective ?_
  rw [h.apply_ad h1, h.apply_ad ha, h.apply_ad ha']
  simp only [Submonoid.coe_mul, mul_assoc]

omit [FiniteDimensional ℝ A] [FiniteDimensional ℝ E] in
/-- `Ad g⁻¹` is a left inverse of `Ad g`. -/
theorem ad_ad_of_mul_eq_one (h : IsAdjoint G κ Ad br) (hG : IsIsometricGroup G) {g g' : G}
    (hg : g * g' = 1) (z : E) : Ad g (Ad g' z) = z := by
  rw [← h.ad_mul_apply hG, hg, h.ad_one]

/-- `t ↦ Ad (exp (t z))`, as a linear map, has the derivative `br z` at `0`. -/
theorem hasDerivAt_ad (h : IsAdjoint G κ Ad br) (hG : IsExpChart G κ) (z : E) :
    HasDerivAt (fun t : ℝ => (Ad (hG.map (t • z))).toContinuousLinearMap)
      (LinearMap.toContinuousLinearMap (br z)) 0 := by
  have := FiniteDimensional.completeSpace ℝ A
  obtain ⟨p', hp'⟩ := κ.toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 κ.injective)
  let p : A →L[ℝ] E := p'.toContinuousLinearMap
  have hp : ∀ x, p (κ x) = x := fun x => LinearMap.congr_fun hp' x
  have h1 : ∀ a : A, HasDerivAt (fun t : ℝ => exp (t • a)) a 0 := fun a => by
    simpa using hasDerivAt_exp_smul_const a (0 : ℝ)
  let M := ContinuousLinearMap.mul ℝ A
  have h2 : HasDerivAt (fun t : ℝ => M (exp (t • κ z))) (M (κ z)) 0 :=
    M.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (h1 (κ z))
  have h3 : HasDerivAt (fun t : ℝ => M.flip (exp (t • -κ z))) (M.flip (-κ z)) 0 :=
    M.flip.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (h1 (-κ z))
  have h4 := ((hasDerivAt_const (0 : ℝ) p).clm_comp (h2.clm_comp h3)).clm_comp
    (hasDerivAt_const (0 : ℝ) κ.toContinuousLinearMap)
  refine (h4.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun t => ?_)
  · ext w
    have h5 : p (κ z * κ w - κ w * κ z) = br z w := by rw [← h.apply_br, hp]
    simpa [M, sub_eq_add_neg, add_comm] using h5
  · ext w
    have h5 : κ (Ad (hG.map (t • z)) w) = exp (t • κ z) * κ w * exp (t • -κ z) := by
      rw [h.apply_ad (hG.map_mul_map_neg (t • z))]
      change exp (κ (t • z)) * κ w * exp (κ (-(t • z))) = _
      rw [map_neg, map_smul, smul_neg]
    change Ad (hG.map (t • z)) w = p (exp (t • κ z) * (κ w * exp (t • -κ z)))
    rw [← mul_assoc, ← h5, hp]

/-- `Ad (exp (t z)) = exp (t br z)`. -/
theorem ad_exp_smul (h : IsAdjoint G κ Ad br) (hG : IsExpChart G κ) (z : E) (t : ℝ) :
    (Ad (hG.map (t • z))).toContinuousLinearMap =
      exp (t • LinearMap.toContinuousLinearMap (br z)) := by
  refine eq_exp_smul_of_hasDerivAt (f := fun t : ℝ => (Ad (hG.map (t • z))).toContinuousLinearMap)
    ?_ (fun s t => ?_) (h.hasDerivAt_ad hG z) t
  · ext w
    change Ad (hG.map ((0 : ℝ) • z)) w = w
    rw [zero_smul, hG.map_zero, h.ad_one]
  · ext w
    change Ad (hG.map ((s + t) • z)) w = Ad (hG.map (s • z)) (Ad (hG.map (t • z)) w)
    have h1 : hG.map (s • z) * hG.map (t • z) * (hG.map (-(t • z)) * hG.map (-(s • z))) = 1 := by
      rw [mul_assoc, ← mul_assoc (hG.map (t • z)), hG.map_mul_map_neg, one_mul,
        hG.map_mul_map_neg]
    refine κ.injective ?_
    rw [hG.map_add_smul, h.apply_ad h1, h.apply_ad (hG.map_mul_map_neg (s • z)),
      h.apply_ad (hG.map_mul_map_neg (t • z))]
    simp only [Submonoid.coe_mul, mul_assoc]

/-- `Ad (exp z) = exp (br z)`. -/
theorem ad_exp (h : IsAdjoint G κ Ad br) (hG : IsExpChart G κ) (z w : E) :
    Ad (hG.map z) w = exp (LinearMap.toContinuousLinearMap (br z)) w := by
  have h1 := h.ad_exp_smul hG z 1
  rw [one_smul, one_smul] at h1
  rw [← h1]
  rfl

omit [FiniteDimensional ℝ A] [FiniteDimensional ℝ E] in
/-- The bracket is invariant under the adjoint representation. -/
theorem ad_br (h : IsAdjoint G κ Ad br) (hG : IsIsometricGroup G) (g : G) (x y : E) :
    Ad g (br x y) = br (Ad g x) (Ad g y) := by
  obtain ⟨g', h1, h2⟩ := hG.exists_inv' g
  have h3 : (g' : A) * g = 1 := congrArg Subtype.val h2
  have h4 : ∀ a b : A, (g : A) * a * g' * (g * b * g') = g * (a * b) * g' := fun a b => by
    calc (g : A) * a * g' * (g * b * g') = g * a * (g' * g) * (b * g') := by
          simp only [mul_assoc]
      _ = _ := by rw [h3, mul_one]; simp only [mul_assoc]
  refine κ.injective ?_
  rw [h.apply_br, h.apply_ad h1, h.apply_ad h1, h.apply_ad h1, h.apply_br, h4, h4, mul_sub,
    sub_mul]

/-- `t ↦ Ad (exp (t z)) w` has the derivative `br z w` at `0`. -/
theorem hasDerivAt_ad_apply (h : IsAdjoint G κ Ad br) (hG : IsExpChart G κ) (z w : E) :
    HasDerivAt (fun t : ℝ => Ad (hG.map (t • z)) w) (br z w) 0 :=
  (ContinuousLinearMap.apply ℝ E w).hasFDerivAt.comp_hasDerivAt (0 : ℝ) (h.hasDerivAt_ad hG z)

/-- The inner product is invariant: `⟪[z, x], y⟫ = -⟪x, [z, y]⟫`, because `Ad (exp z)` preserves
it. -/
theorem inner_br_left (h : IsAdjoint G κ Ad br) (hG : IsExpChart G κ) (x y z : E) :
    (inner ℝ (br z x) y : ℝ) = -inner ℝ x (br z y) := by
  have h1 := (h.hasDerivAt_ad_apply hG z x).inner ℝ (h.hasDerivAt_ad_apply hG z y)
  simp only [LinearIsometry.inner_map_map, zero_smul, hG.map_zero, h.ad_one] at h1
  have h2 := h1.unique (hasDerivAt_const (0 : ℝ) (inner ℝ x y : ℝ))
  linarith

omit [FiniteDimensional ℝ A] [FiniteDimensional ℝ E] in
/-- The bracket is skew. -/
theorem br_swap (h : IsAdjoint G κ Ad br) (x y : E) : br x y = -br y x := by
  refine κ.injective ?_
  rw [map_neg, h.apply_br, h.apply_br, neg_sub]

omit [FiniteDimensional ℝ A] [FiniteDimensional ℝ E] in
/-- The bracket of an element with itself is `0`. -/
theorem br_self (h : IsAdjoint G κ Ad br) (x : E) : br x x = 0 := by
  refine κ.injective ?_
  rw [map_zero, h.apply_br, sub_self]

omit [FiniteDimensional ℝ A] [FiniteDimensional ℝ E] in
/-- The identity of Jacobi. -/
theorem br_br (h : IsAdjoint G κ Ad br) (x y z : E) :
    br (br x y) z = br x (br y z) - br y (br x z) := by
  refine κ.injective ?_
  simp only [map_sub, h.apply_br]
  noncomm_ring

end IsAdjoint

/-! ### Normal homogeneous spaces -/

/-- **A normal homogeneous space.** `q : G → B` is the quotient map to the space of cosets `g H`,
the distance of `B` is `c` times the distance of the cosets for the lengths of curves in `G`, and
`F₁ × F₂` is the Lie algebra of `G`, where `F₂` is that of `H`. -/
structure IsNormalCoset (hG : IsExpChart G ι) (hHG : H ≤ G) (c : ℝ≥0) (q : G → B)
    (Ad : G → WithLp 2 (F₁ × F₂) →ₗᵢ[ℝ] WithLp 2 (F₁ × F₂))
    (br : WithLp 2 (F₁ × F₂) →ₗ[ℝ] WithLp 2 (F₁ × F₂) →ₗ[ℝ] WithLp 2 (F₁ × F₂)) : Prop where
  isIsometricGroup : IsIsometricGroup G
  isIsometricGroup' : IsIsometricGroup H
  isExpChart' : IsExpChart H (ι.comp (l2Inr F₁ F₂))
  pos : 0 < c
  surjective : Function.Surjective q
  innerEDist_ne_top : ∀ a b : G, innerEDist a b ≠ ⊤
  dist_eq : ∀ a b : G, dist (q a) (q b) = c * ⨅ h : H, innerDist a (b * ⟨h, hHG h.2⟩)
  isAdjoint : IsAdjoint G ι Ad br
  /-- the subspace `F₂` is invariant under `H` -/
  ad_inr : ∀ h : H, ∀ y : F₂, (Ad ⟨h, hHG h.2⟩ (l2Inr F₁ F₂ y)).fst = 0

namespace IsNormalCoset

variable {hG : IsExpChart G ι} {hHG : H ≤ G}
  {Ad : G → WithLp 2 (F₁ × F₂) →ₗᵢ[ℝ] WithLp 2 (F₁ × F₂)}
  {br : WithLp 2 (F₁ × F₂) →ₗ[ℝ] WithLp 2 (F₁ × F₂) →ₗ[ℝ] WithLp 2 (F₁ × F₂)}

omit [FiniteDimensional ℝ F₁] [FiniteDimensional ℝ F₂] in
/-- The quotient map is a coset map. -/
theorem isCosetMap (h : IsNormalCoset hG hHG c q Ad br) : IsCosetMap hG H c q :=
  isCosetMap_inner h.pos h.isIsometricGroup h.isIsometricGroup' hHG hG h.isExpChart'
    h.innerEDist_ne_top h.surjective h.dist_eq

/-- `F₂` is a subalgebra. -/
theorem br_inr_inr (h : IsNormalCoset hG hHG c q Ad br) (y y' : F₂) :
    (br (l2Inr F₁ F₂ y) (l2Inr F₁ F₂ y')).fst = 0 := by
  have h1 := (WithLp.fstL 2 ℝ F₁ F₂).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
    (h.isAdjoint.hasDerivAt_ad_apply hG (l2Inr F₁ F₂ y) (l2Inr F₁ F₂ y'))
  refine h1.unique ((hasDerivAt_const (0 : ℝ) (0 : F₁)).congr_of_eventuallyEq
    (.of_forall fun t => ?_))
  have h2 : hG.map (t • l2Inr F₁ F₂ y) = ⟨_, hHG (h.isExpChart'.exp_mem (t • y))⟩ :=
    Subtype.ext (by
      change exp (ι (t • l2Inr F₁ F₂ y)) = exp (ι (l2Inr F₁ F₂ (t • y)))
      rw [map_smul (l2Inr F₁ F₂)])
  change (Ad (hG.map (t • l2Inr F₁ F₂ y)) (l2Inr F₁ F₂ y')).fst = 0
  rw [h2]
  exact h.ad_inr ⟨_, h.isExpChart'.exp_mem (t • y)⟩ y'

/-- The bracket with `F₂` preserves `F₁`. -/
theorem br_inr_inl (h : IsNormalCoset hG hHG c q Ad br) (y : F₂) (x : F₁) :
    (br (l2Inr F₁ F₂ y) (l2Inl F₁ F₂ x)).snd = 0 := by
  refine ext_inner_right ℝ fun y' => ?_
  have h1 := h.isAdjoint.inner_br_left hG (l2Inl F₁ F₂ x) (l2Inr F₁ F₂ y') (l2Inr F₁ F₂ y)
  rw [inner_l2Inr_right, inner_l2Inl_left, h.br_inr_inr, inner_zero_right, neg_zero] at h1
  rw [h1, inner_zero_left]

end IsNormalCoset
