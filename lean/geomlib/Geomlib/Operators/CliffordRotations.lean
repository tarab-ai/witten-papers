/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Algebra.CliffordVacuum
import Geomlib.Operators.CliffordOscillator

/-!
# Rotations of the fermions, families of supercharges, and the parity

Let `θ` be a representation of the Clifford relations and `B` a skew map of the fermions. Then
`X = ½ ∑ e, θ(e) θ(B e)` generates the rotation `e^{t B}` of the fermions. Together with a skew map
`A` of the space it gives the flow `U_t` on `L²`. We need three facts on such flows.

* If the supercharges `D_a = θ(E_a p + V_a(z))` depend linearly on `a`, and `U_t` rotates them into
  each other, then `U_t` preserves the space of their common zero vectors.
* If the generators commute, then `U_t` preserves the charge spaces of the other generator.
* If `B² = -1/4`, then the rotation by `2π` is `-1` on the fermions. Its lift `P = e^{2π X}` to the
  values anticommutes with the fermions, and `P² = 1` if the dimension of the space of the fermions
  is divisible by 4. So `P` is a parity.

## Main statements

* `NormedSpace.exp_smul_of_pow_three`: `e^{t J}` for `J³ = -J`.
* `CliffordModel.valueFlow_cliffordRep`: `e^{t X} θ(e^{t B} v) = θ(v) e^{t X}`.
* `CliffordModel.l2Flow_mem_graph_zero`: families of supercharges.
* `IsCliffordRep.commute_cliffordBilin`, `CliffordModel.l2Flow_mem_chargeSpace`: commuting
  generators.
* `CliffordModel.isParity_exp`: the parity `e^{2π X}`.
* `CliffordModel.chargeSpace_le_evenStates`: invariant states are even.
-/

open Filter Topology MeasureTheory Set ContinuousLinearMap
open scoped ContDiff InnerProductSpace

/-! ### Exponentials -/

/-- The exponential of `t J` for `J³ = -J`, for example for a rotation in a plane. -/
theorem NormedSpace.exp_smul_of_pow_three {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
    [CompleteSpace 𝔸] {J : 𝔸} (hJ : J * J * J = -J) (t : ℝ) :
    NormedSpace.exp (t • J) = 1 + Real.sin t • J + (1 - Real.cos t) • (J * J) := by
  let +nondep : NormedAlgebra ℚ 𝔸 := .restrictScalars ℚ ℝ 𝔸
  set f : ℝ → 𝔸 := fun t => 1 + Real.sin t • J + (1 - Real.cos t) • (J * J)
  have h1 (t : ℝ) : HasDerivAt f (J * f t) t := by
    refine ((((Real.hasDerivAt_sin t).smul_const J).const_add 1).add
      (((Real.hasDerivAt_cos t).const_sub 1).smul_const (J * J))).congr_deriv ?_
    simp only [f, mul_add, mul_one, mul_smul_comm, ← mul_assoc, hJ]
    module
  have h2 (t : ℝ) : HasDerivAt (fun t : ℝ => NormedSpace.exp (-t • J)) (-(NormedSpace.exp (-t • J) *
      J)) t := by
    refine ((hasDerivAt_exp_smul_const J (-t)).scomp t (hasDerivAt_neg t)).congr_deriv ?_
    rw [neg_one_smul]
  have h3 (t : ℝ) : HasDerivAt (fun t => NormedSpace.exp (-t • J) * f t) 0 t :=
    ((h2 t).mul (h1 t)).congr_deriv (by noncomm_ring)
  have h4 := is_const_of_deriv_eq_zero (fun t => (h3 t).differentiableAt)
    (fun t => (h3 t).deriv) t 0
  have h5 : f 0 = 1 := by simp [f]
  have h6 : NormedSpace.exp (t • J) * NormedSpace.exp (-t • J) = 1 := by
    rw [← NormedSpace.exp_add_of_commute (((Commute.refl J).smul_left _).smul_right _), ← add_smul,
      add_neg_cancel, zero_smul, NormedSpace.exp_zero]
  simp only [h5, neg_zero, zero_smul, NormedSpace.exp_zero, mul_one] at h4
  calc NormedSpace.exp (t • J) = NormedSpace.exp (t • J) * (NormedSpace.exp (-t • J) * f t) := by
        rw [h4, mul_one]
    _ = f t := by rw [← mul_assoc, h6, one_mul]

/-- The exponential on an eigenvector. -/
theorem NormedSpace.exp_apply_of_eq_smul {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] [CompleteSpace E] {B : E →L[𝕜] E} {c : 𝕜} {x : E} (h : B x = c • x) :
    NormedSpace.exp B x = NormedSpace.exp c • x := by
  have h1 (n : ℕ) : (B ^ n) x = c ^ n • x := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', mul_apply_eq_comp, ih, map_smul, h, smul_smul, pow_succ]
  have h2 := (ContinuousLinearMap.apply 𝕜 E x).hasSum
    (NormedSpace.exp_series_hasSum_exp' (𝕂 := 𝕜) B)
  have h3 := (NormedSpace.exp_series_hasSum_exp' (𝕂 := 𝕜) c).smul_const x
  refine h2.unique (h3.congr_fun fun n => ?_)
  change ((n.factorial : 𝕜)⁻¹ • B ^ n) x = _
  rw [_root_.smul_apply, h1, smul_smul, smul_eq_mul]

/-- The solution of `w' = B w` is `w t = e^{t B} w 0`. -/
theorem ContinuousLinearMap.eq_exp_smul_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {B : E →L[ℝ] E} {w : ℝ → E} (h : ∀ t, HasDerivAt w (B (w t)) t) (t : ℝ) :
    w t = NormedSpace.exp (t • B) (w 0) := by
  let +nondep : NormedAlgebra ℚ (E →L[ℝ] E) := .restrictScalars ℚ ℝ _
  have h2 (t : ℝ) : HasDerivAt (fun t : ℝ => NormedSpace.exp (-t • B)) (-(NormedSpace.exp (-t • B) *
      B)) t := by
    refine ((hasDerivAt_exp_smul_const B (-t)).scomp t (hasDerivAt_neg t)).congr_deriv ?_
    rw [neg_one_smul]
  have h3 (t : ℝ) : HasDerivAt (fun t => NormedSpace.exp (-t • B) (w t)) 0 t := by
    refine ((h2 t).clm_apply (h t)).congr_deriv ?_
    change -(NormedSpace.exp (-t • B) (B (w t))) + NormedSpace.exp (-t • B) (B (w t)) = 0
    exact neg_add_cancel _
  have h4 := is_const_of_deriv_eq_zero (fun t => (h3 t).differentiableAt)
    (fun t => (h3 t).deriv) t 0
  have h6 : NormedSpace.exp (t • B) * NormedSpace.exp (-t • B) = 1 := by
    rw [← NormedSpace.exp_add_of_commute (((Commute.refl B).smul_left _).smul_right _), ← add_smul,
      add_neg_cancel, zero_smul, NormedSpace.exp_zero]
  simp only [neg_zero, zero_smul, NormedSpace.exp_zero, one_apply_eq_self] at h4
  rw [← h4]
  exact (congr($h6 (w t))).symm

namespace CliffordModel

variable {Z Θ S : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]
  [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ] [NormedAddCommGroup S]
  [InnerProductSpace ℂ S] [FiniteDimensional ℂ S] {θ : Θ →ₗ[ℝ] S →L[ℂ] S}

/-! ### The rotation of the fermions -/

/-- The unitary map `e^{t X}`, `X = ½ ∑ e, θ(e) θ(B e)`, rotates the fermions:
`e^{t X} θ(e^{t B} v) = θ(v) e^{t X}`. -/
theorem valueFlow_cliffordRep (hθ : IsCliffordRep θ) {B : Θ →L[ℝ] Θ} (hB : adjoint B = -B) (t : ℝ)
    (v : Θ) (x : S) : valueFlow (hθ.inner_half_cliffordBilin_left hB) t
      (θ (spaceFlow hB t v) x) = θ v (valueFlow (hθ.inner_half_cliffordBilin_left hB) t x) := by
  have h1 (z : Θ) : HasFDerivAt (fun z => θ z) (LinearMap.toContinuousLinearMap θ) z :=
    (LinearMap.toContinuousLinearMap θ).hasFDerivAt
  refine valueFlow_apply_spaceFlow hB (hθ.inner_half_cliffordBilin_left hB) (N := fun z => θ z)
    (fun z => (h1 z).differentiableAt) (fun z => ?_) t v x
  rw [(h1 z).fderiv]
  change θ (B z) = _
  rw [← neg_sub, hθ.half_cliffordBilin_mul_sub hB, neg_neg]

/-! ### Families of supercharges -/

section families

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

omit [FiniteDimensional ℝ Z] [FiniteDimensional ℝ Θ] in
/-- The derivative of `W_a(z)` along a curve in both variables, if `W_a` is linear in `a`. -/
theorem hasDerivAt_family {W : V →ₗ[ℝ] Z → Θ} (hW : ∀ a, Differentiable ℝ (W a)) {a : ℝ → V}
    {z : ℝ → Z} {a' : V} {z' : Z} {t : ℝ} (ha : HasDerivAt a a' t) (hz : HasDerivAt z z' t) :
    HasDerivAt (fun t => W (a t) (z t)) (W a' (z t) + fderiv ℝ (W (a t)) (z t) z') t := by
  set b := Module.finBasis ℝ V
  have h1 (a : V) (z : Z) : W a z = ∑ i, b.repr a i • W (b i) z := by
    conv_lhs => rw [← b.sum_repr a, map_sum, Finset.sum_apply]
    simp only [map_smul, Pi.smul_apply]
  have h2 (a : V) (z z' : Z) :
      fderiv ℝ (W a) z z' = ∑ i, b.repr a i • fderiv ℝ (W (b i)) z z' := by
    have h3 : HasFDerivAt (W a) (∑ i, b.repr a i • fderiv ℝ (W (b i)) z) z := by
      rw [show W a = fun z => ∑ i, b.repr a i • W (b i) z from funext (h1 a)]
      exact HasFDerivAt.fun_sum fun i _ => ((hW (b i)) z).hasFDerivAt.const_smul _
    rw [h3.fderiv, _root_.sum_apply]
    rfl
  have h3 (i) : HasDerivAt (fun t => b.repr (a t) i) (b.repr a' i) t :=
    (LinearMap.toContinuousLinearMap (b.coord i)).hasFDerivAt.comp_hasDerivAt t ha
  have h4 (i) : HasDerivAt (fun t => W (b i) (z t)) (fderiv ℝ (W (b i)) (z t) z') t :=
    ((hW (b i)) (z t)).hasFDerivAt.comp_hasDerivAt t hz
  have h5 : (fun t => W (a t) (z t)) = fun t => ∑ i, b.repr (a t) i • W (b i) (z t) :=
    funext fun t => h1 _ _
  rw [h5, h1 a' (z t), h2]
  refine (HasDerivAt.fun_sum fun i _ => (h3 i).smul (h4 i)).congr_deriv ?_
  rw [Finset.sum_add_distrib, add_comm]

/-- **Equivariant families**: if `W_{R a}(z) + ∂_{A z} W_a(z) = B W_a(z)`, then
`W_{e^{t R} a}(e^{t A} z) = e^{t B} W_a(z)`. -/
theorem family_equivariant {W : V →ₗ[ℝ] Z → Θ} (hW : ∀ a, Differentiable ℝ (W a)) {R : V →L[ℝ] V}
    {A : Z →L[ℝ] Z} (hA : adjoint A = -A) {B : Θ →L[ℝ] Θ} (hB : adjoint B = -B)
    (h : ∀ a z, W (R a) z + fderiv ℝ (W a) z (A z) = B (W a z)) (t : ℝ) (a : V) (z : Z) :
    W (NormedSpace.exp (t • R) a) (spaceFlow hA t z) = spaceFlow hB t (W a z) := by
  have := FiniteDimensional.completeSpace ℝ V
  have h1 (t : ℝ) : HasDerivAt (fun t : ℝ => NormedSpace.exp (t • R) a)
      (R (NormedSpace.exp (t • R) a)) t :=
    ((hasDerivAt_exp_smul_const' R t).clm_apply (hasDerivAt_const t a)).congr_deriv
      (by rw [map_zero, add_zero]; rfl)
  have h2 (t : ℝ) : HasDerivAt (fun t : ℝ => spaceFlow hA t z) (A (spaceFlow hA t z)) t :=
    ((hasDerivAt_exp_smul_const' A t).clm_apply (hasDerivAt_const t z)).congr_deriv
      (by rw [map_zero, add_zero]; rfl)
  have h3 := ContinuousLinearMap.eq_exp_smul_apply (B := B)
    (w := fun t => W (NormedSpace.exp (t • R) a) (spaceFlow hA t z))
    (fun t => (hasDerivAt_family hW (h1 t) (h2 t)).congr_deriv (h _ _)) t
  simp only [zero_smul, NormedSpace.exp_zero, spaceFlow_zero, one_apply_eq_self] at h3
  exact h3

/-- Rotations of the data of a supercharge give an equivalence of the operators. -/
theorem isEquivariant_superOp_flow (hθ : IsCliffordRep θ) {E E' : Z →L[ℝ] Θ} {V V' : Z → Θ}
    {A : Z →L[ℝ] Z} (hA : adjoint A = -A) {B : Θ →L[ℝ] Θ} (hB : adjoint B = -B) (t : ℝ)
    (hE : ∀ z, E' (spaceFlow hA t z) = spaceFlow hB t (E z))
    (hV : ∀ z, V' (spaceFlow hA t z) = spaceFlow hB t (V z)) :
    (superOp θ E' V').IsEquivariant (superOp θ E V) (spaceFlow hA (-t)).toContinuousLinearEquiv
      (valueFlow (hθ.inner_half_cliffordBilin_left hB) t)
      (valueFlow (hθ.inner_half_cliffordBilin_left hB) t) where
  symbolAt_comp ξ v := by
    obtain ⟨ζ, rfl⟩ := (InnerProductSpace.toDual ℝ Z).surjective ξ
    have h1 : (InnerProductSpace.toDual ℝ Z ζ : Z →L[ℝ] ℝ) ∘L
        ((spaceFlow hA (-t)).toContinuousLinearEquiv.symm : Z →L[ℝ] Z) =
          innerSL ℝ (spaceFlow hA (-t) ζ) := by
      ext z
      exact (spaceFlow hA (-t)).inner_map_eq_flip ζ z |>.symm
    rw [h1]
    change (superOp θ E V).symbolVec _ _ = valueFlow _ t ((superOp θ E' V').symbolVec ζ v)
    have h2 : spaceFlow hA t (spaceFlow hA (-t) ζ) = ζ := by
      rw [← spaceFlow_add, add_neg_cancel, spaceFlow_zero]
    rw [symbolVec_superOp, symbolVec_superOp, _root_.smul_apply, _root_.smul_apply, map_smul,
      ← valueFlow_cliffordRep hθ hB, ← hE, h2]
  potential_apply z v := by
    change θ (V (spaceFlow hA (-t) z)) _ = valueFlow _ t (θ (V' z) v)
    have h2 : spaceFlow hA t (spaceFlow hA (-t) z) = z := by
      rw [← spaceFlow_add, add_neg_cancel, spaceFlow_zero]
    rw [← valueFlow_cliffordRep hθ hB, ← hV, h2]

variable [MeasurableSpace Z] [BorelSpace Z]

/-- **The common zero vectors of a family of supercharges** `D_a = θ(E_a p + V_a(z))`, linear in
`a`, are preserved by a flow that rotates the supercharges into each other. -/
theorem l2Flow_mem_graph_zero (hθ : IsCliffordRep θ) {E : V → Z →L[ℝ] Θ} {W₀ W : V →ₗ[ℝ] Z → Θ}
    (hE : ∀ a z, W₀ a z = E a z) (hW : ∀ a, Differentiable ℝ (W a)) {R : V →L[ℝ] V} {A : Z →L[ℝ] Z}
    (hA : adjoint A = -A) {B : Θ →L[ℝ] Θ} (hB : adjoint B = -B)
    (h₀ : ∀ a z, E (R a) z + E a (A z) = B (E a z))
    (h : ∀ a z, W (R a) z + fderiv ℝ (W a) z (A z) = B (W a z)) {ψ : States Z S}
    (hψ : ∀ a, (ψ, 0) ∈ ((superOp θ (E a) (W a)).closedOp volume).graph) (t : ℝ) (a : V) :
    (l2Flow hA (hθ.inner_half_cliffordBilin_left hB) volume t ψ, 0) ∈
      ((superOp θ (E a) (W a)).closedOp volume).graph := by
  have := FiniteDimensional.completeSpace ℂ S
  have h1 (a : V) : W₀ a = E a := funext (hE a)
  have h2 := family_equivariant (W := W₀) (fun a => by rw [h1]; exact (E a).differentiable) (R := R)
    hA hB (fun a z => by rw [h1, h1, (E a).fderiv]; exact h₀ a z) t a
  simp only [hE] at h2
  have h3 := isEquivariant_superOp_flow hθ hA hB t h2 (family_equivariant hW hA hB h t a)
  have hb (a : V) := isLocallyBounded_superOp (θ := θ) (E a) (volume : Measure Z) (hW a).continuous
  have h4 := (h3.transport_mem_graph_closedOp_iff (hb _) (hb _)).2 (hψ _)
  rwa [map_zero] at h4

end families

/-! ### Commuting generators -/

omit [FiniteDimensional ℂ S] in
/-- The bilinears of commuting maps commute. -/
theorem _root_.IsCliffordRep.commute_cliffordBilin (hθ : IsCliffordRep θ) {B B₁ : Θ →L[ℝ] Θ}
    (hB : adjoint B = -B) (h : Commute B B₁) :
    Commute (cliffordBilin θ B) (cliffordBilin θ B₁) := by
  set b := stdOrthonormalBasis ℝ Θ
  set X := (1 / 2 : ℝ) • cliffordBilin θ B with hX
  have h1 (v : Θ) : X * θ v = θ v * X - θ (B v) :=
    sub_eq_iff_eq_add'.1 (hθ.half_cliffordBilin_mul_sub hB v) |>.trans (sub_eq_add_neg _ _).symm
  have h2 : cliffordBilin θ (B₁ ∘L adjoint B) = ∑ i, θ (B (b i)) * θ (B₁ (b i)) :=
    cliffordBilin_comp_adjoint θ B B₁ b
  have h3 : B₁ ∘L adjoint B = -(B ∘L B₁) := by
    rw [hB, ContinuousLinearMap.comp_neg]
    exact congrArg _ h.eq.symm
  have h4 : X * cliffordBilin θ B₁ = cliffordBilin θ B₁ * X := by
    rw [cliffordBilin_eq_sum θ B₁ b, Finset.mul_sum, Finset.sum_mul, ← sub_eq_zero,
      ← Finset.sum_sub_distrib]
    have h5 (i) : X * (θ (b i) * θ (B₁ (b i))) - θ (b i) * θ (B₁ (b i)) * X =
        -(θ (B (b i)) * θ (B₁ (b i))) - θ (b i) * θ ((B ∘L B₁) (b i)) := by
      rw [← mul_assoc, h1, sub_mul, mul_assoc, h1, mul_sub, mul_assoc]
      change _ = _ - θ (b i) * θ (B (B₁ (b i)))
      abel
    rw [Finset.sum_congr rfl fun i _ => h5 i, Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← h2,
      ← cliffordBilin_eq_sum θ _ b, h3, map_neg, neg_neg, sub_self]
  have h5 : cliffordBilin θ B = (2 : ℝ) • X := by
    rw [hX, smul_smul]
    norm_num
  rw [h5]
  exact Commute.smul_left h4 _

/-- **Commuting generators**: the flow of one generator preserves the charge spaces of the other
one. -/
theorem l2Flow_mem_chargeSpace [MeasurableSpace Z] [BorelSpace Z] (hθ : IsCliffordRep θ)
    {A A₁ : Z →L[ℝ] Z} {B B₁ : Θ →L[ℝ] Θ} (hA : adjoint A = -A) (hB : adjoint B = -B)
    (hA₁ : adjoint A₁ = -A₁) (hB₁ : adjoint B₁ = -B₁) (h : Commute A A₁) (h' : Commute B B₁)
    {s : ℝ} {ψ : States Z S} (hψ : ψ ∈ chargeSpace θ A₁ B₁ s) (t : ℝ) :
    l2Flow hA (hθ.inner_half_cliffordBilin_left hB) volume t ψ ∈ chargeSpace θ A₁ B₁ s := by
  rw [mem_chargeSpace_iff hθ hA₁ hB₁] at hψ ⊢
  intro r
  have h1 : l2Flow hA₁ (hθ.inner_half_cliffordBilin_left hB₁) volume r
      (l2Flow hA (hθ.inner_half_cliffordBilin_left hB) volume t ψ) =
        l2Flow hA (hθ.inner_half_cliffordBilin_left hB) volume t
          (l2Flow hA₁ (hθ.inner_half_cliffordBilin_left hB₁) volume r ψ) := by
    rw [l2Flow, l2Flow, ← Lp.transport_trans, ← Lp.transport_trans]
    have := FiniteDimensional.completeSpace ℂ S
    let +nondep : NormedAlgebra ℚ (S →L[ℂ] S) := .restrictScalars ℚ ℝ _
    let +nondep : NormedAlgebra ℚ (Z →L[ℝ] Z) := .restrictScalars ℚ ℝ _
    congr 2
    · ext z
      exact congr($(((h.symm.smul_left (-r)).smul_right (-t)).exp_left.exp_right.eq) z)
    · ext x
      have h2 : Commute (r • (1 / 2 : ℝ) • cliffordBilin θ B₁)
          (t • (1 / 2 : ℝ) • cliffordBilin θ B) :=
        (((hθ.commute_cliffordBilin hB h').symm.smul_left _).smul_right _).smul_left r
          |>.smul_right t
      exact congr($(h2.exp_left.exp_right.eq) x)
  rw [h1, hψ r]
  exact (l2Flow hA (hθ.inner_half_cliffordBilin_left hB) volume t).map_smul _ ψ

/-! ### The parity -/

section parity

variable {B : Θ →L[ℝ] Θ}

/-- The rotation by `2π` is `-1` on the fermions. -/
private theorem spaceFlow_two_pi (hB : adjoint B = -B) (hBB : ∀ v, B (B v) = -(1 / 4 : ℝ) • v)
    (v : Θ) : spaceFlow hB (2 * Real.pi) v = -v := by
  have h1 (v : Θ) : ((2 : ℝ) • B) (((2 : ℝ) • B) v) = -v := by
    simp only [_root_.smul_apply, map_smul, hBB]
    module
  have h2 : ((2 : ℝ) • B) * ((2 : ℝ) • B) * ((2 : ℝ) • B) = -((2 : ℝ) • B) :=
    ContinuousLinearMap.ext fun v => h1 (((2 : ℝ) • B) v)
  have h3 := congr($(NormedSpace.exp_smul_of_pow_three h2 Real.pi) v)
  rw [smul_smul, mul_comm Real.pi, Real.sin_pi, Real.cos_pi, zero_smul, add_zero] at h3
  rw [spaceFlow_apply, h3]
  change v + (1 - -1 : ℝ) • ((2 : ℝ) • B) (((2 : ℝ) • B) v) = -v
  rw [h1]
  module

private theorem valueFlow_two_pi (hθ : IsCliffordRep θ) (hB : adjoint B = -B) (x : S) :
    valueFlow (hθ.inner_half_cliffordBilin_left hB) (2 * Real.pi) x =
      NormedSpace.exp (Real.pi • cliffordBilin θ B) x := by
  rw [valueFlow_apply, smul_smul]
  congr 3
  ring

/-- **The parity from a rotation.** Let `B` be a skew map with `B² = -1/4`, for example the spin
representation of the generator of the rotations of a plane. If the dimension of the space of the
fermions is divisible by 4, then the rotation by `2π` on the values, `exp(π ∑ e, θ(e) θ(B e))`, is a
parity. If the dimension is 2 modulo 4, its square is `-1`. -/
theorem isParity_exp (hθ : IsCliffordRep θ) (hB : adjoint B = -B)
    (hBB : ∀ v, B (B v) = -(1 / 4 : ℝ) • v) (h4 : 4 ∣ Module.finrank ℝ Θ) :
    IsParity θ (NormedSpace.exp (Real.pi • cliffordBilin θ B)) := by
  classical
  have := FiniteDimensional.completeSpace ℂ S
  set P : S →L[ℂ] S := NormedSpace.exp (Real.pi • cliffordBilin θ B)
  have hP (x : S) : valueFlow (hθ.inner_half_cliffordBilin_left hB) (2 * Real.pi) x = P x :=
    valueFlow_two_pi hθ hB x
  have hanti (v : Θ) (x : S) : P (θ v x) = -θ v (P x) := by
    have h1 := valueFlow_cliffordRep hθ hB (2 * Real.pi) v x
    rw [spaceFlow_two_pi hB hBB, map_neg, _root_.neg_apply, map_neg, hP, hP] at h1
    rw [← h1, neg_neg]
  have hiso (x y : S) : ⟪P x, P y⟫_ℂ = ⟪x, y⟫_ℂ := by
    rw [← hP, ← hP, LinearIsometryEquiv.inner_map_map]
  -- the complex structure `2 B` of the fermions, and its annihilation operators
  set J : Θ →L[ℝ] Θ := (2 : ℝ) • B with hJdef
  have hJ : adjoint J = -J := by rw [hJdef, map_smulₛₗ, hB, smul_neg]; rfl
  have hJJ (v : Θ) : J (J v) = -v := by
    simp only [hJdef, _root_.smul_apply, map_smul, hBB]
    module
  set b := stdOrthonormalBasis ℝ Θ
  let a (v : Θ) : S →L[ℂ] S := θ v + Complex.I • θ (J v)
  have ha (v : Θ) (x : S) : P (P (a v x)) = a v (P (P x)) := by
    simp only [a, _root_.add_apply, _root_.smul_apply, map_add, map_smul, hanti, map_neg, neg_neg]
  -- on a vacuum `P` is a sign
  have hvac (x : S) (h : ∀ i, a (b i) x = 0) : P (P x) = x := by
    obtain ⟨n, hn⟩ := h4
    have h1 (v : Θ) : θ v x = -(Complex.I • θ (J v) x) := by
      have h2 : a v x = ∑ i, b.repr v i • a (b i) x := by
        conv_lhs => rw [← b.sum_repr v]
        simp only [a, map_sum, map_smul, _root_.add_apply, _root_.smul_apply, _root_.sum_apply,
          smul_add, Finset.sum_add_distrib, Finset.smul_sum, smul_comm Complex.I]
      rw [Finset.sum_eq_zero fun i _ => by rw [h i, smul_zero]] at h2
      exact eq_neg_of_add_eq_zero_left h2
    have h2 : (J ∘L J).toLinearMap = -LinearMap.id := LinearMap.ext hJJ
    have h3 : cliffordBilin θ B x = (Complex.I * n) • x := by
      have h4 := hθ.cliffordBilin_vacuum hJ hJ rfl h1
      rw [h2, map_neg, LinearMap.trace_id, hn, hJdef, map_smul, _root_.smul_apply] at h4
      have h5 : cliffordBilin θ B x = (1 / 2 : ℝ) • (2 : ℝ) • cliffordBilin θ B x := by module
      rw [h5, h4, ← Complex.coe_smul, ← Complex.coe_smul]
      push_cast
      module
    have h4 : P x = Complex.exp (Real.pi * (Complex.I * n)) • x := by
      rw [Complex.exp_eq_exp_ℂ]
      refine NormedSpace.exp_apply_of_eq_smul ?_
      rw [_root_.smul_apply, h3, ← Complex.coe_smul, smul_smul]
    have h6 : Complex.exp (Real.pi * (Complex.I * n)) * Complex.exp (Real.pi * (Complex.I * n)) =
        1 := by
      rw [← Complex.exp_add, ← Complex.exp_nat_mul_two_pi_mul_I n]
      congr 1
      ring
    rw [h4, map_smul, h4, smul_smul, h6, one_smul]
  -- the general case, by induction on the number of the operators that annihilate the vector
  have hsq (s : Finset (Fin (Module.finrank ℝ Θ))) :
      ∀ x, (∀ i ∉ s, a (b i) x = 0) → P (P x) = x := by
    induction s using Finset.induction_on with
    | empty => exact fun x h => hvac x fun i => h i (Finset.notMem_empty i)
    | insert j s hj ih =>
      intro x hx
      have h1 (i) (hi : i ∉ s) (y : S) (hy : ∀ i ∉ insert j s, a (b i) y = 0) :
          a (b i) (a (b j) y) = 0 := by
        have h2 := hθ.annihilator_anticomm hJ hJJ (b i) (b j) y
        change a (b i) (a (b j) y) = -a (b j) (a (b i) y) at h2
        by_cases hij : i = j
        · subst hij
          have h3 : (2 : ℂ) • a (b i) (a (b i) y) = 0 := by
            rw [two_smul]
            nth_rewrite 1 [h2]
            exact neg_add_cancel _
          exact (smul_eq_zero.1 h3).resolve_left two_ne_zero
        · rw [h2, hy i (by simp [hij, hi]), map_zero, neg_zero]
      -- `P² - 1` maps `x` to an invariant vector, which is orthogonal to itself
      set z := P (P x) - x with hz
      have h2 : a (b j) z = 0 := by
        rw [hz, map_sub, ← ha, ih _ fun i hi => h1 i hi x hx, sub_self]
      have h3 : P (P z) = z := ih z fun i hi => by
        by_cases hij : i = j
        · rw [hij, h2]
        · rw [hz, map_sub, ← ha, hx i (by simp [hij, hi]), map_zero, map_zero, sub_zero]
      have h5 : ⟪z, z⟫_ℂ = 0 := by
        have h6 : ⟪z, P (P x)⟫_ℂ = ⟪z, x⟫_ℂ := by
          conv_lhs => rw [← h3]
          rw [hiso, hiso]
        calc ⟪z, z⟫_ℂ = ⟪z, P (P x) - x⟫_ℂ := by rw [← hz]
          _ = 0 := by rw [inner_sub_right, h6, sub_self]
      exact sub_eq_zero.1 (inner_self_eq_zero.1 h5)
  have hsq' (x : S) : P (P x) = x := hsq Finset.univ x fun i hi => absurd (Finset.mem_univ i) hi
  refine ⟨fun x y => ?_, hsq', hanti⟩
  rw [← hiso x, hsq']

/-- **States which are invariant under a rotation are even**, if the generator is `A` with
`A³ = -A` on the space, so that the rotation by `2π` is trivial there, and `B` on the fermions. -/
theorem chargeSpace_le_evenStates [MeasurableSpace Z] [BorelSpace Z] (hθ : IsCliffordRep θ)
    {A : Z →L[ℝ] Z} (hA : adjoint A = -A) (hAA : A * A * A = -A) (hB : adjoint B = -B) :
    chargeSpace (S := S) θ A B 0 ≤ evenStates (NormedSpace.exp (Real.pi • cliffordBilin θ B)) := by
  intro ψ hψ
  have hX := hθ.inner_half_cliffordBilin_left hB
  have h1 := (mem_chargeSpace_iff hθ hA hB).1 hψ (2 * Real.pi)
  have h2 (z : Z) : spaceFlow hA (2 * Real.pi) z = z := by
    rw [spaceFlow_apply, NormedSpace.exp_smul_of_pow_three hAA, Real.sin_two_pi, Real.cos_two_pi]
    simp
  have h3 := coeFn_l2Flow hA hX volume (2 * Real.pi) (ae_eq_refl ψ)
  rw [h1] at h3
  refine Lp.ext ?_
  filter_upwards [h3, (NormedSpace.exp (Real.pi • cliffordBilin θ B)).coeFn_compLpL (p := 2) ψ,
    Lp.coeFn_smul (Complex.exp ((2 * Real.pi : ℝ) * (Complex.I * (0 : ℝ)))) ψ] with z h3 h4 h5
  rw [h4, ← valueFlow_two_pi hθ hB]
  rw [h5, Pi.smul_apply, flowFun, h2] at h3
  rw [← h3]
  simp

end parity

/-! ### Example -/

section example_plane

/-- The fermions of the example. -/
private abbrev Θ₄ := WithLp 2 (ℂ × ℂ)

/-- The rotation of the plane. -/
private noncomputable def rotA : ℂ →L[ℝ] ℂ :=
  (ContinuousLinearMap.mul ℂ ℂ Complex.I).restrictScalars ℝ

/-- The rotation of the fermions, with one half of the angle. -/
private noncomputable def rotB : Θ₄ →L[ℝ] Θ₄ := LinearMap.toContinuousLinearMap
  { toFun := fun x => WithLp.toLp 2 (Complex.I / 2 * x.fst, Complex.I / 2 * x.snd)
    map_add' := fun x y => by simp [← WithLp.toLp_add, mul_add]
    map_smul' := fun c x => by simp [← WithLp.toLp_smul, mul_left_comm] }

/-- `E_a z = (a z, 0)` -/
private noncomputable def plE (a : ℂ) : ℂ →L[ℝ] Θ₄ := LinearMap.toContinuousLinearMap
  { toFun := fun z => WithLp.toLp 2 (a * z, 0)
    map_add' := fun x y => by simp [← WithLp.toLp_add, mul_add]
    map_smul' := fun c x => by simp [← WithLp.toLp_smul, mul_left_comm] }

/-- `V_a(z) = (0, -a z)` -/
private noncomputable def plV (a : ℂ) : ℂ →L[ℝ] Θ₄ := LinearMap.toContinuousLinearMap
  { toFun := fun z => WithLp.toLp 2 (0, -(a * z))
    map_add' := fun x y => by simp [← WithLp.toLp_add, mul_add, add_comm]
    map_smul' := fun c x => by simp [← WithLp.toLp_smul, mul_left_comm] }

private theorem rotA_apply (z : ℂ) : rotA z = Complex.I * z := rfl

private theorem rotB_apply (x : Θ₄) :
    rotB x = WithLp.toLp 2 (Complex.I / 2 * x.fst, Complex.I / 2 * x.snd) := rfl

private theorem plE_apply (a z : ℂ) : plE a z = WithLp.toLp 2 (a * z, 0) := rfl

private theorem plV_apply (a z : ℂ) : plV a z = WithLp.toLp 2 (0, -(a * z)) := rfl

private theorem adjoint_rotA : adjoint rotA = -rotA := by
  refine ((ContinuousLinearMap.eq_adjoint_iff _ _).2 fun z w => ?_).symm
  rw [_root_.neg_apply, inner_neg_left, rotA_apply, rotA_apply]
  simp [Complex.inner]
  ring

private theorem adjoint_rotB : adjoint rotB = -rotB := by
  refine ((ContinuousLinearMap.eq_adjoint_iff _ _).2 fun z w => ?_).symm
  have h1 (u v : ℂ) : ⟪Complex.I / 2 * u, v⟫_ℝ = -⟪u, Complex.I / 2 * v⟫_ℝ := by
    have h2 : Complex.I / 2 = ((1 / 2 : ℝ) : ℂ) * Complex.I := by push_cast; ring
    simp only [h2, Complex.inner, map_mul, Complex.conj_ofReal, Complex.conj_I, Complex.mul_re,
      Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.conj_re, Complex.conj_im]
    ring
  rw [_root_.neg_apply, inner_neg_left, rotB_apply, rotB_apply, WithLp.prod_inner_apply,
    WithLp.prod_inner_apply]
  change -(⟪Complex.I / 2 * z.fst, w.fst⟫_ℝ + ⟪Complex.I / 2 * z.snd, w.snd⟫_ℝ) =
    ⟪z.fst, Complex.I / 2 * w.fst⟫_ℝ + ⟪z.snd, Complex.I / 2 * w.snd⟫_ℝ
  rw [h1, h1]
  ring

/-- **The supersymmetric oscillator on the plane** `ℂ`, with the fermions `ℂ²`. The supercharges
`D_a = θ(a p, -a z)`, `a ∈ ℂ`, are rotated into each other by the rotations of the plane, which
act on the fermions with one half of the angle. The ground state `ψ`, a Gaussian function, is a
zero vector of all `D_a`. The rotation by `2π` gives a parity `P`; `ψ` is invariant, so it is
even. -/
example {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S] [FiniteDimensional ℂ S]
    [Nontrivial S] {θ : Θ₄ →ₗ[ℝ] S →L[ℂ] S} (hθ : IsCliffordRep θ) : ∃ P, IsParity θ P ∧
      ∃ ψ : States ℂ S, ψ ≠ 0 ∧ ψ ∈ chargeSpace θ rotA rotB 0 ∧ ψ ∈ evenStates P ∧ ∀ t a,
        (l2Flow adjoint_rotA (hθ.inner_half_cliffordBilin_left adjoint_rotB) volume t ψ, 0) ∈
          ((superOp θ (plE a) (plV a)).closedOp volume).graph := by
  have := FiniteDimensional.completeSpace ℂ S
  have hX := hθ.inner_half_cliffordBilin_left adjoint_rotB
  obtain ⟨s, hs, h⟩ := exists_oscillator_vacuum hθ
  -- the vector `s` is invariant
  have hB : cliffordBilin θ rotB s = 0 := by
    let J : Θ₄ →L[ℝ] Θ₄ := LinearMap.toContinuousLinearMap
      { toFun := fun x => WithLp.toLp 2 (-x.snd, x.fst)
        map_add' := fun x y => by simp [← WithLp.toLp_add, add_comm]
        map_smul' := fun c x => by simp [← WithLp.toLp_smul] }
    let K : Θ₄ →ₗ[ℝ] Θ₄ :=
      { toFun := fun x => WithLp.toLp 2 (starRingEnd ℂ x.fst, starRingEnd ℂ x.snd)
        map_add' := fun x y => by simp [← WithLp.toLp_add]
        map_smul' := fun c x => by simp [← WithLp.toLp_smul] }
    have hJ (x : Θ₄) : J x = WithLp.toLp 2 (-x.snd, x.fst) := rfl
    have hK (x : Θ₄) : K x = WithLp.toLp 2 (starRingEnd ℂ x.fst, starRingEnd ℂ x.snd) := rfl
    have hKK : K ∘ₗ K = LinearMap.id := LinearMap.ext fun x => by
      simp only [LinearMap.comp_apply, hK, WithLp.toLp_fst, WithLp.toLp_snd, Complex.conj_conj,
        LinearMap.id_apply]
      rfl
    have h1 : LinearMap.trace ℝ Θ₄ (J ∘L rotB).toLinearMap = 0 := by
      have h2 : K ∘ₗ (J ∘L rotB).toLinearMap ∘ₗ K = -(J ∘L rotB).toLinearMap :=
        LinearMap.ext fun x => by
          change K (J (rotB (K x))) = -J (rotB x)
          simp only [hK, hJ, rotB_apply, WithLp.toLp_fst, WithLp.toLp_snd, map_mul, map_neg,
            map_div₀, Complex.conj_I, Complex.conj_conj, map_ofNat, ← WithLp.toLp_neg, Prod.neg_mk]
          congr 2 <;> ring
      have h3 := congrArg (LinearMap.trace ℝ Θ₄) h2
      rw [LinearMap.trace_comp_comm', LinearMap.comp_assoc, hKK, LinearMap.comp_id, map_neg] at h3
      linarith
    have h2 := hθ.cliffordBilin_vacuum (J := J) (ψ := s) (by
      refine ContinuousLinearMap.ext fun x => ext_inner_right ℝ fun y => ?_
      rw [ContinuousLinearMap.adjoint_inner_left, _root_.neg_apply, hJ, hJ]
      simp [WithLp.prod_inner_apply, add_comm]) adjoint_rotB (ContinuousLinearMap.ext fun x => by
        simp only [ContinuousLinearMap.comp_apply, hJ, rotB_apply, WithLp.toLp_fst,
          WithLp.toLp_snd, mul_neg]) fun v => by
        have h3 (u w : ℂ) : (WithLp.toLp 2 (u, w) : Θ₄) =
            WithLp.toLp 2 (u, 0) + WithLp.toLp 2 (0, w) := by simp [← WithLp.toLp_add]
        have h4 : (WithLp.toLp 2 (-v.snd, 0) : Θ₄) = -WithLp.toLp 2 (v.snd, 0) := by
          simp [← WithLp.toLp_neg]
        have h5 : θ v = θ (WithLp.toLp 2 (v.fst, 0)) + θ (WithLp.toLp 2 (0, v.snd)) := by
          rw [← map_add, ← h3]
          rfl
        rw [h5, hJ, h3 (-v.snd), h4, map_add, map_neg, _root_.add_apply, _root_.add_apply,
          _root_.neg_apply, h, h, smul_add, smul_neg, smul_smul, Complex.I_mul_I]
        module
    rw [h2, h1]
    simp
  have h4 : 4 ∣ Module.finrank ℝ Θ₄ := by
    rw [(WithLp.linearEquiv 2 ℝ (ℂ × ℂ)).finrank_eq, Module.finrank_prod,
      Complex.finrank_real_complex]
  have hinv : (memLp_gaussian_smul (Z := ℂ) s).toLp _ ∈ chargeSpace θ rotA rotB 0 := by
    refine (mem_chargeSpace_iff hθ adjoint_rotA adjoint_rotB).2 fun t => ?_
    refine Lp.ext ((coeFn_l2Flow adjoint_rotA hX volume t
      (memLp_gaussian_smul s).coeFn_toLp).trans ?_)
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_smul]
    refine EventuallyEq.trans (.of_forall fun z => ?_) (memLp_gaussian_smul s).coeFn_toLp.symm
    have h5 : valueFlow hX t s = s := by
      rw [valueFlow_apply, NormedSpace.exp_apply_of_eq_smul (c := 0) (by simp [hB])]
      simp
    have h6 : gaussian (spaceFlow adjoint_rotA t z) = gaussian z := by simp [gaussian]
    rw [flowFun, h6]
    exact ((valueFlow hX t).toLinearEquiv.toLinearMap.map_smul_of_tower (gaussian z) s).trans
      (congrArg _ h5)
  refine ⟨_, isParity_exp hθ adjoint_rotB (fun x => ?_) h4, _, fun h5 => ?_, hinv,
    chargeSpace_le_evenStates hθ adjoint_rotA ?_ adjoint_rotB hinv, fun t a => ?_⟩
  · refine (WithLp.equiv 2 (ℂ × ℂ)).injective (Prod.ext ?_ ?_)
    · change Complex.I / 2 * (Complex.I / 2 * x.fst) = -(1 / 4 : ℝ) • x.fst
      rw [← mul_assoc, div_mul_div_comm, Complex.I_mul_I, Complex.real_smul]
      push_cast
      ring
    · change Complex.I / 2 * (Complex.I / 2 * x.snd) = -(1 / 4 : ℝ) • x.snd
      rw [← mul_assoc, div_mul_div_comm, Complex.I_mul_I, Complex.real_smul]
      push_cast
      ring
  · have h6 := (memLp_gaussian_smul (Z := ℂ) s).coeFn_toLp.symm.trans
      (h5 ▸ Lp.coeFn_zero S 2 volume)
    have h7 : Continuous fun z : ℂ => gaussian z • s :=
      contDiff_gaussian.continuous.smul continuous_const
    have h8 := congrFun ((h7.ae_eq_iff_eq volume continuous_zero).1 h6) 0
    exact hs ((smul_eq_zero.1 h8).resolve_left (gaussian_pos 0).ne')
  · refine ContinuousLinearMap.ext fun z => ?_
    change Complex.I * (Complex.I * (Complex.I * z)) = -(Complex.I * z)
    rw [← mul_assoc Complex.I Complex.I, Complex.I_mul_I, neg_one_mul]
  · let W₀ : ℂ →ₗ[ℝ] ℂ → Θ₄ :=
      { toFun := fun a z => plE a z
        map_add' := fun a b => by
          funext z
          simp [plE_apply, ← WithLp.toLp_add, add_mul]
        map_smul' := fun c a => by
          funext z
          simp [plE_apply, ← WithLp.toLp_smul, mul_assoc] }
    let W : ℂ →ₗ[ℝ] ℂ → Θ₄ :=
      { toFun := fun a z => plV a z
        map_add' := fun a b => by
          funext z
          simp [plV_apply, ← WithLp.toLp_add, add_mul, add_comm]
        map_smul' := fun c a => by
          funext z
          simp [plV_apply, ← WithLp.toLp_smul, mul_assoc] }
    refine l2Flow_mem_graph_zero (E := plE) (W₀ := W₀) (W := W) hθ (fun a z => rfl)
      (fun a => (plV a).differentiable)
      (R := (ContinuousLinearMap.mul ℂ ℂ (-(Complex.I / 2))).restrictScalars ℝ) adjoint_rotA
      adjoint_rotB (fun a z => ?_) (fun a z => ?_) (fun a => ?_) t a
    · change WithLp.toLp 2 (-(Complex.I / 2) * a * z, 0) + WithLp.toLp 2 (a * (Complex.I * z), 0) =
        WithLp.toLp 2 (Complex.I / 2 * (a * z), Complex.I / 2 * 0)
      rw [← WithLp.toLp_add, Prod.mk_add_mk]
      congr 2 <;> ring
    · rw [show fderiv ℝ (W a) z = plV a from (plV a).fderiv]
      change WithLp.toLp 2 (0, -(-(Complex.I / 2) * a * z)) +
        WithLp.toLp 2 (0, -(a * (Complex.I * z))) =
          WithLp.toLp 2 (Complex.I / 2 * 0, Complex.I / 2 * -(a * z))
      rw [← WithLp.toLp_add, Prod.mk_add_mk]
      congr 2 <;> ring
    · refine gaussian_smul_mem_graph (plV a).continuous fun z => ?_
      have h5 : plV a z = -WithLp.toLp 2 (0, a * z) := by simp [plV_apply, ← WithLp.toLp_neg]
      rw [h5, map_neg, _root_.neg_apply, h, plE_apply]

end example_plane

end CliffordModel
