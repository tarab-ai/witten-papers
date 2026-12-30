/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Operators.FirstOrderClosed
import Geomlib.Operators.Reducing
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Linear changes of variables and symmetries of operators of first order

A linear change of variables `A` of `E` and a unitary map `ρ : F → G` give a unitary map
`Lp.transport μ A ρ` of `L²`, namely `u ↦ |det A|^(-1/2) ρ (u (A⁻¹ x))`. If the symbols and the
potentials of two operators correspond to each other under `A` and unitary maps `ρ`, `ρ'`, then so
do the closed operators in `L²`. The two main cases are dilations and symmetries. For a family of
symmetries the simultaneous eigenvectors, for example the invariants, reduce the operator. For a
compact group the invariant smooth functions with compact support are a core of the operator on the
invariants.

## Main definitions

* `MeasureTheory.Lp.transport`: the change of variables in `L²`.
* `FirstOrder.IsEquivariant`: the symbols and the potentials of two operators correspond.
* `FirstOrder.dilate`, `MeasureTheory.Lp.dilation`: dilations.
* `FirstOrder.invariants`, `FirstOrder.average`: invariants of a group and averages.

## Main statements

* `FirstOrder.IsEquivariant.transport_mem_graph_closedOp_iff`.
* `FirstOrder.dilation_mem_graph_closedOp_iff`: dilations.
* `FirstOrder.reduces_transport`: families of symmetries.
* `FirstOrder.hasCore_invariants`: averages over a compact group.
-/

open MeasureTheory Set Filter Metric
open scoped Topology ContDiff ENNReal NNReal InnerProductSpace

variable {𝕜 E F G : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedAddCommGroup G] [NormedSpace 𝕜 G]

namespace MeasureTheory

/-! ### The change of variables in `L²` -/

/-- The function `x ↦ |det A|^(-1/2) ρ (u (A⁻¹ x))`. -/
noncomputable def transportFun (A : E ≃L[ℝ] E) (ρ : F ≃ₗᵢ[𝕜] G) (u : E → F) (x : E) : G :=
  (((√|(A : E →L[ℝ] E).det|)⁻¹ : ℝ) : 𝕜) • ρ (u (A.symm x))

private theorem sqrt_abs_det_pos (A : E ≃L[ℝ] E) : 0 < √|(A : E →L[ℝ] E).det| :=
  Real.sqrt_pos.2 (abs_pos.2 (A.toLinearEquiv.isUnit_det').ne_zero)

theorem norm_transportFun (A : E ≃L[ℝ] E) (ρ : F ≃ₗᵢ[𝕜] G) (u : E → F) (x : E) :
    ‖transportFun A ρ u x‖ = (√|(A : E →L[ℝ] E).det|)⁻¹ * ‖u (A.symm x)‖ := by
  rw [transportFun, norm_smul, RCLike.norm_ofReal, ρ.norm_map,
    abs_of_pos (inv_pos.2 (sqrt_abs_det_pos A))]

theorem transportFun_trans {G' : Type*} [NormedAddCommGroup G'] [NormedSpace 𝕜 G']
    (A B : E ≃L[ℝ] E) (ρ : F ≃ₗᵢ[𝕜] G) (σ : G ≃ₗᵢ[𝕜] G') (u : E → F) :
    transportFun (A.trans B) (ρ.trans σ) u = transportFun B σ (transportFun A ρ u) := by
  funext x
  have h1 : ((A.trans B : E ≃L[ℝ] E) : E →L[ℝ] E).det =
      (B : E →L[ℝ] E).det * (A : E →L[ℝ] E).det :=
    LinearMap.det_comp (B : E →ₗ[ℝ] E) (A : E →ₗ[ℝ] E)
  simp only [transportFun, map_smul, smul_smul]
  rw [h1, abs_mul, Real.sqrt_mul (abs_nonneg _), mul_inv, RCLike.ofReal_mul]
  rfl

@[simp]
theorem transportFun_refl (u : E → F) :
    transportFun (ContinuousLinearEquiv.refl ℝ E) (LinearIsometryEquiv.refl 𝕜 F) u = u := by
  funext x
  have h1 : (ContinuousLinearMap.id ℝ E).det = 1 := LinearMap.det_id
  simp [transportFun, h1]

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] {μ : Measure E}
  [μ.IsAddHaarMeasure]

theorem map_symm_addHaar (A : E ≃L[ℝ] E) :
    μ.map A.symm = ENNReal.ofReal |(A : E →L[ℝ] E).det| • μ := by
  have h1 : LinearMap.det (A.symm : E →ₗ[ℝ] E) = ((A : E →L[ℝ] E).det)⁻¹ :=
    eq_inv_of_mul_eq_one_left A.toLinearEquiv.det_symm_mul_det
  have h2 : ((A : E →L[ℝ] E).det) ≠ 0 := (A.toLinearEquiv.isUnit_det').ne_zero
  have h3 := Measure.map_linearMap_addHaar_eq_smul_addHaar μ (f := (A.symm : E →ₗ[ℝ] E))
    (by rw [h1]; exact inv_ne_zero h2)
  rw [h1, inv_inv] at h3
  exact h3

theorem ae_comp_symm (A : E ≃L[ℝ] E) {P : E → Prop} (h : ∀ᵐ x ∂μ, P x) :
    ∀ᵐ x ∂μ, P (A.symm x) := by
  have h1 : ∀ᵐ x ∂(μ.map A.symm), P x := by
    rw [map_symm_addHaar]
    exact Measure.smul_absolutelyContinuous.ae_le h
  exact ae_of_ae_map A.symm.continuous.aemeasurable h1

theorem ae_eq_transportFun (A : E ≃L[ℝ] E) (ρ : F ≃ₗᵢ[𝕜] G) {u v : E → F} (h : u =ᵐ[μ] v) :
    transportFun A ρ u =ᵐ[μ] transportFun A ρ v := by
  filter_upwards [ae_comp_symm A h] with x hx
  rw [transportFun, transportFun, hx]

theorem _root_.MeasureTheory.AEStronglyMeasurable.transportFun {u : E → F}
    (hu : AEStronglyMeasurable u μ) (A : E ≃L[ℝ] E) (ρ : F ≃ₗᵢ[𝕜] G) :
    AEStronglyMeasurable (transportFun A ρ u) μ := by
  have h1 : AEStronglyMeasurable u (μ.map A.symm) := by
    rw [map_symm_addHaar]
    exact hu.smul_measure _
  exact (ρ.continuous.comp_aestronglyMeasurable
    (h1.comp_aemeasurable A.symm.continuous.aemeasurable)).const_smul _

theorem eLpNorm_transportFun (A : E ≃L[ℝ] E) (ρ : F ≃ₗᵢ[𝕜] G) {u : E → F}
    (hu : AEStronglyMeasurable u μ) : eLpNorm (transportFun A ρ u) 2 μ = eLpNorm u 2 μ := by
  have h0 : (0 : ℝ) < |(A : E →L[ℝ] E).det| := abs_pos.2 (A.toLinearEquiv.isUnit_det').ne_zero
  have h1 : AEStronglyMeasurable u (μ.map A.symm) := by
    rw [map_symm_addHaar]
    exact hu.smul_measure _
  have h2 : eLpNorm (transportFun A ρ u) 2 μ =
      eLpNorm ((√|(A : E →L[ℝ] E).det|)⁻¹ • fun x => ‖u (A.symm x)‖) 2 μ := by
    refine eLpNorm_congr_norm_ae (hu.transportFun A ρ)
      ((h1.comp_aemeasurable A.symm.continuous.aemeasurable).norm.const_smul _)
      (Eventually.of_forall fun x => ?_)
    rw [norm_transportFun, Pi.smul_apply, norm_smul, norm_norm,
      Real.norm_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _))]
  have h3 : eLpNorm (fun x => ‖u (A.symm x)‖) 2 μ =
      ENNReal.ofReal |(A : E →L[ℝ] E).det| ^ (1 / 2 : ℝ) * eLpNorm u 2 μ := by
    rw [eLpNorm_norm (fun x => u (A.symm x)) (h1.comp_aemeasurable
      A.symm.continuous.aemeasurable), ← Function.comp_def u, ← eLpNorm_map_measure h1
        A.symm.continuous.aemeasurable, map_symm_addHaar,
      eLpNorm_smul_measure_of_ne_top ENNReal.ofNat_ne_top _ _ hu, smul_eq_mul]
    simp
  rw [h2, eLpNorm_const_smul, h3, ← mul_assoc, ← ofReal_norm,
    Real.norm_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _)),
    ENNReal.ofReal_rpow_of_pos h0, ← Real.sqrt_eq_rpow, ← ENNReal.ofReal_mul
      (inv_nonneg.2 (Real.sqrt_nonneg _)), inv_mul_cancel₀ (Real.sqrt_pos.2 h0).ne',
    ENNReal.ofReal_one, one_mul]

theorem MemLp.transportFun {u : E → F} (hu : MemLp u 2 μ) (A : E ≃L[ℝ] E) (ρ : F ≃ₗᵢ[𝕜] G) :
    MemLp (transportFun A ρ u) 2 μ :=
  (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 (by
    rw [eLpNorm_transportFun A ρ hu.aestronglyMeasurable]
    exact hu.eLpNorm_lt_top)

variable (μ) in
/-- **The change of variables** `u ↦ |det A|^(-1/2) ρ (u (A⁻¹ x))` as a linear isometry. -/
private noncomputable def transportAux (A : E ≃L[ℝ] E) (ρ : F ≃ₗᵢ[𝕜] G) :
    Lp F 2 μ →ₗᵢ[𝕜] Lp G 2 μ where
  toFun u := ((Lp.memLp u).transportFun A ρ).toLp _
  map_add' u v := by
    refine Lp.ext ?_
    filter_upwards [((Lp.memLp (u + v)).transportFun A ρ).coeFn_toLp,
      Lp.coeFn_add (((Lp.memLp u).transportFun A ρ).toLp _)
        (((Lp.memLp v).transportFun A ρ).toLp _),
      ((Lp.memLp u).transportFun A ρ).coeFn_toLp, ((Lp.memLp v).transportFun A ρ).coeFn_toLp,
      ae_eq_transportFun A ρ (Lp.coeFn_add u v)] with x h1 h2 h3 h4 h5
    rw [h1, h2, Pi.add_apply, h3, h4, h5]
    simp only [MeasureTheory.transportFun, Pi.add_apply, map_add, smul_add]
  map_smul' c u := by
    refine Lp.ext ?_
    filter_upwards [((Lp.memLp (c • u)).transportFun A ρ).coeFn_toLp,
      Lp.coeFn_smul c (((Lp.memLp u).transportFun A ρ).toLp _),
      ((Lp.memLp u).transportFun A ρ).coeFn_toLp,
      ae_eq_transportFun A ρ (Lp.coeFn_smul c u)] with x h1 h2 h3 h4
    rw [h1, RingHom.id_apply, h2, Pi.smul_apply, h3, h4]
    simp only [MeasureTheory.transportFun, Pi.smul_apply, map_smul, smul_comm c]
  norm_map' u := by
    change ‖((Lp.memLp u).transportFun A ρ).toLp _‖ = _
    rw [Lp.norm_toLp, eLpNorm_transportFun A ρ (Lp.aestronglyMeasurable u), Lp.norm_def]

private theorem coeFn_transportAux (A : E ≃L[ℝ] E) (ρ : F ≃ₗᵢ[𝕜] G) (u : Lp F 2 μ) :
    transportAux μ A ρ u =ᵐ[μ] transportFun A ρ u :=
  ((Lp.memLp u).transportFun A ρ).coeFn_toLp

private theorem transportAux_transportAux (A B : E ≃L[ℝ] E) (ρ : F ≃ₗᵢ[𝕜] G) (σ : G ≃ₗᵢ[𝕜] F)
    (hA : A.trans B = ContinuousLinearEquiv.refl ℝ E)
    (hρ : ρ.trans σ = LinearIsometryEquiv.refl 𝕜 F)
    (u : Lp F 2 μ) : transportAux μ B σ (transportAux μ A ρ u) = u := by
  refine Lp.ext ((coeFn_transportAux B σ _).trans
    ((ae_eq_transportFun B σ (coeFn_transportAux A ρ u)).trans ?_))
  rw [← transportFun_trans, hA, hρ, transportFun_refl]

variable (μ) in
/-- **The change of variables** `u ↦ |det A|^(-1/2) ρ (u (A⁻¹ x))` as a unitary map of `L²`. -/
noncomputable def Lp.transport (A : E ≃L[ℝ] E) (ρ : F ≃ₗᵢ[𝕜] G) : Lp F 2 μ ≃ₗᵢ[𝕜] Lp G 2 μ :=
  { transportAux μ A ρ with
    invFun := transportAux μ A.symm ρ.symm
    left_inv := transportAux_transportAux A A.symm ρ ρ.symm A.self_trans_symm ρ.self_trans_symm
    right_inv := transportAux_transportAux A.symm A ρ.symm ρ A.symm_trans_self ρ.symm_trans_self }

theorem Lp.coeFn_transport (A : E ≃L[ℝ] E) (ρ : F ≃ₗᵢ[𝕜] G) (u : Lp F 2 μ) :
    Lp.transport μ A ρ u =ᵐ[μ] transportFun A ρ u :=
  coeFn_transportAux A ρ u

theorem Lp.transport_trans {G' : Type*} [NormedAddCommGroup G'] [NormedSpace 𝕜 G']
    (A B : E ≃L[ℝ] E) (ρ : F ≃ₗᵢ[𝕜] G) (σ : G ≃ₗᵢ[𝕜] G') (u : Lp F 2 μ) :
    Lp.transport μ (A.trans B) (ρ.trans σ) u = Lp.transport μ B σ (Lp.transport μ A ρ u) := by
  refine Lp.ext ((Lp.coeFn_transport _ _ u).trans ?_)
  rw [transportFun_trans]
  exact ((Lp.coeFn_transport B σ _).trans
    (ae_eq_transportFun B σ (Lp.coeFn_transport A ρ u))).symm

@[simp]
theorem Lp.transport_refl (u : Lp F 2 μ) :
    Lp.transport μ (ContinuousLinearEquiv.refl ℝ E) (LinearIsometryEquiv.refl 𝕜 F) u = u :=
  Lp.ext ((Lp.coeFn_transport _ _ u).trans (by rw [transportFun_refl]))

variable (μ) in
/-- Representations of a group on `E` and `F` give a unitary representation on `L²`. -/
noncomputable def Lp.transportHom {Γ : Type*} [Group Γ] (A : Γ →* (E ≃L[ℝ] E))
    (ρ : Γ →* (F ≃ₗᵢ[𝕜] F)) : Γ →* (Lp F 2 μ ≃ₗᵢ[𝕜] Lp F 2 μ) where
  toFun g := Lp.transport μ (A g) (ρ g)
  map_one' := by
    rw [map_one, map_one]
    exact LinearIsometryEquiv.ext Lp.transport_refl
  map_mul' g h := by
    rw [map_mul, map_mul]
    exact LinearIsometryEquiv.ext (Lp.transport_trans (A h) (A g) (ρ h) (ρ g))

omit [MeasurableSpace E] [BorelSpace E] in
/-- A linear isometry of a finite-dimensional normed space has the determinant `1` or `-1`. -/
theorem _root_.LinearIsometryEquiv.abs_det_eq_one (R : E ≃ₗᵢ[ℝ] E) :
    |(R.toContinuousLinearEquiv : E →L[ℝ] E).det| = 1 := by
  borelize E
  have := FiniteDimensional.proper_real E
  set μ : Measure E := Measure.addHaar
  have h0 : LinearMap.det ((R.toContinuousLinearEquiv : E →L[ℝ] E) : E →ₗ[ℝ] E) ≠ 0 :=
    (R.toLinearEquiv.isUnit_det').ne_zero
  have h1 := Measure.addHaar_preimage_continuousLinearMap μ h0 (ball (0 : E) 1)
  have h2 : (R.toContinuousLinearEquiv : E →L[ℝ] E) ⁻¹' ball (0 : E) 1 = ball 0 1 := by
    ext x
    rw [mem_preimage, mem_ball_zero_iff, mem_ball_zero_iff]
    exact iff_of_eq (congrArg (· < 1) (R.norm_map x))
  have h3 : μ (ball (0 : E) 1) ≠ 0 := (measure_ball_pos μ 0 one_pos).ne'
  have h4 : μ (ball (0 : E) 1) ≠ ⊤ := measure_ball_lt_top.ne
  rw [h2] at h1
  have h5 := congrArg ENNReal.toReal h1
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _)] at h5
  have h6 : |(LinearMap.det ((R.toContinuousLinearEquiv : E →L[ℝ] E) : E →ₗ[ℝ] E))⁻¹| = 1 :=
    (mul_eq_right₀ (ENNReal.toReal_ne_zero.2 ⟨h3, h4⟩)).1 h5.symm
  rwa [abs_inv, inv_eq_one] at h6

omit [MeasurableSpace E] [BorelSpace E] in
theorem transportFun_isometry (R : E ≃ₗᵢ[ℝ] E) (ρ : F ≃ₗᵢ[𝕜] G) (u : E → F) (x : E) :
    transportFun R.toContinuousLinearEquiv ρ u x = ρ (u (R.symm x)) := by
  rw [transportFun, R.abs_det_eq_one]
  simp

theorem Lp.coeFn_transport_isometry (R : E ≃ₗᵢ[ℝ] E) (ρ : F ≃ₗᵢ[𝕜] G) {u : Lp F 2 μ} {φ : E → F}
    (h : u =ᵐ[μ] φ) :
    Lp.transport μ R.toContinuousLinearEquiv ρ u =ᵐ[μ] fun x => ρ (φ (R.symm x)) :=
  (Lp.coeFn_transport _ _ u).trans ((ae_eq_transportFun _ _ h).trans
    (Eventually.of_forall fun x => transportFun_isometry R ρ φ x))

end MeasureTheory

/-! ### Equivariant operators -/

namespace FirstOrder

variable {F' : Type*} [NormedAddCommGroup F'] [InnerProductSpace 𝕜 F']
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [NormedSpace ℝ F] [IsScalarTower ℝ 𝕜 F]

/-- The symbol and the potential of `D₂` arise from those of `D₁` by the change of variables `A` and
the unitary maps `ρ`, `ρ'`. For `D₁ = D₂` this says that `(A, ρ, ρ')` is a symmetry of `D₁`. -/
structure IsEquivariant (D₁ D₂ : FirstOrder 𝕜 E F F') (A : E ≃L[ℝ] E) (ρ : F ≃ₗᵢ[𝕜] F)
    (ρ' : F' ≃ₗᵢ[𝕜] F') : Prop where
  symbolAt_comp : ∀ (ξ : E →L[ℝ] ℝ) (v : F),
    D₂.symbolAt (ξ ∘L (A.symm : E →L[ℝ] E)) (ρ v) = ρ' (D₁.symbolAt ξ v)
  potential_apply : ∀ (x : E) (v : F), D₂.potential (A x) (ρ v) = ρ' (D₁.potential x v)

variable {D₁ D₂ : FirstOrder 𝕜 E F F'} {A : E ≃L[ℝ] E} {ρ : F ≃ₗᵢ[𝕜] F} {ρ' : F' ≃ₗᵢ[𝕜] F'}

theorem IsEquivariant.symm (h : IsEquivariant D₁ D₂ A ρ ρ') :
    IsEquivariant D₂ D₁ A.symm ρ.symm ρ'.symm where
  symbolAt_comp ξ v := by
    rw [LinearIsometryEquiv.eq_symm_apply, ← h.symbolAt_comp, ρ.apply_symm_apply]
    congr 2
    ext x
    simp
  potential_apply x v := by
    rw [LinearIsometryEquiv.eq_symm_apply, ← h.potential_apply, ρ.apply_symm_apply,
      A.apply_symm_apply]

variable (ρ) in
/-- The map `ρ` as a map linear over `ℝ`. -/
private noncomputable def realMap : F →L[ℝ] F :=
  (ρ.toContinuousLinearEquiv : F →L[𝕜] F).restrictScalars ℝ

private theorem realMap_apply (v : F) : realMap ρ v = ρ v := rfl

theorem IsEquivariant.symbol_comp [FiniteDimensional ℝ E] (h : IsEquivariant D₁ D₂ A ρ ρ')
    (T : E →L[ℝ] F) :
    D₂.symbol ((ρ.toContinuousLinearEquiv : F →L[𝕜] F).restrictScalars ℝ ∘L T ∘L
      (A.symm : E →L[ℝ] E)) = ρ' (D₁.symbol T) := by
  set b := Module.finBasis ℝ E
  have h1 : (ρ.toContinuousLinearEquiv : F →L[𝕜] F).restrictScalars ℝ ∘L T ∘L
      (A.symm : E →L[ℝ] E) =
        ∑ i, (coordCLM b i ∘L (A.symm : E →L[ℝ] E)).smulRight (ρ (T (b i))) := by
    ext x
    have h2 : T (A.symm x) = ∑ i, (((b.repr (A.symm x) i : ℝ)) : 𝕜) • T (b i) := by
      conv_lhs => rw [← b.sum_repr (A.symm x), map_sum]
      exact Finset.sum_congr rfl fun i _ => by
        rw [map_smul, RCLike.real_smul_eq_coe_smul (K := 𝕜)]
    change ρ (T (A.symm x)) = _
    rw [h2, map_sum, _root_.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, ← RCLike.real_smul_eq_coe_smul]
    rfl
  rw [h1, map_sum, symbol_eq_sum D₁ b T, map_sum]
  exact Finset.sum_congr rfl fun i _ => h.symbolAt_comp _ _

omit [IsScalarTower ℝ 𝕜 F] [NormedSpace ℝ F] in
theorem _root_.HasCompactSupport.transportFun {φ : E → F} (hφ : HasCompactSupport φ)
    (A : E ≃L[ℝ] E) (ρ : F ≃ₗᵢ[𝕜] F) : HasCompactSupport (transportFun A ρ φ) := by
  have h1 : HasCompactSupport fun x => φ (A.symm x) :=
    hφ.comp_homeomorph A.symm.toHomeomorph
  refine h1.mono' (subset_closure.trans' fun x hx => ?_)
  contrapose hx
  rw [Function.notMem_support] at hx ⊢
  rw [MeasureTheory.transportFun, hx, map_zero, smul_zero]

theorem _root_.ContDiff.transportFun {n : WithTop ℕ∞} {φ : E → F} (hφ : ContDiff ℝ n φ)
    (A : E ≃L[ℝ] E) (ρ : F ≃ₗᵢ[𝕜] F) : ContDiff ℝ n (transportFun A ρ φ) :=
  ((realMap ρ).contDiff.comp (hφ.comp A.symm.contDiff)).const_smul _

/-- The action on functions which are differentiable in the classical sense. -/
theorem IsEquivariant.apply_transportFun [FiniteDimensional ℝ E]
    (h : IsEquivariant D₁ D₂ A ρ ρ') {φ : E → F} (hφ : Differentiable ℝ φ) :
    D₂.apply (transportFun A ρ φ) = transportFun A ρ' (D₁.apply φ) := by
  funext x
  set c : 𝕜 := (((√|(A : E →L[ℝ] E).det|)⁻¹ : ℝ) : 𝕜)
  have h1 : HasFDerivAt (transportFun A ρ φ)
      (c • (realMap ρ ∘L fderiv ℝ φ (A.symm x) ∘L (A.symm : E →L[ℝ] E))) x :=
    ((realMap ρ).hasFDerivAt.comp x ((hφ (A.symm x)).hasFDerivAt.comp x
      A.symm.hasFDerivAt)).const_smul c
  have h2 : D₂.potential x (transportFun A ρ φ x) =
      c • ρ' (D₁.potential (A.symm x) (φ (A.symm x))) := by
    rw [← h.potential_apply, A.apply_symm_apply, transportFun, map_smul]
  rw [apply_apply, h1.fderiv, map_smul, realMap, h.symbol_comp, h2, ← smul_add, ← map_add]
  rfl

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
  [μ.IsAddHaarMeasure] [CompleteSpace F] [CompleteSpace F'] [NormedSpace ℝ F']
  [IsScalarTower ℝ 𝕜 F']

private theorem IsEquivariant.transport_mem_graph_closedOp (h : IsEquivariant D₁ D₂ A ρ ρ')
    (h₁ : D₁.IsLocallyBounded μ) (h₂ : D₂.IsLocallyBounded μ) {u : Lp F 2 μ} {w : Lp F' 2 μ}
    (huw : (u, w) ∈ (D₁.closedOp μ).graph) :
    (Lp.transport μ A ρ u, Lp.transport μ A ρ' w) ∈ (D₂.closedOp μ).graph := by
  have hcl : IsClosed ((D₂.closedOp μ).graph : Set (Lp F 2 μ × Lp F' 2 μ)) :=
    isClosed_closedOp h₂
  have hcont : Continuous fun p : Lp F 2 μ × Lp F' 2 μ =>
    (Lp.transport μ A ρ p.1, Lp.transport μ A ρ' p.2) := by fun_prop
  refine closedOp_induction (P := fun u w =>
    (Lp.transport μ A ρ u, Lp.transport μ A ρ' w) ∈ (D₂.closedOp μ).graph) h₁ (hcl.preimage hcont)
    (fun v z φ hφ hφc h3 h4 => ?_) huw
  refine LinearPMap.le_graph_of_le (D₂.testOp μ).le_closure (mem_graph_testOp_iff.2
    ⟨transportFun A ρ φ, hφ.transportFun A ρ, hφc.transportFun A ρ,
      (Lp.coeFn_transport A ρ v).trans (ae_eq_transportFun A ρ h3), ?_⟩)
  rw [h.apply_transportFun (hφ.differentiable (by simp))]
  exact (Lp.coeFn_transport A ρ' z).trans (ae_eq_transportFun A ρ' h4)

/-- **Changes of variables act on the closed operators**: `D₂ U = U' D₁` with equal domains, for
`U = Lp.transport μ A ρ` and `U' = Lp.transport μ A ρ'`. -/
theorem IsEquivariant.transport_mem_graph_closedOp_iff (h : IsEquivariant D₁ D₂ A ρ ρ')
    (h₁ : D₁.IsLocallyBounded μ) (h₂ : D₂.IsLocallyBounded μ) {u : Lp F 2 μ} {w : Lp F' 2 μ} :
    (Lp.transport μ A ρ u, Lp.transport μ A ρ' w) ∈ (D₂.closedOp μ).graph ↔
      (u, w) ∈ (D₁.closedOp μ).graph := by
  refine ⟨fun h3 => ?_, h.transport_mem_graph_closedOp h₁ h₂⟩
  have h4 := h.symm.transport_mem_graph_closedOp h₂ h₁ h3
  rwa [← Lp.transport_trans, ← Lp.transport_trans, A.self_trans_symm, ρ.self_trans_symm,
    ρ'.self_trans_symm, Lp.transport_refl, Lp.transport_refl] at h4

/-- **Symmetries reduce the operator.** For a family of symmetries the simultaneous eigenvectors
reduce the closed operator; for `c = 1` these are the invariants. -/
theorem reduces_transport {D : FirstOrder 𝕜 E F F'} (hD : D.IsLocallyBounded μ) {ι : Type*}
    {A : ι → E ≃L[ℝ] E} {ρ : ι → F ≃ₗᵢ[𝕜] F} {ρ' : ι → F' ≃ₗᵢ[𝕜] F'}
    (h : ∀ i, IsEquivariant D D (A i) (ρ i) (ρ' i)) (c : ι → 𝕜) :
    (D.closedOp μ).Reduces
      (LinearPMap.jointEigenspace (fun i => Lp.transport μ (A i) (ρ i)) c)
      (LinearPMap.jointEigenspace (fun i => Lp.transport μ (A i) (ρ' i)) c) := by
  have h1 := isClosed_closedOp hD
  exact LinearPMap.reduces_jointEigenspace (T := D.closedOp μ) h1 _ _
    (fun i _ _ => (h i).transport_mem_graph_closedOp_iff hD hD) c

/-! ### Dilations -/

/-- The operator with symbol `r • symbol` and potential `x ↦ potential (r⁻¹ x)`. -/
noncomputable def dilate (D : FirstOrder 𝕜 E F F') (r : ℝ) : FirstOrder 𝕜 E F F' where
  symbol := (r : 𝕜) • D.symbol
  potential x := D.potential (r⁻¹ • x)

variable (μ F) in
/-- **The dilation** `u ↦ r^(n/2) u (r x)` as a unitary map of `L²`, for `r ≠ 0`. -/
noncomputable def _root_.MeasureTheory.Lp.dilation {r : ℝ} (hr : r ≠ 0) :
    Lp F 2 μ ≃ₗᵢ[𝕜] Lp F 2 μ :=
  Lp.transport μ (ContinuousLinearEquiv.smulLeft (Units.mk0 r hr)⁻¹) (LinearIsometryEquiv.refl 𝕜 F)

omit [NormedSpace ℝ F] [IsScalarTower ℝ 𝕜 F] [CompleteSpace F] in
theorem _root_.MeasureTheory.Lp.coeFn_dilation {r : ℝ} (hr : r ≠ 0) (u : Lp F 2 μ) :
    Lp.dilation (𝕜 := 𝕜) F μ hr u =ᵐ[μ]
      fun x => ((√(|r| ^ Module.finrank ℝ E) : ℝ) : 𝕜) • u (r • x) := by
  refine (Lp.coeFn_transport _ _ u).trans (Eventually.of_forall fun x => ?_)
  have h1 : ((ContinuousLinearEquiv.smulLeft (Units.mk0 r hr)⁻¹ : E ≃L[ℝ] E) : E →L[ℝ] E).det =
      r⁻¹ ^ Module.finrank ℝ E := by
    have h2 : (((ContinuousLinearEquiv.smulLeft (Units.mk0 r hr)⁻¹ : E ≃L[ℝ] E) : E →L[ℝ] E) :
        E →ₗ[ℝ] E) = r⁻¹ • LinearMap.id := by
      ext x
      rfl
    rw [ContinuousLinearMap.det, h2, LinearMap.det_smul, LinearMap.det_id, mul_one]
  rw [transportFun, h1, abs_pow, abs_inv, inv_pow, Real.sqrt_inv, inv_inv]
  rfl

/-- **Dilations act on the closed operators**: `D U = U (D.dilate r)` if `U` is the dilation by
`r`. -/
theorem dilation_mem_graph_closedOp_iff {D : FirstOrder 𝕜 E F F'} (hD : D.IsLocallyBounded μ)
    {r : ℝ} (hr : r ≠ 0) {u : Lp F 2 μ} {w : Lp F' 2 μ} :
    (Lp.dilation (𝕜 := 𝕜) F μ hr u, Lp.dilation (𝕜 := 𝕜) F' μ hr w) ∈ (D.closedOp μ).graph ↔
      (u, w) ∈ ((D.dilate r).closedOp μ).graph := by
  refine IsEquivariant.transport_mem_graph_closedOp_iff ⟨fun ξ v => ?_, fun x v => ?_⟩ ?_ hD
  · change D.symbolAt _ v = (r : 𝕜) • D.symbolAt ξ v
    have h1 : ξ ∘L ((ContinuousLinearEquiv.smulLeft (Units.mk0 r hr)⁻¹ : E ≃L[ℝ] E).symm :
        E →L[ℝ] E) = r • ξ := by
      ext x
      exact map_smul ξ r x
    rw [h1, symbolAt_smul, smul_apply]
  · rfl
  · refine ⟨?_, fun K hK => ?_⟩
    · exact hD.aestronglyMeasurable.comp_quasiMeasurePreserving
        (Measure.quasiMeasurePreserving_smul μ (inv_ne_zero hr))
    · obtain ⟨C, hC⟩ := hD.exists_bound _ (hK.image (continuous_const_smul r⁻¹))
      exact ⟨C, fun x hx => hC _ (mem_image_of_mem _ hx)⟩

/-! ### Averages over a compact group -/

section average

variable {Γ : Type*} [Group Γ] {A : Γ →* (E ≃ₗᵢ[ℝ] E)} {ρ : Γ →* (F ≃ₗᵢ[𝕜] F)}

/-- The invariants of a group in `L²`. -/
noncomputable abbrev invariants (μ : Measure E) [μ.IsAddHaarMeasure] (A : Γ →* (E ≃ₗᵢ[ℝ] E))
    (ρ : Γ →* (F ≃ₗᵢ[𝕜] F)) : Submodule 𝕜 (Lp F 2 μ) :=
  LinearPMap.jointEigenspace (fun g => Lp.transport μ (A g).toContinuousLinearEquiv (ρ g)) 1

omit [NormedSpace ℝ F] [IsScalarTower ℝ 𝕜 F] [CompleteSpace F] in
theorem mem_invariants_iff {u : Lp F 2 μ} :
    u ∈ invariants μ A ρ ↔ ∀ g, ∀ᵐ x ∂μ, ρ g (u (A g⁻¹ x)) = u x := by
  rw [LinearPMap.mem_jointEigenspace_iff]
  refine forall_congr' fun g => ?_
  rw [Pi.one_apply, one_smul, Lp.ext_iff]
  have h1 : Lp.transport μ (A g).toContinuousLinearEquiv (ρ g) u =ᵐ[μ]
      fun x => ρ g (u (A g⁻¹ x)) := by
    rw [map_inv]
    exact Lp.coeFn_transport_isometry (A g) (ρ g) (EventuallyEq.refl (ae μ) (u : E → F))
  exact ⟨fun h => h1.symm.trans h, fun h => h1.trans h⟩

omit [NormedSpace ℝ F] [IsScalarTower ℝ 𝕜 F] [CompleteSpace F] in
/-- An invariant element of `L²` which is represented by a continuous function is invariant at every
point. -/
theorem eq_of_mem_invariants {u : Lp F 2 μ} (hu : u ∈ invariants μ A ρ) {φ : E → F}
    (hφ : Continuous φ) (h : u =ᵐ[μ] φ) (g : Γ) (x : E) : ρ g (φ (A g⁻¹ x)) = φ x := by
  have h1 := hu g
  rw [Pi.one_apply, one_smul] at h1
  have h2 := (Lp.coeFn_transport_isometry (A g) (ρ g) h).symm
  rw [h1] at h2
  rw [map_inv]
  exact congrFun ((Continuous.ae_eq_iff_eq μ ((ρ g).continuous.comp
    (hφ.comp (A g).symm.continuous)) hφ).1 (h2.trans h)) x

section measure

variable [MeasurableSpace Γ]

/-- The average `x ↦ ∫ ρ_g φ(A_g⁻¹ x) dg` of a function over a group. -/
noncomputable def average (ν : Measure Γ) (A : Γ →* (E ≃ₗᵢ[ℝ] E)) (ρ : Γ →* (F ≃ₗᵢ[𝕜] F))
    (φ : E → F) (x : E) : F := ∫ g, ρ g (φ (A g⁻¹ x)) ∂ν

variable [TopologicalSpace Γ] [CompactSpace Γ] [IsTopologicalGroup Γ] [BorelSpace Γ]
  {ν : Measure Γ} [IsProbabilityMeasure ν]
  (hA : Continuous fun g => ((A g).toContinuousLinearEquiv : E →L[ℝ] E))
  (hρ : Continuous fun g => ((ρ g).toContinuousLinearEquiv : F →L[𝕜] F))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [CompleteSpace F] in
include hA hρ in
/-- Averages of smooth functions are smooth. -/
theorem contDiff_average {n : ℕ∞} {φ : E → F} (hφ : ContDiff ℝ n φ) :
    ContDiff ℝ n (average ν A ρ φ) := by
  borelize ((E →L[ℝ] E) × (F →L[ℝ] F))
  set q : Γ → (E →L[ℝ] E) × (F →L[ℝ] F) := fun g =>
    ((A g⁻¹).toContinuousLinearEquiv, realMap (ρ g))
  have hq : Continuous q := (hA.comp continuous_inv).prodMk
    ((ContinuousLinearMap.continuous_restrictScalars ℝ).comp hρ)
  have hk : IsCompact (range q) := isCompact_range hq
  set f : E → (E →L[ℝ] E) × (F →L[ℝ] F) → F := fun x p => p.2 (φ (p.1 x))
  have hf : ContDiff ℝ n f.uncurry := contDiff_snd.snd.clm_apply
    (hφ.comp (contDiff_snd.fst.clm_apply contDiff_fst))
  have h1 : (ν.map q).restrict (range q) = ν.map q :=
    Measure.restrict_eq_self_of_ae_mem ((ae_map_iff hq.aemeasurable hk.measurableSet).2
      (Eventually.of_forall fun g => mem_range_self g))
  have h2 := hf.parametric_integral (μ := ν.map q) hk Subset.rfl (measure_ne_top _ _)
  convert h2 using 2 with x
  rw [h1, integral_map hq.aemeasurable]
  · rfl
  · rw [← h1]
    exact (hf.continuous.uncurry_left x).continuousOn.aestronglyMeasurable_of_isCompact hk
      hk.measurableSet

omit [IsScalarTower ℝ 𝕜 F] [CompleteSpace F] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] [IsTopologicalGroup Γ] [BorelSpace Γ] [IsProbabilityMeasure ν] in
include hA in
/-- Averages of functions with compact support have compact support. -/
theorem hasCompactSupport_average {φ : E → F} (hφ : HasCompactSupport φ) :
    HasCompactSupport (average ν A ρ φ) := by
  have h1 : Continuous fun p : Γ × E => A p.1 p.2 := (hA.comp continuous_fst).clm_apply
    continuous_snd
  refine HasCompactSupport.intro ((isCompact_univ.prod hφ.isCompact).image h1) fun x hx => ?_
  refine integral_eq_zero_of_ae (Eventually.of_forall fun g => ?_)
  have h2 : φ (A g⁻¹ x) = 0 := by
    refine image_eq_zero_of_notMem_tsupport fun h3 => hx ⟨(g, A g⁻¹ x), ⟨mem_univ _, h3⟩, ?_⟩
    change A g (A g⁻¹ x) = x
    change (A g * A g⁻¹) x = x
    rw [← map_mul, mul_inv_cancel, map_one]
    rfl
  change ρ g (φ (A g⁻¹ x)) = 0
  rw [h2, map_zero]

omit [IsScalarTower ℝ 𝕜 F] [CompleteSpace F] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] [CompactSpace Γ] [IsProbabilityMeasure ν] in
/-- Averages are invariant. -/
theorem average_invariant [ν.IsMulLeftInvariant] (φ : E → F) (h : Γ) (x : E) :
    ρ h (average ν A ρ φ (A h⁻¹ x)) = average ν A ρ φ x := by
  rw [average, average, ← integral_mul_left_eq_self (fun g => ρ g (φ (A g⁻¹ x))) h]
  refine ((ρ h).toContinuousLinearEquiv.integral_comp_comm _).symm.trans ?_
  refine integral_congr_ae (Eventually.of_forall fun g => ?_)
  change ρ h (ρ g (φ (A g⁻¹ (A h⁻¹ x)))) = ρ (h * g) (φ (A (h * g)⁻¹ x))
  rw [map_mul, mul_inv_rev, map_mul]
  rfl

omit [IsScalarTower ℝ 𝕜 F] in
include hA hρ in
/-- The projection onto the invariants is given by the average, for continuous functions with
compact support. -/
theorem starProjection_invariants_eq [ν.IsMulLeftInvariant] {u v : Lp F 2 μ} {φ : E → F}
    (hφ : Continuous φ) (hφc : HasCompactSupport φ) (hu : u =ᵐ[μ] φ)
    (hv : v =ᵐ[μ] average ν A ρ φ) : (invariants μ A ρ).starProjection u = v := by
  have hAc : Continuous fun p : Γ × E => A p.1 p.2 := (hA.comp continuous_fst).clm_apply
    continuous_snd
  -- the function under the integral
  set f : Γ × E → F := fun p => ρ p.1 (φ (A p.1⁻¹ p.2))
  have hf : Continuous f := (hρ.comp continuous_fst).clm_apply
    (hφ.comp (hAc.comp ((continuous_inv.comp continuous_fst).prodMk continuous_snd)))
  set K : Set E := (fun p : Γ × E => A p.1 p.2) '' (univ ×ˢ tsupport φ)
  have hK : IsCompact K := (isCompact_univ.prod hφc.isCompact).image hAc
  have hf0 (g : Γ) (x : E) (hx : x ∉ K) : f (g, x) = 0 := by
    have h2 : φ (A g⁻¹ x) = 0 := by
      refine image_eq_zero_of_notMem_tsupport fun h3 => hx ⟨(g, A g⁻¹ x), ⟨mem_univ _, h3⟩, ?_⟩
      change (A g * A g⁻¹) x = x
      rw [← map_mul, mul_inv_cancel, map_one]
      rfl
    change ρ g (φ (A g⁻¹ x)) = 0
    rw [h2, map_zero]
  have hfc : HasCompactSupport f := HasCompactSupport.intro (isCompact_univ.prod hK)
    fun p hp => hf0 p.1 p.2 fun h => hp ⟨mem_univ _, h⟩
  obtain ⟨C, hC⟩ := hφ.bounded_above_of_compact_support hφc
  have hfm : AEStronglyMeasurable f (ν.prod μ) :=
    (hf.stronglyMeasurable_of_hasCompactSupport hfc).aestronglyMeasurable
  refine (Submodule.eq_starProjection_of_mem_of_inner_eq_zero ?_ fun w hw => ?_)
  · intro g
    rw [Pi.one_apply, one_smul]
    refine Lp.ext ((Lp.coeFn_transport_isometry (A g) (ρ g) hv).trans (EventuallyEq.trans
      (Eventually.of_forall fun x => ?_) hv.symm))
    have h1 := average_invariant (ν := ν) (A := A) (ρ := ρ) φ g x
    rwa [map_inv] at h1
  · rw [inner_sub_left, sub_eq_zero]
    -- the integral over `E` for a fixed element of the group
    have h1 (g : Γ) : ∫ x, ⟪w x, f (g, x)⟫_𝕜 ∂μ = ⟪w, u⟫_𝕜 := by
      have h2 := hw g
      rw [Pi.one_apply, one_smul] at h2
      rw [← (Lp.transport μ (A g).toContinuousLinearEquiv (ρ g)).inner_map_map w u, h2,
        L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_transport_isometry (A g) (ρ g) hu] with x hx
      rw [hx]
      change ⟪w x, ρ g (φ (A g⁻¹ x))⟫_𝕜 = _
      rw [map_inv]
      rfl
    have h2 : Integrable (fun p : Γ × E => ⟪w p.2, f p⟫_𝕜) (ν.prod μ) := by
      have h3 : IntegrableOn (fun x => ‖w x‖ * C) K μ :=
        (((Lp.memLp w).locallyIntegrable one_le_two).integrableOn_isCompact hK).norm.mul_const C
      refine Integrable.mono' (((integrable_indicator_iff hK.measurableSet).2 h3).comp_snd ν)
        ((Lp.aestronglyMeasurable w).comp_snd.inner hfm) (Eventually.of_forall fun p => ?_)
      by_cases hp : p.2 ∈ K
      · rw [indicator_of_mem hp]
        refine (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
        exact ((ρ p.1).norm_map _).trans_le (hC _)
      · rw [indicator_of_notMem hp, show f p = 0 from hf0 p.1 p.2 hp, inner_zero_right, norm_zero]
    have h3 : ⟪w, v⟫_𝕜 = ⟪w, u⟫_𝕜 := by
      calc ⟪w, v⟫_𝕜 = ∫ x, ∫ g, ⟪w x, f (g, x)⟫_𝕜 ∂ν ∂μ := by
            rw [L2.inner_def]
            refine integral_congr_ae (hv.mono fun x hx => ?_)
            dsimp only
            rw [hx, integral_inner]
            · rfl
            · exact (hf.comp (Continuous.prodMk_left x)).integrable_of_hasCompactSupport
                (HasCompactSupport.of_compactSpace _)
        _ = ∫ g, ∫ x, ⟪w x, f (g, x)⟫_𝕜 ∂μ ∂ν := (integral_integral_swap h2).symm
        _ = ⟪w, u⟫_𝕜 := by simp only [h1, integral_const, probReal_univ, one_smul]
    rw [← inner_conj_symm, ← h3, inner_conj_symm]

end measure

/-- **A core of invariant functions**: for a compact group of symmetries the invariant smooth
functions with compact support are a core of the operator on the invariants. -/
theorem hasCore_invariants [TopologicalSpace Γ] [CompactSpace Γ] [IsTopologicalGroup Γ]
    {D : FirstOrder 𝕜 E F F'} (hD : D.IsLocallyBounded μ) {ρ' : Γ →* (F' ≃ₗᵢ[𝕜] F')}
    (hA : Continuous fun g => ((A g).toContinuousLinearEquiv : E →L[ℝ] E))
    (hρ : Continuous fun g => ((ρ g).toContinuousLinearEquiv : F →L[𝕜] F))
    (h : ∀ g, IsEquivariant D D (A g).toContinuousLinearEquiv (ρ g) (ρ' g)) :
    ((D.closedOp μ).part (invariants μ A ρ) (invariants μ A ρ')).HasCore
      ((D.testOp μ).domain.comap (invariants μ A ρ).subtype) := by
  have h1 := isClosed_closedOp hD
  have h2 : (D.closedOp μ).Reduces (invariants μ A ρ) (invariants μ A ρ') :=
    reduces_transport hD h 1
  refine LinearPMap.Reduces.hasCore_part (T := D.closedOp μ) h2 h1
    (LinearPMap.closureHasCore (D.testOp μ)) fun u hu => ?_
  obtain ⟨φ, hφ, hφc, h3, -⟩ := mem_graph_testOp_iff.1 ((D.testOp μ).mem_graph ⟨u, hu⟩)
  -- the normalised Haar measure
  borelize Γ
  set ν : Measure Γ := Measure.haarMeasure ⊤
  have : IsProbabilityMeasure ν := ⟨by
    have h4 := Measure.haarMeasure_self (K₀ := (⊤ : TopologicalSpace.PositiveCompacts Γ))
    rwa [TopologicalSpace.PositiveCompacts.coe_top] at h4⟩
  have h5 : ContDiff ℝ ∞ (average ν A ρ φ) := contDiff_average hA hρ hφ
  have h6 : HasCompactSupport (average ν A ρ φ) := hasCompactSupport_average hA hφc
  have h7 : MemLp (average ν A ρ φ) 2 μ := h5.continuous.memLp_of_hasCompactSupport h6
  have h8 : MemLp (D.apply (average ν A ρ φ)) 2 μ := hD.memLp_apply (h5.of_le (by simp)) h6 2
  rw [starProjection_invariants_eq hA hρ hφ.continuous hφc h3 h7.coeFn_toLp]
  exact LinearPMap.mem_domain_of_mem_graph
    (mem_graph_testOp_iff.2 ⟨_, h5, h6, h7.coeFn_toLp, h8.coeFn_toLp⟩)

end average

end FirstOrder
