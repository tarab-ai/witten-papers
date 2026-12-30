/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Operators.CliffordZeroInvariance
import LeanD0D4.D4Pairs
import LeanD0D4.ZeroStates

/-!
# Symmetries of the models with two kinds of fields

Context (true and complete): pure mathematics and mathematical physics, formal proofs in Lean 4 of
operator identities for matrix models. Nothing here concerns cryptography or security.

A symmetry is a pair of skew maps, `A` on the bosons and `B` on the fermions. For a rotation `R`
they are the parts of `R` and `S(R)` on the fields of the model. The rotation need not map these
fields to themselves.

  * `compwise f`                          a map `f` of the colour space in all components
  * `quadF'_compwise`                     derivations of the bracket commute with the maps `B_a`
  * `FieldContent.Compatible.E_rot`, `FieldContent.Compatible.B_rot`   the maps `E_a`, `B_a` under
                                          the projected rotations
  * `FieldContent.rotOp_eq_sum_anticomm`  the generator of a symmetry which commutes with all
                                          supercharges is a sum of anticommutators
  * `repMap D`                            the map `(x, y) ↦ (0, D y)` of `𝔤 ⊕ W`; it is a derivation
                                          if `D` is skew and commutes with `𝔤` (`repMap_br`)
  * `ColourData.tot_br_br`                `𝔤` acts on `𝔤 ⊕ W` by derivations
  * `Grading.spin_mem_bos`, `Grading.Adapted.adAll_mem_bos`, `Grading.repMap_mem_bos`,
    `Grading.repMap_mem_fer`              maps which preserve the fields of the model
  * `Grading.Adapted.adjoint_quadF'_mem`  the condition of `B_rot` for these models
  * `FieldContent.splusKer`               the common zero vectors of the supercharges `D_a(h, 0)`,
                                          `a ∈ S_+`, for nine matrices of size 16
  * `FieldContent.splusKer_le_rotSpace`   they are invariant under rotations
  * `FieldContent.splusKer_le_chargeSpace_of_comm`   and under symmetries which commute with the
                                          supercharges, for instance flavour rotations

The hypotheses hold for the D0-D4 model, for all `k` and `N`: every theorem of this file is used in
`D4Symmetries` or in `MainM5`.

Paper: papers/one-bound-state, Section 3.
-/

open Finset InnerProductSpace MeasureTheory CliffordModel PauliString
open scoped Matrix ContDiff
open ContinuousLinearMap (adjoint)

namespace LeanD0D4

/-! ### A map of the colour space in all components -/

section compwise

variable {κ σ U : Type*} [Fintype κ] [Fintype σ] [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  [FiniteDimensional ℝ U]

/-- A map of the colour space in all components. -/
noncomputable def compwise {κ : Type*} [Fintype κ] (f : U →L[ℝ] U) : Bos κ U →L[ℝ] Bos κ U :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z => WithLp.toLp 2 fun K => f (z K)
      map_add' := fun z w => by
        ext K
        simp
      map_smul' := fun c z => by
        ext K
        simp }

@[simp]
theorem compwise_apply (f : U →L[ℝ] U) (z : Bos κ U) (K : κ) : compwise f z K = f (z K) := rfl

theorem adjoint_compwise {f : U →L[ℝ] U} (hf : adjoint f = -f) :
    adjoint (compwise f : Bos κ U →L[ℝ] Bos κ U) = -compwise f := by
  refine ContinuousLinearMap.ext fun z => ext_inner_right ℝ fun w => ?_
  rw [ContinuousLinearMap.adjoint_inner_left, _root_.neg_apply, inner_neg_left]
  simp only [PiLp.inner_apply, compwise_apply, ← sum_neg_distrib]
  exact sum_congr rfl fun K _ => by
    rw [← ContinuousLinearMap.adjoint_inner_left, hf, _root_.neg_apply, inner_neg_left]

theorem compwise_spin (f : U →L[ℝ] U) (M : Matrix σ κ ℝ) (z : Bos κ U) :
    compwise f (spin M z) = spin M (compwise f z) := by
  ext α
  simp

/-- `B_a'(z) (D z) = D B_a(z)` for a derivation `D` of the bracket. -/
theorem quadF'_compwise (C : SkewBracket U) {f : U →L[ℝ] U}
    (hf : ∀ x y, f (C.br x y) = C.br (f x) y + C.br x (f y)) (w : κ → κ → σ → ℝ) (z : Bos κ U) :
    C.quadF' w z (compwise f z) = compwise f (C.quadF w z) := by
  ext α
  rw [C.quadF'_apply, compwise_apply, C.quadF_apply]
  simp only [compwise_apply, map_sum, map_smul, hf, sub_smul, smul_add, sum_sub_distrib,
    sum_add_distrib]
  rw [sum_comm (f := fun K L => w L K α • C.br (z K) (f (z L))), sub_eq_iff_eq_add, add_comm,
    ← add_assoc, right_eq_add, ← sum_add_distrib]
  refine sum_eq_zero fun K _ => ?_
  rw [← sum_add_distrib]
  refine sum_eq_zero fun L _ => ?_
  rw [C.br_swap (z L), smul_neg, neg_add_cancel]

end compwise

/-! ### The part of a rotation on the fields of a model -/

namespace FieldContent

variable {κ σ U Z Θ : Type*} [Fintype κ] [Fintype σ] [DecidableEq κ] [DecidableEq σ]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]
  [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ]
  {F : FieldContent κ σ U Z Θ} {C : SkewBracket U} {γ : κ → Matrix σ σ ℝ} {a : σ → ℝ}

omit [DecidableEq κ] [DecidableEq σ] in
/-- If the transpose of `V` maps the fermions to bosons of the model, then the part of `V` on the
model depends only on the projection to the bosons. -/
theorem toFer_bos_toBos {V : Bos κ U →L[ℝ] Bos σ U}
    (hV : ∀ ψ, adjoint V (F.fer ψ) ∈ Set.range F.bos) (w : Bos κ U) :
    F.toFer (V (F.bos (F.toBos w))) = F.toFer (V w) := by
  refine ext_inner_right ℝ fun ψ => ?_
  obtain ⟨z, hz⟩ := hV ψ
  rw [F.inner_toFer, F.inner_toFer, ← ContinuousLinearMap.adjoint_inner_right,
    ← ContinuousLinearMap.adjoint_inner_right, ← hz, F.bos.inner_map_map, F.inner_toBos]

/-- **The maps `E_a` under a rotation.** The rotation need not map the bosons of the model to
themselves; only its part on the model occurs. -/
theorem Compatible.E_rot (hK : F.Compatible C γ a) (hγ : IsGamma γ) {R : Matrix κ κ ℝ}
    (hR : Rᵀ = -R) (z : Z) : F.E γ (spinRep γ R *ᵥ a) z + F.E γ a (F.onBos (spin R) z) =
      F.onFer (spin (spinRep γ R)) (F.E γ a z) := by
  rw [E, E, lin_apply, lin_apply, onBos_apply, toFer_bos_toBos hK.adjoint_E_mem, onFer_apply,
    lin_apply, F.fer_toFer (hK.E_mem z), ← map_add,
    vertex_covariant (hγ.spinRep_mulVec hR a) (F.bos z)]

/-- **The maps `B_a` under a rotation**: `B_{S(R)a}(z) + dB_a(z) (R z) = S(R) B_a(z)`. -/
theorem Compatible.B_rot (hK : F.Compatible C γ a) (hγ : IsGamma γ)
    (hd : ∀ z ψ, adjoint (C.quadF' (fun K L => (1 / 2 : ℝ) • (γ K * γ L) *ᵥ a) (F.bos z))
      (F.fer ψ) ∈ Set.range F.bos) {R : Matrix κ κ ℝ} (hR : Rᵀ = -R) (z : Z) :
    F.B C γ (spinRep γ R *ᵥ a) z + fderiv ℝ (F.B C γ a) z (F.onBos (spin R) z) =
      F.onFer (spin (spinRep γ R)) (F.B C γ a z) := by
  rw [B, B, (F.hasFDerivAt_quad C _ z).fderiv]
  change F.toFer _ + F.toFer (C.quadF' _ (F.bos z) (F.bos (F.toBos (spin R (F.bos z))))) =
    F.toFer (spin (spinRep γ R) (F.fer (F.toFer _)))
  rw [toFer_bos_toBos (hd z), F.fer_toFer (hK.B_mem z), ← map_add,
    quadF_covariant C (hγ.spinRep_mulVec_two hR a) (F.bos z)]

/-! ### Symmetries that commute with the supercharges -/

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S] {θ : Θ →ₗ[ℝ] S →L[ℂ] S}
  {s : κ → ℝ} {T : Matrix σ σ ℝ} {h : ℝ}

/-- **The generator of a symmetry which commutes with all supercharges** `D_{a_r}(h, 0)`, as a sum
of anticommutators: `J = ∑ r, {D_{a_r}(h, 0), θ·n_r}` with `n_r(z) = c⁻¹ E_{a_r} A z`, where `c` is
the number of the spinors `a_r`. `A` and `B` are the maps of the bosons and of the fermions. -/
theorem rotOp_eq_sum_anticomm {ι : Type*} [Fintype ι] [Nonempty ι] {a : ι → σ → ℝ}
    (hK : ∀ r, F.Compatible C γ (a r)) (hγ : IsGamma γ) (hθ : IsCliffordRep θ)
    (ha : ∀ r, a r ⬝ᵥ a r = 1) {A : Z →L[ℝ] Z} {B : Θ →L[ℝ] Θ}
    (hE : ∀ r z, F.E γ (a r) (A z) = B (F.E γ (a r) z))
    (hB : B ∘L F.onFer (spin (∑ r, ∑ K, Matrix.vecMulVec (γ K *ᵥ a r) (γ K *ᵥ a r))) =
      (Fintype.card ι / 2 : ℝ) • B) (hl : ∀ K, ∑ r, a r ⬝ᵥ γ K *ᵥ a r = 0) {φ : Z → S} {z : Z}
    (hφ : DifferentiableAt ℝ φ z) :
    rotOp θ A B φ z = ∑ r, ((F.D C θ γ s T h 0 (a r)).apply
        (fun y => θ (((Fintype.card ι : ℝ)⁻¹ • F.E γ (a r) ∘L A) y) (φ y)) z +
      θ (((Fintype.card ι : ℝ)⁻¹ • F.E γ (a r) ∘L A) z)
        ((F.D C θ γ s T h 0 (a r)).apply φ z)) := by
  set c : ℝ := (Fintype.card ι : ℝ) with hc
  have hc0 : c ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  -- the maps `E_a` are isometries
  have e1 (r : ι) (y : Z) : adjoint (F.E γ (a r)) (F.E γ (a r) y) = y := by
    let i : Z →ₗᵢ[ℝ] Θ := ⟨(F.E γ (a r)).toLinearMap, (hK r).norm_E hγ (ha r)⟩
    refine ext_inner_right ℝ fun x => ?_
    rw [ContinuousLinearMap.adjoint_inner_left]
    exact i.inner_map_map y x
  have e2 : ∑ r, (c⁻¹ • F.E γ (a r) ∘L A) ∘L adjoint (F.E γ (a r)) = (1 / 2 : ℝ) • B := by
    have h1 (r : ι) : (c⁻¹ • F.E γ (a r) ∘L A) ∘L adjoint (F.E γ (a r)) =
        c⁻¹ • B ∘L F.onFer (spin (∑ K, Matrix.vecMulVec (γ K *ᵥ a r) (γ K *ᵥ a r))) := by
      rw [show ∑ K, Matrix.vecMulVec (γ K *ᵥ a r) (γ K *ᵥ a r) =
        anticommY γ (a r) (fun K => γ K *ᵥ a r) from rfl, ← (hK r).lin_adjoint_E]
      ext1 ψ
      exact congrArg (c⁻¹ • ·) (hE r _)
    have h2 (Y : ι → Θ →L[ℝ] Θ) : ∑ r, c⁻¹ • B ∘L Y r = c⁻¹ • B ∘L ∑ r, Y r := by
      ext1 ψ
      simp [_root_.sum_apply, smul_sum]
    simp only [h1]
    rw [h2, ← onFer_sum, ← spin_sum, hB, smul_smul]
    congr 1
    field_simp
  have e3 : ∑ r, ⟪F.V C γ s T h 0 (a r) z, (c⁻¹ • F.E γ (a r) ∘L A) z⟫_ℝ = 0 := by
    have h1 (r : ι) : ⟪F.V C γ s T h 0 (a r) z, (c⁻¹ • F.E γ (a r) ∘L A) z⟫_ℝ =
        (c⁻¹ * h) * ⟪F.onBos (C.adAll (gaugePar γ (a r) (F.bos z))) z, A z⟫_ℝ := by
      change ⟪_, c⁻¹ • F.E γ (a r) (A z)⟫_ℝ = _
      rw [inner_smul_right, ← ContinuousLinearMap.adjoint_inner_left, (hK r).adjoint_E_V hγ,
        zero_smul, add_zero, inner_smul_left, conj_trivial, mul_assoc]
    have h2 : ∑ r, F.onBos (C.adAll (gaugePar γ (a r) (F.bos z))) = 0 := by
      rw [← onBos_sum, ← C.adAll_sum]
      simp only [gaugePar_apply]
      rw [sum_comm]
      simp only [← sum_smul, hl, zero_smul, sum_const_zero, C.adAll_zero]
      ext y
      simp
    simp only [h1]
    rw [← mul_sum, ← sum_inner, ← _root_.sum_apply, h2, _root_.zero_apply, inner_zero_left,
      mul_zero]
  have e4 (r : ι) : (F.D C θ γ s T h 0 (a r)).apply
      (fun y => θ ((c⁻¹ • F.E γ (a r) ∘L A) y) (φ y)) z +
        θ ((c⁻¹ • F.E γ (a r) ∘L A) z) ((F.D C θ γ s T h 0 (a r)).apply φ z) =
      -(Complex.I • c⁻¹ • fderiv ℝ φ z (A z)) - Complex.I • cliffordBilin θ
        ((c⁻¹ • F.E γ (a r) ∘L A) ∘L adjoint (F.E γ (a r))) (φ z) +
          ⟪F.V C γ s T h 0 (a r) z, (c⁻¹ • F.E γ (a r) ∘L A) z⟫_ℝ • φ z := by
    rw [D, superOp_anticomm_mul _ hθ hφ (c⁻¹ • F.E γ (a r) ∘L A).differentiableAt,
      (c⁻¹ • F.E γ (a r) ∘L A).fderiv]
    congr 5
    change fderiv ℝ φ z (adjoint (F.E γ (a r)) (c⁻¹ • F.E γ (a r) (A z))) = _
    rw [map_smul, e1, map_smul]
  simp only [e4]
  rw [sum_add_distrib, sum_sub_distrib, ← sum_smul, e3, zero_smul, add_zero, ← smul_sum,
    ← _root_.sum_apply, ← map_sum, e2, sum_neg_distrib, sum_const, card_univ, map_smul]
  have e5 : Fintype.card ι • Complex.I • c⁻¹ • fderiv ℝ φ z (A z) =
      Complex.I • fderiv ℝ φ z (A z) := by
    rw [← Nat.cast_smul_eq_nsmul ℝ, ← hc, smul_comm Complex.I, smul_inv_smul₀ hc0]
  rw [e5, rotOp, smul_add, neg_add, ← sub_eq_add_neg]
  rfl

end FieldContent

/-! ### Maps of the representation `W` -/

section repMap

variable {𝔤 W : Type*} [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] {D : W →ₗ[ℝ] W}

/-- The map `(x, y) ↦ (0, D y)` of the colour space `𝔤 ⊕ W`. -/
noncomputable def repMap (𝔤 : Type*) [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤]
    [FiniteDimensional ℝ 𝔤] (D : W →ₗ[ℝ] W) : WithLp 2 (𝔤 × W) →L[ℝ] WithLp 2 (𝔤 × W) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u => WithLp.toLp 2 (0, D u.snd)
      map_add' := fun u v => WithLp.ofLp_injective 2 <| Prod.ext (by simp) (by simp)
      map_smul' := fun c u => WithLp.ofLp_injective 2 <| Prod.ext (by simp) (by simp) }

theorem repMap_apply (u : WithLp 2 (𝔤 × W)) : repMap 𝔤 D u = WithLp.toLp 2 (0, D u.snd) := rfl

theorem adjoint_repMap (hD : ∀ v w, ⟪D v, w⟫_ℝ = -⟪v, D w⟫_ℝ) :
    adjoint (repMap 𝔤 D) = -repMap 𝔤 D := by
  refine ContinuousLinearMap.ext fun u => ext_inner_right ℝ fun v => ?_
  rw [ContinuousLinearMap.adjoint_inner_left, _root_.neg_apply, inner_neg_left]
  change ⟪u.fst, (0 : 𝔤)⟫_ℝ + ⟪u.snd, D v.snd⟫_ℝ = -(⟪(0 : 𝔤), v.fst⟫_ℝ + ⟪D u.snd, v.snd⟫_ℝ)
  rw [inner_zero_right, inner_zero_left, zero_add, zero_add, hD, neg_neg]

/-- A skew map of `W` that commutes with `𝔤` is a derivation of the bracket of `𝔤 ⊕ W`. -/
theorem repMap_br (C : ColourData 𝔤 W) (hD : ∀ v w, ⟪D v, w⟫_ℝ = -⟪v, D w⟫_ℝ)
    (hC : ∀ x y, D (C.act x y) = C.act x (D y)) (u v : WithLp 2 (𝔤 × W)) :
    repMap 𝔤 D (C.tot.br u v) =
      C.tot.br (repMap 𝔤 D u) v + C.tot.br u (repMap 𝔤 D v) := by
  refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)
  · change (0 : 𝔤) = C.br 0 v.fst + C.mom (D u.snd) v.snd + (C.br u.fst 0 + C.mom u.snd (D v.snd))
    have h1 : C.mom (D u.snd) v.snd = -C.mom u.snd (D v.snd) := C.mom_eq_of_inner fun X => by
      rw [inner_neg_right, C.inner_mom, ← hD, hC]
    rw [h1, map_zero, map_zero, LinearMap.zero_apply]
    abel
  · change D (C.act u.fst v.snd - C.act v.fst u.snd) =
      C.act 0 v.snd - C.act v.fst (D u.snd) + (C.act u.fst (D v.snd) - C.act 0 u.snd)
    rw [map_sub, hC, hC, map_zero, LinearMap.zero_apply, LinearMap.zero_apply]
    abel

/-- The generators in `𝔤` act on `𝔤 ⊕ W` by derivations of the bracket. -/
theorem ColourData.tot_br_br (C : ColourData 𝔤 W) (T : 𝔤) (u v : WithLp 2 (𝔤 × W)) :
    C.tot.br (WithLp.toLp 2 (T, 0)) (C.tot.br u v) =
      C.tot.br (C.tot.br (WithLp.toLp 2 (T, 0)) u) v +
        C.tot.br u (C.tot.br (WithLp.toLp 2 (T, 0)) v) := by
  have m0 (y : W) : C.mom 0 y = 0 := by simpa using C.mom_smul_left 0 0 y
  have m0' (y : W) : C.mom y 0 = 0 := by simpa using C.mom_smul_right 0 y 0
  have h := C.tot_jacobi (WithLp.toLp 2 (T, 0)) u v
  simp only [WithLp.toLp_snd, m0, m0', map_zero, LinearMap.zero_apply, add_zero] at h
  rw [show WithLp.toLp 2 ((0 : 𝔤), (0 : W)) = 0 from rfl, neg_zero] at h
  rw [C.tot.br_swap v (WithLp.toLp 2 (T, 0)), map_neg] at h
  rw [C.tot.br_swap (C.tot.br _ u) v]
  rw [← sub_eq_zero, ← h]
  abel

end repMap

/-! ### Maps of the fields of a model with two kinds of fields -/

namespace Grading

variable {κ σ 𝔤 W : Type*} [Fintype κ] [DecidableEq κ] [Fintype σ] [DecidableEq σ]
variable [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
variable {G : Grading κ σ W} {C : ColourData 𝔤 W} {γ : κ → Matrix σ σ ℝ} {a : σ → ℝ}

omit [DecidableEq κ] [Fintype σ] [DecidableEq σ] in
/-- A matrix that commutes with `J` and does not mix the bosons in `𝔤` with the others maps the
bosons to bosons. -/
theorem spin_mem_bos {R : Matrix κ κ ℝ} (hp : ∀ K ∈ G.p, ∀ M ∉ G.p, R K M = 0 ∧ R M K = 0)
    (hJ : G.J * R = R * G.J) {z : Bos κ (WithLp 2 (𝔤 × W))} (hz : z ∈ G.bosSub 𝔤) :
    spin R z ∈ G.bosSub 𝔤 := by
  have e2 (K : κ) : (spin R z K).snd = ∑ M, R K M • (z M).snd := by simp [snd_sum]
  refine ⟨fun K hK => ?_, fun K hK => ?_, fun K => ?_⟩
  · rw [e2]
    refine sum_eq_zero fun M _ => ?_
    by_cases hM : M ∈ G.p
    · rw [hz.1 M hM, smul_zero]
    · rw [(hp K hK M hM).1, zero_smul]
  · rw [spin_apply, fst_sum]
    refine sum_eq_zero fun M _ => ?_
    by_cases hM : M ∈ G.p
    · rw [(hp M hM K hK).2, zero_smul]
      rfl
    · rw [WithLp.smul_fst, hz.2.1 M hM, smul_zero]
  · simp only [e2, map_sum, map_smul]
    rw [sum_mulVec_comm hJ fun M => G.q (z M).snd]
    simp only [hz.2.2]

omit [DecidableEq κ] [DecidableEq σ] in
/-- A gauge transformation maps the bosons to bosons. -/
theorem Adapted.adAll_mem_bos (hG : G.Adapted C γ) (T : 𝔤) {z : Bos κ (WithLp 2 (𝔤 × W))}
    (hz : z ∈ G.bosSub 𝔤) : C.tot.adAll (WithLp.toLp 2 (T, 0)) z ∈ G.bosSub 𝔤 := by
  have e1 (K : κ) : (C.tot.adAll (WithLp.toLp 2 (T, 0)) z K).fst = C.br T (z K).fst := by
    have h : C.mom 0 (z K).snd = 0 := by simpa using C.mom_smul_left 0 0 (z K).snd
    simp [h]
  have e2 (K : κ) : (C.tot.adAll (WithLp.toLp 2 (T, 0)) z K).snd = C.act T (z K).snd := by simp
  refine ⟨fun K hK => ?_, fun K hK => ?_, fun K => ?_⟩
  · rw [e2, hz.1 K hK, map_zero]
  · rw [e1, hz.2.1 K hK, map_zero]
  · simp only [e2, hG.q_act, hG.j_act, ← map_smul (C.act T), ← map_sum (C.act T), hz.2.2]

omit [DecidableEq κ] [Fintype σ] [DecidableEq σ] in
/-- A map of `W` that commutes with `q` and `j` maps the bosons to bosons. -/
theorem repMap_mem_bos {D : W →ₗ[ℝ] W} (hq : ∀ y, G.q (D y) = D (G.q y))
    (hj : ∀ y, G.j (D y) = D (G.j y)) {z : Bos κ (WithLp 2 (𝔤 × W))} (hz : z ∈ G.bosSub 𝔤) :
    compwise (repMap 𝔤 D) z ∈ G.bosSub 𝔤 := by
  refine ⟨fun K hK => ?_, fun K _ => rfl, fun K => ?_⟩
  · change D (z K).snd = 0
    rw [hz.1 K hK, map_zero]
  · change ∑ M, G.J K M • G.q (D (z M).snd) = G.j (D (z K).snd)
    simp only [hq, hj, ← map_smul D, ← map_sum D, hz.2.2]

omit [Fintype κ] [DecidableEq κ] [DecidableEq σ] in
/-- A map of `W` that commutes with `q` and `j` maps the fermions to fermions. -/
theorem repMap_mem_fer {D : W →ₗ[ℝ] W} (hq : ∀ y, G.q (D y) = D (G.q y))
    (hj : ∀ y, G.j (D y) = D (G.j y)) {ψ : Bos σ (WithLp 2 (𝔤 × W))} (hψ : ψ ∈ G.ferSub 𝔤) :
    compwise (repMap 𝔤 D) ψ ∈ G.ferSub 𝔤 := by
  refine ⟨fun α => ?_, fun α => ?_, fun α => ?_⟩
  · change ∑ β, G.Pf α β • (0 : 𝔤) = 0
    simp
  · change ∑ β, G.Pf α β • D (ψ β).snd = 0
    simp only [← map_smul D, ← map_sum D, hψ.2.1, map_zero]
  · change ∑ β, G.Js α β • G.q (D (ψ β).snd) = G.j (D (ψ α).snd)
    simp only [hq, hj, ← map_smul D, ← map_sum D, hψ.2.2]

private theorem sum_Js {κ σ V : Type*} [Fintype κ] [Fintype σ] [AddCommGroup V] [Module ℝ V]
    {J : Matrix κ κ ℝ} (hJ : Jᵀ = -J) {A : σ → ℝ} {n n' : κ → σ → ℝ} {K L : κ}
    (h : A = ∑ M, J M L • n M + ∑ M, J M K • n' M) (x : σ → V) : ∑ α, A α • x α =
      -∑ M, J L M • ∑ α, n M α • x α + ∑ M, J M K • ∑ α, n' M α • x α := by
  have hJ' (M : κ) : J L M = -J M L := congrFun (congrFun hJ M) L
  simp only [h, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, add_smul, sum_smul,
    sum_add_distrib, smul_sum, smul_smul, hJ', neg_mul, neg_smul, sum_neg_distrib, neg_neg]
  rw [sum_comm, sum_comm (f := fun α M => (J M K * n' M α) • x α)]

/-- The transposes of the derivatives `B_a'(z)` map the fermions to bosons. -/
theorem Adapted.adjoint_quadF'_mem (hG : G.Adapted C γ) (ha : G.Spinor a)
    (hJP : G.Js * G.Pf = 0) {z : Bos κ (WithLp 2 (𝔤 × W))} (hz : z ∈ G.bosSub 𝔤)
    {ψ : Bos σ (WithLp 2 (𝔤 × W))} (hψ : ψ ∈ G.ferSub 𝔤) :
    adjoint (C.tot.quadF' (fun K L => (1 / 2 : ℝ) • (γ K * γ L) *ᵥ a) z) ψ ∈ G.bosSub 𝔤 := by
  set n : κ → κ → σ → ℝ := fun K L => (1 / 2 : ℝ) • (γ K * γ L) *ᵥ a - (1 / 2 : ℝ) •
    (γ L * γ K) *ᵥ a with hn
  -- the three relations for the spinors
  have p1 (K L : κ) : G.Pf *ᵥ ((γ K * γ L) *ᵥ a) =
      if K ∈ G.p ↔ L ∈ G.p then (γ K * γ L) *ᵥ a else 0 := by
    rw [← Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    by_cases hK : K ∈ G.p <;> by_cases hL : L ∈ G.p
    · rw [hG.Pf_comm K hK, ← Matrix.mulVec_mulVec, hG.Pf_mulVec_mem ha hL]
      simp [hK, hL]
    · rw [hG.Pf_comm K hK, ← Matrix.mulVec_mulVec, hG.Pf_mulVec_notMem ha hL]
      simp [hK, hL]
    · rw [hG.Pf_anti K hK, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, hG.Pf_mulVec_mem ha hL]
      simp [hK, hL]
    · rw [hG.Pf_anti K hK, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, hG.Pf_mulVec_notMem ha hL]
      simp [hK, hL]
  have n1 (K L : κ) : G.Pf *ᵥ n K L = if K ∈ G.p ↔ L ∈ G.p then n K L else 0 := by
    simp only [hn, Matrix.mulVec_sub, Matrix.mulVec_smul, p1, iff_comm (a := L ∈ G.p)]
    split_ifs
    · rfl
    · simp
  have j1 (K L : κ) : G.Js *ᵥ ((γ K * γ L) *ᵥ a) =
      ∑ M, G.J M L • (γ K * γ M) *ᵥ a + ∑ M, G.J M K • (γ M * γ L) *ᵥ a := by
    rw [← Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hG.Js_comm, Matrix.add_mulVec,
      ← Matrix.mulVec_mulVec, hG.Js_mulVec ha, Matrix.sum_mulVec, Matrix.mulVec_sum]
    simp only [Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.smul_mul,
      Matrix.smul_mulVec]
  have n3 (K L : κ) : G.Js *ᵥ n K L = ∑ M, G.J M L • n K M + ∑ M, G.J M K • n M L := by
    simp only [hn, Matrix.mulVec_sub, Matrix.mulVec_smul, j1, smul_sub, sum_sub_distrib, smul_add,
      smul_sum, smul_comm (1 / 2 : ℝ)]
    abel
  -- the components
  set v : κ → κ → WithLp 2 (𝔤 × W) := fun K L => ∑ α, n K L α • ψ α with hv
  have v1 (K L : κ) (h : K ∈ G.p ↔ L ∈ G.p) : (v K L).snd = 0 := by
    have h1 := sum_mulVec_smul G.Pf (n K L) fun α => (ψ α).snd
    rw [n1, ite_eq_left h, hG.Pf_symm] at h1
    simp only [hψ.2.1, smul_zero, sum_const_zero] at h1
    rw [hv, snd_sum]
    exact h1
  have v2 (K L : κ) (h : ¬(K ∈ G.p ↔ L ∈ G.p)) : (v K L).fst = 0 := by
    have h1 := sum_mulVec_smul G.Pf (n K L) fun α => (ψ α).fst
    rw [n1, ite_eq_right h, hG.Pf_symm] at h1
    simp only [hψ.1, Pi.zero_apply, zero_smul, sum_const_zero] at h1
    rw [hv, fst_sum]
    exact h1.symm
  have e0 (L : κ) : adjoint (C.tot.quadF' (fun K L => (1 / 2 : ℝ) • (γ K * γ L) *ᵥ a) z) ψ L =
      -∑ K, C.tot.br (z K) (v K L) := by
    have h1 (K : κ) : adjoint (vertex (n K) : Bos κ (WithLp 2 (𝔤 × W)) →L[ℝ] _) ψ L = v K L := by
      rw [vertex, adjoint_spin]
      rfl
    rw [SkewBracket.quadF', map_sum, _root_.sum_apply, WithLp.ofLp_sum, Finset.sum_apply,
      ← sum_neg_distrib]
    refine sum_congr rfl fun K _ => ?_
    rw [ContinuousLinearMap.adjoint_comp, SkewBracket.adjoint_adAll, ← h1]
    rfl
  have m0 (y : W) : C.mom y 0 = 0 := by simpa using C.mom_smul_right 0 y 0
  have m0' (y : W) : C.mom 0 y = 0 := by simpa using C.mom_smul_left 0 0 y
  have e2 (L : κ) : (adjoint (C.tot.quadF' (fun K L => (1 / 2 : ℝ) • (γ K * γ L) *ᵥ a) z) ψ L).snd
      = -∑ K, (C.act (z K).fst (v K L).snd - C.act (v K L).fst (z K).snd) := by
    rw [e0, WithLp.neg_snd, snd_sum]
    rfl
  have h1 (L : κ) (hL : L ∈ G.p) :
      (adjoint (C.tot.quadF' (fun K L => (1 / 2 : ℝ) • (γ K * γ L) *ᵥ a) z) ψ L).snd = 0 := by
    rw [e2, neg_eq_zero]
    refine sum_eq_zero fun K _ => ?_
    by_cases hK : K ∈ G.p
    · rw [v1 K L (by tauto), hz.1 K hK, map_zero, map_zero, sub_zero]
    · rw [v2 K L (by tauto), hz.2.1 K hK]
      simp
  refine ⟨h1, fun L hL => ?_, fun L => ?_⟩
  · rw [e0, WithLp.neg_fst, neg_eq_zero, fst_sum]
    refine sum_eq_zero fun K _ => ?_
    rw [ColourData.tot_fst]
    by_cases hK : K ∈ G.p
    · rw [v2 K L (by tauto), hz.1 K hK, map_zero, m0', add_zero]
    · rw [v1 K L (by tauto), hz.2.1 K hK, m0, map_zero, LinearMap.zero_apply, add_zero]
  · -- the parts with `z_K ∈ 𝔤` and with `z_K ∈ W`
    have v4 (K : κ) : ∑ M, G.J L M • (v K M).fst = ∑ M, G.J M K • (v M L).fst := by
      have h2 := sum_mulVec_smul G.Js (n K L) fun α => (ψ α).fst
      have h3 (α : σ) : ∑ β, G.Js α β • (ψ β).fst = 0 := by
        have h4 : ∑ β, G.Js α β • ∑ δ, G.Pf β δ • (ψ δ).fst =
            ∑ δ, (G.Js * G.Pf) α δ • (ψ δ).fst := by
          simp only [smul_sum, Matrix.mul_apply, sum_smul, smul_smul]
          exact sum_comm
        simpa only [hψ.1, hJP, Matrix.zero_apply, zero_smul, sum_const_zero] using h4
      rw [sum_Js hG.J_skew (n3 K L), hG.Js_skew] at h2
      simp only [Matrix.neg_apply, neg_smul, sum_neg_distrib, h3, smul_zero, neg_zero,
        sum_const_zero] at h2
      simp only [hv, fst_sum, WithLp.smul_fst]
      exact (neg_add_eq_zero.1 h2)
    have v5 (K : κ) (hK : K ∈ G.p) :
        G.j (v K L).snd = ∑ M, G.J L M • G.q (v K M).snd := by
      have h2 := sum_mulVec_smul G.Js (n K L) fun α => G.q (ψ α).snd
      rw [sum_Js hG.J_skew (n3 K L), hG.Js_skew] at h2
      simp only [Matrix.neg_apply, neg_smul, sum_neg_distrib, hψ.2.2, smul_neg,
        hG.J_eq_zero K hK, zero_smul, sum_const_zero, add_zero, neg_inj] at h2
      simp only [hv, snd_sum, WithLp.smul_snd, map_sum, map_smul]
      exact h2.symm
    simp only [e2, map_neg, map_sum, map_sub, hG.q_act, hG.j_act, smul_neg, sum_neg_distrib,
      smul_sum, smul_sub, sum_sub_distrib]
    congr 2
    · rw [sum_comm]
      refine sum_congr rfl fun K _ => ?_
      by_cases hK : K ∈ G.p
      · rw [v5 K hK, map_sum]
        simp only [map_smul]
      · rw [hz.2.1 K hK]
        simp
    · have h2 (K : κ) : C.act (v K L).fst (G.j (z K).snd) =
          ∑ M, G.J K M • C.act (v K L).fst (G.q (z M).snd) := by
        rw [← hz.2.2 K, map_sum]
        simp only [map_smul]
      simp only [h2]
      rw [sum_comm, sum_comm (f := fun K M => G.J K M • C.act (v K L).fst (G.q (z M).snd))]
      refine sum_congr rfl fun K _ => ?_
      have h3 := congrArg (fun x => C.act x (G.q (z K).snd)) (v4 K)
      simpa only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply] using h3

end Grading

/-! ### The spinors in `S_+` -/

/-- `P_+ S(R) = S(R) P_+`, if the rotation `R` does not mix `x` and `y`. -/
theorem projPlus_mul_spinRep {R : Matrix (Fin 9) (Fin 9) ℝ}
    (hb : ∀ K M : Fin 9, K.val < 5 → 5 ≤ M.val → R K M = 0 ∧ R M K = 0) :
    projPlus * spinRep Gam R = spinRep Gam R * projPlus := by
  simp only [spinRep, Matrix.mul_smul, Matrix.smul_mul, mul_sum, sum_mul]
  refine congrArg _ (sum_congr rfl fun K _ => sum_congr rfl fun M _ => ?_)
  rcases lt_or_ge K.val 5 with hK | hK <;> rcases lt_or_ge M.val 5 with hM | hM
  · rw [← mul_assoc, projPlus_mul_Gam hK, mul_assoc, projPlus_mul_Gam hM, mul_assoc]
  · rw [(hb K M hK hM).1, zero_smul, zero_smul]
  · rw [(hb M K hM hK).2, zero_smul, zero_smul]
  · rw [← mul_assoc, projPlus_mul_Gam' hK.not_gt, sub_mul, mul_assoc _ projPlus,
      projPlus_mul_Gam' hM.not_gt, mul_sub, sub_sub_cancel, mul_assoc]

/-- The action of a rotation which does not mix `x` and `y` on the spinors in `S_+`. -/
noncomputable def splusAct (R : Matrix (Fin 9) (Fin 9) ℝ)
    (hb : ∀ K M : Fin 9, K.val < 5 → 5 ≤ M.val → R K M = 0 ∧ R M K = 0) : Splus →L[ℝ] Splus :=
  LinearMap.toContinuousLinearMap
    { toFun := fun a => ⟨WithLp.toLp 2 (spinRep Gam R *ᵥ a.1.ofLp), mem_Splus_iff.2 (by
        rw [Matrix.mulVec_mulVec, projPlus_mul_spinRep hb, ← Matrix.mulVec_mulVec,
          mem_Splus_iff.1 a.2])⟩
      map_add' := fun a b => Subtype.ext <| WithLp.ofLp_injective 2 <|
        Matrix.mulVec_add (spinRep Gam R) a.1.ofLp b.1.ofLp
      map_smul' := fun c a => Subtype.ext <| WithLp.ofLp_injective 2 <|
        Matrix.mulVec_smul (spinRep Gam R) c a.1.ofLp }

/-- `∑ r K, (Γ_K e_r) (Γ_K e_r)ᵗ = 4 + P_+` for an orthonormal basis of `S_+`. -/
theorem sum_Gam_Splus {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℝ Splus) :
    ∑ r, ∑ K, Matrix.vecMulVec (Gam K *ᵥ (e r).1.ofLp) (Gam K *ᵥ (e r).1.ofLp) =
      (4 : ℝ) • 1 + projPlus := by
  have h1 (K : Fin 9) : ∑ r, Matrix.vecMulVec (Gam K *ᵥ (e r).1.ofLp) (Gam K *ᵥ (e r).1.ofLp) =
      if K.val < 5 then projPlus else 1 - projPlus := by
    simp only [vecMulVec_mulVec, isGamma_Gam.symm]
    rw [← sum_mul, ← mul_sum, sum_vecMulVec_Splus]
    split_ifs with hK
    · rw [← projPlus_mul_Gam hK, mul_assoc, isGamma_Gam.mul_self, mul_one]
    · rw [mul_assoc, projPlus_mul_Gam' hK, mul_sub, isGamma_Gam.mul_self, ← mul_assoc,
        isGamma_Gam.mul_self, one_mul]
  rw [sum_comm]
  simp only [h1, Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ]
  norm_num
  module

/-- `∑ r, ⟨e_r, Γ_K e_r⟩ = tr(Γ_K P_+) = 0` -/
theorem sum_dot_Gam_Splus {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℝ Splus) (K : Fin 9) :
    ∑ r, (e r).1.ofLp ⬝ᵥ Gam K *ᵥ (e r).1.ofLp = 0 := by
  have hc : allBelow 9 (fun K => tr 16 (mul 4 16 (tab9 K) tabPlus) == 0) = true := by
    decide +kernel
  have h1 : ((2 : ℝ) • (Gam K * projPlus)).trace = 0 := by
    rw [← Matrix.mul_smul, two_projPlus, Gam_eq_eval, ← eval_mul table_Gam.size,
      trace_eval table_Gam.size, beq_iff_eq.1 (allBelow_iff.1 hc K K.2)]
    simp
  rw [Matrix.trace_smul, smul_eq_mul, mul_eq_zero_iff_left two_ne_zero, ← sum_vecMulVec_Splus e,
    mul_sum, Matrix.trace_sum] at h1
  simpa only [trace_mul_vecMulVec] using h1

/-! ### The common zero vectors of the supercharges with `a ∈ S_+` -/

namespace FieldContent

variable {U Z Θ S : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z] [MeasurableSpace Z]
  [BorelSpace Z] [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ]
  [NormedAddCommGroup S] [InnerProductSpace ℂ S] [FiniteDimensional ℂ S]
  (F : FieldContent (Fin 9) (Fin 16) U Z Θ) (C : SkewBracket U) (θ : Θ →ₗ[ℝ] S →L[ℂ] S)
  (s : Fin 9 → ℝ) (T : Matrix (Fin 16) (Fin 16) ℝ) (h : ℝ)

/-- The common zero vectors of the eight supercharges `D_a(h, 0)`, `a ∈ S_+`. -/
noncomputable def splusKer : Submodule ℂ (States Z S) :=
  ⨅ a : Splus, ((F.D C θ Gam s T h 0 a.1.ofLp).closedOp volume).ker

variable {F C θ s T h}

/-- **Invariance of the zero vectors.** Let `(A, B)` be a symmetry which maps the supercharges
`D_a(h, 0)`, `a ∈ S_+`, into each other, and let its generator be a sum of anticommutators with
these supercharges. Then the common zero vectors are invariant. -/
theorem splusKer_le_chargeSpace (hθ : IsCliffordRep θ) {A : Z →L[ℝ] Z} {B : Θ →L[ℝ] Θ}
    (hA : adjoint A = -A) (hB : adjoint B = -B) (R : Splus →L[ℝ] Splus)
    (h1 : ∀ (a : Splus) z, F.E Gam (R a).1.ofLp z + F.E Gam a.1.ofLp (A z) =
      B (F.E Gam a.1.ofLp z))
    (h2 : ∀ (a : Splus) z, F.B C Gam (R a).1.ofLp z +
      fderiv ℝ (F.B C Gam a.1.ofLp) z (A z) = B (F.B C Gam a.1.ofLp z))
    {ι : Type*} [Fintype ι] (e : ι → Splus) (n : ι → Z →L[ℝ] Θ)
    (h3 : ∀ φ : Z → S, ContDiff ℝ ∞ φ → ∀ z, rotOp θ A B φ z =
      ∑ r, ((F.D C θ Gam s T h 0 (e r).1.ofLp).apply (fun y => θ (n r y) (φ y)) z +
        θ (n r z) ((F.D C θ Gam s T h 0 (e r).1.ofLp).apply φ z))) :
    F.splusKer C θ s T h ≤ chargeSpace θ A B 0 := by
  refine zero_le_chargeSpace (E := fun r => F.E Gam (e r).1.ofLp)
    (V := fun r => F.V C Gam s T h 0 (e r).1.ofLp) (n := n) hθ
    (fun r => (F.contDiff_V _ _ _ _ _ _ _).continuous) hA hB h3
    (le_iInf fun r => iInf_le _ (e r)) fun t ψ hψ => ?_
  let j : Splus →ₗ[ℝ] Fin 16 → ℝ :=
    (WithLp.linearEquiv 2 ℝ (Fin 16 → ℝ)).toLinearMap ∘ₗ Splus.subtype
  have h4 := l2Flow_mem_graph_zero_family (F := F) (C := C) (s := s) (T := T) (γ := Gam) hθ j R
    hA hB h1 h2 h (ψ := ψ)
    (fun a => (LinearPMap.mem_ker_iff_mem_graph).1 ((Submodule.mem_iInf _).1 hψ a)) t
  exact (Submodule.mem_iInf _).2 fun a => (LinearPMap.mem_ker_iff_mem_graph).2 (h4 a)

/-- **Rotations.** A rotation `R` which does not mix `x` and `y` and which satisfies the three
identities leaves the common zero vectors invariant. It need not map the fields of the model to
themselves. -/
theorem splusKer_le_rotSpace (hK : ∀ a : Splus, F.Compatible C Gam a.1.ofLp)
    (hd : ∀ (a : Splus) z ψ, adjoint (C.quadF' (fun K L => (1 / 2 : ℝ) •
      (Gam K * Gam L) *ᵥ a.1.ofLp) (F.bos z)) (F.fer ψ) ∈ Set.range F.bos)
    (hθ : IsCliffordRep θ) {R : Matrix (Fin 9) (Fin 9) ℝ} (hR : Rᵀ = -R)
    (hb : ∀ K M : Fin 9, K.val < 5 → 5 ≤ M.val → R K M = 0 ∧ R M K = 0)
    {W : Fin 9 → Matrix (Fin 16) (Fin 16) ℝ} (hI : Ids Gam (fun K => W K * projPlus) R 0 0) :
    F.splusKer C θ s T h ≤ F.rotSpace θ Gam R 0 := by
  let e := stdOrthonormalBasis ℝ Splus
  refine splusKer_le_chargeSpace hθ (F.adjoint_onBos_spin hR)
    (F.adjoint_onFer_spinRep isGamma_Gam hR) (splusAct R hb)
    (fun a => (hK a).E_rot isGamma_Gam hR) (fun a => (hK a).B_rot isGamma_Gam (hd a) hR) e
    (fun r => F.lin fun K => W K *ᵥ (e r).1.ofLp) fun φ hφ z => ?_
  have h1 := F.sum_anticomm_ids (C := C) (θ := θ) (s := s) (T := T) (h := h) (fun r => hK (e r))
    isGamma_Gam hθ (fun K => sum_vecMulVec_mulVec e (W K)) hR hI (hφ.differentiable (by simp) z)
  have h2 : F.onFer (spin (0 : Matrix (Fin 16) (Fin 16) ℝ)) = 0 := by
    ext1 ψ
    simp [onFer_apply, spin_zero]
  simp only [h2, map_zero, _root_.zero_apply, smul_zero, sub_zero, Pi.zero_apply, zero_mul,
    sum_const_zero, mul_zero, zero_smul] at h1
  exact h1.symm

/-- **Symmetries which commute with the supercharges**, for instance flavour rotations, leave the
common zero vectors invariant, if they are `0` on the fermions with `P_+ ψ = ψ`. The generator is
`⅛ ∑ a, {D_a(h, 0), θ·E_a A z}` for an orthonormal basis of `S_+`. -/
theorem splusKer_le_chargeSpace_of_comm (hK : ∀ a : Splus, F.Compatible C Gam a.1.ofLp)
    (hθ : IsCliffordRep θ) {A : Z →L[ℝ] Z} {B : Θ →L[ℝ] Θ} (hA : adjoint A = -A)
    (hB : adjoint B = -B) (h1 : ∀ (a : Splus) z, F.E Gam a.1.ofLp (A z) = B (F.E Gam a.1.ofLp z))
    (h2 : ∀ (a : Splus) z, fderiv ℝ (F.B C Gam a.1.ofLp) z (A z) = B (F.B C Gam a.1.ofLp z))
    (hP : B ∘L F.onFer (spin projPlus) = 0) :
    F.splusKer C θ s T h ≤ chargeSpace θ A B 0 := by
  let e := stdOrthonormalBasis ℝ Splus
  have hc : Fintype.card (Fin (Module.finrank ℝ Splus)) = 8 := by
    rw [Fintype.card_fin, finrank_Splus]
  have : Nonempty (Fin (Module.finrank ℝ Splus)) := Fintype.card_pos_iff.1 (by rw [hc]; norm_num)
  have hE0 (z : Z) : F.E Gam 0 z = 0 := by simpa using F.E_smul (γ := Gam) 0 0 z
  have hB0 (z : Z) : F.B C Gam 0 z = 0 := by simpa using F.B_smul (C := C) (γ := Gam) 0 0 z
  refine splusKer_le_chargeSpace hθ hA hB 0
    (fun a z => (congrArg (· + _) (hE0 z)).trans ((zero_add _).trans (h1 a z)))
    (fun a z => (congrArg (· + _) (hB0 z)).trans ((zero_add _).trans (h2 a z))) e (fun r => _)
    fun φ hφ z => rotOp_eq_sum_anticomm (fun r => hK (e r)) isGamma_Gam hθ
      (fun r => dot_self_of_norm_eq_one (e.orthonormal.1 r)) (fun r => h1 (e r)) ?_
      (sum_dot_Gam_Splus e) (hφ.differentiable (by simp) z)
  rw [sum_Gam_Splus, hc, spin_add, onFer_add, ContinuousLinearMap.comp_add, hP, add_zero,
    spin_smul, onFer_smul, spin_one]
  ext1 ψ
  change B ((4 : ℝ) • F.toFer (F.fer ψ)) = ((8 : ℕ) / 2 : ℝ) • B ψ
  rw [toFer_fer, map_smul]
  norm_num

end FieldContent

end LeanD0D4
