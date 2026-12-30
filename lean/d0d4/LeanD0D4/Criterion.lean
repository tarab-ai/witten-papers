/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import LeanD0D4.Square
import LeanD0D4.FiniteIdentities

/-!
# Anticommutators of the supercharge

Context (true and complete): pure mathematics and mathematical physics, formal proofs in Lean 4 of
operator identities for matrix models. Nothing here concerns cryptography or security.

Anticommutators of the supercharge `D_a(h, 0)` with operators `θ·n(z)`, `n(z) = ∑ K, c_K ⊗ z_K`,
and a criterion: a sum of such anticommutators is the generator of a rotation, plus a fermion
bilinear, plus a function, as soon as two identities between finite matrices hold.

  * `FieldContent.Compatible.anticomm`   one anticommutator
  * `FieldContent.sum_anticomm`          the criterion for a sum
  * `J_eq_sum_anticomm`                  an application: for matrices of size 8 every rotation is a
                                         sum of anticommutators

Papers: papers/one-bound-state Proposition 3.1, papers/e8-wall Lemma 2.1; the application is a formula in
the proof of Lemma 2.2 of papers/no-bound-states.
-/

open Finset InnerProductSpace
open scoped Matrix
open ContinuousLinearMap (adjoint)

namespace LeanD0D4

variable {κ σ : Type*} [Fintype κ] [DecidableEq κ] [Fintype σ] [DecidableEq σ]
variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
  {γ : κ → Matrix σ σ ℝ}

/-- `X_KM = ⟨γ_K a, c_M⟩` -/
def anticommX (γ : κ → Matrix σ σ ℝ) (a : σ → ℝ) (c : κ → σ → ℝ) : Matrix κ κ ℝ :=
  Matrix.of fun K M => γ K *ᵥ a ⬝ᵥ c M

/-- `Y = ∑ K, c_K (γ_K a)ᵗ` -/
def anticommY (γ : κ → Matrix σ σ ℝ) (a : σ → ℝ) (c : κ → σ → ℝ) : Matrix σ σ ℝ :=
  ∑ K, Matrix.vecMulVec (c K) (γ K *ᵥ a)

/-- `t(z) = ½ ∑ K L M, ⟨γ_K γ_L a, c_M⟩ ⟪[z_K, z_L], z_M⟫` -/
noncomputable def anticommT (C : SkewBracket U) (γ : κ → Matrix σ σ ℝ) (a : σ → ℝ)
    (c : κ → σ → ℝ) (z : Bos κ U) : ℝ :=
  1 / 2 * ∑ K, ∑ L, ∑ M, ((γ K * γ L) *ᵥ a ⬝ᵥ c M) * ⟪C.br (z K) (z L), z M⟫_ℝ

namespace FieldContent

variable {Z Θ : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]
  [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ]
variable {F : FieldContent κ σ U Z Θ} {C : SkewBracket U} {a : σ → ℝ}
variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S]
  {θ : Θ →ₗ[ℝ] S →L[ℂ] S} {s : κ → ℝ} {T M : Matrix σ σ ℝ} {h : ℝ}

theorem Compatible.adjoint_E_lin (hK : F.Compatible C γ a) (c : κ → σ → ℝ) :
    adjoint (F.E γ a) ∘L F.lin c = F.onBos (spin (anticommX γ a c)) := by
  have h1 := adjoint_vertex_comp (U := U) (fun K => γ K *ᵥ a) c
  ext z : 1
  rw [ContinuousLinearMap.comp_apply, lin_apply, hK.adjoint_E, onBos_apply, anticommX, ← h1,
    ContinuousLinearMap.comp_apply]

theorem Compatible.lin_adjoint_E (hK : F.Compatible C γ a) (c : κ → σ → ℝ) :
    F.lin c ∘L adjoint (F.E γ a) = F.onFer (spin (anticommY γ a c)) := by
  rw [anticommY, ← vertex_comp_adjoint]
  ext ψ : 1
  simp only [ContinuousLinearMap.comp_apply, onFer_apply, lin_apply, hK.bos_adjoint_E]

/-- **One anticommutator** `{D_a(h, 0), θ·n}` for `n(z) = ∑ K, c_K ⊗ z_K`. -/
theorem Compatible.anticomm (hK : F.Compatible C γ a) (hθ : IsCliffordRep θ) (c : κ → σ → ℝ)
    {φ : Z → S} {z : Z} (hφ : DifferentiableAt ℝ φ z) :
    (F.D C θ γ s T h 0 a).apply (fun y => θ (F.lin c y) (φ y)) z +
      θ (F.lin c z) ((F.D C θ γ s T h 0 a).apply φ z) =
      -(Complex.I • fderiv ℝ φ z (F.onBos (spin (anticommX γ a c)) z)) -
        Complex.I • cliffordBilin θ (F.onFer (spin (anticommY γ a c))) (φ z) -
        (h * anticommT C γ a c (F.bos z)) • φ z := by
  have h1 : ⟪F.V C γ s T h 0 a z, F.lin c z⟫_ℝ = -(h * anticommT C γ a c (F.bos z)) := by
    have h2 : F.fer (F.toFer (C.quadF (fun K L => (1 / 2 : ℝ) • (γ K * γ L) *ᵥ a) (F.bos z))) =
        C.quadF (fun K L => (1 / 2 : ℝ) • (γ K * γ L) *ᵥ a) (F.bos z) := F.fer_toFer (hK.B_mem z)
    rw [V, zero_smul, add_zero, inner_neg_left, inner_smul_left, conj_trivial, lin_apply,
      real_inner_comm, F.inner_toFer, B, quad, h2, real_inner_comm, anticommT,
      SkewBracket.quadF_eq_vertex, inner_vertex]
    simp only [Fintype.sum_prod_type, mul_sum, ← sum_neg_distrib]
    refine sum_congr rfl fun K _ => sum_congr rfl fun L _ => sum_congr rfl fun M _ => ?_
    rw [smul_dotProduct, smul_eq_mul]
    ring
  rw [D, superOp_anticomm_mul _ hθ hφ (F.lin c).differentiableAt, (F.lin c).fderiv,
    hK.lin_adjoint_E, h1, ← hK.adjoint_E_lin, neg_smul, ← sub_eq_add_neg]
  rfl

/-- **The criterion.** Let `R` be skew. If the sum of the matrices `X` is `R`, and the skew part
`Y - Yᵗ` of the sum of the matrices `Y` is `S(R) + M`, then

`∑ r, {D_{a_r}(h, 0), θ·n_r} = J(R) - (i/2) θ(M) - h ∑ r, t_r(z)`,

`θ(M) = ∑ e, θ(e) θ(M e)`. Both identities are needed only on the bosons and fermions of the model.
-/
theorem sum_anticomm {ι : Type*} [Fintype ι] {a : ι → σ → ℝ} (hK : ∀ r, F.Compatible C γ (a r))
    (hθ : IsCliffordRep θ) (c : ι → κ → σ → ℝ) {R : Matrix κ κ ℝ} (hR : Rᵀ = -R)
    (h1 : F.onBos (spin (∑ r, anticommX γ (a r) (c r))) = F.onBos (spin R))
    (h2 : F.onFer (spin (∑ r, anticommY γ (a r) (c r) - (∑ r, anticommY γ (a r) (c r))ᵀ)) =
      F.onFer (spin (spinRep γ R + M)))
    {φ : Z → S} {z : Z} (hφ : DifferentiableAt ℝ φ z) :
    ∑ r, ((F.D C θ γ s T h 0 (a r)).apply (fun y => θ (F.lin (c r) y) (φ y)) z +
      θ (F.lin (c r) z) ((F.D C θ γ s T h 0 (a r)).apply φ z)) =
      F.J θ γ R φ z - (Complex.I / 2) • cliffordBilin θ (F.onFer (spin M)) (φ z) -
        (h * ∑ r, anticommT C γ (a r) (c r) (F.bos z)) • φ z := by
  set Y := ∑ r, anticommY γ (a r) (c r) with hY
  have h3 : ∑ r, F.onBos (spin (anticommX γ (a r) (c r))) = F.onBos (spin R) := by
    rw [← h1, spin_sum, onBos_sum]
  have h4 : ∑ r, F.onFer (spin (anticommY γ (a r) (c r))) = F.onFer (spin Y) := by
    rw [hY, spin_sum, onFer_sum]
  -- the trace of `Y` is the trace of `R`
  have h5 : LinearMap.trace ℝ Θ (F.onFer (spin Y)).toLinearMap = 0 := by
    have h6 (r : ι) :
        LinearMap.trace ℝ Θ (F.onFer (spin (anticommY γ (a r) (c r)))).toLinearMap =
          LinearMap.trace ℝ Z (F.onBos (spin (anticommX γ (a r) (c r)))).toLinearMap := by
      rw [← (hK r).lin_adjoint_E, trace_comp_comm_clm, (hK r).adjoint_E_lin]
    have h7 : LinearMap.trace ℝ Z (F.onBos (spin R)).toLinearMap = 0 := by
      refine trace_of_skew ?_
      rw [adjoint_onBos, adjoint_spin, hR, spin_neg]
      ext y
      simp
    rw [← h4, ← h7, ← h3]
    simp only [ContinuousLinearMap.toLinearMap_sum, map_sum, h6]
  have h8 : cliffordBilin θ (F.onFer (spin Y)) =
      (1 / 2 : ℝ) • (cliffordBilin θ (F.onFer (spin (spinRep γ R))) +
        cliffordBilin θ (F.onFer (spin M))) := by
    rw [hθ.cliffordBilin_eq_skew, h5, adjoint_onFer, adjoint_spin, ← onFer_sub, ← spin_sub, h2,
      spin_add, onFer_add, map_add, zero_div, zero_smul, add_zero]
  simp only [(hK _).anticomm hθ _ hφ, sum_sub_distrib, sum_neg_distrib, ← smul_sum, ← sum_smul,
    ← mul_sum]
  have h9 : ∑ r, cliffordBilin θ (F.onFer (spin (anticommY γ (a r) (c r)))) (φ z) =
      cliffordBilin θ (F.onFer (spin Y)) (φ z) := by
    rw [← h4, map_sum, _root_.sum_apply]
  have h10 : ∑ r, fderiv ℝ φ z (F.onBos (spin (anticommX γ (a r) (c r))) z) =
      fderiv ℝ φ z (F.onBos (spin R) z) := by
    rw [← h3, _root_.sum_apply, map_sum]
  rw [h9, h10, h8, J, rotOp]
  simp only [_root_.smul_apply, _root_.add_apply]
  module

end FieldContent

/-! ### An application: rotations for matrices of size 8 -/

/-- The trace of a product of two matrices `γ`. -/
theorem IsGamma.trace_mul (hγ : IsGamma γ) (K L : κ) :
    (γ K * γ L).trace = if K = L then (Fintype.card σ : ℝ) else 0 := by
  split_ifs with h
  · rw [h, hγ.mul_self, Matrix.trace_one]
  · have h1 := congrArg Matrix.trace (hγ.mul_comm_of_ne h)
    rw [Matrix.trace_neg, Matrix.trace_mul_comm (γ L)] at h1
    linarith

theorem IsGamma.trace_triple (hγ : IsGamma γ) {K L : κ} (h : K ≠ L) (J : κ) :
    (γ L * γ K * γ J).trace = 0 := by
  have h1 : (γ L * γ K * γ J).trace = -(γ L * γ K * γ J).trace := by
    conv_lhs => rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_mul, hγ.symm,
      hγ.symm, hγ.symm, Matrix.trace_mul_comm, hγ.mul_comm_of_ne h, neg_mul, Matrix.trace_neg]
  linarith

/-- The sum of the projections `b bᵗ` over an orthonormal basis is `1`. -/
theorem sum_vecMulVec_basis {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ (EuclideanSpace ℝ σ)) :
    ∑ r, Matrix.vecMulVec (b r).ofLp (b r).ofLp = 1 := by
  ext i j
  have h1 := sum_dot_basis b (Matrix.single i j 1)
  rw [Matrix.sum_apply]
  simp only [Matrix.vecMulVec_apply]
  have h2 (x : σ → ℝ) : x ⬝ᵥ Matrix.single i j (1 : ℝ) *ᵥ x = x i * x j := by
    simp [dotProduct, Matrix.mulVec, Matrix.single_apply, ite_and]
  simp only [h2] at h1
  rw [h1, Matrix.one_apply]
  split_ifs with h
  · rw [h, Matrix.trace_single_eq_same]
  · rw [Matrix.trace_single_eq_of_ne _ _ _ h]

/-- **Every rotation is a sum of anticommutators with the supercharges `D_e(h, 0)`** for matrices
`γ` of size 8, for instance for five matrices: `∑ r, {D_{e_r}(h, 0), θ·n_r} = J(R)` with
`n_r(z) = ⅛ ∑ J M, R_JM γ_J e_r ⊗ z_M`. This is the formula for `d = 5` in the proof of Lemma 2.2 of
the paper on the models with fewer supercharges. -/
theorem J_eq_sum_anticomm (hγ : IsGamma γ) (hσ : Fintype.card σ = 8) (C : SkewBracket U)
    {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S]
    {θ : Bos σ U →ₗ[ℝ] S →L[ℂ] S} (hθ : IsCliffordRep θ) (s : κ → ℝ) (T : Matrix σ σ ℝ) (h : ℝ)
    {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℝ (EuclideanSpace ℝ σ)) {R : Matrix κ κ ℝ}
    (hR : Rᵀ = -R) {φ : Bos κ U → S} {z : Bos κ U} (hφ : DifferentiableAt ℝ φ z) :
    let F := allFields κ σ U
    let n := fun r => F.lin fun M => (1 / 8 : ℝ) • ∑ J, R J M • γ J *ᵥ (e r).ofLp
    ∑ r, ((F.D C θ γ s T h 0 (e r)).apply (fun y => θ (n r y) (φ y)) z +
      θ (n r z) ((F.D C θ γ s T h 0 (e r)).apply φ z)) = F.J θ γ R φ z := by
  intro F n
  set N : κ → Matrix σ σ ℝ := fun M => (1 / 8 : ℝ) • ∑ J, R J M • γ J with hN
  have hc (r : ι) (M : κ) : (1 / 8 : ℝ) • ∑ J, R J M • γ J *ᵥ (e r).ofLp = N M *ᵥ (e r).ofLp := by
    simp only [hN, Matrix.smul_mulVec, Matrix.sum_mulVec]
  have h1 : ∑ r, anticommX γ (e r).ofLp (fun M => N M *ᵥ (e r).ofLp) = R := by
    ext K M
    rw [Matrix.sum_apply]
    simp only [anticommX, Matrix.of_apply, mulVec_dot_mulVec, hγ.symm]
    rw [sum_dot_basis]
    simp only [hN, Matrix.mul_smul, mul_sum, Matrix.trace_smul, Matrix.trace_sum, hγ.trace_mul, hσ,
      smul_eq_mul, mul_ite, mul_zero, sum_ite_eq, mem_univ, ite_true]
    push_cast
    ring
  have h2 : ∑ r, anticommY γ (e r).ofLp (fun M => N M *ᵥ (e r).ofLp) =
      (1 / 2 : ℝ) • spinRep γ R := by
    simp only [anticommY, vecMulVec_mulVec, hγ.symm]
    rw [sum_comm]
    simp only [← sum_mul, ← mul_sum, sum_vecMulVec_basis, mul_one]
    rw [spinRep, sum_comm]
    simp only [hN, smul_mul_assoc, sum_mul, ← smul_sum, smul_smul]
    rw [sum_comm]
    norm_num
  have h3 : ∑ r, anticommT C γ (e r).ofLp (fun M => N M *ᵥ (e r).ofLp) z = 0 := by
    simp only [anticommT, ← mul_sum]
    rw [sum_comm, mul_eq_zero_of_right]
    refine sum_eq_zero fun K _ => ?_
    rw [sum_comm]
    refine sum_eq_zero fun L _ => ?_
    rw [sum_comm]
    refine sum_eq_zero fun M _ => ?_
    rw [← sum_mul]
    rcases eq_or_ne K L with rfl | hKL
    · rw [C.br_self, inner_zero_left, mul_zero]
    · simp only [mulVec_dot_mulVec, Matrix.transpose_mul, hγ.symm, sum_dot_basis]
      simp only [hN, Matrix.mul_smul, mul_sum, Matrix.trace_smul, Matrix.trace_sum,
        hγ.trace_triple hKL, smul_zero, sum_const_zero, zero_mul]
  have h4 := FieldContent.sum_anticomm (F := F) (M := 0) (s := s) (T := T) (h := h)
    (fun r => FieldContent.compatible_allFields C (e r).ofLp) hθ
    (fun r M => N M *ᵥ (e r).ofLp) hR (by rw [h1]) (by
      rw [h2, add_zero, Matrix.transpose_smul, hγ.transpose_spinRep, hR, spinRep_neg]
      congr 2
      module) hφ
  simp only [n, hc]
  rw [h4, spin_zero, FieldContent.bos_allFields, h3]
  simp [FieldContent.onFer_allFields, F]

end LeanD0D4
