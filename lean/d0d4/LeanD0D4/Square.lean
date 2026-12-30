/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Algebra.SkewTrace
import LeanD0D4.Gamma

/-!
# The square of the supercharge

Context (true and complete): pure mathematics and mathematical physics, formal proofs in Lean 4 of
operator identities for matrix models. Nothing here concerns cryptography or security.

The square of the supercharge `D_a(h, m)`, for all models at once.

  * `FieldContent.Compatible`       the conditions on the spaces of bosons and fermions
  * `FieldContent.D_apply_apply`    the square of `D_a(h, m)`
  * `Compatible.trace_fderiv_V_comp`, `Compatible.fderiv_V_comp_sub_adjoint`   the bilinear term

Papers: papers/one-bound-state (2.2), papers/no-bound-states Lemma 2.1, papers/e8-wall (2.2), (2.3).
-/

open Finset InnerProductSpace Laplacian
open scoped Matrix ContDiff
open ContinuousLinearMap (adjoint)

namespace LeanD0D4

variable {κ σ : Type*} [Fintype κ] [DecidableEq κ] [Fintype σ] [DecidableEq σ]
variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
  {γ : κ → Matrix σ σ ℝ}

/-- `l(z) = ∑ K, ⟨a, γ_K a⟩ z_K`, the parameter of the gauge transformation in the square of the
supercharge. -/
noncomputable def gaugePar (γ : κ → Matrix σ σ ℝ) (a : σ → ℝ) : Bos κ U →ₗ[ℝ] U :=
  ∑ K, (a ⬝ᵥ γ K *ᵥ a) • (LinearMap.proj K ∘ₗ (WithLp.linearEquiv 2 ℝ (κ → U)).toLinearMap)

theorem gaugePar_apply (a : σ → ℝ) (z : Bos κ U) :
    gaugePar γ a z = ∑ K, (a ⬝ᵥ γ K *ᵥ a) • z K := by
  simp [gaugePar, LinearMap.sum_apply]

/-! ### All fields: the coefficients -/

/-- `∑ K, n K ⊗ ⟨n' K, ·⟩` as a matrix. -/
theorem vertex_comp_adjoint (n n' : κ → σ → ℝ) :
    vertex n ∘L adjoint (vertex n' : Bos κ U →L[ℝ] Bos σ U) =
      spin (∑ K, Matrix.vecMulVec (n K) (n' K)) := by
  rw [vertex, vertex, adjoint_spin, spin_comp]
  congr 1
  ext α β
  simp [Matrix.mul_apply, Matrix.sum_apply, Matrix.vecMulVec_apply]

theorem adjoint_vertex_comp (n n' : κ → σ → ℝ) :
    adjoint (vertex n : Bos κ U →L[ℝ] Bos σ U) ∘L vertex n' =
      spin (Matrix.of fun K M => n K ⬝ᵥ n' M) := by
  rw [vertex, vertex, adjoint_spin, spin_comp]
  congr 1

/-- The coefficient of first order: `E_aᵗ B_a(z) = -[l(z), z]`. -/
theorem adjoint_vertex_quadF (hγ : IsGamma γ) (C : SkewBracket U) (a : σ → ℝ) (z : Bos κ U) :
    adjoint (vertex (fun K => γ K *ᵥ a) : Bos κ U →L[ℝ] Bos σ U)
      (C.quadF (fun K L => (1 / 2 : ℝ) • (γ K * γ L) *ᵥ a) z) = -C.adAll (gaugePar γ a z) z := by
  ext M
  have h1 (n : κ → σ → ℝ) (w : Bos σ U) :
      adjoint (vertex n : Bos κ U →L[ℝ] Bos σ U) w M = ∑ α, n M α • w α := by
    rw [vertex, adjoint_spin]
    rfl
  have h2 : ∑ α, (γ M *ᵥ a) α • ∑ K, ∑ L, ((1 / 2 : ℝ) • (γ K * γ L) *ᵥ a) α • C.br (z K) (z L) =
      ∑ K, ∑ L, (1 / 2 * (γ M *ᵥ a ⬝ᵥ (γ K * γ L) *ᵥ a)) • C.br (z K) (z L) := by
    simp only [smul_sum, dotProduct, mul_sum, sum_smul, smul_smul, Pi.smul_apply, smul_eq_mul]
    rw [sum_comm]
    refine sum_congr rfl fun K _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun L _ => sum_congr rfl fun α _ => ?_
    congr 1
    ring
  rw [h1]
  simp only [SkewBracket.quadF_apply, h2, hγ.dot_triple]
  have h3 (K L) : (1 / 2 * ((if M = K then (1 : ℝ) else 0) * (a ⬝ᵥ γ L *ᵥ a) -
      (if M = L then (1 : ℝ) else 0) * (a ⬝ᵥ γ K *ᵥ a) +
      (if K = L then (1 : ℝ) else 0) * (a ⬝ᵥ γ M *ᵥ a))) • C.br (z K) (z L) =
      (if M = K then (1 / 2 * (a ⬝ᵥ γ L *ᵥ a)) • C.br (z M) (z L) else 0) +
      if M = L then (-(1 / 2 * (a ⬝ᵥ γ K *ᵥ a))) • C.br (z K) (z M) else 0 := by
    rcases eq_or_ne K L with rfl | h
    · rw [C.br_self, smul_zero]
      split_ifs with h'
      · rw [← h', C.br_self, smul_zero, smul_zero, add_zero]
      · simp
    · split_ifs with h4 h5 h5 <;> subst_vars <;> try exact absurd rfl h
      all_goals simp
  simp only [h3, sum_add_distrib, sum_ite_eq, sum_ite_irrel, sum_const_zero, mem_univ, ite_true]
  rw [PiLp.neg_apply, SkewBracket.adAll_apply, gaugePar_apply, map_sum, LinearMap.sum_apply,
    ← sum_add_distrib, ← sum_neg_distrib]
  refine sum_congr rfl fun K _ => ?_
  rw [C.br_swap (z M), map_smul, LinearMap.smul_apply]
  module

/-- The sum `Y + Yᵗ` of the bilinear coefficient. It is the Fierz identity for `P = a aᵗ`. -/
theorem sum_vecMulVec_add_transpose (hγ : IsGamma γ) (hF : Fierz γ) (a : σ → ℝ) (K : κ) :
    (∑ L, Matrix.vecMulVec ((1 / 2 : ℝ) • (γ K * γ L) *ᵥ a - (1 / 2 : ℝ) • (γ L * γ K) *ᵥ a)
        (γ L *ᵥ a)) +
      (∑ L, Matrix.vecMulVec ((1 / 2 : ℝ) • (γ K * γ L) *ᵥ a - (1 / 2 : ℝ) • (γ L * γ K) *ᵥ a)
        (γ L *ᵥ a))ᵀ = (a ⬝ᵥ a) • γ K - (a ⬝ᵥ γ K *ᵥ a) • 1 := by
  set P := Matrix.vecMulVec a a with hP
  have hPt : Pᵀ = P := by rw [hP, Matrix.transpose_vecMulVec]
  have h1 (L : κ) : Matrix.vecMulVec ((1 / 2 : ℝ) • (γ K * γ L) *ᵥ a -
      (1 / 2 : ℝ) • (γ L * γ K) *ᵥ a) (γ L *ᵥ a) =
        γ K * (γ L * P * γ L) - if K = L then P * γ L else 0 := by
    rw [← smul_sub, ← Matrix.sub_mulVec, ← Matrix.smul_mulVec, vecMulVec_mulVec, ← hP, hγ.symm,
      hγ.mul_swap L K]
    split_ifs with h1 h2 h2
    · subst h1
      simp only [sub_mul, smul_sub, smul_mul_assoc, one_mul, mul_assoc]
      module
    · exact absurd h1.symm h2
    · exact absurd h2.symm h1
    · simp only [sub_mul, smul_sub, smul_mul_assoc, one_mul, mul_assoc]
      module
  have h2 := hF P hPt K
  have h3 : P.trace = a ⬝ᵥ a := by rw [hP, Matrix.trace_vecMulVec]
  have h4 : (γ K * P).trace = a ⬝ᵥ γ K *ᵥ a := by
    rw [hP, Matrix.mul_vecMulVec, Matrix.trace_vecMulVec, dotProduct_comm]
  rw [h3, h4] at h2
  rw [← h2]
  simp only [h1, sum_sub_distrib, sum_ite_eq, mem_univ, ite_true, Matrix.transpose_sub,
    Matrix.transpose_sum, Matrix.transpose_mul, hγ.symm, hPt, sum_add_distrib, mul_assoc]
  abel

/-- The bilinear coefficient of the quadratic part. -/
theorem quadF'_comp_sub_adjoint (hγ : IsGamma γ) (hF : Fierz γ) (C : SkewBracket U) {a : σ → ℝ}
    (ha : a ⬝ᵥ a = 1) (z : Bos κ U) :
    C.quadF' (fun K L => (1 / 2 : ℝ) • (γ K * γ L) *ᵥ a) z ∘L
        adjoint (vertex (fun K => γ K *ᵥ a) : Bos κ U →L[ℝ] Bos σ U) -
      adjoint (C.quadF' (fun K L => (1 / 2 : ℝ) • (γ K * γ L) *ᵥ a) z ∘L
        adjoint (vertex (fun K => γ K *ᵥ a) : Bos κ U →L[ℝ] Bos σ U)) =
      ∑ K, spin (γ K) ∘L C.adAll (z K) - C.adAll (gaugePar γ a z) := by
  have h1 : C.quadF' (fun K L => (1 / 2 : ℝ) • (γ K * γ L) *ᵥ a) z ∘L
      adjoint (vertex (fun K => γ K *ᵥ a) : Bos κ U →L[ℝ] Bos σ U) =
        ∑ K, spin (∑ L, Matrix.vecMulVec ((1 / 2 : ℝ) • (γ K * γ L) *ᵥ a -
          (1 / 2 : ℝ) • (γ L * γ K) *ᵥ a) (γ L *ᵥ a)) ∘L C.adAll (z K) := by
    rw [SkewBracket.quadF', ContinuousLinearMap.finsetSum_comp]
    refine sum_congr rfl fun K _ => ?_
    rw [← vertex_comp_adjoint, vertex, vertex, adjoint_spin, ContinuousLinearMap.comp_assoc,
      C.adAll_comp_spin, ← ContinuousLinearMap.comp_assoc]
  rw [h1, map_sum, ← sum_sub_distrib]
  have h2 (K : κ) (Y : Matrix σ σ ℝ) : spin Y ∘L C.adAll (z K) - adjoint (spin Y ∘L C.adAll (z K)) =
      spin (Y + Yᵀ) ∘L C.adAll (z K) := by
    rw [ContinuousLinearMap.adjoint_comp, C.adjoint_adAll, adjoint_spin, spin_add,
      ContinuousLinearMap.add_comp, ContinuousLinearMap.neg_comp, C.adAll_comp_spin, sub_neg_eq_add]
  simp only [h2, sum_vecMulVec_add_transpose hγ hF, ha, one_smul]
  rw [gaugePar_apply, C.adAll_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun K _ => ?_
  rw [spin_sub, spin_smul, spin_one, C.adAll_smul, ContinuousLinearMap.sub_comp,
    ContinuousLinearMap.smul_comp, ContinuousLinearMap.id_comp]

theorem dot_self_of_norm_eq_one {v : EuclideanSpace ℝ σ} (hv : ‖v‖ = 1) :
    v.ofLp ⬝ᵥ v.ofLp = 1 := by
  have h1 := EuclideanSpace.real_norm_sq_eq v
  rw [hv] at h1
  simpa [dotProduct, sq] using h1.symm

/-! ### The square -/

namespace FieldContent

variable {Z Θ : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]
  [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ]

/-- The conditions on the spaces `Z` of the bosons and `Θ` of the fermions for a spinor `a`: the
maps `E_a` and `B_a` have their values in `Θ`, the transposed of `E_a` maps `Θ` to `Z`, and `l(z)`
is compatible with the projection to `Z`. -/
structure Compatible (F : FieldContent κ σ U Z Θ) (C : SkewBracket U) (γ : κ → Matrix σ σ ℝ)
    (a : σ → ℝ) : Prop where
  E_mem : ∀ z, vertex (fun K => γ K *ᵥ a) (F.bos z) ∈ Set.range F.fer
  adjoint_E_mem : ∀ ψ, adjoint (vertex (fun K => γ K *ᵥ a) : Bos κ U →L[ℝ] Bos σ U) (F.fer ψ) ∈
    Set.range F.bos
  B_mem : ∀ z, C.quadF (fun K L => (1 / 2 : ℝ) • (γ K * γ L) *ᵥ a) (F.bos z) ∈ Set.range F.fer
  gauge : ∃ P : U →L[ℝ] U, adjoint P = P ∧
    ∀ w, gaugePar γ a (F.bos (F.toBos w)) = P (gaugePar γ a w)

theorem compatible_allFields (C : SkewBracket U) (a : σ → ℝ) :
    (allFields κ σ U).Compatible C γ a where
  E_mem z := ⟨_, rfl⟩
  adjoint_E_mem ψ := ⟨_, rfl⟩
  B_mem z := ⟨_, rfl⟩
  gauge := ⟨ContinuousLinearMap.id ℝ U, ContinuousLinearMap.adjoint_id, fun w => by
    rw [(allFields κ σ U).bos_toBos (w := w) ⟨w, rfl⟩]
    rfl⟩

variable {F : FieldContent κ σ U Z Θ} {C : SkewBracket U} {a : σ → ℝ}

theorem Compatible.norm_E (hK : F.Compatible C γ a) (hγ : IsGamma γ) (ha : a ⬝ᵥ a = 1) (z : Z) :
    ‖F.E γ a z‖ = ‖z‖ := by
  have h1 : ‖F.E γ a z‖ = ‖(vertex (fun K => γ K *ᵥ a) (F.bos z) : Bos σ U)‖ := by
    rw [← F.fer.norm_map, E, lin_apply, F.fer_toFer (hK.E_mem z)]
  have h2 := norm_sq_vertex (U := U) (fun _ => a ⬝ᵥ a) (hγ.dot_mulVec a) (F.bos z)
  rw [h1, ← F.bos.norm_map z]
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [h2, PiLp.norm_sq_eq_of_L2]
  simp [ha]

/-- `E_aᵗ`, computed in the space of all fields. -/
theorem Compatible.adjoint_E (hK : F.Compatible C γ a) (w : Bos σ U) :
    adjoint (F.E γ a) (F.toFer w) =
      F.toBos (adjoint (vertex (fun K => γ K *ᵥ a) : Bos κ U →L[ℝ] Bos σ U) w) := by
  refine ext_inner_right ℝ fun z => ?_
  rw [ContinuousLinearMap.adjoint_inner_left, F.inner_toBos, F.inner_toFer,
    ContinuousLinearMap.adjoint_inner_left, E, lin_apply, F.fer_toFer (hK.E_mem z)]

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S]
  {θ : Θ →ₗ[ℝ] S →L[ℂ] S} {s : κ → ℝ} {T M : Matrix σ σ ℝ} {h m : ℝ}

/-- `E_aᵗ` on the fermions. -/
theorem Compatible.bos_adjoint_E (hK : F.Compatible C γ a) (ψ : Θ) :
    F.bos (adjoint (F.E γ a) ψ) =
      adjoint (vertex (fun K => γ K *ᵥ a) : Bos κ U →L[ℝ] Bos σ U) (F.fer ψ) := by
  rw [← F.toFer_fer ψ, hK.adjoint_E, F.toFer_fer, F.bos_toBos (hK.adjoint_E_mem ψ)]

theorem adjoint_vertex_comp_lin (γ : κ → Matrix σ σ ℝ) (s : κ → ℝ) (T : Matrix σ σ ℝ)
    (a : σ → ℝ) :
    adjoint (vertex (fun K => γ K *ᵥ a) : Bos κ U →L[ℝ] Bos σ U) ∘L
      vertex (fun K => s K • (γ K * T) *ᵥ a) = spin (rotOf γ s T a) := by
  rw [adjoint_vertex_comp]
  congr 1
  ext K M
  simp [rotOf]

/-- The coefficient of first order: `E_aᵗ V_a(z) = h [l(z), z] + m R(a) z`. -/
theorem Compatible.adjoint_E_V (hK : F.Compatible C γ a) (hγ : IsGamma γ) (z : Z) :
    adjoint (F.E γ a) (F.V C γ s T h m a z) =
      h • F.onBos (C.adAll (gaugePar γ a (F.bos z))) z + m • F.onBos (spin (rotOf γ s T a)) z := by
  rw [V, map_add, map_neg, map_smul, map_smul, B, quad, L, lin_apply, hK.adjoint_E, hK.adjoint_E,
    adjoint_vertex_quadF hγ, map_neg, smul_neg, neg_neg, onBos_apply, onBos_apply,
    ← adjoint_vertex_comp_lin, ContinuousLinearMap.comp_apply]

/-- The derivative of the potential. -/
theorem hasFDerivAt_V (z : Z) :
    HasFDerivAt (F.V C γ s T h m a)
      (-(h • F.toFer ∘L C.quadF' (fun K L => (1 / 2 : ℝ) • (γ K * γ L) *ᵥ a) (F.bos z) ∘L
        F.bos.toContinuousLinearMap) + m • F.L γ s T a) z :=
  ((F.hasFDerivAt_quad C _ z).const_smul h).neg.add ((F.L γ s T a).hasFDerivAt.const_smul m)

theorem trace_comp_comm_clm {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    (A : E →L[ℝ] E') (B : E' →L[ℝ] E) :
    LinearMap.trace ℝ E' (A ∘L B).toLinearMap = LinearMap.trace ℝ E (B ∘L A).toLinearMap :=
  LinearMap.trace_comp_comm' B.toLinearMap A.toLinearMap

/-- The gauge generator acts by a skew map, so its trace on the bosons is `0`. -/
theorem trace_onBos_adAll (u : U) :
    LinearMap.trace ℝ Z (F.onBos (C.adAll u)).toLinearMap = 0 := by
  refine trace_of_skew ?_
  rw [adjoint_onBos, C.adjoint_adAll]
  ext z
  simp

/-- The trace of the bilinear coefficient of the quadratic part is `0`. -/
theorem Compatible.trace_quad (hK : F.Compatible C γ a) (hγ : IsGamma γ) (z : Z) :
    LinearMap.trace ℝ Θ ((F.toFer ∘L C.quadF' (fun K L => (1 / 2 : ℝ) • (γ K * γ L) *ᵥ a)
      (F.bos z) ∘L F.bos.toContinuousLinearMap) ∘L adjoint (F.E γ a)).toLinearMap = 0 := by
  -- the derivative of `z ↦ E_aᵗ B_a(z) = -[l(z), z]`, computed in two ways
  let B' : Z →ₗ[ℝ] Z →ₗ[ℝ] Z := LinearMap.mk₂ ℝ
    (fun z ζ => F.toBos (C.adAll (gaugePar γ a (F.bos z)) (F.bos ζ)))
    (fun z z' ζ => by simp [C.adAll_add]) (fun c z ζ => by simp [C.adAll_smul])
    (fun z ζ ζ' => by simp) (fun c z ζ => by simp)
  have h1 : (fun y => adjoint (F.E γ a) (F.B C γ a y)) = fun y => -B' y y := by
    funext y
    rw [B, quad, hK.adjoint_E, adjoint_vertex_quadF hγ, map_neg]
    rfl
  have h2 : adjoint (F.E γ a) ∘L (F.toFer ∘L C.quadF' (fun K L => (1 / 2 : ℝ) • (γ K * γ L) *ᵥ a)
      (F.bos z) ∘L F.bos.toContinuousLinearMap) =
        -LinearMap.toContinuousLinearMap (B' z + B'.flip z) := by
    have h3 := (adjoint (F.E γ a)).hasFDerivAt.comp z (F.hasFDerivAt_quad C
      (fun K L => (1 / 2 : ℝ) • (γ K * γ L) *ᵥ a) z)
    have h4 := (B'.hasFDerivAt_diag z).neg
    exact h3.unique (h4.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => congrFun h1 y))
  rw [trace_comp_comm_clm, h2]
  obtain ⟨P, hP, hgP⟩ := hK.gauge
  let v : U →ₗ[ℝ] Z :=
    { toFun := fun u => F.toBos (C.adAll u (F.bos z))
      map_add' := fun u u' => by simp [C.adAll_add]
      map_smul' := fun c u => by simp [C.adAll_smul] }
  have h5 : B'.flip z = v ∘ₗ (gaugePar γ a ∘ₗ F.bos.toLinearMap) := rfl
  have h6 : (gaugePar γ a ∘ₗ F.bos.toLinearMap) ∘ₗ v =
      -(P.toLinearMap ∘ₗ (C.ad (gaugePar γ a (F.bos z))).toLinearMap) := by
    ext u
    change gaugePar γ a (F.bos (F.toBos (C.adAll u (F.bos z)))) =
      -P (C.br (gaugePar γ a (F.bos z)) u)
    rw [hgP, C.br_swap, map_neg, neg_neg, gaugePar_apply, gaugePar_apply, map_sum]
    simp
  have h7 : LinearMap.trace ℝ Z (B' z) = 0 := F.trace_onBos_adAll (C := C) (gaugePar γ a (F.bos z))
  change LinearMap.trace ℝ Z (-(B' z + B'.flip z)) = 0
  rw [map_neg, map_add, h7, h5, LinearMap.trace_comp_comm', h6, map_neg,
    trace_comp_of_symm_of_skew hP (C.adjoint_ad _)]
  simp

/-- The bilinear coefficient of the supercharge has trace `0`, if the matrix `R(a)` is skew. -/
theorem Compatible.trace_fderiv_V_comp (hK : F.Compatible C γ a) (hγ : IsGamma γ)
    (hR : (rotOf γ s T a)ᵀ = -rotOf γ s T a) (z : Z) :
    LinearMap.trace ℝ Θ (fderiv ℝ (F.V C γ s T h m a) z ∘L
      adjoint (F.E γ a)).toLinearMap = 0 := by
  have hV := F.hasFDerivAt_V (C := C) (γ := γ) (a := a) (s := s) (T := T) (h := h) (m := m) z
  have h3 : LinearMap.trace ℝ Θ (F.L γ s T a ∘L adjoint (F.E γ a)).toLinearMap = 0 := by
    rw [trace_comp_comm_clm]
    refine trace_of_skew ?_
    have h4 : adjoint (F.E γ a) ∘L F.L γ s T a = F.onBos (spin (rotOf γ s T a)) := by
      rw [← adjoint_vertex_comp_lin]
      ext y : 1
      simp only [ContinuousLinearMap.comp_apply, onBos_apply, L, lin_apply, hK.adjoint_E]
    rw [h4, adjoint_onBos, adjoint_spin, hR, spin_neg]
    ext y
    simp
  rw [hV.fderiv]
  change LinearMap.trace ℝ Θ (-(h • ((F.toFer ∘L C.quadF' (fun K L => (1 / 2 : ℝ) •
    (γ K * γ L) *ᵥ a) (F.bos z) ∘L F.bos.toContinuousLinearMap) ∘L
      adjoint (F.E γ a)).toLinearMap) + m • (F.L γ s T a ∘L adjoint (F.E γ a)).toLinearMap) = 0
  rw [map_add, map_neg, map_smul, map_smul, hK.trace_quad hγ, h3]
  simp

/-- The skew part of the bilinear coefficient of the supercharge, up to the factor 2: the gauge
transformation `l(z)`, the rotation `R(a)`, and `m M - h ∑ K, γ_K ⊗ ad z_K` with the matrix `M` that
is defined by `hM`. -/
theorem Compatible.fderiv_V_comp_sub_adjoint (hK : F.Compatible C γ a) (hγ : IsGamma γ)
    (hF : Fierz γ) (ha : a ⬝ᵥ a = 1)
    (hM : ∑ K, s K • (γ K * T * Matrix.vecMulVec a a * γ K -
      γ K * Matrix.vecMulVec a a * Tᵀ * γ K) = spinRep γ (rotOf γ s T a) + M) (z : Z) :
    fderiv ℝ (F.V C γ s T h m a) z ∘L adjoint (F.E γ a) -
      adjoint (fderiv ℝ (F.V C γ s T h m a) z ∘L adjoint (F.E γ a)) =
        h • F.onFer (C.adAll (gaugePar γ a (F.bos z))) +
          m • F.onFer (spin (spinRep γ (rotOf γ s T a))) +
          F.onFer (m • spin M - h • ∑ K, spin (γ K) ∘L C.adAll (F.bos z K)) := by
  have hV := F.hasFDerivAt_V (C := C) (γ := γ) (a := a) (s := s) (T := T) (h := h) (m := m) z
  -- the bilinear coefficient, computed in the space of all fields
  have h1 : (F.toFer ∘L C.quadF' (fun K L => (1 / 2 : ℝ) • (γ K * γ L) *ᵥ a) (F.bos z) ∘L
      F.bos.toContinuousLinearMap) ∘L adjoint (F.E γ a) =
        F.onFer (C.quadF' (fun K L => (1 / 2 : ℝ) • (γ K * γ L) *ᵥ a) (F.bos z) ∘L
          adjoint (vertex (fun K => γ K *ᵥ a) : Bos κ U →L[ℝ] Bos σ U)) := by
    ext ψ : 1
    simp only [ContinuousLinearMap.comp_apply, onFer_apply,
      LinearIsometry.coe_toContinuousLinearMap, hK.bos_adjoint_E]
  have h2 : F.L γ s T a ∘L adjoint (F.E γ a) =
      F.onFer (spin (∑ K, Matrix.vecMulVec (s K • (γ K * T) *ᵥ a) (γ K *ᵥ a))) := by
    rw [← vertex_comp_adjoint]
    ext ψ : 1
    simp only [ContinuousLinearMap.comp_apply, onFer_apply, L, lin_apply, hK.bos_adjoint_E]
  have h5 : (∑ K, Matrix.vecMulVec (s K • (γ K * T) *ᵥ a) (γ K *ᵥ a)) -
      (∑ K, Matrix.vecMulVec (s K • (γ K * T) *ᵥ a) (γ K *ᵥ a))ᵀ =
        spinRep γ (rotOf γ s T a) + M := by
    rw [← hM, Matrix.transpose_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun K _ => ?_
    rw [← Matrix.smul_mulVec, vecMulVec_mulVec, hγ.symm]
    simp only [Matrix.transpose_mul, Matrix.transpose_smul, Matrix.transpose_vecMulVec, hγ.symm,
      smul_sub, smul_mul_assoc, mul_assoc]
  have h8 : fderiv ℝ (F.V C γ s T h m a) z ∘L adjoint (F.E γ a) =
      F.onFer (-(h • (C.quadF' (fun K L => (1 / 2 : ℝ) • (γ K * γ L) *ᵥ a) (F.bos z) ∘L
        adjoint (vertex (fun K => γ K *ᵥ a) : Bos κ U →L[ℝ] Bos σ U))) +
        m • spin (∑ K, Matrix.vecMulVec (s K • (γ K * T) *ᵥ a) (γ K *ᵥ a))) := by
    rw [hV.fderiv, onFer_add, onFer_neg, onFer_smul, onFer_smul, ← h1, ← h2]
    rfl
  rw [h8, adjoint_onFer, ← onFer_sub, ← onFer_smul, ← onFer_smul, ← onFer_add, ← onFer_add]
  congr 1
  have h9 := quadF'_comp_sub_adjoint hγ hF C ha (F.bos z)
  have h10 := congrArg (spin (U := U)) h5
  rw [spin_sub, spin_add, ← adjoint_spin] at h10
  rw [map_add, map_neg, map_smulₛₗ, map_smulₛₗ, conj_trivial, conj_trivial]
  linear_combination (norm := module) (-h) • h9 + m • h10

/-- **The square of the supercharge.** Let `|a| = 1`, let the matrix `R(a)` be skew, and let the
mass matrix `M` be defined by `hM`, with `P = a aᵗ`. Then for `φ` of class `C²`

`D_a(h, m)² φ = -½ Δφ + ½ |V_a|² φ + h G(l(z)) φ + m J(R(a)) φ
  - (i/2) θ(m M - h ∑ K, γ_K ⊗ ad z_K) φ`,

where `θ(B)` stands for `∑ e, θ(e) θ(B e)`. -/
theorem Compatible.D_apply_apply (hK : F.Compatible C γ a) (hγ : IsGamma γ) (hF : Fierz γ)
    (hθ : IsCliffordRep θ) (ha : a ⬝ᵥ a = 1) (hR : (rotOf γ s T a)ᵀ = -rotOf γ s T a)
    (hM : ∑ K, s K • (γ K * T * Matrix.vecMulVec a a * γ K -
      γ K * Matrix.vecMulVec a a * Tᵀ * γ K) = spinRep γ (rotOf γ s T a) + M)
    {φ : Z → S} (hφ : ContDiff ℝ 2 φ) (z : Z) :
    (F.D C θ γ s T h m a).apply ((F.D C θ γ s T h m a).apply φ) z =
      -((1 / 2 : ℝ) • Δ φ z) + (‖F.V C γ s T h m a z‖ ^ 2 / 2) • φ z +
      h • F.G C θ (gaugePar γ a (F.bos z)) φ z + m • F.J θ γ (rotOf γ s T a) φ z -
      (Complex.I / 2) • cliffordBilin θ (F.onFer (m • spin M -
        h • ∑ K, spin (γ K) ∘L C.adAll (F.bos z K))) (φ z) := by
  have hV := F.hasFDerivAt_V (C := C) (γ := γ) (a := a) (s := s) (T := T) (h := h) (m := m) z
  rw [D, superOp_apply_apply _ hθ (hK.norm_E hγ ha) hφ hV.differentiableAt,
    hθ.cliffordBilin_eq_skew, hK.trace_fderiv_V_comp hγ hR,
    hK.fderiv_V_comp_sub_adjoint hγ hF ha hM, hK.adjoint_E_V hγ, G, J, rotOp, rotOp]
  simp only [map_add, _root_.add_apply, _root_.smul_apply, map_smul, zero_div,
    zero_smul, add_zero]
  module

end FieldContent

end LeanD0D4
