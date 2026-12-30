/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import LeanD0D4.D4Model

/-!
# The square of the supercharge for D0-branes on D4-branes

Context (true and complete): pure mathematics and mathematical physics, formal proofs in Lean 4 of
operator identities for matrix models. Nothing here concerns cryptography or security.

Formula (2.2) of the paper for the model of `k` D0-branes on `N` D4-branes, for all `k` and `N`:
`D_a(h, m)² = H(h, m) + m J(R(a))` on gauge invariant functions, for every unit vector `a ∈ S_+`.

  * `d4D`, `d4J`, `d4gauge`           the supercharge `D_a(h, m)`, the generators of rotations and
                                      of gauge transformations
  * `xF`, `yF`, `muF`                 the fields `x_i`, `y_M` and the three moment maps
  * `d4H`, `d4H0`, `d4H1`             the Hamiltonian `H(h, m) = H(h, 0) + m H' + ½ m² |s z|²`
  * `d4D_sq`                          the square on all functions, with a gauge transformation
  * `d4D_sq_of_isGaugeInvariant`      formula (2.2)
  * `rotOf_transpose`, `rotOf_mean`   `R(a)` is a rotation, and `∑ a, R(a) = 0`

Paper: papers/one-bound-state, Section 2.

## What is assumed

Nothing. The fermions are a representation of the Clifford relations (`IsCliffordRep`); it exists
for all `k` and `N`, and there are gauge invariant functions which are not `0`
(`exists_isGaugeInvariant` in `D4Pairs`).

## Differences to the paper

  * The paper allows all real symmetric matrices `Γ_1, …, Γ_9` with entries `0, ±1`; here one family
    `Gam` is fixed.
  * `H(h, m)` is written out: the potential as squares of brackets and moment maps, and the terms
    with two fermions. In the paper it is defined by the formula for the square.
  * `d4D_sq` holds on all functions of class `C²`; for functions which are not gauge invariant there
    is the additional term `h G(∑ i, ⟨a, Γ_i a⟩ x_i)`.
  * Gauge invariance is meant infinitesimally: the generators of `u(k)` annihilate the function.
  * The indices `0, …, 4` stand for `1, …, 5` in the paper, `5, …, 8` for `6, …, 9`.
-/

open Finset InnerProductSpace PauliString
open scoped Matrix Laplacian

namespace LeanD0D4

/-! ### The rotation `R(a)` and the mass matrix -/

/-- The weights, multiplied by 2. -/
def wt2 (K : ℕ) : ℤ := [-2, -2, -2, -2, 4, 1, 1, 1, 1].getD K 0

theorem wt2_eq (K : Fin 9) : 2 * wt K = wt2 K := by
  fin_cases K <;> simp [wt, wt2]; norm_num

theorem projPlus_mulVec_two {a : EuclideanSpace ℝ (Fin 16)} (ha : a ∈ Splus) :
    ((2 : ℝ) • projPlus) *ᵥ a.ofLp = (2 : ℝ) • a.ofLp := by
  rw [Matrix.smul_mulVec, mem_Splus_iff.1 ha]

theorem two_projPlus_transpose : ((2 : ℝ) • projPlus)ᵀ = (2 : ℝ) • projPlus := by
  rw [Matrix.transpose_smul, projPlus_transpose]

theorem rotOf_two_mul {κ σ : Type*} [Fintype κ] [Fintype σ] [DecidableEq σ]
    (γ : κ → Matrix σ σ ℝ) (s : κ → ℝ) (T : Matrix σ σ ℝ) (a : σ → ℝ) :
    rotOf γ (fun K => 2 * s K) T a = (2 : ℝ) • rotOf γ s T a := by
  ext K M
  simp [rotOf, mul_assoc]

/-- **`R(a)` is antisymmetric** for `a ∈ S_+`. -/
theorem rotOf_transpose {a : EuclideanSpace ℝ (Fin 16)} (ha : a ∈ Splus) :
    (rotOf Gam wt GamT a.ofLp)ᵀ = -rotOf Gam wt GamT a.ofLp := by
  have h := table_Gam.transpose_rotOf isGamma_Gam (s := fun K => 2 * wt K) wt2_eq GamT_eq_eval
    two_projPlus two_projPlus_transpose two_ne_zero (projPlus_mulVec_two ha) (by decide +kernel)
  rw [rotOf_two_mul, Matrix.transpose_smul, ← smul_neg] at h
  exact smul_right_injective _ (two_ne_zero' ℝ) h

/-- The sum of the expectation values over an orthonormal basis of `S_+`. -/
theorem sum_dot_Splus {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℝ Splus)
    (X : Matrix (Fin 16) (Fin 16) ℝ) :
    ∑ r, (e r).1.ofLp ⬝ᵥ X *ᵥ (e r).1.ofLp = (X * projPlus).trace := by
  rw [← sum_vecMulVec_Splus e, mul_sum, Matrix.trace_sum]
  exact sum_congr rfl fun r _ => (trace_mul_vecMulVec _ _ _).symm

/-- **The mean of `R(a)`** over an orthonormal basis of `S_+` is `0`. -/
theorem rotOf_mean {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℝ Splus) :
    ∑ r, rotOf Gam wt GamT (e r).1.ofLp = 0 := by
  have hc : allBelow 9 (fun K => allBelow 9 fun M =>
    tr 16 (mul 4 16 (mul 4 16 (mul 4 16 (tab9 K) (tab9 M)) tabGT) tabPlus) == 0) = true := by
      decide +kernel
  ext K M
  have h1 : (Gam K * Gam M * GamT * projPlus).trace = 0 := by
    have h2 := congrArg (fun x : ℤ => (x : ℝ))
      (beq_iff_eq.1 (allBelow_iff.1 (allBelow_iff.1 hc K K.2) M M.2))
    rw [← trace_eval table_Gam.size, eval_mul table_Gam.size, eval_mul table_Gam.size,
      eval_mul table_Gam.size, ← two_projPlus, ← GamT_eq_eval, ← Gam_eq_eval, ← Gam_eq_eval,
      Matrix.mul_smul, Matrix.trace_smul, Int.cast_zero, smul_eq_zero] at h2
    exact h2.resolve_left two_ne_zero
  rw [Matrix.sum_apply]
  simp only [isGamma_Gam.rotOf_apply, ← mul_sum]
  rw [sum_dot_Splus, h1, mul_zero, Matrix.zero_apply]

/-- The mass matrix of the fermions is `(3/2) T` on the gauginos and `0` on the hyperinos. -/
theorem mass_Gam {a : EuclideanSpace ℝ (Fin 16)} (ha : a ∈ Splus) (ha1 : a.ofLp ⬝ᵥ a.ofLp = 1) :
    ∑ K, wt K • (Gam K * GamT * Matrix.vecMulVec a.ofLp a.ofLp * Gam K -
      Gam K * Matrix.vecMulVec a.ofLp a.ofLp * GamTᵀ * Gam K) =
      spinRep Gam (rotOf Gam wt GamT a.ofLp) + (3 / 2 : ℝ) • (GamT * projPlus) := by
  have h := table_Gam.mass isGamma_Gam (s := fun K => 2 * wt K) wt2_eq GamT_eq_eval
    two_projPlus two_projPlus_transpose two_ne_zero (projPlus_mulVec_two ha) (D := 2) two_ne_zero
    (M := (3 : ℝ) • (Matrix.traceLinearMap (Fin 16) ℝ ℝ).smulRight (GamT * projPlus))
    (mL := fun l => smul (3 * tr 16 l) (mul 4 16 tabGT tabPlus)) (fun l => by
      rw [eval_smul, eval_mul table_Gam.size, ← GamT_eq_eval, ← two_projPlus, Int.cast_mul,
        ← trace_eval table_Gam.size, Matrix.mul_smul]
      simp only [LinearMap.smul_apply, LinearMap.smulRight_apply, Matrix.traceLinearMap_apply]
      push_cast
      module) (by decide +kernel)
  rw [rotOf_two_mul, spinRep_smul] at h
  simp only [mul_smul, ← smul_sum, LinearMap.smul_apply, LinearMap.smulRight_apply,
    Matrix.traceLinearMap_apply, Matrix.trace_vecMulVec, ha1, one_smul] at h
  refine smul_right_injective _ (two_ne_zero' ℝ) (h.trans ?_)
  module

/-! ### The potential -/

/-- The coefficients of the terms of third order: `-12` for the indices `(5, 6, 7)` of the paper and
`12` for `(5, 8, 9)`, before the alternating sum. -/
def cub9 (K L M : ℕ) : ℤ :=
  bif K == 4 && (L == 5 && M == 6) then -12 else bif K == 4 && (L == 7 && M == 8) then 12 else 0

theorem sum_altSum_cub9 {τ : Fin 9 → Fin 9 → Fin 9 → ℝ} (h1 : ∀ K L N, τ L K N = -τ K L N)
    (h2 : ∀ K L N, τ K N L = -τ K L N) :
    ∑ K : Fin 9, ∑ L : Fin 9, ∑ M : Fin 9, ((altSum cub9 K L M : ℤ) : ℝ) * τ K L M =
      72 * (τ 4 7 8 - τ 4 5 6) := by
  have h3 := sum_mul_alternating h1 h2 fun K L M => (cub9 K L M : ℝ)
  have h4 : ∑ K : Fin 9, ∑ L : Fin 9, ∑ M : Fin 9, (cub9 K L M : ℝ) * τ K L M =
      12 * (τ 4 7 8 - τ 4 5 6) := by
    rw [sum_eq_single 4 (fun K _ hK => ?_) (by simp),
      ← sum_subset (subset_univ {5, 7}) fun L _ hL => ?_, sum_pair (by decide),
      sum_eq_single 6 (fun M _ hM => ?_) (by simp), sum_eq_single 8 (fun M _ hM => ?_) (by simp)]
    · simp [cub9]
      ring
    · have h : M.val ≠ 8 := fun h => hM (Fin.ext h)
      simp [cub9, h]
    · have h : M.val ≠ 6 := fun h => hM (Fin.ext h)
      simp [cub9, h]
    · simp only [mem_insert, mem_singleton, not_or] at hL
      have h : L.val ≠ 5 := fun h => hL.1 (Fin.ext h)
      have h' : L.val ≠ 7 := fun h => hL.2 (Fin.ext h)
      simp [cub9, h, h']
    · have h : K.val ≠ 4 := fun h => hK (Fin.ext h)
      simp [cub9, h]
  rw [h4, ← mul_assoc] at h3
  norm_num at h3
  rw [← h3]
  refine sum_congr rfl fun K _ => sum_congr rfl fun L _ => sum_congr rfl fun M _ => ?_
  simp only [altSum]
  push_cast
  rfl

/-- The terms of third order of `|V_a(z)|²` for a unit vector `a ∈ S_+` and any totally
antisymmetric `τ`, in the application `τ K L M = ⟨[z_K, z_L], z_M⟩`. -/
theorem cubic_Splus {a : EuclideanSpace ℝ (Fin 16)} (ha : a ∈ Splus)
    (ha1 : a.ofLp ⬝ᵥ a.ofLp = 1) {τ : Fin 9 → Fin 9 → Fin 9 → ℝ}
    (h1 : ∀ K L M, τ L K M = -τ K L M) (h2 : ∀ K L M, τ K M L = -τ K L M) :
    6 * ∑ K, ∑ L, ∑ M, wt M *
      ((Gam K * Gam L) *ᵥ a.ofLp ⬝ᵥ (Gam M * GamT) *ᵥ a.ofLp) * τ K L M =
        36 * (τ 4 7 8 - τ 4 5 6) := by
  have h3 := table_Gam.cubicOn isGamma_Gam (s := fun K => 2 * wt K) wt2_eq GamT_eq_eval
    two_projPlus two_projPlus_transpose two_ne_zero (projPlus_mulVec_two ha) ha1 (c := altSum cub9)
    (by decide +kernel) h1 h2
  rw [sum_altSum_cub9 h1 h2] at h3
  simp only [mul_assoc, ← mul_sum] at h3 ⊢
  linarith

section model

variable {k N : ℕ}

/-- The field `x_K ∈ u(k)` of a point, for the indices `K < 5`. -/
noncomputable def xF (z : d4Bos k N) (K : Fin 9) : UAlg k := ((d4 k N).bos z K).fst

/-- The field `y_K` of a point, for the indices `5 ≤ K`. -/
noncomputable def yF (z : d4Bos k N) (K : Fin 9) : HypMat k N := ((d4 k N).bos z K).snd

theorem xF_eq_zero (z : d4Bos k N) {K : Fin 9} (hK : 5 ≤ K.val) : xF z K = 0 :=
  (mem_d4Bos.1 ⟨z, rfl⟩).2.1 K hK

theorem yF_eq_zero (z : d4Bos k N) {K : Fin 9} (hK : K.val < 5) : yF z K = 0 :=
  (mem_d4Bos.1 ⟨z, rfl⟩).1 K hK

/-- The three moment maps `μ_1, μ_2, μ_3`:
`μ_1 = mom(y_6, y_7) - mom(y_8, y_9)`, `μ_2 = mom(y_6, y_8) + mom(y_7, y_9)`,
`μ_3 = mom(y_6, y_9) - mom(y_7, y_8)`, where `mom(y, y')` is the block of `-i [y, y']` in `u(k)`. -/
noncomputable def muF (z : d4Bos k N) : Fin 3 → UAlg k :=
  let m := fun K M => (d4Colour k N).mom (yF z K) (yF z M)
  ![m 5 6 - m 7 8, m 5 7 + m 6 8, m 5 8 - m 6 7]

/-- The quartic part of the potential:
`½ (½ ∑ |[x_i, x_j]|² + ∑ |x_i y_M|² + |μ_1|² + |μ_2|² + |μ_3|²)`. -/
noncomputable def d4U4 (z : d4Bos k N) : ℝ :=
  (1 / 2) * ((1 / 2) * ∑ K, ∑ M, ‖(d4Colour k N).br (xF z K) (xF z M)‖ ^ 2 +
    ∑ K, ∑ M, ‖(d4Colour k N).act (xF z K) (yF z M)‖ ^ 2 + ∑ i, ‖muF z i‖ ^ 2)

/-- The cubic part of the potential: `3 ⟨x_5, μ_1⟩`. -/
noncomputable def d4U3 (z : d4Bos k N) : ℝ := 3 * ⟪xF z 4, muF z 0⟫_ℝ

/-- The quadratic part of the potential: `|s z|²`. -/
noncomputable def d4U2 (z : d4Bos k N) : ℝ := ∑ K, wt K ^ 2 * ‖(d4 k N).bos z K‖ ^ 2

/-- The brackets of the fields, without the moment maps. -/
theorem sum_norm_sq_tot (z : d4Bos k N) :
    ∑ K, ∑ L, (‖(d4Colour k N).tot.br ((d4 k N).bos z K) ((d4 k N).bos z L)‖ ^ 2 -
      ‖(d4Colour k N).mom (yF z K) (yF z L)‖ ^ 2) =
      ∑ K, ∑ L, ‖(d4Colour k N).br (xF z K) (xF z L)‖ ^ 2 +
        2 * ∑ K, ∑ L, ‖(d4Colour k N).act (xF z K) (yF z L)‖ ^ 2 := by
  have h0 (K L : Fin 9) :
      ‖(d4Colour k N).tot.br ((d4 k N).bos z K) ((d4 k N).bos z L)‖ ^ 2 -
        ‖(d4Colour k N).mom (yF z K) (yF z L)‖ ^ 2 =
      ‖(d4Colour k N).br (xF z K) (xF z L)‖ ^ 2 +
        (‖(d4Colour k N).act (xF z K) (yF z L)‖ ^ 2 +
          ‖(d4Colour k N).act (xF z L) (yF z K)‖ ^ 2) := by
    have h1 : ‖(d4Colour k N).tot.br ((d4 k N).bos z K) ((d4 k N).bos z L)‖ ^ 2 =
        ‖(d4Colour k N).br (xF z K) (xF z L) + (d4Colour k N).mom (yF z K) (yF z L)‖ ^ 2 +
          ‖(d4Colour k N).act (xF z K) (yF z L) - (d4Colour k N).act (xF z L) (yF z K)‖ ^ 2 :=
      WithLp.prod_norm_sq_eq_of_L2 _
    have m0 (y : HypMat k N) : (d4Colour k N).mom 0 y = 0 := by
      rw [← zero_smul ℝ (0 : HypMat k N), ColourData.mom_smul_left, zero_smul]
    have m0' (y : HypMat k N) : (d4Colour k N).mom y 0 = 0 := by
      rw [← zero_smul ℝ (0 : HypMat k N), ColourData.mom_smul_right, zero_smul]
    rw [h1]
    rcases lt_or_ge K.val 5 with hK | hK <;> rcases lt_or_ge L.val 5 with hL | hL
    · simp [yF_eq_zero z hK, yF_eq_zero z hL, m0]
    · simp [yF_eq_zero z hK, xF_eq_zero z hL, m0]
    · simp [xF_eq_zero z hK, yF_eq_zero z hL, m0']
    · simp [xF_eq_zero z hK, xF_eq_zero z hL]
  simp only [h0, sum_add_distrib]
  rw [sum_comm (f := fun K L => ‖(d4Colour k N).act (xF z L) (yF z K)‖ ^ 2)]
  ring

/-- For `a ∈ S_+` the products of the four matrices `Γ_6, …, Γ_9` are related in pairs. -/
theorem Splus_relations {a : EuclideanSpace ℝ (Fin 16)} (ha : a ∈ Splus) :
    (Gam 7 * Gam 8) *ᵥ a.ofLp = -((Gam 5 * Gam 6) *ᵥ a.ofLp) ∧
      (Gam 6 * Gam 8) *ᵥ a.ofLp = (Gam 5 * Gam 7) *ᵥ a.ofLp ∧
        (Gam 6 * Gam 7) *ᵥ a.ofLp = -((Gam 5 * Gam 8) *ᵥ a.ofLp) := by
  have h1 {A B : Matrix (Fin 16) (Fin 16) ℝ} (h : A * projPlus = B * projPlus) :
      A *ᵥ a.ofLp = B *ᵥ a.ofLp := by
    rw [← mem_Splus_iff.1 ha, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, h]
  have h2 {K L K' L' : Fin 9} {c : ℤ} (hc : (add (mul 4 16 (mul 4 16 (tab9 K) (tab9 L)) tabPlus)
      (smul (-1) (smul c (mul 4 16 (mul 4 16 (tab9 K') (tab9 L')) tabPlus)))).isEmpty = true) :
      Gam K * Gam L * projPlus = ((c : ℝ) • (Gam K' * Gam L')) * projPlus := by
    refine eq_of_isEmpty two_ne_zero ?_ ?_ hc
    · rw [eval_mul table_Gam.size, eval_mul table_Gam.size, ← two_projPlus, ← Gam_eq_eval,
        ← Gam_eq_eval, Matrix.mul_smul]
      norm_num
    · rw [eval_smul, eval_mul table_Gam.size, eval_mul table_Gam.size, ← two_projPlus,
        ← Gam_eq_eval, ← Gam_eq_eval, Matrix.mul_smul, Matrix.smul_mul]
      push_cast
      module
  refine ⟨?_, ?_, ?_⟩
  · rw [h1 (h2 (c := -1) (K' := 5) (L' := 6) (by decide +kernel)), ← Matrix.neg_mulVec]
    simp
  · rw [h1 (h2 (c := 1) (K' := 5) (L' := 7) (by decide +kernel))]
    simp
  · rw [h1 (h2 (c := -1) (K' := 5) (L' := 8) (by decide +kernel)), ← Matrix.neg_mulVec]
    simp

theorem sum_yF {M : Type*} [AddCommMonoid M] {f : Fin 9 → M}
    (hf : ∀ K : Fin 9, K.val < 5 → f K = 0) :
    ∑ K, f K = f 5 + f 6 + f 7 + f 8 := by
  rw [← sum_subset (subset_univ {5, 6, 7, 8}) fun K _ hK => hf K ?_]
  · rw [sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_singleton]
    simp only [add_assoc]
  · simp only [mem_insert, mem_singleton, not_or, Fin.ext_iff] at hK
    have := K.2
    omega

/-- **The moment maps**: `|½ ∑ M N, Γ_M Γ_N a ⊗ mom(y_M, y_N)|² = |μ_1|² + |μ_2|² + |μ_3|²` for
`a ∈ S_+`, `|a| = 1`. -/
theorem norm_sq_mom {a : EuclideanSpace ℝ (Fin 16)} (ha : a ∈ Splus)
    (ha1 : a.ofLp ⬝ᵥ a.ofLp = 1) (z : d4Bos k N) :
    ‖(vertex (fun p : Fin 9 × Fin 9 => (1 / 2 : ℝ) • (Gam p.1 * Gam p.2) *ᵥ a.ofLp)
      (WithLp.toLp 2 fun p : Fin 9 × Fin 9 => (d4Colour k N).mom (yF z p.1) (yF z p.2)) :
        Bos (Fin 16) (UAlg k))‖ ^ 2 = ∑ i, ‖muF z i‖ ^ 2 := by
  have h1 : (vertex (fun p : Fin 9 × Fin 9 => (1 / 2 : ℝ) • (Gam p.1 * Gam p.2) *ᵥ a.ofLp)
      (WithLp.toLp 2 fun p : Fin 9 × Fin 9 => (d4Colour k N).mom (yF z p.1) (yF z p.2)) :
        Bos (Fin 16) (UAlg k)) =
      vertex (fun i : Fin 3 => Gam 5 *ᵥ (Gam (![6, 7, 8] i) *ᵥ a.ofLp))
        (WithLp.toLp 2 (muF z)) := by
    obtain ⟨e1, e2, e3⟩ := Splus_relations ha
    have m0 (y : HypMat k N) : (d4Colour k N).mom 0 y = 0 := by
      rw [← zero_smul ℝ (0 : HypMat k N), ColourData.mom_smul_left, zero_smul]
    have m0' (y : HypMat k N) : (d4Colour k N).mom y 0 = 0 := by
      rw [← zero_smul ℝ (0 : HypMat k N), ColourData.mom_smul_right, zero_smul]
    have hs {K L : Fin 9} (h : L ≠ K) :
        (Gam K * Gam L) *ᵥ a.ofLp = -((Gam L * Gam K) *ᵥ a.ofLp) := by
      rw [isGamma_Gam.mul_comm_of_ne h.symm, Matrix.neg_mulVec]
    ext α : 1
    simp only [vertex_apply, Fintype.sum_prod_type, Fin.sum_univ_three]
    have hL (K : Fin 9) := sum_yF (f := fun L => ((1 / 2 : ℝ) • (Gam K * Gam L) *ᵥ a.ofLp) α •
      (d4Colour k N).mom (yF z K) (yF z L)) fun L hL => by rw [yF_eq_zero z hL, m0', smul_zero]
    rw [sum_yF fun K hK => by simp [yF_eq_zero z hK, m0], hL, hL, hL, hL]
    have s1 := (d4Colour k N).mom_swap (yF z 6) (yF z 5)
    have s2 := (d4Colour k N).mom_swap (yF z 7) (yF z 5)
    have s3 := (d4Colour k N).mom_swap (yF z 8) (yF z 5)
    have s4 := (d4Colour k N).mom_swap (yF z 7) (yF z 6)
    have s5 := (d4Colour k N).mom_swap (yF z 8) (yF z 6)
    have s6 := (d4Colour k N).mom_swap (yF z 8) (yF z 7)
    simp only [hs (K := 6) (L := 5) (by decide), hs (K := 7) (L := 5) (by decide),
      hs (K := 8) (L := 5) (by decide), hs (K := 7) (L := 6) (by decide),
      hs (K := 8) (L := 6) (by decide), hs (K := 8) (L := 7) (by decide), e1, e2, e3,
      ColourData.mom_self, s1, s2, s3, s4, s5, s6, Matrix.mulVec_mulVec, muF]
    simp only [Pi.smul_apply, Pi.neg_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    module
  rw [h1, norm_sq_vertex (fun _ => 1) (fun K L => ?_)]
  · simp
  · rw [mulVec_dot_mulVec, isGamma_Gam.symm, isGamma_Gam.mul_self, Matrix.one_mulVec,
      isGamma_Gam.dot_mulVec, ha1]
    fin_cases K <;> fin_cases L <;> simp

/-! ### The operators -/

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S]
  (θ : d4Fer k N →ₗ[ℝ] S →L[ℂ] S)

/-- **The supercharge** `D_a(h, m) = θ·(E_a p - h B_a(z) + m L_a z)` of the model. -/
noncomputable def d4D (h m : ℝ) (a : Fin 16 → ℝ) : FirstOrder ℂ (d4Bos k N) S S :=
  (d4 k N).D (d4Colour k N).tot θ Gam wt GamT h m a

/-- `J(F)`, formed with the compression of `F` to the fields of the model. This is the reading of
the paper for `F ∈ su(2)_L`: on the strings the compression of `F` is `0` for `F ⟂ J_L`. -/
noncomputable def d4J (F : Matrix (Fin 9) (Fin 9) ℝ) : (d4Bos k N → S) → d4Bos k N → S :=
  (d4 k N).J θ Gam F

/-- The generator of the gauge transformation with the parameter `T ∈ u(k)`. -/
noncomputable def d4gauge (T : UAlg k) : (d4Bos k N → S) → d4Bos k N → S :=
  (d4 k N).G (d4Colour k N).tot θ (WithLp.toLp 2 (T, 0))

/-- Gauge-invariant states, in the infinitesimal form. -/
def IsGaugeInvariant (φ : d4Bos k N → S) : Prop := ∀ T z, d4gauge θ T φ z = 0

/-- `H(h, 0) = ½ p² + h² U_4 + (i h/2) θᵗ(∑ K, Γ_K ⊗ ad z_K)θ` -/
noncomputable def d4H0 (h : ℝ) (φ : d4Bos k N → S) (z : d4Bos k N) : S :=
  -((1 / 2 : ℝ) • Δ φ z) + (h ^ 2 * d4U4 z) • φ z +
    (h * Complex.I / 2 : ℂ) • cliffordBilin θ (∑ K, (d4 k N).onFer
      (spin (Gam K) ∘L (d4Colour k N).tot.adAll ((d4 k N).bos z K))) (φ z)

/-- `H' = 3h ⟨x_5, μ_1⟩ - (i/2) θᵗ((3/2) T)θ`, the second term on the gauginos only. -/
noncomputable def d4H1 (h : ℝ) (φ : d4Bos k N → S) (z : d4Bos k N) : S :=
  (h * d4U3 z) • φ z -
    (3 / 4 * Complex.I : ℂ) • cliffordBilin θ ((d4 k N).onFer (spin (GamT * projPlus))) (φ z)

/-- **The Hamiltonian** `H(h, m) = H(h, 0) + m H' + ½ m² |s z|²`. -/
noncomputable def d4H (h m : ℝ) (φ : d4Bos k N → S) (z : d4Bos k N) : S :=
  d4H0 θ h φ z + m • d4H1 θ h φ z + (m ^ 2 / 2 * d4U2 z) • φ z

/-- `⟪[z_5, z_L], z_M⟫ = ⟪x_5, mom(y_L, y_M)⟫` for `L, M ≥ 6` (indices of the paper). -/
theorem inner_tot_br (z : d4Bos k N) {L M : Fin 9} (hL : 5 ≤ L.val) (hM : 5 ≤ M.val) :
    ⟪(d4Colour k N).tot.br ((d4 k N).bos z 4) ((d4 k N).bos z L), (d4 k N).bos z M⟫_ℝ =
      ⟪xF z 4, (d4Colour k N).mom (yF z L) (yF z M)⟫_ℝ := by
  have e1 : (((d4Colour k N).tot.br ((d4 k N).bos z 4) ((d4 k N).bos z L))).snd =
      (d4Colour k N).act (xF z 4) (yF z L) := by
    rw [ColourData.tot_snd]
    change (d4Colour k N).act (xF z 4) (yF z L) - (d4Colour k N).act (xF z L) (yF z 4) = _
    rw [xF_eq_zero z hL, map_zero, LinearMap.zero_apply, sub_zero]
  rw [ColourData.inner_mom, ← e1]
  change ⟪_, xF z M⟫_ℝ + ⟪_, yF z M⟫_ℝ = _
  rw [xF_eq_zero z hM, inner_zero_right, zero_add]

theorem GamT_mulVec_mem {a : EuclideanSpace ℝ (Fin 16)} (ha : a ∈ Splus) :
    WithLp.toLp 2 (GamT *ᵥ a.ofLp) ∈ Splus := by
  have h : projPlus * GamT = GamT * projPlus := by
    rw [GamT, ← mul_assoc, ← mul_assoc, projPlus_mul_Gam (by decide), mul_assoc (Gam 4),
      projPlus_mul_Gam' (by decide), mul_assoc, mul_assoc, sub_mul, mul_assoc (Gam 7),
      projPlus_mul_Gam' (by decide)]
    noncomm_ring
  rw [mem_Splus_iff, Matrix.mulVec_mulVec, h, ← Matrix.mulVec_mulVec, mem_Splus_iff.1 ha]

/-- `L_a z` is a fermion of the model. -/
theorem d4L_mem {a : EuclideanSpace ℝ (Fin 16)} (ha : a ∈ Splus) (z : d4Bos k N) :
    vertex (fun K => wt K • (Gam K * GamT) *ᵥ a.ofLp) ((d4 k N).bos z) ∈
      Set.range (d4 k N).fer := by
  have hG := d4_adapted (k := k) (N := N)
  have hb := d4_spinor (k := k) (N := N) (GamT_mulVec_mem ha)
  refine Grading.mem_range_fer.2 (Grading.vertex_mem (fun K hK => ?_) (fun K hK => ?_)
    (fun L _ => ?_) z.2)
  · rw [← Matrix.mulVec_mulVec, Matrix.mulVec_smul, hG.Pf_mulVec_mem hb hK]
  · rw [← Matrix.mulVec_mulVec, Matrix.mulVec_smul, hG.Pf_mulVec_notMem hb hK, smul_zero]
  · rw [← Matrix.mulVec_mulVec, Matrix.mulVec_smul, hG.Js_mulVec hb, smul_sum]
    refine sum_congr rfl fun M _ => ?_
    rw [← Matrix.mulVec_mulVec, smul_smul, smul_smul]
    congr 1
    change wt L * JL M L = JL M L * wt M
    fin_cases L <;> fin_cases M <;> simp [JL, wt]

/-- **The potential** `½ |V_a(z)|² = h² U_4 + h m U_3 + ½ m² U_2` for every unit vector
`a ∈ S_+`. -/
theorem norm_sq_d4V (h m : ℝ) {a : EuclideanSpace ℝ (Fin 16)} (ha : a ∈ Splus)
    (ha1 : a.ofLp ⬝ᵥ a.ofLp = 1) (z : d4Bos k N) :
    ‖(d4 k N).V (d4Colour k N).tot Gam wt GamT h m a.ofLp z‖ ^ 2 / 2 =
      h ^ 2 * d4U4 z + m * (h * d4U3 z) + m ^ 2 / 2 * d4U2 z := by
  set τ : Fin 9 → Fin 9 → Fin 9 → ℝ := fun K L M =>
    ⟪(d4Colour k N).tot.br ((d4 k N).bos z K) ((d4 k N).bos z L), (d4 k N).bos z M⟫_ℝ with hτ
  have t1 (K L M) : τ L K M = -τ K L M := (d4Colour k N).tot.inner_br_swap _ _ _
  have t2 (K L M) : τ K M L = -τ K L M := by
    rw [hτ]
    simp only
    rw [(d4Colour k N).tot.inner_br, real_inner_comm]
  have h2 := cubic_Splus ha ha1 t1 t2
  have h3 (L M : Fin 9) (hL : 5 ≤ L.val) (hM : 5 ≤ M.val) :
      τ 4 L M = ⟪xF z 4, (d4Colour k N).mom (yF z L) (yF z M)⟫_ℝ := inner_tot_br z hL hM
  have h4 := (d4 k N).norm_sq_V (d4Colour k N).tot isGamma_Gam GamT_transpose_mul ha1 h m
    ((d4_compatible ha).B_mem z) (d4L_mem ha z) h2
  have h5 := (d4Colour k N).norm_sq_quadF_tot isGamma_Gam a.ofLp ((d4 k N).bos z)
  have h6 := sum_norm_sq_tot z
  have h7 := norm_sq_mom ha ha1 z
  rw [h4, h5, ha1]
  simp only [xF, yF] at h6 h7
  rw [h6, h7, d4U4, d4U3, d4U2, h3 7 8 (by decide) (by decide), h3 5 6 (by decide) (by decide)]
  have h8 : muF z 0 = (d4Colour k N).mom (yF z 5) (yF z 6) - (d4Colour k N).mom (yF z 7) (yF z 8) :=
    rfl
  rw [h8, inner_sub_right]
  simp only [xF, yF]
  ring

/-- `l(z) = ∑ K, ⟨a, Γ_K a⟩ z_K` contains only the fields `x_K`, since `⟨a, Γ_M a⟩ = 0` for
`a ∈ S_+` and `M = 6, …, 9`. -/
theorem gaugePar_d4 {a : EuclideanSpace ℝ (Fin 16)} (ha : a ∈ Splus) (z : d4Bos k N) :
    gaugePar Gam a.ofLp ((d4 k N).bos z) =
      WithLp.toLp 2 (∑ K, (a.ofLp ⬝ᵥ Gam K *ᵥ a.ofLp) • xF z K, 0) := by
  refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)
  · change (gaugePar Gam a.ofLp ((d4 k N).bos z)).fst = _
    rw [gaugePar_apply, fst_sum]
    rfl
  · change (gaugePar Gam a.ofLp ((d4 k N).bos z)).snd = _
    rw [gaugePar_apply, snd_sum]
    refine sum_eq_zero fun K _ => ?_
    rcases lt_or_ge K.val 5 with hK | hK
    · change _ • yF z K = 0
      rw [yF_eq_zero z hK, smul_zero]
    · have h := (d4_adapted (k := k) (N := N)).dot_eq_zero (d4_spinor ha) (K := K)
        (by simpa [d4Grading] using hK)
      change (a.ofLp ⬝ᵥ Gam K *ᵥ a.ofLp) • yF z K = 0
      rw [h, zero_smul]

variable {θ}

/-- **The square of the supercharge** (formula (2.2) of the paper) on all functions of class `C²`:
`D_a(h, m)² = H(h, m) + m J(R(a)) + h G(∑ i, ⟨a, Γ_i a⟩ x_i)` for every unit vector `a ∈ S_+`, with
one Hamiltonian `H(h, m)` for all `a`. -/
theorem d4D_sq (hθ : IsCliffordRep θ) (h m : ℝ) {a : EuclideanSpace ℝ (Fin 16)} (ha : a ∈ Splus)
    (ha1 : ‖a‖ = 1) {φ : d4Bos k N → S} (hφ : ContDiff ℝ 2 φ) (z : d4Bos k N) :
    (d4D θ h m a).apply ((d4D θ h m a).apply φ) z = d4H θ h m φ z +
      m • d4J θ (rotOf Gam wt GamT a) φ z +
      h • d4gauge θ (∑ K, (a.ofLp ⬝ᵥ Gam K *ᵥ a.ofLp) • xF z K) φ z := by
  have ha' := dot_self_of_norm_eq_one ha1
  have h1 := (d4_compatible (k := k) (N := N) ha).D_apply_apply isGamma_Gam fierz_Gam hθ ha'
    (rotOf_transpose ha) (mass_Gam ha ha') (h := h) (m := m) hφ z
  rw [norm_sq_d4V h m ha ha' z, gaugePar_d4 ha z] at h1
  refine h1.trans ?_
  rw [d4H, d4H0, d4H1, d4gauge, d4J, FieldContent.onFer_sub, FieldContent.onFer_smul,
    FieldContent.onFer_smul, FieldContent.onFer_sum, spin_smul, FieldContent.onFer_smul]
  simp only [map_sub, map_smul, _root_.sub_apply, _root_.smul_apply]
  simp only [← Complex.coe_smul (E := S)]
  push_cast
  module

/-- **The square of the supercharge** (formula (2.2) of the paper) on gauge invariants:
`D_a(h, m)² = H(h, m) + m J(R(a))`. -/
theorem d4D_sq_of_isGaugeInvariant (hθ : IsCliffordRep θ) (h m : ℝ)
    {a : EuclideanSpace ℝ (Fin 16)} (ha : a ∈ Splus) (ha1 : ‖a‖ = 1) {φ : d4Bos k N → S}
    (hφ : ContDiff ℝ 2 φ) (hg : IsGaugeInvariant θ φ) (z : d4Bos k N) :
    (d4D θ h m a).apply ((d4D θ h m a).apply φ) z = d4H θ h m φ z +
      m • d4J θ (rotOf Gam wt GamT a) φ z := by
  rw [d4D_sq hθ h m ha ha1 hφ z, hg _ z, smul_zero, add_zero]

end model

end LeanD0D4
