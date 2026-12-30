/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Operators.SuperOscillator
import LeanD0D4.Fewer
import LeanD0D4.SpinColour

/-!
# The massive free model with three and five matrices (claim 8.2, last statement)

Context (true and complete): pure mathematics and mathematical physics, formal proofs in Lean 4 of
operator identities for matrix models. Nothing here concerns cryptography or security.

Paper: papers/no-bound-states, Section 3, **Lemma 3.1**, last statement: for the free model on a Cartan
subalgebra of dimension `r` every zero vector of `D_u(1, 1)` has the charge `S ≥ r`.

  * `VacModel`                  the identities between the matrices that the proof uses
  * `vacModel_three`, `vacModel_five`   they hold for `d = 3`, and for `d = 5` if `γ_3 u = ± u`
  * `free_charge_bound_three`   `d = 3`: `S + D_u² ≥ r` as forms, for a commutative Lie algebra
  * `free_charge_bound_five`    `d = 5`: `2 S + D_u² ≥ 2 r`
  * `free_charge_three`, `free_charge_five`   a zero vector with the charge `c` has `c ≥ r`
  * `exists_free_zero_three`, `exists_free_zero_five`   there is a zero vector with the charge `r`

The other statements of Lemma 3.1 are in `FewerChargeBound.lean`; they use the first two items.

## What is assumed

Nothing beyond the statements. A Cartan subalgebra is a commutative Lie algebra; the hypothesis is
`[x, y] = 0`. `θ` is a representation of the Clifford relations `{θ(v), θ(w)} = ⟨v, w⟩` by symmetric
operators on a complete complex space (`IsCliffordRep`); it exists for every number of fermions.

## Differences to the paper

* The paper lists the quanta of the oscillators and reads off the charge of the ground state. Here
  the sum of `S` and `D_u²` is bounded from below: in the sum there remain a harmonic oscillator and
  one bilinear of the fermions. The inequality of forms is stronger than the statement on zero
  vectors, and it is sharp.
* Zero vectors are smooth square-integrable functions. Every zero vector in the sense of
  distributions is smooth, because the operator is elliptic; this is not proved here.
* `D_u(h, 1)` for all real `h`: for a commutative Lie algebra it does not depend on `h`.
* The charge `S` is written for one `u`. For `d = 3`, `S = 2J' - N`, where `-2J'` is the rotation
  `R(u)` on bosons and fermions and `N = (i/2) θᵗ T θ`. For `d = 5` it is the generator of the
  rotation `δ E_12 - ε E_45` with `γ_3 u = δ u` and `γ_1 ⋯ γ_5 = - ε`.
-/

open Finset InnerProductSpace MeasureTheory Laplacian
open scoped Matrix ContDiff
open ContinuousLinearMap (adjoint)

namespace LeanD0D4

/-! ### The matrices -/

/-- The identities between the matrices of the models with three and five matrices that the proof of
Lemma 3.1 uses: `T = γ_1 γ_2 γ_3`, the masses `2` and `-1`, the unit vector `u`, the mass matrix
`M`, an imaginary unit `X` that commutes with the `γ_i` and has `X u = T u`, and the generator `W`
of a rotation by a right angle in the space of the indices `i > 3`. -/
structure VacModel {d N : ℕ} (γ : Fin d → Matrix (Fin N) (Fin N) ℝ) (s : Fin d → ℝ)
    (T X M : Matrix (Fin N) (Fin N) ℝ) (W : Matrix (Fin d) (Fin d) ℝ) (u : Fin N → ℝ) :
    Prop where
  three_le : 3 ≤ d
  gamma : IsGamma γ
  fierz : Fierz γ
  unit : u ⬝ᵥ u = 1
  rot_skew : (rotOf γ s T u)ᵀ = -rotOf γ s T u
  mass : ∑ K, s K • (γ K * T * Matrix.vecMulVec u u * γ K -
    γ K * Matrix.vecMulVec u u * Tᵀ * γ K) = spinRep γ (rotOf γ s T u) + M
  s_low : ∀ i, i.val < 3 → s i = 2
  s_high : ∀ i, 3 ≤ i.val → s i = -1
  T_skew : Tᵀ = -T
  T_mul_self : T * T = -1
  T_low : ∀ i, i.val < 3 → γ i * T = T * γ i
  T_high : ∀ i, 3 ≤ i.val → γ i * T = -(T * γ i)
  prod : ∀ c : Fin 3, γ (Fin.castLE three_le (c + 1)) * γ (Fin.castLE three_le (c + 2)) =
    T * γ (Fin.castLE three_le c)
  X_skew : Xᵀ = -X
  X_mul_self : X * X = -1
  X_comm : ∀ i, X * γ i = γ i * X
  X_T : X * T = T * X
  X_u : X *ᵥ u = T *ᵥ u
  W_skew : Wᵀ = -W
  W_mul_self : Wᵀ * W = Matrix.diagonal fun i => if i.val < 3 then 0 else 1

/-- `T` commutes with `γ_1, γ_2, γ_3`. -/
theorem IsGamma.triple_comm {κ σ : Type*} [DecidableEq κ] [Fintype σ] [DecidableEq σ]
    {γ : κ → Matrix σ σ ℝ} (hγ : IsGamma γ) {a b c : κ} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (∀ i, i = a ∨ i = b ∨ i = c → γ i * (γ a * γ b * γ c) = γ a * γ b * γ c * γ i) ∧
    (∀ i, i ≠ a → i ≠ b → i ≠ c → γ i * (γ a * γ b * γ c) = -(γ a * γ b * γ c * γ i)) ∧
    γ b * γ c = γ a * γ b * γ c * γ a ∧ γ c * γ a = γ a * γ b * γ c * γ b ∧
    γ a * γ b = γ a * γ b * γ c * γ c := by
  have h1 := hγ.mul_self
  have h2 (K L M : κ) (X : Matrix σ σ ℝ) (h : K ≠ L) : γ K * (γ L * X) = -(γ L * (γ K * X)) := by
    rw [← mul_assoc, hγ.mul_comm_of_ne h, neg_mul, mul_assoc]
  have h3 (K : κ) (X : Matrix σ σ ℝ) : γ K * (γ K * X) = X := by rw [← mul_assoc, h1, one_mul]
  refine ⟨fun i hi => ?_, fun i ha hb hc => ?_, ?_, ?_, ?_⟩
  all_goals simp only [mul_assoc]
  · rcases hi with rfl | rfl | rfl
    · rw [h3, hγ.mul_comm_of_ne hac.symm, mul_neg, h2 b i i _ hab.symm, neg_neg, h3]
    · rw [h2 i a a _ hab.symm, h3, hγ.mul_comm_of_ne hbc.symm, mul_neg, h3, mul_neg]
    · rw [h2 i a a _ hac.symm, h2 i b b _ hbc.symm, h1, mul_neg, neg_neg, mul_one]
  · rw [h2 i a a _ ha, h2 i b b _ hb, hγ.mul_comm_of_ne hc]
    simp only [mul_neg, neg_neg]
  · rw [hγ.mul_comm_of_ne hac.symm, mul_neg, h2 b a a _ hab.symm]
    simp only [neg_neg, h3]
  · rw [hγ.mul_comm_of_ne hbc.symm, mul_neg, h3, mul_neg, hγ.mul_comm_of_ne hac]
    exact (neg_neg _).symm
  · rw [h1, mul_one]

/-- The matrices have trace `0`, if there are at least two of them. -/
theorem IsGamma.trace_eq_zero {κ σ : Type*} [DecidableEq κ] [Fintype σ] [DecidableEq σ]
    {γ : κ → Matrix σ σ ℝ} (hγ : IsGamma γ) {K L : κ} (h : K ≠ L) : (γ K).trace = 0 := by
  have h3 : γ L * γ K * γ L = -γ K := by
    rw [hγ.mul_comm_of_ne h.symm, neg_mul, mul_assoc, hγ.mul_self, mul_one]
  have h4 := congrArg Matrix.trace h3
  rw [Matrix.trace_mul_comm, ← mul_assoc, hγ.mul_self, one_mul, Matrix.trace_neg] at h4
  linarith

/-- The generator of the rotation in the plane of two indices, on the spinors. -/
theorem IsGamma.spinRep_plane {κ σ : Type*} [Fintype κ] [DecidableEq κ] [Fintype σ]
    [DecidableEq σ] {γ : κ → Matrix σ σ ℝ} (hγ : IsGamma γ) {K L : κ} (h : K ≠ L) :
    spinRep γ (Matrix.single K L 1 - Matrix.single L K 1) = (1 / 2 : ℝ) • (γ K * γ L) := by
  have h1 (K L : κ) : ∑ i, ∑ j, (Matrix.single K L (1 : ℝ) : Matrix κ κ ℝ) i j • (γ i * γ j) =
      γ K * γ L := by
    rw [sum_eq_single K (fun i _ hi => sum_eq_zero fun j _ => ?_) (by simp),
      sum_eq_single L (fun j _ hj => ?_) (by simp)]
    · simp
    · simp [hj.symm]
    · simp [hi.symm]
  rw [spinRep]
  simp only [Matrix.sub_apply, sub_smul, sum_sub_distrib, h1]
  rw [hγ.mul_comm_of_ne h.symm]
  module

/-- What commutes with all `γ_i` commutes with the rotations of the spinors. -/
theorem IsGamma.comm_spinRep {κ σ : Type*} [Fintype κ] [DecidableEq κ] [Fintype σ] [DecidableEq σ]
    {γ : κ → Matrix σ σ ℝ} (_ : IsGamma γ) {A : Matrix σ σ ℝ} (h : ∀ i, A * γ i = γ i * A)
    (R : Matrix κ κ ℝ) : A * spinRep γ R = spinRep γ R * A := by
  simp only [spinRep, Matrix.mul_smul, Matrix.smul_mul, mul_sum, sum_mul]
  congr 1
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [← mul_assoc, h, mul_assoc, h, mul_assoc]

/-- The trace of `T S(R)` is `0` for three matrices. -/
theorem trace_T3_mul_spinRep {ε : ℝ} (hε : ε = 1 ∨ ε = -1) {R : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : Rᵀ = -R) : (T3 ε * spinRep (gam3 ε) R).trace = 0 := by
  have hγ := isGamma_gam3 hε
  have h0 : ∀ i j : Fin 3, i ≠ j → (T3 ε * (gam3 ε i * gam3 ε j)).trace = 0 := by
    obtain ⟨e, he, rfl⟩ := exists_sgnTab hε
    have hN := (table_gam3 e).size
    have hc : (PauliString.allBelow 2 fun e => PauliString.allBelow 3 fun i =>
      PauliString.allBelow 3 fun j => i == j || PauliString.tr 4 (PauliString.mul 2 4
        (tabT 2 4 (tab3 e)) (PauliString.mul 2 4 (tab3 e i) (tab3 e j))) == 0) = true := by
      decide +kernel
    intro i j hij
    have h1 := PauliString.allBelow_iff.1 (PauliString.allBelow_iff.1
      (PauliString.allBelow_iff.1 hc e he) i i.2) j j.2
    rw [Bool.or_eq_true, beq_iff_eq, beq_iff_eq] at h1
    rw [T3_eq_eval, (table_gam3 e).eq_eval, (table_gam3 e).eq_eval, ← PauliString.eval_mul hN,
      ← PauliString.eval_mul hN, PauliString.trace_eval hN,
      h1.resolve_left fun h => hij (Fin.ext h), Int.cast_zero]
  simp only [spinRep, Matrix.mul_smul, Matrix.trace_smul, mul_sum, Matrix.trace_sum]
  refine smul_eq_zero_of_right _ (sum_eq_zero fun i _ => sum_eq_zero fun j _ => ?_)
  rcases eq_or_ne i j with rfl | hij
  · have h7 := congrFun (congrFun hR i) i
    rw [Matrix.transpose_apply, Matrix.neg_apply] at h7
    rw [show R i i = 0 by linarith, zero_smul]
  · rw [h0 i j hij, smul_zero]

/-- The matrix of the charge for `d = 3` on the fermions. -/
theorem charge_matrix_three {ε : ℝ} (hε : ε = 1 ∨ ε = -1) {R : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : Rᵀ = -R) : (-spinRep (gam3 ε) R - T3 ε)ᵀ = -(-spinRep (gam3 ε) R - T3 ε) ∧
      T3 ε * (-spinRep (gam3 ε) R - T3 ε) = (-spinRep (gam3 ε) R - T3 ε) * T3 ε ∧
        (T3 ε * (-spinRep (gam3 ε) R - T3 ε)).trace = 4 := by
  have hγ := isGamma_gam3 hε
  have hT := hγ.comm_spinRep (A := T3 ε) (fun i => ((hγ.triple_comm (a := 0) (b := 1) (c := 2)
    (by decide) (by decide) (by decide)).1 i (by omega)).symm) R
  refine ⟨?_, by rw [mul_sub, sub_mul, mul_neg, neg_mul, hT], ?_⟩
  · rw [Matrix.transpose_sub, Matrix.transpose_neg, hγ.transpose_spinRep, hR, T3_transpose hε,
      spinRep_neg]
    abel
  · rw [mul_sub, mul_neg, T3_mul_self hε, Matrix.trace_sub, Matrix.trace_neg,
      trace_T3_mul_spinRep hε hR, Matrix.trace_neg, Matrix.trace_one, Fintype.card_fin]
    norm_num

/-- The identities for `d = 3`: `X = T`, `W = 0`, and the mass matrix is `3 T`. -/
theorem vacModel_three {ε : ℝ} (hε : ε = 1 ∨ ε = -1) {u : Fin 4 → ℝ} (hu : u ⬝ᵥ u = 1) :
    VacModel (gam3 ε) s3 (T3 ε) (T3 ε) ((3 : ℝ) • T3 ε) 0 u := by
  have hγ := isGamma_gam3 hε
  obtain ⟨h1, -, h3, h4, h5⟩ := hγ.triple_comm (a := 0) (b := 1) (c := 2) (by decide) (by decide)
    (by decide)
  have h6 (i : Fin 3) : gam3 ε i * T3 ε = T3 ε * gam3 ε i := h1 i (by omega)
  exact
    { three_le := le_rfl
      gamma := hγ
      fierz := fierz_gam3 hε
      unit := hu
      rot_skew := transpose_rotOf_gam3 hε u
      mass := mass_gam3 hε hu
      s_low := fun _ _ => rfl
      s_high := fun i hi => absurd i.2 (by omega)
      T_skew := T3_transpose hε
      T_mul_self := T3_mul_self hε
      T_low := fun i _ => h6 i
      T_high := fun i hi => absurd i.2 (by omega)
      prod := fun c => by
        fin_cases c
        · exact h3
        · exact h4
        · exact h5
      X_skew := T3_transpose hε
      X_mul_self := T3_mul_self hε
      X_comm := fun i => (h6 i).symm
      X_T := rfl
      X_u := rfl
      W_skew := by simp
      W_mul_self := by
        rw [Matrix.mul_zero, ← Matrix.diagonal_zero]
        congr 1
        exact funext fun i => (ite_eq_left i.2).symm }

/-! ### Five matrices: the eigenspaces of `γ_3` -/

section five

open PauliString

/-- The table of `1 + δ γ_3`. -/
private def tabQ (e e' : ℕ) : List (ℕ × ℤ) := add [(0, 1)] (smul (sgnTab e') (tab5 e 2))

private theorem eval_tabQ (e e' : ℕ) : eval 3 8 ℝ (tabQ e e') =
    1 + (sgnTab e' : ℝ) • gam5 (sgnTab e) 2 := by
  rw [tabQ, eval_add, eval_smul, ← one_eq_eval, show gam5 (sgnTab e) 2 = eval 3 8 ℝ (tab5 e 2) from
    (table_gam5 e).eq_eval 2]

/-- The entries of the matrix `R(u)`. -/
private def rotTab (e e' K M : ℕ) : ℤ :=
  bif K == 0 && M == 1 then -2 * sgnTab e' else bif K == 1 && M == 0 then 2 * sgnTab e' else
    bif K == 3 && M == 4 then sgnTab e else bif K == 4 && M == 3 then -sgnTab e else 0

variable {ε δ : ℝ} {u : Fin 8 → ℝ}

private theorem projection_five (hε : ε = 1 ∨ ε = -1) (hδ : δ = 1 ∨ δ = -1)
    (hu3 : gam5 ε 2 *ᵥ u = δ • u) : (1 + δ • gam5 ε 2)ᵀ = 1 + δ • gam5 ε 2 ∧
      (1 + δ • gam5 ε 2) * Matrix.vecMulVec u u * (1 + δ • gam5 ε 2) =
        (4 : ℝ) • Matrix.vecMulVec u u := by
  have h1 : (1 + δ • gam5 ε 2)ᵀ = 1 + δ • gam5 ε 2 := by
    rw [Matrix.transpose_add, Matrix.transpose_one, Matrix.transpose_smul, (isGamma_gam5 hε).symm]
  have h2 : (1 + δ • gam5 ε 2) *ᵥ u = (2 : ℝ) • u := by
    have h3 : δ * δ = 1 := by rcases hδ with rfl | rfl <;> norm_num
    rw [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, hu3, smul_smul, h3, one_smul,
      two_smul]
  refine ⟨h1, ?_⟩
  have h3 := vecMulVec_mulVec (1 + δ • gam5 ε 2) (1 + δ • gam5 ε 2) u u
  rw [h1, h2, Matrix.vecMulVec_smul, Matrix.smul_vecMulVec, smul_smul] at h3
  rw [← h3]
  norm_num

/-- The eigenspace of `γ_3` has the orthonormal basis `u`, `j_α u`. -/
private theorem sum_unit5_conj (hε : ε = 1 ∨ ε = -1) (hδ : δ = 1 ∨ δ = -1) (hu : u ⬝ᵥ u = 1)
    (hu3 : gam5 ε 2 *ᵥ u = δ • u) : (2 : ℝ) • Matrix.vecMulVec u u -
      (2 : ℝ) • ∑ α, unit5 α * Matrix.vecMulVec u u * unit5 α = 1 + δ • gam5 ε 2 := by
  obtain ⟨hQ, hP⟩ := projection_five hε hδ hu3
  obtain ⟨e, he, rfl⟩ := exists_sgnTab hε
  obtain ⟨e', he', rfl⟩ := exists_sgnTab hδ
  have hN := (table_gam5 e).size
  have hc : (allBelow 2 fun e => allBelow 2 fun e' => allBelow (8 * 8) fun p => (fun P =>
    (add (add (smul 2 P) (smul (-2) (sumUpTo 3 fun α => mul 3 8 (mul 3 8 (tabJ α) P) (tabJ α))))
      (smul (-tr 8 P) (tabQ e e'))).isEmpty) (mul 3 8 (mul 3 8 (tabQ e e') (Table.symmKey 3 8 p))
        (tabQ e e'))) = true := by decide +kernel
  have h := symm_induction (p := fun P => (2 : ℝ) • P - (2 : ℝ) • ∑ α, unit5 α * P * unit5 α =
    P.trace • (1 + (sgnTab e' : ℝ) • gam5 (sgnTab e) 2)) hN (fun A B hA hB => ?_)
    (fun c A hA => ?_) four_ne_zero (Matrix.transpose_vecMulVec u u) hP (fun k hk => ?_)
  · rw [h, Matrix.trace_vecMulVec, hu, one_smul]
  · have h := congrArg₂ (· + ·) hA hB
    simp only [mul_add, add_mul, sum_add_distrib, smul_add, Matrix.trace_add, add_smul] at h ⊢
    rw [← sub_eq_zero] at h ⊢
    rw [← h]
    abel
  · simp only [Matrix.mul_smul, Matrix.smul_mul, ← smul_sum, Matrix.trace_smul, smul_assoc, ← hA]
    module
  · have h := eval_eq_zero_of_isEmpty (n := 3) (N := 8) (R := ℝ)
      (allBelow_iff.1 (allBelow_iff.1 (allBelow_iff.1 hc e he) e' he') k hk)
    simp only [eval_add, eval_smul, eval_mul hN, Table.eval_sumUpTo_fin, eval_tabQ,
      ← unit5_eq_eval, Table.eval_symmKey, Int.cast_neg, ← trace_eval hN] at h
    rw [← sub_eq_zero, ← h]
    push_cast
    module

/-- `R(u) = -2 δ E_12 + ε E_45`, if `γ_3 u = δ u`. -/
theorem rotOf_five (hε : ε = 1 ∨ ε = -1) (hδ : δ = 1 ∨ δ = -1) (hu : u ⬝ᵥ u = 1)
    (hu3 : gam5 ε 2 *ᵥ u = δ • u) : rotOf (gam5 ε) s5 (T5 ε) u =
      -(2 * δ) • (Matrix.single 0 1 1 - Matrix.single 1 0 1) +
        ε • (Matrix.single 3 4 1 - Matrix.single 4 3 1) := by
  have hγ := isGamma_gam5 hε
  obtain ⟨hQ, hP⟩ := projection_five hε hδ hu3
  obtain ⟨e, he, rfl⟩ := exists_sgnTab hε
  obtain ⟨e', he', rfl⟩ := exists_sgnTab hδ
  have hN := (table_gam5 e).size
  have hc : (allBelow 2 fun e => allBelow 2 fun e' => allBelow (8 * 8) fun p => (fun P =>
    allBelow 5 fun K => allBelow 5 fun M => s5Tab M * tr 8 (mul 3 8 (mul 3 8 (tab5 e K) (tab5 e M))
      (mul 3 8 (tabT 3 8 (tab5 e)) P)) == tr 8 P * rotTab e e' K M) (mul 3 8 (mul 3 8 (tabQ e e')
        (Table.symmKey 3 8 p)) (tabQ e e'))) = true := by decide +kernel
  have h := symm_induction (p := fun P => ∀ K M : Fin 5, s5 M * (gam5 (sgnTab e) K *
    gam5 (sgnTab e) M * (T5 (sgnTab e) * P)).trace = P.trace * rotTab e e' K M) hN
    (fun A B hA hB K M => ?_) (fun c A hA K M => ?_) four_ne_zero (Matrix.transpose_vecMulVec u u)
    hP (fun k hk K M => ?_)
  · ext K M
    have h1 := h K M
    rw [Matrix.trace_vecMulVec, hu, one_mul, ← mul_assoc, Matrix.mul_vecMulVec,
      Matrix.trace_vecMulVec, dotProduct_comm] at h1
    rw [hγ.rotOf_apply, h1, rotTab]
    fin_cases K <;> fin_cases M <;> simp
  · rw [mul_add, mul_add, Matrix.trace_add, Matrix.trace_add, mul_add, hA, hB, add_mul]
  · rw [Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul,
      smul_eq_mul, mul_left_comm, hA, mul_assoc]
  · have h := eq_of_beq (allBelow_iff.1 (allBelow_iff.1 (allBelow_iff.1 (allBelow_iff.1
      (allBelow_iff.1 hc e he) e' he') k hk) K K.2) M M.2)
    have h1 := congrArg (Int.cast : ℤ → ℝ) h
    simpa only [Int.cast_mul, ← trace_eval hN, eval_mul hN, ← T5_eq_eval, eval_tabQ, ← s5_eq,
      Table.eval_symmKey, ← (table_gam5 e).eq_eval] using h1

private theorem transpose_unit5 (α : Fin 3) : (unit5 α)ᵀ = -unit5 α := (unit5_mul α α).1

private theorem unit5_T5 (hε : ε = 1 ∨ ε = -1) (α : Fin 3) :
    unit5 α * T5 ε = T5 ε * unit5 α := by
  rw [T5, ← mul_assoc, ← mul_assoc, unit5_comm hε, mul_assoc (gam5 ε 0), unit5_comm hε, mul_assoc,
    mul_assoc, unit5_comm hε]
  simp only [mul_assoc]

/-- `X_u u = T u`, if `γ_3 u = ± u`. -/
theorem Xmat_mulVec_self (hε : ε = 1 ∨ ε = -1) (hδ : δ = 1 ∨ δ = -1) (hu : u ⬝ᵥ u = 1)
    (hu3 : gam5 ε 2 *ᵥ u = δ • u) : Xmat ε u *ᵥ u = T5 ε *ᵥ u := by
  have hT3 : gam5 ε 2 * T5 ε = T5 ε * gam5 ε 2 := ((isGamma_gam5 hε).triple_comm (a := 0) (b := 1)
    (c := 2) (by decide) (by decide) (by decide)).1 2 (by decide)
  have h2 := congrArg (· *ᵥ (T5 ε *ᵥ u)) (sum_unit5_conj hε hδ hu hu3)
  have h3 (α : Fin 3) : unit5 α * Matrix.vecMulVec u u * unit5 α =
      Matrix.vecMulVec (unit5 α *ᵥ u) (-(unit5 α *ᵥ u)) := by
    rw [Matrix.vecMulVec_neg, vecMulVec_mulVec, transpose_unit5, mul_neg, neg_neg]
  have h4 : u ⬝ᵥ T5 ε *ᵥ u = 0 := dot_self_of_skew (T5_transpose hε) u
  have h5 (α : Fin 3) : -(unit5 α *ᵥ u) ⬝ᵥ T5 ε *ᵥ u = u ⬝ᵥ (T5 ε * unit5 α) *ᵥ u := by
    rw [neg_dotProduct, mulVec_dot_mulVec, transpose_unit5, neg_mul, Matrix.neg_mulVec,
      dotProduct_neg, neg_neg, unit5_T5 hε]
  have h6 : (1 + δ • gam5 ε 2) *ᵥ (T5 ε *ᵥ u) = (2 : ℝ) • T5 ε *ᵥ u := by
    have h7 : δ * δ = 1 := by rcases hδ with rfl | rfl <;> norm_num
    rw [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Matrix.mulVec_mulVec, hT3,
      ← Matrix.mulVec_mulVec, hu3, Matrix.mulVec_smul, smul_smul, h7, one_smul, two_smul]
  simp only [h3, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.sum_mulVec,
    Matrix.vecMulVec_mulVec, h4, h5, h6] at h2
  refine smul_right_injective _ (two_ne_zero' ℝ) (Eq.trans ?_ h2)
  simp [Xmat, Matrix.neg_mulVec, Matrix.sum_mulVec, Matrix.smul_mulVec]

/-- The square of a linear combination of anticommuting imaginary units is a number. -/
private theorem sum_smul_mul_self {A ι : Type*} [Ring A] [Algebra ℝ A] [Fintype ι] [DecidableEq ι]
    {j : ι → A} (hj : ∀ α β, j α * j β + j β * j α = if α = β then (-2 : ℝ) • (1 : A) else 0)
    (x : ι → ℝ) : (∑ α, x α • j α) * ∑ α, x α • j α = (∑ α, -(x α * x α)) • (1 : A) := by
  have h3 : (∑ α, x α • j α) * ∑ α, x α • j α = ∑ α, ∑ β, (x α * x β) • (j α * j β) := by
    simp only [sum_mul_sum, smul_mul_smul_comm]
  have h5 : (2 : ℝ) • ((∑ α, x α • j α) * ∑ α, x α • j α) = ∑ α, ∑ β, (x α * x β) •
      (j α * j β + j β * j α) := by
    simp only [smul_add, sum_add_distrib]
    rw [two_smul, h3]
    congr 1
    rw [sum_comm]
    exact sum_congr rfl fun α _ => sum_congr rfl fun β _ => by rw [mul_comm (x β)]
  refine (isUnit_iff_ne_zero.2 (two_ne_zero' ℝ)).smul_left_cancel.1 ?_
  simp only [hj, smul_ite, smul_zero, sum_ite_eq, mem_univ, ite_true] at h5
  rw [h5, sum_smul, smul_sum]
  refine sum_congr rfl fun α _ => ?_
  module

/-- `X_u² = -1`, if `γ_3 u = ± u`: the square is a number, and it is `-1` on `u`. -/
theorem Xmat_mul_self (hε : ε = 1 ∨ ε = -1) (hδ : δ = 1 ∨ δ = -1) (hu : u ⬝ᵥ u = 1)
    (hu3 : gam5 ε 2 *ᵥ u = δ • u) : Xmat ε u * Xmat ε u = -1 := by
  have h1 := Xmat_mulVec_self hε hδ hu hu3
  obtain ⟨c, hc⟩ : ∃ c : ℝ, Xmat ε u * Xmat ε u = c • 1 :=
    ⟨_, (neg_mul_neg _ _).trans (sum_smul_mul_self (fun α β => (unit5_mul α β).2) _)⟩
  have hXT : Xmat ε u * T5 ε = T5 ε * Xmat ε u := by
    simp only [Xmat, neg_mul, mul_neg, sum_mul, mul_sum, Matrix.smul_mul, Matrix.mul_smul,
      unit5_T5 hε]
  have h3 := congrArg (fun M => u ⬝ᵥ M *ᵥ u) hc
  simp only [← Matrix.mulVec_mulVec, h1] at h3
  rw [Matrix.mulVec_mulVec, hXT, ← Matrix.mulVec_mulVec, h1, Matrix.mulVec_mulVec, T5_mul_self hε,
    Matrix.neg_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_neg, dotProduct_smul, hu,
    smul_eq_mul, mul_one] at h3
  rw [hc, ← h3, neg_smul, one_smul]

/-- `T = γ_1 γ_2 γ_3 = ε γ_4 γ_5` -/
theorem T5_eq (hε : ε = 1 ∨ ε = -1) : T5 ε = ε • (gam5 ε 3 * gam5 ε 4) := by
  obtain ⟨e, he, rfl⟩ := exists_sgnTab hε
  have hN := (table_gam5 e).size
  have hc : (allBelow 2 fun e => (add (tabT 3 8 (tab5 e)) (smul (-sgnTab e)
    (mul 3 8 (tab5 e 3) (tab5 e 4)))).isEmpty) = true := by decide +kernel
  have h := eval_eq_zero_of_isEmpty (n := 3) (N := 8) (R := ℝ) (allBelow_iff.1 hc e he)
  rw [eval_add, eval_smul, eval_mul hN, ← T5_eq_eval, Int.cast_neg, neg_smul, add_neg_eq_zero] at h
  exact h.trans (by rw [(table_gam5 e).eq_eval, (table_gam5 e).eq_eval]; rfl)

/-- The identities for `d = 5` and `γ_3 u = ± u`: `X = X_u`, `W = - ε E_45`, and the mass matrix is
`(3/2) T + X_u`. -/
theorem vacModel_five (hε : ε = 1 ∨ ε = -1) (hδ : δ = 1 ∨ δ = -1) (hu : u ⬝ᵥ u = 1)
    (hu3 : gam5 ε 2 *ᵥ u = δ • u) :
    VacModel (gam5 ε) s5 (T5 ε) (Xmat ε u) ((3 / 2 : ℝ) • T5 ε + Xmat ε u)
      (-ε • (Matrix.single 3 4 1 - Matrix.single 4 3 1)) u := by
  have hγ := isGamma_gam5 hε
  obtain ⟨h1, h2, h3, h4, h5⟩ := hγ.triple_comm (a := 0) (b := 1) (c := 2) (by decide) (by decide)
    (by decide)
  have hX := Xmat_comm hε u
  exact
    { three_le := by norm_num
      gamma := hγ
      fierz := fierz_gam5 hε
      unit := hu
      rot_skew := transpose_rotOf_gam5 hε u
      mass := mass_gam5 hε hu
      s_low := fun i hi => by
        fin_cases i <;> first | rfl | exact absurd hi (by decide)
      s_high := fun i hi => by
        fin_cases i <;> first | rfl | exact absurd hi (by decide)
      T_skew := T5_transpose hε
      T_mul_self := T5_mul_self hε
      T_low := fun i hi => h1 i (by omega)
      T_high := fun i hi => h2 i (by omega) (by omega) (by omega)
      prod := fun c => by
        fin_cases c
        · exact h3
        · exact h4
        · exact h5
      X_skew := by
        simp only [Xmat, Matrix.transpose_neg, Matrix.transpose_sum, Matrix.transpose_smul,
          transpose_unit5, smul_neg, sum_neg_distrib]
      X_mul_self := Xmat_mul_self hε hδ hu hu3
      X_comm := hX
      X_T := by
        rw [T5, ← mul_assoc, ← mul_assoc, hX, mul_assoc (gam5 ε 0), hX, mul_assoc, mul_assoc, hX]
        simp only [mul_assoc]
      X_u := Xmat_mulVec_self hε hδ hu hu3
      W_skew := by
        rw [Matrix.transpose_smul, Matrix.transpose_sub, Matrix.transpose_single,
          Matrix.transpose_single, ← smul_neg, neg_sub]
      W_mul_self := by
        have h : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
        ext i j
        fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_five, h] }

end five

/-! ### The commutative Lie algebra -/

section free

variable {𝔤 : Type*} [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  {C : MetricLie 𝔤}

variable {d N : ℕ} {γ : Fin d → Matrix (Fin N) (Fin N) ℝ} {s : Fin d → ℝ}
  {T X M : Matrix (Fin N) (Fin N) ℝ} {W : Matrix (Fin d) (Fin d) ℝ} {u : Fin N → ℝ}

/-- The bilinear of the mass term. -/
theorem VacModel.vertex_comp_sub (H : VacModel γ s T X M W u) :
    (vertex (fun K => s K • (γ K * T) *ᵥ u) ∘L adjoint (vertex fun K => γ K *ᵥ u) -
      vertex (fun K => γ K *ᵥ u) ∘L adjoint (vertex fun K => s K • (γ K * T) *ᵥ u) :
        Bos (Fin N) 𝔤 →L[ℝ] Bos (Fin N) 𝔤) = spin (spinRep γ (rotOf γ s T u) + M) := by
  rw [vertex_comp_adjoint, vertex_comp_adjoint, ← spin_sub, ← H.mass, ← sum_sub_distrib]
  congr 1
  refine sum_congr rfl fun K _ => ?_
  rw [← Matrix.smul_mulVec, vecMulVec_mulVec, vecMulVec_mulVec, H.gamma.symm]
  simp only [Matrix.transpose_mul, Matrix.transpose_smul, H.gamma.symm, smul_sub,
    smul_mul_assoc, Matrix.mul_smul, mul_assoc]

/-- The norm of the mass term: `∑ i, s_i² |z_i|²`. -/
theorem VacModel.norm_sq_mass (H : VacModel γ s T X M W u) (z : Bos (Fin d) 𝔤) :
    ‖(vertex (fun K => s K • (γ K * T) *ᵥ u) z : Bos (Fin N) 𝔤)‖ ^ 2 =
      ∑ K, s K ^ 2 * ‖z K‖ ^ 2 := by
  refine norm_sq_vertex _ (fun K L => ?_) z
  have h : T *ᵥ u ⬝ᵥ T *ᵥ u = 1 := by
    rw [mulVec_dot_mulVec, H.T_skew, neg_mul, H.T_mul_self, neg_neg, Matrix.one_mulVec, H.unit]
  rw [smul_dotProduct, dotProduct_smul, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    H.gamma.dot_mulVec, h]
  split_ifs with h1
  · rw [h1, smul_eq_mul, smul_eq_mul, mul_one, sq]
  · simp

/-- `(T + X)ᵗ (T + X) = P²` with the symmetric matrix `P = 1 - T X ≥ 0`. -/
theorem VacModel.sum_units (H : VacModel γ s T X M W u) :
    (1 - T * X)ᵀ = 1 - T * X ∧ (1 - T * X) * (1 - T * X) = (2 : ℝ) • (1 - T * X) ∧
      (T + X)ᵀ * (T + X) = (1 - T * X)ᵀ * (1 - T * X) := by
  have h1 : (1 - T * X)ᵀ = 1 - T * X := by
    rw [Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_mul, H.T_skew, H.X_skew,
      neg_mul_neg, H.X_T]
  have h2 : T * X * (T * X) = 1 := by
    rw [mul_assoc, ← mul_assoc X, H.X_T, mul_assoc T X, H.X_mul_self, ← mul_assoc, mul_neg_one,
      H.T_mul_self, neg_neg]
  have h3 : (1 - T * X) * (1 - T * X) = (2 : ℝ) • (1 - T * X) := by
    rw [sub_mul, one_mul, mul_sub, mul_one, h2]
    module
  refine ⟨h1, h3, ?_⟩
  rw [h1, h3, Matrix.transpose_add, H.T_skew, H.X_skew, add_mul, mul_add, mul_add, neg_mul, neg_mul,
    neg_mul, neg_mul, H.T_mul_self, H.X_mul_self, H.X_T]
  module

theorem VacModel.norm_W_le (H : VacModel γ s T X M W u) (z : Bos (Fin d) 𝔤) :
    ‖(spin W z : Bos (Fin d) 𝔤)‖ ≤ ‖z‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [← real_inner_self_eq_norm_sq, ← ContinuousLinearMap.adjoint_inner_left, adjoint_spin,
    ← ContinuousLinearMap.comp_apply, spin_comp, H.W_mul_self, PiLp.inner_apply,
    PiLp.norm_sq_eq_of_L2]
  refine sum_le_sum fun i _ => ?_
  rw [spin_apply, sum_eq_single i (fun j _ hj => by rw [Matrix.diagonal_apply_ne _ hj.symm,
    zero_smul]) (by simp), Matrix.diagonal_apply_eq]
  split_ifs
  · simp
  · rw [one_smul, real_inner_self_eq_norm_sq]

/-- `W` vanishes on the first three components. -/
theorem VacModel.W_apply (H : VacModel γ s T X M W u) (i j : Fin d) (hj : j.val < 3) :
    W i j = 0 := by
  have h := congrFun (congrFun H.W_mul_self j) j
  rw [Matrix.diagonal_apply_eq, ite_eq_left hj, Matrix.mul_apply] at h
  have h1 := (sum_eq_zero_iff_of_nonneg fun k _ => mul_self_nonneg (W k j)).1 h i (mem_univ i)
  exact mul_self_eq_zero.1 h1

theorem sum_freq {d : ℕ} (h : 3 ≤ d) : ∑ i : Fin d, (if i.val < 3 then (2 : ℝ) else 1) = d + 3 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Fin.sum_univ_add, Fin.sum_univ_three]
  simp
  ring

/-- The potential for a commutative Lie algebra is the mass term. -/
theorem fewV_of_abelian (hC : ∀ x y, C.br x y = 0) (hγ : IsGamma γ) (h m : ℝ) (x : Bos (Fin d) 𝔤) :
    fewV C γ s T h m u x = m • vertex (fun K => s K • (γ K * T) *ᵥ u) x := by
  have h1 : C.quadF (fun K L => (1 / 2 : ℝ) • (γ K * γ L) *ᵥ u) x = 0 := by
    ext α
    simp [hC]
  rw [fewV_eq hγ, h1, smul_zero, neg_zero, zero_add]

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S] [CompleteSpace S]
  {θ : Bos (Fin N) 𝔤 →ₗ[ℝ] S →L[ℂ] S} [MeasurableSpace 𝔤] [BorelSpace 𝔤]

/-- The bound for the free model, for both numbers of matrices. -/
theorem VacModel.free_bound (H : VacModel γ s T X M W u) (hC : ∀ x y, C.br x y = 0)
    (hθ : IsCliffordRep θ) (h : ℝ) {φ : Bos (Fin d) 𝔤 → S} (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) :
    ((d + 3) * Module.finrank ℝ 𝔤 / 2 - (N - (T * X).trace) * Module.finrank ℝ 𝔤 / 4) *
        ∫ x, ‖φ x‖ ^ 2 ≤
      (∫ x, ⟪φ x, rotOp θ (spin (W - rotOf γ s T u))
        (spin (T + X - M - spinRep γ (rotOf γ s T u))) φ x⟫_ℂ).re +
          ∫ x, ‖(fewD C θ γ s T h 1 u).apply φ x‖ ^ 2 := by
  set E : Bos (Fin d) 𝔤 →L[ℝ] Bos (Fin N) 𝔤 := vertex fun K => γ K *ᵥ u
  set L : Bos (Fin d) 𝔤 →L[ℝ] Bos (Fin N) 𝔤 := vertex fun K => s K • (γ K * T) *ᵥ u
  have hV : fewV C γ s T h 1 u = L :=
    funext fun x => by rw [fewV_of_abelian hC H.gamma, one_smul]
  obtain ⟨hP1, hP2, hP3⟩ := H.sum_units
  have hE (z : Bos (Fin d) 𝔤) : ‖E z‖ = ‖z‖ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    rw [norm_sq_vertex (fun _ => 1) (fun K L => by rw [H.gamma.dot_mulVec, H.unit]),
      PiLp.norm_sq_eq_of_L2]
    simp
  have h1 := trace_sub_trace_mul_integral_norm_sq_le (μ := volume) hθ hE (V := L)
    (A := spin (W - rotOf γ s T u)) (B := spin (T + X - M - spinRep γ (rotOf γ s T u)))
    (Q := spin (Matrix.diagonal fun i : Fin d => if i.val < 3 then 2 else 1)) (K := spin W)
    (P := spin (1 - T * X)) (by rw [adjoint_spin, H.W_skew, spin_neg]) H.norm_W_le
    (fun z => ?_) (fun z => ?_) (by rw [adjoint_spin, hP1]) (fun v => ?_) (fun v => ?_) hφ hc
  · rw [fewD, hV]
    rw [trace_spin, trace_spin, Matrix.trace_diagonal, sum_freq H.three_le, Matrix.trace_sub,
      Matrix.trace_one, Fintype.card_fin] at h1
    exact h1
  · -- the frequencies
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (le_of_eq ?_)
    rw [H.norm_sq_mass, PiLp.norm_sq_eq_of_L2]
    refine sum_congr rfl fun i _ => ?_
    rw [spin_apply, sum_eq_single i (fun j _ hj => by rw [Matrix.diagonal_apply_ne _ hj.symm,
      zero_smul]) (by simp), Matrix.diagonal_apply_eq, norm_smul, mul_pow]
    split_ifs with hi
    · rw [H.s_low i hi]
      norm_num
    · rw [H.s_high i (not_lt.1 hi)]
      norm_num
  · -- the term of first order
    have h2 : W * Matrix.diagonal (fun i : Fin d => if i.val < 3 then (2 : ℝ) else 1) = W := by
      ext i j
      rw [Matrix.mul_diagonal]
      split_ifs with hj
      · rw [H.W_apply i j hj, zero_mul]
      · rw [mul_one]
    rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.comp_apply,
      FieldContent.adjoint_vertex_comp_lin, spin_comp, h2, ← _root_.add_apply, ← spin_add,
      add_sub_cancel]
  · -- the bound of the bilinear is not negative
    have h2 : ⟪(spin (1 - T * X) v : Bos (Fin N) 𝔤), v⟫_ℝ =
        1 / 2 * ‖(spin (1 - T * X) v : Bos (Fin N) 𝔤)‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← ContinuousLinearMap.adjoint_inner_left, adjoint_spin, hP1,
        ← ContinuousLinearMap.comp_apply, spin_comp, hP2, spin_smul, _root_.smul_apply,
        inner_smul_left, conj_trivial]
      ring
    rw [h2]
    positivity
  · -- the bilinear
    have h2 := congrArg (fun A : Bos (Fin N) 𝔤 →L[ℝ] Bos (Fin N) 𝔤 => A v)
      (H.vertex_comp_sub (𝔤 := 𝔤))
    have h3 : L (adjoint E v) - E (adjoint L v) +
        spin (T + X - M - spinRep γ (rotOf γ s T u)) v = spin (T + X) v := by
      rw [show L (adjoint E v) - E (adjoint L v) = spin (spinRep γ (rotOf γ s T u) + M) v from h2,
        ← _root_.add_apply, ← spin_add]
      congr 2
      abel
    rw [h3]
    refine le_of_eq (norm_eq_of_adjoint_comp_self ?_ v)
    rw [adjoint_spin, adjoint_spin, spin_comp, spin_comp, hP3]

/-- The trace of `T X` is `0` if there is a fourth matrix. -/
theorem VacModel.trace_eq_zero (H : VacModel γ s T X M W u) (h : 3 < d) : (T * X).trace = 0 := by
  have h1 := H.T_high ⟨3, h⟩ le_rfl
  set g := γ ⟨3, h⟩
  have h2 : g * g = 1 := H.gamma.mul_self _
  have h3 : g * (T * X) * g = -(T * X) := by
    rw [← mul_assoc, h1, neg_mul, neg_mul, mul_assoc T, ← H.X_comm, mul_assoc, mul_assoc X, h2,
      mul_one]
  have h4 := congrArg Matrix.trace h3
  rw [Matrix.trace_mul_comm, ← mul_assoc, h2, one_mul, Matrix.trace_neg] at h4
  linarith

/-- **Lemma 3.1, last statement, `d = 3`.** For a commutative Lie algebra of dimension `r` the
supercharge `D = D_u(h, 1)` and the charge `S = 2J' - N` satisfy `S + D² ≥ r`, as forms on smooth
functions with compact support. Here `-2J'` is the rotation `R(u)` on bosons and fermions, and
`N = (i/2) θᵗ T θ`. In particular a zero vector of `D` has `S ≥ r`. -/
theorem free_charge_bound_three {θ : Bos (Fin 4) 𝔤 →ₗ[ℝ] S →L[ℂ] S} (hC : ∀ x y, C.br x y = 0)
    (hθ : IsCliffordRep θ) {ε : ℝ} (hε : ε = 1 ∨ ε = -1) (h : ℝ) {u : Fin 4 → ℝ} (hu : u ⬝ᵥ u = 1)
    {φ : Bos (Fin 3) 𝔤 → S} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    Module.finrank ℝ 𝔤 * ∫ x, ‖φ x‖ ^ 2 ≤
      (∫ x, ⟪φ x, rotOp θ (spin (-rotOf (gam3 ε) s3 (T3 ε) u))
        (spin (-spinRep (gam3 ε) (rotOf (gam3 ε) s3 (T3 ε) u) - T3 ε)) φ x⟫_ℂ).re +
          ∫ x, ‖(fewD C θ (gam3 ε) s3 (T3 ε) h 1 u).apply φ x‖ ^ 2 := by
  have h1 := (vacModel_three hε hu).free_bound hC hθ h hφ hc
  have h2 : T3 ε + T3 ε - (3 : ℝ) • T3 ε - spinRep (gam3 ε) (rotOf (gam3 ε) s3 (T3 ε) u) =
      -spinRep (gam3 ε) (rotOf (gam3 ε) s3 (T3 ε) u) - T3 ε := by module
  rw [zero_sub, h2, T3_mul_self hε, Matrix.trace_neg, Matrix.trace_one, Fintype.card_fin] at h1
  refine le_trans (le_of_eq ?_) h1
  congr 1
  push_cast
  ring

/-- The rotation `δ E_12 - ε E_45`. It annihilates the spinor `u` with `γ_3 u = δ u`. -/
def vacRot (ε δ : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  δ • (Matrix.single 0 1 1 - Matrix.single 1 0 1) - ε • (Matrix.single 3 4 1 - Matrix.single 4 3 1)

theorem transpose_vacRot (ε δ : ℝ) : (vacRot ε δ)ᵀ = -vacRot ε δ := by
  simp only [vacRot, Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_single]
  module

/-- The matrix of the charge for `d = 5`, on the bosons and on the fermions. -/
theorem two_smul_vacRot {ε δ : ℝ} (hε : ε = 1 ∨ ε = -1) (hδ : δ = 1 ∨ δ = -1) {u : Fin 8 → ℝ}
    (hu : u ⬝ᵥ u = 1) (hu3 : gam5 ε 2 *ᵥ u = δ • u) :
    -ε • (Matrix.single 3 4 1 - Matrix.single 4 3 1) - rotOf (gam5 ε) s5 (T5 ε) u =
        (2 : ℝ) • vacRot ε δ ∧
      T5 ε + Xmat ε u - ((3 / 2 : ℝ) • T5 ε + Xmat ε u) -
        spinRep (gam5 ε) (rotOf (gam5 ε) s5 (T5 ε) u) =
          (2 : ℝ) • spinRep (gam5 ε) (vacRot ε δ) := by
  have h1 := rotOf_five hε hδ hu hu3
  have h2 : -ε • (Matrix.single 3 4 1 - Matrix.single 4 3 1) - rotOf (gam5 ε) s5 (T5 ε) u =
      (2 : ℝ) • vacRot ε δ := by
    rw [h1, vacRot]
    module
  refine ⟨h2, ?_⟩
  have h3 : spinRep (gam5 ε) (-ε • (Matrix.single 3 4 1 - Matrix.single 4 3 1)) =
      -(1 / 2 : ℝ) • T5 ε := by
    rw [spinRep_smul, (isGamma_gam5 hε).spinRep_plane (by decide), T5_eq hε]
    module
  rw [← spinRep_smul, ← h2, sub_eq_add_neg _ (rotOf _ _ _ _), spinRep_add, spinRep_neg, h3]
  module

/-- **Lemma 3.1, last statement, `d = 5`.** For a commutative Lie algebra of dimension `r`, and a
unit vector `u` with `γ_3 u = δ u`, the supercharge `D = D_u(h, 1)` and the generator `S` of the
rotation `δ E_12 - ε E_45` on bosons and fermions satisfy `2 S + D² ≥ 2 r`, as forms on smooth
functions with compact support. In particular a zero vector of `D` has `S ≥ r`. -/
theorem free_charge_bound_five {θ : Bos (Fin 8) 𝔤 →ₗ[ℝ] S →L[ℂ] S} (hC : ∀ x y, C.br x y = 0)
    (hθ : IsCliffordRep θ) {ε δ : ℝ} (hε : ε = 1 ∨ ε = -1) (hδ : δ = 1 ∨ δ = -1) (h : ℝ)
    {u : Fin 8 → ℝ} (hu : u ⬝ᵥ u = 1) (hu3 : gam5 ε 2 *ᵥ u = δ • u) {φ : Bos (Fin 5) 𝔤 → S}
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    2 * Module.finrank ℝ 𝔤 * ∫ x, ‖φ x‖ ^ 2 ≤
      2 * (∫ x, ⟪φ x, rotOp θ (spin (vacRot ε δ))
        (spin (spinRep (gam5 ε) (vacRot ε δ))) φ x⟫_ℂ).re +
          ∫ x, ‖(fewD C θ (gam5 ε) s5 (T5 ε) h 1 u).apply φ x‖ ^ 2 := by
  have H := vacModel_five hε hδ hu hu3
  have h1 := H.free_bound hC hθ h hφ hc
  obtain ⟨h2, h3⟩ := two_smul_vacRot hε hδ hu hu3
  rw [H.trace_eq_zero (by norm_num), h2, h3, spin_smul, spin_smul] at h1
  simp only [rotOp_smul_smul, ← Complex.coe_smul (2 : ℝ), inner_smul_right] at h1
  rw [integral_const_mul, Complex.re_ofReal_mul] at h1
  refine le_trans (le_of_eq ?_) h1
  congr 1
  push_cast
  ring

/-! ### Zero vectors of the free model -/

/-- **Lemma 3.1, last statement, `d = 3`, in the words of the paper**: a zero vector of the free
model with the charge `c` has `c ≥ r`. -/
theorem free_charge_three {θ : Bos (Fin 4) 𝔤 →ₗ[ℝ] S →L[ℂ] S} (hC : ∀ x y, C.br x y = 0)
    (hθ : IsCliffordRep θ) {ε : ℝ} (hε : ε = 1 ∨ ε = -1) (h : ℝ) {u : Fin 4 → ℝ} (hu : u ⬝ᵥ u = 1)
    {ψ : Bos (Fin 3) 𝔤 → S} (hψ : ContDiff ℝ ∞ ψ) (hL : MemLp ψ 2 volume) (h0 : ψ ≠ 0)
    (hD : ∀ x, (fewD C θ (gam3 ε) s3 (T3 ε) h 1 u).apply ψ x = 0) {c : ℝ}
    (hS : ∀ x, rotOp θ (spin (-rotOf (gam3 ε) s3 (T3 ε) u))
      (spin (-spinRep (gam3 ε) (rotOf (gam3 ε) s3 (T3 ε) u) - T3 ε)) ψ x = c • ψ x) :
    (Module.finrank ℝ 𝔤 : ℝ) ≤ c := by
  refine le_charge_of_superOp_eq_zero (k := 1) hθ ?_ (fun φ hφ hc => ?_) hψ hL h0 hD hS
  · rw [adjoint_spin, Matrix.transpose_neg, transpose_rotOf_gam3 hε, spin_neg]
  · rw [one_mul]
    exact free_charge_bound_three hC hθ hε h hu hφ hc

/-- **Lemma 3.1, last statement, `d = 5`, in the words of the paper.** -/
theorem free_charge_five {θ : Bos (Fin 8) 𝔤 →ₗ[ℝ] S →L[ℂ] S} (hC : ∀ x y, C.br x y = 0)
    (hθ : IsCliffordRep θ) {ε δ : ℝ} (hε : ε = 1 ∨ ε = -1) (hδ : δ = 1 ∨ δ = -1) (h : ℝ)
    {u : Fin 8 → ℝ} (hu : u ⬝ᵥ u = 1) (hu3 : gam5 ε 2 *ᵥ u = δ • u) {ψ : Bos (Fin 5) 𝔤 → S}
    (hψ : ContDiff ℝ ∞ ψ) (hL : MemLp ψ 2 volume) (h0 : ψ ≠ 0)
    (hD : ∀ x, (fewD C θ (gam5 ε) s5 (T5 ε) h 1 u).apply ψ x = 0) {c : ℝ}
    (hS : ∀ x, rotOp θ (spin (vacRot ε δ)) (spin (spinRep (gam5 ε) (vacRot ε δ))) ψ x = c • ψ x) :
    (Module.finrank ℝ 𝔤 : ℝ) ≤ c := by
  refine le_charge_of_superOp_eq_zero (k := 1 / 2) hθ ?_ (fun φ hφ hc => ?_) hψ hL h0 hD hS
  · rw [adjoint_spin, transpose_vacRot, spin_neg]
  · have h1 := free_charge_bound_five hC hθ hε hδ h hu hu3 hφ hc
    rw [fewD] at h1
    linarith

/-- The mass term is `T E Q` with the frequencies `Q = 2` for `i ≤ 3` and `Q = 1` for `i > 3`. -/
theorem VacModel.mass_eq (H : VacModel γ s T X M W u) :
    (vertex (fun K => s K • (γ K * T) *ᵥ u) : Bos (Fin d) 𝔤 →L[ℝ] Bos (Fin N) 𝔤) =
      spin T ∘L vertex (fun K => γ K *ᵥ u) ∘L
        spin (Matrix.diagonal fun i : Fin d => if i.val < 3 then 2 else 1) := by
  rw [vertex, vertex, spin_comp, spin_comp]
  congr 1
  ext α i
  rw [← Matrix.mul_assoc, Matrix.mul_diagonal]
  have h1 : (T * Matrix.of fun α K => (γ K *ᵥ u) α) α i = ((T * γ i) *ᵥ u) α := by
    rw [← Matrix.mulVec_mulVec]
    rfl
  rw [h1, Matrix.of_apply, Pi.smul_apply, smul_eq_mul]
  split_ifs with hi
  · rw [H.s_low i hi, H.T_low i hi, mul_comm]
  · rw [H.s_high i (not_lt.1 hi), H.T_high i (not_lt.1 hi), Matrix.neg_mulVec, Pi.neg_apply]
    ring

omit [CompleteSpace S] in
/-- **A zero vector of the free model**: a Gaussian function times the ground state of the fermions.
It is an eigenvector of the generators of all rotations `K` that commute with the frequencies. -/
theorem VacModel.exists_free_zero [Nontrivial S] (H : VacModel γ s T X M W u)
    (hC : ∀ x y, C.br x y = 0) (hθ : IsCliffordRep θ) (h : ℝ) : ∃ ψ : Bos (Fin d) 𝔤 → S,
      ContDiff ℝ ∞ ψ ∧ MemLp ψ 2 volume ∧ ψ ≠ 0 ∧ (∀ x, (fewD C θ γ s T h 1 u).apply ψ x = 0) ∧
      ∀ (K : Matrix (Fin d) (Fin d) ℝ) (B : Matrix (Fin N) (Fin N) ℝ), Kᵀ = -K →
        (∀ i j, i.val < 3 → 3 ≤ j.val → K i j = 0) → Bᵀ = -B → T * B = B * T → ∀ x,
          rotOp θ (spin K) (spin B) ψ x =
            ((T * B).trace * Module.finrank ℝ 𝔤 / 4) • ψ x := by
  have hJ : adjoint (spin (-T) : Bos (Fin N) 𝔤 →L[ℝ] Bos (Fin N) 𝔤) = -spin (-T) := by
    rw [adjoint_spin, Matrix.transpose_neg, H.T_skew, spin_neg]
  obtain ⟨η, hη0, hη⟩ := hθ.exists_vacuum hJ fun v => by
    rw [← ContinuousLinearMap.comp_apply, spin_comp, neg_mul_neg, H.T_mul_self, spin_neg, spin_one]
    rfl
  set Λ : Fin d → ℝ := fun i => if i.val < 3 then 2 else 1
  have hΛ0 (i) : 1 ≤ Λ i := by
    simp only [Λ]
    split_ifs <;> norm_num
  set A : Bos (Fin d) 𝔤 →L[ℝ] Bos (Fin d) 𝔤 := spin (Matrix.diagonal fun i => √(Λ i))
  have hAA : adjoint A ∘L A = spin (Matrix.diagonal Λ) := by
    rw [adjoint_spin, spin_comp, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
    congr 2
    exact funext fun i => Real.mul_self_sqrt (zero_le_one.trans (hΛ0 i))
  have hA (z : Bos (Fin d) 𝔤) : ‖z‖ ≤ ‖A z‖ := by
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    rw [← real_inner_self_eq_norm_sq (A z), ← ContinuousLinearMap.adjoint_inner_left,
      ← ContinuousLinearMap.comp_apply, hAA, PiLp.inner_apply, PiLp.norm_sq_eq_of_L2]
    refine sum_le_sum fun i _ => ?_
    rw [spin_apply, sum_eq_single i (fun j _ hj => by rw [Matrix.diagonal_apply_ne _ hj.symm,
      zero_smul]) (by simp), Matrix.diagonal_apply_eq, inner_smul_left, conj_trivial,
      real_inner_self_eq_norm_sq]
    exact le_mul_of_one_le_left (sq_nonneg _) (hΛ0 i)
  refine ⟨fun z => CliffordModel.gaussian (A z) • η, contDiff_gaussian_comp_smul A η,
    memLp_gaussian_comp_smul hA η, fun h0 => ?_, fun z => ?_, fun K B hK hK0 hB hTB z => ?_⟩
  · exact smul_ne_zero (CliffordModel.gaussian_pos _).ne' hη0 (congrFun h0 0)
  · refine superOp_gaussian_smul A (fun z => ?_) z
    rw [fewV_of_abelian hC H.gamma, one_smul, H.mass_eq,
      ← ContinuousLinearMap.comp_apply (adjoint A), hAA, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, hη (vertex (fun K => γ K *ᵥ u) _), spin_neg,
      _root_.neg_apply, map_neg, _root_.neg_apply,
      smul_neg, neg_neg, smul_smul, Complex.I_mul_I, neg_one_smul, neg_neg]
  · have h1 (z : Bos (Fin d) 𝔤) : ⟪A z, A (spin K z)⟫_ℝ = 0 := by
      have h2 : Matrix.diagonal Λ * K = K * Matrix.diagonal Λ := by
        ext i j
        rw [Matrix.diagonal_mul, Matrix.mul_diagonal, mul_comm]
        have h3 : K j i = -K i j := congrFun (congrFun hK i) j
        by_cases hi : i.val < 3 <;> by_cases hj : j.val < 3
        · simp [Λ, hi, hj]
        · rw [hK0 i j hi (not_lt.1 hj), zero_mul, zero_mul]
        · rw [hK0 j i hj (not_lt.1 hi), eq_comm, neg_eq_zero] at h3
          rw [h3, zero_mul, zero_mul]
        · simp [Λ, hi, hj]
      have h3 : adjoint (spin (Matrix.diagonal Λ * K) : Bos (Fin d) 𝔤 →L[ℝ] Bos (Fin d) 𝔤) =
          -spin (Matrix.diagonal Λ * K) := by
        rw [adjoint_spin, Matrix.transpose_mul, hK, Matrix.diagonal_transpose, neg_mul, ← h2,
          spin_neg]
      have h4 := ContinuousLinearMap.inner_apply_self_of_skew h3 z
      rwa [← spin_comp, ← hAA, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.adjoint_inner_right] at h4
    have h2 := hθ.cliffordBilin_vacuum hJ (A := spin B) (by rw [adjoint_spin, hB, spin_neg])
      (by rw [spin_comp, spin_comp, neg_mul, mul_neg, hTB]) hη
    rw [spin_comp, trace_spin, neg_mul, Matrix.trace_neg] at h2
    rw [rotOp_gaussian_smul h1, h2, smul_comm _ (CliffordModel.gaussian (A z))]
    congr 1
    rw [smul_neg, neg_neg, smul_smul, div_mul_eq_mul_div, Complex.I_mul_I, ← Complex.coe_smul,
      ← Complex.coe_smul, smul_smul]
    congr 1
    push_cast
    ring

end free

/-! ### Examples -/

/-- The unit vectors `u` with `γ_3 u = δ u` for `d = 5` exist. -/
theorem exists_vacVector {ε δ : ℝ} (hε : ε = 1 ∨ ε = -1) (hδ : δ = 1 ∨ δ = -1) :
    ∃ u : Fin 8 → ℝ, u ⬝ᵥ u = 1 ∧ gam5 ε 2 *ᵥ u = δ • u := by
  have hg := (isGamma_gam5 hε).mul_self 2
  have hδ2 : δ * δ = 1 := by rcases hδ with rfl | rfl <;> norm_num
  obtain ⟨v, hv⟩ : ∃ v : Fin 8 → ℝ, (1 + δ • gam5 ε 2) *ᵥ v ≠ 0 := by
    by_contra! h
    have h1 : (1 + δ • gam5 ε 2 : Matrix (Fin 8) (Fin 8) ℝ) = 0 :=
      Matrix.mulVec_injective (funext fun v => by rw [h, Matrix.zero_mulVec])
    have h2 := congrArg Matrix.trace h1
    rw [Matrix.trace_add, Matrix.trace_smul,
      (isGamma_gam5 hε).trace_eq_zero (K := 2) (L := 0) (by decide)] at h2
    norm_num at h2
  set w := (1 + δ • gam5 ε 2) *ᵥ v
  have hw : gam5 ε 2 *ᵥ w = δ • w := by
    rw [Matrix.mulVec_mulVec, ← Matrix.smul_mulVec, mul_add, mul_one, Matrix.mul_smul, hg, smul_add,
      smul_smul, hδ2, one_smul, add_comm]
  have hw0 : 0 < w ⬝ᵥ w := lt_of_le_of_ne (sum_nonneg fun i _ => mul_self_nonneg _)
    (Ne.symm (dotProduct_self_eq_zero.not.2 hv))
  refine ⟨(√(w ⬝ᵥ w))⁻¹ • w, ?_, by rw [Matrix.mulVec_smul, hw, smul_comm]⟩
  rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← mul_inv,
    Real.mul_self_sqrt hw0.le, inv_mul_cancel₀ hw0.ne']

/-- **The bound is attained for `d = 3`.** For every commutative Lie algebra and every
representation of the fermions the free model has a zero vector with the charge `r`. So the
hypotheses of `free_charge_three` are satisfied, with equality. -/
theorem exists_free_zero_three {𝔤 : Type*} [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤]
    [FiniteDimensional ℝ 𝔤] [MeasurableSpace 𝔤] [BorelSpace 𝔤] {C : MetricLie 𝔤} {S : Type*}
    [NormedAddCommGroup S] [InnerProductSpace ℂ S] [Nontrivial S]
    {θ : Bos (Fin 4) 𝔤 →ₗ[ℝ] S →L[ℂ] S} (hC : ∀ x y, C.br x y = 0) (hθ : IsCliffordRep θ) {ε : ℝ}
    (hε : ε = 1 ∨ ε = -1) (h : ℝ) {u : Fin 4 → ℝ} (hu : u ⬝ᵥ u = 1) :
    ∃ ψ : Bos (Fin 3) 𝔤 → S, ContDiff ℝ ∞ ψ ∧ MemLp ψ 2 volume ∧ ψ ≠ 0 ∧
      (∀ x, (fewD C θ (gam3 ε) s3 (T3 ε) h 1 u).apply ψ x = 0) ∧
      ∀ x, rotOp θ (spin (-rotOf (gam3 ε) s3 (T3 ε) u))
        (spin (-spinRep (gam3 ε) (rotOf (gam3 ε) s3 (T3 ε) u) - T3 ε)) ψ x =
          (Module.finrank ℝ 𝔤 : ℝ) • ψ x := by
  obtain ⟨ψ, h1, h2, h3, h4, h5⟩ := (vacModel_three hε hu).exists_free_zero hC hθ h
  refine ⟨ψ, h1, h2, h3, h4, fun x => ?_⟩
  have hR := transpose_rotOf_gam3 hε u
  generalize rotOf (gam3 ε) s3 (T3 ε) u = R at hR ⊢
  obtain ⟨h6, h7, h8⟩ := charge_matrix_three hε hR
  rw [h5 (-R) _ (by rw [Matrix.transpose_neg, hR]) (fun i j _ hj => absurd j.2 (by omega)) h6 h7 x,
    h8, mul_div_cancel_left₀ _ (four_ne_zero' ℝ)]

/-- **The bound is attained for `d = 5`.** -/
theorem exists_free_zero_five {𝔤 : Type*} [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤]
    [FiniteDimensional ℝ 𝔤] [MeasurableSpace 𝔤] [BorelSpace 𝔤] {C : MetricLie 𝔤} {S : Type*}
    [NormedAddCommGroup S] [InnerProductSpace ℂ S] [Nontrivial S]
    {θ : Bos (Fin 8) 𝔤 →ₗ[ℝ] S →L[ℂ] S} (hC : ∀ x y, C.br x y = 0) (hθ : IsCliffordRep θ)
    {ε δ : ℝ} (hε : ε = 1 ∨ ε = -1) (hδ : δ = 1 ∨ δ = -1) (h : ℝ) {u : Fin 8 → ℝ} (hu : u ⬝ᵥ u = 1)
    (hu3 : gam5 ε 2 *ᵥ u = δ • u) :
    ∃ ψ : Bos (Fin 5) 𝔤 → S, ContDiff ℝ ∞ ψ ∧ MemLp ψ 2 volume ∧ ψ ≠ 0 ∧
      (∀ x, (fewD C θ (gam5 ε) s5 (T5 ε) h 1 u).apply ψ x = 0) ∧
      ∀ x, rotOp θ (spin (vacRot ε δ)) (spin (spinRep (gam5 ε) (vacRot ε δ))) ψ x =
        (Module.finrank ℝ 𝔤 : ℝ) • ψ x := by
  have H := vacModel_five hε hδ hu hu3
  obtain ⟨ψ, h1, h2, h3, h4, h5⟩ := H.exists_free_zero hC hθ h
  refine ⟨ψ, h1, h2, h3, h4, fun x => ?_⟩
  have h6 : spinRep (gam5 ε) (vacRot ε δ) =
      (δ / 2) • (T5 ε * gam5 ε 2) - (1 / 2 : ℝ) • T5 ε := by
    have h7 : gam5 ε 0 * gam5 ε 1 = T5 ε * gam5 ε 2 := H.prod 2
    rw [vacRot, sub_eq_add_neg, spinRep_add, spinRep_neg, spinRep_smul, spinRep_smul,
      H.gamma.spinRep_plane (by decide), H.gamma.spinRep_plane (by decide), h7]
    have h8 : (1 / 2 : ℝ) • T5 ε = (1 / 2 : ℝ) • ε • (gam5 ε 3 * gam5 ε 4) := by rw [← T5_eq hε]
    rw [h8]
    module
  have h7 := H.T_low 2 (by decide)
  rw [h5 _ _ (transpose_vacRot ε δ) (fun i j hi hj => ?_)
    (by rw [H.gamma.transpose_spinRep, transpose_vacRot, spinRep_neg]) ?_, h6, mul_sub,
    Matrix.mul_smul, Matrix.mul_smul, ← mul_assoc, H.T_mul_self, neg_one_mul, Matrix.trace_sub,
    Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_neg, Matrix.trace_neg, Matrix.trace_one,
    H.gamma.trace_eq_zero (K := 2) (L := 0) (by decide), Fintype.card_fin]
  · congr 1
    simp
    ring
  · rw [h6, mul_sub, sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
      mul_assoc, h7]
  · fin_cases i <;> fin_cases j <;> simp [vacRot] at hi hj ⊢

/-- The hypotheses of the theorems are satisfied for every dimension `r`: there are a commutative
Lie algebra of dimension `r`, a representation of the fermions, and a zero vector. -/
example (r : ℕ) :
    let U := EuclideanSpace ℝ (Fin r)
    let S := EuclideanSpace ℂ (Finset (Fin (Module.finrank ℝ (Bos (Fin 4) U))))
    ∃ C : MetricLie U, (∀ x y, C.br x y = 0) ∧ ∃ θ : Bos (Fin 4) U →ₗ[ℝ] S →L[ℂ] S,
      IsCliffordRep θ ∧ ∃ ψ, ContDiff ℝ ∞ ψ ∧ MemLp ψ 2 volume ∧ ψ ≠ 0 ∧
        ∀ x, (fewD C θ (gam3 1) s3 (T3 1) 0 1 (Pi.single 0 1)).apply ψ x = 0 := by
  intro U S
  let C : MetricLie (EuclideanSpace ℝ (Fin r)) :=
    { br := 0, br_self := fun _ => rfl, inner_br := fun x y z => by simp
      jacobi := fun _ _ _ => by simp }
  have hC : ∀ x y, C.br x y = 0 := fun _ _ => rfl
  obtain ⟨θ, hθ⟩ := exists_isCliffordRep (Bos (Fin 4) (EuclideanSpace ℝ (Fin r)))
  obtain ⟨ψ, h1, h2, h3, h4, -⟩ := exists_free_zero_three hC hθ (.inl rfl) 0
    (u := Pi.single 0 1) (by simp)
  exact ⟨C, hC, θ, hθ, ψ, h1, h2, h3, h4⟩

end LeanD0D4
