/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import LeanD0D4.D4Rotations
import LeanD0D4.Invariants

/-!
# Anticommutators for two different spinors

Context (true and complete): pure mathematics and mathematical physics, formal proofs in Lean 4 of
operator identities for matrix models. Nothing here concerns cryptography or security.

Part (3) of Proposition 3.1 of the paper, for all `k` and `N`: for `a ⟂ b` in `S_+`

  `{D_b(h, 0), θ·E_a y} = 4 J(F_1) - 4 J(F_3) + ½ ∑ c, {D_c(h, 0), θ·∑ i, M_i c ⊗ x_i}`.

  * `Fone`, `Fthree`            the rotations `F_1`, `F_3`, by explicit formulas
  * `Aone`, `Atwo`, `Athree`    the parts of `A = b aᵗ - a bᵗ`
  * `decomposition`             they are the parts of `A` in the representations `(1, 3)`, `(5, 3)`,
                                `(10, 1)` of `so(5) ⊕ su(2)_R`
  * `Mthree`                    the matrices `M_i`
  * `prop_3_1_3`                part (3)
  * `prop_3_1_3_special`        the case `a = u`, `b = ũ`
  * `exists_isGaugeInvariant`   smooth gauge invariant functions with compact support exist

Both sides are linear in `P = a bᵗ`, so the identities are checked for 256 matrices `P`.

Paper: papers/one-bound-state, Proposition 3.1 (3).

## What is assumed

Nothing.

## Differences to the paper

  * The identity holds on all differentiable functions, not only on gauge invariant ones, and for
    all orthogonal `a, b ∈ S_+`, not only for unit vectors.
  * The parts of `A` are given by formulas: `(F_1)_MN = ¼ ⟨b, Γ_M Γ_N a⟩`,
    `(F_3)_ij = ½ ⟨b, Γ_i Γ_j a⟩`, `A_2 = A - A_1 - A_3`. By `decomposition` they are the parts in
    the paper: `F_1 ∈ su(2)_R`, `F_3 ∈ so(5)`, and `A_2` is orthogonal to both.
  * One family of matrices is fixed, with the sign `+` in (2.3); see `D4Rotations`.
-/

open Finset InnerProductSpace PauliString
open scoped Matrix ContDiff

namespace LeanD0D4

/-! ### The components of an antisymmetric matrix on `S_+` -/

/-- The components of `A = b aᵗ - a bᵗ` as rotations, as functions of `P = a bᵗ`:
`(F_1)_MN = ¼ tr(Γ_M Γ_N P)` for `M ≠ N ≥ 6`. -/
noncomputable def fOne (P : Matrix (Fin 16) (Fin 16) ℝ) : Matrix (Fin 9) (Fin 9) ℝ :=
  Matrix.of fun K M =>
    if 5 ≤ K.val ∧ 5 ≤ M.val ∧ K ≠ M then (1 / 4) * (Gam K * Gam M * P).trace else 0

/-- `(F_3)_ij = ½ tr(Γ_i Γ_j P)` for `i ≠ j ≤ 5`. -/
noncomputable def fThree (P : Matrix (Fin 16) (Fin 16) ℝ) : Matrix (Fin 9) (Fin 9) ℝ :=
  Matrix.of fun K M =>
    if K.val < 5 ∧ M.val < 5 ∧ K ≠ M then (1 / 2) * (Gam K * Gam M * P).trace else 0

/-- `M_i = -(4/5) Γ_i A_1 - (5/4) Γ_i A_2 - (3/4) A_2 Γ_i - Γ_i A_3 + A_3 Γ_i` -/
noncomputable def matM (A₁ A₂ A₃ : Matrix (Fin 16) (Fin 16) ℝ) (i : Fin 9) :
    Matrix (Fin 16) (Fin 16) ℝ :=
  (-(4 / 5) : ℝ) • (Gam i * A₁) - (5 / 4 : ℝ) • (Gam i * A₂) - (3 / 4 : ℝ) • (A₂ * Gam i) -
    Gam i * A₃ + A₃ * Gam i

/-- `A_2 = A - A_1 - A_3` for `A = Pᵗ - P`. -/
noncomputable def matTwoPart (P : Matrix (Fin 16) (Fin 16) ℝ) : Matrix (Fin 16) (Fin 16) ℝ :=
  Pᵀ - P - spinRep Gam (fOne P) * projPlus - spinRep Gam (fThree P) * projPlus

/-- The matrices `W_K` for the difference of the two sides of Proposition 3.1 (3), as functions of
`P = a bᵗ`. -/
noncomputable def matThree (P : Matrix (Fin 16) (Fin 16) ℝ) (K : Fin 9) :
    Matrix (Fin 16) (Fin 16) ℝ :=
  if 5 ≤ K.val then Gam K * P else (-(1 / 2) : ℝ) • (matM (spinRep Gam (fOne P) * projPlus)
    (matTwoPart P) (spinRep Gam (fThree P) * projPlus) K * projPlus)

/-- The projection to the indices `6, …, 9` of the paper. -/
def diagY : Matrix (Fin 9) (Fin 9) ℝ := Matrix.of fun K M => if K = M ∧ 5 ≤ K.val then 1 else 0

/-- The three identities of Proposition 3.1 (3), for every matrix `P` with `P_+ P P_+ = P`. For
`P = a bᵗ` with `a ⟂ b` the terms with the trace of `P` are `0`. -/
def PairIds (P : Matrix (Fin 16) (Fin 16) ℝ) : Prop :=
  Ids Gam (matThree P) ((4 : ℝ) • fOne P - (4 : ℝ) • fThree P + P.trace • diagY)
    (-(P.trace • (1 : Matrix (Fin 16) (Fin 16) ℝ))) 0

theorem fOne_add (P P' : Matrix (Fin 16) (Fin 16) ℝ) : fOne (P + P') = fOne P + fOne P' := by
  ext K M
  simp only [fOne, Matrix.of_apply, Matrix.add_apply, mul_add, Matrix.trace_add]
  split_ifs <;> simp

theorem fOne_smul (c : ℝ) (P : Matrix (Fin 16) (Fin 16) ℝ) : fOne (c • P) = c • fOne P := by
  ext K M
  simp only [fOne, Matrix.of_apply, Matrix.smul_apply, Matrix.mul_smul, Matrix.trace_smul,
    smul_eq_mul]
  split_ifs
  · ring
  · rw [mul_zero]

theorem fThree_add (P P' : Matrix (Fin 16) (Fin 16) ℝ) :
    fThree (P + P') = fThree P + fThree P' := by
  ext K M
  simp only [fThree, Matrix.of_apply, Matrix.add_apply, mul_add, Matrix.trace_add]
  split_ifs <;> simp

theorem fThree_smul (c : ℝ) (P : Matrix (Fin 16) (Fin 16) ℝ) : fThree (c • P) = c • fThree P := by
  ext K M
  simp only [fThree, Matrix.of_apply, Matrix.smul_apply, Matrix.mul_smul, Matrix.trace_smul,
    smul_eq_mul]
  split_ifs
  · ring
  · rw [mul_zero]

theorem matTwoPart_add (P P' : Matrix (Fin 16) (Fin 16) ℝ) :
    matTwoPart (P + P') = matTwoPart P + matTwoPart P' := by
  simp only [matTwoPart, fOne_add, fThree_add, spinRep_add, Matrix.transpose_add, add_mul]
  abel

theorem matTwoPart_smul (c : ℝ) (P : Matrix (Fin 16) (Fin 16) ℝ) :
    matTwoPart (c • P) = c • matTwoPart P := by
  simp only [matTwoPart, fOne_smul, fThree_smul, spinRep_smul, Matrix.transpose_smul,
    Matrix.smul_mul, smul_sub]

theorem matThree_add (P P' : Matrix (Fin 16) (Fin 16) ℝ) :
    matThree (P + P') = matThree P + matThree P' := by
  funext K
  rw [Pi.add_apply, matThree, matThree, matThree]
  split_ifs
  · rw [mul_add]
  · simp only [matM, matTwoPart_add, fOne_add, fThree_add, spinRep_add, add_mul, mul_add, sub_mul,
      Matrix.smul_mul, smul_add, smul_sub]
    abel

theorem matThree_smul (c : ℝ) (P : Matrix (Fin 16) (Fin 16) ℝ) :
    matThree (c • P) = c • matThree P := by
  funext K
  rw [Pi.smul_apply, matThree, matThree]
  split_ifs
  · rw [Matrix.mul_smul]
  · simp only [matM, matTwoPart_smul, fOne_smul, fThree_smul, spinRep_smul, add_mul, sub_mul,
      Matrix.smul_mul, Matrix.mul_smul, smul_add, smul_sub, smul_comm c]

theorem PairIds.add {P P' : Matrix (Fin 16) (Fin 16) ℝ} (h : PairIds P) (h' : PairIds P') :
    PairIds (P + P') := by
  have h1 := Ids.add h h'
  rw [PairIds, matThree_add, fOne_add, fThree_add, Matrix.trace_add]
  convert h1 using 1
  · module
  · module
  · simp

theorem PairIds.smul (c : ℝ) {P : Matrix (Fin 16) (Fin 16) ℝ} (h : PairIds P) :
    PairIds (c • P) := by
  have h1 := Ids.smul c h
  rw [PairIds, matThree_smul, fOne_smul, fThree_smul, Matrix.trace_smul]
  convert h1 using 1
  · rw [smul_eq_mul]
    module
  · rw [smul_eq_mul]
    module
  · simp

/-! ### The finite computation -/

/-- The numbers `16 (F_1)_KM` for the list `p` of `4 P`. -/
def rOne (p : List (ℕ × ℤ)) (K M : ℕ) : ℤ :=
  bif Nat.ble 5 K && (Nat.ble 5 M && !(K == M)) then
    tr 16 (mul 4 16 (mul 4 16 (tab9 K) (tab9 M)) p) else 0

/-- The numbers `16 (F_3)_KM` for the list `p` of `4 P`. -/
def rThree (p : List (ℕ × ℤ)) (K M : ℕ) : ℤ :=
  bif Nat.blt K 5 && (Nat.blt M 5 && !(K == M)) then
    2 * tr 16 (mul 4 16 (mul 4 16 (tab9 K) (tab9 M)) p) else 0

/-- The matrices `10240 W_K` for the lists of `4 P`, `128 A_1`, `128 A_2`, `128 A_3`. -/
def listThree (p a₁ a₂ a₃ : List (ℕ × ℤ)) (K : ℕ) : List (ℕ × ℤ) :=
  bif Nat.ble 5 K then smul 2560 (mul 4 16 (tab9 K) p) else
    smul (-1) (mul 4 16 (add (smul (-16) (mul 4 16 (tab9 K) a₁))
      (add (smul (-25) (mul 4 16 (tab9 K) a₂)) (add (smul (-15) (mul 4 16 a₂ (tab9 K)))
        (add (smul (-20) (mul 4 16 (tab9 K) a₃)) (smul 20 (mul 4 16 a₃ (tab9 K))))))) tabPlus)

/-- The list of `128 A_1` for the list `p` of `4 P`. -/
def listOne (p : List (ℕ × ℤ)) : List (ℕ × ℤ) :=
  mul 4 16 (Table.listS 4 16 9 tab9 (rOne p)) tabPlus

/-- The list of `128 A_3` for the list `p` of `4 P`. -/
def listTri (p : List (ℕ × ℤ)) : List (ℕ × ℤ) :=
  mul 4 16 (Table.listS 4 16 9 tab9 (rThree p)) tabPlus

/-- The list of `128 A_2` for the lists of `4 P`, `128 A_1`, `128 A_3`. -/
def listTwoPart (p a₁ a₃ : List (ℕ × ℤ)) : List (ℕ × ℤ) :=
  add (add (smul 32 (transp 4 16 p)) (smul (-32) p)) (add (smul (-1) a₁) (smul (-1) a₃))

/-- The computation for the orthogonality of `A_2` to the rotations. -/
def rotFreeCheck (a₂ : List (ℕ × ℤ)) : Bool :=
  allBelow 9 fun K => allBelow 9 fun M => K == M || Nat.blt K 5 != Nat.blt M 5 ||
    tr 16 (mul 4 16 (mul 4 16 (mul 4 16 (tab9 K) (tab9 M)) tabPlus) (transp 4 16 a₂)) == 0

/-- The computation for one matrix `P`. -/
def pairCheck (p : List (ℕ × ℤ)) : Bool :=
  forceList p fun p =>
  forceList (listOne p) fun a₁ =>
  forceList (listTri p) fun a₃ =>
  forceList (listTwoPart p a₁ a₃) fun a₂ =>
  rotFreeCheck a₂ && Table.idsCheck 4 16 9 tab9
    (fun K M => 2560 * (rOne p K M - rThree p K M +
      bif K == M && Nat.ble 5 K then tr 16 p else 0))
    (smul (-2560 * tr 16 p) [(0, 1)]) (fun _ _ _ => 0) (listThree p a₁ a₂ a₃)

theorem trace_list {P : Matrix (Fin 16) (Fin 16) ℝ} {p : List (ℕ × ℤ)}
    (hp : eval 4 16 ℝ p = (4 : ℝ) • P) (K M : Fin 9) :
    (tr 16 (mul 4 16 (mul 4 16 (tab9 K) (tab9 M)) p) : ℝ) = 4 * (Gam K * Gam M * P).trace := by
  rw [← trace_eval table_Gam.size, eval_mul table_Gam.size, eval_mul table_Gam.size, hp,
    ← Gam_eq_eval, ← Gam_eq_eval, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]

theorem rOne_eq {P : Matrix (Fin 16) (Fin 16) ℝ} {p : List (ℕ × ℤ)}
    (hp : eval 4 16 ℝ p = (4 : ℝ) • P) (K M : Fin 9) :
    (rOne p K M : ℝ) = ((16 : ℤ) : ℝ) * fOne P K M := by
  have h := trace_list hp K M
  rw [rOne, fOne, Matrix.of_apply]
  by_cases h1 : 5 ≤ K.val ∧ 5 ≤ M.val ∧ K ≠ M
  · have h2 : (Nat.ble 5 K && (Nat.ble 5 M && !(K.val == M.val))) = true := by
      simp [h1.1, h1.2.1, Fin.val_inj, h1.2.2]
    rw [h2, Bool.cond_true, h, ite_eq_left h1]
    push_cast
    ring
  · have h2 : (Nat.ble 5 K && (Nat.ble 5 M && !(K.val == M.val))) = false := by
      rw [Bool.eq_false_iff]
      intro h3
      simp only [Bool.and_eq_true, Nat.ble_eq, Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq,
        Fin.val_inj] at h3
      exact h1 h3
    rw [h2, Bool.cond_false, ite_eq_right h1, Int.cast_zero, mul_zero]

theorem rThree_eq {P : Matrix (Fin 16) (Fin 16) ℝ} {p : List (ℕ × ℤ)}
    (hp : eval 4 16 ℝ p = (4 : ℝ) • P) (K M : Fin 9) :
    (rThree p K M : ℝ) = ((16 : ℤ) : ℝ) * fThree P K M := by
  have h := trace_list hp K M
  rw [rThree, fThree, Matrix.of_apply]
  by_cases h1 : K.val < 5 ∧ M.val < 5 ∧ K ≠ M
  · have h2 : (Nat.blt K 5 && (Nat.blt M 5 && !(K.val == M.val))) = true := by
      simp [h1.1, h1.2.1, Fin.val_inj, h1.2.2]
    rw [h2, Bool.cond_true, Int.cast_mul, h, ite_eq_left h1]
    push_cast
    ring
  · have h2 : (Nat.blt K 5 && (Nat.blt M 5 && !(K.val == M.val))) = false := by
      rw [Bool.eq_false_iff]
      intro h3
      simp only [Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq,
        Fin.val_inj] at h3
      exact h1 h3
    rw [h2, Bool.cond_false, ite_eq_right h1, Int.cast_zero, mul_zero]

/-- The matrices `10240 W_K` from the lists. -/
theorem eval_listThree {P : Matrix (Fin 16) (Fin 16) ℝ} {p a₁ a₂ a₃ : List (ℕ × ℤ)}
    (hp : eval 4 16 ℝ p = (4 : ℝ) • P)
    (h1 : eval 4 16 ℝ a₁ = (128 : ℝ) • (spinRep Gam (fOne P) * projPlus))
    (h3 : eval 4 16 ℝ a₃ = (128 : ℝ) • (spinRep Gam (fThree P) * projPlus))
    (h2 : eval 4 16 ℝ a₂ = (128 : ℝ) • matTwoPart P) (K : Fin 9) :
    eval 4 16 ℝ (listThree p a₁ a₂ a₃ K) = ((10240 : ℤ) : ℝ) • matThree P K := by
  have hN := table_Gam.size
  rw [listThree, matThree]
  by_cases hK : 5 ≤ K.val
  · rw [Nat.ble_eq.mpr hK, Bool.cond_true, ite_eq_left hK, eval_smul, eval_mul hN, hp,
      ← Gam_eq_eval, Matrix.mul_smul]
    push_cast
    module
  · rw [Bool.eq_false_iff.2 (mt Nat.ble_eq.mp hK), Bool.cond_false, ite_eq_right hK, matM]
    simp only [eval_smul, eval_add, eval_mul hN, h1, h2, h3, ← Gam_eq_eval, ← two_projPlus]
    generalize matTwoPart P = A₂
    generalize spinRep Gam (fOne P) * projPlus = A₁
    generalize spinRep Gam (fThree P) * projPlus = A₃
    simp only [Matrix.mul_smul, Matrix.smul_mul, add_mul, sub_mul, smul_add, smul_sub]
    push_cast
    module

theorem eval_listOne {P : Matrix (Fin 16) (Fin 16) ℝ} {p : List (ℕ × ℤ)}
    (hp : eval 4 16 ℝ p = (4 : ℝ) • P) :
    eval 4 16 ℝ (listOne p) = (128 : ℝ) • (spinRep Gam (fOne P) * projPlus) := by
  rw [listOne, eval_mul table_Gam.size, Table.eval_listS table_Gam (rOne_eq hp), ← two_projPlus,
    Matrix.smul_mul, Matrix.mul_smul]
  push_cast
  module

theorem eval_listTri {P : Matrix (Fin 16) (Fin 16) ℝ} {p : List (ℕ × ℤ)}
    (hp : eval 4 16 ℝ p = (4 : ℝ) • P) :
    eval 4 16 ℝ (listTri p) = (128 : ℝ) • (spinRep Gam (fThree P) * projPlus) := by
  rw [listTri, eval_mul table_Gam.size, Table.eval_listS table_Gam (rThree_eq hp), ← two_projPlus,
    Matrix.smul_mul, Matrix.mul_smul]
  push_cast
  module

theorem eval_listTwoPart {P : Matrix (Fin 16) (Fin 16) ℝ} {p : List (ℕ × ℤ)}
    (hp : eval 4 16 ℝ p = (4 : ℝ) • P) :
    eval 4 16 ℝ (listTwoPart p (listOne p) (listTri p)) = (128 : ℝ) • matTwoPart P := by
  simp only [listTwoPart, eval_add, eval_smul, eval_transp, eval_listOne hp, eval_listTri hp, hp,
    Matrix.transpose_smul, matTwoPart]
  push_cast
  module

theorem pairIds_of_check {P : Matrix (Fin 16) (Fin 16) ℝ} {p : List (ℕ × ℤ)}
    (hp : eval 4 16 ℝ p = (4 : ℝ) • P) (hc : pairCheck p = true) : PairIds P := by
  have hN := table_Gam.size
  simp only [pairCheck, forceList_eq] at hc
  replace hc := (Bool.and_eq_true _ _ ▸ hc).2
  have ht : (tr 16 p : ℝ) = 4 * P.trace := by
    rw [← trace_eval hN, hp, Matrix.trace_smul, smul_eq_mul]
  refine Table.ids table_Gam isGamma_Gam (D := 10240) (by norm_num) (fun K => ?_) (fun K M => ?_)
    ?_ (by simp) hc
  · exact eval_listThree hp (eval_listOne hp) (eval_listTri hp) (eval_listTwoPart hp) K
  · have h4 : ((bif K.val == M.val && Nat.ble 5 K then tr 16 p else 0 : ℤ) : ℝ) =
        4 * P.trace * diagY K M := by
      rw [diagY, Matrix.of_apply]
      by_cases hK : K = M ∧ 5 ≤ K.val
      · rw [ite_eq_left hK, hK.1, beq_self_eq_true, Bool.true_and, ← hK.1, Nat.ble_eq.mpr hK.2,
          Bool.cond_true, ht, mul_one]
      · have h5 : (K.val == M.val && Nat.ble 5 K) = false := by
          rw [Bool.eq_false_iff]
          intro h5
          simp only [Bool.and_eq_true, Nat.ble_eq, beq_iff_eq, Fin.val_inj] at h5
          exact hK h5
        rw [ite_eq_right hK, h5, Bool.cond_false, Int.cast_zero, mul_zero]
    push_cast at h4 ⊢
    rw [h4, rOne_eq hp, rThree_eq hp]
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    push_cast
    ring
  · rw [eval_smul, ← one_eq_eval]
    push_cast
    rw [ht]
    module

/-- `A_2` is orthogonal to `S(F)` for all `F ∈ so(5) + so(4)`. -/
def OrthTwo (P : Matrix (Fin 16) (Fin 16) ℝ) : Prop :=
  ∀ K M : Fin 9, K ≠ M → (K.val < 5 ↔ M.val < 5) →
    (Gam K * Gam M * projPlus * (matTwoPart P)ᵀ).trace = 0

theorem orthTwo_of_check {P : Matrix (Fin 16) (Fin 16) ℝ} {p : List (ℕ × ℤ)}
    (hp : eval 4 16 ℝ p = (4 : ℝ) • P) (hc : pairCheck p = true) : OrthTwo P := by
  have hN := table_Gam.size
  simp only [pairCheck, forceList_eq] at hc
  replace hc := (Bool.and_eq_true _ _ ▸ hc).1
  intro K M hKM hb
  have h1 := allBelow_iff.1 (allBelow_iff.1 hc K K.2) M M.2
  have h2 : (K.val == M.val) = false := beq_false_of_ne (Fin.val_ne_of_ne hKM)
  have h3 : (Nat.blt K 5 != Nat.blt M 5) = false := by
    rw [bne_eq_false_iff_eq, Bool.eq_iff_iff, Nat.blt_eq, Nat.blt_eq]
    exact hb
  rw [h2, h3, Bool.false_or, Bool.false_or, beq_iff_eq] at h1
  have h4 := congrArg (Int.cast (R := ℝ)) h1
  rw [← trace_eval hN, eval_mul hN, eval_mul hN, eval_mul hN, eval_transp, eval_listTwoPart hp,
    ← Gam_eq_eval, ← Gam_eq_eval, ← two_projPlus] at h4
  simp only [Matrix.transpose_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul,
    smul_eq_mul, Int.cast_zero] at h4
  linarith

/-- The list of `4 (2 P_+) Σ_p (2 P_+)`. -/
def listString (p : ℕ) : List (ℕ × ℤ) :=
  smul 4 (mul 4 16 (mul 4 16 tabPlus [(p, 1)]) tabPlus)

theorem pairCheck_string : (allBelow 256 fun p => pairCheck (listString p)) = true := by
  decide +kernel

theorem eval_listString (p : ℕ) : eval 4 16 ℝ (listString p) =
    (4 : ℝ) • (((2 : ℝ) • projPlus) * key 4 16 ℝ p * ((2 : ℝ) • projPlus)) := by
  rw [listString, eval_smul, eval_mul table_Gam.size, eval_mul table_Gam.size, ← two_projPlus,
    ← key_eq_eval]
  norm_num

theorem four_projPlus {P : Matrix (Fin 16) (Fin 16) ℝ} (hP : projPlus * P * projPlus = P) :
    ((2 : ℝ) • projPlus) * P * ((2 : ℝ) • projPlus) = (4 : ℝ) • P := by
  rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, hP, smul_smul]
  norm_num

/-- The three identities of Proposition 3.1 (3). -/
theorem pairIds {P : Matrix (Fin 16) (Fin 16) ℝ} (hP : projPlus * P * projPlus = P) :
    PairIds P :=
  linear_induction (p := PairIds) table_Gam.size (fun _ _ => PairIds.add)
    (fun c _ => PairIds.smul c) (Q := (2 : ℝ) • projPlus) (c := 4) (by norm_num) (four_projPlus hP)
    fun p hp => pairIds_of_check (eval_listString p) (allBelow_iff.1 pairCheck_string p hp)

theorem orthTwo {P : Matrix (Fin 16) (Fin 16) ℝ} (hP : projPlus * P * projPlus = P) :
    OrthTwo P := by
  refine linear_induction (p := OrthTwo) table_Gam.size (fun A B hA hB K M h1 h2 => ?_)
    (fun c A hA K M h1 h2 => ?_) (Q := (2 : ℝ) • projPlus) (c := 4) (by norm_num) (four_projPlus hP)
    fun p hp => orthTwo_of_check (eval_listString p) (allBelow_iff.1 pairCheck_string p hp)
  · rw [matTwoPart_add, Matrix.transpose_add, mul_add, Matrix.trace_add, hA K M h1 h2,
      hB K M h1 h2, add_zero]
  · rw [matTwoPart_smul, Matrix.transpose_smul, Matrix.mul_smul, Matrix.trace_smul, hA K M h1 h2,
      smul_zero]

/-! ### Proposition 3.1 (3) -/

/-- The rotation `F_1` for the spinors `a`, `b`: `(F_1)_MN = ¼ ⟨b, Γ_M Γ_N a⟩` for `M ≠ N ≥ 6`. -/
noncomputable def Fone (a b : Fin 16 → ℝ) : Matrix (Fin 9) (Fin 9) ℝ := Matrix.of fun K M =>
  if 5 ≤ K.val ∧ 5 ≤ M.val ∧ K ≠ M then (1 / 4) * b ⬝ᵥ (Gam K * Gam M) *ᵥ a else 0

/-- The rotation `F_3` for the spinors `a`, `b`: `(F_3)_ij = ½ ⟨b, Γ_i Γ_j a⟩` for `i ≠ j ≤ 5`. -/
noncomputable def Fthree (a b : Fin 16 → ℝ) : Matrix (Fin 9) (Fin 9) ℝ := Matrix.of fun K M =>
  if K.val < 5 ∧ M.val < 5 ∧ K ≠ M then (1 / 2) * b ⬝ᵥ (Gam K * Gam M) *ᵥ a else 0

/-- `A_1 = S(F_1)` on `S_+`. -/
noncomputable def Aone (a b : Fin 16 → ℝ) : Matrix (Fin 16) (Fin 16) ℝ :=
  spinRep Gam (Fone a b) * projPlus

/-- `A_3 = S(F_3)` on `S_+`. -/
noncomputable def Athree (a b : Fin 16 → ℝ) : Matrix (Fin 16) (Fin 16) ℝ :=
  spinRep Gam (Fthree a b) * projPlus

/-- `A_2 = A - A_1 - A_3` for `A = b aᵗ - a bᵗ`. -/
noncomputable def Atwo (a b : Fin 16 → ℝ) : Matrix (Fin 16) (Fin 16) ℝ :=
  Matrix.vecMulVec b a - Matrix.vecMulVec a b - Aone a b - Athree a b

/-- `M_i = -(4/5) Γ_i A_1 - (5/4) Γ_i A_2 - (3/4) A_2 Γ_i - Γ_i A_3 + A_3 Γ_i` -/
noncomputable def Mthree (a b : Fin 16 → ℝ) (i : Fin 9) : Matrix (Fin 16) (Fin 16) ℝ :=
  matM (Aone a b) (Atwo a b) (Athree a b) i

theorem fOne_vecMulVec (a b : Fin 16 → ℝ) : fOne (Matrix.vecMulVec a b) = Fone a b := by
  ext K M
  rw [fOne, Fone, Matrix.of_apply, Matrix.of_apply, trace_mul_vecMulVec]

theorem fThree_vecMulVec (a b : Fin 16 → ℝ) : fThree (Matrix.vecMulVec a b) = Fthree a b := by
  ext K M
  rw [fThree, Fthree, Matrix.of_apply, Matrix.of_apply, trace_mul_vecMulVec]

theorem matThree_vecMulVec (a b : Fin 16 → ℝ) (K : Fin 9) :
    matThree (Matrix.vecMulVec a b) K = if 5 ≤ K.val then Gam K * Matrix.vecMulVec a b else
      (-(1 / 2) : ℝ) • (Mthree a b K * projPlus) := by
  rw [matThree, matTwoPart, fOne_vecMulVec, fThree_vecMulVec, Matrix.transpose_vecMulVec]
  rfl

theorem projPlus_vecMulVec {a b : EuclideanSpace ℝ (Fin 16)} (ha : a ∈ Splus) (hb : b ∈ Splus) :
    projPlus * Matrix.vecMulVec a.ofLp b.ofLp * projPlus = Matrix.vecMulVec a.ofLp b.ofLp := by
  rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, ← Matrix.mulVec_transpose, projPlus_transpose,
    mem_Splus_iff.1 ha, mem_Splus_iff.1 hb]

theorem dot_Gam_swap {K M : Fin 9} (h : K ≠ M) (a b : Fin 16 → ℝ) :
    b ⬝ᵥ (Gam M * Gam K) *ᵥ a = -(b ⬝ᵥ (Gam K * Gam M) *ᵥ a) := by
  rw [isGamma_Gam.mul_comm_of_ne h.symm, Matrix.neg_mulVec, dotProduct_neg]

/-- **The decomposition of `A = b aᵗ - a bᵗ`**: `A = A_1 + A_2 + A_3` with `A_1 = S(F_1)` for
`F_1 ∈ su(2)_R`, `A_3 = S(F_3)` for `F_3 ∈ so(5)`, and `A_2` orthogonal to `S(F)` for all
`F ∈ so(5) + so(4)`. So these are the parts of `A` in `(1, 3)`, `(10, 1)` and `(5, 3)`. -/
theorem decomposition {a b : EuclideanSpace ℝ (Fin 16)} (ha : a ∈ Splus) (hb : b ∈ Splus) :
    Matrix.vecMulVec b.ofLp a.ofLp - Matrix.vecMulVec a.ofLp b.ofLp =
        Aone a b + Atwo a b + Athree a b ∧
      IsSu2R (Fone a b) ∧ IsSo5 (Fthree a b) ∧ ∀ K M : Fin 9, K ≠ M → (K.val < 5 ↔ M.val < 5) →
        (Gam K * Gam M * projPlus * (Atwo a b)ᵀ).trace = 0 := by
  refine ⟨by rw [Atwo]; abel, ⟨?_, fun K M hK => ?_, ?_⟩, ⟨?_, fun K M hK => ?_⟩, ?_⟩
  · ext K M
    rw [Matrix.transpose_apply, Matrix.neg_apply, Fone, Matrix.of_apply, Matrix.of_apply]
    by_cases h : 5 ≤ K.val ∧ 5 ≤ M.val ∧ K ≠ M
    · rw [ite_eq_left h, ite_eq_left ⟨h.2.1, h.1, h.2.2.symm⟩, dot_Gam_swap h.2.2, mul_neg]
    · rw [ite_eq_right h, ite_eq_right fun h' => h ⟨h'.2.1, h'.1, h'.2.2.symm⟩, neg_zero]
  · exact ite_eq_right fun h => absurd h.1 (not_le.2 hK)
  · obtain ⟨e1, e2, e3⟩ := Splus_relations ha
    have h (K M : Fin 9) (hK : 5 ≤ K.val ∧ 5 ≤ M.val ∧ K ≠ M) :
        Fone a b K M = (1 / 4) * b.ofLp ⬝ᵥ (Gam K * Gam M) *ᵥ a.ofLp := ite_eq_left hK
    rw [h 5 6 (by decide), h 7 8 (by decide), h 5 7 (by decide), h 6 8 (by decide),
      h 5 8 (by decide), h 6 7 (by decide), e1, e2, e3]
    simp only [dotProduct_neg, mul_neg, neg_neg, and_self]
  · ext K M
    rw [Matrix.transpose_apply, Matrix.neg_apply, Fthree, Matrix.of_apply, Matrix.of_apply]
    by_cases h : K.val < 5 ∧ M.val < 5 ∧ K ≠ M
    · rw [ite_eq_left h, ite_eq_left ⟨h.2.1, h.1, h.2.2.symm⟩, dot_Gam_swap h.2.2, mul_neg]
    · rw [ite_eq_right h, ite_eq_right fun h' => h ⟨h'.2.1, h'.1, h'.2.2.symm⟩, neg_zero]
  · exact ite_eq_right fun h => absurd h.1 (not_lt.2 hK)
  · have h := orthTwo (projPlus_vecMulVec ha hb)
    rw [OrthTwo, matTwoPart, fOne_vecMulVec, fThree_vecMulVec, Matrix.transpose_vecMulVec] at h
    exact h

/-- The three identities for two orthogonal spinors of `S_+`. -/
theorem ids_pair {a b : EuclideanSpace ℝ (Fin 16)} (ha : a ∈ Splus) (hb : b ∈ Splus)
    (hab : ⟪a, b⟫_ℝ = 0) : Ids Gam (matThree (Matrix.vecMulVec a.ofLp b.ofLp))
      ((4 : ℝ) • Fone a b - (4 : ℝ) • Fthree a b) 0 0 := by
  have h1 : (Matrix.vecMulVec a.ofLp b.ofLp).trace = 0 := by
    rw [Matrix.trace_vecMulVec]
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm] at hab
    exact hab
  have h2 := pairIds (projPlus_vecMulVec ha hb)
  rw [PairIds, h1, fOne_vecMulVec, fThree_vecMulVec] at h2
  simpa using h2

section model

variable {k N : ℕ} {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S]
  {θ : d4Fer k N →ₗ[ℝ] S →L[ℂ] S}

theorem differentiable_d4mul (n : Fin 9 → Fin 16 → ℝ) {φ : d4Bos k N → S}
    (hφ : Differentiable ℝ φ) : Differentiable ℝ (d4mul θ n φ) := by
  let A : d4Bos k N →L[ℝ] S →L[ℝ] S :=
    (ContinuousLinearMap.restrictScalarsL ℂ S S ℝ ℝ) ∘L
      (LinearMap.toContinuousLinearMap θ) ∘L (d4 k N).lin n
  exact A.differentiable.clm_apply hφ

theorem d4mul_smul (c : ℝ) (n : Fin 9 → Fin 16 → ℝ) (φ : d4Bos k N → S) :
    d4mul θ (fun M => c • n M) φ = (c : ℂ) • d4mul θ n φ := by
  funext z
  have h1 : (d4 k N).lin (fun M => c • n M) z = c • (d4 k N).lin n z := by
    rw [FieldContent.lin_apply, FieldContent.lin_apply, ← map_smul]
    congr 1
    ext1 i
    simp [vertex_apply, smul_sum, smul_smul]
  rw [d4mul, h1, map_smul, _root_.smul_apply, Pi.smul_apply, Complex.coe_smul]
  rfl

theorem d4anti_smul (h c : ℝ) (a : Fin 16 → ℝ) (n : Fin 9 → Fin 16 → ℝ) {φ : d4Bos k N → S}
    (hφ : Differentiable ℝ φ) (z : d4Bos k N) :
    d4anti θ h a (fun M => c • n M) φ z = c • d4anti θ h a n φ z := by
  rw [d4anti, d4mul_smul, d4mul_smul, FirstOrder.apply_smul _ (differentiable_d4mul n hφ),
    Pi.smul_apply, Pi.smul_apply, ← smul_add, Complex.coe_smul]
  rfl

/-- **Proposition 3.1 (3)**: for `a, b ∈ S_+` with `a ⟂ b`,
`{D_b(h, 0), θ·E_a y} = 4 J(F_1) - 4 J(F_3) + ½ ∑ c, {D_c(h, 0), θ·n_c}` with
`n_c(x) = ∑ i, M_i c ⊗ x_i`. The identity holds on all differentiable functions. -/
theorem prop_3_1_3 (hθ : IsCliffordRep θ) (h : ℝ) {a b : EuclideanSpace ℝ (Fin 16)}
    (ha : a ∈ Splus) (hb : b ∈ Splus) (hab : ⟪a, b⟫_ℝ = 0) {ι : Type*} [Fintype ι]
    (e : OrthonormalBasis ι ℝ Splus) {φ : d4Bos k N → S} (hφ : Differentiable ℝ φ)
    (z : d4Bos k N) :
    d4anti θ h b (fun M => if 5 ≤ M.val then Gam M *ᵥ a.ofLp else 0) φ z =
      (4 : ℝ) • d4J θ (Fone a b) φ z - (4 : ℝ) • d4J θ (Fthree a b) φ z +
      (1 / 2 : ℝ) • ∑ r, d4anti θ h (e r).1
        (fun i => if i.val < 5 then Mthree a b i *ᵥ (e r).1.ofLp else 0) φ z := by
  have hR : ((4 : ℝ) • Fone a b - (4 : ℝ) • Fthree a b)ᵀ =
      -((4 : ℝ) • Fone a b - (4 : ℝ) • Fthree a b) := by
    have h1 := decomposition ha hb
    rw [Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_smul, h1.2.1.1, h1.2.2.1.1]
    module
  have h1 := d4_sum_anti (θ := θ) hθ h (ι := Option ι) (a := fun r => r.elim b fun r => (e r).1)
    (fun r => by
      cases r
      · exact hb
      · exact (e _).2)
    (c := fun r => r.elim (fun M => if 5 ≤ M.val then Gam M *ᵥ a.ofLp else 0) fun r i =>
      (-(1 / 2) : ℝ) • if i.val < 5 then Mthree a b i *ᵥ (e r).1.ofLp else 0)
    (W := matThree (Matrix.vecMulVec a.ofLp b.ofLp)) (fun K => ?_) hR (ids_pair ha hb hab) hφ z
  · rw [Fintype.sum_option] at h1
    simp only [Option.elim_none, Option.elim_some, d4anti_smul _ _ _ _ hφ, ← smul_sum] at h1
    have h2 : d4J θ ((4 : ℝ) • Fone a b - (4 : ℝ) • Fthree a b) φ z =
        (4 : ℝ) • d4J θ (Fone a b) φ z - (4 : ℝ) • d4J θ (Fthree a b) φ z := by
      rw [sub_eq_add_neg, ← neg_smul, d4J_add, d4J_smul, d4J_smul]
      module
    rw [h2] at h1
    have h3 : cliffordBilin θ ((d4 k N).onFer (spin 0)) = 0 := by
      simp [spin_zero, FieldContent.onFer, cliffordBilin]
    rw [h3] at h1
    simp only [Pi.zero_apply, zero_mul, sum_const_zero, mul_zero, zero_smul, sub_zero,
      _root_.zero_apply, smul_zero] at h1
    rw [← h1]
    module
  · rw [Fintype.sum_option, matThree_vecMulVec]
    simp only [Option.elim_none, Option.elim_some]
    by_cases hK : 5 ≤ K.val
    · simp [hK, Matrix.mul_vecMulVec, not_lt.2 hK]
    · simp only [hK, ite_false, Matrix.zero_vecMulVec, zero_add, not_le.1 hK, ite_true,
        Matrix.smul_vecMulVec, ← smul_sum]
      rw [sum_vecMulVec_mulVec]

/-- The products `Γ_K Γ_M` between the spinors `u = e_4` and `ũ = e_6`. -/
theorem bv_dot_Gam_mul (K M : Fin 9) : (bv 6).ofLp ⬝ᵥ (Gam K * Gam M) *ᵥ (bv 4).ofLp =
    ((erot 0 1 K M + erot 2 3 K M + erot 5 6 K M - erot 7 8 K M : ℤ) : ℝ) := by
  have hc : (allBelow 9 fun K => allBelow 9 fun M =>
      entry 4 16 6 4 (mul 4 16 (tab9 K) (tab9 M)) ==
        erot 0 1 K M + erot 2 3 K M + erot 5 6 K M - erot 7 8 K M) = true := by decide +kernel
  rw [bv_dot, Gam_eq_eval, Gam_eq_eval, ← eval_mul table_Gam.size, eval_apply,
    ← beq_iff_eq.1 (allBelow_iff.1 (allBelow_iff.1 hc K K.2) M M.2)]
  rfl

theorem Fone_bv : Fone (bv 4) (bv 6) = (1 / 2 : ℝ) • chS := by
  have h1 : ∀ K M : Fin 9, (if 5 ≤ K.val ∧ 5 ≤ M.val ∧ K ≠ M then
      erot 0 1 K M + erot 2 3 K M + erot 5 6 K M - erot 7 8 K M else 0) =
        erot 5 6 K M - erot 7 8 K M := by decide +kernel
  ext K M
  have h2 : chS K M = (1 / 2 : ℝ) * ((erot 5 6 K M - erot 7 8 K M : ℤ) : ℝ) := by
    rw [chS, Matrix.smul_apply, Matrix.sub_apply, Erot_apply, Erot_apply, Int.cast_sub]
    rfl
  rw [Fone, Matrix.of_apply, bv_dot_Gam_mul, Matrix.smul_apply, h2, ← h1 K M]
  split_ifs
  · rw [smul_eq_mul]
    ring
  · simp

theorem Fthree_bv : Fthree (bv 4) (bv 6) = chJp := by
  have h1 : ∀ K M : Fin 9, (if K.val < 5 ∧ M.val < 5 ∧ K ≠ M then
      erot 0 1 K M + erot 2 3 K M + erot 5 6 K M - erot 7 8 K M else 0) =
        erot 0 1 K M + erot 2 3 K M := by decide +kernel
  ext K M
  have h2 : chJp K M = (1 / 2 : ℝ) * ((erot 0 1 K M + erot 2 3 K M : ℤ) : ℝ) := by
    rw [chJp, Matrix.smul_apply, Matrix.add_apply, Erot_apply, Erot_apply, Int.cast_add]
    rfl
  rw [← h1 K M] at h2
  rw [Fthree, Matrix.of_apply, bv_dot_Gam_mul, h2]
  split_ifs
  · rfl
  · simp

/-- **The sentence "In particular" of Proposition 3.1 (3)**: for `a = u`, `b = ũ` the rotation is
`4 F_1 - 4 F_3 = 2 (S - 2 J_+) = 2 R(u)`. For the matrices chosen here the common sign in (2.3) is
`+`. -/
theorem prop_3_1_3_special (hθ : IsCliffordRep θ) (h : ℝ) {ι : Type*} [Fintype ι]
    (e : OrthonormalBasis ι ℝ Splus) {φ : d4Bos k N → S} (hφ : Differentiable ℝ φ)
    (z : d4Bos k N) :
    d4anti θ h (bv 6) (fun M => if 5 ≤ M.val then Gam M *ᵥ (bv 4).ofLp else 0) φ z =
      (2 : ℝ) • d4J θ (chS - (2 : ℝ) • chJp) φ z + (1 / 2 : ℝ) • ∑ r, d4anti θ h (e r).1
        (fun i => if i.val < 5 then Mthree (bv 4) (bv 6) i *ᵥ (e r).1.ofLp else 0) φ z := by
  rw [prop_3_1_3 hθ h (bv_mem_Splus (by decide)) (bv_mem_Splus (by decide))
      (inner_bv (by decide)) e hφ z,
    Fone_bv, Fthree_bv, sub_eq_add_neg chS, ← neg_smul, d4J_add, d4J_smul, d4J_smul]
  module

/-! ### Examples for the hypotheses -/

/-- **Smooth gauge invariant functions with compact support exist** for all `k` and `N`. -/
theorem exists_isGaugeInvariant [Nontrivial S] (hθ : IsCliffordRep θ) : ∃ φ : d4Bos k N → S,
    ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ φ ≠ 0 ∧ IsGaugeInvariant θ φ := by
  have hP (K : Fin 9) (hK : K.val < 5) : projPlus * (Gam 0 * Gam K) = Gam 0 * Gam K * projPlus := by
    rw [← mul_assoc, projPlus_mul_Gam (by decide), mul_assoc, projPlus_mul_Gam hK, mul_assoc]
  have hJ (K : Fin 9) (hK : K.val < 5) :
      spinRep Gam JL * (Gam 0 * Gam K) = Gam 0 * Gam K * spinRep Gam JL := by
    have h1 (L : Fin 9) (hL : L.val < 5) : spinRep Gam JL * Gam L = Gam L * spinRep Gam JL := by
      have h2 := (d4_adapted (k := k) (N := N)).Js_comm L
      have h3 (M : Fin 9) : (d4Grading k N).J M L = 0 :=
        (d4_adapted (k := k) (N := N)).J_eq_zero L (by simpa [d4Grading] using hL) M
      simp only [h3, zero_smul, sum_const_zero, add_zero] at h2
      exact h2
    rw [← mul_assoc, h1 0 (by decide), mul_assoc, h1 K hK, mul_assoc]
  have hsq (K : Fin 9) (hK : K ≠ 0) : Gam 0 * Gam K * (Gam 0 * Gam K) = -1 := by
    rw [mul_assoc, ← mul_assoc (Gam K), isGamma_Gam.mul_comm_of_ne hK, neg_mul, mul_neg, mul_assoc,
      isGamma_Gam.mul_self, mul_one, isGamma_Gam.mul_self]
  have h01 : (Gam 1 * Gam 0 : Matrix (Fin 16) (Fin 16) ℝ) = -(Gam 0 * Gam 1) :=
    isGamma_Gam.mul_comm_of_ne (by decide)
  have h02 : (Gam 2 * Gam 0 : Matrix (Fin 16) (Fin 16) ℝ) = -(Gam 0 * Gam 2) :=
    isGamma_Gam.mul_comm_of_ne (by decide)
  have h12 : (Gam 2 * Gam 1 : Matrix (Fin 16) (Fin 16) ℝ) = -(Gam 1 * Gam 2) :=
    isGamma_Gam.mul_comm_of_ne (by decide)
  have hprod (A B : Matrix (Fin 16) (Fin 16) ℝ) (hA : A * Gam 0 = -(Gam 0 * A)) :
      Gam 0 * A * (Gam 0 * B) = -(A * B) := by
    rw [mul_assoc, ← mul_assoc A, hA, neg_mul, mul_neg, mul_assoc, ← mul_assoc, ← mul_assoc,
      isGamma_Gam.mul_self, one_mul]
  exact d4_adapted.exists_invariant hθ (M₁ := Gam 0 * Gam 1) (M₂ := Gam 0 * Gam 2)
    (by rw [Matrix.transpose_mul, isGamma_Gam.symm, isGamma_Gam.symm, h01])
    (hsq 1 (by decide)) (hsq 2 (by decide))
    (by rw [hprod _ _ h02, hprod _ _ h01, h12])
    (hP 1 (by decide)) (hP 2 (by decide)) (hJ 1 (by decide)) (hJ 2 (by decide))

end model

/-- The dimension of `S_+` is `8`. -/
theorem finrank_Splus : Module.finrank ℝ Splus = 8 := by
  have h1 := congrArg Matrix.trace (sum_vecMulVec_Splus (stdOrthonormalBasis ℝ Splus))
  have h2 (r) : ((stdOrthonormalBasis ℝ Splus r).1.ofLp ⬝ᵥ
      (stdOrthonormalBasis ℝ Splus r).1.ofLp) = 1 :=
    dot_self_of_norm_eq_one ((stdOrthonormalBasis ℝ Splus).orthonormal.1 r)
  have h3 : ((2 : ℝ) • projPlus).trace = 16 := by
    rw [two_projPlus, trace_eval table_Gam.size, show tr 16 tabPlus = 16 by decide +kernel]
    norm_num
  rw [Matrix.trace_smul, smul_eq_mul] at h3
  simp only [Matrix.trace_sum, Matrix.trace_vecMulVec, h2, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one] at h1
  have h4 : (Module.finrank ℝ Splus : ℝ) = 8 := by linarith
  exact_mod_cast h4

/-- The hypotheses of the theorems on this model hold in examples: a representation of the Clifford
relations and gauge invariant functions exist for all `k` and `N`, there is an orthonormal basis of
`S_+` with eight elements, and the vectors `u`, `ũ` in `S_+` are orthogonal unit vectors. -/
example (k N : ℕ) :
    let S := EuclideanSpace ℂ (Finset (Fin (Module.finrank ℝ (d4Fer k N))))
    (∃ θ : d4Fer k N →ₗ[ℝ] S →L[ℂ] S, IsCliffordRep θ ∧ ∃ φ : d4Bos k N → S,
      ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ φ ≠ 0 ∧ IsGaugeInvariant θ φ) ∧
    Nonempty (OrthonormalBasis (Fin 8) ℝ Splus) ∧
      bv 4 ∈ Splus ∧ bv 6 ∈ Splus ∧ ‖bv 4‖ = 1 ∧ ‖bv 6‖ = 1 ∧ ⟪bv 4, bv 6⟫_ℝ = 0 := by
  intro S
  obtain ⟨θ, hθ⟩ := exists_isCliffordRep (d4Fer k N)
  exact ⟨⟨θ, hθ, exists_isGaugeInvariant hθ⟩,
    ⟨(stdOrthonormalBasis ℝ Splus).reindex (finCongr finrank_Splus)⟩, bv_mem_Splus (by decide),
    bv_mem_Splus (by decide), norm_bv 4, norm_bv 6, inner_bv (by decide)⟩

/-- The three families of rotations contain rotations which are not `0`. -/
example : IsSo5 (Erot 0 1) ∧ Erot 0 1 ≠ 0 ∧ IsSu2R chS ∧ chS ≠ 0 ∧
    IsSu2L (Erot 5 6 + Erot 7 8) ∧ Erot 5 6 + Erot 7 8 ≠ 0 := by
  have ht (i j : Fin 9) : (Erot i j)ᵀ = -Erot i j := by
    rw [Erot, Matrix.transpose_sub, Matrix.transpose_single, Matrix.transpose_single, neg_sub]
  have h0 (i j K M : Fin 9) (hi : K ≠ i) (hj : K ≠ j) : Erot i j K M = 0 := by
    simp [Erot, hi.symm, hj.symm]
  refine ⟨⟨ht 0 1, fun K M hK => h0 _ _ _ _ ?_ ?_⟩, fun h => ?_, ⟨?_, fun K M hK => ?_, ?_⟩,
    fun h => ?_, ⟨?_, fun K M hK => ?_, ?_⟩, fun h => ?_⟩
  · rintro rfl
    exact absurd hK (by decide)
  · rintro rfl
    exact absurd hK (by decide)
  · have h1 := congrFun (congrFun h 0) 1
    simp [Erot] at h1
  · rw [chS, Matrix.transpose_smul, Matrix.transpose_sub, ht, ht]
    module
  · rw [chS, Matrix.smul_apply, Matrix.sub_apply, h0, h0, sub_zero, smul_zero] <;>
      · rintro rfl
        exact absurd hK (by decide)
  · simp [chS, Erot]
  · have h1 := congrFun (congrFun h 5) 6
    simp [chS, Erot] at h1
  · rw [Matrix.transpose_add, ht, ht]
    abel
  · rw [Matrix.add_apply, h0, h0, add_zero] <;>
      · rintro rfl
        exact absurd hK (by decide)
  · simp [Erot]
  · have h1 := congrFun (congrFun h 5) 6
    simp [Erot] at h1

end LeanD0D4
