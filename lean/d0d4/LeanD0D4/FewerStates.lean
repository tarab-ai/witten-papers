/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Operators.CliffordCounting
import LeanD0D4.FewerVacuum
import LeanD0D4.Symmetries

/-!
# States of the models with three and five matrices (base of claim 8.4)

Context (true and complete): pure mathematics and mathematical physics, formal proofs in Lean 4 of
operator identities for matrix models. Nothing here concerns cryptography or security.

Paper: papers/no-bound-states, Section 2. The supercharges `D_v(h, m)` with three and five matrices are
in `Fewer.lean`. Here are the spaces of states on which they act, and their symmetries. This file is
the base of **Theorem 1.1**, which is in `MainFewer.lean`.

  * `Theory`, `theory3`, `theory5`, `Theory.IsOne`   the matrices of the two theories, for all signs
  * `Theory.zero`       the space `K_d(𝔤)` of the gauge-invariant zero-energy states
  * `Theory.charge`, `Theory.sector`, `Theory.parity`   the charges, the spaces `𝓗_σ`, the parity
  * `Theory.IsGood`, `Theory.IsOne.isGood`   the finite identities, and that both theories have them
  * `ids_three`, `ids_five`   the rotations as sums of anticommutators, for Lemma 2.2
  * `Theory.isSymmetry_gauge`, `Theory.isSymmetry_charge`   the symmetries of the supercharges
  * `Theory.IsGood.isSector`   the spaces `𝓗_σ` are sectors: they are closed, and they are invariant
    under the resolvents, the parity, the dilations and the radial cut-off functions

## What is assumed

Nothing beyond the statements. The finite identities are checked by computation in the kernel.

## Differences to the paper

* Both theories are one structure `Theory`, so that the induction in `MainFewer.lean` is written
  once.
* The charge `S` (and `S_2` for `d = 5`) belongs to one fixed unit vector `u`: `u = e₀` for `d = 3`,
  and `u = (e₀ + δ γ_3 e₀)/√2` with `γ_3 u = δ u` for `d = 5`. The paper takes any `u`, with
  `γ_3 u = ± u` for `d = 5`. All signs `ε`, `δ` are included.
* The gauge-invariant states are the states which the generators of the Lie algebra annihilate, in
  the weak sense. The paper has the invariants of the connected group.
-/

open Finset InnerProductSpace MeasureTheory CliffordModel PauliString
open scoped Matrix ContDiff
open ContinuousLinearMap (adjoint)

namespace LeanD0D4

variable {𝔤 : Type*} [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  {d N : ℕ} {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S] [FiniteDimensional ℂ S]

/-! ### Definitions -/

/-- The matrices of one of the two theories: `d = 3` with four, `d = 5` with eight supercharges. -/
structure Theory (d N : ℕ) where
  /-- the symmetric matrices `γ_i` -/
  γ : Fin d → Matrix (Fin N) (Fin N) ℝ
  /-- the masses -/
  s : Fin d → ℝ
  /-- the matrix of the mass term -/
  T : Matrix (Fin N) (Fin N) ℝ
  /-- the fixed unit vector -/
  u : Fin N → ℝ
  /-- the number of the charges `S` (and `S_2`) -/
  n : ℕ
  /-- the charges as rotations of the bosons -/
  A : Fin n → Matrix (Fin d) (Fin d) ℝ
  /-- the charges as matrices on the fermions -/
  B : Fin n → Matrix (Fin N) (Fin N) ℝ
  /-- the generator of the parity -/
  R : Matrix (Fin d) (Fin d) ℝ

variable (Q : Theory d N) (C : MetricLie 𝔤) (θ : Bos (Fin N) 𝔤 →ₗ[ℝ] S →L[ℂ] S)

/-- The supercharge `D_v(h, m)` of the theory. -/
noncomputable def Theory.D (h m : ℝ) (v : Fin N → ℝ) : FirstOrder ℂ (Bos (Fin d) 𝔤) S S :=
  fewD C θ Q.γ Q.s Q.T h m v

/-- The gauge-invariant states. -/
noncomputable def fewGaugeSpace : Submodule ℂ (States (Bos (Fin d) 𝔤) S) :=
  ⨅ u, chargeSpace θ (C.adAll u) (C.adAll u) 0

/-- **The space `K_d(𝔤)`**: the gauge-invariant states with `D_v(1, 0) ψ = 0` for all `v`. -/
noncomputable def Theory.zero : Submodule ℂ (States (Bos (Fin d) 𝔤) S) :=
  (⨅ v, ((Q.D C θ 1 0 v).closedOp volume).ker) ⊓ fewGaugeSpace C θ

/-- The states with the charges `S = c 0` (and `S_2 = c 1`). -/
noncomputable def Theory.charge (c : Fin Q.n → ℝ) : Submodule ℂ (States (Bos (Fin d) 𝔤) S) :=
  ⨅ i, chargeSpace θ (spin (Q.A i)) (spin (Q.B i)) (c i)

/-- The space `𝓗_σ` of the gauge-invariant states with the charges `c`. -/
noncomputable def Theory.sector (c : Fin Q.n → ℝ) : Submodule ℂ (States (Bos (Fin d) 𝔤) S) :=
  fewGaugeSpace C θ ⊓ Q.charge θ c

/-- The parity, the element `-1` of the spin group on the values of the states. -/
noncomputable def Theory.parity : S →L[ℂ] S :=
  NormedSpace.exp (Real.pi • cliffordBilin θ (spin (spinRep Q.γ Q.R)))

/-- `d = 3`, `ε = ± 1`, `u = e₀`; the charge is `S = 2J' - N`, that is, `A = -R(u)` on the bosons
and `B = -S(R(u)) - T` on the fermions. -/
noncomputable def theory3 (ε : ℝ) : Theory 3 4 where
  γ := gam3 ε
  s := s3
  T := T3 ε
  u := Pi.single 0 1
  n := 1
  A := fun _ => -rotOf (gam3 ε) s3 (T3 ε) (Pi.single 0 1)
  B := fun _ => -spinRep (gam3 ε) (rotOf (gam3 ε) s3 (T3 ε) (Pi.single 0 1)) - T3 ε
  R := Matrix.single 0 1 1 - Matrix.single 1 0 1

/-- The unit vector `u = (e₀ + δ γ_3 e₀)/√2` with `γ_3 u = δ u`. -/
noncomputable def u5 (ε δ : ℝ) : Fin 8 → ℝ :=
  (√2)⁻¹ • (Pi.single 0 1 + δ • gam5 ε 2 *ᵥ Pi.single 0 1)

/-- The rotation `E_12` with the element of `sp(1)` that together annihilate `u`. -/
noncomputable def B5 (ε : ℝ) : Matrix (Fin 8) (Fin 8) ℝ :=
  spinRep (gam5 ε) (Matrix.single 0 1 1 - Matrix.single 1 0 1) - (1 / 2 : ℝ) • unit5 0

/-- `d = 5`, `ε, δ = ± 1`. -/
noncomputable def theory5 (ε δ : ℝ) : Theory 5 8 where
  γ := gam5 ε
  s := s5
  T := T5 ε
  u := u5 ε δ
  n := 2
  A := ![vacRot ε δ, Matrix.single 0 1 1 - Matrix.single 1 0 1]
  B := ![spinRep (gam5 ε) (vacRot ε δ), B5 ε]
  R := Matrix.single 0 1 1 - Matrix.single 1 0 1

/-- The two theories of the paper, for all choices of the signs. -/
inductive Theory.IsOne : ∀ {d N : ℕ}, Theory d N → Prop
  | three {ε : ℝ} (hε : ε = 1 ∨ ε = -1) : Theory.IsOne (theory3 ε)
  | five {ε δ : ℝ} (hε : ε = 1 ∨ ε = -1) (hδ : δ = 1 ∨ δ = -1) : Theory.IsOne (theory5 ε δ)

/-! ### The finite identities -/

/-- The identities between finite matrices that are used for both theories. -/
structure Theory.IsGood (Q : Theory d N) : Prop where
  gamma : IsGamma Q.γ
  norm_u : Q.u ⬝ᵥ Q.u = 1
  /-- the number of the fermions is a multiple of four, for the parity -/
  dvd : 4 ∣ N
  /-- the parity is the rotation by `2 π` in a plane -/
  plane : ∃ K M : Fin d, K ≠ M ∧ Q.R = Matrix.single K M 1 - Matrix.single M K 1
  /-- the rotations are sums of anticommutators of the supercharges -/
  ids : ∀ F : Matrix (Fin d) (Fin d) ℝ, Fᵀ = -F → ∃ W, Ids Q.γ W F 0 0
  /-- the charges are rotations which commute with the masses and annihilate `u` -/
  skew_A : ∀ i, (Q.A i)ᵀ = -Q.A i
  skew_B : ∀ i, (Q.B i)ᵀ = -Q.B i
  comm_s : ∀ i K M, Q.s K * Q.A i K M = Q.A i K M * Q.s M
  comm_T : ∀ i, Q.B i * Q.T = Q.T * Q.B i
  comm_γ : ∀ i K, Q.B i * Q.γ K = Q.γ K * Q.B i + ∑ M, Q.A i M K • Q.γ M
  mul_u : ∀ i, Q.B i *ᵥ Q.u = 0

/-- A skew matrix is a linear combination of the generators of the rotations in the planes. -/
theorem eq_sum_plane {κ : Type*} [Fintype κ] [DecidableEq κ] {F : Matrix κ κ ℝ} (hF : Fᵀ = -F) :
    F = ∑ i, ∑ j, (F i j / 2) • (Matrix.single i j 1 - Matrix.single j i 1) := by
  have h1 (i j : κ) : F j i = -F i j := congrFun (congrFun hF i) j
  ext a b
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.single_apply, ite_and,
    smul_eq_mul, mul_sub, sum_sub_distrib, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ,
    ite_true, Finset.sum_ite_irrel, sum_const_zero]
  rw [h1 a b]
  ring

/-- The three identities for all rotations from those for the generators. -/
theorem exists_ids {κ σ : Type*} [Fintype κ] [DecidableEq κ] [Fintype σ] [DecidableEq σ]
    {γ : κ → Matrix σ σ ℝ}
    (h : ∀ i j, ∃ W, Ids γ W (Matrix.single i j 1 - Matrix.single j i 1) 0 0) {F : Matrix κ κ ℝ}
    (hF : Fᵀ = -F) : ∃ W, Ids γ W F 0 0 := by
  have hz : (0 : Matrix σ σ ℝ) + 0 = 0 := add_zero 0
  have hz' : (0 : κ → κ → κ → ℝ) + 0 = 0 := add_zero 0
  have h1 {ι : Type _} (s : Finset ι) (G : ι → Matrix κ κ ℝ)
      (hG : ∀ i ∈ s, ∃ W, Ids γ W (G i) 0 0) : ∃ W, Ids γ W (∑ i ∈ s, G i) 0 0 :=
    sum_induction G (fun G => ∃ W, Ids γ W G 0 0) (fun G G' ⟨W, hW⟩ ⟨W', hW'⟩ =>
      ⟨W + W', by simpa using hW.add hW'⟩) ⟨0, by simpa using Ids.zero γ⟩ hG
  rw [eq_sum_plane hF]
  refine h1 _ _ fun i _ => h1 _ _ fun j _ => ?_
  obtain ⟨W, hW⟩ := h i j
  exact ⟨_, by simpa using hW.smul (F i j / 2)⟩

/-- The entries `±1` of the generator of the rotations in a plane. -/
def planeTab (i j K M : ℕ) : ℤ :=
  (bif K == i && M == j then 1 else 0) - (bif K == j && M == i then 1 else 0)

theorem plane_apply (i j K M : Fin d) : (Matrix.single i j 1 - Matrix.single j i 1 :
    Matrix (Fin d) (Fin d) ℝ) K M = planeTab i j K M := by
  have h (i j : Fin d) : (Matrix.single i j (1 : ℝ) : Matrix (Fin d) (Fin d) ℝ) K M =
      ((bif K.val == i.val && M.val == j.val then 1 else 0 : ℤ) : ℝ) := by
    by_cases h1 : i = K ∧ j = M
    · obtain ⟨rfl, rfl⟩ := h1
      simp
    · have h2 : (K.val == i.val && M.val == j.val) = false := by
        rw [← Bool.not_eq_true, Bool.and_eq_true, beq_iff_eq, beq_iff_eq, Fin.val_inj, Fin.val_inj]
        exact fun h => h1 ⟨h.1.symm, h.2.symm⟩
      rw [Matrix.single_apply, ite_eq_right h1, h2]
      simp
  rw [Matrix.sub_apply, h, h, planeTab, Int.cast_sub]

/-- **Three matrices: the rotations as sums of anticommutators.** The matrices
`P_M(F) = ¼ ∑ j, F_jM γ_j - ⅛ ∑ j k, F_jk γ_Mjk` of the paper are `-½ γ_M S(F)`. -/
theorem ids_three {ε : ℝ} (hε : ε = 1 ∨ ε = -1) (i j : Fin 3) :
    Ids (gam3 ε) (fun M => (-(1 / 2) : ℝ) • (gam3 ε M * spinRep (gam3 ε)
      (Matrix.single i j 1 - Matrix.single j i 1))) (Matrix.single i j 1 - Matrix.single j i 1)
        0 0 := by
  obtain ⟨e, he, rfl⟩ := exists_sgnTab hε
  have hc : (allBelow 2 fun e => allBelow 3 fun i => allBelow 3 fun j =>
      Table.idsCheck 2 4 3 (tab3 e) (fun K M => 8 * planeTab i j K M) [] (fun _ _ _ => 0) fun M =>
        smul (-1) (mul 2 4 (tab3 e M) (Table.listS 2 4 3 (tab3 e) (planeTab i j)))) = true := by
    decide +kernel
  refine Table.ids (table_gam3 e) (isGamma_gam3 hε) (D := 8) (by norm_num) (fun M => ?_)
    (fun K M => ?_) (by simp) (by simp) (allBelow_iff.1 (allBelow_iff.1 (allBelow_iff.1 hc e he)
      i i.2) j j.2)
  · rw [eval_smul, eval_mul (table_gam3 e).size, Table.eval_listS (table_gam3 e) (D := 1)
      (R := Matrix.single i j 1 - Matrix.single j i 1) (fun K M => by
        rw [plane_apply, Int.cast_one, one_mul]), ← (table_gam3 e).eq_eval, Matrix.mul_smul]
    push_cast
    module
  · rw [plane_apply]
    push_cast
    ring

/-- **Five matrices: the rotations as sums of anticommutators**, with `P_M(F) = ⅛ ∑ j, F_jM γ_j`. -/
theorem ids_five {ε : ℝ} (hε : ε = 1 ∨ ε = -1) (i j : Fin 5) :
    Ids (gam5 ε) (fun M => (1 / 8 : ℝ) • ∑ K, (Matrix.single i j 1 - Matrix.single j i 1 :
      Matrix (Fin 5) (Fin 5) ℝ) K M • gam5 ε K) (Matrix.single i j 1 - Matrix.single j i 1)
        0 0 := by
  obtain ⟨e, he, rfl⟩ := exists_sgnTab hε
  have hc : (allBelow 2 fun e => allBelow 5 fun i => allBelow 5 fun j =>
      Table.idsCheck 3 8 5 (tab5 e) (fun K M => 8 * planeTab i j K M) [] (fun _ _ _ => 0) fun M =>
        sumUpTo 5 fun K => smul (planeTab i j K M) (tab5 e K)) = true := by
    decide +kernel
  refine Table.ids (table_gam5 e) (isGamma_gam5 hε) (D := 8) (by norm_num) (fun M => ?_)
    (fun K M => ?_) (by simp) (by simp) (allBelow_iff.1 (allBelow_iff.1 (allBelow_iff.1 hc e he)
      i i.2) j j.2)
  · rw [Table.eval_sumUpTo_fin]
    simp only [eval_smul, ← (table_gam5 e).eq_eval, ← plane_apply]
    push_cast
    module
  · rw [plane_apply]
    push_cast
    ring

/-- Two combinations of strings which commute by a computation. -/
theorem eval_comm_of_check {n : ℕ} (hN : N = 2 ^ n) {l l' : List (ℕ × ℤ)}
    (h : (add (mul n N l l') (smul (-1) (mul n N l' l))).isEmpty = true) :
    eval n N ℝ l * eval n N ℝ l' = eval n N ℝ l' * eval n N ℝ l := by
  have h1 := eval_eq_zero_of_isEmpty (n := n) (N := N) (R := ℝ) h
  rw [eval_add, eval_smul, eval_mul hN, eval_mul hN, Int.cast_neg, Int.cast_one, neg_one_smul] at h1
  exact eq_of_sub_eq_zero (by rw [sub_eq_add_neg, h1])

/-- The first column of a combination of strings is zero by a computation. -/
theorem eval_mulVec_of_check {n : ℕ} [NeZero N] {l : List (ℕ × ℤ)}
    (h : (allBelow N fun i => entry n N i 0 l == 0) = true) :
    eval n N ℝ l *ᵥ Pi.single 0 1 = 0 := by
  ext i
  rw [Matrix.mulVec_single_one, Matrix.col_apply, eval_apply, Pi.zero_apply]
  exact_mod_cast beq_iff_eq.1 (allBelow_iff.1 h i i.2)

theorem T3_comm {ε : ℝ} (hε : ε = 1 ∨ ε = -1) (K : Fin 3) :
    T3 ε * gam3 ε K = gam3 ε K * T3 ε := by
  obtain ⟨e, he, rfl⟩ := exists_sgnTab hε
  have hc : (allBelow 2 fun e => allBelow 3 fun K => (add (mul 2 4 (tabT 2 4 (tab3 e)) (tab3 e K))
    (smul (-1) (mul 2 4 (tab3 e K) (tabT 2 4 (tab3 e))))).isEmpty) = true := by decide +kernel
  rw [T3_eq_eval, (table_gam3 e).eq_eval]
  exact eval_comm_of_check (table_gam3 e).size (allBelow_iff.1 (allBelow_iff.1 hc e he) K K.2)

/-- `R(e₀) = 2 ε E_13` for three matrices. -/
theorem rotOf_gam3_single {ε : ℝ} (hε : ε = 1 ∨ ε = -1) :
    rotOf (gam3 ε) s3 (T3 ε) (Pi.single 0 1) =
      (2 * ε) • (Matrix.single 0 2 1 - Matrix.single 2 0 1) := by
  obtain ⟨e, he, rfl⟩ := exists_sgnTab hε
  have hc : (allBelow 2 fun e => allBelow 3 fun K => allBelow 3 fun M =>
    entry 2 4 0 0 (mul 2 4 (mul 2 4 (tab3 e K) (tab3 e M)) (tabT 2 4 (tab3 e))) ==
      sgnTab e * planeTab 0 2 K M) = true := by decide +kernel
  ext K M
  have h1 := beq_iff_eq.1 (allBelow_iff.1 (allBelow_iff.1 (allBelow_iff.1 hc e he) K K.2) M M.2)
  rw [(isGamma_gam3 hε).rotOf_apply, Matrix.mulVec_single_one, single_one_dotProduct,
    Matrix.col_apply, T3_eq_eval, (table_gam3 e).eq_eval, (table_gam3 e).eq_eval,
    ← eval_mul (table_gam3 e).size, ← eval_mul (table_gam3 e).size, eval_apply, Matrix.smul_apply,
    plane_apply, s3]
  have h2 := congrArg (Int.cast (R := ℝ)) h1
  push_cast at h2
  simp only [Fin.val_zero, h2, smul_eq_mul]
  norm_num [mul_assoc]

theorem spinRep_theory3_mulVec {ε : ℝ} (hε : ε = 1 ∨ ε = -1) :
    (-spinRep (gam3 ε) (rotOf (gam3 ε) s3 (T3 ε) (Pi.single 0 1)) - T3 ε) *ᵥ Pi.single 0 1 = 0 := by
  rw [rotOf_gam3_single hε, spinRep_smul, (isGamma_gam3 hε).spinRep_single_sub (by decide)]
  obtain ⟨e, he, rfl⟩ := exists_sgnTab hε
  have hc : (allBelow 2 fun e => allBelow 4 fun i => entry 2 4 i 0
    (add (smul (sgnTab e) (mul 2 4 (tab3 e 0) (tab3 e 2))) (tabT 2 4 (tab3 e))) == 0) = true := by
      decide +kernel
  have h1 := eval_mulVec_of_check (allBelow_iff.1 hc e he)
  rw [eval_add, eval_smul, eval_mul (table_gam3 e).size] at h1
  have h2 : -((2 * (sgnTab e : ℝ)) • (1 / 2 : ℝ) • (gam3 (sgnTab e) 0 * gam3 (sgnTab e) 2)) -
      T3 (sgnTab e) = -((sgnTab e : ℝ) • (gam3 (sgnTab e) 0 * gam3 (sgnTab e) 2) +
        T3 (sgnTab e)) := by
    module
  rw [h2, Matrix.neg_mulVec, T3_eq_eval, (table_gam3 e).eq_eval, (table_gam3 e).eq_eval,
    neg_eq_zero]
  exact h1

theorem isGood_theory3 {ε : ℝ} (hε : ε = 1 ∨ ε = -1) : (theory3 ε).IsGood := by
  have hγ := isGamma_gam3 hε
  set R := rotOf (gam3 ε) s3 (T3 ε) (Pi.single 0 1) with hR
  have h1 : (-R)ᵀ = -(-R) := by rw [Matrix.transpose_neg, transpose_rotOf_gam3 hε]
  have h2 : -spinRep (gam3 ε) R = spinRep (gam3 ε) (-R) := (spinRep_neg _ _).symm
  have h3 (K) : T3 ε * gam3 ε K = gam3 ε K * T3 ε := T3_comm hε K
  refine ⟨hγ, by simp [theory3], by norm_num, ⟨0, 1, by decide, rfl⟩, fun F hF =>
    exists_ids (fun i j => ⟨_, ids_three hε i j⟩) hF, fun _ => h1, fun _ => ?_, fun _ K M => ?_,
    fun _ => ?_, fun _ K => ?_, fun _ => spinRep_theory3_mulVec hε⟩
  · change (-spinRep (gam3 ε) R - T3 ε)ᵀ = -(-spinRep (gam3 ε) R - T3 ε)
    rw [h2, Matrix.transpose_sub, hγ.transpose_spinRep, h1, spinRep_neg, T3_transpose hε]
    abel
  · exact mul_comm _ _
  · change (-spinRep (gam3 ε) R - T3 ε) * T3 ε = T3 ε * (-spinRep (gam3 ε) R - T3 ε)
    have h4 : Commute (spinRep (gam3 ε) R) (T3 ε) := by
      rw [spinRep]
      refine Commute.smul_left (Commute.sum_left _ _ _ fun K _ => Commute.sum_left _ _ _ fun M _ =>
        Commute.smul_left ?_ _) _
      exact Commute.mul_left (h3 K).symm (h3 M).symm
    exact (h4.neg_left.sub_left (Commute.refl _)).eq
  · change (-spinRep (gam3 ε) R - T3 ε) * gam3 ε K = gam3 ε K * (-spinRep (gam3 ε) R - T3 ε) +
      ∑ M, (-R) M K • gam3 ε M
    rw [h2, sub_mul, hγ.spinRep_mul h1, h3, mul_sub]
    abel

/-! ### Five matrices -/

/-- The first column of `(δ γ_1 γ_2 - ε γ_4 γ_5) (1 + δ γ_3)` and of `(γ_1 γ_2 - j_1) (1 + δ γ_3)`
is zero, and these maps commute with `T`. -/
theorem check_five : (allBelow 2 fun e => allBelow 2 fun e' =>
    let a := add (smul (sgnTab e') (mul 3 8 (tab5 e 0) (tab5 e 1)))
      (smul (-sgnTab e) (mul 3 8 (tab5 e 3) (tab5 e 4)))
    let b := add (mul 3 8 (tab5 e 0) (tab5 e 1)) (smul (-1) (tabJ 0))
    let w := add [(0, 1)] (smul (sgnTab e') (tab5 e 2))
    let t := tabT 3 8 (tab5 e)
    (entry 3 8 0 0 (tab5 e 2) == 0) &&
      ((allBelow 8 fun i => entry 3 8 i 0 (mul 3 8 a w) == 0) &&
        ((allBelow 8 fun i => entry 3 8 i 0 (mul 3 8 b w) == 0) &&
          ((add (mul 3 8 a t) (smul (-1) (mul 3 8 t a))).isEmpty &&
            (add (mul 3 8 b t) (smul (-1) (mul 3 8 t b))).isEmpty)))) = true := by
  decide +kernel

theorem isGood_theory5 {ε δ : ℝ} (hε : ε = 1 ∨ ε = -1) (hδ : δ = 1 ∨ δ = -1) :
    (theory5 ε δ).IsGood := by
  have hγ := isGamma_gam5 hε
  have hp (i j : Fin 5) : (Matrix.single i j (1 : ℝ) - Matrix.single j i 1)ᵀ =
      -(Matrix.single i j 1 - Matrix.single j i 1) := by
    simp [Matrix.transpose_sub, Matrix.transpose_single]
  have hA : (vacRot ε δ)ᵀ = -vacRot ε δ := by
    rw [vacRot, Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_smul, hp, hp]
    module
  -- the matrices as combinations of strings
  have hSA : spinRep (gam5 ε) (vacRot ε δ) =
      (1 / 2 : ℝ) • (δ • (gam5 ε 0 * gam5 ε 1) - ε • (gam5 ε 3 * gam5 ε 4)) := by
    rw [vacRot, sub_eq_add_neg, spinRep_add, spinRep_neg, spinRep_smul, spinRep_smul,
      hγ.spinRep_single_sub (by decide), hγ.spinRep_single_sub (by decide)]
    module
  have hSB : B5 ε = (1 / 2 : ℝ) • (gam5 ε 0 * gam5 ε 1 - unit5 0) := by
    rw [B5, hγ.spinRep_single_sub (by decide), smul_sub]
  have hs (i j : Fin 5) (h : (allBelow 5 fun K => allBelow 5 fun M =>
      s5Tab K * planeTab i j K M == planeTab i j K M * s5Tab M) = true) (K M : Fin 5) :
      s5 K * (Matrix.single i j 1 - Matrix.single j i 1 : Matrix (Fin 5) (Fin 5) ℝ) K M =
        (Matrix.single i j 1 - Matrix.single j i 1 : Matrix (Fin 5) (Fin 5) ℝ) K M * s5 M := by
    rw [plane_apply, s5_eq, s5_eq]
    exact_mod_cast beq_iff_eq.1 (allBelow_iff.1 (allBelow_iff.1 h K K.2) M M.2)
  have hj (K) : unit5 0 * gam5 ε K = gam5 ε K * unit5 0 := unit5_comm hε 0 K
  -- the computation
  have key : gam5 ε 2 0 0 = 0 ∧ spinRep (gam5 ε) (vacRot ε δ) *ᵥ u5 ε δ = 0 ∧ B5 ε *ᵥ u5 ε δ = 0 ∧
      spinRep (gam5 ε) (vacRot ε δ) * T5 ε = T5 ε * spinRep (gam5 ε) (vacRot ε δ) ∧
        B5 ε * T5 ε = T5 ε * B5 ε := by
    obtain ⟨e, he, rfl⟩ := exists_sgnTab hε
    obtain ⟨e', he', rfl⟩ := exists_sgnTab hδ
    have hN := (table_gam5 e).size
    obtain ⟨h1, h2, h3, h4, h5⟩ : _ ∧ _ ∧ _ ∧ _ ∧ _ := by
      simpa only [Bool.and_eq_true] using allBelow_iff.1 (allBelow_iff.1 check_five e he) e' he'
    have h2 := eval_mulVec_of_check h2
    have h3 := eval_mulVec_of_check h3
    have h4 := eval_comm_of_check hN h4
    have h5 := eval_comm_of_check hN h5
    set γ := gam5 (sgnTab e) with hγ'
    have hg (K : Fin 5) : eval 3 8 ℝ (tab5 e K) = γ K := ((table_gam5 e).eq_eval K).symm
    set a : Matrix (Fin 8) (Fin 8) ℝ := (sgnTab e' : ℝ) • (γ 0 * γ 1) - (sgnTab e : ℝ) • (γ 3 * γ 4)
      with ha
    set b : Matrix (Fin 8) (Fin 8) ℝ := γ 0 * γ 1 - unit5 0 with hb
    have ha' : eval 3 8 ℝ (add (smul (sgnTab e') (mul 3 8 (tab5 e 0) (tab5 e 1)))
        (smul (-sgnTab e) (mul 3 8 (tab5 e 3) (tab5 e 4)))) = a := by
      rw [eval_add, eval_smul, eval_smul, eval_mul hN, eval_mul hN, ha, ← hg, ← hg, ← hg, ← hg,
        Int.cast_neg, neg_smul, ← sub_eq_add_neg]
      rfl
    have hb' : eval 3 8 ℝ (add (mul 3 8 (tab5 e 0) (tab5 e 1)) (smul (-1) (tabJ 0))) = b := by
      rw [eval_add, eval_smul, eval_mul hN, hb, ← hg, ← hg, unit5_eq_eval, Int.cast_neg,
        Int.cast_one, neg_one_smul, ← sub_eq_add_neg]
      rfl
    have hw : u5 (sgnTab e) (sgnTab e') = (√2)⁻¹ • (eval 3 8 ℝ
        (add [(0, 1)] (smul (sgnTab e') (tab5 e 2))) *ᵥ Pi.single 0 1) := by
      rw [eval_add, eval_smul, ← one_eq_eval, Matrix.add_mulVec, Matrix.one_mulVec,
        Matrix.smul_mulVec, u5, ← hγ', ← hg]
      rfl
    rw [eval_mul hN, ha', ← Matrix.mulVec_mulVec] at h2
    rw [eval_mul hN, hb', ← Matrix.mulVec_mulVec] at h3
    rw [ha', ← T5_eq_eval] at h4
    rw [hb', ← T5_eq_eval] at h5
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [← hg, eval_apply]
      exact_mod_cast beq_iff_eq.1 h1
    · rw [hSA, hw, Matrix.smul_mulVec, Matrix.mulVec_smul, h2, smul_zero, smul_zero]
    · rw [hSB, hw, Matrix.smul_mulVec, Matrix.mulVec_smul, h3, smul_zero, smul_zero]
    · rw [hSA, Matrix.smul_mul, Matrix.mul_smul, h4]
    · rw [hSB, Matrix.smul_mul, Matrix.mul_smul, h5]
  obtain ⟨k1, k2, k3, k4, k5⟩ := key
  refine ⟨hγ, ?_, by norm_num, ⟨0, 1, by decide, rfl⟩, fun F hF =>
    exists_ids (fun i j => ⟨_, ids_five hε i j⟩) hF, Fin.forall_fin_two.2 ⟨hA, hp 0 1⟩,
    Fin.forall_fin_two.2 ⟨?_, ?_⟩, Fin.forall_fin_two.2 ⟨fun K M => ?_, hs 0 1 (by decide +kernel)⟩,
    Fin.forall_fin_two.2 ⟨k4, k5⟩, Fin.forall_fin_two.2 ⟨hγ.spinRep_mul hA, fun K => ?_⟩,
    Fin.forall_fin_two.2 ⟨k2, k3⟩⟩
  · have h1 : gam5 ε 2 *ᵥ Pi.single 0 1 ⬝ᵥ gam5 ε 2 *ᵥ Pi.single 0 1 = 1 := by
      rw [hγ.dot_mulVec]
      simp
    have h2 : (Pi.single 0 1 : Fin 8 → ℝ) ⬝ᵥ gam5 ε 2 *ᵥ Pi.single 0 1 = 0 := by simp [k1]
    have h3 : gam5 ε 2 *ᵥ Pi.single 0 1 ⬝ᵥ (Pi.single 0 1 : Fin 8 → ℝ) = 0 := by
      rw [dotProduct_comm, h2]
    have h4 : (√2)⁻¹ * (√2)⁻¹ = (1 / 2 : ℝ) := by
      rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
      norm_num
    have h5 : δ * δ = 1 := by rcases hδ with rfl | rfl <;> norm_num
    change u5 ε δ ⬝ᵥ u5 ε δ = 1
    rw [u5, smul_dotProduct, dotProduct_smul, add_dotProduct, dotProduct_add, dotProduct_add,
      smul_dotProduct, dotProduct_smul, dotProduct_smul, smul_dotProduct, h1, h2, h3,
      single_dotProduct]
    simp only [smul_eq_mul, Pi.single_eq_same]
    linear_combination (2 : ℝ) * h4 + (√2)⁻¹ * (√2)⁻¹ * h5
  · change (spinRep (gam5 ε) (vacRot ε δ))ᵀ = _
    rw [hγ.transpose_spinRep, hA, spinRep_neg]
    rfl
  · change (B5 ε)ᵀ = -B5 ε
    rw [B5, Matrix.transpose_sub, hγ.transpose_spinRep, hp, spinRep_neg, Matrix.transpose_smul,
      (unit5_mul 0 0).1]
    module
  · change s5 K * vacRot ε δ K M = vacRot ε δ K M * s5 M
    have h1 := hs 0 1 (by decide +kernel) K M
    have h2 := hs 3 4 (by decide +kernel) K M
    rw [vacRot, Matrix.sub_apply, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul]
    linear_combination δ * h1 - ε * h2
  · change B5 ε * gam5 ε K = gam5 ε K * B5 ε + _
    rw [B5, sub_mul, hγ.spinRep_mul (hp 0 1), Matrix.smul_mul, hj, mul_sub, Matrix.mul_smul]
    exact sub_add_eq_add_sub _ _ _ |>.symm

/-- Both theories satisfy the finite identities. -/
theorem Theory.IsOne.isGood {Q : Theory d N} (hQ : Q.IsOne) : Q.IsGood := by
  cases hQ with
  | three hε => exact isGood_theory3 hε
  | five hε hδ => exact isGood_theory5 hε hδ

/-! ### Symmetries -/

theorem adjoint_spin_skew {κ U : Type*} [Fintype κ] [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [FiniteDimensional ℝ U] {A : Matrix κ κ ℝ} (hA : Aᵀ = -A) :
    adjoint (spin A : Bos κ U →L[ℝ] Bos κ U) = -spin A := by
  rw [adjoint_spin, hA, spin_neg]

/-- The pair `(A, Y)` acts on the matrices `γ_K` as an infinitesimal rotation. -/
def IsCovariant (γ : Fin d → Matrix (Fin N) (Fin N) ℝ) (A : Matrix (Fin d) (Fin d) ℝ)
    (Y : Matrix (Fin N) (Fin N) ℝ) : Prop :=
  ∀ K, Y * γ K = γ K * Y + ∑ M, A M K • γ M

section covariant

variable {γ : Fin d → Matrix (Fin N) (Fin N) ℝ} {A : Matrix (Fin d) (Fin d) ℝ}
  {Y : Matrix (Fin N) (Fin N) ℝ}

theorem IsCovariant.one (h : IsCovariant γ A Y) (v : Fin N → ℝ) (K : Fin d) :
    γ K *ᵥ (Y *ᵥ v) + ∑ M, A M K • γ M *ᵥ v = Y *ᵥ (γ K *ᵥ v) := by
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, h, Matrix.add_mulVec, Matrix.sum_mulVec]
  simp only [Matrix.smul_mulVec]

theorem IsCovariant.two (h : IsCovariant γ A Y) (v : Fin N → ℝ) (K L : Fin d) :
    (1 / 2 : ℝ) • (γ K * γ L) *ᵥ (Y *ᵥ v) + ∑ M, (A M L • (1 / 2 : ℝ) • (γ K * γ M) *ᵥ v +
      A M K • (1 / 2 : ℝ) • (γ M * γ L) *ᵥ v) = Y *ᵥ ((1 / 2 : ℝ) • (γ K * γ L) *ᵥ v) := by
  have h1 : Y * (γ K * γ L) = γ K * γ L * Y + ∑ M, (A M L • (γ K * γ M) +
      A M K • (γ M * γ L)) := by
    rw [← mul_assoc, h, add_mul, mul_assoc, h, mul_add, mul_sum, sum_mul, sum_add_distrib,
      mul_assoc, add_assoc]
    simp only [Matrix.mul_smul, Matrix.smul_mul]
  rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, h1, Matrix.add_mulVec,
    Matrix.sum_mulVec, smul_add, smul_sum]
  simp only [Matrix.add_mulVec, Matrix.smul_mulVec, smul_add, smul_comm (1 / 2 : ℝ)]

end covariant

namespace Theory

variable {Q C θ}

/-- The part of the first order of the supercharge, `x ↦ ∑ i, γ_i v ⊗ x_i`. -/
noncomputable def E (Q : Theory d N) (𝔤 : Type*) [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤]
    [FiniteDimensional ℝ 𝔤] (v : Fin N → ℝ) : Bos (Fin d) 𝔤 →L[ℝ] Bos (Fin N) 𝔤 :=
  vertex fun i => Q.γ i *ᵥ v

/-- The quadratic part of the supercharge. -/
noncomputable def F (Q : Theory d N) (C : MetricLie 𝔤) (v : Fin N → ℝ) :
    Bos (Fin d) 𝔤 → Bos (Fin N) 𝔤 := C.quadF fun K L => (1 / 2 : ℝ) • (Q.γ K * Q.γ L) *ᵥ v

/-- The mass term of the supercharge. -/
noncomputable def L (Q : Theory d N) (𝔤 : Type*) [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤]
    [FiniteDimensional ℝ 𝔤] (v : Fin N → ℝ) : Bos (Fin d) 𝔤 →L[ℝ] Bos (Fin N) 𝔤 :=
  vertex fun K => Q.s K • (Q.γ K * Q.T) *ᵥ v

theorem contDiff_F (v : Fin N → ℝ) : ContDiff ℝ ∞ (Q.F C v) := C.contDiff_quadF _

theorem F_smul (v : Fin N → ℝ) (r : ℝ) (x : Bos (Fin d) 𝔤) :
    Q.F C v (r • x) = r ^ 2 • Q.F C v x := by
  ext α
  simp only [F, SkewBracket.quadF_apply, PiLp.smul_apply, map_smul, LinearMap.smul_apply, smul_sum,
    smul_smul]
  exact sum_congr rfl fun K _ => sum_congr rfl fun L _ => by ring_nf

/-- The supercharges are of the general form. -/
theorem D_eq_massD (hγ : IsGamma Q.γ) (h m : ℝ) (v : Fin N → ℝ) :
    Q.D C θ h m v = massD θ (Q.E 𝔤 v) (Q.F C v) (Q.L 𝔤 v) h m := by
  rw [Theory.D, fewD, massD]
  exact congrArg _ (funext (fewV_eq hγ v))

/-- Gauge transformations are symmetries of all supercharges. -/
theorem isSymmetry_gauge (hθ : IsCliffordRep θ) (v : Fin N → ℝ) (u : 𝔤) (h m : ℝ) :
    IsSymmetry θ (massD θ (Q.E 𝔤 v) (Q.F C v) (Q.L 𝔤 v) h m) (C.adAll u) (C.adAll u) := by
  have h1 (n : Fin d → Fin N → ℝ) (x : Bos (Fin d) 𝔤) :
      vertex n (C.adAll u x) = C.adAll u (vertex n x : Bos (Fin N) 𝔤) :=
    (congr($(C.adAll_comp_spin u (Matrix.of fun α K => n K α)) x)).symm
  refine isSymmetry_massD hθ .id ((contDiff_F v).differentiable (by simp)) (C.adjoint_adAll u)
    (C.adjoint_adAll u) (h1 _) (fun x => ?_) (h1 _) h m
  rw [F, (C.hasFDerivAt_quadF _ x).fderiv]
  exact quadF_gauge C.toSkewBracket (fun x y => by rw [C.jacobi, sub_add_cancel]) _ x

/-- The symbol of the supercharge is an isometry. -/
theorem IsGood.norm_E (hQ : Q.IsGood) (x : Bos (Fin d) 𝔤) : ‖Q.E 𝔤 Q.u x‖ = ‖x‖ := by
  have h1 := norm_sq_vertex (U := 𝔤) (fun _ => 1) (fun K L => (hQ.gamma.dot_mulVec Q.u K L).trans
    (by rw [hQ.norm_u])) x
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), E, h1, PiLp.norm_sq_eq_of_L2]
  simp

/-- A rotation which annihilates `v` and commutes with the masses is a symmetry of `D_v`. -/
theorem isSymmetry_charge (hθ : IsCliffordRep θ) {A : Matrix (Fin d) (Fin d) ℝ}
    {Y : Matrix (Fin N) (Fin N) ℝ} (hA : Aᵀ = -A) (hY : Yᵀ = -Y) (hc : IsCovariant Q.γ A Y)
    (hs : ∀ K M, Q.s K * A K M = A K M * Q.s M) (hT : Y * Q.T = Q.T * Y) {v : Fin N → ℝ}
    (hv : Y *ᵥ v = 0) (h m : ℝ) :
    IsSymmetry θ (massD θ (Q.E 𝔤 v) (Q.F C v) (Q.L 𝔤 v) h m) (spin A) (spin Y) := by
  have h1 {n : Fin d → Fin N → ℝ} (hn : ∀ K, ∑ M, A M K • n M = Y *ᵥ n K) (x : Bos (Fin d) 𝔤) :
      vertex n (spin A x) = spin Y (vertex n x : Bos (Fin N) 𝔤) := by
    have h2 := vertex_covariant (n' := 0) (fun K => by rw [Pi.zero_apply, zero_add, hn K]) x
    rwa [show (vertex (0 : Fin d → Fin N → ℝ) x : Bos (Fin N) 𝔤) = 0 by ext; simp, zero_add] at h2
  refine isSymmetry_massD hθ .id ((contDiff_F v).differentiable (by simp)) (adjoint_spin_skew hA)
    (adjoint_spin_skew hY) (h1 fun K => ?_) (fun x => ?_) (h1 fun K => ?_) h m
  · rw [← hc.one, hv, Matrix.mulVec_zero, zero_add]
  · rw [F, (C.hasFDerivAt_quadF _ x).fderiv]
    have h2 := quadF_covariant C.toSkewBracket (w' := 0) (R := A) (Y := Y)
      (w := fun K L => (1 / 2 : ℝ) • (Q.γ K * Q.γ L) *ᵥ v) (fun K L => by
        rw [← hc.two, hv, Matrix.mulVec_zero, smul_zero, Pi.zero_apply, Pi.zero_apply]) x
    rwa [show C.quadF (0 : Fin d → Fin d → Fin N → ℝ) x = 0 by ext; simp, zero_add] at h2
  · have h2 : Y *ᵥ (Q.T *ᵥ v) = 0 := by
      rw [Matrix.mulVec_mulVec, hT, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero]
    rw [Matrix.mulVec_smul, ← Matrix.mulVec_mulVec, ← hc.one, h2, Matrix.mulVec_zero, zero_add,
      smul_sum]
    refine sum_congr rfl fun M _ => ?_
    rw [← Matrix.mulVec_mulVec, smul_smul, smul_smul, mul_comm (Q.s K), ← hs, mul_comm (Q.s M)]

theorem IsGood.isParity (hQ : Q.IsGood) (hθ : IsCliffordRep θ) : IsParity θ (Q.parity θ) := by
  obtain ⟨K, M, hKM, hR⟩ := hQ.plane
  have h1 := (allFields (Fin d) (Fin N) 𝔤).isParity_parity hθ hQ.gamma hKM
    (fun ψ => ⟨spin (Q.γ K * Q.γ M) ψ, rfl⟩) ?_
  · rwa [FieldContent.parity, FieldContent.onFer_allFields, ← hR] at h1
  · rw [LinearEquiv.finrank_eq (WithLp.linearEquiv 2 ℝ (Fin N → 𝔤)), Module.finrank_pi_fintype]
    simpa using hQ.dvd.mul_right _

/-- The space of the gauge-invariant states is a sector of the supercharges `D_v(h, m)`. -/
theorem IsGood.isSector_gauge (hQ : Q.IsGood) (hθ : IsCliffordRep θ) (v : Fin N → ℝ) :
    IsSector θ (Q.E 𝔤 v) (Q.F C v) (Q.L 𝔤 v) (Q.parity θ) (fewGaugeSpace (d := d) C θ) :=
  IsSector.iInf fun u => isSector_chargeSpace hθ .id rfl (contDiff_F _) (isSymmetry_gauge hθ _ u)
    ((hQ.isParity hθ).cliffordBilin_comm _) 0

/-- **The space `𝓗_σ` is a sector** of the supercharges `D_u(h, m)`. -/
theorem IsGood.isSector (hQ : Q.IsGood) (hθ : IsCliffordRep θ) (c : Fin Q.n → ℝ) :
    IsSector θ (Q.E 𝔤 Q.u) (Q.F C Q.u) (Q.L 𝔤 Q.u) (Q.parity θ) (Q.sector C θ c) := by
  refine (hQ.isSector_gauge hθ _).inf (IsSector.iInf fun i => ?_)
  exact isSector_chargeSpace hθ .id rfl (contDiff_F _) (isSymmetry_charge hθ (hQ.skew_A i)
    (hQ.skew_B i) (hQ.comm_γ i) (hQ.comm_s i) (hQ.comm_T i) (hQ.mul_u i))
      ((hQ.isParity hθ).cliffordBilin_comm _) _

end Theory

end LeanD0D4
