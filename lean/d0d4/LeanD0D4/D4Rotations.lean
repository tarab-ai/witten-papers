/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import LeanD0D4.D4Square

/-!
# Rotations as sums of anticommutators, for D0-branes on D4-branes

Context (true and complete): pure mathematics and mathematical physics, formal proofs in Lean 4 of
operator identities for matrix models. Nothing here concerns cryptography or security.

Parts (1) and (2) of Proposition 3.1 of the paper, and formula (2.3), for all `k` and `N`.

  * `rotOf_table`                     formula (2.3): the rotations `R(a)` for eight basis vectors of
                                      `S_+`
  * `d4anti`                          the anticommutator `{D_a(h, 0), θ·n}` for spinors `n_K`
  * `d4_sum_anti`                     sums of anticommutators from identities between matrices
  * `IsSo5`, `IsSu2R`, `IsSu2L`       the three families of rotations
  * `prop_3_1_1_so5`, `prop_3_1_1_su2R`, `prop_3_1_1_su2L`   part (1)
  * `prop_3_1_2`, `prop_3_1_2_norm`, `prop_3_1_2_norm_le`    part (2)

Paper: papers/one-bound-state, Section 2 and Proposition 3.1.

## What is assumed

Nothing. Examples for the hypotheses are at the end of `D4Pairs`.

## Differences to the paper

  * The identities hold on all differentiable functions, not only on gauge invariant ones.
  * One family of matrices `Γ_1, …, Γ_9` is fixed. For it the common sign in (2.3) is `+`, and the
    vectors `u, ũ, u', ũ', v_±, ṽ_±` are basis vectors.
  * `J(F)` is formed with the part of `F` that maps the fields of the model to themselves. For
    `F ∈ su(2)_L` with `F ⟂ J_L` this part is `0` on the strings.
  * The orthonormal basis of `S_+` can be indexed by any finite type; it has 8 elements
    (`finrank_Splus`).
-/

open Finset InnerProductSpace PauliString
open scoped Matrix Laplacian

namespace LeanD0D4

/-! ### The generators of the rotations -/

/-- The generator `E_KM - E_MK` of the rotations in the plane `(K, M)`. -/
def Erot (K M : Fin 9) : Matrix (Fin 9) (Fin 9) ℝ := Matrix.single K M 1 - Matrix.single M K 1

/-- The entries of the generators as integers. -/
def erot (i j K M : ℕ) : ℤ :=
  (bif i == K && j == M then 1 else 0) - bif j == K && i == M then 1 else 0

theorem Erot_apply (i j K M : Fin 9) : Erot i j K M = erot i j K M := by
  have h (i j : Fin 9) : (Matrix.single i j (1 : ℝ) : Matrix (Fin 9) (Fin 9) ℝ) K M =
      ((bif i.val == K.val && j.val == M.val then 1 else 0 : ℤ) : ℝ) := by
    rw [Matrix.single_apply]
    by_cases h1 : i = K <;> by_cases h2 : j = M <;>
      simp [h1, h2, Fin.val_inj]
  rw [Erot, Matrix.sub_apply, h, h, erot, Int.cast_sub]

/-- `S`: the generator of `SU(2)_R` which is singled out by `T`. -/
noncomputable def chS : Matrix (Fin 9) (Fin 9) ℝ := (1 / 2 : ℝ) • (Erot 5 6 - Erot 7 8)

/-- `J_+`: a generator of the factor `SU(2)_+` of the rotations of `x_1, …, x_4`. -/
noncomputable def chJp : Matrix (Fin 9) (Fin 9) ℝ := (1 / 2 : ℝ) • (Erot 0 1 + Erot 2 3)

/-- `J_-`: a generator of the factor `SU(2)_-` of the rotations of `x_1, …, x_4`. -/
noncomputable def chJm : Matrix (Fin 9) (Fin 9) ℝ := (1 / 2 : ℝ) • (Erot 0 1 - Erot 2 3)

/-- The basis vectors of `ℝ^16`. -/
noncomputable def bv (i : Fin 16) : EuclideanSpace ℝ (Fin 16) := EuclideanSpace.single i 1

/-- An entry of a linear combination of strings. -/
def entry (n N : ℕ) (i j : ℕ) : List (ℕ × ℤ) → ℤ
  | [] => 0
  | (k, c) :: l => (bif j == i ^^^ (k / N % 2 ^ n) then sign n i (k % N) * c else 0) +
      entry n N i j l

theorem eval_apply {n N : ℕ} (l : List (ℕ × ℤ)) (i j : Fin N) :
    eval n N ℝ l i j = entry n N i j l := by
  induction l with
  | nil => simp [entry]
  | cons p l ih =>
    obtain ⟨k, c⟩ := p
    rw [eval_cons, Matrix.add_apply, ih, entry, Int.cast_add, Matrix.smul_apply, key, string_apply]
    congr 1
    by_cases h : j.val = i.val ^^^ (k / N % 2 ^ n)
    · simp [h, mul_comm]
    · simp [h]

theorem bv_dot (X : Matrix (Fin 16) (Fin 16) ℝ) (i j : Fin 16) :
    (bv i).ofLp ⬝ᵥ X *ᵥ (bv j).ofLp = X i j := by
  simp [bv]

/-- The computation for one row of the table (2.3) of the paper. -/
def rowCheck (i : ℕ) (r : ℕ → ℕ → ℤ) : Bool :=
  allBelow 9 fun K => allBelow 9 fun M =>
    wt2 M * entry 4 16 i i (mul 4 16 (mul 4 16 (tab9 K) (tab9 M)) tabGT) == r K M

theorem rotOf_bv {i : Fin 16} {r : ℕ → ℕ → ℤ} (hc : rowCheck i r = true)
    {R : Matrix (Fin 9) (Fin 9) ℝ} (hR : ∀ K M : Fin 9, 2 * R K M = r K M) :
    rotOf Gam wt GamT (bv i).ofLp = R := by
  ext K M
  have h1 := beq_iff_eq.1 (allBelow_iff.1 (allBelow_iff.1 hc K K.2) M M.2)
  refine mul_left_cancel₀ (two_ne_zero' ℝ) ?_
  rw [isGamma_Gam.rotOf_apply, ← mul_assoc, wt2_eq, bv_dot, hR, ← h1, Int.cast_mul, ← eval_apply,
    eval_mul table_Gam.size, eval_mul table_Gam.size, ← GamT_eq_eval, ← Gam_eq_eval,
    ← Gam_eq_eval]

/-- **Formula (2.3) of the paper**, with the common sign `+` for the matrices chosen here:
`R = S - 2 J_+` for `u = e_4`, `ũ = e_6`; `R = S + 2 J_+` for `u' = e_0`, `ũ' = e_2`;
`R = -S + 2 J_-` for `v_+ = e_1`, `ṽ_+ = e_3`; `R = -S - 2 J_-` for `v_- = e_5`, `ṽ_- = e_7`. -/
theorem rotOf_table :
    (∀ i ∈ ({4, 6} : Finset (Fin 16)), rotOf Gam wt GamT (bv i).ofLp = chS - (2 : ℝ) • chJp) ∧
    (∀ i ∈ ({0, 2} : Finset (Fin 16)), rotOf Gam wt GamT (bv i).ofLp = chS + (2 : ℝ) • chJp) ∧
    (∀ i ∈ ({1, 3} : Finset (Fin 16)), rotOf Gam wt GamT (bv i).ofLp = -chS + (2 : ℝ) • chJm) ∧
    ∀ i ∈ ({5, 7} : Finset (Fin 16)), rotOf Gam wt GamT (bv i).ofLp = -chS - (2 : ℝ) • chJm := by
  have h (e₁ e₂ e₃ : ℤ) (i : Fin 16) (hc : rowCheck i (fun K M =>
      e₁ * (erot 5 6 K M - erot 7 8 K M) + e₂ * erot 0 1 K M + e₃ * erot 2 3 K M) = true) :
      rotOf Gam wt GamT (bv i).ofLp = (e₁ : ℝ) • chS + (e₂ / 2 : ℝ) • Erot 0 1 +
        (e₃ / 2 : ℝ) • Erot 2 3 := by
    refine rotOf_bv hc fun K M => ?_
    have h1 : Erot 5 6 K M = erot 5 6 K M := Erot_apply 5 6 K M
    have h2 : Erot 7 8 K M = erot 7 8 K M := Erot_apply 7 8 K M
    have h3 : Erot 0 1 K M = erot 0 1 K M := Erot_apply 0 1 K M
    have h4 : Erot 2 3 K M = erot 2 3 K M := Erot_apply 2 3 K M
    simp only [chS, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, h1, h2, h3,
      h4]
    push_cast
    ring
  refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_⟩ <;>
    simp only [mem_insert, mem_singleton] at hi
  · rw [h 1 (-2) (-2) i (by rcases hi with rfl | rfl <;> decide +kernel), chJp]
    push_cast
    module
  · rw [h 1 2 2 i (by rcases hi with rfl | rfl <;> decide +kernel), chJp]
    push_cast
    module
  · rw [h (-1) 2 (-2) i (by rcases hi with rfl | rfl <;> decide +kernel), chJm]
    push_cast
    module
  · rw [h (-1) (-2) 2 i (by rcases hi with rfl | rfl <;> decide +kernel), chJm]
    push_cast
    module

/-- The first eight basis vectors are in `S_+`. -/
theorem bv_mem_Splus {i : Fin 16} (hi : i.val < 8) : bv i ∈ Splus := by
  have hc : allBelow 8 (fun i => allBelow 16 fun j =>
      entry 4 16 j i tabOm == bif j == i then 1 else 0) = true := by decide +kernel
  rw [mem_Splus, om_eq_eval]
  ext j
  have h1 : (eval 4 16 ℝ tabOm *ᵥ (bv i).ofLp) j = eval 4 16 ℝ tabOm j i := by simp [bv]
  rw [h1, eval_apply, beq_iff_eq.1 (allBelow_iff.1 (allBelow_iff.1 hc i hi) j j.2)]
  by_cases h : j = i
  · simp [bv, h]
  · simp [bv, h, Fin.val_inj]

theorem norm_bv (i : Fin 16) : ‖bv i‖ = 1 := by simp [bv]

theorem inner_bv {i j : Fin 16} (h : i ≠ j) : ⟪bv i, bv j⟫_ℝ = 0 := by
  rw [bv, bv, EuclideanSpace.inner_single_left, PiLp.single_apply, ite_eq_right h, mul_zero]

/-! ### Sums of anticommutators -/

section model

variable {k N : ℕ} {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S]
  (θ : d4Fer k N →ₗ[ℝ] S →L[ℂ] S)

/-- `θ·n(z)` as a multiplication operator, for `n(z) = ∑ K, n_K ⊗ z_K`. -/
noncomputable def d4mul (n : Fin 9 → Fin 16 → ℝ) (φ : d4Bos k N → S) (z : d4Bos k N) : S :=
  θ ((d4 k N).lin n z) (φ z)

/-- The anticommutator `{D_a(h, 0), θ·n}`. -/
noncomputable def d4anti (h : ℝ) (a : Fin 16 → ℝ) (n : Fin 9 → Fin 16 → ℝ) (φ : d4Bos k N → S)
    (z : d4Bos k N) : S :=
  (d4D θ h 0 a).apply (d4mul θ n φ) z + d4mul θ n ((d4D θ h 0 a).apply φ) z

theorem d4J_add (R R' : Matrix (Fin 9) (Fin 9) ℝ) (φ : d4Bos k N → S) (z : d4Bos k N) :
    d4J θ (R + R') φ z = d4J θ R φ z + d4J θ R' φ z := by
  simp only [d4J, FieldContent.J, rotOp, spin_add, spinRep_add, FieldContent.onBos_add,
    FieldContent.onFer_add, map_add, _root_.add_apply]
  module

theorem d4J_smul (c : ℝ) (R : Matrix (Fin 9) (Fin 9) ℝ) (φ : d4Bos k N → S) (z : d4Bos k N) :
    d4J θ (c • R) φ z = c • d4J θ R φ z := by
  simp only [d4J, FieldContent.J, rotOp, spin_smul, spinRep_smul, FieldContent.onBos_smul,
    FieldContent.onFer_smul, map_smul, _root_.smul_apply]
  module

variable {θ}

/-- The sum of anticommutators `∑ r, {D_{a_r}(h, 0), θ·n_r}` for `n_r(z) = ∑ K, c_rK ⊗ z_K`, from
the three identities for the matrices `W_K = ∑ r, c_rK a_rᵗ`. -/
theorem d4_sum_anti (hθ : IsCliffordRep θ) (h : ℝ) {ι : Type*} [Fintype ι]
    {a : ι → EuclideanSpace ℝ (Fin 16)} (ha : ∀ r, a r ∈ Splus) {c : ι → Fin 9 → Fin 16 → ℝ}
    {W : Fin 9 → Matrix (Fin 16) (Fin 16) ℝ}
    (hW : ∀ K, ∑ r, Matrix.vecMulVec (c r K) (a r).ofLp = W K)
    {R : Matrix (Fin 9) (Fin 9) ℝ} (hR : Rᵀ = -R) {M : Matrix (Fin 16) (Fin 16) ℝ}
    {t : Fin 9 → Fin 9 → Fin 9 → ℝ} (hI : Ids Gam W R M t)
    {φ : d4Bos k N → S} (hφ : Differentiable ℝ φ) (z : d4Bos k N) :
    ∑ r, d4anti θ h (a r) (c r) φ z =
      d4J θ R φ z - (Complex.I / 2) • cliffordBilin θ ((d4 k N).onFer (spin M)) (φ z) -
        (h / 12 * ∑ K, ∑ L, ∑ J, t K L J * ⟪(d4Colour k N).tot.br ((d4 k N).bos z K)
          ((d4 k N).bos z L), (d4 k N).bos z J⟫_ℝ) • φ z :=
  FieldContent.sum_anticomm_ids (fun r => d4_compatible (ha r)) isGamma_Gam hθ hW hR hI (hφ z)

theorem sum_vecMulVec_mulVec {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℝ Splus)
    (A : Matrix (Fin 16) (Fin 16) ℝ) :
    ∑ r, Matrix.vecMulVec (A *ᵥ (e r).1.ofLp) (e r).1.ofLp = A * projPlus := by
  rw [← sum_vecMulVec_Splus e, mul_sum]
  exact sum_congr rfl fun r _ => (Matrix.mul_vecMulVec _ _ _).symm

end model

/-! ### The three families of rotations -/

/-- The spinors `∑ K, F_KM Γ_K a`, the columns of `E_a F z`. -/
def nE (F : Matrix (Fin 9) (Fin 9) ℝ) (a : Fin 16 → ℝ) (M : Fin 9) : Fin 16 → ℝ :=
  ∑ K, F K M • Gam K *ᵥ a

/-- `F ∈ so(5)`, the rotations of `x_1, …, x_5`. -/
def IsSo5 (F : Matrix (Fin 9) (Fin 9) ℝ) : Prop :=
  Fᵀ = -F ∧ ∀ K M : Fin 9, 5 ≤ K.val → F K M = 0

/-- `F ∈ su(2)_R`, the factor of the rotations of `y` that acts on `S_+`. -/
def IsSu2R (F : Matrix (Fin 9) (Fin 9) ℝ) : Prop :=
  Fᵀ = -F ∧ (∀ K M : Fin 9, K.val < 5 → F K M = 0) ∧
    F 5 6 = -F 7 8 ∧ F 5 7 = F 6 8 ∧ F 5 8 = -F 6 7

/-- `F ∈ su(2)_L`, the factor of the rotations of `y` that acts trivially on `S_+`. -/
def IsSu2L (F : Matrix (Fin 9) (Fin 9) ℝ) : Prop :=
  Fᵀ = -F ∧ (∀ K M : Fin 9, K.val < 5 → F K M = 0) ∧
    F 5 6 = F 7 8 ∧ F 5 7 = -F 6 8 ∧ F 5 8 = F 6 7

/-- The matrices `N_M = ⅛ ∑ K, F_KM Γ_K + c_M Γ_M S(F)` with `c_M = α` for `M ≤ 5`, `c_M = β` for
`M ≥ 6` (indices of the paper). -/
noncomputable def Nrot (α β : ℝ) (F : Matrix (Fin 9) (Fin 9) ℝ) (M : Fin 9) :
    Matrix (Fin 16) (Fin 16) ℝ :=
  (1 / 8 : ℝ) • ∑ K, F K M • Gam K + (if M.val < 5 then α else β) • (Gam M * spinRep Gam F)

/-- The three identities for the rotation `F`. -/
def RotIds (α β : ℝ) (F : Matrix (Fin 9) (Fin 9) ℝ) : Prop :=
  Ids Gam (fun M => Nrot α β F M * projPlus) F 0 0

section linear

variable {α β : ℝ}

theorem Nrot_add (F F' : Matrix (Fin 9) (Fin 9) ℝ) :
    Nrot α β (F + F') = Nrot α β F + Nrot α β F' := by
  funext M
  simp only [Nrot, Pi.add_apply, Matrix.add_apply, add_smul, sum_add_distrib, spinRep_add, mul_add,
    smul_add]
  abel

theorem Nrot_smul (c : ℝ) (F : Matrix (Fin 9) (Fin 9) ℝ) :
    Nrot α β (c • F) = c • Nrot α β F := by
  funext M
  simp only [Nrot, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul, mul_smul, spinRep_smul,
    Matrix.mul_smul, smul_add, smul_sum, smul_comm c]

theorem RotIds.add {F F' : Matrix (Fin 9) (Fin 9) ℝ} (h : RotIds α β F) (h' : RotIds α β F') :
    RotIds α β (F + F') := by
  have h1 := Ids.add h h'
  rw [add_zero, add_zero] at h1
  rw [RotIds, Nrot_add]
  convert h1 using 1
  funext M
  rw [Pi.add_apply, add_mul, Pi.add_apply]

theorem RotIds.smul (c : ℝ) {F : Matrix (Fin 9) (Fin 9) ℝ} (h : RotIds α β F) :
    RotIds α β (c • F) := by
  have h1 := Ids.smul c h
  rw [smul_zero, smul_zero] at h1
  rw [RotIds, Nrot_smul]
  convert h1 using 1
  funext M
  rw [Pi.smul_apply, Matrix.smul_mul, Pi.smul_apply]

theorem RotIds.zero : RotIds α β 0 := by
  rw [RotIds]
  convert Ids.zero Gam using 1
  funext M
  simp [Nrot, spinRep_zero]

theorem RotIds.sum {ι : Type*} (s : Finset ι) {F : ι → Matrix (Fin 9) (Fin 9) ℝ}
    (h : ∀ i ∈ s, RotIds α β (F i)) : RotIds α β (∑ i ∈ s, F i) :=
  sum_induction F (RotIds α β) (fun _ _ => RotIds.add) RotIds.zero h

end linear

/-- The matrices `320 N_M P` for a rotation with the integer entries `r`; `P` is the projection to
`S_+`, `40 c_M = u M` and `4 S(F) = l`. -/
def listN (u : ℕ → ℤ) (r : ℕ → ℕ → ℤ) (l : List (ℕ × ℤ)) (M : ℕ) : List (ℕ × ℤ) :=
  mul 4 16 (add (smul 20 (sumUpTo 9 fun K => smul (r K M) (tab9 K)))
    (smul (u M) (mul 4 16 (tab9 M) l))) tabPlus

/-- The computation for the rotation with the integer entries `r`. -/
def rotCheck (u : ℕ → ℤ) (r : ℕ → ℕ → ℤ) : Bool :=
  forceList (Table.listS 4 16 9 tab9 r) fun l =>
    Table.idsCheck 4 16 9 tab9 (fun K M => 320 * r K M) [] (fun _ _ _ => 0) (listN u r l)

theorem rotIds_of_check {α β : ℝ} {u : ℕ → ℤ}
    (hu : ∀ M : Fin 9, (u M : ℝ) = 40 * if M.val < 5 then α else β)
    {F : Matrix (Fin 9) (Fin 9) ℝ} {r : ℕ → ℕ → ℤ} (hr : ∀ K M : Fin 9, F K M = r K M)
    (hc : rotCheck u r = true) : RotIds α β F := by
  rw [rotCheck, forceList_eq] at hc
  refine Table.ids table_Gam isGamma_Gam (D := 320) (by norm_num) (fun M => ?_) (fun K M => ?_)
    (by simp) (by simp) hc
  · rw [listN, eval_mul table_Gam.size, eval_add, eval_smul, eval_smul, Table.eval_sumUpTo_fin,
      eval_mul table_Gam.size, Table.eval_listS table_Gam (R := F) (D := 1)
      (fun K M => by simp [hr]), ← Gam_eq_eval, hu, ← two_projPlus, Nrot]
    simp only [eval_smul, ← Gam_eq_eval, ← hr, Matrix.mul_smul, add_mul, Matrix.smul_mul]
    push_cast
    module
  · rw [hr]
    push_cast
    ring

theorem Erot_swap (i j : Fin 9) : Erot j i = -Erot i j := by
  rw [Erot, Erot, neg_sub]

theorem Erot_self (i : Fin 9) : Erot i i = 0 := sub_self _

/-- The three identities for the generators of `so(5)`. -/
theorem rotIds_Erot {i j : Fin 9} (hi : i.val < 5) (hj : j.val < 5) :
    RotIds 0 (1 / 8) (Erot i j) := by
  have hc : allBelow 5 (fun i => allBelow i fun j =>
      rotCheck (fun M => bif M.blt 5 then 0 else 5) (erot i j)) = true := by decide +kernel
  have h1 {i j : Fin 9} (hi : i.val < 5) (hij : j.val < i.val) : RotIds 0 (1 / 8) (Erot i j) :=
    rotIds_of_check (u := fun M => bif M.blt 5 then 0 else 5) (fun M => by
      fin_cases M <;> simp <;> norm_num) (Erot_apply i j)
      (allBelow_iff.1 (allBelow_iff.1 hc i hi) j hij)
  rcases lt_trichotomy i.val j.val with h | h | h
  · rw [Erot_swap, ← neg_one_smul ℝ]
    exact (h1 hj h).smul _
  · rw [Fin.ext h, Erot_self]
    exact RotIds.zero
  · exact h1 hi h

/-- A rotation is a linear combination of the generators. -/
theorem eq_sum_Erot {F : Matrix (Fin 9) (Fin 9) ℝ} (hF : Fᵀ = -F) :
    F = ∑ i, ∑ j, (1 / 2 * F i j) • Erot i j := by
  have h1 (K M : Fin 9) : F M K = -F K M := congrFun (congrFun hF K) M
  ext K M
  simp only [Matrix.sum_apply, Matrix.smul_apply, Erot, Matrix.sub_apply, Matrix.single_apply,
    smul_eq_mul, mul_sub, sum_sub_distrib, ite_and, mul_ite, mul_one, mul_zero, sum_ite_eq',
    sum_ite_irrel, sum_const_zero, mem_univ, ite_true, h1 K M]
  ring

theorem rotIds_so5 {F : Matrix (Fin 9) (Fin 9) ℝ} (hF : IsSo5 F) : RotIds 0 (1 / 8) F := by
  rw [eq_sum_Erot hF.1]
  refine RotIds.sum _ fun i _ => RotIds.sum _ fun j _ => ?_
  by_cases hi : i.val < 5
  · by_cases hj : j.val < 5
    · exact (rotIds_Erot hi hj).smul _
    · have h1 : F i j = 0 := by
        have h2 := congrFun (congrFun hF.1 j) i
        rw [Matrix.transpose_apply, Matrix.neg_apply, hF.2 j i (not_lt.1 hj), neg_zero] at h2
        exact h2
      rw [h1, mul_zero, zero_smul]
      exact RotIds.zero
  · rw [hF.2 i j (not_lt.1 hi), mul_zero, zero_smul]
    exact RotIds.zero

/-- The rotations of `y_6, …, y_9` as linear combinations of six generators. -/
theorem eq_of_isSu2 {ε : ℝ} (hε : ε * ε = 1) {F : Matrix (Fin 9) (Fin 9) ℝ} (hF : Fᵀ = -F)
    (h0 : ∀ K M : Fin 9, K.val < 5 → F K M = 0) (h1 : F 5 6 = ε * F 7 8)
    (h2 : F 5 7 = -ε * F 6 8) (h3 : F 5 8 = ε * F 6 7) :
    F = F 5 6 • (Erot 5 6 + ε • Erot 7 8) + F 5 7 • (Erot 5 7 - ε • Erot 6 8) +
      F 5 8 • (Erot 5 8 + ε • Erot 6 7) := by
  have hs (K M : Fin 9) : F M K = -F K M := congrFun (congrFun hF K) M
  have h1' : F 7 8 = ε * F 5 6 := by rw [h1, ← mul_assoc, hε, one_mul]
  have h2' : F 6 8 = -ε * F 5 7 := by rw [h2, ← mul_assoc, neg_mul_neg, hε, one_mul]
  have h3' : F 6 7 = ε * F 5 8 := by rw [h3, ← mul_assoc, hε, one_mul]
  have hd (K : Fin 9) : F K K = 0 := by linarith [hs K K]
  have h0' (K M : Fin 9) (h : K.val < 5) : F M K = 0 := by rw [hs, h0 K M h, neg_zero]
  have e (K M : Fin 9) : (F 5 6 • (Erot 5 6 + ε • Erot 7 8) + F 5 7 • (Erot 5 7 - ε • Erot 6 8) +
      F 5 8 • (Erot 5 8 + ε • Erot 6 7)) K M =
      F 5 6 * ((erot 5 6 K M : ℝ) + ε * (erot 7 8 K M : ℝ)) +
        F 5 7 * ((erot 5 7 K M : ℝ) - ε * (erot 6 8 K M : ℝ)) +
          F 5 8 * ((erot 5 8 K M : ℝ) + ε * (erot 6 7 K M : ℝ)) := by
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, Erot_apply]
    rfl
  ext K M
  rw [e]
  by_cases hK : K.val < 5
  · rw [h0 K M hK]
    fin_cases K <;> simp [erot] at hK ⊢
  · by_cases hM : M.val < 5
    · rw [h0' M K hM]
      fin_cases M <;> simp [erot] at hM ⊢
    · fin_cases K <;> first
        | exact absurd (by decide) hK
        | fin_cases M <;> first
          | exact absurd (by decide) hM
          | simp [erot, hd, hs 5 6, hs 5 7, hs 5 8, hs 6 7, hs 6 8, hs 7 8, h1', h2', h3', mul_comm]

/-- The integer entries of the generators `E_67 + e E_89`, `E_68 - e E_79`, `E_69 + e E_78` of the
rotations of `y` (indices of the paper). -/
def esu (e : ℤ) (α K M : ℕ) : ℤ :=
  [erot 5 6 K M + e * erot 7 8 K M, erot 5 7 K M - e * erot 6 8 K M,
    erot 5 8 K M + e * erot 6 7 K M].getD α 0

theorem rotIds_su2 {e : ℤ} {ε : ℝ} (he : ε = e) (hε : ε * ε = 1) {α β : ℝ} {u : ℕ → ℤ}
    (hu : ∀ M : Fin 9, (u M : ℝ) = 40 * if M.val < 5 then α else β)
    (hc : (allBelow 3 fun α => rotCheck u (esu e α)) = true) {F : Matrix (Fin 9) (Fin 9) ℝ}
    (hF : Fᵀ = -F) (h0 : ∀ K M : Fin 9, K.val < 5 → F K M = 0) (h1 : F 5 6 = ε * F 7 8)
    (h2 : F 5 7 = -ε * F 6 8) (h3 : F 5 8 = ε * F 6 7) : RotIds α β F := by
  have h4 {G : Matrix (Fin 9) (Fin 9) ℝ} {a : ℕ} (ha : a < 3)
      (hG : ∀ K M : Fin 9, G K M = esu e a K M) : RotIds α β G :=
    rotIds_of_check hu hG (allBelow_iff.1 hc a ha)
  rw [eq_of_isSu2 hε hF h0 h1 h2 h3]
  refine ((RotIds.smul _ (h4 (a := 0) (by decide) fun K M => ?_)).add
    (RotIds.smul _ (h4 (a := 1) (by decide) fun K M => ?_))).add
      (RotIds.smul _ (h4 (a := 2) (by decide) fun K M => ?_))
  all_goals
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, Erot_apply, he,
      esu, List.getD_cons_zero, List.getD_cons_succ]
    push_cast
    rfl

theorem rotIds_su2R {F : Matrix (Fin 9) (Fin 9) ℝ} (hF : IsSu2R F) : RotIds (1 / 10) 0 F := by
  obtain ⟨h, h0, h1, h2, h3⟩ := hF
  exact rotIds_su2 (e := -1) (ε := -1) (by simp) (by norm_num)
    (u := fun M => bif M.blt 5 then 4 else 0) (fun M => by
      fin_cases M <;> simp <;> norm_num) (by decide +kernel) h h0 (by linarith) (by linarith)
      (by linarith)

theorem rotIds_su2L {F : Matrix (Fin 9) (Fin 9) ℝ} (hF : IsSu2L F) : RotIds 0 0 F := by
  obtain ⟨h, h0, h1, h2, h3⟩ := hF
  exact rotIds_su2 (e := 1) (ε := 1) (by simp) (by norm_num) (u := fun _ => 0)
    (fun M => by simp) (by decide +kernel) h h0 (by linarith) (by linarith) (by linarith)

/-! ### Proposition 3.1 (1) -/

section proposition

variable {k N : ℕ} {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S]
  {θ : d4Fer k N →ₗ[ℝ] S →L[ℂ] S}

theorem Nrot_mulVec (α β : ℝ) (F : Matrix (Fin 9) (Fin 9) ℝ) (a : Fin 16 → ℝ) (M : Fin 9) :
    Nrot α β F M *ᵥ a = (1 / 8 : ℝ) • nE F a M +
      (if M.val < 5 then α else β) • (Gam M * spinRep Gam F) *ᵥ a := by
  simp only [Nrot, nE, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.sum_mulVec]

theorem sum_anti_of_rotIds (hθ : IsCliffordRep θ) (h : ℝ) {α β : ℝ} {F : Matrix (Fin 9) (Fin 9) ℝ}
    (hF : Fᵀ = -F) (hI : RotIds α β F) {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℝ Splus)
    {φ : d4Bos k N → S} (hφ : Differentiable ℝ φ) (z : d4Bos k N) :
    ∑ r, d4anti θ h (e r).1 (fun M => Nrot α β F M *ᵥ (e r).1.ofLp) φ z = d4J θ F φ z := by
  rw [d4_sum_anti hθ h (fun r => (e r).2) (fun K => sum_vecMulVec_mulVec e _) hF hI hφ z]
  simp [spin_zero, FieldContent.onFer, cliffordBilin]

/-- **Proposition 3.1 (1) for `F ∈ so(5)`**: `∑ a, {D_a(h, 0), θ·n_a} = J(F)` with
`n_a = ⅛ E_a F z + ⅛ E_{S(F)a} y`; the sum is over an orthonormal basis of `S_+`. The identity holds
on all differentiable functions. -/
theorem prop_3_1_1_so5 (hθ : IsCliffordRep θ) (h : ℝ) {F : Matrix (Fin 9) (Fin 9) ℝ}
    (hF : IsSo5 F) {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℝ Splus) {φ : d4Bos k N → S}
    (hφ : Differentiable ℝ φ) (z : d4Bos k N) :
    ∑ r, d4anti θ h (e r).1 (fun M => (1 / 8 : ℝ) • nE F (e r).1 M +
      if 5 ≤ M.val then (1 / 8 : ℝ) • (Gam M * spinRep Gam F) *ᵥ (e r).1.ofLp else 0) φ z =
    d4J θ F φ z := by
  rw [← sum_anti_of_rotIds hθ h hF.1 (rotIds_so5 hF) e hφ z]
  refine sum_congr rfl fun r _ => ?_
  congr 1
  funext M
  rw [Nrot_mulVec]
  split_ifs with h1 h2 h2
  · omega
  · rfl
  · rw [zero_smul]
  · omega

/-- **Proposition 3.1 (1) for `F ∈ su(2)_R`**: `∑ a, {D_a(h, 0), θ·n_a} = J(F)` with
`n_a = ⅛ E_a F z + (1/10) E_{S(F)a} x`. -/
theorem prop_3_1_1_su2R (hθ : IsCliffordRep θ) (h : ℝ) {F : Matrix (Fin 9) (Fin 9) ℝ}
    (hF : IsSu2R F) {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℝ Splus) {φ : d4Bos k N → S}
    (hφ : Differentiable ℝ φ) (z : d4Bos k N) :
    ∑ r, d4anti θ h (e r).1 (fun M => (1 / 8 : ℝ) • nE F (e r).1 M +
      if M.val < 5 then (1 / 10 : ℝ) • (Gam M * spinRep Gam F) *ᵥ (e r).1.ofLp else 0) φ z =
    d4J θ F φ z := by
  rw [← sum_anti_of_rotIds hθ h hF.1 (rotIds_su2R hF) e hφ z]
  refine sum_congr rfl fun r _ => ?_
  congr 1
  funext M
  rw [Nrot_mulVec]
  split_ifs with h1
  · rfl
  · rw [zero_smul]

/-- **Proposition 3.1 (1) for `F ∈ su(2)_L`**: `∑ a, {D_a(h, 0), θ·n_a} = J(F)` with
`n_a = ⅛ E_a F z`. -/
theorem prop_3_1_1_su2L (hθ : IsCliffordRep θ) (h : ℝ) {F : Matrix (Fin 9) (Fin 9) ℝ}
    (hF : IsSu2L F) {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℝ Splus) {φ : d4Bos k N → S}
    (hφ : Differentiable ℝ φ) (z : d4Bos k N) :
    ∑ r, d4anti θ h (e r).1 (fun M => (1 / 8 : ℝ) • nE F (e r).1 M) φ z = d4J θ F φ z := by
  rw [← sum_anti_of_rotIds hθ h hF.1 (rotIds_su2L hF) e hφ z]
  refine sum_congr rfl fun r _ => ?_
  congr 1
  funext M
  rw [Nrot_mulVec, ite_self, zero_smul, add_zero]

/-! ### Proposition 3.1 (2) -/

/-- The spinors of `n_a(x) = ¾ ∑_{i ≤ 4} I Γ_5 Γ_i a ⊗ x_i + 3 I a ⊗ x_5`. -/
noncomputable def nTwo (a : Fin 16 → ℝ) (M : Fin 9) : Fin 16 → ℝ :=
  if M.val < 4 then (3 / 4 : ℝ) • (GamI * Gam 4 * Gam M) *ᵥ a else
    if M.val = 4 then (3 : ℝ) • GamI *ᵥ a else 0

/-- The matrices of `n_a(x)`. -/
noncomputable def matTwo (M : Fin 9) : Matrix (Fin 16) (Fin 16) ℝ :=
  if M.val < 4 then (3 / 4 : ℝ) • (GamI * Gam 4 * Gam M) else
    if M.val = 4 then (3 : ℝ) • GamI else 0

theorem matTwo_mulVec (a : Fin 16 → ℝ) (M : Fin 9) : matTwo M *ᵥ a = nTwo a M := by
  rw [matTwo, nTwo]
  split_ifs
  · rw [Matrix.smul_mulVec]
  · rw [Matrix.smul_mulVec]
  · rw [Matrix.zero_mulVec]

/-- The table of `I`. -/
def tabGI : List (ℕ × ℤ) := mul 4 16 (tab9 7) (tab9 8)

theorem GamI_eq_eval : GamI = eval 4 16 ℝ tabGI := by
  rw [tabGI, eval_mul table_Gam.size, GamI, Gam_eq_eval, Gam_eq_eval]
  rfl

/-- The matrices `8 N_M P` of `n_a(x)`. -/
def listTwo (M : ℕ) : List (ℕ × ℤ) :=
  mul 4 16 (bif M.blt 4 then smul 3 (mul 4 16 (mul 4 16 tabGI (tab9 4)) (tab9 M)) else
    bif M == 4 then smul 12 tabGI else []) tabPlus

theorem ids_two : Ids Gam (fun M => matTwo M * projPlus) 0 ((12 : ℝ) • (GamT * projPlus))
    fun K L M => 4 * ((altSum cub9 K L M : ℤ) : ℝ) := by
  refine Table.ids table_Gam isGamma_Gam (D := 8) (w := listTwo) (r := fun _ _ => 0)
    (m := smul 48 (mul 4 16 tabGT tabPlus)) (c' := fun K L M => 32 * altSum cub9 K L M)
    (by norm_num) (fun M => ?_) (by simp) ?_ (fun K L M => by push_cast; ring) (by decide +kernel)
  · rw [listTwo, eval_mul table_Gam.size, ← two_projPlus, matTwo]
    have h0 : (M.val.blt 4 = true) = (M.val < 4) := Nat.blt_eq
    rcases lt_trichotomy M.val 4 with h1 | h1 | h1
    · rw [h0.mpr h1]
      simp only [Bool.cond_true, h1, ite_true, eval_smul, eval_mul table_Gam.size,
        ← GamI_eq_eval, ← Gam_eq_eval, Matrix.smul_mul, Matrix.mul_smul]
      have h2 : eval 4 16 ℝ (tab9 4) = Gam 4 := (Gam_eq_eval 4).symm
      rw [h2]
      push_cast
      module
    · rw [h1]
      simp only [show Nat.blt 4 4 = false from rfl, Bool.cond_false, beq_self_eq_true,
        Bool.cond_true, lt_irrefl, ite_false, ite_true, eval_smul, ← GamI_eq_eval, Matrix.smul_mul,
        Matrix.mul_smul]
      push_cast
      module
    · rw [Bool.eq_false_iff.2 fun h => absurd (h0.mp h) (not_lt.2 h1.le), beq_false_of_ne h1.ne',
        ite_eq_right (not_lt.2 h1.le), ite_eq_right h1.ne']
      simp
  · rw [eval_smul, eval_mul table_Gam.size, ← GamT_eq_eval, ← two_projPlus, Matrix.mul_smul]
    push_cast
    module

/-- **Proposition 3.1 (2)**: `H' = ⅛ ∑ a, {D_a(h, 0), θ·n_a(x)}` with
`n_a(x) = ¾ ∑_{i ≤ 4} I Γ_5 Γ_i a ⊗ x_i + 3 I a ⊗ x_5`. The identity holds on all differentiable
functions. -/
theorem prop_3_1_2 (hθ : IsCliffordRep θ) (h : ℝ) {ι : Type*} [Fintype ι]
    (e : OrthonormalBasis ι ℝ Splus) {φ : d4Bos k N → S} (hφ : Differentiable ℝ φ)
    (z : d4Bos k N) :
    d4H1 θ h φ z = (1 / 8 : ℝ) • ∑ r, d4anti θ h (e r).1 (nTwo (e r).1) φ z := by
  have h1 := d4_sum_anti hθ h (fun r => (e r).2) (fun K => sum_vecMulVec_mulVec e (matTwo K))
    (R := 0) (by simp) ids_two hφ z
  simp only [matTwo_mulVec] at h1
  have h2 : d4J θ 0 φ z = 0 := by
    have h3 := d4J_smul θ 0 0 φ z
    rwa [zero_smul, zero_smul] at h3
  have h3 := sum_altSum_cub9
    (τ := fun K L M => ⟪(d4Colour k N).tot.br ((d4 k N).bos z K) ((d4 k N).bos z L),
      (d4 k N).bos z M⟫_ℝ) (fun K L M => (d4Colour k N).tot.inner_br_swap _ _ _)
    (fun K L M => by rw [(d4Colour k N).tot.inner_br, real_inner_comm])
  simp only [mul_assoc, ← mul_sum] at h1
  rw [h3, inner_tot_br z (by decide) (by decide), inner_tot_br z (by decide) (by decide), h2,
    spin_smul, FieldContent.onFer_smul, map_smul] at h1
  have h4 : muF z 0 = (d4Colour k N).mom (yF z 5) (yF z 6) -
      (d4Colour k N).mom (yF z 7) (yF z 8) := rfl
  refine Eq.trans ?_ (congrArg ((1 / 8 : ℝ) • ·) h1).symm
  rw [d4H1, d4U3, h4, inner_sub_right]
  simp only [_root_.smul_apply, ← Complex.coe_smul (E := S)]
  push_cast
  module

theorem dot_Gam (K : Fin 9) (u v : Fin 16 → ℝ) : Gam K *ᵥ u ⬝ᵥ Gam K *ᵥ v = u ⬝ᵥ v := by
  rw [mulVec_dot_mulVec, isGamma_Gam.symm, isGamma_Gam.mul_self, Matrix.one_mulVec]

theorem dot_GamI (u v : Fin 16 → ℝ) : GamI *ᵥ u ⬝ᵥ GamI *ᵥ v = u ⬝ᵥ v := by
  rw [GamI, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, dot_Gam, dot_Gam]

/-- The scalar products of the spinors of `n_a(x)`. -/
theorem nTwo_dot {a : Fin 16 → ℝ} (ha : a ⬝ᵥ a = 1) (K L : Fin 9) :
    nTwo a K ⬝ᵥ nTwo a L =
      if K = L then (if K.val < 4 then 9 / 16 else if K.val = 4 then 9 else 0) else 0 := by
  have h1 (K : Fin 9) (hK : K.val < 4) :
      nTwo a K = (3 / 4 : ℝ) • GamI *ᵥ (Gam 4 *ᵥ (Gam K *ᵥ a)) := by
    rw [nTwo, ite_eq_left hK, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  have h2 (K : Fin 9) (hK : K.val = 4) :
      nTwo a K = (3 : ℝ) • GamI *ᵥ (Gam 4 *ᵥ (Gam 4 *ᵥ a)) := by
    rw [nTwo, ite_eq_right (by omega), ite_eq_left hK, Matrix.mulVec_mulVec _ (Gam 4) (Gam 4),
      isGamma_Gam.mul_self, Matrix.one_mulVec]
  have h3 (K : Fin 9) (hK : 4 < K.val) : nTwo a K = 0 := by
    rw [nTwo, ite_eq_right (by omega), ite_eq_right (by omega)]
  have h4 (c c' : ℝ) (K L : Fin 9) : (c • GamI *ᵥ (Gam 4 *ᵥ (Gam K *ᵥ a))) ⬝ᵥ
      (c' • GamI *ᵥ (Gam 4 *ᵥ (Gam L *ᵥ a))) = if K = L then c * c' else 0 := by
    rw [smul_dotProduct, dotProduct_smul, dot_GamI, dot_Gam, isGamma_Gam.dot_mulVec, ha]
    split_ifs <;> simp
  rcases lt_trichotomy K.val 4 with hK | hK | hK <;> rcases lt_trichotomy L.val 4 with hL | hL | hL
  · rw [h1 K hK, h1 L hL, h4, ite_eq_left hK]
    norm_num
  · rw [h1 K hK, h2 L hL, h4, ite_eq_right fun h => ?_, ite_eq_right fun h => ?_]
    · rw [h] at hK
      omega
    · rw [h] at hK
      exact absurd hK (by decide)
  · rw [h3 L hL, dotProduct_zero, ite_eq_right fun h => ?_]
    rw [h] at hK
    omega
  · rw [h2 K hK, h1 L hL, h4, ite_eq_right fun h => ?_, ite_eq_right fun h => ?_]
    · rw [h] at hK
      omega
    · rw [← h] at hL
      exact absurd hL (by decide)
  · rw [h2 K hK, h2 L hL, h4, ite_eq_left rfl, ite_eq_left (Fin.ext (hK.trans hL.symm)),
      ite_eq_right (by omega), ite_eq_left hK]
    norm_num
  · rw [h3 L hL, dotProduct_zero, ite_eq_right fun h => ?_]
    rw [h] at hK
    omega
  all_goals
    rw [h3 K hK, zero_dotProduct, ite_eq_right (c := K.val < 4) (by omega),
      ite_eq_right (c := K.val = 4) (by omega), ite_self]

theorem projPlus_mul_matTwo (M : Fin 9) : projPlus * matTwo M = matTwo M * projPlus := by
  have hI : projPlus * GamI = GamI * projPlus := by
    rw [GamI, ← mul_assoc, projPlus_mul_Gam' (by decide), sub_mul, mul_assoc (Gam 7),
      projPlus_mul_Gam' (by decide)]
    noncomm_ring
  rw [matTwo]
  split_ifs with h
  · rw [Matrix.mul_smul, Matrix.smul_mul, ← mul_assoc, ← mul_assoc, hI, mul_assoc GamI,
      projPlus_mul_Gam (by decide), mul_assoc _ (Gam M), ← projPlus_mul_Gam (K := M) (by omega)]
    simp only [mul_assoc]
  · rw [Matrix.mul_smul, Matrix.smul_mul, hI]
  · rw [mul_zero, zero_mul]

/-- **The norm in Proposition 3.1 (2)**: `|n_a(x)|² = (9/16) |(x_1, …, x_4)|² + 9 |x_5|²`. -/
theorem prop_3_1_2_norm {a : EuclideanSpace ℝ (Fin 16)} (ha : a ∈ Splus) (ha1 : ‖a‖ = 1)
    (z : d4Bos k N) : ‖(d4 k N).lin (nTwo a) z‖ ^ 2 =
      9 / 16 * ∑ K : Fin 9, (if K.val < 4 then ‖xF z K‖ ^ 2 else 0) + 9 * ‖xF z 4‖ ^ 2 := by
  have h0 (M : Fin 9) (hM : ¬M.val < 5) : nTwo a.ofLp M = 0 := by
    rw [nTwo, ite_eq_right (by omega), ite_eq_right (by omega)]
  have h1 : vertex (nTwo a.ofLp) ((d4 k N).bos z) ∈ Set.range (d4 k N).fer := by
    have hp (K : Fin 9) : K ∈ (d4Grading k N).p ↔ K.val < 5 := by simp [d4Grading]
    refine Grading.mem_range_fer.2 (Grading.vertex_mem (fun K _ => ?_) (fun K hK => ?_)
      (fun L hL => ?_) z.2)
    · change projPlus *ᵥ nTwo a.ofLp K = nTwo a.ofLp K
      rw [← matTwo_mulVec, Matrix.mulVec_mulVec, projPlus_mul_matTwo, ← Matrix.mulVec_mulVec,
        mem_Splus_iff.1 ha]
    · rw [h0 K (mt (hp K).2 hK), Matrix.mulVec_zero]
    · rw [h0 L (mt (hp L).2 hL), Matrix.mulVec_zero]
      refine (sum_eq_zero fun M _ => ?_).symm
      by_cases hM : M.val < 5
      · rw [(d4_adapted (k := k) (N := N)).J_eq_zero' ((hp M).2 hM), zero_smul]
      · rw [h0 M hM, smul_zero]
  have h2 : ‖(d4 k N).lin (nTwo a) z‖ = ‖vertex (nTwo a.ofLp) ((d4 k N).bos z)‖ := by
    rw [← (d4 k N).fer.norm_map, FieldContent.lin_apply, (d4 k N).fer_toFer h1]
  have h3 (K : Fin 9) (hK : K.val < 5) : ‖(d4 k N).bos z K‖ ^ 2 = ‖xF z K‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    change ‖xF z K‖ ^ 2 + ‖yF z K‖ ^ 2 = _
    rw [yF_eq_zero z hK, norm_zero]
    ring
  have h4 (K : Fin 9) : (if K.val < 4 then 9 / 16 else if K.val = 4 then 9 else 0) *
      ‖(d4 k N).bos z K‖ ^ 2 = 9 / 16 * (if K.val < 4 then ‖xF z K‖ ^ 2 else 0) +
        if K = 4 then 9 * ‖xF z K‖ ^ 2 else 0 := by
    rcases lt_trichotomy K.val 4 with hK | hK | hK
    · rw [ite_eq_left hK, ite_eq_left hK, h3 K (by omega),
        ite_eq_right fun h => absurd (h ▸ hK) (by decide), add_zero]
    · rw [ite_eq_right (by omega), ite_eq_left hK, h3 K (by omega), ite_eq_right (by omega),
        ite_eq_left (Fin.ext hK), mul_zero, zero_add]
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right fun h => absurd (h ▸ hK) (by decide), zero_mul, mul_zero, add_zero]
  rw [h2, norm_sq_vertex _ (nTwo_dot (dot_self_of_norm_eq_one ha1))]
  simp only [h4, sum_add_distrib, ← mul_sum, sum_ite_eq', mem_univ, ite_true]

/-- The bound `|n_a(x)|² ≤ 9 |x|²`. -/
theorem prop_3_1_2_norm_le {a : EuclideanSpace ℝ (Fin 16)} (ha : a ∈ Splus) (ha1 : ‖a‖ = 1)
    (z : d4Bos k N) : ‖(d4 k N).lin (nTwo a) z‖ ^ 2 ≤ 9 * ∑ K, ‖xF z K‖ ^ 2 := by
  rw [prop_3_1_2_norm ha ha1, mul_sum, mul_sum]
  have h1 : ∑ K : Fin 9, (9 / 16 * (if K.val < 4 then ‖xF z K‖ ^ 2 else 0) +
      if K = 4 then 9 * ‖xF z K‖ ^ 2 else 0) ≤ ∑ K : Fin 9, 9 * ‖xF z K‖ ^ 2 := by
    refine sum_le_sum fun K _ => ?_
    have h2 : 0 ≤ ‖xF z K‖ ^ 2 := by positivity
    by_cases h3 : K.val < 4
    · rw [ite_eq_left h3, ite_eq_right fun h => absurd (h ▸ h3) (by decide)]
      linarith
    · rw [ite_eq_right h3]
      split_ifs <;> linarith
  rw [sum_add_distrib, sum_ite_eq', ite_eq_left (mem_univ _)] at h1
  exact h1

end proposition

end LeanD0D4
