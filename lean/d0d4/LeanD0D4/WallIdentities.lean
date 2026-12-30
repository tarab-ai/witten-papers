/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import LeanD0D4.WallInvariants

/-!
# Rotations and the mass term as anticommutators at the wall

Context (true and complete): pure mathematics and mathematical physics, formal proofs in Lean 4 of
operator identities for matrix models. Nothing here concerns cryptography or security.

Lemma 2.1 of the paper for the `O(k)` model, for all `k`, `N_f` and `h`.

  * `wmul`, `wanti`        the operator `θ·n(z)`, the anticommutator `{D_a(h, 0), θ·n}`
  * `IsSo8`                `F ∈ so(8)`, the rotations of the eight matrices `X`
  * `wall_lemma_2_1_1`     part (1): `J(F) = ∑ a ∈ 𝒮, {D_a(h, 0), θ·n_a}` with
                           `n_a = ⅛ E_a F X + ½ Γ_5 S(F) a ⊗ x_5`
  * `wall_lemma_2_1_2`     part (2): `H' = ∑ a ∈ 𝒮_4, {D_a(h, 0), θ·n_a}` with
                           `n_a = -(3/16) ∑_{i ≤ 4} I Γ_i a ⊗ x_i + ¾ I a ⊗ x_5`

The identities between matrices of size 16 are finite computations in the kernel; in (1) for the
28 generators of `so(8)`.

Paper: papers/e8-wall, Lemma 2.1.

## What is assumed

Nothing. The fermions `θ`, `χ` together are a representation of the Clifford relations; it exists,
see `WallInvariants`.

## Differences to the paper

  * Both identities hold on all differentiable functions, not only on invariant ones.
  * `F ∈ so(8)` is an antisymmetric `9 × 9` matrix whose row for `x_5` is `0`. Then `F z` contains
    only the fields `X`, and `E_a F z = E_a F X`.
  * One family of matrices `Γ_K` is fixed; see `WallSquare`.
  * The indices `0, …, 8` stand for `1, …, 9` in the paper.
-/

open Finset InnerProductSpace PauliString
open scoped Matrix

namespace LeanD0D4

/-! ### The matrices of part (1) -/

/-- `F ∈ so(8)`, the rotations of `x_1, …, x_4, y_6, …, y_9`. -/
def IsSo8 (F : Matrix (Fin 9) (Fin 9) ℝ) : Prop := Fᵀ = -F ∧ ∀ M, F 4 M = 0

/-- The matrices `N_M = ⅛ ∑ K, F_KM Γ_K` for `M ≠ 5` and `N_5 = ½ Γ_5 S(F)` (indices of the paper),
times the projection to `𝒮`. -/
noncomputable def matWallOne : Matrix (Fin 9) (Fin 9) ℝ →ₗ[ℝ] Fin 9 → Matrix (Fin 16) (Fin 16) ℝ
    where
  toFun F M := ((1 / 8 : ℝ) • ∑ K, F K M • Gam K +
    (if M = 4 then (1 / 2 : ℝ) else 0) • (Gam 4 * spinRep Gam F)) * projFive
  map_add' F F' := by
    funext M
    simp only [Pi.add_apply, Matrix.add_apply, add_smul, sum_add_distrib, spinRep_add, mul_add,
      smul_add, add_mul]
    abel
  map_smul' c F := by
    funext M
    simp only [Pi.smul_apply, Matrix.smul_apply, smul_eq_mul, mul_smul, spinRep_smul,
      Matrix.mul_smul, ← smul_sum, smul_comm _ c, ← smul_add, Matrix.smul_mul, RingHom.id_apply]

/-- The matrices `320 N_M P` for a rotation with the integer entries `r`; `4 S(F) = l`. -/
def listWallOne (r : ℕ → ℕ → ℤ) (l : List (ℕ × ℤ)) (M : ℕ) : List (ℕ × ℤ) :=
  mul 4 16 (add (smul 20 (sumUpTo 9 fun K => smul (r K M) (tab9 K)))
    (smul (bif M == 4 then 20 else 0) (mul 4 16 (tab9 4) l))) tabFive

/-- The computation for the rotation with the integer entries `r`. -/
def wallCheck (r : ℕ → ℕ → ℤ) : Bool :=
  forceList (Table.listS 4 16 9 tab9 r) fun l =>
    Table.idsCheck 4 16 9 tab9 (fun K M => 320 * r K M) [] (fun _ _ _ => 0) (listWallOne r l)

theorem ids_of_wallCheck {F : Matrix (Fin 9) (Fin 9) ℝ} {r : ℕ → ℕ → ℤ}
    (hr : ∀ K M : Fin 9, F K M = r K M) (hc : wallCheck r = true) :
    Ids Gam (matWallOne F) F 0 0 := by
  rw [wallCheck, forceList_eq] at hc
  refine Table.ids table_Gam isGamma_Gam (D := 320) (by norm_num) (fun M => ?_) (fun K M => ?_)
    (by simp) (by simp) hc
  · have h1 : ((bif M.val == 4 then 20 else 0 : ℤ) : ℝ) =
        40 * if M = 4 then (1 / 2 : ℝ) else 0 := by
      by_cases h : M = 4
      · subst h
        norm_num
      · have h' : M.val ≠ 4 := fun h' => h (Fin.ext h')
        rw [beq_false_of_ne h', ite_eq_right h]
        simp
    have h2 : eval 4 16 ℝ (tab9 4) = Gam 4 := (Gam_eq_eval 4).symm
    rw [listWallOne, eval_mul table_Gam.size, eval_add, eval_smul, eval_smul,
      Table.eval_sumUpTo_fin, eval_mul table_Gam.size, Table.eval_listS table_Gam (R := F) (D := 1)
      (fun K M => by simp [hr]), h1, h2, ← two_projFive]
    simp only [eval_smul, ← Gam_eq_eval, ← hr, Matrix.mul_smul, add_mul, Matrix.smul_mul,
      matWallOne, LinearMap.coe_mk, AddHom.coe_mk]
    push_cast
    module
  · rw [hr]
    push_cast
    ring

/-- The three identities for the 28 generators of `so(8)`. -/
theorem ids_Erot_wall {i j : Fin 9} (hi : i ≠ 4) (hj : j ≠ 4) :
    Ids Gam (matWallOne (Erot i j)) (Erot i j) 0 0 := by
  have hc : allBelow 9 (fun i => allBelow i fun j => i == 4 || (j == 4 || wallCheck (erot i j))) =
      true := by decide +kernel
  have h1 {i j : Fin 9} (hi : i ≠ 4) (hj : j ≠ 4) (hij : j.val < i.val) :
      Ids Gam (matWallOne (Erot i j)) (Erot i j) 0 0 := by
    have h2 := allBelow_iff.1 (allBelow_iff.1 hc i i.2) j hij
    have hi' : i.val ≠ 4 := fun h => hi (Fin.ext h)
    have hj' : j.val ≠ 4 := fun h => hj (Fin.ext h)
    rw [beq_false_of_ne hi', beq_false_of_ne hj', Bool.false_or, Bool.false_or] at h2
    exact ids_of_wallCheck (Erot_apply i j) h2
  rcases lt_trichotomy i.val j.val with h | h | h
  · have h2 := (h1 hj hi h).smul (-1)
    rwa [← map_smul, neg_one_smul, ← Erot_swap, smul_zero, smul_zero] at h2
  · rw [Fin.ext h, Erot_self, map_zero]
    exact Ids.zero Gam
  · exact h1 hi hj h

/-- **The three identities for `F ∈ so(8)`.** -/
theorem ids_wall_one {F : Matrix (Fin 9) (Fin 9) ℝ} (hF : IsSo8 F) :
    Ids Gam (matWallOne F) F 0 0 := by
  have hadd (G G' : Matrix (Fin 9) (Fin 9) ℝ) (h : Ids Gam (matWallOne G) G 0 0)
      (h' : Ids Gam (matWallOne G') G' 0 0) : Ids Gam (matWallOne (G + G')) (G + G') 0 0 := by
    have h1 := h.add h'
    rwa [← map_add, add_zero, add_zero] at h1
  have h0 : Ids Gam (matWallOne 0) 0 0 0 := by
    rw [map_zero]
    exact Ids.zero Gam
  have hsum {ι : Type} (s : Finset ι) (G : ι → Matrix (Fin 9) (Fin 9) ℝ)
      (h : ∀ i ∈ s, Ids Gam (matWallOne (G i)) (G i) 0 0) :
      Ids Gam (matWallOne (∑ i ∈ s, G i)) (∑ i ∈ s, G i) 0 0 :=
    sum_induction G (fun G => Ids Gam (matWallOne G) G 0 0) hadd h0 h
  have h4 (j : Fin 9) : F j 4 = 0 := by
    have h := congrFun (congrFun hF.1 4) j
    rw [Matrix.transpose_apply, Matrix.neg_apply, hF.2 j, neg_zero] at h
    exact h
  rw [eq_sum_Erot hF.1]
  refine hsum _ _ fun i _ => hsum _ _ fun j _ => ?_
  by_cases hi : i = 4
  · rw [hi, hF.2 j, mul_zero, zero_smul]
    exact h0
  by_cases hj : j = 4
  · rw [hj, h4 i, mul_zero, zero_smul]
    exact h0
  have h1 := (ids_Erot_wall hi hj).smul (1 / 2 * F i j)
  rwa [← map_smul, smul_zero, smul_zero] at h1

/-! ### The matrices of part (2) -/

/-- The spinors of `n_a = -(3/16) ∑_{i ≤ 4} I Γ_i a ⊗ x_i + ¾ I a ⊗ x_5`. -/
noncomputable def nWallTwo (a : Fin 16 → ℝ) (M : Fin 9) : Fin 16 → ℝ :=
  if M.val < 4 then (-(3 / 16) : ℝ) • (GamI * Gam M) *ᵥ a else
    if M.val = 4 then (3 / 4 : ℝ) • GamI *ᵥ a else 0

/-- The matrices of `n_a`. -/
noncomputable def matWallTwo (M : Fin 9) : Matrix (Fin 16) (Fin 16) ℝ :=
  if M.val < 4 then (-(3 / 16) : ℝ) • (GamI * Gam M) else
    if M.val = 4 then (3 / 4 : ℝ) • GamI else 0

theorem matWallTwo_mulVec (a : Fin 16 → ℝ) (M : Fin 9) : matWallTwo M *ᵥ a = nWallTwo a M := by
  rw [matWallTwo, nWallTwo]
  split_ifs
  · rw [Matrix.smul_mulVec]
  · rw [Matrix.smul_mulVec]
  · rw [Matrix.zero_mulVec]

/-- The matrices `64 N_M P` of `n_a`. -/
def listWallTwo (M : ℕ) : List (ℕ × ℤ) :=
  mul 4 16 (bif M.blt 4 then smul (-3) (mul 4 16 tabGI (tab9 M)) else
    bif M == 4 then smul 12 tabGI else []) (mul 4 16 tabFive tabPlus)

/-- **The three identities for `H'`.** -/
theorem ids_wall_two : Ids Gam (fun M => matWallTwo M * projFour) 0
    ((3 / 2 : ℝ) • (GamT * projPlus)) fun K L M => 1 / 2 * ((altSum cub9 K L M : ℤ) : ℝ) := by
  refine Table.ids table_Gam isGamma_Gam (D := 64) (w := listWallTwo) (r := fun _ _ => 0)
    (m := smul 48 (mul 4 16 tabGT tabPlus)) (c' := fun K L M => 32 * altSum cub9 K L M)
    (by norm_num) (fun M => ?_) (by simp) ?_ (fun K L M => by push_cast; ring) (by decide +kernel)
  · rw [listWallTwo, eval_mul table_Gam.size, ← four_projFour, matWallTwo]
    have h0 : (M.val.blt 4 = true) = (M.val < 4) := Nat.blt_eq
    rcases lt_trichotomy M.val 4 with h1 | h1 | h1
    · rw [h0.mpr h1]
      simp only [Bool.cond_true, h1, ite_true, eval_smul, eval_mul table_Gam.size,
        ← GamI_eq_eval, ← Gam_eq_eval, Matrix.smul_mul, Matrix.mul_smul]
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

/-! ### Lemma 2.1 -/

section model

variable {k Nf : ℕ} {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S]
  (Θ : WithLp 2 (wallFer k × Chi k Nf) →ₗ[ℝ] S →L[ℂ] S)

/-- `θ·n(z)` as a multiplication operator, for `n(z) = ∑ K, n_K ⊗ z_K`. -/
noncomputable def wmul (n : Fin 9 → Fin 16 → ℝ) (φ : wallBos k → S) (z : wallBos k) : S :=
  wθ Θ ((wallF k).lin n z) (φ z)

/-- The anticommutator `{D_a(h, 0), θ·n}`. -/
noncomputable def wanti (h : ℝ) (a : Fin 16 → ℝ) (n : Fin 9 → Fin 16 → ℝ) (φ : wallBos k → S)
    (z : wallBos k) : S :=
  (wD Θ h 0 a).apply (wmul Θ n φ) z + wmul Θ n ((wD Θ h 0 a).apply φ) z

variable {Θ}

/-- The sum of anticommutators from the three identities for the matrices `W_K = ∑ r, c_rK a_rᵗ`. -/
theorem wall_sum_anti (hΘ : IsCliffordRep Θ) (h : ℝ) {ι : Type*} [Fintype ι]
    {a : ι → EuclideanSpace ℝ (Fin 16)} (ha : ∀ r, a r ∈ Swall) {c : ι → Fin 9 → Fin 16 → ℝ}
    {W : Fin 9 → Matrix (Fin 16) (Fin 16) ℝ}
    (hW : ∀ K, ∑ r, Matrix.vecMulVec (c r K) (a r).ofLp = W K)
    {R : Matrix (Fin 9) (Fin 9) ℝ} (hR : Rᵀ = -R) {M : Matrix (Fin 16) (Fin 16) ℝ}
    {t : Fin 9 → Fin 9 → Fin 9 → ℝ} (hI : Ids Gam W R M t)
    {φ : wallBos k → S} (hφ : Differentiable ℝ φ) (z : wallBos k) :
    ∑ r, wanti Θ h (a r) (c r) φ z =
      wJ Θ R φ z - (Complex.I / 2) • cliffordBilin (wθ Θ) ((wallF k).onFer (spin M)) (φ z) -
        (h / 12 * ∑ K, ∑ L, ∑ J, t K L J * ⟪(wallColour k).tot.br ((wallF k).bos z K)
          ((wallF k).bos z L), (wallF k).bos z J⟫_ℝ) • φ z :=
  FieldContent.sum_anticomm_ids (fun r => wall_compatible (ha r)) isGamma_Gam (isCliffordRep_wθ hΘ)
    hW hR hI (hφ z)

/-- **Lemma 2.1 (1)**: `J(F) = ∑ a, {D_a(h, 0), θ·n_a}` for `F ∈ so(8)`, with
`n_a = ⅛ E_a F X + ½ Γ_5 S(F) a ⊗ x_5`; the sum is over an orthonormal basis of `𝒮`. The identity
holds on all differentiable functions. -/
theorem wall_lemma_2_1_1 (hΘ : IsCliffordRep Θ) (h : ℝ) {F : Matrix (Fin 9) (Fin 9) ℝ}
    (hF : IsSo8 F) {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℝ Swall) {φ : wallBos k → S}
    (hφ : Differentiable ℝ φ) (z : wallBos k) :
    wJ Θ F φ z = ∑ r, wanti Θ h (e r).1 (fun M => (1 / 8 : ℝ) • nE F (e r).1 M +
      if M = 4 then (1 / 2 : ℝ) • (Gam 4 * spinRep Gam F) *ᵥ (e r).1.ofLp else 0) φ z := by
  rw [wall_sum_anti hΘ h (fun r => (e r).2) (fun M => ?_) hF.1 (ids_wall_one hF) hφ z]
  · simp [spin_zero, FieldContent.onFer, cliffordBilin]
  · simp only [matWallOne, LinearMap.coe_mk, AddHom.coe_mk]
    rw [← sum_vecMulVec_Swall e, mul_sum]
    refine sum_congr rfl fun r _ => ?_
    rw [Matrix.mul_vecMulVec]
    congr 1
    simp only [nE, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.sum_mulVec]
    split_ifs
    · rfl
    · rw [zero_smul]

/-- **Lemma 2.1 (2)**: `H' = ∑ a, {D_a(h, 0), θ·n_a}` with
`n_a = -(3/16) ∑_{i ≤ 4} I Γ_i a ⊗ x_i + ¾ I a ⊗ x_5`; the sum is over an orthonormal basis of
`𝒮_4`. The identity holds on all differentiable functions. -/
theorem wall_lemma_2_1_2 (hΘ : IsCliffordRep Θ) (h : ℝ) {ι : Type*} [Fintype ι]
    (e : OrthonormalBasis ι ℝ Sfour) {φ : wallBos k → S} (hφ : Differentiable ℝ φ)
    (z : wallBos k) :
    wH1 Θ h φ z = ∑ r, wanti Θ h (e r).1 (nWallTwo (e r).1) φ z := by
  have h1 := wall_sum_anti hΘ h (a := fun r => (e r).1) (fun r => (e r).2.1)
    (c := fun r => nWallTwo (e r).1) (W := fun M => matWallTwo M * projFour) (fun M => by
      rw [← sum_vecMulVec_Sfour e, mul_sum]
      exact sum_congr rfl fun r _ => by rw [Matrix.mul_vecMulVec, matWallTwo_mulVec])
    (R := 0) (by simp) ids_wall_two hφ z
  have h2 : wJ Θ 0 φ z = 0 := by
    simp [wJ, FieldContent.J, rotOp, spin_zero, spinRep_zero, FieldContent.onBos,
      FieldContent.onFer, cliffordBilin]
  have h3 := sum_altSum_cub9
    (τ := fun K L M => ⟪(wallColour k).tot.br ((wallF k).bos z K) ((wallF k).bos z L),
      (wallF k).bos z M⟫_ℝ) (fun K L M => (wallColour k).tot.inner_br_swap _ _ _)
    (fun K L M => by rw [(wallColour k).tot.inner_br, real_inner_comm])
  simp only [mul_assoc, ← mul_sum] at h1
  rw [h3, inner_tot_br_wall z (by decide) (by decide), inner_tot_br_wall z (by decide) (by decide),
    h2, spin_smul, FieldContent.onFer_smul, map_smul] at h1
  rw [h1, wH1, wU3, inner_sub_right]
  simp only [_root_.smul_apply, ← Complex.coe_smul (E := S)]
  push_cast
  module

/-- `so(8)` contains matrices which are not `0`, for example the rotation of `x_1`, `y_6`. -/
example : IsSo8 (Erot 0 5) ∧ Erot 0 5 ≠ 0 := by
  refine ⟨⟨?_, fun M => by simp [Erot]⟩, fun h => ?_⟩
  · rw [Erot, Matrix.transpose_sub, Matrix.transpose_single, Matrix.transpose_single, neg_sub]
  · have h1 := congrFun (congrFun h 0) 5
    simp [Erot] at h1

end model

end LeanD0D4
