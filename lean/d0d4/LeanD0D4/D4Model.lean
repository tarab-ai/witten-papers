/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import LeanD0D4.Graded
import LeanD0D4.HermitianMatrices
import LeanD0D4.MatrixCriterion

/-!
# The model of `k` D0-branes on `N` D4-branes

Context (true and complete): pure mathematics and mathematical physics, formal proofs in Lean 4 of
operator identities for matrix models. Nothing here concerns cryptography or security.

The fields of Section 2 of the paper. The nine matrices are `Gam`; the indices `0, …, 4` stand for
`1, …, 5` in the paper, `5, …, 8` for `6, …, 9`.

  * `Splus`, `projPlus`          the spinors with `Γ_6 Γ_7 Γ_8 Γ_9 a = a`, and the projection
  * `GamT`, `GamI`, `wt`, `JL`   `T = Γ_5 Γ_8 Γ_9`, `I = Γ_8 Γ_9`, the weights `s`, the rotation
                                 `J_L`
  * `d4Grading`                  the data of the model
  * `d4Bos`, `d4Fer`, `d4`       the spaces of bosons and fermions
  * `mem_d4Bos`, `mem_d4Fer`     the two spaces in terms of the entries of the matrices
  * `d4_compatible`              the conditions under which `D_a` is a supercharge of the model

Paper: papers/one-bound-state, Section 2.
-/

open Finset InnerProductSpace PauliString
open scoped Matrix

namespace LeanD0D4

/-! ### The matrices -/

/-- `T = Γ_5 Γ_8 Γ_9` -/
def GamT : Matrix (Fin 16) (Fin 16) ℝ := Gam 4 * Gam 7 * Gam 8

/-- `I = Γ_8 Γ_9` -/
def GamI : Matrix (Fin 16) (Fin 16) ℝ := Gam 7 * Gam 8

/-- `S_+ = {a : Γ_6 Γ_7 Γ_8 Γ_9 a = a}` -/
def Splus : Submodule ℝ (EuclideanSpace ℝ (Fin 16)) where
  carrier := {a | (Gam 5 * Gam 6 * Gam 7 * Gam 8) *ᵥ a.ofLp = a.ofLp}
  add_mem' h h' := (Matrix.mulVec_add _ _ _).trans (congrArg₂ (· + ·) h h')
  zero_mem' := Matrix.mulVec_zero _
  smul_mem' c _ h := (Matrix.mulVec_smul _ _ _).trans (congrArg (c • ·) h)

/-- The projection to `S_+`. -/
noncomputable def projPlus : Matrix (Fin 16) (Fin 16) ℝ :=
  (1 / 2 : ℝ) • (1 + Gam 5 * Gam 6 * Gam 7 * Gam 8)

/-- The weights `s`: `-1` on `x_1, …, x_4`, `2` on `x_5`, `1/2` on `y`. -/
noncomputable def wt : Fin 9 → ℝ := ![-1, -1, -1, -1, 2, 1 / 2, 1 / 2, 1 / 2, 1 / 2]

/-- `J_L`: the rotation in the planes `(6, 7)` and `(8, 9)`, a complex structure of `ℝ⁴`. -/
def JL : Matrix (Fin 9) (Fin 9) ℝ := Matrix.of fun K M =>
  if (K, M) = (5, 6) ∨ (K, M) = (7, 8) then 1 else
    if (K, M) = (6, 5) ∨ (K, M) = (8, 7) then -1 else 0

/-! ### The tables -/

/-- The table of `Γ_6 Γ_7 Γ_8 Γ_9`. -/
def tabOm : List (ℕ × ℤ) :=
  mul 4 16 (mul 4 16 (mul 4 16 (tab9 5) (tab9 6)) (tab9 7)) (tab9 8)

/-- The table of `1 + Γ_6 Γ_7 Γ_8 Γ_9`, twice the projection. -/
def tabPlus : List (ℕ × ℤ) := add [(0, 1)] tabOm

/-- The table of `T`. -/
def tabGT : List (ℕ × ℤ) := mul 4 16 (mul 4 16 (tab9 4) (tab9 7)) (tab9 8)

theorem Gam_eq_eval (K : Fin 9) : Gam K = eval 4 16 ℝ (tab9 K) := table_Gam.eq_eval K

theorem om_eq_eval : Gam 5 * Gam 6 * Gam 7 * Gam 8 = eval 4 16 ℝ tabOm := by
  rw [tabOm, eval_mul table_Gam.size, eval_mul table_Gam.size, eval_mul table_Gam.size,
    Gam_eq_eval, Gam_eq_eval, Gam_eq_eval, Gam_eq_eval]
  rfl

theorem two_projPlus : (2 : ℝ) • projPlus = eval 4 16 ℝ tabPlus := by
  rw [tabPlus, eval_add, ← one_eq_eval, ← om_eq_eval, projPlus]
  module

theorem GamT_eq_eval : GamT = eval 4 16 ℝ tabGT := by
  rw [tabGT, eval_mul table_Gam.size, eval_mul table_Gam.size, GamT, Gam_eq_eval, Gam_eq_eval,
    Gam_eq_eval]
  rfl

/-- An identity between matrices of size 16 by a finite computation. -/
theorem eq_of_isEmpty {A B : Matrix (Fin 16) (Fin 16) ℝ} {l l' : List (ℕ × ℤ)} {D : ℤ}
    (hD : D ≠ 0) (hA : (D : ℝ) • A = eval 4 16 ℝ l) (hB : (D : ℝ) • B = eval 4 16 ℝ l')
    (h : (add l (smul (-1) l')).isEmpty = true) : A = B := by
  have h1 := eval_eq_zero_of_isEmpty (n := 4) (N := 16) (R := ℝ) h
  rw [eval_add, eval_smul, ← hA, ← hB] at h1
  have hD' : (D : ℝ) ≠ 0 := Int.cast_ne_zero.2 hD
  refine smul_right_injective _ hD' (sub_eq_zero.1 (Eq.trans ?_ h1))
  push_cast
  module

theorem projPlus_transpose : projPlusᵀ = projPlus :=
  eq_of_isEmpty two_ne_zero (l := transp 4 16 tabPlus) (l' := tabPlus)
    (by rw [eval_transp, ← two_projPlus, Matrix.transpose_smul]; norm_num)
    (by rw [← two_projPlus]; norm_num) (by decide +kernel)

theorem projPlus_mul_self : projPlus * projPlus = projPlus :=
  eq_of_isEmpty (D := 4) (by norm_num) (l := mul 4 16 tabPlus tabPlus) (l' := smul 2 tabPlus)
    (by
      rw [eval_mul table_Gam.size, ← two_projPlus, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      norm_num)
    (by
      rw [eval_smul, ← two_projPlus, smul_smul]
      norm_num) (by decide +kernel)

theorem mem_Splus {a : EuclideanSpace ℝ (Fin 16)} :
    a ∈ Splus ↔ (Gam 5 * Gam 6 * Gam 7 * Gam 8) *ᵥ a.ofLp = a.ofLp := Iff.rfl

theorem mem_Splus_iff {a : EuclideanSpace ℝ (Fin 16)} :
    a ∈ Splus ↔ projPlus *ᵥ a.ofLp = a.ofLp := by
  rw [mem_Splus, projPlus, Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.one_mulVec]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [h]
    module
  · have h1 := congrArg ((2 : ℝ) • ·) h
    simp only [smul_smul] at h1
    norm_num at h1
    rw [two_smul] at h1
    exact add_left_cancel h1

/-- `∑ r, e_r e_rᵗ = ½ (1 + Γ_6 Γ_7 Γ_8 Γ_9)` for every orthonormal basis of `S_+`. -/
theorem sum_vecMulVec_Splus {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℝ Splus) :
    ∑ r, Matrix.vecMulVec (e r).1.ofLp (e r).1.ofLp = projPlus :=
  sum_vecMulVec_fix projPlus_transpose projPlus_mul_self (fun _ => mem_Splus_iff) e

theorem GamT_transpose_mul : GamTᵀ * GamT = 1 :=
  transpose_mul_eq_one table_Gam.size GamT_eq_eval (by decide +kernel)

/-! ### A rotation acts on the matrices `γ` -/

/-- `[S(R), γ_L] = ∑ M, R_ML γ_M` -/
theorem IsGamma.spinRep_mul {κ σ : Type*} [Fintype κ] [DecidableEq κ] [Fintype σ] [DecidableEq σ]
    {γ : κ → Matrix σ σ ℝ} (hγ : IsGamma γ) {R : Matrix κ κ ℝ} (hR : Rᵀ = -R) (L : κ) :
    spinRep γ R * γ L = γ L * spinRep γ R + ∑ M, R M L • γ M := by
  have h1 (K M : κ) : γ K * γ M * γ L = γ L * (γ K * γ M) +
      (if M = L then (2 : ℝ) • γ K else 0) - if K = L then (2 : ℝ) • γ M else 0 := by
    rw [mul_assoc, hγ.mul_swap M L, mul_sub, ← mul_assoc, hγ.mul_swap K L, sub_mul]
    split_ifs <;> simp only [Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one, mul_assoc] <;>
      module
  have h2 (M : κ) : R L M = -R M L := congrFun (congrFun hR M) L
  have h3 : ∑ K, ∑ M, R K M • (γ K * γ M * γ L) = ∑ K, ∑ M, R K M • (γ L * (γ K * γ M)) +
      (4 : ℝ) • ∑ M, R M L • γ M := by
    have h4 : ∑ K, ∑ M, (if K = L then R K M • (2 : ℝ) • γ M else 0) =
        -((2 : ℝ) • ∑ M, R M L • γ M) := by
      rw [sum_comm]
      simp only [sum_ite_eq', mem_univ, ite_true, h2, neg_smul, sum_neg_distrib, smul_sum,
        smul_comm (2 : ℝ)]
    have h5 : ∑ K, ∑ M, (if M = L then R K M • (2 : ℝ) • γ K else 0) =
        (2 : ℝ) • ∑ M, R M L • γ M := by
      simp only [sum_ite_eq', mem_univ, ite_true, smul_sum, smul_comm (2 : ℝ)]
    simp only [h1, smul_sub, smul_add, sum_add_distrib, sum_sub_distrib, smul_ite, smul_zero, h4,
      h5]
    module
  simp only [spinRep, Matrix.smul_mul, sum_mul, Matrix.mul_smul, mul_sum, h3]
  module

/-! ### The model -/

section model

variable (k N : ℕ)

/-- The data of the model: `x_1, …, x_5 ∈ u(k)`; `y_6, …, y_9` with strings `f` for which
`J_L f = i f`; the gauginos in `S_+`, the hyperinos in `S_-` with `S(J_L) ψ = i ψ` for the strings.
-/
noncomputable def d4Grading : Grading (Fin 9) (Fin 16) (HypMat k N) where
  p := {K | K.val < 5}
  J := JL
  Pf := projPlus
  Js := spinRep Gam JL
  q := stringPart
  j := stringJ

/-- The colour space `u(k) ⊕ {y}`. -/
abbrev d4U := WithLp 2 (UAlg k × HypMat k N)

/-- The bosons. -/
def d4Bos : Type := ↥((d4Grading k N).bosSub (UAlg k))

noncomputable instance : NormedAddCommGroup (d4Bos k N) :=
  inferInstanceAs (NormedAddCommGroup ↥((d4Grading k N).bosSub (UAlg k)))
noncomputable instance : InnerProductSpace ℝ (d4Bos k N) :=
  inferInstanceAs (InnerProductSpace ℝ ↥((d4Grading k N).bosSub (UAlg k)))
instance : FiniteDimensional ℝ (d4Bos k N) :=
  inferInstanceAs (FiniteDimensional ℝ ↥((d4Grading k N).bosSub (UAlg k)))
noncomputable instance : MeasurableSpace (d4Bos k N) := borel _
instance : BorelSpace (d4Bos k N) := ⟨rfl⟩

/-- The fermions. -/
def d4Fer : Type := ↥((d4Grading k N).ferSub (UAlg k))

noncomputable instance : NormedAddCommGroup (d4Fer k N) :=
  inferInstanceAs (NormedAddCommGroup ↥((d4Grading k N).ferSub (UAlg k)))
noncomputable instance : InnerProductSpace ℝ (d4Fer k N) :=
  inferInstanceAs (InnerProductSpace ℝ ↥((d4Grading k N).ferSub (UAlg k)))
instance : FiniteDimensional ℝ (d4Fer k N) :=
  inferInstanceAs (FiniteDimensional ℝ ↥((d4Grading k N).ferSub (UAlg k)))

/-- The field content of the model. -/
noncomputable def d4 : FieldContent (Fin 9) (Fin 16) (d4U k N) (d4Bos k N) (d4Fer k N) :=
  (d4Grading k N).content (UAlg k)

variable {k N}

/-- **The bosons**: `x_1, …, x_5 ∈ u(k)`, `y_6, …, y_9 ∈ HypMat k N`, and `J_L f = i f` for the
strings `f`. -/
theorem mem_d4Bos {z : Bos (Fin 9) (d4U k N)} : z ∈ Set.range (d4 k N).bos ↔
    (∀ K : Fin 9, K.val < 5 → (z K).snd = 0) ∧ (∀ K : Fin 9, 5 ≤ K.val → (z K).fst = 0) ∧
      ∀ K a b, ∑ M, (JL K M : ℂ) * (z M).snd.mat (.inl a) (.inr b) =
        Complex.I * (z K).snd.mat (.inl a) (.inr b) := by
  refine Grading.mem_range_bos.trans (and_congr ?_ (and_congr ?_ ?_))
  · simp [d4Grading]
  · simp [d4Grading]
  · exact forall_congr' fun K => sum_stringPart_eq_iff _ _ _

/-- **The fermions**: `Γ_6 Γ_7 Γ_8 Γ_9 = 1` on the gauginos, `Γ_6 Γ_7 Γ_8 Γ_9 = -1` on the
hyperinos, and `S(J_L) ψ = i ψ` for the strings. -/
theorem mem_d4Fer {ψ : Bos (Fin 16) (d4U k N)} : ψ ∈ Set.range (d4 k N).fer ↔
    (∀ α, ∑ β, (Gam 5 * Gam 6 * Gam 7 * Gam 8) α β • (ψ β).fst = (ψ α).fst) ∧
      (∀ α, ∑ β, (Gam 5 * Gam 6 * Gam 7 * Gam 8) α β • (ψ β).snd = -(ψ α).snd) ∧
        ∀ α a b, ∑ β, (spinRep Gam JL α β : ℂ) * (ψ β).snd.mat (.inl a) (.inr b) =
          Complex.I * (ψ α).snd.mat (.inl a) (.inr b) := by
  have h1 {V : Type} [AddCommGroup V] [Module ℝ V] (x : Fin 16 → V) (α : Fin 16) :
      ∑ β, projPlus α β • x β =
        (1 / 2 : ℝ) • (x α + ∑ β, (Gam 5 * Gam 6 * Gam 7 * Gam 8) α β • x β) := by
    simp only [projPlus, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, mul_smul, ← smul_sum,
      add_smul, sum_add_distrib, Matrix.one_apply, ite_smul, one_smul, zero_smul, sum_ite_eq,
      mem_univ, ite_true]
  refine Grading.mem_range_fer.trans (and_congr ?_ (and_congr ?_ ?_))
  · refine forall_congr' fun α => ?_
    change ∑ β, projPlus α β • (ψ β).fst = _ ↔ _
    rw [h1 fun β => (ψ β).fst]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have h2 := congrArg ((2 : ℝ) • ·) h
      simp only [smul_smul] at h2
      norm_num at h2
      rw [two_smul] at h2
      exact add_left_cancel h2
    · rw [h]
      module
  · refine forall_congr' fun α => ?_
    change ∑ β, projPlus α β • (ψ β).snd = _ ↔ _
    rw [h1 fun β => (ψ β).snd, smul_eq_zero_iff_right (by norm_num), add_comm,
      add_eq_zero_iff_eq_neg]
  · exact forall_congr' fun α => sum_stringPart_eq_iff _ _ _

/-! ### The conditions -/

theorem JL_transpose : JLᵀ = -JL := by
  ext K M
  fin_cases K <;> fin_cases M <;> simp [JL]

/-- The matrix `J_L` as integers. -/
def rotJL (K M : ℕ) : ℤ :=
  if (K, M) = (5, 6) ∨ (K, M) = (7, 8) then 1 else
    if (K, M) = (6, 5) ∨ (K, M) = (8, 7) then -1 else 0

theorem rotJL_eq (K M : Fin 9) : (rotJL K M : ℝ) = (1 : ℤ) * JL K M := by
  fin_cases K <;> fin_cases M <;> simp [JL, rotJL]

/-- The rotation `J_L` is `0` on the spinors in `S_+`. -/
theorem spinRep_JL_mul_projPlus : spinRep Gam JL * projPlus = 0 :=
  eq_of_isEmpty (D := 8) (by norm_num) (l := mul 4 16 (Table.listS 4 16 9 tab9 rotJL) tabPlus)
    (l' := []) (by
      rw [eval_mul table_Gam.size, Table.eval_listS table_Gam rotJL_eq, ← two_projPlus,
        Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      norm_num) (by simp) (by decide +kernel)

theorem projPlus_mul_Gam {K : Fin 9} (hK : K.val < 5) : projPlus * Gam K = Gam K * projPlus := by
  have hc : allBelow 5 (fun K => (add (mul 4 16 tabPlus (tab9 K))
    (smul (-1) (mul 4 16 (tab9 K) tabPlus))).isEmpty) = true := by decide +kernel
  exact eq_of_isEmpty two_ne_zero
    (by rw [eval_mul table_Gam.size, ← two_projPlus, ← Gam_eq_eval, Matrix.smul_mul]; norm_num)
    (by rw [eval_mul table_Gam.size, ← two_projPlus, ← Gam_eq_eval, Matrix.mul_smul]; norm_num)
    (allBelow_iff.1 hc K hK)

theorem projPlus_mul_Gam' {K : Fin 9} (hK : ¬K.val < 5) :
    projPlus * Gam K = Gam K - Gam K * projPlus := by
  have hc : allBelow 9 (fun K => K.blt 5 || (add (mul 4 16 tabPlus (tab9 K))
    (smul (-1) (add (smul 2 (tab9 K)) (smul (-1) (mul 4 16 (tab9 K) tabPlus))))).isEmpty) =
      true := by decide +kernel
  have h := allBelow_iff.1 hc K K.2
  have hK' : K.val.blt 5 = false := Bool.eq_false_iff.2 fun h => hK (Nat.le_of_ble_eq_true h)
  rw [hK', Bool.false_or] at h
  refine eq_of_isEmpty two_ne_zero
    (by rw [eval_mul table_Gam.size, ← two_projPlus, ← Gam_eq_eval, Matrix.smul_mul]; norm_num) ?_ h
  rw [eval_add, eval_smul, eval_smul, eval_mul table_Gam.size, ← two_projPlus, ← Gam_eq_eval,
    Matrix.mul_smul]
  push_cast
  module

/-- The conditions on the data of the model. -/
theorem d4_adapted : (d4Grading k N).Adapted (d4Colour k N) Gam where
  Pf_symm := projPlus_transpose
  Pf_comm K hK := projPlus_mul_Gam (by simpa [d4Grading] using hK)
  Pf_anti K hK := projPlus_mul_Gam' (by simpa [d4Grading] using hK)
  J_skew := JL_transpose
  J_eq_zero K hK M := by
    have h : K.val < 5 := by simpa [d4Grading] using hK
    change JL M K = 0
    rw [JL, Matrix.of_apply, ite_eq_right, ite_eq_right] <;>
      · simp only [Prod.mk.injEq, Fin.ext_iff, not_or, not_and]
        omega
  Js_skew := by
    change (spinRep Gam JL)ᵀ = -spinRep Gam JL
    rw [isGamma_Gam.transpose_spinRep, JL_transpose, spinRep_neg]
  Js_comm L := isGamma_Gam.spinRep_mul JL_transpose L
  q_act := stringPart_act
  j_act := stringJ_act

theorem d4_spinor {a : EuclideanSpace ℝ (Fin 16)} (ha : a ∈ Splus) :
    (d4Grading k N).Spinor a.ofLp where
  Pf_mulVec := mem_Splus_iff.1 ha
  Js_mulVec := by
    change spinRep Gam JL *ᵥ a.ofLp = 0
    rw [← mem_Splus_iff.1 ha, Matrix.mulVec_mulVec, spinRep_JL_mul_projPlus, Matrix.zero_mulVec]

/-- **The conditions of the model**: for `a ∈ S_+` the maps `E_a`, `B_a` have their values in the
space of the fermions, `E_aᵗ` has its values in the space of the bosons, and `l(z)` is compatible
with the projection to the bosons. -/
theorem d4_compatible {a : EuclideanSpace ℝ (Fin 16)} (ha : a ∈ Splus) :
    (d4 k N).Compatible (d4Colour k N).tot Gam a.ofLp :=
  d4_adapted.compatible isGamma_Gam (d4_spinor ha)

/-- The condition `J_L f = i f` has solutions: every `k × N` matrix `f` is a string of `y_6`. -/
example (f : Matrix (Fin k) (Fin N) ℂ) : ∃ z ∈ Set.range (d4 k N).bos,
    ∀ a b, (z 5).snd.mat (.inl a) (.inr b) = f a b := by
  let c : Fin 9 → ℂ := ![0, 0, 0, 0, 0, 1, Complex.I, 0, 0]
  refine ⟨WithLp.toLp 2 fun K => WithLp.toLp 2 (0, offDiag (c K • f)), mem_d4Bos.2
    ⟨fun K hK => ?_, fun K _ => rfl, fun K a b => ?_⟩, fun a b => ?_⟩
  · have h : c K = 0 := by
      fin_cases K <;> first
        | rfl
        | exact absurd hK (by decide)
    change offDiag (c K • f) = 0
    rw [h, zero_smul, map_zero]
  · change ∑ M, (JL K M : ℂ) * (c M * f a b) = Complex.I * (c K * f a b)
    fin_cases K <;> simp [Fin.sum_univ_succ, JL, c, ← mul_assoc]
  · change c 5 * f a b = f a b
    simp [c]

/-- For `a ∈ S_+` and `x ∈ u(k)` the spinor `a ⊗ x` is a gaugino. -/
example {a : EuclideanSpace ℝ (Fin 16)} (ha : a ∈ Splus) (x : UAlg k) :
    (WithLp.toLp 2 fun α => WithLp.toLp 2 (a α • x, 0) : Bos (Fin 16) (d4U k N)) ∈
      Set.range (d4 k N).fer := by
  refine mem_d4Fer.2 ⟨fun α => ?_, fun α => ?_, fun α b c => ?_⟩
  · change ∑ β, (Gam 5 * Gam 6 * Gam 7 * Gam 8) α β • a β • x = a α • x
    simp only [smul_smul, ← sum_smul]
    exact congrArg (· • x) (congrFun (mem_Splus.1 ha) α)
  · change ∑ β, (Gam 5 * Gam 6 * Gam 7 * Gam 8) α β • (0 : HypMat k N) = -0
    simp
  · change ∑ β, (spinRep Gam JL α β : ℂ) * (0 : HypMat k N).mat (.inl b) (.inr c) =
      Complex.I * (0 : HypMat k N).mat (.inl b) (.inr c)
    simp

end model

end LeanD0D4
