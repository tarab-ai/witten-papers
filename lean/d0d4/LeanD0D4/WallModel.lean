/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import LeanD0D4.D4Model
import LeanD0D4.RealMatrices

/-!
# The `O(k)` model at the wall

Context (true and complete): pure mathematics and mathematical physics, formal proofs in Lean 4 of
operator identities for matrix models. Nothing here concerns cryptography or security.

The fields of Section 2 of the paper: `x_5 ∈ so(k)`, eight traceless symmetric matrices
`X = (x_1, …, x_4, y_6, …, y_9)`, and the fermions `θ`, with values in `so(k)` for `Γ_5 = 1` and in
the traceless symmetric matrices for `Γ_5 = -1`. The nine matrices are `Gam`; the index `4` stands
for `5` in the paper.

  * `Swall`, `projFive`               the spinors `𝒮` with `Γ_5 a = a`, and the projection
  * `Sfour`, `projFour`               `𝒮_4 = 𝒮 ∩ {Γ_6 Γ_7 Γ_8 Γ_9 = 1}`, and the projection
  * `wallGrading`                     the data of the model
  * `wallBos`, `wallFer`, `wallF`     the spaces of bosons and fermions
  * `mem_wallBos`, `mem_wallFer`      the two spaces in terms of the matrices
  * `wall_compatible`                 the conditions under which `D_a` is a supercharge of the model

Paper: papers/e8-wall, Section 2.
-/

open Finset InnerProductSpace PauliString
open scoped Matrix

namespace LeanD0D4

/-! ### The spinors -/

/-- The projection `½ (1 + Γ_5)`. -/
noncomputable def projFive : Matrix (Fin 16) (Fin 16) ℝ := (1 / 2 : ℝ) • (1 + Gam 4)

/-- The projection `½ (1 + Γ_5) ½ (1 + Γ_6 Γ_7 Γ_8 Γ_9)`. -/
noncomputable def projFour : Matrix (Fin 16) (Fin 16) ℝ := projFive * projPlus

/-- `𝒮 = {a : Γ_5 a = a}` -/
def Swall : Submodule ℝ (EuclideanSpace ℝ (Fin 16)) where
  carrier := {a | Gam 4 *ᵥ a.ofLp = a.ofLp}
  add_mem' {a b} ha hb := by
    rw [Set.mem_ofPred_eq] at ha hb ⊢
    rw [WithLp.ofLp_add, Matrix.mulVec_add, ha, hb]
  zero_mem' := by simp
  smul_mem' c a ha := by
    rw [Set.mem_ofPred_eq] at ha ⊢
    rw [WithLp.ofLp_smul, Matrix.mulVec_smul, ha]

/-- `𝒮_4 = 𝒮 ∩ {Γ_6 Γ_7 Γ_8 Γ_9 = 1}` -/
def Sfour : Submodule ℝ (EuclideanSpace ℝ (Fin 16)) := Swall ⊓ Splus

/-- `½ (1 + Ω)` applied to a family of vectors. -/
theorem sum_half_smul {σ V : Type*} [Fintype σ] [DecidableEq σ] [AddCommGroup V] [Module ℝ V]
    (Ω : Matrix σ σ ℝ) (x : σ → V) (α : σ) :
    ∑ β, ((1 / 2 : ℝ) • (1 + Ω)) α β • x β = (1 / 2 : ℝ) • (x α + ∑ β, Ω α β • x β) := by
  simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, mul_smul, ← smul_sum, add_smul,
    sum_add_distrib, Matrix.one_apply, ite_smul, one_smul, zero_smul, sum_ite_eq, mem_univ,
    ite_true]

theorem half_smul_add_eq_iff {V : Type*} [AddCommGroup V] [Module ℝ V] {x y : V} :
    (1 / 2 : ℝ) • (x + y) = x ↔ y = x := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h1 := congrArg ((2 : ℝ) • ·) h
    simp only [smul_smul] at h1
    norm_num at h1
    rw [two_smul] at h1
    exact add_left_cancel h1
  · rw [h]
    module

theorem mem_Swall {a : EuclideanSpace ℝ (Fin 16)} : a ∈ Swall ↔ Gam 4 *ᵥ a.ofLp = a.ofLp := Iff.rfl

theorem mem_Swall_iff {a : EuclideanSpace ℝ (Fin 16)} :
    a ∈ Swall ↔ projFive *ᵥ a.ofLp = a.ofLp := by
  rw [mem_Swall, projFive, Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.one_mulVec,
    half_smul_add_eq_iff]

theorem projFive_transpose : projFiveᵀ = projFive := by
  rw [projFive, Matrix.transpose_smul, Matrix.transpose_add, Matrix.transpose_one, isGamma_Gam.symm]

theorem projFive_mul_self : projFive * projFive = projFive := by
  simp only [projFive, Matrix.smul_mul, Matrix.mul_smul, mul_add, add_mul, mul_one, one_mul,
    isGamma_Gam.mul_self]
  module

theorem projFive_mul_Gam {K : Fin 9} (hK : K ≠ 4) :
    projFive * Gam K = Gam K - Gam K * projFive := by
  simp only [projFive, Matrix.smul_mul, Matrix.mul_smul, mul_add, add_mul, mul_one, one_mul,
    isGamma_Gam.mul_comm_of_ne hK.symm]
  module

theorem projFive_mul_Gam_four : projFive * Gam 4 = Gam 4 * projFive := by
  simp only [projFive, Matrix.smul_mul, Matrix.mul_smul, mul_add, add_mul, mul_one, one_mul]

theorem projFive_mul_projPlus : projFive * projPlus = projPlus * projFive := by
  rw [projFive, Matrix.smul_mul, Matrix.mul_smul, add_mul, mul_add, one_mul, mul_one,
    projPlus_mul_Gam (by decide)]

theorem projFour_transpose : projFourᵀ = projFour := by
  rw [projFour, Matrix.transpose_mul, projPlus_transpose, projFive_transpose, projFive_mul_projPlus]

theorem projFour_mul_self : projFour * projFour = projFour := by
  rw [projFour, mul_assoc, ← mul_assoc projPlus, ← projFive_mul_projPlus, mul_assoc projFive,
    projPlus_mul_self, ← mul_assoc, projFive_mul_self]

theorem mem_Sfour_iff {a : EuclideanSpace ℝ (Fin 16)} :
    a ∈ Sfour ↔ projFour *ᵥ a.ofLp = a.ofLp := by
  rw [Sfour, Submodule.mem_inf, mem_Swall_iff, mem_Splus_iff]
  refine ⟨fun h => by rw [projFour, ← Matrix.mulVec_mulVec, h.2, h.1], fun h => ⟨?_, ?_⟩⟩
  · rw [← h, Matrix.mulVec_mulVec, projFour, ← mul_assoc, projFive_mul_self]
  · rw [← h, Matrix.mulVec_mulVec, projFour, projFive_mul_projPlus, ← mul_assoc, projPlus_mul_self]

/-- `∑ r, e_r e_rᵗ = ½ (1 + Γ_5)` for every orthonormal basis of `𝒮`. -/
theorem sum_vecMulVec_Swall {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℝ Swall) :
    ∑ r, Matrix.vecMulVec (e r).1.ofLp (e r).1.ofLp = projFive :=
  sum_vecMulVec_fix projFive_transpose projFive_mul_self (fun _ => mem_Swall_iff) e

/-- `∑ r, e_r e_rᵗ = projFour` for every orthonormal basis of `𝒮_4`. -/
theorem sum_vecMulVec_Sfour {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℝ Sfour) :
    ∑ r, Matrix.vecMulVec (e r).1.ofLp (e r).1.ofLp = projFour :=
  sum_vecMulVec_fix projFour_transpose projFour_mul_self (fun _ => mem_Sfour_iff) e

/-! ### The model -/

section model

variable (k : ℕ)

/-- The data of the model: `x_5 ∈ so(k)`, the other bosons in `Sym²`; the fermions with `Γ_5 = 1` in
`so(k)`, those with `Γ_5 = -1` in `Sym²`. -/
noncomputable def wallGrading : Grading (Fin 9) (Fin 16) (SymMat k) where
  p := {4}
  J := 0
  Pf := projFive
  Js := 0
  q := 0
  j := 0

/-- The colour space `so(k) ⊕ Sym²`. -/
abbrev wallU := WithLp 2 (SoAlg k × SymMat k)

/-- The bosons. -/
def wallBos : Type := ↥((wallGrading k).bosSub (SoAlg k))

noncomputable instance : NormedAddCommGroup (wallBos k) :=
  inferInstanceAs (NormedAddCommGroup ↥((wallGrading k).bosSub (SoAlg k)))
noncomputable instance : InnerProductSpace ℝ (wallBos k) :=
  inferInstanceAs (InnerProductSpace ℝ ↥((wallGrading k).bosSub (SoAlg k)))
instance : FiniteDimensional ℝ (wallBos k) :=
  inferInstanceAs (FiniteDimensional ℝ ↥((wallGrading k).bosSub (SoAlg k)))

/-- The fermions `θ`. -/
def wallFer : Type := ↥((wallGrading k).ferSub (SoAlg k))

noncomputable instance : NormedAddCommGroup (wallFer k) :=
  inferInstanceAs (NormedAddCommGroup ↥((wallGrading k).ferSub (SoAlg k)))
noncomputable instance : InnerProductSpace ℝ (wallFer k) :=
  inferInstanceAs (InnerProductSpace ℝ ↥((wallGrading k).ferSub (SoAlg k)))
instance : FiniteDimensional ℝ (wallFer k) :=
  inferInstanceAs (FiniteDimensional ℝ ↥((wallGrading k).ferSub (SoAlg k)))

/-- The field content of the model. -/
noncomputable def wallF : FieldContent (Fin 9) (Fin 16) (wallU k) (wallBos k) (wallFer k) :=
  (wallGrading k).content (SoAlg k)

variable {k}

/-- **The bosons**: `x_5 ∈ so(k)`, and the other eight matrices in `Sym²`. -/
theorem mem_wallBos {z : Bos (Fin 9) (wallU k)} : z ∈ Set.range (wallF k).bos ↔
    (z 4).snd = 0 ∧ ∀ K ≠ 4, (z K).fst = 0 := by
  refine Grading.mem_range_bos.trans ⟨fun h => ⟨h.1 4 (by simp [wallGrading]), fun K hK =>
    h.2.1 K (by simpa [wallGrading] using hK)⟩, fun h => ⟨fun K hK => ?_, fun K hK => ?_, ?_⟩⟩
  · rw [show K = 4 by simpa [wallGrading] using hK, h.1]
  · exact h.2 K (by simpa [wallGrading] using hK)
  · simp [wallGrading]

/-- **The fermions**: values in `so(k)` for `Γ_5 = 1`, and in `Sym²` for `Γ_5 = -1`. -/
theorem mem_wallFer {ψ : Bos (Fin 16) (wallU k)} : ψ ∈ Set.range (wallF k).fer ↔
    (∀ α, ∑ β, Gam 4 α β • (ψ β).fst = (ψ α).fst) ∧
      ∀ α, ∑ β, Gam 4 α β • (ψ β).snd = -(ψ α).snd := by
  have h1 : (∀ α, ∑ β, projFive α β • (ψ β).fst = (ψ α).fst) ↔
      ∀ α, ∑ β, Gam 4 α β • (ψ β).fst = (ψ α).fst := forall_congr' fun α => by
    rw [projFive, sum_half_smul _ fun β => (ψ β).fst, half_smul_add_eq_iff]
  have h2 : (∀ α, ∑ β, projFive α β • (ψ β).snd = 0) ↔
      ∀ α, ∑ β, Gam 4 α β • (ψ β).snd = -(ψ α).snd := forall_congr' fun α => by
    rw [projFive, sum_half_smul _ fun β => (ψ β).snd, smul_eq_zero_iff_right (by norm_num),
      add_comm, add_eq_zero_iff_eq_neg]
  refine Grading.mem_range_fer.trans ⟨fun h => ⟨h1.1 h.1, h2.1 h.2.1⟩, fun h =>
    ⟨h1.2 h.1, h2.2 h.2, ?_⟩⟩
  simp [wallGrading]

/-- The conditions on the data of the model. -/
theorem wall_adapted : (wallGrading k).Adapted (wallColour k) Gam where
  Pf_symm := projFive_transpose
  Pf_comm K hK := by
    rw [show K = 4 by simpa [wallGrading] using hK]
    exact projFive_mul_Gam_four
  Pf_anti K hK := projFive_mul_Gam (by simpa [wallGrading] using hK)
  J_skew := by simp [wallGrading]
  J_eq_zero K _ M := by simp [wallGrading]
  Js_skew := by simp [wallGrading]
  Js_comm L := by simp [wallGrading]
  q_act x y := by simp [wallGrading]
  j_act x y := by simp [wallGrading]

theorem wall_spinor {a : EuclideanSpace ℝ (Fin 16)} (ha : a ∈ Swall) :
    (wallGrading k).Spinor a.ofLp where
  Pf_mulVec := mem_Swall_iff.1 ha
  Js_mulVec := by simp [wallGrading]

/-- **The conditions of the model**: for `a ∈ 𝒮` the maps `E_a`, `B_a` have their values in the
space of the fermions, and `E_aᵗ` has its values in the space of the bosons. -/
theorem wall_compatible {a : EuclideanSpace ℝ (Fin 16)} (ha : a ∈ Swall) :
    (wallF k).Compatible (wallColour k).tot Gam a.ofLp :=
  wall_adapted.compatible isGamma_Gam (wall_spinor ha)

/-- For `a ∈ 𝒮` and `x ∈ so(k)` the spinor `a ⊗ x` is a fermion of the model. -/
example {a : EuclideanSpace ℝ (Fin 16)} (ha : a ∈ Swall) (x : SoAlg k) :
    (WithLp.toLp 2 fun α => WithLp.toLp 2 (a α • x, 0) : Bos (Fin 16) (wallU k)) ∈
      Set.range (wallF k).fer := by
  refine mem_wallFer.2 ⟨fun α => ?_, fun α => ?_⟩
  · change ∑ β, Gam 4 α β • a β • x = a α • x
    simp only [smul_smul, ← sum_smul]
    exact congrArg (· • x) (congrFun (mem_Swall.1 ha) α)
  · change ∑ β, Gam 4 α β • (0 : SymMat k) = -0
    simp

/-- Every antisymmetric matrix is the value of `x_5` at a point, and every family of traceless
symmetric matrices the value of `X`. -/
example (x : SoAlg k) (X : Fin 9 → SymMat k) : ∃ z ∈ Set.range (wallF k).bos,
    (z 4).fst = x ∧ ∀ K ≠ 4, (z K).snd = X K :=
  ⟨WithLp.toLp 2 fun K => if K = 4 then WithLp.toLp 2 (x, 0) else WithLp.toLp 2 (0, X K),
    mem_wallBos.2 ⟨by simp, fun K hK => by simp [hK]⟩, by simp, fun K hK => by simp [hK]⟩

end model

end LeanD0D4
