/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import LeanCounts.Orientifold.Model
import LeanD0D4.D4Sector
import LeanD0D4.D4Square
import LeanD0D4.FixedPart

/-!
# D0-branes and D4-branes at an orientifold plane: the fields

Context (true and complete): pure mathematics and mathematical physics, formal proofs in Lean 4 of
operator identities for matrix models. Nothing here concerns cryptography or security.

`g` is the invariant form of the gauge group on the space of the D0-branes, `η` the form on the
space of the flavours; one is symmetric and the other antisymmetric. The fields at the orientifold
are the fields of the model of `k` D0-branes and `M` D4-branes with
`x_K = -g⁻¹ x_Kᵗ g`, `Y_K = g⁻¹ Y_Kᵗ g`, and `f_K = ∑ L, (K_L)_KL g⁻¹ f̄_L η` for the strings.

  * `antiConj G`             the map `X ↦ Gᴴ Xᵗ G`
  * `reflAlg g`, `reflHyp`   the reflections of `u(k)` and of the space of the `y_K`
  * `KL`                     the rotation `K_L ∈ su(2)_L`, with `K_L² = -1`, `K_L J_L = -J_L K_L`
  * `IsFormPair g η`         what is used of the forms; `d4_involution`: they give an involution
  * `IsFixed`, `ori g η`     the fixed fields, and the field content of the model
  * `ori_compatible`         **the involution commutes with the supercharges**: `E_a`, `B_a` map the
                             fixed bosons to the fixed fermions
  * `IsFormPair.fitsMass`    so do the mass terms `L_a`
  * `IsFormPair.adjoint_quadF'_mem`, `IsFormPair.adjoint_mass_mem`   the transposes of `dB_a(z)` and
                             `L_a` map the fixed fermions to fixed bosons

Paper: papers/orientifold, Section 2.

## What is assumed

Only `IsFormPair`: `g` and `η` are unitary, `gᵗ = ± g`, `ηᵗ = ∓ η`.

## Differences to the paper

  * The paper gives the involution on the strings in complex fields `I`, `J`. In real fields it is
    `f_K ↦ ∑ L, (K_L)_KL g⁻¹ f̄_L η`: complex conjugation does not commute with the condition
    `J_L f = i f`, and the rotation `K_L` corrects this. On the hyperinos stands `S(K_L)`.
  * `U(k)` of the D0-D4 model is written `U(d)` in the paper: `d = 2 k` for `Sp(k)`, `d = k` for
    `O(k)`.
-/

open Finset InnerProductSpace PauliString
open scoped Matrix
open ContinuousLinearMap (adjoint)

namespace LeanD0D4

/-! ### The map `X ↦ Gᴴ Xᵗ G` -/

section antiConj

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- `X ↦ Gᴴ Xᵗ G`; for unitary `G` this is an anti-automorphism of the algebra of matrices. -/
def antiConj (G : Matrix n n ℂ) : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ where
  toFun X := Gᴴ * Xᵀ * G
  map_add' X Y := by rw [Matrix.transpose_add, mul_add, add_mul]
  map_smul' c X := by rw [Matrix.transpose_smul, Matrix.mul_smul, Matrix.smul_mul]; rfl

variable {G : Matrix n n ℂ}

theorem antiConj_apply (X : Matrix n n ℂ) : antiConj G X = Gᴴ * Xᵀ * G := rfl

theorem antiConj_mul (hG : G * Gᴴ = 1) (X Y : Matrix n n ℂ) :
    antiConj G X * antiConj G Y = antiConj G (Y * X) := by
  simp only [antiConj_apply, Matrix.transpose_mul, mul_assoc]
  rw [← mul_assoc G Gᴴ, hG, one_mul]

theorem antiConj_conjTranspose (X : Matrix n n ℂ) : (antiConj G X)ᴴ = antiConj G Xᴴ := by
  simp only [antiConj_apply, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    mul_assoc]
  rfl

theorem trace_antiConj (hG : G * Gᴴ = 1) (X : Matrix n n ℂ) : (antiConj G X).trace = X.trace := by
  rw [antiConj_apply, Matrix.trace_mul_comm, ← mul_assoc, hG, one_mul, Matrix.trace_transpose]

theorem comm_antiConj (hG : G * Gᴴ = 1) (X Y : Matrix n n ℂ) :
    comm (antiConj G X) (antiConj G Y) = -antiConj G (comm X Y) := by
  rw [comm, comm, antiConj_mul hG, antiConj_mul hG, map_smul, map_sub]
  module

/-- `X ↦ Gᴴ Xᵗ G` is isometric for the scalar product `Re tr(Xᴴ Y)`. -/
theorem trace_antiConj_mul (hG : G * Gᴴ = 1) (X Y : Matrix n n ℂ) :
    ((antiConj G X)ᴴ * antiConj G Y).trace = (Xᴴ * Y).trace := by
  rw [antiConj_conjTranspose, antiConj_mul hG, trace_antiConj hG, Matrix.trace_mul_comm]

/-- If `Gᵗ = G ε` with a real matrix `ε`, then the square of the map is `X ↦ ε X ε`. -/
theorem antiConj_antiConj (hG : Gᴴ * G = 1) {ε : Matrix n n ℂ} (hε : εᴴ = ε) (h : Gᵀ = G * ε)
    (X : Matrix n n ℂ) : antiConj G (antiConj G X) = ε * X * ε := by
  have h1 : Gᴴᵀ = ε * Gᴴ := by
    have h2 := congrArg Matrix.conjTranspose h
    rw [Matrix.conjTranspose_mul, hε] at h2
    exact h2
  simp only [antiConj_apply, Matrix.transpose_mul, Matrix.transpose_transpose, h, h1, mul_assoc]
  rw [← mul_assoc Gᴴ G, hG, one_mul, mul_one]

end antiConj

/-! ### The reflection of the colour space -/

section reflection

variable {k M : ℕ} {g : Matrix (Fin k) (Fin k) ℂ} {η : Matrix (Fin M) (Fin M) ℂ}

theorem antiConj_fromBlocks (g Y : Matrix (Fin k) (Fin k) ℂ) (η : Matrix (Fin M) (Fin M) ℂ)
    (f : Matrix (Fin k) (Fin M) ℂ) (f' : Matrix (Fin M) (Fin k) ℂ) (D : Matrix (Fin M) (Fin M) ℂ) :
    antiConj (Matrix.fromBlocks g 0 0 η) (Matrix.fromBlocks Y f f' D) =
      Matrix.fromBlocks (gᴴ * Yᵀ * g) (gᴴ * f'ᵀ * η) (ηᴴ * fᵀ * g) (ηᴴ * Dᵀ * η) := by
  simp [antiConj_apply, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_transpose,
    Matrix.fromBlocks_multiply]

/-- The involution on the blocks of `x` (`c = -1`) and of `y` (`c = 1`): `A ↦ c g⁻¹ Aᵗ g`. -/
def blockInv (g : Matrix (Fin k) (Fin k) ℂ) (c : ℂ) (A : Matrix (Fin k) (Fin k) ℂ) :
    Matrix (Fin k) (Fin k) ℂ := c • (gᴴ * Aᵀ * g)

/-- The involution on the strings without the rotation: `f ↦ g⁻¹ f̄ η`. -/
def stringInv (g : Matrix (Fin k) (Fin k) ℂ) (η : Matrix (Fin M) (Fin M) ℂ)
    (f : Matrix (Fin k) (Fin M) ℂ) : Matrix (Fin k) (Fin M) ℂ := gᴴ * f.map star * η

/-- The reflection `x ↦ -g⁻¹ xᵗ g` of `u(k)`. -/
noncomputable def reflAlg (g : Matrix (Fin k) (Fin k) ℂ) : UAlg k →ₗ[ℝ] UAlg k where
  toFun x := UAlg.mk (-antiConj g x.mat) (by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_neg, antiConj_conjTranspose, x.isHermitian.eq])
  map_add' x y := UAlg.ext (by simp only [UAlg.mat_mk, map_add, neg_add])
  map_smul' c x := UAlg.ext (by
    simp only [UAlg.mat_mk, map_smul, RingHom.id_apply]
    rw [← Complex.coe_smul, map_smul, Complex.coe_smul, smul_neg])

/-- The unitary matrix of the two forms `g` and `η`. -/
def formMat (g : Matrix (Fin k) (Fin k) ℂ) (η : Matrix (Fin M) (Fin M) ℂ) :
    Matrix (Fin k ⊕ Fin M) (Fin k ⊕ Fin M) ℂ := Matrix.fromBlocks g 0 0 η

theorem formMat_mul (hg : g * gᴴ = 1) (hη : η * ηᴴ = 1) :
    formMat g η * (formMat g η)ᴴ = 1 := by
  simp [formMat, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply, hg, hη]

/-- The map `y ↦ G⁻¹ yᵗ G` of the hypermultiplets, `G = g ⊕ η`: `Y ↦ g⁻¹ Yᵗ g` for the block of
`u(k)`, `f ↦ g⁻¹ f̄ η` for the strings. -/
noncomputable def reflHyp (hg : g * gᴴ = 1) (η : Matrix (Fin M) (Fin M) ℂ) :
    HypMat k M →ₗ[ℝ] HypMat k M where
  toFun y := HypMat.mk (antiConj (formMat g η) y.mat)
    (by rw [Matrix.IsHermitian, antiConj_conjTranspose, y.isHermitian.eq])
    (by
      rw [formMat, y.mat_eq, antiConj_fromBlocks, Matrix.toBlocks_fromBlocks₂₂]
      simp)
    (by
      rw [formMat, y.mat_eq, antiConj_fromBlocks, Matrix.toBlocks_fromBlocks₁₁]
      exact (trace_antiConj hg _).trans y.2.2.2)
  map_add' x y := HypMat.ext (by simp only [HypMat.mat_mk, map_add])
  map_smul' c x := HypMat.ext (by
    simp only [HypMat.mat_mk, map_smul, RingHom.id_apply]
    rw [← Complex.coe_smul, map_smul, Complex.coe_smul])

theorem mat_reflAlg (x : UAlg k) : (reflAlg g x).mat = -antiConj g x.mat := rfl

theorem mat_reflAlg' (x : UAlg k) : (reflAlg g x).mat = blockInv g (-1) x.mat :=
  (neg_one_smul ℂ _).symm

theorem mat_reflHyp (hg : g * gᴴ = 1) (y : HypMat k M) :
    (reflHyp hg η y).mat = antiConj (formMat g η) y.mat := rfl

theorem reflHyp_blocks (hg : g * gᴴ = 1) (y : HypMat k M) : (reflHyp hg η y).mat =
    Matrix.fromBlocks (blockInv g 1 y.mat.toBlocks₁₁) (stringInv g η y.mat.toBlocks₁₂)
      (stringInv g η y.mat.toBlocks₁₂)ᴴ 0 := by
  have h1 : (reflHyp hg η y).mat = Matrix.fromBlocks (blockInv g 1 y.mat.toBlocks₁₁)
      (stringInv g η y.mat.toBlocks₁₂) (ηᴴ * (y.mat.toBlocks₁₂)ᵀ * g) 0 := by
    rw [mat_reflHyp]
    conv_lhs => rw [y.mat_eq, formMat, antiConj_fromBlocks]
    simp only [blockInv, one_smul, Matrix.transpose_zero, Matrix.mul_zero, Matrix.zero_mul]
    rfl
  have h2 := (reflHyp hg η y).mat_eq
  rw [h1, Matrix.toBlocks_fromBlocks₁₁, Matrix.toBlocks_fromBlocks₁₂] at h2
  rw [h1, h2]

theorem toBlocks₁₁_reflHyp (hg : g * gᴴ = 1) (y : HypMat k M) :
    (reflHyp hg η y).mat.toBlocks₁₁ = blockInv g 1 y.mat.toBlocks₁₁ := by
  rw [reflHyp_blocks, Matrix.toBlocks_fromBlocks₁₁]

theorem toBlocks₁₂_reflHyp (hg : g * gᴴ = 1) (y : HypMat k M) :
    (reflHyp hg η y).mat.toBlocks₁₂ = stringInv g η y.mat.toBlocks₁₂ := by
  rw [reflHyp_blocks, Matrix.toBlocks_fromBlocks₁₂]

theorem upper_reflAlg (x : UAlg k) :
    upper M (reflAlg g x).mat = -antiConj (formMat g η) (upper M x.mat) := by
  change Matrix.fromBlocks (-antiConj g x.mat) 0 0 0 =
    -antiConj (Matrix.fromBlocks g 0 0 η) (Matrix.fromBlocks x.mat 0 0 0)
  rw [antiConj_fromBlocks, antiConj_apply]
  simp [Matrix.fromBlocks_neg]

theorem comm_neg_left {n : Type*} [Fintype n] [DecidableEq n] (X Y : Matrix n n ℂ) :
    comm (-X) Y = -comm X Y := by
  rw [comm, comm, Matrix.neg_mul, Matrix.mul_neg]
  module

theorem reflAlg_br (hg : g * gᴴ = 1) (x y : UAlg k) :
    reflAlg g ((d4Colour k M).br x y) = (d4Colour k M).br (reflAlg g x) (reflAlg g y) :=
  UAlg.ext (by
    rw [mat_reflAlg, mat_d4Colour_br, mat_d4Colour_br, mat_reflAlg, mat_reflAlg, ← comm_antiConj hg]
    simp [comm])

theorem reflHyp_act (hg : g * gᴴ = 1) (hη : η * ηᴴ = 1) (x : UAlg k) (y : HypMat k M) :
    reflHyp hg η ((d4Colour k M).act x y) = (d4Colour k M).act (reflAlg g x) (reflHyp hg η y) :=
  HypMat.ext (by
    rw [mat_reflHyp, mat_d4Colour_act, mat_d4Colour_act, upper_reflAlg (η := η), mat_reflHyp,
      comm_neg_left, comm_antiConj (formMat_mul hg hη), neg_neg])

theorem inner_reflAlg (hg : g * gᴴ = 1) (x y : UAlg k) :
    ⟪reflAlg g x, reflAlg g y⟫_ℝ = ⟪x, y⟫_ℝ := by
  rw [UAlg.inner_eq, UAlg.inner_eq, mat_reflAlg, mat_reflAlg, Matrix.conjTranspose_neg, neg_mul_neg,
    trace_antiConj_mul hg]

theorem inner_reflHyp (hg : g * gᴴ = 1) (hη : η * ηᴴ = 1) (x y : HypMat k M) :
    ⟪reflHyp hg η x, reflHyp hg η y⟫_ℝ = ⟪x, y⟫_ℝ := by
  rw [HypMat.inner_eq, HypMat.inner_eq, mat_reflHyp, mat_reflHyp,
    trace_antiConj_mul (formMat_mul hg hη)]

variable {c : ℂ}

theorem reflAlg_reflAlg (hg : g * gᴴ = 1) (hc : c = 1 ∨ c = -1) (hg' : gᵀ = c • g) (x : UAlg k) :
    reflAlg g (reflAlg g x) = x := UAlg.ext (by
  rw [mat_reflAlg, mat_reflAlg, map_neg, neg_neg, antiConj_antiConj (mul_eq_one_comm.1 hg)
    (ε := c • 1) (by rcases hc with rfl | rfl <;> simp) (by rw [hg', Matrix.mul_smul, mul_one])]
  rcases hc with rfl | rfl <;> simp)

theorem reflHyp_reflHyp (hg : g * gᴴ = 1) (hη : η * ηᴴ = 1) (hc : c = 1 ∨ c = -1)
    (hg' : gᵀ = c • g) (hη' : ηᵀ = -c • η) (y : HypMat k M) :
    reflHyp hg η (reflHyp hg η y) = y - (2 : ℝ) • stringPart y := HypMat.ext (by
  have h1 : (formMat g η)ᵀ = formMat g η * Matrix.fromBlocks (c • 1) 0 0 (-c • 1) := by
    simp [formMat, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, hg', hη']
  rw [mat_reflHyp, mat_reflHyp, antiConj_antiConj (mul_eq_one_comm.1 (formMat_mul hg hη)) ?_ h1,
    map_sub, map_smul, mat_stringPart]
  · conv_lhs => rw [y.mat_eq]
    conv_rhs => enter [1]; rw [y.mat_eq]
    rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply, Matrix.fromBlocks_smul,
      sub_eq_add_neg, Matrix.fromBlocks_neg, Matrix.fromBlocks_add]
    rcases hc with rfl | rfl <;> simp [two_smul]
  · rcases hc with rfl | rfl <;> simp [Matrix.fromBlocks_conjTranspose])

theorem stringPart_stringPart (y : HypMat k M) : stringPart (stringPart y) = stringPart y :=
  HypMat.ext (by rw [mat_stringPart, mat_stringPart, Matrix.toBlocks_fromBlocks₁₂])

theorem stringJ_stringPart (y : HypMat k M) : stringJ (stringPart y) = stringJ y :=
  HypMat.ext (by rw [mat_stringJ, mat_stringJ, mat_stringPart, Matrix.toBlocks_fromBlocks₁₂])

theorem inner_stringPart (x y : HypMat k M) : ⟪stringPart x, y⟫_ℝ = ⟪x, stringPart y⟫_ℝ := by
  rw [HypMat.inner_eq, HypMat.inner_eq, mat_stringPart, mat_stringPart]
  conv_lhs => rw [y.mat_eq]
  conv_rhs => rw [x.mat_eq]
  simp [Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply, Matrix.trace_fromBlocks]

theorem stringPart_reflHyp (hg : g * gᴴ = 1) (y : HypMat k M) :
    stringPart (reflHyp hg η y) = reflHyp hg η (stringPart y) := HypMat.ext (by
  rw [mat_stringPart, toBlocks₁₂_reflHyp, reflHyp_blocks, mat_stringPart,
    Matrix.toBlocks_fromBlocks₁₁, Matrix.toBlocks_fromBlocks₁₂]
  simp [blockInv])

theorem stringInv_smul (c : ℂ) (f : Matrix (Fin k) (Fin M) ℂ) :
    stringInv g η (c • f) = star c • stringInv g η f := by
  have h : (c • f).map star = star c • f.map star := by
    ext i j
    simp
  rw [stringInv, stringInv, h, Matrix.mul_smul, Matrix.smul_mul]

theorem stringJ_reflHyp (hg : g * gᴴ = 1) (y : HypMat k M) :
    stringJ (reflHyp hg η y) = -reflHyp hg η (stringJ y) := HypMat.ext (by
  rw [map_neg, mat_stringJ, toBlocks₁₂_reflHyp, reflHyp_blocks, mat_stringJ,
    Matrix.toBlocks_fromBlocks₁₁, Matrix.toBlocks_fromBlocks₁₂, stringInv_smul,
    Matrix.fromBlocks_neg]
  simp [blockInv])

end reflection

/-! ### The rotation `K_L` -/

/-- `K_L ∈ su(2)_L` with `K_L² = -1` and `K_L J_L = -J_L K_L` on `y_6, …, y_9`. -/
def KL : Matrix (Fin 9) (Fin 9) ℝ := Erot 5 7 - Erot 6 8

/-- The matrix `K_L` as integers. -/
def rotKL (K M : ℕ) : ℤ := erot 5 7 K M - erot 6 8 K M

theorem KL_apply (K M : Fin 9) : KL K M = rotKL K M := by
  rw [KL, Matrix.sub_apply, Erot_apply, Erot_apply, rotKL, Int.cast_sub]
  rfl

theorem rotKL_eq (K M : Fin 9) : (rotKL K M : ℝ) = (1 : ℤ) * KL K M := by
  rw [KL_apply, Int.cast_one, one_mul]

theorem KL_transpose : KLᵀ = -KL := by
  rw [KL, Matrix.transpose_sub, Erot_transpose, Erot_transpose, neg_sub_neg, neg_sub]

theorem KL_eq_zero {L : Fin 9} (hL : L.val < 5) (M : Fin 9) : KL M L = 0 := by
  have h : ∀ L M : Fin 9, L.val < 5 → rotKL M L = 0 := by decide +kernel
  rw [KL_apply, h L M hL, Int.cast_zero]

theorem KL_sq {L : Fin 9} (hL : ¬L.val < 5) (M : Fin 9) :
    (KL * KL) M L = if M = L then -1 else 0 := by
  have h : ∀ L M : Fin 9, ¬L.val < 5 →
      ∑ N : Fin 9, rotKL M N * rotKL N L = if M = L then -1 else 0 := by decide +kernel
  have h1 := congrArg (Int.cast (R := ℝ)) (h L M hL)
  push_cast at h1
  simpa only [Matrix.mul_apply, KL_apply] using h1

theorem JL_mul_KL : JL * KL = -(KL * JL) := by
  have h : ∀ L M : Fin 9, ∑ N : Fin 9, rotJL M N * rotKL N L =
      -∑ N : Fin 9, rotKL M N * rotJL N L := by decide +kernel
  have h2 (K M : Fin 9) : JL K M = rotJL K M := by rw [rotJL_eq, Int.cast_one, one_mul]
  ext M L
  have h1 := congrArg (Int.cast (R := ℝ)) (h L M)
  push_cast at h1
  simpa only [Matrix.neg_apply, Matrix.mul_apply, KL_apply, h2] using h1

/-- The rotation `K_L` is `0` on the spinors in `S_+`. -/
theorem spinRep_KL_mul_projPlus : spinRep Gam KL * projPlus = 0 :=
  eq_of_isEmpty (D := 8) (by norm_num) (l := mul 4 16 (Table.listS 4 16 9 tab9 rotKL) tabPlus)
    (l' := []) (by
      rw [eval_mul table_Gam.size, Table.eval_listS table_Gam rotKL_eq, ← two_projPlus,
        Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      norm_num) (by simp) (by decide +kernel)

/-- The rotation `K_L` has the square `-1` on the spinors in `S_-`. -/
theorem spinRep_KL_sq : spinRep Gam KL * spinRep Gam KL = projPlus - 1 :=
  eq_of_isEmpty (D := 16) (by norm_num)
    (l := mul 4 16 (Table.listS 4 16 9 tab9 rotKL) (Table.listS 4 16 9 tab9 rotKL))
    (l' := add (smul 8 tabPlus) [(0, -16)]) (by
      rw [eval_mul table_Gam.size, Table.eval_listS table_Gam rotKL_eq, Matrix.smul_mul,
        Matrix.mul_smul, smul_smul]
      norm_num) (by
      rw [eval_add, eval_smul, ← two_projPlus,
        show ([(0, -16)] : List (ℕ × ℤ)) = smul (-16) [(0, 1)] from rfl, eval_smul, ← one_eq_eval]
      push_cast
      module) (by decide +kernel)

theorem spinRep_JL_mul_KL :
    spinRep Gam JL * spinRep Gam KL = -(spinRep Gam KL * spinRep Gam JL) :=
  eq_of_isEmpty (D := 16) (by norm_num)
    (l := mul 4 16 (Table.listS 4 16 9 tab9 rotJL) (Table.listS 4 16 9 tab9 rotKL))
    (l' := smul (-1) (mul 4 16 (Table.listS 4 16 9 tab9 rotKL) (Table.listS 4 16 9 tab9 rotJL)))
    (by
      rw [eval_mul table_Gam.size, Table.eval_listS table_Gam rotKL_eq,
        Table.eval_listS table_Gam rotJL_eq, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      norm_num) (by
      rw [eval_smul, eval_mul table_Gam.size, Table.eval_listS table_Gam rotKL_eq,
        Table.eval_listS table_Gam rotJL_eq, Matrix.smul_mul, Matrix.mul_smul]
      push_cast
      module) (by decide +kernel)

/-! ### The involution of the fields -/

section model

variable {k M : ℕ} {g : Matrix (Fin k) (Fin k) ℂ} {η : Matrix (Fin M) (Fin M) ℂ}

/-- **The involution** of the model of `k` D0-branes and `M` D4-branes for the forms `g` and `η`,
one symmetric and the other antisymmetric. -/
theorem d4_involution (hg : g * gᴴ = 1) (hη : η * ηᴴ = 1) {c : ℂ} (hc : c = 1 ∨ c = -1)
    (hg' : gᵀ = c • g) (hη' : ηᵀ = -c • η) :
    (d4Grading k M).Involution (d4Colour k M) Gam (reflAlg g) (reflHyp hg η) KL where
  br := reflAlg_br hg
  act := reflHyp_act hg hη
  inner := inner_reflAlg hg
  inner' := inner_reflHyp hg hη
  sq := reflAlg_reflAlg hg hc hg'
  sq' := reflHyp_reflHyp hg hη hc hg' hη'
  q_q := stringPart_stringPart
  inner_q := inner_stringPart
  j_q := stringJ_stringPart
  q_comm := stringPart_reflHyp hg
  j_anti := stringJ_reflHyp hg
  K_skew := KL_transpose
  K_zero L hL := KL_eq_zero (by simpa [d4Grading] using hL)
  K_sq L hL := KL_sq (by simpa [d4Grading] using hL)
  K_J := JL_mul_KL
  S_Pf := spinRep_KL_mul_projPlus
  S_sq := spinRep_KL_sq
  S_Js := spinRep_JL_mul_KL

/-- The fields which are fixed by the involution in the model of `k` D0-branes and `M` D4-branes:
`x_K = -g⁻¹ x_Kᵗ g`, `Y_K = g⁻¹ Y_Kᵗ g`, and `f_K = ∑ L, A_KL g⁻¹ f̄_L η` for the strings. `A` is
the matrix `K_L` for the bosons and its spin representation for the fermions. -/
def IsFixed {κ : Type*} [Fintype κ] (g : Matrix (Fin k) (Fin k) ℂ) (η : Matrix (Fin M) (Fin M) ℂ)
    (A : Matrix κ κ ℝ) (z : Bos κ (d4U k M)) : Prop :=
  (∀ K, blockInv g (-1) (z K).fst.mat = (z K).fst.mat) ∧
  (∀ K, blockInv g 1 (z K).snd.mat.toBlocks₁₁ = (z K).snd.mat.toBlocks₁₁) ∧
  ∀ K, ∑ L, A K L • stringInv g η (z L).snd.mat.toBlocks₁₂ = (z K).snd.mat.toBlocks₁₂

theorem HypMat.ext_blocks {x y : HypMat k M} (h1 : x.mat.toBlocks₁₁ = y.mat.toBlocks₁₁)
    (h2 : x.mat.toBlocks₁₂ = y.mat.toBlocks₁₂) : x = y :=
  HypMat.ext (by rw [x.mat_eq, y.mat_eq, h1, h2])

theorem stringInv_sum {ι : Type*} [Fintype ι] (a : ι → ℝ) (f : ι → Matrix (Fin k) (Fin M) ℂ) :
    stringInv g η (∑ l, a l • f l) = ∑ l, a l • stringInv g η (f l) := by
  have h : (∑ l, a l • f l).map star = ∑ l, a l • (f l).map star := by
    ext i j
    simp [Matrix.sum_apply]
  simp only [stringInv, h, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]

/-- The fixed fields are the fixed points of the involution. -/
theorem isFixed_iff {κ : Type*} [Fintype κ] (hg : g * gᴴ = 1) (A : Matrix κ κ ℝ)
    (z : Bos κ (d4U k M)) :
    IsFixed g η A z ↔ (d4Grading k M).invol (reflAlg g) (reflHyp hg η) A z = z := by
  have e1 (K : κ) : ((d4Grading k M).invol (reflAlg g) (reflHyp hg η) A z K).fst.mat =
      blockInv g (-1) (z K).fst.mat := by rw [Grading.invol_fst, mat_reflAlg']
  let b : HypMat k M →ₗ[ℝ] Matrix (Fin k) (Fin k) ℂ :=
    { toFun := fun y => y.mat.toBlocks₁₁
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have b1 (y : HypMat k M) : b (stringPart y) = 0 := by
    change (stringPart y).mat.toBlocks₁₁ = 0
    rw [mat_stringPart, Matrix.toBlocks_fromBlocks₁₁]
  have b2 (y : HypMat k M) : stringBlock (stringPart y) = stringBlock y := by
    change (stringPart y).mat.toBlocks₁₂ = y.mat.toBlocks₁₂
    rw [mat_stringPart, Matrix.toBlocks_fromBlocks₁₂]
  have e2 (K : κ) : ((d4Grading k M).invol (reflAlg g) (reflHyp hg η) A z K).snd.mat.toBlocks₁₁ =
      blockInv g 1 (z K).snd.mat.toBlocks₁₁ := by
    rw [Grading.invol_snd, toBlocks₁₁_reflHyp]
    change blockInv g 1 (b ((z K).snd - stringPart (z K).snd +
      ∑ l, A K l • stringPart (z l).snd)) = _
    simp only [map_add, map_sub, map_sum, map_smul, b1, sub_zero, smul_zero, sum_const_zero,
      add_zero]
    rfl
  have e3 (K : κ) : ((d4Grading k M).invol (reflAlg g) (reflHyp hg η) A z K).snd.mat.toBlocks₁₂ =
      ∑ L, A K L • stringInv g η (z L).snd.mat.toBlocks₁₂ := by
    rw [Grading.invol_snd, toBlocks₁₂_reflHyp, ← stringInv_sum]
    change stringInv g η (stringBlock ((z K).snd - stringPart (z K).snd +
      ∑ l, A K l • stringPart (z l).snd)) = _
    simp only [map_add, map_sub, map_sum, map_smul, b2, sub_self, zero_add]
    rfl
  refine ⟨fun h => ?_, fun h => ⟨fun K => ?_, fun K => ?_, fun K => ?_⟩⟩
  · ext1 K
    refine WithLp.ofLp_injective 2 (Prod.ext (UAlg.ext ?_) (HypMat.ext_blocks ?_ ?_))
    · exact (e1 K).trans (h.1 K)
    · exact (e2 K).trans (h.2.1 K)
    · exact (e3 K).trans (h.2.2 K)
  · rw [← e1, h]
  · rw [← e2, h]
  · rw [← e3, h]

theorem blockInv_add (c : ℂ) (A B : Matrix (Fin k) (Fin k) ℂ) :
    blockInv g c (A + B) = blockInv g c A + blockInv g c B := by
  simp only [blockInv, Matrix.transpose_add, mul_add, add_mul, smul_add]

theorem blockInv_smul (c : ℂ) (r : ℝ) (A : Matrix (Fin k) (Fin k) ℂ) :
    blockInv g c (r • A) = r • blockInv g c A := by
  simp only [blockInv, Matrix.transpose_smul, Matrix.mul_smul, Matrix.smul_mul, smul_comm r]

theorem stringInv_add (f f' : Matrix (Fin k) (Fin M) ℂ) :
    stringInv g η (f + f') = stringInv g η f + stringInv g η f' := by
  have h : (f + f').map star = f.map star + f'.map star := by
    ext i j
    simp
  simp only [stringInv, h, Matrix.mul_add, Matrix.add_mul]

theorem IsFixed.add {κ : Type*} [Fintype κ] {A : Matrix κ κ ℝ} {z z' : Bos κ (d4U k M)}
    (h : IsFixed g η A z) (h' : IsFixed g η A z') : IsFixed g η A (z + z') := by
  refine ⟨fun K => ?_, fun K => ?_, fun K => ?_⟩
  · have h1 := blockInv_add (g := g) (-1) (z K).fst.mat (z' K).fst.mat
    rw [h.1, h'.1] at h1
    exact h1
  · have h1 := blockInv_add (g := g) 1 (z K).snd.mat.toBlocks₁₁ (z' K).snd.mat.toBlocks₁₁
    rw [h.2.1, h'.2.1] at h1
    exact h1
  · have h1 := congrArg₂ (· + ·) (h.2.2 K) (h'.2.2 K)
    simp only [← sum_add_distrib, ← smul_add, ← stringInv_add] at h1
    exact h1

theorem IsFixed.smul {κ : Type*} [Fintype κ] {A : Matrix κ κ ℝ} {z : Bos κ (d4U k M)} (r : ℝ)
    (h : IsFixed g η A z) : IsFixed g η A (r • z) := by
  refine ⟨fun K => ?_, fun K => ?_, fun K => ?_⟩
  · have h1 := blockInv_smul (g := g) (-1) r (z K).fst.mat
    rw [h.1] at h1
    exact h1
  · have h1 := blockInv_smul (g := g) 1 r (z K).snd.mat.toBlocks₁₁
    rw [h.2.1] at h1
    exact h1
  · have h1 := congrArg (r • ·) (h.2.2 K)
    have h2 (f : Matrix (Fin k) (Fin M) ℂ) : r • stringInv g η f = stringInv g η (r • f) := by
      rw [← Complex.coe_smul, ← Complex.coe_smul, stringInv_smul, Complex.star_def,
        Complex.conj_ofReal]
    simp only [smul_sum, smul_comm r, h2] at h1
    exact h1

theorem isFixed_zero {κ : Type*} [Fintype κ] (A : Matrix κ κ ℝ) :
    IsFixed g η A (0 : Bos κ (d4U k M)) := by
  refine ⟨fun K => ?_, fun K => ?_, fun K => ?_⟩
  · change blockInv g (-1) 0 = 0
    simp [blockInv]
  · change blockInv g 1 0 = 0
    simp [blockInv]
  · refine sum_eq_zero fun L _ => ?_
    change A K L • stringInv g η 0 = 0
    simp [stringInv]

/-! ### The field content -/

/-- The bosons at the orientifold, as a subspace. -/
def oriBosSub (g : Matrix (Fin k) (Fin k) ℂ) (η : Matrix (Fin M) (Fin M) ℂ) :
    Submodule ℝ (d4Bos k M) where
  carrier := {z | IsFixed g η KL ((d4 k M).bos z)}
  add_mem' h h' := by
    rw [Set.mem_ofPred_eq, map_add]
    exact IsFixed.add h h'
  zero_mem' := by
    rw [Set.mem_ofPred_eq, map_zero]
    exact isFixed_zero KL
  smul_mem' r z h := by
    rw [Set.mem_ofPred_eq, map_smul]
    exact IsFixed.smul r h

/-- The fermions at the orientifold, as a subspace. -/
def oriFerSub (g : Matrix (Fin k) (Fin k) ℂ) (η : Matrix (Fin M) (Fin M) ℂ) :
    Submodule ℝ (d4Fer k M) where
  carrier := {ψ | IsFixed g η (spinRep Gam KL) ((d4 k M).fer ψ)}
  add_mem' h h' := by
    rw [Set.mem_ofPred_eq, map_add]
    exact IsFixed.add h h'
  zero_mem' := by
    rw [Set.mem_ofPred_eq, map_zero]
    exact isFixed_zero _
  smul_mem' r z h := by
    rw [Set.mem_ofPred_eq, map_smul]
    exact IsFixed.smul r h

variable (g η)

/-- The bosons at the orientifold. -/
def oriBos : Type := ↥(oriBosSub g η)

noncomputable instance : NormedAddCommGroup (oriBos g η) :=
  inferInstanceAs (NormedAddCommGroup ↥(oriBosSub g η))
noncomputable instance : InnerProductSpace ℝ (oriBos g η) :=
  inferInstanceAs (InnerProductSpace ℝ ↥(oriBosSub g η))
instance : FiniteDimensional ℝ (oriBos g η) :=
  inferInstanceAs (FiniteDimensional ℝ ↥(oriBosSub g η))
noncomputable instance : MeasurableSpace (oriBos g η) := borel _
instance : BorelSpace (oriBos g η) := ⟨rfl⟩

/-- The fermions at the orientifold. -/
def oriFer : Type := ↥(oriFerSub g η)

noncomputable instance : NormedAddCommGroup (oriFer g η) :=
  inferInstanceAs (NormedAddCommGroup ↥(oriFerSub g η))
noncomputable instance : InnerProductSpace ℝ (oriFer g η) :=
  inferInstanceAs (InnerProductSpace ℝ ↥(oriFerSub g η))
instance : FiniteDimensional ℝ (oriFer g η) :=
  inferInstanceAs (FiniteDimensional ℝ ↥(oriFerSub g η))

/-- **The field content at the orientifold**: the part of the model of `k` D0-branes and `M`
D4-branes which is fixed by the involution. -/
noncomputable def ori :
    FieldContent (Fin 9) (Fin 16) (d4U k M) (oriBos g η) (oriFer g η) where
  bos := (d4 k M).bos.comp (oriBosSub g η).subtypeₗᵢ
  fer := (d4 k M).fer.comp (oriFerSub g η).subtypeₗᵢ

variable {g η}

theorem mem_range_oriBos {z : Bos (Fin 9) (d4U k M)} : z ∈ Set.range (ori g η).bos ↔
    z ∈ (d4Grading k M).bosSub (UAlg k) ∧ IsFixed g η KL z :=
  ⟨by rintro ⟨y, rfl⟩; exact ⟨y.1.2, y.2⟩, fun h => ⟨⟨⟨z, h.1⟩, h.2⟩, rfl⟩⟩

theorem mem_range_oriFer {ψ : Bos (Fin 16) (d4U k M)} : ψ ∈ Set.range (ori g η).fer ↔
    ψ ∈ (d4Grading k M).ferSub (UAlg k) ∧ IsFixed g η (spinRep Gam KL) ψ :=
  ⟨by rintro ⟨y, rfl⟩; exact ⟨y.1.2, y.2⟩, fun h => ⟨⟨⟨ψ, h.1⟩, h.2⟩, rfl⟩⟩

variable (g η) in
/-- What is used of the forms `g` on the space of the D0-branes and `η` on the space of the
flavours: they are unitary, and one is symmetric and the other antisymmetric. -/
structure IsFormPair : Prop where
  g_unit : g * gᴴ = 1
  η_unit : η * ηᴴ = 1
  tr : ∃ c : ℂ, (c = 1 ∨ c = -1) ∧ gᵀ = c • g ∧ ηᵀ = -c • η

theorem IsFormPair.involution (h : IsFormPair g η) :
    (d4Grading k M).Involution (d4Colour k M) Gam (reflAlg g) (reflHyp h.g_unit η) KL :=
  have ⟨_, h1, h2, h3⟩ := h.tr
  d4_involution h.g_unit h.η_unit h1 h2 h3

theorem IsFormPair.isFixedPart (h : IsFormPair g η) : (ori g η).IsFixedPart (d4 k M)
    ((d4Grading k M).invol (reflAlg g) (reflHyp h.g_unit η) KL)
    ((d4Grading k M).invol (reflAlg g) (reflHyp h.g_unit η) (spinRep Gam KL)) :=
  h.involution.isFixedPart d4_adapted isGamma_Gam
    (fun z => by rw [mem_range_oriBos, isFixed_iff h.g_unit])
    (fun ψ => by rw [mem_range_oriFer, isFixed_iff h.g_unit])

/-- **The involution commutes with the supercharges**: `E_a`, `B_a` map the fixed bosons to the
fixed fermions, so that `D_a` of the model at the orientifold is the restriction. -/
theorem ori_compatible (h : IsFormPair g η) {a : EuclideanSpace ℝ (Fin 16)} (ha : a ∈ Splus) :
    (ori g η).Compatible (d4Colour k M).tot Gam a.ofLp :=
  h.involution.compatible d4_adapted isGamma_Gam (d4_spinor ha) h.isFixedPart

/-- `L_a z = E_b (w z)` with `b = Γ_T a ∈ S_+` and the weights `w`. -/
theorem vertex_wt (a : Fin 16 → ℝ) : (vertex fun K => wt K • (Gam K * GamT) *ᵥ a :
      Bos (Fin 9) (d4U k M) →L[ℝ] Bos (Fin 16) (d4U k M)) =
    (vertex fun K => Gam K *ᵥ (GamT *ᵥ a)) ∘L spin (Matrix.diagonal wt) := by
  ext1 z
  ext1 α
  rw [ContinuousLinearMap.comp_apply, vertex_apply, vertex_apply]
  refine sum_congr rfl fun K _ => ?_
  rw [spin_apply, sum_eq_single K (fun L _ hL => by
    rw [Matrix.diagonal_apply_ne' _ hL, zero_smul]) (by simp), Matrix.diagonal_apply_eq,
    smul_smul, Pi.smul_apply, smul_eq_mul, Matrix.mulVec_mulVec, mul_comm]

theorem wt_mul_KL : Matrix.diagonal wt * KL = KL * Matrix.diagonal wt := by
  ext K L
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
  fin_cases K <;> fin_cases L <;> simp [KL, Erot, wt]

theorem wt_mul_JL : JL * Matrix.diagonal wt = Matrix.diagonal wt * JL := by
  ext K L
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
  fin_cases K <;> fin_cases L <;> simp [JL, wt]

/-- The weights map the bosons of the model to bosons. -/
theorem d4_wt_mem (z : d4Bos k M) :
    spin (Matrix.diagonal wt) ((d4 k M).bos z) ∈ Set.range (d4 k M).bos := by
  refine Grading.mem_range_bos.2 (Grading.spin_mem_bos (G := d4Grading k M) (fun K hK L hL => ?_)
    wt_mul_JL z.2)
  have h : K ≠ L := fun h => hL (h ▸ hK)
  exact ⟨Matrix.diagonal_apply_ne _ h, Matrix.diagonal_apply_ne' _ h⟩

namespace IsFormPair

theorem spin_wt_invol (h : IsFormPair g η) (z : Bos (Fin 9) (d4U k M)) :
    spin (Matrix.diagonal wt) ((d4Grading k M).invol (reflAlg g) (reflHyp h.g_unit η) KL z) =
      (d4Grading k M).invol (reflAlg g) (reflHyp h.g_unit η) KL (spin (Matrix.diagonal wt) z) :=
  Grading.spin_invol wt_mul_KL z

/-- The mass terms commute with the involution. -/
theorem vertex_wt_invol (h : IsFormPair g η) {a : EuclideanSpace ℝ (Fin 16)} (ha : a ∈ Splus)
    (z : Bos (Fin 9) (d4U k M)) : vertex (fun K => wt K • (Gam K * GamT) *ᵥ a.ofLp)
      ((d4Grading k M).invol (reflAlg g) (reflHyp h.g_unit η) KL z) =
    (d4Grading k M).invol (reflAlg g) (reflHyp h.g_unit η) (spinRep Gam KL)
      (vertex (fun K => wt K • (Gam K * GamT) *ᵥ a.ofLp) z) := by
  have hb : (d4Grading k M).Spinor (GamT *ᵥ a.ofLp) := d4_spinor (GamT_mulVec_mem ha)
  have h2 := h.involution.vertex_invol_E isGamma_Gam hb (spin (Matrix.diagonal wt) z)
  rw [vertex_wt, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, h.spin_wt_invol,
    h2]

/-- The mass terms of the supercharges, too, map the fixed bosons to the fixed fermions. -/
theorem fitsMass (h : IsFormPair g η) {a : EuclideanSpace ℝ (Fin 16)} (ha : a ∈ Splus) :
    (ori g η).FitsMass (d4Colour k M).tot Gam wt GamT a.ofLp where
  toCompatible := ori_compatible h ha
  L_mem := h.isFixedPart.lin_mem (V := vertex fun K => wt K • (Gam K * GamT) *ᵥ a.ofLp)
    (d4L_mem ha) (h.vertex_wt_invol ha)

/-- The transposes of the derivatives of `B_a` map the fermions to bosons. -/
theorem adjoint_quadF'_mem (h : IsFormPair g η) {a : EuclideanSpace ℝ (Fin 16)} (ha : a ∈ Splus)
    (z : oriBos g η) (ψ : oriFer g η) :
    adjoint ((d4Colour k M).tot.quadF' (fun K L => (1 / 2 : ℝ) • (Gam K * Gam L) *ᵥ a.ofLp)
      ((ori g η).bos z)) ((ori g η).fer ψ) ∈ Set.range (ori g η).bos :=
  h.involution.adjoint_quadF'_mem d4_adapted isGamma_Gam (d4_spinor ha) spinRep_JL_mul_projPlus
    h.isFixedPart z ψ

/-- The transposes of the mass terms map the fermions to bosons. -/
theorem adjoint_mass_mem (h : IsFormPair g η) {a : EuclideanSpace ℝ (Fin 16)} (ha : a ∈ Splus)
    (ψ : oriFer g η) : adjoint (vertex fun K => wt K • (Gam K * GamT) *ᵥ a.ofLp)
      ((ori g η).fer ψ) ∈ Set.range (ori g η).bos := by
  obtain ⟨y, hy⟩ := (ori_compatible h (GamT_mulVec_mem ha)).adjoint_E_mem ψ
  have h1 := h.isFixedPart.mem_bos d4_wt_mem h.spin_wt_invol y
  rw [hy] at h1
  rwa [vertex_wt, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.comp_apply, adjoint_spin,
    Matrix.diagonal_transpose]

end IsFormPair

end model

/-! ### Examples -/

/-- `Sp(1)` with three flavours: `g` is the antisymmetric form on `ℂ²` and `η = 1`. -/
example : IsFormPair (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℂ)
    (1 : Matrix (Fin 3) (Fin 3) ℂ) where
  g_unit := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  η_unit := by simp
  tr := ⟨-1, .inr rfl, by ext i j; fin_cases i <;> fin_cases j <;> simp, by simp⟩

/-- The Lie algebra of `Sp(1)` is `su(2)`: the fields `x_K` at the orientifold are the matrices of
trace 0. -/
example (x : Matrix (Fin 2) (Fin 2) ℂ) :
    blockInv !![0, 1; -1, 0] (-1) x = x ↔ x.trace = 0 := by
  have h : blockInv !![0, 1; -1, 0] (-1) x = x - x.trace • 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [blockInv, Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace_fin_two]
  rw [h, sub_eq_self]
  refine ⟨fun h1 => by simpa using congrFun (congrFun h1 0) 0, fun h1 => by rw [h1, zero_smul]⟩

end LeanD0D4
