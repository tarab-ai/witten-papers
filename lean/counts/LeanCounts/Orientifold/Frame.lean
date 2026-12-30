import LeanCounts.Orientifold.Iso
import Mathlib.LinearAlgebra.SymplecticGroup
/-! # Solutions on `V ⊕ V*`

Context: pure mathematics (matrices, linear algebra). Nothing here concerns cryptography or
security.

Source: `papers/orientifold/orientifold.tex`, Section 4: `E = V ⊕ V*` in the cases (1) for
`Sp(k)`, (2) and (3).

* `hypForm`: the form that pairs `V` and `V*`. `IsHalf`: the equations (4.1) in terms of `V`.
* `dbl`: the solution given by `IsHalf`.
* `IsFrame`: an orthonormal basis of an isotropic subspace `V` with `E = V ⊕ V*`.
* `IsFrame.exists_dbl`: a solution with such a subspace has the form `dbl`. -/

open Matrix

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 100] LieAlgebra.ofAssociativeAlgebra

namespace Counts
namespace Orientifold

variable {E F Φ : Type} [Fintype E] [DecidableEq E] [Fintype F] [DecidableEq F]
  [Fintype Φ] [DecidableEq Φ]

/-- the form that pairs `V` and `V*`; for `Sp(k)` it is the matrix `J` of Mathlib. -/
def hypForm (F : Type) [Fintype F] [DecidableEq F] (K : Kind) : Matrix (F ⊕ F) (F ⊕ F) ℂ :=
  fromBlocks 0 ((K.sign : ℂ) • 1) 1 0

theorem hypForm_sp : hypForm F .sp = Matrix.J F ℂ := by
  rw [hypForm, Matrix.J, Kind.sign]; simp

/-- The equations for a solution `X = x ⊕ (-x)`, `B = b ⊕ bᵗ`, `A = α : V* → V`, `I = ι ⊕ 0`. -/
structure IsHalf (K : Kind) (η : Matrix Φ Φ ℂ) (w : ℝ) (ν : Φ → ℝ) (y : F → ℝ) (b α : Matrix F F ℂ)
    (ι : Matrix F Φ ℂ) : Prop where
  b_wt : ⁅diagonal fun i => (y i : ℂ), b⁆ = ((1 - w : ℝ) : ℂ) • b
  α_wt : (diagonal fun i => (y i : ℂ)) * α + α * (diagonal fun i => (y i : ℂ)) = (w : ℂ) • α
  α_tr : αᵀ = (K.sign : ℂ) • α
  ι_wt : (diagonal fun i => (y i : ℂ)) * ι = ι * diagonal fun a => ((1 / 2 + ν a : ℝ) : ℂ)
  complexEq : α * bᵀ - b * α + (K.sign : ℂ) • (ι * η * ιᵀ) = 0
  realEq : α * αᴴ + ⁅b, bᴴ⁆ + ι * ιᴴ = (4 : ℂ) • diagonal fun i => (y i : ℂ)

section
variable {K : Kind} {η : Matrix Φ Φ ℂ} {w : ℝ} {ν : Φ → ℝ} {y : F → ℝ} {b α : Matrix F F ℂ}
    {ι : Matrix F Φ ℂ}

theorem conj_diag (y : F → ℝ) : (diagonal fun i => (y i : ℂ))ᴴ = diagonal fun i => (y i : ℂ) := by
  rw [diagonal_conjTranspose]; exact congrArg _ (funext fun i => Complex.conj_ofReal _)

/-- the matrix `α : V* → V` -/
def upper (α : Matrix F F ℂ) : Matrix (F ⊕ F) (F ⊕ F) ℂ := fromBlocks 0 α 0 0
/-- the matrix `b ⊕ bᵗ` -/
def both (b : Matrix F F ℂ) : Matrix (F ⊕ F) (F ⊕ F) ℂ := fromBlocks b 0 0 bᵀ
/-- the matrix `ι ⊕ 0` -/
def top (ι : Matrix F Φ ℂ) : Matrix (F ⊕ F) Φ ℂ := fromRows ι 0

/-- the equation `[A,B] + I η Iᵗ g = 0` in blocks -/
theorem complex_blocks (K : Kind) (η : Matrix Φ Φ ℂ) (b α : Matrix F F ℂ) (ι : Matrix F Φ ℂ) :
    ⁅upper α, both b⁆ + top ι * η * (top ι)ᵀ * hypForm F K =
      fromBlocks 0 (α * bᵀ - b * α + (K.sign : ℂ) • (ι * η * ιᵀ)) 0 0 := by
  rw [upper, both, top, Ring.lie_def, fromBlocks_multiply, fromBlocks_multiply, transpose_fromRows,
    fromRows_mul,
    fromRows_mul_fromCols, hypForm, fromBlocks_multiply, sub_eq_add_neg, fromBlocks_neg,
    fromBlocks_add, fromBlocks_add]
  simp [sub_eq_add_neg]

/-- the real equation in blocks -/
theorem real_blocks {K : Kind} {b α : Matrix F F ℂ} {ι : Matrix F Φ ℂ}
    (hα : αᵀ = (K.sign : ℂ) • α) :
    ⁅upper α, (upper α)ᴴ⁆ + ⁅both b, (both b)ᴴ⁆ + top ι * (top ι)ᴴ -
        ((top ι)ᵀ * hypForm F K)ᴴ * ((top ι)ᵀ * hypForm F K) =
      fromBlocks (α * αᴴ + ⁅b, bᴴ⁆ + ι * ιᴴ) 0 0 (-(α * αᴴ + ⁅b, bᴴ⁆ + ι * ιᴴ)ᵀ) := by
  have h1 : αᴴᵀ = (K.sign : ℂ) • αᴴ := by rw [← tr_conj, hα, conjTranspose_smul, star_sign]
  have h2 : (α * αᴴ)ᵀ = αᴴ * α := by
    rw [transpose_mul, h1, hα, Matrix.smul_mul, Matrix.mul_smul, smul_smul, sign_mul_self, one_smul]
  have h3 : ⁅b, bᴴ⁆ᵀ = -⁅bᵀ, bᵀᴴ⁆ := by
    rw [Ring.lie_def, Ring.lie_def, transpose_sub, transpose_mul, transpose_mul, tr_conj, neg_sub]
  have h4 : (ι * ιᴴ)ᵀ = ιᵀᴴ * ιᵀ := by rw [transpose_mul, tr_conj]
  have h5 : (top ι)ᵀ * hypForm F K = fromCols 0 ((K.sign : ℂ) • ιᵀ) := by
    rw [top, transpose_fromRows, hypForm, fromCols_mul_fromBlocks]; simp
  have h6 : ((K.sign : ℂ) • ιᵀ)ᴴ * ((K.sign : ℂ) • ιᵀ) = ιᵀᴴ * ιᵀ := by
    rw [conjTranspose_smul, star_sign, Matrix.smul_mul, Matrix.mul_smul, smul_smul, sign_mul_self,
      one_smul]
  rw [h5, upper, both, top, conjTranspose_fromCols_eq_fromRows_conjTranspose,
    conjTranspose_fromRows_eq_fromCols_conjTranspose, fromRows_mul_fromCols, fromRows_mul_fromCols,
    h6, transpose_add, transpose_add, h2, h3, h4, Ring.lie_def, Ring.lie_def,
    fromBlocks_conjTranspose, fromBlocks_conjTranspose, fromBlocks_multiply, fromBlocks_multiply,
    fromBlocks_multiply, fromBlocks_multiply]
  simp only [sub_eq_add_neg, fromBlocks_neg, fromBlocks_add, Matrix.zero_mul, Matrix.mul_zero,
    conjTranspose_zero, add_zero, zero_add, neg_zero, Ring.lie_def]
  congr 1
  abel

theorem lie_both (D b : Matrix F F ℂ) : ⁅fromBlocks D 0 0 (-D), both b⁆ =
    fromBlocks (D * b - b * D) 0 0 (-(D * bᵀ - bᵀ * D)) := by
  rw [both, Ring.lie_def, fromBlocks_multiply, fromBlocks_multiply, sub_eq_add_neg,
    fromBlocks_neg, fromBlocks_add]
  simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, neg_zero, Matrix.neg_mul,
    Matrix.mul_neg, neg_neg, sub_eq_add_neg, neg_add]

theorem lie_upper (D α : Matrix F F ℂ) : ⁅fromBlocks D 0 0 (-D), upper α⁆ =
    fromBlocks 0 (D * α + α * D) 0 0 := by
  rw [upper, Ring.lie_def, fromBlocks_multiply, fromBlocks_multiply, sub_eq_add_neg,
    fromBlocks_neg, fromBlocks_add]
  simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, neg_zero, Matrix.mul_neg,
    neg_neg]

/-- the solution on `V ⊕ V*` -/
def dbl (h : IsHalf K η w ν y b α ι) : Vac (hypForm F K) η w ν where
  X := fromBlocks (diagonal fun i => (y i : ℂ)) 0 0 (-diagonal fun i => (y i : ℂ))
  A := upper α
  B := both b
  I := top ι
  herm := by
    rw [IsHermitian, fromBlocks_conjTranspose, conjTranspose_neg, conj_diag, conjTranspose_zero]
  adjX := by
    have h1 := diagonal_transpose fun i => (y i : ℂ)
    generalize (diagonal fun i => (y i : ℂ)) = D at h1 ⊢
    rw [hypForm, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_multiply, fromBlocks_neg,
      transpose_neg, h1]
    simp
  hypA := by
    rw [hypForm, upper, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_multiply, h.α_tr]
    simp [smul_smul, sign_mul_self]
  hypB := by
    rw [hypForm, both, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_multiply]
    simp
  eqA := by
    rw [lie_upper, h.α_wt, upper, fromBlocks_smul]; simp
  eqB := by
    have h1 := congrArg transpose h.b_wt
    rw [Ring.lie_def, transpose_sub, transpose_mul, transpose_mul, diagonal_transpose,
      transpose_smul] at h1
    rw [lie_both, both, fromBlocks_smul, ← h1, ← h.b_wt, Ring.lie_def, neg_sub]; simp
  eqI := by
    rw [top, fromBlocks_mul_fromRows, fromRows_mul, h.ι_wt]; simp
  complexEq := by rw [complex_blocks, h.complexEq, fromBlocks_zero]
  realEq := by
    rw [real_blocks h.α_tr, h.realEq, fromBlocks_smul, transpose_smul, diagonal_transpose,
      smul_neg]; simp

/-! ### Frames -/

/-- The columns of `T` are an orthonormal basis of a subspace `V`, isotropic for `g`, and the
whole space is `V ⊕ V*`. -/
structure IsFrame (g : Matrix E E ℂ) (T : Matrix E F ℂ) : Prop where
  iso : Tᴴ * T = 1
  isotropic : Tᵀ * g * T = 0
  total : T * Tᴴ + gᴴ * (T * Tᴴ)ᵀ * g = 1

/-- the orthonormal basis of the dual space -/
def dualFrame (K : Kind) (g : Matrix E E ℂ) (T : Matrix E F ℂ) : Matrix E F ℂ :=
  (K.sign : ℂ) • (gᴴ * Tᴴᵀ)

section
variable {g : Matrix E E ℂ} {T : Matrix E F ℂ}

theorem conjTranspose_dualFrame (T : Matrix E F ℂ) :
    (dualFrame K g T)ᴴ = (K.sign : ℂ) • (Tᵀ * g) := by
  rw [dualFrame, conjTranspose_smul, star_sign, conjTranspose_mul, conjTranspose_conjTranspose,
    ← tr_conj, conjTranspose_conjTranspose]

/-- `T† M T` and the dual basis -/
theorem dual_conj (hF : Forms K g η ν) (T : Matrix E F ℂ) {M : Matrix E E ℂ} (c : ℂ)
    (h : g * M = c • (Mᵀ * g)) :
    (dualFrame K g T)ᴴ * M * dualFrame K g T = c • (Tᴴ * M * T)ᵀ := by
  rw [conjTranspose_dualFrame, dualFrame]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, sign_mul_self, one_smul]
  calc Tᵀ * g * M * (gᴴ * Tᴴᵀ) = Tᵀ * (g * M) * gᴴ * Tᴴᵀ := by simp only [Matrix.mul_assoc]
    _ = c • (Tᵀ * Mᵀ * (g * gᴴ) * Tᴴᵀ) := by
        rw [h]; simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
    _ = _ := by
        rw [hF.g_unit', Matrix.mul_one, transpose_mul, transpose_mul, Matrix.mul_assoc]

theorem IsFrame.dual_mul (h : IsFrame g T) : (dualFrame K g T)ᴴ * T = 0 := by
  rw [conjTranspose_dualFrame, Matrix.smul_mul, h.isotropic, smul_zero]

theorem IsFrame.mul_dual (h : IsFrame g T) : Tᴴ * dualFrame K g T = 0 := by
  have := congrArg conjTranspose (h.dual_mul (K := K))
  rwa [conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_zero] at this

theorem dual_iso (hF : Forms K g η ν) (h : Tᴴ * T = 1) :
    (dualFrame K g T)ᴴ * dualFrame K g T = 1 := by
  have h1 := dual_conj hF T (M := 1) 1 (by simp)
  rwa [Matrix.mul_one, Matrix.mul_one, h, transpose_one, one_smul] at h1

theorem dual_mul_conjTranspose (T : Matrix E F ℂ) :
    dualFrame K g T * (dualFrame K g T)ᴴ = gᴴ * (T * Tᴴ)ᵀ * g := by
  rw [conjTranspose_dualFrame, dualFrame, transpose_mul]
  simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, sign_mul_self, one_smul,
    Matrix.mul_assoc]

/-- the orthonormal basis of `V ⊕ V*` -/
def full (K : Kind) (g : Matrix E E ℂ) (T : Matrix E F ℂ) : Matrix E (F ⊕ F) ℂ :=
  fromCols T (dualFrame K g T)

theorem full_conj (M : Matrix E E ℂ) : (full K g T)ᴴ * M * full K g T =
    fromBlocks (Tᴴ * M * T) (Tᴴ * M * dualFrame K g T) ((dualFrame K g T)ᴴ * M * T)
      ((dualFrame K g T)ᴴ * M * dualFrame K g T) := by
  rw [full, conjTranspose_fromCols_eq_fromRows_conjTranspose, fromRows_mul, fromRows_mul_fromCols]

theorem IsFrame.full_iso (hF : Forms K g η ν) (h : IsFrame g T) :
    (full K g T)ᴴ * full K g T = 1 := by
  have h1 := full_conj (K := K) (g := g) (T := T) 1
  simp only [Matrix.mul_one] at h1
  rw [h1, h.iso, h.mul_dual, h.dual_mul, dual_iso hF h.iso, fromBlocks_one]

theorem IsFrame.full_iso' (h : IsFrame g T) : full K g T * (full K g T)ᴴ = 1 := by
  rw [full, conjTranspose_fromCols_eq_fromRows_conjTranspose, fromCols_mul_fromRows,
    dual_mul_conjTranspose, h.total]

theorem IsFrame.full_form (hF : Forms K g η ν) (h : IsFrame g T) :
    (full K g T)ᵀ * g * full K g T = hypForm F K := by
  have h1 : Tᵀ * g = (K.sign : ℂ) • (dualFrame K g T)ᴴ := by
    rw [conjTranspose_dualFrame, smul_smul, sign_mul_self, one_smul]
  have h2 : (dualFrame K g T)ᵀ * g = Tᴴ := by
    rw [dualFrame, transpose_smul, transpose_mul, transpose_transpose, hF.g_conj]
    simp only [Matrix.mul_smul, smul_smul, sign_mul_self, one_smul]
    rw [Matrix.mul_assoc, hF.g_unit, Matrix.mul_one]
  rw [full, transpose_fromCols, fromRows_mul, h1, h2, fromRows_mul_fromCols, Matrix.smul_mul,
    Matrix.smul_mul, h.dual_mul, dual_iso hF h.iso, h.iso, h.mul_dual, smul_zero, hypForm]

/-- A solution with a frame on which `X` and `B` act by `y` and `b`, on which `A = 0`, and which
contains the strings, has the form `dbl`. -/
theorem IsFrame.exists_dbl (h : IsFrame g T) (hF : Forms K g η ν) (z : Vac g η w ν)
    (hX : z.X * T = T * diagonal fun i => (y i : ℂ)) (hB : z.B * T = T * b)
    (hB' : Tᴴ * z.B = b * Tᴴ) (hA : z.A * T = 0) (hI : z.I = T * ι) :
    ∃ hh : IsHalf K η w ν y b (Tᴴ * z.A * dualFrame K g T) ι, z.Iso (full K g T) (dbl hh) := by
  set S := dualFrame K g T with hS
  set α := Tᴴ * z.A * S with hα
  let D : Matrix F F ℂ := diagonal fun i => (y i : ℂ)
  have hD : Dᵀ = D := diagonal_transpose _
  have hX' : Tᴴ * z.X = D * Tᴴ := by
    have := congrArg conjTranspose hX
    rwa [conjTranspose_mul, conjTranspose_mul, z.herm, conj_diag] at this
  let z' := z.pull (full K g T) h.full_iso'
  have h1 : ∀ {M : Matrix E E ℂ} {m : Matrix F F ℂ} (c : ℂ), g * M = c • (Mᵀ * g) →
      M * T = T * m → Tᴴ * M = m * Tᴴ →
        (full K g T)ᴴ * M * full K g T = fromBlocks m 0 0 (c • mᵀ) := by
    intro M m c h2 h3 h4
    have h5 : Tᴴ * M * T = m := by rw [h4, Matrix.mul_assoc, h.iso, Matrix.mul_one]
    rw [full_conj, h5, dual_conj hF T c h2, h5]
    rw [h4, Matrix.mul_assoc, h.mul_dual, Matrix.mul_zero, Matrix.mul_assoc _ M, h3,
      ← Matrix.mul_assoc, h.dual_mul, Matrix.zero_mul]
  have eX : z'.X = fromBlocks D 0 0 (-D) := by
    refine (h1 (-1) (by rw [z.adjX, neg_one_smul]) hX hX').trans ?_
    rw [neg_one_smul]; exact congrArg (fun N => fromBlocks D 0 0 (-N)) hD
  have eB : z'.B = both b := (h1 1 (by rw [z.hypB, one_smul]) hB hB').trans (by rw [one_smul, both])
  have eA : z'.A = upper α := by
    refine (full_conj _).trans ?_
    rw [dual_conj hF T 1 (by rw [z.hypA, one_smul]), Matrix.mul_assoc Tᴴ z.A T,
      Matrix.mul_assoc _ z.A T, hA, Matrix.mul_zero, Matrix.mul_zero, transpose_zero, smul_zero]
    rfl
  have eI : z'.I = top ι := by
    change (full K g T)ᴴ * z.I = _
    rw [full, conjTranspose_fromCols_eq_fromRows_conjTranspose, fromRows_mul, hI,
      ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, h.iso, h.dual_mul, Matrix.one_mul, Matrix.zero_mul]; rfl
  have eg := h.full_form hF
  have hα' : αᵀ = (K.sign : ℂ) • α := by
    have h2 := z'.hypA
    rw [eA, eg, hypForm, upper, fromBlocks_transpose, fromBlocks_multiply,
      fromBlocks_multiply] at h2
    have h3 := congrArg toBlocks₂₂ h2
    simp only [toBlocks_fromBlocks₂₂, Matrix.zero_mul, Matrix.one_mul, Matrix.mul_smul,
      Matrix.mul_one, add_zero, Matrix.mul_zero] at h3
    have h4 := congrArg ((K.sign : ℂ) • ·) h3
    simp only [smul_smul, sign_mul_self, one_smul] at h4
    exact h4.symm
  have hh : IsHalf K η w ν y b α ι := by
    refine ⟨?_, ?_, hα', ?_, ?_, ?_⟩
    · have h2 := z'.eqB
      rw [eX, eB, lie_both, both, fromBlocks_smul] at h2
      exact congrArg toBlocks₁₁ h2
    · have h2 := z'.eqA
      rw [eX, eA, lie_upper, upper, fromBlocks_smul] at h2
      exact congrArg toBlocks₁₂ h2
    · have h2 := z'.eqI
      rw [eX, eI, top, fromBlocks_mul_fromRows, fromRows_mul] at h2
      have h3 := congrArg toRows₁ h2
      simpa using h3
    · have h2 := z'.complexEq
      rw [eA, eB, eI, eg, complex_blocks] at h2
      exact congrArg toBlocks₁₂ h2
    · have h2 := z'.realEq
      rw [eA, eB, eI, eX, eg, real_blocks hα', fromBlocks_smul] at h2
      exact congrArg toBlocks₁₁ h2
  exact ⟨hh, h.full_iso hF, h.full_iso', eg, eX, eA, eB, eI⟩

end
end
end Orientifold
end Counts
