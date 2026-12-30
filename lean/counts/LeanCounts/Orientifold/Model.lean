import LeanCounts.M5.Lemma53
import LeanCounts.Orientifold.QuadraticForm
/-! # The zeros of the orientifold models

Context: pure mathematics (matrices, linear algebra). Nothing here concerns cryptography or
security.

Source: `papers/orientifold/orientifold.tex`, Section 4, equations (4.1). `E` is the space of
the gauge group `Sp(k)` (`g = J`) or `O(k)` (`g = 1`), `Φ` the space of the flavours with the form
`η` and the masses `ν`.

* `Vac`, `gauge`, `Vac.Moves`: the solutions of (4.1), the gauge group and its action.
* `Forms`: the properties of `g` and `η` that the proofs use.
* `hypS`, `adjS`: the hypermultiplet and the complex Lie algebra, as spaces of matrices.
* `Vac.kappa2`: the number `2 ϰ` of Lemma 4.2, from the eigenvalues of `X` by formula (4.3).
* `Vac.toVac`: a solution is a solution of the model of the M5 paper with the gauge group `U(E)`; so
  the complex `d₀`, `d₁` of `LeanCounts.Base.QuiverComplex` can be used.
* `Vac.d₀_mem_fluctS`, `Vac.d₁_mem_adjS`, `Vac.d₁Adj_mem_fluctS`: the complex restricts to the
  fluctuations of the orientifold model. -/

open Matrix

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 100] LieAlgebra.ofAssociativeAlgebra

namespace Counts
namespace Orientifold

variable {E Φ : Type} [Fintype E] [DecidableEq E] [Fintype Φ] [DecidableEq Φ]

/-- A solution of the equations (4.1): `g` the invariant form of the gauge group on `E`, `η` the
form on the flavour space `Φ`, `ν` the masses. The paper has `J = Iᵗ g`, up to the pairing with
`η`. -/
structure Vac (g : Matrix E E ℂ) (η : Matrix Φ Φ ℂ) (w : ℝ) (ν : Φ → ℝ) where
  /-- the fifth coordinate of the D0-branes -/
  X : Matrix E E ℂ
  /-- the first half of the hypermultiplet -/
  A : Matrix E E ℂ
  /-- the second half of the hypermultiplet -/
  B : Matrix E E ℂ
  /-- the strings -/
  I : Matrix E Φ ℂ
  herm : X.IsHermitian
  adjX : g * X = -(Xᵀ * g)
  hypA : g * A = Aᵀ * g
  hypB : g * B = Bᵀ * g
  eqA : ⁅X, A⁆ = (w : ℂ) • A
  eqB : ⁅X, B⁆ = ((1 - w : ℝ) : ℂ) • B
  eqI : X * I = I * diagonal fun a => ((1 / 2 + ν a : ℝ) : ℂ)
  complexEq : ⁅A, B⁆ + I * η * Iᵀ * g = 0
  realEq : ⁅A, Aᴴ⁆ + ⁅B, Bᴴ⁆ + I * Iᴴ - (Iᵀ * g)ᴴ * (Iᵀ * g) = (4 : ℂ) • X

/-- Transposition commutes with `†`. -/
theorem tr_conj {m n : Type*} (M : Matrix m n ℂ) : Mᵀᴴ = Mᴴᵀ := rfl

/-- the gauge group `Sp(k)` or `O(k)` -/
def gauge (g : Matrix E E ℂ) : Set (Matrix E E ℂ) := {U | U ∈ unitaryGroup E ℂ ∧ Uᵀ * g * U = g}

/-- the sign of the form `g`: `-1` for `Sp(k)`, `1` for `O(k)` -/
def _root_.Counts.Kind.sign : Kind → ℤ | .sp => -1 | .o => 1

/-- What is used of the forms `g` on `E` and `η` on `Φ`: they are unitary, one is symmetric and the
other antisymmetric, and `η` pairs the masses `ν` and `-ν`. -/
structure Forms (K : Kind) (g : Matrix E E ℂ) (η : Matrix Φ Φ ℂ) (ν : Φ → ℝ) : Prop where
  g_tr : gᵀ = (K.sign : ℂ) • g
  g_unit : gᴴ * g = 1
  η_tr : ηᵀ = -(K.sign : ℂ) • η
  η_unit : ηᴴ * η = 1
  η_ν : ∀ a b, η a b ≠ 0 → ν a = -ν b

theorem sign_mul_self (K : Kind) : (K.sign : ℂ) * K.sign = 1 := by cases K <;> simp [Kind.sign]

theorem star_sign (K : Kind) : star (K.sign : ℂ) = K.sign := by cases K <;> simp [Kind.sign]

section
variable {K : Kind} {g : Matrix E E ℂ} {η : Matrix Φ Φ ℂ} {ν : Φ → ℝ} (hF : Forms K g η ν)
include hF

theorem Forms.g_unit' : g * gᴴ = 1 := mul_eq_one_comm.1 hF.g_unit

theorem Forms.η_unit' : η * ηᴴ = 1 := mul_eq_one_comm.1 hF.η_unit

/-- `ḡ = ε g†` -/
theorem Forms.g_conj : gᴴᵀ = (K.sign : ℂ) • gᴴ := by
  rw [← tr_conj, hF.g_tr, conjTranspose_smul, star_sign]

theorem Forms.η_conj : ηᴴᵀ = -(K.sign : ℂ) • ηᴴ := by
  rw [← tr_conj, hF.η_tr, conjTranspose_smul, star_neg, star_sign]

theorem Forms.η_diag : η * (diagonal fun a => ((1 / 2 + ν a : ℝ) : ℂ)) =
    (diagonal fun a => ((1 / 2 - ν a : ℝ) : ℂ)) * η := by
  ext a b
  rw [mul_diagonal, diagonal_mul, mul_comm]
  by_cases h : η a b = 0
  · rw [h, mul_zero, mul_zero]
  · rw [hF.η_ν a b h, sub_neg_eq_add]

end

/-- the matrices `a` with `g a = aᵗ g`, the hypermultiplet -/
def hypS (g : Matrix E E ℂ) : Submodule ℂ (Matrix E E ℂ) where
  carrier := {a | g * a = aᵀ * g}
  add_mem' {a b} h h' := by
    change g * (a + b) = (a + b)ᵀ * g
    rw [Matrix.mul_add, h, h', transpose_add, Matrix.add_mul]
  zero_mem' := by simp
  smul_mem' r a h := by
    change g * (r • a) = (r • a)ᵀ * g
    rw [Matrix.mul_smul, h, transpose_smul, Matrix.smul_mul]

/-- the matrices `ξ` with `g ξ = -ξᵗ g`, the Lie algebra of the gauge group -/
def adjS (g : Matrix E E ℂ) : Submodule ℂ (Matrix E E ℂ) where
  carrier := {a | g * a = -(aᵀ * g)}
  add_mem' {a b} h h' := by
    change g * (a + b) = -((a + b)ᵀ * g)
    rw [Matrix.mul_add, h, h', transpose_add, Matrix.add_mul, neg_add]
  zero_mem' := by simp
  smul_mem' r a h := by
    change g * (r • a) = -((r • a)ᵀ * g)
    rw [Matrix.mul_smul, h, transpose_smul, Matrix.smul_mul, smul_neg]

theorem mem_hypS {g a : Matrix E E ℂ} : a ∈ hypS g ↔ g * a = aᵀ * g := Iff.rfl
theorem mem_adjS {g a : Matrix E E ℂ} : a ∈ adjS g ↔ g * a = -(aᵀ * g) := Iff.rfl

theorem lie_mem_hyp {g a b : Matrix E E ℂ} (ha : a ∈ adjS g) (hb : b ∈ hypS g) :
    ⁅a, b⁆ ∈ hypS g := by
  rw [mem_adjS] at ha; rw [mem_hypS] at hb ⊢
  rw [Ring.lie_def, Matrix.mul_sub, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ha, hb, transpose_sub,
    transpose_mul, transpose_mul, Matrix.sub_mul, Matrix.mul_assoc bᵀ, ha, Matrix.neg_mul,
    Matrix.mul_assoc aᵀ, hb, Matrix.mul_neg, Matrix.mul_assoc, Matrix.mul_assoc]
  abel

theorem lie_mem_adj {g a b : Matrix E E ℂ} (ha : a ∈ hypS g) (hb : b ∈ hypS g) :
    ⁅a, b⁆ ∈ adjS g := by
  rw [mem_hypS] at ha hb; rw [mem_adjS]
  rw [Ring.lie_def, Matrix.mul_sub, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ha, hb, transpose_sub,
    transpose_mul, transpose_mul, Matrix.sub_mul, Matrix.mul_assoc bᵀ, ha,
    Matrix.mul_assoc aᵀ, hb, Matrix.mul_assoc, Matrix.mul_assoc]
  abel

theorem Forms.conjTranspose_hyp {K : Kind} {g : Matrix E E ℂ} {η : Matrix Φ Φ ℂ} {ν : Φ → ℝ}
    (hF : Forms K g η ν) {a : Matrix E E ℂ} (h : a ∈ hypS g) : aᴴ ∈ hypS g := by
  rw [mem_hypS] at h ⊢
  have h1 := congrArg conjTranspose h
  rw [conjTranspose_mul, conjTranspose_mul] at h1
  calc g * aᴴ = g * (aᴴ * gᴴ) * g := by
        rw [Matrix.mul_assoc, Matrix.mul_assoc, hF.g_unit, Matrix.mul_one]
    _ = aᴴᵀ * g := by
        rw [h1, ← Matrix.mul_assoc, hF.g_unit', Matrix.one_mul, tr_conj]

namespace Vac
variable {g : Matrix E E ℂ} {η : Matrix Φ Φ ℂ} {w : ℝ} {ν : Φ → ℝ} {K : Kind}

@[ext] theorem ext {z z' : Vac g η w ν} (hX : z.X = z'.X) (hA : z.A = z'.A) (hB : z.B = z'.B)
    (hI : z.I = z'.I) : z = z' := by
  cases z; cases z'; subst hX hA hB hI; rfl

/-- `U` maps the solution `z` to `z'`. -/
def Moves (U : Matrix E E ℂ) (z z' : Vac g η w ν) : Prop :=
  z'.X = U * z.X * Uᴴ ∧ z'.A = U * z.A * Uᴴ ∧ z'.B = U * z.B * Uᴴ ∧ z'.I = U * z.I

/-- `2ϰ`, from the spectrum of `X` by formula (4.3) -/
noncomputable def kappa2 (K : Kind) (z : Vac g η w ν) : ℤ :=
  Counts.kappa2 K w (Finset.univ.val.map ν) (Finset.univ.val.map z.herm.eigenvalues)

/-- A solution of the orientifold model is a solution of the model with the gauge group `U(E)`, with
`J = η Iᵗ g`, `c = 0` and the masses `1/2 + ν - w`. -/
def toVac (hF : Forms K g η ν) (z : Vac g η w ν) :
    Counts.Vac E Φ w 0 fun a => 1 / 2 + ν a - w where
  X := z.X
  A := z.A
  B := z.B
  I := z.I
  J := η * z.Iᵀ * g
  herm := z.herm
  eqA := z.eqA
  eqB := z.eqB
  eqI := by rw [z.eqI]; congr 2; ext a; push_cast; ring
  eqJ := by
    have h1 := congrArg transpose z.eqI
    rw [transpose_mul, transpose_mul, diagonal_transpose] at h1
    rw [Matrix.mul_assoc, z.adjX, Matrix.mul_neg, neg_neg, ← Matrix.mul_assoc, Matrix.mul_assoc η,
      h1, ← Matrix.mul_assoc, hF.η_diag, Matrix.mul_assoc _ η, Matrix.mul_assoc]
    congr 2; ext a; push_cast; ring
  complexEq := by rw [← z.complexEq]; simp only [Matrix.mul_assoc]
  realEq := by
    rw [Complex.ofReal_zero, zero_smul, add_zero, ← z.realEq]
    congr 1
    rw [Matrix.mul_assoc η, conjTranspose_mul η, Matrix.mul_assoc, ← Matrix.mul_assoc ηᴴ,
      hF.η_unit, Matrix.one_mul]

/-- the fluctuations of the orientifold model: `a`, `b` in the hypermultiplet, `j = η iᵗ g` -/
def fluctS (g : Matrix E E ℂ) (η : Matrix Φ Φ ℂ) : Submodule ℂ (Counts.Vac.Fluct E Φ) where
  carrier := {p | p.1.1 ∈ hypS g ∧ p.1.2 ∈ hypS g ∧ p.2.2 = η * p.2.1ᵀ * g}
  add_mem' h h' := by
    refine ⟨add_mem h.1 h'.1, add_mem h.2.1 h'.2.1, ?_⟩
    rw [Prod.snd_add, Prod.snd_add, h.2.2, h'.2.2, Prod.fst_add, transpose_add, Matrix.mul_add,
      Matrix.add_mul]
  zero_mem' := ⟨zero_mem _, zero_mem _, by simp⟩
  smul_mem' r p h := by
    refine ⟨Submodule.smul_mem _ _ h.1, Submodule.smul_mem _ _ h.2.1, ?_⟩
    rw [Prod.smul_snd, Prod.smul_snd, h.2.2, Prod.smul_fst, transpose_smul, Matrix.mul_smul,
      Matrix.smul_mul]

section
variable (hF : Forms K g η ν) (z : Vac g η w ν)

theorem d₀_mem_fluctS {ξ : Matrix E E ℂ} (h : ξ ∈ adjS g) : (z.toVac hF).d₀ ξ ∈ fluctS g η := by
  refine ⟨lie_mem_hyp h z.hypA, lie_mem_hyp h z.hypB, ?_⟩
  change -(η * z.Iᵀ * g * ξ) = η * (ξ * z.I)ᵀ * g
  rw [Matrix.mul_assoc _ g, mem_adjS.1 h, transpose_mul]
  simp only [Matrix.mul_neg, neg_neg, Matrix.mul_assoc]

theorem d₁_mem_adjS {p : Counts.Vac.Fluct E Φ} (h : p ∈ fluctS g η) :
    (z.toVac hF).d₁ p ∈ adjS g := by
  obtain ⟨h1, h2, h3⟩ := h
  change ⁅p.1.1, z.B⁆ + ⁅z.A, p.1.2⁆ + p.2.1 * (η * z.Iᵀ * g) + z.I * p.2.2 ∈ adjS g
  rw [add_assoc]
  refine add_mem (add_mem (lie_mem_adj h1 z.hypB) (lie_mem_adj z.hypA h2)) ?_
  rw [h3, mem_adjS]
  have h5 : (p.2.1 * (η * z.Iᵀ * g))ᵀ = -(gᵀ * ((K.sign : ℂ) • (z.I * η * p.2.1ᵀ))) := by
    rw [transpose_mul, transpose_mul, transpose_mul, transpose_transpose, hF.η_tr]
    simp only [Matrix.neg_mul, Matrix.mul_neg, neg_smul, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.mul_assoc]
  have h6 : (z.I * (η * p.2.1ᵀ * g))ᵀ = -(gᵀ * ((K.sign : ℂ) • (p.2.1 * η * z.Iᵀ))) := by
    rw [transpose_mul, transpose_mul, transpose_mul, transpose_transpose, hF.η_tr]
    simp only [Matrix.neg_mul, Matrix.mul_neg, neg_smul, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.mul_assoc]
  rw [transpose_add, h5, h6, hF.g_tr]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, sign_mul_self, one_smul, Matrix.mul_add,
    Matrix.add_mul, Matrix.neg_mul, neg_add, neg_neg, Matrix.mul_assoc]
  abel

theorem d₁Adj_mem_fluctS {ξ : Matrix E E ℂ} (h : ξ ∈ adjS g) :
    (z.toVac hF).d₁Adj ξ ∈ fluctS g η := by
  refine ⟨lie_mem_hyp h (hF.conjTranspose_hyp z.hypB), ?_, ?_⟩
  · exact neg_mem (lie_mem_hyp h (hF.conjTranspose_hyp z.hypA))
  · change z.Iᴴ * ξ = η * (ξ * (η * z.Iᵀ * g)ᴴ)ᵀ * g
    have h1 : ξᵀ * g = -(g * ξ) := by rw [mem_adjS.1 h, neg_neg]
    rw [transpose_mul, conjTranspose_mul, conjTranspose_mul, transpose_mul, transpose_mul,
      hF.g_conj, hF.η_conj, tr_conj, transpose_transpose]
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc, neg_smul, Matrix.neg_mul,
      Matrix.mul_neg, h1, smul_neg, neg_neg, smul_smul, sign_mul_self, one_smul]
    rw [← Matrix.mul_assoc η, hF.η_unit', Matrix.one_mul, ← Matrix.mul_assoc gᴴ, hF.g_unit,
      Matrix.one_mul]

end

end Vac
end Orientifold
end Counts
