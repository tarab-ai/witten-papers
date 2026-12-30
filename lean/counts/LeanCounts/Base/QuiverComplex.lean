import LeanCounts.Base.Exponents
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.PosDef
/-! # The zeros of the potential and the linearised complex

Context: pure mathematics (matrices, linear algebra). Nothing here concerns cryptography or
security.

Source: `papers/one-bound-state/one-bound-state.tex`, Section 5, equations (5.1) and (5.2) and the paragraph
"Linearisation". The gauge group is `U(E)`, `E` a finite set (`Fin k` in the paper), the flavours
are the elements of a finite set `Φ` (`Fin N` in the paper). The orientifold models use other sets.

* `Vac E Φ w c m`: a solution of (5.1). `Vac.Equiv`: gauge equivalence.
* `Vac.d₀`, `Vac.d₁`, `Vac.homS`, `Vac.cplx`: the complex `Hom_s → C_s → Hom_{s+1}`; `Vac.d₁_d₀`.
* `Vac.weitzenboeck`: (5.2), `d₁ d₁† - d₀† d₀ = [μ, ·]`; `Vac.nsq_sub_nsq`: on a solution it is `4
  s` on `Hom_s`. `Vac.norm_d₀_sq_ge`, `Vac.norm_d₁_adjoint_sq_ge`: the two inequalities used in
  Lemma 5.3.
* `Vac.h1`, `Vac.h1_eq`: `dim H¹(C_s)` for `-1 < s < 0` is `dim C_s - dim Hom_s - dim Hom_{s+1}`.
* `Vac.numWeights`: the number of weights of `H¹` in `(0,1)`. `Vac.Equiv.numWeights_eq`: it is
  invariant. -/

open Matrix

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 100] LieAlgebra.ofAssociativeAlgebra

namespace Counts

/-! ### The squared norm of a matrix -/

section Norm
variable {m n l : Type*} [Fintype m] [Fintype n] [Fintype l]

/-- `∑ |M i j|²` -/
noncomputable def nsq (M : Matrix m n ℂ) : ℝ := ∑ i, ∑ j, ‖M i j‖ ^ 2

theorem trace_conjTranspose_mul_self (M : Matrix m n ℂ) : (Mᴴ * M).trace = (nsq M : ℂ) := by
  rw [Matrix.trace, nsq, Finset.sum_comm]
  push_cast
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.diag_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [conjTranspose_apply, Complex.star_def, ← Complex.normSq_eq_conj_mul_self,
    Complex.normSq_eq_norm_sq]
  push_cast; rfl

theorem nsq_nonneg (M : Matrix m n ℂ) : 0 ≤ nsq M :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem nsq_eq_zero_iff {M : Matrix m n ℂ} : nsq M = 0 ↔ M = 0 := by
  refine ⟨fun h => ?_, fun h => by simp [h, nsq]⟩
  ext i j
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => sq_nonneg _).1 h i (Finset.mem_univ i)
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).1 h1 j (Finset.mem_univ j)
  exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h2)

/-- The adjoint of `ξ ↦ [ξ, A]` is `M ↦ [M, A†]`. -/
theorem trace_lie_conjTranspose_mul (ξ A M : Matrix n n ℂ) :
    (⁅ξ, A⁆ᴴ * M).trace = (ξᴴ * ⁅M, Aᴴ⁆).trace := by
  rw [Ring.lie_def, Ring.lie_def, conjTranspose_sub, conjTranspose_mul, conjTranspose_mul,
    Matrix.sub_mul, Matrix.mul_sub, trace_sub, trace_sub, Matrix.mul_assoc, trace_mul_comm Aᴴ,
    Matrix.mul_assoc, Matrix.mul_assoc]

end Norm

/-! ### The solutions -/

/-- A solution of the equations (5.1) of the paper (in the variable `hz`). In the paper `E = Fin k`,
`k` the number of the D0-branes, and `Φ = Fin N`, `N` the number of the D4-branes. -/
structure Vac (E Φ : Type) [Fintype E] [DecidableEq E] [Fintype Φ] [DecidableEq Φ] (w c : ℝ)
    (m : Φ → ℝ) where
  /-- the matrix `X₅` -/
  X : Matrix E E ℂ
  /-- the first complex combination of the coordinates `y` -/
  A : Matrix E E ℂ
  /-- the second complex combination of the coordinates `y` -/
  B : Matrix E E ℂ
  /-- the strings from the D4-branes -/
  I : Matrix E Φ ℂ
  /-- the strings to the D4-branes -/
  J : Matrix Φ E ℂ
  herm : X.IsHermitian
  eqA : ⁅X, A⁆ = (w : ℂ) • A
  eqB : ⁅X, B⁆ = ((1 - w : ℝ) : ℂ) • B
  eqI : X * I = I * diagonal fun f => ((w + m f : ℝ) : ℂ)
  eqJ : -(J * X) = (diagonal fun f => ((1 - w - m f : ℝ) : ℂ)) * J
  complexEq : ⁅A, B⁆ + I * J = 0
  realEq : ⁅A, Aᴴ⁆ + ⁅B, Bᴴ⁆ + I * Iᴴ - Jᴴ * J = (4 : ℂ) • (X + (c : ℂ) • 1)

namespace Vac
variable {E Φ : Type} [Fintype E] [DecidableEq E] [Fintype Φ] [DecidableEq Φ] {w c : ℝ} {m : Φ → ℝ}

@[ext] theorem ext {z z' : Vac E Φ w c m} (hX : z.X = z'.X) (hA : z.A = z'.A) (hB : z.B = z'.B)
    (hI : z.I = z'.I) (hJ : z.J = z'.J) : z = z' := by
  cases z; cases z'; subst hX hA hB hI hJ; rfl

/-- gauge equivalence under `U(k)` -/
def Equiv (z z' : Vac E Φ w c m) : Prop :=
  ∃ U ∈ Matrix.unitaryGroup E ℂ, z'.X = U * z.X * Uᴴ ∧ z'.A = U * z.A * Uᴴ ∧
    z'.B = U * z.B * Uᴴ ∧ z'.I = U * z.I ∧ z'.J = z.J * Uᴴ

/-- the fluctuations `(a, b, i, j)` -/
abbrev Fluct (E Φ : Type) := (Matrix E E ℂ × Matrix E E ℂ) × (Matrix E Φ ℂ × Matrix Φ E ℂ)

/-- linearised gauge transformation -/
def d₀ (z : Vac E Φ w c m) : Matrix E E ℂ →ₗ[ℂ] Fluct E Φ where
  toFun ξ := ((⁅ξ, z.A⁆, ⁅ξ, z.B⁆), (ξ * z.I, -(z.J * ξ)))
  map_add' ξ η := by
    simp only [add_lie, Matrix.add_mul, Matrix.mul_add, neg_add, Prod.mk_add_mk]
  map_smul' r ξ := by
    simp only [smul_lie, Matrix.smul_mul, Matrix.mul_smul, ← smul_neg, Prod.smul_mk,
      RingHom.id_apply]

/-- linearised equation `[A,B] + IJ = 0` -/
def d₁ (z : Vac E Φ w c m) : Fluct E Φ →ₗ[ℂ] Matrix E E ℂ where
  toFun p := ⁅p.1.1, z.B⁆ + ⁅z.A, p.1.2⁆ + p.2.1 * z.J + z.I * p.2.2
  map_add' p q := by
    simp only [Prod.fst_add, Prod.snd_add, add_lie, lie_add, Matrix.add_mul, Matrix.mul_add]; abel
  map_smul' r p := by
    simp only [Prod.smul_fst, Prod.smul_snd, smul_lie, lie_smul, Matrix.smul_mul, Matrix.mul_smul,
      ← smul_add, RingHom.id_apply]

/-- the adjoint of `d₀` -/
def d₀Adj (z : Vac E Φ w c m) : Fluct E Φ →ₗ[ℂ] Matrix E E ℂ where
  toFun p := ⁅p.1.1, z.Aᴴ⁆ + ⁅p.1.2, z.Bᴴ⁆ + p.2.1 * z.Iᴴ - z.Jᴴ * p.2.2
  map_add' p q := by
    simp only [Prod.fst_add, Prod.snd_add, add_lie, Matrix.add_mul, Matrix.mul_add]; abel
  map_smul' r p := by
    simp only [Prod.smul_fst, Prod.smul_snd, smul_lie, Matrix.smul_mul, Matrix.mul_smul,
      ← smul_add, ← smul_sub, RingHom.id_apply]

/-- the adjoint of `d₁` -/
def d₁Adj (z : Vac E Φ w c m) : Matrix E E ℂ →ₗ[ℂ] Fluct E Φ where
  toFun ξ := ((⁅ξ, z.Bᴴ⁆, -⁅ξ, z.Aᴴ⁆), (ξ * z.Jᴴ, z.Iᴴ * ξ))
  map_add' ξ η := by
    simp only [add_lie, Matrix.add_mul, Matrix.mul_add, neg_add, Prod.mk_add_mk]
  map_smul' r ξ := by
    simp only [smul_lie, Matrix.smul_mul, Matrix.mul_smul, ← smul_neg, Prod.smul_mk,
      RingHom.id_apply]

/-- `Hom_s` -/
def homS (z : Vac E Φ w c m) (s : ℝ) : Submodule ℂ (Matrix E E ℂ) where
  carrier := {ξ | ⁅z.X, ξ⁆ = (s : ℂ) • ξ}
  add_mem' h h' := by
    rw [Set.mem_ofPred_eq] at h h' ⊢; rw [lie_add, h, h', smul_add]
  zero_mem' := by rw [Set.mem_ofPred_eq, lie_zero, smul_zero]
  smul_mem' r ξ h := by
    rw [Set.mem_ofPred_eq] at h ⊢; rw [lie_smul, h, smul_comm]

/-- `C_s` -/
def cplx (z : Vac E Φ w c m) (s : ℝ) : Submodule ℂ (Fluct E Φ) where
  carrier := {p | ⁅z.X, p.1.1⁆ = ((w + s : ℝ) : ℂ) • p.1.1 ∧
    ⁅z.X, p.1.2⁆ = ((1 - w + s : ℝ) : ℂ) • p.1.2 ∧
    z.X * p.2.1 = p.2.1 * (diagonal fun f => ((w + m f + s : ℝ) : ℂ)) ∧
    -(p.2.2 * z.X) = (diagonal fun f => ((1 - w - m f + s : ℝ) : ℂ)) * p.2.2}
  add_mem' := by
    rintro p q ⟨h1, h2, h3, h4⟩ ⟨h1', h2', h3', h4'⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [Prod.fst_add, Prod.fst_add, lie_add, h1, h1', smul_add]
    · rw [Prod.fst_add, Prod.snd_add, lie_add, h2, h2', smul_add]
    · rw [Prod.snd_add, Prod.fst_add, Matrix.mul_add, h3, h3', Matrix.add_mul]
    · rw [Prod.snd_add, Prod.snd_add, Matrix.add_mul, neg_add, h4, h4', Matrix.mul_add]
  zero_mem' := by simp
  smul_mem' := by
    rintro r p ⟨h1, h2, h3, h4⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [Prod.smul_fst, Prod.smul_fst, lie_smul, h1, smul_comm]
    · rw [Prod.smul_fst, Prod.smul_snd, lie_smul, h2, smul_comm]
    · rw [Prod.smul_snd, Prod.smul_fst, Matrix.mul_smul, h3, Matrix.smul_mul]
    · rw [Prod.smul_snd, Prod.smul_snd, Matrix.smul_mul, ← smul_neg, h4, Matrix.mul_smul]

/-- `dim H¹(C_s)`, the multiplicity of the weight `-s` -/
noncomputable def h1 (z : Vac E Φ w c m) (s : ℝ) : ℕ :=
  Module.finrank ℂ ↥(LinearMap.ker z.d₁ ⊓ z.cplx s) - Module.finrank ℂ ↥((z.homS s).map z.d₀)

/-- number of weights of `H¹` in the open interval `(0,1)` -/
noncomputable def numWeights (z : Vac E Φ w c m) : ℕ := ∑ᶠ s ∈ Set.Ioo (-1 : ℝ) 0, z.h1 s

/-- `d₁ d₀ = 0` on the solutions of `[A,B] + IJ = 0` -/
theorem d₁_d₀ (z : Vac E Φ w c m) (ξ : Matrix E E ℂ) : z.d₁ (z.d₀ ξ) = 0 := by
  have h : z.d₁ (z.d₀ ξ) = ⁅ξ, ⁅z.A, z.B⁆ + z.I * z.J⁆ := by
    simp only [d₁, d₀, LinearMap.coe_mk, AddHom.coe_mk, Ring.lie_def]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc,
      Matrix.mul_neg]
    abel
  rw [h, z.complexEq, lie_zero]

/-- (5.2): `d₁ d₁† - d₀† d₀ = [μ, ·]`, an identity for arbitrary matrices -/
theorem weitzenboeck (A B ξ : Matrix E E ℂ) (I : Matrix E Φ ℂ) (J : Matrix Φ E ℂ) :
    (⁅⁅ξ, Bᴴ⁆, B⁆ + ⁅A, -⁅ξ, Aᴴ⁆⁆ + (ξ * Jᴴ) * J + I * (Iᴴ * ξ))
      - (⁅⁅ξ, A⁆, Aᴴ⁆ + ⁅⁅ξ, B⁆, Bᴴ⁆ + (ξ * I) * Iᴴ - Jᴴ * (-(J * ξ)))
      = ⁅⁅A, Aᴴ⁆ + ⁅B, Bᴴ⁆ + I * Iᴴ - Jᴴ * J, ξ⁆ := by
  have h1 : (⁅⁅ξ, Bᴴ⁆, B⁆ - ⁅⁅ξ, B⁆, Bᴴ⁆ : Matrix E E ℂ) = ⁅⁅B, Bᴴ⁆, ξ⁆ := by
    simp only [Ring.lie_def]; noncomm_ring
  have h2 : (⁅A, -⁅ξ, Aᴴ⁆⁆ - ⁅⁅ξ, A⁆, Aᴴ⁆ : Matrix E E ℂ) = ⁅⁅A, Aᴴ⁆, ξ⁆ := by
    simp only [Ring.lie_def]; noncomm_ring
  have h3 : (ξ * Jᴴ) * J + Jᴴ * (-(J * ξ)) = -⁅Jᴴ * J, ξ⁆ := by
    rw [Ring.lie_def]; simp only [Matrix.mul_neg, Matrix.mul_assoc]; abel
  have h4 : I * (Iᴴ * ξ) - (ξ * I) * Iᴴ = ⁅I * Iᴴ, ξ⁆ := by
    rw [Ring.lie_def]; simp only [Matrix.mul_assoc]
  rw [sub_lie, add_lie, add_lie, ← h1, ← h2, ← h4, ← neg_eq_iff_eq_neg.2 h3]
  abel

/-! ### The adjoint maps -/

/-- the scalar product of two fluctuations -/
def ipF (p q : Fluct E Φ) : ℂ :=
  (p.1.1ᴴ * q.1.1).trace + (p.1.2ᴴ * q.1.2).trace + (p.2.1ᴴ * q.2.1).trace + (p.2.2ᴴ * q.2.2).trace

/-- the squared norm of a fluctuation -/
noncomputable def nsqF (p : Fluct E Φ) : ℝ := nsq p.1.1 + nsq p.1.2 + nsq p.2.1 + nsq p.2.2

theorem ipF_self (p : Fluct E Φ) : ipF p p = (nsqF p : ℂ) := by
  rw [ipF, nsqF]; simp only [trace_conjTranspose_mul_self]; push_cast; rfl

theorem nsqF_nonneg (p : Fluct E Φ) : 0 ≤ nsqF p := by
  rw [nsqF]
  linarith [nsq_nonneg p.1.1, nsq_nonneg p.1.2, nsq_nonneg p.2.1, nsq_nonneg p.2.2]

/-- `d₀Adj` is the adjoint of `d₀`. -/
theorem ipF_d₀ (z : Vac E Φ w c m) (ξ : Matrix E E ℂ) (p : Fluct E Φ) :
    ipF (z.d₀ ξ) p = (ξᴴ * z.d₀Adj p).trace := by
  have h1 : ((ξ * z.I)ᴴ * p.2.1).trace = (ξᴴ * (p.2.1 * z.Iᴴ)).trace := by
    rw [conjTranspose_mul, Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc]
  have h2 : ((-(z.J * ξ))ᴴ * p.2.2).trace = -(ξᴴ * (z.Jᴴ * p.2.2)).trace := by
    rw [conjTranspose_neg, conjTranspose_mul, Matrix.neg_mul, trace_neg, Matrix.mul_assoc]
  rw [ipF]
  simp only [d₀, d₀Adj, LinearMap.coe_mk, AddHom.coe_mk]
  rw [trace_lie_conjTranspose_mul, trace_lie_conjTranspose_mul, h1, h2, Matrix.mul_sub,
    Matrix.mul_add, Matrix.mul_add, trace_sub, trace_add, trace_add, sub_eq_add_neg]

/-- `d₁Adj` is the adjoint of `d₁`. -/
theorem ipF_d₁Adj (z : Vac E Φ w c m) (ξ : Matrix E E ℂ) (p : Fluct E Φ) :
    ipF (z.d₁Adj ξ) p = (ξᴴ * z.d₁ p).trace := by
  have h1 : ((ξ * z.Jᴴ)ᴴ * p.2.1).trace = (ξᴴ * (p.2.1 * z.J)).trace := by
    rw [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc, trace_mul_comm,
      Matrix.mul_assoc]
  have h2 : ((z.Iᴴ * ξ)ᴴ * p.2.2).trace = (ξᴴ * (z.I * p.2.2)).trace := by
    rw [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
  have h3 : ((-⁅ξ, z.Aᴴ⁆)ᴴ * p.1.2).trace = (ξᴴ * ⁅z.A, p.1.2⁆).trace := by
    rw [conjTranspose_neg, Matrix.neg_mul, trace_neg, trace_lie_conjTranspose_mul,
      conjTranspose_conjTranspose, ← trace_neg, ← Matrix.mul_neg, lie_skew]
  rw [ipF]
  simp only [d₁Adj, d₁, LinearMap.coe_mk, AddHom.coe_mk]
  rw [trace_lie_conjTranspose_mul, h3, h1, h2, conjTranspose_conjTranspose, Matrix.mul_add,
    Matrix.mul_add, Matrix.mul_add, trace_add, trace_add, trace_add]

/-- (5.2) on a solution: `‖d₁†ξ‖² - ‖d₀ξ‖² = 4 s ‖ξ‖²` on `Hom_s`. -/
theorem nsq_sub_nsq (z : Vac E Φ w c m) {s : ℝ} {ξ : Matrix E E ℂ} (h : ξ ∈ z.homS s) :
    nsqF (z.d₁Adj ξ) - nsqF (z.d₀ ξ) = 4 * s * nsq ξ := by
  have h1 : z.d₁ (z.d₁Adj ξ) - z.d₀Adj (z.d₀ ξ) = ((4 * s : ℝ) : ℂ) • ξ := by
    have h2 := weitzenboeck z.A z.B ξ z.I z.J
    rw [z.realEq, smul_lie, add_lie, smul_lie, h] at h2
    have h3 : ⁅(1 : Matrix E E ℂ), ξ⁆ = 0 := by rw [Ring.lie_def, one_mul, mul_one, sub_self]
    rw [h3, smul_zero, add_zero, smul_smul] at h2
    push_cast
    exact h2
  have h2 : ((nsqF (z.d₁Adj ξ) - nsqF (z.d₀ ξ) : ℝ) : ℂ) = ((4 * s * nsq ξ : ℝ) : ℂ) := by
    rw [Complex.ofReal_sub, ← ipF_self, ← ipF_self, ipF_d₁Adj, ipF_d₀, ← trace_sub,
      ← Matrix.mul_sub, h1, Matrix.mul_smul, trace_smul, trace_conjTranspose_mul_self, smul_eq_mul,
      ← Complex.ofReal_mul]
  exact Complex.ofReal_injective h2

/-- The hypothesis `h₀` of `fermion_spectrum`, for `s = -1/2 - ζ`: `‖d₀u‖² ≥ 4(1/2 + ζ)‖u‖²`. -/
theorem norm_d₀_sq_ge (z : Vac E Φ w c m) {ζ : ℝ} {ξ : Matrix E E ℂ}
    (h : ξ ∈ z.homS (-(1 / 2) - ζ)) : 4 * (1 / 2 + ζ) * nsq ξ ≤ nsqF (z.d₀ ξ) := by
  have := z.nsq_sub_nsq h; have := nsqF_nonneg (z.d₁Adj ξ); linarith

/-- The hypothesis `h₁` of `fermion_spectrum`: `‖d₁†v‖² ≥ 4(1/2 - ζ)‖v‖²` for `v ∈ Hom_{1/2 - ζ}`.
-/
theorem norm_d₁_adjoint_sq_ge (z : Vac E Φ w c m) {ζ : ℝ} {ξ : Matrix E E ℂ}
    (h : ξ ∈ z.homS (1 / 2 - ζ)) : 4 * (1 / 2 - ζ) * nsq ξ ≤ nsqF (z.d₁Adj ξ) := by
  have := z.nsq_sub_nsq h; have := nsqF_nonneg (z.d₀ ξ); linarith

/-! ### The maps respect the grading -/

theorem mem_homS {z : Vac E Φ w c m} {s : ℝ} {ξ : Matrix E E ℂ} :
    ξ ∈ z.homS s ↔ ⁅z.X, ξ⁆ = (s : ℂ) • ξ := Iff.rfl

theorem mem_cplx {z : Vac E Φ w c m} {s : ℝ} {p : Fluct E Φ} :
    p ∈ z.cplx s ↔ ⁅z.X, p.1.1⁆ = ((w + s : ℝ) : ℂ) • p.1.1 ∧
      ⁅z.X, p.1.2⁆ = ((1 - w + s : ℝ) : ℂ) • p.1.2 ∧
      z.X * p.2.1 = p.2.1 * (diagonal fun f => ((w + m f + s : ℝ) : ℂ)) ∧
      -(p.2.2 * z.X) = (diagonal fun f => ((1 - w - m f + s : ℝ) : ℂ)) * p.2.2 := Iff.rfl

omit [Fintype Φ] in
theorem diagonal_add_const (a : Φ → ℝ) (s : ℝ) :
    (diagonal fun f => ((a f + s : ℝ) : ℂ)) = (diagonal fun f => (a f : ℂ)) + (s : ℂ) • 1 := by
  rw [← diagonal_one, ← diagonal_smul, diagonal_add]
  congr 1; ext f; simp

omit [Fintype Φ] in
theorem star_ofReal (a : Φ → ℝ) : (star fun f => (a f : ℂ)) = fun f => (a f : ℂ) :=
  funext fun _ => Complex.conj_ofReal _

theorem lie_lie_eig {X P Q : Matrix E E ℂ} {α β γ : ℝ} (hP : ⁅X, P⁆ = (α : ℂ) • P)
    (hQ : ⁅X, Q⁆ = (β : ℂ) • Q) (h : α + β = γ) : ⁅X, ⁅P, Q⁆⁆ = (γ : ℂ) • ⁅P, Q⁆ := by
  rw [leibniz_lie, hP, hQ, smul_lie, lie_smul, ← add_smul, ← h]; push_cast; rfl

theorem lie_conjTranspose_eig {X P : Matrix E E ℂ} {α : ℝ} (hX : X.IsHermitian)
    (hP : ⁅X, P⁆ = (α : ℂ) • P) : ⁅X, Pᴴ⁆ = ((-α : ℝ) : ℂ) • Pᴴ := by
  have h := congrArg conjTranspose hP
  rw [Ring.lie_def, conjTranspose_sub, conjTranspose_mul, conjTranspose_mul, hX,
    conjTranspose_smul, Complex.star_def, Complex.conj_ofReal] at h
  rw [Ring.lie_def, ← neg_sub, h]; push_cast; rw [neg_smul]

theorem mul_eq_of_mem_homS {z : Vac E Φ w c m} {s : ℝ} {ξ : Matrix E E ℂ} (h : ξ ∈ z.homS s) :
    z.X * ξ = ξ * z.X + (s : ℂ) • ξ := by
  rw [← mem_homS.1 h, Ring.lie_def]; abel

theorem d₀_mem (z : Vac E Φ w c m) {s : ℝ} {ξ : Matrix E E ℂ} (h : ξ ∈ z.homS s) :
    z.d₀ ξ ∈ z.cplx s := by
  refine ⟨lie_lie_eig h z.eqA (add_comm _ _), lie_lie_eig h z.eqB (add_comm _ _), ?_, ?_⟩
  · change z.X * (ξ * z.I) = ξ * z.I * _
    rw [diagonal_add_const, ← Matrix.mul_assoc, mul_eq_of_mem_homS h, Matrix.add_mul,
      Matrix.mul_assoc, z.eqI, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one,
      Matrix.mul_assoc]
  · change -(-(z.J * ξ) * z.X) = _ * (-(z.J * ξ))
    have h1 : ξ * z.X = z.X * ξ - (s : ℂ) • ξ := by rw [mul_eq_of_mem_homS h]; abel
    rw [diagonal_add_const, Matrix.neg_mul, neg_neg, Matrix.mul_assoc, h1, Matrix.mul_sub,
      ← Matrix.mul_assoc, Matrix.mul_neg, Matrix.add_mul, ← Matrix.mul_assoc, ← z.eqJ,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.one_mul, Matrix.neg_mul]
    abel

theorem mul_conjTranspose_J (z : Vac E Φ w c m) :
    z.X * z.Jᴴ = -(z.Jᴴ * diagonal fun f => ((1 - w - m f : ℝ) : ℂ)) := by
  have := congrArg conjTranspose z.eqJ
  rw [conjTranspose_neg, conjTranspose_mul, conjTranspose_mul, z.herm,
    diagonal_conjTranspose, star_ofReal] at this
  rw [← neg_eq_iff_eq_neg, this]

theorem conjTranspose_I_mul (z : Vac E Φ w c m) :
    z.Iᴴ * z.X = (diagonal fun f => ((w + m f : ℝ) : ℂ)) * z.Iᴴ := by
  have := congrArg conjTranspose z.eqI
  rw [conjTranspose_mul, conjTranspose_mul, z.herm, diagonal_conjTranspose, star_ofReal] at this
  exact this

theorem d₀Adj_mem (z : Vac E Φ w c m) {s : ℝ} {p : Fluct E Φ} (h : p ∈ z.cplx s) :
    z.d₀Adj p ∈ z.homS s := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have h5 : ⁅z.X, p.2.1 * z.Iᴴ⁆ = (s : ℂ) • (p.2.1 * z.Iᴴ) := by
    rw [Ring.lie_def, ← Matrix.mul_assoc, h3, Matrix.mul_assoc p.2.1 z.Iᴴ, z.conjTranspose_I_mul,
      Matrix.mul_assoc, ← Matrix.mul_sub, ← Matrix.sub_mul, diagonal_add_const, add_sub_cancel_left,
      Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul]
  have h6 : ⁅z.X, z.Jᴴ * p.2.2⁆ = (s : ℂ) • (z.Jᴴ * p.2.2) := by
    have h7 : p.2.2 * z.X = -((diagonal fun f => ((1 - w - m f + s : ℝ) : ℂ)) * p.2.2) := by
      rw [← h4, neg_neg]
    rw [Ring.lie_def, ← Matrix.mul_assoc, z.mul_conjTranspose_J, Matrix.mul_assoc z.Jᴴ p.2.2, h7,
      Matrix.neg_mul, Matrix.mul_neg, sub_neg_eq_add, Matrix.mul_assoc, neg_add_eq_sub,
      ← Matrix.mul_sub, ← Matrix.sub_mul, diagonal_add_const, add_sub_cancel_left,
      Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul]
  rw [mem_homS]
  change ⁅z.X, ⁅p.1.1, z.Aᴴ⁆ + ⁅p.1.2, z.Bᴴ⁆ + p.2.1 * z.Iᴴ - z.Jᴴ * p.2.2⁆ = _ • (_ + _ + _ - _)
  rw [lie_sub, lie_add, lie_add, lie_lie_eig h1 (lie_conjTranspose_eig z.herm z.eqA) (γ := s)
    (by ring), lie_lie_eig h2 (lie_conjTranspose_eig z.herm z.eqB) (γ := s) (by ring), h5, h6,
    smul_sub, smul_add, smul_add]

theorem d₁Adj_mem (z : Vac E Φ w c m) {s : ℝ} {ξ : Matrix E E ℂ} (h : ξ ∈ z.homS (s + 1)) :
    z.d₁Adj ξ ∈ z.cplx s := by
  have hI := z.mul_conjTranspose_J
  have hJ := z.conjTranspose_I_mul
  refine ⟨lie_lie_eig h (lie_conjTranspose_eig z.herm z.eqB) (by ring), ?_, ?_, ?_⟩
  · change ⁅z.X, -⁅ξ, z.Aᴴ⁆⁆ = _ • -⁅ξ, z.Aᴴ⁆
    rw [lie_neg, lie_lie_eig h (lie_conjTranspose_eig z.herm z.eqA) rfl, smul_neg]
    congr 3; ring
  · change z.X * (ξ * z.Jᴴ) = ξ * z.Jᴴ * _
    rw [← Matrix.mul_assoc, mul_eq_of_mem_homS h, Matrix.add_mul, Matrix.mul_assoc, hI,
      Matrix.mul_neg, Matrix.smul_mul, Matrix.mul_assoc]
    have h1 : (diagonal fun f => ((w + m f + s : ℝ) : ℂ)) =
        -(diagonal fun f => ((1 - w - m f : ℝ) : ℂ)) + ((s + 1 : ℝ) : ℂ) • 1 := by
      rw [← diagonal_one, ← diagonal_smul, eq_neg_add_iff_add_eq, diagonal_add]
      congr 1; ext f; simp; ring
    rw [h1, Matrix.mul_add, Matrix.mul_neg, Matrix.mul_smul, Matrix.mul_one, Matrix.mul_add,
      Matrix.mul_neg, Matrix.mul_smul]
  · change -(z.Iᴴ * ξ * z.X) = _ * (z.Iᴴ * ξ)
    have h1 : ξ * z.X = z.X * ξ - ((s + 1 : ℝ) : ℂ) • ξ := by rw [mul_eq_of_mem_homS h]; abel
    have h2 : (diagonal fun f => ((1 - w - m f + s : ℝ) : ℂ)) =
        -(diagonal fun f => ((w + m f : ℝ) : ℂ)) + ((s + 1 : ℝ) : ℂ) • 1 := by
      rw [← diagonal_one, ← diagonal_smul, eq_neg_add_iff_add_eq, diagonal_add]
      congr 1; ext f; simp; ring
    rw [Matrix.mul_assoc, h1, Matrix.mul_sub, ← Matrix.mul_assoc, hJ, h2, Matrix.add_mul,
      Matrix.neg_mul, Matrix.mul_assoc, Matrix.mul_smul, Matrix.smul_mul, Matrix.one_mul]
    abel

theorem d₁_mem (z : Vac E Φ w c m) {s : ℝ} {p : Fluct E Φ} (h : p ∈ z.cplx s) :
    z.d₁ p ∈ z.homS (s + 1) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have h5 : ⁅z.X, p.2.1 * z.J⁆ = ((s + 1 : ℝ) : ℂ) • (p.2.1 * z.J) := by
    have h6 : z.J * z.X = -((diagonal fun f => ((1 - w - m f : ℝ) : ℂ)) * z.J) := by
      rw [← z.eqJ, neg_neg]
    rw [Ring.lie_def, ← Matrix.mul_assoc, h3, Matrix.mul_assoc p.2.1 z.J, h6, Matrix.mul_neg,
      sub_neg_eq_add, Matrix.mul_assoc, ← Matrix.mul_add, ← Matrix.add_mul, diagonal_add,
      ← Matrix.mul_smul]
    congr 1
    rw [← Matrix.one_mul (((s + 1 : ℝ) : ℂ) • z.J), Matrix.mul_smul, ← Matrix.smul_mul,
      ← diagonal_one, ← diagonal_smul]
    congr 2; ext f; simp; ring
  have h6 : ⁅z.X, z.I * p.2.2⁆ = ((s + 1 : ℝ) : ℂ) • (z.I * p.2.2) := by
    have h7 : p.2.2 * z.X = -((diagonal fun f => ((1 - w - m f + s : ℝ) : ℂ)) * p.2.2) := by
      rw [← h4, neg_neg]
    rw [Ring.lie_def, ← Matrix.mul_assoc, z.eqI, Matrix.mul_assoc z.I p.2.2, h7, Matrix.mul_neg,
      sub_neg_eq_add, Matrix.mul_assoc, ← Matrix.mul_add, ← Matrix.add_mul, diagonal_add,
      ← Matrix.mul_smul]
    congr 1
    rw [← Matrix.one_mul (((s + 1 : ℝ) : ℂ) • p.2.2), Matrix.mul_smul, ← Matrix.smul_mul,
      ← diagonal_one, ← diagonal_smul]
    congr 2; ext f; simp; ring
  rw [mem_homS]
  change ⁅z.X, ⁅p.1.1, z.B⁆ + ⁅z.A, p.1.2⁆ + p.2.1 * z.J + z.I * p.2.2⁆ = _ • (_ + _ + _ + _)
  rw [lie_add, lie_add, lie_add, lie_lie_eig h1 z.eqB (γ := s + 1) (by ring),
    lie_lie_eig z.eqA h2 (γ := s + 1) (by ring), h5, h6, smul_add, smul_add, smul_add]

/-! ### The dimension of `H¹` -/

/-- The rank theorem for the restriction of a linear map to a subspace. -/
theorem finrank_map_add_ker {V V' : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup V'] [Module ℂ V'] (f : V →ₗ[ℂ] V') (S : Submodule ℂ V) :
    Module.finrank ℂ (S.map f) + Module.finrank ℂ ↥(LinearMap.ker f ⊓ S) = Module.finrank ℂ S := by
  have h := (f.domRestrict S).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict, ← Submodule.finrank_map_subtype_eq,
    Submodule.map_comap_subtype, inf_comm] at h
  exact h

/-- `d₀` is injective on `Hom_s` for `s < 0`. -/
theorem d₀_injOn (z : Vac E Φ w c m) {s : ℝ} (hs : s < 0) {ξ : Matrix E E ℂ} (h : ξ ∈ z.homS s)
    (h0 : z.d₀ ξ = 0) : ξ = 0 := by
  have h1 := z.nsq_sub_nsq h
  have h2 : nsqF (z.d₀ ξ) = 0 := by rw [h0]; simp [nsqF, nsq]
  have h3 := nsqF_nonneg (z.d₁Adj ξ)
  have h4 := nsq_nonneg ξ
  exact nsq_eq_zero_iff.1 (le_antisymm (by nlinarith) h4)

/-- `d₁ : C_s → Hom_{s+1}` is surjective for `s > -1`. -/
theorem d₁_surjOn (z : Vac E Φ w c m) {s : ℝ} (hs : -1 < s) {η : Matrix E E ℂ}
    (h : η ∈ z.homS (s + 1)) : ∃ p ∈ z.cplx s, z.d₁ p = η := by
  let T : z.homS (s + 1) →ₗ[ℂ] z.homS (s + 1) :=
    ((z.d₁ ∘ₗ z.d₁Adj) ∘ₗ (z.homS (s + 1)).subtype).codRestrict _
      fun ξ => z.d₁_mem (z.d₁Adj_mem ξ.2)
  have hT : Function.Injective T := by
    refine (injective_iff_map_eq_zero T).2 fun ξ h0 => Subtype.ext ?_
    have h1 : z.d₁ (z.d₁Adj ξ) = 0 := congrArg Subtype.val h0
    have h2 := z.ipF_d₁Adj ξ (z.d₁Adj ξ)
    rw [h1, Matrix.mul_zero, trace_zero, ipF_self] at h2
    have h3 : nsqF (z.d₁Adj ξ) = 0 := by exact_mod_cast h2
    have h4 := z.nsq_sub_nsq ξ.2
    have h5 := nsqF_nonneg (z.d₀ ξ)
    have h6 := nsq_nonneg (ξ : Matrix E E ℂ)
    exact nsq_eq_zero_iff.1 (le_antisymm (by nlinarith) h6)
  obtain ⟨ξ, hξ⟩ := LinearMap.injective_iff_surjective.1 hT ⟨η, h⟩
  exact ⟨z.d₁Adj ξ, z.d₁Adj_mem ξ.2, congrArg Subtype.val hξ⟩

/-- `dim H¹(C_s)` from the spectrum of `X`, for `-1 < s < 0`. -/
theorem h1_eq (z : Vac E Φ w c m) {s : ℝ} (hs : s ∈ Set.Ioo (-1 : ℝ) 0) :
    (z.h1 s : ℤ) = Module.finrank ℂ (z.cplx s) - Module.finrank ℂ (z.homS s) -
      Module.finrank ℂ (z.homS (s + 1)) := by
  -- the image of `d₀`
  have h1 : Module.finrank ℂ ↥((z.homS s).map z.d₀) = Module.finrank ℂ (z.homS s) := by
    have h0 : LinearMap.ker z.d₀ ⊓ z.homS s = ⊥ :=
      (Submodule.eq_bot_iff _).2 fun ξ hξ => z.d₀_injOn hs.2 hξ.2 (LinearMap.mem_ker.1 hξ.1)
    have := finrank_map_add_ker z.d₀ (z.homS s)
    rwa [h0, finrank_bot, add_zero] at this
  -- the kernel of `d₁`
  have h2 : Module.finrank ℂ (z.homS (s + 1)) + Module.finrank ℂ ↥(LinearMap.ker z.d₁ ⊓ z.cplx s) =
      Module.finrank ℂ (z.cplx s) := by
    have h0 : (z.cplx s).map z.d₁ = z.homS (s + 1) := by
      refine le_antisymm ?_ fun η hη => z.d₁_surjOn hs.1 hη
      rintro _ ⟨p, hp, rfl⟩
      exact z.d₁_mem hp
    rw [← h0]; exact finrank_map_add_ker z.d₁ (z.cplx s)
  have h3 : (z.homS s).map z.d₀ ≤ LinearMap.ker z.d₁ ⊓ z.cplx s := by
    rintro _ ⟨ξ, hξ, rfl⟩
    exact ⟨z.d₁_d₀ ξ, z.d₀_mem hξ⟩
  have h4 := Submodule.finrank_mono h3
  rw [Vac.h1]
  omega

/-! ### Gauge invariance -/

omit [Fintype E] in
theorem conj_mul_conj [Fintype E] {U : Matrix E E ℂ} (hU : U ∈ unitaryGroup E ℂ)
    (M N : Matrix E E ℂ) : U * M * Uᴴ * (U * N * Uᴴ) = U * (M * N) * Uᴴ := by
  have h : Uᴴ * U = 1 := mem_unitaryGroup_iff'.1 hU
  calc U * M * Uᴴ * (U * N * Uᴴ) = U * M * (Uᴴ * U) * N * Uᴴ := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [h, Matrix.mul_one]; simp only [Matrix.mul_assoc]

theorem conj_lie {U : Matrix E E ℂ} (hU : U ∈ unitaryGroup E ℂ) (M N : Matrix E E ℂ) :
    ⁅U * M * Uᴴ, U * N * Uᴴ⁆ = U * ⁅M, N⁆ * Uᴴ := by
  rw [Ring.lie_def, Ring.lie_def, conj_mul_conj hU, conj_mul_conj hU, Matrix.mul_sub,
    Matrix.sub_mul]

theorem conjTranspose_mem {U : Matrix E E ℂ} (hU : U ∈ unitaryGroup E ℂ) :
    Uᴴ ∈ unitaryGroup E ℂ := Unitary.star_mem hU

/-- The solution moved by `U ∈ U(E)`. -/
def conj (z : Vac E Φ w c m) (U : Matrix E E ℂ) (hU : U ∈ unitaryGroup E ℂ) : Vac E Φ w c m where
  X := U * z.X * Uᴴ
  A := U * z.A * Uᴴ
  B := U * z.B * Uᴴ
  I := U * z.I
  J := z.J * Uᴴ
  herm := by
    rw [IsHermitian, conjTranspose_mul, conjTranspose_mul, z.herm, conjTranspose_conjTranspose,
      Matrix.mul_assoc]
  eqA := by rw [conj_lie hU, z.eqA, Matrix.mul_smul, Matrix.smul_mul]
  eqB := by rw [conj_lie hU, z.eqB, Matrix.mul_smul, Matrix.smul_mul]
  eqI := by
    have h : Uᴴ * U = 1 := mem_unitaryGroup_iff'.1 hU
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ, h, Matrix.one_mul, Matrix.mul_assoc, z.eqI,
      Matrix.mul_assoc]
  eqJ := by
    have h : Uᴴ * U = 1 := mem_unitaryGroup_iff'.1 hU
    rw [← Matrix.mul_assoc _ z.J, ← z.eqJ, Matrix.mul_assoc U, Matrix.mul_assoc z.J,
      ← Matrix.mul_assoc Uᴴ, h, Matrix.one_mul, Matrix.neg_mul, Matrix.mul_assoc]
  complexEq := by
    have h : Uᴴ * U = 1 := mem_unitaryGroup_iff'.1 hU
    have h1 : U * z.I * (z.J * Uᴴ) = U * (z.I * z.J) * Uᴴ := by simp only [Matrix.mul_assoc]
    rw [conj_lie hU, h1, ← Matrix.add_mul, ← Matrix.mul_add, z.complexEq, Matrix.mul_zero,
      Matrix.zero_mul]
  realEq := by
    have h : Uᴴ * U = 1 := mem_unitaryGroup_iff'.1 hU
    have h' : U * Uᴴ = 1 := mem_unitaryGroup_iff.1 hU
    have h0 : ∀ M : Matrix E E ℂ, (U * M * Uᴴ)ᴴ = U * Mᴴ * Uᴴ := fun M => by
      rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
    have h1 : U * z.I * (U * z.I)ᴴ = U * (z.I * z.Iᴴ) * Uᴴ := by
      rw [conjTranspose_mul]; simp only [Matrix.mul_assoc]
    have h2 : (z.J * Uᴴ)ᴴ * (z.J * Uᴴ) = U * (z.Jᴴ * z.J) * Uᴴ := by
      rw [conjTranspose_mul, conjTranspose_conjTranspose]; simp only [Matrix.mul_assoc]
    rw [h0, h0, conj_lie hU, conj_lie hU, h1, h2, ← Matrix.add_mul, ← Matrix.mul_add,
      ← Matrix.add_mul, ← Matrix.mul_add, ← Matrix.sub_mul, ← Matrix.mul_sub, z.realEq,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_one, h']

theorem equiv_conj (z : Vac E Φ w c m) (U : Matrix E E ℂ) (hU : U ∈ unitaryGroup E ℂ) :
    z.Equiv (z.conj U hU) := ⟨U, hU, rfl, rfl, rfl, rfl, rfl⟩

theorem Equiv.refl (z : Vac E Φ w c m) : z.Equiv z :=
  ⟨1, one_mem _, by simp, by simp, by simp, by simp, by simp⟩

theorem Equiv.symm {z z' : Vac E Φ w c m} (h : z.Equiv z') : z'.Equiv z := by
  obtain ⟨U, hU, h1, h2, h3, h4, h5⟩ := h
  have h : Uᴴ * U = 1 := mem_unitaryGroup_iff'.1 hU
  have h0 : ∀ M : Matrix E E ℂ, M = Uᴴ * (U * M * Uᴴ) * Uᴴᴴ := fun M => by
    rw [conjTranspose_conjTranspose, Matrix.mul_assoc U, ← Matrix.mul_assoc Uᴴ, h, Matrix.one_mul,
      Matrix.mul_assoc, h, Matrix.mul_one]
  refine ⟨Uᴴ, conjTranspose_mem hU, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h1, ← h0]
  · rw [h2, ← h0]
  · rw [h3, ← h0]
  · rw [h4, ← Matrix.mul_assoc, h, Matrix.one_mul]
  · rw [h5, conjTranspose_conjTranspose, Matrix.mul_assoc, h, Matrix.mul_one]

theorem Equiv.trans {z z' z'' : Vac E Φ w c m} (h : z.Equiv z') (h' : z'.Equiv z'') :
    z.Equiv z'' := by
  obtain ⟨U, hU, h1, h2, h3, h4, h5⟩ := h
  obtain ⟨V, hV, h1', h2', h3', h4', h5'⟩ := h'
  refine ⟨V * U, mul_mem hV hU, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h1', h1, conjTranspose_mul]; simp only [Matrix.mul_assoc]
  · rw [h2', h2, conjTranspose_mul]; simp only [Matrix.mul_assoc]
  · rw [h3', h3, conjTranspose_mul]; simp only [Matrix.mul_assoc]
  · rw [h4', h4, Matrix.mul_assoc]
  · rw [h5', h5, conjTranspose_mul, Matrix.mul_assoc]

/-- The gauge transformation of the endomorphisms. -/
def conjEnd {U : Matrix E E ℂ} (hU : U ∈ unitaryGroup E ℂ) : Matrix E E ℂ ≃ₗ[ℂ] Matrix E E ℂ where
  toFun M := U * M * Uᴴ
  invFun M := Uᴴ * M * U
  map_add' M N := by rw [Matrix.mul_add, Matrix.add_mul]
  map_smul' r M := by rw [Matrix.mul_smul, Matrix.smul_mul]; rfl
  left_inv M := by
    have h : Uᴴ * U = 1 := mem_unitaryGroup_iff'.1 hU
    change Uᴴ * (U * M * Uᴴ) * U = M
    rw [Matrix.mul_assoc U, ← Matrix.mul_assoc Uᴴ, h, Matrix.one_mul, Matrix.mul_assoc, h,
      Matrix.mul_one]
  right_inv M := by
    have h : U * Uᴴ = 1 := mem_unitaryGroup_iff.1 hU
    change U * (Uᴴ * M * U) * Uᴴ = M
    rw [Matrix.mul_assoc Uᴴ, ← Matrix.mul_assoc U, h, Matrix.one_mul, Matrix.mul_assoc, h,
      Matrix.mul_one]

/-- The gauge transformation of the fluctuations. -/
def conjFluct (Φ : Type) [Fintype Φ] [DecidableEq Φ] {U : Matrix E E ℂ}
    (hU : U ∈ unitaryGroup E ℂ) : Fluct E Φ ≃ₗ[ℂ] Fluct E Φ :=
  ((conjEnd hU).prodCongr (conjEnd hU)).prodCongr
    (LinearEquiv.prodCongr
      { toFun := fun M => U * M
        invFun := fun M => Uᴴ * M
        map_add' := fun M N => Matrix.mul_add _ _ _
        map_smul' := fun r M => Matrix.mul_smul _ _ _
        left_inv := fun M => by
          have h : Uᴴ * U = 1 := mem_unitaryGroup_iff'.1 hU
          change Uᴴ * (U * M) = M
          rw [← Matrix.mul_assoc, h, Matrix.one_mul]
        right_inv := fun M => by
          have h : U * Uᴴ = 1 := mem_unitaryGroup_iff.1 hU
          change U * (Uᴴ * M) = M
          rw [← Matrix.mul_assoc, h, Matrix.one_mul] }
      { toFun := fun M => M * Uᴴ
        invFun := fun M => M * U
        map_add' := fun M N => Matrix.add_mul _ _ _
        map_smul' := fun r M => Matrix.smul_mul _ _ _
        left_inv := fun M => by
          have h : Uᴴ * U = 1 := mem_unitaryGroup_iff'.1 hU
          change M * Uᴴ * U = M
          rw [Matrix.mul_assoc, h, Matrix.mul_one]
        right_inv := fun M => by
          have h : U * Uᴴ = 1 := mem_unitaryGroup_iff.1 hU
          change M * U * Uᴴ = M
          rw [Matrix.mul_assoc, h, Matrix.mul_one] })

theorem conjFluct_apply {U : Matrix E E ℂ} (hU : U ∈ unitaryGroup E ℂ) (p : Fluct E Φ) :
    conjFluct Φ hU p = ((U * p.1.1 * Uᴴ, U * p.1.2 * Uᴴ), (U * p.2.1, p.2.2 * Uᴴ)) := rfl

theorem conj_smul_iff {U : Matrix E E ℂ} (hU : U ∈ unitaryGroup E ℂ) (X M : Matrix E E ℂ) (r : ℂ) :
    ⁅U * X * Uᴴ, U * M * Uᴴ⁆ = r • (U * M * Uᴴ) ↔ ⁅X, M⁆ = r • M := by
  rw [conj_lie hU, ← Matrix.smul_mul, ← Matrix.mul_smul]
  exact (conjEnd hU).injective.eq_iff

theorem conjEnd_mem_iff (z : Vac E Φ w c m) {U : Matrix E E ℂ} (hU : U ∈ unitaryGroup E ℂ) {s : ℝ}
    {ξ : Matrix E E ℂ} : conjEnd hU ξ ∈ (z.conj U hU).homS s ↔ ξ ∈ z.homS s :=
  conj_smul_iff hU _ _ _

theorem conjFluct_mem_iff (z : Vac E Φ w c m) {U : Matrix E E ℂ} (hU : U ∈ unitaryGroup E ℂ)
    {s : ℝ} {p : Fluct E Φ} : conjFluct Φ hU p ∈ (z.conj U hU).cplx s ↔ p ∈ z.cplx s := by
  have h : Uᴴ * U = 1 := mem_unitaryGroup_iff'.1 hU
  refine and_congr (conj_smul_iff hU _ _ _) (and_congr (conj_smul_iff hU _ _ _)
    (and_congr ?_ ?_))
  · change U * z.X * Uᴴ * (U * p.2.1) = U * p.2.1 * _ ↔ _
    have h1 : U * z.X * Uᴴ * (U * p.2.1) = U * (z.X * p.2.1) := by
      calc _ = U * z.X * (Uᴴ * U) * p.2.1 := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [h, Matrix.mul_one, Matrix.mul_assoc]
    rw [h1, Matrix.mul_assoc]
    refine ⟨fun h2 => ?_, fun h2 => congrArg (U * ·) h2⟩
    have h3 := congrArg (Uᴴ * ·) h2
    simpa only [← Matrix.mul_assoc, h, Matrix.one_mul] using h3
  · change -(p.2.2 * Uᴴ * (U * z.X * Uᴴ)) = _ * (p.2.2 * Uᴴ) ↔ _
    have h1 : p.2.2 * Uᴴ * (U * z.X * Uᴴ) = p.2.2 * z.X * Uᴴ := by
      calc _ = p.2.2 * (Uᴴ * U) * z.X * Uᴴ := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [h, Matrix.mul_one]
    rw [h1, ← Matrix.neg_mul, ← Matrix.mul_assoc]
    refine ⟨fun h2 => ?_, fun h2 => congrArg (· * Uᴴ) h2⟩
    have h3 := congrArg (· * U) h2
    simpa only [Matrix.mul_assoc _ Uᴴ U, h, Matrix.mul_one] using h3

theorem d₀_conj (z : Vac E Φ w c m) {U : Matrix E E ℂ} (hU : U ∈ unitaryGroup E ℂ)
    (ξ : Matrix E E ℂ) : (z.conj U hU).d₀ (conjEnd hU ξ) = conjFluct Φ hU (z.d₀ ξ) := by
  have h : Uᴴ * U = 1 := mem_unitaryGroup_iff'.1 hU
  refine Prod.ext (Prod.ext (conj_lie hU _ _) (conj_lie hU _ _)) (Prod.ext ?_ ?_)
  · change U * ξ * Uᴴ * (U * z.I) = U * (ξ * z.I)
    calc _ = U * ξ * (Uᴴ * U) * z.I := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [h, Matrix.mul_one, Matrix.mul_assoc]
  · change -(z.J * Uᴴ * (U * ξ * Uᴴ)) = -(z.J * ξ) * Uᴴ
    rw [Matrix.neg_mul]; congr 1
    calc _ = z.J * (Uᴴ * U) * ξ * Uᴴ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [h, Matrix.mul_one]

theorem d₁_conj (z : Vac E Φ w c m) {U : Matrix E E ℂ} (hU : U ∈ unitaryGroup E ℂ)
    (p : Fluct E Φ) : (z.conj U hU).d₁ (conjFluct Φ hU p) = conjEnd hU (z.d₁ p) := by
  have h : Uᴴ * U = 1 := mem_unitaryGroup_iff'.1 hU
  change ⁅U * p.1.1 * Uᴴ, U * z.B * Uᴴ⁆ + ⁅U * z.A * Uᴴ, U * p.1.2 * Uᴴ⁆ +
    U * p.2.1 * (z.J * Uᴴ) + U * z.I * (p.2.2 * Uᴴ) =
      U * (⁅p.1.1, z.B⁆ + ⁅z.A, p.1.2⁆ + p.2.1 * z.J + z.I * p.2.2) * Uᴴ
  rw [conj_lie hU, conj_lie hU]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]

theorem h1_conj (z : Vac E Φ w c m) {U : Matrix E E ℂ} (hU : U ∈ unitaryGroup E ℂ) (s : ℝ) :
    (z.conj U hU).h1 s = z.h1 s := by
  have h1 : LinearMap.ker (z.conj U hU).d₁ ⊓ (z.conj U hU).cplx s =
      (LinearMap.ker z.d₁ ⊓ z.cplx s).map (conjFluct Φ hU : Fluct E Φ →ₗ[ℂ] Fluct E Φ) := by
    ext p
    obtain ⟨q, rfl⟩ := (conjFluct Φ hU).surjective p
    rw [Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply, Submodule.mem_inf, Submodule.mem_inf,
      conjFluct_mem_iff, LinearMap.mem_ker, LinearMap.mem_ker, d₁_conj, LinearEquiv.map_eq_zero_iff]
  have h2 : ((z.conj U hU).homS s).map (z.conj U hU).d₀ =
      ((z.homS s).map z.d₀).map (conjFluct Φ hU : Fluct E Φ →ₗ[ℂ] Fluct E Φ) := by
    ext p
    constructor
    · rintro ⟨ξ, hξ, rfl⟩
      obtain ⟨η, rfl⟩ := (conjEnd hU).surjective ξ
      exact ⟨z.d₀ η, ⟨η, (z.conjEnd_mem_iff hU).1 hξ, rfl⟩, (z.d₀_conj hU η).symm⟩
    · rintro ⟨_, ⟨η, hη, rfl⟩, rfl⟩
      exact ⟨conjEnd hU η, (z.conjEnd_mem_iff hU).2 hη, z.d₀_conj hU η⟩
  rw [Vac.h1, Vac.h1, h1, h2, LinearEquiv.finrank_map_eq, LinearEquiv.finrank_map_eq]

theorem Equiv.exists_conj {z z' : Vac E Φ w c m} (h : z.Equiv z') :
    ∃ U, ∃ hU : U ∈ unitaryGroup E ℂ, z' = z.conj U hU := by
  obtain ⟨U, hU, h1, h2, h3, h4, h5⟩ := h
  exact ⟨U, hU, Vac.ext h1 h2 h3 h4 h5⟩

/-- The multiplicities of the weights are gauge invariant. -/
theorem Equiv.h1_eq {z z' : Vac E Φ w c m} (h : z.Equiv z') (s : ℝ) : z'.h1 s = z.h1 s := by
  obtain ⟨U, hU, rfl⟩ := h.exists_conj
  exact z.h1_conj hU s

theorem Equiv.numWeights_eq {z z' : Vac E Φ w c m} (h : z.Equiv z') :
    z'.numWeights = z.numWeights := by
  rw [numWeights, numWeights]
  exact finsum_congr fun s => finsum_congr fun _ => h.h1_eq s

/-- Each solution is gauge equivalent to one with a diagonal matrix `X`. -/
theorem exists_diagonal (z : Vac E Φ w c m) : ∃ (x : E → ℝ) (z' : Vac E Φ w c m),
    z.Equiv z' ∧ z'.X = diagonal fun i => (x i : ℂ) := by
  have hU := conjTranspose_mem z.herm.eigenvectorUnitary.2
  refine ⟨z.herm.eigenvalues, z.conj _ hU, z.equiv_conj _ hU, ?_⟩
  have h := z.herm.conjStarAlgAut_star_eigenvectorUnitary
  rw [Unitary.conjStarAlgAut_apply] at h
  exact h

end Vac
end Counts
