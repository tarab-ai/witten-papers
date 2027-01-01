/-
Copyright (c) 2027 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Analysis.MatrixExpIntertwine
import Geomlib.Lie.IrreducibleCasimir
import Geomlib.Lie.SoFiveRootBasis
import Geomlib.Lie.SoFiveSpherical

/-!
# The spherical representations of `(SO(5), SO(3))` with a small Casimir operator

`S` is a real orthogonal representation of `so(5)` which comes from one of the group `SO(5)`:
`exp X = 1` implies `exp (S X) = 1`. If the sum of the squares of the matrices `S (E_ij - E_ji)` is
the number `-2 C` with `0 < C < 16`, then no vector `v ≠ 0` is fixed by the irreducible `so(3)`.

The Casimir operator of the representation of highest weight `(a, b)` is `C = a² + 3 a + b² + b`;
`C = 16` is the value for `(2, 2)`.

## Main statements

* `Matrix.casimir_intRep`: the Casimir operator in the root basis.
* `Matrix.exists_int_of_intRep_t₁`: the eigenvalues of `T₁` are integers.
* `Matrix.eq_zero_of_symSqDeriv_mulVec`: the theorem.
-/

open Matrix NormedSpace

noncomputable section

namespace Matrix

open SoFive

variable {s : ℕ} {S : Matrix (Fin 5) (Fin 5) ℝ →ₗ[ℝ] Matrix (Fin s) (Fin s) ℝ}

/-! ### The root basis in terms of the matrices `E_ij - E_ji` -/

/-- The complexification of `S X`. -/
def cpx (S : Matrix (Fin 5) (Fin 5) ℝ →ₗ[ℝ] Matrix (Fin s) (Fin s) ℝ)
    (X : Matrix (Fin 5) (Fin 5) ℝ) : Matrix (Fin s) (Fin s) ℂ := (S X).map Complex.ofRealHom

/-- `cpx S` is additive. -/
theorem cpx_add (X Y : Matrix (Fin 5) (Fin 5) ℝ) : cpx S (X + Y) = cpx S X + cpx S Y := by
  rw [cpx, map_add, Matrix.map_add _ (map_add _)]
  rfl

/-- `cpx S` is linear over `ℝ`. -/
theorem cpx_smul (r : ℝ) (X : Matrix (Fin 5) (Fin 5) ℝ) : cpx S (r • X) = (r : ℂ) • cpx S X := by
  ext i j
  simp [cpx]

/-- The value of `cpx S` at `-X`. -/
theorem cpx_neg (X : Matrix (Fin 5) (Fin 5) ℝ) : cpx S (-X) = -cpx S X := by
  ext i j
  simp [cpx]

/-- The value of `cpx S` at `0`. -/
theorem cpx_zero : cpx S 0 = 0 := by
  ext i j
  simp [cpx]

/-- `intRep S` in terms of `cpx S`. -/
theorem intRep_eq {a b : Matrix (Fin 5) (Fin 5) ℤ} {a' b' : Matrix (Fin 5) (Fin 5) ℝ}
    (ha : a.map (Int.castRingHom ℝ) = a') (hb : b.map (Int.castRingHom ℝ) = b') :
    intRep S a b = (2⁻¹ : ℂ) • (cpx S a' + Complex.I • cpx S b') := by
  rw [intRep, cpxRep, ha, hb]
  change cpx S _ + Complex.I • cpx S _ = _
  rw [cpx_smul, cpx_smul]
  push_cast
  rw [one_div]
  module

/-- `T₁ = i S(X₀₂)`, with `X_ij = E_ij - E_ji`. -/
theorem intRep_t₁ : intRep S (t₁ 0) (t₁ 1) = Complex.I • cpx S (skewUnit 0 2) := by
  rw [intRep_eq (a' := 0) (b' := (2 : ℝ) • skewUnit 0 2)
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [t₁])
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [t₁, skewUnit]), cpx_smul, cpx_zero]
  push_cast
  module

/-- `T₂ = i S(X₃₄)`. -/
theorem intRep_t₂ : intRep S (t₂ 0) (t₂ 1) = Complex.I • cpx S (skewUnit 3 4) := by
  rw [intRep_eq (a' := 0) (b' := (2 : ℝ) • skewUnit 3 4)
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [t₂])
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [t₂, skewUnit]), cpx_smul, cpx_zero]
  push_cast
  module

/-- `E₁ = ((X₀₃ + X₂₄) + i (X₀₄ - X₂₃)) / 2`. -/
theorem intRep_e₁ : intRep S (e₁ 0) (e₁ 1) = (2⁻¹ : ℂ) • ((cpx S (skewUnit 0 3) +
    cpx S (skewUnit 2 4)) + Complex.I • (cpx S (skewUnit 0 4) - cpx S (skewUnit 2 3))) := by
  rw [intRep_eq (a' := skewUnit 0 3 + skewUnit 2 4) (b' := skewUnit 0 4 + -skewUnit 2 3)
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [e₁, skewUnit])
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [e₁, skewUnit]), cpx_add, cpx_add, cpx_neg,
    sub_eq_add_neg]

/-- `E₂ = X₁₃ - i X₁₄`. -/
theorem intRep_e₂ : intRep S (e₂ 0) (e₂ 1) =
    cpx S (skewUnit 1 3) - Complex.I • cpx S (skewUnit 1 4) := by
  rw [intRep_eq (a' := (2 : ℝ) • skewUnit 1 3) (b' := (-2 : ℝ) • skewUnit 1 4)
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [e₂, skewUnit])
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [e₂, skewUnit]), cpx_smul, cpx_smul]
  push_cast
  module

/-- `E₃ = ((X₀₃ - X₂₄) - i (X₂₃ + X₀₄)) / 2`. -/
theorem intRep_e₃ : intRep S (e₃ 0) (e₃ 1) = (2⁻¹ : ℂ) • ((cpx S (skewUnit 0 3) -
    cpx S (skewUnit 2 4)) - Complex.I • (cpx S (skewUnit 2 3) + cpx S (skewUnit 0 4))) := by
  rw [intRep_eq (a' := skewUnit 0 3 + -skewUnit 2 4) (b' := -(skewUnit 2 3 + skewUnit 0 4))
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [e₃, skewUnit])
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [e₃, skewUnit]), cpx_neg, cpx_add, cpx_add,
    cpx_neg]
  module

/-- `E₄ = i X₂₁ - X₀₁`. -/
theorem intRep_e₄ : intRep S (e₄ 0) (e₄ 1) =
    Complex.I • cpx S (skewUnit 2 1) - cpx S (skewUnit 0 1) := by
  rw [intRep_eq (a' := (-2 : ℝ) • skewUnit 0 1) (b' := (2 : ℝ) • skewUnit 2 1)
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [e₄, skewUnit])
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [e₄, skewUnit]), cpx_smul, cpx_smul]
  push_cast
  module

/-- The matrices `E_ij - E_ji` are skew. -/
theorem skewUnit_transpose (i j : Fin 5) : (skewUnit i j)ᵀ = -skewUnit i j := by
  rw [skewUnit, transpose_sub, transpose_single, transpose_single, neg_sub]

/-- The complexification of a skew matrix is skew-adjoint. -/
theorem star_cpx (hT : ∀ X, Xᵀ = -X → (S X)ᵀ = -S X) {X : Matrix (Fin 5) (Fin 5) ℝ}
    (hX : Xᵀ = -X) : star (cpx S X) = -cpx S X := by
  have h := hT X hX
  ext i j
  have := congrFun (congrFun h i) j
  simp only [transpose_apply, Matrix.neg_apply] at this
  simp [star_apply, cpx, this]

/-- `E_ji - E_ij = -(E_ij - E_ji)`. -/
theorem skewUnit_swap (i j : Fin 5) : skewUnit j i = -skewUnit i j := by
  rw [skewUnit, skewUnit, neg_sub]

/-- `E E* + E* E = -2 (A² + B²)` for `E = A + i B` with `A* = -A`, `B* = -B`. -/
theorem mul_star_add_star_mul {A B : Matrix (Fin s) (Fin s) ℂ} (hA : star A = -A)
    (hB : star B = -B) : (A + Complex.I • B) * star (A + Complex.I • B) +
      star (A + Complex.I • B) * (A + Complex.I • B) = -(2 * (A * A + B * B)) := by
  have h : star (A + Complex.I • B) = -A + Complex.I • B := by
    rw [star_add, star_smul, hA, hB, smul_neg, ← neg_smul]
    simp
  have h1 : (Complex.I • B) * (Complex.I • B) = -(B * B) := by
    rw [smul_mul_smul_comm, Complex.I_mul_I, neg_smul, one_smul]
  rw [h]
  generalize Complex.I • B = B' at h1 ⊢
  linear_combination (norm := noncomm_ring) 2 * h1

/-- The Casimir operator of the root basis is the sum of the squares of the matrices
`S (E_ij - E_ji)`, with the sign `-1`. -/
theorem casimir_intRep (hT : ∀ X, Xᵀ = -X → (S X)ᵀ = -S X) :
    IsSoFiveFrame.casimir (intRep S (t₁ 0) (t₁ 1)) (intRep S (t₂ 0) (t₂ 1))
      (intRep S (e₁ 0) (e₁ 1)) (intRep S (e₂ 0) (e₂ 1)) (intRep S (e₃ 0) (e₃ 1))
      (intRep S (e₄ 0) (e₄ 1)) =
        -∑ i, ∑ j, cpx S (skewUnit i j) * cpx S (skewUnit i j) := by
  have k := fun i j => star_cpx hT (skewUnit_transpose i j)
  have kt : ∀ A : Matrix (Fin s) (Fin s) ℂ, (Complex.I • A) * (Complex.I • A) = -(A * A) :=
    fun A => by rw [smul_mul_smul_comm, Complex.I_mul_I, neg_smul, one_smul]
  have kh : ∀ E : Matrix (Fin s) (Fin s) ℂ, 2 * (((2⁻¹ : ℂ) • E) * star ((2⁻¹ : ℂ) • E) +
      star ((2⁻¹ : ℂ) • E) * ((2⁻¹ : ℂ) • E)) = (2⁻¹ : ℂ) • (E * star E + star E * E) := fun E => by
    have : star (2⁻¹ : ℂ) = 2⁻¹ := by simp
    rw [star_smul, this, smul_mul_smul_comm, smul_mul_smul_comm, ← smul_add, two_mul, ← add_smul]
    norm_num
  have h1 : 2 * (intRep S (e₁ 0) (e₁ 1) * star (intRep S (e₁ 0) (e₁ 1)) +
      star (intRep S (e₁ 0) (e₁ 1)) * intRep S (e₁ 0) (e₁ 1)) =
      -((cpx S (skewUnit 0 3) + cpx S (skewUnit 2 4)) * (cpx S (skewUnit 0 3) +
        cpx S (skewUnit 2 4)) + (cpx S (skewUnit 0 4) - cpx S (skewUnit 2 3)) *
        (cpx S (skewUnit 0 4) - cpx S (skewUnit 2 3))) := by
    rw [intRep_e₁, kh, mul_star_add_star_mul (by rw [star_add, k, k]; abel)
      (by rw [star_sub, k, k]; abel), two_mul, ← two_smul ℂ, smul_neg, smul_smul]
    norm_num
  have h3 : 2 * (intRep S (e₃ 0) (e₃ 1) * star (intRep S (e₃ 0) (e₃ 1)) +
      star (intRep S (e₃ 0) (e₃ 1)) * intRep S (e₃ 0) (e₃ 1)) =
      -((cpx S (skewUnit 0 3) - cpx S (skewUnit 2 4)) * (cpx S (skewUnit 0 3) -
        cpx S (skewUnit 2 4)) + (cpx S (skewUnit 2 3) + cpx S (skewUnit 0 4)) *
        (cpx S (skewUnit 2 3) + cpx S (skewUnit 0 4))) := by
    rw [intRep_e₃, kh, sub_eq_add_neg _ (Complex.I • _), ← smul_neg,
      mul_star_add_star_mul (by rw [star_sub, k, k]; abel)
      (by rw [star_neg, star_add, k, k]; abel), two_mul, ← two_smul ℂ, smul_neg, smul_smul,
      neg_mul_neg]
    norm_num
  have h2 : intRep S (e₂ 0) (e₂ 1) * star (intRep S (e₂ 0) (e₂ 1)) +
      star (intRep S (e₂ 0) (e₂ 1)) * intRep S (e₂ 0) (e₂ 1) =
      -(2 * (cpx S (skewUnit 1 3) * cpx S (skewUnit 1 3) +
        cpx S (skewUnit 1 4) * cpx S (skewUnit 1 4))) := by
    rw [intRep_e₂, sub_eq_add_neg, ← smul_neg, mul_star_add_star_mul (k _ _)
      (by rw [star_neg, k]), neg_mul_neg]
  have h4 : intRep S (e₄ 0) (e₄ 1) * star (intRep S (e₄ 0) (e₄ 1)) +
      star (intRep S (e₄ 0) (e₄ 1)) * intRep S (e₄ 0) (e₄ 1) =
      -(2 * (cpx S (skewUnit 0 1) * cpx S (skewUnit 0 1) +
        cpx S (skewUnit 1 2) * cpx S (skewUnit 1 2))) := by
    rw [intRep_e₄, sub_eq_add_neg, add_comm (Complex.I • _) (-_), mul_star_add_star_mul
      (by rw [star_neg, k]) (k _ _), neg_mul_neg, skewUnit_swap 1 2, cpx_neg, neg_mul_neg]
  have d : ∀ i, cpx S (skewUnit i i) = 0 := fun i => by rw [skewUnit, sub_self, cpx_zero]
  have w : ∀ i j, cpx S (skewUnit j i) * cpx S (skewUnit j i) =
      cpx S (skewUnit i j) * cpx S (skewUnit i j) := fun i j => by
    rw [skewUnit_swap i j, cpx_neg, neg_mul_neg]
  rw [IsSoFiveFrame.casimir, h1, h2, h3, h4, intRep_t₁, intRep_t₂, kt, kt]
  simp only [Fin.sum_univ_five, d, w 0 1, w 0 2, w 0 3, w 0 4, w 1 2, w 1 3, w 1 4, w 2 3, w 2 4,
    w 3 4, Matrix.mul_zero]
  noncomm_ring

/-- The rotation by `2 π`. -/
theorem exp_two_pi_skewUnit : exp ((2 * Real.pi) • skewUnit 0 2) = 1 := by
  set X := skewUnit 0 2 with hX
  have h3 : X * X * X = -X := by
    rw [hX]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [skewUnit, Matrix.mul_apply, Fin.sum_univ_five]
  set Y := X * X with hY
  have h4 : X * Y = -X := by rw [hY, ← Matrix.mul_assoc]; exact h3
  have h5 : Y * Y = -Y := by rw [hY, ← Matrix.mul_assoc, h3, Matrix.neg_mul]
  have h6 : (fun t : ℝ => 1 + Real.sin t • X + (1 - Real.cos t) • Y) (2 * Real.pi) =
      exp ((2 * Real.pi) • X) := by
    open scoped Matrix.Norms.Operator in
    refine eq_exp_smul_of_hasDerivAt (A := Matrix (Fin 5) (Fin 5) ℝ) (D := X)
      (f := fun t : ℝ => 1 + Real.sin t • X + (1 - Real.cos t) • Y) ?_ (fun a b => ?_) ?_ _
    · simp
    · simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
        Matrix.smul_mul, Matrix.mul_smul, h3, h4, h5, ← hY, Real.sin_add,
        Real.cos_add]
      module
    · have h7 := (((Real.hasDerivAt_sin 0).smul_const X).const_add 1).add
        (((Real.hasDerivAt_cos 0).const_sub 1).smul_const Y)
      have h8 : Real.cos 0 • X + -(-Real.sin 0) • Y = X := by simp
      rw [h8] at h7
      exact h7
  rw [← h6]
  simp

/-- The eigenvalues of `T₁` are integers. -/
theorem exists_int_of_intRep_t₁ (hexp : ∀ X, Xᵀ = -X → exp X = 1 → exp (S X) = 1) (p : ℝ)
    (w : Fin s → ℂ) (hw : w ≠ 0) (h : intRep S (t₁ 0) (t₁ 1) *ᵥ w = (p : ℂ) • w) :
    ∃ m : ℤ, p = m := by
  have e1 : exp (S ((2 * Real.pi) • skewUnit 0 2)) = 1 :=
    hexp _ (by rw [transpose_smul, skewUnit_transpose, smul_neg]) exp_two_pi_skewUnit
  have e2 : exp (cpx S ((2 * Real.pi) • skewUnit 0 2)) = 1 := by
    have h1 : Continuous (Complex.ofRealHom.mapMatrix (m := Fin s)) :=
      Continuous.matrix_map continuous_id Complex.continuous_ofReal
    have h2 : Complex.ofRealHom.mapMatrix (exp (S ((2 * Real.pi) • skewUnit 0 2))) =
        exp (Complex.ofRealHom.mapMatrix (S ((2 * Real.pi) • skewUnit 0 2))) := by
      open scoped Matrix.Norms.Operator in exact NormedSpace.map_exp _ h1 _
    rw [e1, map_one] at h2
    exact h2.symm
  have e3 : cpx S ((2 * Real.pi) • skewUnit 0 2) *ᵥ w = (-(p * (2 * Real.pi * Complex.I))) • w := by
    rw [intRep_t₁, Matrix.smul_mulVec] at h
    have h' : cpx S (skewUnit 0 2) *ᵥ w = (-(p * Complex.I)) • w := by
      have := congrArg (fun v => (-Complex.I) • v) h
      simp only [smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul] at this
      rw [this, mul_comm]
    rw [cpx_smul, Matrix.smul_mulVec, h', smul_smul]
    push_cast
    congr 1
    ring
  have e4 := exp_mulVec_of_mulVec_eq_smul e3
  rw [e2, Matrix.one_mulVec, ← Complex.exp_eq_exp_ℂ] at e4
  have e5 : Complex.exp (-(p * (2 * Real.pi * Complex.I))) = 1 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hw
    have := congrFun e4 i
    rw [Pi.smul_apply, smul_eq_mul] at this
    exact (mul_right_cancel₀ hi (by rw [one_mul]; exact this)).symm
  obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.1 e5
  refine ⟨-m, ?_⟩
  have h2 : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := Complex.two_pi_I_ne_zero
  have : (p : ℂ) = ((-m : ℤ) : ℂ) := by
    refine mul_right_cancel₀ h2 ?_
    push_cast
    linear_combination -hm
  exact_mod_cast this

/-- **The spherical representations of `(SO(5), SO(3))`**: if the Casimir operator of a real
orthogonal representation `S` of the group `SO(5)` is a number `C` with `0 < C < 16`, then no vector
`v ≠ 0` is fixed by the irreducible `SO(3)`. -/
theorem eq_zero_of_symSqDeriv_mulVec
    (hT : ∀ X, Xᵀ = -X → (S X)ᵀ = -S X)
    (hbr : ∀ X Y, Xᵀ = -X → Yᵀ = -Y → S (X * Y - Y * X) = S X * S Y - S Y * S X)
    (hexp : ∀ X, Xᵀ = -X → exp X = 1 → exp (S X) = 1) {C : ℝ} (hC0 : 0 < C) (hC : C < 16)
    (hcas : ∑ i, ∑ j, S (skewUnit i j) * S (skewUnit i j) = -(2 * C) • 1) {v : Fin s → ℝ}
    (hv : ∀ Y : Matrix (Fin 3) (Fin 3) ℝ, Yᵀ = -Y → S (symSqDeriv Y) *ᵥ v = 0) : v = 0 := by
  have hcas' : IsSoFiveFrame.casimir (intRep S (t₁ 0) (t₁ 1)) (intRep S (t₂ 0) (t₂ 1))
      (intRep S (e₁ 0) (e₁ 1)) (intRep S (e₂ 0) (e₂ 1)) (intRep S (e₃ 0) (e₃ 1))
      (intRep S (e₄ 0) (e₄ 1)) = ((2 * C : ℝ) : ℂ) • 1 := by
    rw [casimir_intRep hT]
    have : ∑ i, ∑ j, cpx S (skewUnit i j) * cpx S (skewUnit i j) =
        (∑ i, ∑ j, S (skewUnit i j) * S (skewUnit i j)).map Complex.ofRealHom := by
      change _ = Complex.ofRealHom.mapMatrix _
      simp only [map_sum, map_mul]
      rfl
    rw [this, hcas]
    ext i j
    by_cases hij : i = j <;> simp [hij]
  set X : Matrix (Fin s) (Fin s) ℂ := replicateCol (Fin s) fun i => (v i : ℂ) with hX
  have kv : ∀ Y : Matrix (Fin 3) (Fin 3) ℝ, Yᵀ = -Y → cpx S (symSqDeriv Y) * X = 0 := fun Y hY => by
    ext i j
    have := congrArg (fun r : ℝ => (r : ℂ)) (congrFun (hv Y hY) i)
    simpa [cpx, hX, Matrix.mul_apply, Matrix.mulVec, dotProduct] using this
  have tr : ∀ a b c : ℝ, (!![0, -c, b; c, 0, -a; -b, a, 0])ᵀ = -!![0, -c, b; c, 0, -a; -b, a, 0] :=
    fun a b c => by ext i j; fin_cases i <;> fin_cases j <;> simp
  have kz := kv _ (tr 0 0 1)
  have kx := kv _ (tr 1 0 0)
  have ky := kv _ (tr 0 1 0)
  rw [symSqDeriv_explicit] at kz kx ky
  have t : (√3 : ℝ) * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  have ez : !![0, 0, -(2 * 1), 0, 0; 0, 0, 0, √3 * 0, -(√3 * 0); 2 * 1, 0, 0, -0, 0;
      -0, -(√3 * 0), 0, 0, -1; -0, √3 * 0, -0, 1, 0] =
      -((2 : ℝ) • skewUnit 0 2 + skewUnit 3 4) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [skewUnit]
  have ex : !![0, 0, -(2 * 0), 0, 1; 0, 0, 0, √3 * 0, -(√3 * 1); 2 * 0, 0, 0, -1, 0;
      -0, -(√3 * 0), 1, 0, -0; -1, √3 * 1, -0, 0, 0] =
      skewUnit 0 4 + -(√3 • skewUnit 1 4 + skewUnit 2 3) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [skewUnit]
  have ey : !![0, 0, -(2 * 0), 1, 0; 0, 0, 0, √3 * 1, -(√3 * 0); 2 * 0, 0, 0, -0, 1;
      -1, -(√3 * 1), 0, 0, -0; -0, √3 * 0, -1, 0, 0] =
      skewUnit 0 3 + (√3 • skewUnit 1 3 + skewUnit 2 4) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [skewUnit]
  rw [ez, cpx_neg, cpx_add, cpx_smul] at kz
  rw [ex, cpx_add, cpx_neg, cpx_add, cpx_smul] at kx
  rw [ey, cpx_add, cpx_add, cpx_smul] at ky
  have k := fun i j => star_cpx hT (skewUnit_transpose i j)
  have two : ∀ Y : Matrix (Fin s) (Fin s) ℂ, 2 * Y = (2 : ℂ) • Y := fun Y => by
    rw [two_mul, two_smul]
  have h0 := (isSoFiveFrame_intRep hT hbr).eq_zero_of_principal hcas' hC hC0
    (exists_int_of_intRep_t₁ hexp) (X := X) ?_ ?_ ?_
  · funext i
    have := congrFun (congrFun h0 i) i
    simpa [hX] using this
  · rw [intRep_t₁, intRep_t₂, two]
    simp only [Matrix.neg_mul, Matrix.add_mul, Matrix.smul_mul] at kz ⊢
    push_cast at kz
    linear_combination (norm := module) (-Complex.I) • kz
  · rw [intRep_e₁, intRep_e₂, two]
    simp only [Matrix.neg_mul, Matrix.add_mul, Matrix.sub_mul, Matrix.smul_mul] at kx ky ⊢
    linear_combination (norm := module) ky + Complex.I • kx
  · rw [intRep_e₁, intRep_e₂, two]
    simp only [star_smul, star_add, star_sub, k]
    simp only [Matrix.neg_mul, Matrix.add_mul, Matrix.sub_mul, Matrix.smul_mul] at kx ky ⊢
    simp only [star_inv₀, star_ofNat, Complex.star_def, Complex.conj_I]
    linear_combination (norm := module) -ky + Complex.I • kx

end Matrix
