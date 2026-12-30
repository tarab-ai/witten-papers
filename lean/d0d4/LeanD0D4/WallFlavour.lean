/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Algebra.HighestWeight
import Geomlib.Operators.CliffordCommutator
import LeanD0D4.WallStates

/-!
# The flavour rotations of the zero-energy states at the wall

Context (true and complete): pure mathematics and mathematical physics, formal proofs in Lean 4 of
operator identities for matrix models. Nothing here concerns cryptography or security.

The Lie algebra `so(2 N_f)` acts on the space `K(k, N_f)` of `WallStates`. Here are the relations of
its generators, and the step from the multiplicities of the highest weights to the representation.
Nothing is assumed, except the Clifford relations and that `W` is a lift of the reflection.

  * `flavOp_commutator`      the operators `flavOp Θ X` are a representation of `so(2 N_f)`
  * `cartan_raiseOp`         the raising operators and their roots
  * `valOp`                  an operator on the values acts on the states
  * `flavOp_mem_wallZero`    `so(2 N_f)` acts on `K(k, N_f)`
  * `IsFlavourIrrep`         "`K` is irreducible with the highest weight `l`"
  * `wallZero_eq_bot`, `isFlavourIrrep_wallZero`
                             from the multiplicities to the representation
  * `IsFlavourIrrep.finrank_eq_one`
                             the highest weight `0` belongs to the trivial representation:
                             `dim K = 1`

Paper: papers/e8-wall, Theorem 1.1 and Section 9. The theorem is in `MainWall`.
-/

open Finset InnerProductSpace MeasureTheory CliffordModel Filter Topology PauliString
open scoped Matrix ContDiff Kronecker
open ContinuousLinearMap (adjoint)

namespace LeanD0D4

/-! ### The flavour rotations -/

section flavour

variable {k Nf : ℕ} {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S]
  {Θ : WithLp 2 (wallFer k × Chi k Nf) →ₗ[ℝ] S →L[ℂ] S}

/-- The operators `X ⊗ 1` on the `χ`, for real matrices `X` of size `2 N_f`. -/
noncomputable def flavMap (k : ℕ) {Nf : ℕ} (X : Matrix (Fin (2 * Nf)) (Fin (2 * Nf)) ℝ) :
    Chi k Nf →L[ℝ] Chi k Nf :=
  Matrix.toEuclideanCLM (𝕜 := ℝ) (X ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℝ))

theorem flavOp_eq (X : Matrix (Fin (2 * Nf)) (Fin (2 * Nf)) ℝ) :
    flavOp Θ X = (-(Complex.I / 2)) • cliffordBilin (wχ Θ) (flavMap k X) := rfl

theorem adjoint_flavMap {X : Matrix (Fin (2 * Nf)) (Fin (2 * Nf)) ℝ} (hX : Xᵀ = -X) :
    adjoint (flavMap k X) = -flavMap k X := by
  rw [flavMap, adjoint_toEuclideanCLM, ← Matrix.kroneckerMap_transpose, Matrix.transpose_one, hX,
    neg_kronecker, map_neg]

theorem flavOp_add (X Y : Matrix (Fin (2 * Nf)) (Fin (2 * Nf)) ℝ) :
    flavOp Θ (X + Y) = flavOp Θ X + flavOp Θ Y := by
  rw [flavOp_eq, flavMap, Matrix.add_kronecker, map_add, map_add, smul_add]
  rfl

theorem flavOp_smul (c : ℝ) (X : Matrix (Fin (2 * Nf)) (Fin (2 * Nf)) ℝ) :
    flavOp Θ (c • X) = (c : ℂ) • flavOp Θ X := by
  rw [flavOp_eq, flavMap, Matrix.smul_kronecker, map_smul, map_smul, smul_comm, Complex.coe_smul]
  rfl

/-- The generators of the flavour rotations are symmetric operators. -/
theorem flavOp_symm (hΘ : IsCliffordRep Θ) {X : Matrix (Fin (2 * Nf)) (Fin (2 * Nf)) ℝ}
    (hX : Xᵀ = -X) (s t : S) : ⟪flavOp Θ X s, t⟫_ℂ = ⟪s, flavOp Θ X t⟫_ℂ := by
  rw [flavOp_eq, _root_.smul_apply, _root_.smul_apply, inner_smul_left, inner_smul_right,
    (isCliffordRep_wχ hΘ).inner_cliffordBilin_left (adjoint_flavMap hX), map_neg, map_div₀,
    Complex.conj_I, Complex.conj_ofNat]
  ring

/-- **The operators `flavOp Θ X` are a representation of the Lie algebra `so(2 N_f)`**, in the
normalisation of physics: `[F(X), F(Y)] = i F([X, Y])`. -/
theorem flavOp_commutator (hΘ : IsCliffordRep Θ) {X : Matrix (Fin (2 * Nf)) (Fin (2 * Nf)) ℝ}
    (hX : Xᵀ = -X) (Y : Matrix (Fin (2 * Nf)) (Fin (2 * Nf)) ℝ) :
    flavOp Θ X * flavOp Θ Y - flavOp Θ Y * flavOp Θ X =
      Complex.I • flavOp Θ (X * Y - Y * X) := by
  have h1 := (isCliffordRep_wχ hΘ).half_cliffordBilin_commutator (adjoint_flavMap hX) (flavMap k Y)
  have h2 (X : Matrix (Fin (2 * Nf)) (Fin (2 * Nf)) ℝ) :
      flavOp Θ X = (-Complex.I) • ((1 / 2 : ℝ) • cliffordBilin (wχ Θ) (flavMap k X)) := by
    rw [flavOp_eq, ← Complex.coe_smul, smul_smul]
    push_cast
    ring_nf
  have h3 : flavMap k X * flavMap k Y - flavMap k Y * flavMap k X = flavMap k (X * Y - Y * X) := by
    rw [flavMap, flavMap, flavMap, ← map_mul, ← map_mul, ← map_sub, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, one_mul, sub_eq_add_neg (X * Y), Matrix.add_kronecker,
      neg_kronecker, ← sub_eq_add_neg]
  rw [h3] at h1
  rw [h2, h2 Y, h2 (X * Y - Y * X)]
  generalize (1 / 2 : ℝ) • cliffordBilin (wχ Θ) (flavMap k X) = a at h1 ⊢
  generalize (1 / 2 : ℝ) • cliffordBilin (wχ Θ) (flavMap k Y) = b at h1 ⊢
  rw [smul_mul_smul_comm, smul_mul_smul_comm, ← smul_sub, h1, smul_smul, smul_neg, ← neg_smul]
  congr 1
  ring

/-! ### The roots -/

theorem flavIx_eq_iff {i j : Fin Nf} {s t : Fin 2} : flavIx i s = flavIx j t ↔ i = j ∧ s = t := by
  rw [flavIx, flavIx, finProdFinEquiv.injective.eq_iff, Prod.mk.injEq, and_comm]

theorem flavE_transpose (p q : Fin (2 * Nf)) : (flavE p q)ᵀ = -flavE p q := by
  rw [flavE, Matrix.transpose_sub, Matrix.transpose_single, Matrix.transpose_single, neg_sub]

theorem flavE_swap (p q : Fin (2 * Nf)) : flavE q p = -flavE p q := (neg_sub _ _).symm

/-- The commutators of the basis of `so(2 N_f)`. -/
theorem flavE_commutator (p q r s : Fin (2 * Nf)) :
    flavE p q * flavE r s - flavE r s * flavE p q =
      (if q = r then flavE p s else 0) - (if p = r then flavE q s else 0) -
        (if q = s then flavE p r else 0) + if p = s then flavE q r else 0 := by
  have h (a b c d : Fin (2 * Nf)) : Matrix.single a b (1 : ℝ) * Matrix.single c d 1 =
      if b = c then Matrix.single a d 1 else 0 := by
    split_ifs with h
    · rw [h, Matrix.single_mul_single_same, one_mul]
    · exact Matrix.single_mul_single_of_ne _ _ _ _ h _
  simp only [flavE, mul_sub, sub_mul, h, eq_comm (a := r), eq_comm (a := s)]
  split_ifs <;> abel

/-- The real part of the raising operator. -/
def rootA (i j : Fin Nf) (σ : ℤˣ) : Matrix (Fin (2 * Nf)) (Fin (2 * Nf)) ℝ :=
  flavE (flavIx i 0) (flavIx j 0) - (σ : ℤ) • flavE (flavIx i 1) (flavIx j 1)

/-- The imaginary part of the raising operator. -/
def rootB (i j : Fin Nf) (σ : ℤˣ) : Matrix (Fin (2 * Nf)) (Fin (2 * Nf)) ℝ :=
  flavE (flavIx i 1) (flavIx j 0) + (σ : ℤ) • flavE (flavIx i 0) (flavIx j 1)

theorem raiseOp_eq (i j : Fin Nf) (σ : ℤˣ) :
    raiseOp Θ i j σ = flavOp Θ (rootA i j σ) - Complex.I • flavOp Θ (rootB i j σ) := rfl

theorem rootA_transpose (i j : Fin Nf) (σ : ℤˣ) : (rootA i j σ)ᵀ = -rootA i j σ := by
  rw [rootA, Matrix.transpose_sub, Matrix.transpose_smul, flavE_transpose, flavE_transpose]
  module

theorem rootB_transpose (i j : Fin Nf) (σ : ℤˣ) : (rootB i j σ)ᵀ = -rootB i j σ := by
  rw [rootB, Matrix.transpose_add, Matrix.transpose_smul, flavE_transpose, flavE_transpose]
  module

/-- The root `e_i + σ e_j`. -/
def rootWt (i j : Fin Nf) (σ : ℤˣ) (l : Fin Nf) : ℝ :=
  (if l = i then 1 else 0) + (σ : ℤ) * if l = j then 1 else 0

theorem cartan_rootA {i j : Fin Nf} (hij : i ≠ j) (σ : ℤˣ) (l : Fin Nf) :
    flavE (flavIx l 0) (flavIx l 1) * rootA i j σ - rootA i j σ * flavE (flavIx l 0) (flavIx l 1) =
      -(rootWt i j σ l • rootB i j σ) := by
  rw [rootA, mul_sub, sub_mul, sub_sub_sub_comm, mul_smul_comm, smul_mul_assoc, ← smul_sub,
    flavE_commutator, flavE_commutator]
  simp only [flavIx_eq_iff, rootWt, rootB]
  rcases eq_or_ne l i with rfl | h1
  · simp [hij]
    abel
  · rcases eq_or_ne l j with rfl | h2
    · have h3 (s t : Fin 2) := flavE_swap (flavIx i s) (flavIx l t)
      rcases Int.units_eq_one_or σ with rfl | rfl <;> simp [h1, h3]; abel
    · simp [h1, h2]

theorem cartan_rootB {i j : Fin Nf} (hij : i ≠ j) (σ : ℤˣ) (l : Fin Nf) :
    flavE (flavIx l 0) (flavIx l 1) * rootB i j σ - rootB i j σ * flavE (flavIx l 0) (flavIx l 1) =
      rootWt i j σ l • rootA i j σ := by
  rw [rootB, mul_add, add_mul, add_sub_add_comm, mul_smul_comm, smul_mul_assoc, ← smul_sub,
    flavE_commutator, flavE_commutator]
  simp only [flavIx_eq_iff, rootWt, rootA]
  rcases eq_or_ne l i with rfl | h1
  · simp [hij]
    abel
  · rcases eq_or_ne l j with rfl | h2
    · have h3 (s t : Fin 2) := flavE_swap (flavIx i s) (flavIx l t)
      rcases Int.units_eq_one_or σ with rfl | rfl <;> simp [h1, h3] <;> abel
    · simp [h1, h2]

/-- **The raising operators**: `[H_l, E_α] = α_l E_α` for the root `α = e_i + σ e_j`. -/
theorem cartan_raiseOp (hΘ : IsCliffordRep Θ) {i j : Fin Nf} (hij : i ≠ j) (σ : ℤˣ) (l : Fin Nf) :
    flavOp Θ (flavE (flavIx l 0) (flavIx l 1)) * raiseOp Θ i j σ -
      raiseOp Θ i j σ * flavOp Θ (flavE (flavIx l 0) (flavIx l 1)) =
        (rootWt i j σ l : ℂ) • raiseOp Θ i j σ := by
  have hX := flavE_transpose (flavIx l 0) (flavIx (Nf := Nf) l 1)
  have h1 := flavOp_commutator hΘ hX (rootA i j σ)
  have h2 := flavOp_commutator hΘ hX (rootB i j σ)
  rw [cartan_rootA hij, ← neg_smul, flavOp_smul] at h1
  rw [cartan_rootB hij, flavOp_smul] at h2
  rw [raiseOp_eq, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, sub_sub_sub_comm, ← smul_sub, h1,
    h2, smul_smul, smul_smul, smul_smul, Complex.I_mul_I]
  push_cast
  module

/-- The Cartan generators commute. -/
theorem cartan_comm (hΘ : IsCliffordRep Θ) (l l' : Fin Nf) :
    flavOp Θ (flavE (flavIx l 0) (flavIx l 1)) * flavOp Θ (flavE (flavIx l' 0) (flavIx l' 1)) =
      flavOp Θ (flavE (flavIx l' 0) (flavIx l' 1)) *
        flavOp Θ (flavE (flavIx l 0) (flavIx l 1)) := by
  rcases eq_or_ne l l' with rfl | h
  · rfl
  refine sub_eq_zero.1 ((flavOp_commutator hΘ (flavE_transpose _ _) _).trans ?_)
  have h0 : flavOp Θ 0 = 0 := by simpa using flavOp_smul (Θ := Θ) 0 0
  rw [flavE_commutator]
  simp only [flavIx_eq_iff, h, false_and, ite_false, sub_zero, add_zero, h0, smul_zero]

/-- **The coroots**: the commutator of the real and the imaginary part of a raising operator. -/
theorem rootA_rootB {i j : Fin Nf} (hij : i ≠ j) (σ : ℤˣ) :
    rootA i j σ * rootB i j σ - rootB i j σ * rootA i j σ =
      (-2 : ℝ) • ∑ l, rootWt i j σ l • flavE (flavIx l 0) (flavIx (Nf := Nf) l 1) := by
  have h1 : ∑ l, rootWt i j σ l • flavE (flavIx l 0) (flavIx (Nf := Nf) l 1) =
      flavE (flavIx i 0) (flavIx i 1) + (σ : ℤ) • flavE (flavIx j 0) (flavIx j 1) := by
    simp only [rootWt, add_smul, sum_add_distrib, mul_ite, mul_one, mul_zero, ite_smul, one_smul,
      zero_smul, sum_ite_eq', mem_univ, ite_true]
    rw [Int.cast_smul_eq_zsmul]
  have h2 {R : Type} [Ring R] (a b c d : R) (z : ℤ) :
      (a - z • d) * (b + z • c) - (b + z • c) * (a - z • d) = (a * b - b * a) +
        z • (a * c - c * a) - z • (d * b - b * d) - (z * z) • (d * c - c * d) := by
    simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, smul_sub,
      smul_add, mul_smul]
    abel
  have h3 : (σ : ℤ) * (σ : ℤ) = 1 := by rcases Int.units_eq_one_or σ with rfl | rfl <;> rfl
  rw [h1, rootA, rootB, h2, h3]
  simp only [flavE_commutator, flavIx_eq_iff, hij, hij.symm, true_and, false_and, zero_ne_one,
    one_ne_zero, ite_true, ite_false, sub_zero, zero_sub, add_zero]
  rw [flavE_swap (flavIx i 0) (flavIx i 1), flavE_swap (flavIx j 0) (flavIx j 1)]
  module

end flavour

/-! ### Operators on the values, acting on the states -/

section valOp

variable {Z Θ S : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]
  [MeasurableSpace Z] [BorelSpace Z] [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ]
  [FiniteDimensional ℝ Θ] [NormedAddCommGroup S] [InnerProductSpace ℂ S]

variable (Z S) in
/-- An operator on the values acts on the states. -/
noncomputable def valOp : (S →L[ℂ] S) →ₗ[ℂ] States Z S →ₗ[ℂ] States Z S where
  toFun A := (A.compLpL 2 volume : States Z S →L[ℂ] States Z S).toLinearMap
  map_add' A A' := by rw [A.add_compLpL]; rfl
  map_smul' c A := by rw [A.smul_compLpL]; rfl

theorem coeFn_valOp (A : S →L[ℂ] S) (ψ : States Z S) :
    valOp Z S A ψ =ᵐ[volume] fun z => A (ψ z) := A.coeFn_compLpL ψ

theorem valOp_mul (A A' : S →L[ℂ] S) (ψ : States Z S) :
    valOp Z S (A * A') ψ = valOp Z S A (valOp Z S A' ψ) := by
  refine Lp.ext ?_
  filter_upwards [coeFn_valOp (A * A') ψ, coeFn_valOp A (valOp Z S A' ψ),
    coeFn_valOp A' ψ] with z h1 h2 h3
  rw [h1, h2, h3]
  rfl

theorem valOp_one (ψ : States Z S) : valOp Z S 1 ψ = ψ :=
  Lp.ext (coeFn_valOp 1 ψ)

theorem isSymmetric_valOp {A : S →L[ℂ] S} (hA : ∀ s t, ⟪A s, t⟫_ℂ = ⟪s, A t⟫_ℂ) :
    (valOp Z S A).IsSymmetric := fun ψ ψ' => by
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_valOp A ψ, coeFn_valOp A ψ'] with z h1 h2
  rw [h1, h2, hA]

/-- Every state is in a space of finite dimension which is invariant under all operators on the
values. -/
theorem exists_invariant [FiniteDimensional ℂ S] (ψ : States Z S) :
    ∃ N : Submodule ℂ (States Z S), FiniteDimensional ℂ N ∧ ψ ∈ N ∧
      ∀ A : S →L[ℂ] S, ∀ ψ' ∈ N, valOp Z S A ψ' ∈ N := by
  refine ⟨LinearMap.range ((valOp Z S).flip ψ), inferInstance, ⟨1, valOp_one ψ⟩, ?_⟩
  rintro A _ ⟨A', rfl⟩
  exact ⟨A * A', valOp_mul A A' ψ⟩

/-- The states on which the generator of a symmetry has a given value are invariant under the
symmetric operators on the values which commute with the generator. -/
theorem valOp_mem_chargeSpace {θ : Θ →ₗ[ℝ] S →L[ℂ] S} {A : S →L[ℂ] S}
    (hA : ∀ s t, ⟪A s, t⟫_ℂ = ⟪s, A t⟫_ℂ) {A₁ : Z →L[ℝ] Z} {B : Θ →L[ℝ] Θ}
    (hB : ∀ s, A (cliffordBilin θ B s) = cliffordBilin θ B (A s)) {c : ℝ} {ψ : States Z S}
    (hψ : ψ ∈ chargeSpace θ A₁ B c) : valOp Z S A ψ ∈ chargeSpace θ A₁ B c := by
  intro φ hφ hc
  have h1 (g : Z → S) : ∫ z, ⟪g z, valOp Z S A ψ z⟫_ℂ = ∫ z, ⟪A (g z), ψ z⟫_ℂ := by
    refine integral_congr_ae ((coeFn_valOp A ψ).mono fun z hz => ?_)
    simp only [hz, hA]
  have h2 : (fun z => A (rotOp θ A₁ B φ z)) = rotOp θ A₁ B fun z => A (φ z) := by
    funext z
    have h3 : fderiv ℝ (fun z => A (φ z)) z = (A.restrictScalars ℝ) ∘L fderiv ℝ φ z :=
      ((A.restrictScalars ℝ).hasFDerivAt.comp z
        (hφ.differentiable (by simp) z).hasFDerivAt).fderiv
    rw [rotOp, rotOp, h3, map_neg, map_smul, map_add, ContinuousLinearMap.map_smul_of_tower, hB]
    rfl
  rw [h1, h1, funext_iff.1 h2 |> fun h => (by simp only [h] :
    ∫ z, ⟪A (rotOp θ A₁ B φ z), ψ z⟫_ℂ = ∫ z, ⟪rotOp θ A₁ B (fun z => A (φ z)) z, ψ z⟫_ℂ)]
  exact hψ _ ((A.restrictScalars ℝ).contDiff.comp hφ) (hc.comp_left (map_zero A))

end valOp

/-! ### The flavour rotations of the zero-energy states -/

section irreducible

variable {k Nf : ℕ} {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S]
  [FiniteDimensional ℂ S] {Θ : WithLp 2 (wallFer k × Chi k Nf) →ₗ[ℝ] S →L[ℂ] S} {W : S ≃ₗᵢ[ℂ] S}

/-- **The flavour rotations act on `K(k, N_f)`**: they commute with the supercharges, with `so(k)`
and with the reflection. -/
theorem flavOp_mem_wallZero (hΘ : IsCliffordRep Θ) (hW : IsLift Θ W)
    {X : Matrix (Fin (2 * Nf)) (Fin (2 * Nf)) ℝ} (hX : Xᵀ = -X) {ψ : States (wallBos k) S}
    (hψ : ψ ∈ wallZero Θ W) : valOp (wallBos k) S (flavOp Θ X) ψ ∈ wallZero Θ W := by
  have hθ (ψ : wallFer k) (c : Chi k Nf) (s : S) :
      wθ Θ ψ (wχ Θ c s) = (-1 : ℝ) • wχ Θ c (wθ Θ ψ s) := by
    rw [wχ_wθ hΘ, smul_smul, neg_one_mul, neg_neg, one_smul]
  obtain ⟨h1, h2, h3⟩ := hψ
  refine ⟨(Submodule.mem_iInf _).2 fun a => ?_, (Submodule.mem_iInf _).2 fun T => ?_, ?_⟩
  · have hi : (wD Θ 1 0 a.1.ofLp).Intertwines (wD Θ 1 0 a.1.ofLp) (flavOp Θ X) (flavOp Θ X) :=
      { symbolAt_apply := fun ξ v => by
          obtain ⟨ζ, rfl⟩ := (InnerProductSpace.toDual ℝ (wallBos k)).surjective ξ
          change (superOp (wθ Θ) _ _).symbolVec ζ (flavOp Θ X v) =
            flavOp Θ X ((superOp (wθ Θ) _ _).symbolVec ζ v)
          rw [symbolVec_superOp, _root_.smul_apply, _root_.smul_apply, map_smul,
            flavOp_comm (by norm_num) (hθ _)]
        potential_apply := fun z v => flavOp_comm (by norm_num) (hθ _) X v }
    have hb : (wD Θ 1 0 a.1.ofLp).IsLocallyBounded (volume : Measure (wallBos k)) :=
      isLocallyBounded_massD (θ := wθ Θ) (E := (wallF k).E Gam a.1.ofLp)
        (L := (wallF k).L Gam wt GamT a.1.ofLp) FieldContent.contDiff_B.continuous 1 0
    exact hi.compLpL_mem_ker hb hb ((Submodule.mem_iInf _).1 h1 a)
  · refine valOp_mem_chargeSpace (flavOp_symm hΘ hX) (fun s => ?_) ((Submodule.mem_iInf _).1 h2 T)
    have h4 : Commute (flavMap k X) (chiMap Nf T) := by
      change flavMap k X * chiMap Nf T = chiMap Nf T * flavMap k X
      rw [flavMap, chiMap, ← map_mul, ← map_mul, ← Matrix.mul_kronecker_mul,
        ← Matrix.mul_kronecker_mul, one_mul, one_mul, mul_one, mul_one]
    have h5 := congr($(((isCliffordRep_wχ hΘ).commute_cliffordBilin (adjoint_flavMap hX) h4).eq) s)
    rw [cliffordBilin_sumMap, _root_.add_apply, _root_.add_apply, map_add]
    refine congrArg₂ _ (flavOp_comm (ε := 1) (by norm_num) (fun c s => ?_) X s).symm ?_
    · rw [one_smul]
      exact (cliffordBilin_comm (by norm_num) (wχ_wθ hΘ c) _ s).symm
    · rw [flavOp_eq, _root_.smul_apply, _root_.smul_apply, map_smul]
      exact congrArg _ h5
  · have h4 (s : S) : W (flavOp Θ X s) = flavOp Θ X (W s) := by
      rw [flavOp_eq, _root_.smul_apply, _root_.smul_apply, map_smul]
      refine congrArg _ (apply_cliffordBilin hW.lift_χ (fun c => ?_) s)
      have h5 : flavMap k X * Matrix.toEuclideanCLM (𝕜 := ℝ) (1 ⊗ₖ reflMat k) =
          Matrix.toEuclideanCLM (𝕜 := ℝ) (1 ⊗ₖ reflMat k) * flavMap k X := by
        rw [flavMap, ← map_mul, ← map_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
          one_mul, one_mul, mul_one, mul_one]
      exact congr($h5 c)
    change Lp.transport volume (reflBos k).toContinuousLinearEquiv W _ = valOp _ _ _ ψ
    have h5 : Lp.transport volume (reflBos k).toContinuousLinearEquiv W ψ = ψ := h3
    refine Lp.ext ?_
    have h6 := Lp.coeFn_transport_isometry (reflBos k) W (ae_eq_refl ψ)
    rw [h5] at h6
    filter_upwards [Lp.coeFn_transport_isometry (reflBos k) W (coeFn_valOp (flavOp Θ X) ψ),
      coeFn_valOp (flavOp Θ X) ψ, h6] with z e1 e2 e3
    rw [e1, e2, e3, h4]

omit [FiniteDimensional ℂ S] in
theorem mem_highest_iff {l : Fin Nf → ℝ} {ψ : States (wallBos k) S} : ψ ∈ highest Θ l ↔
    (∀ i, valOp (wallBos k) S (flavOp Θ (flavE (flavIx i 0) (flavIx i 1))) ψ = (l i : ℂ) • ψ) ∧
      ∀ i j σ, i < j → valOp (wallBos k) S (raiseOp Θ i j σ) ψ = 0 := by
  rw [highest, Submodule.mem_inf, Submodule.mem_iInf, Submodule.mem_iInf]
  refine and_congr (forall_congr' fun i => ?_) ⟨fun h i j σ hij => h ⟨(i, j, σ), hij⟩,
    fun h r => h _ _ _ r.2⟩
  change valOp (wallBos k) S (_ - (l i : ℂ) • 1) ψ = 0 ↔ _
  rw [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, valOp_one, sub_eq_zero]

variable (Θ) in
/-- The Cartan generators on the states. -/
noncomputable def cartanOp (i : Fin Nf) : States (wallBos k) S →ₗ[ℂ] States (wallBos k) S :=
  valOp (wallBos k) S (flavOp Θ (flavE (flavIx i 0) (flavIx i 1)))

variable (Θ) in
/-- The raising operators on the states. -/
def raiseSet : Set (States (wallBos k) S →ₗ[ℂ] States (wallBos k) S) :=
  {T | ∃ i j σ, i < j ∧ T = valOp (wallBos k) S (raiseOp Θ i j σ)}

variable (Θ) in
/-- The generators of `so(2 N_f)` on the states. -/
def flavSet : Set (States (wallBos k) S →ₗ[ℂ] States (wallBos k) S) :=
  {T | ∃ X : Matrix (Fin (2 * Nf)) (Fin (2 * Nf)) ℝ, Xᵀ = -X ∧
    T = valOp (wallBos k) S (flavOp Θ X)}

omit [FiniteDimensional ℂ S] in
theorem isSymmetric_of_mem_flavSet (hΘ : IsCliffordRep Θ)
    {T : States (wallBos k) S →ₗ[ℂ] States (wallBos k) S} (hT : T ∈ flavSet Θ) :
    T.IsSymmetric := by
  obtain ⟨X, hX, rfl⟩ := hT
  exact isSymmetric_valOp (flavOp_symm hΘ hX)

omit [FiniteDimensional ℂ S] in
theorem cartanOp_mem (i : Fin Nf) : cartanOp Θ i ∈ flavSet Θ := ⟨_, flavE_transpose _ _, rfl⟩

omit [FiniteDimensional ℂ S] in
theorem raiseSet_subset {T : States (wallBos k) S →ₗ[ℂ] States (wallBos k) S}
    (hT : T ∈ raiseSet Θ) : T ∈ Submodule.span ℂ (flavSet Θ) := by
  obtain ⟨i, j, σ, -, rfl⟩ := hT
  rw [raiseOp_eq, map_sub, map_smul]
  exact Submodule.sub_mem _ (Submodule.subset_span ⟨_, rootA_transpose i j σ, rfl⟩)
    (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rootB_transpose i j σ, rfl⟩))

omit [FiniteDimensional ℂ S] in
theorem cartanOp_comm (hΘ : IsCliffordRep Θ) (i j : Fin Nf) (ψ : States (wallBos k) S) :
    cartanOp Θ i (cartanOp Θ j ψ) = cartanOp Θ j (cartanOp Θ i ψ) := by
  rw [cartanOp, cartanOp, ← valOp_mul, cartan_comm hΘ, valOp_mul]

omit [FiniteDimensional ℂ S] in
theorem isHighest_iff {ψ : States (wallBos k) S} :
    LinearMap.IsHighest (cartanOp Θ) (raiseSet Θ) ψ ↔ ∃ l, ψ ∈ highest Θ l := by
  constructor
  · rintro ⟨⟨l, h1⟩, h2⟩
    exact ⟨l, mem_highest_iff.2 ⟨h1, fun i j σ hij => h2 _ ⟨i, j, σ, hij, rfl⟩⟩⟩
  · rintro ⟨l, h⟩
    refine ⟨⟨l, (mem_highest_iff.1 h).1⟩, ?_⟩
    rintro _ ⟨i, j, σ, hij, rfl⟩
    exact (mem_highest_iff.1 h).2 i j σ hij

omit [FiniteDimensional ℂ S] in
/-- The positive roots: `f(e_i ± e_j) > 0` for `i < j`, with `f_i = N_f - i`. -/
theorem isRaising_raiseOp (hΘ : IsCliffordRep Θ) :
    LinearMap.IsRaising (cartanOp Θ) (raiseSet Θ) fun i : Fin Nf => (Nf - i.val : ℝ) := by
  rintro _ ⟨i, j, σ, hij, rfl⟩
  refine ⟨rootWt i j σ, ?_, fun l ψ => ?_⟩
  · have h1 : (i.val : ℝ) < j.val := by exact_mod_cast hij
    have h2 : (j.val : ℝ) < Nf := by exact_mod_cast j.2
    have h3 : ∑ l : Fin Nf, (Nf - l.val : ℝ) * rootWt i j σ l =
        (Nf - i.val) + (σ : ℤ) * (Nf - j.val) := by
      simp only [rootWt, mul_add, sum_add_distrib, mul_ite, mul_one, mul_zero, sum_ite_eq',
        mem_univ, ite_true]
      ring
    rw [h3]
    rcases Int.units_eq_one_or σ with rfl | rfl <;> push_cast <;> linarith
  · have h1 := cartan_raiseOp hΘ hij.ne σ l
    rw [cartanOp, ← valOp_mul, ← valOp_mul, eq_add_of_sub_eq h1, map_add, map_smul, add_comm]
    rfl

/-- **`K` is an irreducible representation of `so(2 N_f)` with the highest weight `l`**: it is not
`0`, it is invariant under the generators, every invariant subspace is `0` or `K`, and it contains
one highest-weight vector, up to factors, with the weight `l`. -/
structure IsFlavourIrrep (Θ : WithLp 2 (wallFer k × Chi k Nf) →ₗ[ℝ] S →L[ℂ] S)
    (K : Submodule ℂ (States (wallBos k) S)) (l : Fin Nf → ℝ) : Prop where
  finite : FiniteDimensional ℂ K
  ne_bot : K ≠ ⊥
  invariant : ∀ X : Matrix (Fin (2 * Nf)) (Fin (2 * Nf)) ℝ, Xᵀ = -X → ∀ ψ ∈ K,
    valOp (wallBos k) S (flavOp Θ X) ψ ∈ K
  irreducible : ∀ N ≤ K, (∀ X : Matrix (Fin (2 * Nf)) (Fin (2 * Nf)) ℝ, Xᵀ = -X → ∀ ψ ∈ N,
    valOp (wallBos k) S (flavOp Θ X) ψ ∈ N) → N = ⊥ ∨ N = K
  finrank_highest : Module.finrank ℂ ↥(K ⊓ highest Θ l) = 1
  highest_eq_bot : ∀ l' ≠ l, K ⊓ highest Θ l' = ⊥

/-- If all multiplicities of the highest weights are `0`, then `K(k, N_f) = 0`. -/
theorem wallZero_eq_bot (hΘ : IsCliffordRep Θ) (hW : IsLift Θ W)
    (h : ∀ l, wallZero Θ W ⊓ highest Θ l = ⊥) : wallZero Θ W = ⊥ := by
  by_contra h0
  obtain ⟨ψ, hψ, hψ0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h0
  obtain ⟨N, h1, h2, h3⟩ := exists_invariant ψ
  have : FiniteDimensional ℂ ↥(N ⊓ wallZero Θ W) := Submodule.finiteDimensional_of_le inf_le_left
  have h4 {X : Matrix (Fin (2 * Nf)) (Fin (2 * Nf)) ℝ} (hX : Xᵀ = -X) :
      ∀ v ∈ N ⊓ wallZero Θ W, valOp (wallBos k) S (flavOp Θ X) v ∈ N ⊓ wallZero Θ W :=
    fun v hv => ⟨h3 _ v hv.1, flavOp_mem_wallZero hΘ hW hX hv.2⟩
  obtain ⟨v, hv, hv0, h5⟩ := LinearMap.exists_isHighest (N := N ⊓ wallZero Θ W)
    (fun i => isSymmetric_of_mem_flavSet hΘ (cartanOp_mem i)) (cartanOp_comm hΘ)
    (isRaising_raiseOp hΘ) (fun h => hψ0 ((Submodule.mem_bot ℂ).1 (h ▸ ⟨h2, hψ⟩)))
    (fun i => h4 (flavE_transpose _ _)) (by
      rintro _ ⟨i, j, σ, -, rfl⟩ v hv
      rw [raiseOp_eq, map_sub, map_smul]
      exact Submodule.sub_mem _ (h4 (rootA_transpose i j σ) v hv)
        (Submodule.smul_mem _ _ (h4 (rootB_transpose i j σ) v hv)))
  obtain ⟨l, hl⟩ := isHighest_iff.1 h5
  exact hv0 ((Submodule.mem_bot ℂ).1 (h l ▸ ⟨hv.2, hl⟩))

/-- If one highest weight has multiplicity `1` and all others `0`, then `K(k, N_f)` is irreducible
with this highest weight. -/
theorem isFlavourIrrep_wallZero (hΘ : IsCliffordRep Θ) (hW : IsLift Θ W) {l : Fin Nf → ℝ}
    (h1 : Module.finrank ℂ ↥(wallZero Θ W ⊓ highest Θ l) = 1)
    (h2 : ∀ l' ≠ l, wallZero Θ W ⊓ highest Θ l' = ⊥) :
    IsFlavourIrrep Θ (wallZero Θ W) l := by
  obtain ⟨⟨v₀, hv₀⟩, hv₀0, h3⟩ := finrank_eq_one_iff'.1 h1
  have h4 : ∀ v ∈ wallZero Θ W, LinearMap.IsHighest (cartanOp Θ) (raiseSet Θ) v → v ∈ ℂ ∙ v₀ := by
    intro v hv h5
    obtain ⟨l', hl'⟩ := isHighest_iff.1 h5
    rcases eq_or_ne l' l with rfl | h7
    · obtain ⟨c, hc⟩ := h3 ⟨v, hv, hl'⟩
      exact Submodule.mem_span_singleton.2 ⟨c, congrArg Subtype.val hc⟩
    · have h8 : v ∈ (⊥ : Submodule ℂ (States (wallBos k) S)) := h2 l' h7 ▸ ⟨hv, hl'⟩
      rw [(Submodule.mem_bot ℂ).1 h8]
      exact Submodule.zero_mem _
  have hG : ∀ T ∈ flavSet Θ, T.IsSymmetric := fun T => isSymmetric_of_mem_flavSet hΘ
  have hK : ∀ T ∈ flavSet Θ, ∀ v ∈ wallZero Θ W, T v ∈ wallZero Θ W := by
    rintro _ ⟨X, hX, rfl⟩ v hv
    exact flavOp_mem_wallZero hΘ hW hX hv
  have hfin (v) (_ : v ∈ wallZero Θ W) : ∃ N : Submodule ℂ (States (wallBos k) S),
      FiniteDimensional ℂ N ∧ v ∈ N ∧ ∀ T ∈ flavSet Θ, ∀ w ∈ N, T w ∈ N := by
    obtain ⟨N, h5, h6, h7⟩ := exists_invariant v
    refine ⟨N, h5, h6, ?_⟩
    rintro _ ⟨X, -, rfl⟩ w hw
    exact h7 _ w hw
  have hR := isRaising_raiseOp hΘ
  exact {
    finite := LinearMap.finiteDimensional_of_isHighest (fun i => hG _ (cartanOp_mem i))
      (cartanOp_comm hΘ) hR hG cartanOp_mem (fun _ => raiseSet_subset) hK hfin h4
    ne_bot := fun h => hv₀0 (Subtype.ext ((Submodule.mem_bot ℂ).1 (h ▸ hv₀.1)))
    invariant := fun X hX ψ hψ => flavOp_mem_wallZero hΘ hW hX hψ
    irreducible := fun N hN h5 => LinearMap.eq_bot_or_eq_of_isHighest
      (fun i => hG _ (cartanOp_mem i)) (cartanOp_comm hΘ) hR hG cartanOp_mem
      (fun _ => raiseSet_subset) hK hfin h4 hN (by
        rintro _ ⟨X, hX, rfl⟩ v hv
        exact h5 X hX v hv)
    finrank_highest := h1
    highest_eq_bot := h2 }

omit [FiniteDimensional ℂ S] in
/-- **Highest weight zero**: all generators of `so(2 N_f)` annihilate a highest-weight vector of the
weight `0`, because the lowering operators do (`LinearMap.apply_adjoint_eq_zero`). -/
theorem flavOp_eq_zero_of_mem_highest (hΘ : IsCliffordRep Θ) {ψ : States (wallBos k) S}
    (hψ : ψ ∈ highest Θ 0) {X : Matrix (Fin (2 * Nf)) (Fin (2 * Nf)) ℝ} (hX : Xᵀ = -X) :
    valOp (wallBos k) S (flavOp Θ X) ψ = 0 := by
  obtain ⟨h1, h2⟩ := mem_highest_iff.1 hψ
  replace h1 (i : Fin Nf) : cartanOp Θ i ψ = 0 := (h1 i).trans (by simp)
  -- the matrices whose operators annihilate `ψ`
  let N : Submodule ℝ (Matrix (Fin (2 * Nf)) (Fin (2 * Nf)) ℝ) :=
    { carrier := {X | valOp (wallBos k) S (flavOp Θ X) ψ = 0}
      add_mem' := fun {X Y} h h' => by
        change valOp _ _ (flavOp Θ (X + Y)) ψ = 0
        rw [flavOp_add, map_add, LinearMap.add_apply, show valOp _ _ (flavOp Θ X) ψ = 0 from h,
          show valOp _ _ (flavOp Θ Y) ψ = 0 from h', add_zero]
      zero_mem' := by
        change valOp _ _ (flavOp Θ 0) ψ = 0
        rw [show flavOp Θ 0 = 0 by simpa using flavOp_smul (Θ := Θ) 0 0, map_zero]
        rfl
      smul_mem' := fun c X h => by
        change valOp _ _ (flavOp Θ (c • X)) ψ = 0
        rw [flavOp_smul, map_smul, LinearMap.smul_apply,
          show valOp _ _ (flavOp Θ X) ψ = 0 from h, smul_zero] }
  have hN (X) : X ∈ N ↔ valOp (wallBos k) S (flavOp Θ X) ψ = 0 := Iff.rfl
  -- the raising and the lowering operators
  have key {i j : Fin Nf} (hij : i < j) (σ : ℤˣ) : rootA i j σ ∈ N ∧ rootB i j σ ∈ N := by
    set a := valOp (wallBos k) S (flavOp Θ (rootA i j σ)) with ha
    set b := valOp (wallBos k) S (flavOp Θ (rootB i j σ)) with hb
    have e1 : a ψ - Complex.I • b ψ = 0 := by
      have h3 := h2 i j σ hij
      rwa [raiseOp_eq, map_sub, map_smul] at h3
    have hsa := isSymmetric_valOp (Z := wallBos k) (flavOp_symm hΘ (rootA_transpose i j σ))
    have hsb := isSymmetric_valOp (Z := wallBos k) (flavOp_symm hΘ (rootB_transpose i j σ))
    have e2 : a ψ + Complex.I • b ψ = 0 := by
      refine LinearMap.apply_adjoint_eq_zero (e := a - Complex.I • b) (e' := a + Complex.I • b)
        (fun v w => ?_) ?_ e1
      · have h3 : ⟪a v, w⟫_ℂ = ⟪v, a w⟫_ℂ := hsa v w
        have h4 : ⟪b v, w⟫_ℂ = ⟪v, b w⟫_ℂ := hsb v w
        simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, inner_add_left,
          inner_sub_right, inner_smul_left, inner_smul_right, Complex.conj_I, h3, h4]
        ring
      -- the commutator is a combination of the Cartan generators
      · have h3 : a (b ψ) - b (a ψ) = 0 := by
          have h4 := flavOp_commutator hΘ (rootA_transpose i j σ) (rootB i j σ)
          have h5 := (hN _).1 (N.smul_mem (-2) (N.sum_mem (t := univ) fun l _ =>
            N.smul_mem (rootWt i j σ l) ((hN _).2 (h1 l))))
          rw [ha, hb, ← valOp_mul, ← valOp_mul, ← LinearMap.sub_apply, ← map_sub, h4,
            rootA_rootB hij.ne, map_smul, LinearMap.smul_apply, h5, smul_zero]
        trans (2 * Complex.I) • (a (b ψ) - b (a ψ))
        · simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, map_add,
            map_sub, map_smul]
          module
        · rw [h3, smul_zero]
    have e3 : (2 : ℂ) • a ψ = 0 :=
      calc _ = (a ψ - Complex.I • b ψ) + (a ψ + Complex.I • b ψ) := by module
        _ = 0 := by rw [e1, e2, add_zero]
    have e4 : a ψ = 0 := (smul_eq_zero.1 e3).resolve_left two_ne_zero
    rw [e4, zero_add] at e2
    exact ⟨e4, (smul_eq_zero.1 e2).resolve_left Complex.I_ne_zero⟩
  -- the matrices `E_pq`
  have hlt {i j : Fin Nf} (hij : i < j) (s t : Fin 2) : flavE (flavIx i s) (flavIx j t) ∈ N := by
    obtain ⟨h3, h4⟩ := key hij 1
    obtain ⟨h5, h6⟩ := key hij (-1)
    have e1 : flavE (flavIx i 0) (flavIx j 0) = (1 / 2 : ℝ) • (rootA i j 1 + rootA i j (-1)) := by
      simp only [rootA, Units.val_one, Units.val_neg]
      module
    have e2 : flavE (flavIx i 1) (flavIx j 1) = (1 / 2 : ℝ) • (rootA i j (-1) - rootA i j 1) := by
      simp only [rootA, Units.val_one, Units.val_neg]
      module
    have e3 : flavE (flavIx i 1) (flavIx j 0) = (1 / 2 : ℝ) • (rootB i j 1 + rootB i j (-1)) := by
      simp only [rootB, Units.val_one, Units.val_neg]
      module
    have e4 : flavE (flavIx i 0) (flavIx j 1) = (1 / 2 : ℝ) • (rootB i j 1 - rootB i j (-1)) := by
      simp only [rootB, Units.val_one, Units.val_neg]
      module
    fin_cases s <;> fin_cases t
    · exact e1 ▸ N.smul_mem _ (N.add_mem h3 h5)
    · exact e4 ▸ N.smul_mem _ (N.sub_mem h4 h6)
    · exact e3 ▸ N.smul_mem _ (N.add_mem h4 h6)
    · exact e2 ▸ N.smul_mem _ (N.sub_mem h5 h3)
  have hE (p q : Fin (2 * Nf)) : flavE p q ∈ N := by
    obtain ⟨⟨s, i⟩, rfl⟩ := finProdFinEquiv.surjective p
    obtain ⟨⟨t, j⟩, rfl⟩ := finProdFinEquiv.surjective q
    change flavE (flavIx i s) (flavIx j t) ∈ N
    rcases lt_trichotomy i j with hij | rfl | hij
    · exact hlt hij s t
    · have h3 : flavE (flavIx i 0) (flavIx i 1) ∈ N := (hN _).2 (h1 i)
      have h4 (r : Fin (2 * Nf)) : flavE r r ∈ N := by
        rw [flavE, sub_self]
        exact N.zero_mem
      fin_cases s <;> fin_cases t
      · exact h4 _
      · exact h3
      · exact flavE_swap (flavIx i 0) (flavIx i 1) ▸ N.neg_mem h3
      · exact h4 _
    · exact flavE_swap (flavIx j t) (flavIx i s) ▸ N.neg_mem (hlt hij t s)
  have h3 : X = (1 / 2 : ℝ) • ∑ p, ∑ q, X p q • flavE p q := by
    ext p q
    have h4 : X q p = -X p q := congrFun (congrFun hX p) q
    simp [flavE, Matrix.sum_apply, Matrix.single_apply, mul_sub, sum_sub_distrib, ite_and, h4]
    ring
  rw [← hN, h3]
  exact N.smul_mem _ (N.sum_mem fun p _ => N.sum_mem fun q _ => N.smul_mem _ (hE p q))

omit [FiniteDimensional ℂ S] in
/-- **An irreducible representation with the highest weight zero is trivial**: `dim K = 1`. -/
theorem IsFlavourIrrep.finrank_eq_one (hΘ : IsCliffordRep Θ)
    {K : Submodule ℂ (States (wallBos k) S)} (h : IsFlavourIrrep Θ K 0) :
    Module.finrank ℂ K = 1 := by
  obtain ⟨⟨v, hv⟩, hv0, -⟩ := finrank_eq_one_iff'.1 h.finrank_highest
  have h0 : v ≠ 0 := fun h1 => hv0 (Subtype.ext h1)
  have h2 (X) (hX : Xᵀ = -X) : ∀ ψ ∈ ℂ ∙ v, valOp (wallBos k) S (flavOp Θ X) ψ ∈ ℂ ∙ v := by
    intro ψ hψ
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hψ
    rw [map_smul, flavOp_eq_zero_of_mem_highest hΘ hv.2 hX, smul_zero]
    exact Submodule.zero_mem _
  rcases h.irreducible (ℂ ∙ v) ((Submodule.span_singleton_le_iff_mem _ _).2 hv.1) h2 with h1 | h1
  · exact absurd (Submodule.span_singleton_eq_bot.1 h1) h0
  · rw [← h1, finrank_span_singleton h0]

end irreducible

end LeanD0D4
