import Geomlib.Algebra.DetBlockAntidiagonal
import Geomlib.Analysis.MatrixExpIntertwine
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic.Module
/-! # The state in the bulk

Context: pure mathematics (matrices, exterior algebra, signs). Nothing here concerns cryptography or
security.

Source: `papers/orientifold/orientifold.tex`, Section 3, Proposition 3.1. All D0-branes are
at one point `X ≠ 0` and at its mirror image, `E = E₁ ⊕ E₁*`. The proposition gives the sign with
which the element `n`, which exchanges `E₁` and `E₁*`, acts on the light state.

*The Fock space of one copy of the strings.*
* `create`, `annih`, `Γ`, `ωform`, `massTerm`: creation and annihilation operators for the four
  modes of the spinor representation `Σ` of `Spin(5)`, the matrices of the Clifford algebra, the
  invariant form, the mass term at the point `x ∈ ℝ⁵`. They have the relations of these objects:
  `create_anticomm`, `annih_create`, `slash_mul_self`, `slash_isHermitian`, `ωform_mul_transpose`.
* `massTerm_levels`: for `|x| = 1` the eigenvalues of the mass term are among `-2, -1, 0, 1, 2`.
* `groundState_spec`: the eigenspace for `-2` is the line of `groundState x`.

*The exchange.*
* `nString`: the element `n` of `Sp(1)`, the exponential of `(π / 2) genK`.
* `nString_mul_create`, `nString_mul_dualAnnih`: it exchanges creation and annihilation operators.
* `nString_mul_massTerm`: it maps the mass term at `x` to the mass term at `-x`.
* `string_sign`: `n ξ(x) = -ξ(-x)` for the ground states.

*The other factors.* `heavy_sign` (fields in `𝔤`, the tensor hypermultiplet, and the strings of
`O(k)`), `zeroMode_sign` (the light fermions), `det_exchange` (`det n`).

*Proposition 3.1.* `bulkSign` is the product of the signs; `bulk_Sp`: it is `1` for `Sp(k)` if and
only if `kM` is even; `bulk_O`: for `O(k)₊` always, for `O(k)₋` if and only if `4 ∣ k`; `k` is even.

*Assumed, in the definition `bulkSign`:* the state is the product of the four factors; the state `φ`
of the `SU` model with sixteen supercharges is invariant under the outer automorphism with the
natural lift ([B, Theorem 1.1]). -/

open Matrix

namespace Counts
namespace Orientifold

/-! ### The Fock space of one copy of the strings -/

/-- the Fock space `Λ(Σ)` of one copy of the strings, `Σ = ℂ⁴` the spinor representation of
`Spin(5)` -/
abbrev FockS := Finset (Fin 4) → ℂ

/-- creation operator `c†_a` -/
def create (a : Fin 4) : Matrix (Finset (Fin 4)) (Finset (Fin 4)) ℂ := fun T S =>
  if a ∉ S ∧ T = insert a S then (-1) ^ (S.filter (· < a)).card else 0

/-- annihilation operator `c_a` -/
def annih (a : Fin 4) : Matrix (Finset (Fin 4)) (Finset (Fin 4)) ℂ := (create a)ᵀ

/-- `c†_a` with integers as entries -/
private def createZ (a : Fin 4) : Matrix (Finset (Fin 4)) (Finset (Fin 4)) ℤ := fun T S =>
  if a ∉ S ∧ T = insert a S then (-1) ^ (S.filter (· < a)).card else 0

private theorem create_eq (a : Fin 4) : create a = (createZ a).map (Int.castRingHom ℂ) := by
  ext T S
  rw [create, map_apply, createZ]
  split_ifs <;> simp

private theorem annih_eq (a : Fin 4) : annih a = (createZ a)ᵀ.map (Int.castRingHom ℂ) := by
  rw [annih, create_eq]; rfl

/-- The creation operators anticommute. -/
theorem create_anticomm (a b : Fin 4) : create a * create b + create b * create a = 0 := by
  have h : ∀ a b, createZ a * createZ b + createZ b * createZ a = 0 := by decide +kernel
  rw [create_eq, create_eq, ← Matrix.map_mul, ← Matrix.map_mul, ← Matrix.map_add _ (map_add _), h]
  simp

/-- The canonical anticommutation relations. -/
theorem annih_create (a b : Fin 4) :
    annih a * create b + create b * annih a = if a = b then 1 else 0 := by
  have h : ∀ a b, (createZ a)ᵀ * createZ b + createZ b * (createZ a)ᵀ = if a = b then 1 else 0 := by
    decide +kernel
  rw [create_eq, annih_eq, ← Matrix.map_mul, ← Matrix.map_mul, ← Matrix.map_add _ (map_add _), h]
  split_ifs <;> simp

/-- the sign `(-1)^{#(b ∈ T, b < a)}` -/
def fsign (a : Fin 4) (T : Finset (Fin 4)) : ℂ := (-1) ^ (T.filter (· < a)).card

/-- the components of `c†_a ξ` -/
theorem create_mulVec (a : Fin 4) (ξ : FockS) (T : Finset (Fin 4)) :
    (create a *ᵥ ξ) T = if a ∈ T then fsign a T * ξ (T.erase a) else 0 := by
  rw [mulVec, dotProduct]
  split_ifs with h
  · rw [Finset.sum_eq_single (T.erase a)]
    · rw [create, ite_eq_left ⟨Finset.notMem_erase a T, (Finset.insert_erase h).symm⟩, fsign]
      congr 3
      ext b; simp only [Finset.mem_filter, Finset.mem_erase]; grind
    · intro S _ hS
      rw [create, ite_eq_right, zero_mul]
      rintro ⟨h1, rfl⟩
      exact hS (Finset.erase_insert h1).symm
    · simp
  · refine Finset.sum_eq_zero fun S _ => ?_
    rw [create, ite_eq_right, zero_mul]
    rintro ⟨-, rfl⟩
    exact h (Finset.mem_insert_self a S)

/-- the components of `c_a ξ` -/
theorem annih_mulVec (a : Fin 4) (ξ : FockS) (T : Finset (Fin 4)) :
    (annih a *ᵥ ξ) T = if a ∈ T then 0 else fsign a T * ξ (insert a T) := by
  rw [mulVec, dotProduct]
  split_ifs with h
  · refine Finset.sum_eq_zero fun S _ => ?_
    rw [annih, transpose_apply, create, ite_eq_right fun h1 => h1.1 h, zero_mul]
  · rw [Finset.sum_eq_single (insert a T)]
    · rw [annih, transpose_apply, create, ite_eq_left ⟨h, rfl⟩, fsign]
    · intro S _ hS
      rw [annih, transpose_apply, create, ite_eq_right fun h1 => hS h1.2, zero_mul]
    · simp

/-! ### The sixteen components -/

private theorem insert_order (T : Finset (Fin 4)) :
    insert 1 (insert 0 T) = insert 0 (insert 1 T) ∧ insert 2 (insert 0 T) = insert 0 (insert 2 T) ∧
    insert 3 (insert 0 T) = insert 0 (insert 3 T) ∧ insert 2 (insert 1 T) = insert 1 (insert 2 T) ∧
    insert 3 (insert 1 T) = insert 1 (insert 3 T) ∧
    insert 3 (insert 2 T) = insert 2 (insert 3 T) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact Finset.insert_comm _ _ _

private theorem pair_order : ({1, 0} : Finset (Fin 4)) = {0, 1} ∧
    ({2, 0} : Finset (Fin 4)) = {0, 2} ∧ ({3, 0} : Finset (Fin 4)) = {0, 3} ∧
    ({2, 1} : Finset (Fin 4)) = {1, 2} ∧ ({3, 1} : Finset (Fin 4)) = {1, 3} ∧
    ({3, 2} : Finset (Fin 4)) = {2, 3} := by decide

/-- evaluates a sum over the four modes at an explicit subset of `Fin 4` -/
local macro "fock" : tactic =>
  `(tactic| simp [Fin.sum_univ_four, fsign, Finset.filter_insert, Finset.filter_singleton,
    ← Finset.filter_ne', insert_order, pair_order])

/-- the sixteen subsets of `Fin 4` -/
theorem subset_cases (T : Finset (Fin 4)) : T = ∅ ∨ (∃ a, T = {a}) ∨ T = {0, 1} ∨ T = {0, 2} ∨
    T = {0, 3} ∨ T = {1, 2} ∨ T = {1, 3} ∨ T = {2, 3} ∨ (∃ a, T = Finset.univ.erase a) ∨
    T = {0, 1, 2, 3} := by
  revert T; decide

section
variable (G : Matrix (Fin 4) (Fin 4) ℂ) (ξ : FockS)

/-- the operator `Σ G_ab c†_a c_b` -/
def oneBody : Matrix (Finset (Fin 4)) (Finset (Fin 4)) ℂ :=
  ∑ a, ∑ b, G a b • (create a * annih b)

/-- the components of `Σ G_ab c†_a c_b ξ` -/
theorem oneBody_mulVec (T : Finset (Fin 4)) : (oneBody G *ᵥ ξ) T = ∑ a, ∑ b, G a b *
      (if a ∈ T then fsign a T * (if b ∈ T.erase a then 0 else
        fsign b (T.erase a) * ξ (insert b (T.erase a))) else 0) := by
  simp only [oneBody, Matrix.sum_mulVec, Matrix.smul_mulVec, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, ← mulVec_mulVec, create_mulVec, annih_mulVec]

/-- no particle -/
theorem oneBody_zero : (oneBody G *ᵥ ξ) ∅ = 0 := by
  rw [oneBody_mulVec]; fock

/-- one particle -/
theorem oneBody_one (a : Fin 4) : (oneBody G *ᵥ ξ) {a} = (G *ᵥ fun b => ξ {b}) a := by
  rw [oneBody_mulVec, mulVec, dotProduct]
  fin_cases a <;> fock

/-- the components with one empty place, with a sign -/
def holeVec (a : Fin 4) : ℂ := (-1) ^ (a : ℕ) * ξ (Finset.univ.erase a)

/-- the subsets with three elements -/
theorem univ_erase : (Finset.univ : Finset (Fin 4)).erase 0 = {1, 2, 3} ∧
    (Finset.univ : Finset (Fin 4)).erase 1 = {0, 2, 3} ∧
    (Finset.univ : Finset (Fin 4)).erase 2 = {0, 1, 3} ∧
    (Finset.univ : Finset (Fin 4)).erase 3 = {0, 1, 2} := by decide

/-- three particles -/
theorem oneBody_three (a : Fin 4) :
    holeVec (oneBody G *ᵥ ξ) a = G.trace * holeVec ξ a - (Gᵀ *ᵥ holeVec ξ) a := by
  obtain ⟨h0, h1, h2, h3⟩ := univ_erase
  rw [show (Gᵀ *ᵥ holeVec ξ) a = ∑ b, G b a * holeVec ξ b from rfl]
  simp only [holeVec, Matrix.trace, Fin.sum_univ_four, diag_apply]
  fin_cases a <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, h0, h1, h2, h3,
    oneBody_mulVec] <;> fock <;> ring

/-- four particles -/
theorem oneBody_four : (oneBody G *ᵥ ξ) {0, 1, 2, 3} = G.trace * ξ {0, 1, 2, 3} := by
  rw [oneBody_mulVec, Matrix.trace]; fock; ring

/-- two particles -/
theorem oneBody_two :
    (oneBody G *ᵥ ξ) {0, 1} = (G 0 0 + G 1 1) * ξ {0, 1} + G 1 2 * ξ {0, 2} + G 1 3 * ξ {0, 3} -
      G 0 2 * ξ {1, 2} - G 0 3 * ξ {1, 3} ∧
    (oneBody G *ᵥ ξ) {0, 2} = (G 0 0 + G 2 2) * ξ {0, 2} + G 2 1 * ξ {0, 1} + G 2 3 * ξ {0, 3} +
      G 0 1 * ξ {1, 2} - G 0 3 * ξ {2, 3} ∧
    (oneBody G *ᵥ ξ) {0, 3} = (G 0 0 + G 3 3) * ξ {0, 3} + G 3 1 * ξ {0, 1} + G 3 2 * ξ {0, 2} +
      G 0 1 * ξ {1, 3} + G 0 2 * ξ {2, 3} ∧
    (oneBody G *ᵥ ξ) {1, 2} = (G 1 1 + G 2 2) * ξ {1, 2} + G 1 0 * ξ {0, 2} - G 2 0 * ξ {0, 1} +
      G 2 3 * ξ {1, 3} - G 1 3 * ξ {2, 3} ∧
    (oneBody G *ᵥ ξ) {1, 3} = (G 1 1 + G 3 3) * ξ {1, 3} + G 1 0 * ξ {0, 3} - G 3 0 * ξ {0, 1} +
      G 3 2 * ξ {1, 2} + G 1 2 * ξ {2, 3} ∧
    (oneBody G *ᵥ ξ) {2, 3} = (G 2 2 + G 3 3) * ξ {2, 3} + G 2 0 * ξ {0, 3} + G 2 1 * ξ {1, 3} -
      G 3 0 * ξ {0, 2} - G 3 1 * ξ {1, 2} := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [oneBody_mulVec] <;> fock <;> ring
end

/-! ### The mass term -/

/-- five matrices of `Spin(5)` on the spinor representation -/
def Γ : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ
  | 0 => !![1,0,0,0; 0,1,0,0; 0,0,-1,0; 0,0,0,-1]
  | 1 => !![0,0,1,0; 0,0,0,1; 1,0,0,0; 0,1,0,0]
  | 2 => !![0,0,-Complex.I,0; 0,0,0,Complex.I; Complex.I,0,0,0; 0,-Complex.I,0,0]
  | 3 => !![0,0,0,-Complex.I; 0,0,-Complex.I,0; 0,Complex.I,0,0; Complex.I,0,0,0]
  | 4 => !![0,0,0,-1; 0,0,1,0; 0,1,0,0; -1,0,0,0]

/-- the invariant antisymmetric form on the spinor representation -/
def ωform : Matrix (Fin 4) (Fin 4) ℂ := !![0,1,0,0; -1,0,0,0; 0,0,0,1; 0,0,-1,0]

/-- the matrix `x·Γ` -/
noncomputable def slash (x : Fin 5 → ℝ) : Matrix (Fin 4) (Fin 4) ℂ := ∑ i, (x i : ℂ) • Γ i

/-- the entries of `x·Γ` -/
theorem slash_eq (x : Fin 5 → ℝ) : slash x =
    !![(x 0 : ℂ), 0, x 1 - Complex.I * x 2, -x 4 - Complex.I * x 3;
      0, x 0, x 4 - Complex.I * x 3, x 1 + Complex.I * x 2;
      x 1 + Complex.I * x 2, x 4 + Complex.I * x 3, -x 0, 0;
      -x 4 + Complex.I * x 3, x 1 - Complex.I * x 2, 0, -x 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [slash, Γ, Fin.sum_univ_five] <;> ring

/-- The matrices `Γ i` generate the Clifford algebra: `(x·Γ)² = |x|²`. -/
theorem slash_mul_self (x : Fin 5 → ℝ) : slash x * slash x = ((∑ i, x i ^ 2 : ℝ) : ℂ) • 1 := by
  rw [slash_eq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_five] <;> ring_nf <;>
    simp [Complex.I_sq] <;> ring

/-- The matrices `Γ i` are Hermitian. -/
theorem slash_isHermitian (x : Fin 5 → ℝ) : (slash x).IsHermitian := by
  rw [Matrix.IsHermitian, slash_eq]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [conjTranspose_apply] <;> ring

/-- The matrices `Γ i` have trace zero. -/
theorem trace_slash (x : Fin 5 → ℝ) : (slash x).trace = 0 := by
  rw [slash_eq]; simp [Matrix.trace, Fin.sum_univ_four]

/-- The form `ω` is invariant under `Spin(5)`. -/
theorem ωform_mul_transpose (x : Fin 5 → ℝ) : ωform * (slash x)ᵀ = slash x * ωform := by
  rw [slash_eq, ωform]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four] <;> ring

/-- the fermion mass term of a string at the point `x ∈ ℝ⁵` -/
noncomputable def massTerm (x : Fin 5 → ℝ) : Matrix (Finset (Fin 4)) (Finset (Fin 4)) ℂ :=
  ∑ a, ∑ b, slash x a b • (create a * annih b)

/-- The components of an eigenvector of the mass term. -/
theorem eigenvector_components {x : Fin 5 → ℝ} (hx : ∑ i, x i ^ 2 = 1) {ξ : FockS} {μ : ℂ}
    (h : massTerm x *ᵥ ξ = μ • ξ) (h0 : μ ≠ 0) (h1 : μ ^ 2 ≠ 1) :
    ξ ∅ = 0 ∧ (∀ a, ξ {a} = 0) ∧ (∀ a, ξ (Finset.univ.erase a) = 0) ∧ ξ {0, 1, 2, 3} = 0 ∧
    μ * (ξ {0, 1} - ξ {2, 3}) = 2 * x 0 * (ξ {0, 1} + ξ {2, 3}) ∧
    μ * ξ {0, 2} = (x 4 + Complex.I * x 3) * (ξ {0, 1} + ξ {2, 3}) ∧
    μ * ξ {0, 3} = (x 1 - Complex.I * x 2) * (ξ {0, 1} + ξ {2, 3}) ∧
    μ * ξ {1, 2} = -(x 1 + Complex.I * x 2) * (ξ {0, 1} + ξ {2, 3}) ∧
    μ * ξ {1, 3} = (x 4 - Complex.I * x 3) * (ξ {0, 1} + ξ {2, 3}) ∧
    (μ ^ 2 - 4) * (ξ {0, 1} + ξ {2, 3}) = 0 := by
  have hT : ∀ T, (oneBody (slash x) *ᵥ ξ) T = μ * ξ T := fun T => congrFun h T
  have hS : slash x * slash x = 1 := by rw [slash_mul_self, hx]; simp
  -- `x·Γ` has only the eigenvalues `1` and `-1`
  have hsq : ∀ (M : Matrix (Fin 4) (Fin 4) ℂ) (u : Fin 4 → ℂ) (r : ℂ), M * M = 1 →
      M *ᵥ u = r • u → r ^ 2 ≠ 1 → u = 0 := fun M u r hM hu hr => by
    have h2 : (M * M) *ᵥ u = r ^ 2 • u := by
      rw [← mulVec_mulVec, hu, mulVec_smul, hu, smul_smul, sq]
    rw [hM, one_mulVec] at h2
    have h3 : (r ^ 2 - 1) • u = 0 := by rw [sub_smul, one_smul, ← h2, sub_self]
    exact (smul_eq_zero.1 h3).resolve_left (sub_ne_zero.2 hr)
  have e1 : (fun b => ξ {b}) = 0 := hsq _ _ μ hS (by
    ext a; rw [← oneBody_one, hT]; rfl) h1
  have e3 : holeVec ξ = 0 := hsq (slash x)ᵀ _ (-μ) (by rw [← transpose_mul, hS, transpose_one]) (by
    ext a
    have h2 := oneBody_three (slash x) ξ a
    rw [trace_slash, zero_mul, zero_sub] at h2
    rw [← neg_eq_iff_eq_neg.2 h2, holeVec, hT, Pi.smul_apply, holeVec, smul_eq_mul]; ring)
    (by rwa [neg_sq])
  have e4 := hT {0, 1, 2, 3}
  rw [oneBody_four, trace_slash, zero_mul] at e4
  have e0 := hT ∅
  rw [oneBody_zero] at e0
  obtain ⟨p01, p02, p03, p12, p13, p23⟩ := oneBody_two (slash x) ξ
  rw [hT, slash_eq] at p01 p02 p03 p12 p13 p23
  simp at p01 p02 p03 p12 p13 p23
  have hx' : (x 0 : ℂ) ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 + x 4 ^ 2 = 1 := by
    rw [Fin.sum_univ_five] at hx; exact_mod_cast hx
  refine ⟨(mul_eq_zero.1 e0.symm).resolve_left h0, fun a => congrFun e1 a, fun a => ?_,
    (mul_eq_zero.1 e4.symm).resolve_left h0, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := congrFun e3 a
    rw [holeVec] at this
    exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ (by norm_num))
  · linear_combination p01 - p23
  · linear_combination p02
  · linear_combination p03
  · linear_combination p12
  · linear_combination p13
  · linear_combination μ * (p01 + p23) + 2 * x 0 * (p01 - p23) +
      2 * (x 4 - Complex.I * x 3) * p02 + 2 * (x 1 + Complex.I * x 2) * p03 -
      2 * (x 1 - Complex.I * x 2) * p12 + 2 * (x 4 + Complex.I * x 3) * p13 +
      4 * (ξ {0, 1} + ξ {2, 3}) * hx' -
      4 * (ξ {0, 1} + ξ {2, 3}) * ((x 2 : ℂ) ^ 2 + (x 3 : ℂ) ^ 2) * Complex.I_sq

/-- Two vectors with the same sixteen components are equal. -/
theorem ext_components {ξ ξ' : FockS} (h0 : ξ ∅ = ξ' ∅) (h1 : ∀ a, ξ {a} = ξ' {a})
    (h01 : ξ {0, 1} = ξ' {0, 1}) (h02 : ξ {0, 2} = ξ' {0, 2}) (h03 : ξ {0, 3} = ξ' {0, 3})
    (h12 : ξ {1, 2} = ξ' {1, 2}) (h13 : ξ {1, 3} = ξ' {1, 3}) (h23 : ξ {2, 3} = ξ' {2, 3})
    (h3 : ∀ a, ξ (Finset.univ.erase a) = ξ' (Finset.univ.erase a))
    (h4 : ξ {0, 1, 2, 3} = ξ' {0, 1, 2, 3}) : ξ = ξ' := by
  ext T
  obtain rfl | ⟨a, rfl⟩ | rfl | rfl | rfl | rfl | rfl | rfl | ⟨a, rfl⟩ | rfl := subset_cases T
  exacts [h0, h1 a, h01, h02, h03, h12, h13, h23, h3 a, h4]

/-- The levels of the mass term: for `|x| = 1` its eigenvalues are among `-2, -1, 0, 1, 2`. -/
theorem massTerm_levels {x : Fin 5 → ℝ} (hx : ∑ i, x i ^ 2 = 1) {ξ : FockS} {μ : ℂ}
    (h : massTerm x *ᵥ ξ = μ • ξ) (hξ : ξ ≠ 0) :
    μ = -2 ∨ μ = -1 ∨ μ = 0 ∨ μ = 1 ∨ μ = 2 := by
  by_contra! hμ
  obtain ⟨m2, m1, m0, p1, p2⟩ := hμ
  obtain ⟨e0, e1, e3, e4, d, e02, e03, e12, e13, e⟩ := eigenvector_components hx h m0 fun h1 =>
    (sq_eq_one_iff.1 h1).elim p1 m1
  have hs : ξ {0, 1} + ξ {2, 3} = 0 := (mul_eq_zero.1 e).resolve_left fun h1 => by
    have h2 : (μ - 2) * (μ + 2) = 0 := by linear_combination h1
    rcases mul_eq_zero.1 h2 with h3 | h3
    · exact p2 (sub_eq_zero.1 h3)
    · exact m2 (eq_neg_of_add_eq_zero_left h3)
  rw [hs, mul_zero] at d e02 e03 e12 e13
  have hd := sub_eq_zero.1 ((mul_eq_zero.1 d).resolve_left m0)
  have h23 : ξ {2, 3} = 0 := by
    rw [hd, ← two_mul] at hs; exact (mul_eq_zero.1 hs).resolve_left two_ne_zero
  exact hξ (ext_components e0 e1 (hd.trans h23) ((mul_eq_zero.1 e02).resolve_left m0)
    ((mul_eq_zero.1 e03).resolve_left m0) ((mul_eq_zero.1 e12).resolve_left m0)
    ((mul_eq_zero.1 e13).resolve_left m0) h23 e3 e4)

/-! ### The ground state -/

/-- a vector with an even number of particles, from its components -/
def evenVec (m₀ m₀₁ m₀₂ m₀₃ m₁₂ m₁₃ m₂₃ m₄ : ℂ) : FockS := fun T =>
  if T = ∅ then m₀ else if T = {0, 1} then m₀₁ else if T = {0, 2} then m₀₂ else
  if T = {0, 3} then m₀₃ else if T = {1, 2} then m₁₂ else if T = {1, 3} then m₁₃ else
  if T = {2, 3} then m₂₃ else if T = {0, 1, 2, 3} then m₄ else 0

/-- the ground state at `x`, `|x| = 1`: the two filled levels, that is, the element `(1 - x·Γ) ω` of
`Λ²Σ` -/
noncomputable def groundState (x : Fin 5 → ℝ) : FockS :=
  (∑ a, ∑ b, ((1 - slash x) * ωform) a b • (create a * create b)) *ᵥ Pi.single ∅ 1

/-- the components of `evenVec` -/
theorem evenVec_apply (m₀ m₀₁ m₀₂ m₀₃ m₁₂ m₁₃ m₂₃ m₄ : ℂ) :
    let ξ := evenVec m₀ m₀₁ m₀₂ m₀₃ m₁₂ m₁₃ m₂₃ m₄
    ξ ∅ = m₀ ∧ (∀ a, ξ {a} = 0) ∧ ξ {0, 1} = m₀₁ ∧ ξ {0, 2} = m₀₂ ∧ ξ {0, 3} = m₀₃ ∧
      ξ {1, 2} = m₁₂ ∧ ξ {1, 3} = m₁₃ ∧ ξ {2, 3} = m₂₃ ∧ (∀ a, ξ (Finset.univ.erase a) = 0) ∧
      ξ {0, 1, 2, 3} = m₄ := by
  refine ⟨rfl, fun a => ?_, rfl, rfl, rfl, rfl, rfl, rfl, fun a => ?_, rfl⟩ <;>
    fin_cases a <;> rfl

/-- the entries of the antisymmetric matrix `(1 - x·Γ) ω` -/
theorem filled_eq (x : Fin 5 → ℝ) : (1 - slash x) * ωform =
    !![(0 : ℂ), 1 - x 0, -(x 4 + Complex.I * x 3), -(x 1 - Complex.I * x 2);
      -(1 - x 0), 0, x 1 + Complex.I * x 2, -(x 4 - Complex.I * x 3);
      x 4 + Complex.I * x 3, -(x 1 + Complex.I * x 2), 0, 1 + x 0;
      x 1 - Complex.I * x 2, x 4 - Complex.I * x 3, -(1 + x 0), 0] := by
  rw [slash_eq, ωform]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four] <;> ring

/-- the components of the ground state -/
theorem groundState_eq (x : Fin 5 → ℝ) : groundState x =
    evenVec 0 (2 * (1 - x 0)) (-2 * (x 4 + Complex.I * x 3)) (-2 * (x 1 - Complex.I * x 2))
      (2 * (x 1 + Complex.I * x 2)) (-2 * (x 4 - Complex.I * x 3)) (2 * (1 + x 0)) 0 := by
  have hT : ∀ T, groundState x T = ∑ a, ∑ b, ((1 - slash x) * ωform) a b *
      (if a ∈ T then fsign a T * (if b ∈ T.erase a then fsign b (T.erase a) *
        (Pi.single ∅ 1 : FockS) ((T.erase a).erase b) else 0) else 0) := fun T => by
    simp only [groundState, Matrix.sum_mulVec, Matrix.smul_mulVec, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, ← mulVec_mulVec, create_mulVec]
  obtain ⟨e0, e1, e01, e02, e03, e12, e13, e23, e3, e4⟩ := evenVec_apply 0 (2 * (1 - x 0 : ℂ))
    (-2 * (x 4 + Complex.I * x 3)) (-2 * (x 1 - Complex.I * x 2)) (2 * (x 1 + Complex.I * x 2))
    (-2 * (x 4 - Complex.I * x 3)) (2 * (1 + x 0)) 0
  obtain ⟨h0, h1, h2, h3⟩ := univ_erase
  refine ext_components ?_ (fun a => ?_) ?_ ?_ ?_ ?_ ?_ ?_ (fun a => ?_) ?_
  · rw [e0, hT]; fock
  · rw [e1, hT]; fin_cases a <;> fock
  · rw [e01, hT]; fock; simp [filled_eq]; ring
  · rw [e02, hT]; fock; simp [filled_eq]; ring
  · rw [e03, hT]; fock; simp [filled_eq]; ring
  · rw [e12, hT]; fock; simp [filled_eq]; ring
  · rw [e13, hT]; fock; simp [filled_eq]; ring
  · rw [e23, hT]; fock; simp [filled_eq]; ring
  · rw [e3, hT]; fin_cases a <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, h0, h1, h2,
      h3] <;> fock
  · rw [e4, hT]; fock

/-- `groundState x` has the energy `-2`. -/
theorem massTerm_groundState {x : Fin 5 → ℝ} (hx : ∑ i, x i ^ 2 = 1) :
    massTerm x *ᵥ groundState x = (-2 : ℂ) • groundState x := by
  have hx' : (x 0 : ℂ) ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 + x 4 ^ 2 = 1 := by
    rw [Fin.sum_univ_five] at hx; exact_mod_cast hx
  obtain ⟨e0, e1, e01, e02, e03, e12, e13, e23, e3, e4⟩ := evenVec_apply 0 (2 * (1 - x 0 : ℂ))
    (-2 * (x 4 + Complex.I * x 3)) (-2 * (x 1 - Complex.I * x 2)) (2 * (x 1 + Complex.I * x 2))
    (-2 * (x 4 - Complex.I * x 3)) (2 * (1 + x 0)) 0
  rw [← groundState_eq] at e0 e1 e01 e02 e03 e12 e13 e23 e3 e4
  change oneBody (slash x) *ᵥ _ = _
  obtain ⟨p01, p02, p03, p12, p13, p23⟩ := oneBody_two (slash x) (groundState x)
  have p0 := oneBody_zero (slash x) (groundState x)
  have p1 := oneBody_one (slash x) (groundState x)
  have p3 := oneBody_three (slash x) (groundState x)
  have p4 := oneBody_four (slash x) (groundState x)
  rw [show (fun b => groundState x {b}) = 0 from funext e1, mulVec_zero] at p1
  rw [show holeVec (groundState x) = 0 by ext b; rw [holeVec, e3, mul_zero]; rfl, mulVec_zero] at p3
  rw [e4, mul_zero] at p4
  generalize oneBody (slash x) *ᵥ groundState x = η at *
  simp only [e01, e02, e03, e12, e13, e23, slash_eq] at p01 p02 p03 p12 p13 p23
  simp at p01 p02 p03 p12 p13 p23
  refine ext_components ?_ (fun a => ?_) ?_ ?_ ?_ ?_ ?_ ?_ (fun a => ?_) ?_ <;>
    rw [Pi.smul_apply, smul_eq_mul]
  · rw [p0, e0, mul_zero]
  · rw [p1, e1, mul_zero, Pi.zero_apply]
  · rw [p01, e01]
    linear_combination (-4 : ℂ) * hx' + 4 * ((x 2 : ℂ) ^ 2 + (x 3 : ℂ) ^ 2) * Complex.I_sq
  · rw [p02, e02]; ring
  · rw [p03, e03]; ring
  · rw [p12, e12]; ring
  · rw [p13, e13]; ring
  · rw [p23, e23]
    linear_combination (-4 : ℂ) * hx' + 4 * ((x 2 : ℂ) ^ 2 + (x 3 : ℂ) ^ 2) * Complex.I_sq
  · have h1 := p3 a
    rw [holeVec, Pi.zero_apply, mul_zero, sub_zero] at h1
    rw [e3, mul_zero]
    exact (mul_eq_zero.1 h1).resolve_left (pow_ne_zero _ (by norm_num))
  · rw [p4, e4, mul_zero]

/-- For `|x| = 1` the lowest level of the mass term is simple, and `groundState x` spans it. -/
theorem groundState_spec {x : Fin 5 → ℝ} (hx : ∑ i, x i ^ 2 = 1) :
    LinearMap.ker (Matrix.toLin' (massTerm x + (2 : ℂ) • 1)) = Submodule.span ℂ {groundState x} ∧
      groundState x ≠ 0 := by
  obtain ⟨e0, e1, e01, e02, e03, e12, e13, e23, e3, e4⟩ := evenVec_apply 0 (2 * (1 - x 0 : ℂ))
    (-2 * (x 4 + Complex.I * x 3)) (-2 * (x 1 - Complex.I * x 2)) (2 * (x 1 + Complex.I * x 2))
    (-2 * (x 4 - Complex.I * x 3)) (2 * (1 + x 0)) 0
  rw [← groundState_eq] at e0 e1 e01 e02 e03 e12 e13 e23 e3 e4
  have hker : ∀ ξ : FockS, ξ ∈ LinearMap.ker (Matrix.toLin' (massTerm x + (2 : ℂ) • 1)) ↔
      massTerm x *ᵥ ξ = (-2 : ℂ) • ξ := fun ξ => by
    rw [LinearMap.mem_ker]
    change (_ + _) *ᵥ ξ = 0 ↔ _
    rw [add_mulVec, smul_mulVec, one_mulVec, neg_smul,
      add_eq_zero_iff_eq_neg]
  refine ⟨le_antisymm (fun ξ hξ => ?_) ?_, fun h => ?_⟩
  · obtain ⟨z0, z1, z3, z4, d, z02, z03, z12, z13, -⟩ :=
      eigenvector_components hx ((hker ξ).1 hξ) (by norm_num) (by norm_num)
    refine Submodule.mem_span_singleton.2 ⟨(ξ {0, 1} + ξ {2, 3}) / 4, ext_components ?_
      (fun a => ?_) ?_ ?_ ?_ ?_ ?_ ?_ (fun a => ?_) ?_⟩ <;> rw [Pi.smul_apply, smul_eq_mul]
    · rw [e0, z0, mul_zero]
    · rw [e1, z1, mul_zero]
    · rw [e01]; linear_combination (1 / 4 : ℂ) * d
    · rw [e02]; linear_combination (1 / 2 : ℂ) * z02
    · rw [e03]; linear_combination (1 / 2 : ℂ) * z03
    · rw [e12]; linear_combination (1 / 2 : ℂ) * z12
    · rw [e13]; linear_combination (1 / 2 : ℂ) * z13
    · rw [e23]; linear_combination (-1 / 4 : ℂ) * d
    · rw [e3, z3, mul_zero]
    · rw [e4, z4, mul_zero]
  · rw [Submodule.span_singleton_le_iff_mem, hker]; exact massTerm_groundState hx
  · rw [h] at e01 e23
    have h1 : (0 : ℂ) = 4 := by
      linear_combination (norm := (simp only [Pi.zero_apply]; ring)) e01 + e23
    norm_num at h1

/-! ### The element that exchanges the two groups of D0-branes -/

/-- the generator of the rotation in `Sp(1)` by which `n` is reached -/
noncomputable def genK : Matrix (Finset (Fin 4)) (Finset (Fin 4)) ℂ :=
  ∑ a, ∑ b, (ωform a b / 2) • (create a * create b + annih a * annih b)

/-- the element of `Sp(1)` that exchanges `E₁` and `E₁*` -/
noncomputable def nString : Matrix (Finset (Fin 4)) (Finset (Fin 4)) ℂ :=
  NormedSpace.exp (((Real.pi / 2 : ℝ) : ℂ) • genK)

/-- `genK` with integers as entries -/
private def genKZ : Matrix (Finset (Fin 4)) (Finset (Fin 4)) ℤ :=
  createZ 0 * createZ 1 + createZ 2 * createZ 3 + (createZ 0)ᵀ * (createZ 1)ᵀ +
    (createZ 2)ᵀ * (createZ 3)ᵀ

/-- The annihilation operators anticommute. -/
theorem annih_anticomm (a b : Fin 4) : annih a * annih b + annih b * annih a = 0 := by
  have h := congrArg transpose (create_anticomm b a)
  rwa [transpose_add, transpose_mul, transpose_mul, transpose_zero] at h

/-- `genK` without the factors `1 / 2` -/
theorem genK_eq : genK = create 0 * create 1 + create 2 * create 3 + annih 0 * annih 1 +
    annih 2 * annih 3 := by
  have c1 := eq_neg_of_add_eq_zero_left (create_anticomm 1 0)
  have c2 := eq_neg_of_add_eq_zero_left (create_anticomm 3 2)
  have c3 := eq_neg_of_add_eq_zero_left (annih_anticomm 1 0)
  have c4 := eq_neg_of_add_eq_zero_left (annih_anticomm 3 2)
  simp only [genK, Fin.sum_univ_four, ωform]
  simp [c1, c2, c3, c4]
  module

/-- `d_a = Σ_b ω_ab c_b`, which transforms under `Spin(5)` like `c†_a` -/
def dualAnnih (a : Fin 4) : Matrix (Finset (Fin 4)) (Finset (Fin 4)) ℂ := ∑ b, ωform a b • annih b

/-- the four operators `d_a` -/
theorem dualAnnih_eq : dualAnnih 0 = annih 1 ∧ dualAnnih 1 = -annih 0 ∧
    dualAnnih 2 = annih 3 ∧ dualAnnih 3 = -annih 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [dualAnnih, Fin.sum_univ_four, ωform]

private theorem genK_eq_map : genK = genKZ.map (Int.castRingHom ℂ) := by
  simp only [genK_eq, create_eq, annih_eq, genKZ, Matrix.map_mul, Matrix.map_add _ (map_add _)]

/-- `[K, c†_a] = -d_a` -/
theorem genK_create (a : Fin 4) : genK * create a - create a * genK = -dualAnnih a := by
  have h : ∀ a, genKZ * createZ a - createZ a * genKZ =
      -(![(createZ 1)ᵀ, -(createZ 0)ᵀ, (createZ 3)ᵀ, -(createZ 2)ᵀ] a) := by decide +kernel
  obtain ⟨d0, d1, d2, d3⟩ := dualAnnih_eq
  rw [genK_eq_map, create_eq, ← Matrix.map_mul, ← Matrix.map_mul, ← Matrix.map_sub _ (map_sub _), h]
  ext T S
  fin_cases a <;> simp [d0, d1, d2, d3, annih_eq]

/-- `[K, d_a] = c†_a` -/
theorem genK_dualAnnih (a : Fin 4) : genK * dualAnnih a - dualAnnih a * genK = create a := by
  have h : ∀ a, genKZ * (createZ a)ᵀ - (createZ a)ᵀ * genKZ =
      ![-createZ 1, createZ 0, -createZ 3, createZ 2] a := by decide +kernel
  have h' : ∀ a, genK * annih a - annih a * genK =
      ![-create 1, create 0, -create 3, create 2] a := fun a => by
    rw [genK_eq_map, annih_eq, ← Matrix.map_mul, ← Matrix.map_mul, ← Matrix.map_sub _ (map_sub _),
      h]
    ext T S
    fin_cases a <;> simp [create_eq]
  have h0 := h' 0
  have h1 := h' 1
  have h2 := h' 2
  have h3 := h' 3
  obtain ⟨d0, d1, d2, d3⟩ := dualAnnih_eq
  fin_cases a
  · simpa [d0] using h1
  · simp only [Fin.mk_one, d1, Matrix.mul_neg, Matrix.neg_mul, ← neg_sub', h0]; simp
  · simpa [d2] using h3
  · simp only [Fin.reduceFinMk, d3, Matrix.mul_neg, Matrix.neg_mul, ← neg_sub', h2]; simp

private theorem nString_mul_aux (a : Fin 4) {s : ℂ} (hs : s * s = -1)
    (he : Complex.exp (Real.pi / 2 * s) = s) :
    nString * (create a + s • dualAnnih a) = s • ((create a + s • dualAnnih a) * nString) := by
  have h : (((Real.pi / 2 : ℝ) : ℂ) • genK) * (create a + s • dualAnnih a) -
      (create a + s • dualAnnih a) * (((Real.pi / 2 : ℝ) : ℂ) • genK) =
      (Real.pi / 2 * s : ℂ) • (create a + s • dualAnnih a) := by
    have h1 : genK * (create a + s • dualAnnih a) - (create a + s • dualAnnih a) * genK =
        s • (create a + s • dualAnnih a) := by
      rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, add_sub_add_comm,
        genK_create, ← smul_sub, genK_dualAnnih, smul_add, smul_smul, hs]
      module
    rw [Matrix.smul_mul, Matrix.mul_smul, ← smul_sub, h1, smul_smul]
    push_cast; rfl
  have h2 := Matrix.exp_mul_of_commutator_eq_smul h
  rwa [← Complex.exp_eq_exp_ℂ, he] at h2

private theorem exp_I : Complex.exp (Real.pi / 2 * Complex.I) = Complex.I :=
  Complex.exp_pi_div_two_mul_I

private theorem exp_neg_I : Complex.exp (Real.pi / 2 * -Complex.I) = -Complex.I := by
  rw [mul_neg, Complex.exp_neg, exp_I, Complex.inv_I]

/-- `n` exchanges creation and annihilation operators, `n c†_a n⁻¹ = -d_a = -Σ_b ω_ab c_b`. -/
theorem nString_mul_create (a : Fin 4) : nString * create a = -dualAnnih a * nString := by
  have h1 := nString_mul_aux a Complex.I_mul_I exp_I
  have h2 := nString_mul_aux a (s := -Complex.I) (by rw [neg_mul_neg, Complex.I_mul_I]) exp_neg_I
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, smul_add,
    smul_smul, Complex.I_mul_I, neg_mul_neg] at h1 h2
  rw [Matrix.neg_mul]
  linear_combination (norm := module) (1 / 2 : ℂ) • h1 + (1 / 2 : ℂ) • h2

/-- `n d_a n⁻¹ = c†_a` -/
theorem nString_mul_dualAnnih (a : Fin 4) : nString * dualAnnih a = create a * nString := by
  have h1 := nString_mul_aux a Complex.I_mul_I exp_I
  rw [Matrix.mul_add, nString_mul_create] at h1
  simp only [Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, smul_add,
    smul_smul, Complex.I_mul_I, Matrix.neg_mul] at h1
  have h2 : Complex.I • (nString * dualAnnih a) = Complex.I • (create a * nString) := by
    linear_combination (norm := module) h1
  exact smul_right_injective _ Complex.I_ne_zero h2

private theorem nString_mul_annih (b : Fin 4) :
    nString * annih b = ![-create 1, create 0, -create 3, create 2] b * nString := by
  obtain ⟨d0, d1, d2, d3⟩ := dualAnnih_eq
  have e0 := nString_mul_dualAnnih 0
  have e1 := nString_mul_dualAnnih 1
  have e2 := nString_mul_dualAnnih 2
  have e3 := nString_mul_dualAnnih 3
  rw [d0] at e0; rw [d1, Matrix.mul_neg] at e1; rw [d2] at e2; rw [d3, Matrix.mul_neg] at e3
  fin_cases b
  · simpa using neg_eq_iff_eq_neg.1 e1
  · exact e0
  · simpa using neg_eq_iff_eq_neg.1 e3
  · exact e2

private theorem gamma_exchange (i : Fin 5) :
    ∑ a, ∑ b, Γ i a b • (-dualAnnih a * ![-create 1, create 0, -create 3, create 2] b) =
      -∑ a, ∑ b, Γ i a b • (create a * annih b) := by
  have hac : ∀ a b, annih a * create b = (if a = b then 1 else 0) - create b * annih a :=
    fun a b => eq_sub_of_add_eq (annih_create a b)
  obtain ⟨d0, d1, d2, d3⟩ := dualAnnih_eq
  simp only [Fin.sum_univ_four, d0, d1, d2, d3]
  fin_cases i
  · simp [Γ, hac]; abel
  · simp [Γ, hac]; abel
  · simp [Γ, hac, smul_sub]; abel
  · simp [Γ, hac, smul_sub]; abel
  · simp [Γ, hac]; abel

private theorem sum_slash (x : Fin 5 → ℝ)
    (F : Fin 4 → Fin 4 → Matrix (Finset (Fin 4)) (Finset (Fin 4)) ℂ) :
    ∑ a, ∑ b, slash x a b • F a b = ∑ i, (x i : ℂ) • ∑ a, ∑ b, Γ i a b • F a b := by
  have h : ∀ a b, slash x a b • F a b = ∑ i, (x i : ℂ) • Γ i a b • F a b := fun a b => by
    rw [slash, Matrix.sum_apply, Finset.sum_smul]
    exact Finset.sum_congr rfl fun i _ => by rw [Matrix.smul_apply, smul_assoc]
  simp only [h, Finset.smul_sum]
  rw [Finset.sum_comm_cycle, Finset.sum_comm_cycle]

private theorem massTerm_eq (x : Fin 5 → ℝ) :
    massTerm x = ∑ a, ∑ b, slash x a b • (create a * annih b) := rfl

/-- `n` maps the string at `x` to the string at `-x`. -/
theorem nString_mul_massTerm (x : Fin 5 → ℝ) :
    nString * massTerm x = massTerm (-x) * nString := by
  have h1 : nString * massTerm x = (∑ a, ∑ b, slash x a b •
      (-dualAnnih a * ![-create 1, create 0, -create 3, create 2] b)) * nString := by
    simp only [massTerm_eq, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [← Matrix.mul_assoc, nString_mul_create, Matrix.mul_assoc, nString_mul_annih,
      ← Matrix.mul_assoc]
  have h2 : ∑ a, ∑ b, slash x a b • (-dualAnnih a * ![-create 1, create 0, -create 3, create 2] b) =
      massTerm (-x) := by
    rw [massTerm_eq, sum_slash, sum_slash]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [gamma_exchange, Pi.neg_apply, smul_neg, Complex.ofReal_neg, neg_smul]
  rw [h1, h2]

/-! ### The sign of the strings -/

/-- `K` on the vectors with an even number of particles -/
theorem genK_evenVec (m₀ m₀₁ m₀₂ m₀₃ m₁₂ m₁₃ m₂₃ m₄ : ℂ) :
    genK *ᵥ evenVec m₀ m₀₁ m₀₂ m₀₃ m₁₂ m₁₃ m₂₃ m₄ =
      evenVec (-(m₀₁ + m₂₃)) (m₀ - m₄) 0 0 0 0 (m₀ - m₄) (m₀₁ + m₂₃) := by
  obtain ⟨e0, e1, e01, e02, e03, e12, e13, e23, e3, e4⟩ :=
    evenVec_apply m₀ m₀₁ m₀₂ m₀₃ m₁₂ m₁₃ m₂₃ m₄
  obtain ⟨p0, p1, p01, p02, p03, p12, p13, p23, p3, p4⟩ :=
    evenVec_apply (-(m₀₁ + m₂₃)) (m₀ - m₄) 0 0 0 0 (m₀ - m₄) (m₀₁ + m₂₃)
  obtain ⟨h0, h1, h2, h3⟩ := univ_erase
  generalize evenVec m₀ m₀₁ m₀₂ m₀₃ m₁₂ m₁₃ m₂₃ m₄ = ξ at *
  have hT : ∀ T, (genK *ᵥ ξ) T =
      (if 0 ∈ T then fsign 0 T * if 1 ∈ T.erase 0 then
        fsign 1 (T.erase 0) * ξ ((T.erase 0).erase 1) else 0 else 0) +
      (if 2 ∈ T then fsign 2 T * if 3 ∈ T.erase 2 then
        fsign 3 (T.erase 2) * ξ ((T.erase 2).erase 3) else 0 else 0) +
      (if 0 ∈ T then 0 else fsign 0 T * if 1 ∈ insert 0 T then 0 else
        fsign 1 (insert 0 T) * ξ (insert 1 (insert 0 T))) +
      if 2 ∈ T then 0 else fsign 2 T * if 3 ∈ insert 2 T then 0 else
        fsign 3 (insert 2 T) * ξ (insert 3 (insert 2 T)) := fun T => by
    rw [genK_eq]
    simp only [add_mulVec, ← mulVec_mulVec, Pi.add_apply, create_mulVec, annih_mulVec]
  have t0 := e3 0
  have t1 := e3 1
  have t2 := e3 2
  have t3 := e3 3
  rw [h0] at t0; rw [h1] at t1; rw [h2] at t2; rw [h3] at t3
  refine ext_components ?_ (fun a => ?_) ?_ ?_ ?_ ?_ ?_ ?_ (fun a => ?_) ?_
  · rw [p0, hT, ← e01, ← e23]; fock; ring
  · rw [p1, hT]; fin_cases a <;> fock <;> assumption
  · rw [p01, hT, ← e0, ← e4]; fock; ring
  · rw [p02, hT]; fock
  · rw [p03, hT]; fock
  · rw [p12, hT]; fock
  · rw [p13, hT]; fock
  · rw [p23, hT, ← e0, ← e4]; fock; ring
  · rw [p3, hT]; fin_cases a <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, h0, h1, h2,
      h3] <;> fock <;> exact e1 _
  · rw [p4, hT, ← e01, ← e23]; fock; ring

/-- `evenVec` is linear in the components. -/
theorem smul_evenVec (c m₀ m₀₁ m₀₂ m₀₃ m₁₂ m₁₃ m₂₃ m₄ : ℂ) :
    c • evenVec m₀ m₀₁ m₀₂ m₀₃ m₁₂ m₁₃ m₂₃ m₄ =
      evenVec (c * m₀) (c * m₀₁) (c * m₀₂) (c * m₀₃) (c * m₁₂) (c * m₁₃) (c * m₂₃) (c * m₄) := by
  ext T
  simp only [evenVec, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> simp

/-- `evenVec` is linear in the components. -/
theorem add_evenVec (m₀ m₀₁ m₀₂ m₀₃ m₁₂ m₁₃ m₂₃ m₄ p₀ p₀₁ p₀₂ p₀₃ p₁₂ p₁₃ p₂₃ p₄ : ℂ) :
    evenVec m₀ m₀₁ m₀₂ m₀₃ m₁₂ m₁₃ m₂₃ m₄ + evenVec p₀ p₀₁ p₀₂ p₀₃ p₁₂ p₁₃ p₂₃ p₄ =
      evenVec (m₀ + p₀) (m₀₁ + p₀₁) (m₀₂ + p₀₂) (m₀₃ + p₀₃) (m₁₂ + p₁₂) (m₁₃ + p₁₃) (m₂₃ + p₂₃)
        (m₄ + p₄) := by
  ext T
  simp only [evenVec, Pi.add_apply]
  split_ifs <;> simp

/-- `n` on an eigenvector of `K` -/
theorem nString_mulVec {ξ : FockS} {s : ℂ} (h : genK *ᵥ ξ = s • ξ) :
    nString *ᵥ ξ = Complex.exp (Real.pi / 2 * s) • ξ := by
  rw [nString, Complex.exp_eq_exp_ℂ]
  refine Matrix.exp_mulVec_of_mulVec_eq_smul ?_
  rw [smul_mulVec, h, smul_smul]
  push_cast; rfl

/-- Under `Sp(1) × Spin(5)` the ground state is the sum of a vector of weight 0 of the
representation `(3, 1)`, on which `n` is `-1`, and of the vector `x` of `(1, 5)`, on which `n` is
`1`. So each copy of the strings of `Sp(k)` gives a factor `-1`. -/
theorem string_sign (x : Fin 5 → ℝ) : nString *ᵥ groundState x = -groundState (-x) := by
  have h0 : ∀ m₀₁ m₀₂ m₀₃ m₁₂ m₁₃ : ℂ, nString *ᵥ evenVec 0 m₀₁ m₀₂ m₀₃ m₁₂ m₁₃ (-m₀₁) 0 =
      evenVec 0 m₀₁ m₀₂ m₀₃ m₁₂ m₁₃ (-m₀₁) 0 := fun _ _ _ _ _ => by
    rw [nString_mulVec (s := 0), mul_zero, Complex.exp_zero, one_smul]
    rw [genK_evenVec, smul_evenVec]; simp
  have h1 : ∀ s : ℂ, s * s = -1 → Complex.exp (Real.pi / 2 * s) = s →
      nString *ᵥ evenVec s 1 0 0 0 0 1 (-s) = -evenVec s 1 0 0 0 0 1 (-s) := fun s hs he => by
    rw [nString_mulVec (s := s + s), mul_add, Complex.exp_add, he, hs, neg_one_smul]
    rw [genK_evenVec, smul_evenVec]
    congr 1 <;> first | ring1 | linear_combination -2 * hs | linear_combination 2 * hs
  have h2 := h1 Complex.I Complex.I_mul_I exp_I
  have h3 := h1 (-Complex.I) (by rw [neg_mul_neg, Complex.I_mul_I]) exp_neg_I
  have h4 : nString *ᵥ evenVec 0 2 0 0 0 0 2 0 = -evenVec 0 2 0 0 0 0 2 0 := by
    have h5 := congrArg₂ (· + ·) h2 h3
    simp only [← mulVec_add, ← neg_add, add_evenVec] at h5
    convert h5 using 3 <;> norm_num
  have h5 := h0 (-2 * x 0) (-2 * (x 4 + Complex.I * x 3)) (-2 * (x 1 - Complex.I * x 2))
    (2 * (x 1 + Complex.I * x 2)) (-2 * (x 4 - Complex.I * x 3))
  have h6 := congrArg₂ (· + ·) h4 h5
  simp only [← mulVec_add, add_evenVec, ← neg_one_smul ℂ (evenVec _ _ _ _ _ _ _ _),
    smul_evenVec] at h6
  rw [groundState_eq, groundState_eq, ← neg_one_smul ℂ (evenVec _ _ _ _ _ _ _ _), smul_evenVec]
  convert h6 using 3 <;> (try simp only [Pi.neg_apply, Complex.ofReal_neg]) <;> ring

/-! ### The other factors -/

/-- Fields in `𝔤` and in the tensor hypermultiplet: `ρ⁻¹n` exchanges `W ⊗ s₋` and `W* ⊗ s₊`, both
of even dimension, and its square is `±1`: no sign. -/
theorem heavy_sign {W : Type*} [Fintype W] [DecidableEq W]
    (P Q : Matrix (W × Fin 2) (W × Fin 2) ℂ) {e : ℂ} (he : e = 1 ∨ e = -1)
    (h : P * Q = e • 1) : (fromBlocks 0 P Q 0).det = 1 := by
  have h2 : Even (Fintype.card (W × Fin 2)) := by
    rw [Fintype.card_prod, Fintype.card_fin]; exact even_two.mul_left _
  rw [det_fromBlocks_zero₁₁_zero₂₂, h, det_smul, det_one, h2.neg_one_pow]
  obtain rfl | rfl := he
  · simp
  · rw [h2.neg_one_pow]; simp

/-- `det n = (-1)^{k/2}` for the exchange of `E₁` and `E₁*`, `k = 2p` -/
theorem det_exchange (p : ℕ) :
    (fromBlocks 0 1 1 0 : Matrix (Fin p ⊕ Fin p) (Fin p ⊕ Fin p) ℂ).det = (-1) ^ p := by
  rw [det_fromBlocks_zero_one_one_zero, Fintype.card_fin]

/-- `-1` on a state with two filled modes: the light fermions `Z ⊗ Σ`, of which two are filled -/
theorem zeroMode_sign {S : Finset (Fin 4)} (hS : S.card = 2) :
    ∏ _a ∈ S, (-1 : ℂ) = 1 := by simp [hS]

/-! ### Proposition 3.1 -/

/-- The sign with which the exchange `n` acts on the state in the bulk (Section 3 of the paper): the
fields in `𝔤` and in the tensor hypermultiplet (`p ≥ 1` heavy pairs, `heavy_sign`), the strings
(`cs` for each of the `r` copies), the two filled light modes, the state `φ` (`+1`, input
[B, Theorem 1.1]), and `det n` for `O(k)₋`. -/
noncomputable def bulkSign (cs : ℂ) (r p : ℕ) (minus : Bool) : ℂ :=
  cs ^ r * (-1) ^ 2 *
    if minus then (fromBlocks 0 1 1 0 : Matrix (Fin p ⊕ Fin p) (Fin p ⊕ Fin p) ℂ).det else 1

private theorem neg_one_pow_eq_one (n : ℕ) : (-1 : ℂ) ^ n = 1 ↔ Even n := by
  rw [← Nat.not_odd_iff_even]
  exact ⟨fun h ho => by rw [ho.neg_one_pow] at h; norm_num at h,
    fun h => (Nat.not_odd_iff_even.1 h).neg_one_pow⟩

/-- Proposition 3.1 for `Sp(k)`: `cs` is the sign of `n` on the ground states of one copy of the
strings. -/
theorem bulk_Sp (k M : ℕ) {cs : ℂ}
    (hcs : ∀ x : Fin 5 → ℝ, ∑ i, x i ^ 2 = 1 → nString *ᵥ groundState x = cs • groundState (-x)) :
    bulkSign cs (k * M) k false = 1 ↔ Even (k * M) := by
  have hx : ∑ i, (Pi.single 0 1 : Fin 5 → ℝ) i ^ 2 = 1 := by simp [Fin.sum_univ_five]
  have hx' : ∑ i, (-Pi.single 0 1 : Fin 5 → ℝ) i ^ 2 = 1 := by simpa using hx
  have h1 := hcs _ hx
  rw [string_sign, ← neg_one_smul ℂ] at h1
  have h2 : cs = -1 := (smul_left_injective ℂ (groundState_spec hx').2 h1).symm
  rw [bulkSign, h2, ← neg_one_pow_eq_one]
  simp

/-- Proposition 3.1 for `O(k)`, `k = 2p`: the strings give no sign (`heavy_sign`). -/
theorem bulk_O (p r : ℕ) (minus : Bool) :
    bulkSign 1 r p minus = 1 ↔ (minus = true → 4 ∣ 2 * p) := by
  rw [bulkSign, det_exchange]
  cases minus
  · simp
  · have h : 4 ∣ 2 * p ↔ Even p := by rw [even_iff_two_dvd]; omega
    simp [h, neg_one_pow_eq_one]

end Orientifold
end Counts
