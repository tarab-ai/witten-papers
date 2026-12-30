/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Algebra.Sl2Triples
import Mathlib.Algebra.Lie.Killing
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Basis.Bilinear
import Mathlib.LinearAlgebra.Matrix.BilinearForm

/-!
# Compact forms of a complex semisimple Lie algebra

A compact form `𝔤` of a complex Lie algebra `L` is given here by the conjugate-linear map
`x ↦ x†` with `x† = -x` on `𝔤`. For matrices it is the Hermitian adjoint. The condition is that the
Hermitian form `κ(x, y†)` of the Killing form `κ` is positive definite.

An element `e` with `⁅⁅e, e†⁆, e⁆ = 2 e` is the image of the raising operator under a homomorphism
`su(2) → 𝔤`. We call `e` distinguished if the centraliser of this homomorphism is zero. (By theorems
of Jacobson-Morozov, Kostant and Mal'cev, not proved here, the classes of these homomorphisms are
the distinguished nilpotent orbits.)

## Main definitions

* `LieAlgebra.CompactForm L`, `LieAlgebra.compactAut 𝔠`, `LieAlgebra.Distinguished 𝔠 e`.

## Main statements

* `LieAlgebra.CompactForm.isKilling`: `L` is semisimple.
* `LieAlgebra.IsKilling.det_sq_eq_one`: an automorphism has the determinant `±1`.
* `LieAlgebra.Distinguished.isSl2Triple`: the `sl₂`-triple of a distinguished `e ≠ 0`.
* `LieAlgebra.exists_mem_compactAut_apply_eq`: in dimension 3 all distinguished `e ≠ 0` are
  conjugate.
-/

open scoped ComplexConjugate

namespace LieAlgebra

/-- An automorphism of a Lie algebra with nondegenerate Killing form has the determinant `±1`. -/
theorem IsKilling.det_sq_eq_one {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    [FiniteDimensional K L] [IsKilling K L] (e : L ≃ₗ⁅K⁆ L) :
    LinearMap.det (e.toLinearEquiv : L →ₗ[K] L) ^ 2 = 1 := by
  let φ : L →ₗ[K] L := e.toLinearEquiv
  let b := Module.finBasis K L
  let B := killingForm K L
  have hB : B.comp φ φ = B :=
    LinearMap.ext fun x => LinearMap.ext fun y => killingForm_of_equiv_apply e x y
  have h0 : (LinearMap.BilinForm.toMatrix b B).det ≠ 0 :=
    (LinearMap.BilinForm.nondegenerate_iff_det_ne_zero b).mp (killingForm_nondegenerate K L)
  have h1 := congrArg (fun C => (LinearMap.BilinForm.toMatrix b C).det) hB
  simp only [LinearMap.BilinForm.toMatrix_comp b b, Matrix.det_mul, Matrix.det_transpose,
    LinearMap.det_toMatrix] at h1
  exact mul_right_cancel₀ h0 (by linear_combination h1)

variable (L : Type*) [LieRing L] [LieAlgebra ℂ L]

/-- A compact form of `L`, given by its conjugation: `dag x = -x` on the compact real Lie algebra,
and the Killing form makes `L` a Hilbert space. -/
structure CompactForm where
  /-- the conjugation `x ↦ x†`; the Hermitian adjoint for matrices -/
  dag : L →ₗ⋆[ℂ] L
  dag_dag : ∀ x, dag (dag x) = x
  dag_lie : ∀ x y, dag ⁅x, y⁆ = ⁅dag y, dag x⁆
  pos : ∀ x, x ≠ 0 → 0 < (killingForm ℂ L x (dag x)).re

variable {L} (𝔠 : CompactForm L)

include 𝔠 in
/-- The Killing form of a Lie algebra with a compact form is nondegenerate. -/
theorem CompactForm.isKilling : IsKilling ℂ L where
  killingCompl_top_eq_bot := by
    refine (LieSubmodule.eq_bot_iff _).mpr fun x hx => ?_
    by_contra h0
    have h1 := 𝔠.pos x h0
    have h2 : killingForm ℂ L (𝔠.dag x) x = 0 := hx (𝔠.dag x) (LieSubmodule.mem_top _)
    rw [LieModule.traceForm_comm, h2] at h1
    exact lt_irrefl _ h1

/-- `[e, e†]` is Hermitian. -/
theorem CompactForm.dag_lie_dag (e : L) : 𝔠.dag ⁅e, 𝔠.dag e⁆ = ⁅e, 𝔠.dag e⁆ := by
  rw [𝔠.dag_lie, 𝔠.dag_dag]

/-- The automorphisms of the compact form: the automorphisms of `L` that commute with `dag`. -/
def compactAut : Subgroup (L ≃ₗ[ℂ] L) where
  carrier := {φ | (∀ x y, φ ⁅x, y⁆ = ⁅φ x, φ y⁆) ∧ ∀ x, φ (𝔠.dag x) = 𝔠.dag (φ x)}
  mul_mem' := fun {φ ψ} hφ hψ =>
    ⟨fun x y => by
      show φ (ψ ⁅x, y⁆) = ⁅φ (ψ x), φ (ψ y)⁆
      rw [hψ.1, hφ.1],
    fun x => by
      show φ (ψ (𝔠.dag x)) = 𝔠.dag (φ (ψ x))
      rw [hψ.2, hφ.2]⟩
  one_mem' := ⟨fun _ _ => rfl, fun _ => rfl⟩
  inv_mem' := fun {φ} hφ =>
    ⟨fun x y => φ.injective (by
      show φ (φ.symm ⁅x, y⁆) = φ ⁅φ.symm x, φ.symm y⁆
      rw [hφ.1, φ.apply_symm_apply, φ.apply_symm_apply, φ.apply_symm_apply]),
    fun x => φ.injective (by
      show φ (φ.symm (𝔠.dag x)) = φ (𝔠.dag (φ.symm x))
      rw [hφ.2, φ.apply_symm_apply, φ.apply_symm_apply])⟩

variable {𝔠} in
theorem mem_compactAut_iff {φ : L ≃ₗ[ℂ] L} : φ ∈ compactAut 𝔠 ↔
    (∀ x y, φ ⁅x, y⁆ = ⁅φ x, φ y⁆) ∧ ∀ x, φ (𝔠.dag x) = 𝔠.dag (φ x) := Iff.rfl

/-- An automorphism of a compact form has the determinant `±1`. -/
theorem det_sq_eq_one_of_mem_compactAut [FiniteDimensional ℂ L] {φ : L ≃ₗ[ℂ] L}
    (hφ : φ ∈ compactAut 𝔠) : LinearMap.det (φ : L →ₗ[ℂ] L) ^ 2 = 1 :=
  have := 𝔠.isKilling
  IsKilling.det_sq_eq_one ({ φ with map_lie' := fun {x y} => hφ.1 x y } : L ≃ₗ⁅ℂ⁆ L)

/-- `e` is the image of the raising operator under a homomorphism `su(2) → 𝔤` whose centraliser is
zero: `⁅⁅e, e†⁆, e⁆ = 2 e`, and only 0 commutes with `e` and `e†`. -/
def Distinguished (e : L) : Prop :=
  ⁅⁅e, 𝔠.dag e⁆, e⁆ = (2 : ℂ) • e ∧ ∀ q : L, ⁅q, e⁆ = 0 → ⁅q, 𝔠.dag e⁆ = 0 → q = 0

namespace Distinguished
variable {𝔠} {e e' : L}

/-- Automorphisms of the compact form preserve distinguished elements. -/
theorem map (h : Distinguished 𝔠 e) {φ : L ≃ₗ[ℂ] L} (hφ : φ ∈ compactAut 𝔠) :
    Distinguished 𝔠 (φ e) := by
  refine ⟨by rw [← hφ.2, ← hφ.1, ← hφ.1, h.1, map_smul], fun q h1 h2 => ?_⟩
  have h3 : ∀ x, ⁅q, φ x⁆ = φ ⁅φ.symm q, x⁆ := fun x => by rw [hφ.1, φ.apply_symm_apply]
  rw [h3, map_eq_zero_iff φ φ.injective] at h1
  rw [← hφ.2, h3, map_eq_zero_iff φ φ.injective] at h2
  simpa using h.2 _ h1 h2

/-- In a Lie algebra `≠ 0` a distinguished element is not zero. -/
theorem ne_zero [Nontrivial L] (h : Distinguished 𝔠 e) : e ≠ 0 := fun h0 => by
  obtain ⟨q, hq⟩ := exists_ne (0 : L)
  exact hq (h.2 q (by rw [h0, lie_zero]) (by rw [h0, map_zero, lie_zero]))

/-- The `sl₂`-triple of a distinguished element. -/
theorem isSl2Triple (h : Distinguished 𝔠 e) (h0 : e ≠ 0) :
    IsSl2Triple ⁅e, 𝔠.dag e⁆ e (𝔠.dag e) where
  h_ne_zero := fun hh => by
    have h1 := h.1
    rw [hh, zero_lie] at h1
    exact h0 ((smul_eq_zero.mp h1.symm).resolve_left two_ne_zero)
  lie_e_f := rfl
  lie_h_e_nsmul := by rw [h.1, two_smul, two_nsmul]
  lie_h_f_nsmul := by
    have h1 := congrArg 𝔠.dag h.1
    rw [𝔠.dag_lie, 𝔠.dag_lie_dag, LinearMap.map_smulₛₗ, map_ofNat, two_smul, ← two_nsmul] at h1
    rw [← lie_skew, h1]

/-- Only 0 commutes with the triple; the form that is used in `IsSl2Triple.exists_lie_e_eq`. -/
theorem eq_zero_of_lie_eq_zero (h : Distinguished 𝔠 e) (q : L) (h1 : ⁅e, q⁆ = 0)
    (h2 : ⁅𝔠.dag e, q⁆ = 0) : q = 0 :=
  h.2 q (by rw [← lie_skew, h1, neg_zero]) (by rw [← lie_skew, h2, neg_zero])

end Distinguished

/-- In dimension 3 all distinguished elements `≠ 0` are conjugate under the automorphisms of the
compact form. -/
theorem exists_mem_compactAut_apply_eq (h3 : Module.finrank ℂ L = 3) {e e' : L}
    (h : Distinguished 𝔠 e) (h' : Distinguished 𝔠 e') (h0 : e ≠ 0) (h0' : e' ≠ 0) :
    ∃ φ ∈ compactAut 𝔠, φ e = e' := by
  have t := h.isSl2Triple h0
  have t' := h'.isSl2Triple h0'
  let b := basisOfLinearIndependentOfCardEqFinrank (t.linearIndependent (K := ℂ)) (by simp [h3])
  let b' := basisOfLinearIndependentOfCardEqFinrank (t'.linearIndependent (K := ℂ)) (by simp [h3])
  let φ : L ≃ₗ[ℂ] L := b.equiv b' (Equiv.refl _)
  have hb : ∀ i, b i = ![⁅e, 𝔠.dag e⁆, e, 𝔠.dag e] i := fun i => by simp [b]
  have hφ : ∀ i, φ (![⁅e, 𝔠.dag e⁆, e, 𝔠.dag e] i) =
      ![⁅e', 𝔠.dag e'⁆, e', 𝔠.dag e'] i := fun i => by
    rw [← hb, Module.Basis.equiv_apply]; simp [b']
  have p0 : φ ⁅e, 𝔠.dag e⁆ = ⁅e', 𝔠.dag e'⁆ := hφ 0
  have p1 : φ e = e' := hφ 1
  have p2 : φ (𝔠.dag e) = 𝔠.dag e' := hφ 2
  refine ⟨φ, ⟨fun x y => ?_, fun x => ?_⟩, p1⟩
  · let B : L →ₗ[ℂ] L →ₗ[ℂ] L := (LieModule.toEnd ℂ L L : L →ₗ[ℂ] Module.End ℂ L)
    have hB : B.compr₂ (φ : L →ₗ[ℂ] L) = B.compl₁₂ (φ : L →ₗ[ℂ] L) (φ : L →ₗ[ℂ] L) := by
      refine LinearMap.ext_basis b b fun i j => ?_
      show φ ⁅b i, b j⁆ = ⁅φ (b i), φ (b j)⁆
      rw [hb, hb, hφ, hφ]
      have r1 := t.lie_h_e_nsmul
      have r2 := t.lie_h_f_nsmul
      have r1' := t'.lie_h_e_nsmul
      have r2' := t'.lie_h_f_nsmul
      have s1 : ⁅e, ⁅e, 𝔠.dag e⁆⁆ = -(2 • e) := by rw [← lie_skew, r1]
      have s2 : ⁅𝔠.dag e, ⁅e, 𝔠.dag e⁆⁆ = 2 • 𝔠.dag e := by rw [← lie_skew, r2, neg_neg]
      have s1' : ⁅e', ⁅e', 𝔠.dag e'⁆⁆ = -(2 • e') := by rw [← lie_skew, r1']
      have s2' : ⁅𝔠.dag e', ⁅e', 𝔠.dag e'⁆⁆ = 2 • 𝔠.dag e' := by rw [← lie_skew, r2', neg_neg]
      have s3 : ⁅𝔠.dag e, e⁆ = -⁅e, 𝔠.dag e⁆ := (lie_skew _ _).symm
      have s3' : ⁅𝔠.dag e', e'⁆ = -⁅e', 𝔠.dag e'⁆ := (lie_skew _ _).symm
      fin_cases i <;> fin_cases j <;>
        simp [-lie_lie, r1, r2, r1', r2', s1, s2, s1', s2', s3, s3', p0, p1, p2, -lie_skew]
    exact LinearMap.congr_fun₂ hB x y
  · have hD : (φ : L →ₗ[ℂ] L).comp 𝔠.dag = 𝔠.dag.comp (φ : L →ₗ[ℂ] L) := by
      refine b.ext fun i => ?_
      show φ (𝔠.dag (b i)) = 𝔠.dag (φ (b i))
      rw [hb, hφ]
      fin_cases i
      · show φ (𝔠.dag ⁅e, 𝔠.dag e⁆) = 𝔠.dag ⁅e', 𝔠.dag e'⁆
        rw [𝔠.dag_lie_dag, 𝔠.dag_lie_dag, p0]
      · exact p2
      · show φ (𝔠.dag (𝔠.dag e)) = 𝔠.dag (𝔠.dag e')
        rw [𝔠.dag_dag, 𝔠.dag_dag, p1]
    exact LinearMap.congr_fun hD x

end LieAlgebra
