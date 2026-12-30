/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Algebra.FockModule
import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
import Mathlib.LinearAlgebra.ExteriorAlgebra.Grading

/-!
# The exterior algebra as a module with creation and annihilation operators

Let `M` be a free module with a finite basis `b`. On the exterior algebra of `M` the products with
the elements of `b` and the contractions with the elements of the dual basis satisfy the relations
of `Fock.Relations`. The vacuum vectors are the scalars.

This is the standard example for the theorems of `Geomlib.Algebra.FockModule`. For the theorems on
the quadratic element the case of a module `M` of rank two is written out.

## Main definitions

* `Fock.extPart R M`: the grading of the exterior algebra, with degrees in `ℤ`.

## Main results

* `Fock.relations_exteriorAlgebra`: the relations.
* `Fock.vac_exteriorAlgebra`: the vacuum vectors are the scalars.
* `Fock.vac_eq_extPart`: they are the part of degree `0`. So `Fock.finrank_eq_choose_mul` gives the
  rank of the exterior powers again, which is known in Mathlib.
-/

open Finset Module

namespace Fock

/-! ### The relations -/

section Relations

variable {R M B : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- On the exterior algebra of a free module the products with the elements of a basis and the
contractions with the elements of the dual basis satisfy the relations. -/
theorem relations_exteriorAlgebra [DecidableEq B] (b : Basis B R M) :
    Relations 1 (fun a => LinearMap.mulLeft R (ExteriorAlgebra.ι R (b a)))
      fun a => CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm R M)) (b.coord a) where
  θ_mul_self a := by
    ext x : 1
    simp [← mul_assoc]
  θ_anticomm a c := by
    ext x : 1
    have h : ExteriorAlgebra.ι R (b a) * ExteriorAlgebra.ι R (b c) =
        -(ExteriorAlgebra.ι R (b c) * ExteriorAlgebra.ι R (b a)) :=
      eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap _ _)
    simp [← mul_assoc, h]
  ι_mul_self a := by
    ext x : 1
    exact CliffordAlgebra.contractLeft_contractLeft _ _
  ι_anticomm a c := by
    ext x : 1
    exact CliffordAlgebra.contractLeft_comm _ _ _
  ι_mul_θ a c := by
    ext x : 1
    refine (CliffordAlgebra.contractLeft_ι_mul _ _ _).trans ?_
    rcases eq_or_ne a c with rfl | h
    · simp
    · simp [h]

variable [LinearOrder B] [Fintype B] (b : Basis B R M)

/-- The vacuum vectors of the exterior algebra are the scalars. -/
theorem vac_exteriorAlgebra :
    vac (fun a => CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm R M)) (b.coord a)) =
      (1 : Submodule R (ExteriorAlgebra R M)) := by
  refine vac_eq_of_forall (relations_exteriorAlgebra b) ?_ fun U hU h => ?_
  · rintro _ ⟨r, rfl⟩
    exact mem_vac.2 fun a => by simp
  · refine Submodule.eq_top_iff'.2 fun x => ?_
    induction x using CliffordAlgebra.left_induction with
    | algebraMap r => exact hU ⟨r, by simp⟩
    | add x y hx hy => exact add_mem hx hy
    | ι_mul x m hx =>
      rw [← b.sum_repr m, map_sum, sum_mul]
      refine sum_mem fun a _ => ?_
      rw [map_smul, smul_mul_assoc]
      exact U.smul_mem _ (h a x hx)

/-- The scalars are the vacuum vectors of the exterior algebra. -/
noncomputable def scalarsEquiv :
    R ≃ₗ[R] vac fun a => CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm R M)) (b.coord a) :=
  (LinearEquiv.ofInjective (Algebra.linearMap R (ExteriorAlgebra R M))
    (ExteriorAlgebra.algebraMap_leftInverse M).injective).trans
    (LinearEquiv.ofEq _ _ (by rw [vac_exteriorAlgebra, Submodule.one_eq_range]))

theorem scalarsEquiv_apply (r : R) : (scalarsEquiv b r : ExteriorAlgebra R M) = algebraMap _ _ r :=
  rfl

/-- The exterior algebra of a free module with a basis of `n` elements has the rank `2 ^ n`. -/
example [Nontrivial R] : finrank R (ExteriorAlgebra R M) = 2 ^ Fintype.card B := by
  have := Module.Free.of_equiv (scalarsEquiv b)
  have := Module.Finite.equiv (scalarsEquiv b)
  rw [finrank_eq_two_pow_mul (relations_exteriorAlgebra b), ← (scalarsEquiv b).finrank_eq,
    finrank_self, mul_one]

end Relations

/-! ### The grading -/

section Grading

variable (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M]

/-- The part of degree `j` of the exterior algebra, for an integer `j`. It is zero for `j < 0`. -/
def extPart : ℤ → Submodule R (ExteriorAlgebra R M)
  | (i : ℕ) => ⋀[R]^i M
  | Int.negSucc _ => ⊥

@[simp] theorem extPart_natCast (i : ℕ) : extPart R M i = ⋀[R]^i M := rfl

theorem extPart_of_neg {j : ℤ} (hj : j < 0) : extPart R M j = ⊥ := by
  cases j with
  | ofNat i => simp at hj; omega
  | negSucc i => rfl

/-- The inclusion of the part of degree `i` into the sum over all integral degrees. -/
private noncomputable def extOf (i : ℕ) : ⋀[R]^i M →ₗ[R] DirectSum ℤ fun j => extPart R M j :=
  DirectSum.lof R ℤ (fun j => extPart R M j) (i : ℤ)

/-- The components in all integral degrees. -/
private noncomputable def extDecompose :
    ExteriorAlgebra R M →ₗ[R] DirectSum ℤ fun j => extPart R M j :=
  DirectSum.toModule R ℕ _ (extOf R M) ∘ₗ
    (DirectSum.decomposeLinearEquiv fun i : ℕ => ⋀[R]^i M).toLinearMap

private theorem extDecompose_coe (i : ℕ) (x : ⋀[R]^i M) :
    extDecompose R M x = DirectSum.lof R ℤ (fun j => extPart R M j) (i : ℤ) x := by
  have h : DirectSum.decomposeLinearEquiv (fun i : ℕ => ⋀[R]^i M) (x : ExteriorAlgebra R M) =
      DirectSum.lof R ℕ (fun i => ⋀[R]^i M) i x :=
    DirectSum.decompose_coe (fun i : ℕ => ⋀[R]^i M) x
  refine (congrArg (DirectSum.toModule R ℕ _ (extOf R M)) h).trans ?_
  exact DirectSum.toModule_lof (M := fun i : ℕ => ⋀[R]^i M) R i x

noncomputable instance : DirectSum.Decomposition (extPart R M) :=
  .ofLinearMap _ (extDecompose R M)
    (by
      refine LinearMap.ext fun x => ?_
      induction x using DirectSum.Decomposition.inductionOn (fun i : ℕ => ⋀[R]^i M) with
      | zero => rw [map_zero, map_zero]
      | @homogeneous i x =>
        rw [LinearMap.comp_apply, extDecompose_coe]
        exact DirectSum.coeLinearMap_lof (extPart R M) (i : ℤ) x
      | add x y hx hy => rw [map_add, hx, hy, map_add])
    (by
      refine DirectSum.linearMap_ext _ fun j => LinearMap.ext fun x => ?_
      cases j with
      | ofNat i =>
        have hx := DirectSum.coeLinearMap_lof (extPart R M) (i : ℤ) x
        exact (congrArg (extDecompose R M) hx).trans (extDecompose_coe R M i x)
      | negSucc i =>
        obtain rfl : x = 0 := Subtype.ext x.2
        rw [map_zero, map_zero])

variable {R M}

/-- The product with an element of `M` has the degree `1`. -/
theorem hasDegree_mulLeft_ι (m : M) : LinearMap.HasDegree (extPart R M) (extPart R M) 1
    (LinearMap.mulLeft R (ExteriorAlgebra.ι R m)) := fun j x hx => by
  cases j with
  | ofNat i =>
    change _ ∈ LinearMap.range (ExteriorAlgebra.ι R (M := M)) ^ (i + 1)
    rw [pow_succ']
    exact Submodule.mul_mem_mul (LinearMap.mem_range_self _ m) hx
  | negSucc i =>
    obtain rfl : x = 0 := hx
    rw [map_zero]; exact zero_mem _

/-- The contraction with a linear form has the degree `-1`. -/
theorem hasDegree_contractLeft (d : Dual R M) : LinearMap.HasDegree (extPart R M) (extPart R M) (-1)
    (CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm R M)) d) := fun j x hx => by
  cases j with
  | ofNat i =>
    change x ∈ LinearMap.range (ExteriorAlgebra.ι R (M := M)) ^ i at hx
    change _ ∈ extPart R M ((i : ℤ) - 1)
    induction hx using Submodule.pow_induction_on_left' with
    | algebraMap r => simp
    | add x y i _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | mem_mul m hm i x hx ih =>
      obtain ⟨m, rfl⟩ := hm
      have h1 : x ∈ extPart R M (((i + 1 : ℕ) : ℤ) - 1) := by
        rw [Nat.cast_add_one, add_sub_cancel_right]; exact hx
      have h2 := hasDegree_mulLeft_ι m _ _ ih
      rw [sub_add_cancel] at h2
      rw [Nat.cast_add_one, add_sub_cancel_right] at h1 ⊢
      refine Set.mem_of_eq_of_mem (CliffordAlgebra.contractLeft_ι_mul _ _ _) ?_
      exact sub_mem (Submodule.smul_mem _ _ h1) h2
  | negSucc i =>
    obtain rfl : x = 0 := hx
    rw [map_zero]; exact zero_mem _

variable {B : Type*} [LinearOrder B] [Fintype B] (b : Basis B R M)

theorem vac_eq_extPart :
    vac (fun a => CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm R M)) (b.coord a)) =
      extPart R M 0 := by
  rw [vac_exteriorAlgebra]; exact (pow_zero _).symm

include b in
/-- The theorem on the ranks in the graded case, applied to the exterior algebra. For the statement
itself see `exteriorPower.finrank_eq` in Mathlib. -/
example [Nontrivial R] (i : ℕ) :
    finrank R (⋀[R]^i M) = (Fintype.card B).choose i := by
  let e := scalarsEquiv b
  have h0 := vac_eq_extPart b
  let e' := e.trans (LinearEquiv.ofEq _ _ h0)
  have := Module.Free.of_equiv e'
  have := Module.Finite.equiv e'
  have h := finrank_eq_choose_mul (relations_exteriorAlgebra b)
    (fun a => hasDegree_mulLeft_ι (b a)) h0 i
  rw [← e'.finrank_eq, finrank_self, mul_one, zero_add] at h
  exact h

/-- The exterior algebra satisfies the hypotheses of `Fock.vac_eq`. -/
example : vac (fun a => CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm R M)) (b.coord a)) =
    extPart R M 0 := by
  refine vac_eq (relations_exteriorAlgebra b) (fun a => hasDegree_mulLeft_ι (b a))
    (fun a => hasDegree_contractLeft _) (fun j hj => extPart_of_neg R M hj) ?_
  intro j hj
  obtain ⟨i, rfl⟩ : ∃ i : ℕ, j = 0 + i := ⟨j.toNat, by omega⟩
  refine (Submodule.eq_bot_iff _).2 fun x hx => ?_
  obtain ⟨v, hv⟩ := (bijective_gradedSumMap (relations_exteriorAlgebra b)
    (fun a => hasDegree_mulLeft_ι (b a)) (vac_eq_extPart b) i).surjective ⟨x, hx⟩
  have h := (gradedSumMap_apply _ _ _ v).symm.trans (congrArg Subtype.val hv)
  refine h.symm.trans (sum_eq_zero fun S _ => ?_)
  have := card_le_univ S.1
  have := S.2
  omega

end Grading

/-! ### Example: two creation operators -/

section Two

open ExteriorAlgebra

/-- The basis vectors of `ℚ ^ 2` in the exterior algebra. -/
private noncomputable def m (a : Fin 2) : ExteriorAlgebra ℚ (Fin 2 → ℚ) :=
  ExteriorAlgebra.ι ℚ (Pi.single a 1)

private theorem relations_two :
    Relations !![0, 1; -1, 0] (fun a => LinearMap.mulLeft ℚ (m a))
      (combine !![0, 1; -1, 0] fun a => CliffordAlgebra.contractLeft
        (Q := (0 : QuadraticForm ℚ (Fin 2 → ℚ))) ((Pi.basisFun ℚ (Fin 2)).coord a)) := by
  have H := (relations_exteriorAlgebra (Pi.basisFun ℚ (Fin 2))).combine !![0, 1; -1, 0]
  rw [mul_one] at H
  simpa only [Pi.basisFun_apply, m] using H

private theorem transpose_two :
    (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℚ).transpose = -!![0, 1; -1, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- In the exterior algebra of `ℚ ^ 2` with the basis `m 0, m 1` the quadratic element for the
matrix `!![0, 1; -1, 0]` maps `1` to `-(m 0 * m 1)`, and this is not zero. -/
example : quad !![0, 1; -1, 0] (fun a => LinearMap.mulLeft ℚ (m a)) 1 = -(m 0 * m 1) ∧
    m 0 * m 1 ≠ 0 := by
  have h1 : quad !![0, 1; -1, 0] (fun a => LinearMap.mulLeft ℚ (m a)) 1 = -(m 0 * m 1) := by
    rw [quad_two relations_two]; simp
  refine ⟨h1, fun h0 => one_ne_zero (α := ExteriorAlgebra ℚ (Fin 2 → ℚ)) ?_⟩
  refine eq_zero_of_quad_pow_apply relations_two (n := 1) (by simp) transpose_two rfl
    (mem_vac.2 fun a => ?_) ?_
  · simp [combine]
  · rw [pow_one, h1, h0, neg_zero]

/-- The quadratic element is a multiple of the product of the two operators `θ 0`, `θ 1`; the factor
is not zero. By `quad_two` it is `-1`. -/
example : ∃ γ : ℚ, γ ≠ 0 ∧ quad !![0, 1; -1, 0] (fun a => LinearMap.mulLeft ℚ (m a)) ^ 1 =
    γ • setProd (fun a => LinearMap.mulLeft ℚ (m a)) univ :=
  exists_quad_pow_eq relations_two (by simp) transpose_two rfl

/-- The product with `-(m 0 * m 1)` satisfies the hypotheses of the uniqueness theorem. -/
example : LinearMap.mulLeft ℚ (-(m 0 * m 1)) =
    quad !![0, 1; -1, 0] fun a => LinearMap.mulLeft ℚ (m a) := by
  refine eq_quad (𝒦 := extPart ℚ (Fin 2 → ℚ)) (m := 0) relations_two (by simp) transpose_two
    (fun a => hasDegree_mulLeft_ι _) ?_ (fun v hv => ?_) (fun a => ?_) fun c => ?_
  · rw [vac_combine (by simp)]; exact vac_eq_extPart _
  · have := hasDegree_mulLeft_ι (Pi.single 0 1) _ _ (hasDegree_mulLeft_ι (Pi.single 1 1) _ _ hv)
    rw [LinearMap.mulLeft_apply, neg_mul, mul_assoc]
    exact neg_mem this
  · have h (x : ExteriorAlgebra ℚ (Fin 2 → ℚ)) : m 0 * (m 0 * x) = 0 := by
      rw [← mul_assoc, m, ExteriorAlgebra.ι_sq_zero, zero_mul]
    have h' (x : ExteriorAlgebra ℚ (Fin 2 → ℚ)) : m 1 * (m 1 * x) = 0 := by
      rw [← mul_assoc, m, ExteriorAlgebra.ι_sq_zero, zero_mul]
    have h'' (x : ExteriorAlgebra ℚ (Fin 2 → ℚ)) : m 1 * (m 0 * x) = -(m 0 * (m 1 * x)) := by
      have := LinearMap.congr_fun (relations_two.θ_anticomm 1 0) x
      simpa using this
    refine LinearMap.ext fun x => ?_
    fin_cases a <;> simp [mul_assoc, h, h', h'']
  · refine LinearMap.ext fun x => ?_
    have h (d : Dual ℚ (Fin 2 → ℚ)) (a : Fin 2) (x : ExteriorAlgebra ℚ (Fin 2 → ℚ)) :
        CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm ℚ (Fin 2 → ℚ))) d (m a * x) =
          d (Pi.single a 1) • x - m a * CliffordAlgebra.contractLeft d x :=
      CliffordAlgebra.contractLeft_ι_mul _ _ _
    fin_cases c <;> simp [combine, mul_assoc, h, mul_sub] <;> abel

/-- The coefficient of `m 0 * m 1`. -/
private noncomputable def coeff : ExteriorAlgebra ℚ (Fin 2 → ℚ) →ₗ[ℚ] ℚ :=
  (ExteriorAlgebra.algebraMapInv (R := ℚ) (M := Fin 2 → ℚ)).toLinearMap ∘ₗ
    CliffordAlgebra.contractLeft (Q := 0) ((Pi.basisFun ℚ (Fin 2)).coord 1) ∘ₗ
      CliffordAlgebra.contractLeft (Q := 0) ((Pi.basisFun ℚ (Fin 2)).coord 0)

/-- The form `(a, a') ↦ a * coeff (η (a' • 1)) = -a * a'` on `ℚ` satisfies the hypotheses of the
theorem on the rank of a form, and its rank is one. -/
example : finrank ℚ (LinearMap.range (((LinearMap.mul ℚ ℚ).compl₂ coeff).flip ∘ₗ
    (quad !![0, 1; -1, 0] (fun a => LinearMap.mulLeft ℚ (m a)) ^ 1) ∘ₗ
      Algebra.linearMap ℚ (ExteriorAlgebra ℚ (Fin 2 → ℚ)))) = 1 := by
  have h1 := vac_combine (F := !![0, 1; -1, 0])
    (ι := fun a => CliffordAlgebra.contractLeft (Q := 0) ((Pi.basisFun ℚ (Fin 2)).coord a))
    (by simp)
  have h2 : coeff (m 0 * m 1) = 1 := by
    have h (d : Dual ℚ (Fin 2 → ℚ)) (a : Fin 2) (x : ExteriorAlgebra ℚ (Fin 2 → ℚ)) :
        CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm ℚ (Fin 2 → ℚ))) d (m a * x) =
          d (Pi.single a 1) • x - m a * CliffordAlgebra.contractLeft d x :=
      CliffordAlgebra.contractLeft_ι_mul _ _ _
    have h3 := h ((Pi.basisFun ℚ (Fin 2)).coord 1) 1 1
    have h4 := h ((Pi.basisFun ℚ (Fin 2)).coord 0) 1 1
    simp only [mul_one, CliffordAlgebra.contractLeft_one] at h3 h4
    simp [coeff, h, h3, h4]
  rw [finrank_range_form relations_two (by simp) transpose_two rfl, h1,
    ← (scalarsEquiv (Pi.basisFun ℚ (Fin 2))).finrank_eq, finrank_self]
  · rw [h1, vac_exteriorAlgebra, Submodule.one_eq_range]
  · rintro _ ⟨v, hv, rfl⟩ h
    rw [h1, vac_exteriorAlgebra] at hv
    obtain ⟨r, rfl⟩ := hv
    have h3 := h 1
    rw [pow_one, quad_two relations_two] at h3 ⊢
    simp [Algebra.algebraMap_eq_smul_one, h2] at h3
    simp [h3]

end Two

end Fock
