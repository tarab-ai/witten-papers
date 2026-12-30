/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
import Mathlib.LinearAlgebra.ExteriorAlgebra.Grading
import Mathlib.LinearAlgebra.ExteriorPower.Basis

/-!
# Reflections and contractions in the exterior algebra

Let `V` be a vector space, `φ` a linear form and `e` a vector. The endomorphism `1 - φ ⊗ e` of `V`
acts on the exterior algebra by `x ↦ x - e ∧ (φ ⌋ x)`. If `φ e = 2`, it is a reflection, and its
eigenspaces in the exterior algebra are the `x` with `φ ⌋ x = 0` and the `x` with `e ∧ x = 0`. For a
family of linear forms and for a family of vectors we determine the common solutions.

## Main definitions

* `exteriorPower.annihilator E j`: the `x` in `⋀^j V` with `e ∧ x = 0` for all `e ∈ E`.

## Main results

* `ExteriorAlgebra.contractLeft_map`: the contraction is natural.
* `ExteriorAlgebra.coe_mem_range_map_iff`: an element of degree `j` is in the image of `Λ(f)` iff it
  is in the image of `Λ^j(f)`.
* `ExteriorAlgebra.map_id_sub_smulRight`: the formula for `Λ(1 - φ ⊗ e)`.
* `ExteriorAlgebra.map_reflection_eq_self_iff`, `ExteriorAlgebra.map_reflection_eq_neg_iff`: the
  eigenspaces of a reflection.
* `ExteriorAlgebra.mem_range_map_iInf_ker`: `φ i ⌋ x = 0` for all `i` iff `x` comes from the
  exterior algebra of `⋂ ker φ i`.
* `exteriorPower.finrank_annihilator`: the dimension of `annihilator E j` is
  `binom (n - d) (j - d)`, where `n = dim V` and `d = dim E`.
-/

open Module

namespace ExteriorAlgebra

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- The contraction with a product `m ∧ x`. -/
theorem contractLeft_ι_mul (φ : Dual R M) (m : M) (x : ExteriorAlgebra R M) :
    CliffordAlgebra.contractLeft (Q := 0) φ (ι R m * x) =
      φ m • x - ι R m * CliffordAlgebra.contractLeft (Q := 0) φ x :=
  CliffordAlgebra.contractLeft_ι_mul φ m x

/-- The contraction is natural: `φ ⌋ Λ(f) x = Λ(f) ((φ ∘ f) ⌋ x)`. -/
theorem contractLeft_map (φ : Dual R N) (f : M →ₗ[R] N) (x : ExteriorAlgebra R M) :
    CliffordAlgebra.contractLeft (Q := 0) φ (map f x) =
      map f (CliffordAlgebra.contractLeft (Q := 0) (φ ∘ₗ f) x) := by
  induction x using CliffordAlgebra.left_induction with
  | algebraMap r =>
    change CliffordAlgebra.contractLeft φ (map f (algebraMap _ _ r)) = _
    rw [AlgHom.commutes]
    simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | ι_mul x m hx =>
    change CliffordAlgebra.contractLeft φ (map f (ι R m * x)) =
      map f (CliffordAlgebra.contractLeft _ (ι R m * x))
    rw [map_mul, map_apply_ι, contractLeft_ι_mul, contractLeft_ι_mul, hx, map_sub, map_mul,
      map_apply_ι, map_smul, LinearMap.comp_apply]

/-- For an endomorphism `1 - φ ⊗ e` of rank one distance from the identity:
`Λ(1 - φ ⊗ e) x = x - e ∧ (φ ⌋ x)`. -/
theorem map_id_sub_smulRight (φ : Dual R M) (e : M) (x : ExteriorAlgebra R M) :
    map (LinearMap.id - φ.smulRight e) x = x - ι R e * CliffordAlgebra.contractLeft φ x := by
  induction x using CliffordAlgebra.left_induction with
  | algebraMap r =>
    refine (AlgHom.commutes _ r).trans ?_
    simp
  | add x y hx hy => simp only [map_add, hx, hy, mul_add]; abel
  | ι_mul x m hx =>
    change map _ (ι R m * x) = ι R m * x - ι R e * CliffordAlgebra.contractLeft φ (ι R m * x)
    have h1 : ι R e * ι R m = -(ι R m * ι R e) :=
      eq_neg_of_add_eq_zero_left (ι_add_mul_swap _ _)
    have h2 : ι R e * (ι R e * CliffordAlgebra.contractLeft (Q := 0) φ x) = 0 := by
      rw [← mul_assoc, ι_sq_zero, zero_mul]
    rw [map_mul, map_apply_ι, hx, contractLeft_ι_mul]
    simp only [LinearMap.sub_apply, LinearMap.id_apply, LinearMap.smulRight_apply, map_sub,
      map_smul, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, h2, smul_zero, sub_zero]
    rw [← mul_assoc (ι R e), h1, neg_mul, mul_assoc]
    abel

/-- If `f` has its values in `W`, the image of `Λ(f)` is contained in the image of `Λ(W)`. -/
theorem range_map_le_range_map_subtype {f : M →ₗ[R] N} {W : Submodule R N} (h : ∀ m, f m ∈ W) :
    (map f).range ≤ (map W.subtype).range := by
  rintro _ ⟨x, rfl⟩
  refine ⟨map (f.codRestrict W h) x, ?_⟩
  have h1 := map_comp_map (f.codRestrict W h) W.subtype
  rw [LinearMap.subtype_comp_codRestrict] at h1
  exact DFunLike.congr_fun h1 x

/-- The projection to the degree `j` is natural. -/
theorem toExteriorPower_map (f : M →ₗ[R] N) (j : ℕ) (x : ExteriorAlgebra R M) :
    toExteriorPower R N j (map f x) = exteriorPower.map j f (toExteriorPower R M j x) := by
  induction x using DirectSum.Decomposition.inductionOn (fun i : ℕ => ⋀[R]^i M) with
  | zero => simp only [map_zero]
  | @homogeneous i x =>
    rw [← exteriorPower.coe_map]
    rcases eq_or_ne i j with rfl | h
    · rw [toExteriorPower_coe, toExteriorPower_coe]
    · rw [toExteriorPower_coe_of_ne _ _ h, toExteriorPower_coe_of_ne _ _ h, map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- An element of degree `j` is in the image of `Λ(f)` iff it is in the image of `Λ^j(f)`. -/
theorem coe_mem_range_map_iff {f : M →ₗ[R] N} {j : ℕ} {x : ⋀[R]^j N} :
    (x : ExteriorAlgebra R N) ∈ (map f).range ↔ x ∈ LinearMap.range (exteriorPower.map j f) := by
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨toExteriorPower R M j y, ?_⟩
    rw [← toExteriorPower_map]
    exact (congrArg (toExteriorPower R N j) hy).trans (toExteriorPower_coe _ _ _ _)
  · rintro ⟨y, rfl⟩
    exact ⟨y, (exteriorPower.coe_map _ _).symm⟩

/-! ### Vector spaces -/

section Field

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

private theorem mem_range_map_ker {φ : Dual K V} {x : ExteriorAlgebra K V}
    (hx : CliffordAlgebra.contractLeft (Q := 0) φ x = 0) :
    x ∈ (map (LinearMap.ker φ).subtype).range := by
  obtain ⟨v, hv⟩ : ∃ v, ∀ u, φ (u - φ u • v) = 0 := by
    rcases eq_or_ne φ 0 with rfl | h
    · exact ⟨0, by simp⟩
    · obtain ⟨v, hv⟩ := DFunLike.ne_iff.1 h
      rw [LinearMap.zero_apply] at hv
      exact ⟨(φ v)⁻¹ • v, fun u => by simp [hv]⟩
  refine range_map_le_range_map_subtype (f := LinearMap.id - φ.smulRight v) (fun u => hv u)
    ⟨x, ?_⟩
  exact (map_id_sub_smulRight φ v x).trans (by rw [hx, mul_zero, sub_zero])

/-- `x` is annihilated by all contractions `φ i ⌋` iff it comes from `⋂ ker φ i`. -/
theorem mem_range_map_iInf_ker {κ : Type*} [Finite κ] (φ : κ → Dual K V) (x : ExteriorAlgebra K V) :
    (∀ i, CliffordAlgebra.contractLeft (φ i) x = 0) ↔
      x ∈ (map (⨅ i, LinearMap.ker (φ i)).subtype).range := by
  constructor
  · intro hx
    have key (s : Finset κ) : x ∈ (map (⨅ i ∈ s, LinearMap.ker (φ i)).subtype).range := by
      classical
      induction s using Finset.induction_on with
      | empty =>
        refine range_map_le_range_map_subtype (f := LinearMap.id) (by simp) ⟨x, ?_⟩
        exact DFunLike.congr_fun map_id x
      | insert i s _ ih =>
        obtain ⟨y, rfl⟩ := ih
        set W := ⨅ i ∈ s, LinearMap.ker (φ i)
        have h1 := (contractLeft_map _ _ _).symm.trans (hx i)
        have h2 := map_injective_field (Submodule.ker_subtype W) (h1.trans (map_zero _).symm)
        obtain ⟨z, rfl⟩ := mem_range_map_ker h2
        refine range_map_le_range_map_subtype
          (f := W.subtype ∘ₗ (LinearMap.ker (φ i ∘ₗ W.subtype)).subtype) (fun u => ?_) ⟨z, ?_⟩
        · rw [Finset.iInf_insert]
          exact ⟨u.2, u.1.2⟩
        · exact (DFunLike.congr_fun (map_comp_map _ _) z).symm
    have := Fintype.ofFinite κ
    have h1 := key Finset.univ
    have h2 : ⨅ i ∈ Finset.univ, LinearMap.ker (φ i) = ⨅ i, LinearMap.ker (φ i) := by simp
    rwa [h2] at h1
  · rintro ⟨y, rfl⟩ i
    have h : φ i ∘ₗ (⨅ i, LinearMap.ker (φ i)).subtype = 0 :=
      LinearMap.ext fun u => (Submodule.mem_iInf _).1 u.2 i
    exact (contractLeft_map _ _ _).trans (by rw [h, map_zero, LinearMap.zero_apply, map_zero])

/-- For a reflection `s = 1 - φ ⊗ e`, `φ e = 2`: `x` is fixed by `Λ(s)` iff `φ ⌋ x = 0`. -/
theorem map_reflection_eq_self_iff (h2 : (2 : K) ≠ 0) {φ : Dual K V} {e : V} (he : φ e = 2)
    {x : ExteriorAlgebra K V} : map (LinearMap.id - φ.smulRight e) x = x ↔
      CliffordAlgebra.contractLeft (Q := 0) φ x = 0 := by
  rw [map_id_sub_smulRight, sub_eq_self]
  refine ⟨fun h => ?_, fun h => by rw [h, mul_zero]⟩
  have h1 := contractLeft_ι_mul φ e (CliffordAlgebra.contractLeft (Q := 0) φ x)
  rw [h, map_zero, CliffordAlgebra.contractLeft_contractLeft, mul_zero, sub_zero, he] at h1
  exact (smul_eq_zero.1 h1.symm).resolve_left h2

/-- For a reflection `s = 1 - φ ⊗ e`, `φ e = 2`: `Λ(s) x = -x` iff `e ∧ x = 0`. -/
theorem map_reflection_eq_neg_iff (h2 : (2 : K) ≠ 0) {φ : Dual K V} {e : V} (he : φ e = 2)
    {x : ExteriorAlgebra K V} : map (LinearMap.id - φ.smulRight e) x = -x ↔ ι K e * x = 0 := by
  have h1 := contractLeft_ι_mul φ e x
  rw [he] at h1
  rw [map_id_sub_smulRight, sub_eq_iff_eq_add, ← sub_eq_iff_eq_add', sub_neg_eq_add, ← two_smul K]
  constructor
  · intro h
    have h3 : ι K e * ((2 : K) • x) = 0 := by
      rw [h, ← mul_assoc, ι_sq_zero, zero_mul]
    rw [mul_smul_comm] at h3
    exact (smul_eq_zero.1 h3).resolve_left h2
  · intro h
    rw [h, map_zero] at h1
    exact sub_eq_zero.1 h1.symm

end Field

end ExteriorAlgebra

/-! ### The annihilator of a subspace in the exterior powers -/

namespace exteriorPower

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- The `x` in `⋀^j V` with `e ∧ x = 0` for all `e ∈ E`. -/
def annihilator (E : Submodule K V) (j : ℕ) : Submodule K (⋀[K]^j V) where
  carrier := {x | ∀ e ∈ E, ExteriorAlgebra.ι K e * (x : ExteriorAlgebra K V) = 0}
  add_mem' := fun ha hb e he => by
    rw [Submodule.coe_add, mul_add, ha e he, hb e he, add_zero]
  zero_mem' := fun e _ => by rw [ZeroMemClass.coe_zero, mul_zero]
  smul_mem' := fun c x hx e he => by rw [Submodule.coe_smul, mul_smul_comm, hx e he, smul_zero]

theorem mem_annihilator {E : Submodule K V} {j : ℕ} {x : ⋀[K]^j V} :
    x ∈ annihilator E j ↔ ∀ e ∈ E, ExteriorAlgebra.ι K e * (x : ExteriorAlgebra K V) = 0 :=
  Iff.rfl

/-- The zero space annihilates everything. -/
@[simp] theorem annihilator_bot (j : ℕ) : annihilator (⊥ : Submodule K V) j = ⊤ :=
  eq_top_iff.2 fun x _ e he => by rw [(Submodule.mem_bot K).1 he, map_zero, zero_mul]

/-- It is enough to test a set of generators. -/
theorem mem_annihilator_span {s : Set V} {j : ℕ} {x : ⋀[K]^j V} :
    x ∈ annihilator (Submodule.span K s) j ↔
      ∀ e ∈ s, ExteriorAlgebra.ι K e * (x : ExteriorAlgebra K V) = 0 := by
  refine ⟨fun h e he => h e (Submodule.subset_span he), fun h e he => ?_⟩
  induction he using Submodule.span_induction with
  | mem e he => exact h e he
  | zero => rw [map_zero, zero_mul]
  | add a b _ _ ha hb => rw [map_add, add_mul, ha, hb, add_zero]
  | smul c a _ ha => rw [map_smul, smul_mul_assoc, ha, smul_zero]

section Basis

variable {I : Type*} [LinearOrder I] (b : Basis I K V)

private theorem contractLeft_ιMulti_eq_zero {φ : Dual K V} {j : ℕ} {v : Fin j → V}
    (h : ∀ k, φ (v k) = 0) :
    CliffordAlgebra.contractLeft (Q := 0) φ (ExteriorAlgebra.ιMulti K j v) = 0 := by
  induction j with
  | zero =>
    rw [ExteriorAlgebra.ιMulti_zero_apply]
    exact CliffordAlgebra.contractLeft_one _ _
  | succ j ih =>
    rw [ExteriorAlgebra.ιMulti_succ_apply, ExteriorAlgebra.contractLeft_ι_mul, h 0, zero_smul,
      show _ = _ from ih (v := Matrix.vecTail v) fun k => h k.succ, mul_zero, sub_zero]

/-- The operator `b i ∧ (b i)* ⌋` multiplies a product of vectors of the basis by `1` if `b i` is
among them, and by `0` otherwise. -/
private theorem mul_contractLeft_basis (i : I) (j : ℕ) (S : Set.powersetCard I j) :
    ExteriorAlgebra.ι K (b i) * CliffordAlgebra.contractLeft (Q := 0) (b.coord i)
      (b.exteriorPower j S : ExteriorAlgebra K V) =
        if i ∈ (S : Finset I) then (b.exteriorPower j S : ExteriorAlgebra K V) else 0 := by
  rw [basis_apply]
  change _ * CliffordAlgebra.contractLeft (Q := 0) (b.coord i) (ExteriorAlgebra.ιMulti K j
    (b ∘ Set.powersetCard.ofFinEmbEquiv.symm S)) = if _ then ExteriorAlgebra.ιMulti K j
      (b ∘ Set.powersetCard.ofFinEmbEquiv.symm S) else 0
  split_ifs with h
  · obtain ⟨k, hk⟩ := (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem S i).2 h
    have h1 := ExteriorAlgebra.contractLeft_ι_mul (b.coord i) (b i)
      (ExteriorAlgebra.ιMulti K j (b ∘ Set.powersetCard.ofFinEmbEquiv.symm S))
    have h2 := ExteriorAlgebra.ι_mul_prod_list (R := K)
      (b ∘ Set.powersetCard.ofFinEmbEquiv.symm S) k
    rw [Function.comp_apply, hk, ← ExteriorAlgebra.ιMulti_apply] at h2
    rw [h2, map_zero, Basis.coord_apply, Basis.repr_self, Finsupp.single_eq_same, one_smul] at h1
    exact (sub_eq_zero.1 h1.symm).symm
  · rw [contractLeft_ιMulti_eq_zero fun k => ?_, mul_zero]
    rw [Function.comp_apply, Basis.coord_apply, Basis.repr_self, Finsupp.single_eq_of_ne]
    rintro rfl
    exact h ((Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem S _).1 ⟨k, rfl⟩)

variable [Finite I]

/-- `b i ∧ x = 0` iff only products which contain `b i` occur in `x`. -/
theorem ι_basis_mul_eq_zero_iff (i : I) {j : ℕ} (x : ⋀[K]^j V) :
    ExteriorAlgebra.ι K (b i) * (x : ExteriorAlgebra K V) = 0 ↔
      ∀ S : Set.powersetCard I j, i ∉ (S : Finset I) → (b.exteriorPower j).repr x S = 0 := by
  have := Fintype.ofFinite I
  have := Fintype.ofFinite (Set.powersetCard I j)
  have h0 : (x : ExteriorAlgebra K V) =
      ∑ S, (b.exteriorPower j).repr x S • (b.exteriorPower j S : ExteriorAlgebra K V) := by
    conv_lhs => rw [← (b.exteriorPower j).sum_repr x]
    simp
  constructor
  · intro h
    have h1 := ExteriorAlgebra.contractLeft_ι_mul (b.coord i) (b i) (x : ExteriorAlgebra K V)
    rw [h, map_zero, Basis.coord_apply, Basis.repr_self, Finsupp.single_eq_same, one_smul] at h1
    have h2 := (sub_eq_zero.1 h1.symm)
    have h3 : x = ∑ S : Set.powersetCard I j,
        (if i ∈ (S : Finset I) then (b.exteriorPower j).repr x S else 0) • b.exteriorPower j S := by
      refine Subtype.ext (h2.trans ?_)
      conv_lhs => rw [h0]
      simp only [map_sum, map_smul, Finset.mul_sum, mul_smul_comm, mul_contractLeft_basis]
      rw [Submodule.coe_sum]
      refine Finset.sum_congr rfl fun S _ => ?_
      split_ifs <;> simp
    intro S hS
    have h4 := congrArg (fun y => (b.exteriorPower j).repr y S) h3
    simp only [Basis.repr_sum_self] at h4
    rw [h4, ite_eq_right hS]
  · intro h
    rw [h0, Finset.mul_sum]
    refine Finset.sum_eq_zero fun S _ => ?_
    by_cases hS : i ∈ (S : Finset I)
    · have h1 := mul_contractLeft_basis b i j S
      rw [ite_eq_left hS] at h1
      rw [← h1, mul_smul_comm, ← mul_assoc, ExteriorAlgebra.ι_sq_zero, zero_mul, smul_zero]
    · rw [h S hS, zero_smul, mul_zero]

/-- The dimension of the annihilator of a space which is spanned by a part of a basis. -/
theorem finrank_annihilator_span_image [Fintype I] (T : Finset I) (j : ℕ) :
    finrank K (annihilator (Submodule.span K (b '' T)) j) =
      if T.card ≤ j then (Fintype.card I - T.card).choose (j - T.card) else 0 := by
  have h1 : annihilator (Submodule.span K (b '' T)) j =
      (Finsupp.supported K K {S : Set.powersetCard I j | T ⊆ S}).comap
        (b.exteriorPower j).repr.toLinearMap := by
    ext x
    rw [mem_annihilator_span, Set.forall_mem_image, Submodule.mem_comap, Finsupp.mem_supported']
    simp only [ι_basis_mul_eq_zero_iff, Set.mem_ofPred_eq, Finset.not_subset]
    exact ⟨fun h S ⟨i, hi, hS⟩ => h hi S hS, fun h i hi S hS => h S ⟨i, hi, hS⟩⟩
  have := Fintype.ofFinite (Set.powersetCard I j)
  have h2 : annihilator (Submodule.span K (b '' T)) j ≃ₗ[K]
      Finsupp.supported K K {S : Set.powersetCard I j | T ⊆ S} :=
    (LinearEquiv.ofEq _ _ h1).trans
      ((b.exteriorPower j).repr.ofSubmodule' (Finsupp.supported K K _))
  rw [h2.finrank_eq, (Finsupp.supportedEquivFinsupp _).finrank_eq, finrank_finsupp_self,
    Fintype.card_eq_nat_card]
  have h3 : Nat.card {S : Set.powersetCard I j | T ⊆ S} =
      ((Finset.univ.powersetCard j).filter (T ⊆ ·)).card := by
    rw [← Nat.card_eq_finsetCard]
    refine Nat.card_congr ((Equiv.subtypeSubtypeEquivSubtypeInter _ (T ⊆ ·)).trans
      (Equiv.subtypeEquivRight fun S => ?_))
    simp
  rw [h3]
  split_ifs with h
  · exact Finset.card_filter_powersetCard_subset T Finset.univ j (Finset.subset_univ T) h
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro S hS hT
    rw [Finset.mem_powersetCard] at hS
    exact h ((Finset.card_le_card hT).trans hS.2.le)

/-- **The dimension of the annihilator**: `E` of dimension `d` in a space of dimension `n` gives
`binom (n - d) (j - d)` in degree `j ≥ d`, and `0` for `j < d`. -/
theorem finrank_annihilator [FiniteDimensional K V] (E : Submodule K V)
    (j : ℕ) : finrank K (annihilator E j) = if finrank K E ≤ j then
      (finrank K V - finrank K E).choose (j - finrank K E) else 0 := by
  obtain ⟨E', h⟩ := E.exists_isCompl
  let b := (((finBasis K E).prod (finBasis K E')).map (E.prodEquivOfIsCompl E' h)).reindex
    finSumFinEquiv
  have hb (i : Fin (finrank K E)) : b (Fin.castAdd _ i) = finBasis K E i := by simp [b]
  let T : Finset (Fin (finrank K E + finrank K E')) := Finset.univ.map (Fin.castAddEmb _)
  have hT : Submodule.span K (b '' T) = E := by
    have h1 : b '' T = E.subtype '' Set.range (finBasis K E) := by
      ext v
      simp [T, hb]
    rw [h1, Submodule.span_image, (finBasis K E).span_eq, Submodule.map_subtype_top]
  have h2 := finrank_annihilator_span_image b T j
  rwa [hT, Finset.card_map, Finset.card_univ, Fintype.card_fin, ← finrank_eq_card_basis b] at h2

end Basis

/-- In `ℚ ^ 3` the bivectors `x` with `e₀ ∧ x = 0` are a space of dimension two: the `e₀ ∧ v`. -/
example : finrank ℚ (annihilator (Submodule.span ℚ {(Pi.single 0 1 : Fin 3 → ℚ)}) 2) = 2 := by
  have h : finrank ℚ (Submodule.span ℚ {(Pi.single 0 1 : Fin 3 → ℚ)}) = 1 :=
    finrank_span_singleton fun h => by simpa using congrFun h 0
  rw [finrank_annihilator, h, finrank_fin_fun]
  decide

/-- The exchange of the two coordinates of `ℚ ^ 2` is a reflection. It changes the sign of the
bivector `e₀ ∧ e₁`, because `(e₀ - e₁) ∧ e₀ ∧ e₁ = 0`. -/
example : ExteriorAlgebra.map (LinearMap.id -
    ((LinearMap.proj (R := ℚ) (φ := fun _ : Fin 2 => ℚ) 0 - LinearMap.proj 1).smulRight
      (Pi.single 0 1 - Pi.single 1 1)))
      (ExteriorAlgebra.ι ℚ (Pi.single 0 1) * ExteriorAlgebra.ι ℚ (Pi.single 1 1)) =
        -(ExteriorAlgebra.ι ℚ (Pi.single 0 1) * ExteriorAlgebra.ι ℚ (Pi.single 1 1)) := by
  refine (ExteriorAlgebra.map_reflection_eq_neg_iff two_ne_zero (by simp; norm_num)).2 ?_
  rw [map_sub, sub_mul, ← mul_assoc, ExteriorAlgebra.ι_sq_zero, zero_mul, ← mul_assoc,
    ← neg_eq_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap (R := ℚ)
      (Pi.single 1 1 : Fin 2 → ℚ) (Pi.single 0 1)), neg_mul, mul_assoc, ExteriorAlgebra.ι_sq_zero,
    mul_zero, neg_zero, sub_zero]

end exteriorPower
