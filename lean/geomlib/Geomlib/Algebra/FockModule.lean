/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Algebra.HasDegree
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.NoncommRing

/-!
# Modules with creation and annihilation operators

Let `θ a` and `ι a`, for `a` in a finite set `B`, be operators on a module `K` such that the `θ a`
anticommute with each other and have the square zero, the `ι a` have the same properties, and
`ι a * θ b + θ b * ι a = E a b` with a matrix `E` of scalars. If `E` is invertible, `K` is
determined by the submodule `vac ι` of the vectors that are killed by all `ι a`.

## Main definitions

* `Fock.Relations E θ ι`: the relations.
* `Fock.vac ι`: the intersection of the kernels of the `ι a`.
* `Fock.setProd θ S`: the product of the `θ a`, `a ∈ S`, in the order of `B`.
* `Fock.combine F ι`, `Fock.dualOps E ι`: linear combinations of the operators `ι a`.
* `Fock.quad E θ`: the quadratic element `(1 / 2) * ∑ a, ∑ b, E⁻¹ a b • (θ a * θ b)`.

## Main results

* `Fock.fockEquiv`: for `E = 1`, the map `(v_S) ↦ ∑ S, θ_S v_S` is an isomorphism from
  `Finset B → vac ι` to `K`.
* `Fock.vac_eq`, `Fock.gradedEquiv`, `Fock.finrank_eq_choose_mul`: the graded version, for `E = 1`.
  Let the `θ a` have the degree `1`, the `ι a` the degree `-1`, and let `K` be zero outside of the
  degrees `m, …, m + b`, where `b` is the number of the elements of `B`. Then `vac ι` is the part of
  degree `m`, and the rank in degree `m + i` is `b.choose i` times the rank in degree `m`.
* `Fock.Relations.combine`, `Fock.Relations.dualOps`: an invertible matrix `E` can be replaced
  by `1`.
* `Fock.ι_mul_quad`, `Fock.commute_quad`, `Fock.eq_quad`: for an invertible antisymmetric matrix `E`
  over a field of characteristic zero, the commutators of the quadratic element, and its uniqueness
  among the operators of degree `2`.
* `Fock.exists_quad_pow_eq`, `Fock.eq_zero_of_quad_pow_apply`: if `B` has `2 * n` elements, the
  power `n` of the quadratic element is a multiple, not zero, of the product of all `θ a`, and it is
  injective on `vac ι`.
* `Fock.finrank_range_form`: the rank of a form defined with this power.

The example of the exterior algebra is in `Geomlib.Algebra.FockExterior`.
-/

open Finset Module

namespace Fock

variable {R K B : Type*} [CommRing R] [AddCommGroup K] [Module R K]

/-- Operators `θ a` which anticommute and have the square zero, operators `ι a` with the same
properties, and `ι a * θ b + θ b * ι a = E a b`. -/
structure Relations (E : Matrix B B R) (θ ι : B → End R K) : Prop where
  θ_mul_self (a : B) : θ a * θ a = 0
  θ_anticomm (a b : B) : θ a * θ b = -(θ b * θ a)
  ι_mul_self (a : B) : ι a * ι a = 0
  ι_anticomm (a b : B) : ι a * ι b = -(ι b * ι a)
  ι_mul_θ (a b : B) : ι a * θ b = E a b • 1 - θ b * ι a

/-- The vectors that are killed by all operators `ι a`. -/
def vac (ι : B → End R K) : Submodule R K := ⨅ a, LinearMap.ker (ι a)

theorem mem_vac {ι : B → End R K} {v : K} : v ∈ vac ι ↔ ∀ a, ι a v = 0 := by
  simp [vac, Submodule.mem_iInf]

/-- The product of the operators `F a` for the elements `a` of a list. -/
def listProd (F : B → End R K) (l : List B) : End R K := (l.map F).prod

@[simp] theorem listProd_nil (F : B → End R K) : listProd F [] = 1 := rfl

@[simp] theorem listProd_cons (F : B → End R K) (a : B) (l : List B) :
    listProd F (a :: l) = F a * listProd F l := by simp [listProd]

@[simp] theorem listProd_append (F : B → End R K) (l l' : List B) :
    listProd F (l ++ l') = listProd F l * listProd F l' := by simp [listProd]

section Products

variable {F : B → End R K}

/-- An operator that anticommutes with the factors of a product and kills `x` kills the product
applied to `x`. -/
theorem apply_listProd_eq_zero {T : End R K} {l : List B} (hT : ∀ b ∈ l, T * F b = -(F b * T))
    {x : K} (hx : T x = 0) : T (listProd F l x) = 0 := by
  induction l with
  | nil => simpa using hx
  | cons b l ih =>
    rw [listProd_cons, mul_apply_eq_comp, ← mul_apply_eq_comp, hT b (by simp), LinearMap.neg_apply,
      mul_apply_eq_comp, ih fun c hc => hT c (by simp [hc]), map_zero, neg_zero]

/-- A product with a factor that kills `x` kills `x`, if the factors anticommute. -/
theorem listProd_apply_eq_zero (hF : ∀ a b, F a * F b = -(F b * F a)) {a : B} {l : List B}
    (ha : a ∈ l) {x : K} (hx : F a x = 0) : listProd F l x = 0 := by
  induction l with
  | nil => simp at ha
  | cons b l ih =>
    rw [listProd_cons, mul_apply_eq_comp]
    rcases List.mem_cons.1 ha with rfl | h
    · exact apply_listProd_eq_zero (fun c _ => hF a c) hx
    · rw [ih h, map_zero]

/-- A product of anticommuting operators with the square zero is zero if a factor is repeated. -/
theorem listProd_eq_zero (hF : ∀ a b, F a * F b = -(F b * F a)) (h0 : ∀ a, F a * F a = 0)
    {l : List B} (hl : ¬l.Nodup) : listProd F l = 0 := by
  induction l with
  | nil => simp at hl
  | cons b l ih =>
    rw [listProd_cons]
    by_cases hb : b ∈ l
    · ext x
      obtain ⟨s, t, rfl⟩ := List.append_of_mem hb
      have h1 : F b (listProd F t x) = F b (listProd F t x) := rfl
      rw [mul_apply_eq_comp, listProd_append, mul_apply_eq_comp, LinearMap.zero_apply]
      refine apply_listProd_eq_zero (fun c _ => hF b c) ?_
      rw [listProd_cons, ← mul_apply_eq_comp, ← mul_assoc, h0, zero_mul, LinearMap.zero_apply]
    · rw [ih fun h => hl (List.nodup_cons.2 ⟨hb, h⟩), mul_zero]

/-- A permutation of the factors changes a product of anticommuting operators at most by a sign. -/
theorem exists_listProd_perm (hF : ∀ a b, F a * F b = -(F b * F a)) {l l' : List B}
    (h : l.Perm l') : ∃ ε : ℤˣ, listProd F l = (ε : ℤ) • listProd F l' := by
  induction h with
  | nil => exact ⟨1, by simp⟩
  | cons a _ ih =>
    obtain ⟨ε, h⟩ := ih
    exact ⟨ε, by rw [listProd_cons, listProd_cons, h, mul_smul_comm]⟩
  | swap a b l =>
    refine ⟨-1, ?_⟩
    simp only [listProd_cons, ← mul_assoc]
    rw [hF b a]
    simp
  | trans _ _ ih₁ ih₂ =>
    obtain ⟨ε₁, h₁⟩ := ih₁
    obtain ⟨ε₂, h₂⟩ := ih₂
    exact ⟨ε₁ * ε₂, by rw [h₁, h₂, smul_smul, Units.val_mul]⟩

/-- A sum of anticommuting operators with the square zero has the square zero. -/
theorem sum_mul_sum_self (hF : ∀ a b, F a * F b = -(F b * F a)) (h0 : ∀ a, F a * F a = 0)
    (s : Finset B) : (∑ a ∈ s, F a) * ∑ a ∈ s, F a = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h1 : F a * ∑ b ∈ s, F b = -((∑ b ∈ s, F b) * F a) := by
      rw [mul_sum, sum_mul, ← sum_neg_distrib]; exact sum_congr rfl fun b _ => hF a b
    rw [sum_insert ha, add_mul, mul_add, mul_add, h0, ih, h1]
    abel

end Products

/-! ### The decomposition of the module -/

section Decomposition

variable [LinearOrder B] {θ ι : B → End R K}

/-- The product of the operators `F a`, `a ∈ S`, in the order of `B`. -/
def setProd (F : B → End R K) (S : Finset B) : End R K := listProd F (S.sort (· ≤ ·))

@[simp] theorem setProd_empty (F : B → End R K) : setProd F ∅ = 1 := by simp [setProd]

variable (H : Relations 1 θ ι)
include H

/-- On a vacuum vector the product of the `ι a` in the opposite order inverts the product of the
`θ a`. -/
theorem listProd_reverse_listProd {l : List B} (hl : l.Nodup) {v : K} (hv : v ∈ vac ι) :
    listProd ι l.reverse (listProd θ l v) = v := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨ha, hl⟩ := List.nodup_cons.1 hl
    have h0 : ι a (listProd θ l v) = 0 := by
      refine apply_listProd_eq_zero (fun b hb => ?_) (mem_vac.1 hv a)
      rw [H.ι_mul_θ, Matrix.one_apply_ne (by rintro rfl; exact ha hb), zero_smul, zero_sub]
    have h1 : ι a (θ a (listProd θ l v)) = listProd θ l v := by
      rw [← mul_apply_eq_comp, H.ι_mul_θ, Matrix.one_apply_eq, one_smul, LinearMap.sub_apply,
        one_apply_eq_self, mul_apply_eq_comp, h0, map_zero, sub_zero]
    rw [List.reverse_cons, listProd_append, listProd_cons, listProd_cons, listProd_nil, mul_one,
      mul_apply_eq_comp, mul_apply_eq_comp, h1, ih hl]

theorem listProd_reverse_setProd {S : Finset B} {v : K} (hv : v ∈ vac ι) :
    listProd ι (S.sort (· ≤ ·)).reverse (setProd θ S v) = v :=
  listProd_reverse_listProd H (sort_nodup _ _) hv

/-- If `S` is not contained in `T`, the product of the `ι a`, `a ∈ S`, kills `θ_T v`. -/
theorem listProd_reverse_setProd_of_not_subset {S T : Finset B} (hST : ¬S ⊆ T) {v : K}
    (hv : v ∈ vac ι) : listProd ι (S.sort (· ≤ ·)).reverse (setProd θ T v) = 0 := by
  obtain ⟨a, ha, haT⟩ := not_subset.1 hST
  refine listProd_apply_eq_zero H.ι_anticomm (a := a) (by simpa using ha) ?_
  refine apply_listProd_eq_zero (fun b hb => ?_) (mem_vac.1 hv a)
  rw [H.ι_mul_θ, Matrix.one_apply_ne (by rintro rfl; exact haT (by simpa using hb)), zero_smul,
    zero_sub]

theorem exists_setProd_mul (S : Finset B) {a : B} (ha : a ∉ S) :
    ∃ ε : ℤˣ, setProd θ S * θ a = (ε : ℤ) • setProd θ (insert a S) := by
  have h : (S.sort (· ≤ ·) ++ [a]).Perm ((insert a S).sort (· ≤ ·)) := by
    refine (List.perm_ext_iff_of_nodup ?_ (sort_nodup _ _)).2 fun b => by simp [or_comm]
    exact List.nodup_append.2 ⟨sort_nodup _ _, by simp, by
      intro x hx y hy hxy; simp at hx hy; subst hy; exact ha (hxy ▸ hx)⟩
  obtain ⟨ε, hε⟩ := exists_listProd_perm (F := θ) H.θ_anticomm h
  exact ⟨ε, by simpa [setProd] using hε⟩

private theorem exists_sum_aux (T : Finset B) (x : K) :
    ∃ v : Finset B → K, (∀ S, ∀ a ∈ T, ι a (v S) = 0) ∧
      x = ∑ S ∈ T.powerset, setProd θ S (v S) := by
  induction T using Finset.induction_on with
  | empty => exact ⟨fun _ => x, by simp, by simp⟩
  | insert a T ha ih =>
    obtain ⟨v, hv, hx⟩ := ih
    choose! ε hε using fun S (hS : a ∉ S) => exists_setProd_mul H S hS
    refine ⟨fun S => if a ∈ S then (ε (S.erase a) : ℤ) • ι a (v (S.erase a)) else ι a (θ a (v S)),
      fun S b hb => ?_, ?_⟩
    · have haa (y : K) : ι a (ι a y) = 0 := by
        rw [← mul_apply_eq_comp, H.ι_mul_self, LinearMap.zero_apply]
      have hbb (hbT : b ∈ T) (y : K) (hy : ι b y = 0) : ι b (ι a y) = 0 := by
        rw [← mul_apply_eq_comp, H.ι_anticomm, LinearMap.neg_apply, mul_apply_eq_comp, hy, map_zero,
          neg_zero]
      dsimp only
      rcases mem_insert.1 hb with rfl | hbT
      · split_ifs <;> simp [haa]
      · split_ifs
        · rw [map_zsmul, hbb hbT _ (hv _ b hbT), smul_zero]
        · refine hbb hbT _ ?_
          rw [← mul_apply_eq_comp, H.ι_mul_θ, Matrix.one_apply_ne (by rintro rfl; exact ha hbT),
            zero_smul, zero_sub, LinearMap.neg_apply, mul_apply_eq_comp, hv _ b hbT, map_zero,
            neg_zero]
    · rw [sum_powerset_insert ha, ← sum_add_distrib, hx]
      refine sum_congr rfl fun S hS => ?_
      have haS : a ∉ S := fun h => ha (mem_powerset.1 hS h)
      dsimp only
      rw [ite_eq_right haS, ite_eq_left (mem_insert_self a S), erase_insert haS, map_zsmul,
        ← LinearMap.smul_apply, ← hε S haS, mul_apply_eq_comp, ← map_add]
      congr 1
      rw [← mul_apply_eq_comp (ι a), H.ι_mul_θ, Matrix.one_apply_eq, one_smul, LinearMap.sub_apply,
        one_apply_eq_self, mul_apply_eq_comp, sub_add_cancel]

variable [Fintype B]

/-- Every vector is a sum of the vectors `θ_S v_S` with vacuum vectors `v_S`. -/
theorem exists_sum (x : K) : ∃ v : Finset B → vac ι, x = ∑ S, setProd θ S (v S) := by
  obtain ⟨v, hv, hx⟩ := exists_sum_aux H univ x
  exact ⟨fun S => ⟨v S, mem_vac.2 fun a => hv S a (mem_univ a)⟩, by rw [hx, powerset_univ]⟩

/-- The vectors `v_S` are determined by the sum. -/
theorem eq_zero_of_sum_eq_zero {v : Finset B → vac ι} (hv : ∑ S, setProd θ S (v S : K) = 0) :
    v = 0 := by
  classical
  by_contra h
  obtain ⟨S₀, hS₀, hmax⟩ := exists_max_image {S | v S ≠ 0} (fun S => #S) (by
    obtain ⟨S, hS⟩ := Function.ne_iff.1 h
    exact ⟨S, by simpa using hS⟩)
  have hS₀' : v S₀ ≠ 0 := by simpa using hS₀
  refine hS₀' (Subtype.ext ?_)
  have h1 := congrArg (listProd ι (S₀.sort (· ≤ ·)).reverse) hv
  rw [map_sum, map_zero, sum_eq_single_of_mem S₀ (mem_univ _),
    listProd_reverse_setProd H (v S₀).2] at h1
  · exact h1
  · intro S _ hS
    by_cases h0 : v S = 0
    · simp [h0]
    refine listProd_reverse_setProd_of_not_subset H (fun hsub => hS ?_) (v S).2
    exact (eq_of_subset_of_card_le hsub (hmax S (by simpa using h0))).symm

omit H in
/-- The map `(v_S) ↦ ∑ S, θ_S v_S`, for families of vectors of a submodule. -/
noncomputable def sumMap (θ : B → End R K) (W : Submodule R K) : (Finset B → W) →ₗ[R] K :=
  ∑ S, (setProd θ S ∘ₗ W.subtype) ∘ₗ LinearMap.proj S

omit H in
theorem sumMap_apply (W : Submodule R K) (v : Finset B → W) :
    sumMap θ W v = ∑ S, setProd θ S (v S : K) := by simp [sumMap]

omit H in
theorem sumMap_single (W : Submodule R K) (S : Finset B) (w : W) :
    sumMap θ W (Pi.single S w) = setProd θ S (w : K) := by
  rw [sumMap_apply, sum_eq_single_of_mem S (mem_univ _) fun T _ hT => by
    rw [Pi.single_eq_of_ne hT, Submodule.coe_zero, map_zero], Pi.single_eq_same]

theorem bijective_sumMap : Function.Bijective (sumMap θ (vac ι)) :=
  ⟨(injective_iff_map_eq_zero _).2 fun v hv => eq_zero_of_sum_eq_zero H (by rwa [← sumMap_apply]),
    fun x => by obtain ⟨v, rfl⟩ := exists_sum H x; exact ⟨v, sumMap_apply _ v⟩⟩

/-- **The structure theorem.** `(v_S) ↦ ∑ S, θ_S v_S` is an isomorphism from the families of vacuum
vectors, indexed by the subsets of `B`, to the module. -/
noncomputable def fockEquiv : (Finset B → vac ι) ≃ₗ[R] K :=
  LinearEquiv.ofBijective (sumMap θ (vac ι)) (bijective_sumMap H)

theorem fockEquiv_apply (v : Finset B → vac ι) :
    fockEquiv H v = ∑ S, setProd θ S (v S : K) := sumMap_apply _ v

/-- The rank of the module is `2 ^ b` times the rank of the space of vacuum vectors, where `b` is
the number of the operators `θ a`. -/
theorem finrank_eq_two_pow_mul [StrongRankCondition R] [Module.Free R (vac ι)]
    [Module.Finite R (vac ι)] : finrank R K = 2 ^ Fintype.card B * finrank R (vac ι) := by
  rw [← (fockEquiv H).finrank_eq, finrank_pi_fintype, sum_const, card_univ, Fintype.card_finset,
    smul_eq_mul]

/-- If a submodule `W` of vacuum vectors generates the module under the operators `θ a`, it contains
all vacuum vectors. -/
theorem vac_eq_of_forall {W : Submodule R K} (hW : W ≤ vac ι)
    (h : ∀ U : Submodule R K, W ≤ U → (∀ a, ∀ x ∈ U, θ a x ∈ U) → U = ⊤) : vac ι = W := by
  refine le_antisymm (fun x hx => ?_) hW
  have h1 : LinearMap.range (sumMap θ W) = ⊤ := by
    have hmem (S : Finset B) (w : W) : setProd θ S (w : K) ∈ LinearMap.range (sumMap θ W) :=
      ⟨Pi.single S w, sumMap_single W S w⟩
    refine h _ (fun w hw => by simpa using hmem ∅ ⟨w, hw⟩) ?_
    rintro a _ ⟨w, rfl⟩
    rw [sumMap_apply, map_sum]
    refine sum_mem fun S _ => ?_
    rw [← mul_apply_eq_comp, setProd, ← listProd_cons]
    by_cases ha : a ∈ S
    · rw [listProd_eq_zero H.θ_anticomm H.θ_mul_self fun hn => (List.nodup_cons.1 hn).1 (by simpa),
        LinearMap.zero_apply]
      exact zero_mem _
    · obtain ⟨ε, hε⟩ := exists_listProd_perm (F := θ) H.θ_anticomm
        (l := a :: S.sort (· ≤ ·)) (l' := (insert a S).sort (· ≤ ·))
        ((List.perm_ext_iff_of_nodup (List.nodup_cons.2 ⟨by simpa, sort_nodup _ _⟩)
          (sort_nodup _ _)).2 fun b => by simp)
      rw [hε, LinearMap.smul_apply]
      exact zsmul_mem (hmem _ _) _
  obtain ⟨w, hw⟩ := LinearMap.range_eq_top.1 h1 x
  have h2 : (fun S => ⟨w S, hW (w S).2⟩ : Finset B → vac ι) = Pi.single ∅ ⟨x, hx⟩ := by
    refine (bijective_sumMap H).injective ?_
    rw [sumMap_single, sumMap_apply]
    simpa [sumMap_apply] using hw
  have h3 : (w ∅ : K) = x := by simpa using congrArg Subtype.val (congrFun h2 ∅)
  exact h3 ▸ (w ∅).2

end Decomposition

/-! ### Graded modules -/

section Graded

variable [LinearOrder B] [Fintype B] {θ ι : B → End R K} {𝒦 : ℤ → Submodule R K}

omit [Fintype B] in
theorem setProd_mem (hθ : ∀ a, LinearMap.HasDegree 𝒦 𝒦 1 (θ a)) (S : Finset B) {j : ℤ} {x : K}
    (hx : x ∈ 𝒦 j) : setProd θ S x ∈ 𝒦 (j + #S) := by
  have h (l : List B) : listProd θ l x ∈ 𝒦 (j + l.length) := by
    induction l with
    | nil => simpa using hx
    | cons a l ih =>
      rw [listProd_cons, mul_apply_eq_comp]
      convert hθ a _ _ ih using 2
      rw [List.length_cons]; push_cast; ring
  simpa [setProd] using h (S.sort (· ≤ ·))

variable [DirectSum.Decomposition 𝒦]

variable (H : Relations 1 θ ι) {m : ℤ}
include H

/-- Let `K` be graded, `θ a` of degree `1` and `ι a` of degree `-1`, and let `K` be zero in the
degrees `< m` and in the degrees `> m + b`, where `b` is the number of the operators `θ a`. Then the
vacuum vectors are the elements of degree `m`. -/
theorem vac_eq (hθ : ∀ a, LinearMap.HasDegree 𝒦 𝒦 1 (θ a))
    (hι : ∀ a, LinearMap.HasDegree 𝒦 𝒦 (-1) (ι a)) (hlow : ∀ j < m, 𝒦 j = ⊥)
    (hhigh : ∀ j, m + Fintype.card B < j → 𝒦 j = ⊥) : vac ι = 𝒦 m := by
  refine le_antisymm (fun v hv => ?_) fun v hv => mem_vac.2 fun a => ?_
  · have h0 (j : ℤ) (hj : j ≠ m) : (DirectSum.decompose 𝒦 v j : K) = 0 := by
      have hmem := (DirectSum.decompose 𝒦 v j).2
      rcases lt_or_gt_of_ne hj with hj | hj
      · exact (Submodule.mem_bot R).1 ((hlow j hj).le hmem)
      · have hvac : (DirectSum.decompose 𝒦 v j : K) ∈ vac ι := mem_vac.2 fun a => by
          rw [← (hι a).decompose_apply, mem_vac.1 hv a]; simp
        have h1 := setProd_mem hθ univ hmem
        rw [hhigh _ (by rw [card_univ]; omega), Submodule.mem_bot] at h1
        rw [← listProd_reverse_setProd H (S := univ) hvac, h1, map_zero]
    have h1 : v = DirectSum.decompose 𝒦 v m := by
      classical
      conv_lhs => rw [← DirectSum.sum_support_decompose 𝒦 v]
      refine sum_eq_single m (fun j _ hj => h0 j hj) fun hm => ?_
      simpa using hm
    rw [h1]
    exact (DirectSum.decompose 𝒦 v m).2
  · simpa [hlow (m + -1) (by omega)] using hι a m v hv

omit H [DirectSum.Decomposition 𝒦] in
/-- The map `(v_S) ↦ ∑ S, θ_S v_S`, where `S` runs over the subsets with `i` elements and `v_S` has
the degree `m`. -/
noncomputable def gradedSumMap (hθ : ∀ a, LinearMap.HasDegree 𝒦 𝒦 1 (θ a)) (m : ℤ) (i : ℕ) :
    ({S : Finset B // #S = i} → 𝒦 m) →ₗ[R] 𝒦 (m + i) :=
  (∑ S : {S : Finset B // #S = i}, (setProd θ S.1 ∘ₗ (𝒦 m).subtype) ∘ₗ LinearMap.proj S).codRestrict
    (𝒦 (m + i)) fun v => by
      rw [LinearMap.sum_apply]
      exact sum_mem fun S _ => by simpa [S.2] using setProd_mem hθ S.1 (v S).2

omit H [DirectSum.Decomposition 𝒦] in
theorem gradedSumMap_apply (hθ : ∀ a, LinearMap.HasDegree 𝒦 𝒦 1 (θ a)) (m : ℤ) (i : ℕ)
    (v : {S : Finset B // #S = i} → 𝒦 m) :
    (gradedSumMap hθ m i v : K) = ∑ S, setProd θ S.1 (v S : K) := by simp [gradedSumMap]

theorem bijective_gradedSumMap (hθ : ∀ a, LinearMap.HasDegree 𝒦 𝒦 1 (θ a)) (hvac : vac ι = 𝒦 m)
    (i : ℕ) : Function.Bijective (gradedSumMap hθ m i) := by
  constructor
  · refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    have hv' := (gradedSumMap_apply hθ m i v).symm.trans (congrArg Subtype.val hv)
    let w : Finset B → vac ι := fun S =>
      if h : #S = i then ⟨v ⟨S, h⟩, hvac.ge (v ⟨S, h⟩).2⟩ else 0
    have hw : w = 0 := by
      refine eq_zero_of_sum_eq_zero H ?_
      rw [← sum_filter_of_ne (p := fun S => #S = i) fun S _ h => by
        by_contra h'; exact h (by simp [w, h'])]
      rw [sum_subtype _ (p := fun S : Finset B => #S = i) (by simp)]
      rw [Submodule.coe_zero] at hv'
      rw [← hv']
      exact sum_congr rfl fun S _ => by simp [w, S.2]
    ext S
    have := congrArg Subtype.val (congrFun hw S.1)
    simpa [w, S.2] using this
  · rintro ⟨x, hx⟩
    obtain ⟨w, hw⟩ := exists_sum H x
    refine ⟨fun S => ⟨w S.1, hvac.le (w S.1).2⟩, Subtype.ext ?_⟩
    rw [gradedSumMap_apply]
    have hmem (S : Finset B) : setProd θ S (w S : K) ∈ 𝒦 (m + #S) :=
      setProd_mem hθ S (hvac.le (w S).2)
    change _ = x
    rw [← DirectSum.decompose_of_mem_same 𝒦 hx]
    conv_rhs => rw [hw]
    rw [DirectSum.decompose_sum, DirectSum.sum_apply, Submodule.coe_sum,
      ← sum_filter_of_ne (p := fun S => #S = i) fun S _ h => by
        by_contra h'; exact h (DirectSum.decompose_of_mem_ne 𝒦 (hmem S) (by omega)),
      sum_subtype _ (p := fun S : Finset B => #S = i) (by simp)]
    exact sum_congr rfl fun S _ => (DirectSum.decompose_of_mem_same 𝒦 (by
      have := hmem S.1; rwa [S.2] at this)).symm

/-- In the situation of `vac_eq` the elements of degree `m + i` are the sums of the `θ_S v_S`,
where `S` runs over the subsets with `i` elements and `v_S` has the degree `m`. -/
noncomputable def gradedEquiv (hθ : ∀ a, LinearMap.HasDegree 𝒦 𝒦 1 (θ a)) (hvac : vac ι = 𝒦 m)
    (i : ℕ) : ({S : Finset B // #S = i} → 𝒦 m) ≃ₗ[R] 𝒦 (m + i) :=
  LinearEquiv.ofBijective _ (bijective_gradedSumMap H hθ hvac i)

/-- The rank in degree `m + i` is a binomial coefficient times the rank in degree `m`. -/
theorem finrank_eq_choose_mul [StrongRankCondition R] [Module.Free R (𝒦 m)]
    [Module.Finite R (𝒦 m)] (hθ : ∀ a, LinearMap.HasDegree 𝒦 𝒦 1 (θ a)) (hvac : vac ι = 𝒦 m)
    (i : ℕ) : finrank R (𝒦 (m + i)) = (Fintype.card B).choose i * finrank R (𝒦 m) := by
  rw [← (gradedEquiv H hθ hvac i).finrank_eq, finrank_pi_fintype, sum_const, card_univ,
    Fintype.card_finset_len, smul_eq_mul]

end Graded

/-! ### Change of the operators `ι a` -/

section ChangeBasis

variable [Fintype B] [DecidableEq B] {E : Matrix B B R} {θ ι : B → End R K}

/-- The operators `∑ a, F c a • ι a`. -/
def combine (F : Matrix B B R) (ι : B → End R K) (c : B) : End R K := ∑ a, F c a • ι a

omit [DecidableEq B] in
/-- If the operators `ι a` are replaced by the linear combinations with the matrix `F`, the matrix
`E` of the anticommutators is replaced by `F * E`. -/
theorem Relations.combine (H : Relations E θ ι) (F : Matrix B B R) :
    Relations (F * E) θ (combine F ι) where
  θ_mul_self := H.θ_mul_self
  θ_anticomm := H.θ_anticomm
  ι_anticomm a b := by
    simp only [Fock.combine, sum_mul, mul_sum, smul_mul_smul_comm]
    rw [sum_comm, ← sum_neg_distrib]
    refine sum_congr rfl fun c _ => ?_
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun d _ => ?_
    rw [H.ι_anticomm, smul_neg, mul_comm]
  ι_mul_self a := sum_mul_sum_self (F := fun c => F a c • ι c)
    (fun c d => by rw [smul_mul_smul_comm, smul_mul_smul_comm, H.ι_anticomm, smul_neg, mul_comm])
    (fun c => by rw [smul_mul_smul_comm, H.ι_mul_self, smul_zero]) univ
  ι_mul_θ a b := by
    have h (c : B) : (F a c • ι c) * θ b = (F a c * E c b) • 1 - θ b * (F a c • ι c) := by
      rw [smul_mul_assoc, H.ι_mul_θ, smul_sub, smul_smul, mul_smul_comm]
    rw [Fock.combine, sum_mul, sum_congr rfl fun c _ => h c, sum_sub_distrib, ← sum_smul, ← mul_sum,
      ← Matrix.mul_apply]

/-- The operators `∑ a, E⁻¹ c a • ι a`. -/
noncomputable def dualOps (E : Matrix B B R) (ι : B → End R K) : B → End R K := combine E⁻¹ ι

/-- If the matrix of the anticommutators `ι a * θ b + θ b * ι a` is invertible, the operators `ι a`
can be replaced by linear combinations such that it becomes the identity matrix. -/
theorem Relations.dualOps (H : Relations E θ ι) (hE : IsUnit E.det) :
    Relations 1 θ (dualOps E ι) := Matrix.nonsing_inv_mul _ hE ▸ H.combine E⁻¹

/-- Linear combinations with an invertible matrix have the same vacuum vectors. -/
theorem vac_combine {F : Matrix B B R} (hF : IsUnit F.det) : vac (combine F ι) = vac ι := by
  ext v
  simp only [mem_vac]
  constructor
  · intro h a
    have h1 : ι a = ∑ c, F⁻¹ a c • combine F ι c := by
      simp only [combine, smul_sum, smul_smul]
      rw [sum_comm]
      simp only [← sum_smul, ← Matrix.mul_apply, Matrix.nonsing_inv_mul _ hF, Matrix.one_apply,
        ite_smul, one_smul, zero_smul, sum_ite_eq, mem_univ, ite_true]
    rw [h1, LinearMap.sum_apply]
    exact sum_eq_zero fun c _ => by rw [LinearMap.smul_apply, h c, smul_zero]
  · intro h a
    rw [combine, LinearMap.sum_apply]
    exact sum_eq_zero fun c _ => by rw [LinearMap.smul_apply, h c, smul_zero]

theorem vac_dualOps (hE : IsUnit E.det) : vac (dualOps E ι) = vac ι :=
  vac_combine (Matrix.isUnit_nonsing_inv_det E hE)

end ChangeBasis

/-! ### The quadratic element -/

section Quadratic

variable {k : Type*} [Field k] [Module k K] [Fintype B] [DecidableEq B]
  {E : Matrix B B k} {θ ι : B → End k K}

/-- The element `(1 / 2) * ∑ a, ∑ b, E⁻¹ a b • (θ a * θ b)`. It is normalized such that the
commutator `ι c * quad E θ - quad E θ * ι c` is `θ c`, if `E` is antisymmetric and invertible, see
`ι_mul_quad`. -/
noncomputable def quad (E : Matrix B B k) (θ : B → End k K) : End k K :=
  (2⁻¹ : k) • ∑ a, ∑ b, E⁻¹ a b • (θ a * θ b)

variable (H : Relations E θ ι)
include H

theorem commute_quad (c : B) : Commute (quad E θ) (θ c) := by
  refine Commute.smul_left (Commute.sum_left _ _ _ fun a _ => Commute.sum_left _ _ _ fun b _ =>
    Commute.smul_left ?_ _) _
  rw [commute_iff_eq, mul_assoc, H.θ_anticomm b c, mul_neg, ← mul_assoc, H.θ_anticomm a c, neg_mul,
    neg_neg, mul_assoc]

section CharZero

variable [CharZero k]

/-- If the matrix `E` is antisymmetric and invertible, the commutator of `ι c` with the quadratic
element is `θ c`. -/
theorem ι_mul_quad (hE : IsUnit E.det) (hEt : E.transpose = -E) (c : B) :
    ι c * quad E θ = quad E θ * ι c + θ c := by
  have h1 (a b : B) : ι c * (θ a * θ b) = θ a * θ b * ι c + (E c a • θ b - E c b • θ a) := by
    rw [← mul_assoc, H.ι_mul_θ, sub_mul, mul_assoc (θ a), H.ι_mul_θ, smul_mul_assoc, one_mul,
      mul_sub, mul_smul_comm, mul_one, mul_assoc (θ a)]
    abel
  have h2 : ∑ a, ∑ b, E⁻¹ a b • (E c a • θ b) = θ c := by
    rw [sum_comm]
    simp only [smul_smul, mul_comm (E⁻¹ _ _), ← sum_smul, ← Matrix.mul_apply,
      Matrix.mul_nonsing_inv _ hE, Matrix.one_apply, ite_smul, one_smul, zero_smul, sum_ite_eq,
      mem_univ, ite_true]
  have h3 : ∑ a, ∑ b, E⁻¹ a b • (E c b • θ a) = -θ c := by
    have h4 (b : B) : E c b = -E b c := by
      have := congrFun (congrFun hEt b) c
      simpa [Matrix.transpose_apply] using this
    simp only [h4, neg_smul, smul_neg, sum_neg_distrib, smul_smul, ← sum_smul, ← Matrix.mul_apply,
      Matrix.nonsing_inv_mul _ hE, Matrix.one_apply, ite_smul, one_smul, zero_smul, sum_ite_eq',
      mem_univ, ite_true]
  have h5 : ι c * ∑ a, ∑ b, E⁻¹ a b • (θ a * θ b) =
      (∑ a, ∑ b, E⁻¹ a b • (θ a * θ b)) * ι c + (2 : k) • θ c := by
    simp only [mul_sum, sum_mul, mul_smul_comm, h1, smul_add, smul_sub, smul_mul_assoc,
      sum_add_distrib, sum_sub_distrib, h2, h3]
    module
  rw [quad, mul_smul_comm, h5, smul_add, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul,
    smul_mul_assoc]

theorem ι_mul_quad_pow (hE : IsUnit E.det) (hEt : E.transpose = -E) (c : B) (j : ℕ) :
    ι c * quad E θ ^ (j + 1) = quad E θ ^ (j + 1) * ι c + ((j : k) + 1) • (θ c * quad E θ ^ j) := by
  induction j with
  | zero => simp [ι_mul_quad H hE hEt]
  | succ j ih =>
    have hc := ((commute_quad H c).pow_left (j + 1)).eq
    rw [pow_succ _ (j + 1), ← mul_assoc, ih, add_mul, mul_assoc _ (ι c), ι_mul_quad H hE hEt,
      mul_add, hc, smul_mul_assoc, mul_assoc (θ c), ← pow_succ, ← mul_assoc]
    push_cast
    module

omit H [CharZero k] in
/-- If a subspace of operators contains all products of `N` operators `θ a`, it contains the
products of `N - 2 * j` such operators with the power `j` of the quadratic element. -/
theorem listProd_mul_quad_pow_mem {W : Submodule k (End k K)} {N : ℕ}
    (hW : ∀ l : List B, l.length = N → listProd θ l ∈ W) (j : ℕ) (l : List B)
    (hl : l.length + 2 * j = N) : listProd θ l * quad E θ ^ j ∈ W := by
  induction j generalizing l with
  | zero => simpa using hW l (by omega)
  | succ j ih =>
    rw [pow_succ', ← mul_assoc, quad, mul_smul_comm, smul_mul_assoc]
    refine W.smul_mem _ ?_
    simp only [mul_sum, sum_mul, mul_smul_comm, smul_mul_assoc]
    refine sum_mem fun a _ => sum_mem fun b _ => W.smul_mem _ ?_
    have := ih (l ++ [a, b]) (by simp; omega)
    simpa [quad] using this

omit [CharZero k] [Fintype B] [DecidableEq B] in
private theorem move_ι {c : B} {x : K} {N : ℕ}
    (hx : ∀ l : List B, l.length = N → listProd θ l x = 0) (l p : List B)
    (hl : p.length + l.length = N + 1) :
    listProd θ p (ι c (listProd θ l x)) = (-1 : k) ^ l.length • listProd θ (p ++ l) (ι c x) := by
  induction l generalizing p with
  | nil => simp
  | cons a l ih =>
    have h1 : ι c (θ a (listProd θ l x)) = E c a • listProd θ l x - θ a (ι c (listProd θ l x)) := by
      rw [← mul_apply_eq_comp, H.ι_mul_θ]; simp
    have h2 : listProd θ p (listProd θ l x) = 0 := by
      rw [← mul_apply_eq_comp, ← listProd_append]
      exact hx _ (by simp at hl ⊢; omega)
    have h3 := ih (p ++ [a]) (by simp at hl ⊢; omega)
    rw [listProd_append, listProd_cons, listProd_nil, mul_one, mul_apply_eq_comp] at h3
    rw [listProd_cons, mul_apply_eq_comp, h1, map_sub, map_smul, h2, smul_zero, zero_sub, h3,
      List.length_cons, pow_succ, List.append_assoc, List.singleton_append]
    module

variable {n : ℕ}

private theorem listProd_quad_pow_eq_zero (hE : IsUnit E.det) (hEt : E.transpose = -E)
    (hn : Fintype.card B = 2 * n) {v : K} (hv : v ∈ vac ι) (h : (quad E θ ^ n) v = 0) (i : ℕ)
    (hi : i ≤ n) (l : List B) (hl : l.length = 2 * i) :
    listProd θ l ((quad E θ ^ (n - i)) v) = 0 := by
  induction i generalizing l with
  | zero =>
    obtain rfl := List.length_eq_zero_iff.1 hl
    simpa using h
  | succ i ih =>
    obtain ⟨l, c, rfl⟩ : ∃ l' c, l = l' ++ [c] := by
      rcases List.eq_nil_or_concat l with rfl | ⟨l', c, h⟩
      · simp at hl
      · exact ⟨l', c, by simpa using h⟩
    have hl' : l.length = 2 * i + 1 := by simp at hl; omega
    obtain ⟨j, hj⟩ : ∃ j, n = i + 1 + j := ⟨n - (i + 1), by omega⟩
    have hj1 : n - i = j + 1 := by omega
    have hj2 : n - (i + 1) = j := by omega
    have h0 : listProd θ l ((quad E θ ^ (j + 1)) v) = 0 := by
      have := listProd_mul_quad_pow_mem (E := E) (W := ⊥) (N := 2 * n + 1) (fun l' h' => by
        rw [Submodule.mem_bot]
        refine listProd_eq_zero H.θ_anticomm H.θ_mul_self fun hnd => ?_
        have := hnd.length_le_card
        omega) (j + 1) l (by omega)
      rw [Submodule.mem_bot] at this
      rw [← mul_apply_eq_comp, this, LinearMap.zero_apply]
    have h1 := move_ι H (c := c) (N := 2 * i) (x := (quad E θ ^ (j + 1)) v)
      (fun l' h' => hj1 ▸ ih (by omega) l' h') l [] (by simp [hl'])
    have h2 : ι c ((quad E θ ^ (j + 1)) v) = ((j : k) + 1) • θ c ((quad E θ ^ j) v) := by
      rw [← mul_apply_eq_comp, ι_mul_quad_pow H hE hEt]
      simp [mem_vac.1 hv c]
    rw [h0, h2, map_zero, map_zero, List.nil_append, map_smul, smul_smul] at h1
    have h3 : (-1 : k) ^ l.length * ((j : k) + 1) ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ (by norm_num)) (by exact_mod_cast j.succ_ne_zero)
    rw [hj2, listProd_append, mul_apply_eq_comp]
    simpa using (smul_eq_zero.1 h1.symm).resolve_left h3

end CharZero

end Quadratic

section QuadraticOrder

variable {k : Type*} [Field k] [CharZero k] [Module k K] [Fintype B] [LinearOrder B]
  {E : Matrix B B k} {θ ι : B → End k K} {n : ℕ}

omit [LinearOrder B] in
/-- An invertible antisymmetric matrix has an even number of rows. -/
theorem even_card [DecidableEq B] (hE : IsUnit E.det) (hEt : E.transpose = -E) :
    Even (Fintype.card B) := by
  by_contra h
  have h1 := congrArg Matrix.det hEt
  rw [Matrix.det_transpose, Matrix.det_neg, (Nat.not_even_iff_odd.1 h).neg_one_pow, neg_one_mul,
    self_eq_neg] at h1
  exact hE.ne_zero h1

variable (H : Relations E θ ι)
include H

/-- If `B` has `2 * n` elements, the power `n` of the quadratic element is injective on the vacuum
vectors. -/
theorem eq_zero_of_quad_pow_apply (hE : IsUnit E.det) (hEt : E.transpose = -E)
    (hn : Fintype.card B = 2 * n) {v : K} (hv : v ∈ vac ι) (h : (quad E θ ^ n) v = 0) : v = 0 := by
  have h1 := listProd_quad_pow_eq_zero H hE hEt hn hv h n le_rfl (univ.sort (· ≤ ·)) (by simp [hn])
  rw [← listProd_reverse_setProd (H.dualOps hE) (S := univ) ((vac_dualOps hE).ge hv), setProd]
  simp only [Nat.sub_self, pow_zero, one_apply_eq_self] at h1
  rw [h1, map_zero]

/-- If `B` has `2 * n` elements, the power `n` of the quadratic element is a multiple `γ ≠ 0` of the
product of all operators `θ a`. -/
theorem exists_quad_pow_eq (hE : IsUnit E.det) (hEt : E.transpose = -E)
    (hn : Fintype.card B = 2 * n) : ∃ γ : k, γ ≠ 0 ∧ quad E θ ^ n = γ • setProd θ univ := by
  have h1 := listProd_mul_quad_pow_mem (E := E) (W := Submodule.span k {setProd θ univ})
    (N := 2 * n) (fun l hl => by
      by_cases hnd : l.Nodup
      · have h2 : l.Perm (univ.sort (· ≤ ·)) := by
          refine (List.perm_ext_iff_of_nodup hnd (sort_nodup _ _)).2 fun b => ?_
          have : l.toFinset = univ := by
            rw [← card_eq_iff_eq_univ, List.toFinset_card_of_nodup hnd, hl, hn]
          simp [← List.mem_toFinset, this]
        obtain ⟨ε, hε⟩ := exists_listProd_perm (F := θ) H.θ_anticomm h2
        rw [hε]
        exact zsmul_mem (Submodule.mem_span_singleton_self _) _
      · rw [listProd_eq_zero H.θ_anticomm H.θ_mul_self hnd]
        exact zero_mem _) n [] (by simp)
  rw [listProd_nil, one_mul] at h1
  obtain ⟨γ, hγ⟩ := Submodule.mem_span_singleton.1 h1
  by_cases h0 : γ = 0
  · refine ⟨1, one_ne_zero, ?_⟩
    have hzero : quad E θ ^ n = 0 := by rw [← hγ, h0, zero_smul]
    have hv (v : K) (hv : v ∈ vac ι) : v = 0 :=
      eq_zero_of_quad_pow_apply H hE hEt hn hv (by rw [hzero, LinearMap.zero_apply])
    have hK (x : K) : x = 0 := by
      obtain ⟨v, rfl⟩ := exists_sum (H.dualOps hE) x
      exact sum_eq_zero fun S _ => by rw [hv _ ((vac_dualOps hE).le (v S).2), map_zero]
    exact LinearMap.ext fun x => (hK _).trans (hK _).symm
  · exact ⟨γ, h0, hγ.symm⟩

omit [CharZero k] in
/-- Operators which commute with all `θ a` are equal if they are equal on the vacuum vectors. -/
theorem eq_of_eqOn_vac (hE : IsUnit E.det) {S T : End k K} (hS : ∀ a, Commute S (θ a))
    (hT : ∀ a, Commute T (θ a)) (h : ∀ v ∈ vac ι, S v = T v) : S = T := by
  ext x
  obtain ⟨v, rfl⟩ := exists_sum (H.dualOps hE) x
  have hcomm {U : End k K} (hU : ∀ a, Commute U (θ a)) (A : Finset B) (y : K) :
      U (setProd θ A y) = setProd θ A (U y) := by
    have : Commute U (setProd θ A) := Commute.list_prod_right _ _ fun T hT => by
      obtain ⟨a, _, rfl⟩ := List.mem_map.1 hT
      exact hU a
    rw [← mul_apply_eq_comp, this.eq, mul_apply_eq_comp]
  rw [map_sum, map_sum]
  exact sum_congr rfl fun A _ => by
    rw [hcomm hS, hcomm hT, h _ ((vac_dualOps hE).le (v A).2)]

/-- **Uniqueness of the quadratic element.** Let `K` be graded with the vacuum vectors in degree
`m`, and let the `θ a` have the degree `1`. An operator that maps the degree `m` to the degree
`m + 2`, commutes with the `θ a` and has the commutator `θ c` with every `ι c` is the quadratic
element. -/
theorem eq_quad {𝒦 : ℤ → Submodule k K} [DirectSum.Decomposition 𝒦] {m : ℤ} (hE : IsUnit E.det)
    (hEt : E.transpose = -E) (hθ : ∀ a, LinearMap.HasDegree 𝒦 𝒦 1 (θ a)) (hvac : vac ι = 𝒦 m)
    {T : End k K} (hT : ∀ v ∈ 𝒦 m, T v ∈ 𝒦 (m + 2)) (hTθ : ∀ a, Commute T (θ a))
    (hTι : ∀ c, ι c * T = T * ι c + θ c) : T = quad E θ := by
  refine eq_of_eqOn_vac H hE hTθ (commute_quad H) fun v hv => ?_
  have h1 : T v - quad E θ v ∈ 𝒦 (m + 2) := by
    refine sub_mem (hT v (hvac.le hv)) ?_
    simp only [quad, LinearMap.smul_apply, LinearMap.sum_apply, mul_apply_eq_comp]
    refine Submodule.smul_mem _ _ (sum_mem fun a _ => sum_mem fun b _ => Submodule.smul_mem _ _ ?_)
    have := hθ a _ _ (hθ b _ _ (hvac.le hv))
    rwa [add_assoc] at this
  have h2 : T v - quad E θ v ∈ 𝒦 m := by
    refine hvac.le (mem_vac.2 fun c => ?_)
    rw [map_sub, ← mul_apply_eq_comp, ← mul_apply_eq_comp, hTι, ι_mul_quad H hE hEt]
    simp [mem_vac.1 hv c]
  have h3 := DirectSum.decompose_of_mem_same 𝒦 h2
  rw [DirectSum.decompose_of_mem_ne 𝒦 h1 (by omega)] at h3
  exact sub_eq_zero.1 h3.symm

/-- **The rank of a form.** Let `φ` be a linear map onto the vacuum vectors, `β` a pairing such that
no `z ≠ 0` in the image of the vacuum vectors under the power `n` of the quadratic element pairs to
zero with everything. Then the form `(a, a') ↦ β a (η ^ n (φ a'))`, where `η` is the quadratic
element, has the rank `dim (vac ι)`. -/
theorem finrank_range_form {V : Type*} [AddCommGroup V] [Module k V] (hE : IsUnit E.det)
    (hEt : E.transpose = -E) (hn : Fintype.card B = 2 * n) (φ : V →ₗ[k] K)
    (hφ : LinearMap.range φ = vac ι) (β : V →ₗ[k] K →ₗ[k] k)
    (hβ : ∀ z ∈ (vac ι).map (quad E θ ^ n), (∀ a, β a z = 0) → z = 0) :
    finrank k (LinearMap.range (β.flip ∘ₗ (quad E θ ^ n) ∘ₗ φ)) = finrank k (vac ι) := by
  have h1 : Function.Injective ((β.flip ∘ₗ (quad E θ ^ n)).domRestrict (vac ι)) := by
    refine (injective_iff_map_eq_zero _).2 fun v hv => Subtype.ext ?_
    refine eq_zero_of_quad_pow_apply H hE hEt hn v.2 ?_
    exact hβ _ (Submodule.mem_map_of_mem v.2) fun a => by simpa using LinearMap.congr_fun hv a
  rw [← LinearMap.comp_assoc, LinearMap.range_comp, hφ, ← LinearMap.range_domRestrict]
  exact (LinearEquiv.ofInjective _ h1).finrank_eq.symm

end QuadraticOrder

/-! ### Two creation operators -/

/-- For two operators `θ 0`, `θ 1` and `E = !![0, 1; -1, 0]` the quadratic element is
`-(θ 0 * θ 1)`. -/
theorem quad_two {k : Type*} [Field k] [CharZero k] [Module k K] {θ ι : Fin 2 → End k K}
    (H : Relations !![0, 1; -1, 0] θ ι) : quad !![0, 1; -1, 0] θ = -(θ 0 * θ 1) := by
  have h : (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) k)⁻¹ = !![0, -1; 1, 0] :=
    Matrix.inv_eq_left_inv (by ext i j; fin_cases i <;> fin_cases j <;> simp)
  simp only [quad, h, Fin.sum_univ_two, H.θ_anticomm 1 0]
  simp
  module


end Fock
