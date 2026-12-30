/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.RepresentationTheory.Basic

/-!
# Equivariant functions with prescribed values

A group `G` acts on a set `A` and linearly on `V`. For every `a` there is given a subspace `W a` of
`V`, and `g` maps `W a` into `W (g • a)`. We consider the functions `f : A → V` with `f a ∈ W a` and
`f (g • a) = g (f a)`. Such a function is determined by its values at representatives `a` of the
orbits, and these values can be any elements of `W a` that the stabiliser of `a` fixes.

## Main definitions

* `Representation.equivariantSections ρ W`: the space of these functions.
* `Representation.fixedIn ρ W a`: the elements of `W a` that are fixed by the stabiliser of `a`.
* `Representation.equivariantSectionsEquiv`: the restriction to representatives of the orbits.

## Main results

* `Representation.finrank_equivariantSections`: the dimension is a sum over the orbits.
-/

open Module MulAction

namespace Representation

variable {K G A V : Type*} [Field K] [Group G] [MulAction G A] [AddCommGroup V] [Module K V]
  (ρ : Representation K G V) (W : A → Submodule K V)

/-- The equivariant functions `f` with `f a ∈ W a`. -/
def equivariantSections : Submodule K (A → V) where
  carrier := {f | (∀ a, f a ∈ W a) ∧ ∀ (g : G) a, f (g • a) = ρ g (f a)}
  add_mem' h h' := ⟨fun a => add_mem (h.1 a) (h'.1 a), fun g a => by
    rw [Pi.add_apply, Pi.add_apply, h.2, h'.2, map_add]⟩
  zero_mem' := ⟨fun a => zero_mem _, fun g a => (map_zero _).symm⟩
  smul_mem' c f h := ⟨fun a => (W a).smul_mem c (h.1 a), fun g a => by
    rw [Pi.smul_apply, Pi.smul_apply, h.2, map_smul]⟩

theorem mem_equivariantSections {f : A → V} : f ∈ equivariantSections ρ W ↔
    (∀ a, f a ∈ W a) ∧ ∀ (g : G) a, f (g • a) = ρ g (f a) := Iff.rfl

/-- The elements of `W a` which are fixed by the stabiliser of `a`. -/
def fixedIn (a : A) : Submodule K V where
  carrier := {v | v ∈ W a ∧ ∀ g ∈ stabilizer G a, ρ g v = v}
  add_mem' h h' := ⟨add_mem h.1 h'.1, fun g hg => by rw [map_add, h.2 g hg, h'.2 g hg]⟩
  zero_mem' := ⟨zero_mem _, fun g _ => map_zero _⟩
  smul_mem' c v h := ⟨(W a).smul_mem c h.1, fun g hg => by rw [map_smul, h.2 g hg]⟩

theorem mem_fixedIn {a : A} {v : V} :
    v ∈ fixedIn ρ W a ↔ v ∈ W a ∧ ∀ g ∈ stabilizer G a, ρ g v = v := Iff.rfl

/-- An element which moves the representative of the orbit of `a` to `a`. -/
private theorem exists_smul_out (a : A) :
    ∃ g : G, g • (Quotient.mk (orbitRel G A) a).out = a :=
  (orbitRel_apply.1 (Quotient.exact (Quotient.out_eq (Quotient.mk (orbitRel G A) a)).symm))

/-- The restriction to representatives of the orbits. -/
private noncomputable def restrictOut :
    equivariantSections ρ W →ₗ[K] ∀ o : orbitRel.Quotient G A, fixedIn ρ W o.out where
  toFun f o := ⟨f.1 o.out, f.2.1 _, fun g hg => by rw [← f.2.2, mem_stabilizer_iff.1 hg]⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable {W}

private theorem restrictOut_bijective (hW : ∀ (g : G) a, ∀ v ∈ W a, ρ g v ∈ W (g • a)) :
    Function.Bijective (restrictOut ρ W) := by
  constructor
  · refine (injective_iff_map_eq_zero _).2 fun f hf => Subtype.ext (funext fun a => ?_)
    obtain ⟨g, hg⟩ := exists_smul_out (G := G) a
    have h1 : f.1 (Quotient.mk (orbitRel G A) a).out = 0 :=
      congrArg Subtype.val (congrFun hf (Quotient.mk _ a))
    rw [← hg, f.2.2, h1, map_zero]; rfl
  · intro v
    choose t ht using exists_smul_out (G := G) (A := A)
    have mul (g h : G) (v : V) : ρ (g * h) v = ρ g (ρ h v) := by rw [map_mul]; rfl
    have key (g : G) (o : orbitRel.Quotient G A) (h : Quotient.mk (orbitRel G A) (g • o.out) = o) :
        ρ (t (g • o.out)) (v (Quotient.mk _ (g • o.out))).1 = ρ g (v o).1 := by
      have h1 := ht (g • o.out)
      generalize t (g • o.out) = s at h1 ⊢
      rw [h] at h1 ⊢
      have h2 := (v o).2.2 (g⁻¹ * s) (by rw [mem_stabilizer_iff, mul_smul, h1, inv_smul_smul])
      conv_rhs => rw [← h2, ← mul, mul_inv_cancel_left]
    have key' (g : G) (o : orbitRel.Quotient G A) :
        ρ (t (g • o.out)) (v (Quotient.mk _ (g • o.out))).1 = ρ g (v o).1 :=
      key g o ((Quotient.sound (orbitRel_apply.2 ⟨g, rfl⟩)).trans (Quotient.out_eq o))
    refine ⟨⟨fun a => ρ (t a) (v (Quotient.mk _ a)).1, fun a => ?_, fun g a => ?_⟩, ?_⟩
    · have h1 := hW (t a) _ _ (v (Quotient.mk _ a)).2.1
      rwa [ht a] at h1
    · obtain ⟨s, hs⟩ := exists_smul_out (G := G) a
      have h1 := key' (g * s) (Quotient.mk _ a)
      have h2 := key' s (Quotient.mk _ a)
      rw [mul_smul, hs] at h1
      rw [hs] at h2
      exact h1.trans ((mul _ _ _).trans (congrArg _ h2.symm))
    · refine funext fun o => Subtype.ext ?_
      have h1 := key' 1 o
      rw [one_smul, map_one] at h1
      exact h1

/-- **The restriction to representatives of the orbits** is an isomorphism. -/
noncomputable def equivariantSectionsEquiv (hW : ∀ (g : G) a, ∀ v ∈ W a, ρ g v ∈ W (g • a)) :
    equivariantSections ρ W ≃ₗ[K] ∀ o : orbitRel.Quotient G A, fixedIn ρ W o.out :=
  .ofBijective _ (restrictOut_bijective ρ hW)

theorem equivariantSectionsEquiv_apply (hW : ∀ (g : G) a, ∀ v ∈ W a, ρ g v ∈ W (g • a))
    (f : equivariantSections ρ W) (o : orbitRel.Quotient G A) :
    (equivariantSectionsEquiv ρ hW f o : V) = (f : A → V) o.out := rfl

/-- **The dimension of the space of equivariant functions** is the sum over the orbits of the
dimensions of the fixed vectors of the stabilisers. -/
theorem finrank_equivariantSections [Fintype (orbitRel.Quotient G A)]
    [∀ a, FiniteDimensional K (W a)] (hW : ∀ (g : G) a, ∀ v ∈ W a, ρ g v ∈ W (g • a)) :
    finrank K (equivariantSections ρ W) =
      ∑ o : orbitRel.Quotient G A, finrank K (fixedIn ρ W o.out) := by
  have (a : A) : FiniteDimensional K (fixedIn ρ W a) :=
    Submodule.finiteDimensional_of_le (S₂ := W a) fun _ h => h.1
  rw [(equivariantSectionsEquiv ρ hW).finrank_eq, finrank_pi_fintype]

/-- For the action of a finite group on itself all stabilisers are trivial and there is one orbit.
So the equivariant functions with values in `V` have the dimension of `V`: `f` is determined by
`f 1`, and this value is arbitrary. -/
example [Finite G] [FiniteDimensional K V] :
    finrank K (equivariantSections (A := G) ρ fun _ => ⊤) = finrank K V := by
  have h1 : Subsingleton (orbitRel.Quotient G G) :=
    (pretransitive_iff_subsingleton_quotient G G).1 inferInstance
  let o : orbitRel.Quotient G G := Quotient.mk _ 1
  have h2 : fixedIn (A := G) ρ (fun _ => ⊤) o.out = ⊤ := by
    refine eq_top_iff.2 fun v _ => ⟨Submodule.mem_top, fun g hg => ?_⟩
    have h3 : g = 1 := by simpa using hg
    rw [h3, map_one]; rfl
  have := Fintype.ofSubsingleton o
  rw [finrank_equivariantSections ρ fun _ _ _ _ => Submodule.mem_top,
    Fintype.sum_subsingleton _ o, h2,
    finrank_top]

/-- **The stabiliser matters.** Let the group `{1, -1}` act on one point, and on the values by the
sign. The value of an equivariant function is fixed by the sign, so it is zero and the dimension is
0. The number of the orbits times the dimension of `V` would be 1. -/
example {K : Type*} [Field K] [CharZero K] :
    finrank K (equivariantSections (A := PUnit) (ofDistribMulAction K ℤˣ K) fun _ => ⊤) = 0 := by
  have := Fintype.ofFinite (orbitRel.Quotient ℤˣ PUnit)
  rw [finrank_equivariantSections _ fun _ _ _ _ => Submodule.mem_top]
  refine Finset.sum_eq_zero fun o _ => ?_
  have h1 : fixedIn (A := PUnit) (ofDistribMulAction K ℤˣ K) (fun _ => ⊤) o.out = ⊥ := by
    refine (Submodule.eq_bot_iff _).2 fun v hv => ?_
    have h2 : (-1 : ℤˣ) • v = v := hv.2 (-1) (Subsingleton.elim _ _)
    rw [Units.neg_smul, one_smul] at h2
    exact self_eq_neg.1 h2.symm
  rw [h1, finrank_bot]

/-- For the trivial action on the values the dimension is 1. -/
example {K : Type*} [Field K] :
    finrank K (equivariantSections (A := PUnit) (trivial K ℤˣ K) fun _ => ⊤) = 1 := by
  have h0 : Subsingleton (orbitRel.Quotient ℤˣ PUnit) :=
    (pretransitive_iff_subsingleton_quotient ℤˣ PUnit).1 inferInstance
  let o : orbitRel.Quotient ℤˣ PUnit := Quotient.mk _ .unit
  have := Fintype.ofSubsingleton o
  have h1 : fixedIn (A := PUnit) (trivial K ℤˣ K) (fun _ => ⊤) o.out = ⊤ :=
    eq_top_iff.2 fun v _ => ⟨Submodule.mem_top, fun _ _ => rfl⟩
  rw [finrank_equivariantSections _ fun _ _ _ _ => Submodule.mem_top,
    Fintype.sum_subsingleton _ o, h1, finrank_top, finrank_self]

end Representation
