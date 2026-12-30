/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Sheaves.SheafSupport
import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.NonZeroDivisors
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.Topology.Algebra.MvPolynomial

/-!
# Families of closed sets with a dimension, and the condition on the supports

The definition of perverse sheaves on a space `X` uses the dimensions of the supports of sheaves.
The supports are algebraic or analytic subsets, and the dimension is the complex one. For the
results of this library it is enough to know a set of closed subsets of `X`, closed under finite
unions and intersections, and a number for each of them that behaves like a dimension. This is a
`ClosedFamily`.

## Main definitions

* `ClosedFamily X`: a family of closed subsets of `X` with a dimension.
* `ClosedFamily.trivial X N`: the empty set and `X`, where `X` has the dimension `N`.
* `ClosedFamily.algebraic ι`: the algebraic subsets of `ℂ^ι`, with the Krull dimension of the ring
  of the polynomial functions.
* `ClosedFamily.supportLE 𝒞 n`: the condition on the supports for complexes of sheaves: the homology
  sheaf in degree `i` has a support of dimension at most `n - i`.

## Main results

* `ringKrullDim_quotient_inf`: the dimension of the quotient by the intersection of two ideals.
* `ClosedFamily.dim_algebraicSet`, `ClosedFamily.dim_algebraicSet_bot`,
  `ClosedFamily.dim_algebraicSet_singleton`: the dimension of the zero set of a prime ideal, of the
  whole space, and of a point.
* `ClosedFamily.supportLE_shift_iff`: the condition on the supports and the shift.
* `ClosedFamily.supportLE_trivial_iff`: the condition for the trivial family.
-/

open CategoryTheory Limits TopologicalSpace DerivedCategory

universe w u

/-! ### The dimension of a union -/

section Dimension

variable {R : Type*} [CommRing R]

theorem ringKrullDim_quotient_anti {I J : Ideal R} (h : I ≤ J) :
    ringKrullDim (R ⧸ J) ≤ ringKrullDim (R ⧸ I) :=
  ringKrullDim_le_of_surjective _ (Ideal.Quotient.factor_surjective h)

/-- **The dimension of the quotient by the intersection of two ideals** is the maximum of the
dimensions of the quotients. A chain of prime ideals that contain `I ⊓ J` starts with a prime ideal
that contains `I` or `J`. -/
theorem ringKrullDim_quotient_inf (I J : Ideal R) :
    ringKrullDim (R ⧸ I ⊓ J) = max (ringKrullDim (R ⧸ I)) (ringKrullDim (R ⧸ J)) := by
  refine le_antisymm ?_ (max_le (ringKrullDim_quotient_anti inf_le_left)
    (ringKrullDim_quotient_anti inf_le_right))
  simp only [ringKrullDim_quotient]
  have key (K : Ideal R) (p : LTSeries (PrimeSpectrum.zeroLocus ((I ⊓ J : Ideal R) : Set R)))
      (h : K ≤ (p.head : PrimeSpectrum R).asIdeal) :
      (p.length : WithBot ℕ∞) ≤ Order.krullDim (PrimeSpectrum.zeroLocus (K : Set R)) := by
    let q : LTSeries (PrimeSpectrum.zeroLocus (K : Set R)) :=
      { length := p.length
        toFun i := ⟨p i, h.trans (p.head_le i)⟩
        step i := p.step i }
    exact Order.LTSeries.length_le_krullDim q
  refine iSup_le fun p => ?_
  rcases (p.head : PrimeSpectrum R).isPrime.inf_le.1 p.head.2 with h | h
  · exact (key I p h).trans (le_max_left _ _)
  · exact (key J p h).trans (le_max_right _ _)

end Dimension

/-! ### Families of closed sets -/

/-- **A family of closed sets with a dimension**: a set of closed subsets of `X`, closed under
finite unions and intersections, that contains the empty set, and a natural number `dim a` for each
of them, such that the dimension of a union is the maximum of the dimensions. The number for the
empty set is not used. -/
structure ClosedFamily (X : Type*) [TopologicalSpace X] where
  /-- The closed sets of the family. -/
  sets : Sublattice (Closeds X)
  bot_mem : ⊥ ∈ sets
  /-- The dimension. -/
  dim : sets → ℕ
  dim_sup (a b : sets) : dim (a ⊔ b) = max (dim a) (dim b)

namespace ClosedFamily

section Basic

variable {X : Type*} [TopologicalSpace X] (𝒞 : ClosedFamily X)

/-- The dimension is monotone. -/
theorem dim_mono : Monotone 𝒞.dim := fun a b h => by
  rw [← sup_eq_right.2 h, dim_sup]
  exact le_max_left _ _

instance : OrderBot 𝒞.sets where
  bot := ⟨⊥, 𝒞.bot_mem⟩
  bot_le _ := bot_le (α := Closeds X)

@[simp]
theorem coe_bot : ((⊥ : 𝒞.sets) : Closeds X) = ⊥ := rfl

theorem coe_eq_bot_iff {a : 𝒞.sets} : (a : Closeds X) = ⊥ ↔ a = ⊥ :=
  ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩

open Classical in
variable (X) in
/-- **The trivial family**: the empty set and `X`, where `X` has the dimension `N`. -/
noncomputable def trivial (N : ℕ) : ClosedFamily X where
  sets :=
    { carrier := {⊥, ⊤}
      supClosed' := by rintro _ (rfl | rfl) _ (rfl | rfl) <;> simp
      infClosed' := by rintro _ (rfl | rfl) _ (rfl | rfl) <;> simp }
  bot_mem := Or.inl rfl
  dim a := if (a : Closeds X) = ⊥ then 0 else N
  dim_sup a b := by
    simp only [Sublattice.coe_sup, sup_eq_bot_iff]
    split_ifs <;> simp_all

/-- The space `X`, as a set of the trivial family. -/
def trivialTop (N : ℕ) : (trivial X N).sets := ⟨⊤, Or.inr rfl⟩

theorem eq_bot_or_eq_trivialTop {N : ℕ} (a : (trivial X N).sets) : a = ⊥ ∨ a = trivialTop N :=
  a.2.imp Subtype.ext Subtype.ext

private theorem top_ne_bot_closeds [Nonempty X] : (⊤ : Closeds X) ≠ ⊥ := fun h =>
  Set.univ_nonempty.ne_empty (congrArg (fun Z : Closeds X => (Z : Set X)) h)

theorem dim_trivialTop [Nonempty X] (N : ℕ) : (trivial X N).dim (trivialTop N) = N :=
  ite_eq_right top_ne_bot_closeds

end Basic

/-! ### Algebraic sets -/

section Algebraic

open MvPolynomial

variable (ι : Type*)

theorem isClosed_zeroLocus (J : Ideal (MvPolynomial ι ℂ)) : IsClosed (zeroLocus ℂ J) := by
  have h : zeroLocus ℂ J = ⋂ p ∈ J, {x | aeval x p = 0} := by
    ext x
    simp
  rw [h]
  refine isClosed_biInter fun p _ => isClosed_eq ?_ continuous_const
  simpa only [aeval_eq_eval] using MvPolynomial.continuous_eval p

theorem zeroLocus_union_zeroLocus (I J : Ideal (MvPolynomial ι ℂ)) :
    zeroLocus ℂ I ∪ zeroLocus ℂ J = zeroLocus ℂ (I ⊓ J) := by
  ext x
  refine ⟨fun h p hp => h.elim (fun h => h p hp.1) fun h => h p hp.2, fun h => ?_⟩
  by_contra h'
  simp only [Set.mem_union, mem_zeroLocus_iff, not_or, not_forall] at h'
  obtain ⟨⟨p, hp, hp'⟩, q, hq, hq'⟩ := h'
  have h1 := h (p * q) ⟨I.mul_mem_right q hp, J.mul_mem_left p hq⟩
  rw [map_mul] at h1
  exact (mul_ne_zero hp' hq') h1

theorem zeroLocus_inter_zeroLocus (I J : Ideal (MvPolynomial ι ℂ)) :
    zeroLocus ℂ I ∩ zeroLocus ℂ J = zeroLocus ℂ (I ⊔ J) :=
  (zeroLocus_vanishingIdeal_galoisConnection.l_sup (a₁ := I) (a₂ := J)).symm

theorem vanishingIdeal_union (V W : Set (ι → ℂ)) :
    vanishingIdeal ℂ (V ∪ W) = vanishingIdeal ℂ V ⊓ vanishingIdeal ℂ W :=
  zeroLocus_vanishingIdeal_galoisConnection.u_inf (b₁ := OrderDual.toDual V)
    (b₂ := OrderDual.toDual W)

variable [Finite ι]

/-- The dimension of an algebraic set, as the Krull dimension of the ring of the polynomial
functions on it. The empty set has the number zero. -/
private noncomputable def algebraicDim (V : Set (ι → ℂ)) : ℕ :=
  ((ringKrullDim (MvPolynomial ι ℂ ⧸ vanishingIdeal ℂ V)).unbotD 0).toNat

variable {ι}

private theorem unbotD_ne_top (J : Ideal (MvPolynomial ι ℂ)) :
    (ringKrullDim (MvPolynomial ι ℂ ⧸ J)).unbotD 0 ≠ ⊤ := fun h => by
  have h1 := ringKrullDim_quotient_le J
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,
    ringKrullDim_eq_zero_of_field, zero_add] at h1
  cases h2 : ringKrullDim (MvPolynomial ι ℂ ⧸ J) with
  | bot => simp [h2] at h
  | coe d =>
    obtain rfl : d = ⊤ := by simpa [h2] using h
    rw [h2] at h1
    exact absurd (WithBot.coe_le_coe.1 h1) (by simp)

private theorem algebraicDim_union (V W : Set (ι → ℂ)) :
    algebraicDim ι (V ∪ W) = max (algebraicDim ι V) (algebraicDim ι W) := by
  have key {I J : Ideal (MvPolynomial ι ℂ)}
      (h : ringKrullDim (MvPolynomial ι ℂ ⧸ I) ≤ ringKrullDim (MvPolynomial ι ℂ ⧸ J)) :
      ((ringKrullDim (MvPolynomial ι ℂ ⧸ I)).unbotD 0).toNat ≤
        ((ringKrullDim (MvPolynomial ι ℂ ⧸ J)).unbotD 0).toNat := by
    refine ENat.toNat_le_toNat ?_ (unbotD_ne_top J)
    by_cases h1 : ringKrullDim (MvPolynomial ι ℂ ⧸ I) = ⊥
    · simp [h1]
    · exact WithBot.unbotD_mono h1 h
  unfold algebraicDim
  rw [vanishingIdeal_union, ringKrullDim_quotient_inf]
  rcases le_total (ringKrullDim (MvPolynomial ι ℂ ⧸ vanishingIdeal ℂ V))
    (ringKrullDim (MvPolynomial ι ℂ ⧸ vanishingIdeal ℂ W)) with h | h
  · rw [max_eq_right h, max_eq_right (key h)]
  · rw [max_eq_left h, max_eq_left (key h)]

variable (ι) in
/-- **The algebraic subsets of `ℂ^ι`**, with the Krull dimension of the ring of the polynomial
functions on them. -/
noncomputable def algebraic : ClosedFamily (ι → ℂ) where
  sets :=
    { carrier := {a | ∃ J : Ideal (MvPolynomial ι ℂ), (a : Set (ι → ℂ)) = zeroLocus ℂ J}
      supClosed' := by
        rintro a ⟨I, hI⟩ b ⟨J, hJ⟩
        exact ⟨I ⊓ J, by rw [Closeds.coe_sup, hI, hJ, zeroLocus_union_zeroLocus]⟩
      infClosed' := by
        rintro a ⟨I, hI⟩ b ⟨J, hJ⟩
        exact ⟨I ⊔ J, by rw [Closeds.coe_inf, hI, hJ, zeroLocus_inter_zeroLocus]⟩ }
  bot_mem := ⟨⊤, by simp⟩
  dim a := algebraicDim ι (a : Closeds (ι → ℂ))
  dim_sup a b := by
    rw [Sublattice.coe_sup, Closeds.coe_sup, algebraicDim_union]

/-- The set of the common zeros of the polynomials in the ideal `J`. -/
noncomputable def algebraicSet (J : Ideal (MvPolynomial ι ℂ)) : (algebraic ι).sets :=
  ⟨⟨zeroLocus ℂ J, isClosed_zeroLocus ι J⟩, J, rfl⟩

@[simp]
theorem coe_algebraicSet (J : Ideal (MvPolynomial ι ℂ)) :
    ((algebraicSet J : Closeds (ι → ℂ)) : Set (ι → ℂ)) = zeroLocus ℂ J := rfl

/-- **The dimension of the zero set of a prime ideal** is the dimension of the quotient ring. -/
theorem dim_algebraicSet (P : Ideal (MvPolynomial ι ℂ)) [P.IsPrime] :
    ((algebraic ι).dim (algebraicSet P) : WithBot ℕ∞) = ringKrullDim (MvPolynomial ι ℂ ⧸ P) := by
  have h : (algebraic ι).dim (algebraicSet P) =
      ((ringKrullDim (MvPolynomial ι ℂ ⧸ P)).unbotD 0).toNat := by
    change ((ringKrullDim (MvPolynomial ι ℂ ⧸ vanishingIdeal ℂ (zeroLocus ℂ P))).unbotD 0).toNat = _
    rw [MvPolynomial.IsPrime.vanishingIdeal_zeroLocus]
  rw [h]
  have h1 := unbotD_ne_top P
  have h2 : ringKrullDim (MvPolynomial ι ℂ ⧸ P) ≠ ⊥ := by
    rw [Ne, ringKrullDim_eq_bot_iff_subsingleton, not_subsingleton_iff_nontrivial]
    infer_instance
  obtain ⟨d, hd⟩ := WithBot.ne_bot_iff_exists.1 h2
  rw [← hd] at h1 ⊢
  rw [WithBot.unbotD_coe] at h1 ⊢
  exact congrArg _ (ENat.natCast_toNat h1)

/-- The space `ℂ^ι` has the dimension `Nat.card ι`. -/
theorem dim_algebraicSet_bot : (algebraic ι).dim (algebraicSet ⊥) = Nat.card ι := by
  have h := dim_algebraicSet (ι := ι) ⊥
  rw [ringKrullDim_eq_of_ringEquiv (RingEquiv.quotientBot _),
    MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field,
    zero_add] at h
  exact_mod_cast h

/-- A point has the dimension zero. -/
theorem dim_algebraicSet_singleton (x : ι → ℂ) :
    ((algebraicSet (vanishingIdeal ℂ {x}) : Closeds (ι → ℂ)) : Set (ι → ℂ)) = {x} ∧
      (algebraic ι).dim (algebraicSet (vanishingIdeal ℂ {x})) = 0 := by
  refine ⟨Set.Subset.antisymm (fun y hy => funext fun i => ?_) (zeroLocus_vanishingIdeal_le _), ?_⟩
  · have h := hy (X i - C (x i)) fun z hz => by simp [Set.mem_singleton_iff.1 hz]
    simpa [sub_eq_zero] using h
  · let : Field (MvPolynomial ι ℂ ⧸ vanishingIdeal ℂ {x}) := Ideal.Quotient.field _
    have h := dim_algebraicSet (ι := ι) (vanishingIdeal ℂ {x})
    rw [ringKrullDim_eq_zero_of_field] at h
    exact_mod_cast h

end Algebraic

/-! ### The condition on the supports -/

section Supports

variable {X : TopCat.{u}} {k : Type u} [Ring k] [HasDerivedCategory.{w} (ModuleSheaf k X)]

/-- **The condition on the supports** in the definition of perverse sheaves, in degree `n`: for
every `i` the homology sheaf `H^i(K)` is zero outside a set `a` of the family with
`dim a ≤ n - i`, or outside the empty set. -/
def supportLE (𝒞 : ClosedFamily X) (n : ℤ) : ObjectProperty (DerivedCategory (ModuleSheaf k X)) :=
  fun K => ∀ i : ℤ, ∃ a : 𝒞.sets, ((a : Closeds X) ≠ ⊥ → (𝒞.dim a : ℤ) + i ≤ n) ∧
    ModuleSheaf.supportedOn k ((a : Closeds X) : Set X) ((homologyFunctor _ i).obj K)

variable {𝒞 : ClosedFamily X} {n : ℤ} {K L : DerivedCategory (ModuleSheaf k X)}

instance : (𝒞.supportLE (k := k) n).IsClosedUnderIsomorphisms where
  of_iso e hK i := (hK i).imp fun _ ha =>
    ⟨ha.1, ObjectProperty.prop_of_iso (ModuleSheaf.supportedOn k (X := X) _)
      ((homologyFunctor _ i).mapIso e) ha.2⟩

/-- The homology sheaves are zero above the degree `n`. -/
theorem supportLE.isZero (h : 𝒞.supportLE n K) {i : ℤ} (hi : n < i) :
    IsZero ((homologyFunctor _ i).obj K) := by
  obtain ⟨a, ha, ha'⟩ := h i
  by_cases h0 : (a : Closeds X) = ⊥
  · rw [h0] at ha'
    exact ModuleSheaf.sheafSupport_bot_iff.1 ha'
  · have := ha h0
    lia

/-- The condition for a shifted complex. -/
theorem supportLE_shift_iff (m : ℤ) : 𝒞.supportLE n (K⟦m⟧) ↔ 𝒞.supportLE (n + m) K := by
  have key (i : ℤ) : (homologyFunctor (ModuleSheaf k X) i).obj (K⟦m⟧) ≅
      (homologyFunctor (ModuleSheaf k X) (i + m)).obj K :=
    ((homologyFunctor (ModuleSheaf k X) 0).shiftIso m i (i + m) (add_comm m i)).app K
  refine ⟨fun h i => ?_, fun h i => ?_⟩
  · obtain ⟨a, ha, ha'⟩ := h (i - m)
    refine ⟨a, fun h0 => by linarith [ha h0], ?_⟩
    have h1 := ObjectProperty.prop_of_iso (ModuleSheaf.supportedOn k (X := X) _) (key (i - m)) ha'
    rwa [sub_add_cancel] at h1
  · obtain ⟨a, ha, ha'⟩ := h (i + m)
    exact ⟨a, fun h0 => by linarith [ha h0],
      ObjectProperty.prop_of_iso (ModuleSheaf.supportedOn k (X := X) _) (key i).symm ha'⟩

/-- **The condition for the trivial family**: the homology sheaves are zero in the degrees above
`n - N`. -/
theorem supportLE_trivial_iff [Nonempty X] {N : ℕ} : (trivial X N).supportLE n K ↔
    ∀ i > n - N, IsZero ((homologyFunctor (ModuleSheaf k X) i).obj K) := by
  refine ⟨fun h i hi => ?_, fun h i => ?_⟩
  · obtain ⟨a, ha, ha'⟩ := h i
    obtain rfl | rfl := eq_bot_or_eq_trivialTop a
    · exact ModuleSheaf.sheafSupport_bot_iff.1 ha'
    · have h1 := ha top_ne_bot_closeds
      rw [dim_trivialTop] at h1
      lia
  · by_cases hi : n - N < i
    · exact ⟨⊥, fun h0 => absurd rfl h0, ModuleSheaf.sheafSupport_bot_iff.2 (h i hi)⟩
    · refine ⟨trivialTop N, fun _ => ?_, fun x hx => absurd (Set.mem_univ x) hx⟩
      rw [dim_trivialTop]
      lia

end Supports

end ClosedFamily
