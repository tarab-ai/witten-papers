/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.LinearAlgebra.BilinearForm.DualLattice

/-!
# Crystallographic groups

Context (true and complete): pure mathematics, geometry of Euclidean space.

Let `E` be a Euclidean space. The group `E ≃ᵃⁱ[ℝ] E` of the isometries of `E` acts on `E`. A
*crystallographic group* is a subgroup `Γ` which acts properly discontinuously and with compact
quotient. Points of `E` may have a stabiliser in `Γ`, so `E / Γ` is a compact flat orbifold.

## Main definitions

* `AffineIsometryEquiv.applyMulAction`: the action of the isometries of `E` on `E`.
* `FlatOrbifold.IsCrystallographic`: crystallographic groups.
* `FlatOrbifold.translations L`: the group of the translations by the vectors of `L`.
* `FlatOrbifold.translationLattice Γ`: the vectors `v` for which the translation by `v` is in `Γ`.
* `FlatOrbifold.dual L`: the dual lattice.
* `FlatOrbifold.segmentGroup`: the group of the maps `x ↦ k + x` and `x ↦ k - x` of `ℝ`.

## Main statements

* `FlatOrbifold.isCrystallographic_iff`: `Γ` is crystallographic if and only if every ball contains
  finitely many points `γ 0`, and there is a ball into which every point can be moved.
* `FlatOrbifold.properlyDiscontinuousSMul_iff_discreteTopology`: "properly discontinuous" is the
  same as "discrete for the topology of pointwise convergence".
* `FlatOrbifold.isCrystallographic_translations`: the translations by the vectors of a lattice.
* `FlatOrbifold.isCrystallographic_segmentGroup`: a crystallographic group with fixed points.

## References

* J. A. Wolf, *Spaces of constant curvature*, Chapter 3.
-/

open Module Set Metric Filter
open scoped Topology RealInnerProductSpace

/-- A bounded set of a proper metric space whose points have mutual distances `≥ ε` is finite. -/
theorem Metric.finite_of_isBounded_of_separated {X : Type*} [MetricSpace X] [ProperSpace X]
    {s : Set X} (hs : Bornology.IsBounded s) {ε : ℝ} (hε : 0 < ε)
    (h : ∀ x ∈ s, ∀ y ∈ s, dist x y < ε → x = y) : s.Finite := by
  obtain ⟨t, ht, hst⟩ := Metric.totallyBounded_iff.1
    (hs.isCompact_closure.totallyBounded.subset subset_closure) (ε / 2) (half_pos hε)
  have h1 (x : X) (hx : x ∈ s) : ∃ y ∈ t, dist x y < ε / 2 := by
    simpa using hst hx
  choose! f hf hf' using h1
  refine Set.Finite.of_finite_image (f := f) (ht.subset (by rintro _ ⟨x, hx, rfl⟩; exact hf x hx))
    fun x hx y hy hxy => h x hx y hy ?_
  have h2 := hf' y hy
  rw [← hxy, dist_comm] at h2
  linarith [dist_triangle x (f x) y, hf' x hx]

/-! ### The action of the isometries of Euclidean space -/

section action

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

namespace AffineIsometryEquiv

/-- The group of isometries of `E` acts on `E`. -/
instance applyMulAction : MulAction (E ≃ᵃⁱ[ℝ] E) E where
  smul γ x := γ x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

theorem smul_def' (γ : E ≃ᵃⁱ[ℝ] E) (x : E) : γ • x = γ x := rfl

/-- An isometry `γ` is `x ↦ A x + γ 0`, with the rotation part `A = γ.linearIsometryEquiv`. -/
theorem apply_eq_linear_add (γ : E ≃ᵃⁱ[ℝ] E) (x : E) :
    γ x = γ.linearIsometryEquiv x + γ 0 := by
  simpa using γ.map_vadd 0 x

/-- The rotation part, as a homomorphism of groups. -/
noncomputable def linearHom : (E ≃ᵃⁱ[ℝ] E) →* (E ≃ₗᵢ[ℝ] E) where
  toFun γ := γ.linearIsometryEquiv
  map_one' := rfl
  map_mul' _ _ := rfl

theorem linearHom_apply (γ : E ≃ᵃⁱ[ℝ] E) : linearHom γ = γ.linearIsometryEquiv := rfl

theorem linearIsometryEquiv_mul (γ δ : E ≃ᵃⁱ[ℝ] E) :
    (γ * δ).linearIsometryEquiv = γ.linearIsometryEquiv * δ.linearIsometryEquiv := rfl

theorem linearIsometryEquiv_one : (1 : E ≃ᵃⁱ[ℝ] E).linearIsometryEquiv = 1 := rfl

theorem linearIsometryEquiv_inv (γ : E ≃ᵃⁱ[ℝ] E) :
    (γ⁻¹).linearIsometryEquiv = (γ.linearIsometryEquiv)⁻¹ := rfl

theorem apply_inv_apply (γ : E ≃ᵃⁱ[ℝ] E) (x : E) : γ (γ⁻¹ x) = x := γ.apply_symm_apply x

theorem inv_apply_apply (γ : E ≃ᵃⁱ[ℝ] E) (x : E) : γ⁻¹ (γ x) = x := γ.symm_apply_apply x

/-- An isometry with the rotation part `1` is a translation. -/
theorem eq_constVAdd_of_linear_eq_one {γ : E ≃ᵃⁱ[ℝ] E} (h : γ.linearIsometryEquiv = 1) :
    γ = constVAdd ℝ E (γ 0) := by
  ext x
  rw [apply_eq_linear_add, h]
  simp [add_comm]

end AffineIsometryEquiv

theorem Subgroup.affineIsometry_smul_def (Γ : Subgroup (E ≃ᵃⁱ[ℝ] E)) (γ : Γ) (x : E) :
    γ • x = (γ : E ≃ᵃⁱ[ℝ] E) x := rfl

instance Subgroup.isIsometricSMul_affineIsometryEquiv (Γ : Subgroup (E ≃ᵃⁱ[ℝ] E)) :
    IsIsometricSMul Γ E :=
  ⟨fun γ => (γ : E ≃ᵃⁱ[ℝ] E).isometry⟩

end action

namespace FlatOrbifold

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ### Crystallographic groups -/

/-- A crystallographic group: a discrete group of isometries of the Euclidean space `E` with compact
quotient. Fixed points are allowed. -/
class IsCrystallographic (Γ : Subgroup (E ≃ᵃⁱ[ℝ] E)) : Prop where
  discrete : ProperlyDiscontinuousSMul Γ E
  cocompact : CompactSpace (MulAction.orbitRel.Quotient Γ E)

section criteria

variable {Γ : Subgroup (E ≃ᵃⁱ[ℝ] E)}

/-- The action of `Γ` is properly discontinuous if and only if every ball contains finitely many of
the points `γ 0`, counted with multiplicity. -/
theorem properlyDiscontinuousSMul_iff [FiniteDimensional ℝ E] :
    ProperlyDiscontinuousSMul Γ E ↔ ∀ r : ℝ, {γ ∈ Γ | ‖γ (0 : E)‖ ≤ r}.Finite := by
  constructor
  · intro h r
    have h1 := h.finite_disjoint_inter_image (isCompact_singleton (x := (0 : E)))
      (isCompact_closedBall (0 : E) r)
    refine (h1.image Subtype.val).subset ?_
    rintro γ ⟨hγ, hr⟩
    refine ⟨⟨γ, hγ⟩, ⟨γ 0, ⟨0, rfl, rfl⟩, ?_⟩, rfl⟩
    simpa using hr
  · refine fun h => ⟨fun {K L} hK hL => ?_⟩
    obtain ⟨r, hr⟩ := hK.isBounded.exists_norm_le
    obtain ⟨s, hs⟩ := hL.isBounded.exists_norm_le
    refine Set.Finite.of_finite_image ((h (r + s)).subset ?_) Subtype.val_injective.injOn
    rintro _ ⟨γ, ⟨_, ⟨x, hx, rfl⟩, hy⟩, rfl⟩
    refine ⟨γ.2, ?_⟩
    have h1 : ‖(γ : E ≃ᵃⁱ[ℝ] E) x‖ ≤ s := hs _ hy
    have h2 : ‖(γ : E ≃ᵃⁱ[ℝ] E) 0 - (γ : E ≃ᵃⁱ[ℝ] E) x‖ = ‖x‖ := by
      rw [← dist_eq_norm, (γ : E ≃ᵃⁱ[ℝ] E).dist_map, dist_zero_left]
    have h3 := norm_add_le ((γ : E ≃ᵃⁱ[ℝ] E) 0 - (γ : E ≃ᵃⁱ[ℝ] E) x) ((γ : E ≃ᵃⁱ[ℝ] E) x)
    rw [sub_add_cancel, h2] at h3
    linarith [hr x hx]

/-- The quotient `E / Γ` is compact if and only if every point can be moved into one ball. -/
theorem compactSpace_quotient_iff [FiniteDimensional ℝ E] :
    CompactSpace (MulAction.orbitRel.Quotient Γ E) ↔ ∃ R : ℝ, ∀ x : E, ∃ γ ∈ Γ, ‖γ x‖ ≤ R := by
  let π : E → MulAction.orbitRel.Quotient Γ E := Quotient.mk (MulAction.orbitRel Γ E)
  have hπ : Continuous π := continuous_quotient_mk'
  constructor
  · intro h
    have h1 (k : ℕ) : IsOpen (π '' ball 0 k) := isOpenMap_quotient_mk'_mul _ isOpen_ball
    have h2 : (univ : Set (MulAction.orbitRel.Quotient Γ E)) ⊆ ⋃ k : ℕ, π '' ball 0 k := by
      intro q _
      obtain ⟨x, rfl⟩ := Quotient.exists_rep q
      obtain ⟨k, hk⟩ := exists_nat_gt ‖x‖
      exact mem_iUnion.2 ⟨k, x, by simpa using hk, rfl⟩
    obtain ⟨k, hk⟩ := isCompact_univ.elim_directed_cover _ h1 h2
      (Monotone.directed_le fun i j hij => image_mono (ball_subset_ball (by exact_mod_cast hij)))
    refine ⟨k, fun x => ?_⟩
    obtain ⟨y, hy, hxy⟩ := hk (mem_univ (π x))
    obtain ⟨γ, hγ⟩ := (MulAction.orbitRel_apply.1 (Quotient.exact hxy) : y ∈ MulAction.orbit Γ x)
    refine ⟨γ, γ.2, ?_⟩
    rw [← Subgroup.affineIsometry_smul_def]
    change ‖(fun m : Γ => m • x) γ‖ ≤ k
    rw [hγ]
    exact (mem_ball_zero_iff.1 hy).le
  · rintro ⟨R, hR⟩
    refine ⟨?_⟩
    have h1 : (univ : Set (MulAction.orbitRel.Quotient Γ E)) = π '' closedBall 0 R := by
      refine (eq_univ_of_forall fun q => ?_).symm
      obtain ⟨x, rfl⟩ := Quotient.exists_rep q
      obtain ⟨γ, hγ, h2⟩ := hR x
      exact ⟨γ x, by simpa using h2,
        Quotient.sound (MulAction.orbitRel_apply.2 ⟨⟨γ, hγ⟩, rfl⟩)⟩
    rw [h1]
    exact (isCompact_closedBall 0 R).image hπ

/-- The same in terms of orbits. -/
theorem isCrystallographic_iff [FiniteDimensional ℝ E] :
    IsCrystallographic Γ ↔ (∀ r : ℝ, {γ ∈ Γ | ‖γ (0 : E)‖ ≤ r}.Finite) ∧
      ∃ R : ℝ, ∀ x : E, ∃ γ ∈ Γ, ‖γ x‖ ≤ R := by
  rw [← properlyDiscontinuousSMul_iff, ← compactSpace_quotient_iff]
  exact ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩

/-- "Discrete" is meant in the topology of pointwise convergence of isometries. -/
theorem properlyDiscontinuousSMul_iff_discreteTopology [FiniteDimensional ℝ E] :
    ProperlyDiscontinuousSMul Γ E ↔
      DiscreteTopology ((fun (γ : E ≃ᵃⁱ[ℝ] E) (x : E) => γ x) '' (Γ : Set (E ≃ᵃⁱ[ℝ] E))) := by
  rw [properlyDiscontinuousSMul_iff, discreteTopology_subtype_iff']
  constructor
  · rintro h _ ⟨γ, hγ, rfl⟩
    let S : Set (E → E) := (fun (γ : E ≃ᵃⁱ[ℝ] E) (x : E) => γ x) '' {δ ∈ Γ | ‖δ 0‖ ≤ ‖γ 0‖ + 1}
    have hS : S.Finite := (h _).image _
    refine ⟨{f | ‖f 0‖ < ‖γ 0‖ + 1} ∩ (S \ {fun x => γ x})ᶜ, ?_, ?_⟩
    · exact (isOpen_lt (by fun_prop) continuous_const).inter
        (hS.subset sdiff_subset).isClosed.isOpen_compl
    · ext f
      constructor
      · rintro ⟨⟨h1, h2⟩, δ, hδ, rfl⟩
        by_contra h3
        exact h2 ⟨⟨δ, ⟨hδ, le_of_lt h1⟩, rfl⟩, h3⟩
      · rintro rfl
        exact ⟨⟨by simp, fun h => h.2 rfl⟩, γ, hγ, rfl⟩
  · intro h r
    obtain ⟨U, hU, h1⟩ := h (fun x => (1 : E ≃ᵃⁱ[ℝ] E) x) ⟨1, one_mem Γ, rfl⟩
    have h2 : (fun x => (1 : E ≃ᵃⁱ[ℝ] E) x) ∈ U :=
      (h1.symm.subset (mem_singleton _)).1
    -- only `1` moves the points of a finite set `I` by less than `ε`
    obtain ⟨I, ε, hε, h3⟩ : ∃ I : Finset E, ∃ ε > 0, ∀ γ ∈ Γ, (∀ x ∈ I, dist (γ x) x < ε) →
        γ = 1 := by
      obtain ⟨I, u, hu, hI⟩ := isOpen_pi_iff.1 hU _ h2
      have h3 (x : E) : ∃ ε > 0, x ∈ I → ball x ε ⊆ u x := by
        by_cases hx : x ∈ I
        · obtain ⟨ε, hε, h4⟩ := Metric.isOpen_iff.1 (hu x hx).1 _ (hu x hx).2
          exact ⟨ε, hε, fun _ => h4⟩
        · exact ⟨1, one_pos, fun h => absurd h hx⟩
      choose ε hε h4 using h3
      obtain ⟨ε', hε', h5⟩ : ∃ ε' > 0, ∀ x ∈ I, ε' ≤ ε x := by
        rcases I.eq_empty_or_nonempty with rfl | hne
        · exact ⟨1, one_pos, by simp⟩
        · obtain ⟨x, _, hx'⟩ := I.exists_min_image ε hne
          exact ⟨ε x, hε x, hx'⟩
      refine ⟨I, ε', hε', fun γ hγ h6 => ?_⟩
      have h7 : (fun x => γ x) ∈ U ∩ (fun (γ : E ≃ᵃⁱ[ℝ] E) (x : E) => γ x) '' Γ :=
        ⟨hI fun x hx => h4 x hx (mem_ball.2 ((h6 x hx).trans_le (h5 x hx))), γ, hγ, rfl⟩
      rw [h1, mem_singleton_iff] at h7
      ext x
      exact congrFun h7 x
    -- so the elements of `Γ` which move `0` by at most `r` are separated on `I`
    let ev : (E ≃ᵃⁱ[ℝ] E) → (I → E) := fun γ x => γ x
    have h4 : ∀ γ ∈ Γ, ∀ δ ∈ Γ, dist (ev γ) (ev δ) < ε → γ = δ := by
      intro γ hγ δ hδ h5
      rw [dist_pi_lt_iff hε] at h5
      have h6 := h3 (δ⁻¹ * γ) (mul_mem (inv_mem hδ) hγ) fun x hx => by
        rw [← δ.dist_map, AffineIsometryEquiv.coe_mul, Function.comp_apply,
          δ.apply_inv_apply]
        exact h5 ⟨x, hx⟩
      rwa [inv_mul_eq_one, eq_comm] at h6
    refine Set.Finite.of_finite_image (f := ev) ?_ fun γ hγ δ hδ h5 =>
      h4 γ hγ.1 δ hδ.1 (by rw [h5, dist_self]; exact hε)
    refine Metric.finite_of_isBounded_of_separated ?_ hε ?_
    · obtain ⟨R, hR⟩ := I.finite_toSet.isBounded.exists_norm_le
      refine (isBounded_iff_forall_norm_le).2 ⟨max R 0 + r, ?_⟩
      rintro _ ⟨γ, ⟨_, hr⟩, rfl⟩
      have h5 : 0 ≤ r := (norm_nonneg _).trans hr
      refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun x => ?_
      change ‖γ x‖ ≤ _
      rw [γ.apply_eq_linear_add]
      refine (norm_add_le _ _).trans (add_le_add ?_ hr)
      rw [LinearIsometryEquiv.norm_map]
      exact (hR x x.2).trans (le_max_left _ _)
    · rintro _ ⟨γ, hγ, rfl⟩ _ ⟨δ, hδ, rfl⟩ h5
      rw [h4 γ hγ.1 δ hδ.1 h5]

end criteria

section consequences

variable [FiniteDimensional ℝ E] (Γ : Subgroup (E ≃ᵃⁱ[ℝ] E)) [IsCrystallographic Γ]

theorem finite_norm_apply_zero_le (r : ℝ) : {γ ∈ Γ | ‖γ (0 : E)‖ ≤ r}.Finite :=
  (isCrystallographic_iff.1 ‹_›).1 r

theorem exists_norm_apply_le : ∃ R : ℝ, ∀ x : E, ∃ γ ∈ Γ, ‖γ x‖ ≤ R :=
  (isCrystallographic_iff.1 ‹_›).2

/-- Every point is close to a point of the orbit of `0`. -/
theorem exists_dist_apply_zero_le : ∃ R : ℝ, ∀ x : E, ∃ γ ∈ Γ, ‖γ 0 - x‖ ≤ R := by
  obtain ⟨R, hR⟩ := exists_norm_apply_le Γ
  refine ⟨R, fun x => ?_⟩
  obtain ⟨γ, hγ, h⟩ := hR x
  refine ⟨γ⁻¹, inv_mem hγ, ?_⟩
  rwa [← dist_eq_norm, ← γ.dist_map, γ.apply_inv_apply, dist_zero_left]

/-- A crystallographic group is countable. -/
theorem countable_of_isCrystallographic : Countable Γ := by
  have h : (Γ : Set (E ≃ᵃⁱ[ℝ] E)) = ⋃ k : ℕ, {γ ∈ Γ | ‖γ (0 : E)‖ ≤ k} := by
    ext γ
    simp only [SetLike.mem_coe, mem_iUnion, mem_ofPred_eq, exists_and_left, iff_self_and]
    exact fun _ => exists_nat_ge _
  change (Γ : Set (E ≃ᵃⁱ[ℝ] E)).Countable
  rw [h]
  exact countable_iUnion fun k => (finite_norm_apply_zero_le Γ k).countable

end consequences

/-! ### Lattices and tori -/

/-- The group of the translations by the vectors of `L`. The orbifold is the torus `E / L`. -/
def translations (L : Submodule ℤ E) : Subgroup (E ≃ᵃⁱ[ℝ] E) where
  carrier := {γ | ∃ v ∈ L, ∀ x, γ x = v + x}
  mul_mem' := by
    rintro γ δ ⟨v, hv, h⟩ ⟨w, hw, h'⟩
    exact ⟨v + w, add_mem hv hw, fun x => by simp [h, h', add_assoc]⟩
  one_mem' := ⟨0, zero_mem L, by simp⟩
  inv_mem' := by
    rintro γ ⟨v, hv, h⟩
    refine ⟨-v, neg_mem hv, fun x => ?_⟩
    apply γ.injective
    rw [h (-v + x), add_neg_cancel_left]
    exact γ.apply_symm_apply x

theorem mem_translations {L : Submodule ℤ E} {γ : E ≃ᵃⁱ[ℝ] E} :
    γ ∈ translations L ↔ ∃ v ∈ L, ∀ x, γ x = v + x := Iff.rfl

theorem constVAdd_mem_translations {L : Submodule ℤ E} {v : E} :
    AffineIsometryEquiv.constVAdd ℝ E v ∈ translations L ↔ v ∈ L := by
  refine ⟨?_, fun h => ⟨v, h, fun _ => rfl⟩⟩
  rintro ⟨w, hw, h⟩
  have h1 := h 0
  simp only [AffineIsometryEquiv.coe_constVAdd, vadd_eq_add, add_zero] at h1
  rwa [h1]

theorem forall_mem_translations {L : Submodule ℤ E} {p : (E ≃ᵃⁱ[ℝ] E) → Prop} :
    (∀ γ ∈ translations L, p γ) ↔ ∀ v ∈ L, p (AffineIsometryEquiv.constVAdd ℝ E v) := by
  refine ⟨fun h v hv => h _ (constVAdd_mem_translations.2 hv), ?_⟩
  rintro h γ ⟨v, hv, h1⟩
  have h2 : γ = AffineIsometryEquiv.constVAdd ℝ E v := by ext x; exact h1 x
  exact h2 ▸ h v hv

/-- The vectors of `L` as translations. -/
noncomputable def translationsEquiv (L : Submodule ℤ E) : L ≃ translations L where
  toFun v := ⟨AffineIsometryEquiv.constVAdd ℝ E (v : E), constVAdd_mem_translations.2 v.2⟩
  invFun γ := ⟨(γ : E ≃ᵃⁱ[ℝ] E) 0, by
    obtain ⟨v, hv, h⟩ := γ.2
    rw [h, add_zero]
    exact hv⟩
  left_inv v := by ext; simp
  right_inv γ := by
    obtain ⟨γ, v, hv, h⟩ := γ
    ext x
    simp [h]

theorem translationsEquiv_smul (L : Submodule ℤ E) (v : L) (x : E) :
    translationsEquiv L v • x = v +ᵥ x := rfl

/-- The dual lattice. -/
def dual (L : Submodule ℤ E) : Submodule ℤ E where
  carrier := {ξ | ∀ v ∈ L, ∃ k : ℤ, ⟪ξ, v⟫ = k}
  add_mem' := by
    intro ξ η hξ hη v hv
    obtain ⟨k, hk⟩ := hξ v hv
    obtain ⟨l, hl⟩ := hη v hv
    exact ⟨k + l, by rw [inner_add_left, hk, hl]; push_cast; ring⟩
  zero_mem' := fun v _ => ⟨0, by simp⟩
  smul_mem' := by
    intro c ξ hξ v hv
    obtain ⟨k, hk⟩ := hξ v hv
    refine ⟨c * k, ?_⟩
    rw [← Int.cast_smul_eq_zsmul ℝ c ξ, real_inner_smul_left, hk]; push_cast; ring

theorem mem_dual {L : Submodule ℤ E} {ξ : E} : ξ ∈ dual L ↔ ∀ v ∈ L, ∃ k : ℤ, ⟪ξ, v⟫ = k :=
  Iff.rfl

/-- `dual L` is the dual submodule of Mathlib for the inner product. -/
theorem dual_eq_dualSubmodule (L : Submodule ℤ E) :
    dual L = LinearMap.BilinForm.dualSubmodule (innerₗ E) L := by
  ext ξ
  rw [mem_dual, LinearMap.BilinForm.mem_dualSubmodule]
  refine forall₂_congr fun v _ => ?_
  rw [Submodule.mem_one]
  exact exists_congr fun k => eq_comm

/-- The translations by the vectors of a lattice are a crystallographic group. -/
instance isCrystallographic_translations [FiniteDimensional ℝ E] (L : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L] : IsCrystallographic (translations L) := by
  let b := (Free.chooseBasis ℤ L).ofZLatticeBasis ℝ L
  have hb : Submodule.span ℤ (range b) = L := (Free.chooseBasis ℤ L).ofZLatticeBasis_span ℝ L
  refine isCrystallographic_iff.2 ⟨fun r => ?_, ∑ i, ‖b i‖, fun x => ?_⟩
  · have h1 : (closedBall 0 r ∩ (L : Set E)).Finite := by
      rw [← hb]
      exact ZSpan.setFinite_inter b isBounded_closedBall
    refine (h1.image (AffineIsometryEquiv.constVAdd ℝ E)).subset ?_
    rintro γ ⟨⟨v, hv, h⟩, hr⟩
    refine ⟨v, ⟨?_, hv⟩, by ext x; exact (h x).symm⟩
    simpa [h] using hr
  · refine ⟨AffineIsometryEquiv.constVAdd ℝ E (-(ZSpan.floor b x : E)), ?_, ?_⟩
    · rw [constVAdd_mem_translations]
      exact neg_mem (hb.le (ZSpan.floor b x).2)
    · have h1 := ZSpan.norm_fract_le b x
      rwa [ZSpan.fract_apply, sub_eq_neg_add] at h1

/-- The vectors `v` for which the translation by `v` lies in `Γ`. -/
def translationLattice (Γ : Subgroup (E ≃ᵃⁱ[ℝ] E)) : Submodule ℤ E where
  carrier := {v | AffineIsometryEquiv.constVAdd ℝ E v ∈ Γ}
  add_mem' := by
    intro v w hv hw
    have h : AffineIsometryEquiv.constVAdd ℝ E (v + w) = AffineIsometryEquiv.constVAdd ℝ E v *
        AffineIsometryEquiv.constVAdd ℝ E w := by ext x; simp [add_assoc]
    change _ ∈ Γ
    rw [h]
    exact mul_mem hv hw
  zero_mem' := by
    have h : AffineIsometryEquiv.constVAdd ℝ E (0 : E) = 1 := by ext x; simp
    change _ ∈ Γ
    rw [h]
    exact one_mem Γ
  smul_mem' := by
    intro c v hv
    let f : Multiplicative E →* (E ≃ᵃⁱ[ℝ] E) :=
      { toFun := fun v => AffineIsometryEquiv.constVAdd ℝ E v.toAdd
        map_one' := by ext x; simp
        map_mul' := fun v w => by ext x; simp [add_assoc] }
    have h : AffineIsometryEquiv.constVAdd ℝ E (c • v) =
        AffineIsometryEquiv.constVAdd ℝ E v ^ c :=
      map_zpow f (Multiplicative.ofAdd v) c
    change _ ∈ Γ
    rw [h]
    exact zpow_mem hv c

theorem mem_translationLattice {Γ : Subgroup (E ≃ᵃⁱ[ℝ] E)} {v : E} :
    v ∈ translationLattice Γ ↔ AffineIsometryEquiv.constVAdd ℝ E v ∈ Γ := Iff.rfl

theorem translationLattice_translations (L : Submodule ℤ E) :
    translationLattice (translations L) = L := by
  ext v
  exact constVAdd_mem_translations

theorem translations_translationLattice_le (Γ : Subgroup (E ≃ᵃⁱ[ℝ] E)) :
    translations (translationLattice Γ) ≤ Γ :=
  forall_mem_translations.2 fun _ hv => hv

/-- The rotation part of an element of `Γ` maps the lattice of the translations into itself. -/
theorem linear_mem_translationLattice {Γ : Subgroup (E ≃ᵃⁱ[ℝ] E)} {γ : E ≃ᵃⁱ[ℝ] E} (hγ : γ ∈ Γ)
    {v : E} (hv : v ∈ translationLattice Γ) :
    γ.linearIsometryEquiv v ∈ translationLattice Γ := by
  have h : AffineIsometryEquiv.constVAdd ℝ E (γ.linearIsometryEquiv v) =
      γ * AffineIsometryEquiv.constVAdd ℝ E v * γ⁻¹ := by
    ext x
    have h1 := γ.map_vadd (γ⁻¹ x) v
    rw [γ.apply_inv_apply] at h1
    exact h1.symm
  rw [mem_translationLattice, h]
  exact mul_mem (mul_mem hγ hv) (inv_mem hγ)

/-! ### A group with fixed points: the segment -/

/-- The group of the maps `x ↦ k + x` and `x ↦ k - x`, `k ∈ ℤ`. The orbifold is a segment. -/
noncomputable def segmentGroup : Subgroup (ℝ ≃ᵃⁱ[ℝ] ℝ) :=
  Subgroup.closure {γ | (∀ x, γ x = 1 + x) ∨ ∀ x, γ x = -x}

theorem mem_segmentGroup {γ : ℝ ≃ᵃⁱ[ℝ] ℝ} :
    γ ∈ segmentGroup ↔ ∃ k : ℤ, (∀ x, γ x = k + x) ∨ ∀ x, γ x = k - x := by
  constructor
  · intro h
    induction h using Subgroup.closure_induction with
    | mem γ h =>
      rcases h with h | h
      · exact ⟨1, Or.inl (by simpa using h)⟩
      · exact ⟨0, Or.inr (by simpa using h)⟩
    | one => exact ⟨0, Or.inl (by simp)⟩
    | mul γ δ _ _ h1 h2 =>
      obtain ⟨k, hk | hk⟩ := h1 <;> obtain ⟨l, hl | hl⟩ := h2
      · exact ⟨k + l, Or.inl fun x => by simp [hk, hl]; ring⟩
      · exact ⟨k + l, Or.inr fun x => by simp [hk, hl]; ring⟩
      · exact ⟨k - l, Or.inr fun x => by simp [hk, hl]; ring⟩
      · exact ⟨k - l, Or.inl fun x => by simp [hk, hl]; ring⟩
    | inv γ _ h1 =>
      obtain ⟨k, hk | hk⟩ := h1
      · refine ⟨-k, Or.inl fun x => γ.injective ?_⟩
        rw [γ.apply_inv_apply, hk]; push_cast; ring
      · refine ⟨k, Or.inr fun x => γ.injective ?_⟩
        rw [γ.apply_inv_apply, hk]; ring
  · have h1 (k : ℤ) : AffineIsometryEquiv.constVAdd ℝ ℝ (k : ℝ) ∈ segmentGroup := by
      have h2 : (1 : ℝ) ∈ translationLattice segmentGroup :=
        Subgroup.subset_closure (Or.inl fun _ => rfl)
      have h3 := Submodule.smul_mem _ k h2
      rwa [zsmul_eq_mul, mul_one] at h3
    rintro ⟨k, h | h⟩
    · have h2 : γ = AffineIsometryEquiv.constVAdd ℝ ℝ (k : ℝ) := by ext x; exact h x
      exact h2 ▸ h1 k
    · let σ : ℝ ≃ᵃⁱ[ℝ] ℝ := (LinearIsometryEquiv.neg ℝ).toAffineIsometryEquiv
      have h2 : σ ∈ segmentGroup := Subgroup.subset_closure (Or.inr fun _ => rfl)
      have h3 : γ = AffineIsometryEquiv.constVAdd ℝ ℝ (k : ℝ) * σ := by
        ext x
        rw [h, sub_eq_add_neg]
        rfl
      exact h3 ▸ mul_mem (h1 k) h2

/-- The group of the segment is crystallographic. It has fixed points: `x ↦ k - x` fixes `k / 2`. -/
instance isCrystallographic_segmentGroup : IsCrystallographic segmentGroup := by
  refine isCrystallographic_iff.2 ⟨fun r => ?_, 1, fun x => ?_⟩
  · -- an element is determined by the values at `0` and `1`
    have h1 : ((fun k : ℤ => (k : ℝ)) ⁻¹' closedBall 0 (r + 1)).Finite :=
      (Int.isClosedEmbedding_coe_real.isCompact_preimage
        (isCompact_closedBall _ _)).finite_of_discrete
    let ev : (ℝ ≃ᵃⁱ[ℝ] ℝ) → ℝ × ℝ := fun γ => (γ 0, γ 1)
    have h2 := (h1.image fun k : ℤ => (k : ℝ)).prod (h1.image fun k : ℤ => (k : ℝ))
    refine Set.Finite.of_finite_image (f := ev) (h2.subset ?_) ?_
    · rintro _ ⟨γ, ⟨hγ, hr⟩, rfl⟩
      obtain ⟨k, hk | hk⟩ := mem_segmentGroup.1 hγ
      · have h3 : |(k : ℝ)| ≤ r := by simpa [hk] using hr
        refine ⟨⟨k, ?_, ?_⟩, ⟨k + 1, ?_, ?_⟩⟩
        · simpa using h3.trans (by linarith)
        · simp [ev, hk]
        · have := abs_add_le (k : ℝ) 1
          simp only [abs_one] at this
          simpa using this.trans (by linarith)
        · simp [ev, hk]
      · have h3 : |(k : ℝ)| ≤ r := by simpa [hk] using hr
        refine ⟨⟨k, ?_, ?_⟩, ⟨k - 1, ?_, ?_⟩⟩
        · simpa using h3.trans (by linarith)
        · simp [ev, hk]
        · have := abs_sub (k : ℝ) 1
          simp only [abs_one] at this
          simpa using this.trans (by linarith)
        · simp [ev, hk]
    · rintro γ ⟨hγ, _⟩ δ ⟨hδ, _⟩ h
      have h3 : γ 0 = δ 0 := congrArg Prod.fst h
      have h4 : γ 1 = δ 1 := congrArg Prod.snd h
      ext x
      obtain ⟨k, hk | hk⟩ := mem_segmentGroup.1 hγ <;>
        obtain ⟨l, hl | hl⟩ := mem_segmentGroup.1 hδ <;>
        simp only [hk, hl] at h3 h4 ⊢ <;> linarith
  · refine ⟨AffineIsometryEquiv.constVAdd ℝ ℝ ((-⌊x⌋ : ℤ) : ℝ),
      mem_segmentGroup.2 ⟨-⌊x⌋, Or.inl fun _ => rfl⟩, ?_⟩
    have h1 : AffineIsometryEquiv.constVAdd ℝ ℝ ((-⌊x⌋ : ℤ) : ℝ) x = Int.fract x := by
      simp [Int.fract, sub_eq_neg_add]
    rw [h1, Real.norm_eq_abs, abs_of_nonneg (Int.fract_nonneg x)]
    exact (Int.fract_lt_one x).le

end FlatOrbifold
