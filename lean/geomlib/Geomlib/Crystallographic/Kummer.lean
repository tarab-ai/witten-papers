/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Crystallographic.AverageWave
import Geomlib.Crystallographic.Density
import Geomlib.Crystallographic.Torus

/-!
# The quotient of a flat torus by `x ↦ -x`

For a lattice `L` in a Euclidean space `E` the maps `x ↦ x + v` and `x ↦ -x + v`, `v ∈ L`, form a
crystallographic group `kummerGroup L`. The orbifold is `T / ±1`, where `T = E / L`.

## Main statements

* `FlatOrbifold.translationLattice_kummerGroup`, `FlatOrbifold.card_pointGroup_kummerGroup`.
* `FlatOrbifold.volume_kummerGroup`: the volume is half the volume of the torus.
* `FlatOrbifold.cos_mem_eigenspace_kummerGroup`: all functions `cos (2π ξ · x)`, `ξ` in the dual
  lattice, are eigenfunctions of the quotient.
* `FlatOrbifold.eigenvalue_one_kummerGroup`: the lowest eigenvalue is that of the torus.
* `FlatOrbifold.card_stabilizer_kummerGroup`: the points of `L / 2` have two elements in their
  isotropy group.
-/

open Module Set Metric Filter Real MeasureTheory LatticeFourier
open scoped RealInnerProductSpace

namespace FlatOrbifold

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The group of the maps `x ↦ x + v` and `x ↦ -x + v`, `v ∈ L`. -/
def kummerGroup (L : Submodule ℤ E) : Subgroup (E ≃ᵃⁱ[ℝ] E) where
  carrier := {γ | ∃ v ∈ L, (∀ x, γ x = x + v) ∨ ∀ x, γ x = -x + v}
  mul_mem' := by
    rintro γ δ ⟨v, hv, h⟩ ⟨w, hw, h'⟩
    rcases h with h | h
    · refine ⟨w + v, add_mem hw hv, h'.imp (fun h' x => ?_) fun h' x => ?_⟩ <;>
      · rw [AffineIsometryEquiv.coe_mul, Function.comp_apply, h, h', add_assoc]
    · refine ⟨-w + v, add_mem (neg_mem hw) hv, h'.symm.imp (fun h' x => ?_) fun h' x => ?_⟩ <;>
      · rw [AffineIsometryEquiv.coe_mul, Function.comp_apply, h, h']
        abel
  one_mem' := ⟨0, zero_mem L, Or.inl fun x => by simp⟩
  inv_mem' := by
    rintro γ ⟨v, hv, h | h⟩
    · refine ⟨-v, neg_mem hv, Or.inl fun x => γ.injective ?_⟩
      rw [AffineIsometryEquiv.apply_inv_apply, h, neg_add_cancel_right]
    · refine ⟨v, hv, Or.inr fun x => γ.injective ?_⟩
      rw [AffineIsometryEquiv.apply_inv_apply, h]
      abel

/-- The elements are the translations `x ↦ x + v` and the reflections `x ↦ -x + v`. -/
theorem mem_kummerGroup {L : Submodule ℤ E} {γ : E ≃ᵃⁱ[ℝ] E} :
    γ ∈ kummerGroup L ↔ ∃ v ∈ L, (∀ x, γ x = x + v) ∨ ∀ x, γ x = -x + v := Iff.rfl

/-- The lattice is a subgroup. -/
theorem translations_le_kummerGroup (L : Submodule ℤ E) : translations L ≤ kummerGroup L := by
  rintro γ ⟨v, hv, h⟩
  exact ⟨v, hv, Or.inl fun x => by rw [h, add_comm]⟩

/-- The reflection `x ↦ -x + v`. -/
noncomputable def pointReflect (v : E) : E ≃ᵃⁱ[ℝ] E :=
  AffineIsometryEquiv.constVAdd ℝ E v * (LinearIsometryEquiv.neg ℝ).toAffineIsometryEquiv

/-- The values of the reflection. -/
theorem pointReflect_apply (v x : E) : pointReflect v x = -x + v := add_comm v (-x)

/-- The reflections with `v ∈ L` belong to the group. -/
theorem pointReflect_mem {L : Submodule ℤ E} {v : E} (hv : v ∈ L) :
    pointReflect v ∈ kummerGroup L := ⟨v, hv, Or.inr (pointReflect_apply v)⟩

/-- The translations in the group are those by the vectors of `L`. -/
theorem translationLattice_kummerGroup (L : Submodule ℤ E) :
    translationLattice (kummerGroup L) = L := by
  ext v
  rw [mem_translationLattice]
  refine ⟨?_, fun hv => ⟨v, hv, Or.inl fun x => add_comm v x⟩⟩
  rintro ⟨w, hw, h | h⟩ <;>
  · have h1 := h 0
    simp only [AffineIsometryEquiv.coe_constVAdd, vadd_eq_add, add_zero, zero_add, neg_zero] at h1
    rwa [h1]

variable [FiniteDimensional ℝ E] (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]

/-- The group is crystallographic. -/
instance isCrystallographic_kummerGroup : IsCrystallographic (kummerGroup L) := by
  obtain ⟨h1, R, h2⟩ := isCrystallographic_iff.1 (isCrystallographic_translations L)
  refine isCrystallographic_iff.2 ⟨fun r => ?_, R, fun x => ?_⟩
  · refine ((h1 r).union ((h1 r).image fun γ => pointReflect (γ 0))).subset ?_
    rintro γ ⟨⟨v, hv, h | h⟩, hr⟩
    · exact Or.inl ⟨⟨v, hv, fun x => by rw [h, add_comm]⟩, hr⟩
    · refine Or.inr ⟨AffineIsometryEquiv.constVAdd ℝ E v, ⟨constVAdd_mem_translations.2 hv, ?_⟩, ?_⟩
      · rw [h] at hr
        simpa using hr
      · ext x
        rw [pointReflect_apply, h]
        simp
  · obtain ⟨γ, hγ, h⟩ := h2 x
    exact ⟨γ, translations_le_kummerGroup L hγ, h⟩

variable [Nontrivial E]

/-- The point group is `{1, -1}`. -/
theorem card_pointGroup_kummerGroup : Fintype.card (pointGroup (kummerGroup L)) = 2 := by
  have h1 : (pointGroup (kummerGroup L) : Set (E ≃ₗᵢ[ℝ] E)) = {1, LinearIsometryEquiv.neg ℝ} := by
    ext A
    rw [mem_insert_iff, mem_singleton_iff, SetLike.mem_coe]
    constructor
    · rintro ⟨γ, ⟨v, -, h | h⟩, rfl⟩
      · refine Or.inl (LinearIsometryEquiv.ext fun x => ?_)
        have h2 := γ.apply_eq_linear_add x
        rw [h, h, zero_add] at h2
        exact (add_right_cancel h2).symm
      · refine Or.inr (LinearIsometryEquiv.ext fun x => ?_)
        have h2 := γ.apply_eq_linear_add x
        rw [h, h, neg_zero, zero_add] at h2
        exact (add_right_cancel h2).symm
    · rintro (rfl | rfl)
      · exact one_mem _
      · exact linear_mem_pointGroup (pointReflect_mem (zero_mem L))
  have h2 : (1 : E ≃ₗᵢ[ℝ] E) ≠ LinearIsometryEquiv.neg ℝ := fun h => by
    obtain ⟨x, hx⟩ := exists_ne (0 : E)
    have h3 : x = -x := congrArg (fun A : E ≃ₗᵢ[ℝ] E => A x) h
    have h4 : (2 : ℝ) • x = 0 := by
      rw [two_smul]
      nth_rewrite 1 [h3]
      exact neg_add_cancel x
    exact hx ((smul_eq_zero.1 h4).resolve_left two_ne_zero)
  rw [← Nat.card_eq_fintype_card]
  change Nat.card (pointGroup (kummerGroup L) : Set (E ≃ₗᵢ[ℝ] E)) = 2
  rw [h1, Nat.card_coe_set_eq, ncard_pair h2]

/-- The volume of `T / ±1` is half the volume of `T`. -/
theorem volume_kummerGroup [MeasurableSpace E] [BorelSpace E] :
    FlatOrbifold.volume (kummerGroup L) = ZLattice.covolume L volume / 2 := by
  have h1 := covolume_eq_card_mul_volume (kummerGroup L)
  rw [card_pointGroup_kummerGroup, translationLattice_kummerGroup] at h1
  rw [h1]
  push_cast
  ring

omit [DiscreteTopology L] [IsZLattice ℝ L] [Nontrivial E] in
/-- **All functions `cos (2π ξ · x)` survive on `T / ±1`**, `ξ` in the dual lattice. -/
theorem cos_mem_eigenspace_kummerGroup {ξ : E} (hξ : ξ ∈ dual L) :
    (fun x => (Real.cos (2 * π * ⟪ξ, x⟫) : ℂ)) ∈
      eigenspace (kummerGroup L) (4 * π ^ 2 * ‖ξ‖ ^ 2) := by
  have h1 : (fun x => (Real.cos (2 * π * ⟪ξ, x⟫) : ℂ)) = (1 / 2 : ℂ) • (wave ξ + wave (-ξ)) := by
    ext x
    rw [Pi.smul_apply, Pi.add_apply, wave, wave, Complex.ofReal_cos, Complex.cos, smul_eq_mul,
      inner_neg_left]
    push_cast
    ring_nf
  have h2 : (fun x => (Real.cos (2 * π * ⟪ξ, x⟫) : ℂ)) ∈
      eigenspace (translations L) (4 * π ^ 2 * ‖ξ‖ ^ 2) := by
    rw [h1]
    exact Submodule.smul_mem _ _ (add_mem (wave_mem_eigenspace_translations ⟨hξ, rfl⟩)
      (wave_mem_eigenspace_translations ⟨neg_mem hξ, by rw [norm_neg]⟩))
  refine ⟨h2.1, ?_, h2.2.2⟩
  have h3 := forall_mem_translations.1 h2.2.1
  rintro γ ⟨v, hv, h | h⟩ x
  · rw [h, add_comm]
    exact h3 v hv x
  · rw [h, add_comm]
    refine (h3 v hv (-x)).trans ?_
    simp

/-- **The lowest eigenvalue of `T / ±1` is that of `T`.** -/
theorem eigenvalue_one_kummerGroup :
    eigenvalue (kummerGroup L) 1 = eigenvalue (translations L) 1 := by
  refine le_antisymm ?_ ?_
  · obtain ⟨m, -, ⟨ξ, hξ, h0, rfl⟩, hm⟩ := exists_isLeast_norm_sq L
    rw [eigenvalue_one_translations L ⟨⟨ξ, hξ, h0, rfl⟩, hm⟩]
    rw [← translationLattice_kummerGroup L] at hξ
    refine eigenvalue_one_le_of_forall_wave_eq (kummerGroup L) hξ h0 (x := 0) ?_
    rintro γ ⟨v, hv, h⟩
    have h1 : γ 0 = v + 0 := by rcases h with h | h <;> simp [h]
    rw [h1]
    rw [translationLattice_kummerGroup] at hξ
    exact wave_periodic hξ v hv 0
  · refine eigenvalue_one_le_of_finrank_ne_zero (Γ := translations L)
      (eigenvalue_one_pos (kummerGroup L)).ne' fun h => ?_
    have h1 : eigenspace (translations L) (eigenvalue (kummerGroup L) 1) = ⊥ := by
      have := finiteDimensional_eigenspace_translations L (eigenvalue (kummerGroup L) 1)
      exact Submodule.finrank_eq_zero.1 h
    refine finrank_eigenspace_eigenvalue_ne_zero (kummerGroup L) 1 ?_
    rw [eq_bot_iff.2 ((eigenspace_anti (translations_le_kummerGroup L) _).trans h1.le)]
    exact finrank_bot ℂ _

end

variable {n : ℕ} [NeZero n] (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) [DiscreteTopology L]
  [IsZLattice ℝ L]

omit [DiscreteTopology L] [IsZLattice ℝ L] in
/-- The isotropy group of a point `x` with `2 x ∈ L` has two elements. -/
theorem card_stabilizer_kummerGroup {x : EuclideanSpace ℝ (Fin n)} (hx : (2 : ℝ) • x ∈ L) :
    Nat.card (MulAction.stabilizer (kummerGroup L) x) = 2 := by
  have h0 : pointReflect ((2 : ℝ) • x) x = x := by rw [pointReflect_apply]; module
  let r : MulAction.stabilizer (kummerGroup L) x := ⟨⟨_, pointReflect_mem hx⟩, h0⟩
  have h1 : r ≠ 1 := fun h => by
    obtain ⟨y, hy⟩ := exists_ne x
    have h2 : pointReflect ((2 : ℝ) • x) y = y := congrArg (fun g : MulAction.stabilizer
      (kummerGroup L) x => (g : kummerGroup L) • y) h
    rw [pointReflect_apply] at h2
    refine hy (smul_right_injective _ (two_ne_zero (α := ℝ)) ?_)
    change (2 : ℝ) • y = (2 : ℝ) • x
    rw [two_smul ℝ y]
    nth_rewrite 1 [← h2]
    module
  have h2 : ∀ g : MulAction.stabilizer (kummerGroup L) x, g = 1 ∨ g = r := by
    rintro ⟨⟨γ, v, hv, h | h⟩, hg⟩
    · left
      have h3 : γ x = x := hg
      rw [h, add_eq_left] at h3
      refine Subtype.ext (Subtype.ext (AffineIsometryEquiv.ext fun y => ?_))
      change γ y = y
      rw [h, h3, add_zero]
    · right
      have h3 : γ x = x := hg
      rw [h] at h3
      refine Subtype.ext (Subtype.ext (AffineIsometryEquiv.ext fun y => ?_))
      change γ y = pointReflect ((2 : ℝ) • x) y
      rw [h, pointReflect_apply]
      congr 1
      rw [two_smul]
      nth_rewrite 1 [← h3]
      module
  have h3 : (univ : Set (MulAction.stabilizer (kummerGroup L) x)) = {1, r} :=
    (eq_univ_of_forall h2).symm
  rw [← ncard_univ, h3, ncard_pair h1.symm]

end FlatOrbifold
