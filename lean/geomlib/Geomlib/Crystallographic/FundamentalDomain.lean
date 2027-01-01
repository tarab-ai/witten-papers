/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Crystallographic.Bieberbach
import Mathlib.Geometry.Euclidean.PerpBisector
import Mathlib.Algebra.Module.ZLattice.Covolume

/-!
# Fundamental domains of crystallographic groups

Context (true and complete): pure mathematics, geometry of Euclidean space.

Let `Γ` be a crystallographic group of the Euclidean space `E` and `x₀` a point which is fixed only
by `1 ∈ Γ`. The *Dirichlet domain* of `x₀` consists of the points which are closer to `x₀` than to
every other point of the orbit of `x₀`. It is a bounded fundamental domain for `Γ`, in the sense of
`MeasureTheory.IsFundamentalDomain`: its translates cover almost all of `E`, and they are disjoint.
So `E / Γ` has a volume, and it is a positive number.

## Main definitions

* `FlatOrbifold.dirichletDomain Γ x₀`.
* `FlatOrbifold.volume Γ`: the volume of `E / Γ`.

## Main statements

* `FlatOrbifold.exists_forall_apply_ne`: some point is fixed only by `1`.
* `FlatOrbifold.isFundamentalDomain_dirichletDomain`: the Dirichlet domain is a fundamental domain.
* `FlatOrbifold.volume_eq`: every fundamental domain has the volume `FlatOrbifold.volume Γ`.
* `FlatOrbifold.volume_pos`: the volume is positive.
* `FlatOrbifold.volume_translations`: the volume of the torus `E / L` is the covolume of `L`.
* `FlatOrbifold.volume_segmentGroup`: the segment has the volume `1 / 2`.

## References

* J. G. Ratcliffe, *Foundations of hyperbolic manifolds*, Chapter 6 (Dirichlet domains).
-/

open Module Set Metric Filter MeasureTheory
open scoped Topology RealInnerProductSpace Pointwise ENNReal

theorem AffineIsometryEquiv.measurePreserving {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (γ : E ≃ᵃⁱ[ℝ] E) : MeasurePreserving γ volume volume := by
  have h : (γ : E → E) = (fun x => x + γ 0) ∘ γ.linearIsometryEquiv := by
    ext x
    exact γ.apply_eq_linear_add x
  rw [h]
  exact (measurePreserving_add_right volume (γ 0)).comp γ.linearIsometryEquiv.measurePreserving

namespace FlatOrbifold

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The Dirichlet domain of the point `x₀`: the points which are closer to `x₀` than to all other
points of the orbit of `x₀`. -/
def dirichletDomain (Γ : Subgroup (E ≃ᵃⁱ[ℝ] E)) (x₀ : E) : Set E :=
  {x | ∀ γ ∈ Γ, γ ≠ 1 → dist x x₀ < dist x (γ x₀)}

theorem isBounded_dirichletDomain [FiniteDimensional ℝ E] (Γ : Subgroup (E ≃ᵃⁱ[ℝ] E))
    [IsCrystallographic Γ] (x₀ : E) : Bornology.IsBounded (dirichletDomain Γ x₀) := by
  obtain ⟨R, hR⟩ := exists_dist_apply_zero_le Γ
  refine (isBounded_closedBall (x := x₀) (r := R + ‖x₀‖)).subset fun x hx => ?_
  obtain ⟨γ, hγ, h⟩ := hR x
  have h1 : dist x (γ x₀) ≤ R + ‖x₀‖ := by
    refine (dist_triangle x (γ 0) (γ x₀)).trans (add_le_add ?_ ?_)
    · rwa [dist_comm, dist_eq_norm]
    · rw [γ.dist_map, dist_zero_left]
  rw [mem_closedBall]
  by_cases h2 : γ = 1
  · simpa [h2] using h1
  · exact (hx γ hγ h2).le.trans h1

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

instance smulInvariantMeasure (Γ : Subgroup (E ≃ᵃⁱ[ℝ] E)) :
    SMulInvariantMeasure Γ E volume :=
  ⟨fun γ _ hs => (γ : E ≃ᵃⁱ[ℝ] E).measurePreserving.measure_preimage hs.nullMeasurableSet⟩

theorem quasiMeasurePreserving_smul (Γ : Subgroup (E ≃ᵃⁱ[ℝ] E)) (γ : Γ) :
    QuasiMeasurePreserving (fun x : E => γ • x) volume volume :=
  (γ : E ≃ᵃⁱ[ℝ] E).measurePreserving.quasiMeasurePreserving

/-- The points with the same distance to two points are a null set. -/
theorem ae_dist_ne {a b : E} (h : a ≠ b) : ∀ᵐ x : E, dist x a ≠ dist x b := by
  have h1 : volume (AffineSubspace.perpBisector a b : Set E) = 0 :=
    Measure.addHaar_affineSubspace _ _ (by simpa using h)
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h1] with x hx h2
  exact hx (AffineSubspace.mem_perpBisector_iff_dist_eq.2 h2)

/-- The fixed points of an isometry `γ ≠ 1` are a null set. -/
theorem ae_apply_ne {γ : E ≃ᵃⁱ[ℝ] E} (h : γ ≠ 1) : ∀ᵐ x : E, γ x ≠ x := by
  obtain ⟨y, hy⟩ : ∃ y, γ y ≠ y := by
    by_contra h1
    push Not at h1
    exact h (by ext x; exact h1 x)
  filter_upwards [ae_dist_ne hy] with x hx h1
  refine hx ?_
  conv_lhs => rw [← h1]
  exact γ.dist_map x y

section crystallographic

variable (Γ : Subgroup (E ≃ᵃⁱ[ℝ] E)) [IsCrystallographic Γ]

/-- Almost every point is fixed only by `1 ∈ Γ`. -/
theorem ae_forall_apply_ne : ∀ᵐ x : E, ∀ γ ∈ Γ, γ ≠ 1 → γ x ≠ x := by
  have := countable_of_isCrystallographic Γ
  have h : ∀ᵐ x : E, ∀ γ : Γ, (γ : E ≃ᵃⁱ[ℝ] E) ≠ 1 → (γ : E ≃ᵃⁱ[ℝ] E) x ≠ x := by
    rw [ae_all_iff]
    intro γ
    by_cases h1 : (γ : E ≃ᵃⁱ[ℝ] E) = 1
    · exact Eventually.of_forall fun x h2 => absurd h1 h2
    · filter_upwards [ae_apply_ne h1] with x hx _ using hx
  filter_upwards [h] with x hx γ hγ using hx ⟨γ, hγ⟩

/-- Some point is fixed only by `1 ∈ Γ`. -/
theorem exists_forall_apply_ne : ∃ x : E, ∀ γ ∈ Γ, γ ≠ 1 → γ x ≠ x :=
  (ae_forall_apply_ne Γ).exists

theorem measurableSet_dirichletDomain (x₀ : E) : MeasurableSet (dirichletDomain Γ x₀) := by
  have := countable_of_isCrystallographic Γ
  have h : dirichletDomain Γ x₀ = ⋂ γ : Γ, {x | (γ : E ≃ᵃⁱ[ℝ] E) ≠ 1 →
      dist x x₀ < dist x ((γ : E ≃ᵃⁱ[ℝ] E) x₀)} := by
    ext x
    simp [dirichletDomain]
  rw [h]
  refine MeasurableSet.iInter fun γ => ?_
  by_cases h1 : (γ : E ≃ᵃⁱ[ℝ] E) = 1
  · simp [h1]
  · simp only [ne_eq, h1, not_false_eq_true, forall_const]
    exact measurableSet_lt (by fun_prop) (by fun_prop)

/-- **The Dirichlet domain is a fundamental domain.** -/
theorem isFundamentalDomain_dirichletDomain {x₀ : E} (hx₀ : ∀ γ ∈ Γ, γ ≠ 1 → γ x₀ ≠ x₀) :
    IsFundamentalDomain Γ (dirichletDomain Γ x₀) volume := by
  have := countable_of_isCrystallographic Γ
  have hinj {γ δ : E ≃ᵃⁱ[ℝ] E} (hγ : γ ∈ Γ) (hδ : δ ∈ Γ) (h : γ ≠ δ) : γ x₀ ≠ δ x₀ := by
    intro h1
    refine hx₀ (δ⁻¹ * γ) (mul_mem (inv_mem hδ) hγ) (fun h2 => h ?_) ?_
    · exact (inv_mul_eq_one.1 h2).symm
    · change δ⁻¹ (γ x₀) = x₀
      rw [h1, δ.inv_apply_apply]
  refine IsFundamentalDomain.mk'' (measurableSet_dirichletDomain Γ x₀).nullMeasurableSet ?_ ?_
    (quasiMeasurePreserving_smul Γ)
  · -- a point with different distances to all points of the orbit has a unique closest one
    have h : ∀ᵐ x : E, ∀ γ δ : Γ, γ ≠ δ →
        dist x ((γ : E ≃ᵃⁱ[ℝ] E) x₀) ≠ dist x ((δ : E ≃ᵃⁱ[ℝ] E) x₀) := by
      rw [ae_all_iff]
      intro γ
      rw [ae_all_iff]
      intro δ
      by_cases h1 : γ = δ
      · exact Eventually.of_forall fun x h2 => absurd h1 h2
      · filter_upwards [ae_dist_ne (hinj γ.2 δ.2 fun h2 => h1 (Subtype.ext h2))] with x hx _
          using hx
    filter_upwards [h] with x hx
    have h1 : {γ ∈ Γ | dist x (γ x₀) ≤ dist x x₀}.Finite := by
      refine (finite_norm_apply_zero_le Γ (dist x x₀ + ‖x‖ + ‖x₀‖)).subset fun γ hγ => ⟨hγ.1, ?_⟩
      have h2 := dist_triangle4 0 x (γ x₀) (γ 0)
      rw [γ.dist_map, dist_zero_left, dist_zero_left, dist_zero_right] at h2
      linarith [hγ.2]
    obtain ⟨γ, ⟨hγ, hγ1⟩, hmin⟩ := h1.exists_minimalFor (fun γ => dist x (γ x₀)) _
      ⟨1, one_mem Γ, le_rfl⟩
    have hmin' (δ : E ≃ᵃⁱ[ℝ] E) (hδ : δ ∈ Γ) : dist x (γ x₀) ≤ dist x (δ x₀) := by
      by_contra h2
      push Not at h2
      exact absurd (hmin ⟨hδ, h2.le.trans hγ1⟩ h2.le) (not_le.2 h2)
    refine ⟨⟨γ⁻¹, inv_mem hγ⟩, fun δ hδ hδ1 => ?_⟩
    change dist (γ⁻¹ x) x₀ < dist (γ⁻¹ x) (δ x₀)
    rw [← γ.dist_map, ← γ.dist_map (γ⁻¹ x), γ.apply_inv_apply]
    refine lt_of_le_of_ne (hmin' (γ * δ) (mul_mem hγ hδ)) ?_
    refine hx ⟨γ, hγ⟩ ⟨γ * δ, mul_mem hγ hδ⟩ fun h2 => hδ1 ?_
    exact mul_eq_left.1 (congrArg Subtype.val h2).symm
  · intro γ hγ
    refine Disjoint.aedisjoint (disjoint_left.2 ?_)
    rintro _ ⟨x, hx, rfl⟩ h
    have hγ1 : (γ : E ≃ᵃⁱ[ℝ] E) ≠ 1 := fun h1 => hγ (Subtype.ext h1)
    have h1 := h γ γ.2 hγ1
    have h2 := hx (γ : E ≃ᵃⁱ[ℝ] E)⁻¹ (inv_mem γ.2) (inv_ne_one.2 hγ1)
    change dist ((γ : E ≃ᵃⁱ[ℝ] E) x) x₀ < dist ((γ : E ≃ᵃⁱ[ℝ] E) x) ((γ : E ≃ᵃⁱ[ℝ] E) x₀) at h1
    rw [(γ : E ≃ᵃⁱ[ℝ] E).dist_map] at h1
    rw [← (γ : E ≃ᵃⁱ[ℝ] E).dist_map x ((γ : E ≃ᵃⁱ[ℝ] E)⁻¹ x₀),
      (γ : E ≃ᵃⁱ[ℝ] E).apply_inv_apply] at h2
    exact lt_asymm h1 h2

/-- A crystallographic group has a measurable bounded fundamental domain. -/
theorem exists_isFundamentalDomain : ∃ D : Set E, MeasurableSet D ∧ Bornology.IsBounded D ∧
    IsFundamentalDomain Γ D volume := by
  obtain ⟨x₀, hx₀⟩ := exists_forall_apply_ne Γ
  exact ⟨dirichletDomain Γ x₀, measurableSet_dirichletDomain Γ x₀, isBounded_dirichletDomain Γ x₀,
    isFundamentalDomain_dirichletDomain Γ hx₀⟩

instance hasFundamentalDomain : HasFundamentalDomain Γ E volume := by
  obtain ⟨D, _, _, hD⟩ := exists_isFundamentalDomain Γ
  exact hD.hasFundamentalDomain

end crystallographic

/-- The volume of `E / Γ`: the volume of a fundamental domain. -/
protected noncomputable def volume (Γ : Subgroup (E ≃ᵃⁱ[ℝ] E)) : ℝ :=
  (covolume Γ E volume).toReal

section volume

variable {Γ : Subgroup (E ≃ᵃⁱ[ℝ] E)} [IsCrystallographic Γ]

/-- The volume of `E / Γ` is the volume of every fundamental domain. -/
theorem volume_eq {D : Set E} (hD : IsFundamentalDomain Γ D volume) :
    FlatOrbifold.volume Γ = volume.real D := by
  have := countable_of_isCrystallographic Γ
  rw [FlatOrbifold.volume, hD.covolume_eq_volume, Measure.real]

/-- A fundamental domain has finite volume. -/
theorem volume_ne_top {D : Set E} (hD : IsFundamentalDomain Γ D volume) : volume D ≠ ∞ := by
  have := countable_of_isCrystallographic Γ
  obtain ⟨D', _, hb, hD'⟩ := exists_isFundamentalDomain Γ
  rw [hD.measure_eq hD']
  exact hb.measure_lt_top.ne

variable (Γ) in
theorem volume_pos : 0 < FlatOrbifold.volume Γ := by
  have := countable_of_isCrystallographic Γ
  obtain ⟨D, _, _, hD⟩ := exists_isFundamentalDomain Γ
  rw [volume_eq hD]
  exact ENNReal.toReal_pos (hD.measure_ne_zero (NeZero.ne _)) (volume_ne_top hD)

end volume

/-! ### Tori -/

/-- A fundamental domain for the addition of the vectors of `L` is one for the group of the
translations. -/
theorem isFundamentalDomain_translations {L : Submodule ℤ E} {F : Set E}
    (hF : IsAddFundamentalDomain L F volume) :
    IsFundamentalDomain (translations L) F volume where
  nullMeasurableSet := hF.nullMeasurableSet
  ae_covers := by
    filter_upwards [hF.ae_covers] with x ⟨v, hv⟩ using ⟨translationsEquiv L v, hv⟩
  aedisjoint := by
    intro γ δ h
    obtain ⟨v, rfl⟩ := (translationsEquiv L).surjective γ
    obtain ⟨w, rfl⟩ := (translationsEquiv L).surjective δ
    exact hF.aedisjoint fun h1 => h (congrArg _ h1)

/-- The volume of a torus is the covolume of the lattice. -/
theorem volume_translations (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] :
    FlatOrbifold.volume (translations L) = ZLattice.covolume L volume := by
  have hF := ZLattice.isAddFundamentalDomain (Free.chooseBasis ℤ L) (volume : Measure E)
  rw [volume_eq (isFundamentalDomain_translations hF),
    ZLattice.covolume_eq_measure_fundamentalDomain L volume hF]

/-! ### The segment -/

theorem isFundamentalDomain_segmentGroup :
    IsFundamentalDomain segmentGroup (Ioo (0 : ℝ) (1 / 2)) volume := by
  refine IsFundamentalDomain.mk'' measurableSet_Ioo.nullMeasurableSet ?_ ?_
    (quasiMeasurePreserving_smul segmentGroup)
  · have h : (range fun k : ℤ => (k : ℝ) / 2).Countable := countable_range _
    filter_upwards [h.ae_notMem volume] with x hx
    have h0 : Int.fract x ≠ 0 := fun h1 => hx ⟨2 * ⌊x⌋, by
      push_cast
      linarith [Int.self_sub_floor x]⟩
    have h1 : Int.fract x ≠ 1 / 2 := fun h1 => hx ⟨2 * ⌊x⌋ + 1, by
      push_cast
      linarith [Int.self_sub_floor x]⟩
    have h2 := Int.self_sub_floor x
    rcases lt_or_gt_of_ne h1 with h3 | h3
    · refine ⟨⟨AffineIsometryEquiv.constVAdd ℝ ℝ ((-⌊x⌋ : ℤ) : ℝ),
        mem_segmentGroup.2 ⟨-⌊x⌋, Or.inl fun _ => rfl⟩⟩, ?_⟩
      have h4 : (((-⌊x⌋ : ℤ) : ℝ) + x) ∈ Ioo (0 : ℝ) (1 / 2) := by
        push_cast
        exact ⟨by linarith [lt_of_le_of_ne (Int.fract_nonneg x) h0.symm], by linarith⟩
      exact h4
    · refine ⟨⟨(LinearIsometryEquiv.neg ℝ).toAffineIsometryEquiv.trans
        (AffineIsometryEquiv.constVAdd ℝ ℝ ((⌊x⌋ + 1 : ℤ) : ℝ)),
        mem_segmentGroup.2 ⟨⌊x⌋ + 1, Or.inr fun y => (sub_eq_add_neg _ _).symm⟩⟩, ?_⟩
      have h4 : (((⌊x⌋ + 1 : ℤ) : ℝ) + -x) ∈ Ioo (0 : ℝ) (1 / 2) := by
        push_cast
        exact ⟨by linarith [Int.fract_lt_one x], by linarith⟩
      exact h4
  · rintro ⟨γ, hγ⟩ hne
    refine Disjoint.aedisjoint (disjoint_left.2 ?_)
    rintro _ ⟨x, hx, rfl⟩ h
    have h1 : γ x ∈ Ioo (0 : ℝ) (1 / 2) := h
    obtain ⟨k, hk | hk⟩ := mem_segmentGroup.1 hγ
    · rw [hk] at h1
      have h2 : (k : ℝ) < 1 := by linarith [h1.2, hx.1]
      have h3 : (-1 : ℝ) < k := by linarith [h1.1, hx.2]
      have h4 : k = 0 := by
        have h5 : k < 1 := by exact_mod_cast h2
        have h6 : -1 < k := by exact_mod_cast h3
        omega
      refine hne (Subtype.ext ?_)
      ext y
      simp [hk, h4]
    · rw [hk] at h1
      have h2 : (k : ℝ) < 1 := by linarith [h1.2, hx.2]
      have h3 : (0 : ℝ) < k := by linarith [h1.1, hx.1]
      have h5 : k < 1 := by exact_mod_cast h2
      have h6 : 0 < k := by exact_mod_cast h3
      omega

/-- The segment `ℝ / segmentGroup` has the length `1 / 2`. -/
theorem volume_segmentGroup : FlatOrbifold.volume segmentGroup = 1 / 2 := by
  rw [volume_eq isFundamentalDomain_segmentGroup]
  simp

end FlatOrbifold
