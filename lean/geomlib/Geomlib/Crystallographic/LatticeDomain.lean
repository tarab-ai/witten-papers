/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Crystallographic.Eigenspace

/-!
# Integrals over the torus and over the orbifold

Context (true and complete): pure mathematics, geometry of Euclidean space.

Let `Γ` be a crystallographic group with `N` rotation parts, `D` a fundamental domain for `Γ` and
`L` the lattice of the translations in `Γ`. The images of `D` under representatives of the rotation
parts form a fundamental domain for `L`. So the torus `E / L` is `N` copies of the orbifold `E / Γ`.

## Main definitions

* `FlatOrbifold.latticeDomain Γ D`: the union of the images of `D`.

## Main statements

* `FlatOrbifold.isAddFundamentalDomain_latticeDomain`: it is a fundamental domain for `L`.
* `FlatOrbifold.setIntegral_latticeDomain`: the integral of a function over it is an integral
  over `D`.
* `FlatOrbifold.setIntegral_latticeDomain_of_invariant`: for an invariant function it is `N` times
  the integral over `D`.
* `FlatOrbifold.covolume_eq_card_mul_volume`: the volume of `E / Γ` is the covolume of `L` divided
  by `N`.
-/

open Module Set Filter MeasureTheory LatticeFourier
open scoped Topology RealInnerProductSpace Pointwise ENNReal

namespace FlatOrbifold

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The chosen representative of a rotation part, as an element of `Γ`. -/
noncomputable def repSubtype (Γ : Subgroup (E ≃ᵃⁱ[ℝ] E)) (A : pointGroup Γ) : Γ :=
  ⟨rep Γ A, rep_mem Γ A⟩

theorem repSubtype_smul (Γ : Subgroup (E ≃ᵃⁱ[ℝ] E)) (A : pointGroup Γ) (x : E) :
    repSubtype Γ A • x = rep Γ A x := rfl

/-- The translation by a vector of the lattice, as an element of `Γ`. -/
noncomputable def shift (Γ : Subgroup (E ≃ᵃⁱ[ℝ] E)) (v : translationLattice Γ) : Γ :=
  ⟨AffineIsometryEquiv.constVAdd ℝ E (v : E), v.2⟩

theorem shift_smul (Γ : Subgroup (E ≃ᵃⁱ[ℝ] E)) (v : translationLattice Γ) (x : E) :
    shift Γ v • x = v +ᵥ x := rfl

/-- **Every element of `Γ` is in a unique way a representative of a rotation part, followed by a
translation.** -/
noncomputable def decomp (Γ : Subgroup (E ≃ᵃⁱ[ℝ] E)) :
    pointGroup Γ × translationLattice Γ ≃ Γ :=
  Equiv.ofBijective (fun p => shift Γ p.2 * repSubtype Γ p.1) <| by
    constructor
    · rintro ⟨A, v⟩ ⟨B, w⟩ h
      have h1 : A = B := by
        have h2 := congrArg (fun γ : Γ => (γ : E ≃ᵃⁱ[ℝ] E).linearIsometryEquiv) h
        change 1 * (rep Γ A).linearIsometryEquiv = 1 * (rep Γ B).linearIsometryEquiv at h2
        rw [one_mul, one_mul, linear_rep, linear_rep] at h2
        exact Subtype.ext h2
      subst h1
      have h3 := congrArg (fun γ : Γ => (γ : E ≃ᵃⁱ[ℝ] E) 0) (mul_right_cancel h)
      have h4 : (v : E) + 0 = (w : E) + 0 := h3
      rw [add_zero, add_zero] at h4
      exact Prod.ext rfl (Subtype.ext h4)
    · rintro ⟨γ, hγ⟩
      let A : pointGroup Γ := ⟨γ.linearIsometryEquiv, linear_mem_pointGroup hγ⟩
      have h1 : (γ * (rep Γ A)⁻¹).linearIsometryEquiv = 1 := by
        rw [AffineIsometryEquiv.linearIsometryEquiv_mul,
          AffineIsometryEquiv.linearIsometryEquiv_inv, linear_rep, mul_inv_cancel]
      have h2 := AffineIsometryEquiv.eq_constVAdd_of_linear_eq_one h1
      have h3 : (γ * (rep Γ A)⁻¹) 0 ∈ translationLattice Γ := by
        rw [mem_translationLattice, ← h2]
        exact mul_mem hγ (inv_mem (rep_mem Γ A))
      refine ⟨⟨A, ⟨_, h3⟩⟩, Subtype.ext ?_⟩
      change AffineIsometryEquiv.constVAdd ℝ E _ * rep Γ A = γ
      rw [← h2, inv_mul_cancel_right]

theorem decomp_smul (Γ : Subgroup (E ≃ᵃⁱ[ℝ] E)) (p : pointGroup Γ × translationLattice Γ)
    (x : E) : decomp Γ p • x = (p.2 : E) + rep Γ p.1 x := rfl

/-- The union of the images of `D` under representatives of the rotation parts. -/
noncomputable def latticeDomain (Γ : Subgroup (E ≃ᵃⁱ[ℝ] E)) (D : Set E) : Set E :=
  ⋃ A : pointGroup Γ, repSubtype Γ A • D

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {Γ : Subgroup (E ≃ᵃⁱ[ℝ] E)} [IsCrystallographic Γ] {D : Set E}

/-- **The images of a fundamental domain for `Γ` under representatives of the rotation parts form a
fundamental domain for the lattice of the translations.** -/
theorem isAddFundamentalDomain_latticeDomain (hD : IsFundamentalDomain Γ D volume) :
    IsAddFundamentalDomain (translationLattice Γ) (latticeDomain Γ D) volume where
  nullMeasurableSet := .iUnion fun A => hD.nullMeasurableSet_smul _
  ae_covers := by
    filter_upwards [hD.ae_covers] with x ⟨γ, hγ⟩
    obtain ⟨⟨A, v⟩, h⟩ := (decomp Γ).surjective γ⁻¹
    refine ⟨-v, mem_iUnion.2 ⟨A, ?_⟩⟩
    have h1 : γ⁻¹ • (γ • x) = (v : E) + rep Γ A (γ • x) := by rw [← h, decomp_smul]
    rw [inv_smul_smul] at h1
    refine ⟨γ • x, hγ, ?_⟩
    change rep Γ A (γ • x) = -(v : E) + x
    nth_rewrite 2 [h1]
    rw [neg_add_cancel_left]
  aedisjoint := by
    intro v w hvw
    have h (u : translationLattice Γ) : u +ᵥ latticeDomain Γ D =
        ⋃ A : pointGroup Γ, decomp Γ (A, u) • D := by
      rw [latticeDomain, vadd_set_iUnion]
      refine iUnion_congr fun A => ?_
      ext x
      constructor
      · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
        exact ⟨y, hy, rfl⟩
      · rintro ⟨y, hy, rfl⟩
        exact ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    rw [Function.onFun, h, h]
    refine AEDisjoint.iUnion_left_iff.2 fun A => AEDisjoint.iUnion_right_iff.2 fun B => ?_
    exact hD.aedisjoint fun h1 => hvw (congrArg Prod.snd ((decomp Γ).injective h1))

section integral

variable {F : Type*} [NormedAddCommGroup F]

omit [IsCrystallographic Γ] in
theorem integrableOn_comp_rep {h : E → F} (hh : IntegrableOn h (latticeDomain Γ D) volume)
    (A : pointGroup Γ) : IntegrableOn (fun x => h (rep Γ A x)) D volume := by
  have h1 : IntegrableOn h (repSubtype Γ A • D) volume :=
    hh.mono_set (subset_iUnion (fun A : pointGroup Γ => repSubtype Γ A • D) A)
  exact ((rep Γ A).measurePreserving.integrableOn_image
    (rep Γ A).toHomeomorph.measurableEmbedding).1 h1

variable [NormedSpace ℝ F]

/-- The integral over the torus as an integral over the orbifold. -/
theorem setIntegral_latticeDomain (hD : IsFundamentalDomain Γ D volume) {h : E → F}
    (hh : IntegrableOn h (latticeDomain Γ D) volume) :
    ∫ x in latticeDomain Γ D, h x = ∫ x in D, ∑ A : pointGroup Γ, h (rep Γ A x) := by
  rw [integral_finsetSum _ fun A _ => integrableOn_comp_rep hh A, latticeDomain,
    integral_iUnion_ae (fun A => hD.nullMeasurableSet_smul _) ?_ hh, tsum_fintype]
  · exact Finset.sum_congr rfl fun A _ => (rep Γ A).measurePreserving.setIntegral_image_emb
      (rep Γ A).toHomeomorph.measurableEmbedding h D
  · intro A B hAB
    refine hD.aedisjoint fun h1 => hAB ?_
    have h2 : decomp Γ (A, 0) = decomp Γ (B, 0) := by
      have h3 (A : pointGroup Γ) : decomp Γ (A, 0) = repSubtype Γ A := by
        ext x
        exact zero_add _
      rw [h3, h3, h1]
    exact congrArg Prod.fst ((decomp Γ).injective h2)

/-- For an invariant function the integral over the torus is `N` times the integral over the
orbifold. -/
theorem setIntegral_latticeDomain_of_invariant (hD : IsFundamentalDomain Γ D volume) {h : E → F}
    (hh : IntegrableOn h (latticeDomain Γ D) volume) (hinv : ∀ γ ∈ Γ, ∀ x, h (γ x) = h x) :
    ∫ x in latticeDomain Γ D, h x = (Fintype.card (pointGroup Γ) : ℝ) • ∫ x in D, h x := by
  rw [setIntegral_latticeDomain hD hh, ← integral_smul]
  congr 1
  ext x
  rw [Finset.sum_congr rfl fun A _ => hinv _ (rep_mem Γ A) x, Finset.sum_const, Finset.card_univ,
    Nat.cast_smul_eq_nsmul]

end integral

omit [MeasurableSpace E] [BorelSpace E] in
variable (Γ) in
theorem card_pointGroup_pos : (0 : ℝ) < Fintype.card (pointGroup Γ) :=
  Nat.cast_pos.2 Fintype.card_pos

/-- The volume of the torus is `N` times the volume of the orbifold. -/
theorem covolume_eq_card_mul_volume (Γ : Subgroup (E ≃ᵃⁱ[ℝ] E)) [IsCrystallographic Γ] :
    ZLattice.covolume (translationLattice Γ) volume =
      Fintype.card (pointGroup Γ) * FlatOrbifold.volume Γ := by
  obtain ⟨D, -, -, hD⟩ := exists_isFundamentalDomain Γ
  have hL := isAddFundamentalDomain_latticeDomain hD
  have := isFiniteMeasure_domain hL
  have h := setIntegral_latticeDomain_of_invariant hD (h := fun _ => (1 : ℝ))
    (integrable_const _) fun _ _ _ => rfl
  simpa [volumeReal_domain hL, ← volume_eq hD] using h

end FlatOrbifold
