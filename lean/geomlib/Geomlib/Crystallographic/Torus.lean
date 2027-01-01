/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Crystallographic.Rayleigh

/-!
# The lowest eigenvalue of a flat torus

Context (true and complete): pure mathematics, spectral geometry.

Let `L` be a lattice in the Euclidean space `E` of dimension `n`. The lowest eigenvalue of the torus
`E / L` is `4 π²` times the smallest square length `m` of a vector `≠ 0` of the dual lattice, so
`√λ₁ V^(1/n) = 2 π √m covol(L)^(1/n)`. This number does not change if `L` is multiplied by a number
`c > 0`.

## Main definitions

* `FlatOrbifold.scaled c hc L`: the lattice `c L`.

## Main statements

* `FlatOrbifold.covolume_scaled`, `FlatOrbifold.dual_scaled`.
* `FlatOrbifold.eigenvalue_one_translations`, `FlatOrbifold.mass_translations`,
  `FlatOrbifold.mass_translations_scaled`.
* `FlatOrbifold.eq_translations`: a crystallographic group in which every rotation part is `1` is
  the group of the translations by the vectors of a lattice.
-/

open Module Set Filter MeasureTheory LatticeFourier
open scoped Topology RealInnerProductSpace Real

namespace FlatOrbifold

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A group of isometries in which every rotation part is `1` consists of translations. -/
theorem eq_translations {Γ : Subgroup (E ≃ᵃⁱ[ℝ] E)} (h : ∀ γ ∈ Γ, γ.linearIsometryEquiv = 1) :
    Γ = translations (translationLattice Γ) := by
  refine le_antisymm (fun γ hγ => ?_) (translations_translationLattice_le Γ)
  have h1 := AffineIsometryEquiv.eq_constVAdd_of_linear_eq_one (h γ hγ)
  rw [h1] at hγ ⊢
  exact constVAdd_mem_translations.2 hγ

/-- If the rotation part of `γ` is not `1`, the displacement `‖x - γ x‖` takes all large values. -/
theorem exists_norm_sub_apply_eq {γ : E ≃ᵃⁱ[ℝ] E} (h : γ.linearIsometryEquiv ≠ 1) {ρ : ℝ}
    (hρ : ‖γ 0‖ ≤ ρ) : ∃ x, ‖x - γ x‖ = ρ := by
  obtain ⟨v, hv⟩ : ∃ v, γ.linearIsometryEquiv v ≠ v := by
    by_contra h1
    push Not at h1
    exact h (by ext x; exact h1 x)
  set w := v - γ.linearIsometryEquiv v
  have hw : 0 < ‖w‖ := norm_pos_iff.2 (sub_ne_zero.2 hv.symm)
  have h1 (t : ℝ) : t • v - γ (t • v) = t • w - γ 0 := by
    rw [γ.apply_eq_linear_add, map_smul, smul_sub]
    abel
  have hc : Continuous fun t : ℝ => ‖t • v - γ (t • v)‖ := by
    simp_rw [h1]
    fun_prop
  have hρ0 : 0 ≤ ρ := (norm_nonneg _).trans hρ
  have h2 : ‖(0 : ℝ) • v - γ ((0 : ℝ) • v)‖ ≤ ρ := by simpa using hρ
  have h3 : ρ ≤ ‖(2 * ρ / ‖w‖) • v - γ ((2 * ρ / ‖w‖) • v)‖ := by
    rw [h1]
    have h4 := norm_sub_norm_le ((2 * ρ / ‖w‖) • w) (γ 0)
    rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hw.ne'] at h4
    linarith
  obtain ⟨t, ht⟩ := mem_range_of_exists_le_of_exists_ge hc ⟨_, h2⟩ ⟨_, h3⟩
  exact ⟨t • v, ht⟩

/-! ### Multiplication of a lattice by a number -/

section scaled

/-- The lattice `c L`. -/
noncomputable def scaled (c : ℝ) (hc : c ≠ 0) (L : Submodule ℤ E) : Submodule ℤ E :=
  ZLattice.comap ℝ L
    (ContinuousLinearEquiv.smulLeft (Units.mk0 c hc)⁻¹ : E ≃L[ℝ] E).toLinearEquiv.toLinearMap

variable {c : ℝ} {hc : c ≠ 0} {L : Submodule ℤ E}

theorem mem_scaled {v : E} : v ∈ scaled c hc L ↔ c⁻¹ • v ∈ L := Iff.rfl

theorem smul_mem_scaled {v : E} : c • v ∈ scaled c hc L ↔ v ∈ L := by
  rw [mem_scaled, inv_smul_smul₀ hc]

theorem mem_scaled_iff_exists {v : E} : v ∈ scaled c hc L ↔ ∃ w ∈ L, v = c • w :=
  ⟨fun h => ⟨_, h, (smul_inv_smul₀ hc v).symm⟩, by
    rintro ⟨w, hw, rfl⟩
    exact smul_mem_scaled.2 hw⟩

theorem dual_scaled : dual (scaled c hc L) = scaled c⁻¹ (inv_ne_zero hc) (dual L) := by
  ext ξ
  rw [mem_scaled, inv_inv, mem_dual, mem_dual]
  constructor
  · intro h v hv
    obtain ⟨k, hk⟩ := h (c • v) (smul_mem_scaled.2 hv)
    exact ⟨k, by rw [real_inner_smul_left, ← hk, real_inner_smul_right]⟩
  · intro h v hv
    obtain ⟨k, hk⟩ := h _ (mem_scaled.1 hv)
    refine ⟨k, ?_⟩
    rw [← hk, real_inner_smul_left, real_inner_smul_right, mul_inv_cancel_left₀ hc]

theorem scaled_scaled {d : ℝ} {hd : d ≠ 0} :
    scaled c hc (scaled d hd L) = scaled (c * d) (mul_ne_zero hc hd) L := by
  ext v
  rw [mem_scaled, mem_scaled, mem_scaled, smul_smul, mul_inv, mul_comm]

theorem scaled_one : scaled 1 one_ne_zero L = L := by
  ext v
  rw [mem_scaled, inv_one, one_smul]

variable [FiniteDimensional ℝ E]

instance [DiscreteTopology L] : DiscreteTopology (scaled c hc L) :=
  inferInstanceAs (DiscreteTopology (ZLattice.comap ℝ L _))

instance [DiscreteTopology L] [IsZLattice ℝ L] : IsZLattice ℝ (scaled c hc L) :=
  inferInstanceAs (IsZLattice ℝ (ZLattice.comap ℝ L _))

/-- The covolume of `c L` is `|c|ⁿ` times the covolume of `L`. -/
theorem covolume_scaled [MeasurableSpace E] [BorelSpace E] [DiscreteTopology L] [IsZLattice ℝ L] :
    ZLattice.covolume (scaled c hc L) volume = |c| ^ finrank ℝ E * ZLattice.covolume L volume := by
  classical
  let b := Free.chooseBasis ℤ L
  let b₀ := b.ofZLatticeBasis ℝ L
  let b' : Basis _ ℤ (scaled c hc L) := b.ofZLatticeComap ℝ L
    (ContinuousLinearEquiv.smulLeft (Units.mk0 c hc)⁻¹ : E ≃L[ℝ] E).toLinearEquiv
  have h1 : ((↑) ∘ b' : _ → E) = fun i => c • (b i : E) := by
    ext i
    change (ContinuousLinearEquiv.smulLeft (Units.mk0 c hc)⁻¹ : E ≃L[ℝ] E).symm (b i : E) = _
    rw [ContinuousLinearEquiv.symm_apply_eq]
    exact (inv_smul_smul₀ hc _).symm
  rw [ZLattice.covolume_eq_det_mul_measureReal (scaled c hc L) volume b' b₀,
    ZLattice.covolume_eq_det_mul_measureReal L volume b b₀, h1,
    AlternatingMap.map_smul_univ b₀.det (fun _ => c) fun i => (b i : E)]
  rw [Finset.prod_const, Finset.card_univ, ← finrank_eq_card_basis b₀, smul_eq_mul, abs_mul,
    abs_pow, mul_assoc]
  rfl

end scaled

/-! ### Eigenvalues -/

variable [FiniteDimensional ℝ E] (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]

theorem finrank_eigenspace_translations_ne_zero {ξ : E} (hξ : ξ ∈ dual L) :
    finrank ℂ (eigenspace (translations L) (4 * π ^ 2 * ‖ξ‖ ^ 2)) ≠ 0 := by
  rw [finrank_eigenspace_translations]
  exact ((ncard_pos (finite_frequencies L _)).2 ⟨ξ, hξ, rfl⟩).ne'

variable [Nontrivial E]

/-- For a vector `ξ ≠ 0` of the dual lattice, `4 π² ‖ξ‖²` is in the list `λ₁ ≤ λ₂ ≤ …`. -/
theorem exists_eigenvalue_translations_eq {ξ : E} (hξ : ξ ∈ dual L) (h0 : ξ ≠ 0) :
    ∃ i, 0 < i ∧ eigenvalue (translations L) i = 4 * π ^ 2 * ‖ξ‖ ^ 2 := by
  obtain ⟨hfin, h1⟩ := card_eigenvalue_eq (translations L) (4 * π ^ 2 * ‖ξ‖ ^ 2)
  obtain ⟨i, hi⟩ := (ncard_pos hfin).1
    (h1 ▸ Nat.pos_of_ne_zero (finrank_eigenspace_translations_ne_zero L hξ))
  refine ⟨i, Nat.pos_of_ne_zero ?_, hi⟩
  rintro rfl
  have h2 : eigenvalue (translations L) 0 = 4 * π ^ 2 * ‖ξ‖ ^ 2 := hi
  rw [eigenvalue_zero] at h2
  have := norm_pos_iff.2 h0
  have : 0 < 4 * π ^ 2 * ‖ξ‖ ^ 2 := by positivity
  linarith

theorem eigenvalue_one_translations_le {ξ : E} (hξ : ξ ∈ dual L) (h0 : ξ ≠ 0) :
    eigenvalue (translations L) 1 ≤ 4 * π ^ 2 * ‖ξ‖ ^ 2 := by
  obtain ⟨i, hi, h⟩ := exists_eigenvalue_translations_eq L hξ h0
  rw [← h]
  exact monotone_eigenvalue _ hi

theorem exists_eigenvalue_one_translations_eq :
    ∃ ξ ∈ dual L, ξ ≠ 0 ∧ eigenvalue (translations L) 1 = 4 * π ^ 2 * ‖ξ‖ ^ 2 := by
  obtain ⟨ξ, hξ, h⟩ := nonempty_frequencies
    (finrank_eigenspace_eigenvalue_ne_zero (translations L) 1)
  rw [translationLattice_translations] at hξ
  refine ⟨ξ, hξ, ?_, h.symm⟩
  rintro rfl
  have := eigenvalue_one_pos (translations L)
  simp [← h] at this

/-- **The lowest eigenvalue of a torus**, by the smallest square length of a vector `≠ 0` of the
dual lattice. -/
theorem eigenvalue_one_translations {m : ℝ}
    (hm : IsLeast {r : ℝ | ∃ ξ ∈ dual L, ξ ≠ 0 ∧ ‖ξ‖ ^ 2 = r} m) :
    eigenvalue (translations L) 1 = 4 * π ^ 2 * m := by
  obtain ⟨⟨ξ, hξ, h0, rfl⟩, h1⟩ := hm
  refine le_antisymm (eigenvalue_one_translations_le L hξ h0) ?_
  obtain ⟨η, hη, h2, h3⟩ := exists_eigenvalue_one_translations_eq L
  rw [h3]
  exact mul_le_mul_of_nonneg_left (h1 ⟨η, hη, h2, rfl⟩) (by positivity)

/-- **The number `√λ₁ V^(1/n)` of a torus.** -/
theorem mass_translations [MeasurableSpace E] [BorelSpace E] {m : ℝ}
    (hm : IsLeast {r : ℝ | ∃ ξ ∈ dual L, ξ ≠ 0 ∧ ‖ξ‖ ^ 2 = r} m) :
    mass (translations L) =
      2 * π * √m * ZLattice.covolume L volume ^ (1 / finrank ℝ E : ℝ) := by
  have h1 : (4 : ℝ) * π ^ 2 = (2 * π) ^ 2 := by ring
  rw [mass, eigenvalue_one_translations L hm, volume_translations, h1,
    Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]

theorem exists_isLeast_norm_sq :
    ∃ m > 0, IsLeast {r : ℝ | ∃ ξ ∈ dual L, ξ ≠ 0 ∧ ‖ξ‖ ^ 2 = r} m := by
  obtain ⟨ξ, hξ, h0, h⟩ := exists_eigenvalue_one_translations_eq L
  have h1 := norm_pos_iff.2 h0
  refine ⟨‖ξ‖ ^ 2, by positivity, ⟨ξ, hξ, h0, rfl⟩, ?_⟩
  rintro _ ⟨η, hη, h2, rfl⟩
  have h3 := eigenvalue_one_translations_le L hη h2
  rw [h] at h3
  exact le_of_mul_le_mul_left h3 (by positivity)

/-- The number `√λ₁ V^(1/n)` is the same for the tori of `L` and of `c L`, `c > 0`. -/
theorem mass_translations_scaled [MeasurableSpace E] [BorelSpace E] {c : ℝ} (hc : 0 < c) :
    mass (translations (scaled c hc.ne' L)) = mass (translations L) := by
  obtain ⟨m, hm, h⟩ := exists_isLeast_norm_sq L
  have h1 : IsLeast {r : ℝ | ∃ ξ ∈ dual (scaled c hc.ne' L), ξ ≠ 0 ∧ ‖ξ‖ ^ 2 = r}
      (c⁻¹ ^ 2 * m) := by
    have h2 (v : E) : ‖c⁻¹ • v‖ ^ 2 = c⁻¹ ^ 2 * ‖v‖ ^ 2 := by
      rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    simp only [dual_scaled, mem_scaled_iff_exists]
    constructor
    · obtain ⟨ξ, hξ, h0, h3⟩ := h.1
      exact ⟨c⁻¹ • ξ, ⟨ξ, hξ, rfl⟩, smul_ne_zero (inv_ne_zero hc.ne') h0, by rw [h2, h3]⟩
    · rintro _ ⟨_, ⟨ξ, hξ, rfl⟩, h0, rfl⟩
      rw [h2]
      refine mul_le_mul_of_nonneg_left (h.2 ⟨ξ, hξ, fun h3 => h0 ?_, rfl⟩) (by positivity)
      rw [h3, smul_zero]
  have hV := ZLattice.covolume_pos L volume
  rw [mass_translations _ h1, mass_translations _ h, covolume_scaled, abs_of_pos hc,
    Real.mul_rpow (by positivity) hV.le, one_div, Real.pow_rpow_inv_natCast hc.le
    finrank_pos.ne', Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  field_simp

end FlatOrbifold
