/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Crystallographic.Basic
import Mathlib.Topology.MetricSpace.Sequences

/-!
# Bieberbach's first theorem

Context (true and complete): pure mathematics, geometry of Euclidean space.

The translations of a crystallographic group `Γ` of a Euclidean space `E` form a lattice in `E`, and
the group of the rotation parts of `Γ` is finite. The proof is the one of Gromov and Buser. The size
of a rotation `A` is measured by the operator norm `‖A - 1‖`.

1. `exists_maximal_subspace`: a rotation `A ≠ 1` moves the vectors `v` of a subspace `V ≠ 0` by
  `‖A - 1‖ ‖v‖`, and the vectors of `Vᗮ` by less.
2. `exists_mem_near_direction`: `Γ` contains elements with a rotation part close to `1` and a
  translation part in almost any direction.
3. `linear_eq_one_of_rotSize_le`: an element of `Γ` with `‖A - 1‖ ≤ 1 / 2` is a translation.
  Otherwise take one with the shortest translation part; an element `β` of `Γ` close to a direction
  of `V` with the shortest translation part; and the commutator of the two, which is shorter than
  `β`.
4. So the rotation parts are a bounded separated set, which is finite.

## Main statements

* `FlatOrbifold.finite_linear_image`: the group of the rotation parts is finite.
* `FlatOrbifold.discreteTopology_translationLattice`, `FlatOrbifold.isZLattice_translationLattice`:
  the translations form a lattice.
* `FlatOrbifold.bieberbach`: both together.

## References

* P. Buser, *A geometric proof of Bieberbach's theorems on crystallographic groups*, Enseign. Math.
  31 (1985), 137-145.
-/

open Module Set Metric Filter
open scoped Topology RealInnerProductSpace

namespace FlatOrbifold

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ### The size of a rotation -/

/-- The distance `‖A - 1‖` of a linear isometry from the identity. -/
noncomputable def rotSize (A : E ≃ₗᵢ[ℝ] E) : ℝ :=
  ‖(A : E →L[ℝ] E) - 1‖

theorem rotSize_nonneg (A : E ≃ₗᵢ[ℝ] E) : 0 ≤ rotSize A := norm_nonneg _

theorem norm_apply_sub_le (A : E ≃ₗᵢ[ℝ] E) (x : E) : ‖A x - x‖ ≤ rotSize A * ‖x‖ :=
  ((A : E →L[ℝ] E) - 1).le_opNorm x

theorem rotSize_le {A : E ≃ₗᵢ[ℝ] E} {c : ℝ} (hc : 0 ≤ c) (h : ∀ x, ‖A x - x‖ ≤ c * ‖x‖) :
    rotSize A ≤ c :=
  ContinuousLinearMap.opNorm_le_bound _ hc h

theorem rotSize_eq_zero {A : E ≃ₗᵢ[ℝ] E} : rotSize A = 0 ↔ A = 1 := by
  constructor
  · intro h
    ext x
    have h1 := norm_apply_sub_le A x
    rw [h, zero_mul, norm_le_zero_iff, sub_eq_zero] at h1
    exact h1
  · rintro rfl
    exact le_antisymm (rotSize_le le_rfl (by simp)) (rotSize_nonneg _)

theorem rotSize_conj_le (A B : E ≃ₗᵢ[ℝ] E) : rotSize (A * B * A⁻¹) ≤ rotSize B := by
  refine rotSize_le (rotSize_nonneg B) fun x => ?_
  have h : (A * B * A⁻¹) x - x = A (B (A⁻¹ x) - A⁻¹ x) := by
    rw [map_sub]
    congr 1
    exact (A.apply_symm_apply x).symm
  rw [h, A.norm_map]
  have h1 := norm_apply_sub_le B (A⁻¹ x)
  rwa [show ‖A⁻¹ x‖ = ‖x‖ from A.symm.norm_map x] at h1

/-- The commutator of two rotations close to `1` is much closer to `1`. -/
theorem rotSize_commutator_le (A B : E ≃ₗᵢ[ℝ] E) :
    rotSize (A * B * A⁻¹ * B⁻¹) ≤ 2 * rotSize A * rotSize B := by
  have hA := rotSize_nonneg A
  have hB := rotSize_nonneg B
  refine rotSize_le (by positivity) fun x => ?_
  obtain ⟨y, rfl⟩ : ∃ y, x = B (A y) := ⟨A⁻¹ (B⁻¹ x), by
    rw [show A (A⁻¹ (B⁻¹ x)) = B⁻¹ x from A.apply_symm_apply _]
    exact (B.apply_symm_apply x).symm⟩
  have h : (A * B * A⁻¹ * B⁻¹) (B (A y)) - B (A y) =
      (A (B y - y) - (B y - y)) - (B (A y - y) - (A y - y)) := by
    have h1 : (A * B * A⁻¹ * B⁻¹) (B (A y)) = A (B y) := by
      change A (B (A.symm (B.symm (B (A y))))) = A (B y)
      simp
    rw [h1, map_sub, map_sub]
    abel
  rw [h, B.norm_map, A.norm_map]
  calc _ ≤ ‖A (B y - y) - (B y - y)‖ + ‖B (A y - y) - (A y - y)‖ := norm_sub_le _ _
    _ ≤ rotSize A * (rotSize B * ‖y‖) + rotSize B * (rotSize A * ‖y‖) := by
      gcongr
      · exact (norm_apply_sub_le A _).trans (by gcongr; exact norm_apply_sub_le B y)
      · exact (norm_apply_sub_le B _).trans (by gcongr; exact norm_apply_sub_le A y)
    _ = 2 * rotSize A * rotSize B * ‖y‖ := by ring

/-! ### The subspace which is moved most -/

/-- On a subspace the norm of a linear map is attained. -/
theorem exists_norm_apply_eq [FiniteDimensional ℝ E] (T : E →L[ℝ] E) (W : Submodule ℝ E)
    (hW : W ≠ ⊥) : ∃ v ∈ W, ‖v‖ = 1 ∧ ∀ x ∈ W, ‖T x‖ ≤ ‖T v‖ * ‖x‖ := by
  obtain ⟨w, hw, hw0⟩ := W.exists_mem_ne_zero_of_ne_bot hW
  have h1 : IsCompact (sphere (0 : E) 1 ∩ W) :=
    (isCompact_sphere 0 1).inter_right W.isClosed_of_finiteDimensional
  have h2 : (sphere (0 : E) 1 ∩ W).Nonempty :=
    ⟨‖w‖⁻¹ • w, by simp [norm_smul, hw0], W.smul_mem _ hw⟩
  obtain ⟨v, ⟨hv, hvW⟩, hmax⟩ := h1.exists_isMaxOn h2
    (f := fun x => ‖T x‖) (by fun_prop)
  refine ⟨v, hvW, by simpa using hv, fun x hx => ?_⟩
  by_cases hx0 : x = 0
  · simp [hx0]
  have h3 : ‖x‖⁻¹ • x ∈ sphere (0 : E) 1 ∩ W := ⟨by simp [norm_smul, hx0], W.smul_mem _ hx⟩
  have h4 := isMaxOn_iff.1 hmax _ h3
  simp only [map_smul, norm_smul, norm_inv, norm_norm] at h4
  rwa [inv_mul_le_iff₀ (norm_pos_iff.2 hx0), mul_comm] at h4

/-- **A rotation `A ≠ 1` and the vectors which it moves most.** There is a subspace `V ≠ 0` with
`‖A v - v‖ = ‖A - 1‖ ‖v‖` on `V`, and `A` moves the vectors of `Vᗮ` by less. Both subspaces are
invariant under `A - 1`. -/
theorem exists_maximal_subspace [FiniteDimensional ℝ E] {A : E ≃ₗᵢ[ℝ] E} (hA : A ≠ 1) :
    ∃ V : Submodule ℝ E, ∃ c : ℝ, V ≠ ⊥ ∧ 0 ≤ c ∧ c < rotSize A ∧
      (∀ v ∈ V, A v - v ∈ V ∧ ‖A v - v‖ = rotSize A * ‖v‖) ∧
      ∀ v ∈ Vᗮ, A v - v ∈ Vᗮ ∧ ‖A v - v‖ ≤ c * ‖v‖ := by
  set m := rotSize A with hm
  have hm0 : 0 < m := lt_of_le_of_ne (rotSize_nonneg A) fun h => hA (rotSize_eq_zero.1 h.symm)
  let T : E →L[ℝ] E := (A : E →L[ℝ] E) - 1
  have hT (x : E) : T x = A x - x := rfl
  let V : Submodule ℝ E :=
    { carrier := {v | ∀ w, ⟪T v, T w⟫ = m ^ 2 * ⟪v, w⟫}
      add_mem' := fun {v w} hv hw x => by rw [map_add, inner_add_left, inner_add_left, hv, hw]; ring
      zero_mem' := fun w => by simp
      smul_mem' := fun c v hv w => by
        rw [map_smul, real_inner_smul_left, real_inner_smul_left, hv]; ring }
  have hV {v : E} : v ∈ V ↔ ∀ w, ⟪T v, T w⟫ = m ^ 2 * ⟪v, w⟫ := Iff.rfl
  -- `V` consists of the vectors for which the norm is attained
  have h1 (v : E) (hv : ‖T v‖ = m * ‖v‖) : v ∈ V := by
    intro w
    have h2 (t : ℝ) : 0 ≤ t * (2 * (m ^ 2 * ⟪v, w⟫ - ⟪T v, T w⟫)) +
        t ^ 2 * (m ^ 2 * ‖w‖ ^ 2 - ‖T w‖ ^ 2) := by
      have h3 : ‖T (v + t • w)‖ ^ 2 ≤ (m * ‖v + t • w‖) ^ 2 := by
        gcongr
        exact norm_apply_sub_le A _
      rw [map_add, map_smul, mul_pow, norm_add_sq_real, norm_add_sq_real, hv, norm_smul, norm_smul,
        real_inner_smul_right, real_inner_smul_right, mul_pow, mul_pow, mul_pow,
        Real.norm_eq_abs, sq_abs] at h3
      linarith
    have h4 : 0 ≤ m ^ 2 * ‖w‖ ^ 2 - ‖T w‖ ^ 2 := by
      have h5 : ‖T w‖ ^ 2 ≤ (m * ‖w‖) ^ 2 := by
        gcongr
        exact norm_apply_sub_le A _
      linarith [mul_pow m ‖w‖ 2]
    set b := m ^ 2 * ⟪v, w⟫ - ⟪T v, T w⟫
    set q := m ^ 2 * ‖w‖ ^ 2 - ‖T w‖ ^ 2
    have h6 := h2 (-b / (q + 1))
    have h7 : -b / (q + 1) * (2 * b) + (-b / (q + 1)) ^ 2 * q =
        -(b ^ 2 * (q + 2) / (q + 1) ^ 2) := by
      have : q + 1 ≠ 0 := by positivity
      field_simp
      ring
    rw [h7, neg_nonneg] at h6
    have h8 : b ^ 2 * (q + 2) ≤ 0 := by
      by_contra h9
      push Not at h9
      exact absurd h6 (not_le.2 (by positivity))
    have h9 : b ^ 2 = 0 := by nlinarith [sq_nonneg b]
    have h10 : b = 0 := by simpa using h9
    linarith
  have h2 (v : E) (hv : v ∈ V) : ‖T v‖ = m * ‖v‖ := by
    have h3 := hv v
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, ← mul_pow] at h3
    exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).1 h3
  -- invariance
  have hTA (x : E) : T (A x) = A (T x) := by rw [hT, hT, map_sub]
  have hTA' (x : E) : T (A.symm x) = A.symm (T x) := by rw [hT, hT, map_sub]; simp
  have hin (x y : E) : ⟪A x, y⟫ = ⟪x, A.symm y⟫ := by
    rw [← A.symm.inner_map_map, A.symm_apply_apply]
  have h3 (v : E) (hv : v ∈ V) : A v ∈ V := fun w => by
    rw [hTA, hin, ← hTA', hv, hin]
  have h3' (v : E) (hv : v ∈ V) : A.symm v ∈ V := fun w => by
    have hin' (x y : E) : ⟪A.symm x, y⟫ = ⟪x, A y⟫ := by
      rw [← A.inner_map_map, A.apply_symm_apply]
    rw [hTA', hin', ← hTA, hv, hin']
  have h4 (v : E) (hv : v ∈ Vᗮ) : A v ∈ Vᗮ := by
    rw [Submodule.mem_orthogonal'] at hv ⊢
    intro u hu
    rw [hin]
    exact hv _ (h3' u hu)
  have hne : (⊤ : Submodule ℝ E) ≠ ⊥ := by
    intro h
    refine hA ?_
    ext x
    have h5 (y : E) : y = 0 := (Submodule.mem_bot ℝ).1 (h ▸ Submodule.mem_top)
    rw [h5 (A x), h5 ((1 : E ≃ₗᵢ[ℝ] E) x)]
  have hV0 : V ≠ ⊥ := by
    obtain ⟨v, _, hv, h5⟩ := exists_norm_apply_eq T ⊤ hne
    have h6 : m ≤ ‖T v‖ := rotSize_le (norm_nonneg _) fun x => h5 x Submodule.mem_top
    have h7 : ‖T v‖ ≤ m * ‖v‖ := norm_apply_sub_le A v
    have h8 := h1 v (le_antisymm h7 (by rwa [hv, mul_one]))
    intro h
    rw [h, Submodule.mem_bot] at h8
    simp [h8] at hv
  obtain ⟨c, hc0, hcm, hc⟩ : ∃ c, 0 ≤ c ∧ c < m ∧ ∀ x ∈ Vᗮ, ‖T x‖ ≤ c * ‖x‖ := by
    by_cases hW : Vᗮ = ⊥
    · refine ⟨0, le_rfl, hm0, fun x hx => ?_⟩
      rw [hW, Submodule.mem_bot] at hx
      simp [hx]
    · obtain ⟨v, hvW, hv, h5⟩ := exists_norm_apply_eq T Vᗮ hW
      refine ⟨‖T v‖, norm_nonneg _, lt_of_le_of_ne ?_ fun h => ?_, h5⟩
      · have h6 : ‖T v‖ ≤ m * ‖v‖ := norm_apply_sub_le A v
        rwa [hv, mul_one] at h6
      · have h6 := h1 v (by rw [hv, mul_one, h])
        have h7 := Submodule.inner_right_of_mem_orthogonal h6 hvW
        rw [real_inner_self_eq_norm_sq, hv] at h7
        norm_num at h7
  exact ⟨V, c, hV0, hc0, hcm, fun v hv => ⟨V.sub_mem (h3 v hv) hv, h2 v hv⟩,
    fun v hv => ⟨Vᗮ.sub_mem (h4 v hv) hv, hc v hv⟩⟩

theorem rotSize_mul_inv_le (A B : E ≃ₗᵢ[ℝ] E) :
    rotSize (A * B⁻¹) ≤ ‖(A : E →L[ℝ] E) - (B : E →L[ℝ] E)‖ := by
  refine rotSize_le (norm_nonneg _) fun x => ?_
  have h : (A * B⁻¹) x - x = ((A : E →L[ℝ] E) - (B : E →L[ℝ] E)) (B⁻¹ x) := by
    change A (B.symm x) - x = A (B.symm x) - B (B.symm x)
    rw [B.apply_symm_apply]
  rw [h]
  refine (ContinuousLinearMap.le_opNorm _ _).trans_eq ?_
  rw [show ‖B⁻¹ x‖ = ‖x‖ from B.symm.norm_map x]

theorem rotSize_mul_inv_le_dist (A B : E ≃ₗᵢ[ℝ] E) :
    rotSize (A * B⁻¹) ≤ dist (A : E →L[ℝ] E) (B : E →L[ℝ] E) :=
  (rotSize_mul_inv_le A B).trans_eq (dist_eq_norm (A : E →L[ℝ] E) (B : E →L[ℝ] E)).symm

theorem norm_coe_linearIsometryEquiv_le (A : E ≃ₗᵢ[ℝ] E) : ‖(A : E →L[ℝ] E)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
    rw [one_mul]; exact (A.norm_map x).le

/-! ### Elements of a crystallographic group -/

section group

variable [FiniteDimensional ℝ E] (Γ : Subgroup (E ≃ᵃⁱ[ℝ] E)) [IsCrystallographic Γ]

/-- `Γ` contains elements with a rotation part as close to `1` as we like and with a translation
part in almost the direction `u`. -/
theorem exists_mem_near_direction (u : E) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ β ∈ Γ, rotSize β.linearIsometryEquiv ≤ ε ∧ ∃ s > 0, ‖β 0 - s • u‖ ≤ δ * s := by
  obtain ⟨R, hR⟩ := exists_dist_apply_zero_le Γ
  choose β hβ hβ' using fun k : ℕ => hR ((k : ℝ) • u)
  let B : ℕ → (E →L[ℝ] E) := fun k => ((β k).linearIsometryEquiv : E →L[ℝ] E)
  obtain ⟨_, _, φ, hφ, hlim⟩ := tendsto_subseq_of_bounded (x := B)
    (isBounded_closedBall (x := (0 : E →L[ℝ] E)) (r := 1))
    fun k => mem_closedBall_zero_iff.2 (norm_coe_linearIsometryEquiv_le _)
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff'.1 hlim.cauchySeq ε hε
  obtain ⟨n, hn⟩ := exists_nat_ge ((‖β (φ N) 0‖ + R) / δ)
  let j := max (max n N) 1
  have hj1 : N ≤ j := (le_max_right _ _).trans (le_max_left _ _)
  have hj2 : n ≤ φ j := ((le_max_left _ _).trans (le_max_left _ _)).trans (hφ.id_le j)
  have hj3 : 1 ≤ φ j := (le_max_right _ _).trans (hφ.id_le j)
  refine ⟨β (φ j) * (β (φ N))⁻¹, mul_mem (hβ _) (inv_mem (hβ _)), ?_, φ j,
    by exact_mod_cast hj3, ?_⟩
  · rw [AffineIsometryEquiv.linearIsometryEquiv_mul, AffineIsometryEquiv.linearIsometryEquiv_inv]
    exact (rotSize_mul_inv_le_dist _ _).trans (hN j hj1).le
  · have h1 : ‖β (φ j) ((β (φ N))⁻¹ 0) - β (φ j) 0‖ = ‖β (φ N) 0‖ := by
      rw [← dist_eq_norm, (β (φ j)).dist_map, ← (β (φ N)).dist_map,
        (β (φ N)).apply_inv_apply, dist_zero_left]
    have h2 : ‖β (φ N) 0‖ + R ≤ δ * φ j := by
      rw [div_le_iff₀ hδ] at hn
      refine hn.trans ?_
      rw [mul_comm]
      gcongr
    calc ‖β (φ j) ((β (φ N))⁻¹ 0) - ((φ j : ℕ) : ℝ) • u‖
        ≤ ‖β (φ j) ((β (φ N))⁻¹ 0) - β (φ j) 0‖ + ‖β (φ j) 0 - ((φ j : ℕ) : ℝ) • u‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ ‖β (φ N) 0‖ + R := by rw [h1]; gcongr; exact hβ' _
      _ ≤ _ := h2

/-- Among the elements of `Γ` with a property there is one with the shortest translation part. -/
theorem exists_norm_apply_zero_min {P : (E ≃ᵃⁱ[ℝ] E) → Prop} (h : ∃ γ ∈ Γ, P γ) :
    ∃ γ ∈ Γ, P γ ∧ ∀ δ ∈ Γ, P δ → ‖γ 0‖ ≤ ‖δ 0‖ := by
  obtain ⟨γ₀, h₀, hP₀⟩ := h
  have h1 : {γ ∈ Γ | ‖γ 0‖ ≤ ‖γ₀ 0‖ ∧ P γ}.Finite :=
    (finite_norm_apply_zero_le Γ ‖γ₀ 0‖).subset fun γ hγ => ⟨hγ.1, hγ.2.1⟩
  obtain ⟨γ, ⟨hγ, hγ1, hγ2⟩, hmin⟩ :=
    h1.exists_minimalFor (fun γ => ‖γ 0‖) _ ⟨γ₀, h₀, le_rfl, hP₀⟩
  refine ⟨γ, hγ, hγ2, fun δ hδ hPδ => ?_⟩
  by_contra h2
  push Not at h2
  exact absurd (hmin ⟨hδ, h2.le.trans hγ1, hPδ⟩ h2.le) (not_le.2 h2)

omit [FiniteDimensional ℝ E] in
/-- The translation part of a commutator: `(A - 1) b` and an error term, which is small if `B` is
close to `1`, and zero if `B = 1`. -/
theorem commutator_apply_zero (α β : E ≃ᵃⁱ[ℝ] E) : ∃ ρ : E,
    (α * β * α⁻¹ * β⁻¹) 0 = α.linearIsometryEquiv (β 0) - β 0 + ρ ∧
    ‖ρ‖ ≤ rotSize (α * β * α⁻¹ * β⁻¹).linearIsometryEquiv * ‖β 0‖ +
      rotSize β.linearIsometryEquiv * ‖α 0‖ := by
  set A := α.linearIsometryEquiv with hA
  set B := β.linearIsometryEquiv with hB
  set C := (α * β * α⁻¹ * β⁻¹).linearIsometryEquiv with hC
  refine ⟨-(C (β 0) - β 0) - ((A * B * A⁻¹) (α 0) - α 0), ?_, ?_⟩
  · -- `α β = (α β α⁻¹ β⁻¹) (β α)`, applied to `α⁻¹ 0`
    have h1 : (α * β * α⁻¹ * β⁻¹) (β 0) = α (β (α⁻¹ 0)) := by
      change α (β (α⁻¹ (β⁻¹ (β 0)))) = _
      rw [β.inv_apply_apply]
    have h2 := (α * β * α⁻¹ * β⁻¹).apply_eq_linear_add (β 0)
    rw [h1, α.apply_eq_linear_add, β.apply_eq_linear_add] at h2
    have h3 : α⁻¹ 0 = -(A⁻¹ (α 0)) := by
      have h4 := (α⁻¹).apply_eq_linear_add (α 0)
      rw [α.inv_apply_apply] at h4
      exact eq_neg_of_add_eq_zero_right h4.symm
    rw [h3, map_neg, map_add, map_neg] at h2
    have h5 : (A * B * A⁻¹) (α 0) = A (B (A⁻¹ (α 0))) := rfl
    rw [h5, eq_sub_of_add_eq' h2.symm]
    abel
  · refine (norm_sub_le _ _).trans ?_
    rw [norm_neg]
    gcongr
    · exact norm_apply_sub_le C _
    · exact (norm_apply_sub_le _ _).trans (by gcongr; exact rotSize_conj_le A B)

/-- **The main step.** An element of a crystallographic group whose rotation part `A` satisfies
`‖A - 1‖ ≤ 1 / 2` is a translation. -/
theorem linear_eq_one_of_rotSize_le {γ : E ≃ᵃⁱ[ℝ] E} (hγ : γ ∈ Γ)
    (h : rotSize γ.linearIsometryEquiv ≤ 1 / 2) : γ.linearIsometryEquiv = 1 := by
  by_contra hne
  -- `α` has the shortest translation part among the elements which contradict the statement
  obtain ⟨α, hα, ⟨hα1, hα2⟩, hαmin⟩ := exists_norm_apply_zero_min Γ
    (P := fun γ => rotSize γ.linearIsometryEquiv ≤ 1 / 2 ∧ γ.linearIsometryEquiv ≠ 1)
    ⟨γ, hγ, h, hne⟩
  obtain ⟨V, c, hV0, hc0, hcm, hV, hV'⟩ := exists_maximal_subspace hα2
  set A := α.linearIsometryEquiv with hA
  set m := rotSize A with hm
  let p : E → E := fun x => V.starProjection x
  let q : E → E := fun x => Vᗮ.starProjection x
  have hpq (x : E) : p x + q x = x := V.starProjection_add_starProjection_orthogonal x
  have hp (x : E) : p x ∈ V := V.starProjection_apply_mem x
  have hq (x : E) : q x ∈ Vᗮ := Vᗮ.starProjection_apply_mem x
  have hp1 (x : E) : ‖p x‖ ≤ ‖x‖ := V.norm_starProjection_apply_le x
  have hq1 (x : E) : ‖q x‖ ≤ ‖x‖ := Vᗮ.norm_starProjection_apply_le x
  -- `β` has the shortest translation part among the elements close to a direction of `V`
  have hε : 0 < (m - c) / 8 := by linarith
  obtain ⟨β, hβ, ⟨hβ1, hβ2, hβ3⟩, hβmin⟩ := exists_norm_apply_zero_min Γ
    (P := fun β => β 0 ≠ 0 ∧ ‖q (β 0)‖ ≤ ‖p (β 0)‖ ∧
      rotSize β.linearIsometryEquiv ≤ (m - c) / 8) (by
    obtain ⟨w, hw, hw0⟩ := V.exists_mem_ne_zero_of_ne_bot hV0
    let u := ‖w‖⁻¹ • w
    have hu : u ∈ V := V.smul_mem _ hw
    have hu1 : ‖u‖ = 1 := by simp [u, norm_smul, hw0]
    obtain ⟨β, hβ, h1, s, hs, h2⟩ := exists_mem_near_direction Γ u hε (δ := 1 / 2) (by norm_num)
    have hq2 : q (β 0) = q (β 0 - s • u) := by
      have h3 : q (s • u) = 0 :=
        (Submodule.starProjection_apply_eq_zero_iff _).2
          (Submodule.le_orthogonal_orthogonal V (V.smul_mem s hu))
      change _ = Vᗮ.starProjection (β 0 - s • u)
      rw [map_sub]
      change _ = q (β 0) - q (s • u)
      rw [h3, sub_zero]
    have hp2 : p (β 0) = s • u + p (β 0 - s • u) := by
      have h3 : p (s • u) = s • u := Submodule.starProjection_eq_self_iff.2 (V.smul_mem s hu)
      change _ = s • u + V.starProjection (β 0 - s • u)
      rw [map_sub]
      change _ = s • u + (p (β 0) - p (s • u))
      rw [h3]
      abel
    have h3 : ‖q (β 0)‖ ≤ s / 2 := by
      rw [hq2]
      exact (hq1 _).trans (h2.trans_eq (by ring))
    have h4 : s / 2 ≤ ‖p (β 0)‖ := by
      have h5 : ‖s • u‖ = s := by rw [norm_smul, hu1, mul_one, Real.norm_of_nonneg hs.le]
      have h6 : ‖p (β 0 - s • u)‖ ≤ s / 2 := (hp1 _).trans (h2.trans_eq (by ring))
      have h7 := norm_sub_le (p (β 0)) (p (β 0 - s • u))
      rw [hp2, add_sub_cancel_right, h5, ← hp2] at h7
      linarith
    refine ⟨β, hβ, fun h0 => ?_, h3.trans h4, h1⟩
    have h5 := hp1 (β 0)
    rw [h0, norm_zero] at h5
    rw [h0] at h4
    linarith)
  set B := β.linearIsometryEquiv with hB
  have hB0 : 0 ≤ rotSize B := rotSize_nonneg B
  have hb : 0 < ‖β 0‖ := norm_pos_iff.2 hβ1
  have hbp : ‖β 0‖ ≤ 2 * ‖p (β 0)‖ := by
    have h1 := norm_add_le (p (β 0)) (q (β 0))
    rw [hpq] at h1
    linarith
  -- the commutator
  obtain ⟨ρ, h1, h2⟩ := commutator_apply_zero α β
  have h3 : rotSize (α * β * α⁻¹ * β⁻¹).linearIsometryEquiv ≤ rotSize B := by
    refine (rotSize_commutator_le A B).trans ?_
    nlinarith
  have h4 : ‖ρ‖ ≤ (m - c) / 4 * ‖β 0‖ := by
    by_cases hB1 : B = 1
    · have h5 : rotSize B = 0 := rotSize_eq_zero.2 hB1
      rw [h5] at h2 h3
      have h6 : ‖ρ‖ ≤ 0 := by
        refine h2.trans ?_
        rw [zero_mul, add_zero]
        exact mul_nonpos_of_nonpos_of_nonneg h3 hb.le
      exact h6.trans (by positivity)
    · have h5 : ‖α 0‖ ≤ ‖β 0‖ := hαmin β hβ ⟨by linarith, hB1⟩
      calc ‖ρ‖ ≤ _ := h2
        _ ≤ (m - c) / 8 * ‖β 0‖ + (m - c) / 8 * ‖β 0‖ := by
          gcongr
          exact h3.trans hβ3
        _ = _ := by ring
  set b := β 0 with hbdef
  set b' := (α * β * α⁻¹ * β⁻¹) 0 with hb'
  have hpb := hV _ (hp b)
  have hqb := hV' _ (hq b)
  -- the parts of `b'`
  have h5 : A b - b = (A (p b) - p b) + (A (q b) - q b) := by
    conv_lhs => rw [← hpq b, map_add]
    abel
  have h6 : p b' = (A (p b) - p b) + p ρ := by
    change V.starProjection b' = _ + V.starProjection ρ
    rw [h1, h5, map_add, map_add, Submodule.starProjection_eq_self_iff.2 hpb.1,
      (Submodule.starProjection_apply_eq_zero_iff _).2 hqb.1, add_zero]
  have h7 : q b' = (A (q b) - q b) + q ρ := by
    change Vᗮ.starProjection b' = _ + Vᗮ.starProjection ρ
    rw [h1, h5, map_add, map_add, Submodule.starProjection_eq_self_iff.2 hqb.1,
      (Submodule.starProjection_apply_eq_zero_iff _).2
        (Submodule.le_orthogonal_orthogonal V hpb.1), zero_add]
  have hpb0 : 0 < ‖p b‖ := by linarith
  have h8 : m * ‖p b‖ - ‖ρ‖ ≤ ‖p b'‖ := by
    have h9 := norm_sub_le (p b') (p ρ)
    rw [h6, add_sub_cancel_right, hpb.2, ← h6] at h9
    linarith [hp1 ρ]
  have h9 : ‖q b'‖ ≤ c * ‖p b‖ + ‖ρ‖ := by
    rw [h7]
    refine (norm_add_le _ _).trans (add_le_add (hqb.2.trans ?_) (hq1 ρ))
    gcongr
  have h10 : ‖ρ‖ ≤ (m - c) / 2 * ‖p b‖ :=
    h4.trans (by nlinarith)
  -- `b'` is shorter than `b`
  have h11 : ‖b'‖ < ‖b‖ := by
    have h12 : ‖b'‖ ≤ m * ‖b‖ + ‖ρ‖ := by
      rw [h1]
      exact (norm_add_le _ _).trans (by gcongr; exact norm_apply_sub_le A b)
    nlinarith
  have h12 : 0 < m * ‖p b‖ - ‖ρ‖ := by nlinarith
  refine absurd (hβmin (α * β * α⁻¹ * β⁻¹)
    (mul_mem (mul_mem (mul_mem hα hβ) (inv_mem hα)) (inv_mem hβ)) ⟨?_, ?_, h3.trans hβ3⟩)
    (not_le.2 h11)
  · change b' ≠ 0
    intro h0
    have h13 := hp1 b'
    rw [h0, norm_zero, ← h0] at h13
    linarith
  · change ‖q b'‖ ≤ ‖p b'‖
    linarith

/-- The rotation parts of a crystallographic group are finitely many. -/
theorem finite_linear_image :
    (AffineIsometryEquiv.linearIsometryEquiv '' (Γ : Set (E ≃ᵃⁱ[ℝ] E))).Finite := by
  let f : (E ≃ₗᵢ[ℝ] E) → (E →L[ℝ] E) := fun A => (A : E →L[ℝ] E)
  have hf : Function.Injective f := fun A B h => by
    ext x
    exact congrArg (fun T : E →L[ℝ] E => T x) h
  refine Set.Finite.of_finite_image (f := f) ?_ hf.injOn
  refine Metric.finite_of_isBounded_of_separated (ε := 1 / 2)
    (isBounded_iff_forall_norm_le.2 ⟨1, ?_⟩) (by norm_num) ?_
  · rintro _ ⟨A, _, rfl⟩
    exact norm_coe_linearIsometryEquiv_le A
  · rintro _ ⟨_, ⟨γ, hγ, rfl⟩, rfl⟩ _ ⟨_, ⟨δ, hδ, rfl⟩, rfl⟩ h
    have h1 : rotSize (γ * δ⁻¹).linearIsometryEquiv ≤ 1 / 2 := by
      rw [AffineIsometryEquiv.linearIsometryEquiv_mul, AffineIsometryEquiv.linearIsometryEquiv_inv]
      exact (rotSize_mul_inv_le_dist _ _).trans h.le
    have h2 := linear_eq_one_of_rotSize_le Γ (mul_mem hγ (inv_mem hδ)) h1
    rw [AffineIsometryEquiv.linearIsometryEquiv_mul,
      AffineIsometryEquiv.linearIsometryEquiv_inv, mul_inv_eq_one] at h2
    rw [h2]

/-- The translations in a crystallographic group are discrete. -/
instance discreteTopology_translationLattice : DiscreteTopology (translationLattice Γ) := by
  refine discreteTopology_subtype_iff'.2 fun v hv => ?_
  have h1 : (ball v 1 ∩ (translationLattice Γ : Set E)).Finite := by
    refine ((finite_norm_apply_zero_le Γ (‖v‖ + 1)).image fun γ => γ 0).subset ?_
    rintro w ⟨hw, hw'⟩
    refine ⟨AffineIsometryEquiv.constVAdd ℝ E w, ⟨hw', ?_⟩, by simp⟩
    have h2 := norm_sub_norm_le w v
    rw [mem_ball, dist_eq_norm] at hw
    simp only [AffineIsometryEquiv.coe_constVAdd, vadd_eq_add, add_zero]
    linarith
  refine ⟨ball v 1 ∩ ((ball v 1 ∩ (translationLattice Γ : Set E)) \ {v})ᶜ,
    isOpen_ball.inter (h1.subset sdiff_subset).isClosed.isOpen_compl, ?_⟩
  ext w
  constructor
  · rintro ⟨⟨h2, h3⟩, h4⟩
    by_contra h5
    exact h3 ⟨⟨h2, h4⟩, h5⟩
  · rintro rfl
    exact ⟨⟨mem_ball_self one_pos, fun h => h.2 rfl⟩, hv⟩

/-- Every point is close to a point of the lattice of the translations. -/
theorem exists_norm_sub_translationLattice_le :
    ∃ C : ℝ, ∀ x : E, ∃ v ∈ translationLattice Γ, ‖v - x‖ ≤ C := by
  obtain ⟨R, hR⟩ := exists_dist_apply_zero_le Γ
  have h1 (A : E ≃ₗᵢ[ℝ] E) : ∃ δ : E ≃ᵃⁱ[ℝ] E,
      A ∈ AffineIsometryEquiv.linearIsometryEquiv '' (Γ : Set (E ≃ᵃⁱ[ℝ] E)) →
      δ ∈ Γ ∧ δ.linearIsometryEquiv = A := by
    by_cases h : A ∈ AffineIsometryEquiv.linearIsometryEquiv '' (Γ : Set (E ≃ᵃⁱ[ℝ] E))
    · obtain ⟨δ, hδ, h2⟩ := h
      exact ⟨δ, fun _ => ⟨hδ, h2⟩⟩
    · exact ⟨1, fun h' => absurd h' h⟩
  choose δ hδ using h1
  obtain ⟨C, hC⟩ := ((finite_linear_image Γ).image fun A => ‖δ A 0‖).bddAbove
  refine ⟨C + R, fun x => ?_⟩
  obtain ⟨γ, hγ, h2⟩ := hR x
  have hmem : γ.linearIsometryEquiv ∈
      AffineIsometryEquiv.linearIsometryEquiv '' (Γ : Set (E ≃ᵃⁱ[ℝ] E)) := ⟨γ, hγ, rfl⟩
  obtain ⟨h3, h4⟩ := hδ _ hmem
  set δ' := δ γ.linearIsometryEquiv with hδ'
  have h5 : (γ * δ'⁻¹).linearIsometryEquiv = 1 := by
    rw [AffineIsometryEquiv.linearIsometryEquiv_mul,
      AffineIsometryEquiv.linearIsometryEquiv_inv, h4, mul_inv_cancel]
  refine ⟨(γ * δ'⁻¹) 0, ?_, ?_⟩
  · rw [mem_translationLattice, ← AffineIsometryEquiv.eq_constVAdd_of_linear_eq_one h5]
    exact mul_mem hγ (inv_mem h3)
  · have h6 : ‖γ (δ'⁻¹ 0) - γ 0‖ = ‖δ' 0‖ := by
      rw [← dist_eq_norm, γ.dist_map, ← δ'.dist_map, δ'.apply_inv_apply, dist_zero_left]
    have h7 : ‖δ' 0‖ ≤ C := hC ⟨_, hmem, rfl⟩
    calc ‖γ (δ'⁻¹ 0) - x‖ ≤ ‖γ (δ'⁻¹ 0) - γ 0‖ + ‖γ 0 - x‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ C + R := by rw [h6]; gcongr

theorem span_translationLattice :
    Submodule.span ℝ (translationLattice Γ : Set E) = ⊤ := by
  obtain ⟨C, hC⟩ := exists_norm_sub_translationLattice_le Γ
  set W := Submodule.span ℝ (translationLattice Γ : Set E) with hW
  rw [← Submodule.orthogonal_eq_bot_iff, Submodule.eq_bot_iff]
  intro u hu
  by_contra hu0
  have hu1 : 0 < ‖u‖ := norm_pos_iff.2 hu0
  obtain ⟨v, hv, h1⟩ := hC (((C + 1) / ‖u‖) • u)
  have h2 : ⟪v, u⟫ = 0 :=
    Submodule.inner_right_of_mem_orthogonal (Submodule.subset_span hv) hu
  have h3 := abs_real_inner_le_norm (v - ((C + 1) / ‖u‖) • u) u
  rw [inner_sub_left, h2, zero_sub, real_inner_smul_left, real_inner_self_eq_norm_sq, abs_neg,
    show (C + 1) / ‖u‖ * ‖u‖ ^ 2 = (C + 1) * ‖u‖ by field_simp] at h3
  have h4 := (le_abs_self _).trans (h3.trans (mul_le_mul_of_nonneg_right h1 hu1.le))
  nlinarith

/-- The translations in a crystallographic group form a lattice. -/
instance isZLattice_translationLattice : IsZLattice ℝ (translationLattice Γ) :=
  ⟨span_translationLattice Γ⟩

/-- **Bieberbach's first theorem.** The translations of a crystallographic group form a lattice, and
the group of the rotation parts is finite. -/
theorem bieberbach :
    DiscreteTopology (translationLattice Γ) ∧
      Submodule.span ℝ (translationLattice Γ : Set E) = ⊤ ∧
      (AffineIsometryEquiv.linearIsometryEquiv '' (Γ : Set (E ≃ᵃⁱ[ℝ] E))).Finite :=
  ⟨inferInstance, span_translationLattice Γ, finite_linear_image Γ⟩

end group

end FlatOrbifold
