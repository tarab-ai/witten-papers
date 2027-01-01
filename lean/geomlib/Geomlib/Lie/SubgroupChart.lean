/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Lie.CosetVolume
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# An exponential chart of a group that is adapted to a subgroup

If `ι₀` is an exponential chart of `G`, and `κ` one of the subgroup `H`, and the image of `κ` is
contained in that of `ι₀`, then `G` has an exponential chart on `𝔪 × 𝔥` whose restriction to `𝔥` is
`κ`. Here `𝔪` is the orthogonal complement of the Lie algebra of `H`.

## Main statements

* `IsExpChart.exists_prod`, `IsIsometricGroup.compactSpace`
-/

open Set Filter Module NormedSpace
open scoped Topology

noncomputable section

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
  {F F₂ : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup F₂] [InnerProductSpace ℝ F₂] [FiniteDimensional ℝ F₂]

/-- **An exponential chart adapted to a subgroup.** The chart of `G` has the same image in `A` as
the given one, and its restriction to the second factor is the given chart of `H`. -/
theorem IsExpChart.exists_prod {G H : Submonoid A} {ι₀ : F →ₗᵢ[ℝ] A} {κ : F₂ →ₗᵢ[ℝ] A}
    (hG : IsExpChart G ι₀) (hH : IsExpChart H κ) (h : ∀ y, ∃ z, ι₀ z = κ y) :
    ∃ (𝔪 : Submodule ℝ F) (ι : WithLp 2 (𝔪 × F₂) →ₗᵢ[ℝ] A), IsExpChart G ι ∧
      IsExpChart H (ι.comp (l2Inr 𝔪 F₂)) ∧ finrank ℝ 𝔪 + finrank ℝ F₂ = finrank ℝ F ∧
      range ι = range ι₀ ∧ ∀ y, ι (l2Inr 𝔪 F₂ y) = κ y := by
  choose f hf using h
  let j : F₂ →ₗᵢ[ℝ] F :=
    { toFun := f
      map_add' := fun x y => ι₀.injective (by rw [map_add, hf, hf, hf, map_add])
      map_smul' := fun c x => ι₀.injective (by
        rw [RingHom.id_apply, map_smul, hf, hf, map_smul])
      norm_map' := fun x => by
        change ‖f x‖ = ‖x‖
        rw [← ι₀.norm_map, hf, κ.norm_map] }
  let K : Submodule ℝ F := LinearMap.range j.toLinearMap
  let T : WithLp 2 (Kᗮ × F₂) →ₗᵢ[ℝ] F :=
    { toFun := fun z => (z.fst : F) + j z.snd
      map_add' := fun z w => by
        change ((z.fst + w.fst : Kᗮ) : F) + j (z.snd + w.snd) = _
        rw [map_add, Submodule.coe_add]
        abel
      map_smul' := fun c z => by
        change ((c • z.fst : Kᗮ) : F) + j (c • z.snd) = c • _
        rw [map_smul, Submodule.coe_smul, smul_add]
      norm_map' := fun z => by
        change ‖(z.fst : F) + j z.snd‖ = ‖z‖
        refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
        rw [WithLp.prod_norm_sq_eq_of_L2, sq, sq, sq,
          norm_add_mul_self_real, j.norm_map, Submodule.norm_coe]
        have h1 : inner ℝ (z.fst : F) (j z.snd) = 0 :=
          Submodule.inner_left_of_mem_orthogonal (LinearMap.mem_range_self _ z.snd) z.fst.2
        rw [h1, mul_zero, add_zero] }
  have hT : Function.Surjective T := fun z => by
    obtain ⟨y, ⟨x, rfl⟩, w, hw, rfl⟩ := K.exists_add_mem_mem_orthogonal z
    exact ⟨WithLp.toLp 2 (⟨w, hw⟩, x), add_comm _ _⟩
  let e : WithLp 2 (Kᗮ × F₂) ≃ₗᵢ[ℝ] F := LinearIsometryEquiv.ofSurjective T hT
  have hκ : ∀ y, ι₀ (T (l2Inr Kᗮ F₂ y)) = κ y := fun y => by
    change ι₀ (((0 : Kᗮ) : F) + j y) = κ y
    rw [Submodule.coe_zero, zero_add]
    exact hf y
  refine ⟨Kᗮ, ι₀.comp T, ⟨fun x => hG.exp_mem _, fun s hs => ?_⟩, ?_, ?_, ?_, hκ⟩
  · have h1 : T '' s ∈ 𝓝 (0 : F) := by
      have h2 := e.toHomeomorph.isOpenMap.image_mem_nhds hs
      rwa [show e.toHomeomorph 0 = 0 from map_zero e] at h2
    have h2 := hG.image_mem _ h1
    rwa [image_image] at h2
  · convert hH using 1
    ext1 y
    exact hκ y
  · have h1 := K.finrank_add_finrank_orthogonal
    have h2 : finrank ℝ K = finrank ℝ F₂ := LinearMap.finrank_range_of_inj j.injective
    omega
  · rw [LinearIsometry.coe_comp, hT.range_comp]

/-- A group of isometric multiplications in a finite-dimensional algebra is compact. -/
theorem IsIsometricGroup.compactSpace [FiniteDimensional ℝ A] {G : Submonoid A}
    (hG : IsIsometricGroup G) : CompactSpace G := by
  have : ProperSpace A := FiniteDimensional.proper ℝ A
  refine isCompact_iff_compactSpace.1 (Metric.isCompact_of_isClosed_isBounded hG.isClosed ?_)
  refine (Metric.isBounded_closedBall (x := (0 : A)) (r := ‖(1 : A)‖)).subset fun g hg => ?_
  rw [mem_closedBall_zero_iff, ← hG.norm_mul_left g hg 1, mul_one]
