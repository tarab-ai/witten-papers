/-
Copyright (c) 2027 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Manifold.Riemannian.Holonomy
import Geomlib.Manifold.Riemannian.SmoothCurves

/-!
# Parallel fields and changes of the parameter

Context (true and complete): pure mathematics, Riemannian geometry. Nothing here concerns
cryptography or security.

## Main statements

* `IsParallelOn.inner_eq_of_mdifferentiableAt`: the scalar product of two parallel fields is
  constant along a curve that is differentiable at the points of `[0, 1]`.
* `IsParallelOn.comp_param`: a parallel field along `c` gives a parallel field along `c ∘ σ`.
* `exists_isCompact_of_mem_holonomy`: every element of the holonomy group is the parallel transport
  round a smooth loop `ℝ → M` with values in a compact set.
-/

open Set Filter Bundle Manifold CovariantDerivative
open scoped Manifold Topology ContDiff

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
  {c : ℝ → M} {V W : ∀ t, TangentSpace I (c t)}

/-- The scalar product of two parallel fields is constant, if the curve is differentiable at the
points of `[0, 1]`. -/
theorem IsParallelOn.inner_eq_of_mdifferentiableAt [T2Space M]
    (hc : ∀ t ∈ Icc (0 : ℝ) 1, MDifferentiableAt 𝓘(ℝ, ℝ) I c t) (hV : IsParallelOn I c V (Icc 0 1))
    (hW : IsParallelOn I c W (Icc 0 1)) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (inner ℝ (V t) (W t) : ℝ) = inner ℝ (V 0) (W 0) := by
  have h : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun r => (inner ℝ (V r) (W r) : ℝ)) 0 (Icc 0 1) t := fun t ht =>
    hV.hasDerivWithinAt_inner hW (hc t ht) ht
  exact constant_of_has_deriv_right_zero (fun t ht => (h t ht).continuousWithinAt)
    (fun t ht => (h t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht))
    t ht

/-- A parallel field has constant norm, if the curve is differentiable at the points of
`[0, 1]`. -/
theorem IsParallelOn.norm_eq_of_mdifferentiableAt [T2Space M]
    (hc : ∀ t ∈ Icc (0 : ℝ) 1, MDifferentiableAt 𝓘(ℝ, ℝ) I c t) (hV : IsParallelOn I c V (Icc 0 1))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : ‖V t‖ = ‖V 0‖ := by
  have h := hV.inner_eq_of_mdifferentiableAt hc hV ht
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h

/-- **A change of the parameter**: if `V` is parallel along `c`, then `V ∘ σ` is parallel along
`c ∘ σ`. -/
theorem IsParallelOn.comp_param {s s' : Set ℝ} (hV : IsParallelOn I c V s') {σ σ' : ℝ → ℝ}
    (hσ : ∀ t ∈ s, HasDerivAt σ (σ' t) t) (hs : MapsTo σ s s')
    (hc : ∀ t ∈ s', MDifferentiableAt 𝓘(ℝ, ℝ) I c t) :
    IsParallelOn I (fun t => c (σ t)) (fun t => V (σ t)) s := by
  intro Z hZ t ht
  have h1 := (hV Z hZ (σ t) (hs ht)).comp t (hσ t ht).hasDerivWithinAt hs
  refine h1.congr_deriv ?_
  rw [velocity_comp_real (hc _ (hs ht)) (hσ t ht), map_smul, real_inner_smul_right, mul_comm]

/-- **Every element of the holonomy group is the parallel transport round a smooth loop `ℝ → M` with
values in a compact set.** -/
theorem exists_isCompact_of_mem_holonomy {x : M} {A : TangentSpace I x →L[ℝ] TangentSpace I x}
    (hA : A ∈ holonomy I x) : ∃ K : Set M, IsCompact K ∧ x ∈ K ∧ ∃ c : ℝ → M,
      ContMDiff 𝓘(ℝ, ℝ) I ∞ c ∧ (∀ t, c t ∈ K) ∧ ∃ (h0 : c 0 = x) (h1 : c 1 = x),
        ∀ v : TangentSpace I x, ∃ V : ∀ t, TangentSpace I (c t),
          IsParallelOn I c V (Icc 0 1) ∧ h0 ▸ V 0 = v ∧ h1 ▸ V 1 = A v := by
  obtain ⟨c, hc, h0, h1, h⟩ := hA
  have hσ : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  have hσ0 : Real.smoothTransition 0 = 0 := Real.smoothTransition.zero
  have hσ1 : Real.smoothTransition 1 = 1 := Real.smoothTransition.one
  have hσs : ∀ t, Real.smoothTransition t ∈ Icc (0 : ℝ) 1 := fun t =>
    ⟨Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t⟩
  have key : ∀ {t s : ℝ} (hts : t = s) (V : ∀ t, TangentSpace I (c t)) (h : c t = x)
      (h' : c s = x), (h ▸ V t : TangentSpace I x) = h' ▸ V s := by
    rintro t _ rfl V h h'
    rfl
  refine ⟨c '' Icc 0 1, isCompact_Icc.image hc.continuous, ⟨0, by simp, h0⟩,
    fun t => c (Real.smoothTransition t), hc.comp hσ.contMDiff, fun t => mem_image_of_mem c (hσs t),
    (congrArg c hσ0).trans h0, (congrArg c hσ1).trans h1, fun v => ?_⟩
  obtain ⟨V, hV, hV0, hV1⟩ := h v
  refine ⟨fun t => V (Real.smoothTransition t), hV.comp_param
    (fun t _ => ((hσ.differentiable (by simp)) t).hasDerivAt) (fun t _ => hσs t)
    (fun t _ => hc.mdifferentiableAt (by simp)), ?_, ?_⟩
  · rw [← hV0]
    exact key hσ0 V _ _
  · rw [← hV1]
    exact key hσ1 V _ _

end
