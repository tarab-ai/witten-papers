/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Analysis.LinearODE
import Geomlib.Manifold.Riemannian.Geodesic
import Geomlib.Manifold.Riemannian.ParsevalFrame

/-!
# Parallel transport along a smooth curve in a compact manifold

For a smooth curve `c : ℝ → M` and a tangent vector `v` at `c 0` there is exactly one field along
`c` that is parallel on `[0, 1]` and has the value `v` at `0`. For the existence let `U` be a
Parseval frame. The field `V = ∑ zᵢ Uᵢ(c)` is parallel if `zₘ' = -∑ₗ ⟪∇_{c'} Uₗ, Uₘ⟫ zₗ`.

## Main statements

* `contMDiff_inner_velocity`: `⟪c', Z(c)⟫` is smooth for a smooth vector field `Z`.
* `IsParallelOn.inner_eq`: the scalar product of two parallel fields is constant.
* `exists_isParallelOn`: existence of a parallel field with a given initial value.
* `exists_parallelTransport`: the parallel transport is a linear isometry.
-/

open Set Filter Module Bundle CovariantDerivative
open scoped Manifold Topology ContDiff

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
  {c : ℝ → M}

omit [FiniteDimensional ℝ E] in
/-- The scalar product of the velocity of a smooth curve with a smooth vector field is smooth. -/
theorem contMDiff_inner_velocity (hc : ContMDiff 𝓘(ℝ, ℝ) I ∞ c) {Z : Π x : M, TangentSpace I x}
    (hZ : CMDiff ∞ (T% Z)) :
    ContDiff ℝ ∞ fun t => (inner ℝ (velocity I c t) (Z (c t)) : ℝ) := by
  have h1 : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ).tangent ∞
      (fun t : ℝ => (⟨t, (1 : ℝ)⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ)) :=
    contMDiff_vectorSpace_iff_contDiff.2 contDiff_const
  have h2 : ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞
      (fun t : ℝ => (⟨c t, velocity I c t⟩ : TangentBundle I M)) :=
    (hc.contMDiff_tangentMap (m := ∞) le_rfl).comp h1
  have h3 : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ fun t => (inner ℝ (velocity I c t) (Z (c t)) : ℝ) :=
    ContMDiff.inner_bundle h2 (hZ.comp hc)
  exact h3.contDiff

omit [FiniteDimensional ℝ E] in
/-- The speed of a smooth curve is continuous. -/
theorem continuous_norm_velocity (hc : ContMDiff 𝓘(ℝ, ℝ) I ∞ c) :
    Continuous fun t => ‖velocity I c t‖ := by
  have h1 : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ).tangent ∞
      (fun t : ℝ => (⟨t, (1 : ℝ)⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ)) :=
    contMDiff_vectorSpace_iff_contDiff.2 contDiff_const
  have h2 : ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞
      (fun t : ℝ => (⟨c t, velocity I c t⟩ : TangentBundle I M)) :=
    (hc.contMDiff_tangentMap (m := ∞) le_rfl).comp h1
  have h3 : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞
      fun t => (inner ℝ (velocity I c t) (velocity I c t) : ℝ) := ContMDiff.inner_bundle h2 h2
  simpa only [real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)] using h3.continuous.sqrt

section algebra

variable {V W : ∀ t, TangentSpace I (c t)} {s : Set ℝ}

theorem IsParallelOn.add (hV : IsParallelOn I c V s) (hW : IsParallelOn I c W s) :
    IsParallelOn I c (fun t => V t + W t) s := fun Z hZ t ht => by
  simpa only [inner_add_left] using (hV Z hZ t ht).fun_add (hW Z hZ t ht)

theorem IsParallelOn.const_smul (hV : IsParallelOn I c V s) (r : ℝ) :
    IsParallelOn I c (fun t => r • V t) s := fun Z hZ t ht => by
  simpa only [real_inner_smul_left] using (hV Z hZ t ht).const_mul r

theorem IsParallelOn.sub (hV : IsParallelOn I c V s) (hW : IsParallelOn I c W s) :
    IsParallelOn I c (fun t => V t - W t) s := fun Z hZ t ht => by
  simpa only [inner_sub_left] using (hV Z hZ t ht).fun_sub (hW Z hZ t ht)

variable [T2Space M]

/-- **The scalar product of two parallel fields is constant.** -/
theorem IsParallelOn.inner_eq (hc : ContMDiff 𝓘(ℝ, ℝ) I ∞ c) (hV : IsParallelOn I c V (Icc 0 1))
    (hW : IsParallelOn I c W (Icc 0 1)) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (inner ℝ (V t) (W t) : ℝ) = inner ℝ (V 0) (W 0) := by
  have h : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun r => (inner ℝ (V r) (W r) : ℝ)) 0 (Icc 0 1) t := fun t ht =>
    hV.hasDerivWithinAt_inner hW (hc.mdifferentiableAt (by simp)) ht
  exact constant_of_has_deriv_right_zero (fun t ht => (h t ht).continuousWithinAt)
    (fun t ht => (h t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht))
    t ht

theorem IsParallelOn.norm_eq (hc : ContMDiff 𝓘(ℝ, ℝ) I ∞ c) (hV : IsParallelOn I c V (Icc 0 1))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : ‖V t‖ = ‖V 0‖ := by
  have h := hV.inner_eq hc hV ht
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h

/-- **Uniqueness**: a parallel field is determined by its value at `0`. -/
theorem IsParallelOn.eq_of_zero (hc : ContMDiff 𝓘(ℝ, ℝ) I ∞ c) (hV : IsParallelOn I c V (Icc 0 1))
    (hW : IsParallelOn I c W (Icc 0 1)) (h0 : V 0 = W 0) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    V t = W t := by
  have h := (hV.sub hW).norm_eq hc ht
  rw [h0, sub_self, norm_zero, norm_eq_zero] at h
  exact sub_eq_zero.1 h

end algebra

section existence

variable [T2Space M]

omit [T2Space M] in
/-- For a Parseval frame `U`, the scalar products `⟪∇_{c'} Uᵢ, Uⱼ⟫` along a smooth curve are
continuous. -/
theorem IsParsevalFrame.continuous_connection {ι : Type*} [Fintype ι]
    {U : ι → Π x : M, TangentSpace I x} (hU : IsParsevalFrame I U)
    (hc : ContMDiff 𝓘(ℝ, ℝ) I ∞ c) (i j : ι) : Continuous fun t =>
      (inner ℝ (leviCivitaConnection I M (U i) (c t) (velocity I c t)) (U j (c t)) : ℝ) := by
  have h1 : ∀ t, (inner ℝ (leviCivitaConnection I M (U i) (c t) (velocity I c t)) (U j (c t)) : ℝ) =
      ∑ k, (inner ℝ (velocity I c t) (U k (c t)) : ℝ) *
        inner ℝ (leviCivitaConnection I M (U i) (c t) (U k (c t))) (U j (c t)) := by
    intro t
    conv_lhs => rw [← hU.sum_smul (c t) (velocity I c t), map_sum, sum_inner]
    simp only [map_smul, real_inner_smul_left]
  simp only [h1]
  refine continuous_finsetSum _ fun k _ => ?_
  refine (contMDiff_inner_velocity hc (hU.contMDiff k)).continuous.mul ?_
  have h2 : CMDiff ∞ fun y => (inner ℝ (leviCivitaConnection I M (U i) y (U k y)) (U j y) : ℝ) :=
    fun y => contMDiffAt_inner_tangent
      (contMDiff_leviCivitaConnection (hU.contMDiff k) (hU.contMDiff i) y) (hU.contMDiff j y)
  exact h2.continuous.comp hc.continuous

variable [CompactSpace M]

/-- **Existence of parallel fields** along a smooth curve, on `[0, 1]`. -/
theorem exists_isParallelOn (hc : ContMDiff 𝓘(ℝ, ℝ) I ∞ c) (v : TangentSpace I (c 0)) :
    ∃ V : ∀ t, TangentSpace I (c t), IsParallelOn I c V (Icc 0 1) ∧ V 0 = v := by
  obtain ⟨N, U, hU⟩ := exists_isParsevalFrame I M
  let Γ : ℝ → Fin N → Fin N → ℝ := fun t i j =>
    inner ℝ (leviCivitaConnection I M (U i) (c t) (velocity I c t)) (U j (c t))
  obtain ⟨z, hz0, hz⟩ := exists_hasDerivWithinAt_eq_sum_mul (A := fun t m l => -Γ t l m)
    (fun m l => (hU.continuous_connection hc l m).neg.continuousOn)
    fun i => (inner ℝ v (U i (c 0)) : ℝ)
  refine ⟨fun t => ∑ i, z t i • U i (c t), fun Z hZ t ht => ?_, ?_⟩
  · have hct : MDifferentiableAt 𝓘(ℝ, ℝ) I c t := hc.mdifferentiableAt (by simp)
    have h1 : ∀ i, HasDerivWithinAt (fun r => (inner ℝ (U i (c r)) (Z (c r)) : ℝ))
        (inner ℝ (leviCivitaConnection I M (U i) (c t) (velocity I c t)) (Z (c t)) +
          inner ℝ (U i (c t)) (leviCivitaConnection I M Z (c t) (velocity I c t))) (Icc 0 1) t := by
      intro i
      have h2 := hasDerivAt_comp_velocity (I := I) (f := fun y => (inner ℝ (U i y) (Z y) : ℝ))
        (mdiffAt_function (contMDiffAt_inner_tangent (hU.contMDiff i (c t)) (hZ (c t)))) hct
      rw [mvfderiv_inner_tangent (mdiffAt_vectorField (hU.contMDiff i (c t)))
        (mdiffAt_vectorField (hZ (c t)))] at h2
      exact h2.hasDerivWithinAt
    have h2 := HasDerivWithinAt.fun_sum (u := Finset.univ) fun i _ => (hz t ht i).mul (h1 i)
    have h3 : (fun r => (inner ℝ (∑ i, z r i • U i (c r)) (Z (c r)) : ℝ)) = fun r =>
        ∑ i, z r i * inner ℝ (U i (c r)) (Z (c r)) := by
      funext r
      simp only [sum_inner, real_inner_smul_left]
    rw [h3]
    refine h2.congr_deriv ?_
    have h4 : ∀ l, ∑ m, Γ t l m * inner ℝ (U m (c t)) (Z (c t)) =
        inner ℝ (leviCivitaConnection I M (U l) (c t) (velocity I c t)) (Z (c t)) := fun l =>
      hU.sum_inner_mul_inner (c t) _ _
    have h5 : ∑ m, (∑ l, -Γ t l m * z t l) * inner ℝ (U m (c t)) (Z (c t)) =
        -∑ l, z t l * inner ℝ (leviCivitaConnection I M (U l) (c t) (velocity I c t)) (Z (c t)) :=
      by
      simp only [← h4, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_neg_distrib]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun m _ => by ring
    simp only [sum_inner, real_inner_smul_left]
    rw [Finset.sum_add_distrib, h5, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun l _ => by ring
  · simp only [hz0]
    exact hU.sum_smul (c 0) v

/-- **Parallel transport** along a smooth curve from `c 0` to `c 1` is a linear isometry. -/
theorem exists_parallelTransport (hc : ContMDiff 𝓘(ℝ, ℝ) I ∞ c) :
    ∃ P : TangentSpace I (c 0) →ₗᵢ[ℝ] TangentSpace I (c 1), ∀ v,
      ∃ V : ∀ t, TangentSpace I (c t), IsParallelOn I c V (Icc 0 1) ∧ V 0 = v ∧ V 1 = P v := by
  choose V hV hV0 using fun v => exists_isParallelOn (I := I) hc v
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  refine ⟨⟨⟨⟨fun v => V v 1, fun u v => ?_⟩, fun r v => ?_⟩, fun v => ?_⟩, fun v =>
    ⟨V v, hV v, hV0 v, rfl⟩⟩
  · exact (hV (u + v)).eq_of_zero hc ((hV u).add (hV v)) (by simp only [hV0]) h1
  · exact (hV (r • v)).eq_of_zero hc ((hV v).const_smul r) (by simp only [hV0]) h1
  · exact ((hV v).norm_eq hc h1).trans (by rw [hV0])

end existence

end
