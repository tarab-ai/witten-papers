/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Order.Filter.Ultrafilter.Basic

/-!
# Limits of approximate conjugations

Let `T` and `F` be Euclidean spaces of the same dimension, `S` a set of endomorphisms of `T` and `G`
a closed set of endomorphisms of `F`. If for every `δ > 0` there is a linear map `L : T → F` that is
an isometry up to `δ` and conjugates every element of `S` into `G` up to a multiple of `δ`, then
there is a linear isometry that conjugates `S` into `G`. The multiple may depend on the element of
`S`.

## Main statements

* `exists_linearIsometryEquiv_of_forall_approx`.
* `exists_linearIsometryEquiv_of_forall_finset`: if every finite part of `S` can be conjugated into
  the closed set `G` by a linear isometry, then one linear isometry conjugates `S` into `G`.
-/

open Filter Set Metric Module
open scoped Topology

variable {T F : Type*} [NormedAddCommGroup T] [InnerProductSpace ℝ T] [FiniteDimensional ℝ T]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

private theorem exists_tendsto_hyperfilter {X : Type*} [PseudoMetricSpace X] [ProperSpace X]
    (x₀ : X) (R : ℝ) (f : ℕ → X) (hf : ∀ k, dist (f k) x₀ ≤ R) :
    ∃ x, Tendsto f (hyperfilter ℕ) (𝓝 x) := by
  obtain ⟨x, -, hx⟩ := (isCompact_closedBall x₀ R).ultrafilter_le_nhds
    ((hyperfilter ℕ).map f) (le_principal_iff.2 (univ_mem' (f := (hyperfilter ℕ : Filter ℕ)) hf))
  exact ⟨x, hx⟩

/-- **The limit of approximate conjugations.** -/
theorem exists_linearIsometryEquiv_of_forall_approx (hdim : finrank ℝ T = finrank ℝ F)
    {S : Set (T →L[ℝ] T)} {G : Set (F →L[ℝ] F)} (hG : IsClosed G) {C₀ : ℝ} (C : (T →L[ℝ] T) → ℝ)
    {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (h : ∀ δ ∈ Ioo 0 δ₀, ∃ L : T →L[ℝ] F, (∀ v, |‖L v‖ ^ 2 - ‖v‖ ^ 2| ≤ C₀ * δ * ‖v‖ ^ 2) ∧
      ∀ A ∈ S, ∃ g ∈ G, (∀ u, ‖g u‖ = ‖u‖) ∧
        ∀ u v, |(inner ℝ (g u) (L (A v)) : ℝ) - inner ℝ u (L v)| ≤ C A * δ * ‖u‖ * ‖v‖) :
    ∃ e : F ≃ₗᵢ[ℝ] T, ∀ A ∈ S, ∃ g ∈ G, ∀ u, A (e u) = e (g u) := by
  classical
  -- a sequence `δₖ → 0` and an ultrafilter
  let δ : ℕ → ℝ := fun k => δ₀ / 2 * (1 / (k + 1))
  have hδ1 : ∀ k : ℕ, (1 : ℝ) / (k + 1) ∈ Ioc (0 : ℝ) 1 := fun k =>
    ⟨by positivity, by rw [div_le_one (by positivity)]; linarith [k.cast_nonneg (α := ℝ)]⟩
  have hδ : ∀ k, δ k ∈ Ioo 0 δ₀ := fun k =>
    ⟨mul_pos (by positivity) (hδ1 k).1, by
      have h1 := mul_le_mul_of_nonneg_left (hδ1 k).2 (half_pos hδ₀).le
      simp only [δ]
      linarith⟩
  have hδt : Tendsto δ atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (δ₀ / 2)
  let u : Filter ℕ := hyperfilter ℕ
  have hu : u ≤ atTop := Nat.cofinite_eq_atTop ▸ hyperfilter_le_cofinite
  have hδu : Tendsto δ u (𝓝 0) := hδt.mono_left hu
  choose L hL hLS using fun k => h (δ k) (hδ k)
  choose! g hgG hgn hg using hLS
  have hfT : ProperSpace (T →L[ℝ] F) := FiniteDimensional.proper ℝ _
  have hfF : ProperSpace (F →L[ℝ] F) := FiniteDimensional.proper ℝ _
  -- the limit of the maps `L k`
  obtain ⟨L', hL'⟩ : ∃ L', Tendsto L u (𝓝 L') := by
    refine exists_tendsto_hyperfilter 0 (1 + |C₀| * δ₀) L fun k => ?_
    rw [dist_zero_right]
    refine (L k).opNorm_le_bound (by positivity) fun v => ?_
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    have h1 := (abs_le.1 (hL k v)).2
    have h2 : C₀ * δ k ≤ |C₀| * δ₀ := by
      have h3 := mul_le_mul_of_nonneg_right (le_abs_self C₀) (hδ k).1.le
      have h4 := mul_le_mul_of_nonneg_left (hδ k).2.le (abs_nonneg C₀)
      linarith
    have h3 := mul_le_mul_of_nonneg_right h2 (sq_nonneg ‖v‖)
    have h4 : 0 ≤ |C₀| * δ₀ := by positivity
    nlinarith [mul_nonneg (mul_nonneg h4 h4) (sq_nonneg ‖v‖), mul_nonneg h4 (sq_nonneg ‖v‖)]
  have hLv : ∀ v, Tendsto (fun k => L k v) u (𝓝 (L' v)) := fun v =>
    ((ContinuousLinearMap.apply ℝ F v).continuous.tendsto L').comp hL'
  have hL'n : ∀ v, ‖L' v‖ = ‖v‖ := by
    intro v
    have h1 : Tendsto (fun k => ‖L k v‖ ^ 2 - ‖v‖ ^ 2) u (𝓝 (‖L' v‖ ^ 2 - ‖v‖ ^ 2)) :=
      ((hLv v).norm.pow 2).sub_const _
    have h2 : Tendsto (fun k => C₀ * δ k * ‖v‖ ^ 2) u (𝓝 0) := by
      simpa using (hδu.const_mul C₀).mul_const (‖v‖ ^ 2)
    have h3 := tendsto_nhds_unique h1 (squeeze_zero_norm (fun k => hL k v) h2)
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (sub_eq_zero.1 h3)
  let e' : T ≃ₗᵢ[ℝ] F := LinearIsometry.toLinearIsometryEquiv ⟨L'.toLinearMap, hL'n⟩ hdim
  have he' : ∀ v, e' v = L' v := fun v => rfl
  refine ⟨e'.symm, fun A hA => ?_⟩
  -- the limit of the maps `g k A`
  obtain ⟨g', hg'⟩ : ∃ g', Tendsto (fun k => g k A) u (𝓝 g') := by
    refine exists_tendsto_hyperfilter 0 1 _ fun k => ?_
    rw [dist_zero_right]
    exact (g k A).opNorm_le_bound zero_le_one fun v => by rw [hgn k A hA, one_mul]
  have hgv : ∀ v, Tendsto (fun k => g k A v) u (𝓝 (g' v)) := fun v =>
    ((ContinuousLinearMap.apply ℝ F v).continuous.tendsto g').comp hg'
  have hg'n : ∀ v, ‖g' v‖ = ‖v‖ := fun v =>
    tendsto_nhds_unique (hgv v).norm (by simp only [hgn _ A hA]; exact tendsto_const_nhds)
  have hg'G : g' ∈ G := hG.mem_of_tendsto hg' (Eventually.of_forall fun k => hgG k A hA)
  have h1 : ∀ w v, (inner ℝ (g' w) (L' (A v)) : ℝ) = inner ℝ w (L' v) := by
    intro w v
    have h2 : Tendsto (fun k => (inner ℝ (g k A w) (L k (A v)) : ℝ) - inner ℝ w (L k v)) u
        (𝓝 (inner ℝ (g' w) (L' (A v)) - inner ℝ w (L' v))) :=
      ((hgv w).inner (hLv (A v))).sub (tendsto_const_nhds.inner (hLv v))
    have h3 : Tendsto (fun k => C A * δ k * ‖w‖ * ‖v‖) u (𝓝 0) := by
      simpa using ((hδu.const_mul (C A)).mul_const ‖w‖).mul_const ‖v‖
    exact sub_eq_zero.1 (tendsto_nhds_unique h2 (squeeze_zero_norm (fun k => hg k A hA w v) h3))
  let G' : F ≃ₗᵢ[ℝ] F := LinearIsometry.toLinearIsometryEquiv ⟨g'.toLinearMap, hg'n⟩ rfl
  have hG' : ∀ v, G' v = g' v := fun v => rfl
  refine ⟨g', hg'G, fun w => ?_⟩
  -- `L' ∘ A = g' ∘ L'`
  have h2 : ∀ v, L' (A v) = g' (L' v) := by
    intro v
    refine ext_inner_left ℝ fun z => ?_
    obtain ⟨w, rfl⟩ := G'.surjective z
    rw [hG', h1, ← hG', ← hG', G'.inner_map_map]
  refine e'.injective ?_
  rw [e'.apply_symm_apply, he', h2, ← he', e'.apply_symm_apply]

/-- **Conjugation into a closed set is a compact condition**: if for every finite part of `S` there
is a linear isometry that conjugates it into the closed set `G`, then there is one for `S`. -/
theorem exists_linearIsometryEquiv_of_forall_finset (hdim : finrank ℝ T = finrank ℝ F)
    {S : Set (T →L[ℝ] T)} {G : Set (F →L[ℝ] F)} (hG : IsClosed G)
    (h : ∀ s : Finset (T →L[ℝ] T), ↑s ⊆ S →
      ∃ e : F ≃ₗᵢ[ℝ] T, ∀ A ∈ s, ∃ g ∈ G, ∀ u, A (e u) = e (g u)) :
    ∃ e : F ≃ₗᵢ[ℝ] T, ∀ A ∈ S, ∃ g ∈ G, ∀ u, A (e u) = e (g u) := by
  classical
  have hfT : ProperSpace (F →L[ℝ] T) := FiniteDimensional.proper ℝ _
  -- the compact set of the isometries
  let N : Set (F →L[ℝ] T) := {L | ∀ v, ‖L v‖ = ‖v‖}
  have hev : ∀ v, Continuous fun L : F →L[ℝ] T => L v := fun v =>
    (ContinuousLinearMap.apply ℝ T v).continuous
  have hN : IsCompact N := by
    refine (isCompact_closedBall (0 : F →L[ℝ] T) 1).of_isClosed_subset ?_ fun L hL => ?_
    · have h1 : N = ⋂ v, {L | ‖L v‖ = ‖v‖} := by
        ext L
        simp [N]
      rw [h1]
      exact isClosed_iInter fun v => isClosed_eq (hev v).norm continuous_const
    · rw [mem_closedBall_zero_iff]
      exact L.opNorm_le_bound zero_le_one fun v => by rw [hL v, one_mul]
  -- the closed conditions
  let C : S → Set (F →L[ℝ] T) := fun A =>
    {L | (ContinuousLinearMap.adjoint L).comp (A.1.comp L) ∈ G}
  have hC : ∀ A, IsClosed (C A) := fun A => hG.preimage
    (ContinuousLinearMap.adjoint.continuous.clm_comp (continuous_const.clm_comp continuous_id))
  have hconj : ∀ (e : F ≃ₗᵢ[ℝ] T) (A : T →L[ℝ] T) (u : F), (ContinuousLinearMap.adjoint
      (e.toContinuousLinearEquiv : F →L[ℝ] T)) (A (e u)) = e.symm (A (e u)) := by
    intro e A u
    refine ext_inner_right ℝ fun v => ?_
    rw [ContinuousLinearMap.adjoint_inner_left]
    refine ((e.symm.inner_map_map (A (e u)) (e v)).symm).trans ?_
    rw [e.symm_apply_apply]
  obtain ⟨L, hL, hLC⟩ := hN.inter_iInter_nonempty C hC fun s => by
    obtain ⟨e, he⟩ := h (s.image Subtype.val) (by
      intro A hA
      obtain ⟨B, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hA)
      exact B.2)
    refine ⟨(e.toContinuousLinearEquiv : F →L[ℝ] T), fun v => e.norm_map v,
      mem_iInter₂.2 fun A hA => ?_⟩
    obtain ⟨g, hg, hge⟩ := he A.1 (Finset.mem_image_of_mem _ hA)
    have h1 : (ContinuousLinearMap.adjoint (e.toContinuousLinearEquiv : F →L[ℝ] T)).comp
        (A.1.comp (e.toContinuousLinearEquiv : F →L[ℝ] T)) = g := by
      refine ContinuousLinearMap.ext fun u => (hconj e A.1 u).trans ?_
      rw [hge, e.symm_apply_apply]
    change _ ∈ G
    rwa [h1]
  let e : F ≃ₗᵢ[ℝ] T := LinearIsometry.toLinearIsometryEquiv ⟨L.toLinearMap, hL⟩ hdim.symm
  refine ⟨e, fun A hA => ⟨_, mem_iInter.1 hLC ⟨A, hA⟩, fun u => ?_⟩⟩
  have h1 := hconj e A u
  have h2 : (e.toContinuousLinearEquiv : F →L[ℝ] T) = L := ContinuousLinearMap.ext fun u => rfl
  rw [h2] at h1
  refine (e.apply_symm_apply (A (e u))).symm.trans (congrArg e ?_)
  exact h1.symm
