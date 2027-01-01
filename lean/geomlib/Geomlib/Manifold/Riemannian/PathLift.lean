/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Manifold.Riemannian.Geodesic
import Geomlib.Manifold.Riemannian.MetricInChart
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Homotopy.Lifting

/-!
# Lifts of curves through a map without critical points

A smooth map `e : V → M` from a Euclidean space of the same dimension, for example an exponential
map, that has no critical point in the ball of radius `R` and satisfies the lemma of Gauss there.
A curve of `M` of length `L` that begins at `e w₀` has a lift that begins at `w₀`, if
`‖w₀‖ + L < R`.

## Main definitions

* `IsGaussMap n e R`: no critical points in the ball of radius `R`, and the lemma of Gauss.

## Main statements

* `velocity_comp`: the velocity of the image of a curve.
* `IsGaussMap.exists_openPartialHomeomorph`: the inverse function theorem.
* `IsGaussMap.norm_le_of_lift`: a lift does not run faster from the origin than the curve.
* `IsGaussMap.exists_lift`: the existence of the lift.
* `IsGaussMap.lift_unique`: the uniqueness of the lift.
* `IsGaussMap.exists_ne_zero_of_eq`: two points over one point give a loop that is not trivial.
-/

open Set Filter Module Bundle Metric
open scoped Manifold Topology ContDiff

noncomputable section

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [RiemannianBundle fun x : M => TangentSpace (𝓡 n) x]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

omit [IsManifold (𝓡 n) ∞ M] [RiemannianBundle fun x : M => TangentSpace (𝓡 n) x] in
/-- The velocity of the image of a curve of a vector space. -/
theorem velocity_comp {e : V → M} {f : ℝ → V} {f' : V} {t : ℝ}
    (he : MDifferentiableAt 𝓘(ℝ, V) (𝓡 n) e (f t)) (hf : HasDerivAt f f' t) :
    velocity (𝓡 n) (fun t => e (f t)) t = mfderiv 𝓘(ℝ, V) (𝓡 n) e (f t) f' := by
  have h1 := mfderiv_comp (I := 𝓘(ℝ, ℝ)) t he hf.differentiableAt.mdifferentiableAt
  have h2 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, V) f t (1 : ℝ) = f' := by
    rw [mfderiv_eq_fderiv]
    exact (fderiv_apply_one_eq_deriv (𝕜 := ℝ)).trans hf.deriv
  exact (congrArg (fun L : ℝ →L[ℝ] TangentSpace (𝓡 n) (e (f t)) => L 1) h1).trans
    (congrArg (fun u : V => mfderiv 𝓘(ℝ, V) (𝓡 n) e (f t) u) h2)

/-- **No critical points in the ball of radius `R`, and the lemma of Gauss**: the derivative at `w`
does not shorten the part of a vector in the direction of `w`. -/
structure IsGaussMap (n : ℕ) {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [RiemannianBundle fun x : M => TangentSpace (𝓡 n) x] {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (e : V → M) (R : ℝ) : Prop where
  contMDiff : ContMDiff 𝓘(ℝ, V) (𝓡 n) ∞ e
  injective : ∀ w : V, ‖w‖ < R → Function.Injective (mfderiv 𝓘(ℝ, V) (𝓡 n) e w)
  inner_le : ∀ w : V, ‖w‖ < R → ∀ u : V, inner ℝ w u ≤ ‖w‖ * ‖mfderiv 𝓘(ℝ, V) (𝓡 n) e w u‖
  finrank_eq : finrank ℝ V = n

namespace IsGaussMap

variable {e : V → M} {R : ℝ}

/-- **The inverse function theorem.** -/
theorem exists_openPartialHomeomorph [FiniteDimensional ℝ V] (h : IsGaussMap n e R) {w : V}
    (hw : ‖w‖ < R) : ∃ Φ : OpenPartialHomeomorph V M, w ∈ Φ.source ∧ EqOn e Φ Φ.source ∧
      MDifferentiableAt (𝓡 n) 𝓘(ℝ, V) Φ.symm (e w) := by
  have hx := mem_interiorChartAt_source (I := 𝓡 n) (e w)
  have hc := isSmoothChart_interiorChartAt (I := 𝓡 n) (e w)
  set c := interiorChartAt (𝓡 n) (e w)
  have h1 : ContDiffAt ℝ ∞ (c ∘ e) w :=
    ((hc.contMDiffOn.contMDiffAt (c.open_source.mem_nhds hx)).comp w (h.contMDiff w)).contDiffAt
  have h2 : HasFDerivAt (c ∘ e) (fderiv ℝ (c ∘ e) w) w :=
    (h1.differentiableAt (by simp)).hasFDerivAt
  have key : ∀ u : V, fderiv ℝ (c ∘ e) w u =
      hc.mfderivEquiv hx (mfderiv 𝓘(ℝ, V) (𝓡 n) e w u) := fun u => by
    have h3 := mfderiv_comp w (hc.mdifferentiableAt hx)
      (h.contMDiff.mdifferentiableAt (x := w) (by simp))
    rw [mfderiv_eq_fderiv] at h3
    exact congrArg (fun L : V →L[ℝ] EuclideanSpace ℝ (Fin n) => L u) h3
  have hi : Function.Injective (fderiv ℝ (c ∘ e) w).toLinearMap := fun u v huv => by
    refine h.injective w hw ((hc.mfderivEquiv hx).injective ?_)
    rw [← key, ← key]
    exact huv
  let L : V ≃L[ℝ] EuclideanSpace ℝ (Fin n) := (LinearMap.linearEquivOfInjective
    (fderiv ℝ (c ∘ e) w).toLinearMap hi (by simp [h.finrank_eq])).toContinuousLinearEquiv
  have hL : (L : V →L[ℝ] EuclideanSpace ℝ (Fin n)) = fderiv ℝ (c ∘ e) w := by
    ext1 u
    rfl
  rw [← hL] at h2
  set Ψ := h1.toOpenPartialHomeomorph _ h2 (by simp)
  have hΨw : w ∈ Ψ.source := h1.mem_toOpenPartialHomeomorph_source h2 (by simp)
  have ho : IsOpen (e ⁻¹' c.source) := c.open_source.preimage h.contMDiff.continuous
  refine ⟨(Ψ.trans c.symm).restrOpen _ ho, ⟨⟨hΨw, ?_⟩, hx⟩, fun u hu => ?_, ?_⟩
  · exact (c.map_source hx : c (e w) ∈ c.target)
  · exact (c.left_inv hu.2).symm
  · have h4 : ContDiffAt ℝ ∞ Ψ.symm (c (e w)) := h1.to_localInverse h2 (by simp)
    exact (h4.differentiableAt (by simp)).mdifferentiableAt.comp (e w) (hc.mdifferentiableAt hx)

omit [IsManifold (𝓡 n) ∞ M] in
/-- The norm of a vector of the model space in the tangent spaces at two equal points. -/
private theorem norm_eq_of_eq {x y : M} (hxy : x = y) {u : TangentSpace (𝓡 n) x}
    {v : TangentSpace (𝓡 n) y}
    (h : (show EuclideanSpace ℝ (Fin n) from u) = (show EuclideanSpace ℝ (Fin n) from v)) :
    ‖u‖ = ‖v‖ := by
  subst hxy
  exact congrArg (fun z : TangentSpace (𝓡 n) x => ‖z‖) h

/-- A lift has a derivative from the right, and the derivative of `e` maps it to the velocity of the
curve. -/
theorem exists_hasDerivWithinAt [FiniteDimensional ℝ V] (h : IsGaussMap n e R) {c : ℝ → M}
    {β : ℝ → V} {s T : ℝ} (hs : s < T) (hβ : ContinuousOn β (Icc s T))
    (hc : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 n) c s) (hR : ‖β s‖ < R)
    (heq : ∀ t ∈ Icc s T, e (β t) = c t) : ∃ b : V, HasDerivWithinAt β b (Ici s) s ∧
      ‖mfderiv 𝓘(ℝ, V) (𝓡 n) e (β s) b‖ = ‖velocity (𝓡 n) c s‖ := by
  obtain ⟨Φ, h1, h2, h3⟩ := h.exists_openPartialHomeomorph hR
  have hsT := left_mem_Icc.2 hs.le
  have hN : Icc s T ∈ 𝓝[≥] s := Icc_mem_nhdsGE hs
  have hb : ContinuousWithinAt β (Ici s) s := (hβ s hsT).mono_of_mem_nhdsWithin hN
  have hg1 : (Φ.symm ∘ c) s = β s := by
    rw [Function.comp_apply, ← heq s hsT, h2 h1, Φ.left_inv h1]
  rw [heq s hsT] at h3
  have hg : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, V) (Φ.symm ∘ c) s := h3.comp s hc
  have hg2 : HasDerivAt (Φ.symm ∘ c) (deriv (Φ.symm ∘ c) s) s :=
    hg.differentiableAt.hasDerivAt
  refine ⟨deriv (Φ.symm ∘ c) s, hg2.hasDerivWithinAt.congr_of_eventuallyEq ?_ hg1.symm, ?_⟩
  · filter_upwards [hb (Φ.open_source.mem_nhds h1), hN] with t ht ht'
    rw [Function.comp_apply, ← heq t ht', h2 ht, Φ.left_inv ht]
  · have h4 : e ∘ (Φ.symm ∘ c) =ᶠ[𝓝 s] c := by
      have h5 : c s ∈ Φ.target := by
        rw [← heq s hsT, h2 h1]
        exact Φ.map_source h1
      filter_upwards [hc.continuousAt (Φ.open_target.mem_nhds h5)] with t ht
      rw [Function.comp_apply, Function.comp_apply, h2 (Φ.map_target ht), Φ.right_inv ht]
    have h5 := mfderiv_comp s (h.contMDiff.mdifferentiableAt (x := (Φ.symm ∘ c) s) (by simp)) hg
    rw [h4.mfderiv_eq] at h5
    refine norm_eq_of_eq (heq s hsT) ?_
    have h6 : (show EuclideanSpace ℝ (Fin n) from velocity (𝓡 n) c s) =
        (show EuclideanSpace ℝ (Fin n) from mfderiv 𝓘(ℝ, V) (𝓡 n) e ((Φ.symm ∘ c) s)
          (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, V) (Φ.symm ∘ c) s (1 : ℝ))) :=
      congrArg (fun L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin n) => L 1) h5
    have h7 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, V) (Φ.symm ∘ c) s (1 : ℝ) = deriv (Φ.symm ∘ c) s := by
      rw [mfderiv_eq_fderiv]
      exact fderiv_apply_one_eq_deriv (𝕜 := ℝ)
    rw [h7] at h6
    refine Eq.trans ?_ h6.symm
    exact congrArg (fun w : V => (show EuclideanSpace ℝ (Fin n) from
      mfderiv 𝓘(ℝ, V) (𝓡 n) e w (deriv (Φ.symm ∘ c) s))) hg1.symm

/-- **A lift does not run faster from the origin than the curve.** -/
theorem norm_le_of_lift [FiniteDimensional ℝ V] (h : IsGaussMap n e R) {c : ℝ → M}
    (hc : MDifferentiable 𝓘(ℝ, ℝ) (𝓡 n) c) {β : ℝ → V} {T L : ℝ}
    (hL : ∀ t ∈ Icc 0 T, ‖velocity (𝓡 n) c t‖ ≤ L) (hβ : ContinuousOn β (Icc 0 T))
    (hR : ∀ t ∈ Icc 0 T, ‖β t‖ < R) (heq : ∀ t ∈ Icc 0 T, e (β t) = c t) :
    ∀ t ∈ Icc 0 T, ‖β t‖ ≤ ‖β 0‖ + L * t := by
  intro t₀ ht₀
  have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL t₀ ht₀)
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set δ := ε / (1 + t₀) with hδ
  have ht1 : 0 < 1 + t₀ := by linarith [ht₀.1]
  have hδ0 : 0 < δ := div_pos hε ht1
  -- the derivative of `‖β‖²`
  have hd : ∀ s ∈ Ico 0 T, ∃ b' : ℝ, HasDerivWithinAt (fun t => ‖β t‖ ^ 2) b' (Ici s) s ∧
      b' ≤ 2 * (‖β s‖ * L) := by
    intro s hs
    have hsub : Icc s T ⊆ Icc 0 T := Icc_subset_Icc_left hs.1
    have hsT := hsub (left_mem_Icc.2 hs.2.le)
    obtain ⟨b, h1, h2⟩ := h.exists_hasDerivWithinAt hs.2 (hβ.mono hsub) (hc s) (hR s hsT)
      fun t ht => heq t (hsub ht)
    refine ⟨2 * inner ℝ (β s) b, h1.norm_sq, ?_⟩
    have h3 := h.inner_le (β s) (hR s hsT) b
    rw [h2] at h3
    exact mul_le_mul_of_nonneg_left (h3.trans (mul_le_mul_of_nonneg_left (hL s hsT)
      (norm_nonneg _))) zero_le_two
  choose! b' hb1 hb2 using hd
  have hB : ∀ s : ℝ, HasDerivAt (fun t => (‖β 0‖ + L * t + δ * (1 + t)) ^ 2)
      (2 * (‖β 0‖ + L * s + δ * (1 + s)) * (L + δ)) s := fun s => by
    have h1 : HasDerivAt (fun t : ℝ => ‖β 0‖ + L * t + δ * (1 + t)) (L + δ) s := by
      simpa using (((hasDerivAt_id s).const_mul L).const_add ‖β 0‖).fun_add
        (((hasDerivAt_id s).const_add 1).const_mul δ)
    simpa using h1.fun_pow 2
  have hpos : ∀ s, 0 ≤ s → 0 < ‖β 0‖ + L * s + δ * (1 + s) := fun s hs => by positivity
  have key := image_le_of_deriv_right_lt_deriv_boundary' (f := fun t => ‖β t‖ ^ 2)
    (hβ.norm.pow 2) hb1 (B := fun t => (‖β 0‖ + L * t + δ * (1 + t)) ^ 2)
    (pow_le_pow_left₀ (norm_nonneg _) (by linarith) 2)
    (fun s _ => (hB s).continuousAt.continuousWithinAt)
    (fun s _ => (hB s).hasDerivWithinAt) (fun s hs hs' => ?_) ht₀
  · have h1 := hpos t₀ ht₀.1
    have h2 := (pow_le_pow_iff_left₀ (norm_nonneg _) h1.le two_ne_zero).1 key
    have h3 : δ * (1 + t₀) = ε := div_mul_cancel₀ _ ht1.ne'
    rwa [h3] at h2
  · have h1 := hpos s hs.1
    have h2 : ‖β s‖ = ‖β 0‖ + L * s + δ * (1 + s) :=
      (pow_left_inj₀ (norm_nonneg _) h1.le two_ne_zero).1 hs'
    refine (hb2 s hs).trans_lt ?_
    rw [h2, mul_assoc]
    gcongr
    linarith

/-- **The existence of the lift** of a curve whose length is not too large. -/
theorem exists_lift [FiniteDimensional ℝ V] [T2Space M] (h : IsGaussMap n e R) {c : ℝ → M}
    (hc : MDifferentiable 𝓘(ℝ, ℝ) (𝓡 n) c) {L : ℝ}
    (hL : ∀ t ∈ Icc (0 : ℝ) 1, ‖velocity (𝓡 n) c t‖ ≤ L) {w₀ : V} (h0 : e w₀ = c 0)
    (hR : ‖w₀‖ + L < R) : ∃ β : ℝ → V, ContinuousOn β (Icc 0 1) ∧ β 0 = w₀ ∧
      ∀ t ∈ Icc (0 : ℝ) 1, e (β t) = c t ∧ ‖β t‖ ≤ ‖w₀‖ + L * t := by
  have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL 0 (by simp))
  let S : Set ℝ := {T | T ∈ Icc (0 : ℝ) 1 ∧ ∃ β : ℝ → V, ContinuousOn β (Icc 0 T) ∧ β 0 = w₀ ∧
    (∀ t ∈ Icc 0 T, ‖β t‖ < R) ∧ ∀ t ∈ Icc 0 T, e (β t) = c t}
  have hS0 : (0 : ℝ) ∈ S := by
    refine ⟨by simp, fun _ => w₀, continuousOn_const, rfl, fun t _ => by linarith, fun t ht => ?_⟩
    rw [le_antisymm ht.2 ht.1, h0]
  have hSb : BddAbove S := ⟨1, fun T hT => hT.1.2⟩
  -- the end points of the lifts have a point of accumulation
  obtain ⟨u, -, hu, huS⟩ := exists_seq_tendsto_sSup ⟨0, hS0⟩ hSb
  choose hu1 β hβ hβ0 hβR hβe using huS
  have hx : ∀ k, β k (u k) ∈ closedBall (0 : V) (‖w₀‖ + L) := fun k => by
    have h1 := h.norm_le_of_lift hc (fun t ht => hL t ⟨ht.1, ht.2.trans (hu1 k).2⟩) (hβ k) (hβR k)
      (hβe k) (u k) (right_mem_Icc.2 (hu1 k).1)
    rw [hβ0] at h1
    rw [mem_closedBall_zero_iff]
    exact h1.trans (by nlinarith [(hu1 k).2])
  obtain ⟨a, ha, φ, hφ, hlim⟩ := (isCompact_closedBall (0 : V) (‖w₀‖ + L)).tendsto_subseq hx
  have hul : Tendsto (u ∘ φ) atTop (𝓝 (sSup S)) := hu.comp hφ.tendsto_atTop
  have haR : ‖a‖ < R := (mem_closedBall_zero_iff.1 ha).trans_lt hR
  have hea : e a = c (sSup S) := by
    refine tendsto_nhds_unique ((h.contMDiff.continuous.tendsto a).comp hlim)
      (((hc.continuous.tendsto (sSup S)).comp hul).congr fun k => ?_)
    exact (hβe (φ k) _ (right_mem_Icc.2 (hu1 _).1)).symm
  -- the local inverse at this point
  obtain ⟨Φ, h1, h2, -⟩ := h.exists_openPartialHomeomorph haR
  have hN : c ⁻¹' (Φ.target ∩ Φ.symm ⁻¹' ball 0 R) ∈ 𝓝 (sSup S) := by
    refine hc.continuous.continuousAt.preimage_mem_nhds
      ((Φ.isOpen_inter_preimage_symm isOpen_ball).mem_nhds ?_)
    rw [← hea, h2 h1]
    refine ⟨Φ.map_source h1, ?_⟩
    rw [mem_preimage, Φ.left_inv h1, mem_ball_zero_iff]
    exact haR
  obtain ⟨ε, hε, hεN⟩ := Metric.mem_nhds_iff.1 hN
  obtain ⟨k, hk1, hk2' : β (φ k) (u (φ k)) ∈ Φ.source⟩ :=
    ((hul.eventually (lt_mem_nhds (sub_lt_self _ hε))).and
      (hlim.eventually (Φ.open_source.mem_nhds h1))).exists
  set T₁ := u (φ k) with hT₁
  have hkS : T₁ ≤ sSup S := le_csSup hSb ⟨hu1 _, β _, hβ _, hβ0 _, hβR _, hβe _⟩
  have hT1 := hu1 (φ k)
  set T₂ := min 1 (sSup S + ε / 2) with hT₂
  have hT12 : T₁ ≤ T₂ := le_min hT1.2 (by linarith)
  have hin : ∀ t ∈ Icc T₁ T₂, c t ∈ Φ.target ∧ ‖Φ.symm (c t)‖ < R := fun t ht => by
    have h3 : t ∈ ball (sSup S) ε := by
      rw [Real.ball_eq_Ioo]
      exact ⟨hk1.trans_le ht.1, (ht.2.trans (min_le_right _ _)).trans_lt (by linarith)⟩
    have h4 := hεN h3
    exact ⟨h4.1, mem_ball_zero_iff.1 h4.2⟩
  have hglue : Φ.symm (c T₁) = β (φ k) T₁ := by
    rw [← hβe (φ k) T₁ (right_mem_Icc.2 hT1.1), h2 hk2']
    exact Φ.left_inv hk2'
  -- the longer lift
  let γ : ℝ → V := fun t => if t ≤ T₁ then β (φ k) t else Φ.symm (c t)
  have hγ1 : EqOn γ (β (φ k)) (Icc 0 T₁) := fun t ht => ite_eq_left ht.2
  have hγ2 : EqOn γ (Φ.symm ∘ c) (Icc T₁ T₂) := fun t ht => by
    rcases ht.1.eq_or_lt with rfl | h3
    · exact (ite_eq_left le_rfl).trans hglue.symm
    · exact ite_eq_right h3.not_ge
  have hU : Icc 0 T₁ ∪ Icc T₁ T₂ = Icc 0 T₂ := Icc_union_Icc_eq_Icc hT1.1 hT12
  have hγS : T₂ ∈ S := by
    refine ⟨⟨hT1.1.trans hT12, min_le_left _ _⟩, γ, ?_, ?_, ?_, ?_⟩
    · rw [← hU]
      refine ContinuousOn.union_of_isClosed ((hβ _).congr hγ1) (ContinuousOn.congr ?_ hγ2)
        isClosed_Icc isClosed_Icc
      exact Φ.continuousOn_symm.comp hc.continuous.continuousOn fun t ht => (hin t ht).1
    · rw [hγ1 (left_mem_Icc.2 hT1.1), hβ0]
    · rw [← hU]
      rintro t (ht | ht)
      · rw [hγ1 ht]
        exact hβR _ t ht
      · rw [hγ2 ht]
        exact (hin t ht).2
    · rw [← hU]
      rintro t (ht | ht)
      · rw [hγ1 ht]
        exact hβe _ t ht
      · rw [hγ2 ht, Function.comp_apply, h2 (Φ.map_target (hin t ht).1),
          Φ.right_inv (hin t ht).1]
  have hT2 : T₂ = 1 := by
    have h3 := le_csSup hSb hγS
    rcases min_choice 1 (sSup S + ε / 2) with h4 | h4
    · exact h4
    · rw [hT₂, h4] at h3
      linarith
  obtain ⟨-, γ, h3, h4, h5, h6⟩ := hγS
  rw [hT2] at h3 h5 h6
  refine ⟨γ, h3, h4, fun t ht => ⟨h6 t ht, ?_⟩⟩
  rw [← h4]
  exact h.norm_le_of_lift hc hL h3 h5 h6 t ht

/-- `e` is a local homeomorphism of the ball of radius `R`. -/
theorem isLocalHomeomorph [FiniteDimensional ℝ V] (h : IsGaussMap n e R) :
    IsLocalHomeomorph fun w : ball (0 : V) R => e w := by
  have h1 : IsLocalHomeomorphOn e (ball 0 R) := IsLocalHomeomorphOn.mk _ _ fun w hw => by
    obtain ⟨Φ, h1, h2, -⟩ := h.exists_openPartialHomeomorph (mem_ball_zero_iff.1 hw)
    exact ⟨Φ, h1, h2⟩
  exact isLocalHomeomorph_iff_isLocalHomeomorphOn_univ.2 (h1.comp
    (isOpen_ball.isOpenEmbedding_subtypeVal.isLocalHomeomorph.isLocalHomeomorphOn)
    fun w _ => w.2)

/-- **The uniqueness of the lift.** -/
theorem lift_unique [FiniteDimensional ℝ V] {A : Type*} [TopologicalSpace A] [PreconnectedSpace A]
    (h : IsGaussMap n e R) {g₁ g₂ : A → ball (0 : V) R} (h1 : Continuous g₁) (h2 : Continuous g₂)
    (heq : ∀ a, e (g₁ a) = e (g₂ a)) (a : A) (ha : g₁ a = g₂ a) : g₁ = g₂ :=
  (T2Space.isSeparatedMap _).eq_of_comp_eq h.isLocalHomeomorph.isLocallyInjective h1 h2
    (funext heq) a ha

/-- **Two points over one point give a loop that is not trivial.** Let `e₁ w₁ = e₁ w₂`, `w₁ ≠ w₂`.
The lift of the image of the segment from `w₁` to `w₂` through a second map `e₂`, for which the rays
have constant speed, does not end at the origin. -/
theorem exists_ne_zero_of_eq [FiniteDimensional ℝ V] [T2Space M] {V' : Type*}
    [NormedAddCommGroup V'] [InnerProductSpace ℝ V'] [FiniteDimensional ℝ V'] (h : IsGaussMap n e R)
    {e' : V' → M} (h' : IsGaussMap n e' R)
    (hray : ∀ (v : V') (s : ℝ), ‖velocity (𝓡 n) (fun s : ℝ => e' (s • v)) s‖ = ‖v‖)
    {w₁ w₂ : V} (hne : w₁ ≠ w₂) (heq : e w₁ = e w₂) (h0 : e' 0 = e w₁) {b L : ℝ} (hb1 : ‖w₁‖ ≤ b)
    (hb2 : ‖w₂‖ ≤ b) (hL : ∀ t ∈ Icc (0 : ℝ) 1,
      ‖velocity (𝓡 n) (fun t : ℝ => e (w₁ + t • (w₂ - w₁))) t‖ ≤ L) (hbL : b + L < R) :
    ∃ z : V', z ≠ 0 ∧ e' z = e w₁ ∧ ‖z‖ ≤ L := by
  have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL 0 (by simp))
  have hb0 : 0 ≤ b := (norm_nonneg _).trans hb1
  have hR0 : 0 < R := by linarith
  -- the lift of the image of the segment through `e'`
  have hc : MDifferentiable 𝓘(ℝ, ℝ) (𝓡 n) fun t : ℝ => e (w₁ + t • (w₂ - w₁)) := fun t =>
    (h.contMDiff.mdifferentiableAt (by simp)).comp t
      (by fun_prop : DifferentiableAt ℝ (fun t : ℝ => w₁ + t • (w₂ - w₁)) t).mdifferentiableAt
  obtain ⟨β, hβ, hβ0, hβe⟩ := h'.exists_lift hc hL (w₀ := 0) (by simp [h0])
    (by rw [norm_zero]; linarith)
  have hβn : ∀ t ∈ Icc (0 : ℝ) 1, ‖β t‖ ≤ L := fun t ht => by
    have h1 := (hβe t ht).2
    rw [norm_zero, zero_add] at h1
    exact h1.trans (mul_le_of_le_one_right hL0 ht.2)
  -- the lifts of the rays through `e`
  have hr : ∀ v : V', ‖v‖ ≤ L → ∃ g : unitInterval → ball (0 : V) R, Continuous g ∧
      ((g 0 : ball (0 : V) R) : V) = w₁ ∧ ∀ s, e (g s) = e' ((s : ℝ) • v) := fun v hv => by
    have hcv : MDifferentiable 𝓘(ℝ, ℝ) (𝓡 n) fun s : ℝ => e' (s • v) := fun s =>
      (h'.contMDiff.mdifferentiableAt (by simp)).comp s
        (by fun_prop : DifferentiableAt ℝ (fun s : ℝ => s • v) s).mdifferentiableAt
    obtain ⟨g, h1, h2, h3⟩ := h.exists_lift hcv (fun s _ => (hray v s).le) (w₀ := w₁)
      (by simp [h0]) (by linarith)
    have h4 : ∀ s : unitInterval, g s ∈ ball (0 : V) R := fun s => by
      rw [mem_ball_zero_iff]
      have h5 := (h3 s s.2).2
      have h6 : ‖v‖ * s ≤ L := (mul_le_of_le_one_right (norm_nonneg _) s.2.2).trans hv
      linarith
    exact ⟨fun s => ⟨g s, h4 s⟩, (continuousOn_iff_continuous_domRestrict.1 h1).subtype_mk _, h2,
      fun s => (h3 s s.2).1⟩
  have hw1 : w₁ ∈ ball (0 : V) R := by
    rw [mem_ball_zero_iff]
    linarith
  have : Nonempty (unitInterval → ball (0 : V) R) := ⟨fun _ => ⟨w₁, hw1⟩⟩
  choose! g hg hg0 hge using hr
  let G : unitInterval × unitInterval → ball (0 : V) R := fun z => g (β z.2) z.1
  have hβc : Continuous fun t : unitInterval => β t := continuousOn_iff_continuous_domRestrict.1 hβ
  have hG : Continuous G := by
    refine h.isLocalHomeomorph.continuous_lift (T2Space.isSeparatedMap _)
      ⟨fun z : unitInterval × unitInterval => e' ((z.1 : ℝ) • β z.2),
        h'.contMDiff.continuous.comp ((continuous_subtypeVal.comp continuous_fst).smul
          (hβc.comp continuous_snd))⟩ (funext fun z => hge _ (hβn _ z.2.2) z.1)
      ?_ fun t => hg _ (hβn _ t.2)
    refine (continuous_const (y := (⟨w₁, hw1⟩ : ball (0 : V) R))).congr fun t => ?_
    exact Subtype.ext (hg0 _ (hβn _ t.2)).symm
  -- the ray in the direction `0`
  have hconst : ∀ s, g 0 s = ⟨w₁, hw1⟩ := by
    have h1 := h.lift_unique (hg 0 (by rwa [norm_zero])) (continuous_const (y := ⟨w₁, hw1⟩))
      (fun s => by rw [hge 0 (by rwa [norm_zero]), smul_zero, h0]) 0
      (Subtype.ext (hg0 0 (by rwa [norm_zero])))
    exact fun s => congrFun h1 s
  -- the end points of the rays are the points of the segment
  have hseg : ∀ t : unitInterval, w₁ + (t : ℝ) • (w₂ - w₁) ∈ ball (0 : V) R := fun t => by
    have h1 : w₁ + (t : ℝ) • (w₂ - w₁) ∈ closedBall (0 : V) b :=
      (convex_closedBall (0 : V) b).add_smul_sub_mem (mem_closedBall_zero_iff.2 hb1)
        (mem_closedBall_zero_iff.2 hb2) t.2
    rw [mem_closedBall_zero_iff] at h1
    rw [mem_ball_zero_iff]
    linarith
  have key := h.lift_unique (g₁ := fun t => G (1, t)) (g₂ := fun t => ⟨_, hseg t⟩)
    (hG.comp (by fun_prop)) (by fun_prop) (fun t => by
      rw [show G (1, t) = g (β t) 1 from rfl, hge _ (hβn _ t.2), Set.Icc.coe_one, one_smul]
      exact (hβe t t.2).1) 0 (Subtype.ext (by
        have h1 : β ((0 : unitInterval) : ℝ) = 0 := hβ0
        change ((g (β ((0 : unitInterval) : ℝ)) 1 : ball (0 : V) R) : V) = _
        rw [h1, hconst]
        simp))
  refine ⟨β 1, fun hz => hne ?_, ?_, hβn 1 (by simp)⟩
  · have h1 := congrArg Subtype.val (congrFun key 1)
    have h2 : β ((1 : unitInterval) : ℝ) = 0 := hz
    change ((g (β ((1 : unitInterval) : ℝ)) 1 : ball (0 : V) R) : V) = _ at h1
    rw [h2, hconst] at h1
    simpa using h1
  · rw [(hβe 1 (by simp)).1]
    simp [heq]

end IsGaussMap

end
