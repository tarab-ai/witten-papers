/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Manifold.Riemannian.Product

/-!
# The distance of a product of Riemannian manifolds

## Main statements

* `exists_contDiff_inverse_integral`: the inverse function of the integral of a positive function.
* `exists_path_norm_mfderiv_le`: points at the Riemannian distance `< C` are joined by a `C¹` path
  on `[0, 1]` whose speed is at most `C` at every time.
* `IsProdMetric.riemannianEDist_eq`: the distance of the product metric is `√(d₁² + d₂²)`.
-/

open Set Filter MeasureTheory Module Bundle Manifold
open scoped Manifold Topology ENNReal NNReal ContDiff

/-- The inverse function `σ` of `s ↦ ∫₀ˢ v`, for a continuous function `v ≥ δ > 0`. -/
theorem exists_contDiff_inverse_integral {v : ℝ → ℝ} (hv : Continuous v) {δ : ℝ} (hδ : 0 < δ)
    (h : ∀ t, δ ≤ v t) : ∃ σ : ℝ → ℝ, ContDiff ℝ 1 σ ∧ σ 0 = 0 ∧ σ (∫ t in (0 : ℝ)..1, v t) = 1 ∧
      ∀ s, HasDerivAt σ (v (σ s))⁻¹ s := by
  set F : ℝ → ℝ := fun s => ∫ t in (0 : ℝ)..s, v t
  have hpos : ∀ t, 0 < v t := fun t => hδ.trans_le (h t)
  have hF : ∀ s, HasStrictDerivAt F (v s) s := fun s => hv.integral_hasStrictDerivAt 0 s
  have hF0 : F 0 = 0 := intervalIntegral.integral_same
  have hmono : StrictMono F := strictMono_of_hasDerivAt_pos (fun s => (hF s).hasDerivAt) hpos
  have hcont : Continuous F :=
    continuous_iff_continuousAt.2 fun s => (hF s).hasDerivAt.continuousAt
  have hsub : Monotone fun s => F s - δ * s := by
    refine monotone_of_hasDerivAt_nonneg (f' := fun s => v s - δ) (fun s => ?_)
      fun s => sub_nonneg.2 (h s)
    have h1 := (hF s).hasDerivAt.sub ((hasDerivAt_id s).const_mul δ)
    rw [mul_one] at h1
    exact h1
  have hsurj : Function.Surjective F := by
    refine hcont.surjective ?_ ?_
    · refine tendsto_atTop_mono' atTop ?_ (tendsto_id.const_mul_atTop hδ)
      filter_upwards [eventually_ge_atTop 0] with s hs
      have h1 := hsub hs
      simp only [hF0, mul_zero, sub_zero] at h1
      simpa using h1
    · refine tendsto_atBot_mono' atBot ?_ (tendsto_id.const_mul_atBot hδ)
      filter_upwards [eventually_le_atBot 0] with s hs
      have h1 := hsub hs
      simp only [hF0, mul_zero, sub_zero] at h1
      simpa using h1
  set σ : ℝ → ℝ := Function.invFun F
  have h1 : ∀ s, F (σ s) = s := Function.rightInverse_invFun hsurj
  have h2 : ∀ s, σ (F s) = s := Function.leftInverse_invFun hmono.injective
  have h3 : Continuous σ := Monotone.continuous_of_surjective
    (fun s t hst => hmono.le_iff_le.1 (by rwa [h1, h1])) fun s => ⟨F s, h2 s⟩
  have h4 : ∀ s, HasDerivAt σ (v (σ s))⁻¹ s := fun s =>
    ((hF _).of_local_left_inverse h3.continuousAt (hpos _).ne' (.of_forall h1)).hasDerivAt
  refine ⟨σ, contDiff_one_iff_deriv.2 ⟨fun s => (h4 s).differentiableAt, ?_⟩, ?_, h2 1, h4⟩
  · rw [funext fun s => (h4 s).deriv]
    exact (hv.comp h3).inv₀ fun s => (hpos _).ne'
  · simpa only [hF0] using h2 0

section speed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]

/-- The speed of a `C¹` path is continuous. -/
theorem ContMDiff.continuous_norm_mfderiv {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ, ℝ) I 1 γ) :
    Continuous fun t => ‖mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ)‖ := by
  have h1 : Continuous fun t : ℝ => (⟨γ t, mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ)⟩ : TangentBundle I M) :=
    (hγ.continuous_tangentMap le_rfl).comp (g := tangentMap 𝓘(ℝ, ℝ) I γ)
      (f := fun t : ℝ => (⟨t, (1 : ℝ)⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ))
        (contMDiff_vectorSpace_iff_contDiff.2 (contDiff_const (n := 0))).continuous
  have h2 := h1.inner_bundle h1
  simp only [real_inner_self_eq_norm_sq] at h2
  have h3 := h2.sqrt
  simpa using h3

/-- The length of a `C¹` path is the integral of its speed. -/
theorem ContMDiff.pathELength_eq_ofReal {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ, ℝ) I 1 γ) :
    pathELength I γ 0 1 =
      ENNReal.ofReal (∫ t in (0 : ℝ)..1, ‖mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ)‖) := by
  rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc,
    ofReal_integral_eq_lintegral_ofReal hγ.continuous_norm_mfderiv.integrableOn_Icc
      (.of_forall fun t => norm_nonneg _)]
  exact lintegral_congr fun t => (ofReal_norm _).symm

/-- **A path with bounded speed.** Two points at the Riemannian distance `< C` are joined by a `C¹`
path on `[0, 1]`, whose speed is at most `C` at every time. -/
theorem exists_path_norm_mfderiv_le {x y : M} {C : ℝ}
    (h : riemannianEDist I x y < ENNReal.ofReal C) :
    ∃ γ : ℝ → M, γ 0 = x ∧ γ 1 = y ∧ ContMDiff 𝓘(ℝ, ℝ) I 1 γ ∧
      ∀ t, ‖mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ)‖ ≤ C := by
  obtain ⟨γ, h0, h1, hγ, hL, -⟩ := exists_lt_locally_constant_of_riemannianEDist_lt h zero_lt_one
  have hc := hγ.continuous_norm_mfderiv
  set f : ℝ → ℝ := fun t => ‖mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ)‖
  have hint : pathELength I γ 0 1 = ENNReal.ofReal (∫ t in (0 : ℝ)..1, f t) :=
    hγ.pathELength_eq_ofReal
  have hI : ∫ t in (0 : ℝ)..1, f t < C := by
    rw [hint] at hL
    exact (ENNReal.ofReal_lt_ofReal_iff'.1 hL).1
  have hI0 : 0 ≤ ∫ t in (0 : ℝ)..1, f t :=
    intervalIntegral.integral_nonneg zero_le_one fun t _ => norm_nonneg _
  set δ := C - ∫ t in (0 : ℝ)..1, f t
  have hδ : 0 < δ := sub_pos.2 hI
  have hC : 0 < C := hI0.trans_lt hI
  obtain ⟨σ, hσ, hσ0, hσ1, hσ'⟩ := exists_contDiff_inverse_integral (v := fun t => f t + δ)
    (hc.add continuous_const) hδ fun t => le_add_of_nonneg_left (norm_nonneg _)
  have hJ : ∫ t in (0 : ℝ)..1, (f t + δ) = C := by
    rw [intervalIntegral.integral_add (hc.intervalIntegrable _ _) (by simp)]
    simp [δ]
  rw [hJ] at hσ1
  have hτ : ContDiff ℝ 1 fun t : ℝ => σ (C * t) := hσ.comp (contDiff_const.mul contDiff_id)
  refine ⟨fun t => γ (σ (C * t)), by simp [hσ0, h0], by simp [hσ1, h1],
    hγ.comp hτ.contMDiff, fun t => ?_⟩
  have h2 : HasDerivAt (fun t : ℝ => σ (C * t)) ((f (σ (C * t)) + δ)⁻¹ * C) t := by
    have := (hσ' (C * t)).comp t ((hasDerivAt_id t).const_mul C)
    rw [mul_one] at this
    exact this
  have h3 := ((hγ.mdifferentiable one_ne_zero (σ (C * t))).hasMFDerivAt.comp t
    h2.hasFDerivAt.hasMFDerivAt).mfderiv
  have h4 : mfderiv 𝓘(ℝ, ℝ) I (fun t => γ (σ (C * t))) t (1 : ℝ) =
      ((f (σ (C * t)) + δ)⁻¹ * C) • mfderiv 𝓘(ℝ, ℝ) I γ (σ (C * t)) (1 : ℝ) := by
    refine (congrArg (fun L : ℝ →L[ℝ] E => L 1) h3).trans ?_
    refine Eq.trans ?_ ((mfderiv 𝓘(ℝ, ℝ) I γ (σ (C * t))).map_smul _ (1 : ℝ))
    refine congrArg (mfderiv 𝓘(ℝ, ℝ) I γ (σ (C * t))) ?_
    exact (one_smul ℝ _).trans (mul_one (M := ℝ) _).symm
  have h5 : 0 ≤ f (σ (C * t)) := norm_nonneg _
  have h6 : 0 < f (σ (C * t)) + δ := by positivity
  rw [h4, norm_smul, Real.norm_of_nonneg (by positivity), mul_comm _ C, mul_assoc]
  refine mul_le_of_le_one_right hC.le ?_
  rw [inv_mul_le_iff₀ h6, mul_one]
  exact le_add_of_nonneg_right hδ.le

end speed

/-! ### The product metric -/

namespace IsProdMetric

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}

section path

variable {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [RiemannianBundle (fun y : N => TangentSpace J y)]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [RiemannianBundle (fun z : N × M => TangentSpace (J.prod I) z)]

/-- The speed of a path in a product. -/
theorem norm_mfderiv_prodMk (hg : IsProdMetric J N I M) {γ₁ : ℝ → N} {γ₂ : ℝ → M}
    (h1 : ContMDiff 𝓘(ℝ, ℝ) J 1 γ₁) (h2 : ContMDiff 𝓘(ℝ, ℝ) I 1 γ₂) (t : ℝ) :
    ‖mfderiv 𝓘(ℝ, ℝ) (J.prod I) (fun t => (γ₁ t, γ₂ t)) t (1 : ℝ)‖ =
      √(‖mfderiv 𝓘(ℝ, ℝ) J γ₁ t (1 : ℝ)‖ ^ 2 + ‖mfderiv 𝓘(ℝ, ℝ) I γ₂ t (1 : ℝ)‖ ^ 2) := by
  have h3 := mfderiv_prodMk (h1.mdifferentiable one_ne_zero t) (h2.mdifferentiable one_ne_zero t)
  have h4 : mfderiv 𝓘(ℝ, ℝ) (J.prod I) (fun t => (γ₁ t, γ₂ t)) t (1 : ℝ) =
      ((mfderiv 𝓘(ℝ, ℝ) J γ₁ t (1 : ℝ), mfderiv 𝓘(ℝ, ℝ) I γ₂ t (1 : ℝ)) : E' × E) :=
    congrArg (fun L : ℝ →L[ℝ] E' × E => L 1) h3
  rw [h4]
  exact (Real.sqrt_eq_iff_eq_sq (by positivity) (norm_nonneg _)).2
    (hg.norm_sq (γ₁ t, γ₂ t) _).symm |>.symm

variable [IsManifold J 1 N] [IsManifold I 1 M]
  [IsContinuousRiemannianBundle E' (fun y : N => TangentSpace J y)]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]

/-- An upper bound for the distance in a product. -/
theorem riemannianEDist_le (hg : IsProdMetric J N I M) {z w : N × M} {a b : ℝ}
    (ha : riemannianEDist J z.1 w.1 < ENNReal.ofReal a)
    (hb : riemannianEDist I z.2 w.2 < ENNReal.ofReal b) :
    riemannianEDist (J.prod I) z w ≤ ENNReal.ofReal √(a ^ 2 + b ^ 2) := by
  obtain ⟨γ₁, h1, h2, h3, h4⟩ := exists_path_norm_mfderiv_le ha
  obtain ⟨γ₂, k1, k2, k3, k4⟩ := exists_path_norm_mfderiv_le hb
  calc riemannianEDist (J.prod I) z w
      ≤ pathELength (J.prod I) (fun t => (γ₁ t, γ₂ t)) 0 1 :=
        riemannianEDist_le_pathELength (h3.prodMk k3).contMDiffOn (Prod.ext h1 k1)
          (Prod.ext h2 k2) zero_le_one
    _ ≤ ∫⁻ _ in Icc (0 : ℝ) 1, ENNReal.ofReal √(a ^ 2 + b ^ 2) := by
        refine lintegral_mono fun t => ?_
        refine ((ofReal_norm _).symm.trans
          (congrArg ENNReal.ofReal (hg.norm_mfderiv_prodMk h3 k3 t))).trans_le ?_
        gcongr
        · exact h4 t
        · exact k4 t
    _ = _ := by simp

/-- A lower bound for the distance in a product. -/
theorem exists_of_riemannianEDist_lt (hg : IsProdMetric J N I M) {z w : N × M} {L : ℝ}
    (h : riemannianEDist (J.prod I) z w < ENNReal.ofReal L) : ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧
      riemannianEDist J z.1 w.1 ≤ ENNReal.ofReal a ∧
      riemannianEDist I z.2 w.2 ≤ ENNReal.ofReal b ∧ √(a ^ 2 + b ^ 2) ≤ L := by
  obtain ⟨γ, h0, h1, hγ, hL, -⟩ := exists_lt_locally_constant_of_riemannianEDist_lt h zero_lt_one
  have h2 : ContMDiff 𝓘(ℝ, ℝ) J 1 fun t => (γ t).1 := contMDiff_fst.comp hγ
  have h3 : ContMDiff 𝓘(ℝ, ℝ) I 1 fun t => (γ t).2 := contMDiff_snd.comp hγ
  have c2 := h2.continuous_norm_mfderiv
  have c3 := h3.continuous_norm_mfderiv
  set f : ℝ → ℝ := fun t => ‖mfderiv 𝓘(ℝ, ℝ) J (fun t => (γ t).1) t (1 : ℝ)‖
  set g : ℝ → ℝ := fun t => ‖mfderiv 𝓘(ℝ, ℝ) I (fun t => (γ t).2) t (1 : ℝ)‖
  refine ⟨∫ t in (0 : ℝ)..1, f t, ∫ t in (0 : ℝ)..1, g t,
    intervalIntegral.integral_nonneg zero_le_one fun t _ => norm_nonneg _,
    intervalIntegral.integral_nonneg zero_le_one fun t _ => norm_nonneg _, ?_, ?_, ?_⟩
  · rw [← h2.pathELength_eq_ofReal]
    exact riemannianEDist_le_pathELength h2.contMDiffOn (by rw [h0]) (by rw [h1]) zero_le_one
  · rw [← h3.pathELength_eq_ofReal]
    exact riemannianEDist_le_pathELength h3.contMDiffOn (by rw [h0]) (by rw [h1]) zero_le_one
  have hc : Continuous fun t => √(f t ^ 2 + g t ^ 2) := by fun_prop
  have h4 : pathELength (J.prod I) γ 0 1 =
      ENNReal.ofReal (∫ t in (0 : ℝ)..1, √(f t ^ 2 + g t ^ 2)) := by
    rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc,
      ofReal_integral_eq_lintegral_ofReal hc.integrableOn_Icc
        (.of_forall fun t => Real.sqrt_nonneg _)]
    exact lintegral_congr fun t => (ofReal_norm _).symm.trans
      (congrArg ENNReal.ofReal (hg.norm_mfderiv_prodMk h2 h3 t))
  rw [h4] at hL
  refine le_trans ?_ (ENNReal.ofReal_lt_ofReal_iff'.1 hL).1.le
  -- the triangle inequality for the integral of `f + g i`
  have h5 := intervalIntegral.norm_integral_le_integral_norm (μ := volume)
    (f := fun t => (f t : ℂ) + g t * Complex.I) zero_le_one
  have h6 : ∫ t in (0 : ℝ)..1, ((f t : ℂ) + g t * Complex.I) =
      ((∫ t in (0 : ℝ)..1, f t : ℝ) : ℂ) + (∫ t in (0 : ℝ)..1, g t : ℝ) * Complex.I := by
    have i1 : Continuous fun t => (f t : ℂ) := Complex.continuous_ofReal.comp c2
    have i2 : Continuous fun t => (g t : ℂ) * Complex.I :=
      (Complex.continuous_ofReal.comp c3).mul continuous_const
    rw [intervalIntegral.integral_add (i1.intervalIntegrable _ _) (i2.intervalIntegrable _ _),
      intervalIntegral.integral_mul_const, intervalIntegral.integral_ofReal,
      intervalIntegral.integral_ofReal]
  simpa only [h6, Complex.norm_add_mul_I] using h5

end path

variable {N : Type*} [PseudoMetricSpace N] [ChartedSpace H' N] {M : Type*} [PseudoMetricSpace M]
  [ChartedSpace H M] [RiemannianBundle (fun y : N => TangentSpace J y)]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [RiemannianBundle (fun z : N × M => TangentSpace (J.prod I) z)]
  [IsManifold J 1 N] [IsManifold I 1 M]
  [IsContinuousRiemannianBundle E' (fun y : N => TangentSpace J y)]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold J N] [IsRiemannianManifold I M]

/-- **The distance of the product metric** is `√(d₁² + d₂²)`. -/
theorem riemannianEDist_eq (hg : IsProdMetric J N I M) (z w : N × M) :
    riemannianEDist (J.prod I) z w =
      ENNReal.ofReal √(dist z.1 w.1 ^ 2 + dist z.2 w.2 ^ 2) := by
  have e1 : riemannianEDist J z.1 w.1 = ENNReal.ofReal (dist z.1 w.1) := by
    rw [← IsRiemannianManifold.out, edist_dist]
  have e2 : riemannianEDist I z.2 w.2 = ENNReal.ofReal (dist z.2 w.2) := by
    rw [← IsRiemannianManifold.out, edist_dist]
  refine le_antisymm ?_ (le_of_forall_gt fun c hc => ?_)
  · have h1 : Tendsto (fun ε : ℝ => ENNReal.ofReal
        √((dist z.1 w.1 + ε) ^ 2 + (dist z.2 w.2 + ε) ^ 2)) (𝓝[>] 0)
        (𝓝 (ENNReal.ofReal √((dist z.1 w.1 + 0) ^ 2 + (dist z.2 w.2 + 0) ^ 2))) :=
      ((ENNReal.continuous_ofReal.comp (by fun_prop)).tendsto 0).mono_left nhdsWithin_le_nhds
    rw [add_zero, add_zero] at h1
    refine ge_of_tendsto h1 (eventually_mem_nhdsWithin.mono fun ε hε => ?_)
    have hε : 0 < ε := hε
    refine hg.riemannianEDist_le ?_ ?_
    · rw [e1]
      exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (lt_add_of_pos_right _ hε)
    · rw [e2]
      exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (lt_add_of_pos_right _ hε)
  · obtain ⟨L, h1, h2⟩ := exists_between hc
    lift L to ℝ≥0 using h2.ne_top
    rw [← ENNReal.ofReal_coe_nnreal] at h1 h2
    obtain ⟨a, b, ha, hb, h3, h4, h5⟩ := hg.exists_of_riemannianEDist_lt h1
    rw [e1, ENNReal.ofReal_le_ofReal_iff ha] at h3
    rw [e2, ENNReal.ofReal_le_ofReal_iff hb] at h4
    refine lt_of_le_of_lt (ENNReal.ofReal_le_ofReal (le_trans ?_ h5)) h2
    gcongr

end IsProdMetric
