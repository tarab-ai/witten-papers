/-
Copyright (c) 2027 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Analysis.LocalMaxSecondDeriv
import Geomlib.Manifold.Riemannian.Gauss
import Mathlib.Analysis.Convex.Deriv

/-!
# Convex hypersurfaces

Let `F : M → V` be an isometric immersion in a Euclidean space of dimension `dim M + 1`, and let `f`
be a smooth function on `V` which is constant on `F (M)` and has no critical point there.

## Main statements

* `ConvexOn.add_apply_le_of_hasFDerivAt`: a convex function lies above its tangent planes.
* `IsIsometricImmersion.fderiv_secondFundamentalAt`: the normal component of the second
  fundamental form is `-D²f (dF u, dF v)`.
* `IsIsometricImmersion.sectionalNonneg_of_convexOn`: if `f` is convex, the sectional curvatures of
  `M` are `≥ 0`.
* `IsIsometricImmersion.eventually_edist_le`: at a point where `F` has a local left inverse of class
  `C¹`, the distance of `M` and the chord agree to first order.
-/

open Set Filter Module Bundle Manifold MeasureTheory
open scoped Manifold Topology ContDiff NNReal ENNReal

noncomputable section

/-- **A convex function lies above its tangent planes.** -/
theorem ConvexOn.add_apply_le_of_hasFDerivAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} (hf : ConvexOn ℝ univ f) {x : E} {L : E →L[ℝ] ℝ} (h : HasFDerivAt f L x) (y : E) :
    f x + L (y - x) ≤ f y := by
  have h1 : HasDerivAt (fun t : ℝ => f (x + t • (y - x))) (L (y - x)) 0 := by
    have h2 : HasDerivAt (fun t : ℝ => x + t • (y - x)) (y - x) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (y - x)).const_add x
    exact HasFDerivAt.comp_hasDerivAt (0 : ℝ) (by simpa using h) h2
  have h3 : ConvexOn ℝ univ (fun t : ℝ => f (x + t • (y - x))) := by
    have h4 := hf.comp_affineMap (AffineMap.lineMap x y : ℝ →ᵃ[ℝ] E)
    rw [preimage_univ] at h4
    refine h4.congr fun t _ => ?_
    simp [AffineMap.lineMap_apply, add_comm]
  have h5 := h3.le_slope_of_hasDerivAt (mem_univ 0) (mem_univ 1) zero_lt_one h1
  rw [slope_def_field] at h5
  simp at h5
  rw [map_sub]
  linarith

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

namespace IsIsometricImmersion

section curvature

variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
  {F : M → V} {f : V → ℝ} {c : ℝ}

omit [IsManifold I ∞ M] [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)] in
/-- The derivative of a function that is constant on the image of `F` vanishes on the tangent
spaces. -/
theorem fderiv_apply_eq_zero (hF : IsIsometricImmersion I F) (hc : ∀ x, f (F x) = c) {x : M}
    (hs : DifferentiableAt ℝ f (F x)) (u : TangentSpace I x) :
    fderiv ℝ f (F x) (d% F x u) = 0 := by
  have h1 : HasMFDerivAt I 𝓘(ℝ, ℝ) (fun y => f (F y)) x
      ((fderiv ℝ f (F x)).comp (d% F x) : TangentSpace I x →L[ℝ] ℝ) :=
    hs.hasFDerivAt.hasMFDerivAt.comp x ((hF.contMDiff x).mdifferentiableAt (by simp)).hasMFDerivAt
  have h2 : (fun y => f (F y)) = fun _ => c := funext hc
  rw [h2] at h1
  exact congrArg (fun L : E →L[ℝ] ℝ => L u) (hasMFDerivAt_unique h1 (hasMFDerivAt_const c x))

variable [FiniteDimensional ℝ E]

/-- **The second fundamental form of a level set**: its component along the gradient of `f` is
`-D²f (dF u, dF v)`. -/
theorem fderiv_secondFundamentalAt [CompleteSpace V] (hF : IsIsometricImmersion I F)
    (hc : ∀ x, f (F x) = c) (hs : ∀ x, ContDiffAt ℝ ∞ f (F x)) (x : M) (u v : TangentSpace I x) :
    fderiv ℝ f (F x) (secondFundamentalAt I F x u v) =
      -fderiv ℝ (fderiv ℝ f) (F x) (d% F x u) (d% F x v) := by
  let D : (V →L[ℝ] ℝ) →L[ℝ] V :=
    { toFun := (InnerProductSpace.toDual ℝ V).symm
      map_add' := map_add _
      map_smul' := fun c L => by simp
      cont := (InnerProductSpace.toDual ℝ V).symm.continuous }
  have hD : ∀ (L : V →L[ℝ] ℝ) a, (inner ℝ (D L) a : ℝ) = L a := fun L a =>
    InnerProductSpace.toDual_symm_apply
  have hs1 : ∀ y, DifferentiableAt ℝ f (F y) := fun y => (hs y).differentiableAt (by simp)
  have hY := FiberBundle.contMDiffAt_extend (k := ∞) I E v
  have hG : HasMFDerivAt I 𝓘(ℝ, V) (fun y => D (fderiv ℝ f (F y))) x
      ((D.comp (fderiv ℝ (fderiv ℝ f) (F x))).comp (d% F x) : TangentSpace I x →L[ℝ] V) :=
    (D.hasFDerivAt.comp (F x) ((hs x).of_le
      (by simp)).differentiableAt_fderiv.hasFDerivAt).hasMFDerivAt.comp x
        ((hF.contMDiff x).mdifferentiableAt (by simp)).hasMFDerivAt
  have h2 := mvfderiv_inner_vectorSpace hG.mdifferentiableAt (hF.mdiffAt_mvfderiv hY) u
  have h3 : (fun y : M => (inner ℝ (D (fderiv ℝ f (F y)))
      (d% F y (FiberBundle.extend E v y)) : ℝ)) = fun _ => 0 := funext fun y => by
    rw [hD, hF.fderiv_apply_eq_zero hc (hs1 y)]
  have h4 : (d% (fun y => D (fderiv ℝ f (F y))) x u : V) =
      D (fderiv ℝ (fderiv ℝ f) (F x) (d% F x u)) :=
    congrArg (fun L : E →L[ℝ] V => L u) hG.mfderiv
  rw [h3, mvfderiv_const, FiberBundle.extend_apply_self, h4, hD, hD] at h2
  simp only [_root_.zero_apply] at h2
  rw [secondFundamentalAt, map_sub, hF.fderiv_apply_eq_zero hc (hs1 x)]
  linarith

/-- **The sectional curvatures of a convex hypersurface are `≥ 0`**: here `M` is mapped to a level
set of a convex function `f` without critical points on it, in a Euclidean space of dimension
`dim M + 1`. -/
theorem sectionalNonneg_of_convexOn [T2Space M] [FiniteDimensional ℝ V]
    (hF : IsIsometricImmersion I F) (hd : finrank ℝ V = finrank ℝ E + 1) (hf : ConvexOn ℝ univ f)
    (hc : ∀ x, f (F x) = c) (hs : ∀ x, ContDiffAt ℝ ∞ f (F x))
    (h0 : ∀ x, fderiv ℝ f (F x) ≠ 0) : SectionalNonneg I M := by
  intro x u v
  have : CompleteSpace V := FiniteDimensional.completeSpace ℝ V
  let n : V := (InnerProductSpace.toDual ℝ V).symm (fderiv ℝ f (F x))
  have hn : ∀ a, (inner ℝ n a : ℝ) = fderiv ℝ f (F x) a := fun a =>
    InnerProductSpace.toDual_symm_apply
  have hn0 : n ≠ 0 := by simpa [n] using h0 x
  have hn1 : ‖n‖ ^ 2 ≠ 0 := by positivity
  have hs2 : ContDiffAt ℝ 2 f (F x) := (hs x).of_le (by simp)
  have hs1 : DifferentiableAt ℝ f (F x) := (hs x).differentiableAt (by simp)
  -- the second derivative
  let B : LinearMap.BilinForm ℝ V :=
    LinearMap.mk₂ ℝ (fun a b => fderiv ℝ (fderiv ℝ f) (F x) a b) (by simp) (by simp) (by simp)
      (by simp)
  have hB : ∀ a b, B a b = fderiv ℝ (fderiv ℝ f) (F x) a b := fun _ _ => rfl
  have hBs : LinearMap.IsSymm B := ⟨fun a b => fderiv_fderiv_symm hs2.eventually_differentiableAt
    hs2.differentiableAt_fderiv a b⟩
  have hB0 : ∀ a, 0 ≤ B a a := fun a => by
    have h1 : ∀ᶠ y in 𝓝 (F x), DifferentiableAt ℝ (fun y => f y - fderiv ℝ f (F x) y) y :=
      hs2.eventually_differentiableAt.mono fun y hy =>
        hy.fun_sub (fderiv ℝ f (F x)).differentiableAt
    have h2 : fderiv ℝ (fun y => f y - fderiv ℝ f (F x) y) =ᶠ[𝓝 (F x)]
        fun y => fderiv ℝ f y - fderiv ℝ f (F x) :=
      hs2.eventually_differentiableAt.mono fun y hy => by
        rw [fderiv_fun_sub hy (fderiv ℝ f (F x)).differentiableAt, ContinuousLinearMap.fderiv]
    have h3 : IsLocalMin (fun y => f y - fderiv ℝ f (F x) y) (F x) := .of_forall fun y => by
      have := hf.add_apply_le_of_hasFDerivAt hs1.hasFDerivAt y
      rw [map_sub] at this
      linarith
    have h4 := h3.fderiv_fderiv_apply_nonneg h1
      (h2.differentiableAt_iff.2 (hs2.differentiableAt_fderiv.sub_const _)) a
    rwa [h2.fderiv_eq, fderiv_sub_const] at h4
  -- the normal space is a line
  have hr : ∀ a : V, (inner ℝ n a : ℝ) = 0 → ∃ w : TangentSpace I x, d% F x w = a := by
    intro a ha
    let L : TangentSpace I x →ₗ[ℝ] V := (d% F x : TangentSpace I x →L[ℝ] V)
    have hL : ∀ w, L w = d% F x w := fun _ => rfl
    have hinj : Function.Injective L := (injective_iff_map_eq_zero L).2 fun w hw => by
      have h1 := hF.inner_eq x w w
      rw [← hL, hw, inner_zero_left] at h1
      exact inner_self_eq_zero.1 h1.symm
    have h1 : LinearMap.range L ≤ (ℝ ∙ n)ᗮ := by
      rintro _ ⟨w, rfl⟩
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right, hn, hL,
        hF.fderiv_apply_eq_zero hc hs1]
    have : Fact (finrank ℝ V = finrank ℝ E + 1) := ⟨hd⟩
    have h2 := Submodule.eq_of_le_of_finrank_eq h1 (by
      rw [LinearMap.finrank_range_of_inj hinj,
        Submodule.finrank_orthogonal_span_singleton (n := finrank ℝ E) hn0]
      rfl)
    obtain ⟨w, hw⟩ : a ∈ LinearMap.range L := by
      rw [h2, Submodule.mem_orthogonal_singleton_iff_inner_right, ha]
    exact ⟨w, hw⟩
  have hII : ∀ u v : TangentSpace I x, secondFundamentalAt I F x u v =
      (-B (d% F x u) (d% F x v) / ‖n‖ ^ 2) • n := fun u v => by
    set S := secondFundamentalAt I F x u v with hS
    set b := -B (d% F x u) (d% F x v) / ‖n‖ ^ 2 with hb
    have h1 : (inner ℝ n (S - b • n) : ℝ) = 0 := by
      rw [inner_sub_right, hn, hS, hF.fderiv_secondFundamentalAt hc hs, inner_smul_right,
        real_inner_self_eq_norm_sq, hb, div_mul_cancel₀ _ hn1, hB, sub_self]
    obtain ⟨w, hw⟩ := hr _ h1
    have h2 : (inner ℝ (S - b • n) (S - b • n) : ℝ) = 0 := by
      nth_rewrite 2 [← hw]
      rw [inner_sub_left, hS, hF.inner_secondFundamentalAt, inner_smul_left, hn,
        hF.fderiv_apply_eq_zero hc hs1]
      simp
    exact sub_eq_zero.1 (inner_self_eq_zero.1 h2)
  rw [hF.inner_curvatureAt]
  simp only [hII, inner_smul_left, inner_smul_right, conj_trivial, real_inner_self_eq_norm_sq]
  have h1 := B.apply_sq_le_of_symm hB0 hBs (d% F x u) (d% F x v)
  have h2 : B (d% F x v) (d% F x u) = B (d% F x u) (d% F x v) := hBs.eq _ _
  rw [h2]
  have h3 : 0 ≤ (B (d% F x u) (d% F x u) * B (d% F x v) (d% F x v) -
      B (d% F x u) (d% F x v) ^ 2) / ‖n‖ ^ 2 := div_nonneg (sub_nonneg.2 h1) (sq_nonneg _)
  refine h3.trans_eq ?_
  field_simp

end curvature

section chord

variable {M : Type*} [PseudoEMetricSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M => TangentSpace I x)] [IsRiemannianManifold I M] {F : M → V}

/-- **The distance of `M` and the chord agree to first order**, at a point `p` such that `F` has a
left inverse of class `C¹` near `F p`. -/
theorem eventually_edist_le (hF : IsIsometricImmersion I F) {ψ : V → M} {p : M}
    (hψ : ContMDiffAt 𝓘(ℝ, V) I 1 ψ (F p)) (h : ∀ x, ψ (F x) = x) {K : ℝ≥0} (hK : 1 < K) :
    ∀ᶠ q in 𝓝 p, edist p q ≤ K * edist (F p) (F q) := by
  set a := F p with ha
  have hψa : ψ a = p := h p
  have hK0 : (0 : ℝ) < ((K : ℝ) - 1) / 2 := by
    have : (1 : ℝ) < K := by exact_mod_cast hK
    linarith
  -- the projection `P = F ∘ ψ`
  have hP : ContDiffAt ℝ 1 (fun y => F (ψ y)) a :=
    (ContMDiffAt.comp (I' := I) a (by rw [hψa]; exact (hF.contMDiff p).of_le (by simp))
      hψ).contDiffAt
  have h1 : ∀ᶠ y in 𝓝 a, ContMDiffAt 𝓘(ℝ, V) I 1 ψ y :=
    (contMDiffAt_iff_contMDiffAt_nhds (by simp)).1 hψ
  have h2 : ∀ᶠ y in 𝓝 a, ‖fderiv ℝ (fun y => F (ψ y)) y - fderiv ℝ (fun y => F (ψ y)) a‖ ≤
      ((K : ℝ) - 1) / 2 := by
    have h3 := (hP.fderiv_right (m := 0) (by simp)).continuousAt
    filter_upwards [Metric.tendsto_nhds.1 h3.tendsto _ hK0] with y hy
    rw [← dist_eq_norm]
    exact hy.le
  have h3 : ∀ᶠ y in 𝓝 a, ‖F (ψ y) - F (ψ a) - fderiv ℝ (fun y => F (ψ y)) a (y - a)‖ ≤
      ((K : ℝ) - 1) / 2 * ‖y - a‖ :=
    (hP.differentiableAt one_ne_zero).hasFDerivAt.isLittleO.bound hK0
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 (h1.and (h2.and h3))
  have h4 : ∀ᶠ q in 𝓝 p, F q ∈ Metric.ball a r :=
    hF.contMDiff.continuous.continuousAt.eventually (Metric.ball_mem_nhds a hr)
  filter_upwards [h4] with q hq
  set b := F q with hb
  have h5 : ‖(b - a) - fderiv ℝ (fun y => F (ψ y)) a (b - a)‖ ≤ ((K : ℝ) - 1) / 2 * ‖b - a‖ := by
    have := (hball b hq).2.2
    rwa [hψa, h q] at this
  -- the image of the segment
  have h6 : ∀ t ∈ Icc (0 : ℝ) 1, AffineMap.lineMap a b t ∈ Metric.ball a r := fun t ht =>
    (convex_ball a r).lineMap_mem (Metric.mem_ball_self hr) hq ht
  have h7 : ∀ t : ℝ, HasDerivAt (fun t : ℝ => AffineMap.lineMap a b t) (b - a) t := fun t => by
    simpa using AffineMap.hasDerivAt_lineMap (a := a) (b := b) (x := t)
  have h8 : ContDiff ℝ 1 fun t : ℝ => AffineMap.lineMap a b t := by
    have : (fun t : ℝ => AffineMap.lineMap a b t) = fun t => t • (b - a) + a :=
      funext fun t => AffineMap.lineMap_apply_module' a b t
    rw [this]
    fun_prop
  have h9 : ∀ t ∈ Icc (0 : ℝ) 1,
      ‖mfderiv 𝓘(ℝ, ℝ) I (fun t : ℝ => ψ (AffineMap.lineMap a b t)) t 1‖ ≤ K * ‖b - a‖ := by
    intro t ht
    obtain ⟨e1, e2, -⟩ := hball _ (h6 t ht)
    set y := AffineMap.lineMap a b t with hy
    have e3 : HasMFDerivAt 𝓘(ℝ, ℝ) I (fun t : ℝ => ψ (AffineMap.lineMap a b t)) t
        ((mfderiv 𝓘(ℝ, V) I ψ y).comp (ContinuousLinearMap.toSpanSingleton ℝ (b - a))) :=
      (e1.mdifferentiableAt one_ne_zero).hasMFDerivAt.comp t (h7 t).hasFDerivAt.hasMFDerivAt
    have e4 : mfderiv 𝓘(ℝ, ℝ) I (fun t : ℝ => ψ (AffineMap.lineMap a b t)) t 1 =
        mfderiv 𝓘(ℝ, V) I ψ y (b - a) := by
      refine (congrArg (fun L : ℝ →L[ℝ] E => L 1) e3.mfderiv).trans ?_
      exact congrArg (mfderiv 𝓘(ℝ, V) I ψ y) (one_smul ℝ (b - a))
    have e5 : HasMFDerivAt 𝓘(ℝ, V) 𝓘(ℝ, V) (fun y => F (ψ y)) y
        ((mfderiv I 𝓘(ℝ, V) F (ψ y)).comp (mfderiv 𝓘(ℝ, V) I ψ y)) :=
      ((hF.contMDiff (ψ y)).mdifferentiableAt (by simp)).hasMFDerivAt.comp y
        (e1.mdifferentiableAt one_ne_zero).hasMFDerivAt
    have e5' : fderiv ℝ (fun y => F (ψ y)) y (b - a) =
        mfderiv I 𝓘(ℝ, V) F (ψ y) (mfderiv 𝓘(ℝ, V) I ψ y (b - a)) :=
      congrArg (fun L : V →L[ℝ] V => L (b - a)) (mfderiv_eq_fderiv.symm.trans e5.mfderiv)
    have e6 : ‖mfderiv 𝓘(ℝ, V) I ψ y (b - a)‖ = ‖fderiv ℝ (fun y => F (ψ y)) y (b - a)‖ := by
      rw [e5', @norm_eq_sqrt_real_inner _ _ _ (mfderiv 𝓘(ℝ, V) I ψ y (b - a)),
        ← hF.inner_eq]
      exact (norm_eq_sqrt_real_inner (F := V) _).symm
    rw [e4, e6]
    set L₀ := fderiv ℝ (fun y => F (ψ y)) a
    set L := fderiv ℝ (fun y => F (ψ y)) y
    have e7 : ‖(L - L₀) (b - a)‖ ≤ ((K : ℝ) - 1) / 2 * ‖b - a‖ :=
      (ContinuousLinearMap.le_opNorm _ _).trans (by gcongr)
    have e8 : L (b - a) = (L - L₀) (b - a) + ((b - a) - ((b - a) - L₀ (b - a))) := by
      rw [_root_.sub_apply]
      abel
    rw [e8]
    refine (norm_add_le _ _).trans ?_
    have e9 := norm_sub_le (b - a) ((b - a) - L₀ (b - a))
    linarith
  rw [IsRiemannianManifold.out (I := I) p q]
  refine (riemannianEDist_le_pathELength (γ := fun t : ℝ => ψ (AffineMap.lineMap a b t)) (a := 0)
    (b := 1) (fun t ht => ((hball _ (h6 t ht)).1.comp t
      h8.contMDiff.contMDiffAt).contMDiffWithinAt) (by simp [hψa]) (by simp [hb, h q])
        zero_le_one).trans ?_
  calc pathELength I (fun t : ℝ => ψ (AffineMap.lineMap a b t)) 0 1
      ≤ ∫⁻ _ in Icc (0 : ℝ) 1, K * edist a b := by
        refine setLIntegral_mono' measurableSet_Icc fun t ht => ?_
        rw [edist_comm a, eDist_eq_eNorm_sub, ← ofReal_norm, ← ofReal_norm,
          ← ENNReal.ofReal_coe_nnreal (p := K), ← ENNReal.ofReal_mul K.coe_nonneg]
        exact ENNReal.ofReal_le_ofReal (h9 t ht)
    _ = K * edist a b := by simp

end chord

end IsIsometricImmersion
