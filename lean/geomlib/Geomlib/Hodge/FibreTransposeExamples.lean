/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Hodge.FibreTranspose
import Geomlib.Manifold.Riemannian.Product
import Geomlib.Manifold.Star.Euclidean
import Geomlib.Forms.Examples

/-!
# Examples for the product with a closed form and for the integral over the fibres

* `FibreExamples.isFibreForm_prod`: the product `N × V` with the projection to `V` and the pullback
  of a closed test form `β` on `N`, of any degree. So `IsFibreForm` holds with forms `G ≠ 0` whose
  support is compact in the direction of the fibres only.
* `FibreExamples.isFibreForm_abs`: the covering `x ↦ |x|` of `(1, 2)` by the two intervals
  `1 < |x| < 2`, with `G = ± 1`.
* `FibreExamples.fibreIntLp_covering`, `fibreIntLp_covering_eq_zero`: there the integral over the
  fibre is the sum over its two points with the signs of the orientation, so `Ψ (y^*ω) = 2 ω` for
  one choice of `G` and `Ψ (y^*ω) = 0` for the other one.
-/

open Set Filter MeasureTheory Module Bundle
open ContinuousAlternatingMap (castDegree wedge_zero_right_apply)
open scoped Manifold Topology ENNReal NNReal Nat ManifoldOrientation

local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace FibreExamples

/-! ### A product -/

section product

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N]
  [ChartedSpace H' N] [RiemannianBundle (fun x : N => TangentSpace J x)]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {𝕜 : Type*} [RCLike 𝕜] {q : ℕ} {β : ∀ x : N, TangentSpace J x [⋀^Fin q]→L[ℝ] 𝕜}
  [MeasurableSpace N] [BorelSpace N] [MeasurableSpace E'] [BorelSpace E'] [IsManifold J ∞ N]
  [BoundarylessManifold J N] [SecondCountableTopology N]
  [IsContinuousRiemannianBundle E' (fun x : N => TangentSpace J x)]
  [MeasurableSpace V] [BorelSpace V]
  [RiemannianBundle (fun z : N × V => TangentSpace (J.prod 𝓘(ℝ, V)) z)]

local notation "𝓙" => ModelWithCorners.prod J 𝓘(ℝ, V)

/-- The constant for the pullback along a projection of norm at most 1. -/
noncomputable def pullConst (d q : ℕ) : ℝ := √((q ! : ℝ)⁻¹ * (d : ℝ) ^ q)

/-- **A product**: `M = N × V` with the product metric, `y` the projection to `V`, and `G = pr₁^*β`
for a smooth closed form `β` on `N` with compact support, of any degree. So `y^*ω ∧ G = ω ∧ β`. -/
theorem isFibreForm_prod (hg : IsProdMetric J N 𝓘(ℝ, V) V) (hβ : IsTestForm J univ β)
    (hc : mextDeriv J β = 0) :
    IsFibreForm 𝓙 univ univ (Prod.snd : N × V → V) (mpullbackForm 𝓙 J (Prod.fst : N × V → N) β)
      (∫⁻ x, ENNReal.ofReal (pullConst (finrank ℝ E' + finrank ℝ V) q * formNorm (β x)) ^ 2
        ∂riemannianVolume J N).toNNReal 1 where
  isOpen := isOpen_univ
  isOpen_base := isOpen_univ
  contMDiffOn := contMDiff_snd.contMDiffOn
  mapsTo := mapsTo_univ _ _
  contMDiffFormOn := hβ.contMDiffFormOn.mpullbackForm isOpen_univ isOpen_univ
    contMDiff_fst.contMDiffOn (by simp) le_rfl (mapsTo_univ _ _)
  closed x _ := by
    rw [mextDeriv_mpullbackForm (hβ.contMDiffFormOn.mdifferentiableFormAt isOpen_univ (by simp)
      (mem_univ _)) ((contMDiff_fst (n := ∞)).contMDiffAt.of_le (by simp)), mpullbackForm, hc]
    ext
    rfl
  norm_le x _ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by simp) fun v => ?_
    have h1 : mvfderiv 𝓙 (Prod.snd : N × V → V) x v = v.2 :=
      congrArg (fun L => L v) (mfderiv_snd (I := J) (I' := 𝓘(ℝ, V)) (x := x))
    rw [h1, NNReal.coe_one, one_mul]
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    have h2 := hg.norm_sq x v
    have h3 := sq_nonneg ‖(show TangentSpace J x.1 from v.1)‖
    have h4 : ‖(v.2 : V)‖ = ‖(show TangentSpace 𝓘(ℝ, V) x.2 from v.2)‖ :=
      (norm_tangentSpace_vectorSpace (x := x.2)
        (v := (show TangentSpace 𝓘(ℝ, V) x.2 from v.2))).symm
    rw [h4]
    linarith
  lintegral_le f hf := by
    have h0 : ∀ z : N × V, ‖formNorm (mpullbackForm 𝓙 J (Prod.fst : N × V → N) β z)‖ₑ ≤
        ENNReal.ofReal (pullConst (finrank ℝ E' + finrank ℝ V) q * formNorm (β z.1)) := fun z => by
      let L : TangentSpace 𝓙 z →L[ℝ] TangentSpace J z.1 := mfderiv 𝓙 J Prod.fst z
      have hL : ‖L‖ ≤ 1 := by
        refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
        have h1 : L v = v.1 :=
          congrArg (fun L => L v) (mfderiv_fst (I := J) (I' := 𝓘(ℝ, V)) (x := z))
        rw [h1, one_mul]
        refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
        rw [hg.norm_sq]
        have := sq_nonneg ‖(show TangentSpace 𝓘(ℝ, V) z.2 from v.2)‖
        linarith
      have h1 := formNorm_compContinuousLinearMap_le (V := TangentSpace J z.1) L hL (β z.1)
      rw [one_pow, mul_one] at h1
      have h2 : finrank ℝ (TangentSpace 𝓙 z) = finrank ℝ E' + finrank ℝ V :=
        Module.finrank_prod (R := ℝ) (M := E') (M' := V)
      rw [h2] at h1
      rw [Real.eNorm_of_nonneg (formNorm_nonneg _)]
      exact ENNReal.ofReal_le_ofReal h1
    have h1 : AEMeasurable (fun x => ENNReal.ofReal (pullConst (finrank ℝ E' + finrank ℝ V) q *
        formNorm (β x)) ^ 2) (riemannianVolume J N) := by
      have := (AEStronglyMeasurableForm.of_contMDiffFormOn (hβ.contMDiffFormOn.of_le (by simp))
        (riemannianVolume J N)).formNorm ℝ
      exact (this.aemeasurable.const_mul _).ennreal_ofReal.pow_const _
    have h2 : ∫⁻ x, ENNReal.ofReal (pullConst (finrank ℝ E' + finrank ℝ V) q *
        formNorm (β x)) ^ 2 ∂riemannianVolume J N ≠ ⊤ := by
      have h3 := ((hβ.memLpForm isLocallyHaarOn_riemannianVolume 2).memLp_formNorm).const_mul
        (pullConst (finrank ℝ E' + finrank ℝ V) q)
      have h4 := eLpNorm_two_sq h3.aestronglyMeasurable
      have h5 : ∀ x, ‖pullConst (finrank ℝ E' + finrank ℝ V) q * formNorm (β x)‖ₑ =
          ENNReal.ofReal (pullConst (finrank ℝ E' + finrank ℝ V) q * formNorm (β x)) := fun x =>
        Real.eNorm_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (formNorm_nonneg _))
      simp only [h5] at h4
      rw [← h4]
      exact ENNReal.pow_ne_top h3.eLpNorm_ne_top
    rw [ENNReal.coe_toNNReal h2, Measure.restrict_univ, Measure.restrict_univ,
      hg.riemannianVolume_prod, riemannianVolume_eq_volume]
    have h3 := lintegral_prod_mul (ν := (volume : Measure V)) h1 hf.aemeasurable
    refine (lintegral_mono (g := fun z : N × V => ENNReal.ofReal (pullConst
      (finrank ℝ E' + finrank ℝ V) q * formNorm (β z.1)) ^ 2 * f z.2) fun z => ?_).trans h3.le
    refine (mul_comm _ _).trans_le ?_
    exact mul_le_mul_left (pow_le_pow_left (h0 z) 2) _
  proper K _ hK := by
    refine ⟨formSupport β ×ˢ K, subset_univ _, hβ.hasCompactFormSupport.prod hK,
      fun x _ hx hx' => ?_⟩
    have h1 : x.1 ∉ formSupport β := fun h => hx' ⟨h, hx⟩
    rw [mpullbackForm, eq_zero_of_notMem_formSupport h1]
    ext
    rfl

end product

/-! ### A covering with two sheets -/

section covering

open FormExamples

/-- The two intervals `1 < |x| < 2`. -/
def sheets : Set ℝ := {x | |x| ∈ Ioo (1 : ℝ) 2}

theorem isOpen_sheets : IsOpen sheets := isOpen_Ioo.preimage continuous_abs

theorem sheets_eq : sheets = Neg.neg ⁻¹' Ioo (1 : ℝ) 2 ∪ Ioo 1 2 := by
  ext x
  simp only [sheets, mem_ofPred_eq, mem_union, mem_preimage, mem_Ioo]
  rcases abs_cases x with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [h] <;> constructor
  · exact Or.inr
  · rintro (h1 | h1)
    · linarith [h1.1]
    · exact h1
  · exact Or.inl
  · rintro (h1 | h1)
    · exact h1
    · linarith [h1.1]

/-- `∫ f(|x|) = 2 ∫ f`: the covering has two sheets. -/
theorem lintegral_sheets {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x in sheets, f |x| = 2 * ∫⁻ v in Ioo (1 : ℝ) 2, f v := by
  have h1 : ∫⁻ x in Ioo (1 : ℝ) 2, f |x| = ∫⁻ v in Ioo (1 : ℝ) 2, f v :=
    setLIntegral_congr_fun measurableSet_Ioo fun x hx => by
      simp only [abs_of_pos (lt_trans zero_lt_one hx.1)]
  have h2 : ∫⁻ x in Neg.neg ⁻¹' Ioo (1 : ℝ) 2, f |x| = ∫⁻ x in Ioo (1 : ℝ) 2, f |x| := by
    have := (Measure.measurePreserving_neg (volume : Measure ℝ)).setLIntegral_comp_preimage
      measurableSet_Ioo (f := fun x => f |x|) (hf.comp measurable_norm) (s := Ioo (1 : ℝ) 2)
    simpa only [abs_neg] using this
  rw [sheets_eq, lintegral_union measurableSet_Ioo, h2, h1, two_mul]
  rw [Set.disjoint_left]
  rintro x h3 h4
  have h5 : 1 < -x := h3.1
  linarith [h4.1]

/-- `∫ f(|x|) g(x)` for a function `g` that is `a` on the sheet `x > 0` and `b` on `x < 0`. -/
theorem integral_sheets {f g : ℝ → ℝ} (hf : IntegrableOn f (Ioo (1 : ℝ) 2)) {a b : ℝ}
    (ha : ∀ x, 0 < x → g x = a) (hb : ∀ x < 0, g x = b) :
    ∫ x in sheets, f |x| * g x = (a + b) * ∫ v in Ioo (1 : ℝ) 2, f v := by
  have hm := Measure.measurePreserving_neg (volume : Measure ℝ)
  have he : MeasurableEmbedding (Neg.neg : ℝ → ℝ) := (MeasurableEquiv.neg ℝ).measurableEmbedding
  have h1 : ∀ x ∈ Ioo (1 : ℝ) 2, f |x| * g x = f x * a := fun x hx => by
    have h0 : 0 < x := lt_trans zero_lt_one hx.1
    rw [abs_of_pos h0, ha x h0]
  have h2 : ∀ x ∈ Neg.neg ⁻¹' Ioo (1 : ℝ) 2, f |x| * g x = f (-x) * b := fun x hx => by
    have h0 : x < 0 := neg_pos.1 (lt_trans zero_lt_one hx.1)
    rw [abs_of_neg h0, hb x h0]
  have h3 : MeasurableSet (Neg.neg ⁻¹' Ioo (1 : ℝ) 2) := measurable_neg measurableSet_Ioo
  have i1 : IntegrableOn (fun x => f |x| * g x) (Ioo (1 : ℝ) 2) :=
    (integrableOn_congr_fun h1 measurableSet_Ioo).2 (hf.mul_const a)
  have i2 : IntegrableOn (fun x => f |x| * g x) (Neg.neg ⁻¹' Ioo (1 : ℝ) 2) :=
    (integrableOn_congr_fun h2 h3).2
      ((hm.integrableOn_comp_preimage he (f := fun v => f v * b)).2 (hf.mul_const b))
  have hd : Disjoint (Neg.neg ⁻¹' Ioo (1 : ℝ) 2) (Ioo 1 2) := Set.disjoint_left.2 fun x h3 h4 => by
    have h5 : 1 < -x := h3.1
    linarith [h4.1]
  rw [sheets_eq, setIntegral_union hd measurableSet_Ioo i2 i1, setIntegral_congr_fun h3 h2,
    setIntegral_congr_fun measurableSet_Ioo h1,
    hm.setIntegral_preimage_emb he (fun v => f v * b) (Ioo (1 : ℝ) 2), integral_mul_const,
    integral_mul_const]
  ring

theorem hasDerivAt_abs_sheets {x : ℝ} (hx : x ∈ sheets) : HasDerivAt (fun x : ℝ => |x|)
    (SignType.sign x : ℝ) x :=
  hasDerivAt_abs (abs_pos.1 (zero_lt_one.trans hx.1))

theorem mvfderiv_abs {x : ℝ} (hx : x ∈ sheets) (v : ℝ) :
    mvfderiv 𝓘(ℝ, ℝ) (fun x : ℝ => |x|) x v = v * (SignType.sign x : ℝ) := by
  have h1 := (hasDerivAt_abs_sheets hx).hasFDerivAt.hasMFDerivAt.mfderiv
  refine (congrArg (fun L : ℝ →L[ℝ] ℝ => L v) h1).trans ?_
  simp

/-- **A covering**: `y(x) = |x|` from `1 < |x| < 2` to `1 < v < 2`, with two sheets, and `G = g` a
function that is `1` or `-1` on each sheet. The number `B = 2` is the number of the sheets. -/
theorem isFibreForm_abs {g : ℝ → ℝ} (hg : ∀ x ∈ sheets, ∀ᶠ z in 𝓝 x, g z = g x)
    (h1 : ∀ x ∈ sheets, |g x| = 1) :
    IsFibreForm 𝓘(ℝ, ℝ) sheets (Ioo (1 : ℝ) 2) (fun x : ℝ => |x|) (fun x => const ℝ (g x)) 2 1 where
  isOpen := isOpen_sheets
  isOpen_base := isOpen_Ioo
  contMDiffOn := fun x hx => ((contDiffAt_abs
    (abs_pos.1 (zero_lt_one.trans hx.1))).contMDiffAt).contMDiffWithinAt
  mapsTo _ hx := hx
  contMDiffFormOn := (contMDiffFormOn_iff_contDiffOn isOpen_sheets (by simp)).2 fun x hx =>
    (contDiffAt_const.congr_of_eventuallyEq ((hg x hx).mono fun z hz =>
      congrArg (const ℝ) hz)).contDiffWithinAt
  closed x hx := by
    rw [mextDeriv_const_comp, (show deriv g x = 0 from
      (Filter.EventuallyEq.deriv_eq (hg x hx)).trans (deriv_const _ _))]
    exact zero_smul ℝ dt
  norm_le x hx := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by simp) fun v => ?_
    let w : ℝ := v
    refine (congrArg norm (mvfderiv_abs hx v)).trans_le ((norm_mul w _).trans_le ?_)
    have h2 : ‖((SignType.sign x : SignType) : ℝ)‖ = 1 := by
      rcases lt_or_gt_of_ne (abs_pos.1 (zero_lt_one.trans hx.1)) with h | h
      · rw [sign_neg h]; simp
      · rw [sign_pos h]; simp
    rw [h2, mul_one, NNReal.coe_one, one_mul]
    exact (norm_tangentSpace_vectorSpace (x := x) (v := v)).ge
  lintegral_le f hf := by
    rw [riemannianVolume_eq_volume]
    refine le_of_eq (Eq.trans ?_ (lintegral_sheets hf))
    refine setLIntegral_congr_fun isOpen_sheets.measurableSet fun x hx => ?_
    have h2 : formNorm (V := TangentSpace 𝓘(ℝ, ℝ) x) (const ℝ (g x)) = 1 := by
      refine (formNorm_of_isEmpty _).trans ?_
      exact h1 x hx
    refine (congrArg (fun t : ℝ => f |x| * ‖t‖ₑ ^ 2) h2).trans ?_
    rw [eNorm_one, one_pow, mul_one]
  proper K hK hKc := by
    refine ⟨(fun x : ℝ => |x|) ⁻¹' K, fun x hx => hK hx, ?_, fun x _ hx hx' => absurd hx hx'⟩
    refine Metric.isCompact_of_isClosed_isBounded (hKc.isClosed.preimage continuous_abs) ?_
    refine (Metric.isBounded_Icc (-2 : ℝ) 2).subset fun x hx => abs_le.1 (hK hx).2.le

/-- The two choices of `G` on the covering: `G = 1`, and `G = ± 1` on the sheet `± x > 0`. -/
theorem isFibreForm_abs_one : IsFibreForm 𝓘(ℝ, ℝ) sheets (Ioo (1 : ℝ) 2) (fun x : ℝ => |x|)
    (fun _ => const ℝ 1) 2 1 :=
  isFibreForm_abs (g := fun _ => 1) (fun _ _ => Eventually.of_forall fun _ => rfl)
    fun _ _ => by simp

@[inherit_doc isFibreForm_abs_one]
theorem isFibreForm_abs_sign : IsFibreForm 𝓘(ℝ, ℝ) sheets (Ioo (1 : ℝ) 2) (fun x : ℝ => |x|)
    (fun x => const ℝ (SignType.sign x : ℝ)) 2 1 := by
  refine isFibreForm_abs (g := fun x => (SignType.sign x : ℝ)) (fun x hx => ?_) fun x hx => ?_
  · rcases lt_or_gt_of_ne (abs_pos.1 (zero_lt_one.trans hx.1)) with h | h
    · filter_upwards [eventually_lt_nhds h] with z hz
      rw [sign_neg h, sign_neg hz]
    · filter_upwards [eventually_gt_nhds h] with z hz
      rw [sign_pos h, sign_pos hz]
  · rcases lt_or_gt_of_ne (abs_pos.1 (zero_lt_one.trans hx.1)) with h | h
    · rw [sign_neg h]; simp
    · rw [sign_pos h]; simp

/-- The coefficient of a form of top degree on the line. -/
theorem formStar_line (o : Orientation ℝ ℝ (Fin (finrank ℝ ℝ))) {m : ℕ} (hm : m = finrank ℝ ℝ)
    (ω : ℝ → ℝ [⋀^Fin m]→L[ℝ] ℝ) (x : ℝ) :
    formStar (I := 𝓘(ℝ, ℝ)) (ManifoldOrientation.const o).toFun (zero_add _)
      (mcastDegree hm ω) x 0 =
      volForm o (fun _ => 1) * ω x fun _ => 1 := by
  obtain ⟨b, hb⟩ : ∃ b : OrthonormalBasis (Fin (finrank ℝ ℝ)) ℝ ℝ,
      (b : Fin (finrank ℝ ℝ) → ℝ) = fun _ => 1 :=
    ⟨(OrthonormalBasis.singleton (Fin 1) ℝ).reindex (finCongr (finrank_self ℝ).symm),
      funext fun i => by simp⟩
  have h1 : (formStar (I := 𝓘(ℝ, ℝ)) (ManifoldOrientation.const o).toFun (zero_add _)
      (mcastDegree hm ω) x : ℝ [⋀^Fin 0]→L[ℝ] ℝ) = hodgeStar o (zero_add _) (castDegree hm (ω x)) :=
    formStar_tangentSpace o (zero_add _) (mcastDegree hm ω) x
  refine (congrArg (fun α : ℝ [⋀^Fin 0]→L[ℝ] ℝ => α 0) h1).trans ?_
  have h2 : ∀ {n : ℕ} (h : m = n), castDegree h (ω x) (fun _ => (1 : ℝ)) = ω x fun _ => 1 :=
    fun h => by subst h; rfl
  refine (hodgeStar_top_apply o (zero_add _) _ b 0).trans ?_
  rw [hb]
  exact congrArg (volForm o (fun _ => 1) * ·) (h2 hm)

/-- The integral `∫ (y^*ζ ∧ G₁) ∧ G` for functions `G₁`, `G` whose product is `a` on the sheet
`x > 0` and `-b` on the sheet `x < 0`: there `y^*` changes the sign of `dv`. -/
theorem integral_covering (o : Orientation ℝ ℝ (Fin (finrank ℝ ℝ))) {g₁ g : ℝ → ℝ} {a b : ℝ}
    (ha : ∀ x, 0 < x → g₁ x * g x = a) (hb : ∀ x < 0, g₁ x * g x = -b)
    (hd : 0 + (0 + (0 + 1)) = finrank ℝ ℝ) (hp : 0 + 1 = finrank ℝ ℝ)
    {ζ : ℝ → ℝ [⋀^Fin (0 + 1)]→L[ℝ] ℝ} (hζ : IsTestForm 𝓘(ℝ, ℝ) (Ioo (1 : ℝ) 2) ζ) :
    ∫ x in sheets, formStar (I := 𝓘(ℝ, ℝ)) (ManifoldOrientation.const o).toFun (zero_add _)
      (mcastDegree hd (mwedge (mwedge (mpullbackForm 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun x : ℝ => |x|) ζ)
        fun x => const ℝ (g₁ x)) fun x => const ℝ (g x))) x 0 ∂riemannianVolume 𝓘(ℝ, ℝ) ℝ =
      (a + b) * ∫ v in Ioo (1 : ℝ) 2, formStar (I := 𝓘(ℝ, ℝ)) (ManifoldOrientation.const o).toFun
        (zero_add _) (mcastDegree hp ζ) v 0 := by
  have hc : Continuous fun v => ζ v fun _ => (1 : ℝ) := by
    have h1 := (contMDiffFormOn_iff_contDiffOn isOpen_univ (by simp)).1 hζ.contMDiffFormOn
    exact (ContinuousAlternatingMap.apply ℝ ℝ ℝ fun _ => 1).continuous.comp
      (contDiffOn_univ.1 h1).continuous
  have hi : IntegrableOn (fun v => volForm o (fun _ => 1) * ζ v fun _ => (1 : ℝ))
      (Ioo (1 : ℝ) 2) :=
    ((continuous_const.mul hc).integrableOn_Icc (a := 1) (b := 2)).mono_set Ioo_subset_Icc_self
  have h2 : ∀ x ∈ sheets, formStar (I := 𝓘(ℝ, ℝ)) (ManifoldOrientation.const o).toFun (zero_add _)
      (mcastDegree hd (mwedge (mwedge (mpullbackForm 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun x : ℝ => |x|) ζ)
        fun x => const ℝ (g₁ x)) fun x => const ℝ (g x))) x 0 =
          (fun v => volForm o (fun _ => 1) * ζ v fun _ => (1 : ℝ)) |x| *
            ((SignType.sign x : ℝ) * (g₁ x * g x)) := fun x hx => by
    refine (formStar_line o hd _ x).trans ?_
    have h3 : (mwedge (mwedge (mpullbackForm 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun x : ℝ => |x|) ζ)
        fun x => const ℝ (g₁ x)) (fun x => const ℝ (g x)) x : ℝ [⋀^Fin _]→L[ℝ] ℝ) (fun _ => 1) =
          (mpullbackForm 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun x : ℝ => |x|) ζ x : ℝ [⋀^Fin _]→L[ℝ] ℝ)
            (fun _ => 1) * g₁ x * g x := by
      refine (wedge_zero_right_apply (E := ℝ) _ (const ℝ (g x)) _).trans ?_
      refine congrArg (· * g x) ?_
      exact wedge_zero_right_apply (E := ℝ) _ (const ℝ (g₁ x)) _
    have h4 : (mpullbackForm 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun x : ℝ => |x|) ζ x : ℝ [⋀^Fin _]→L[ℝ] ℝ)
        (fun _ => 1) = (SignType.sign x : ℝ) * ζ |x| fun _ => 1 := by
      have h5 := (ζ |x|).map_smul_univ (fun _ : Fin (0 + 1) => (SignType.sign x : ℝ))
        fun _ => (1 : ℝ)
      refine ((congrArg (ζ |x|) (funext fun _ => ?_)).trans h5).trans ?_
      · exact (mvfderiv_abs hx 1).trans (by simp)
      · simp
    refine (congrArg (volForm o (fun _ => 1) * ·)
      (h3.trans (congrArg (· * g₁ x * g x) h4))).trans ?_
    ring
  rw [riemannianVolume_eq_volume, setIntegral_congr_fun isOpen_sheets.measurableSet h2,
    integral_sheets hi (a := a) (b := b) (fun x hx => by rw [ha x hx, sign_pos hx]; simp)
      fun x hx => by rw [hb x hx, sign_neg hx]; simp]
  exact congrArg _ (integral_congr_ae (Eventually.of_forall fun v =>
    (formStar_line o hp ζ v).symm))

/-- **The integral over the two points of a fibre**: for `G = ± 1` on the sheet `± x > 0` one gets
`Ψ (y^*ω) = 2 ω` for `1`-forms `ω`, because `y` changes the orientation of the second sheet. So the
integral over the fibres is not zero, and it has the right factor. -/
theorem fibreIntLp_covering (o : Orientation ℝ ℝ (Fin (finrank ℝ ℝ)))
    (hk : 0 + 0 + (0 + 1) = finrank ℝ ℝ) (hp : 0 + 1 = finrank ℝ ℝ)
    (ho : IsOrientationOn 𝓘(ℝ, ℝ) (ManifoldOrientation.const o).toFun sheets) :
    isFibreForm_abs_sign.fibreIntLp ho o hk hp ∘L isFibreForm_abs_one.pullWedgeLp 1 =
      (2 : ℝ) • ContinuousLinearMap.id ℝ _ := by
  refine (isFibreForm_abs_sign.fibreIntLp_comp_pullWedgeLp isFibreForm_abs_one ho o hk hp
    (by simp) 2 fun ζ hζ => ?_).trans (by norm_num)
  refine (integral_covering o (a := 1) (b := 1) (fun x hx => ?_) (fun x hx => ?_) _ hp hζ).trans ?_
  · rw [sign_pos hx]; simp
  · rw [sign_neg hx]; simp
  · norm_num

/-- For `G = 1` the two points of a fibre cancel: `Ψ (y^*ω) = 0`. -/
theorem fibreIntLp_covering_eq_zero (o : Orientation ℝ ℝ (Fin (finrank ℝ ℝ)))
    (hk : 0 + 0 + (0 + 1) = finrank ℝ ℝ) (hp : 0 + 1 = finrank ℝ ℝ)
    (ho : IsOrientationOn 𝓘(ℝ, ℝ) (ManifoldOrientation.const o).toFun sheets) :
    isFibreForm_abs_one.fibreIntLp ho o hk hp ∘L isFibreForm_abs_one.pullWedgeLp 1 = 0 := by
  refine isFibreForm_abs_one.fibreIntLp_comp_pullWedgeLp_eq_zero isFibreForm_abs_one ho o hk hp
    (by simp) fun ζ hζ => ?_
  refine (integral_covering o (a := 1) (b := -1) (fun x hx => ?_) (fun x hx => ?_) _ hp hζ).trans ?_
  · simp
  · simp
  · norm_num

end covering

end FibreExamples
