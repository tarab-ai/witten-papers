/-
Context (true and complete): pure mathematics (L² forms on Riemannian manifolds, Hodge theory,
in Lean 4). Nothing here concerns cryptography or security.

An example for `IsFibreBasis` in `FibreComplex.lean` and for the operators in
`FibreComplexMean.lean`: the covering `y(x) = |x|` of `D = (1, 2)` by the two intervals
`1 < |x| < 2`, with **two** forms of degree 0, `G_1 = 1` and `G_2 = ± 1` on the sheet `± x > 0`. As
`y` changes the orientation of the second sheet, `∫ y^*ζ ∧ 1 ∧ 1 = 0`; so the dual family is the one
in the other order, `G'_1 = G_2`, `G'_2 = G_1`, and all numbers `g_S` are 2.

* `Covering.isFibreBasis`: all hypotheses of `IsFibreBasis` hold. The condition for `S' ≠ S` is not
  empty here.
* `Covering.closed_example`: the operators of `FibreComplexMean.lean` for this
  basis: the forms `v_1 G_1 + v_2 G_2` are closed and have the coefficients `v`; for a closed `u`
  the form `Π u` is `v_1 G_1 + v_2 G_2 + dw`, where `v` are the coefficients of `u`.
-/
import LeanBridge.FibreComplexMean
import Geomlib.Hodge.FibreTransposeExamples
import Geomlib.Hodge.ConvexFactor

open Set Filter MeasureTheory Module Bundle TopologicalSpace
open ContinuousAlternatingMap (castDegree constOfIsEmpty wedge_zero_right_apply)
open scoped Manifold Topology ENNReal NNReal ManifoldOrientation

local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace LeanBridge.Collation.Covering

open FibreExamples

/-- The complex number `c` as an alternating map of degree 0. -/
noncomputable def cst (c : ℂ) : ℝ [⋀^Fin 0]→L[ℝ] ℂ := constOfIsEmpty ℝ ℝ (Fin 0) c

/-- The two intervals `1 < |x| < 2`. -/
def O : Opens ℝ := ⟨sheets, isOpen_sheets⟩

/-- The function `± 1` on `± x > 0`. -/
noncomputable def sg (x : ℝ) : ℂ := ((SignType.sign x : ℝ) : ℂ)

/-- `sg` is 1 on the sheet `x > 0`. -/
theorem sg_pos {x : ℝ} (hx : 0 < x) : sg x = 1 := by simp [sg, sign_pos hx]

/-- `sg` is -1 on the sheet `x < 0`. -/
theorem sg_neg {x : ℝ} (hx : x < 0) : sg x = -1 := by simp [sg, sign_neg hx]

/-- The point 0 is in no sheet. -/
theorem ne_zero_of_mem {x : ℝ} (hx : x ∈ sheets) : x ≠ 0 := abs_pos.1 (zero_lt_one.trans hx.1)

/-- The functions 1 (for `true`) and `± 1`. -/
noncomputable def fn (S : Bool) (x : ℝ) : ℂ := if S then 1 else sg x

/-- The two functions are locally constant. -/
theorem fn_locally (S : Bool) {x : ℝ} (hx : x ∈ sheets) : ∀ᶠ z in 𝓝 x, fn S z = fn S x := by
  cases S
  · rcases lt_or_gt_of_ne (ne_zero_of_mem hx) with h | h
    · filter_upwards [eventually_lt_nhds h] with z hz
      exact (sg_neg hz).trans (sg_neg h).symm
    · filter_upwards [eventually_gt_nhds h] with z hz
      exact (sg_pos hz).trans (sg_pos h).symm
  · exact Eventually.of_forall fun _ => rfl

/-- They have the absolute value 1. -/
theorem norm_fn (S : Bool) {x : ℝ} (hx : x ∈ sheets) : ‖fn S x‖ = 1 := by
  cases S
  · rcases lt_or_gt_of_ne (ne_zero_of_mem hx) with h | h
    · exact (congrArg norm (sg_neg h)).trans (by simp)
    · exact (congrArg norm (sg_pos h)).trans (by simp)
  · exact norm_one

/-- The forms `G_S` of degree 0. -/
noncomputable def G (S : Bool) (x : ℝ) : ℝ [⋀^Fin 0]→L[ℝ] ℂ := cst (fn S x)

/-- The hypotheses on each of the two forms. -/
theorem isFibreForm (S : Bool) : IsFibreForm 𝓘(ℝ, ℝ) (O : Set ℝ) (Ioo (1 : ℝ) 2)
    (fun x : ℝ => |x|) (G S) 2 1 where
  isOpen := isOpen_sheets
  isOpen_base := isOpen_Ioo
  contMDiffOn := isFibreForm_abs_one.contMDiffOn
  mapsTo := isFibreForm_abs_one.mapsTo
  contMDiffFormOn := (contMDiffFormOn_iff_contDiffOn isOpen_sheets (by simp)).2 fun x hx =>
    (contDiffAt_const.congr_of_eventuallyEq ((fn_locally S hx).mono fun z hz =>
      congrArg cst hz)).contDiffWithinAt
  closed x hx := by
    have h1 : mextDeriv 𝓘(ℝ, ℝ) (G S) x = mextDeriv 𝓘(ℝ, ℝ) (fun _ : ℝ => cst (fn S x)) x :=
      mextDeriv_congr ((fn_locally S hx).mono fun z hz => congrArg cst hz)
    rw [h1, mextDeriv_eq_extDeriv]
    simp only [extDeriv, fderiv_fun_const]
    exact map_zero (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ ℝ ℂ)
  norm_le := isFibreForm_abs_one.norm_le
  lintegral_le f hf := by
    refine le_trans (le_of_eq ?_) (isFibreForm_abs_one.lintegral_le f hf)
    refine setLIntegral_congr_fun isOpen_sheets.measurableSet fun x hx => ?_
    have h1 : formNorm (V := TangentSpace 𝓘(ℝ, ℝ) x) (G S x) = 1 :=
      (formNorm_of_isEmpty _).trans (norm_fn S hx)
    have h2 : formNorm (V := TangentSpace 𝓘(ℝ, ℝ) x) (FormExamples.const ℝ 1) = 1 :=
      (formNorm_of_isEmpty _).trans norm_one
    exact congrArg (fun t : ℝ => f |x| * ‖t‖ₑ ^ 2) (h1.trans h2.symm)
  proper K hK hKc := by
    obtain ⟨K', h1, h2, -⟩ := isFibreForm_abs_one.proper K hK hKc
    refine ⟨(fun x : ℝ => |x|) ⁻¹' K, fun x hx => hK hx, ?_, fun x _ hx hx' => absurd hx hx'⟩
    refine Metric.isCompact_of_isClosed_isBounded (hKc.isClosed.preimage continuous_abs) ?_
    exact (Metric.isBounded_Icc (-2 : ℝ) 2).subset fun x hx => abs_le.1 (hK hx).2.le

/-- The orientation of the line. -/
noncomputable def ori : Orientation ℝ ℝ (Fin (finrank ℝ ℝ)) :=
  ((OrthonormalBasis.singleton (Fin 1) ℝ).reindex
    (finCongr (finrank_self ℝ).symm)).toBasis.orientation

/-- The coefficient of a complex form of top degree on the line. -/
theorem formStar_line {m : ℕ} (hm : m = finrank ℝ ℝ) (ω : ℝ → ℝ [⋀^Fin m]→L[ℝ] ℂ) (x : ℝ) :
    formStar (I := 𝓘(ℝ, ℝ)) (ManifoldOrientation.const ori).toFun (zero_add _)
      (mcastDegree hm ω) x 0 = (volForm ori (fun _ => 1) : ℂ) * ω x fun _ => 1 := by
  obtain ⟨b, hb⟩ : ∃ b : OrthonormalBasis (Fin (finrank ℝ ℝ)) ℝ ℝ,
      (b : Fin (finrank ℝ ℝ) → ℝ) = fun _ => 1 :=
    ⟨(OrthonormalBasis.singleton (Fin 1) ℝ).reindex (finCongr (finrank_self ℝ).symm),
      funext fun i => by simp⟩
  have h1 : (formStar (I := 𝓘(ℝ, ℝ)) (ManifoldOrientation.const ori).toFun (zero_add _)
      (mcastDegree hm ω) x : ℝ [⋀^Fin 0]→L[ℝ] ℂ) =
        hodgeStar ori (zero_add _) (castDegree hm (ω x)) :=
    formStar_tangentSpace ori (zero_add _) (mcastDegree hm ω) x
  refine (congrArg (fun α : ℝ [⋀^Fin 0]→L[ℝ] ℂ => α 0) h1).trans ?_
  have h2 : ∀ {n : ℕ} (h : m = n), castDegree h (ω x) (fun _ => (1 : ℝ)) = ω x fun _ => 1 :=
    fun h => by subst h; rfl
  refine (hodgeStar_top_apply ori (zero_add _) _ b 0).trans ?_
  rw [hb, Complex.real_smul]
  exact congrArg ((volForm ori (fun _ => 1) : ℂ) * ·) (h2 hm)

/-- `∫ f(|x|) g(x)` for a function `g` that is `a` on the sheet `x > 0` and `b` on `x < 0`. -/
theorem integral_sheets {f g : ℝ → ℂ} (hf : IntegrableOn f (Ioo (1 : ℝ) 2)) {a b : ℂ}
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

/-- The integral `∫ (y^*ζ ∧ G₁) ∧ G` for functions `G₁`, `G` whose product is `a` on the sheet
`x > 0` and `-b` on the sheet `x < 0`: there `y^*` changes the sign of `dv`. -/
theorem integral_covering {g₁ g : ℝ → ℂ} {a b : ℂ} (ha : ∀ x, 0 < x → g₁ x * g x = a)
    (hb : ∀ x < 0, g₁ x * g x = -b) {m : ℕ} (hm : m = 1) (hd : 0 + (0 + m) = finrank ℝ ℝ)
    (hp : m = finrank ℝ ℝ) {ζ : ℝ → ℝ [⋀^Fin m]→L[ℝ] ℂ}
    (hζ : IsTestForm 𝓘(ℝ, ℝ) (Ioo (1 : ℝ) 2) ζ) :
    ∫ x in sheets, formStar (I := 𝓘(ℝ, ℝ)) (ManifoldOrientation.const ori).toFun (zero_add _)
      (mcastDegree hd (mwedge (mwedge (mpullbackForm 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun x : ℝ => |x|) ζ)
        fun x => cst (g₁ x)) fun x => cst (g x))) x 0 ∂riemannianVolume 𝓘(ℝ, ℝ) ℝ =
      (a + b) * ∫ v in Ioo (1 : ℝ) 2, formStar (I := 𝓘(ℝ, ℝ))
        (ManifoldOrientation.const ori).toFun (zero_add _) (mcastDegree hp ζ) v 0 := by
  have hc : Continuous fun v => ζ v fun _ => (1 : ℝ) := by
    have h1 := (contMDiffFormOn_iff_contDiffOn isOpen_univ (by simp)).1 hζ.contMDiffFormOn
    exact (ContinuousAlternatingMap.apply ℝ ℝ ℂ fun _ => 1).continuous.comp
      (contDiffOn_univ.1 h1).continuous
  have hi : IntegrableOn (fun v => (volForm ori (fun _ => 1) : ℂ) * ζ v fun _ => (1 : ℝ))
      (Ioo (1 : ℝ) 2) :=
    ((continuous_const.mul hc).integrableOn_Icc (a := 1) (b := 2)).mono_set Ioo_subset_Icc_self
  have h2 : ∀ x ∈ sheets, formStar (I := 𝓘(ℝ, ℝ)) (ManifoldOrientation.const ori).toFun
      (zero_add _) (mcastDegree hd (mwedge (mwedge (mpullbackForm 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ)
        (fun x : ℝ => |x|) ζ) fun x => cst (g₁ x)) fun x => cst (g x))) x 0 =
          (fun v => (volForm ori (fun _ => 1) : ℂ) * ζ v fun _ => (1 : ℝ)) |x| *
            (sg x * (g₁ x * g x)) := fun x hx => by
    refine (formStar_line hd _ x).trans ?_
    have h3 : (mwedge (mwedge (mpullbackForm 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun x : ℝ => |x|) ζ)
        fun x => cst (g₁ x)) (fun x => cst (g x)) x : ℝ [⋀^Fin _]→L[ℝ] ℂ) (fun _ => 1) =
          (mpullbackForm 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun x : ℝ => |x|) ζ x : ℝ [⋀^Fin _]→L[ℝ] ℂ)
            (fun _ => 1) * g₁ x * g x := by
      refine (wedge_zero_right_apply (E := ℝ) _ (cst (g x)) _).trans ?_
      refine congrArg (· * g x) ?_
      exact wedge_zero_right_apply (E := ℝ) _ (cst (g₁ x)) _
    have h4 : (mpullbackForm 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun x : ℝ => |x|) ζ x : ℝ [⋀^Fin _]→L[ℝ] ℂ)
        (fun _ => 1) = sg x * ζ |x| fun _ => 1 := by
      have h5 := (ζ |x|).map_smul_univ (fun _ : Fin m => (SignType.sign x : ℝ)) fun _ => (1 : ℝ)
      refine ((congrArg (ζ |x|) (funext fun _ => ?_)).trans h5).trans ?_
      · exact (mvfderiv_abs hx 1).trans (by simp)
      · subst hm
        simp [sg]
    refine (congrArg ((volForm ori (fun _ => 1) : ℂ) * ·)
      (h3.trans (congrArg (· * g₁ x * g x) h4))).trans ?_
    ring
  rw [riemannianVolume_eq_volume, setIntegral_congr_fun isOpen_sheets.measurableSet h2,
    integral_sheets hi (a := a) (b := b) (fun x hx => by rw [ha x hx, sg_pos hx, one_mul])
      fun x hx => by rw [hb x hx, sg_neg hx]; ring]
  exact congrArg _ (integral_congr_ae (Eventually.of_forall fun v => (formStar_line hp ζ v).symm))

/-- The square of each of the two functions is 1. -/
theorem fn_mul_self (S : Bool) {x : ℝ} (hx : x ≠ 0) : fn S x * fn S x = 1 := by
  cases S
  · rcases lt_or_gt_of_ne hx with h | h
    · change sg x * sg x = 1
      rw [sg_neg h]; norm_num
    · change sg x * sg x = 1
      rw [sg_pos h]; norm_num
  · exact one_mul 1

/-- The product of the two functions is `sg`. -/
theorem fn_mul_not (S : Bool) (x : ℝ) : fn S x * fn (!S) x = sg x := by
  cases S
  · exact mul_one _
  · exact one_mul _

/-- **Two forms on the covering**: all hypotheses of `IsFibreBasis` hold, with `g_S = 2`. -/
theorem isFibreBasis : IsFibreBasis 𝓘(ℝ, ℝ) O (Ioo (1 : ℝ) 2) (fun x : ℝ => |x|)
    (d := fun _ : Bool => 0) (d' := fun _ : Bool => 0) G (fun S => G (!S))
    (ManifoldOrientation.const ori).toFun ori (fun _ => 2) 2 1 where
  degree _ := by simp
  fib S := isFibreForm S
  fib' S := isFibreForm (!S)
  ori := (ManifoldOrientation.const ori).isOrientationOn.mono (subset_univ _)
    isOpen_sheets
  ne_zero _ := two_ne_zero
  int_self S l p hp hd ζ hζ := by
    refine (integral_covering (g₁ := fn S) (g := fn (!S)) (a := 1) (b := 1) (fun x hx => ?_)
      (fun x hx => ?_) (by simpa using hp) hd hp hζ).trans ?_
    · rw [fn_mul_not, sg_pos hx]
    · rw [fn_mul_not, sg_neg hx]
    · norm_num
  int_ne S S' hS m hd ζ hζ := by
    obtain rfl : S' = !S := by cases S <;> cases S' <;> simp_all
    have hm : m = finrank ℝ ℝ := by simpa using hd
    refine (integral_covering (g₁ := fn S) (g := fn (! !S)) (a := 1) (b := -1) (fun x hx => ?_)
      (fun x hx => ?_) (by simpa using hm) hd hm hζ).trans ?_
    · rw [Bool.not_not, fn_mul_self S hx.ne']
    · rw [Bool.not_not, fn_mul_self S hx.ne, neg_neg]
    · rw [add_neg_cancel, zero_mul]

/-- A mean on the interval `(1, 2)`. -/
theorem exists_isConvexMean : ∃ (μ : Measure ℝ) (K : Set ℝ) (S₀ R₀ : ℝ≥0),
    IsConvexMean μ (Ioo (1 : ℝ) 2) K S₀ R₀ :=
  ⟨_, _, _, 1, isConvexMean_cond isOpen_Ioo (convex_Ioo 1 2)
    (isCompact_Icc (a := 5 / 4) (b := 7 / 4))
    (fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩) (by rw [Real.volume_Icc]; norm_num)
    fun x hx y hy => by
      rw [Real.norm_eq_abs, NNReal.coe_one, abs_le]
      constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]⟩

/-- **The operators for the covering**: the closed elements `v_1 G_1 + v_2 G_2` have the
coefficients `v`, so they form a space of dimension two; and `Π u`, for a closed `u`, is such an
element up to a differential. -/
theorem closed_example : ∃ (inc : (Bool → ℂ) →ₗ[ℂ] aForms 𝓘(ℝ, ℝ) ℂ ℂ O)
    (coef : aForms 𝓘(ℝ, ℝ) ℂ ℂ O →ₗ[ℂ] (Bool → ℂ)), (∀ v, coef (inc v) = v) ∧
      (∀ v, (cx 𝓘(ℝ, ℝ) ℂ ℂ O).d (inc v) = 0) ∧ (∀ v, isFibreBasis.proj (inc v) = inc v) ∧
        ∀ u, (cx 𝓘(ℝ, ℝ) ℂ ℂ O).d u = 0 →
          ∃ w, isFibreBasis.proj u = inc (coef u) + (cx 𝓘(ℝ, ℝ) ℂ ℂ O).d w := by
  obtain ⟨μ, K, S₀, R₀, hm⟩ := exists_isConvexMean
  refine ⟨isFibreBasis.inc hm, isFibreBasis.coef hm, isFibreBasis.coef_inc hm,
    isFibreBasis.d_inc hm, isFibreBasis.proj_inc hm, fun u hu => ⟨isFibreBasis.prim hm u, ?_⟩⟩
  have h1 := isFibreBasis.proj_sub_inc hm u
  rw [hu, map_zero, add_zero] at h1
  rw [← h1, add_sub_cancel]

end LeanBridge.Collation.Covering
