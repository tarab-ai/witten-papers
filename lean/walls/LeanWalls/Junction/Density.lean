/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Analysis.BlowUp
import Geomlib.Analysis.SmoothApprox
import LeanWalls.Junction.Associative
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Three walls that meet: monotonicity of the area of an associative immersion

Context: pure mathematics (minimal submanifolds of dimension 3 in `ℝ⁷`, the monotonicity formula).
Paper: `papers/junction/junction.tex`, the proof of Theorem 5.8 (label `t:C`), where the formula
is quoted.

Let `F : ℝ × T² → ℝ⁷` be an immersion with associative tangent spaces, `F → 0` for `t → -∞`,
`|F| → ∞` for `t → ∞`, and let `g` be a smooth cut-off.

* `tangential_le`, `div_phi`: the two pointwise facts. The field
  `W = (φ(F, F₁, F₂), φ(F, F₂, F_t), φ(F, F_t, F₁))` has the divergence `3 φ(F_t, F₁, F₂)`, and
  `Σ ⟪F, F_i⟫ W^i = |F^T|² φ(F_t, F₁, F₂)` with the tangential part `F^T` of `F`.
* `slab_div`: the divergence theorem for `u W` on a slab. `F` need only be of class `C¹`: for smooth
  `F` it follows from `div_phi`, and both sides are continuous for `C¹` convergence.
* `weight_mono`: `r⁻³ ∫ g(|F|/r) dvol` is monotone in `r`.
* `tendsto_end`: the limit of this function at an end on which `F = e^t y` with `|y| → 1`.
* `tendsto_zero`: the contribution of a zero of `F` for `r → 0` is that of a plane.

Differences to the paper: the paper quotes the formula for stationary varifolds; here it is proved
for these immersions, from `d(ι_E φ) = 3 φ`, with a smooth cut-off.
-/

open MeasureTheory Filter Set Metric
open scoped Topology ComplexConjugate ContDiff RealInnerProductSpace

namespace Junction

/-! ### Algebra: the tangential part -/

theorem cross_brk (a b c : E7) : cross a (brk a b c) =
    ⟪a, a⟫ • cross b c - phi a b c • a + ⟪a, b⟫ • cross c a + ⟪a, c⟫ • cross a b := by
  have h1 : cross a (-cross a (cross b c)) = -cross a (cross a (cross b c)) := by
    rw [← neg_one_smul ℝ, cross_smul_right, neg_one_smul]
  have h2 : cross a (-(⟪a, b⟫ • c)) = -(⟪a, b⟫ • cross a c) := by
    rw [← neg_one_smul ℝ, cross_smul_right, cross_smul_right, neg_one_smul]
  rw [brk, sub_eq_add_neg, cross_add_right, cross_add_right, h1, h2, cross_cross_self,
    cross_smul_right, ← real_inner_comm a (cross b c), inner_cross, ← phi_cycl, cross_comm a c]
  module

theorem gram3_cycl (a b c : E7) : gram3 a b c = gram3 b c a := by
  rw [gram3_eq, gram3_eq, real_inner_comm a b, real_inner_comm a c]
  ring

/-- For an associative plane with the basis `a, b, c` and `J = φ (a, b, c)`: the vector
`u = φ(v, b, c) a + φ(v, c, a) b + φ(v, a, b) c` is `J` times the orthogonal projection of `v`, so
`J ⟪v, u⟫ ≤ J² |v|²`. -/
theorem tangential_le {a b c : E7} (h : phi a b c ^ 2 = gram3 a b c) (v : E7) :
    phi a b c * (⟪v, a⟫ * phi v b c + ⟪v, b⟫ * phi v c a + ⟪v, c⟫ * phi v a b) ≤
      phi a b c ^ 2 * ⟪v, v⟫ := by
  -- the products of `u` with `a`, `b`, `c`
  have key {a b c : E7} (h : phi a b c ^ 2 = gram3 a b c) :
      phi v b c * ⟪a, a⟫ + phi v c a * ⟪b, a⟫ + phi v a b * ⟪c, a⟫ = phi a b c * ⟪v, a⟫ := by
    have h1 := cross_brk a b c
    have h0 : cross a 0 = 0 := by simpa using cross_smul_right 0 a 0
    rw [(brk_eq_zero_iff a b c).2 h, h0] at h1
    have h2 := congrArg (fun w => ⟪w, v⟫) h1
    simp only [inner_zero_left, inner_add_left, inner_sub_left, real_inner_smul_left,
      inner_cross] at h2
    rw [phi_cycl v b c, phi_cycl v c a, phi_cycl v a b, real_inner_comm a b, real_inner_comm a c,
      real_inner_comm a v]
    linarith
  have hb : phi b c a ^ 2 = gram3 b c a := by rw [← phi_cycl, ← gram3_cycl, h]
  have hc : phi c a b ^ 2 = gram3 c a b := by rw [← phi_cycl, ← gram3_cycl, hb]
  have ka := key h
  have kb := key hb
  have kc := key hc
  rw [← phi_cycl a b c] at kb
  rw [← phi_cycl b c a, ← phi_cycl a b c] at kc
  set J := phi a b c
  set q := ⟪v, a⟫ * phi v b c + ⟪v, b⟫ * phi v c a + ⟪v, c⟫ * phi v a b with hq
  let u : E7 := phi v b c • a + phi v c a • b + phi v a b • c
  have h1 : ⟪v, u⟫ = q := by
    simp only [u, inner_add_right, real_inner_smul_right]; ring
  have h2 : ⟪u, u⟫ = J * q := by
    simp only [u, inner_add_left, inner_add_right, real_inner_smul_right, real_inner_smul_left]
    linear_combination phi v b c * ka + phi v c a * kb + phi v a b * kc
  have h3 := real_inner_mul_inner_self_le v u
  rw [h1, h2] at h3
  have h4 : 0 ≤ J * q := h2 ▸ real_inner_self_nonneg
  rcases h4.eq_or_lt with h5 | h5
  · rw [← h5]
    exact mul_nonneg (sq_nonneg _) real_inner_self_nonneg
  · refine le_of_mul_le_mul_right ?_ h5
    nlinarith [mul_le_mul_of_nonneg_left h3 (sq_nonneg J)]

/-! ### The product rule for `φ` and the divergence -/

/-- The cross product as a continuous bilinear map. -/
noncomputable def crossL : E7 →L[ℝ] E7 →L[ℝ] E7 :=
  LinearMap.mkContinuous₂ (LinearMap.mk₂ ℝ cross cross_add_left cross_smul_left cross_add_right
    cross_smul_right) 1 fun a b => by simpa using norm_cross_le a b

theorem crossL_apply (a b : E7) : crossL a b = cross a b := rfl

section product

variable {a b c : ℝ × E2 → E7} {p : ℝ × E2}

theorem contDiff_phi {m : ℕ∞} (ha : ContDiff ℝ m a) (hb : ContDiff ℝ m b) (hc : ContDiff ℝ m c) :
    ContDiff ℝ m fun p => phi (a p) (b p) (c p) := by
  simp only [← inner_cross, ← crossL_apply]
  exact ((crossL.contDiff.comp ha).clm_apply hb).inner ℝ hc

theorem continuous_phi {X : Type*} [TopologicalSpace X] {a b c : X → E7} (ha : Continuous a)
    (hb : Continuous b) (hc : Continuous c) : Continuous fun x => phi (a x) (b x) (c x) := by
  simp only [← inner_cross, ← crossL_apply]
  exact ((crossL.continuous.comp ha).clm_apply hb).inner hc

theorem pd_phi (ha : DifferentiableAt ℝ a p) (hb : DifferentiableAt ℝ b p)
    (hc : DifferentiableAt ℝ c p) (i : Fin 3) : pd i (fun p => phi (a p) (b p) (c p)) p =
      phi (pd i a p) (b p) (c p) + phi (a p) (pd i b p) (c p) + phi (a p) (b p) (pd i c p) := by
  have h1 := (crossL.hasFDerivAt_of_bilinear ha.hasFDerivAt hb.hasFDerivAt).inner ℝ hc.hasFDerivAt
  simp only [← inner_cross, ← crossL_apply]
  rw [pd, h1.fderiv]
  simp [pd, -WithLp.prod_inner_apply, inner_add_left]
  ring

/-- `d(ι_E φ) = 3 φ`: the divergence of the vector field `(φ(F, F₁, F₂), φ(F, F₂, F_t),
φ(F, F_t, F₁))`. -/
theorem div_phi {F : ℝ × E2 → E7} (hF : ContDiff ℝ 2 F) (p : ℝ × E2) :
    pd 0 (fun p => phi (F p) (pd 1 F p) (pd 2 F p)) p
      + pd 1 (fun p => phi (F p) (pd 2 F p) (pd 0 F p)) p
      + pd 2 (fun p => phi (F p) (pd 0 F p) (pd 1 F p)) p =
      3 * phi (pd 0 F p) (pd 1 F p) (pd 2 F p) := by
  have d1 (k) : DifferentiableAt ℝ (pd k F) p :=
    (contDiff_pd (m := 1) hF k).differentiable one_ne_zero p
  have d2 : DifferentiableAt ℝ F p := hF.differentiable two_ne_zero p
  rw [pd_phi d2 (d1 1) (d1 2), pd_phi d2 (d1 2) (d1 0), pd_phi d2 (d1 0) (d1 1),
    pd_pd_comm hF 1 0, pd_pd_comm hF 2 0, pd_pd_comm hF 2 1]
  have h1 (a b c : E7) : phi a b c = -phi a c b := by
    rw [phi_cycl, phi_swap, ← phi_cycl]
  rw [h1 (F p) (pd 2 F p) (pd 0 (pd 1 F) p), h1 (F p) (pd 1 (pd 2 F) p) (pd 0 F p),
    h1 (F p) (pd 0 (pd 2 F) p) (pd 1 F p), ← phi_cycl (pd 0 F p) (pd 1 F p) (pd 2 F p),
    phi_cycl (pd 2 F p) (pd 0 F p) (pd 1 F p)]
  ring

end product

/-! ### The cut-off as a function of the square -/

section cutoff

variable {g : ℝ → ℝ}

theorem contDiff_comp_sqrt (hg : ContDiff ℝ ∞ g) (hg1 : ∀ s ≤ 1 / 2, g s = 1) :
    ContDiff ℝ 1 fun u => g (√u) := by
  refine contDiff_iff_contDiffAt.2 fun u => ?_
  rcases lt_or_ge u (1 / 4) with hu | hu
  · refine (contDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hu] with v hv
    refine hg1 _ (Real.sqrt_le_iff.2 ⟨by norm_num, ?_⟩)
    have : v < 1 / 4 := hv
    linarith
  · exact (hg.of_le (by simp)).contDiffAt.comp u (Real.contDiffAt_sqrt (by linarith))

theorem antitone_comp_sqrt (hanti : AntitoneOn g (Ici 0)) : Antitone fun u => g (√u) :=
  fun _ _ h => hanti (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt h)

theorem cutoff_eq {r : ℝ} (hr : 0 < r) {V : Type*} [NormedAddCommGroup V] (v : V) :
    g (‖v‖ / r) = g (√(‖v‖ ^ 2 / r ^ 2)) := by
  rw [← div_pow, Real.sqrt_sq (by positivity)]

end cutoff

/-! ### Integrals over the cell -/

section cell

variable {b : Module.Basis (Fin 2) ℝ E2}

/-- The square `(0, 1]²`. -/
def unitSq : Set (ℝ × ℝ) := Ioc 0 1 ×ˢ Ioc 0 1

theorem measurableSet_unitSq : MeasurableSet unitSq := measurableSet_Ioc.prod measurableSet_Ioc

theorem unitSq_subset : unitSq ⊆ Icc 0 1 ×ˢ Icc 0 1 :=
  prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self

theorem volume_unitSq : volume unitSq = 1 := by
  rw [unitSq, Measure.volume_eq_prod, Measure.prod_prod]; simp

theorem torusMean_eq {f : E2 → ℝ} (hf : Continuous f) :
    torusMean b f = ∫ q in unitSq, f (q.1 • b 0 + q.2 • b 1) := by
  have h1 : Continuous fun q : ℝ × ℝ => f (q.1 • b 0 + q.2 • b 1) := by fun_prop
  rw [unitSq, Measure.volume_eq_prod, setIntegral_prod _ ((h1.continuousOn.integrableOn_compact
    (isCompact_Icc.prod isCompact_Icc)).mono_set unitSq_subset), torusMean,
    intervalIntegral.integral_of_le zero_le_one]
  simp only [intervalIntegral.integral_of_le (zero_le_one' ℝ)]

theorem slabInt_eq_setIntegral {f : ℝ × E2 → ℝ} (hf : Continuous f) {t₀ t₁ : ℝ} (h : t₀ ≤ t₁) :
    slabInt b t₀ t₁ f = ∫ q in Ioc t₀ t₁ ×ˢ unitSq, f (q.1, q.2.1 • b 0 + q.2.2 • b 1) := by
  have h1 : Continuous fun q : ℝ × ℝ × ℝ => f (q.1, q.2.1 • b 0 + q.2.2 • b 1) := by fun_prop
  rw [Measure.volume_eq_prod, setIntegral_prod _ ((h1.continuousOn.integrableOn_compact
    (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))).mono_set
      (prod_mono Ioc_subset_Icc_self unitSq_subset)), slabInt, intervalIntegral.integral_of_le h]
  exact integral_congr_ae (.of_forall fun s => torusMean_eq (by fun_prop))

theorem torusMean_mono {f f' : E2 → ℝ} (hf : Continuous f) (hf' : Continuous f')
    (h : ∀ x, f x ≤ f' x) : torusMean b f ≤ torusMean b f' := by
  have h1 {f : E2 → ℝ} (hf : Continuous f) : IntegrableOn (fun q : ℝ × ℝ =>
      f (q.1 • b 0 + q.2 • b 1)) unitSq :=
    ((show Continuous fun q : ℝ × ℝ => f (q.1 • b 0 + q.2 • b 1) by
      fun_prop).continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
        unitSq_subset
  rw [torusMean_eq hf, torusMean_eq hf']
  exact integral_mono (h1 hf) (h1 hf') fun q => h _

theorem torusMean_const (c : ℝ) : torusMean b (fun _ => c) = c := by simp [torusMean]

theorem torusMean_const_mul (c : ℝ) (f : E2 → ℝ) :
    torusMean b (fun x => c * f x) = c * torusMean b f := by
  simp only [torusMean, intervalIntegral.integral_const_mul]

theorem abs_torusMean_le {f : E2 → ℝ} (hf : Continuous f) {K : ℝ} (h : ∀ x, |f x| ≤ K) :
    |torusMean b f| ≤ K := by
  refine abs_le.2 ⟨?_, ?_⟩
  · rw [← torusMean_const (b := b) (-K)]
    exact torusMean_mono continuous_const hf fun x => (abs_le.1 (h x)).1
  · rw [← torusMean_const (b := b) K]
    exact torusMean_mono hf continuous_const fun x => (abs_le.1 (h x)).2

theorem slabInt_mono {f f' : ℝ × E2 → ℝ} (hf : Continuous f) (hf' : Continuous f') {t₀ t₁ : ℝ}
    (ht : t₀ ≤ t₁) (h : ∀ p, f p ≤ f' p) : slabInt b t₀ t₁ f ≤ slabInt b t₀ t₁ f' :=
  intervalIntegral.integral_mono ht ((continuous_torusMean hf).intervalIntegrable _ _)
    ((continuous_torusMean hf').intervalIntegrable _ _) fun _ =>
      torusMean_mono (by fun_prop) (by fun_prop) fun _ => h _

theorem slabInt_const_mul (c : ℝ) (f : ℝ × E2 → ℝ) (t₀ t₁ : ℝ) :
    slabInt b t₀ t₁ (fun p => c * f p) = c * slabInt b t₀ t₁ f := by
  simp only [slabInt, torusMean_const_mul, intervalIntegral.integral_const_mul]

/-- Differentiation of an integral over a slab with respect to a parameter. -/
theorem hasDerivAt_slabInt {f f' : ℝ → ℝ × E2 → ℝ} {r₀ t₀ t₁ : ℝ} (hr : 0 < r₀) (ht : t₀ ≤ t₁)
    (hf : ContinuousOn (Function.uncurry f) (Ioi 0 ×ˢ univ))
    (hf' : ContinuousOn (Function.uncurry f') (Ioi 0 ×ˢ univ))
    (h : ∀ r > 0, ∀ p, HasDerivAt (fun r => f r p) (f' r p) r) :
    HasDerivAt (fun r => slabInt b t₀ t₁ (f r)) (slabInt b t₀ t₁ (f' r₀)) r₀ := by
  obtain ⟨K, hK, hsub⟩ : ∃ K : Set (ℝ × ℝ × ℝ), IsCompact K ∧ Ioc t₀ t₁ ×ˢ unitSq ⊆ K :=
    ⟨_, isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc),
      prod_mono Ioc_subset_Icc_self unitSq_subset⟩
  let P : ℝ × ℝ × ℝ → ℝ × E2 := fun q => (q.1, q.2.1 • b 0 + q.2.2 • b 1)
  have hP : Continuous P := by fun_prop
  have hc (r : ℝ) (hr : 0 < r) {g : ℝ → ℝ × E2 → ℝ}
      (hg : ContinuousOn (Function.uncurry g) (Ioi 0 ×ˢ univ)) : Continuous (g r) :=
    continuousOn_univ.1 (hg.comp (f := fun p => (r, p)) (by fun_prop) fun p _ => ⟨hr, mem_univ _⟩)
  have hm : ContinuousOn (fun q : ℝ × ℝ × ℝ × ℝ => (q.1, P q.2)) (Ioi 0 ×ˢ K) := by fun_prop
  have hm' : MapsTo (fun q : ℝ × ℝ × ℝ × ℝ => (q.1, P q.2)) (Ioi 0 ×ˢ K) (Ioi 0 ×ˢ univ) :=
    fun q hq => ⟨hq.1, mem_univ _⟩
  have h1 (r : ℝ) (hr : 0 < r) (q : ℝ × ℝ × ℝ) :
      fderiv ℝ (fun r => f r (P q)) r = ContinuousLinearMap.toSpanSingleton ℝ (f' r (P q)) :=
    (h r hr (P q)).hasFDerivAt.fderiv
  have hL := (ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ) (E := ℝ)).continuous
  have h2 := (hasFDerivAt_integral_of_continuousOn_fderiv_of_t2Space (μ := volume)
    (F := fun r q => f r (P q)) (Ioi_mem_nhds hr) hK
    ((measure_mono hsub).trans_lt hK.measure_lt_top).ne hsub (hf.comp hm hm')
    (fun q _ r hr => (h r hr (P q)).differentiableAt.differentiableWithinAt)
    ((hL.comp_continuousOn (hf'.comp hm hm')).congr fun q hq => h1 q.1 hq.1 q.2)).hasDerivAt
  simp only [h1 r₀ hr] at h2
  have h3 : Continuous fun q => ContinuousLinearMap.toSpanSingleton ℝ (f' r₀ (P q)) :=
    hL.comp ((hc r₀ hr hf').comp hP)
  rw [ContinuousLinearMap.integral_apply
    ((h3.continuousOn.integrableOn_compact hK).mono_set hsub)] at h2
  simp only [ContinuousLinearMap.toSpanSingleton_apply, one_smul] at h2
  rw [← slabInt_eq_setIntegral (hc r₀ hr hf') ht] at h2
  refine h2.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hr] with r hr
  exact slabInt_eq_setIntegral (hc r hr hf) ht

/-- An integral over the torus depends continuously on a parameter. -/
theorem continuous_torusMean_param {X : Type*} [TopologicalSpace X] {f : X → E2 → ℝ}
    (hf : Continuous (Function.uncurry f)) : Continuous fun x => torusMean b (f x) := by
  have h1 : Continuous fun q : (X × ℝ) × ℝ => f q.1.1 (q.1.2 • b 0 + q.2 • b 1) :=
    hf.comp (f := fun q : (X × ℝ) × ℝ => (q.1.1, q.1.2 • b 0 + q.2 • b 1)) (by fun_prop)
  exact continuous_inner_int (continuous_inner_int h1)

/-- An integral over a slab depends continuously on a parameter. -/
theorem continuous_slabInt_param {X : Type*} [TopologicalSpace X] {f : X → ℝ × E2 → ℝ}
    (hf : Continuous (Function.uncurry f)) (t₀ t₁ : ℝ) :
    Continuous fun x => slabInt b t₀ t₁ (f x) := by
  have h1 : Continuous fun q : X × ℝ => torusMean b fun z => f q.1 (q.2, z) :=
    continuous_torusMean_param (f := fun (q : X × ℝ) z => f q.1 (q.2, z))
      (hf.comp (f := fun q : (X × ℝ) × E2 => (q.1.1, (q.1.2, q.2))) (by fun_prop))
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun x s => torusMean b fun z => f x (s, z)) h1 t₀ t₁

end cell

/-! ### The monotonicity formula -/

section monotonicity

variable {F : ℝ × E2 → E7}

/-- `φ` of the three partial derivatives. -/
noncomputable def jac (F : ℝ × E2 → E7) (p : ℝ × E2) : ℝ := phi (pd 0 F p) (pd 1 F p) (pd 2 F p)

/-- The volume density of `F`. -/
noncomputable def volDens (F : ℝ × E2 → E7) (p : ℝ × E2) : ℝ :=
  √(gram3 (pd 0 F p) (pd 1 F p) (pd 2 F p))

theorem abs_phi_le (a b c : E7) : |phi a b c| ≤ ‖a‖ * ‖b‖ * ‖c‖ := by
  rw [← inner_cross]
  exact (abs_real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right (norm_cross_le _ _) (norm_nonneg _))

theorem continuous_jac (hF : ContDiff ℝ 1 F) : Continuous (jac F) :=
  continuous_phi (continuous_pd hF 0) (continuous_pd hF 1) (continuous_pd hF 2)

theorem continuous_gram3 {X : Type*} [TopologicalSpace X] {a b c : X → E7} (ha : Continuous a)
    (hb : Continuous b) (hc : Continuous c) : Continuous fun x => gram3 (a x) (b x) (c x) := by
  simp only [gram3_eq]
  have h (a b : X → E7) (ha : Continuous a) (hb : Continuous b) :
      Continuous fun x => ⟪a x, b x⟫ := ha.inner hb
  have h1 := h a a ha ha
  have h2 := h b b hb hb
  have h3 := h c c hc hc
  have h4 := h a b ha hb
  have h5 := h b c hb hc
  have h6 := h a c ha hc
  fun_prop

theorem continuous_volDens (hF : ContDiff ℝ 1 F) : Continuous (volDens F) :=
  (continuous_gram3 (continuous_pd hF 0) (continuous_pd hF 1) (continuous_pd hF 2)).sqrt

/-- `φ` has a constant sign on the tangent spaces. -/
theorem exists_sign (hF : ContDiff ℝ 1 F) (h : IsAssociativeImmersion F) :
    ∃ s : ℝ, s ^ 2 = 1 ∧ ∀ p, volDens F p = s * jac F p := by
  have hc := continuous_jac hF
  have h0 (p) : jac F p ≠ 0 := fun h1 => by
    have h2 := gram3_pos (h p).1
    rw [← (h p).2] at h2
    change 0 < jac F p ^ 2 at h2
    simp [h1] at h2
  have h1 (p) : volDens F p = |jac F p| := by
    rw [volDens, ← (h p).2, Real.sqrt_sq_eq_abs]; rfl
  have h2 : (∀ p, 0 < jac F p) ∨ ∀ p, jac F p < 0 := by
    by_contra! h3
    obtain ⟨⟨p, hp⟩, q, hq⟩ := h3
    obtain ⟨z, -, hz⟩ := isPreconnected_univ.intermediate_value (mem_univ p) (mem_univ q)
      hc.continuousOn ⟨hp, hq⟩
    exact h0 z hz
  rcases h2 with h2 | h2
  · exact ⟨1, by norm_num, fun p => by rw [h1, abs_of_pos (h2 p), one_mul]⟩
  · exact ⟨-1, by norm_num, fun p => by rw [h1, abs_of_neg (h2 p), neg_one_mul]⟩

theorem pd_mul {u w : ℝ × E2 → ℝ} {p : ℝ × E2} (hu : DifferentiableAt ℝ u p)
    (hw : DifferentiableAt ℝ w p) (i : Fin 3) :
    pd i (fun p => u p * w p) p = pd i u p * w p + u p * pd i w p := by
  rw [pd, fderiv_fun_mul hu hw]
  simp [pd]; ring

/-- The divergence theorem for `u (φ(F, F₁, F₂), φ(F, F₂, F_t), φ(F, F_t, F₁))` on a slab, for a map
of class `C²`. -/
private theorem slab_div_two (hF : ContDiff ℝ 2 F) (hper : ∀ k p, F (p + (0, latT k)) = F p)
    {u : ℝ × E2 → ℝ} (hu : ContDiff ℝ 1 u) (huper : ∀ k p, u (p + (0, latT k)) = u p)
    (t₀ t₁ : ℝ) :
    slabInt latT t₀ t₁ (fun p => 3 * (u p * jac F p) +
        (pd 0 u p * phi (F p) (pd 1 F p) (pd 2 F p) + pd 1 u p * phi (F p) (pd 2 F p) (pd 0 F p)
          + pd 2 u p * phi (F p) (pd 0 F p) (pd 1 F p))) =
      torusMean latT (fun x => u (t₁, x) * phi (F (t₁, x)) (pd 1 F (t₁, x)) (pd 2 F (t₁, x)))
        - torusMean latT
          (fun x => u (t₀, x) * phi (F (t₀, x)) (pd 1 F (t₀, x)) (pd 2 F (t₀, x))) := by
  have hp (k : Fin 3) : ContDiff ℝ 1 (pd k F) := contDiff_pd (m := 1) hF k
  have hF1 : ContDiff ℝ 1 F := hF.of_le one_le_two
  have w0 := contDiff_phi (m := 1) hF1 (hp 1) (hp 2)
  have w1 := contDiff_phi (m := 1) hF1 (hp 2) (hp 0)
  have w2 := contDiff_phi (m := 1) hF1 (hp 0) (hp 1)
  have c0 : ContDiff ℝ 1 fun p => u p * phi (F p) (pd 1 F p) (pd 2 F p) := hu.mul w0
  have c1 : ContDiff ℝ 1 fun p => u p * phi (F p) (pd 2 F p) (pd 0 F p) := hu.mul w1
  have c2 : ContDiff ℝ 1 fun p => u p * phi (F p) (pd 0 F p) (pd 1 F p) := hu.mul w2
  have p1 := slabInt_pd_eq_zero (b := latT) t₀ t₁ c1 (fun k p => by
    simp only [hper k p, huper k p, pd_periodic (hper k)]) (i := 1) rfl
  have p2 := slabInt_pd_eq_zero (b := latT) t₀ t₁ c2 (fun k p => by
    simp only [hper k p, huper k p, pd_periodic (hper k)]) (i := 2) rfl
  have key (p : ℝ × E2) : 3 * (u p * jac F p) +
      (pd 0 u p * phi (F p) (pd 1 F p) (pd 2 F p) + pd 1 u p * phi (F p) (pd 2 F p) (pd 0 F p)
        + pd 2 u p * phi (F p) (pd 0 F p) (pd 1 F p)) =
      pd 0 (fun p => u p * phi (F p) (pd 1 F p) (pd 2 F p)) p
        + pd 1 (fun p => u p * phi (F p) (pd 2 F p) (pd 0 F p)) p
        + pd 2 (fun p => u p * phi (F p) (pd 0 F p) (pd 1 F p)) p := by
    have du := hu.differentiable one_ne_zero p
    rw [pd_mul du (w0.differentiable one_ne_zero p), pd_mul du (w1.differentiable one_ne_zero p),
      pd_mul du (w2.differentiable one_ne_zero p), jac]
    linear_combination -(u p) * div_phi hF p
  simp only [key]
  have c01 : Continuous fun p => pd 0 (fun p => u p * phi (F p) (pd 1 F p) (pd 2 F p)) p
      + pd 1 (fun p => u p * phi (F p) (pd 2 F p) (pd 0 F p)) p :=
    (continuous_pd c0 0).add (continuous_pd c1 1)
  rw [slabInt_add t₀ t₁ c01 (continuous_pd c2 2),
    slabInt_add t₀ t₁ (continuous_pd c0 0) (continuous_pd c1 1), p1, p2, add_zero, add_zero]
  exact slabInt_pd_zero t₀ t₁ c0

/-- The pairs of a map and its derivative, with the topology of uniform convergence on compact
sets. -/
private abbrev Jet := C(ℝ × E2, E7) × C(ℝ × E2, ℝ × E2 →L[ℝ] E7)

/-- The divergence theorem for `u (φ(F, F₁, F₂), φ(F, F₂, F_t), φ(F, F_t, F₁))` on a slab, for a map
of class `C¹`: both sides are continuous in the norm of `C¹` on compact sets. -/
theorem slab_div (hF : ContDiff ℝ 1 F) (hper : ∀ k p, F (p + (0, latT k)) = F p)
    {u : ℝ × E2 → ℝ} (hu : ContDiff ℝ 1 u) (huper : ∀ k p, u (p + (0, latT k)) = u p)
    (t₀ t₁ : ℝ) :
    slabInt latT t₀ t₁ (fun p => 3 * (u p * jac F p) +
        (pd 0 u p * phi (F p) (pd 1 F p) (pd 2 F p) + pd 1 u p * phi (F p) (pd 2 F p) (pd 0 F p)
          + pd 2 u p * phi (F p) (pd 0 F p) (pd 1 F p))) =
      torusMean latT (fun x => u (t₁, x) * phi (F (t₁, x)) (pd 1 F (t₁, x)) (pd 2 F (t₁, x)))
        - torusMean latT
          (fun x => u (t₀, x) * phi (F (t₀, x)) (pd 1 F (t₀, x)) (pd 2 F (t₀, x))) := by
  obtain ⟨v, hv, h1, h2, h3⟩ := hF.exists_seq_tendstoLocallyUniformly
  have hv1 (n) : ContDiff ℝ 1 (v n) := contDiff_infty.1 (hv n) 1
  let w : ℕ → Jet := fun n =>
    (⟨v n, (hv n).continuous⟩, ⟨fderiv ℝ (v n), (hv1 n).continuous_fderiv one_ne_zero⟩)
  let w₀ : Jet := (⟨F, hF.continuous⟩, ⟨fderiv ℝ F, hF.continuous_fderiv one_ne_zero⟩)
  have hw : Tendsto w atTop (𝓝 w₀) :=
    (ContinuousMap.tendsto_iff_tendstoLocallyUniformly.2 h1).prodMk_nhds
      (ContinuousMap.tendsto_iff_tendstoLocallyUniformly.2 h2)
  have e0 : Continuous fun q : Jet × (ℝ × E2) => q.1.1 q.2 := by fun_prop
  have e1 (i : Fin 3) : Continuous fun q : Jet × (ℝ × E2) => q.1.2 q.2 (dir i) := by fun_prop
  have eu := hu.continuous
  have ep (i : Fin 3) := continuous_pd hu i
  have c0 : Continuous fun q : Jet × (ℝ × E2) =>
      phi (q.1.1 q.2) (q.1.2 q.2 (dir 1)) (q.1.2 q.2 (dir 2)) := continuous_phi e0 (e1 1) (e1 2)
  have c1 : Continuous fun q : Jet × (ℝ × E2) =>
      phi (q.1.1 q.2) (q.1.2 q.2 (dir 2)) (q.1.2 q.2 (dir 0)) := continuous_phi e0 (e1 2) (e1 0)
  have c2 : Continuous fun q : Jet × (ℝ × E2) =>
      phi (q.1.1 q.2) (q.1.2 q.2 (dir 0)) (q.1.2 q.2 (dir 1)) := continuous_phi e0 (e1 0) (e1 1)
  have c3 : Continuous fun q : Jet × (ℝ × E2) =>
      phi (q.1.2 q.2 (dir 0)) (q.1.2 q.2 (dir 1)) (q.1.2 q.2 (dir 2)) :=
    continuous_phi (e1 0) (e1 1) (e1 2)
  have hl := continuous_slabInt_param (b := latT) (X := Jet) (f := fun w p =>
    3 * (u p * phi (w.2 p (dir 0)) (w.2 p (dir 1)) (w.2 p (dir 2))) +
      (pd 0 u p * phi (w.1 p) (w.2 p (dir 1)) (w.2 p (dir 2)) +
        pd 1 u p * phi (w.1 p) (w.2 p (dir 2)) (w.2 p (dir 0)) +
        pd 2 u p * phi (w.1 p) (w.2 p (dir 0)) (w.2 p (dir 1))))
    ((continuous_const.mul ((eu.comp continuous_snd).mul c3)).add
      (((((ep 0).comp continuous_snd).mul c0).add (((ep 1).comp continuous_snd).mul c1)).add
        (((ep 2).comp continuous_snd).mul c2))) t₀ t₁
  have hr (t : ℝ) := continuous_torusMean_param (b := latT) (X := Jet) (f := fun w x =>
    u (t, x) * phi (w.1 (t, x)) (w.2 (t, x) (dir 1)) (w.2 (t, x) (dir 2)))
    (((eu.comp continuous_snd).mul c0).comp
      (f := fun q : Jet × E2 => (q.1, (t, q.2))) (by fun_prop))
  refine tendsto_nhds_unique ((hl.tendsto w₀).comp hw)
    (((((hr t₁).sub (hr t₀)).tendsto w₀).comp hw).congr fun n => ?_)
  exact (slab_div_two (contDiff_infty.1 (hv n) 2) (fun k => h3 _ (hper k) n) hu huper
    t₀ t₁).symm

/-- The end `t → -∞` contributes a third of the flux through the slice. -/
theorem integral_tail (hF : ContDiff ℝ 1 F) (hper : ∀ k p, F (p + (0, latT k)) = F p) {s : ℝ}
    (hs : ∀ p, volDens F p = s * jac F p) {C t₀ : ℝ}
    (hC : ∀ t ≤ t₀, ∀ x, |phi (F (t, x)) (pd 1 F (t, x)) (pd 2 F (t, x))| ≤ C * Real.exp (3 * t)) :
    IntegrableOn (fun t => torusMean latT fun x => volDens F (t, x)) (Iic t₀) ∧
      3 * ∫ t in Iic t₀, torusMean latT (fun x => volDens F (t, x)) =
        s * torusMean latT (fun x => phi (F (t₀, x)) (pd 1 F (t₀, x)) (pd 2 F (t₀, x))) := by
  have hW : Continuous fun p => phi (F p) (pd 1 F p) (pd 2 F p) :=
    continuous_phi hF.continuous (continuous_pd hF 1) (continuous_pd hF 2)
  let w : ℝ → ℝ := fun t => torusMean latT fun x =>
    phi (F (t, x)) (pd 1 F (t, x)) (pd 2 F (t, x))
  have h1 (t : ℝ) : ∫ t in t..t₀, torusMean latT (fun x => volDens F (t, x)) =
      s / 3 * (w t₀ - w t) := by
    have h2 := slab_div hF hper (u := fun _ => 1) contDiff_const (fun _ _ => rfl) t t₀
    have h3 (i : Fin 3) (p : ℝ × E2) : pd i (fun _ : ℝ × E2 => (1 : ℝ)) p = 0 := by simp [pd]
    simp only [one_mul, h3, zero_mul, add_zero] at h2
    rw [slabInt_const_mul] at h2
    have h4 : ∫ t in t..t₀, torusMean latT (fun x => volDens F (t, x)) =
        s * slabInt latT t t₀ (jac F) := by
      rw [← slabInt_const_mul]
      simp only [hs]
      rfl
    rw [h4]
    linear_combination (s / 3) * h2
  have h2 : Tendsto w atBot (𝓝 0) := by
    have h3 : Tendsto (fun t => C * Real.exp (3 * t)) atBot (𝓝 0) := by
      rw [← mul_zero C]
      exact (Real.tendsto_exp_atBot.comp
        (tendsto_id.const_mul_atBot (by norm_num : (0 : ℝ) < 3))).const_mul C
    refine squeeze_zero_norm' ?_ h3
    filter_upwards [Iic_mem_atBot t₀] with t ht
    exact abs_torusMean_le (f := fun x => phi (F (t, x)) (pd 1 F (t, x)) (pd 2 F (t, x)))
      (hW.comp (Continuous.prodMk_right t)) (hC t ht)
  have h3 : Tendsto (fun t => ∫ t in t..t₀, torusMean latT (fun x => volDens F (t, x))) atBot
      (𝓝 (s / 3 * (w t₀ - 0))) := by
    simp only [h1]
    exact (h2.const_sub _).const_mul _
  have hd := continuous_torusMean (b := latT) (continuous_volDens hF)
  have h0 (t : ℝ) : 0 ≤ torusMean latT fun x => volDens F (t, x) := by
    rw [← torusMean_const (b := latT) 0]
    exact torusMean_mono continuous_const
      ((continuous_volDens hF).comp (Continuous.prodMk_right t)) fun x => Real.sqrt_nonneg _
  have h4 : IntegrableOn (fun t => torusMean latT fun x => volDens F (t, x)) (Iic t₀) := by
    refine integrableOn_Iic_of_intervalIntegral_norm_tendsto _ t₀ (a := id)
      (fun t => (hd.integrableOn_Icc (a := t) (b := t₀)).mono_set Ioc_subset_Icc_self) tendsto_id
      (h3.congr fun t => ?_)
    simp only [Real.norm_of_nonneg (h0 _), id]
  refine ⟨h4, ?_⟩
  have h5 := tendsto_nhds_unique (intervalIntegral_tendsto_integral_Iic t₀ h4 tendsto_id) h3
  rw [h5]
  ring

/-- The part of `F` in the ball of radius `r` has the weight `∫ g(|F|/r) dvol`, `g` a cut-off. -/
noncomputable def weight (g : ℝ → ℝ) (F : ℝ × E2 → E7) (r : ℝ) : ℝ :=
  ∫ t, torusInt fun x => g (‖F (t, x)‖ / r) *
    √(gram3 (pd 0 F (t, x)) (pd 1 F (t, x)) (pd 2 F (t, x)))

/-- If the cut-off is `1` for `t ≤ t₀` and `0` for `t ≥ t₁`. -/
theorem weight_eq (hF : ContDiff ℝ 1 F) {g : ℝ → ℝ} (hg : Continuous g) {r t₀ t₁ : ℝ}
    (ht : t₀ ≤ t₁) (h0 : ∀ t ≤ t₀, ∀ x, g (‖F (t, x)‖ / r) = 1)
    (h1 : ∀ t ≥ t₁, ∀ x, g (‖F (t, x)‖ / r) = 0)
    (hi : IntegrableOn (fun t => torusMean latT fun x => volDens F (t, x)) (Iic t₀)) :
    weight g F r = 8 * Real.pi ^ 2 / √3 *
      ((∫ t in Iic t₀, torusMean latT fun x => volDens F (t, x)) +
        slabInt latT t₀ t₁ fun p => g (‖F p‖ / r) * volDens F p) := by
  have hc : Continuous fun p => g (‖F p‖ / r) * volDens F p :=
    (hg.comp (hF.continuous.norm.div_const r)).mul (continuous_volDens hF)
  let q : ℝ → ℝ := fun t => torusMean latT fun x => g (‖F (t, x)‖ / r) * volDens F (t, x)
  have hq := continuous_torusMean (b := latT) hc
  change Continuous q at hq
  have e0 : EqOn q (fun t => torusMean latT fun x => volDens F (t, x)) (Iic t₀) := fun t ht => by
    simp only [q, h0 t ht, one_mul]
  have e1 : ∀ t ∈ Ioi t₀ \ Ioc t₀ t₁, q t = 0 := fun t ht => by
    have h2 : t₁ ≤ t := by
      by_contra! h3
      exact ht.2 ⟨ht.1, h3.le⟩
    simp only [q, h1 t h2, zero_mul, torusMean_const]
  have i0 : IntegrableOn q (Iic t₀) := hi.congr_fun e0.symm measurableSet_Iic
  have i1 : IntegrableOn q (Ioi t₀) :=
    ((hq.integrableOn_Icc (a := t₀) (b := t₁)).mono_set Ioc_subset_Icc_self).of_forall_sdiff_eq_zero
      measurableSet_Ioi e1
  have h2 : weight g F r = 8 * Real.pi ^ 2 / √3 * ∫ t, q t := by
    rw [← integral_const_mul]; rfl
  rw [h2, ← intervalIntegral.integral_Iic_add_Ioi i0 i1, setIntegral_congr_fun measurableSet_Iic e0,
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Ioc_subset_Ioi_self e1,
    slabInt, intervalIntegral.integral_of_le ht]

theorem pd_cutoff (hF : ContDiff ℝ 1 F) {G : ℝ → ℝ} (hG : ContDiff ℝ 1 G) (r : ℝ) (i : Fin 3)
    (p : ℝ × E2) : pd i (fun p => G (‖F p‖ ^ 2 / r ^ 2)) p =
      2 / r ^ 2 * (deriv G (‖F p‖ ^ 2 / r ^ 2) * ⟪F p, pd i F p⟫) := by
  have h1 := (hF.differentiable one_ne_zero p).hasFDerivAt.norm_sq
  have h2 : HasFDerivAt (fun p => ‖F p‖ ^ 2 / r ^ 2) _ p := h1.mul_const (r ^ 2)⁻¹
  have h3 : HasFDerivAt (fun p => G (‖F p‖ ^ 2 / r ^ 2)) _ p :=
    (hG.differentiable one_ne_zero (‖F p‖ ^ 2 / r ^ 2)).hasDerivAt.comp_hasFDerivAt p h2
  rw [pd, h3.fderiv]
  simp [pd, -WithLp.prod_inner_apply]
  ring

/-- **Monotonicity**, first form: `F` tends to `0` for `t → -∞` and leaves every ball for
`t → ∞`. -/
theorem weight_mono (hF : ContDiff ℝ 1 F) (hper : ∀ k p, F (p + (0, latT k)) = F p)
    (hassoc : IsAssociativeImmersion F) {C c₀ T : ℝ} (hc₀ : 0 < c₀)
    (h1 : ∀ t ≤ -T, ∀ x, ‖F (t, x)‖ ≤ C * Real.exp t)
    (h2 : ∀ t ≤ -T, ∀ x, |phi (F (t, x)) (pd 1 F (t, x)) (pd 2 F (t, x))| ≤ C * Real.exp (3 * t))
    (h3 : ∀ t ≥ T, ∀ x, c₀ * Real.exp t ≤ ‖F (t, x)‖)
    {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hg1 : ∀ s ≤ 1 / 2, g s = 1) (hg0 : ∀ s ≥ 1, g s = 0)
    (hanti : AntitoneOn g (Ici 0)) :
    MonotoneOn (fun r => weight g F r / r ^ 3) (Ioi 0) := by
  obtain ⟨s, hs1, hs⟩ := exists_sign hF hassoc
  have hv (p) : 0 < volDens F p := Real.sqrt_pos.2 (gram3_pos (hassoc p).1)
  let G : ℝ → ℝ := fun u => g (√u)
  have hG : ContDiff ℝ 1 G := contDiff_comp_sqrt hg hg1
  have hG' : Continuous (deriv G) := hG.continuous_deriv le_rfl
  have hGn (u) : deriv G u ≤ 0 := (antitone_comp_sqrt hanti).deriv_nonpos
  let W₀ : ℝ × E2 → ℝ := fun p => phi (F p) (pd 1 F p) (pd 2 F p)
  let Q : ℝ × E2 → ℝ := fun p => ⟪F p, pd 0 F p⟫ * phi (F p) (pd 1 F p) (pd 2 F p)
    + ⟪F p, pd 1 F p⟫ * phi (F p) (pd 2 F p) (pd 0 F p)
    + ⟪F p, pd 2 F p⟫ * phi (F p) (pd 0 F p) (pd 1 F p)
  have hQ (p) : s * Q p ≤ ‖F p‖ ^ 2 * volDens F p := by
    have h4 := tangential_le (hassoc p).2 (F p)
    change jac F p * Q p ≤ jac F p ^ 2 * _ at h4
    rw [real_inner_self_eq_norm_sq] at h4
    have h5 : jac F p = s * volDens F p := by rw [hs, ← mul_assoc, ← sq, hs1, one_mul]
    rw [h5, mul_pow, hs1, one_mul] at h4
    refine le_of_mul_le_mul_left ?_ (hv p)
    linarith
  have hp (k : Fin 3) : Continuous (pd k F) := continuous_pd hF k
  have hQc : Continuous Q :=
    (((hF.continuous.inner (hp 0)).mul (continuous_phi hF.continuous (hp 1) (hp 2))).add
      ((hF.continuous.inner (hp 1)).mul (continuous_phi hF.continuous (hp 2) (hp 0)))).add
      ((hF.continuous.inner (hp 2)).mul (continuous_phi hF.continuous (hp 0) (hp 1)))
  have hvc := continuous_volDens hF
  have hn : ContDiff ℝ 1 fun p => ‖F p‖ ^ 2 := hF.norm_sq ℝ
  intro r₁ hr₁ r₂ hr₂ h12
  have hr₁ : 0 < r₁ := hr₁
  -- the ends of the slab
  obtain ⟨t₀, ht₀, ht₀'⟩ : ∃ t₀ ≤ -T, C * Real.exp t₀ ≤ r₁ / 2 := by
    have h4 : Tendsto (fun t => C * Real.exp t) atBot (𝓝 (C * 0)) :=
      Real.tendsto_exp_atBot.const_mul C
    rw [mul_zero] at h4
    obtain ⟨t, h5, h6⟩ := ((h4.eventually_le_const (half_pos hr₁)).and
      (eventually_le_atBot (-T))).exists
    exact ⟨t, h6, h5⟩
  obtain ⟨t₁, ht₁, ht₁', h01⟩ : ∃ t₁ ≥ T, r₂ ≤ c₀ * Real.exp t₁ ∧ t₀ ≤ t₁ := by
    obtain ⟨t, h5, h6, h7⟩ := (((Real.tendsto_exp_atTop.const_mul_atTop hc₀).eventually_ge_atTop
      r₂).and ((eventually_ge_atTop T).and (eventually_ge_atTop t₀))).exists
    exact ⟨t, h6, h5, h7⟩
  have hC : 0 ≤ C := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (h1 t₀ ht₀ 0))
    (Real.exp_pos _)
  have c0 {r : ℝ} (hr : r ∈ Icc r₁ r₂) (t : ℝ) (ht : t ≤ t₀) (x : E2) : g (‖F (t, x)‖ / r) = 1 := by
    have hr0 := hr₁.trans_le hr.1
    refine hg1 _ ((div_le_iff₀ hr0).2 ?_)
    have h4 := (h1 t (ht.trans ht₀) x).trans
      ((mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ht) hC).trans ht₀')
    linarith [hr.1]
  have c1 {r : ℝ} (hr : r ∈ Icc r₁ r₂) (t : ℝ) (ht : t ≥ t₁) (x : E2) : g (‖F (t, x)‖ / r) = 0 := by
    have hr0 := hr₁.trans_le hr.1
    refine hg0 _ ((one_le_div hr0).2 ?_)
    exact (hr.2.trans ht₁').trans ((mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ht) hc₀.le).trans
      (h3 t (ht₁.trans ht) x))
  obtain ⟨hi, hP⟩ := integral_tail hF hper hs (C := C) (t₀ := t₀)
    fun t ht x => h2 t (ht.trans ht₀) x
  set P := ∫ t in Iic t₀, torusMean latT fun x => volDens F (t, x)
  let M : ℝ → ℝ := fun r => P + slabInt latT t₀ t₁ fun p => G (‖F p‖ ^ 2 / r ^ 2) * volDens F p
  let M' : ℝ → ℝ := fun r => slabInt latT t₀ t₁ fun p =>
    -(2 / r ^ 3) * (deriv G (‖F p‖ ^ 2 / r ^ 2) * (‖F p‖ ^ 2 * volDens F p))
  have hM {r : ℝ} (hr : r ∈ Icc r₁ r₂) : weight g F r = 8 * Real.pi ^ 2 / √3 * M r := by
    rw [weight_eq hF hg.continuous h01 (c0 hr) (c1 hr) hi]
    simp only [cutoff_eq (hr₁.trans_le hr.1), M, G, P]
  have hu (r : ℝ) : ContDiff ℝ 1 fun p => G (‖F p‖ ^ 2 / r ^ 2) := hG.comp (hn.div_const _)
  have hd (r : ℝ) (hr : 0 < r) : HasDerivAt M (M' r) r := by
    have k1 : ContinuousOn (fun q : ℝ × ℝ × E2 => ‖F q.2‖ ^ 2 / q.1 ^ 2) (Ioi 0 ×ˢ univ) :=
      (hn.continuous.comp continuous_snd).continuousOn.div (continuous_fst.pow 2).continuousOn
        fun q hq => (pow_pos hq.1 2).ne'
    refine (hasDerivAt_slabInt (f' := fun r p =>
      -(2 / r ^ 3) * (deriv G (‖F p‖ ^ 2 / r ^ 2) * (‖F p‖ ^ 2 * volDens F p)))
      hr h01 ?_ ?_ fun r hr p => ?_).const_add P
    · exact (hG.continuous.comp_continuousOn k1).mul (hvc.comp continuous_snd).continuousOn
    · refine ContinuousOn.mul ?_ ((hG'.comp_continuousOn k1).mul
        ((hn.continuous.mul hvc).comp continuous_snd).continuousOn)
      exact (continuousOn_const.div (continuous_fst.pow 3).continuousOn
        fun q (hq : q ∈ Ioi (0 : ℝ) ×ˢ univ) => (pow_pos hq.1 3).ne').neg
    · have h4 : HasDerivAt (fun r : ℝ => ‖F p‖ ^ 2 / r ^ 2) (‖F p‖ ^ 2 * (-(2 / r ^ 3))) r := by
        have h5 := ((hasDerivAt_pow 2 r).inv (pow_pos hr 2).ne').const_mul (‖F p‖ ^ 2)
        refine h5.congr_deriv ?_
        rw [show (2 - 1 : ℕ) = 1 from rfl]
        field_simp
        push_cast
        ring
      refine (((hG.differentiable one_ne_zero _).hasDerivAt.comp r h4).mul_const
        (volDens F p)).congr_deriv ?_
      ring
  -- the inequality `3 M ≤ r M'`
  have hle {r : ℝ} (hr : r ∈ Icc r₁ r₂) : 3 * M r ≤ r * M' r := by
    have hr0 := hr₁.trans_le hr.1
    have h4 := slab_div hF hper (hu r) (fun k p => by rw [hper]) t₀ t₁
    simp only [pd_cutoff hF hG r] at h4
    have a0 (x : E2) : G (‖F (t₀, x)‖ ^ 2 / r ^ 2) = 1 :=
      (cutoff_eq hr0 _).symm.trans (c0 hr t₀ le_rfl x)
    have a1 (x : E2) : G (‖F (t₁, x)‖ ^ 2 / r ^ 2) = 0 :=
      (cutoff_eq hr0 _).symm.trans (c1 hr t₁ le_rfl x)
    simp only [a0, a1, zero_mul, one_mul, torusMean_const, zero_sub] at h4
    have k1 : Continuous fun p => 3 * (G (‖F p‖ ^ 2 / r ^ 2) * volDens F p) :=
      continuous_const.mul ((hu r).continuous.mul hvc)
    have k2 : Continuous fun p => deriv G (‖F p‖ ^ 2 / r ^ 2) :=
      hG'.comp (hn.continuous.div_const _)
    have k3 : Continuous fun p => 2 / r ^ 2 * (deriv G (‖F p‖ ^ 2 / r ^ 2) * (s * Q p)) :=
      continuous_const.mul (k2.mul (continuous_const.mul hQc))
    have k4 : Continuous fun p => 2 / r ^ 2 *
        (deriv G (‖F p‖ ^ 2 / r ^ 2) * (‖F p‖ ^ 2 * volDens F p)) :=
      continuous_const.mul (k2.mul (hn.continuous.mul hvc))
    have h6 : s * slabInt latT t₀ t₁ (fun p => 3 * (G (‖F p‖ ^ 2 / r ^ 2) * jac F p) +
        (2 / r ^ 2 * (deriv G (‖F p‖ ^ 2 / r ^ 2) * ⟪F p, pd 0 F p⟫) *
            phi (F p) (pd 1 F p) (pd 2 F p) +
          2 / r ^ 2 * (deriv G (‖F p‖ ^ 2 / r ^ 2) * ⟪F p, pd 1 F p⟫) *
            phi (F p) (pd 2 F p) (pd 0 F p) +
          2 / r ^ 2 * (deriv G (‖F p‖ ^ 2 / r ^ 2) * ⟪F p, pd 2 F p⟫) *
            phi (F p) (pd 0 F p) (pd 1 F p))) =
        3 * slabInt latT t₀ t₁ (fun p => G (‖F p‖ ^ 2 / r ^ 2) * volDens F p) +
          slabInt latT t₀ t₁
            fun p => 2 / r ^ 2 * (deriv G (‖F p‖ ^ 2 / r ^ 2) * (s * Q p)) := by
      rw [← slabInt_const_mul, ← slabInt_const_mul, ← slabInt_add t₀ t₁ k1 k3]
      refine congrArg _ (funext fun p => ?_)
      simp only [hs, Q]
      ring
    have h7 : slabInt latT t₀ t₁ (fun p => 2 / r ^ 2 *
          (deriv G (‖F p‖ ^ 2 / r ^ 2) * (‖F p‖ ^ 2 * volDens F p))) ≤
        slabInt latT t₀ t₁ fun p => 2 / r ^ 2 * (deriv G (‖F p‖ ^ 2 / r ^ 2) * (s * Q p)) :=
      slabInt_mono k4 k3 h01 fun p => mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonpos_left (hQ p) (hGn _)) (by positivity)
    have h8 : r * M' r = -slabInt latT t₀ t₁ (fun p => 2 / r ^ 2 *
        (deriv G (‖F p‖ ^ 2 / r ^ 2) * (‖F p‖ ^ 2 * volDens F p))) := by
      rw [← slabInt_neg, ← slabInt_const_mul]
      refine congrArg _ (funext fun p => ?_)
      field_simp
    rw [h4] at h6
    rw [h8]
    simp only [M]
    linarith
  have hmono : MonotoneOn (fun r => M r / r ^ 3) (Icc r₁ r₂) := by
    have h4 (r : ℝ) (hr : 0 < r) : HasDerivAt (fun r => M r / r ^ 3)
        ((M' r * r ^ 3 - M r * (3 * r ^ 2)) / (r ^ 3) ^ 2) r :=
      ((hd r hr).div (hasDerivAt_pow 3 r) (pow_pos hr 3).ne').congr_deriv (by norm_num)
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
      (fun r hr => (h4 r (hr₁.trans_le hr.1)).continuousAt.continuousWithinAt)
      (fun r hr => (h4 r (hr₁.trans_le (interior_subset hr).1)).hasDerivWithinAt) fun r hr => ?_
    have h5 := hle (interior_subset hr)
    have h6 := hr₁.trans_le (interior_subset hr).1
    refine div_nonneg ?_ (by positivity)
    have h7 : M' r * r ^ 3 - M r * (3 * r ^ 2) = r ^ 2 * (r * M' r - 3 * M r) := by ring
    rw [h7]
    exact mul_nonneg (by positivity) (by linarith)
  have h4 := hmono (left_mem_Icc.2 h12) (right_mem_Icc.2 h12) h12
  simp only [hM (left_mem_Icc.2 h12), hM (right_mem_Icc.2 h12), mul_div_assoc]
  exact mul_le_mul_of_nonneg_left h4 (by positivity)

end monotonicity

/-! ### The limits of the density -/

section limits

variable {g : ℝ → ℝ}

/-- The parametrisation of `ℝ × ℝ²` by `t` and the coordinates of the lattice. -/
noncomputable def par (a : E2) (q : ℝ × ℝ × ℝ) : ℝ × E2 :=
  (q.1, q.2.1 • latT 0 + q.2.2 • latT 1 + a)

theorem contDiff_par (a : E2) {m : ℕ∞} : ContDiff ℝ m (par a) := by
  unfold par; fun_prop

theorem continuous_par (a : E2) : Continuous (par a) := (contDiff_par (m := 0) a).continuous

theorem abs_cutoff_le (hg1 : ∀ s ≤ 1 / 2, g s = 1) (hg0 : ∀ s ≥ 1, g s = 0)
    (hanti : AntitoneOn g (Ici 0)) {s : ℝ} (hs : 0 ≤ s) : 0 ≤ g s ∧ g s ≤ 1 := by
  constructor
  · rcases le_total s 1 with h | h
    · exact (hg0 1 le_rfl).symm.trans_le (hanti hs (mem_Ici.2 zero_le_one) h)
    · exact (hg0 s h).ge
  · exact (hanti self_mem_Ici hs hs).trans_eq (hg1 0 (by norm_num))

/-- The constant `∫ g(s) s² ds`. -/
noncomputable def cg (g : ℝ → ℝ) : ℝ := ∫ τ, Real.exp (3 * τ) * g (Real.exp τ)

theorem integrableOn_exp3 (K M : ℝ) : IntegrableOn (fun q : ℝ × ℝ × ℝ => K * Real.exp (3 * q.1))
    (Iic M ×ˢ unitSq) := by
  have h1 : IntegrableOn (fun τ => K * Real.exp (3 * τ)) (Iic M) :=
    (integrableOn_exp_mul_Iic (by norm_num : (0 : ℝ) < 3) M).const_mul K
  have h2 : IntegrableOn (fun _ : ℝ × ℝ => (1 : ℝ)) unitSq :=
    integrableOn_const (by simp [volume_unitSq])
  have h3 := h1.mul_prod h2
  simp only [mul_one] at h3
  rwa [Measure.prod_restrict, ← Measure.volume_eq_prod] at h3

instance : (volume : Measure (ℝ × ℝ × ℝ)).IsAddHaarMeasure :=
  inferInstanceAs ((volume.prod (volume.prod volume)).IsAddHaarMeasure)

/-- The density at an end: `N = |y|` tends to `1`, the volume density `j` to `je`. -/
theorem tendsto_end (hg : Continuous g) (hg0 : ∀ s ≥ 1, g s = 0) (hgb : ∀ s, 0 ≤ s → |g s| ≤ 1)
    {N j : ℝ × E2 → ℝ} (hN : Continuous N) (hN0 : ∀ p, 0 ≤ N p) (hj : Continuous j) {je : E2 → ℝ}
    {l e : Filter ℝ} [l.IsCountablyGenerated] (hl0 : ∀ᶠ r in l, 0 < r)
    (he : ∀ τ, Tendsto (fun r => Real.log r + τ) l e)
    (hNe : ∀ x, Tendsto (fun t => N (t, x)) e (𝓝 1))
    (hje : ∀ x, Tendsto (fun t => j (t, x)) e (𝓝 (je x))) {S : Set ℝ} (hS : MeasurableSet S)
    (heS : ∀ᶠ t in e, t ∈ S) {K M : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ t ∈ S, ∀ x, |j (t, x)| ≤ K)
    (hM : ∀ᶠ r in l, ∀ τ > M, Real.log r + τ ∈ S → ∀ x, 1 ≤ Real.exp τ * N (Real.log r + τ, x))
    (a : E2) :
    Tendsto (fun r => (∫ q in S ×ˢ unitSq, g (Real.exp q.1 * N (par a q) / r) *
        (Real.exp (3 * q.1) * j (par a q))) / r ^ 3) l
      (𝓝 (cg g * ∫ q in unitSq, je (q.1 • latT 0 + q.2 • latT 1 + a))) := by
  have hmS : MeasurableSet (S ×ˢ unitSq) := hS.prod measurableSet_unitSq
  let H : ℝ → ℝ × ℝ × ℝ → ℝ := fun r q => g (Real.exp q.1 * N (par a q) / r) *
    (Real.exp (3 * q.1) * j (par a q))
  have hH (r) : Continuous (H r) := by
    have h1 := hN.comp (continuous_par a)
    have h2 := hj.comp (continuous_par a)
    have h3 : Continuous fun q : ℝ × ℝ × ℝ => Real.exp q.1 := by fun_prop
    have h4 : Continuous fun q : ℝ × ℝ × ℝ => Real.exp (3 * q.1) := by fun_prop
    exact (hg.comp ((h3.mul h1).div_const r)).mul (h4.mul h2)
  -- the substitution `t = log r + τ`
  let H' : ℝ → ℝ × ℝ × ℝ → ℝ := fun r q =>
    (S ×ˢ unitSq).indicator (H r) ((Real.log r, 0) + q) / r ^ 3
  have h1 (r : ℝ) : (∫ q in S ×ˢ unitSq, H r q) / r ^ 3 = ∫ q, H' r q := by
    rw [integral_div, integral_add_left_eq_self, integral_indicator hmS]
  have h2 {r : ℝ} (hr : 0 < r) (q : ℝ × ℝ × ℝ) : H' r q = (S ×ˢ unitSq).indicator (fun p =>
      g (Real.exp q.1 * N (par a p)) * (Real.exp (3 * q.1) * j (par a p)))
        ((Real.log r, 0) + q) := by
    simp only [H']
    by_cases h3 : (Real.log r, 0) + q ∈ S ×ˢ unitSq
    · rw [indicator_of_mem h3, indicator_of_mem h3]
      have h4 : Real.exp ((Real.log r, (0 : ℝ × ℝ)) + q).1 = r * Real.exp q.1 := by
        rw [Prod.fst_add, Real.exp_add, Real.exp_log hr]
      have h5 : Real.exp (3 * ((Real.log r, (0 : ℝ × ℝ)) + q).1) = r ^ 3 * Real.exp (3 * q.1) := by
        rw [Prod.fst_add, mul_add, Real.exp_add, ← Real.exp_log hr]
        simp only [Real.log_exp, ← Real.exp_natCast_mul]
        norm_num
      simp only [H]
      rw [h4, h5]
      have e1 : r * Real.exp q.1 * N (par a ((Real.log r, 0) + q)) / r =
          Real.exp q.1 * N (par a ((Real.log r, 0) + q)) := by field_simp
      rw [e1]
      field_simp
    · rw [indicator_of_notMem h3, indicator_of_notMem h3, zero_div]
  have h3 : cg g * ∫ q in unitSq, je (q.1 • latT 0 + q.2 • latT 1 + a) =
      ∫ q, (univ ×ˢ unitSq).indicator (fun q : ℝ × ℝ × ℝ => Real.exp (3 * q.1) * g (Real.exp q.1) *
        je (q.2.1 • latT 0 + q.2.2 • latT 1 + a)) q := by
    have h4 := setIntegral_prod_mul (μ := volume) (ν := volume)
      (fun τ : ℝ => Real.exp (3 * τ) * g (Real.exp τ))
      (fun q : ℝ × ℝ => je (q.1 • latT 0 + q.2 • latT 1 + a)) univ unitSq
    rw [setIntegral_univ] at h4
    rw [integral_indicator (MeasurableSet.univ.prod measurableSet_unitSq)]
    exact h4.symm
  rw [h3]
  refine Tendsto.congr (fun r => (h1 r).symm) ?_
  refine tendsto_integral_filter_of_dominated_convergence
    ((Iic M ×ˢ unitSq).indicator fun q => K * Real.exp (3 * q.1)) (.of_forall fun r => ?_) ?_
    ((integrableOn_exp3 K M).integrable_indicator (measurableSet_Iic.prod measurableSet_unitSq))
    (.of_forall fun q => ?_)
  · exact ((((hH r).measurable.indicator hmS).comp
      (measurable_const_add _)).div_const _).aestronglyMeasurable
  · filter_upwards [hl0, hM] with r hr hM
    refine .of_forall fun q => ?_
    rw [h2 hr]
    by_cases h4 : (Real.log r, 0) + q ∈ S ×ˢ unitSq
    · have h5 : q.2 ∈ unitSq := by simpa using h4.2
      have h6 : 0 ≤ Real.exp q.1 * N (par a ((Real.log r, 0) + q)) :=
        mul_nonneg (Real.exp_pos _).le (hN0 _)
      rw [indicator_of_mem h4]
      by_cases h7 : q.1 ≤ M
      · rw [indicator_of_mem (show q ∈ Iic M ×ˢ unitSq from ⟨h7, h5⟩), norm_mul, norm_mul,
          Real.norm_of_nonneg (Real.exp_pos _).le]
        have h8 : ‖j (par a ((Real.log r, 0) + q))‖ ≤ K := hK _ h4.1 _
        have h9 := hgb _ h6
        have h10 := mul_le_mul_of_nonneg_left h8 (Real.exp_pos (3 * q.1)).le
        calc _ ≤ 1 * (Real.exp (3 * q.1) * K) :=
              mul_le_mul h9 h10 (by positivity) zero_le_one
          _ = _ := by ring
      · have h8 : 1 ≤ Real.exp q.1 * N (par a ((Real.log r, 0) + q)) :=
          hM q.1 (not_le.1 h7) h4.1 _
        have h9 : q ∉ Iic M ×ˢ unitSq := fun h => h7 h.1
        rw [hg0 _ h8, zero_mul, norm_zero, indicator_of_notMem h9]
    · rw [indicator_of_notMem h4, norm_zero]
      exact indicator_nonneg (fun p _ => mul_nonneg hK0 (Real.exp_pos _).le) q
  · have h4 : (fun r => H' r q) =ᶠ[l] fun r => (univ ×ˢ unitSq).indicator (fun q : ℝ × ℝ × ℝ =>
        g (Real.exp q.1 * N (Real.log r + q.1, q.2.1 • latT 0 + q.2.2 • latT 1 + a)) *
          (Real.exp (3 * q.1) *
            j (Real.log r + q.1, q.2.1 • latT 0 + q.2.2 • latT 1 + a))) q := by
      filter_upwards [hl0, (he q.1).eventually heS] with r hr hS
      rw [h2 hr]
      by_cases h5 : q.2 ∈ unitSq
      · rw [indicator_of_mem (show q ∈ univ ×ˢ unitSq from ⟨mem_univ _, h5⟩),
          indicator_of_mem (show (Real.log r, 0) + q ∈ S ×ˢ unitSq from ⟨hS, by simpa using h5⟩)]
        simp [par]
      · have h6 : (Real.log r, 0) + q ∉ S ×ˢ unitSq := fun h => h5 (by simpa using h.2)
        have h7 : q ∉ (univ : Set ℝ) ×ˢ unitSq := fun h => h5 h.2
        rw [indicator_of_notMem h6, indicator_of_notMem h7]
    refine (tendsto_congr' h4).2 ?_
    by_cases h5 : q.2 ∈ unitSq
    · have h6 : q ∈ (univ : Set ℝ) ×ˢ unitSq := ⟨mem_univ _, h5⟩
      simp only [indicator_of_mem h6]
      have h7 := (hNe (q.2.1 • latT 0 + q.2.2 • latT 1 + a)).comp (he q.1)
      have h8 := (hje (q.2.1 • latT 0 + q.2.2 • latT 1 + a)).comp (he q.1)
      have h9 := ((hg.tendsto _).comp (h7.const_mul (Real.exp q.1))).mul
        (h8.const_mul (Real.exp (3 * q.1)))
      have h10 : Real.exp (3 * q.1) * g (Real.exp q.1) *
          je (q.2.1 • latT 0 + q.2.2 • latT 1 + a) = g (Real.exp q.1 * 1) *
            (Real.exp (3 * q.1) * je (q.2.1 • latT 0 + q.2.2 • latT 1 + a)) := by
        rw [mul_one]; ring
      rw [h10]
      exact h9
    · have h6 : q ∉ (univ : Set ℝ) ×ˢ unitSq := fun h => h5 h.2
      simp only [indicator_of_notMem h6]
      exact tendsto_const_nhds

theorem cg_pos (hg : Continuous g) (hg1 : ∀ s ≤ 1 / 2, g s = 1) (hg0 : ∀ s ≥ 1, g s = 0)
    (hanti : AntitoneOn g (Ici 0)) : 0 < cg g := by
  have h0 {s : ℝ} (hs : 0 ≤ s) := abs_cutoff_le hg1 hg0 hanti hs
  have hc : Continuous fun τ : ℝ => Real.exp (3 * τ) * g (Real.exp τ) := by fun_prop
  have hi : Integrable fun τ : ℝ => Real.exp (3 * τ) * g (Real.exp τ) := by
    have h1 : IntegrableOn (fun τ : ℝ => Real.exp (3 * τ) * g (Real.exp τ)) (Iic 0) := by
      refine (integrableOn_exp_mul_Iic (by norm_num : (0 : ℝ) < 3) 0).mono'
        hc.aestronglyMeasurable.restrict (.of_forall fun τ => ?_)
      have h2 := h0 (Real.exp_pos τ).le
      rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le h2.1)]
      exact mul_le_of_le_one_right (Real.exp_pos _).le h2.2
    refine integrableOn_univ.1 (h1.of_forall_sdiff_eq_zero MeasurableSet.univ fun τ hτ => ?_)
    have h2 : 0 < τ := not_le.1 hτ.2
    rw [hg0 _ (Real.one_le_exp h2.le), mul_zero]
  refine (integral_pos_iff_support_of_nonneg (fun τ => mul_nonneg (Real.exp_pos _).le
    (h0 (Real.exp_pos τ).le).1) hi).2 (hc.isOpen_support.measure_pos volume ⟨-1, ?_⟩)
  have h2 : Real.exp (-1) ≤ 1 / 2 := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ two_pos (by linarith [Real.add_one_le_exp 1])
  simp [hg1 _ h2]

/-- `∫ g(|x|) dx` over `ℝ³` is `4π ∫ g(s) s² ds`. -/
theorem integral_cutoff_norm (g : ℝ → ℝ) :
    ∫ z : EuclideanSpace ℝ (Fin 3), g ‖z‖ = 4 * Real.pi * cg g := by
  have h1 := integral_comp_exp fun s => s ^ 2 * g s
  have h2 (τ : ℝ) : Real.exp τ • (Real.exp τ ^ 2 * g (Real.exp τ)) =
      Real.exp (3 * τ) * g (Real.exp τ) := by
    rw [smul_eq_mul, ← mul_assoc, ← pow_succ', ← Real.exp_natCast_mul]
    norm_num
  simp only [h2] at h1
  rw [integral_fun_norm_addHaar, cg, h1, finrank_euclideanSpace_fin, Measure.real,
    EuclideanSpace.volume_ball_fin_three]
  simp only [ENNReal.ofReal_one, one_pow, one_mul, nsmul_eq_mul, smul_eq_mul]
  rw [ENNReal.toReal_ofReal (by positivity)]
  push_cast
  ring

/-- `ℝ³ → ℝ × ℝ × ℝ` as a linear equivalence. -/
noncomputable def coord : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] ℝ × ℝ × ℝ :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun z => (z 0, z 1, z 2)
      invFun := fun q => !₂[q.1, q.2.1, q.2.2]
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun z => by ext i; fin_cases i <;> rfl
      right_inv := fun _ => rfl }

theorem coord_apply (z : EuclideanSpace ℝ (Fin 3)) : coord z = (z 0, z 1, z 2) := rfl

theorem measurePreserving_coord : MeasurePreserving coord := by
  have h1 := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)
  have h2 := volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0
  have h3 := (MeasurePreserving.id (volume : Measure ℝ)).prod
    (volume_preserving_piFinTwo fun _ => ℝ)
  exact h3.comp (h2.comp h1)

theorem apply_eq_sum {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (L : ℝ × E2 →L[ℝ] V)
    (q : ℝ × E2) : L q = q.1 • L (dir 0) + q.2 0 • L (dir 1) + q.2 1 • L (dir 2) := by
  rw [← map_smul, ← map_smul, ← map_smul, ← map_add, ← map_add]
  congr 1
  refine Prod.ext ?_ ?_
  · simp [dir]
  · ext k; fin_cases k <;> simp [dir]

/-- Every zero of an immersion contributes at least the density of a plane. -/
theorem tendsto_zero (hg : Continuous g) (hg0 : ∀ s ≥ 1, g s = 0) {F : ℝ × E2 → E7}
    (hF : ContDiff ℝ 1 F) {a : E2} {q₀ : ℝ × ℝ × ℝ} (h0 : F (par a q₀) = 0)
    (himm : LinearIndependent ℝ ![pd 0 F (par a q₀), pd 1 F (par a q₀), pd 2 F (par a q₀)]) :
    ∃ R > 0, Tendsto (fun r => (∫ q in closedBall q₀ (r * R),
      g (‖F (par a q)‖ / r) * volDens F (par a q)) / r ^ 3) (𝓝[>] 0)
        (𝓝 (4 * Real.pi * cg g / (8 * Real.pi ^ 2 / √3))) := by
  set p₀ := par a q₀ with hp₀
  let P : ℝ × ℝ × ℝ →L[ℝ] ℝ × E2 := (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
    (((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (latT 0) +
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (latT 1)) ∘L ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  have hP : HasFDerivAt (par a) P q₀ := by
    have h1 := P.hasFDerivAt (x := q₀).add_const (0, a)
    refine h1.congr_of_eventuallyEq (.of_forall fun q => ?_)
    simp [par, P]
  let f' : ℝ × ℝ × ℝ →L[ℝ] E7 := fderiv ℝ F p₀ ∘L P
  have hf' : HasFDerivAt (fun q => F (par a q)) f' q₀ :=
    (hF.differentiable one_ne_zero p₀).hasFDerivAt.comp q₀ hP
  let M : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] E7 := f'.toLinearMap ∘ₗ coord.toLinearEquiv.toLinearMap
  have hMz (z) : M z = f' (coord z) := rfl
  have h3 := sqrt3_sq
  have h3' : √3 ≠ 0 := by positivity
  have hM0 : M (EuclideanSpace.single 0 1) = pd 0 F p₀ := by
    simp [hMz, coord_apply, f', P, pd]
  have hM1 : M (EuclideanSpace.single 1 1) =
      (2 * Real.pi) • pd 1 F p₀ + (2 * Real.pi / √3) • pd 2 F p₀ := by
    rw [hMz, coord_apply]
    simp only [f', ContinuousLinearMap.comp_apply]
    rw [apply_eq_sum]
    simp [P, latT_zero, pd, dir]
  have hM2 : M (EuclideanSpace.single 2 1) = (4 * Real.pi / √3) • pd 2 F p₀ := by
    rw [hMz, coord_apply]
    simp only [f', ContinuousLinearMap.comp_apply]
    rw [apply_eq_sum]
    simp [P, latT_one, pd, dir]
  have hgram : (Matrix.gram ℝ fun i => M (EuclideanSpace.single i 1)).det =
      (8 * Real.pi ^ 2 / √3) ^ 2 * gram3 (pd 0 F p₀) (pd 1 F p₀) (pd 2 F p₀) := by
    have h1 : (fun i => M (EuclideanSpace.single i 1)) = ![pd 0 F p₀,
        (2 * Real.pi) • pd 1 F p₀ + (2 * Real.pi / √3) • pd 2 F p₀,
        (4 * Real.pi / √3) • pd 2 F p₀] := by
      ext1 i; fin_cases i
      exacts [hM0, hM1, hM2]
    rw [h1, ← gram3_eq_det, gram3_eq, gram3_eq]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm (pd 1 F p₀) (pd 2 F p₀)]
    field_simp
    ring
  have hpos := gram3_pos himm
  have hinj : Function.Injective M := by
    have h1 : LinearIndependent ℝ fun i => M (EuclideanSpace.single i 1) := by
      refine Matrix.linearIndependent_of_det_gram_ne_zero (𝕜 := ℝ) ?_
      rw [hgram]
      positivity
    refine LinearMap.ker_eq_bot.1 ((LinearMap.ker_eq_bot'.2 fun z hz => ?_))
    have h2 : M z = ∑ i, z i • M (EuclideanSpace.single i 1) := by
      conv_lhs => rw [← (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr z]
      simp
    rw [h2] at hz
    ext i
    exact Fintype.linearIndependent_iff.1 h1 _ hz i
  have hinj' : Function.Injective f' := fun q q' h => by
    have h1 := hinj (a₁ := coord.symm q) (a₂ := coord.symm q') (by simpa [hMz] using h)
    exact coord.symm.injective h1
  obtain ⟨K, hK, hanti⟩ := f'.toLinearMap.exists_antilipschitzWith (LinearMap.ker_eq_bot.2 hinj')
  refine ⟨K, by exact_mod_cast hK, ?_⟩
  have h1 := tendsto_blowUp volume (hF.continuous.comp (continuous_par a)) hf' h0
    ((continuous_volDens hF).comp (continuous_par a)) hg (R := K) (by exact_mod_cast hK)
    fun z hz => by
      have h2 := hanti.le_mul_norm (map_zero _) z
      have h4 : ‖f' z‖ < 1 := by
        by_contra! h4
        exact hz (hg0 _ h4)
      exact h2.trans (mul_le_of_le_one_right K.2 h4.le)
  have h2 : volDens F p₀ * ∫ z, g ‖f' z‖ = 4 * Real.pi * cg g / (8 * Real.pi ^ 2 / √3) := by
    have h4 := sqrt_det_gram_mul_integral_comp_norm M hinj g
    rw [hgram, integral_cutoff_norm, Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq (by positivity)] at h4
    have h5 : ∫ z, g ‖M z‖ = ∫ q, g ‖f' q‖ :=
      measurePreserving_coord.integral_comp coord.toHomeomorph.measurableEmbedding
        fun q => g ‖f' q‖
    rw [h5] at h4
    rw [eq_div_iff (by positivity), ← h4, volDens]
    ring
  have h6 : Module.finrank ℝ (ℝ × ℝ × ℝ) = 3 := by simp
  rw [h6] at h1
  simp only [Function.comp_apply] at h1
  rw [← hp₀, h2] at h1
  exact h1

end limits

end Junction
