/-
Context (true and complete): pure mathematics (differential forms on a half-space and Hardy's
inequality, in Lean 4). Nothing here concerns cryptography or security.

Claim 4.10, first part: Lemma 16.2 of the paper on the conjecture of Hausel for every genus (the
operators `k⁻` and `k⁺` on `Ω = D × (0, r)`), the definitions and the identities. The estimates and
the lemma itself are in the file `HalfSpaceBound.lean`.

* `lineInt l f`: the primitive `∫_l^s f₁(y, s') ds'`, `f₁` the contraction of `f` with `∂_s`;
  `k⁻ = lineInt 0`.
* `mean r f`: the mean value of `f₀(·, l)` for `r/2 < l < r`, a form on `D`.
* `kPlus ρ r f`: the operator `k⁺`; the second summand is the cone operator of `D` for the
  probability measure `ρ`, applied to the mean value.
* `piPlus ρ r f`: the number `π f` for a function `f`.
* `extDeriv_lineInt_add`: the homotopy formula `d (∫_l f₁) + ∫_l (d f)₁ = f - f(·, l)`. It is the
  homotopy formula of the library for the integral over the fibre, applied to the pullback of `f`
  under the map `(t, (y, s)) ↦ (y, l + t (s - l))`.
* `minus_identity`, `lemma_16_2_minus_zero`: `f = d k⁻ f + k⁻ d f` for forms which vanish for small
  `s`, and `f = k⁻ d f` in degree 0.
* `contDiffOn_kPlus`, `kPlus_identity`, `kPlus_identity_zero`: the smoothness and the identities for
  `k⁺` on every open set from which the lines and cones used stay in the domain of `f`.
* `plus_identity`, `plus_identity_zero`: `f = d k⁺ f + k⁺ d f`, and `f - π f = k⁺ d f` in degree 0.

Differences to the paper: the forms are of class `C¹`, for `k⁺` up to `s = r` and up to the boundary
of `D` (`SmoothUpTo`); in the paper the lemma is applied to smooth forms only. `D` is an open set of
a finite-dimensional euclidean space `W`, whose dimension need not be even.
-/
import Geomlib.Forms.ConeBound
import Geomlib.Forms.FibreIntegral
import Geomlib.Sobolev.HardyInterval
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

open Set MeasureTheory Filter
open scoped ENNReal Topology

namespace LeanBridge.HalfSpace

section Algebra

variable {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup E]
  [NormedSpace ℝ E] {q : ℕ}

/-- `α(X, v₁ + c₁ X, …, v_q + c_q X) = α(X, v₁, …, v_q)` for an alternating map `α`. -/
theorem vecCons_add_smul (α : V [⋀^Fin (q + 1)]→L[ℝ] E) (X : V) (v : Fin q → V) (c : Fin q → ℝ) :
    α (Matrix.vecCons X fun i => v i + c i • X) = α (Matrix.vecCons X v) := by
  classical
  have h (S : Finset (Fin q)) :
      α.curryLeft X (S.piecewise (fun i => v i + c i • X) v) = α.curryLeft X v := by
    induction S using Finset.induction_on with
    | empty => simp
    | insert i S hi ih =>
      have h1 (w : Fin q → V) : α.curryLeft X (Function.update w i X) = 0 := by
        rw [ContinuousAlternatingMap.curryLeft_apply_apply]
        refine α.map_eq_zero_of_eq _ (i := 0) (j := i.succ) ?_ (Fin.succ_ne_zero i).symm
        simp
      rw [Finset.piecewise_insert, ContinuousAlternatingMap.map_update_add,
        ContinuousAlternatingMap.map_update_smul, h1, smul_zero, add_zero, ← ih]
      congr 1
      ext j
      by_cases hj : j = i
      · subst hj
        simp [hi]
      · simp [hj]
  have h2 := h Finset.univ
  rwa [Finset.piecewise_univ] at h2

/-- **The exterior derivative of an integral with a parameter.** -/
theorem extDeriv_setIntegral [CompleteSpace E] {f : V → ℝ → V [⋀^Fin q]→L[ℝ] E} {x : V} {u : Set V}
    (hu : u ∈ 𝓝 x) {k : Set ℝ} (hk : IsCompact k) (hf : ContDiffOn ℝ 1 f.uncurry (u ×ˢ k)) :
    extDeriv (fun x => ∫ a in k, f x a) x = ∫ a in k, extDeriv (fun x => f x a) x ∧
      IntegrableOn (fun a => extDeriv (fun x => f x a) x) k := by
  have h1 := (hasFDerivAt_integral_of_contDiffOn (μ := volume) hu hk hk.measure_ne_top subset_rfl
    hf).fderiv
  have h2 : ContinuousOn (fun a => fderiv ℝ (fun x => f x a) x) k := by
    obtain ⟨u', hu', hu'o, hx⟩ := _root_.mem_nhds_iff.1 hu
    exact ((hf.mono (prod_mono_left hu')).fderiv_left hu'o (n := 0)).continuousOn.comp
      (f := fun a => (x, a)) (by fun_prop) fun a ha => ⟨hx, ha⟩
  refine ⟨?_, (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ V E).integrable_comp
    (h2.integrableOn_compact hk)⟩
  rw [extDeriv, h1]
  exact ((ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ V E).integral_comp_comm
    (h2.integrableOn_compact hk)).symm

theorem extDeriv_smul_fun (c : ℝ) (ω : V → V [⋀^Fin q]→L[ℝ] E) (x : V) :
    extDeriv (fun x => c • ω x) x = c • extDeriv ω x := extDeriv_smul c ω

end Algebra

section Defs

variable {W E : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup E]
  [NormedSpace ℝ E] {q : ℕ}

/-- The points `(y, s)`; in the paper `W = ℝ^{2n}`. -/
abbrev HS (W : Type*) := WithLp 2 (W × ℝ)

/-- `Ω = D × (0, r)`. -/
def Om (D : Set W) (r : ℝ) : Set (HS W) := {x | x.fst ∈ D ∧ x.snd ∈ Ioo 0 r}

/-- `∫_l^s f₁(y, s') ds'`, `f₁` the contraction of `f` with `∂_s`. -/
noncomputable def lineInt (l : ℝ) (f : HS W → HS W [⋀^Fin (q + 1)]→L[ℝ] E) (x : HS W) :
    HS W [⋀^Fin q]→L[ℝ] E :=
  ∫ s in l..x.snd, (f (WithLp.toLp 2 (x.fst, s))).curryLeft (WithLp.toLp 2 (0, 1))

/-- `\bar f`: the mean value of `f₀(·, l)`, `r/2 < l < r`, a form on `D`. -/
noncomputable def mean (r : ℝ) (f : HS W → HS W [⋀^Fin q]→L[ℝ] E) (y : W) : W [⋀^Fin q]→L[ℝ] E :=
  (2 / r) • ∫ l in (r / 2)..r, (f (WithLp.toLp 2 (y, l))).compContinuousLinearMap
    ((WithLp.prodContinuousLinearEquiv 2 ℝ W ℝ).symm.toContinuousLinearMap ∘L .inl ℝ W ℝ)

/-- The projection `(y, s) ↦ y`. -/
noncomputable def prY (W : Type*) [NormedAddCommGroup W] [NormedSpace ℝ W] : HS W →L[ℝ] W :=
  ContinuousLinearMap.fst ℝ W ℝ ∘L (WithLp.prodContinuousLinearEquiv 2 ℝ W ℝ).toContinuousLinearMap

/-- The projection `(y, s) ↦ s`. -/
noncomputable def prS (W : Type*) [NormedAddCommGroup W] [NormedSpace ℝ W] : HS W →L[ℝ] ℝ :=
  ContinuousLinearMap.snd ℝ W ℝ ∘L (WithLp.prodContinuousLinearEquiv 2 ℝ W ℝ).toContinuousLinearMap

/-- The inclusion `v ↦ (v, 0)`. -/
noncomputable def inY (W : Type*) [NormedAddCommGroup W] [NormedSpace ℝ W] : W →L[ℝ] HS W :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ W ℝ).symm.toContinuousLinearMap ∘L .inl ℝ W ℝ

/-- The inclusion `t ↦ (0, t)`. -/
noncomputable def inS (W : Type*) [NormedAddCommGroup W] [NormedSpace ℝ W] : ℝ →L[ℝ] HS W :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ W ℝ).symm.toContinuousLinearMap ∘L .inr ℝ W ℝ

/-- `k⁺ f`; `ρ = χ dy` is the weight of the cone operator `K_D = coneForm ρ`. -/
noncomputable def kPlus [MeasurableSpace W] (ρ : Measure W) (r : ℝ)
    (f : HS W → HS W [⋀^Fin (q + 1)]→L[ℝ] E) (x : HS W) : HS W [⋀^Fin q]→L[ℝ] E :=
  (2 / r) • (∫ l in (r / 2)..r, lineInt l f x) +
    (coneForm ρ (mean r f) (prY W x)).compContinuousLinearMap (prY W)

/-- `π f = ∫ χ \bar f`, for functions `f`. -/
noncomputable def piPlus [MeasurableSpace W] (ρ : Measure W) (r : ℝ)
    (f : HS W → HS W [⋀^Fin 0]→L[ℝ] E) : E :=
  ∫ y, mean r f y ![] ∂ρ

/-- `f` is of class `C¹` up to `s = r` and up to the boundary of `D`. -/
def SmoothUpTo (D : Set W) (r : ℝ) (f : HS W → HS W [⋀^Fin q]→L[ℝ] E) : Prop :=
  ∃ U : Set (HS W), IsOpen U ∧ {x | x.fst ∈ closure D ∧ x.snd ∈ Ioc 0 r} ⊆ U ∧ ContDiffOn ℝ 1 f U

theorem prY_apply (x : HS W) : prY W x = x.fst := rfl

theorem prS_apply (x : HS W) : prS W x = x.snd := rfl

theorem inY_apply (y : W) : inY W y = WithLp.toLp 2 (y, 0) := rfl

theorem inS_apply (s : ℝ) : inS W s = WithLp.toLp 2 (0, s) := rfl

theorem HS.ext {x y : HS W} (h1 : x.fst = y.fst) (h2 : x.snd = y.snd) : x = y :=
  WithLp.ofLp_injective 2 (Prod.ext h1 h2)

theorem toLp_eq (y : W) (s : ℝ) : (WithLp.toLp 2 (y, s) : HS W) = inY W y + inS W s := by
  refine HS.ext ?_ ?_ <;> simp [inY_apply, inS_apply]

theorem toLp_mem_Om {D : Set W} {r s : ℝ} {y : W} (hy : y ∈ D) (hs : s ∈ Ioo 0 r) :
    (WithLp.toLp 2 (y, s) : HS W) ∈ Om D r := ⟨hy, hs⟩

theorem isOpen_Om {D : Set W} (hD : IsOpen D) (r : ℝ) : IsOpen (Om D r) :=
  (hD.preimage (prY W).continuous).inter (isOpen_Ioo.preimage (prS W).continuous)

/-- The map `(l, t, (y, s)) ↦ (y, l + t (s - l))`, which moves the point `(y, l)` to `(y, s)`. -/
noncomputable def slide (l : ℝ) (p : ℝ × HS W) : HS W :=
  WithLp.toLp 2 (p.2.fst, l + p.1 * (p.2.snd - l))

theorem slide_eq (l : ℝ) (p : ℝ × HS W) :
    slide l p = inY W (prY W p.2) + inS W (l + p.1 * (prS W p.2 - l)) := toLp_eq _ _

theorem contDiff_slide {k : WithTop ℕ∞} :
    ContDiff ℝ k fun p : ℝ × ℝ × HS W => slide p.1 p.2 := by
  simp only [slide_eq]
  fun_prop

theorem fderiv_slide (l : ℝ) (p v : ℝ × HS W) :
    fderiv ℝ (slide l) p v = inY W v.2.fst + inS W (v.1 * (p.2.snd - l) + p.1 * v.2.snd) := by
  have h1 : HasFDerivAt (fun p : ℝ × HS W => l + p.1 * (prS W p.2 - l))
      (p.1 • (prS W ∘L .snd ℝ ℝ (HS W)) + (prS W p.2 - l) • .fst ℝ ℝ (HS W)) p :=
    ((hasFDerivAt_fst.mul (((prS W).hasFDerivAt.comp p hasFDerivAt_snd).sub_const l))).const_add l
  have h2 := (((inY W ∘L prY W).hasFDerivAt.comp p hasFDerivAt_snd).add
    ((inS W).hasFDerivAt.comp p h1)).fderiv
  have h3 : (slide l : ℝ × HS W → HS W) = ((inY W ∘L prY W) ∘ Prod.snd) +
      (inS W ∘ fun p : ℝ × HS W => l + p.1 * (prS W p.2 - l)) := funext fun p => slide_eq l p
  rw [h3, h2]
  simp only [_root_.add_apply, ContinuousLinearMap.comp_apply, _root_.smul_apply,
    ContinuousLinearMap.coe_snd', ContinuousLinearMap.coe_fst', smul_eq_mul, prY_apply, prS_apply]
  rw [add_comm (p.1 * _), mul_comm (p.2.snd - l)]

variable {f : HS W → HS W [⋀^Fin (q + 1)]→L[ℝ] E} {l : ℝ}

/-- The primitive along the lines is the integral over the fibre of the pullback under `slide`. -/
theorem fibreIntegral_formPullback_slide (f : HS W → HS W [⋀^Fin (q + 1)]→L[ℝ] E) (l : ℝ) :
    fibreIntegral (formPullback (slide l) f) = lineInt l f := by
  ext1 x
  have h1 (t : ℝ) : fibreCLM (HS W) E q (formPullback (slide l) f (t, x)) = (x.snd - l) •
      (f (WithLp.toLp 2 (x.fst, l + (x.snd - l) * t))).curryLeft (WithLp.toLp 2 (0, 1)) := by
    ext v
    rw [fibreCLM_apply, formPullback_apply, _root_.smul_apply,
      ContinuousAlternatingMap.curryLeft_apply_apply]
    have h2 : (fun i => fderiv ℝ (slide l) (t, x)
        ((Matrix.vecCons ((1 : ℝ), (0 : HS W)) fun i => (0, v i)) i)) =
        Matrix.vecCons ((x.snd - l) • inS W 1)
          fun i => v i + ((t - 1) * (v i).snd) • inS W 1 := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp only [Matrix.cons_val_zero, fderiv_slide]
        refine HS.ext ?_ ?_ <;> simp [inY_apply, inS_apply]
      · simp only [Matrix.cons_val_succ, fderiv_slide]
        refine HS.ext ?_ ?_ <;> simp [inY_apply, inS_apply]
        ring
    have h3 : slide l (t, x) = WithLp.toLp 2 (x.fst, l + (x.snd - l) * t) := by
      rw [slide, mul_comm t]
    rw [h2, h3, ← ContinuousAlternatingMap.curryLeft_apply_apply, _root_.map_smul,
      _root_.smul_apply, ContinuousAlternatingMap.curryLeft_apply_apply, vecCons_add_smul]
    rfl
  rw [fibreIntegral, lineInt, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one]
  simp only [h1]
  rw [intervalIntegral.integral_smul, intervalIntegral.smul_integral_comp_add_mul (f := fun s =>
    (f (WithLp.toLp 2 (x.fst, s))).curryLeft (WithLp.toLp 2 (0, 1)))]
  simp

/-- The projection `(y, s) ↦ (y, 0)`. -/
noncomputable def prW (W : Type*) [NormedAddCommGroup W] [NormedSpace ℝ W] : HS W →L[ℝ] HS W :=
  inY W ∘L prY W

/-- The end of the homotopy at `t = 0`: the pullback under `(y, s) ↦ (y, l)`. -/
theorem formPullback_slide_zero {m : ℕ} (f : HS W → HS W [⋀^Fin m]→L[ℝ] E) (l : ℝ) (x : HS W) :
    (formPullback (slide l) f (0, x)).compContinuousLinearMap (.inr ℝ ℝ (HS W)) =
      (f (WithLp.toLp 2 (x.fst, l))).compContinuousLinearMap (prW W) := by
  ext v
  have h : slide l (0, x) = WithLp.toLp 2 (x.fst, l) := by simp [slide]
  simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply, formPullback_apply, h]
  congr 1
  funext i
  simp [fderiv_slide, prW, prY_apply]

/-- The end of the homotopy at `t = 1` is the identity. -/
theorem formPullback_slide_one {m : ℕ} (f : HS W → HS W [⋀^Fin m]→L[ℝ] E) (l : ℝ) (x : HS W) :
    (formPullback (slide l) f (1, x)).compContinuousLinearMap (.inr ℝ ℝ (HS W)) = f x := by
  ext v
  have h : slide l (1, x) = x := HS.ext rfl (by simp [slide])
  simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply, formPullback_apply, h]
  congr 1
  funext i
  refine HS.ext ?_ ?_ <;> simp [fderiv_slide, inY_apply, inS_apply]

section Homotopy

variable [CompleteSpace E] {U V : Set (HS W)} (hU : IsOpen U) (hV : IsOpen V)
  (hUV : ∀ x ∈ V, ∀ t ∈ Icc (0 : ℝ) 1, slide l (t, x) ∈ U)
include hU hV hUV

/-- **The homotopy formula along the lines** `s ↦ (y, s)`, with the base point `s = l`. -/
theorem extDeriv_lineInt_add (hf : ContDiffOn ℝ 1 f U) {x : HS W} (hx : x ∈ V) :
    extDeriv (lineInt l f) x + lineInt l (extDeriv f) x =
      f x - (f (WithLp.toLp 2 (x.fst, l))).compContinuousLinearMap (prW W) := by
  have hs : ContDiff ℝ 2 (slide l : ℝ × HS W → HS W) := contDiff_slide.comp (by fun_prop :
    ContDiff ℝ 2 fun p : ℝ × HS W => (l, p))
  have hW : IsOpen (slide l ⁻¹' U) := hU.preimage hs.continuous
  have h1 : ContDiffOn ℝ 1 (formPullback (slide l) f) (slide l ⁻¹' U) :=
    hf.formPullback hW (s := 2) hs.contDiffOn one_add_one_eq_two.le fun _ h => h
  have h2 := extDeriv_fibreIntegral_add_fibreIntegral_extDeriv hV hW
    (fun p hp => hUV p.2 hp.2 p.1 hp.1) hx h1
  rw [formPullback_slide_zero, formPullback_slide_one, fibreIntegral_formPullback_slide] at h2
  rw [← h2, ← fibreIntegral_formPullback_slide (extDeriv f)]
  congr 1
  refine setIntegral_congr_fun measurableSet_Icc fun t ht => ?_
  rw [extDeriv_formPullback ((hf.differentiableOn one_ne_zero).differentiableAt
    (hU.mem_nhds (hUV x hx t ht))) hs.contDiffAt]

/-- The formula in degree zero. -/
theorem lineInt_extDeriv_zero {f : HS W → HS W [⋀^Fin 0]→L[ℝ] E} (hf : ContDiffOn ℝ 1 f U)
    {x : HS W} (hx : x ∈ V) : lineInt l (extDeriv f) x =
      f x - (f (WithLp.toLp 2 (x.fst, l))).compContinuousLinearMap (prW W) := by
  have hs : ContDiff ℝ 2 (slide l : ℝ × HS W → HS W) := contDiff_slide.comp (by fun_prop :
    ContDiff ℝ 2 fun p : ℝ × HS W => (l, p))
  have hW : IsOpen (slide l ⁻¹' U) := hU.preimage hs.continuous
  have h1 : ContDiffOn ℝ 1 (formPullback (slide l) f) (slide l ⁻¹' U) :=
    hf.formPullback hW (s := 2) hs.contDiffOn one_add_one_eq_two.le fun _ h => h
  have h2 := fibreIntegral_extDeriv_zero hW (D := V) (fun p hp => hUV p.2 hp.2 p.1 hp.1) hx h1
  rw [formPullback_slide_zero, formPullback_slide_one] at h2
  rw [← h2, ← fibreIntegral_formPullback_slide (extDeriv f)]
  refine setIntegral_congr_fun measurableSet_Icc fun t ht => ?_
  rw [extDeriv_formPullback ((hf.differentiableOn one_ne_zero).differentiableAt
    (hU.mem_nhds (hUV x hx t ht))) hs.contDiffAt]

omit hV hUV in
/-- `(l, x) ↦ ∫_l^s f₁(y, s') ds'` is of class `C^k`, where the paths stay in `U`. -/
theorem contDiffOn_lineInt {k : ℕ∞} (hf : ContDiffOn ℝ k f U) {O : Set (ℝ × HS W)} (hO : IsOpen O)
    (h : ∀ p ∈ O, ∀ t ∈ Icc (0 : ℝ) 1, slide p.1 (t, p.2) ∈ U) :
    ContDiffOn ℝ k (fun p : ℝ × HS W => lineInt p.1 f p.2) O := by
  have h1 (p : ℝ × HS W) : lineInt p.1 f p.2 = ∫ t in Icc (0 : ℝ) 1, (prS W p.2 - p.1) •
      (ContinuousAlternatingMap.curryLeftLI (𝕜 := ℝ) (E := HS W) (F := E) (n := q)
        (f (slide p.1 (t, p.2)))) (inS W 1) := by
    rw [lineInt, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_smul]
    have h2 := intervalIntegral.smul_integral_comp_add_mul (a := 0) (b := 1) (fun s =>
      (f (WithLp.toLp 2 (p.2.fst, s))).curryLeft (WithLp.toLp 2 (0, 1))) (p.2.snd - p.1) p.1
    simp only [mul_zero, add_zero, mul_one, add_sub_cancel] at h2
    rw [← h2]
    congr 1
    refine intervalIntegral.integral_congr fun t _ => ?_
    dsimp only [slide]
    rw [mul_comm t]
    rfl
  simp only [h1]
  have h2 : ContDiffOn ℝ k (fun q : (ℝ × HS W) × ℝ => f (slide q.1.1 (q.2, q.1.2)))
      (O ×ˢ Icc (0 : ℝ) 1) :=
    hf.comp (contDiff_slide.comp (by fun_prop :
      ContDiff ℝ k fun q : (ℝ × HS W) × ℝ => (q.1.1, q.2, q.1.2))).contDiffOn
      fun q hq => h q.1 hq.1 q.2 hq.2
  refine ContDiffOn.parametric_integral hO isCompact_Icc subset_rfl (n := k) ?_ (by simp)
  refine ContDiffOn.smul (ContDiff.contDiffOn (by fun_prop :
    ContDiff ℝ k fun q : (ℝ × HS W) × ℝ => prS W q.1.2 - q.1.1))
    (ContDiffOn.clm_apply ?_ contDiffOn_const)
  exact (ContinuousAlternatingMap.curryLeftLI (𝕜 := ℝ) (E := HS W) (F := E)
    (n := q)).contDiff.comp_contDiffOn h2

end Homotopy

/-! ### Forms which vanish for small `s` -/

section Minus

variable {D : Set W} {r σ₀ : ℝ} {m : ℕ}

theorem lineInt_eq_zero {f : HS W → HS W [⋀^Fin (q + 1)]→L[ℝ] E}
    (h0 : ∀ x ∈ Om D r, x.snd < σ₀ → f x = 0) {x : HS W} (hx : x ∈ Om D r) (hx0 : x.snd < σ₀) :
    lineInt 0 f x = 0 := by
  rw [lineInt, intervalIntegral.integral_of_le hx.2.1.le]
  refine setIntegral_eq_zero_of_forall_eq_zero fun s hs => ?_
  rw [h0 _ (toLp_mem_Om hx.1 ⟨hs.1, hs.2.trans_lt hx.2.2⟩) (hs.2.trans_lt hx0)]
  rfl

theorem lineInt_zero_eq {f : HS W → HS W [⋀^Fin (q + 1)]→L[ℝ] E}
    (h0 : ∀ x ∈ Om D r, x.snd < σ₀ → f x = 0) {x : HS W} (hx : x ∈ Om D r) {σ : ℝ} (hσ : 0 < σ)
    (hσ₀ : σ < σ₀) (hxσ : σ ≤ x.snd) : lineInt 0 f x = lineInt σ f x := by
  rw [lineInt, lineInt, intervalIntegral.integral_of_le hx.2.1.le,
    intervalIntegral.integral_of_le hxσ]
  refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioc
    (Ioc_subset_Ioc_left hσ.le) fun s hs => ?_
  have h1 : s ≤ σ := by
    by_contra h
    exact hs.2 ⟨not_le.1 h, hs.1.2⟩
  rw [h0 _ (toLp_mem_Om hx.1 ⟨hs.1.1, hs.1.2.trans_lt hx.2.2⟩) (h1.trans_lt hσ₀)]
  rfl

theorem extDeriv_eq_zero (hD : IsOpen D) {f : HS W → HS W [⋀^Fin m]→L[ℝ] E}
    (h0 : ∀ x ∈ Om D r, x.snd < σ₀ → f x = 0) : ∀ x ∈ Om D r, x.snd < σ₀ → extDeriv f x = 0 := by
  intro x hx hx0
  have h1 : f =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [(isOpen_Om hD r).mem_nhds hx,
      (prS W).continuous.continuousAt.eventually_lt continuousAt_const hx0] with z hz hz0
    exact h0 z hz hz0
  rw [h1.extDeriv_eq, extDeriv, fderiv_fun_const]
  exact _root_.map_zero (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ (HS W) E)

theorem slide_mem_Om {σ : ℝ} (hσ : 0 < σ) {x : HS W} (hx : x ∈ Om D r ∩ {x | σ < x.snd}) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : slide σ (t, x) ∈ Om D r := by
  have h1 : σ < x.snd := hx.2
  have h2 : x.snd < r := hx.1.2.2
  refine toLp_mem_Om hx.1.1 ⟨?_, ?_⟩ <;> nlinarith [ht.1, ht.2]

theorem isOpen_Om_inter (hD : IsOpen D) (r σ : ℝ) : IsOpen (Om D r ∩ {x | σ < x.snd}) :=
  (isOpen_Om hD r).inter (isOpen_Ioi.preimage (prS W).continuous)

/-- Lemma 16.2 (-): the identity in positive degrees, for forms of class `C¹`. -/
theorem minus_identity [CompleteSpace E] (hD : IsOpen D) (hσ : 0 < σ₀)
    {f : HS W → HS W [⋀^Fin (q + 1)]→L[ℝ] E} (hf : ContDiffOn ℝ 1 f (Om D r))
    (h0 : ∀ x ∈ Om D r, x.snd < σ₀ → f x = 0) {x : HS W} (hx : x ∈ Om D r) :
    f x = extDeriv (lineInt 0 f) x + lineInt 0 (extDeriv f) x := by
  obtain ⟨σ, hσ1, hσ2⟩ := exists_between (lt_min hσ hx.2.1)
  have hσ3 := hσ2.trans_le (min_le_left _ _)
  have hσ4 := hσ2.trans_le (min_le_right _ _)
  have h1 : lineInt 0 f =ᶠ[𝓝 x] lineInt σ f := by
    filter_upwards [(isOpen_Om_inter hD r σ).mem_nhds ⟨hx, hσ4⟩] with z hz
    exact lineInt_zero_eq h0 hz.1 hσ1 hσ3 hz.2.le
  rw [h1.extDeriv_eq, lineInt_zero_eq (extDeriv_eq_zero hD h0) hx hσ1 hσ3 hσ4.le,
    extDeriv_lineInt_add (isOpen_Om hD r) (isOpen_Om_inter hD r σ)
      (fun z hz t ht => slide_mem_Om hσ1 hz ht) hf ⟨hx, hσ4⟩,
    h0 _ (toLp_mem_Om hx.1 ⟨hσ1, hσ4.trans hx.2.2⟩) hσ3]
  exact (sub_zero _).symm

/-- Lemma 16.2 (-) in degree 0: a function which vanishes for small `s` is `k (d f)`. -/
theorem lemma_16_2_minus_zero [CompleteSpace E] (hD : IsOpen D) (hσ : 0 < σ₀)
    {f : HS W → HS W [⋀^Fin 0]→L[ℝ] E} (hf : ContDiffOn ℝ 1 f (Om D r))
    (h0 : ∀ x ∈ Om D r, x.snd < σ₀ → f x = 0) : ∀ x ∈ Om D r, f x = lineInt 0 (extDeriv f) x := by
  intro x hx
  obtain ⟨σ, hσ1, hσ2⟩ := exists_between (lt_min hσ hx.2.1)
  have hσ3 := hσ2.trans_le (min_le_left _ _)
  have hσ4 := hσ2.trans_le (min_le_right _ _)
  rw [lineInt_zero_eq (extDeriv_eq_zero hD h0) hx hσ1 hσ3 hσ4.le,
    lineInt_extDeriv_zero (isOpen_Om hD r) (isOpen_Om_inter hD r σ)
      (fun z hz t ht => slide_mem_Om hσ1 hz ht) hf ⟨hx, hσ4⟩,
    h0 _ (toLp_mem_Om hx.1 ⟨hσ1, hσ4.trans hx.2.2⟩) hσ3]
  exact (sub_zero _).symm

end Minus

/-! ### The mean over `r/2 < l < r` -/

section Plus

variable [CompleteSpace E] {D : Set W} {r : ℝ} {m : ℕ} {U V : Set (HS W)}

theorem slide_mem_of_smoothUpTo (hUD : {x : HS W | x.fst ∈ closure D ∧ x.snd ∈ Ioc 0 r} ⊆ U)
    (hr : 0 < r) {l : ℝ} (hl : l ∈ Icc (r / 2) r) {x : HS W} (hx : x ∈ Om D r) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : slide l (t, x) ∈ U := by
  have h1 : 0 < x.snd := hx.2.1
  have h2 : x.snd < r := hx.2.2
  have h3 := hl.1
  have h4 := hl.2
  have h5 : 0 < l := by linarith
  refine hUD ⟨subset_closure hx.1, ?_⟩
  have h6 : (slide l (t, x)).snd = (1 - t) * l + t * x.snd := by
    change l + t * (x.snd - l) = _
    ring
  rw [h6]
  constructor
  · rcases ht.1.eq_or_lt with h | h
    · rw [← h]
      linarith
    · have := mul_pos h h1
      nlinarith [ht.2]
  · nlinarith [ht.1, ht.2]

omit [CompleteSpace E] in
theorem integral_half (hr : 0 < r) (g : ℝ → E) :
    ∫ l in (r / 2)..r, g l = ∫ l in Icc (r / 2) r, g l := by
  rw [integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le (by linarith)]

omit [CompleteSpace E] in
theorem continuousOn_line {f : HS W → HS W [⋀^Fin m]→L[ℝ] E} (hf : ContinuousOn f U) {y : W}
    (hy : ∀ l ∈ Icc (r / 2) r, (WithLp.toLp 2 (y, l) : HS W) ∈ U) :
    ContinuousOn (fun l : ℝ => f (WithLp.toLp 2 (y, l))) (Icc (r / 2) r) := by
  refine hf.comp (f := fun l : ℝ => WithLp.toLp 2 (y, l)) ?_ hy
  simp only [toLp_eq]
  fun_prop

/-- The pullback of the mean value to the half-space. -/
theorem compContinuousLinearMap_mean (hr : 0 < r) {f : HS W → HS W [⋀^Fin m]→L[ℝ] E}
    (hf : ContinuousOn f U) {y : W} (hy : ∀ l ∈ Icc (r / 2) r, (WithLp.toLp 2 (y, l) : HS W) ∈ U) :
    (mean r f y).compContinuousLinearMap (prY W) = (2 / r) • ∫ l in Icc (r / 2) r,
      (f (WithLp.toLp 2 (y, l))).compContinuousLinearMap (prW W) := by
  have h1 := ((ContinuousAlternatingMap.compContinuousLinearMapCLM
    (inY W)).continuous.comp_continuousOn (continuousOn_line hf hy)).integrableOn_compact
      (μ := volume) isCompact_Icc
  have h2 := (ContinuousAlternatingMap.compContinuousLinearMapCLM (prY W)).integral_comp_comm h1
  rw [mean, integral_half hr]
  exact (congrArg ((2 / r) • ·) h2).symm

/-- If the lines from the points `(y, l)`, `r/2 ≤ l ≤ r`, to the points `(y, s)` of `V` stay in `U`,
the mean value of the primitives is as smooth on `V` as `f` on `U`. -/
theorem contDiffOn_average (hU : IsOpen U) (hV : IsOpen V)
    (hUV : ∀ l ∈ Icc (r / 2) r, ∀ x ∈ V, ∀ t ∈ Icc (0 : ℝ) 1, slide l (t, x) ∈ U)
    {f : HS W → HS W [⋀^Fin (q + 1)]→L[ℝ] E} {k : ℕ∞} (hf : ContDiffOn ℝ k f U) :
    ContDiffOn ℝ k (Function.uncurry fun (x : HS W) l => lineInt l f x) (V ×ˢ Icc (r / 2) r) ∧
      ContDiffOn ℝ k (fun x => ∫ l in Icc (r / 2) r, lineInt l f x) V := by
  let O : Set (ℝ × HS W) := {p | ∀ t ∈ Icc (0 : ℝ) 1, slide p.1 (t, p.2) ∈ U}
  have hO : IsOpen O := by
    refine isOpen_iff_mem_nhds.2 fun p hp => ?_
    refine isCompact_Icc.eventually_forall_of_forall_eventually
      (P := fun (p : ℝ × HS W) t => slide p.1 (t, p.2) ∈ U) fun t ht => ?_
    refine (hU.preimage (f := fun q : (ℝ × HS W) × ℝ => slide q.1.1 (q.2, q.1.2)) ?_).mem_nhds
      (hp t ht)
    exact (contDiff_slide (k := 0)).continuous.comp (by fun_prop :
      Continuous fun q : (ℝ × HS W) × ℝ => (q.1.1, q.2, q.1.2))
  have hF : ContDiffOn ℝ k (Function.uncurry fun (x : HS W) l => lineInt l f x)
      (V ×ˢ Icc (r / 2) r) :=
    (contDiffOn_lineInt hU hf hO fun p hp => hp).comp
      (f := fun p : HS W × ℝ => (p.2, p.1)) (by fun_prop)
      fun p hp t ht => hUV p.2 hp.2 p.1 hp.1 t ht
  exact ⟨hF, ContDiffOn.parametric_integral hV isCompact_Icc subset_rfl (μ := volume) (n := k) hF
    isCompact_Icc.measure_ne_top⟩

omit [CompleteSpace E] in
theorem line_mem (hUV : ∀ l ∈ Icc (r / 2) r, ∀ x ∈ V, ∀ t ∈ Icc (0 : ℝ) 1, slide l (t, x) ∈ U)
    {x : HS W} (hx : x ∈ V) : ∀ l ∈ Icc (r / 2) r, (WithLp.toLp 2 (x.fst, l) : HS W) ∈ U := by
  intro l hl
  have h := hUV l hl x hx 0 (by simp)
  rwa [slide, zero_mul, add_zero] at h

/-- The integral over `l` of the homotopy formula. -/
theorem extDeriv_average_add (hr : 0 < r) (hU : IsOpen U) (hV : IsOpen V)
    (hUV : ∀ l ∈ Icc (r / 2) r, ∀ x ∈ V, ∀ t ∈ Icc (0 : ℝ) 1, slide l (t, x) ∈ U)
    {f : HS W → HS W [⋀^Fin (q + 1)]→L[ℝ] E} (hf : ContDiffOn ℝ 1 f U) {x : HS W} (hx : x ∈ V) :
    DifferentiableAt ℝ (fun x => (2 / r) • ∫ l in (r / 2)..r, lineInt l f x) x ∧
    extDeriv (fun x => (2 / r) • ∫ l in (r / 2)..r, lineInt l f x) x +
      (2 / r) • ∫ l in (r / 2)..r, lineInt l (extDeriv f) x =
        f x - (mean r f x.fst).compContinuousLinearMap (prY W) := by
  obtain ⟨hF, hF'⟩ := contDiffOn_average (k := 1) hU hV hUV hf
  have hVx := hV.mem_nhds hx
  obtain ⟨h1, h2⟩ := extDeriv_setIntegral hVx isCompact_Icc hF
  have h3 := (hF'.differentiableOn one_ne_zero).differentiableAt hVx
  simp only [integral_half hr]
  refine ⟨h3.fun_const_smul _, ?_⟩
  have h4 (l : ℝ) (hl : l ∈ Icc (r / 2) r) : lineInt l (extDeriv f) x =
      f x - (f (WithLp.toLp 2 (x.fst, l))).compContinuousLinearMap (prW W) -
        extDeriv (lineInt l f) x := by
    rw [← extDeriv_lineInt_add hU hV (hUV l hl) hf hx, add_sub_cancel_left]
  have hy := line_mem hUV hx
  have h5 : IntegrableOn (fun l => (f (WithLp.toLp 2 (x.fst, l))).compContinuousLinearMap (prW W))
      (Icc (r / 2) r) :=
    ((ContinuousAlternatingMap.compContinuousLinearMapCLM (prW W)).continuous.comp_continuousOn
      (continuousOn_line hf.continuousOn hy)).integrableOn_compact isCompact_Icc
  have h6 : IntegrableOn (fun _ : ℝ => f x) (Icc (r / 2) r) :=
    integrableOn_const isCompact_Icc.measure_ne_top
  have h7 := (integral_sub (h6.sub h5) h2).trans (congrArg (· - _) (integral_sub h6 h5))
  rw [extDeriv_smul_fun, h1, setIntegral_congr_fun measurableSet_Icc h4,
    compContinuousLinearMap_mean hr hf.continuousOn hy]
  refine (congrArg (_ + (2 / r) • ·) h7).trans ?_
  rw [← smul_add, add_sub_cancel, smul_sub]
  congr 1
  rw [setIntegral_const, smul_smul, Real.volume_real_Icc_of_le (by linarith),
    show 2 / r * (r - r / 2) = 1 by field_simp; ring, one_smul]

/-- The formula in degree zero. -/
theorem average_extDeriv_zero (hr : 0 < r) (hU : IsOpen U) (hV : IsOpen V)
    (hUV : ∀ l ∈ Icc (r / 2) r, ∀ x ∈ V, ∀ t ∈ Icc (0 : ℝ) 1, slide l (t, x) ∈ U)
    {f : HS W → HS W [⋀^Fin 0]→L[ℝ] E} (hf : ContDiffOn ℝ 1 f U) {x : HS W} (hx : x ∈ V) :
    (2 / r) • ∫ l in (r / 2)..r, lineInt l (extDeriv f) x =
      f x - (mean r f x.fst).compContinuousLinearMap (prY W) := by
  have h4 (l : ℝ) (hl : l ∈ Icc (r / 2) r) : lineInt l (extDeriv f) x =
      f x - (f (WithLp.toLp 2 (x.fst, l))).compContinuousLinearMap (prW W) :=
    lineInt_extDeriv_zero hU hV (hUV l hl) hf hx
  have hy := line_mem hUV hx
  have h5 : IntegrableOn (fun l => (f (WithLp.toLp 2 (x.fst, l))).compContinuousLinearMap (prW W))
      (Icc (r / 2) r) :=
    ((ContinuousAlternatingMap.compContinuousLinearMapCLM (prW W)).continuous.comp_continuousOn
      (continuousOn_line hf.continuousOn hy)).integrableOn_compact isCompact_Icc
  have h6 : IntegrableOn (fun _ : ℝ => f x) (Icc (r / 2) r) :=
    integrableOn_const isCompact_Icc.measure_ne_top
  rw [integral_half hr, setIntegral_congr_fun measurableSet_Icc h4,
    compContinuousLinearMap_mean hr hf.continuousOn hy, integral_sub h6 h5, smul_sub]
  congr 1
  rw [setIntegral_const, smul_smul, Real.volume_real_Icc_of_le (by linarith),
    show 2 / r * (r - r / 2) = 1 by field_simp; ring, one_smul]

/-- `U` contains `D' × [r/2, r]` for a convex open neighbourhood `D'` of the closure of `D`. -/
theorem exists_convex_nhds [ProperSpace W] (hc : Convex ℝ D) (hb : Bornology.IsBounded D)
    (hr : 0 < r) (hU : IsOpen U) (hUD : {x : HS W | x.fst ∈ closure D ∧ x.snd ∈ Ioc 0 r} ⊆ U) :
    ∃ D' : Set W, IsOpen D' ∧ Convex ℝ D' ∧ closure D ⊆ D' ∧
      ∀ y ∈ D', ∀ l ∈ Icc (r / 2) r, (WithLp.toLp 2 (y, l) : HS W) ∈ U := by
  have hφ : Continuous fun p : W × ℝ => (WithLp.toLp 2 p : HS W) :=
    WithLp.prod_continuous_toLp 2 W ℝ
  obtain ⟨u, v, hu, -, hDu, hv, huv⟩ := generalized_tube_lemma hb.isCompact_closure
    (isCompact_Icc (a := r / 2) (b := r)) (hU.preimage hφ)
    fun p hp => hUD ⟨hp.1, (half_pos hr).trans_le hp.2.1, hp.2.2⟩
  obtain ⟨δ, hδ, h1⟩ := hb.isCompact_closure.exists_thickening_subset_open hu hDu
  exact ⟨Metric.thickening δ (closure D), Metric.isOpen_thickening, hc.closure.thickening δ,
    Metric.self_subset_thickening hδ _, fun y hy l hl => huv ⟨h1 hy, hv hl⟩⟩

section Mean

variable {D' : Set W} (hD' : IsOpen D')
  (hDU : ∀ y ∈ D', ∀ l ∈ Icc (r / 2) r, (WithLp.toLp 2 (y, l) : HS W) ∈ U)
  {f : HS W → HS W [⋀^Fin m]→L[ℝ] E}
include hDU

omit [CompleteSpace E] in
theorem contDiffOn_mean_aux {k : ℕ∞} (hf : ContDiffOn ℝ k f U) :
    ContDiffOn ℝ k (Function.uncurry fun (y : W) (l : ℝ) =>
    (f (WithLp.toLp 2 (y, l))).compContinuousLinearMap (inY W)) (D' ×ˢ Icc (r / 2) r) := by
  refine (ContinuousAlternatingMap.compContinuousLinearMapCLM (inY W)).contDiff.comp_contDiffOn
    (hf.comp (s := D' ×ˢ Icc (r / 2) r) (f := fun p : W × ℝ => (WithLp.toLp 2 p : HS W)) ?_
      fun p hp => hDU p.1 hp.1 p.2 hp.2)
  exact (WithLp.prodContinuousLinearEquiv 2 ℝ W ℝ).symm.contDiff.contDiffOn

include hD'

omit [CompleteSpace E] in
theorem contDiffOn_mean {k : ℕ∞} (hf : ContDiffOn ℝ k f U) (hr : 0 < r) :
    ContDiffOn ℝ k (mean r f) D' := by
  have h1 : mean r f = fun y => (2 / r) • ∫ l in Icc (r / 2) r,
      (f (WithLp.toLp 2 (y, l))).compContinuousLinearMap (inY W) :=
    funext fun y => congrArg _ (integral_half hr _)
  rw [h1]
  exact (ContDiffOn.parametric_integral hD' isCompact_Icc subset_rfl (μ := volume) (n := k)
    (contDiffOn_mean_aux hDU hf) isCompact_Icc.measure_ne_top).const_smul _

/-- `d` commutes with the mean value. -/
theorem extDeriv_mean (hf : ContDiffOn ℝ 1 f U) (hr : 0 < r) (hU : IsOpen U) {y : W} (hy : y ∈ D') :
    extDeriv (mean r f) y = mean r (extDeriv f) y := by
  have h1 : mean r f = fun y => (2 / r) • ∫ l in Icc (r / 2) r,
      (f (WithLp.toLp 2 (y, l))).compContinuousLinearMap (inY W) :=
    funext fun y => congrArg _ (integral_half hr _)
  rw [h1, extDeriv_smul_fun, (extDeriv_setIntegral (hD'.mem_nhds hy) isCompact_Icc
    (contDiffOn_mean_aux (k := 1) hDU hf)).1, mean, integral_half hr]
  congr 1
  refine setIntegral_congr_fun measurableSet_Icc fun l hl => ?_
  have h2 : HasFDerivAt (fun y : W => (WithLp.toLp 2 (y, l) : HS W)) (inY W) y := by
    simp only [toLp_eq]
    exact (inY W).hasFDerivAt.add_const _
  have h3 : ContDiff ℝ 2 fun y : W => (WithLp.toLp 2 (y, l) : HS W) := by
    simp only [toLp_eq]
    fun_prop
  have h4 := extDeriv_formPullback (f := fun y : W => (WithLp.toLp 2 (y, l) : HS W))
    ((hf.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds (hDU y hy l hl))) h3.contDiffAt
  have h5 : (fun y => (f (WithLp.toLp 2 (y, l))).compContinuousLinearMap (inY W)) =
      formPullback (fun y : W => (WithLp.toLp 2 (y, l) : HS W)) f := by
    funext z
    have h6 : HasFDerivAt (fun y : W => (WithLp.toLp 2 (y, l) : HS W)) (inY W) z := by
      simp only [toLp_eq]
      exact (inY W).hasFDerivAt.add_const _
    rw [formPullback, h6.fderiv]
  rw [h5, h4, formPullback, h2.fderiv]
  rfl

end Mean

section Cone

variable [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W] {ρ : Measure W}
  [IsProbabilityMeasure ρ] {B : Set W}

theorem coneForm_congr {n : ℕ} {D' : Set W} (hc : Convex ℝ D') (hBD : B ⊆ D')
    (hB : ∀ᵐ y ∂ρ, y ∈ B) {ω ω' : W → W [⋀^Fin (n + 1)]→L[ℝ] E} (h : ∀ y ∈ D', ω y = ω' y) {y : W}
    (hy : y ∈ D') : coneForm ρ ω y = coneForm ρ ω' y := by
  refine integral_congr_ae ?_
  filter_upwards [ae_prod_Icc_mem hB] with p hp
  rw [coneIntegrand, coneIntegrand, h _ (hc.add_smul_sub_mem (hBD hp.1) hy hp.2)]

section Core

variable {D' : Set W} (hr : 0 < r) (hU : IsOpen U) (hV : IsOpen V)
  (hUV : ∀ l ∈ Icc (r / 2) r, ∀ x ∈ V, ∀ t ∈ Icc (0 : ℝ) 1, slide l (t, x) ∈ U)
  (hD' : IsOpen D') (hc' : Convex ℝ D')
  (hDU : ∀ y ∈ D', ∀ l ∈ Icc (r / 2) r, (WithLp.toLp 2 (y, l) : HS W) ∈ U)
  (hVD : ∀ x ∈ V, x.fst ∈ D') (hBc : IsCompact B) (hBD : B ⊆ D') (hB : ∀ᵐ y ∂ρ, y ∈ B)
include hr hU hV hUV hD' hc' hDU hVD hBc hBD hB

theorem contDiffOn_kPlus {k : ℕ∞} {f : HS W → HS W [⋀^Fin (q + 1)]→L[ℝ] E}
    (hf : ContDiffOn ℝ k f U) : ContDiffOn ℝ k (kPlus ρ r f) V := by
  have h1 := (contDiffOn_average hU hV hUV hf).2
  have h2 := contDiffOn_coneForm hD' hc' hBc hBD hB (contDiffOn_mean hD' hDU hf hr)
  have h3 := (ContinuousAlternatingMap.compContinuousLinearMapCLM (𝕜 := ℝ) (F := E) (ι := Fin q)
    (prY W)).contDiff.comp_contDiffOn (h2.comp (prY W).contDiff.contDiffOn hVD)
  have h4 : kPlus ρ r f = fun x => (2 / r) • (∫ l in Icc (r / 2) r, lineInt l f x) +
      (coneForm ρ (mean r f) (prY W x)).compContinuousLinearMap (prY W) :=
    funext fun x => congrArg (· + _) (congrArg _ (integral_half hr _))
  rw [h4]
  exact (h1.const_smul _).add h3

/-- The identity in positive degrees, for `x ∈ V` and forms on `U`. -/
theorem kPlus_identity {f : HS W → HS W [⋀^Fin (q + 1)]→L[ℝ] E} (hf : ContDiffOn ℝ 1 f U)
    {x : HS W} (hx : x ∈ V) : f x = extDeriv (kPlus ρ r f) x + kPlus ρ r (extDeriv f) x := by
  have hy : prY W x ∈ D' := hVD x hx
  obtain ⟨h1, h2⟩ := extDeriv_average_add hr hU hV hUV hf hx
  have h3 := contDiffOn_mean (k := 1) hD' hDU hf hr
  have h4 := ((contDiffOn_coneForm hD' hc' hBc hBD hB (k := 1)
    h3).differentiableOn one_ne_zero).differentiableAt (hD'.mem_nhds hy)
  have h5 : (fun x => (coneForm ρ (mean r f) (prY W x)).compContinuousLinearMap (prY W)) =
      formPullback (prY W) (coneForm ρ (mean r f)) := by
    funext z
    rw [formPullback, (prY W).fderiv]
  have h6 := DifferentiableAt.formPullback h4 (prY W).contDiff.contDiffAt
  have h7 := extDeriv_formPullback h4 ((prY W).contDiff.contDiffAt (n := 2) (x := x))
  have h8 := extDeriv_coneForm_add_coneForm_extDeriv hD' hc' hBc hBD hB h3 hy
  have h9 := coneForm_congr (ρ := ρ) hc' hBD hB
    (fun y hy => extDeriv_mean hD' hDU hf hr hU hy) hy
  have h10 : extDeriv (kPlus ρ r f) x =
      extDeriv (fun x => (2 / r) • ∫ l in (r / 2)..r, lineInt l f x) x +
        (extDeriv (coneForm ρ (mean r f)) (prY W x)).compContinuousLinearMap (prY W) := by
    refine (extDeriv_fun_add h1 (h5 ▸ h6)).trans ?_
    rw [h5, h7, formPullback, (prY W).fderiv]
  have h11 := (ContinuousAlternatingMap.compContinuousLinearMapCLM (𝕜 := ℝ) (F := E)
    (prY W)).map_add (extDeriv (coneForm ρ (mean r f)) (prY W x))
      (coneForm ρ (extDeriv (mean r f)) (prY W x))
  rw [h8, h9] at h11
  rw [h10, kPlus, add_add_add_comm, h2]
  exact (sub_add_cancel (f x) _).symm.trans (congrArg (f x -
    (mean r f x.fst).compContinuousLinearMap (prY W) + ·) h11)

/-- The identity in degree 0. -/
theorem kPlus_identity_zero {f : HS W → HS W [⋀^Fin 0]→L[ℝ] E} (hf : ContDiffOn ℝ 1 f U)
    {x : HS W} (hx : x ∈ V) : f x ![] - piPlus ρ r f = kPlus ρ r (extDeriv f) x ![] := by
  have hy : prY W x ∈ D' := hVD x hx
  have h2 := average_extDeriv_zero hr hU hV hUV hf hx
  have h3 := contDiffOn_mean (k := 1) hD' hDU hf hr
  have h8 := coneForm_extDeriv_zero hD' hc' hBc hBD hB h3 hy
  have h9 := coneForm_congr (ρ := ρ) hc' hBD hB
    (fun y hy => extDeriv_mean hD' hDU hf hr hU hy) hy
  have h4 : Integrable (mean r f) ρ := by
    have h5 := (h3.continuousOn.mono hBD).integrableOn_compact (μ := ρ) hBc
    rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem hB] at h5
  have h5 : piPlus ρ r f = (∫ y, mean r f y ∂ρ) ![] :=
    (ContinuousAlternatingMap.apply ℝ W E ![]).integral_comp_comm h4
  have h6 (α : W [⋀^Fin 0]→L[ℝ] E) : α.compContinuousLinearMap (prY W) ![] = α ![] :=
    congrArg α (Subsingleton.elim _ _)
  rw [kPlus, h2, ← h9, h8, h5, _root_.add_apply, _root_.sub_apply, h6, h6, _root_.sub_apply]
  exact (sub_add_sub_cancel _ _ _).symm

end Core

variable (hD : IsOpen D) (hc : Convex ℝ D) (hb : Bornology.IsBounded D) (hr : 0 < r)
  (hBc : IsCompact B) (hBD : B ⊆ closure D) (hB : ∀ᵐ y ∂ρ, y ∈ B)
include hD hc hb hr hBc hBD hB

/-- Lemma 16.2 (+): the identity in positive degrees. -/
theorem plus_identity {f : HS W → HS W [⋀^Fin (q + 1)]→L[ℝ] E} (hf : SmoothUpTo D r f) {x : HS W}
    (hx : x ∈ Om D r) : f x = extDeriv (kPlus ρ r f) x + kPlus ρ r (extDeriv f) x := by
  obtain ⟨U, hU, hUD, hf⟩ := hf
  obtain ⟨D', hD', hc', hDD', hDU⟩ := exists_convex_nhds hc hb hr hU hUD
  exact kPlus_identity hr hU (isOpen_Om hD r)
    (fun l hl x hx t ht => slide_mem_of_smoothUpTo hUD hr hl hx ht) hD' hc' hDU
    (fun x hx => hDD' (subset_closure hx.1)) hBc (hBD.trans hDD') hB hf hx

/-- Lemma 16.2 (+): the identity in degree 0. -/
theorem plus_identity_zero {f : HS W → HS W [⋀^Fin 0]→L[ℝ] E} (hf : SmoothUpTo D r f) {x : HS W}
    (hx : x ∈ Om D r) : f x ![] - piPlus ρ r f = kPlus ρ r (extDeriv f) x ![] := by
  obtain ⟨U, hU, hUD, hf⟩ := hf
  obtain ⟨D', hD', hc', hDD', hDU⟩ := exists_convex_nhds hc hb hr hU hUD
  exact kPlus_identity_zero hr hU (isOpen_Om hD r)
    (fun l hl x hx t ht => slide_mem_of_smoothUpTo hUD hr hl hx ht) hD' hc' hDU
    (fun x hx => hDD' (subset_closure hx.1)) hBc (hBD.trans hDD') hB hf hx

end Cone

end Plus

end Defs

end LeanBridge.HalfSpace
