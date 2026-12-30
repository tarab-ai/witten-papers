/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Hodge.BoundedHomotopyExamples
import Geomlib.Hodge.CompleteExamples
import Geomlib.Hodge.ProductWedge
import Geomlib.Hodge.Support
import Geomlib.Manifold.Complete.Examples

/-!
# Examples for products: the line times an annulus

Neither factor is compact, and `d` on the line does not have closed range. Let `dθ` be the angular
form on an annulus.

* `HodgeExamples.boxLp_notMem_l2Exact`: the form `1_[0,1] dt` on the line has no primitive in `L²`,
  since its primitives are the functions `ramp + c`. So the exact forms on the line are not closed
  in `L²` (`HodgeExamples.not_isClosed_l2Exact_line`).
* `HodgeExamples.wedge_angularLp_mem_l2Exact_iff`: for `f ∈ L²(ℝ)` the form `f(t) dt ∧ dθ` on the
  product is exact in `L²` if and only if `f = g'` with `g ∈ L²(ℝ)`.
* `HodgeExamples.exists_isHomotopy_annuli`: for the pair of annuli `2 < |z| < 3` and `1 < |z| < 4`
  all hypotheses of Künneth's theorem with loss of domain, `LpForm.exists_primitive_prod`, hold.
* `HodgeExamples.exists_primitive_line_annuli`: the theorem for this pair and the closed form
  `1_[0,1](t) dt ∧ dθ`. The coefficient of degree `(1, 1)` is not zero, and the form is not exact on
  the product with the smaller annulus (`HodgeExamples.boxAngularLp_closed_not_exact`).
* `HodgeExamples.eq_prodForm_interval_annuli`: the theorem in degree 0, on the product of the
  interval `(0, 1)` and the pair of annuli.
-/

open Set Filter MeasureTheory Module Bundle Metric
open scoped Manifold Topology ENNReal NNReal InnerProductSpace
open FormExamples LpForm

local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace HodgeExamples

/-! ### The form `1_[0,1] dt` on the line -/

/-- The function that is 0 for `x ≤ 0`, `x` between 0 and 1, and 1 for `x ≥ 1`. -/
noncomputable def ramp (x : ℝ) : ℝ := max 0 (min x 1)

theorem lipschitzWith_ramp : LipschitzWith 1 ramp :=
  (LipschitzWith.id.min_const 1).const_max 0

theorem deriv_ramp {x : ℝ} (h0 : x ≠ 0) (h1 : x ≠ 1) :
    deriv ramp x = (Icc (0 : ℝ) 1).indicator (fun _ => (1 : ℝ)) x := by
  rcases lt_or_gt_of_ne h0 with h | h
  · have h2 : x ∉ Icc (0 : ℝ) 1 := fun h2 => h2.1.not_gt h
    rw [indicator_of_notMem h2]
    refine (EventuallyEq.deriv_eq (f := fun _ => (0 : ℝ)) ?_).trans (deriv_const _ _)
    filter_upwards [gt_mem_nhds h] with y hy
    exact max_eq_left ((min_le_left _ _).trans hy.le)
  rcases lt_or_gt_of_ne h1 with h2 | h2
  · have h3 : x ∈ Icc (0 : ℝ) 1 := ⟨h.le, h2.le⟩
    rw [indicator_of_mem h3]
    refine (EventuallyEq.deriv_eq (f := fun y => y) ?_).trans (deriv_id _)
    filter_upwards [lt_mem_nhds h, gt_mem_nhds h2] with y hy hy'
    rw [ramp, min_eq_left hy'.le, max_eq_right hy.le]
  · have h3 : x ∉ Icc (0 : ℝ) 1 := fun h3 => h3.2.not_gt h2
    rw [indicator_of_notMem h3]
    refine (EventuallyEq.deriv_eq (f := fun _ => (1 : ℝ)) ?_).trans (deriv_const _ _)
    filter_upwards [lt_mem_nhds h2] with y hy
    rw [ramp, min_eq_right hy.le, max_eq_right zero_le_one]

/-- The form `1_[0,1] dt`. -/
noncomputable def boxForm (x : ℝ) : ℝ [⋀^Fin 1]→L[ℝ] ℝ :=
  (Icc (0 : ℝ) 1).indicator (fun _ => (1 : ℝ)) x • dt

/-- The derivative of the function `ramp` is `1_[0,1] dt`. -/
theorem weak_ramp : MHasWeakExtDeriv 𝓘(ℝ, ℝ) univ (fun x => const ℝ (ramp x)) boxForm := by
  refine (mhasWeakExtDeriv_iff volume).2 ?_
  have h := (weak_const 1 isOpen_univ).lipschitz_smul
    lipschitzWith_ramp.locallyLipschitz.locallyLipschitzOn
  refine h.congr_ae ?_ ?_
  · refine .of_forall fun x _ => ?_
    exact (smul_const _ 1).trans (by rw [mul_one])
  · have h1 : ∀ᵐ x : ℝ, x ∉ ({0, 1} : Set ℝ) := (Set.toFinite _).countable.ae_notMem _
    filter_upwards [h1] with x hx _
    rw [mem_insert_iff, mem_singleton_iff, not_or] at hx
    rw [oneWedge_const, fderiv_apply_one_eq_deriv, mul_one, smul_zero, add_zero,
      deriv_ramp hx.1 hx.2, boxForm]

theorem memLpForm_boxForm : MemLpForm 𝓘(ℝ, ℝ) boxForm 2 (volume : Measure ℝ) :=
  memLpForm_smul_dt (memLp_indicator_const (μ := (volume : Measure ℝ)) 2
    (measurableSet_Icc (a := (0 : ℝ)) (b := 1)).nullMeasurableSet (1 : ℝ)
    (.inr measure_Icc_lt_top.ne))

/-- The form `1_[0,1] dt` in `L²` on the line. -/
noncomputable def boxLp : LpForm 𝓘(ℝ, ℝ) ℝ 1 2 (volume : Measure ℝ) := memLpForm_boxForm.toLp

theorem coeFn_boxLp : ∀ᵐ x : ℝ, boxLp x = boxForm x := coeFn_toLp _

theorem isLocallyHaarOn_line : IsLocallyHaarOn 𝓘(ℝ, ℝ) univ (volume : Measure ℝ) :=
  isLocallyHaarOn_univ_of_isAddHaar volume

/-- A constant function on a set of infinite length that is in `L²` is zero. -/
private theorem eq_zero_of_memLp {f : ℝ → ℝ} (hf : MemLp f 2) {s : Set ℝ} (hs : MeasurableSet s)
    (hs' : volume s = ⊤) {c : ℝ} (h : ∀ x ∈ s, f x = c) : c = 0 := by
  have h1 : MemLp (fun _ => c) 2 (volume.restrict s) :=
    (memLp_congr_ae ((ae_restrict_mem hs).mono h)).1 (hf.restrict s)
  refine ((memLp_const_iff ENNReal.ofNat_ne_top).1 h1).resolve_right fun h2 => ?_
  rw [Measure.restrict_apply_univ, hs'] at h2
  exact lt_irrefl _ h2

/-- The primitives of `1_[0,1] dt` are the functions `ramp + c`. -/
private theorem exists_eq_ramp_add {u : ℝ → ℝ [⋀^Fin 0]→L[ℝ] ℝ}
    (hu : MHasWeakExtDeriv 𝓘(ℝ, ℝ) univ u boxForm) : ∃ c, ∀ᵐ x, u x ![] = ramp x + c := by
  have h1 : MHasWeakExtDeriv 𝓘(ℝ, ℝ) univ (fun x => u x + (-1 : ℝ) • const ℝ (ramp x))
      fun _ => 0 := by
    refine (hu.add (weak_ramp.const_smul (-1))).congr (fun _ _ => rfl) fun x _ => ?_
    change boxForm x + (-1 : ℝ) • boxForm x = 0
    rw [neg_one_smul, add_neg_cancel]
  obtain ⟨c, hc⟩ := h1.exists_ae_eq_const isLocallyHaarOn_line subset_rfl isPreconnected_univ
  refine ⟨c, hc.mono fun x hx => ?_⟩
  have h2 : u x ![] + (-1 : ℝ) • ramp x = c :=
    congrArg (fun T : ℝ [⋀^Fin 0]→L[ℝ] ℝ => T ![]) (hx (mem_univ x))
  rw [neg_one_smul] at h2
  linarith

private theorem not_memLp_ramp_add (c : ℝ) : ¬ MemLp (fun x => ramp x + c) 2 volume := by
  intro h
  have h1 : c = 0 := eq_zero_of_memLp h measurableSet_Iio (s := Iio 0) Real.volume_Iio
    fun x hx => by
      rw [ramp, max_eq_left ((min_le_left _ _).trans (le_of_lt hx)), zero_add]
  have h2 : 1 + c = 0 := eq_zero_of_memLp h measurableSet_Ioi (s := Ioi 1) Real.volume_Ioi
    fun x hx => by
      rw [ramp, min_eq_right (le_of_lt hx), max_eq_right zero_le_one]
  linarith

/-- **The form `1_[0,1] dt` has no primitive in `L²` on the line.** Its primitives are the functions
`ramp + c`, and none of them is in `L²` near both ends. -/
theorem boxLp_notMem_l2Exact : boxLp ∉ l2Exact 𝓘(ℝ, ℝ) ℝ volume univ ℝ 1 := by
  intro h
  obtain ⟨u, hu⟩ := (mem_l2Exact_succ isLocallyHaarOn_line).1 h
  obtain ⟨c, hc⟩ := exists_eq_ramp_add (hu.congr_ae isLocallyHaarOn_line subset_rfl
    (.of_forall fun _ _ => rfl) (coeFn_boxLp.mono fun x hx _ => hx))
  let L : FormFibre ℝ ℝ 0 →L[ℝ] ℝ := (ContinuousAlternatingMap.apply ℝ ℝ ℝ ![]) ∘L
    (FormFibre.equivL ℝ ℝ 0 : _ →L[ℝ] ℝ [⋀^Fin 0]→L[ℝ] ℝ)
  have h2 : MemLp (fun x => u x ![]) 2 volume :=
    L.comp_memLp' (memLpForm_iff_memLp.1 u.memLpForm)
  exact not_memLp_ramp_add c ((memLp_congr_ae hc).1 h2)

theorem boxLp_mem_l2Closed : boxLp ∈ l2Closed 𝓘(ℝ, ℝ) ℝ volume univ ℝ 1 := by
  refine (mem_l2Closed_iff isLocallyHaarOn_line).2 ?_
  exact weak_ramp.weak_dd.congr_ae isLocallyHaarOn_line subset_rfl
    (coeFn_boxLp.mono fun x hx _ => hx.symm) (.of_forall fun _ _ => rfl)

/-- **On the line the exact forms of degree 1 are not closed in `L²`**: every form of degree 1 is
closed, and there is no harmonic form except zero, so the exact forms are dense. -/
theorem not_isClosed_l2Exact_line :
    ¬ IsClosed (SetLike.coe (l2Exact 𝓘(ℝ, ℝ) ℝ (volume : Measure ℝ) univ ℝ 1)) := by
  intro h
  have h1 := harmonic_sup_l2Exact (F := ℝ) (𝕜 := ℝ) isLocallyHaarOn_line 1
  rw [harmonic_euclidean, bot_sup_eq, h.submodule_topologicalClosure_eq] at h1
  exact boxLp_notMem_l2Exact (h1.ge boxLp_mem_l2Closed)

/-! ### A pair of annuli, times the line -/

/-- The product metric on `ℝ × ℂ`. -/
noncomputable local instance instLinePlaneMetric :
    RiemannianBundle (fun z : ℝ × ℂ => TangentSpace (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) z) :=
  (exists_isProdMetric 𝓘(ℝ, ℝ) ℝ 𝓘(ℝ, ℂ) ℂ).choose

theorem isProdMetric_line_plane : IsProdMetric 𝓘(ℝ, ℝ) ℝ 𝓘(ℝ, ℂ) ℂ :=
  (exists_isProdMetric 𝓘(ℝ, ℝ) ℝ 𝓘(ℝ, ℂ) ℂ).choose_spec.1

local instance : IsContinuousRiemannianBundle (ℝ × ℂ)
    (fun z : ℝ × ℂ => TangentSpace (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) z) :=
  (exists_isProdMetric 𝓘(ℝ, ℝ) ℝ 𝓘(ℝ, ℂ) ℂ).choose_spec.2

theorem isLocallyHaarOn_annulus (a b : ℝ) :
    IsLocallyHaarOn 𝓘(ℝ, ℂ) (openAnnulus a b) (volume.restrict (openAnnulus a b)) :=
  (isLocallyHaarOn_univ_of_isAddHaar volume).restrict (isOpen_openAnnulus a b) (subset_univ _)

variable {a b : ℝ}

/-- The angular form is not a limit of exact forms in `L²` on an annulus. -/
theorem angularLp_notMem_topologicalClosure (ha : 0 < a) (hab : a < b) :
    angularLp ha b ∉ (l2Exact 𝓘(ℝ, ℂ) ℝ (volume.restrict (openAnnulus a b)) (openAnnulus a b)
      ℝ 1).topologicalClosure := by
  intro h
  obtain ⟨w, hw, h1⟩ := exists_mem_adjoint_weakGraph (u := angularLp ha b)
    (isLocallyHaarOn_univ_of_isAddHaar (volume : Measure ℂ)) (isOpen_openAnnulus a b) <| by
      have h2 := not_exact_smul_angularLp ha hab one_ne_zero
      rwa [one_smul] at h2
  have h2 : l2Exact 𝓘(ℝ, ℂ) ℝ (volume.restrict (openAnnulus a b)) (openAnnulus a b) ℝ 1 ≤
      (innerSL ℝ w).ker := by
    rintro v ⟨⟨u, v⟩, huv, rfl⟩
    have h3 := (Submodule.mem_adjoint_iff _ _).1 hw u v huv
    rw [inner_zero_right, sub_zero, real_inner_comm] at h3
    exact h3
  exact h1 (Submodule.topologicalClosure_minimal _ h2 (innerSL ℝ w).isClosed_ker h)

/-- **The form `f(t) dt ∧ dθ` on the product of the line and an annulus is exact in `L²` if and only
if `f = g'` with `g ∈ L²(ℝ)`.** -/
theorem wedge_angularLp_mem_l2Exact_iff (ha : 0 < a) (hab : a < b)
    (η : LpForm 𝓘(ℝ, ℝ) ℝ 1 2 volume) :
    wedgeProd isProdMetric_line_plane isLocallyHaarOn_line (isLocallyHaarOn_annulus a b) η
        (angularLp ha b) ∈ l2Exact (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) ℝ
          ((volume : Measure ℝ).prod (volume.restrict (openAnnulus a b)))
          (univ ×ˢ openAnnulus a b) ℝ 2 ↔
      ∃ g : LpForm 𝓘(ℝ, ℝ) ℝ 0 2 volume, MHasWeakExtDeriv 𝓘(ℝ, ℝ) univ g η :=
  (wedgeProd_mem_l2Exact_iff (Submodule.mem_relKer_iff.2 (angularLp_mem_weakGraph ha b))
    (angularLp_notMem_topologicalClosure ha hab)).trans
      (mem_l2Exact_succ isLocallyHaarOn_line)

theorem restrict_openAnnulus_le :
    (volume : Measure ℂ).restrict (openAnnulus 2 3) ≤ volume.restrict (openAnnulus 1 4) :=
  Measure.restrict_mono (subset_closure.trans closure_openAnnulus_subset_openAnnulus) le_rfl

theorem ofMeasureLE_angularLp :
    ofMeasureLE ℝ restrict_openAnnulus_le (angularLp one_pos 4) = angularLp two_pos 3 := by
  refine ext ?_
  filter_upwards [coeFn_ofMeasureLE ℝ restrict_openAnnulus_le (angularLp one_pos 4),
    ae_restrict_of_ae_restrict_of_subset (subset_closure.trans
      closure_openAnnulus_subset_openAnnulus) (coeFn_angularLp one_pos 4),
    coeFn_angularLp two_pos 3] with z h1 h2 h3
  exact h1.trans (h2.trans h3.symm)

/-- The hypotheses of `LpForm.exists_primitive_prod` for the pair of annuli. The operator `C` is not
zero at the angular form. -/
theorem exists_isHomotopy_annuli :
    ∃ (Z : ∀ p, Submodule ℝ (LpForm 𝓘(ℝ, ℂ) ℝ p 2 (volume.restrict (openAnnulus 2 3))))
      (T : ∀ p, LpForm 𝓘(ℝ, ℂ) ℝ (p + 1) 2 (volume.restrict (openAnnulus 1 4)) →L[ℝ]
        LpForm 𝓘(ℝ, ℂ) ℝ p 2 (volume.restrict (openAnnulus 2 3)))
      (C : ∀ p, LpForm 𝓘(ℝ, ℂ) ℝ p 2 (volume.restrict (openAnnulus 1 4)) →L[ℝ] Z p) (a : ℝ),
      0 ≤ a ∧ (∀ p, ‖T p‖ ≤ a) ∧ (∀ p, FiniteDimensional ℝ (Z p)) ∧
      (∀ p, ∀ z ∈ Z p, MHasWeakExtDeriv 𝓘(ℝ, ℂ) (openAnnulus 2 3) z fun _ => 0) ∧
      (∀ p, ∀ v ∈ l2Exact 𝓘(ℝ, ℂ) ℝ (volume.restrict (openAnnulus 1 4)) (openAnnulus 1 4) ℝ p,
        C p v = 0) ∧
      IsHomotopy
        (fun p => weakGraph 𝓘(ℝ, ℂ) ℝ p 2 (volume.restrict (openAnnulus 1 4)) (openAnnulus 1 4) ℝ)
        (fun p => weakGraph 𝓘(ℝ, ℂ) ℝ p 2 (volume.restrict (openAnnulus 2 3)) (openAnnulus 2 3) ℝ)
        T (fun p => ofMeasureLE ℝ restrict_openAnnulus_le - (Z p).subtypeL ∘L C p) ∧
      C 1 (angularLp one_pos 4) ≠ 0 := by
  obtain ⟨Z, T, C, a, ha, hZ, hZ', hC, hT⟩ := exists_isHomotopy_of_isCompact_closure (F := ℝ)
    (𝕜 := ℝ) (isLocallyHaarOn_univ_of_isAddHaar (volume : Measure ℂ)) (isOpen_openAnnulus 2 3)
    (isOpen_openAnnulus 1 4) (isCompact_closure_openAnnulus 2 3)
    closure_openAnnulus_subset_openAnnulus
  refine ⟨Z, T, C, a, (norm_nonneg _).trans (ha 0), ha, hZ, hZ', fun p v hv => ?_, hT, fun h => ?_⟩
  · cases p with
    | zero => rw [mem_l2Exact_zero.1 hv, map_zero]
    | succ p =>
      obtain ⟨u, hu, rfl⟩ := hv
      exact hC p u hu
  · -- the angular form is not exact on the smaller annulus
    have h1 := hT.mem_of_closed (angularLp_mem_weakGraph one_pos 4)
    have h2 : ofMeasureLE ℝ restrict_openAnnulus_le (angularLp one_pos 4) -
        (Z 1).subtypeL (C 1 (angularLp one_pos 4)) = angularLp two_pos 3 := by
      rw [h, map_zero, sub_zero, ofMeasureLE_angularLp]
    refine angularLp_notMem_topologicalClosure two_pos (b := 3) (by norm_num)
      (Submodule.le_topologicalClosure _ ?_)
    rw [← h2]
    exact ⟨_, h1, rfl⟩

/-- The form `1_[0,1](t) dt ∧ dθ` on the product of the line and the annulus `1 < |z| < 4`. -/
noncomputable def boxAngularLp : LpForm (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) ℝ 2 2
    ((volume : Measure ℝ).prod (volume.restrict (openAnnulus 1 4))) :=
  wedgeProd isProdMetric_line_plane isLocallyHaarOn_line (isLocallyHaarOn_annulus 1 4) boxLp
    (angularLp one_pos 4)

theorem prod_restrict_openAnnulus_le :
    (volume : Measure ℝ).prod ((volume : Measure ℂ).restrict (openAnnulus 2 3)) ≤
      (volume : Measure ℝ).prod (volume.restrict (openAnnulus 1 4)) :=
  Measure.prod_mono le_rfl restrict_openAnnulus_le

theorem ofMeasureLE_boxAngularLp : ofMeasureLE ℝ prod_restrict_openAnnulus_le boxAngularLp =
    wedgeProd isProdMetric_line_plane isLocallyHaarOn_line (isLocallyHaarOn_annulus 2 3) boxLp
      (angularLp two_pos 3) := by
  refine (ofMeasureLE_wedgeProd (𝕜 := ℝ) (hg := isProdMetric_line_plane)
    (hν := isLocallyHaarOn_line) (hμ := isLocallyHaarOn_annulus 1 4) (isLocallyHaarOn_annulus 2 3)
    restrict_openAnnulus_le prod_restrict_openAnnulus_le boxLp (angularLp one_pos 4)).trans ?_
  rw [ofMeasureLE_angularLp]

/-- The form is closed, and it is not exact in `L²` on the product with the smaller annulus. -/
theorem boxAngularLp_closed_not_exact :
    MHasWeakExtDeriv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (univ ×ˢ openAnnulus 1 4) boxAngularLp (fun _ => 0) ∧
      ofMeasureLE ℝ prod_restrict_openAnnulus_le boxAngularLp ∉
        l2Exact (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) ℝ
          ((volume : Measure ℝ).prod (volume.restrict (openAnnulus 2 3)))
          (univ ×ˢ openAnnulus 2 3) ℝ 2 := by
  constructor
  · refine (mem_l2Closed_iff (𝕜 := ℝ)
      (isLocallyHaarOn_line.prod (isLocallyHaarOn_annulus 1 4))).1 ?_
    exact wedgeProd_mem_l2Closed boxLp_mem_l2Closed
      (Submodule.mem_relKer_iff.2 (angularLp_mem_weakGraph one_pos 4))
  · rw [ofMeasureLE_boxAngularLp, wedge_angularLp_mem_l2Exact_iff two_pos (by norm_num)]
    exact fun h => boxLp_notMem_l2Exact ((mem_l2Exact_succ isLocallyHaarOn_line).2 h)

/-- **Künneth's theorem with loss of domain, on the line times a pair of annuli.** Neither factor is
compact, and the annulus `2 < |z| < 3` is relatively compact in `1 < |z| < 4`. The closed form
`1_[0,1](t) dt ∧ dθ` is the sum of `∑ κ ∧ k` and of an exact form on the smaller domain. The
coefficient `κ` of degree `(1, 1)` is not zero. -/
theorem exists_primitive_line_annuli :
    ∃ (Z : ∀ p, Submodule ℝ (LpForm 𝓘(ℝ, ℂ) ℝ p 2 (volume.restrict (openAnnulus 2 3))))
      (C : ∀ p, LpForm 𝓘(ℝ, ℂ) ℝ p 2 (volume.restrict (openAnnulus 1 4)) →L[ℝ] Z p)
      (κ : ∀ q p, LpForm 𝓘(ℝ, ℝ) (Z p) q 2 volume)
      (e : LpForm (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) ℝ 1 2
        ((volume : Measure ℝ).prod (volume.restrict (openAnnulus 2 3)))),
      (∀ p, FiniteDimensional ℝ (Z p)) ∧
      (∀ p, ∀ z ∈ Z p, MHasWeakExtDeriv 𝓘(ℝ, ℂ) (openAnnulus 2 3) z fun _ => 0) ∧
      (∀ q p, κ q p = mapValues (C p) (component ℝ isProdMetric_line_plane isLocallyHaarOn_line
        (isLocallyHaarOn_annulus 1 4) q p boxAngularLp)) ∧
      (∀ q p, MHasWeakExtDeriv 𝓘(ℝ, ℝ) univ (κ q p) fun _ => 0) ∧
      MHasWeakExtDeriv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (univ ×ˢ openAnnulus 2 3) e
        (ofMeasureLE ℝ prod_restrict_openAnnulus_le boxAngularLp -
          prodForm isProdMetric_line_plane isLocallyHaarOn_line (isLocallyHaarOn_annulus 2 3)
            (fun p => (Z p).subtypeL) κ 2 : LpForm (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) ℝ 2 2
              ((volume : Measure ℝ).prod (volume.restrict (openAnnulus 2 3)))) ∧
      κ 1 1 ≠ 0 := by
  obtain ⟨Z, T, C, a, ha0, ha, hZ, hZ', hC, hT, hC1⟩ := exists_isHomotopy_annuli
  have hZc (p : ℕ) : CompleteSpace (Z p) := FiniteDimensional.completeSpace ℝ _
  obtain ⟨e, -, h1, h2⟩ := exists_primitive_prod (hg := isProdMetric_line_plane)
    (hν := isLocallyHaarOn_line) (hμ := isLocallyHaarOn_annulus 1 4)
    (hμ' := isLocallyHaarOn_annulus 2 3) (n := 1) (G := fun p => Z p)
    (k := fun p => (Z p).subtypeL) (C := C) (T := T) restrict_openAnnulus_le
    prod_restrict_openAnnulus_le hC hT ha0 (fun p _ => ha p) boxAngularLp_closed_not_exact.1
  refine ⟨Z, C, _, e, hZ, hZ', fun q p => rfl, h1, h2, fun h3 => ?_⟩
  rw [boxAngularLp, component_wedgeProd, ← mapValues_comp] at h3
  have h4 : C 1 ∘L ContinuousLinearMap.toSpanSingleton ℝ (angularLp one_pos 4) =
      ContinuousLinearMap.toSpanSingleton ℝ (C 1 (angularLp one_pos 4)) :=
    ContinuousLinearMap.ext fun c => (C 1).map_smul c _
  rw [h4, ← norm_eq_zero, norm_mapValues_toSpanSingleton, mul_eq_zero, norm_eq_zero,
    norm_eq_zero] at h3
  refine h3.elim (fun h => ?_) hC1
  exact boxLp_notMem_l2Exact (h ▸ Submodule.zero_mem _)

/-! ### Degree 0 -/

section one

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] (μ : Measure V) [IsFiniteMeasure μ]

/-- The constant function 1 as a form of degree 0 in `L²`, for a finite measure. -/
noncomputable def oneLp : LpForm 𝓘(ℝ, V) ℝ 0 2 μ :=
  (memLpForm_mzeroForm_iff.2 (memLp_const (1 : ℝ))).toLp

theorem coeFn_oneLp : ∀ᵐ x ∂μ, oneLp μ x = mzeroForm 𝓘(ℝ, V) (fun _ => (1 : ℝ)) x := coeFn_toLp _

theorem oneLp_ne_zero (hμ : μ ≠ 0) : oneLp μ ≠ 0 := by
  have := ae_neBot.2 hμ
  intro h
  obtain ⟨x, h1, h2⟩ := ((coeFn_oneLp μ).and
    (LpForm.coeFn_zero (I := 𝓘(ℝ, V)) (F := ℝ) (n := 0) (p := 2) (μ := μ))).exists
  rw [h] at h1
  exact one_ne_zero (congrArg (fun T : V [⋀^Fin 0]→L[ℝ] ℝ => T ![]) (h1.symm.trans h2))

theorem oneLp_mem_l2Closed {O : Set V} (hμ : IsLocallyHaarOn 𝓘(ℝ, V) O μ) :
    oneLp μ ∈ l2Closed 𝓘(ℝ, V) ℝ μ O ℝ 0 :=
  (mem_l2Closed_iff hμ).2 ((MHasWeakExtDeriv.const hμ.isOpen (1 : ℝ)).congr_ae hμ subset_rfl
    ((coeFn_oneLp μ).mono fun _ hx _ => hx.symm) (.of_forall fun _ _ => rfl))

end one

instance (a b : ℝ) : IsFiniteMeasure ((volume : Measure ℂ).restrict (openAnnulus a b)) :=
  ⟨by rw [Measure.restrict_apply_univ]; exact (measure_mono subset_closure).trans_lt
        (isCompact_closure_openAnnulus a b).measure_lt_top⟩

/-- **The theorem in degree 0**, on the product of the interval `(0, 1)` and the pair of annuli: a
function `u` with `d u = 0` is `∑ κ ∧ k` on the smaller domain. The function 1 is such a function,
and it is not zero there. -/
theorem eq_prodForm_interval_annuli :
    let hν := isLocallyHaarOn_line.restrict (isOpen_Ioo (a := (0 : ℝ)) (b := 1)) (subset_univ _)
    let ν : Measure ℝ := volume.restrict (Ioo 0 1)
    ∃ (Z : ∀ p, Submodule ℝ (LpForm 𝓘(ℝ, ℂ) ℝ p 2 (volume.restrict (openAnnulus 2 3))))
      (C : ∀ p, LpForm 𝓘(ℝ, ℂ) ℝ p 2 (volume.restrict (openAnnulus 1 4)) →L[ℝ] Z p)
      (hle : ν.prod ((volume : Measure ℂ).restrict (openAnnulus 2 3)) ≤
        ν.prod (volume.restrict (openAnnulus 1 4))),
      (∀ p, FiniteDimensional ℝ (Z p)) ∧
      (∀ u : LpForm (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) ℝ 0 2 (ν.prod (volume.restrict (openAnnulus 1 4))),
        MHasWeakExtDeriv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (Ioo 0 1 ×ˢ openAnnulus 1 4) u (fun _ => 0) →
          ofMeasureLE ℝ hle u = prodForm isProdMetric_line_plane hν (isLocallyHaarOn_annulus 2 3)
            (fun p => (Z p).subtypeL) (fun q p => mapValues (C p) (component ℝ
              isProdMetric_line_plane hν (isLocallyHaarOn_annulus 1 4) q p u)) 0) ∧
      ∃ u : LpForm (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) ℝ 0 2 (ν.prod (volume.restrict (openAnnulus 1 4))),
        MHasWeakExtDeriv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (Ioo 0 1 ×ˢ openAnnulus 1 4) u (fun _ => 0) ∧
          ofMeasureLE ℝ hle u ≠ 0 := by
  intro hν ν
  obtain ⟨Z, T, C, -, -, -, hZ, -, -, hT, -⟩ := exists_isHomotopy_annuli
  have hZc (p : ℕ) : CompleteSpace (Z p) := FiniteDimensional.completeSpace ℝ _
  have hle : ν.prod ((volume : Measure ℂ).restrict (openAnnulus 2 3)) ≤
      ν.prod (volume.restrict (openAnnulus 1 4)) :=
    Measure.prod_mono le_rfl restrict_openAnnulus_le
  refine ⟨Z, C, hle, hZ, fun u hu => ?_, ?_⟩
  · exact eq_prodForm_of_closed (hg := isProdMetric_line_plane) (hν := hν)
      (hμ := isLocallyHaarOn_annulus 1 4) (hμ' := isLocallyHaarOn_annulus 2 3) (G := fun p => Z p)
      (k := fun p => (Z p).subtypeL) (C := C) (T := T) restrict_openAnnulus_le hle hT hu
  · refine ⟨wedgeProd isProdMetric_line_plane hν (isLocallyHaarOn_annulus 1 4) (oneLp ν)
      (oneLp _), ?_, ?_⟩
    · exact (mem_l2Closed_iff (𝕜 := ℝ) (hν.prod (isLocallyHaarOn_annulus 1 4))).1
        (wedgeProd_mem_l2Closed (oneLp_mem_l2Closed ν hν)
          (oneLp_mem_l2Closed _ (isLocallyHaarOn_annulus 1 4)))
    · have h1 : ofMeasureLE ℝ restrict_openAnnulus_le (oneLp _) =
          oneLp ((volume : Measure ℂ).restrict (openAnnulus 2 3)) := by
        refine LpForm.ext ?_
        filter_upwards [coeFn_ofMeasureLE ℝ restrict_openAnnulus_le (oneLp _),
          ae_restrict_of_ae_restrict_of_subset (subset_closure.trans
            closure_openAnnulus_subset_openAnnulus)
              (coeFn_oneLp ((volume : Measure ℂ).restrict (openAnnulus 1 4))),
          coeFn_oneLp ((volume : Measure ℂ).restrict (openAnnulus 2 3))] with z h2 h3 h4
        exact h2.trans (h3.trans h4.symm)
      rw [ofMeasureLE_wedgeProd (𝕜 := ℝ) (hg := isProdMetric_line_plane) (hν := hν)
        (hμ := isLocallyHaarOn_annulus 1 4) (isLocallyHaarOn_annulus 2 3) restrict_openAnnulus_le
          hle (oneLp ν) (oneLp _), h1, ← norm_ne_zero_iff, norm_wedgeProd]
      refine mul_ne_zero (norm_ne_zero_iff.2 (oneLp_ne_zero ν ?_))
        (norm_ne_zero_iff.2 (oneLp_ne_zero _ ?_))
      · exact (Measure.restrict_eq_zero.not.2 (by simp))
      · refine Measure.restrict_eq_zero.not.2 ((isOpen_openAnnulus 2 3).measure_pos volume ?_).ne'
        exact ⟨(5 / 2 : ℝ), by constructor <;> norm_num⟩

end HodgeExamples
