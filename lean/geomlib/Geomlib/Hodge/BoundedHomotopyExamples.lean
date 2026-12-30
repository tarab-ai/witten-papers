/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Hodge.BoundedHomotopy
import Geomlib.Hodge.CompactnessExamples
import Geomlib.Hodge.MiddleDegree

/-!
# Examples for bounded homotopies and for Künneth's theorem with loss of domain

* The annuli `2 < |z| < 3` and `1 < |z| < 4`: a homotopy that is bounded in `L²`. The operator `C`
  of finite rank is not zero at the angular form `dθ`.
* `HodgeExamples.exists_primitive_angularTensor`: the form `dθ(y) ∧ dθ(x)` on the product of two
  annuli, as a form on the first annulus with values in the `L²` forms on the second one. All
  hypotheses of `LpForm.exists_primitive_of_chain` hold, with a real loss of domain, and the closed
  part `κ` is not zero.
* `HodgeExamples.isTotalDeriv_twisted_angularTensor`: the same form for the twisted differentials
  `d + s dx ∧` and `d + t dx ∧`, where it is not closed.
* The circle: the homotopy without loss of domain gives the inequality of Poincaré.
-/

open Set Filter MeasureTheory Module Bundle Metric
open scoped Manifold Topology ENNReal InnerProductSpace
open LpForm

local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace HodgeExamples

section Criterion

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [MeasurableSpace M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [BorelSpace M] [IsManifold I ∞ M] [BoundarylessManifold I M] [SecondCountableTopology M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {n : ℕ}
  {μ : Measure M} {O : Set M}

/-- If an `L²` form `u` on `O` is not exact on `O`, not even with a primitive that is only locally
in `L²`, then there is a form `w` with `d* w = 0` that is not orthogonal to `u`. -/
theorem exists_mem_adjoint_weakGraph (hμ : IsLocallyHaarOn I univ μ) (hO : IsOpen O)
    {u : LpForm I F (n + 1) 2 (μ.restrict O)}
    (h : ¬ ∃ v, LocMemLpFormOn I v 2 μ O ∧ MHasWeakExtDeriv I O v u) :
    ∃ w : LpForm I F (n + 1) 2 (μ.restrict O),
      (w, 0) ∈ (weakGraph I F n 2 (μ.restrict O) O ℝ).adjoint ∧ inner ℝ w u ≠ 0 := by
  have hμO := hμ.restrict hO (subset_univ O)
  have := FiniteDimensional.completeSpace ℝ F
  rw [exists_mhasWeakExtDeriv_iff (𝕜 := ℝ) hμ hO
    (locMemLpFormOn_restrict_iff.1 (u.memLpForm.locMemLpFormOn O))] at h
  push Not at h
  obtain ⟨ψ, hψ, h1⟩ := h
  obtain ⟨⟨K, hK, hKO, h2⟩, h3⟩ := mem_compactCoclosed_succ_iff.1 hψ
  rw [mem_graph_codiff_iff_of_isCompact hμ hK (subset_univ K) h2] at h3
  have h4 := coeFn_ofMeasureLE ℝ (Measure.restrict_le_self (s := O)) ψ
  refine ⟨ofMeasureLE ℝ Measure.restrict_le_self ψ, ?_, ?_⟩
  · have h5 : MHasWeakCodiff I O (μ.restrict O) (ofMeasureLE ℝ Measure.restrict_le_self ψ)
        (0 : LpForm I F n 2 (μ.restrict O)) :=
      (mhasWeakCodiff_restrict_iff.2 (h3.mono hO (subset_univ O))).congr_ae
        (h4.mono fun _ hx _ => hx.symm)
        (((ae_restrict_of_ae coeFn_zero).and coeFn_zero).mono fun _ hx _ => hx.1.trans hx.2.symm)
    have h6 := (mem_graph_codiff_iff_inner (𝕜 := ℝ) hμO).1 <|
      (mem_graph_codiff_iff_of_isCompact hμO hK hKO (mem_supportedIn_iff.2 ?_)).2 h5
    · rw [Submodule.mem_adjoint_iff]
      intro a b hab
      rw [h6 a b ((mem_weakGraph_iff hμO).1 hab), sub_self]
    · filter_upwards [h4, ae_restrict_of_ae (mem_supportedIn_iff.1 h2)] with x h6 h7 h8
      rw [h6, h7 h8]
  · rw [real_inner_comm, inner_def, integral_congr_ae (h4.mono fun x hx => congrArg _ hx),
      ← integral_indicator hO.measurableSet]
    refine ne_of_eq_of_ne (integral_congr_ae ?_) h1
    filter_upwards [mem_supportedIn_iff.1 h2] with x hx
    by_cases hxO : x ∈ O
    · rw [indicator_of_mem hxO]
    · rw [indicator_of_notMem hxO, hx fun h => hxO (hKO h), formInner_zero_right]

end Criterion

/-! ### Annuli in the plane -/

variable {a b : ℝ}

private theorem isLocallyHaarOn_openAnnulus (a b : ℝ) :
    IsLocallyHaarOn 𝓘(ℝ, ℂ) (openAnnulus a b) (volume.restrict (openAnnulus a b)) :=
  (isLocallyHaarOn_univ_of_isAddHaar volume).restrict (isOpen_openAnnulus a b) (subset_univ _)

theorem closure_openAnnulus_subset_compl (ha : 0 < a) : closure (openAnnulus a b) ⊆ {0}ᶜ :=
  fun z hz h => by
    have h1 := (closure_openAnnulus_subset a b hz).1
    rw [show z = 0 from h, norm_zero] at h1
    exact h1.not_gt ha

theorem memLpForm_angularForm (ha : 0 < a) :
    MemLpForm 𝓘(ℝ, ℂ) angularForm 2 (volume.restrict (openAnnulus a b)) :=
  (angularForm_mem_locClosed.1 _ (closure_openAnnulus_subset_compl ha)
    (isCompact_closure_openAnnulus a b)).mono_measure (Measure.restrict_mono subset_closure le_rfl)

/-- The angular form on the annulus `a < |z| < b`, for `a > 0`, as an element of `L²`. -/
noncomputable def angularLp (ha : 0 < a) (b : ℝ) :
    LpForm 𝓘(ℝ, ℂ) ℝ 1 2 (volume.restrict (openAnnulus a b)) := (memLpForm_angularForm ha).toLp

theorem coeFn_angularLp (ha : 0 < a) (b : ℝ) :
    ∀ᵐ z ∂volume.restrict (openAnnulus a b), angularLp ha b z = angularForm z := coeFn_toLp _

/-- The angular form is closed. -/
theorem angularLp_mem_weakGraph (ha : 0 < a) (b : ℝ) : (angularLp ha b, 0) ∈
    weakGraph 𝓘(ℝ, ℂ) ℝ 1 2 (volume.restrict (openAnnulus a b)) (openAnnulus a b) ℝ := by
  have h := isLocallyHaarOn_openAnnulus a b
  refine (mem_weakGraph_iff h).2 ((weak_angularForm.mono (subset_closure.trans
    (closure_openAnnulus_subset_compl ha)) (isOpen_openAnnulus a b)).congr_ae h subset_rfl
      ((coeFn_angularLp ha b).mono fun _ hx _ => hx.symm) (coeFn_zero.mono fun _ hx _ => hx.symm))

/-- No multiple `c dθ` with `c ≠ 0` is exact on the annulus. -/
theorem not_exact_smul_angularLp (ha : 0 < a) (hab : a < b) {c : ℝ} (hc : c ≠ 0) :
    ¬ ∃ v, LocMemLpFormOn 𝓘(ℝ, ℂ) v 2 volume (openAnnulus a b) ∧
      MHasWeakExtDeriv 𝓘(ℝ, ℂ) (openAnnulus a b) v (c • angularLp ha b) := by
  rintro ⟨v, hv, h⟩
  refine not_exact_angularForm_openAnnulus ha.le hab ⟨c⁻¹ • v, hv.const_smul _, ?_⟩
  refine (h.const_smul c⁻¹).congr_ae (isLocallyHaarOn_openAnnulus a b) subset_rfl
    (ae_of_all _ fun _ _ => rfl) ?_
  filter_upwards [coeFn_angularLp ha b, coeFn_smul c (angularLp ha b)] with z h1 h2 _
  exact (congrArg (c⁻¹ • ·) (h2.trans (congrArg (c • ·) h1))).trans (inv_smul_smul₀ hc _)

/-- The annuli `2 < |z| < 3` and `1 < |z| < 4`. -/
theorem closure_openAnnulus_subset_openAnnulus :
    closure (openAnnulus 2 3) ⊆ openAnnulus 1 4 := fun z hz => by
  have h := closure_openAnnulus_subset 2 3 hz
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

private theorem restrict_openAnnulus_le :
    (volume : Measure ℂ).restrict (openAnnulus 2 3) ≤ volume.restrict (openAnnulus 1 4) :=
  Measure.restrict_mono (subset_closure.trans closure_openAnnulus_subset_openAnnulus) le_rfl

/-- **A homotopy that is bounded in `L²`, for a pair of annuli.** There are bounded operators `T`
and `C`, from the `L²` forms on `1 < |z| < 4` to those on `2 < |z| < 3`, such that
`u = C u + d (T u)` on the smaller annulus for all closed 1-forms `u`, and `C` has finite rank. It
cannot be zero: `C` is not zero at the angular form. -/
example : ∃ (T : LpForm 𝓘(ℝ, ℂ) ℝ 1 2 (volume.restrict (openAnnulus 1 4)) →L[ℝ]
        LpForm 𝓘(ℝ, ℂ) ℝ 0 2 (volume.restrict (openAnnulus 2 3)))
      (C : LpForm 𝓘(ℝ, ℂ) ℝ 1 2 (volume.restrict (openAnnulus 1 4)) →L[ℝ]
        LpForm 𝓘(ℝ, ℂ) ℝ 1 2 (volume.restrict (openAnnulus 2 3))),
    (∀ u : LpForm 𝓘(ℝ, ℂ) ℝ 1 2 (volume.restrict (openAnnulus 1 4)),
      MHasWeakExtDeriv 𝓘(ℝ, ℂ) (openAnnulus 1 4) u (fun _ => 0) →
        MHasWeakExtDeriv 𝓘(ℝ, ℂ) (openAnnulus 2 3) (T u) fun z => u z - C u z) ∧
      FiniteDimensional ℝ C.range ∧ C (angularLp one_pos 4) ≠ 0 := by
  have hA := isLocallyHaarOn_openAnnulus 2 3
  have hB := isLocallyHaarOn_openAnnulus 1 4
  obtain ⟨Z, T, C, a, -, h1, -, -, h2⟩ := exists_isHomotopy_of_isCompact_closure (F := ℝ) (𝕜 := ℝ)
    (isLocallyHaarOn_univ_of_isAddHaar (volume : Measure ℂ)) (isOpen_openAnnulus 2 3)
    (isOpen_openAnnulus 1 4) (isCompact_closure_openAnnulus 2 3)
    closure_openAnnulus_subset_openAnnulus
  have h3 (u : LpForm 𝓘(ℝ, ℂ) ℝ 1 2 (volume.restrict (openAnnulus 1 4)))
      (hu : MHasWeakExtDeriv 𝓘(ℝ, ℂ) (openAnnulus 1 4) u (fun _ => 0)) :
      MHasWeakExtDeriv 𝓘(ℝ, ℂ) (openAnnulus 2 3) (T 0 u) fun z => u z - (C 1 u).1 z := by
    have h4 : (T 0 u, ofMeasureLE ℝ restrict_openAnnulus_le u - (C 1 u).1) ∈
        weakGraph 𝓘(ℝ, ℂ) ℝ 0 2 (volume.restrict (openAnnulus 2 3)) (openAnnulus 2 3) ℝ :=
      h2.mem_of_closed (Submodule.mem_relKer_iff.1 ((mem_relKer_weakGraph_iff hB).2 hu))
    refine ((sub_mem_weakGraph_iff hA).1 h4).congr_ae hA subset_rfl (ae_of_all _ fun _ _ => rfl)
      ((coeFn_ofMeasureLE ℝ restrict_openAnnulus_le u).mono fun z hz _ => ?_)
    rw [hz]
  refine ⟨T 0, (Z 1).subtypeL ∘L C 1, h3, ?_, fun h => ?_⟩
  · have := h1 1
    exact Submodule.finiteDimensional_of_le (S₂ := Z 1)
      (by rintro _ ⟨u, rfl⟩; exact (C 1 u).2)
  · have h4 := h3 _ ((mem_relKer_weakGraph_iff hB).1
      (Submodule.mem_relKer_iff.2 (angularLp_mem_weakGraph one_pos 4)))
    refine not_exact_angularForm_openAnnulus two_pos.le (by norm_num) ⟨_,
      locMemLpFormOn_restrict_iff.1 ((T 0 (angularLp one_pos 4)).memLpForm.locMemLpFormOn _),
      h4.congr_ae hA subset_rfl (ae_of_all _ fun _ _ => rfl) ?_⟩
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (subset_closure.trans
      closure_openAnnulus_subset_openAnnulus) (coeFn_angularLp one_pos 4),
        coeFn_zero (I := 𝓘(ℝ, ℂ)) (F := ℝ) (n := 1) (p := 2)
          (μ := volume.restrict (openAnnulus 2 3))] with z h5 h6 _
    have h7 : ((C 1 (angularLp one_pos 4)).1 : LpForm 𝓘(ℝ, ℂ) ℝ 1 2 _) z = 0 :=
      (congrArg (fun v : LpForm 𝓘(ℝ, ℂ) ℝ 1 2 (volume.restrict (openAnnulus 2 3)) => v z)
        h).trans h6
    exact (congrArg _ h7).trans ((sub_zero _).trans h5)

/-! ### Künneth's theorem for the product of two annuli -/

/-- The `L²` forms of degree `p` on the annulus `a < |z| < b`. -/
local notation "Λ²[" a ", " b "]" => fun p : ℕ =>
  LpForm 𝓘(ℝ, ℂ) ℝ p 2 (Measure.restrict (volume : Measure ℂ) (openAnnulus a b))

/-- The components of the form `dθ(y) ∧ dθ(x)` on the product of the annuli `1 < |y| < 2` and
`1 < |x| < 4`, as forms on the first annulus with values in the forms on the second one. Only the
component of degree `(1, 1)` is not zero. -/
noncomputable def angularTensor (q p : ℕ) :
    LpForm 𝓘(ℝ, ℂ) (Λ²[1, 4] p) q 2 (volume.restrict (openAnnulus 1 2)) :=
  mapValues (ContinuousLinearMap.toSpanSingleton ℝ
    ((Pi.single 1 (angularLp one_pos 4) : ∀ p, Λ²[1, 4] p) p))
      ((Pi.single 1 (angularLp one_pos 2) : ∀ q, Λ²[1, 2] q) q)

private theorem single_mem_weakGraph (ha : 0 < a) (q : ℕ) :
    ((Pi.single 1 (angularLp ha b) : ∀ q, Λ²[a, b] q) q, (0 : Λ²[a, b] (q + 1))) ∈
      weakGraph 𝓘(ℝ, ℂ) ℝ q 2 (volume.restrict (openAnnulus a b)) (openAnnulus a b) ℝ := by
  by_cases hq : q = 1
  · subst hq
    rw [Pi.single_eq_same]
    exact angularLp_mem_weakGraph ha b
  · rw [Pi.single_eq_of_ne hq]
    exact Submodule.zero_mem _

/-- The form `dθ(y) ∧ dθ(x)` is closed for the total differential, by the rule of Leibniz. -/
theorem isTotalDeriv_angularTensor : IsTotalDeriv
    (fun q => weakGraph 𝓘(ℝ, ℂ) ℝ q 2 (volume.restrict (openAnnulus 1 2)) (openAnnulus 1 2) ℝ)
    (fun p => weakGraph 𝓘(ℝ, ℂ) ℝ p 2 (volume.restrict (openAnnulus 1 4)) (openAnnulus 1 4) ℝ)
    (fun q p => slice ℝ (angularTensor q p)) 0 := by
  convert isTotalDeriv_tmul (𝕜 := ℝ) (e := (Pi.single 1 (angularLp one_pos 2) : ∀ q, Λ²[1, 2] q))
    (h := (Pi.single 1 (angularLp one_pos 4) : ∀ p, Λ²[1, 4] p)) (e' := 0) (h' := 0) rfl
    (single_mem_weakGraph one_pos) rfl (single_mem_weakGraph one_pos) using 3 with q p q p
  · ext1 w
    exact slice_mapValues_toSpanSingleton _ _ w
  · ext1 w
    simp [sliceTmul_apply]

/-- The weak exterior derivative of an `L²` form is unique, and the operator is closed. So the
hypotheses of `IsTotalDeriv.unique` hold: every total differential of `dθ(y) ∧ dθ(x)` is zero. -/
example {η : ∀ q p, LpForm 𝓘(ℝ, ℂ) (Λ²[1, 4] p) q 2 (volume.restrict (openAnnulus 1 2))}
    (h : IsTotalDeriv
      (fun q => weakGraph 𝓘(ℝ, ℂ) ℝ q 2 (volume.restrict (openAnnulus 1 2)) (openAnnulus 1 2) ℝ)
      (fun p => weakGraph 𝓘(ℝ, ℂ) ℝ p 2 (volume.restrict (openAnnulus 1 4)) (openAnnulus 1 4) ℝ)
      (fun q p => slice ℝ (angularTensor q p)) fun q p => slice ℝ (η q p)) (q p : ℕ) :
    slice ℝ (η q p) = 0 := by
  have h1 (a b : ℝ) (q : ℕ) (x : Λ²[a, b] (q + 1)) (hx : (0, x) ∈ weakGraph 𝓘(ℝ, ℂ) ℝ q 2
      (volume.restrict (openAnnulus a b)) (openAnnulus a b) ℝ) : x = 0 := by
    rw [← graph_extDeriv (isLocallyHaarOn_openAnnulus a b)] at hx
    exact LinearPMap.graph_fst_eq_zero_snd _ hx rfl
  exact h.unique isTotalDeriv_angularTensor (fun q p => continuous_slice _)
    (fun q p => continuous_const) (h1 1 2) (fun p => Submodule.dense_adjoint
      (isClosed_weakGraph (isLocallyHaarOn_openAnnulus 1 4)) (h1 1 4 p)) q p

/-- **Künneth's theorem with loss of domain, for `dθ(y) ∧ dθ(x)`.** All hypotheses of
`LpForm.exists_primitive_of_chain` are satisfied for the forms on the annulus `1 < |y| < 2` with
values in the `L²` forms on `1 < |x| < 4`, with a chain of domains `W j` between `2 < |x| < 3` and
`1 < |x| < 4` and with finite-dimensional spaces `G p` of closed forms on `W (p + 1)`. So for
`2 < |x| < 3` the form is the sum of `κ` and of an exact form, where the components of `κ` are
closed forms in `y` with values in `G p`. The component of degree `(1, 1)` of `κ` is not zero in any
such decomposition, since `dθ(y) ∧ dθ(x)` is not exact. -/
theorem exists_primitive_angularTensor : ∃ (W : ℕ → Set ℂ) (hW : Monotone W)
    (hWB : ∀ j, W j ⊆ openAnnulus 1 4)
    (G : ∀ p, Submodule ℝ (LpForm 𝓘(ℝ, ℂ) ℝ p 2 (volume.restrict (W (p + 1))))),
    W 0 = openAnnulus 2 3 ∧ (∀ p, FiniteDimensional ℝ (G p)) ∧
    ∃ (κ : ∀ q p, LpForm 𝓘(ℝ, ℂ) (G p) q 2 (volume.restrict (openAnnulus 1 2)))
      (e : ∀ q p, LpForm 𝓘(ℝ, ℂ) (LpForm 𝓘(ℝ, ℂ) ℝ p 2 (volume.restrict (W 0))) q 2
        (volume.restrict (openAnnulus 1 2))),
      (∀ q p g, MHasWeakExtDeriv 𝓘(ℝ, ℂ) (openAnnulus 1 2) (slice ℝ (κ q p) g) fun _ => 0) ∧
      IsTotalDeriv
        (fun q => weakGraph 𝓘(ℝ, ℂ) ℝ q 2 (volume.restrict (openAnnulus 1 2)) (openAnnulus 1 2) ℝ)
        (fun p => weakGraph 𝓘(ℝ, ℂ) ℝ p 2 (volume.restrict (W 0)) (W 0) ℝ)
        (fun q p => slice ℝ (e q p)) (fun q p => slice ℝ
          (mapValues (ofMeasureLE ℝ (Measure.restrict_mono (hWB 0) le_rfl)) (angularTensor q p) -
            mapValues (ofMeasureLE ℝ (Measure.restrict_mono (hW (Nat.zero_le (p + 1))) le_rfl) ∘L
              (G p).subtypeL) (κ q p))) ∧
      κ 1 1 ≠ 0 := by
  have hμ := isLocallyHaarOn_univ_of_isAddHaar (volume : Measure ℂ)
  have hB := isLocallyHaarOn_openAnnulus 1 4
  obtain ⟨W, G, a, hW0, hWm, hW, hWB, hG, hG', ha, h0, h, hk0, hk⟩ :=
    exists_chain_of_isCompact_closure (F := ℝ) (𝕜 := ℝ) hμ (isOpen_openAnnulus 2 3)
      (isOpen_openAnnulus 1 4) (isCompact_closure_openAnnulus 2 3)
      closure_openAnnulus_subset_openAnnulus
  have hm (j : ℕ) := hμ.restrict (hW j) (subset_univ (W j))
  have hmm {i j : ℕ} (hij : i ≤ j) : (volume : Measure ℂ).restrict (W i) ≤ volume.restrict (W j) :=
    Measure.restrict_mono (hWm hij) le_rfl
  have hmB (j : ℕ) : (volume : Measure ℂ).restrict (W j) ≤ volume.restrict (openAnnulus 1 4) :=
    Measure.restrict_mono (hWB j) le_rfl
  have e1 (u : LpForm 𝓘(ℝ, ℂ) ℝ 0 2 (volume.restrict (W 1)))
      (hu : (u, 0) ∈ weakGraph 𝓘(ℝ, ℂ) ℝ 0 2 (volume.restrict (W 1)) (W 1) ℝ) :
      ∃ g : G 0, ofMeasureLE ℝ (hmm (Nat.le_succ 0)) u = ofMeasureLE ℝ (hmm (Nat.le_succ 0)) g.1 ∧
        ‖g‖ ≤ 1 * ‖u‖ := by
    obtain ⟨g, hg, h3, h4⟩ := h0 u ((mem_relKer_weakGraph_iff (𝕜 := ℝ) (hm 1)).1 hu)
    refine ⟨⟨g, hg⟩, ext ?_, by simpa using h4⟩
    filter_upwards [h3, coeFn_ofMeasureLE ℝ (hmm (Nat.le_succ 0)) u,
      coeFn_ofMeasureLE ℝ (hmm (Nat.le_succ 0)) g] with z h5 h6 h7
    rw [h6, h7, h5]
  have e2 (p : ℕ) (u : LpForm 𝓘(ℝ, ℂ) ℝ (p + 1) 2 (volume.restrict (W (p + 2))))
      (hu : (u, 0) ∈ weakGraph 𝓘(ℝ, ℂ) ℝ (p + 1) 2 (volume.restrict (W (p + 2))) (W (p + 2)) ℝ) :
      ∃ (g : G (p + 1)) (e : LpForm 𝓘(ℝ, ℂ) ℝ p 2 (volume.restrict (W (p + 1)))),
        (e, ofMeasureLE ℝ (hmm (p + 1).le_succ) u - ofMeasureLE ℝ (hmm (p + 1).le_succ) g.1) ∈
          weakGraph 𝓘(ℝ, ℂ) ℝ p 2 (volume.restrict (W (p + 1))) (W (p + 1)) ℝ ∧
          ‖e‖ ≤ a p * ‖u‖ ∧ ‖g‖ ≤ 1 * ‖u‖ := by
    obtain ⟨g, hg, e, h3, h4, h5⟩ := h p u ((mem_relKer_weakGraph_iff (𝕜 := ℝ) (hm _)).1 hu)
    refine ⟨⟨g, hg⟩, e, (sub_mem_weakGraph_iff (hm _)).2 (h3.congr_ae (hm _) subset_rfl
      (ae_of_all _ fun _ _ => rfl) ?_), h4, by simpa using h5⟩
    filter_upwards [coeFn_ofMeasureLE ℝ (hmm (p + 1).le_succ) u,
      coeFn_ofMeasureLE ℝ (hmm (p + 1).le_succ) g] with z h6 h7 _
    rw [h6, h7]
  have e3 (g : G 0) (hg : ofMeasureLE ℝ (hmm (Nat.le_succ 0)) g.1 = 0) : g = 0 := by
    refine Subtype.ext (hk0 g g.2 ?_)
    filter_upwards [coeFn_ofMeasureLE ℝ (hmm (Nat.le_succ 0)) g.1, coeFn_zero (I := 𝓘(ℝ, ℂ))
      (F := ℝ) (n := 0) (p := 2) (μ := volume.restrict (W 0))] with z h3 h4
    rw [← h3, hg]
    exact h4
  have e4 (p : ℕ) (g : G (p + 1)) (e : LpForm 𝓘(ℝ, ℂ) ℝ p 2 (volume.restrict (W (p + 1))))
      (he : (e, ofMeasureLE ℝ (hmm (p + 1).le_succ) g.1) ∈
        weakGraph 𝓘(ℝ, ℂ) ℝ p 2 (volume.restrict (W (p + 1))) (W (p + 1)) ℝ) : g = 0 :=
    Subtype.ext (hk p g g.2 e (((mem_weakGraph_iff (hm _)).1 he).congr_ae (hm _) subset_rfl
      (ae_of_all _ fun _ _ => rfl)
      ((coeFn_ofMeasureLE ℝ (hmm (p + 1).le_succ) g.1).mono fun _ hx _ => hx)))
  obtain ⟨κ, e, -, -, h1, h2⟩ := exists_primitive_of_chain (𝕜 := ℝ) (X := Λ²[1, 4])
    (L := fun j p => LpForm 𝓘(ℝ, ℂ) ℝ p 2 (volume.restrict (W j))) (K := fun p => G p)
    (dL := fun j p => weakGraph 𝓘(ℝ, ℂ) ℝ p 2 (volume.restrict (W j)) (W j) ℝ)
    (fun j p => isClosed_weakGraph (hm j)) (fun j p u hu => Submodule.mem_relKer_iff.1
      ((mem_relKer_weakGraph_iff (hm j)).2 ((mem_weakGraph_iff (hm j)).1 hu).weak_dd))
    (r := fun j p => ofMeasureLE ℝ (hmm j.le_succ)) (s := fun j p => ofMeasureLE ℝ (hmB j))
    (fun j p => opNorm_ofMeasureLE_le _)
    (fun j p u hu => ofMeasureLE_mem_weakGraph hB (hm j) (hWB j) _ hu)
    (fun j p u => ofMeasureLE_ofMeasureLE _ _ u) (t := fun j p => ofMeasureLE ℝ (hmm j.zero_le))
    (fun j p => opNorm_ofMeasureLE_le _)
    (fun j p u hu => ofMeasureLE_mem_weakGraph (hm j) (hm 0) (hWm j.zero_le) _ hu)
    (fun p u => ofMeasureLE_self u) (fun j p u => ofMeasureLE_ofMeasureLE _ _ u)
    (fun p => ofMeasureLE ℝ (hmm p.le_succ) ∘L (G p).subtypeL) ha (b := fun _ => 1)
    (fun _ => zero_le_one) e1 e2 e3 e4 isTotalDeriv_angularTensor
  refine ⟨W, hWm, hWB, G, hW0, hG, κ, e, fun q p g => (mem_relKer_weakGraph_iff
    (isLocallyHaarOn_openAnnulus 1 2)).1 (Submodule.mem_relKer_iff.2 (h1 q p g)), ?_, fun h3 => ?_⟩
  · convert h2 using 5 with q p
    refine congrArg (mapValues · (κ q p)) (ContinuousLinearMap.ext fun g => ?_)
    exact (ofMeasureLE_ofMeasureLE (𝕜 := ℝ) (hmm p.le_succ) (hmm p.zero_le) g.1).symm
  · -- the angular form is not exact on `W 0`
    obtain ⟨w, hw, h4⟩ := exists_mem_adjoint_weakGraph (u := ofMeasureLE ℝ (hmB 0)
      (angularLp one_pos 4)) hμ (hW 0) <| by
        rintro ⟨v, hv, h5⟩
        replace h5 := h5.congr_ae (hm 0) (η' := angularForm) subset_rfl
          (ae_of_all _ fun _ _ => rfl) <| by
            filter_upwards [coeFn_ofMeasureLE ℝ (hmB 0) (angularLp one_pos 4),
              ae_restrict_of_ae_restrict_of_subset (hWB 0) (coeFn_angularLp one_pos 4)]
              with z h6 h7 _
            exact h6.trans h7
        rw [hW0] at hv h5
        exact not_exact_angularForm_openAnnulus two_pos.le (by norm_num) ⟨v, hv, h5⟩
    have h5 : (slice ℝ (e 0 1) w, inner ℝ w (ofMeasureLE ℝ (hmB 0) (angularLp one_pos 4)) •
        angularLp one_pos 2) ∈ weakGraph 𝓘(ℝ, ℂ) ℝ 0 2 (volume.restrict (openAnnulus 1 2))
          (openAnnulus 1 2) ℝ := by
      convert h2.succ 0 0 (w, 0) hw using 2
      rw [map_zero, smul_zero, sub_zero, h3, map_zero, sub_zero, slice_mapValues]
      refine Eq.trans ?_ (slice_mapValues_toSpanSingleton _ _ _).symm
      rw [ContinuousLinearMap.adjoint_inner_left]
      simp only [Nat.reduceAdd, Pi.single_eq_same]
    exact not_exact_smul_angularLp one_pos one_lt_two h4 ⟨_, locMemLpFormOn_restrict_iff.1
      ((slice ℝ (e 0 1) w).memLpForm.locMemLpFormOn _),
        (mem_weakGraph_iff (isLocallyHaarOn_openAnnulus 1 2)).1 h5⟩

/-! ### The twisted differential `d + c dx ∧` -/

private theorem mvfderiv_re (z : ℂ) : mvfderiv 𝓘(ℝ, ℂ) Complex.re z = Complex.reCLM := by
  rw [mvfderiv_eq_fderiv]
  exact Complex.reCLM.fderiv

private theorem norm_mvfderiv_re_le (z : ℂ) : ‖mvfderiv 𝓘(ℝ, ℂ) Complex.re z‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
  rw [mvfderiv_re, one_mul, norm_tangentSpace_vectorSpace]
  exact Complex.abs_re_le_norm v

/-- The bounded operator `u ↦ dx ∧ u` on the `L²` forms on an annulus, where `x` is the real
part. -/
noncomputable def reWedge (a b : ℝ) (q : ℕ) : Λ²[a, b] q →L[ℝ] Λ²[a, b] (q + 1) :=
  LinearMap.mkContinuous
    { toFun := fun u => (u.memLpForm.oneWedge_mvfderiv (ae_of_all _ norm_mvfderiv_re_le)).toLp
      map_add' := fun u v => by
        rw [← toLp_add, MemLpForm.toLp_eq_toLp_iff]
        filter_upwards [coeFn_add u v] with z hz
        rw [hz]
        exact ContinuousAlternatingMap.oneWedge_add _ _ _
      map_smul' := fun c u => by
        rw [RingHom.id_apply, ← toLp_const_smul, MemLpForm.toLp_eq_toLp_iff]
        filter_upwards [coeFn_smul c u] with z hz
        rw [hz]
        exact ContinuousAlternatingMap.oneWedge_smul _ _ _ } 1 fun u => by
    change ‖(u.memLpForm.oneWedge_mvfderiv (ae_of_all _ norm_mvfderiv_re_le)).toLp‖ ≤ 1 * ‖u‖
    rw [norm_toLp, norm_def, one_mul]
    refine ENNReal.toReal_mono u.memLpForm.memLp_formNorm.eLpNorm_ne_top
      (eLpNorm_mono (u.memLpForm.oneWedge_mvfderiv
        (ae_of_all _ norm_mvfderiv_re_le)).memLp_formNorm.aestronglyMeasurable fun z => ?_)
    rw [Real.norm_of_nonneg (formNorm_nonneg _), Real.norm_of_nonneg (formNorm_nonneg _)]
    exact (formNorm_oneWedge_le ℝ _ _).trans
      (mul_le_of_le_one_left (formNorm_nonneg _) (norm_mvfderiv_re_le z))

theorem coeFn_reWedge {q : ℕ} (u : Λ²[a, b] q) : ∀ᵐ z ∂volume.restrict (openAnnulus a b),
    reWedge a b q u z = ContinuousAlternatingMap.oneWedge Complex.reCLM (u z) := by
  filter_upwards [coeFn_toLp (u.memLpForm.oneWedge_mvfderiv (ae_of_all _ norm_mvfderiv_re_le))]
    with z hz
  refine Eq.trans hz ?_
  rw [mvfderiv_re]
  rfl

/-- The form `dx ∧ dθ` is not zero. -/
theorem reWedge_angularLp_ne_zero (ha : 0 < a) (hab : a < b) :
    reWedge a b 1 (angularLp ha b) ≠ 0 := by
  intro h
  have h1 : ∀ᵐ z ∂volume.restrict (openAnnulus a b), z.re = 0 := by
    filter_upwards [coeFn_reWedge (angularLp ha b), coeFn_angularLp ha b,
      coeFn_zero (I := 𝓘(ℝ, ℂ)) (F := ℝ) (n := 2) (p := 2)
        (μ := volume.restrict (openAnnulus a b)),
      ae_restrict_mem (isOpen_openAnnulus a b).measurableSet] with z h2 h3 h4 h5
    have h6 : ContinuousAlternatingMap.oneWedge Complex.reCLM (angularForm z) = 0 :=
      (congrArg _ h3).symm.trans (h2.symm.trans (h ▸ h4))
    have h7 := congrArg (fun α : ℂ [⋀^Fin 2]→L[ℝ] ℝ => α ![1, Complex.I]) h6
    have h8 : (‖z‖ ^ 2)⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero 2 (ha.trans h5.1).ne')
    simpa [ContinuousAlternatingMap.oneWedge_apply, Fin.sum_univ_two, angularForm,
      rotationForm_apply, Fin.removeNth_apply, h8] using h7
  have h2 : IsOpen (openAnnulus a b ∩ {z | 0 < z.re}) :=
    (isOpen_openAnnulus a b).inter (isOpen_lt continuous_const Complex.continuous_re)
  have h3 : (((a + b) / 2 : ℝ) : ℂ) ∈ openAnnulus a b ∩ {z | 0 < z.re} := by
    have h4 : 0 < (a + b) / 2 := by linarith
    refine ⟨?_, h4⟩
    change ‖(((a + b) / 2 : ℝ) : ℂ)‖ ∈ Ioo a b
    rw [Complex.norm_real, Real.norm_of_nonneg h4.le]
    exact ⟨by linarith, by linarith⟩
  obtain ⟨z, hz, h4⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (h2.measure_pos volume ⟨_, h3⟩).ne' (ae_restrict_of_ae_restrict_of_subset inter_subset_left h1)
  exact hz.2.ne' h4

theorem angularLp_ne_zero (ha : 0 < a) (hab : a < b) : angularLp ha b ≠ 0 := fun h =>
  reWedge_angularLp_ne_zero ha hab (by rw [h, map_zero])

/-- **The total differential for the twisted differentials `d + s dx ∧` and `d + t dx ∧`** on the
two annuli. Applied to the closed form `dθ(y) ∧ dθ(x)`, it is the product with `s dy₁ + t dx₁`, up
to the sign. Its component of degree `(2, 1)` is not zero, if `s ≠ 0`. -/
theorem isTotalDeriv_twisted_angularTensor (s t : ℝ) : IsTotalDeriv
    (fun q => (weakGraph 𝓘(ℝ, ℂ) ℝ q 2 (volume.restrict (openAnnulus 1 2)) (openAnnulus 1 2)
      ℝ).perturb (s • reWedge 1 2 q : Λ²[1, 2] q →ₗ[ℝ] Λ²[1, 2] (q + 1)))
    (fun p => (weakGraph 𝓘(ℝ, ℂ) ℝ p 2 (volume.restrict (openAnnulus 1 4)) (openAnnulus 1 4)
      ℝ).perturb ((t • reWedge 1 4 p : Λ²[1, 4] p →L[ℝ] Λ²[1, 4] (p + 1)) :
        Λ²[1, 4] p →ₗ[ℝ] Λ²[1, 4] (p + 1)))
    (fun q p => slice ℝ (angularTensor q p))
    (slicePerturb (fun q => s • reWedge 1 2 q) (fun p => t • reWedge 1 4 p)
      fun q p => slice ℝ (angularTensor q p)) := by
  convert (isTotalDeriv_perturb_iff (η := 0) (P := fun q => (s • reWedge 1 2 q :
    Λ²[1, 2] q →ₗ[ℝ] Λ²[1, 2] (q + 1))) (Q := fun p => t • reWedge 1 4 p)).2
      isTotalDeriv_angularTensor using 3 with q p
  exact (zero_add _).symm

/-- The value of the twisted differential in degree `(2, 1)` is not zero. -/
example {s : ℝ} (hs : s ≠ 0) (t : ℝ) :
    slicePerturb (𝕜 := ℝ) (fun q => (s • reWedge 1 2 q : Λ²[1, 2] q →ₗ[ℝ] Λ²[1, 2] (q + 1)))
      (fun p => t • reWedge 1 4 p) (fun q p => slice ℝ (angularTensor q p)) 2 1
        (angularLp one_pos 4) ≠ 0 := by
  have h1 : slice ℝ (angularTensor 1 1) (angularLp one_pos 4) =
      ⟪angularLp one_pos 4, angularLp one_pos 4⟫_ℝ • angularLp one_pos 2 := by
    refine (slice_mapValues_toSpanSingleton _ _ _).trans ?_
    simp only [Pi.single_eq_same]
  have h2 : slice ℝ (angularTensor 2 0) = 0 := by
    ext1 w
    refine (slice_mapValues_toSpanSingleton _ _ _).trans ?_
    simp
  change (s • reWedge 1 2 1) (slice ℝ (angularTensor 1 1) (angularLp one_pos 4)) + (-1 : ℝ) ^ 2 •
    slice ℝ (angularTensor 2 0) _ ≠ 0
  rw [h1, h2, LinearMap.zero_apply, smul_zero, add_zero, map_smul]
  exact smul_ne_zero (inner_self_ne_zero.2 (angularLp_ne_zero one_pos (by norm_num)))
    (smul_ne_zero hs (reWedge_angularLp_ne_zero one_pos one_lt_two))

/-! ### No loss of domain: the circle -/

section Circle

open MetricExamples

local notation "Λ²(S¹)" => fun p : ℕ => LpForm (𝓡 1) ℝ p 2 (riemannianVolume (𝓡 1) Circle)

local notation "𝓗" => harmonic (𝓡 1) ℝ (riemannianVolume (𝓡 1) Circle) univ ℝ

private theorem isLocallyHaarOn_circle :
    IsLocallyHaarOn (𝓡 1) univ (riemannianVolume (𝓡 1) Circle) := isLocallyHaarOn_riemannianVolume

local instance (p : ℕ) : (𝓗 p).HasOrthogonalProjection := by
  have : CompleteSpace (𝓗 p) := (isClosed_harmonic isLocallyHaarOn_circle p).completeSpace_coe
  infer_instance

/-- **A bounded operator `T` from the 1-forms to the functions on the circle** with
`T (du) = u - P u` and `d (T v) = v - P v`, where `P` is the orthogonal projection to the harmonic
forms. In particular `‖u - P u‖ ≤ ‖T‖ ‖du‖`, the inequality of Poincaré. -/
example : ∃ T : Λ²(S¹) 1 →L[ℝ] Λ²(S¹) 0,
    (∀ (u : Λ²(S¹) 0) (v : Λ²(S¹) 1), MHasWeakExtDeriv (𝓡 1) univ u v →
      T v = u - (𝓗 0).starProjection u) ∧
    ∀ v : Λ²(S¹) 1, MHasWeakExtDeriv (𝓡 1) univ (T v)
      (v - (𝓗 1).starProjection v : Λ²(S¹) 1) := by
  have hμ := isLocallyHaarOn_circle
  choose a ha h using fun p => exists_primitive_of_isClosed_range (F := ℝ) (𝕜 := ℝ) (n := p) hμ
    (isClosed_range_extDeriv hμ p)
  obtain ⟨T, -, -, -, hT⟩ := exists_isHomotopy_harmonic (F := ℝ) (𝕜 := ℝ) hμ ha h
  refine ⟨T 0, fun u v huv => hT.zero (u, v) ((mem_weakGraph_iff hμ).2 huv), fun v => ?_⟩
  refine (mem_weakGraph_iff (𝕜 := ℝ) hμ).1 (hT.mem_of_closed ?_)
  have h1 := ker_extDeriv_eq_top_of_finrank_le (F := ℝ) (𝕜 := ℝ) (n := 1) hμ (by simp)
  rw [← graph_extDeriv hμ, ← LinearPMap.mem_ker_iff_mem_graph, h1]
  exact Submodule.mem_top

end Circle

end HodgeExamples
