/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Hodge.Complete
import Geomlib.Hodge.LossOfDomain
import Geomlib.Hodge.TotalComplex
import Geomlib.Manifold.L2.Moments
import Geomlib.Manifold.L2.Values

/-!
# Homotopies of `L²` complexes that are bounded in `L²`

On an open subset of a manifold, closed forms have in general no primitives with bounds in `L²` up
to the boundary. With loss of domain they have them. This file turns such primitives into a homotopy
`u - C u = d (T u) + T (d u)`, where `T` and `C` are bounded for the norm of `L²` (and not only for
the norm of the graph of `d`, as in `LpForm.Contraction`). Therefore `T` and `C` can be applied to
the values of a form with values in the `L²` forms, and this gives Künneth's theorem with loss of
domain.

## Main definitions

* `LpForm.extendZero`: extension by zero, from `L^p` on `B` to `L^p` on `M`.

## Main results

* `LpForm.exists_isHomotopy_of_chain`: the homotopy, from bounded primitives for a chain of domains.
* `LpForm.exists_finiteDimensional_primitive`: **on a relatively compact smaller domain a closed
  `L²` form is the sum of an element of a finite-dimensional space `G` and of an exact form, with
  bounds in `L²`; no element of `G` except zero is exact there.**
* `LpForm.exists_chain_of_isCompact_closure`, `LpForm.exists_isHomotopy_of_isCompact_closure`: the
  hypotheses on the chain hold for every pair of open sets `A`, `B` such that the closure of `A` is
  a compact subset of `B`; so the homotopy exists for every such pair.
* `LpForm.exists_isHomotopy_harmonic`: without loss of domain, if `d` has closed range.
* `LpForm.exists_primitive_of_chain`: **Künneth's theorem with loss of domain**, for forms on a
  manifold with values in a complex of Hilbert spaces; `LpForm.exists_primitive_of_isHomotopy` is
  the same for a given homotopy.
-/

open Set Filter MeasureTheory Module Bundle
open scoped Manifold Topology ENNReal InnerProductSpace

local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

/-! ### Primitives up to a finite-dimensional space -/

/-- **From finitely many conditions to bounded primitives.** Let `Z` be a closed subspace, for
example the closed forms on a domain, and suppose that `r u` is in the range of the closed relation
`d` for all `u ∈ Z` that satisfy finitely many linear conditions `P u = 0`. Then
there is a finite-dimensional subspace `G` of `Z` such that for every `u ∈ Z` there is `g ∈ G` with
`r (u - g)` in the range of `d`, with bounds, and `r g` is in the range of `d` only for `g = 0`. -/
theorem exists_finiteDimensional_primitive {𝕜 L L₁ L₁' L₂ : Type*} [RCLike 𝕜]
    [NormedAddCommGroup L] [InnerProductSpace 𝕜 L] [CompleteSpace L] [NormedAddCommGroup L₁]
    [InnerProductSpace 𝕜 L₁] [CompleteSpace L₁] [NormedAddCommGroup L₁'] [InnerProductSpace 𝕜 L₁']
    [NormedAddCommGroup L₂] [NormedSpace 𝕜 L₂] {Z : Submodule 𝕜 L} (hZ : IsClosed (Z : Set L))
    {d : Submodule 𝕜 (L₁ × L₁')} (hd : IsClosed (d : Set (L₁ × L₁'))) (r : L →L[𝕜] L₁')
    (P : L →L[𝕜] L₂) [FiniteDimensional 𝕜 P.range]
    (h : ∀ u ∈ Z, P u = 0 → ∃ e, (e, r u) ∈ d) :
    ∃ (G : Submodule 𝕜 L) (a : ℝ), G ≤ Z ∧ FiniteDimensional 𝕜 G ∧ 0 ≤ a ∧
      (∀ u ∈ Z, ∃ g ∈ G, ∃ e, (e, r u - r g) ∈ d ∧ ‖e‖ ≤ a * ‖u‖ ∧ ‖g‖ ≤ ‖u‖) ∧
      ∀ g ∈ G, ∀ e, (e, r g) ∈ d → g = 0 := by
  classical
  have : CompleteSpace Z := hZ.completeSpace_coe
  have : CompleteSpace d.relKer := Submodule.completeSpace_relKer hd
  let P' : Z →L[𝕜] L₂ := P ∘L Z.subtypeL
  let Y : Submodule 𝕜 Z := (d.map (LinearMap.snd 𝕜 L₁ L₁')).comap ((r : L →ₗ[𝕜] L₁') ∘ₗ Z.subtype)
  have hY {u : Z} : u ∈ Y ↔ ∃ e, (e, r u) ∈ d := by simp [Y]
  have h1 : P'.ker ≤ Y := fun u hu => hY.2 (h u u.2 hu)
  have h2 : FiniteDimensional 𝕜 P'.range := Submodule.finiteDimensional_of_le
    (S₂ := P.range) (by rintro _ ⟨x, rfl⟩; exact ⟨x, rfl⟩)
  have h3 : FiniteDimensional 𝕜 (Z ⧸ P'.ker) :=
    (LinearMap.quotKerEquivRange (P' : Z →ₗ[𝕜] L₂)).symm.finiteDimensional
  have h4 : IsClosed (Y : Set Z) :=
    Submodule.isClosed_mono_of_finiteDimensional_quotient P'.isClosed_ker h1
  have : CompleteSpace Y := h4.completeSpace_coe
  have h5 : FiniteDimensional 𝕜 Yᗮ := by
    refine FiniteDimensional.of_injective (P'.ker.mkQ ∘ₗ Yᗮ.subtype) ?_
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro u hu
    refine Subtype.ext (Submodule.disjoint_def.1 Y.orthogonal_disjoint _ (h1 ?_) u.2)
    simpa using hu
  -- the primitive of least norm
  have h6 (u : Y) : ∃ e ∈ d.relKerᗮ, (e, r u) ∈ d := by
    obtain ⟨e, he⟩ := hY.1 u.2
    refine ⟨_, d.relKer.sub_starProjection_mem_orthogonal e, ?_⟩
    simpa using d.sub_mem he (Submodule.mem_relKer_iff.1 (d.relKer.starProjection_apply_mem e))
  have huniq {e e' : L₁} {v : L₁'} (he : e ∈ d.relKerᗮ) (he' : e' ∈ d.relKerᗮ) (h7 : (e, v) ∈ d)
      (h7' : (e', v) ∈ d) : e = e' := by
    refine sub_eq_zero.1 (Submodule.disjoint_def.1 d.relKer.orthogonal_disjoint _ ?_
      (Submodule.sub_mem _ he he'))
    simpa [Submodule.mem_relKer_iff] using d.sub_mem h7 h7'
  choose f hf hf' using h6
  let f' : Y →ₗ[𝕜] L₁ :=
    { toFun := f
      map_add' := fun u v => huniq (hf _) (Submodule.add_mem _ (hf u) (hf v)) (hf' _)
        (by simpa using d.add_mem (hf' u) (hf' v))
      map_smul' := fun c u => huniq (hf _) (Submodule.smul_mem _ c (hf u)) (hf' _)
        (by simpa using d.smul_mem c (hf' u)) }
  have h8 : Continuous f' := by
    refine LinearMap.continuous_of_isClosed_graph f' ?_
    have h9 : (f'.graph : Set (Y × L₁)) = {x | x.2 ∈ d.relKerᗮ ∧ (x.2, r x.1) ∈ d} := by
      ext x
      constructor
      · rintro hx
        have hx' : x.2 = f x.1 := hx
        exact ⟨hx' ▸ hf _, hx' ▸ hf' _⟩
      · exact fun hx => huniq hx.1 (hf _) hx.2 (hf' _)
    rw [h9]
    exact (d.relKer.isClosed_orthogonal.preimage continuous_snd).inter
      (hd.preimage (continuous_snd.prodMk (r.continuous.comp
        (continuous_subtypeVal.comp (continuous_subtypeVal.comp continuous_fst)))))
  let f'' : Y →L[𝕜] L₁ := ⟨f', h8⟩
  refine ⟨Yᗮ.map Z.subtype, ‖f''‖, ?_, inferInstance, norm_nonneg _, fun u hu => ?_, ?_⟩
  · rintro _ ⟨u, -, rfl⟩
    exact u.2
  · let u' : Z := ⟨u, hu⟩
    refine ⟨_, ⟨_, Y.sub_starProjection_mem_orthogonal u', rfl⟩,
      f'' ⟨_, Y.starProjection_apply_mem u'⟩, ?_, ?_, ?_⟩
    · convert hf' ⟨_, Y.starProjection_apply_mem u'⟩ using 2
      simp [u']
    · refine (f''.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
      exact Y.norm_starProjection_apply_le u'
    · rw [← Submodule.starProjection_orthogonal_val]
      exact Yᗮ.norm_starProjection_apply_le u'
  · rintro _ ⟨u, hu, rfl⟩ e he
    rw [Submodule.disjoint_def.1 Y.orthogonal_disjoint u (hY.2 ⟨e, he⟩) hu, map_zero]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [MeasurableSpace M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [BorelSpace M] [IsManifold I ∞ M] [BoundarylessManifold I M] [SecondCountableTopology M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {μ ν : Measure M} {A B O U : Set M}
  {𝕜 : Type*} [RCLike 𝕜] [InnerProductSpace 𝕜 F] [IsScalarTower ℝ 𝕜 F]

/-! ### Restriction and extension by zero -/

namespace LpForm

theorem ofMeasureLE_self (u : LpForm I F n p μ) : ofMeasureLE 𝕜 le_rfl u = u :=
  ext (coeFn_ofMeasureLE 𝕜 le_rfl u)

theorem ofMeasureLE_ofMeasureLE {ξ : Measure M} (h : ν ≤ μ) (h' : ξ ≤ ν) (u : LpForm I F n p μ) :
    ofMeasureLE 𝕜 h' (ofMeasureLE 𝕜 h u) = ofMeasureLE 𝕜 (h'.trans h) u := by
  refine ext ?_
  filter_upwards [coeFn_ofMeasureLE 𝕜 h' (ofMeasureLE 𝕜 h u),
    (Measure.absolutelyContinuous_of_le h').ae_le (coeFn_ofMeasureLE 𝕜 h u),
    coeFn_ofMeasureLE 𝕜 (h'.trans h) u] with x h1 h2 h3
  rw [h1, h2, h3]

theorem opNorm_ofMeasureLE_le (h : ν ≤ μ) :
    ‖(ofMeasureLE 𝕜 h : LpForm I F n p μ →L[𝕜] LpForm I F n p ν)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u => by
    simpa using norm_ofMeasureLE_le 𝕜 h u

omit [Fact (1 ≤ p)] in
/-- The extension by zero of a form in `L^p(B)` is in `L^p`. -/
theorem _root_.MemLpForm.indicator_smul_of_restrict {ω : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F}
    (h : MemLpForm I ω p (μ.restrict B)) (hB : MeasurableSet B) :
    MemLpForm I (fun x => B.indicator (fun _ => (1 : ℝ)) x • ω x) p μ := by
  obtain ⟨L⟩ := nonempty_measurableFrame (I := I) (M := M)
  rw [memLpForm_iff_inFrame L] at h ⊢
  convert (memLp_indicator_iff_restrict hB.nullMeasurableSet).2 h using 1
  funext x
  by_cases hx : x ∈ B
  · simp only [MeasurableFrame.inFrame, indicator_of_mem hx, one_smul]
    rfl
  · simp only [MeasurableFrame.inFrame, indicator_of_notMem hx, zero_smul]
    rfl

variable (𝕜) in
/-- **Extension by zero**, from the forms in `L^p` on a measurable set `B` to `L^p`. -/
noncomputable def extendZero (hB : MeasurableSet B) :
    LpForm I F n p (μ.restrict B) →ₗᵢ[𝕜] LpForm I F n p μ where
  toFun := fun u => (u.memLpForm.indicator_smul_of_restrict hB).toLp
  map_add' := fun u v => by
    rw [← toLp_add, MemLpForm.toLp_eq_toLp_iff]
    filter_upwards [(ae_restrict_iff' hB).1 (coeFn_add u v)] with x hx
    by_cases hxB : x ∈ B
    · simp [hxB, hx hxB]
    · simp [hxB]
  map_smul' := fun c u => by
    rw [RingHom.id_apply, ← toLp_const_smul, MemLpForm.toLp_eq_toLp_iff]
    filter_upwards [(ae_restrict_iff' hB).1 (coeFn_smul c u)] with x hx
    by_cases hxB : x ∈ B
    · simp [hxB, hx hxB]
    · simp [hxB]
  norm_map' := fun u => by
    change ‖(u.memLpForm.indicator_smul_of_restrict hB).toLp‖ = ‖u‖
    rw [norm_toLp, norm_def, ← eLpNorm_indicator_eq_eLpNorm_restrict hB.nullMeasurableSet]
    refine congrArg ENNReal.toReal (congrArg (fun f => eLpNorm f p μ) (funext fun x => ?_))
    by_cases hxB : x ∈ B <;> simp [hxB]

theorem coeFn_extendZero (hB : MeasurableSet B) (u : LpForm I F n p (μ.restrict B)) :
    ∀ᵐ x ∂μ, (x ∈ B → extendZero 𝕜 hB u x = u x) ∧ (x ∉ B → extendZero 𝕜 hB u x = 0) := by
  filter_upwards [coeFn_toLp (u.memLpForm.indicator_smul_of_restrict hB)] with x hx
  have hx' : extendZero 𝕜 hB u x = B.indicator (fun _ => (1 : ℝ)) x • u x := hx
  exact ⟨fun hxB => by simp [hx', hxB], fun hxB => by simp [hx', hxB]⟩

/-- The restriction of the extension by zero. -/
theorem ofMeasureLE_extendZero (hB : MeasurableSet B) (u : LpForm I F n p (μ.restrict B)) :
    ofMeasureLE 𝕜 Measure.restrict_le_self (extendZero 𝕜 hB u) = u := by
  refine ext ?_
  filter_upwards [coeFn_ofMeasureLE 𝕜 Measure.restrict_le_self (extendZero 𝕜 hB u),
    (ae_restrict_iff' hB).2 ((coeFn_extendZero (𝕜 := 𝕜) hB u).mono fun _ hx => hx.1)]
    with x h1 h2
  rw [h1, h2]

variable [MeasurableSpace E] [BorelSpace E]

/-- The restriction to a smaller domain commutes with the weak exterior derivative. -/
theorem ofMeasureLE_mem_weakGraph (hμ : IsLocallyHaarOn I O μ) (hν : IsLocallyHaarOn I U ν)
    (hUO : U ⊆ O) (h : ν ≤ μ) {u : LpForm I F n p μ × LpForm I F (n + 1) p μ}
    (hu : u ∈ weakGraph I F n p μ O 𝕜) :
    (ofMeasureLE 𝕜 h u.1, ofMeasureLE 𝕜 h u.2) ∈ weakGraph I F n p ν U 𝕜 :=
  (mem_weakGraph_iff hν).2 <| (((mem_weakGraph_iff hμ).1 hu).mono hUO hν.isOpen).congr_ae hν
    subset_rfl ((coeFn_ofMeasureLE 𝕜 h u.1).mono fun _ hx _ => hx.symm)
      ((coeFn_ofMeasureLE 𝕜 h u.2).mono fun _ hx _ => hx.symm)


section chain

variable [CompleteSpace F]

omit [CompleteSpace F] in
theorem mem_relKer_weakGraph_iff (hμ : IsLocallyHaarOn I O μ) {u : LpForm I F n p μ} :
    u ∈ (weakGraph I F n p μ O 𝕜).relKer ↔ MHasWeakExtDeriv I O u fun _ => 0 := by
  rw [Submodule.mem_relKer_iff, mem_weakGraph_iff hμ]
  exact ⟨fun h => h.congr_ae hμ subset_rfl (ae_of_all _ fun _ _ => rfl)
    (coeFn_zero.mono fun _ hx _ => hx), fun h => h.congr_ae hμ subset_rfl
      (ae_of_all _ fun _ _ => rfl) (coeFn_zero.mono fun _ hx _ => hx.symm)⟩

omit [CompleteSpace F] in
theorem sub_mem_weakGraph_iff (hμ : IsLocallyHaarOn I O μ) {e : LpForm I F n p μ}
    {u v : LpForm I F (n + 1) p μ} : (e, u - v) ∈ weakGraph I F n p μ O 𝕜 ↔
      MHasWeakExtDeriv I O e fun x => u x - v x := by
  rw [mem_weakGraph_iff hμ]
  exact ⟨fun h => h.congr_ae hμ subset_rfl (ae_of_all _ fun _ _ => rfl)
    ((coeFn_sub u v).mono fun _ hx _ => hx), fun h => h.congr_ae hμ subset_rfl
      (ae_of_all _ fun _ _ => rfl) ((coeFn_sub u v).mono fun _ hx _ => hx.symm)⟩

/-- **From bounded primitives with loss of domain to a homotopy that is bounded in `L²`.** The open
sets `W 0 ⊆ W 1 ⊆ …` are contained in `B`; the measures `m j` on `W j` are, for example, the
restrictions of `μ`. Hypothesis: in degree `p` a closed `L²` form on `W (p + 1)` is on `W p` the sum
of `k p g` and of an exact form, with bounds, and `k p g` is exact on `W p` only for `g = 0`.
Conclusion: there are maps `T` of degree `-1` and `C`, from the forms on `B`, with the same bounds,
such that `u - k (C u) = d (T u) + T (d u)` on `W 0`. -/
theorem exists_isHomotopy_of_chain (hμ : IsLocallyHaarOn I B μ) {W : ℕ → Set M}
    {m : ℕ → Measure M} (hm : ∀ j, IsLocallyHaarOn I (W j) (m j)) (hW : Monotone W)
    (hmm : Monotone m) (hWB : ∀ j, W j ⊆ B) (hmμ : ∀ j, m j ≤ μ) {G : ℕ → Type*}
    [∀ p, NormedAddCommGroup (G p)] [∀ p, NormedSpace 𝕜 (G p)]
    (k : ∀ p, G p →L[𝕜] LpForm I F p 2 (m p)) {a b : ℕ → ℝ} (ha : ∀ p, 0 ≤ a p)
    (hb : ∀ p, 0 ≤ b p)
    (h0 : ∀ u : LpForm I F 0 2 (m 1), MHasWeakExtDeriv I (W 1) u (fun _ => 0) →
      ∃ g, (∀ᵐ x ∂m 0, u x = k 0 g x) ∧ ‖g‖ ≤ b 0 * ‖u‖)
    (h : ∀ p, ∀ u : LpForm I F (p + 1) 2 (m (p + 2)),
      MHasWeakExtDeriv I (W (p + 2)) u (fun _ => 0) →
        ∃ (g : G (p + 1)) (e : LpForm I F p 2 (m (p + 1))),
          MHasWeakExtDeriv I (W (p + 1)) e (fun x => u x - k (p + 1) g x) ∧
            ‖e‖ ≤ a p * ‖u‖ ∧ ‖g‖ ≤ b (p + 1) * ‖u‖)
    (hk0 : ∀ g, k 0 g = 0 → g = 0)
    (hk : ∀ p g (e : LpForm I F p 2 (m (p + 1))),
      MHasWeakExtDeriv I (W (p + 1)) e (k (p + 1) g) → g = 0) :
    ∃ (T : ∀ p, LpForm I F (p + 1) 2 μ →L[𝕜] LpForm I F p 2 (m 0))
      (C : ∀ p, LpForm I F p 2 μ →L[𝕜] G p), (∀ p, ‖T p‖ ≤ a p) ∧ (∀ p, ‖C p‖ ≤ b p) ∧
      (∀ p, ∀ u ∈ weakGraph I F p 2 μ B 𝕜, C (p + 1) u.2 = 0) ∧
      IsHomotopy (fun p => weakGraph I F p 2 μ B 𝕜) (fun p => weakGraph I F p 2 (m 0) (W 0) 𝕜) T
        fun p => ofMeasureLE 𝕜 (hmμ 0) - ofMeasureLE 𝕜 (hmm (Nat.zero_le p)) ∘L k p ∘L C p := by
  refine exists_isHomotopy_of_primitives (𝕜 := 𝕜) (X := fun p => LpForm I F p 2 μ)
    (L := fun j p => LpForm I F p 2 (m j)) (dL := fun j p => weakGraph I F p 2 (m j) (W j) 𝕜)
    (r := fun j p => ofMeasureLE 𝕜 (hmm j.le_succ)) (s := fun j p => ofMeasureLE 𝕜 (hmμ j))
    (t := fun j p => ofMeasureLE 𝕜 (hmm j.zero_le))
    (fun j p => ?_) (fun j p u hu => ?_) (fun j p => opNorm_ofMeasureLE_le _)
    (fun j p u hu => ofMeasureLE_mem_weakGraph hμ (hm j) (hWB j) _ hu)
    (fun j p u => ofMeasureLE_ofMeasureLE _ _ u) (fun j p => opNorm_ofMeasureLE_le _)
    (fun j p u hu => ofMeasureLE_mem_weakGraph (hm j) (hm 0) (hW j.zero_le) _ hu)
    (fun p u => ofMeasureLE_self u) (fun j p u => ofMeasureLE_ofMeasureLE _ _ u) k ha hb
    (fun u hu => ?_) (fun p u hu => ?_) hk0 (fun p g e he => ?_)
  · exact isClosed_weakGraph (hm j)
  · exact (mem_relKer_weakGraph_iff (𝕜 := 𝕜) (hm j)).2 ((mem_weakGraph_iff (hm j)).1 hu).weak_dd
  · obtain ⟨g, hg, hg'⟩ := h0 u ((mem_relKer_weakGraph_iff (𝕜 := 𝕜) (hm 1)).1 hu)
    refine ⟨g, ext ?_, hg'⟩
    filter_upwards [hg, coeFn_ofMeasureLE 𝕜 (hmm (Nat.le_succ 0)) u] with x h1 h2
    rw [h2, h1]
  · obtain ⟨g, e, h1, h2, h3⟩ := h p u ((mem_relKer_weakGraph_iff (𝕜 := 𝕜) (hm _)).1 hu)
    refine ⟨g, e, (sub_mem_weakGraph_iff (hm _)).2 (h1.congr_ae (hm _) subset_rfl
      (ae_of_all _ fun _ _ => rfl) ?_), h2, h3⟩
    filter_upwards [coeFn_ofMeasureLE 𝕜 (hmm (p + 1).le_succ) u] with x hx _
    rw [hx]
  · exact hk p g e ((mem_weakGraph_iff (hm _)).1 he)

end chain

/-! ### Relatively compact pairs of open sets -/

section pair

variable [T2Space M] [CompleteSpace F] [FiniteDimensional 𝕜 F]

/-- **Bounded primitives up to a finite-dimensional space, with loss of domain.** Let `A` be open
with compact closure in the open set `B`. There is a finite-dimensional space `G` of closed `L²`
forms on `B` such that every closed `L²` form `u` on `B` is on `A` equal to `g + d e` with `g ∈ G`,
`‖g‖ ≤ ‖u‖` and `‖e‖ ≤ a ‖u‖`. Only the zero element of `G` is exact on `A`. -/
theorem exists_finiteDimensional_primitive (hμ : IsLocallyHaarOn I univ μ) (hA : IsOpen A)
    (hB : IsOpen B) (hAc : IsCompact (closure A)) (hAB : closure A ⊆ B) (n : ℕ) :
    ∃ (G : Submodule 𝕜 (LpForm I F (n + 1) 2 (μ.restrict B))) (a : ℝ), FiniteDimensional 𝕜 G ∧
      0 ≤ a ∧ (∀ g ∈ G, MHasWeakExtDeriv I B g fun _ => 0) ∧
      (∀ u : LpForm I F (n + 1) 2 (μ.restrict B), MHasWeakExtDeriv I B u (fun _ => 0) →
        ∃ g ∈ G, ∃ e : LpForm I F n 2 (μ.restrict A),
          MHasWeakExtDeriv I A e (fun x => u x - g x) ∧ ‖e‖ ≤ a * ‖u‖ ∧ ‖g‖ ≤ ‖u‖) ∧
      ∀ g ∈ G, ∀ e : LpForm I F n 2 (μ.restrict A), MHasWeakExtDeriv I A e g → g = 0 := by
  have hμA := hμ.restrict hA (subset_univ A)
  have hμB := hμ.restrict hB (subset_univ B)
  have hle : μ.restrict A ≤ μ.restrict B :=
    Measure.restrict_mono (subset_closure.trans hAB) le_rfl
  obtain ⟨K', h, P, -, -, hK'B, hP, -, -, -, h1⟩ :=
    exists_clm_primitive_of_closed (F := F) (𝕜 := 𝕜) hμ hB hAc hAB n
  let P' := P ∘L (extendZero 𝕜 hB.measurableSet (I := I) (F := F) (n := n + 1) (p := 2)
    (μ := μ)).toContinuousLinearMap
  have : FiniteDimensional 𝕜 P'.range := Submodule.finiteDimensional_of_le (S₂ := P.range)
    (by rintro _ ⟨x, rfl⟩; exact ⟨_, rfl⟩)
  have h2 : ∀ u ∈ (weakGraph I F (n + 1) 2 (μ.restrict B) B 𝕜).relKer, P' u = 0 →
      ∃ e, (e, ofMeasureLE 𝕜 hle u) ∈ weakGraph I F n 2 (μ.restrict A) A 𝕜 := fun u hu hu' => by
    have h3 := coeFn_extendZero (𝕜 := 𝕜) hB.measurableSet u
    have h4 : MHasWeakExtDeriv I B (extendZero 𝕜 hB.measurableSet u) fun _ => 0 :=
      ((mem_relKer_weakGraph_iff hμB).1 hu).congr_ae hμB subset_rfl
        ((ae_restrict_iff' hB.measurableSet).2 (h3.mono fun x hx hxB _ => (hx.1 hxB).symm))
        (ae_of_all _ fun _ _ => rfl)
    refine ⟨ofMeasureLE 𝕜 Measure.restrict_le_self (h (extendZero 𝕜 hB.measurableSet u)),
      (mem_weakGraph_iff hμA).2 (((h1 _ B hK'B h4).mono hA.subset_interior_closure hA).congr_ae hμA
        subset_rfl ((coeFn_ofMeasureLE 𝕜 _ _).mono fun _ hx _ => hx.symm) ?_)⟩
    have h5 : P (extendZero 𝕜 hB.measurableSet u) = 0 := hu'
    rw [h5]
    filter_upwards [ae_restrict_of_ae h3, coeFn_ofMeasureLE 𝕜 hle u,
      ae_restrict_of_ae (coeFn_zero (I := I) (F := F) (n := n + 1) (p := 2) (μ := μ))]
      with x h6 h7 h8 hxA
    rw [h7, h8, sub_zero, h6.1 (hAB (subset_closure hxA))]
  obtain ⟨G, a, h2, h3, h4, h5, h6⟩ := _root_.exists_finiteDimensional_primitive
    (Submodule.isClosed_relKer (isClosed_weakGraph hμB)) (isClosed_weakGraph hμA)
    (ofMeasureLE 𝕜 hle) P' h2
  refine ⟨G, a, h3, h4, fun g hg => (mem_relKer_weakGraph_iff hμB).1 (h2 hg), fun u hu => ?_,
    fun g hg e he => h6 g hg e ((mem_weakGraph_iff hμA).2 (he.congr_ae hμA subset_rfl
      (ae_of_all _ fun _ _ => rfl) ((coeFn_ofMeasureLE 𝕜 hle g).mono fun _ hx _ => hx.symm)))⟩
  obtain ⟨g, hg, e, h7, h8, h9⟩ := h5 u ((mem_relKer_weakGraph_iff hμB).2 hu)
  refine ⟨g, hg, e, ((sub_mem_weakGraph_iff hμA).1 h7).congr_ae hμA subset_rfl
    (ae_of_all _ fun _ _ => rfl) ?_, h8, h9⟩
  filter_upwards [coeFn_ofMeasureLE 𝕜 hle u, coeFn_ofMeasureLE 𝕜 hle g] with x h10 h11 _
  rw [h10, h11]

/-- The same in degree 0: on `A` a closed function on `B` is in a finite-dimensional space, with a
bound for the norm. -/
theorem exists_finiteDimensional_eq_of_closed (hμ : IsLocallyHaarOn I univ μ) (hA : IsOpen A)
    (hB : IsOpen B) (hAc : IsCompact (closure A)) (hAB : closure A ⊆ B) :
    ∃ G : Submodule 𝕜 (LpForm I F 0 2 (μ.restrict B)), FiniteDimensional 𝕜 G ∧
      (∀ g ∈ G, MHasWeakExtDeriv I B g fun _ => 0) ∧
      (∀ u : LpForm I F 0 2 (μ.restrict B), MHasWeakExtDeriv I B u (fun _ => 0) →
        ∃ g ∈ G, (∀ᵐ x ∂μ.restrict A, u x = g x) ∧ ‖g‖ ≤ ‖u‖) ∧
      ∀ g ∈ G, (∀ᵐ x ∂μ.restrict A, g x = 0) → g = 0 := by
  have hμB := hμ.restrict hB (subset_univ B)
  have hle : μ.restrict A ≤ μ.restrict B :=
    Measure.restrict_mono (subset_closure.trans hAB) le_rfl
  obtain ⟨K', P, -, -, hK'B, hP, -, -, h1⟩ :=
    exists_finiteRank_eq_of_closed (F := F) (𝕜 := 𝕜) hμ hB hAc hAB
  let P' := P ∘L (extendZero 𝕜 hB.measurableSet (I := I) (F := F) (n := 0) (p := 2)
    (μ := μ)).toContinuousLinearMap
  have : FiniteDimensional 𝕜 P'.range := Submodule.finiteDimensional_of_le (S₂ := P.range)
    (by rintro _ ⟨x, rfl⟩; exact ⟨_, rfl⟩)
  have h2 : ∀ u ∈ (weakGraph I F 0 2 (μ.restrict B) B 𝕜).relKer, P' u = 0 →
      ∃ e, (e, ofMeasureLE 𝕜 hle u) ∈
        (⊥ : Submodule 𝕜 (𝕜 × LpForm I F 0 2 (μ.restrict A))) := fun u hu hu' => by
    have h3 := coeFn_extendZero (𝕜 := 𝕜) hB.measurableSet u
    have h4 : MHasWeakExtDeriv I B (extendZero 𝕜 hB.measurableSet u) fun _ => 0 :=
      ((mem_relKer_weakGraph_iff hμB).1 hu).congr_ae hμB subset_rfl
        ((ae_restrict_iff' hB.measurableSet).2 (h3.mono fun x hx hxB _ => (hx.1 hxB).symm))
        (ae_of_all _ fun _ _ => rfl)
    have h5 : P (extendZero 𝕜 hB.measurableSet u) = 0 := hu'
    refine ⟨0, Prod.ext rfl (ext ?_)⟩
    filter_upwards [ae_restrict_of_ae h3, coeFn_ofMeasureLE 𝕜 hle u,
      ae_restrict_of_ae (h1 _ B hK'B h4),
      ae_restrict_of_ae (coeFn_zero (I := I) (F := F) (n := 0) (p := 2) (μ := μ)),
      ae_restrict_mem hA.measurableSet, coeFn_zero (I := I) (F := F) (n := 0) (p := 2)
        (μ := μ.restrict A)] with x h6 h7 h8 h9 hxA h10
    rw [h7, ← h6.1 (hAB (subset_closure hxA)), h8 (subset_closure hxA), h5, h9]
    exact h10.symm
  obtain ⟨G, a, h2, h3, h4, h5, h6⟩ := _root_.exists_finiteDimensional_primitive
    (Submodule.isClosed_relKer (isClosed_weakGraph hμB)) isClosed_singleton
    (ofMeasureLE 𝕜 hle) P' h2
  refine ⟨G, h3, fun g hg => (mem_relKer_weakGraph_iff hμB).1 (h2 hg), fun u hu => ?_,
    fun g hg hg' => h6 g hg 0 (Prod.ext rfl (ext ?_))⟩
  · obtain ⟨g, hg, e, h7, -, h9⟩ := h5 u ((mem_relKer_weakGraph_iff hμB).2 hu)
    refine ⟨g, hg, ?_, h9⟩
    have h8 := sub_eq_zero.1 (congrArg Prod.snd ((Submodule.mem_bot 𝕜).1 h7))
    filter_upwards [coeFn_ofMeasureLE 𝕜 hle u, coeFn_ofMeasureLE 𝕜 hle g] with x h10 h11
    rw [← h10, ← h11]
    exact congrArg (fun v : LpForm I F 0 2 (μ.restrict A) => v x) h8
  · filter_upwards [coeFn_ofMeasureLE 𝕜 hle g, hg', coeFn_zero (I := I) (F := F) (n := 0) (p := 2)
      (μ := μ.restrict A)] with x h10 h11 h12
    rw [h10, h11]
    exact h12.symm

omit [FiniteDimensional 𝕜 F] [CompleteSpace F] [MeasurableSpace E] [BorelSpace E]
  [RiemannianBundle (fun x : M => TangentSpace I x)] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [IsManifold I ∞ M] [BoundarylessManifold I M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)] in
include I in
/-- A sequence of open sets between `A` and `B`, each one with compact closure in the next one. -/
private theorem exists_seq_isOpen (hA : IsOpen A) (hB : IsOpen B) (hAc : IsCompact (closure A))
    (hAB : closure A ⊆ B) : ∃ W : ℕ → Set M, W 0 = A ∧ (∀ j, IsOpen (W j)) ∧
      (∀ j, IsCompact (closure (W j))) ∧ (∀ j, closure (W j) ⊆ W (j + 1)) ∧ ∀ j, W j ⊆ B := by
  have := Manifold.locallyCompact_of_finiteDimensional (M := M) I
  let S := {U : Set M // IsOpen U ∧ IsCompact (closure U) ∧ closure U ⊆ B}
  have h (U : S) : ∃ V : S, closure U.1 ⊆ V.1 := by
    obtain ⟨V, h1, h2, h3, h4⟩ := exists_open_between_and_isCompact_closure U.2.2.1 hB U.2.2.2
    exact ⟨⟨V, h1, h4, h3⟩, h2⟩
  choose f hf using h
  let W : ℕ → S := fun j => Nat.rec ⟨A, hA, hAc, hAB⟩ (fun _ => f) j
  exact ⟨fun j => (W j).1, rfl, fun j => (W j).2.1, fun j => (W j).2.2.1, fun j => hf (W j),
    fun j => subset_closure.trans (W j).2.2.2⟩

/-- **The hypotheses of `exists_isHomotopy_of_chain` hold for every relatively compact pair.** Let
`A` be open with compact closure in the open set `B`. There are open sets `A = W 0 ⊆ W 1 ⊆ …` in `B`
and finite-dimensional spaces `G p` of closed `L²` forms on `W (p + 1)`, such that every closed `L²`
form on `W (p + 1)` is on `W p` the sum of an element of `G p` and of an exact form, with bounds. -/
theorem exists_chain_of_isCompact_closure (hμ : IsLocallyHaarOn I univ μ) (hA : IsOpen A)
    (hB : IsOpen B) (hAc : IsCompact (closure A)) (hAB : closure A ⊆ B) :
    ∃ (W : ℕ → Set M) (G : ∀ p, Submodule 𝕜 (LpForm I F p 2 (μ.restrict (W (p + 1)))))
      (a : ℕ → ℝ), W 0 = A ∧ Monotone W ∧ (∀ j, IsOpen (W j)) ∧ (∀ j, W j ⊆ B) ∧
      (∀ p, FiniteDimensional 𝕜 (G p)) ∧
      (∀ p, ∀ g ∈ G p, MHasWeakExtDeriv I (W (p + 1)) g fun _ => 0) ∧ (∀ p, 0 ≤ a p) ∧
      (∀ u : LpForm I F 0 2 (μ.restrict (W 1)), MHasWeakExtDeriv I (W 1) u (fun _ => 0) →
        ∃ g ∈ G 0, (∀ᵐ x ∂μ.restrict (W 0), u x = g x) ∧ ‖g‖ ≤ ‖u‖) ∧
      (∀ p, ∀ u : LpForm I F (p + 1) 2 (μ.restrict (W (p + 2))),
        MHasWeakExtDeriv I (W (p + 2)) u (fun _ => 0) →
          ∃ g ∈ G (p + 1), ∃ e : LpForm I F p 2 (μ.restrict (W (p + 1))),
            MHasWeakExtDeriv I (W (p + 1)) e (fun x => u x - g x) ∧ ‖e‖ ≤ a p * ‖u‖ ∧
              ‖g‖ ≤ ‖u‖) ∧
      (∀ g ∈ G 0, (∀ᵐ x ∂μ.restrict (W 0), g x = 0) → g = 0) ∧
      ∀ p, ∀ g ∈ G (p + 1), ∀ e : LpForm I F p 2 (μ.restrict (W (p + 1))),
        MHasWeakExtDeriv I (W (p + 1)) e g → g = 0 := by
  obtain ⟨W, rfl, hW, hWc, hWW, hWB⟩ := exists_seq_isOpen (I := I) hA hB hAc hAB
  choose G₁ a h1 h2 h3 h4 h5 using fun p => exists_finiteDimensional_primitive (F := F) (𝕜 := 𝕜) hμ
    (hW (p + 1)) (hW (p + 2)) (hWc (p + 1)) (hWW (p + 1)) p
  obtain ⟨G₀, h6, h7, h8, h9⟩ := exists_finiteDimensional_eq_of_closed (F := F) (𝕜 := 𝕜) hμ
    (hW 0) (hW 1) (hWc 0) (hWW 0)
  exact ⟨W, fun p => match p with
    | 0 => G₀
    | p + 1 => G₁ p, a, rfl, monotone_nat_of_le_succ fun j => subset_closure.trans (hWW j), hW, hWB,
    fun p => match p with
    | 0 => h6
    | p + 1 => h1 p, fun p => match p with
    | 0 => h7
    | p + 1 => h3 p, h2, h8, h4, h9, h5⟩

/-- **A contraction with loss of domain that is bounded in `L²`.** Let `A` be open with compact
closure in the open set `B`. There are finite-dimensional spaces `Z p` of closed `L²` forms on `A`
and operators `T`, `C`, bounded in the norm of `L²`, such that `u - C u = d (T u) + T (d u)` on `A`
for all `L²` forms `u` on `B` for which `d u` is in `L²`. There is no hypothesis on the topology of
`A` and `B`. In `LpForm.Contraction` the operators are bounded for the norm of the graph of `d`
only. -/
theorem exists_isHomotopy_of_isCompact_closure (hμ : IsLocallyHaarOn I univ μ) (hA : IsOpen A)
    (hB : IsOpen B) (hAc : IsCompact (closure A)) (hAB : closure A ⊆ B) :
    ∃ (Z : ∀ p, Submodule 𝕜 (LpForm I F p 2 (μ.restrict A)))
      (T : ∀ p, LpForm I F (p + 1) 2 (μ.restrict B) →L[𝕜] LpForm I F p 2 (μ.restrict A))
      (C : ∀ p, LpForm I F p 2 (μ.restrict B) →L[𝕜] Z p) (a : ℝ), (∀ p, ‖T p‖ ≤ a) ∧
      (∀ p, FiniteDimensional 𝕜 (Z p)) ∧ (∀ p, ∀ z ∈ Z p, MHasWeakExtDeriv I A z fun _ => 0) ∧
      (∀ p, ∀ u ∈ weakGraph I F p 2 (μ.restrict B) B 𝕜, C (p + 1) u.2 = 0) ∧
      IsHomotopy (fun p => weakGraph I F p 2 (μ.restrict B) B 𝕜)
        (fun p => weakGraph I F p 2 (μ.restrict A) A 𝕜) T fun p =>
          ofMeasureLE 𝕜 (Measure.restrict_mono (subset_closure.trans hAB) le_rfl) -
            (Z p).subtypeL ∘L C p := by
  obtain ⟨W, G, a, rfl, hWm, hW, hWB, hG, hG', h2, h8, h4, h9, h5⟩ :=
    exists_chain_of_isCompact_closure (F := F) (𝕜 := 𝕜) hμ hA hB hAc hAB
  have hm (j : ℕ) := hμ.restrict (hW j) (subset_univ (W j))
  have hmm : Monotone fun j => μ.restrict (W j) :=
    fun i j hij => Measure.restrict_mono (hWm hij) le_rfl
  have hmB (j : ℕ) : μ.restrict (W j) ≤ μ.restrict B := Measure.restrict_mono (hWB j) le_rfl
  have hle (p : ℕ) : μ.restrict (W p) ≤ μ.restrict (W (p + 1)) := hmm p.le_succ
  let k : ∀ p, G p →L[𝕜] LpForm I F p 2 (μ.restrict (W p)) := fun p =>
    ofMeasureLE 𝕜 (hle p) ∘L (G p).subtypeL
  have hk (p : ℕ) (g : G p) : ∀ᵐ x ∂μ.restrict (W p), k p g x = g.1 x :=
    coeFn_ofMeasureLE 𝕜 (hle p) g.1
  have e1 (u : LpForm I F 0 2 (μ.restrict (W 1))) (hu : MHasWeakExtDeriv I (W 1) u fun _ => 0) :
      ∃ g, (∀ᵐ x ∂μ.restrict (W 0), u x = k 0 g x) ∧ ‖g‖ ≤ 1 * ‖u‖ := by
    obtain ⟨g, hg, h13, h14⟩ := h8 u hu
    refine ⟨⟨g, hg⟩, ?_, by simpa using h14⟩
    filter_upwards [h13, hk 0 ⟨g, hg⟩] with x h15 h16
    rw [h15, h16]
  have e2 (p : ℕ) (u : LpForm I F (p + 1) 2 (μ.restrict (W (p + 2))))
      (hu : MHasWeakExtDeriv I (W (p + 2)) u fun _ => 0) :
      ∃ (g : G (p + 1)) (e : LpForm I F p 2 (μ.restrict (W (p + 1)))),
        MHasWeakExtDeriv I (W (p + 1)) e (fun x => u x - k (p + 1) g x) ∧ ‖e‖ ≤ a p * ‖u‖ ∧
          ‖g‖ ≤ 1 * ‖u‖ := by
    obtain ⟨g, hg, e, h13, h14, h15⟩ := h4 p u hu
    refine ⟨⟨g, hg⟩, e, h13.congr_ae (hm (p + 1)) subset_rfl (ae_of_all _ fun _ _ => rfl) ?_, h14,
      by simpa using h15⟩
    filter_upwards [hk (p + 1) ⟨g, hg⟩] with x h16 _
    rw [h16]
  have e3 (g : G 0) (hg : k 0 g = 0) : g = 0 := by
    refine Subtype.ext (h9 g.1 g.2 ?_)
    filter_upwards [hk 0 g, coeFn_zero (I := I) (F := F) (n := 0) (p := 2)
      (μ := μ.restrict (W 0))] with x h13 h14
    rw [← h13, hg]
    exact h14
  have e4 (p : ℕ) (g : G (p + 1)) (e : LpForm I F p 2 (μ.restrict (W (p + 1))))
      (he : MHasWeakExtDeriv I (W (p + 1)) e (k (p + 1) g)) : g = 0 := by
    refine Subtype.ext (h5 p g.1 g.2 e (he.congr_ae (hm (p + 1)) subset_rfl
      (ae_of_all _ fun _ _ => rfl) ?_))
    filter_upwards [hk (p + 1) g] with x hx _
    exact hx
  obtain ⟨T, C, h10, -, h11, h12⟩ := exists_isHomotopy_of_chain (hμ.restrict hB (subset_univ B)) hm
    hWm hmm hWB hmB k (a := a) (b := fun _ => 1) h2 (fun _ => zero_le_one) e1 e2 e3 e4
  -- the restriction of `G p` to `A`
  let R : ∀ p, LpForm I F p 2 (μ.restrict (W (p + 1))) →L[𝕜] LpForm I F p 2 (μ.restrict (W 0)) :=
    fun p => ofMeasureLE 𝕜 (hmm (Nat.zero_le (p + 1)))
  let Z : ∀ p, Submodule 𝕜 (LpForm I F p 2 (μ.restrict (W 0))) := fun p => (G p).map (R p :
    LpForm I F p 2 (μ.restrict (W (p + 1))) →ₗ[𝕜] LpForm I F p 2 (μ.restrict (W 0)))
  have hZ (p : ℕ) (u : LpForm I F p 2 (μ.restrict B)) :
      (R p ∘L (G p).subtypeL ∘L C p) u ∈ Z p := Submodule.mem_map.2 ⟨C p u, (C p u).2, rfl⟩
  refine ⟨Z, T, fun p => (R p ∘L (G p).subtypeL ∘L C p).codRestrict (Z p) (hZ p),
    ∑ p ∈ Finset.range (finrank ℝ E), a p, fun p => ?_, fun p => inferInstance, ?_,
    fun p u hu => ?_, ?_⟩
  · by_cases hp : p < finrank ℝ E
    · exact (h10 p).trans (Finset.single_le_sum (fun i _ => h2 i) (Finset.mem_range.2 hp))
    · have h13 : T p = 0 := ContinuousLinearMap.ext fun u => by
        rw [eq_zero_of_finrank_lt (by omega) u, map_zero, map_zero]
      rw [h13, norm_zero]
      exact Finset.sum_nonneg fun i _ => h2 i
  · rintro p _ ⟨g, hg, rfl⟩
    refine (mem_relKer_weakGraph_iff (𝕜 := 𝕜) (hm 0)).1 (Submodule.mem_relKer_iff.2 ?_)
    have h14 := ofMeasureLE_mem_weakGraph (hm (p + 1)) (hm 0) (hWm (Nat.zero_le _))
      (hmm (Nat.zero_le _)) (Submodule.mem_relKer_iff.1
        ((mem_relKer_weakGraph_iff (𝕜 := 𝕜) (hm (p + 1))).2 (hG' p g hg)))
    rwa [map_zero] at h14
  · refine Subtype.ext ?_
    change R (p + 1) (C (p + 1) u.2 : G (p + 1)) = 0
    rw [h11 p u hu, ZeroMemClass.coe_zero, map_zero]
  · convert h12 using 2 with p
    congr 1
    ext1 u
    exact (ofMeasureLE_ofMeasureLE (𝕜 := 𝕜) (hle p) (hmm (Nat.zero_le p)) (C p u).1).symm

end pair

/-! ### No loss of domain -/

section harmonic

variable [CompleteSpace F]

variable [T2Space M]

omit [T2Space M] in
/-- If every exact form `v` has a primitive of norm at most `a ‖v‖`, then `d` has closed range. -/
theorem isClosed_range_extDeriv_of_primitive (hμ : IsLocallyHaarOn I O μ) {a : ℝ}
    (h : ∀ (u : LpForm I F n 2 μ) (v : LpForm I F (n + 1) 2 μ), MHasWeakExtDeriv I O u v →
      ∃ w : LpForm I F n 2 μ, MHasWeakExtDeriv I O w v ∧ ‖w‖ ≤ a * ‖v‖) :
    IsClosed (Set.range (extDeriv I F n 2 μ O 𝕜)) := by
  have h1 : 0 < (max a 0 + 1)⁻¹ := by positivity
  refine LinearPMap.isClosed_range_of_gap (isClosed_extDeriv hμ) h1 fun u hu => ?_
  rw [inv_mul_le_iff₀ (by positivity)]
  have h2 : ((u : LpForm I F n 2 μ), extDeriv I F n 2 μ O 𝕜 u) ∈ weakGraph I F n 2 μ O 𝕜 := by
    rw [← graph_extDeriv hμ]
    exact LinearPMap.mem_graph _ u
  obtain ⟨w, h3, h4⟩ := h u _ ((mem_weakGraph_iff hμ).1 h2)
  have h5 : (u : LpForm I F n 2 μ) - w ∈ (extDeriv I F n 2 μ O 𝕜).ker := by
    rw [LinearPMap.mem_ker_iff_mem_graph, graph_extDeriv hμ]
    simpa using sub_mem h2 ((mem_weakGraph_iff (𝕜 := 𝕜) hμ).2 h3)
  have h6 : ‖(u : LpForm I F n 2 μ)‖ ≤ ‖w‖ := by
    have h7 : inner 𝕜 ((u : LpForm I F n 2 μ) - w) (u : LpForm I F n 2 μ) = 0 := hu _ h5
    have h8 := norm_inner_le_norm (𝕜 := 𝕜) w (u : LpForm I F n 2 μ)
    rw [inner_sub_left, sub_eq_zero] at h7
    rw [← h7, inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_norm, sq] at h8
    rcases (norm_nonneg (u : LpForm I F n 2 μ)).eq_or_lt with h9 | h9
    · rw [← h9]
      exact norm_nonneg _
    · exact le_of_mul_le_mul_right h8 h9
  refine h6.trans (h4.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)))
  linarith [le_max_left a 0]

omit [T2Space M] in
/-- If `d` has closed range, then every exact form `v` has a primitive of norm at most `a ‖v‖`. For
compact manifolds see `LpForm.isClosed_range_extDeriv`. -/
theorem exists_primitive_of_isClosed_range (hμ : IsLocallyHaarOn I O μ)
    (h : IsClosed (Set.range (extDeriv I F n 2 μ O 𝕜))) :
    ∃ a : ℝ, 0 ≤ a ∧ ∀ (u : LpForm I F n 2 μ) (v : LpForm I F (n + 1) 2 μ),
      MHasWeakExtDeriv I O u v → ∃ w : LpForm I F n 2 μ, MHasWeakExtDeriv I O w v ∧
        ‖w‖ ≤ a * ‖v‖ := by
  have hc := isClosed_extDeriv (F := F) (n := n) (p := 2) (𝕜 := 𝕜) hμ
  obtain ⟨δ, hδ, h1⟩ := (LinearPMap.isClosed_range_iff_exists_gap hc).1 h
  have : CompleteSpace (extDeriv I F n 2 μ O 𝕜).ker :=
    (LinearPMap.isClosed_ker hc).completeSpace_coe
  refine ⟨δ⁻¹, (inv_pos.2 hδ).le, fun u v huv => ?_⟩
  rw [← mem_weakGraph_iff (𝕜 := 𝕜) hμ, ← graph_extDeriv hμ] at huv
  obtain ⟨x, -, rfl⟩ := (LinearPMap.mem_graph_iff _).1 huv
  obtain ⟨y, hy, hy'⟩ := (extDeriv I F n 2 μ O 𝕜).exists_apply_eq_of_mem_ker_orthogonal x
  refine ⟨y, ?_, ?_⟩
  · rw [← mem_weakGraph_iff (𝕜 := 𝕜) hμ, ← graph_extDeriv hμ, ← hy']
    exact LinearPMap.mem_graph _ y
  · rw [← div_eq_inv_mul, le_div_iff₀' hδ, ← hy']
    exact h1 y hy

/-- **`d` with closed range**: if every exact form `v` has a primitive of norm at most `a ‖v‖`, then
there is a homotopy `T`, with the bound `a`, between the identity and the orthogonal projection to
the harmonic forms. The values of `T` are orthogonal to the closed forms. The hypothesis holds for
example on compact manifolds. -/
theorem exists_isHomotopy_harmonic (hμ : IsLocallyHaarOn I O μ)
    [∀ p, (harmonic I F μ O 𝕜 p).HasOrthogonalProjection] {a : ℕ → ℝ} (ha : ∀ p, 0 ≤ a p)
    (h : ∀ p (u : LpForm I F p 2 μ) (v : LpForm I F (p + 1) 2 μ), MHasWeakExtDeriv I O u v →
      ∃ w : LpForm I F p 2 μ, MHasWeakExtDeriv I O w v ∧ ‖w‖ ≤ a p * ‖v‖) :
    ∃ T : ∀ p, LpForm I F (p + 1) 2 μ →L[𝕜] LpForm I F p 2 μ, (∀ p, ‖T p‖ ≤ a p) ∧
      (∀ p u, T p u ∈ (extDeriv I F p 2 μ O 𝕜).kerᗮ) ∧
      (∀ p, ∀ u ∈ harmonic I F μ O 𝕜 (p + 1), T p u = 0) ∧
      IsHomotopy (fun p => weakGraph I F p 2 μ O 𝕜) (fun p => weakGraph I F p 2 μ O 𝕜) T
        fun p => ContinuousLinearMap.id 𝕜 _ - (harmonic I F μ O 𝕜 p).starProjection := by
  have h1 {p : ℕ} {u : LpForm I F p 2 μ} :
      u ∈ (weakGraph I F p 2 μ O 𝕜).relKer ↔ u ∈ (extDeriv I F p 2 μ O 𝕜).ker := by
    rw [Submodule.mem_relKer_iff, ← graph_extDeriv hμ, LinearPMap.mem_ker_iff_mem_graph]
  have h2 (p : ℕ) (u : LpForm I F p 2 μ × LpForm I F (p + 1) 2 μ)
      (hu : u ∈ weakGraph I F p 2 μ O 𝕜) : (u.2, 0) ∈ weakGraph I F (p + 1) 2 μ O 𝕜 :=
    Submodule.mem_relKer_iff.1
      ((mem_relKer_weakGraph_iff hμ).2 ((mem_weakGraph_iff hμ).1 hu).weak_dd)
  have h3 (p : ℕ) (v : LpForm I F (p + 1) 2 μ) (hv : v ∈ (extDeriv I F (p + 1) 2 μ O 𝕜).ker)
      (hv' : v ∈ (harmonic I F μ O 𝕜 (p + 1))ᗮ) : ∃ u, (u, v) ∈ weakGraph I F p 2 μ O 𝕜 := by
    have h4 := (mem_closure_range_extDeriv_iff hμ).2 ⟨hv, hv'⟩
    rw [IsClosed.submodule_topologicalClosure_eq
      (isClosed_range_extDeriv_of_primitive (𝕜 := 𝕜) hμ (h p))] at h4
    obtain ⟨u, rfl⟩ := h4
    rw [← graph_extDeriv hμ]
    exact ⟨u.1, LinearPMap.mem_graph _ u⟩
  have h4 (p : ℕ) (u : LpForm I F p 2 μ × LpForm I F (p + 1) 2 μ)
      (hu : u ∈ weakGraph I F p 2 μ O 𝕜) : u.2 ∈ (harmonic I F μ O 𝕜 (p + 1))ᗮ := by
    refine ((mem_closure_range_extDeriv_iff hμ).1 (Submodule.le_topologicalClosure _ ?_)).2
    rw [← graph_extDeriv hμ] at hu
    obtain ⟨x, -, hx⟩ := (LinearPMap.mem_graph_iff _).1 hu
    exact ⟨x, hx⟩
  have h5 (p : ℕ) (u : LpForm I F (p + 1) 2 μ) (hu : u ∈ (harmonic I F μ O 𝕜 (p + 1))ᗮ)
      (hu' : (u, (0 : LpForm I F (p + 2) 2 μ)) ∈ weakGraph I F (p + 1) 2 μ O 𝕜) :
      ∃ e, (e, u) ∈ weakGraph I F p 2 μ O 𝕜 ∧ ‖e‖ ≤ a p * ‖u‖ := by
    obtain ⟨u', h6⟩ := h3 p u (h1.1 (Submodule.mem_relKer_iff.2 hu')) hu
    obtain ⟨w, h7, h8⟩ := h p u' u ((mem_weakGraph_iff hμ).1 h6)
    exact ⟨w, (mem_weakGraph_iff hμ).2 h7, h8⟩
  obtain ⟨T, h6, h9, h7, h8⟩ := exists_isHomotopy_starProjection
    (d := fun p => weakGraph I F p 2 μ O 𝕜) (N := harmonic I F μ O 𝕜)
    (fun p => isClosed_weakGraph hμ) h2 (fun p u hu => h1.2 (harmonic_le_ker p hu))
    (fun u hu => h1.1 hu) h4 ha h5
  have h10 (p : ℕ) : (weakGraph I F p 2 μ O 𝕜).relKer = (extDeriv I F p 2 μ O 𝕜).ker :=
    Submodule.ext fun u => h1
  exact ⟨T, h6, fun p u => h10 p ▸ h9 p u, h7, h8⟩

end harmonic

/-! ### Forms with values in a complex -/

section values

variable {X K : ℕ → Type*} [∀ p, NormedAddCommGroup (X p)] [∀ p, InnerProductSpace ℝ (X p)]
  [∀ p, InnerProductSpace 𝕜 (X p)] [∀ p, IsScalarTower ℝ 𝕜 (X p)] [∀ p, CompleteSpace (X p)]
  [∀ p, NormedAddCommGroup (K p)] [∀ p, InnerProductSpace ℝ (K p)]
  [∀ p, InnerProductSpace 𝕜 (K p)] [∀ p, IsScalarTower ℝ 𝕜 (K p)] [∀ p, CompleteSpace (K p)]
  {D : ∀ q, Submodule 𝕜 (LpForm I 𝕜 q p μ × LpForm I 𝕜 (q + 1) p μ)}
  {dX : ∀ p, Submodule 𝕜 (X p × X (p + 1))} {dK : ∀ p, Submodule 𝕜 (K p × K (p + 1))}
  {θ η : ∀ q j, LpForm I (X j) q p μ}

omit [MeasurableSpace E] [BorelSpace E] in
/-- **A bounded homotopy acts on the forms with values in the complex.** Let `D θ = η`, where `D` is
the total differential, and let `T d + d T = S`. Then `D (𝐓 θ) = S θ - 𝐓 η` for
`𝐓 θ = (-1) ^ q T θ`. -/
theorem isTotalDeriv_homotopy
    (h : IsTotalDeriv D dX (fun q j => slice 𝕜 (θ q j)) fun q j => slice 𝕜 (η q j))
    {T : ∀ p, X (p + 1) →L[𝕜] K p} {S : ∀ p, X p →L[𝕜] K p} (hT : IsHomotopy dX dK T S) :
    IsTotalDeriv D dK
      (fun q j => slice 𝕜 ((-1 : 𝕜) ^ q • mapValues (T j) (θ q (j + 1)))) fun q j =>
        slice 𝕜 (mapValues (S j) (θ q j) - (-1 : 𝕜) ^ q • mapValues (T j) (η q (j + 1))) := by
  convert h.homotopy hT using 3 with q j q j
  · ext1 w
    rw [slice_apply, map_smul, ← slice_apply, slice_mapValues]
    rfl
  · ext1 w
    rw [slice_apply, map_sub, map_smul, ← slice_apply, ← slice_apply, slice_mapValues,
      slice_mapValues]
    rfl

omit [MeasurableSpace E] [BorelSpace E] in
/-- If `C (d u) = 0` for all `u` and `D θ = 0`, then the form `C θ` is closed. -/
theorem slice_mapValues_mem
    (h : IsTotalDeriv D dX (fun q j => slice 𝕜 (θ q j)) fun q j => slice 𝕜 (η q j))
    {C : ∀ p, X p →L[𝕜] K p} (hC : ∀ p, ∀ u ∈ dX p, C (p + 1) u.2 = 0) (q j : ℕ) (g : K j) :
    (slice 𝕜 (mapValues (C j) (θ q j)) g, slice 𝕜 (mapValues (C j) (η (q + 1) j)) g) ∈ D q := by
  rw [slice_mapValues, slice_mapValues]
  exact h.map_mem hC q j g

omit [MeasurableSpace E] [BorelSpace E] in
/-- **Künneth's theorem, from a homotopy.** Let `u - k (C u) = d (T u) + T (d u)` with bounded maps,
where `C` is zero on `d u`; for the existence of such maps see
`exists_isHomotopy_of_isCompact_closure`. If `θ` is closed for the total differential, then
`S θ = k κ + D e`, where the components `κ q p` of `κ` are closed, with bounds. In total degree 0
there is no term `D e`, so `S (θ 0 0) = k (κ 0 0)`. -/
theorem exists_primitive_of_isHomotopy {G : ℕ → Type*} [∀ p, NormedAddCommGroup (G p)]
    [∀ p, InnerProductSpace ℝ (G p)] [∀ p, InnerProductSpace 𝕜 (G p)]
    [∀ p, IsScalarTower ℝ 𝕜 (G p)] [∀ p, CompleteSpace (G p)] {S : ∀ p, X p →L[𝕜] K p}
    {k : ∀ p, G p →L[𝕜] K p} {T : ∀ p, X (p + 1) →L[𝕜] K p} {C : ∀ p, X p →L[𝕜] G p}
    (hC : ∀ p, ∀ u ∈ dX p, C (p + 1) u.2 = 0) (hT : IsHomotopy dX dK T fun p => S p - k p ∘L C p)
    (hθ : IsTotalDeriv D dX (fun q j => slice 𝕜 (θ q j)) 0) :
    ∃ (κ : ∀ q j, LpForm I (G j) q p μ) (e : ∀ q j, LpForm I (K j) q p μ),
      (∀ q j, ‖κ q j‖ ≤ ‖C j‖ * ‖θ q j‖) ∧ (∀ q j, ‖e q j‖ ≤ ‖T j‖ * ‖θ q (j + 1)‖) ∧
      (∀ q j g, (slice 𝕜 (κ q j) g, 0) ∈ D q) ∧
      IsTotalDeriv D dK (fun q j => slice 𝕜 (e q j)) fun q j =>
        slice 𝕜 (mapValues (S j) (θ q j) - mapValues (k j) (κ q j)) := by
  have h5 : IsTotalDeriv D dX (fun q j => slice 𝕜 (θ q j))
      fun q j => slice 𝕜 (0 : LpForm I (X j) q p μ) := by
    convert hθ using 3 with q j
    ext1 w
    rw [slice_apply, map_zero]
    rfl
  refine ⟨fun q j => mapValues (C j) (θ q j),
    fun q j => (-1 : 𝕜) ^ q • mapValues (T j) (θ q (j + 1)),
    fun q j => norm_mapValues_le _ _, fun q j => ?_, fun q j g => ?_, ?_⟩
  · rw [norm_smul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    exact norm_mapValues_le _ _
  · have h6 := slice_mapValues_mem h5 hC q j g
    rwa [map_zero, slice_apply (0 : LpForm I (G j) (q + 1) p μ), map_zero] at h6
  · convert isTotalDeriv_homotopy h5 hT using 4 with q j
    rw [map_zero, smul_zero, sub_zero, mapValues_sub_apply, ← mapValues_comp]

omit [MeasurableSpace E] [BorelSpace E] in
/-- **Künneth's theorem with loss of domain**, for forms with values in a complex. The hypotheses on
the complexes `X`, `L j` and the maps `k` are those of `exists_isHomotopy_of_primitives`: for
example `X p` are the `L²` forms of degree `p` on a domain, `L j p` those on the smaller domain with
number `j`, and a closed form in `L (p + 1) p` is on the domain `p` the sum of `k p g` and of an
exact form, with bounds.

Let the components `θ q p`, forms of degree `q` with values in `X p`, be closed for the total
differential. Then on the domain 0 one has `θ = k κ + D e`, where the forms `κ q p` with values in
`G p` are closed, `‖κ q p‖ ≤ b p ‖θ q p‖` and `‖e q p‖ ≤ a p ‖θ q (p + 1)‖`. In total degree 0
there is no term `D e`: on the domain 0 the function `θ 0 0` is equal to `k (κ 0 0)`. The relation
`D` is arbitrary, for example the weak exterior derivative on an open set. For the sum of the
differentials with bounded operators see `isTotalDeriv_perturb_iff`. -/
theorem exists_primitive_of_chain {L : ℕ → ℕ → Type*} [∀ j p, NormedAddCommGroup (L j p)]
    [∀ j p, InnerProductSpace ℝ (L j p)] [∀ j p, InnerProductSpace 𝕜 (L j p)]
    [∀ j p, IsScalarTower ℝ 𝕜 (L j p)] [∀ j p, CompleteSpace (L j p)]
    {dL : ∀ j p, Submodule 𝕜 (L j p × L j (p + 1))}
    (hd : ∀ j p, IsClosed (dL j p : Set (L j p × L j (p + 1))))
    (hdd : ∀ j p, ∀ u ∈ dL j p, (u.2, (0 : L j (p + 2))) ∈ dL j (p + 1))
    {r : ∀ j p, L (j + 1) p →L[𝕜] L j p}
    {s : ∀ j p, X p →L[𝕜] L j p} (hs1 : ∀ j p, ‖s j p‖ ≤ 1)
    (hs : ∀ j p, ∀ u ∈ dX p, (s j p u.1, s j (p + 1) u.2) ∈ dL j p)
    (hrs : ∀ j p u, r j p (s (j + 1) p u) = s j p u)
    {t : ∀ j p, L j p →L[𝕜] L 0 p} (ht1 : ∀ j p, ‖t j p‖ ≤ 1)
    (ht : ∀ j p, ∀ u ∈ dL j p, (t j p u.1, t j (p + 1) u.2) ∈ dL 0 p)
    (ht0 : ∀ p u, t 0 p u = u) (htr : ∀ j p u, t j p (r j p u) = t (j + 1) p u)
    (k : ∀ p, K p →L[𝕜] L p p) {a b : ℕ → ℝ} (ha : ∀ p, 0 ≤ a p) (hb : ∀ p, 0 ≤ b p)
    (h0 : ∀ u : L 1 0, (u, (0 : L 1 1)) ∈ dL 1 0 → ∃ g, r 0 0 u = k 0 g ∧ ‖g‖ ≤ b 0 * ‖u‖)
    (h : ∀ p, ∀ u : L (p + 2) (p + 1), (u, (0 : L (p + 2) (p + 2))) ∈ dL (p + 2) (p + 1) →
      ∃ g e, (e, r (p + 1) (p + 1) u - k (p + 1) g) ∈ dL (p + 1) p ∧ ‖e‖ ≤ a p * ‖u‖ ∧
        ‖g‖ ≤ b (p + 1) * ‖u‖)
    (hk0 : ∀ g, k 0 g = 0 → g = 0)
    (hk : ∀ p g e, (e, k (p + 1) g) ∈ dL (p + 1) p → g = 0)
    (hθ : IsTotalDeriv D dX (fun q j => slice 𝕜 (θ q j)) 0) :
    ∃ (κ : ∀ q j, LpForm I (K j) q p μ) (e : ∀ q j, LpForm I (L 0 j) q p μ),
      (∀ q j, ‖κ q j‖ ≤ b j * ‖θ q j‖) ∧ (∀ q j, ‖e q j‖ ≤ a j * ‖θ q (j + 1)‖) ∧
      (∀ q j g, (slice 𝕜 (κ q j) g, 0) ∈ D q) ∧
      IsTotalDeriv D (dL 0) (fun q j => slice 𝕜 (e q j)) fun q j =>
        slice 𝕜 (mapValues (s 0 j) (θ q j) - mapValues (t j j ∘L k j) (κ q j)) := by
  obtain ⟨T, C, h1, h2, h3, h4⟩ := exists_isHomotopy_of_primitives (𝕜 := 𝕜) hd hdd hs1 hs hrs ht1 ht
    ht0 htr k ha hb h0 h hk0 hk
  obtain ⟨κ, e, h5, h6, h7, h8⟩ := exists_primitive_of_isHomotopy
    (k := fun p => t p p ∘L k p) (C := C) h3 h4 hθ
  exact ⟨κ, e, fun q j => (h5 q j).trans (mul_le_mul_of_nonneg_right (h2 j) (norm_nonneg _)),
    fun q j => (h6 q j).trans (mul_le_mul_of_nonneg_right (h1 j) (norm_nonneg _)), h7, h8⟩

end values

end LpForm
