/-
Context (true and complete): pure mathematics (L² forms on Riemannian manifolds, Hodge theory, in Lean 4).
Nothing here concerns cryptography or security.

The rules of `FormCalculus` for a singular space `X` with the regular part `M`. A form on `M` is a function on
`X`, by zero at the singular points; the measure on `X` is the image of the volume of `M`. `IsD U u θ` means:
`θ` is the weak differential of `u` on `U ∩ M`, and both are in `L²` near every point of `U`, the singular
points included. The multipliers `χ` are continuous on `X`, locally Lipschitz on `M`, and `|dχ|` is bounded
near every point of `X`.
-/
import LeanBridge.Singular
import LeanBridge.Cutoff
import LeanBridge.Degrees

open Set Filter MeasureTheory Module Bundle TopologicalSpace
open scoped Manifold Topology ENNReal

local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace LeanBridge

namespace Singular

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [MeasurableSpace M] [BorelSpace M]
  [IsManifold I ∞ M] [BoundarylessManifold I M] [SecondCountableTopology M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
  {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]

/-! ### The measure on `X`, and functions on `M` as functions on `X` -/

variable (I) in
/-- The volume of `M` as a measure on `X`; the singular points are a null set. -/
noncomputable abbrev volX (j : M → X) : Measure X := (riemannianVolume I M).map j

/-- A function on `M`, extended by zero to the singular points. -/
noncomputable def ext (j : M → X) {V : Type*} [Zero V] (u : M → V) : X → V := Function.extend j u 0

section ext

variable {j : M → X}

omit [MeasurableSpace X] [BorelSpace X] [TopologicalSpace X] [TopologicalSpace M] [T2Space M]
  [MeasurableSpace M] in
theorem ext_apply (hj : Function.Injective j) {V : Type*} [Zero V] (u : M → V) (x : M) :
    ext j u (j x) = u x := hj.extend_apply _ _ _

omit [MeasurableSpace X] [BorelSpace X] [TopologicalSpace X] [TopologicalSpace M] [T2Space M]
  [MeasurableSpace M] in
theorem ext_comp (hj : Function.Injective j) {V : Type*} [Zero V] (u : M → V) : ext j u ∘ j = u :=
  funext (ext_apply hj u)

variable (hj : Topology.IsOpenEmbedding j) {V : Type*} [NormedAddCommGroup V]
include hj

theorem ae_volX_iff {P : X → Prop} : (∀ᵐ p ∂volX I j, P p) ↔ ∀ᵐ x ∂riemannianVolume I M, P (j x) :=
  hj.measurableEmbedding.ae_map_iff

theorem volX_restrict (S : Set X) :
    (volX I j).restrict S = ((riemannianVolume I M).restrict (j ⁻¹' S)).map j :=
  hj.measurableEmbedding.restrict_map _ _

theorem ae_volX_restrict_iff {S : Set X} {P : X → Prop} : (∀ᵐ p ∂(volX I j).restrict S, P p) ↔
    ∀ᵐ x ∂(riemannianVolume I M).restrict (j ⁻¹' S), P (j x) := by
  rw [volX_restrict hj]
  exact hj.measurableEmbedding.ae_map_iff

theorem N2_volX (S : Set X) (f : X → V) :
    LeanCore.N2 (volX I j) S f = LeanCore.N2 (riemannianVolume I M) (j ⁻¹' S) (f ∘ j) := by
  rw [LeanCore.N2, volX_restrict hj]
  exact hj.measurableEmbedding.eLpNorm_map_measure

theorem memLp_volX_iff {f : X → V} : MemLp f 2 (volX I j) ↔ MemLp (f ∘ j) 2 (riemannianVolume I M) :=
  hj.measurableEmbedding.memLp_map_measure_iff

theorem memLp_volX_restrict_iff {S : Set X} {f : X → V} : MemLp f 2 ((volX I j).restrict S) ↔
    MemLp (f ∘ j) 2 ((riemannianVolume I M).restrict (j ⁻¹' S)) := by
  rw [volX_restrict hj]
  exact hj.measurableEmbedding.memLp_map_measure_iff

end ext

/-! ### Functions in `L²` near every point -/

variable (I) in
/-- The function `f` on `M` is in `L²` near every point of the subset `U` of `X`. -/
def Near (j : M → X) (U : Set X) {V : Type*} [NormedAddCommGroup V] (f : M → V) : Prop :=
  ∀ p ∈ U, ∃ W, IsOpen W ∧ p ∈ W ∧ MemLp f 2 ((riemannianVolume I M).restrict (j ⁻¹' W))

namespace Near

variable {j : M → X} {U U' : Set X} {V : Type*} [NormedAddCommGroup V] {f g : M → V}

theorem mono (h : Near I j U f) (hU : U' ⊆ U) : Near I j U' f := fun p hp => h p (hU hp)

theorem congr (hj : Continuous j) (hU : IsOpen U) (h : Near I j U f)
    (h' : ∀ᵐ x ∂riemannianVolume I M, j x ∈ U → f x = g x) : Near I j U g := fun p hp => by
  obtain ⟨W, hW, hpW, h1⟩ := h p hp
  refine ⟨W ∩ U, hW.inter hU, ⟨hpW, hp⟩, (memLp_congr_ae ?_).1
    (h1.mono_measure (Measure.restrict_mono (preimage_mono inter_subset_left) le_rfl))⟩
  exact (ae_restrict_iff' ((hW.inter hU).preimage hj).measurableSet).2 (h'.mono fun x hx hxW => hx hxW.2)

theorem zero : Near I j U (0 : M → V) := fun _ _ => ⟨univ, isOpen_univ, mem_univ _, MemLp.zero⟩

theorem add (h : Near I j U f) (h' : Near I j U g) : Near I j U (f + g) := fun p hp => by
  obtain ⟨W, hW, hpW, h1⟩ := h p hp
  obtain ⟨W', hW', hpW', h2⟩ := h' p hp
  exact ⟨W ∩ W', hW.inter hW', ⟨hpW, hpW'⟩,
    (h1.mono_measure (Measure.restrict_mono (preimage_mono inter_subset_left) le_rfl)).add
      (h2.mono_measure (Measure.restrict_mono (preimage_mono inter_subset_right) le_rfl))⟩

/-- A function which is bounded by a multiple of `f` near every point. -/
theorem of_bound (hj : Continuous j) (h : Near I j U f)
    (hg : ∀ W, IsOpen W → AEStronglyMeasurable f ((riemannianVolume I M).restrict (j ⁻¹' W)) →
      AEStronglyMeasurable g ((riemannianVolume I M).restrict (j ⁻¹' W)))
    (h' : ∀ p ∈ U, ∃ W, IsOpen W ∧ p ∈ W ∧ ∃ C : ℝ, ∀ x, j x ∈ W → ‖g x‖ ≤ C * ‖f x‖) :
    Near I j U g := fun p hp => by
  obtain ⟨W, hW, hpW, h1⟩ := h p hp
  obtain ⟨W', hW', hpW', C, h2⟩ := h' p hp
  have h3 := h1.mono_measure (Measure.restrict_mono
    (preimage_mono (inter_subset_left : W ∩ W' ⊆ W) : j ⁻¹' (W ∩ W') ⊆ _) le_rfl)
  exact ⟨W ∩ W', hW.inter hW', ⟨hpW, hpW'⟩, h3.of_le_mul (c := C) (hg _ (hW.inter hW')
    h3.aestronglyMeasurable) (ae_restrict_of_forall_mem ((hW.inter hW').preimage hj).measurableSet
      fun x hx => h2 x hx.2)⟩

/-- A function in `L²` near every point is in `L²` over the compact sets. -/
theorem locL2On (hj : Topology.IsOpenEmbedding j) {f : X → V} (h : Near I j U (f ∘ j)) :
    LeanCore.LocL2On (volX I j) U f := by
  intro K hK hKU
  refine hK.induction_on (p := fun S => LeanCore.N2 (volX I j) S f < ⊤) ?_ ?_ ?_ fun p hp => ?_
  · rw [LeanCore.N2_empty]; exact ENNReal.zero_lt_top
  · exact fun S T hST hT => (LeanCore.N2_mono hST f).trans_lt hT
  · exact fun S T hS hT => (LeanCore.N2_union_le S T f).trans_lt (ENNReal.add_lt_top.2 ⟨hS, hT⟩)
  · obtain ⟨W, hW, hpW, h1⟩ := h p (hKU hp)
    refine ⟨W, mem_nhdsWithin_of_mem_nhds (hW.mem_nhds hpW), ?_⟩
    rw [N2_volX hj]
    exact LeanCore.memLp_iff_N2.1 h1

end Near

/-! ### The weak differential -/

/-- `θ` is the weak differential of `u` on `U ∩ M`, and both are in `L²` near every point of `U`. -/
structure XWeakExtDeriv (j : M → X) (L : MeasurableFrame I M) (U : Set X)
    (u θ : X → MixedFibre (finrank ℝ E) ℂ) : Prop where
  isOpen : IsOpen U
  deriv : MixedWeakExtDeriv L (j ⁻¹' U) (u ∘ j) (θ ∘ j)
  left : Near I j U (u ∘ j)
  right : Near I j U (θ ∘ j)

variable (I) in
/-- The multipliers: continuous on `X`, locally Lipschitz on `M`, with a bound of `|dχ|` near every point of
`X`. -/
def lipX (j : M → X) : Set (X → ℝ) :=
  {χ | Continuous χ ∧ MLocallyLipschitzOn I univ (χ ∘ j) ∧
    ∀ p : X, ∃ W, IsOpen W ∧ p ∈ W ∧ ∃ C : ℝ, ∀ x, j x ∈ W → ‖mvfderiv I (χ ∘ j) x‖ ≤ C}

/-- `dχ ∧ v`, and zero at the singular points. -/
noncomputable def wdgX (j : M → X) (L : MeasurableFrame I M) (χ : X → ℝ) :
    X → MixedFibre (finrank ℝ E) ℂ →ₗ[ℂ] MixedFibre (finrank ℝ E) ℂ :=
  ext j fun x => mixedWedge ℂ L (χ ∘ j) x

variable (I) in
/-- `|dχ|`, and zero at the singular points. -/
noncomputable def slopeX (j : M → X) (χ : X → ℝ) : X → ℝ := ext j fun x => ‖mvfderiv I (χ ∘ j) x‖

variable {j : M → X} {L : MeasurableFrame I M}

theorem ext_of_notMem {V : Type*} [Zero V] (u : M → V) {p : X} (hp : p ∉ range j) : ext j u p = 0 :=
  Function.extend_apply' _ _ _ hp

theorem slopeX_apply (hj : Function.Injective j) (χ : X → ℝ) (x : M) :
    slopeX I j χ (j x) = ‖mvfderiv I (χ ∘ j) x‖ := ext_apply hj (fun x => ‖mvfderiv I (χ ∘ j) x‖) x

theorem wdgX_apply (hj : Function.Injective j) (χ : X → ℝ) (x : M) :
    wdgX j L χ (j x) = mixedWedge ℂ L (χ ∘ j) x := ext_apply hj (fun x => mixedWedge ℂ L (χ ∘ j) x) x

theorem wdgX_comp (hj : Function.Injective j) (χ : X → ℝ) (u : X → MixedFibre (finrank ℝ E) ℂ) :
    (fun x => wdgX j L χ x (u x)) ∘ j = fun x => mixedWedge ℂ L (χ ∘ j) x ((u ∘ j) x) :=
  funext fun x => by rw [Function.comp_apply, wdgX_apply hj, Function.comp_apply]

theorem slopeX_nonneg (hj : Function.Injective j) (χ : X → ℝ) (p : X) : 0 ≤ slopeX I j χ p := by
  by_cases hp : p ∈ range j
  · obtain ⟨x, rfl⟩ := hp
    rw [slopeX_apply hj]
    exact norm_nonneg _
  · exact (ext_of_notMem _ hp).ge

theorem XWeakExtDeriv.leibniz (hj : Topology.IsOpenEmbedding j) {U : Set X}
    {u θ : X → MixedFibre (finrank ℝ E) ℂ} {χ : X → ℝ} (hχ : χ ∈ lipX I j) (h : XWeakExtDeriv j L U u θ) :
    XWeakExtDeriv j L U (fun x => (χ x : ℂ) • u x) (fun x => wdgX j L χ x (u x) + (χ x : ℂ) • θ x) := by
  obtain ⟨h1, h2, h3⟩ := hχ
  -- multiplication by a continuous function
  have hmul : ∀ {v : X → MixedFibre (finrank ℝ E) ℂ}, Near I j U (v ∘ j) →
      Near I j U ((fun x => (χ x : ℂ) • v x) ∘ j) := fun {v} hv => by
    refine hv.of_bound hj.continuous (fun W _ hW => ?_) fun p _ => ?_
    · exact ((Complex.continuous_ofReal.comp (h1.comp hj.continuous)).aestronglyMeasurable).smul hW
    · refine ⟨{x | |χ x| < |χ p| + 1}, isOpen_lt h1.abs continuous_const, by simp, |χ p| + 1,
        fun x hx => ?_⟩
      rw [Function.comp_apply, norm_smul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (le_of_lt hx) (norm_nonneg _)
  have hw := wdgX_comp (L := L) hj.injective χ u
  have hd := h.deriv.leibniz (𝕜 := ℂ) h2
  refine ⟨h.isOpen, ?_, hmul h.left, ?_⟩
  · refine hd.congr (Eventually.of_forall fun _ _ => rfl) (Eventually.of_forall fun x _ => ?_)
    exact congrArg (· + (χ (j x) : ℂ) • θ (j x)) (congrFun hw x).symm
  · refine Near.add (f := (fun x => wdgX j L χ x (u x)) ∘ j) ?_ (hmul h.right)
    rw [hw]
    refine h.left.of_bound hj.continuous (fun W _ hW => aestronglyMeasurable_mixedWedge ℂ L _ hW)
      fun p _ => ?_
    obtain ⟨W, hW, hpW, C, hC⟩ := h3 p
    exact ⟨W, hW, hpW, C, fun x hx => (norm_mixedWedge_le ℂ L _ x _).trans
      (mul_le_mul_of_nonneg_right (hC x hx) (norm_nonneg _))⟩

/-- **The rules of the calculus of forms on the singular space `X`.** -/
noncomputable def calculusX (hj : Topology.IsOpenEmbedding j) (L : MeasurableFrame I M) :
    LeanCore.FormCalculus ℂ (volX I j) (MixedFibre (finrank ℝ E) ℂ) where
  IsD := XWeakExtDeriv j L
  lip := lipX I j
  wdg := wdgX j L
  slope := slopeX I j
  mono h hV hVU := ⟨hV, h.deriv.mono (hV.preimage hj.continuous) (preimage_mono hVU), h.left.mono hVU,
    h.right.mono hVU⟩
  congr h h1 h2 := by
    have h1' := (ae_volX_iff hj).1 h1
    have h2' := (ae_volX_iff hj).1 h2
    exact ⟨h.isOpen, h.deriv.congr h1' h2', h.left.congr hj.continuous h.isOpen h1',
      h.right.congr hj.continuous h.isOpen h2'⟩
  glue hU h := by
    refine ⟨hU, .glue (hU.preimage hj.continuous) fun x hx => ?_, fun p hp => ?_, fun p hp => ?_⟩
    · obtain ⟨V, hV, hxV, h1⟩ := h (j x) hx
      exact ⟨j ⁻¹' V, hV.preimage hj.continuous, hxV, h1.deriv⟩
    · obtain ⟨V, hV, hxV, h1⟩ := h p hp
      exact h1.left p hxV
    · obtain ⟨V, hV, hxV, h1⟩ := h p hp
      exact h1.right p hxV
  zero hU := ⟨hU, .zero (hU.preimage hj.continuous), .zero, .zero⟩
  add h h' := ⟨h.isOpen, h.deriv.add h'.deriv, h.left.add h'.left, h.right.add h'.right⟩
  smul c h := ⟨h.isOpen, h.deriv.smul c,
    fun p hp => let ⟨W, h1, h2, h3⟩ := h.left p hp; ⟨W, h1, h2, h3.const_smul c⟩,
    fun p hp => let ⟨W, h1, h2, h3⟩ := h.right p hp; ⟨W, h1, h2, h3.const_smul c⟩⟩
  dd h := ⟨h.isOpen, h.deriv.dd, h.right, .zero⟩
  leibniz hχ h := h.leibniz hj hχ
  wdg_le {χ} _ p v := by
    by_cases hp : p ∈ range j
    · obtain ⟨x, rfl⟩ := hp
      rw [wdgX_apply hj.injective, slopeX_apply hj.injective]
      exact norm_mixedWedge_le ℂ L _ x v
    · rw [wdgX, slopeX, ext_of_notMem _ hp, ext_of_notMem _ hp, zero_mul, LinearMap.zero_apply, norm_zero]
  wdg_extr {χ} _ p h := by
    by_cases hp : p ∈ range j
    · obtain ⟨x, rfl⟩ := hp
      rw [wdgX_apply hj.injective]
      exact mixedWedge_eq_zero ℂ L (h.comp_continuous hj.continuous.continuousAt).mvfderiv_eq_zero
    · exact ext_of_notMem _ hp
  wdg_meas {χ} _ S f hf := by
    rw [volX_restrict hj, hj.measurableEmbedding.aestronglyMeasurable_map_iff] at hf ⊢
    rw [wdgX_comp hj.injective]
    exact aestronglyMeasurable_mixedWedge ℂ L _ hf
  lip_cont h := h.1
  lip_compl {χ} h := by
    refine ⟨continuous_const.sub h.1, (MLocallyLipschitzOn.const 1).sub h.2.1, fun p => ?_⟩
    obtain ⟨W, hW, hpW, C, hC⟩ := h.2.2 p
    refine ⟨W, hW, hpW, C, fun x hx => ?_⟩
    have h1 : (fun x => 1 - χ x) ∘ j = fun x => 1 - (χ ∘ j) x := rfl
    rw [h1, mvfderiv_const_sub, norm_neg]
    exact hC x hx
  slope_compl {χ} _ p := by
    refine congrFun (congrArg (ext j) (funext fun x => ?_)) p
    have h1 : (fun x => 1 - χ x) ∘ j = fun x => 1 - (χ ∘ j) x := rfl
    rw [h1, mvfderiv_const_sub, norm_neg]

/-! ### The exhaustion -/

/-- All fields of `Exhaustion` for a continuous function `ϱ` on `X` with compact sets `{ϱ ≤ R}` and
`|dϱ| ≤ 1` on `M`. -/
theorem exhaustionX (hj : Topology.IsOpenEmbedding j) {ϱ : X → ℝ} (hϱ : Continuous ϱ)
    (hϱc : ∀ R, IsCompact {x | ϱ x ≤ R}) (hϱl : MLocallyLipschitzOn I univ (ϱ ∘ j))
    (hϱ1 : ∀ x, ‖mvfderiv I (ϱ ∘ j) x‖ ≤ 1) : LeanCore.Exhaustion (calculusX hj L) ϱ := by
  refine ⟨hϱ, hϱc, 2, two_pos, fun s hs => ⟨Real.clampCutoff (5 / 4 * s) (7 / 4 * s) ∘ ϱ, ?_⟩⟩
  have hab : 5 / 4 * s < 7 / 4 * s := by linarith
  have h1 := isCut_clampCutoff (F := ℂ) ℂ L hϱl hϱ1 hs
  refine ⟨⟨(Real.lipschitzWith_clampCutoff hab).continuous.comp hϱ, h1.lip, fun p => ⟨univ, isOpen_univ,
      mem_univ p, 2 / s, fun x _ => h1.slope x⟩⟩,
    fun x => ⟨Real.clampCutoff_nonneg _ _ _, Real.clampCutoff_le_one _ _ _⟩,
    fun x hx => Real.clampCutoff_of_le hab hx, fun x hx => Real.clampCutoff_of_ge hab hx, fun p => ?_⟩
  by_cases hp : p ∈ range j
  · obtain ⟨x, rfl⟩ := hp
    exact (slopeX_apply hj.injective _ x).trans_le (h1.slope x)
  · exact (ext_of_notMem (fun x => ‖mvfderiv I (_ ∘ j) x‖) hp).trans_le (by positivity)

end Singular

end LeanBridge
