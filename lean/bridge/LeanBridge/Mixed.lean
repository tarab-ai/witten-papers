/-
Context (true and complete): pure mathematics (L² forms on Riemannian manifolds, Hodge theory, in Lean 4).
Nothing here concerns cryptography or security.

Forms of all degrees at once, as functions with values in one fixed Hilbert space. A measurable orthonormal
frame `L` of the tangent spaces identifies a form of degree `n` on `M` with a function whose values are
alternating maps on the Euclidean space. `MixedFibre d F` is the sum of these spaces over all degrees, and
`mixedCalculus L` proves the rules listed in `LeanCore.FormCalculus` for it.
-/
import LeanBridge.Forms
import LeanCore.Forms

open Set Filter MeasureTheory Module Bundle
open ContinuousAlternatingMap (oneWedge)
open scoped Manifold Topology ENNReal

local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace LeanBridge

/-! ### The fibre -/

/-- The values of forms of all degrees `0, …, d` on the Euclidean space of dimension `d`. -/
abbrev MixedFibre (d : ℕ) (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] : Type _ :=
  PiLp 2 fun n : Fin (d + 1) => FormFibre (EuclideanSpace ℝ (Fin d)) F n

section fibre

variable {d : ℕ} {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] (𝕜 : Type*) [RCLike 𝕜]
  [InnerProductSpace 𝕜 F] [IsScalarTower ℝ 𝕜 F]

/-- The product `ℓ ∧ v`, in all degrees. -/
noncomputable def wedgeFibre (ℓ : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) :
    MixedFibre d F →ₗ[𝕜] MixedFibre d F where
  toFun v := WithLp.toLp 2 (Fin.cases 0 fun k => oneWedge (n := k) ℓ (v k.castSucc))
  map_add' v w := by
    refine PiLp.ext fun k => ?_
    refine Fin.cases ?_ (fun k => ?_) k
    · exact (add_zero _).symm
    · exact ContinuousAlternatingMap.oneWedge_add ℓ _ _
  map_smul' c v := by
    refine PiLp.ext fun k => ?_
    refine Fin.cases ?_ (fun k => ?_) k
    · exact (smul_zero c).symm
    · exact ContinuousAlternatingMap.oneWedge_smul c ℓ _

theorem wedgeFibre_zero (ℓ : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) (v : MixedFibre d F) :
    wedgeFibre 𝕜 ℓ v 0 = 0 := rfl

theorem wedgeFibre_succ (ℓ : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) (v : MixedFibre d F) (k : Fin d) :
    wedgeFibre 𝕜 ℓ v k.succ = oneWedge (n := k) ℓ (v k.castSucc) := rfl

theorem norm_wedgeFibre_le (ℓ : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) (v : MixedFibre d F) :
    ‖wedgeFibre 𝕜 ℓ v‖ ≤ ‖ℓ‖ * ‖v‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
  rw [mul_pow, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_succ,
    Fin.sum_univ_castSucc, wedgeFibre_zero, norm_zero, mul_add, Finset.mul_sum]
  have h : ∀ k : Fin d, ‖wedgeFibre 𝕜 ℓ v k.succ‖ ^ 2 ≤ ‖ℓ‖ ^ 2 * ‖v k.castSucc‖ ^ 2 := fun k => by
    rw [← mul_pow, FormFibre.norm_eq_formNorm, FormFibre.norm_eq_formNorm]
    exact pow_le_pow_left₀ (formNorm_nonneg _) (formNorm_oneWedge_le ℝ ℓ _) 2
  have h1 := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => h k
  have h2 : 0 ≤ ‖ℓ‖ ^ 2 * ‖v (Fin.last d)‖ ^ 2 := by positivity
  linarith

end fibre

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [MeasurableSpace M] [BorelSpace M]
  [IsManifold I ∞ M] [BoundarylessManifold I M] [SecondCountableTopology M] [T2Space M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {n : ℕ}

/-! ### The parts of a function with values in the fibre -/

section part

omit [MeasurableSpace E] [BorelSpace E] [BorelSpace M] [IsManifold I ∞ M] [BoundarylessManifold I M]
  [SecondCountableTopology M] [T2Space M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)] [FiniteDimensional ℝ E]

/-- The part of degree `n` of a function with values in the fibre, as a differential form. -/
noncomputable def part (L : MeasurableFrame I M) (u : M → MixedFibre (finrank ℝ E) F) (n : ℕ) :
    Form I M F n :=
  if h : n < finrank ℝ E + 1 then L.ofFrame fun x => u x ⟨n, h⟩ else 0

/-- The form `ω` of degree `n`, as a function with values in the fibre. -/
noncomputable def single (L : MeasurableFrame I M) (ω : Form I M F n) :
    M → MixedFibre (finrank ℝ E) F := fun x =>
  if h : n < finrank ℝ E + 1 then PiLp.single 2 (⟨n, h⟩ : Fin (finrank ℝ E + 1)) (L.inFrame ω x) else 0

variable (L : MeasurableFrame I M)

theorem part_of_lt (u : M → MixedFibre (finrank ℝ E) F) (h : n < finrank ℝ E + 1) :
    part L u n = L.ofFrame fun x => u x ⟨n, h⟩ := dite_eq_left h

theorem part_of_not_lt (u : M → MixedFibre (finrank ℝ E) F) (h : ¬ n < finrank ℝ E + 1) :
    part L u n = 0 := dite_eq_right h

theorem inFrame_part (u : M → MixedFibre (finrank ℝ E) F) (h : n < finrank ℝ E + 1) (x : M) :
    L.inFrame (part L u n) x = u x ⟨n, h⟩ := by
  rw [part_of_lt L u h, MeasurableFrame.inFrame_ofFrame]

theorem part_zero : part L (0 : M → MixedFibre (finrank ℝ E) F) n = 0 := by
  by_cases h : n < finrank ℝ E + 1
  · rw [part_of_lt L _ h]; rfl
  · exact part_of_not_lt L _ h

theorem part_add (u v : M → MixedFibre (finrank ℝ E) F) : part L (u + v) n = part L u n + part L v n := by
  by_cases h : n < finrank ℝ E + 1
  · rw [part_of_lt L _ h, part_of_lt L _ h, part_of_lt L _ h]; rfl
  · rw [part_of_not_lt L _ h, part_of_not_lt L _ h, part_of_not_lt L _ h, add_zero]

theorem part_sub (u v : M → MixedFibre (finrank ℝ E) F) : part L (u - v) n = part L u n - part L v n := by
  by_cases h : n < finrank ℝ E + 1
  · rw [part_of_lt L _ h, part_of_lt L _ h, part_of_lt L _ h]; rfl
  · rw [part_of_not_lt L _ h, part_of_not_lt L _ h, part_of_not_lt L _ h, sub_zero]

theorem part_smul {𝕜 : Type*} [RCLike 𝕜] [InnerProductSpace 𝕜 F] [IsScalarTower ℝ 𝕜 F] (c : M → 𝕜)
    (u : M → MixedFibre (finrank ℝ E) F) :
    part L (fun x => c x • u x) n = fun x => c x • part L u n x := by
  by_cases h : n < finrank ℝ E + 1
  · rw [part_of_lt L _ h, part_of_lt L _ h]; rfl
  · rw [part_of_not_lt L _ h, part_of_not_lt L _ h]
    exact funext fun x => (smul_zero (c x)).symm

/-- The parts depend only on the values almost everywhere. -/
theorem part_congr {u v : M → MixedFibre (finrank ℝ E) F} {x : M} (h : u x = v x) :
    part L u n x = part L v n x := by
  by_cases h' : n < finrank ℝ E + 1
  · rw [part_of_lt L _ h', part_of_lt L _ h']
    simp only [MeasurableFrame.ofFrame, h]
  · rw [part_of_not_lt L _ h', part_of_not_lt L _ h']

theorem ext_part {u v : M → MixedFibre (finrank ℝ E) F} {x : M} (h : ∀ n, part L u n x = part L v n x) :
    u x = v x := by
  refine PiLp.ext fun k => ?_
  rw [← inFrame_part L u k.2, ← inFrame_part L v k.2]
  exact congrArg (fun α : TangentSpace I x [⋀^Fin (k : ℕ)]→L[ℝ] F => α.compContinuousLinearMap
    ((L.iso x).toContinuousLinearEquiv :
      EuclideanSpace ℝ (Fin (finrank ℝ E)) →L[ℝ] TangentSpace I x)) (h k)

theorem part_single_of_ne {m : ℕ} (ω : Form I M F n) (h : m ≠ n) : part L (single L ω) m = 0 := by
  by_cases h' : m < finrank ℝ E + 1
  swap
  · exact part_of_not_lt L _ h'
  rw [part_of_lt L _ h']
  by_cases h'' : n < finrank ℝ E + 1
  · have h1 : (fun x => single L ω x ⟨m, h'⟩) = fun _ => 0 := funext fun x => by
      rw [single, dite_eq_left h'']
      exact PiLp.single_eq_of_ne _ (fun h1 => h (Fin.mk.inj_iff.1 h1)) _
    rw [h1]; rfl
  · have h1 : (fun x => single L ω x ⟨m, h'⟩) = fun _ => 0 := funext fun x => by
      rw [single, dite_eq_right h'']; rfl
    rw [h1]; rfl

theorem single_zero : single L (0 : Form I M F n) = 0 := by
  funext x
  unfold single
  split_ifs with h
  · exact (PiLp.single_eq_zero_iff 2 _).2 rfl
  · rfl

end part

section partFinite

omit [MeasurableSpace E] [BorelSpace E] [BorelSpace M] [IsManifold I ∞ M] [BoundarylessManifold I M]
  [SecondCountableTopology M] [T2Space M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]

variable (L : MeasurableFrame I M)

omit [MeasurableSpace M] [RiemannianBundle (fun x : M => TangentSpace I x)] in
/-- A form of a degree larger than the dimension is zero. -/
theorem form_eq_zero (h : finrank ℝ E < n) (ω : Form I M F n) : ω = 0 := funext fun x =>
  ContinuousAlternatingMap.eq_zero_of_finrank_lt (V := E) h (ω x)

@[simp]
theorem part_single (ω : Form I M F n) : part L (single L ω) n = ω := by
  by_cases h : n < finrank ℝ E + 1
  · rw [part_of_lt L _ h]
    have h1 : (fun x => single L ω x ⟨n, h⟩) = L.inFrame ω := funext fun x => by
      rw [single, dite_eq_left h]
      exact PiLp.single_eq_same _ _ _
    rw [h1, MeasurableFrame.ofFrame_inFrame]
  · rw [part_of_not_lt L _ h, form_eq_zero (by omega) ω]

theorem norm_single (ω : Form I M F n) (x : M) : ‖single L ω x‖ = formNorm (ω x) := by
  by_cases h : n < finrank ℝ E + 1
  · rw [single, dite_eq_left h, PiLp.norm_single, L.norm_inFrame ℝ]
  · rw [single, dite_eq_right h, form_eq_zero (by omega) ω]
    exact norm_zero.trans formNorm_zero.symm

theorem norm_sq_eq (u : M → MixedFibre (finrank ℝ E) F) (x : M) :
    ‖u x‖ ^ 2 = ∑ k : Fin (finrank ℝ E + 1), formNorm (part L u k x) ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← inFrame_part L u k.2, L.norm_inFrame ℝ]

theorem formNorm_part_le (u : M → MixedFibre (finrank ℝ E) F) (n : ℕ) (x : M) :
    formNorm (part L u n x) ≤ ‖u x‖ := by
  by_cases h : n < finrank ℝ E + 1
  · rw [← L.norm_inFrame ℝ, inFrame_part L u h]
    exact PiLp.norm_apply_le _ _
  · rw [part_of_not_lt L _ h]
    exact formNorm_zero.trans_le (norm_nonneg _)

end partFinite

/-! ### Measurability and norms -/

section measurable

omit [MeasurableSpace E] [BorelSpace E]

/-- A form which is locally in `L^p` on an open set is measurable on it. -/
theorem aestronglyMeasurableForm_of_locMemLp {p : ℝ≥0∞} {μ : Measure M} {O : Set M} (hO : IsOpen O)
    {ω : Form I M F n} (h : LocMemLpFormOn I ω p μ O) : AEStronglyMeasurableForm I ω (μ.restrict O) := by
  obtain ⟨L⟩ := nonempty_measurableFrame (I := I) (M := M)
  have := Manifold.locallyCompact_of_finiteDimensional (M := M) I
  have : LocallyCompactSpace O := hO.locallyCompactSpace
  rw [aestronglyMeasurableForm_iff_inFrame L]
  have h1 : O = ⋃ j, ((↑) : O → M) '' compactCovering O j := by
    rw [← image_iUnion, iUnion_compactCovering, image_univ, Subtype.range_coe]
  rw [h1, aestronglyMeasurable_iUnion_iff]
  exact fun j => (aestronglyMeasurableForm_iff_inFrame L).1
    (h _ (Subtype.coe_image_subset _ _) ((isCompact_compactCovering O j).image
      continuous_subtypeVal)).aestronglyMeasurable

variable (L : MeasurableFrame I M) {μ : Measure M}

theorem aestronglyMeasurable_iff_part {u : M → MixedFibre (finrank ℝ E) F} :
    AEStronglyMeasurable u μ ↔ ∀ n, AEStronglyMeasurableForm I (part L u n) μ := by
  constructor
  · intro h n
    by_cases h' : n < finrank ℝ E + 1
    · rw [aestronglyMeasurableForm_iff_inFrame L]
      have h1 : L.inFrame (part L u n) = fun x => u x ⟨n, h'⟩ := funext fun x => inFrame_part L u h' x
      rw [h1]
      exact (PiLp.continuous_apply 2 _ _).comp_aestronglyMeasurable h
    · rw [part_of_not_lt L _ h']
      exact .zero μ
  · intro h
    have h1 : u = fun x => ∑ k, PiLp.single 2 k (u x k) := by
      funext x
      refine PiLp.ext fun k => ?_
      rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single k, PiLp.single_eq_same]
      · exact fun j _ hj => PiLp.single_eq_of_ne' _ hj _
      · simp
    rw [h1]
    refine Finset.aestronglyMeasurable_fun_sum _ fun k _ => ?_
    have h2 := (aestronglyMeasurableForm_iff_inFrame L).1 (h k)
    have h3 : L.inFrame (part L u k) = fun x => u x k := funext fun x => inFrame_part L u k.2 x
    rw [h3] at h2
    exact ((PiLp.continuous_toLp 2 _).comp (continuous_single k)).comp_aestronglyMeasurable h2

theorem aestronglyMeasurable_single {ω : Form I M F n} (h : AEStronglyMeasurableForm I ω μ) :
    AEStronglyMeasurable (single L ω) μ := by
  refine (aestronglyMeasurable_iff_part L).2 fun m => ?_
  by_cases hm : m = n
  · subst hm; rwa [part_single]
  · rw [part_single_of_ne L ω hm]; exact .zero μ

theorem memLp_single {ω : Form I M F n} {p : ℝ≥0∞} (h : MemLpForm I ω p μ) : MemLp (single L ω) p μ := by
  refine (memLp_norm_iff (aestronglyMeasurable_single L h.aestronglyMeasurable)).1 ?_
  simp only [norm_single]
  exact h.memLp_formNorm

theorem memLpForm_part {u : M → MixedFibre (finrank ℝ E) F} {p : ℝ≥0∞} (h : MemLp u p μ) (n : ℕ) :
    MemLpForm I (part L u n) p μ := by
  have h1 := (aestronglyMeasurable_iff_part L).1 h.aestronglyMeasurable n
  refine ⟨h1, h.norm.mono (h1.formNorm ℝ) (Eventually.of_forall fun x => ?_)⟩
  rw [Real.norm_of_nonneg (formNorm_nonneg _), norm_norm]
  exact formNorm_part_le L u n x

theorem eLpNorm_single {ω : Form I M F n} (h : AEStronglyMeasurableForm I ω μ) (p : ℝ≥0∞) :
    eLpNorm (single L ω) p μ = eLpNorm (fun x => formNorm (ω x)) p μ := by
  rw [← eLpNorm_norm _ (aestronglyMeasurable_single L h)]
  simp only [norm_single]

theorem eLpNorm_part_le {u : M → MixedFibre (finrank ℝ E) F} (h : AEStronglyMeasurable u μ) (p : ℝ≥0∞)
    (n : ℕ) : eLpNorm (fun x => formNorm (part L u n x)) p μ ≤ eLpNorm u p μ := by
  refine eLpNorm_mono_ae (((aestronglyMeasurable_iff_part L).1 h n).formNorm ℝ)
    (Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (formNorm_nonneg _)]
  exact formNorm_part_le L u n x

end measurable

/-! ### The weak differential in all degrees, and the product `dχ ∧ u` -/

/-- **The weak differential in all degrees**: the part of degree `n + 1` of `θ` is the weak differential of
the part of degree `n` of `u`, and the part of degree 0 of `θ` is zero almost everywhere on `U`. -/
structure MixedWeakExtDeriv (L : MeasurableFrame I M) (U : Set M)
    (u θ : M → MixedFibre (finrank ℝ E) F) : Prop where
  isOpen : IsOpen U
  deriv : ∀ n, MHasWeakExtDeriv I U (part L u n) (part L θ (n + 1))
  zero_part : ∀ᵐ x ∂riemannianVolume I M, x ∈ U → part L θ 0 x = 0

/-- The product `dχ ∧ v` at the point `x`. -/
noncomputable def mixedWedge (𝕜 : Type*) [RCLike 𝕜] [InnerProductSpace 𝕜 F] [IsScalarTower ℝ 𝕜 F]
    (L : MeasurableFrame I M) (χ : M → ℝ) (x : M) :
    MixedFibre (finrank ℝ E) F →ₗ[𝕜] MixedFibre (finrank ℝ E) F :=
  wedgeFibre 𝕜 ((mvfderiv I χ x : TangentSpace I x →L[ℝ] ℝ) ∘L
    ((L.iso x).toContinuousLinearEquiv : EuclideanSpace ℝ (Fin (finrank ℝ E)) →L[ℝ] TangentSpace I x))

section wedge

variable (𝕜 : Type*) [RCLike 𝕜] [InnerProductSpace 𝕜 F] [IsScalarTower ℝ 𝕜 F] (L : MeasurableFrame I M)

omit [MeasurableSpace E] [BorelSpace E] [BorelSpace M] [IsManifold I ∞ M] [BoundarylessManifold I M]
  [SecondCountableTopology M] [T2Space M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]

theorem part_mixedWedge_zero (χ : M → ℝ) (u : M → MixedFibre (finrank ℝ E) F) :
    part L (fun x => mixedWedge 𝕜 L χ x (u x)) 0 = 0 := by
  rw [part_of_lt L _ (Nat.succ_pos _)]
  rfl

theorem part_mixedWedge_succ (χ : M → ℝ) (u : M → MixedFibre (finrank ℝ E) F) (n : ℕ) :
    part L (fun x => mixedWedge 𝕜 L χ x (u x)) (n + 1) =
      fun x => oneWedge (mvfderiv I χ x) (part L u n x) := by
  by_cases h : n + 1 < finrank ℝ E + 1
  swap
  · rw [part_of_not_lt L _ h]
    exact (form_eq_zero (by omega) _).symm
  refine L.inFrame_injective (funext fun x => ?_)
  rw [inFrame_part L _ h]
  have h1 := ContinuousAlternatingMap.oneWedge_compContinuousLinearMap (mvfderiv I χ x) (part L u n x)
    ((L.iso x).toContinuousLinearEquiv :
      EuclideanSpace ℝ (Fin (finrank ℝ E)) →L[ℝ] TangentSpace I x)
  refine Eq.trans ?_ h1.symm
  refine congrArg (oneWedge _) ?_
  exact (inFrame_part L u (Nat.lt_of_succ_lt h) x).symm

theorem norm_mixedWedge_le (χ : M → ℝ) (x : M) (v : MixedFibre (finrank ℝ E) F) :
    ‖mixedWedge 𝕜 L χ x v‖ ≤ ‖mvfderiv I χ x‖ * ‖v‖ := by
  refine (norm_wedgeFibre_le 𝕜 _ v).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun w => ?_
  exact ((mvfderiv I χ x).le_opNorm (L.iso x w)).trans_eq (by rw [(L.iso x).norm_map])

theorem mixedWedge_eq_zero {χ : M → ℝ} {x : M} (h : mvfderiv I χ x = 0) :
    mixedWedge (F := F) 𝕜 L χ x = 0 := by
  refine LinearMap.ext fun v => norm_le_zero_iff.1 ((norm_mixedWedge_le 𝕜 L χ x v).trans_eq ?_)
  rw [h, norm_zero, zero_mul]

theorem aestronglyMeasurable_mixedWedge [IsManifold I ∞ M] [BoundarylessManifold I M] [BorelSpace M]
    [SecondCountableTopology M] [T2Space M]
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)] {μ : Measure M} (χ : M → ℝ)
    {u : M → MixedFibre (finrank ℝ E) F} (hu : AEStronglyMeasurable u μ) :
    AEStronglyMeasurable (fun x => mixedWedge 𝕜 L χ x (u x)) μ := by
  refine (aestronglyMeasurable_iff_part L).2 fun n => ?_
  rcases n with _ | n
  · rw [part_mixedWedge_zero]; exact .zero μ
  · rw [part_mixedWedge_succ]
    exact ((aestronglyMeasurable_iff_part L).1 hu n).oneWedge_mvfderiv χ

end wedge

/-! ### The rules -/

/-- A property of points that holds almost everywhere near every point of `U` holds almost everywhere
on `U`. -/
theorem ae_of_locally {X : Type*} [TopologicalSpace X] [SecondCountableTopology X] [MeasurableSpace X]
    {μ : Measure X} {P : X → Prop} {U : Set X}
    (h : ∀ x ∈ U, ∃ V, IsOpen V ∧ x ∈ V ∧ ∀ᵐ y ∂μ, y ∈ V → P y) : ∀ᵐ x ∂μ, x ∈ U → P x := by
  rw [ae_iff]
  refine measure_null_of_locally_null _ fun x hx => ?_
  simp only [Classical.not_imp, mem_ofPred_eq] at hx
  obtain ⟨V, hV, hxV, h1⟩ := h x hx.1
  refine ⟨V ∩ {y | ¬(y ∈ U → P y)}, inter_mem (mem_nhdsWithin_of_mem_nhds (hV.mem_nhds hxV))
    self_mem_nhdsWithin, measure_mono_null (fun y hy => ?_) (ae_iff.1 h1)⟩
  exact fun h2 => hy.2 fun _ => h2 hy.1

namespace MixedWeakExtDeriv

variable {L : MeasurableFrame I M} {U V : Set M} {u u' θ θ' : M → MixedFibre (finrank ℝ E) F}

theorem mono (h : MixedWeakExtDeriv L U u θ) (hV : IsOpen V) (hVU : V ⊆ U) :
    MixedWeakExtDeriv L V u θ :=
  ⟨hV, fun n => (h.deriv n).mono hVU hV, h.zero_part.mono fun _ hx hxV => hx (hVU hxV)⟩

theorem congr (h : MixedWeakExtDeriv L U u θ)
    (h1 : ∀ᵐ x ∂riemannianVolume I M, x ∈ U → u x = u' x)
    (h2 : ∀ᵐ x ∂riemannianVolume I M, x ∈ U → θ x = θ' x) : MixedWeakExtDeriv L U u' θ' := by
  refine ⟨h.isOpen, fun n => (h.deriv n).congr_ae
    (isLocallyHaarOn_riemannianVolume (I := I) (M := M)) (subset_univ U)
    (h1.mono fun x hx hxU => part_congr L (hx hxU)) (h2.mono fun x hx hxU => part_congr L (hx hxU)), ?_⟩
  filter_upwards [h2, h.zero_part] with x hx hx' hxU
  rw [← part_congr L (hx hxU), hx' hxU]

theorem glue [CompleteSpace F] (hU : IsOpen U) (h : ∀ x ∈ U, ∃ V, IsOpen V ∧ x ∈ V ∧ MixedWeakExtDeriv L V u θ) :
    MixedWeakExtDeriv L U u θ :=
  ⟨hU, fun n => .of_locally hU fun x hx => let ⟨V, _, hxV, h1⟩ := h x hx; ⟨V, hxV, h1.deriv n⟩,
    ae_of_locally fun x hx => let ⟨V, hV, hxV, h1⟩ := h x hx; ⟨V, hV, hxV, h1.zero_part⟩⟩

theorem zero (hU : IsOpen U) :
    MixedWeakExtDeriv L U (0 : M → MixedFibre (finrank ℝ E) F) 0 :=
  ⟨hU, fun n => by rw [part_zero, part_zero]; exact .zero hU,
    Eventually.of_forall fun x _ => congrFun (part_zero L) x⟩

theorem add (h : MixedWeakExtDeriv L U u θ) (h' : MixedWeakExtDeriv L U u' θ') :
    MixedWeakExtDeriv L U (u + u') (θ + θ') := by
  refine ⟨h.isOpen, fun n => by rw [part_add, part_add]; exact (h.deriv n).add (h'.deriv n), ?_⟩
  filter_upwards [h.zero_part, h'.zero_part] with x hx hx' hxU
  rw [part_add, Pi.add_apply, hx hxU, hx' hxU, add_zero]

variable {𝕜 : Type*} [RCLike 𝕜] [InnerProductSpace 𝕜 F] [IsScalarTower ℝ 𝕜 F]

theorem smul (c : 𝕜) (h : MixedWeakExtDeriv L U u θ) : MixedWeakExtDeriv L U (c • u) (c • θ) := by
  have h1 : ∀ (v : M → MixedFibre (finrank ℝ E) F) n, part L (c • v) n = fun x => c • part L v n x :=
    fun v n => part_smul L (fun _ => c) v
  refine ⟨h.isOpen, fun n => by rw [h1, h1]; exact (h.deriv n).const_smul c, ?_⟩
  filter_upwards [h.zero_part] with x hx hxU
  rw [h1]
  exact (congrArg (c • ·) (hx hxU)).trans (smul_zero c)

variable [CompleteSpace F]

theorem dd (h : MixedWeakExtDeriv L U u θ) : MixedWeakExtDeriv L U θ 0 := by
  refine ⟨h.isOpen, fun n => ?_, Eventually.of_forall fun x _ => congrFun (part_zero L) x⟩
  rw [part_zero]
  rcases n with _ | n
  · refine (MHasWeakExtDeriv.zero h.isOpen).congr_ae
      (isLocallyHaarOn_riemannianVolume (I := I) (M := M)) (subset_univ U)
      (h.zero_part.mono fun x hx hxU => (hx hxU).symm) (Eventually.of_forall fun x _ => rfl)
  · exact (h.deriv n).weak_dd

theorem leibniz {χ : M → ℝ} (hχ : MLocallyLipschitzOn I univ χ) (h : MixedWeakExtDeriv L U u θ) :
    MixedWeakExtDeriv L U (fun x => (χ x : 𝕜) • u x)
      (fun x => mixedWedge 𝕜 L χ x (u x) + (χ x : 𝕜) • θ x) := by
  have h1 : ∀ (v : M → MixedFibre (finrank ℝ E) F) n,
      part L (fun x => (χ x : 𝕜) • v x) n = fun x => χ x • part L v n x := fun v n => by
    rw [part_smul L (fun x => (χ x : 𝕜)) v]
    exact funext fun x => RCLike.real_smul_eq_coe_smul (K := 𝕜) _ _ |>.symm
  have h2 : ∀ n, part L (fun x => mixedWedge 𝕜 L χ x (u x) + (χ x : 𝕜) • θ x) n =
      fun x => part L (fun x => mixedWedge 𝕜 L χ x (u x)) n x + χ x • part L θ n x := fun n => by
    refine (part_add L (fun x => mixedWedge 𝕜 L χ x (u x)) fun x => (χ x : 𝕜) • θ x).trans ?_
    rw [h1]; rfl
  refine ⟨h.isOpen, fun n => ?_, ?_⟩
  · rw [h1, h2, part_mixedWedge_succ]
    exact (h.deriv n).lipschitz_smul (hχ.mono (subset_univ U))
  · filter_upwards [h.zero_part] with x hx hxU
    rw [h2, part_mixedWedge_zero]
    exact (zero_add _).trans ((congrArg (χ x • ·) (hx hxU)).trans (smul_zero _))

end MixedWeakExtDeriv

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)] in
theorem mvfderiv_const_sub (c : ℝ) (χ : M → ℝ) (x : M) :
    mvfderiv I (fun y => c - χ y) x = -mvfderiv I χ x := by
  have hx := mem_interiorChartAt_source (I := I) x
  have he := isSmoothChart_interiorChartAt (I := I) x
  rw [mvfderiv_eq_fderiv_comp he χ hx, mvfderiv_eq_fderiv_comp he (fun y => c - χ y) hx]
  have h1 : fderiv ℝ ((fun y => c - χ y) ∘ (interiorChartAt I x).symm) (interiorChartAt I x x) =
      -fderiv ℝ (χ ∘ (interiorChartAt I x).symm) (interiorChartAt I x x) :=
    fderiv_const_sub (f := χ ∘ (interiorChartAt I x).symm) c
  rw [h1]
  exact ContinuousLinearMap.neg_comp _ _

/-! ### Forms of one degree -/

section single

variable (L : MeasurableFrame I M) {U : Set M}

omit [MeasurableSpace E] [BorelSpace E] [BorelSpace M] [IsManifold I ∞ M] [BoundarylessManifold I M]
  [SecondCountableTopology M] [T2Space M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)] in
theorem single_sub (ω η : Form I M F n) : single L (ω - η) = single L ω - single L η := by
  refine funext fun x => ext_part L fun m => ?_
  rw [part_sub]
  by_cases h : m = n
  · subst h; rw [part_single, part_single, part_single]
  · rw [part_single_of_ne L _ h, part_single_of_ne L _ h, part_single_of_ne L _ h, sub_zero]

/-- The weak differential of a form of degree `n`. -/
theorem MixedWeakExtDeriv.of_single {e : Form I M F n} {θ : Form I M F (n + 1)}
    (h : MHasWeakExtDeriv I U e θ) : MixedWeakExtDeriv L U (single L e) (single L θ) := by
  refine ⟨h.isOpen, fun m => ?_, Eventually.of_forall fun x _ => ?_⟩
  · by_cases hm : m = n
    · subst hm; rwa [part_single, part_single]
    · rw [part_single_of_ne L e hm, part_single_of_ne L θ (by omega)]
      exact .zero h.isOpen
  · rw [part_single_of_ne L θ (Nat.succ_ne_zero n).symm]; rfl

/-- A primitive of a form of degree `n + 1` can be replaced by its part of degree `n`. -/
theorem MixedWeakExtDeriv.part_of_single {e : M → MixedFibre (finrank ℝ E) F} {θ : Form I M F (n + 1)}
    (h : MixedWeakExtDeriv L U e (single L θ)) : MHasWeakExtDeriv I U (part L e n) θ := by
  have h1 := h.deriv n
  rwa [part_single] at h1

variable [CompleteSpace F]

theorem aestronglyMeasurableForm_of_mhasWeakExtDeriv {e : Form I M F n} {θ : Form I M F (n + 1)}
    (h : MHasWeakExtDeriv I U e θ) :
    AEStronglyMeasurableForm I e ((riemannianVolume I M).restrict U) ∧
      AEStronglyMeasurableForm I θ ((riemannianVolume I M).restrict U) := by
  have hμ := isLocallyHaarOn_riemannianVolume (I := I) (M := M)
  exact ⟨aestronglyMeasurableForm_of_locMemLp h.isOpen (h.locMemLpFormOn_one hμ (subset_univ U)),
    aestronglyMeasurableForm_of_locMemLp h.isOpen (h.weak_dd.locMemLpFormOn_one hμ (subset_univ U))⟩

/-- Both functions of a pair with `du = θ` on `U` are measurable on `U`. -/
theorem MixedWeakExtDeriv.aestronglyMeasurable {u θ : M → MixedFibre (finrank ℝ E) F}
    (h : MixedWeakExtDeriv L U u θ) : AEStronglyMeasurable u ((riemannianVolume I M).restrict U) ∧
      AEStronglyMeasurable θ ((riemannianVolume I M).restrict U) :=
  ⟨(aestronglyMeasurable_iff_part L).2 fun n =>
    (aestronglyMeasurableForm_of_mhasWeakExtDeriv (h.deriv n)).1, (aestronglyMeasurable_iff_part L).2
      fun n => (aestronglyMeasurableForm_of_mhasWeakExtDeriv (h.dd.deriv n)).1⟩

/-- A primitive with a bound, in the calculus of forms of all degrees. -/
theorem HasPrimitive.exists_mixed {U : Set M} (hU : IsOpen U)
    {B : ℝ≥0∞} {θ : Form I M F n} (h : HasPrimitive U B θ) :
    ∃ z, MixedWeakExtDeriv L U z (single L θ) ∧ LeanCore.N2 (riemannianVolume I M) U z ≤ B := by
  rcases n with _ | n
  · refine ⟨0, (MixedWeakExtDeriv.zero hU).congr (Eventually.of_forall fun _ _ => rfl) ?_, ?_⟩
    · refine Eventually.mono h fun x hx hxU => ?_
      refine ext_part L fun m => ?_
      by_cases hm : m = 0
      · subst hm; rw [part_single, part_zero, hx hxU]; rfl
      · rw [part_single_of_ne L θ hm, part_zero]
    · rw [LeanCore.N2_zero]; exact zero_le
  · obtain ⟨e, he, heB⟩ := h
    refine ⟨single L e, .of_single L he, ?_⟩
    rw [LeanCore.N2, eLpNorm_single L (aestronglyMeasurableForm_of_mhasWeakExtDeriv he).1]
    exact heB

end single

/-! ### Forms with a weak codifferential -/

section coclosed

variable (𝕜 : Type*) [RCLike 𝕜] [InnerProductSpace 𝕜 F] [IsScalarTower ℝ 𝕜 F] (L : MeasurableFrame I M)

omit [MeasurableSpace E] [BorelSpace E] [BorelSpace M] [IsManifold I ∞ M] [BoundarylessManifold I M]
  [SecondCountableTopology M] [T2Space M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)] in
theorem inner_single (ω : Form I M F n) (u : M → MixedFibre (finrank ℝ E) F) (x : M) :
    inner 𝕜 (single L ω x) (u x) = formInner 𝕜 (ω x) (part L u n x) := by
  by_cases h : n < finrank ℝ E + 1
  · rw [single, dite_eq_left h, PiLp.inner_apply, Finset.sum_eq_single ⟨n, h⟩, PiLp.single_eq_same,
      ← L.inner_inFrame 𝕜, inFrame_part L u h]
    · intro k _ hk
      rw [PiLp.single_eq_of_ne _ hk, inner_zero_left]
    · simp
  · rw [single, dite_eq_right h, form_eq_zero (by omega) ω]
    exact (inner_zero_left _).trans (formInner_zero_left _).symm

/-- `∫ ⟨dβ, ω⟩ = ∫ ⟨β, ζ⟩` for the inner product over `𝕜`, for a form `β` in `L²` which vanishes outside a
compact set and has its differential in `L²`. -/
theorem integral_formInner_eq_of_mhasWeakCodiff [CompleteSpace F] {ω β : Form I M F (n + 1)}
    {ζ α : Form I M F n} (h : MHasWeakCodiff I univ (riemannianVolume I M) ω ζ)
    (hω : LocMemLpFormOn I ω 2 (riemannianVolume I M) univ)
    (hζ : LocMemLpFormOn I ζ 2 (riemannianVolume I M) univ) (hαβ : MHasWeakExtDeriv I univ α β)
    (hα : MemLpForm I α 2 (riemannianVolume I M)) (hβ : MemLpForm I β 2 (riemannianVolume I M))
    {K : Set M} (hK : IsCompact K) (h0 : ∀ᵐ x ∂riemannianVolume I M, x ∉ K → α x = 0) :
    ∫ x, formInner 𝕜 (β x) (ω x) ∂riemannianVolume I M =
      ∫ x, formInner 𝕜 (α x) (ζ x) ∂riemannianVolume I M := by
  have hμ := isLocallyHaarOn_riemannianVolume (I := I) (M := M)
  have h0' : ∀ᵐ x ∂riemannianVolume I M, x ∉ K → β x = 0 :=
    hαβ.ae_eq_zero_of_notMem hμ hK.isClosed h0
  have i1 := hω.integrable_formInner 𝕜 hβ hK (subset_univ K) h0'
  have i2 := hζ.integrable_formInner 𝕜 hα hK (subset_univ K) h0
  have key : ∀ c : 𝕜, RCLike.re (starRingEnd 𝕜 c * ∫ x, formInner 𝕜 (β x) (ω x) ∂riemannianVolume I M) =
      RCLike.re (starRingEnd 𝕜 c * ∫ x, formInner 𝕜 (α x) (ζ x) ∂riemannianVolume I M) := by
    intro c
    have h1 := h.integral_eq_of_memLpForm hμ hω hζ (hαβ.const_smul c) (hα.const_smul c)
      (hβ.const_smul c) hK (subset_univ K) (h0.mono fun x hx hxK => by rw [hx hxK, smul_zero])
    simp only [formInner_real_eq_re (𝕜 := 𝕜), formInner_smul_left] at h1
    rwa [integral_re (i1.const_mul _), integral_re (i2.const_mul _), integral_const_mul,
      integral_const_mul] at h1
  have h2 := key ((∫ x, formInner 𝕜 (β x) (ω x) ∂riemannianVolume I M) -
    ∫ x, formInner 𝕜 (α x) (ζ x) ∂riemannianVolume I M)
  rw [← sub_eq_zero, ← map_sub, ← mul_sub, RCLike.conj_mul, ← RCLike.ofReal_pow,
    RCLike.ofReal_re] at h2
  exact sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h2))

end coclosed

/-- **The rules of the calculus of forms**, for the forms of all degrees on `M` in the frame `L`. -/
noncomputable def mixedCalculus (𝕜 : Type*) [RCLike 𝕜] [InnerProductSpace 𝕜 F] [IsScalarTower ℝ 𝕜 F]
    [CompleteSpace F] (L : MeasurableFrame I M) :
    LeanCore.FormCalculus 𝕜 (riemannianVolume I M) (MixedFibre (finrank ℝ E) F) where
  IsD := MixedWeakExtDeriv L
  lip := {χ | MLocallyLipschitzOn I univ χ}
  wdg := mixedWedge 𝕜 L
  slope χ x := ‖mvfderiv I χ x‖
  mono h hV hVU := h.mono hV hVU
  congr h h1 h2 := h.congr h1 h2
  glue := MixedWeakExtDeriv.glue
  zero := MixedWeakExtDeriv.zero
  add := MixedWeakExtDeriv.add
  smul := MixedWeakExtDeriv.smul
  dd := MixedWeakExtDeriv.dd
  leibniz := MixedWeakExtDeriv.leibniz
  wdg_le _ x v := norm_mixedWedge_le 𝕜 L _ x v
  wdg_extr _ x h := mixedWedge_eq_zero 𝕜 L h.mvfderiv_eq_zero
  wdg_meas _ _ _ hf := aestronglyMeasurable_mixedWedge 𝕜 L _ hf
  lip_cont h := continuousOn_univ.1 h.continuousOn
  lip_compl h := (MLocallyLipschitzOn.const 1).sub h
  slope_compl {χ} _ x := by rw [mvfderiv_const_sub, norm_neg]

end LeanBridge
