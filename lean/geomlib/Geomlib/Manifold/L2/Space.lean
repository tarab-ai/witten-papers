/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Manifold.Riemannian.Measurable
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.MeasureTheory.Function.L2Space

/-!
# The spaces `L^p` of differential forms

`M` is a manifold without boundary with a continuous Riemannian metric, and `μ` a Borel measure on
`M`. `LpForm I F n p μ` is the space of measurable forms of degree `n` with values in the inner
product space `F` whose pointwise norm is in `L^p(μ)`, where forms that are equal almost everywhere
are identified. For `p = 2` it is an inner product space, and it is complete if `F` is.

## Main definitions

* `MemLpForm I ω p μ`: the form `ω` is measurable and `x ↦ formNorm (ω x)` is in `L^p(μ)`.
* `LpForm I F n p μ`, with `MemLpForm.toLp`, the class of a form, and the coercion to a form, which
  chooses a representative.

## Main statements

* `LpForm.norm_toLp`, `LpForm.inner_toLp`: the norm and the inner product, by representatives.
* `MemLpForm.toLp_eq_toLp_iff`, `LpForm.coeFn_toLp`, `LpForm.coeFn_add`, `LpForm.coeFn_smul`: the
  calculus with representatives.
* `LpForm.frameIsometry L`: a measurable orthonormal frame identifies `LpForm I F n p μ` with
  Mathlib's space `Lp` of functions with values in a fixed space. So `LpForm` is complete.
-/

open Set Filter MeasureTheory Module Bundle
open scoped Manifold Topology ENNReal

local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [MeasurableSpace M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {n : ℕ} {p : ℝ≥0∞} {μ ν : Measure M}
  {ω η : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F}

variable (I) in
/-- **The form `ω` is in `L^p(μ)`**: it is almost everywhere strongly measurable, and its pointwise
norm is in `L^p(μ)`. -/
structure MemLpForm (ω : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F) (p : ℝ≥0∞) (μ : Measure M) :
    Prop where
  aestronglyMeasurable : AEStronglyMeasurableForm I ω μ
  memLp_formNorm : MemLp (fun x => formNorm (ω x)) p μ

variable [BorelSpace M] [IsManifold I ∞ M] [BoundarylessManifold I M] [SecondCountableTopology M]

/-- **A form is in `L^p` if and only if it is in a measurable frame.** -/
theorem memLpForm_iff_inFrame (L : MeasurableFrame I M) :
    MemLpForm I ω p μ ↔ MemLp (L.inFrame ω) p μ := by
  have h1 : (fun x => formNorm (ω x)) = fun x => ‖L.inFrame ω x‖ :=
    funext fun x => (L.norm_inFrame ℝ ω x).symm
  constructor
  · intro h
    refine (memLp_norm_iff ((aestronglyMeasurableForm_iff_inFrame L).1 h.aestronglyMeasurable)).1 ?_
    rw [← h1]
    exact h.memLp_formNorm
  · intro h
    refine ⟨(aestronglyMeasurableForm_iff_inFrame L).2 h.aestronglyMeasurable, ?_⟩
    rw [h1]
    exact h.norm

/-- The `L^p` norm of a form is the one of the function in the frame. -/
theorem MeasurableFrame.eLpNorm_inFrame (L : MeasurableFrame I M)
    (h : AEStronglyMeasurableForm I ω μ) :
    eLpNorm (L.inFrame ω) p μ = eLpNorm (fun x => formNorm (ω x)) p μ := by
  rw [← eLpNorm_norm _ ((aestronglyMeasurableForm_iff_inFrame L).1 h)]
  simp only [L.norm_inFrame ℝ]

namespace MemLpForm

omit [IsManifold I ∞ M] [BoundarylessManifold I M] [SecondCountableTopology M] in
theorem congr_ae (h : MemLpForm I ω p μ) (h' : ∀ᵐ x ∂μ, ω x = η x) : MemLpForm I η p μ :=
  ⟨h.aestronglyMeasurable.congr_ae h',
    h.memLp_formNorm.ae_eq (h'.mono fun _ hx => congrArg formNorm hx)⟩

omit [BorelSpace M] [IsManifold I ∞ M] [BoundarylessManifold I M] [SecondCountableTopology M] in
theorem add_measure (h : MemLpForm I ω p μ) (h' : MemLpForm I ω p ν) :
    MemLpForm I ω p (μ + ν) :=
  ⟨fun e he => by
    rw [Measure.restrict_add]
    exact (h.aestronglyMeasurable e he).add_measure (h'.aestronglyMeasurable e he),
    h.memLp_formNorm.add_measure h'.memLp_formNorm⟩

omit [BorelSpace M] [IsManifold I ∞ M] [BoundarylessManifold I M] [SecondCountableTopology M] in
theorem mono_measure (h : MemLpForm I ω p μ) (hν : ν ≤ μ) : MemLpForm I ω p ν :=
  ⟨h.aestronglyMeasurable.mono_measure hν, h.memLp_formNorm.mono_measure hν⟩

omit [BorelSpace M] [IsManifold I ∞ M] [BoundarylessManifold I M] [SecondCountableTopology M] in
theorem restrict (h : MemLpForm I ω p μ) (s : Set M) : MemLpForm I ω p (μ.restrict s) :=
  h.mono_measure Measure.restrict_le_self

omit [BorelSpace M] [IsManifold I ∞ M] [BoundarylessManifold I M] [SecondCountableTopology M] in
theorem zero : MemLpForm I (fun x => (0 : TangentSpace I x [⋀^Fin n]→L[ℝ] F)) p μ :=
  ⟨.zero μ, by simp [formNorm_zero]⟩

omit [BorelSpace M] [IsManifold I ∞ M] [BoundarylessManifold I M] [SecondCountableTopology M] in
theorem neg (h : MemLpForm I ω p μ) : MemLpForm I (fun x => -ω x) p μ :=
  ⟨h.aestronglyMeasurable.neg, by simpa only [formNorm_neg] using h.memLp_formNorm⟩

variable [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]

theorem add (h : MemLpForm I ω p μ) (h' : MemLpForm I η p μ) :
    MemLpForm I (fun x => ω x + η x) p μ := by
  obtain ⟨L⟩ := nonempty_measurableFrame (I := I) (M := M)
  rw [memLpForm_iff_inFrame L] at h h' ⊢
  exact h.add h'

theorem sub (h : MemLpForm I ω p μ) (h' : MemLpForm I η p μ) :
    MemLpForm I (fun x => ω x - η x) p μ := by
  obtain ⟨L⟩ := nonempty_measurableFrame (I := I) (M := M)
  rw [memLpForm_iff_inFrame L] at h h' ⊢
  exact h.sub h'

omit [BorelSpace M] [IsManifold I ∞ M] [BoundarylessManifold I M] [SecondCountableTopology M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)] in
theorem const_smul {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 F] [SMulCommClass ℝ 𝕜 F]
    (h : MemLpForm I ω p μ) (c : 𝕜) : MemLpForm I (fun x => c • ω x) p μ := by
  refine ⟨h.aestronglyMeasurable.const_smul c, ?_⟩
  simp only [formNorm_smul]
  exact h.memLp_formNorm.const_mul ‖c‖

/-- A measurable form is in `L^p` if its norm is bounded by a multiple of the norm of a form
in `L^p`. The two forms may have different degrees. -/
theorem of_le_mul {F' : Type*} [NormedAddCommGroup F'] [InnerProductSpace ℝ F'] {m : ℕ}
    {ζ : ∀ x : M, TangentSpace I x [⋀^Fin m]→L[ℝ] F'} (h : MemLpForm I ω p μ)
    (hζ : AEStronglyMeasurableForm I ζ μ) {C : ℝ}
    (hle : ∀ᵐ x ∂μ, formNorm (ζ x) ≤ C * formNorm (ω x)) : MemLpForm I ζ p μ :=
  ⟨hζ, h.memLp_formNorm.of_le_mul (hζ.formNorm ℝ) (hle.mono fun x hx => by
    simpa [Real.norm_of_nonneg (formNorm_nonneg _)] using hx)⟩

/-- The product with a bounded measurable function. -/
theorem bdd_smul {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 F] [SMulCommClass ℝ 𝕜 F]
    (h : MemLpForm I ω p μ) {χ : M → 𝕜} (hχ : AEStronglyMeasurable χ μ) {C : ℝ}
    (hC : ∀ᵐ x ∂μ, ‖χ x‖ ≤ C) : MemLpForm I (fun x => χ x • ω x) p μ :=
  h.of_le_mul (h.aestronglyMeasurable.smul hχ) (hC.mono fun _ hx => by
    rw [formNorm_smul]
    exact mul_le_mul_of_nonneg_right hx (formNorm_nonneg _))

/-- The form cut off outside a measurable set. -/
theorem indicator_smul (h : MemLpForm I ω p μ) {B : Set M} (hB : MeasurableSet B) :
    MemLpForm I (fun x => B.indicator (fun _ => (1 : ℝ)) x • ω x) p μ :=
  h.bdd_smul (stronglyMeasurable_const.indicator hB).aestronglyMeasurable
    (Eventually.of_forall fun x => by
      by_cases hx : x ∈ B <;> simp [hx] : ∀ᵐ x ∂μ, ‖B.indicator (fun _ => (1 : ℝ)) x‖ ≤ 1)

/-- **The product `dχ ∧ ω`** with the derivative of a real function, if this is bounded. -/
theorem oneWedge_mvfderiv (h : MemLpForm I ω p μ) {χ : M → ℝ} {C : ℝ}
    (hC : ∀ᵐ x ∂μ, ‖mvfderiv I χ x‖ ≤ C) :
    MemLpForm I (fun x => ContinuousAlternatingMap.oneWedge (mvfderiv I χ x) (ω x)) p μ :=
  h.of_le_mul (h.aestronglyMeasurable.oneWedge_mvfderiv χ) (hC.mono fun _ hx =>
    (formNorm_oneWedge_le ℝ _ _).trans (mul_le_mul_of_nonneg_right hx (formNorm_nonneg _)))

/-- The contraction with the gradient of a real function, if its derivative is bounded. -/
theorem curryLeft_mvfderiv {ω : ∀ x : M, TangentSpace I x [⋀^Fin (n + 1)]→L[ℝ] F}
    (h : MemLpForm I ω p μ) {χ : M → ℝ} {C : ℝ} (hC : ∀ᵐ x ∂μ, ‖mvfderiv I χ x‖ ≤ C) :
    MemLpForm I (fun x => (ω x).curryLeft (oneFormSharp (mvfderiv I χ x))) p μ :=
  h.of_le_mul (h.aestronglyMeasurable.curryLeft_mvfderiv χ) (hC.mono fun x hx =>
    (formNorm_curryLeft_le ℝ _ (ω x)).trans
      (mul_le_mul_of_nonneg_right ((norm_oneFormSharp _).trans_le hx) (formNorm_nonneg _)))

/-- **The inequality of Hölder**: the pointwise inner product of a form in `L^p` and a form in `L^q`
with `1 / p + 1 / q = 1` is integrable. -/
theorem integrable_formInner {q : ℝ≥0∞} [ENNReal.HolderConjugate p q] (𝕜 : Type*) [RCLike 𝕜]
    [InnerProductSpace 𝕜 F] [IsScalarTower ℝ 𝕜 F] (h : MemLpForm I ω p μ) (h' : MemLpForm I η q μ) :
    Integrable (fun x => formInner 𝕜 (ω x) (η x)) μ :=
  (h.memLp_formNorm.integrable_mul h'.memLp_formNorm).mono'
    (h.aestronglyMeasurable.formInner 𝕜 h'.aestronglyMeasurable)
    (Eventually.of_forall fun x => norm_formInner_le (ω x) (η x))

end MemLpForm

/-! ### The space `L^p` before the identification of forms -/

variable (I F n p μ) in
/-- The forms in `L^p`, as functions. The space `LpForm` is the quotient of this space by the forms
that are zero almost everywhere. -/
def PreLpForm : Type _ :=
  {ω : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F // MemLpForm I ω p μ}

namespace PreLpForm

variable [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]

variable (I F n p μ) in
/-- The forms in `L^p` as a subgroup of all forms. -/
def addSubgroup : AddSubgroup (∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F) where
  carrier := {ω | MemLpForm I ω p μ}
  add_mem' h h' := h.add h'
  zero_mem' := .zero
  neg_mem' h := h.neg

noncomputable instance : AddCommGroup (PreLpForm I F n p μ) :=
  inferInstanceAs (AddCommGroup (addSubgroup I F n p μ))

/-- The form in a frame, as an element of Mathlib's `Lp`. -/
noncomputable def toFrame (L : MeasurableFrame I M) :
    PreLpForm I F n p μ →+ Lp (FormFibre (EuclideanSpace ℝ (Fin (finrank ℝ E))) F n) p μ where
  toFun u := ((memLpForm_iff_inFrame L).1 u.2).toLp _
  map_zero' := rfl
  map_add' _ _ := rfl

theorem norm_toFrame_eq (L : MeasurableFrame I M) (u : PreLpForm I F n p μ) :
    ‖toFrame L u‖ = (eLpNorm (fun x => formNorm (u.1 x)) p μ).toReal := by
  rw [← L.eLpNorm_inFrame u.2.1]
  exact Lp.norm_toLp _ ((memLpForm_iff_inFrame L).1 u.2)

variable [Fact (1 ≤ p)]

noncomputable instance : SeminormedAddCommGroup (PreLpForm I F n p μ) :=
  AddGroupSeminorm.toSeminormedAddCommGroup
    { toFun := fun u => (eLpNorm (fun x => formNorm (u.1 x)) p μ).toReal
      map_zero' := by
        obtain ⟨L⟩ := nonempty_measurableFrame (I := I) (M := M)
        rw [← norm_toFrame_eq L, map_zero, norm_zero]
      add_le' := fun u v => by
        obtain ⟨L⟩ := nonempty_measurableFrame (I := I) (M := M)
        rw [← norm_toFrame_eq L, ← norm_toFrame_eq L, ← norm_toFrame_eq L, map_add]
        exact norm_add_le _ _
      neg' := fun u => by
        obtain ⟨L⟩ := nonempty_measurableFrame (I := I) (M := M)
        rw [← norm_toFrame_eq L, ← norm_toFrame_eq L, map_neg, norm_neg] }

theorem norm_def (u : PreLpForm I F n p μ) :
    ‖u‖ = (eLpNorm (fun x => formNorm (u.1 x)) p μ).toReal := rfl

theorem norm_toFrame (L : MeasurableFrame I M) (u : PreLpForm I F n p μ) :
    ‖toFrame L u‖ = ‖u‖ := norm_toFrame_eq L u

section smul

variable {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 F] [SMulCommClass ℝ 𝕜 F]

variable (I F n p μ 𝕜) in
/-- The forms in `L^p` as a subspace. -/
def submodule : Submodule 𝕜 (∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F) :=
  { addSubgroup I F n p μ with smul_mem' := fun c _ h => h.const_smul c }

noncomputable instance : Module 𝕜 (PreLpForm I F n p μ) :=
  inferInstanceAs (Module 𝕜 (submodule I F n p μ 𝕜))

noncomputable instance : NormedSpace 𝕜 (PreLpForm I F n p μ) where
  norm_smul_le c u := by
    obtain ⟨L⟩ := nonempty_measurableFrame (I := I) (M := M)
    rw [← norm_toFrame L, ← norm_toFrame L]
    exact norm_smul_le c (toFrame L u)

end smul

section inner

variable {𝕜 : Type*} [RCLike 𝕜] [InnerProductSpace 𝕜 F] [IsScalarTower ℝ 𝕜 F]

/-- The inner product, by the functions in a frame. -/
theorem inner_toFrame (L : MeasurableFrame I M) (u v : PreLpForm I F n 2 μ) :
    inner 𝕜 (toFrame L u) (toFrame L v) = ∫ x, formInner 𝕜 (u.1 x) (v.1 x) ∂μ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [((memLpForm_iff_inFrame L).1 u.2).coeFn_toLp,
    ((memLpForm_iff_inFrame L).1 v.2).coeFn_toLp] with x hu hv
  rw [← L.inner_inFrame 𝕜]
  exact congrArg₂ (inner 𝕜) hu hv

noncomputable instance : InnerProductSpace 𝕜 (PreLpForm I F n 2 μ) where
  inner u v := ∫ x, formInner 𝕜 (u.1 x) (v.1 x) ∂μ
  norm_sq_eq_re_inner u := by
    obtain ⟨L⟩ := nonempty_measurableFrame (I := I) (M := M)
    rw [← inner_toFrame L, ← norm_toFrame L]
    exact norm_sq_eq_re_inner _
  conj_inner_symm u v := by
    obtain ⟨L⟩ := nonempty_measurableFrame (I := I) (M := M)
    rw [← inner_toFrame L, ← inner_toFrame L]
    exact inner_conj_symm _ _
  add_left u v w := by
    obtain ⟨L⟩ := nonempty_measurableFrame (I := I) (M := M)
    rw [← inner_toFrame L, ← inner_toFrame L, ← inner_toFrame L, map_add]
    exact inner_add_left _ _ _
  smul_left u v c := by
    obtain ⟨L⟩ := nonempty_measurableFrame (I := I) (M := M)
    rw [← inner_toFrame L, ← inner_toFrame L]
    exact inner_smul_left (toFrame L u) (toFrame L v) c

theorem inner_def (u v : PreLpForm I F n 2 μ) :
    inner 𝕜 u v = ∫ x, formInner 𝕜 (u.1 x) (v.1 x) ∂μ := rfl

end inner

end PreLpForm

/-! ### The space `L^p` of forms -/

variable [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)] [Fact (1 ≤ p)]

variable (I F n p μ) in
/-- **The space `L^p(μ)` of forms of degree `n` on `M`** with values in `F`: the forms in `L^p`,
where forms which are equal almost everywhere are identified. -/
def LpForm : Type _ := SeparationQuotient (PreLpForm I F n p μ)

namespace LpForm

noncomputable instance : NormedAddCommGroup (LpForm I F n p μ) :=
  inferInstanceAs (NormedAddCommGroup (SeparationQuotient (PreLpForm I F n p μ)))

noncomputable instance {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 F] [SMulCommClass ℝ 𝕜 F] :
    NormedSpace 𝕜 (LpForm I F n p μ) :=
  inferInstanceAs (NormedSpace 𝕜 (SeparationQuotient (PreLpForm I F n p μ)))

noncomputable instance {𝕜 : Type*} [RCLike 𝕜] [InnerProductSpace 𝕜 F] [IsScalarTower ℝ 𝕜 F] :
    InnerProductSpace 𝕜 (LpForm I F n 2 μ) :=
  inferInstanceAs (InnerProductSpace 𝕜 (SeparationQuotient (PreLpForm I F n 2 μ)))

/-- A representative of an element of `LpForm`. An element of `LpForm` is used as a form by this
representative. -/
noncomputable def rep (u : LpForm I F n p μ) : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F :=
  (show PreLpForm I F n p μ from Quotient.out u).1

noncomputable instance : CoeFun (LpForm I F n p μ)
    fun _ => ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F := ⟨rep⟩

theorem memLpForm (u : LpForm I F n p μ) : MemLpForm I u p μ :=
  (show PreLpForm I F n p μ from Quotient.out u).2

theorem aestronglyMeasurable (u : LpForm I F n p μ) : AEStronglyMeasurableForm I u μ :=
  u.memLpForm.aestronglyMeasurable

end LpForm

/-- The class of a form in `L^p`. -/
noncomputable def MemLpForm.toLp (h : MemLpForm I ω p μ) : LpForm I F n p μ :=
  SeparationQuotient.mk (⟨ω, h⟩ : PreLpForm I F n p μ)

/-- **Two forms have the same class if and only if they are equal almost everywhere.** -/
theorem MemLpForm.toLp_eq_toLp_iff (h : MemLpForm I ω p μ) (h' : MemLpForm I η p μ) :
    h.toLp = h'.toLp ↔ ∀ᵐ x ∂μ, ω x = η x := by
  let u : PreLpForm I F n p μ := ⟨ω, h⟩
  let v : PreLpForm I F n p μ := ⟨η, h'⟩
  have h1 : h.toLp = h'.toLp ↔ ‖u - v‖ = 0 := by
    rw [← dist_eq_norm, ← Metric.inseparable_iff]
    exact SeparationQuotient.mk_eq_mk
  have h2 := h.sub h'
  have h3 : ‖u - v‖ = (eLpNorm (fun x => formNorm (ω x - η x)) p μ).toReal := rfl
  have hp : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  rw [h1, h3, ENNReal.toReal_eq_zero_iff, or_iff_left h2.memLp_formNorm.eLpNorm_lt_top.ne,
    eLpNorm_eq_zero_iff hp]
  refine eventually_congr (Eventually.of_forall fun x => ?_)
  rw [Pi.zero_apply, formNorm_eq_zero_iff, sub_eq_zero]

namespace LpForm

/-- The class of the representative. -/
@[simp]
theorem toLp_coeFn (u : LpForm I F n p μ) : u.memLpForm.toLp = u := Quotient.out_eq u

/-- The representative of the class of a form is equal to the form almost everywhere. -/
theorem coeFn_toLp (h : MemLpForm I ω p μ) : ∀ᵐ x ∂μ, h.toLp x = ω x :=
  (h.toLp.memLpForm.toLp_eq_toLp_iff h).1 (toLp_coeFn _)

/-- Elements are equal if their representatives are equal almost everywhere. -/
theorem ext {u v : LpForm I F n p μ} (h : ∀ᵐ x ∂μ, u x = v x) : u = v := by
  rw [← toLp_coeFn u, ← toLp_coeFn v]
  exact (u.memLpForm.toLp_eq_toLp_iff v.memLpForm).2 h

theorem ext_iff {u v : LpForm I F n p μ} : u = v ↔ ∀ᵐ x ∂μ, u x = v x :=
  ⟨fun h => h ▸ Eventually.of_forall fun _ => rfl, ext⟩

theorem toLp_eq_iff (h : MemLpForm I ω p μ) {u : LpForm I F n p μ} :
    h.toLp = u ↔ ∀ᵐ x ∂μ, ω x = u x := by
  conv_lhs => rw [← toLp_coeFn u]
  exact h.toLp_eq_toLp_iff u.memLpForm

theorem toLp_add (h : MemLpForm I ω p μ) (h' : MemLpForm I η p μ) :
    (h.add h').toLp = h.toLp + h'.toLp := rfl

theorem toLp_sub (h : MemLpForm I ω p μ) (h' : MemLpForm I η p μ) :
    (h.sub h').toLp = h.toLp - h'.toLp := rfl

theorem toLp_neg (h : MemLpForm I ω p μ) : h.neg.toLp = -h.toLp := rfl

theorem toLp_zero : (MemLpForm.zero : MemLpForm I _ p μ).toLp = (0 : LpForm I F n p μ) := rfl

theorem toLp_const_smul {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 F] [SMulCommClass ℝ 𝕜 F]
    (h : MemLpForm I ω p μ) (c : 𝕜) : (h.const_smul c).toLp = c • h.toLp := rfl

theorem coeFn_add (u v : LpForm I F n p μ) : ∀ᵐ x ∂μ, (u + v) x = u x + v x := by
  have h := coeFn_toLp (u.memLpForm.add v.memLpForm)
  rwa [toLp_add u.memLpForm v.memLpForm, toLp_coeFn, toLp_coeFn] at h

theorem coeFn_sub (u v : LpForm I F n p μ) : ∀ᵐ x ∂μ, (u - v) x = u x - v x := by
  have h := coeFn_toLp (u.memLpForm.sub v.memLpForm)
  rwa [toLp_sub u.memLpForm v.memLpForm, toLp_coeFn, toLp_coeFn] at h

theorem coeFn_neg (u : LpForm I F n p μ) : ∀ᵐ x ∂μ, (-u) x = -u x := by
  have h := coeFn_toLp u.memLpForm.neg
  rwa [toLp_neg u.memLpForm, toLp_coeFn] at h

theorem coeFn_zero : ∀ᵐ x ∂μ, (0 : LpForm I F n p μ) x = 0 := coeFn_toLp MemLpForm.zero

theorem coeFn_sum {ι : Type*} (s : Finset ι) (u : ι → LpForm I F n p μ) :
    ∀ᵐ x ∂μ, (∑ i ∈ s, u i) x = ∑ i ∈ s, u i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using coeFn_zero
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    filter_upwards [coeFn_add (u i) (∑ j ∈ s, u j), ih] with x h1 h2
    rw [h1, h2, Finset.sum_insert hi]

theorem coeFn_smul {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 F] [SMulCommClass ℝ 𝕜 F] (c : 𝕜)
    (u : LpForm I F n p μ) : ∀ᵐ x ∂μ, (c • u) x = c • u x := by
  have h := coeFn_toLp (u.memLpForm.const_smul c)
  rwa [toLp_const_smul u.memLpForm, toLp_coeFn] at h

/-- **The norm of `LpForm`** is the `L^p` norm of the pointwise norm. -/
theorem norm_toLp (h : MemLpForm I ω p μ) :
    ‖h.toLp‖ = (eLpNorm (fun x => formNorm (ω x)) p μ).toReal := rfl

theorem norm_def (u : LpForm I F n p μ) :
    ‖u‖ = (eLpNorm (fun x => formNorm (u x)) p μ).toReal := by
  rw [← norm_toLp u.memLpForm, toLp_coeFn]

section inner

variable {𝕜 : Type*} [RCLike 𝕜] [InnerProductSpace 𝕜 F] [IsScalarTower ℝ 𝕜 F]

/-- **The inner product of `LpForm`** for `p = 2` is the integral of the pointwise inner product. -/
theorem inner_toLp (h : MemLpForm I ω 2 μ) (h' : MemLpForm I η 2 μ) :
    inner 𝕜 h.toLp h'.toLp = ∫ x, formInner 𝕜 (ω x) (η x) ∂μ := rfl

theorem inner_def (u v : LpForm I F n 2 μ) :
    inner 𝕜 u v = ∫ x, formInner 𝕜 (u x) (v x) ∂μ := by
  rw [← inner_toLp u.memLpForm v.memLpForm, toLp_coeFn, toLp_coeFn]

end inner

section frame

variable (𝕜 : Type*) [NormedField 𝕜] [NormedSpace 𝕜 F] [SMulCommClass ℝ 𝕜 F]

/-- **A measurable orthonormal frame identifies the space of forms with a space of functions**:
Mathlib's `Lp` for functions on `M` with values in the alternating maps of the Euclidean space. -/
noncomputable def frameIsometry (L : MeasurableFrame I M) :
    LpForm I F n p μ ≃ₗᵢ[𝕜]
      Lp (FormFibre (EuclideanSpace ℝ (Fin (finrank ℝ E))) F n) p μ where
  toFun u := ((memLpForm_iff_inFrame L).1 u.memLpForm).toLp _
  invFun f := MemLpForm.toLp (ω := L.ofFrame f) ((memLpForm_iff_inFrame L).2 (by
    rw [MeasurableFrame.inFrame_ofFrame]
    exact Lp.memLp f))
  map_add' u v := by
    rw [← MemLp.toLp_add, MemLp.toLp_eq_toLp_iff]
    filter_upwards [coeFn_add u v] with x hx
    rw [MeasurableFrame.inFrame, hx]
    rfl
  map_smul' c u := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul, MemLp.toLp_eq_toLp_iff]
    filter_upwards [coeFn_smul c u] with x hx
    rw [MeasurableFrame.inFrame, hx]
    rfl
  left_inv u := by
    rw [toLp_eq_iff]
    filter_upwards [((memLpForm_iff_inFrame L).1 u.memLpForm).coeFn_toLp] with x hx
    rw [MeasurableFrame.ofFrame, hx]
    exact congrFun (L.ofFrame_inFrame u) x
  right_inv f := by
    refine Lp.ext ?_
    refine (MemLp.coeFn_toLp _).trans ?_
    have h : MemLpForm I (L.ofFrame f) p μ := (memLpForm_iff_inFrame L).2 (by
      rw [MeasurableFrame.inFrame_ofFrame]
      exact Lp.memLp f)
    filter_upwards [coeFn_toLp h] with x hx
    rw [MeasurableFrame.inFrame, hx]
    exact congrFun (L.inFrame_ofFrame f) x
  norm_map' u := by
    refine (Lp.norm_toLp _ ((memLpForm_iff_inFrame L).1 u.memLpForm)).trans ?_
    rw [L.eLpNorm_inFrame u.aestronglyMeasurable, norm_def]

theorem coeFn_frameIsometry (L : MeasurableFrame I M) (u : LpForm I F n p μ) :
    frameIsometry 𝕜 L u =ᵐ[μ] L.inFrame u :=
  ((memLpForm_iff_inFrame L).1 u.memLpForm).coeFn_toLp

end frame

instance [CompleteSpace F] : CompleteSpace (LpForm I F n p μ) := by
  obtain ⟨L⟩ := nonempty_measurableFrame (I := I) (M := M)
  exact (completeSpace_congr (e := (frameIsometry ℝ L).toEquiv)
    (frameIsometry ℝ L).isometry.isUniformEmbedding).2 inferInstance

section restrict

variable (𝕜 : Type*) [RCLike 𝕜] [NormedSpace 𝕜 F] [SMulCommClass ℝ 𝕜 F]

/-- **The same form for a smaller measure**, for example the restriction of the measure to a set. -/
noncomputable def ofMeasureLE (h : ν ≤ μ) : LpForm I F n p μ →L[𝕜] LpForm I F n p ν :=
  LinearMap.mkContinuous
    { toFun := fun u => (u.memLpForm.mono_measure h).toLp
      map_add' := fun u v => by
        rw [← toLp_add, MemLpForm.toLp_eq_toLp_iff]
        exact Measure.absolutelyContinuous_of_le h (coeFn_add u v)
      map_smul' := fun c u => by
        rw [RingHom.id_apply, ← toLp_const_smul, MemLpForm.toLp_eq_toLp_iff]
        exact Measure.absolutelyContinuous_of_le h (coeFn_smul c u) }
    1 fun u => by
      rw [one_mul, norm_def u]
      refine (norm_toLp (u.memLpForm.mono_measure h)).trans_le
        (ENNReal.toReal_mono u.memLpForm.memLp_formNorm.eLpNorm_lt_top.ne ?_)
      exact eLpNorm_mono_measure _ h

theorem coeFn_ofMeasureLE (h : ν ≤ μ) (u : LpForm I F n p μ) :
    ∀ᵐ x ∂ν, ofMeasureLE 𝕜 h u x = u x := coeFn_toLp _

theorem norm_ofMeasureLE_le (h : ν ≤ μ) (u : LpForm I F n p μ) :
    ‖ofMeasureLE 𝕜 h u‖ ≤ ‖u‖ := by
  simpa using (ofMeasureLE 𝕜 h).le_of_opNorm_le (LinearMap.mkContinuous_norm_le _ zero_le_one _) u

end restrict

noncomputable example : InnerProductSpace ℝ (LpForm I ℝ 2 2 μ) := inferInstance
noncomputable example : InnerProductSpace ℂ (LpForm I ℂ 2 2 μ) := inferInstance

end LpForm
