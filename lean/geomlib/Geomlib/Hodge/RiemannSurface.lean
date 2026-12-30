/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Hodge.DeRhamCoefficients
import Geomlib.Hodge.Eigenforms
import Geomlib.Hodge.PoincareDuality
import Geomlib.Manifold.ComplexCurveIntegral

/-!
# The equation `∂̄f = β` on a compact Riemann surface

Let `M` be a compact Riemann surface: a compact Hausdorff space with charts in `ℂ` and
`[IsManifold 𝓘(ℂ, ℂ) 1 M]`. The statements are about smooth functions, smooth `(0,1)`-forms and
holomorphic 1-forms. There is no metric and no space `L²` in them. In the proofs a Hermitian metric
is chosen, and the theorem of Hodge is used.

* `RiemannSurface.exists_dbar_add_conjForm`: **every smooth `(0,1)`-form is `∂̄f + ω̄`** with a
  smooth function `f` and a holomorphic 1-form `ω`. By `RiemannSurface.eq_and_exists_eq_add_const`
  the form `ω` is unique, and `f` is unique up to a constant if `M` is connected.
* `RiemannSurface.exists_dbar_eq_iff`: **`∂̄f = β` has a solution if and only if `∫ β ∧ ω = 0` for
  every holomorphic 1-form `ω`.**
* `RiemannSurface.serreDuality`: **Serre duality for the trivial line bundle.** The space of the
  smooth `(0,1)`-forms modulo the forms `∂̄f`, `RiemannSurface.DolbeaultCohomology`, is isomorphic
  to the dual of the space of holomorphic 1-forms, by `[β] ↦ (ω ↦ ∫ β ∧ ω)`.
* `RiemannSurface.finiteDimensional_holomorphicOneForms`: the space of holomorphic 1-forms has
  finite dimension `g`, and `RiemannSurface.finrank_dolbeaultCohomology`: so has `H^{0,1}(M)`.
* `RiemannSurface.exists_eq_mvfderiv_add`: every closed smooth 1-form is `df + ω + ω̄'` with
  holomorphic 1-forms `ω`, `ω'`, and `RiemannSurface.finrank_deRham_eq_two_mul`:
  **`dim H¹(M) = 2 g`**, also with real coefficients
  (`RiemannSurface.finrank_deRham_real_eq_two_mul`).
* `RiemannSurface.exists_dbar_eq_of_finrank_eq_zero`: if `H¹(M; ℝ) = 0`, then `∂̄f = β` has a
  solution for every smooth `(0,1)`-form `β`.

**The sign.** The pairing is `∫ β ∧ ω`, in this order, for the orientation in which `(v, i v)` is
positive. For a Hermitian metric it is `-∫ ⟨β̄, *ω⟩`, see
`RiemannSurface.integral_wedge_conjForm_eq_neg`. With `∫ ω ∧ β` it would change its sign.
-/

open MeasureTheory Set Filter Module Bundle
open scoped Manifold Topology ManifoldOrientation

/-- smooth, i.e. `C^∞` -/
local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

/-! ### Oriented Riemannian surfaces -/

section riemannian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [MeasurableSpace M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [BorelSpace M] [IsManifold I ∞ M] [BoundarylessManifold I M] [SecondCountableTopology M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
  {o : ∀ x : M, Orientation ℝ (TangentSpace I x) (Fin (finrank ℝ E))}

/-- **The equation `∂̄f = β` on an oriented surface.** Let `M` be compact and oriented of dimension
2 with a smooth metric, and let `β` be a smooth 1-form of type `(0,1)`, that is `*β = i β`. Then
`β = ∂̄f + η`, where `f` is smooth, `∂̄f = (df - i *df) / 2` is the part of type `(0,1)` of `df`,
and `η` is a smooth closed form of type `(0,1)`. No complex structure is mentioned; for the theorem
on Riemann surfaces see `RiemannSurface.exists_dbar_add_conjForm`. -/
theorem ContMDiffFormOn.exists_dbar_add_of_formStar_eq [CompactSpace M]
    (hg : IsContDiffMetric I M ∞) (ho : IsOrientationOn I o univ) (h : 1 + 1 = finrank ℝ E)
    {β : ∀ x : M, TangentSpace I x [⋀^Fin 1]→L[ℝ] F} (hβ : ContMDiffFormOn I ∞ β univ)
    (h01 : ∀ x, _root_.formStar o h β x = Complex.I • β x) :
    ∃ (f : M → F) (η : ∀ x : M, TangentSpace I x [⋀^Fin 1]→L[ℝ] F),
      ContMDiff I 𝓘(ℝ, F) ∞ f ∧ ContMDiffFormOn I ∞ η univ ∧
      (∀ x, _root_.mextDeriv I η x = 0) ∧ (∀ x, _root_.formStar o h η x = Complex.I • η x) ∧
      ∀ x, β x = (2⁻¹ : ℂ) • (moneForm I (mvfderiv I f) x -
        Complex.I • _root_.formStar o h (moneForm I (mvfderiv I f)) x) + η x := by
  have hF : SMulCommClass ℝ ℂ F := inferInstance
  obtain ⟨g, k, hgs, hk, hdk, hδk, hdec⟩ :=
    ContMDiffFormOn.exists_hodge_decomposition (n := 0) hg hβ
  have h2 : 0 + (1 + 1) = finrank ℝ E := by omega
  -- the two functions
  obtain ⟨a, ha⟩ := mzeroForm_surjective (I := I) (_root_.mcodiff I g)
  obtain ⟨b, hb⟩ := mzeroForm_surjective (I := I) (_root_.formStar o h2 (_root_.mextDeriv I g))
  have hdg : ContMDiffFormOn I ∞ (_root_.mextDeriv I g) univ := hgs.mextDeriv isOpen_univ (by simp)
  have ha' : ContMDiffFormOn I ∞ (mzeroForm I a) univ := by
    rw [ha]
    exact hgs.mcodiff isOpen_univ hg (by simp) le_rfl
  have hb' : ContMDiffFormOn I ∞ (mzeroForm I b) univ := by
    rw [hb]
    exact hdg.formStar ho le_rfl hg h2
  have hs (α : ∀ x : M, TangentSpace I x [⋀^Fin 1]→L[ℝ] F) (x : M) :
      hodgeStar (o x) h (hodgeStar (o x) h (α x)) = -α x := by
    rw [hodgeStar_hodgeStar]
    simp
  -- `d * k = 0`
  have hdsk (x : M) : _root_.mextDeriv I (_root_.formStar o h k) x = 0 := by
    have h3 := hδk x
    rw [mcodiff_eq_starDStar ho (k := 1) (n := 0) h (mem_univ x), _root_.starDStar, smul_eq_zero,
      or_iff_right (pow_ne_zero _ (by norm_num))] at h3
    exact (formStar_eq_zero_iff _ x).1 h3
  have hsk := hk.formStar ho le_rfl hg h
  let f : M → F := fun x => a x + (-Complex.I) • b x
  have hf : mzeroForm I f = fun x => mzeroForm I a x + (-Complex.I) • mzeroForm I b x := by
    funext x
    ext v
    rfl
  have hf' : ContMDiffFormOn I ∞ (mzeroForm I f) univ := by
    rw [hf]
    exact ha'.add (hb'.const_smul (-Complex.I))
  have hdf (x : M) : moneForm I (mvfderiv I f) x =
      moneForm I (mvfderiv I a) x + (-Complex.I) • moneForm I (mvfderiv I b) x := by
    rw [← mextDeriv_mzeroForm, ← mextDeriv_mzeroForm, ← mextDeriv_mzeroForm, hf,
      mextDeriv_add (ω' := fun x => (-Complex.I) • mzeroForm I b x)
        (ha'.mdifferentiableFormAt isOpen_univ (by simp) (mem_univ x))
        ((hb'.const_smul (-Complex.I)).mdifferentiableFormAt isOpen_univ (by simp) (mem_univ x)),
      mextDeriv_const_smul]
  refine ⟨f, fun x => (2⁻¹ : ℂ) • (k x - Complex.I • _root_.formStar o h k x),
    contMDiffOn_univ.1 ((contMDiffFormOn_mzeroForm_iff isOpen_univ le_rfl).1 hf'),
    (hk.sub (hsk.const_smul Complex.I)).const_smul _, fun x => ?_, fun x => ?_, fun x => ?_⟩
  · have h3 : (fun x => k x - Complex.I • _root_.formStar o h k x) =
        fun x => k x + (-Complex.I) • _root_.formStar o h k x := by
      funext x
      rw [neg_smul, sub_eq_add_neg]
    rw [mextDeriv_const_smul (ω := fun x => k x - Complex.I • _root_.formStar o h k x), h3,
      mextDeriv_add (ω' := fun x => (-Complex.I) • _root_.formStar o h k x)
        (hk.mdifferentiableFormAt isOpen_univ (by simp) (mem_univ x))
        ((hsk.const_smul (-Complex.I)).mdifferentiableFormAt isOpen_univ (by simp) (mem_univ x)),
      mextDeriv_const_smul, hdk, hdsk, smul_zero, add_zero, smul_zero]
  · change hodgeStar (o x) h ((2⁻¹ : ℂ) • (k x - Complex.I • hodgeStar (o x) h (k x))) = _
    rw [hodgeStar_smul, hodgeStar_sub, hodgeStar_smul, hs]
    change _ = Complex.I • (2⁻¹ : ℂ) • (k x - Complex.I • hodgeStar (o x) h (k x))
    generalize hodgeStar (o x) h (k x) = c
    rw [smul_comm Complex.I, smul_sub Complex.I, smul_smul Complex.I, Complex.I_mul_I]
    module
  · have h3 : _root_.mcodiff I (_root_.mextDeriv I g) x =
        -hodgeStar (o x) h (moneForm I (mvfderiv I b) x) := by
      rw [mcodiff_eq_starDStar ho (k := 0) (n := 1) h2 (mem_univ x), _root_.starDStar, ← hb,
        mextDeriv_mzeroForm]
      simp
      rfl
    have h4 := hdec x
    rw [h3, ← ha, mextDeriv_mzeroForm] at h4
    have h5 := h01 x
    change hodgeStar (o x) h (β x) = _ at h5
    rw [h4, hodgeStar_add, hodgeStar_add, hodgeStar_neg, hs, neg_neg] at h5
    have h6 := congrArg (Complex.I • ·) h5
    rw [smul_smul, Complex.I_mul_I, neg_one_smul] at h6
    change _ = (2⁻¹ : ℂ) • (moneForm I (mvfderiv I f) x -
      Complex.I • hodgeStar (o x) h (moneForm I (mvfderiv I f) x)) +
        (2⁻¹ : ℂ) • (k x - Complex.I • hodgeStar (o x) h (k x))
    rw [h4, hdf, hodgeStar_add, hodgeStar_smul, smul_add Complex.I, smul_smul Complex.I, mul_neg,
      Complex.I_mul_I, neg_neg, one_smul]
    linear_combination (norm := module) (2⁻¹ : ℂ) • h6

end riemannian

/-! ### Riemann surfaces -/

namespace RiemannSurface

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ, ℂ) 1 M]
  [CompactSpace M] [T2Space M]
  {β ω ω' : ∀ x : M, TangentSpace 𝓘(ℝ, ℂ) x [⋀^Fin 1]→L[ℝ] ℂ} {f f' : M → ℂ}

/-- **The equation `∂̄f = β` on a compact Riemann surface.** Every smooth `(0,1)`-form `β` is
`∂̄f + ω̄` with a smooth function `f` and a holomorphic 1-form `ω`. By
`eq_and_exists_eq_add_const` the form `ω` is unique, and `f` is unique up to a constant if the
surface is connected. So `β` is `∂̄f` for a function `f` if and only if `ω = 0`; for a condition on
`β` alone see `exists_dbar_eq_iff`. -/
theorem exists_dbar_add_conjForm (hβ : ContMDiffFormOn 𝓘(ℝ, ℂ) ∞ β univ) (h01 : IsZeroOne β) :
    ∃ (f : M → ℂ) (ω : ∀ x : M, TangentSpace 𝓘(ℝ, ℂ) x [⋀^Fin 1]→L[ℝ] ℂ),
      ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f ∧ IsHolomorphicOneForm ω ∧
        ∀ x, β x = dbar f x + conjForm ω x := by
  obtain ⟨g, hg⟩ := exists_isHermitianMetric M
  let : RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, ℂ) x) := ⟨g⟩
  obtain ⟨hg, hH⟩ := hg
  have := hg.isContinuousRiemannianBundle
  have := ChartedSpace.secondCountable_of_sigmaCompact ℂ M
  borelize M
  have h : 1 + 1 = finrank ℝ ℂ := Complex.finrank_real_complex.symm
  have hstar (α : ∀ x : M, TangentSpace 𝓘(ℝ, ℂ) x [⋀^Fin 1]→L[ℝ] ℂ) (x : M)
      (v : Fin 1 → TangentSpace 𝓘(ℝ, ℂ) x) : formStar (complexOrientation M).toFun h α x v =
        -α x ![tangentI x (v 0)] := by
    rw [formStar_eq_neg_comp hH h]
    exact congrArg Neg.neg (congrArg (α x) (funext (Fin.forall_fin_one.2 rfl)))
  have hone (α : ∀ x : M, TangentSpace 𝓘(ℝ, ℂ) x [⋀^Fin 1]→L[ℝ] ℂ) (x : M)
      (v : Fin 1 → TangentSpace 𝓘(ℝ, ℂ) x) : α x v = α x ![v 0] :=
    congrArg (α x) (funext (Fin.forall_fin_one.2 rfl))
  obtain ⟨f, η, hf, hη, hdη, hsη, hdec⟩ := hβ.exists_dbar_add_of_formStar_eq hg
    (complexOrientation M).isOrientationOn h (fun x => by
      ext v
      rw [hstar, h01, _root_.smul_apply, ← hone β, smul_eq_mul]
      ring)
  have hη01 : IsZeroOne η := fun x v => by
    have h1 := (hstar η x ![v]).symm.trans (DFunLike.congr_fun (hsη x) ![v])
    rw [_root_.smul_apply, smul_eq_mul] at h1
    change -η x ![tangentI x v] = _ at h1
    linear_combination -h1
  refine ⟨f, conjForm η, hf, isHolomorphicOneForm_iff.2 ⟨hη.conjForm, hη01.conjForm, fun x => ?_⟩,
    fun x => ?_⟩
  · rw [mextDeriv_conjForm (hη.mdifferentiableFormAt isOpen_univ (by simp) (mem_univ x))]
    ext v
    rw [conjForm_apply, hdη]
    simp
  · rw [conjForm_conjForm, hdec x]
    congr 1
    ext v
    rw [_root_.smul_apply, _root_.sub_apply, _root_.smul_apply, hstar, dbar_apply]
    simp only [moneForm_apply, Matrix.cons_val_fin_one, smul_eq_mul]
    ring

/-! ### The spaces -/

omit [CompactSpace M] [T2Space M] [IsManifold 𝓘(ℂ, ℂ) 1 M] in
private theorem contMDiff_const_mul (hf : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f) (c : ℂ) :
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ fun x => c * f x :=
  (contDiff_const.mul contDiff_id).contMDiff.comp hf

omit [CompactSpace M] [T2Space M] [IsManifold 𝓘(ℂ, ℂ) 1 M] in
/-- `∂̄(c f) = c ∂̄f` for a number `c`. -/
theorem dbar_const_mul {x : M} (hf : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f x) (c : ℂ) :
    dbar (fun x => c * f x) x = c • dbar f x := by
  rw [dbar_mul mdifferentiableAt_const hf, dbar_const, smul_zero, add_zero]

variable (M) in
/-- **The holomorphic 1-forms** on `M`, as a complex vector space. -/
def holomorphicOneForms : Submodule ℂ (∀ x : M, TangentSpace 𝓘(ℝ, ℂ) x [⋀^Fin 1]→L[ℝ] ℂ) where
  carrier := {ω | IsHolomorphicOneForm ω}
  zero_mem' := fun _ _ => ⟨0, differentiableOn_const 0, fun _ _ => (zero_smul ℂ dz).symm⟩
  add_mem' := fun h h' e he => by
    obtain ⟨g, hg, h1⟩ := h e he
    obtain ⟨g', hg', h2⟩ := h' e he
    refine ⟨fun z => g z + g' z, hg.add hg', fun z hz => ?_⟩
    rw [add_smul, ← h1 z hz, ← h2 z hz]
    rfl
  smul_mem' := fun c _ h e he => by
    obtain ⟨g, hg, h1⟩ := h e he
    refine ⟨fun z => c * g z, hg.const_mul c, fun z hz => ?_⟩
    rw [mul_smul, ← h1 z hz]
    rfl

variable (M) in
/-- The smooth 1-forms of type `(0,1)` on `M`. -/
def zeroOneForms : Submodule ℂ (∀ x : M, TangentSpace 𝓘(ℝ, ℂ) x [⋀^Fin 1]→L[ℝ] ℂ) where
  carrier := {β | ContMDiffFormOn 𝓘(ℝ, ℂ) ∞ β univ ∧ IsZeroOne β}
  zero_mem' := ⟨.zero, fun _ _ => (mul_zero _).symm⟩
  add_mem' := fun h h' => ⟨h.1.add h'.1, fun x v => by
    rw [Pi.add_apply, _root_.add_apply, _root_.add_apply, h.2, h'.2, mul_add]⟩
  smul_mem' := fun c _ h => ⟨h.1.const_smul c, fun x v => by
    rw [Pi.smul_apply, _root_.smul_apply, _root_.smul_apply, h.2, smul_eq_mul, smul_eq_mul]
    ring⟩

variable (M) in
/-- The forms `∂̄f` of the smooth functions `f` on `M`. -/
def dbarExactForms : Submodule ℂ (∀ x : M, TangentSpace 𝓘(ℝ, ℂ) x [⋀^Fin 1]→L[ℝ] ℂ) where
  carrier := {β | ∃ f : M → ℂ, ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f ∧ dbar f = β}
  zero_mem' := ⟨fun _ => 0, contMDiff_const, funext fun x => dbar_const 0 x⟩
  add_mem' := by
    rintro _ _ ⟨f, hf, rfl⟩ ⟨f', hf', rfl⟩
    exact ⟨fun x => f x + f' x, hf.add hf', funext fun x =>
      dbar_add (hf.mdifferentiable (by simp) x) (hf'.mdifferentiable (by simp) x)⟩
  smul_mem' := by
    rintro c _ ⟨f, hf, rfl⟩
    exact ⟨fun x => c * f x, contMDiff_const_mul hf c, funext fun x =>
      dbar_const_mul (hf.mdifferentiable (by simp) x) c⟩

/-! ### Uniqueness -/

/-- If `∂̄f + ω̄ = 0` for a smooth function `f` and a holomorphic 1-form `ω`, then `ω = 0`. -/
theorem IsHolomorphicOneForm.eq_zero_of_dbar_add (hω : IsHolomorphicOneForm ω)
    (hf : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f) (h : ∀ x, dbar f x + conjForm ω x = 0) : ω = 0 := by
  obtain ⟨h1, h2, -⟩ := isHolomorphicOneForm_iff.1 hω
  refine h2.eq_zero_of_integral_wedge (h1.of_le (by simp)) ?_
  have h3 : conjForm ω = fun x => (-1 : ℂ) • dbar f x := funext fun x => by
    rw [neg_one_smul]
    exact eq_neg_of_add_eq_zero_right (h x)
  rw [h3, wedge_smul_left, integral_smul, hω.integral_wedge_dbar hf, mul_zero]

omit [T2Space M] in
/-- A smooth function `f` with `∂̄f = 0` on a compact connected Riemann surface is constant. -/
theorem exists_eq_const_of_dbar_eq_zero [PreconnectedSpace M]
    (hf : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f) (h : dbar f = 0) : ∃ c : ℂ, f = fun _ => c :=
  MDifferentiable.exists_eq_const_of_compactSpace (I := 𝓘(ℂ, ℂ)) fun x =>
    (dbar_eq_zero_iff (hf.mdifferentiable (by simp) x)).1 (congrFun h x)

/-- **Uniqueness**: if `∂̄f + ω̄ = ∂̄f' + ω̄'` on a compact connected Riemann surface, then
`ω = ω'`, and `f - f'` is a constant. -/
theorem eq_and_exists_eq_add_const [PreconnectedSpace M]
    (hf : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f)
    (hf' : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f') (hω : IsHolomorphicOneForm ω)
    (hω' : IsHolomorphicOneForm ω')
    (h : ∀ x, dbar f x + conjForm ω x = dbar f' x + conjForm ω' x) :
    ω = ω' ∧ ∃ c : ℂ, ∀ x, f x = f' x + c := by
  have h1 : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ fun x => f x + (-1 : ℂ) * f' x :=
    hf.add (contMDiff_const_mul hf' _)
  have h2 (x : M) : dbar (fun x => f x + (-1 : ℂ) * f' x) x = dbar f x - dbar f' x := by
    rw [dbar_add (hf.mdifferentiable (by simp) x)
      ((contMDiff_const_mul hf' _).mdifferentiable (by simp) x),
      dbar_const_mul (hf'.mdifferentiable (by simp) x), neg_one_smul, sub_eq_add_neg]
  have h3 : ω + (-1 : ℂ) • ω' ∈ holomorphicOneForms M :=
    add_mem (show ω ∈ holomorphicOneForms M from hω)
      (Submodule.smul_mem _ _ (show ω' ∈ holomorphicOneForms M from hω'))
  have h4 : ω + (-1 : ℂ) • ω' = 0 := IsHolomorphicOneForm.eq_zero_of_dbar_add h3 h1 fun x => by
    rw [h2]
    ext v
    have h5 := DFunLike.congr_fun (h x) v
    simp only [_root_.add_apply, conjForm_apply] at h5
    simp only [_root_.add_apply, _root_.sub_apply, conjForm_apply, Pi.add_apply, Pi.smul_apply,
      _root_.smul_apply, _root_.zero_apply, smul_eq_mul, map_add, map_mul, map_neg, map_one]
    linear_combination h5
  have h5 : ω = ω' := by
    rw [neg_one_smul, add_neg_eq_zero] at h4
    exact h4
  subst h5
  obtain ⟨c, hc⟩ := exists_eq_const_of_dbar_eq_zero h1 (funext fun x => by
    rw [h2, add_right_cancel (h x)]
    exact sub_self _)
  exact ⟨rfl, c, fun x => by linear_combination congrFun hc x⟩


/-! ### The pairing with the holomorphic 1-forms -/

variable (M) in
/-- **The Dolbeault cohomology `H^{0,1}(M)`**: the smooth `(0,1)`-forms modulo the forms `∂̄f` of
smooth functions. -/
abbrev DolbeaultCohomology : Type _ :=
  zeroOneForms M ⧸ (dbarExactForms M).comap (zeroOneForms M).subtype

omit [CompactSpace M] [T2Space M] in
private theorem contMDiffFormOn_wedge (β : zeroOneForms M) (ω : holomorphicOneForms M) :
    ContMDiffFormOn 𝓘(ℝ, ℂ) 0 (wedge β.1 ω.1) univ :=
  (β.2.1.wedge (isHolomorphicOneForm_iff.1 ω.2).1).of_le (by simp)

variable (M) in
/-- The bilinear form `(β, ω) ↦ ∫ β ∧ ω` for smooth `(0,1)`-forms `β` and holomorphic 1-forms
`ω`. -/
noncomputable def wedgePairing :
    zeroOneForms M →ₗ[ℂ] holomorphicOneForms M →ₗ[ℂ] ℂ :=
  LinearMap.mk₂ ℂ (fun β ω => integral (wedge β.1 ω.1))
    (fun β β' ω => (congrArg integral wedge_add_left).trans
      (integral_add (contMDiffFormOn_wedge β ω) (contMDiffFormOn_wedge β' ω)))
    (fun c _ _ => (congrArg integral (wedge_smul_left c)).trans (integral_smul c _))
    (fun β ω ω' => (congrArg integral wedge_add_right).trans
      (integral_add (contMDiffFormOn_wedge β ω) (contMDiffFormOn_wedge β ω')))
    (fun c _ _ => (congrArg integral (wedge_smul_right c)).trans (integral_smul c _))

theorem wedgePairing_apply (β : zeroOneForms M) (ω : holomorphicOneForms M) :
    wedgePairing M β ω = integral (wedge β.1 ω.1) := rfl

/-- **The condition for `∂̄f = β`.** On a compact Riemann surface a smooth `(0,1)`-form `β` is `∂̄f`
for a smooth function `f` if and only if `∫ β ∧ ω = 0` for all holomorphic 1-forms `ω`. -/
theorem exists_dbar_eq_iff (hβ : ContMDiffFormOn 𝓘(ℝ, ℂ) ∞ β univ) (h01 : IsZeroOne β) :
    (∃ f : M → ℂ, ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f ∧ dbar f = β) ↔
      ∀ ω, IsHolomorphicOneForm ω → integral (wedge β ω) = 0 := by
  constructor
  · rintro ⟨f, hf, rfl⟩ ω hω
    exact hω.integral_wedge_dbar hf
  · intro h
    obtain ⟨f, ω, hf, hω, h1⟩ := exists_dbar_add_conjForm hβ h01
    obtain ⟨h2, h3, -⟩ := isHolomorphicOneForm_iff.1 hω
    have h4 := h ω hω
    have h5 : β = fun x => dbar f x + conjForm ω x := funext h1
    rw [h5, wedge_add_left, integral_add (((contMDiffFormOn_dbar hf).wedge h2).of_le (by simp))
      ((h2.conjForm.wedge h2).of_le (by simp)), hω.integral_wedge_dbar hf, zero_add] at h4
    have h6 := h3.eq_zero_of_integral_wedge (h2.of_le (by simp)) h4
    refine ⟨f, hf, funext fun x => ?_⟩
    rw [h1, h6]
    ext v
    simp

/-! ### The first cohomology -/

omit [CompactSpace M] [T2Space M] in
/-- A holomorphic 1-form is closed. -/
theorem IsHolomorphicOneForm.mextDeriv_eq_zero (hω : IsHolomorphicOneForm ω) :
    mextDeriv 𝓘(ℝ, ℂ) ω = 0 := funext (isHolomorphicOneForm_iff.1 hω).2.2

omit [CompactSpace M] [T2Space M] in
/-- The conjugate of a holomorphic 1-form is closed. -/
theorem IsHolomorphicOneForm.mextDeriv_conjForm_eq_zero (hω : IsHolomorphicOneForm ω) :
    mextDeriv 𝓘(ℝ, ℂ) (conjForm ω) = 0 := funext fun x => by
  obtain ⟨h1, -, h3⟩ := isHolomorphicOneForm_iff.1 hω
  rw [RiemannSurface.mextDeriv_conjForm (h1.mdifferentiableFormAt isOpen_univ (by simp)
    (mem_univ x))]
  ext v
  rw [conjForm_apply, h3]
  simp

/-- **Every closed smooth 1-form on a compact Riemann surface is `df + ω + ω̄'`** with a smooth
function `f` and holomorphic 1-forms `ω` and `ω'`. -/
theorem exists_eq_mvfderiv_add {α : ∀ x : M, TangentSpace 𝓘(ℝ, ℂ) x [⋀^Fin 1]→L[ℝ] ℂ}
    (hα : ContMDiffFormOn 𝓘(ℝ, ℂ) ∞ α univ) (h : mextDeriv 𝓘(ℝ, ℂ) α = 0) :
    ∃ (f : M → ℂ) (ω ω' : ∀ x : M, TangentSpace 𝓘(ℝ, ℂ) x [⋀^Fin 1]→L[ℝ] ℂ),
      ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f ∧ IsHolomorphicOneForm ω ∧ IsHolomorphicOneForm ω' ∧
        ∀ x, α x = moneForm 𝓘(ℝ, ℂ) (mvfderiv 𝓘(ℝ, ℂ) f) x + ω x + conjForm ω' x := by
  -- the part of type `(0,1)` of `α`
  let β : ∀ x : M, TangentSpace 𝓘(ℝ, ℂ) x [⋀^Fin 1]→L[ℝ] ℂ := fun x =>
    (2⁻¹ : ℂ) • (α x + Complex.I • (α x).compContinuousLinearMap (tangentI x))
  have hβ (x : M) (v : TangentSpace 𝓘(ℝ, ℂ) x) :
      β x ![v] = 2⁻¹ * (α x ![v] + Complex.I * α x ![tangentI x v]) := by
    have h1 : (α x).compContinuousLinearMap (tangentI x) ![v] = α x ![tangentI x v] :=
      congrArg (α x) (funext (Fin.forall_fin_one.2 rfl))
    rw [← h1]
    rfl
  have hneg (x : M) (v : TangentSpace 𝓘(ℝ, ℂ) x) : α x ![-v] = -α x ![v] := by
    have h1 := (α x).map_smul_univ (fun _ => (-1 : ℝ)) ![v]
    rw [Fin.prod_univ_one, neg_one_smul] at h1
    rw [← h1]
    exact congrArg (α x) (funext (Fin.forall_fin_one.2 (neg_one_smul ℝ v).symm))
  obtain ⟨f, ω', hf, hω', hdec⟩ := exists_dbar_add_conjForm (β := β)
    ((hα.add ((hα.comp_tangentI le_rfl).const_smul Complex.I)).const_smul (2⁻¹ : ℂ)) fun x v => by
      rw [hβ, hβ, tangentI_tangentI, hneg]
      linear_combination (2⁻¹ * α x ![tangentI x v]) * Complex.I_mul_I
  obtain ⟨h1, h2, -⟩ := isHolomorphicOneForm_iff.1 hω'
  have hf0 : ContMDiffFormOn 𝓘(ℝ, ℂ) ∞ (mzeroForm 𝓘(ℝ, ℂ) f) univ :=
    (contMDiffFormOn_mzeroForm_iff isOpen_univ le_rfl).2 hf.contMDiffOn
  have hdf : ContMDiffFormOn 𝓘(ℝ, ℂ) ∞ (moneForm 𝓘(ℝ, ℂ) (mvfderiv 𝓘(ℝ, ℂ) f)) univ := by
    rw [← mextDeriv_mzeroForm]
    exact hf0.mextDeriv isOpen_univ (by simp)
  have hddf : mextDeriv 𝓘(ℝ, ℂ) (moneForm 𝓘(ℝ, ℂ) (mvfderiv 𝓘(ℝ, ℂ) f)) = 0 := by
    rw [← mextDeriv_mzeroForm]
    exact funext fun x => mextDeriv_mextDeriv hf0 isOpen_univ (by simp) (mem_univ x)
  have hs := hdf.add h1.conjForm
  have hd {η : ∀ x : M, TangentSpace 𝓘(ℝ, ℂ) x [⋀^Fin 1]→L[ℝ] ℂ}
      (hη : ContMDiffFormOn 𝓘(ℝ, ℂ) ∞ η univ) (x : M) : MDifferentiableFormAt 𝓘(ℝ, ℂ) η x :=
    hη.mdifferentiableFormAt isOpen_univ (by simp) (mem_univ x)
  refine ⟨f, fun x => α x + (-1 : ℂ) • (moneForm 𝓘(ℝ, ℂ) (mvfderiv 𝓘(ℝ, ℂ) f) x +
    conjForm ω' x), ω', hf, isHolomorphicOneForm_iff.2 ⟨hα.add (hs.const_smul _), fun x v => ?_,
      fun x => ?_⟩, hω', fun x => by module⟩
  · have h3 := DFunLike.congr_fun (hdec x) ![v]
    have h4 := h2.conjForm x v
    rw [hβ, _root_.add_apply, dbar_apply] at h3
    simp only [_root_.add_apply, _root_.smul_apply, moneForm_apply, Matrix.cons_val_fin_one,
      smul_eq_mul] at h3 ⊢
    rw [h4]
    linear_combination (-2 * Complex.I) * h3 + (α x ![tangentI x v] -
      mvfderiv 𝓘(ℝ, ℂ) f x (tangentI x v)) * Complex.I_mul_I
  · rw [mextDeriv_add (hd hα x) (hd (hs.const_smul _) x), mextDeriv_const_smul,
      mextDeriv_add (hd hdf x) (hd h1.conjForm x), h, hddf, hω'.mextDeriv_conjForm_eq_zero]
    simp

private theorem eq_zero_of_mvfderiv_add_eq_zero_aux (hf : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f)
    (hω : IsHolomorphicOneForm ω) (hω' : IsHolomorphicOneForm ω')
    (h : ∀ x, moneForm 𝓘(ℝ, ℂ) (mvfderiv 𝓘(ℝ, ℂ) f) x + ω x + conjForm ω' x = 0) : ω' = 0 := by
  refine hω'.eq_zero_of_dbar_add hf fun x => ?_
  ext v
  have h1 (w : TangentSpace 𝓘(ℝ, ℂ) x) := DFunLike.congr_fun (h x) ![w]
  have h2 := (isHolomorphicOneForm_iff.1 hω).2.1 x (v 0)
  have h3 := (isHolomorphicOneForm_iff.1 hω').2.1.conjForm x (v 0)
  have h4 := h1 (v 0)
  have h5 := h1 (tangentI x (v 0))
  have h6 : conjForm ω' x v = conjForm ω' x ![v 0] :=
    congrArg (conjForm ω' x) (funext (Fin.forall_fin_one.2 rfl))
  rw [_root_.add_apply, h6, dbar_apply, _root_.zero_apply]
  simp only [_root_.add_apply, moneForm_apply, Matrix.cons_val_fin_one, _root_.zero_apply] at h4 h5
  rw [h2, h3] at h5
  linear_combination 2⁻¹ * h4 + (2⁻¹ * Complex.I) * h5 -
    (2⁻¹ * (ω x ![v 0] - conjForm ω' x ![v 0])) * Complex.I_mul_I

/-- **If `df + ω + ω̄' = 0`, then `ω = 0` and `ω' = 0`.** -/
theorem eq_zero_of_mvfderiv_add_eq_zero (hf : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f)
    (hω : IsHolomorphicOneForm ω) (hω' : IsHolomorphicOneForm ω')
    (h : ∀ x, moneForm 𝓘(ℝ, ℂ) (mvfderiv 𝓘(ℝ, ℂ) f) x + ω x + conjForm ω' x = 0) :
    ω = 0 ∧ ω' = 0 := by
  refine ⟨?_, eq_zero_of_mvfderiv_add_eq_zero_aux hf hω hω' h⟩
  -- the conjugate of the equation
  refine eq_zero_of_mvfderiv_add_eq_zero_aux (f := fun x => starRingEnd ℂ (f x))
    ((Complex.conjCLE : ℂ →L[ℝ] ℂ).contDiff.contMDiff.comp hf) hω' hω fun x => ?_
  rw [moneForm_mvfderiv_conj (hf.mdifferentiable (by simp) x)]
  ext v
  have h1 := congrArg (starRingEnd ℂ) (DFunLike.congr_fun (h x) v)
  simp only [_root_.add_apply, conjForm_apply, map_add, Complex.conj_conj, _root_.zero_apply,
    map_zero] at h1 ⊢
  linear_combination h1

variable (M) in
/-- The class of a holomorphic 1-form in the de Rham cohomology. -/
noncomputable def holomorphicToDeRham :
    holomorphicOneForms M →ₗ[ℂ] DeRhamCohomology 𝓘(ℝ, ℂ) M ℂ 1 ℂ where
  toFun ω := .of ℂ (isHolomorphicOneForm_iff.1 ω.2).1 ω.2.mextDeriv_eq_zero
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [CompactSpace M] [T2Space M] in
/-- The form `ω + ω̄'` is closed. -/
theorem mextDeriv_add_conjForm_eq_zero (hω : IsHolomorphicOneForm ω)
    (hω' : IsHolomorphicOneForm ω') : mextDeriv 𝓘(ℝ, ℂ) (fun x => ω x + conjForm ω' x) = 0 := by
  funext x
  obtain ⟨h1, -, -⟩ := isHolomorphicOneForm_iff.1 hω
  obtain ⟨h2, -, -⟩ := isHolomorphicOneForm_iff.1 hω'
  rw [mextDeriv_add (h1.mdifferentiableFormAt isOpen_univ (by simp) (mem_univ x))
    (h2.conjForm.mdifferentiableFormAt isOpen_univ (by simp) (mem_univ x)),
    hω.mextDeriv_eq_zero, hω'.mextDeriv_conjForm_eq_zero]
  simp

/-- The class of `ω + ω̄'` in the de Rham cohomology. -/
private noncomputable def toDeRham (p : holomorphicOneForms M × holomorphicOneForms M) :
    DeRhamCohomology 𝓘(ℝ, ℂ) M ℂ 1 ℂ :=
  .of ℂ ((isHolomorphicOneForm_iff.1 p.1.2).1.add (isHolomorphicOneForm_iff.1 p.2.2).1.conjForm)
    (mextDeriv_add_conjForm_eq_zero p.1.2 p.2.2)

private theorem eq_zero_of_toDeRham_eq_zero {p : holomorphicOneForms M × holomorphicOneForms M}
    (h : toDeRham p = 0) : p = 0 := by
  obtain ⟨α, hα, h1⟩ := DeRhamCohomology.of_eq_zero_iff.1 h
  obtain ⟨f, rfl⟩ := mzeroForm_surjective α
  have hf : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f :=
    contMDiffOn_univ.1 ((contMDiffFormOn_mzeroForm_iff isOpen_univ le_rfl).1 hα)
  rw [mextDeriv_mzeroForm] at h1
  have h2 := eq_zero_of_mvfderiv_add_eq_zero hf (((-1 : ℂ) • p.1).2 : IsHolomorphicOneForm _)
    (((-1 : ℂ) • p.2).2 : IsHolomorphicOneForm _) fun x => by
      rw [congrFun h1 x]
      ext v
      simp
  have h3 : ∀ q : holomorphicOneForms M, ((-1 : ℂ) • q).1 = 0 → q = 0 := fun q hq => by
    have h4 : (-1 : ℂ) • q = 0 := Subtype.ext hq
    rwa [neg_one_smul, neg_eq_zero] at h4
  exact Prod.ext (h3 _ h2.1) (h3 _ h2.2)

variable (M) in
/-- **The space of holomorphic 1-forms on a compact Riemann surface has finite dimension.** -/
instance finiteDimensional_holomorphicOneForms : FiniteDimensional ℂ (holomorphicOneForms M) := by
  have := DeRhamCohomology.finiteDimensional 𝓘(ℝ, ℂ) M ℂ 1 ℂ
  refine FiniteDimensional.of_injective (holomorphicToDeRham M)
    ((injective_iff_map_eq_zero _).2 fun ω hω => ?_)
  have h1 : toDeRham (ω, 0) = 0 := by
    rw [← hω]
    refine congrArg DeRhamCohomologyOn.mk (Subtype.ext (funext fun x => ?_))
    ext v
    simp
  exact congrArg Prod.fst (eq_zero_of_toDeRham_eq_zero h1)

variable (M) in
/-- **`dim H¹(M; ℂ) = 2 g`**, where `g` is the dimension of the space of holomorphic 1-forms on the
compact Riemann surface `M`. The classes are those of `ω + ω̄'` for holomorphic 1-forms `ω`
and `ω'`. -/
theorem finrank_deRham_eq_two_mul : finrank ℂ (DeRhamCohomology 𝓘(ℝ, ℂ) M ℂ 1 ℂ) =
    2 * finrank ℂ (holomorphicOneForms M) := by
  -- the map `(ω, ω') ↦ [ω + ω̄']` is linear over the real numbers
  let Ψ : (holomorphicOneForms M × holomorphicOneForms M) →ₗ[ℝ]
      DeRhamCohomology 𝓘(ℝ, ℂ) M ℂ 1 ℂ :=
    { toFun := toDeRham
      map_add' := fun p q => by
        refine congrArg DeRhamCohomologyOn.mk (Subtype.ext (funext fun x => ?_))
        ext v
        simp
        ring
      map_smul' := fun r p => by
        refine congrArg DeRhamCohomologyOn.mk (Subtype.ext (funext fun x => ?_))
        ext v
        simp }
  have hΨ : Function.Bijective Ψ := by
    refine ⟨(injective_iff_map_eq_zero Ψ).2 fun p hp => eq_zero_of_toDeRham_eq_zero hp,
      fun c => ?_⟩
    obtain ⟨α, hα, h, rfl⟩ := DeRhamCohomology.exists_of_eq c
    obtain ⟨f, ω, ω', hf, hω, hω', h1⟩ := exists_eq_mvfderiv_add hα h
    have h2 : DeRhamCohomology.of ℂ hα h = DeRhamCohomology.of ℂ
        ((isHolomorphicOneForm_iff.1 hω).1.add (isHolomorphicOneForm_iff.1 hω').1.conjForm)
        (mextDeriv_add_conjForm_eq_zero hω hω') := by
      refine DeRhamCohomology.of_eq_of_iff.2 ⟨mzeroForm 𝓘(ℝ, ℂ) f,
        (contMDiffFormOn_mzeroForm_iff isOpen_univ le_rfl).2 hf.contMDiffOn, funext fun x => ?_⟩
      rw [mextDeriv_mzeroForm, h1, Pi.add_apply]
      abel
    exact ⟨(⟨ω, hω⟩, ⟨ω', hω'⟩), h2.symm⟩
  have h1 := (LinearEquiv.ofBijective Ψ hΨ).finrank_eq
  rw [finrank_prod, finrank_real_of_complex, finrank_real_of_complex] at h1
  omega

variable (M) in
/-- The same for real coefficients: `dim H¹(M; ℝ) = 2 g`. -/
theorem finrank_deRham_real_eq_two_mul : finrank ℝ (DeRhamCohomology 𝓘(ℝ, ℂ) M ℝ 1 ℝ) =
    2 * finrank ℂ (holomorphicOneForms M) :=
  (DeRhamCohomologyOn.finrank_complex isOpen_univ).symm.trans (finrank_deRham_eq_two_mul M)

/-! ### Genus zero -/

/-- **If `H¹(M; ℝ) = 0`, then the compact Riemann surface `M` has no holomorphic 1-form except
zero.** -/
theorem isHolomorphicOneForm_eq_zero_of_finrank_eq_zero
    (h : finrank ℝ (DeRhamCohomology 𝓘(ℝ, ℂ) M ℝ 1 ℝ) = 0)
    {ω : ∀ x : M, TangentSpace 𝓘(ℝ, ℂ) x [⋀^Fin 1]→L[ℝ] ℂ} (hω : IsHolomorphicOneForm ω) :
    ω = 0 := by
  rw [finrank_deRham_real_eq_two_mul] at h
  have := Module.finrank_zero_iff.1 (by lia : finrank ℂ (holomorphicOneForms M) = 0)
  exact congrArg Subtype.val (Subsingleton.elim (⟨ω, hω⟩ : holomorphicOneForms M) 0)

/-- **If `H¹(M; ℝ) = 0`, then `∂̄f = β` has a smooth solution `f`** for every smooth
`(0,1)`-form `β` on the compact Riemann surface `M`. For a complex torus this is false, see
`HodgeExamples.not_exists_dbar_eq_conjForm_dzForm`. -/
theorem exists_dbar_eq_of_finrank_eq_zero
    (h : finrank ℝ (DeRhamCohomology 𝓘(ℝ, ℂ) M ℝ 1 ℝ) = 0)
    {β : ∀ x : M, TangentSpace 𝓘(ℝ, ℂ) x [⋀^Fin 1]→L[ℝ] ℂ}
    (hβ : ContMDiffFormOn 𝓘(ℝ, ℂ) ∞ β univ) (h01 : IsZeroOne β) :
    ∃ f : M → ℂ, ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f ∧ dbar f = β := by
  obtain ⟨f, ω, hf, hω, h4⟩ := exists_dbar_add_conjForm hβ h01
  refine ⟨f, hf, funext fun x => ?_⟩
  rw [h4 x, isHolomorphicOneForm_eq_zero_of_finrank_eq_zero h hω]
  ext v
  simp

/-! ### Serre duality -/

variable (M) in
/-- **Serre duality** for the trivial line bundle on a compact Riemann surface: the pairing
`([β], ω) ↦ ∫ β ∧ ω` between the Dolbeault cohomology `H^{0,1}(M)` and the space of holomorphic
1-forms is perfect. -/
noncomputable def serreDuality :
    DolbeaultCohomology M ≃ₗ[ℂ] Module.Dual ℂ (holomorphicOneForms M) :=
  .ofBijective (Submodule.liftQ _ (wedgePairing M) (by
    rintro ⟨β, h1, h2⟩ hβ
    exact LinearMap.ext fun ω => (exists_dbar_eq_iff h1 h2).1 hβ ω.1 ω.2)) (by
    constructor
    · refine LinearMap.ker_eq_bot.1 (Submodule.ker_liftQ_eq_bot _ _ _ ?_)
      rintro ⟨β, h1, h2⟩ hβ
      exact (exists_dbar_eq_iff h1 h2).2 fun ω hω =>
        LinearMap.congr_fun (LinearMap.mem_ker.1 hβ) ⟨ω, hω⟩
    · refine LinearMap.range_eq_top.1 ?_
      rw [Submodule.range_liftQ, LinearMap.range_eq_top]
      refine LinearMap.flip_injective_iff₂.1 ((injective_iff_map_eq_zero _).2 fun ω hω => ?_)
      obtain ⟨h1, h2, -⟩ := isHolomorphicOneForm_iff.1 ω.2
      exact Subtype.ext (h2.eq_zero_of_integral_wedge (h1.of_le (by simp))
        (LinearMap.congr_fun hω ⟨conjForm ω.1, h1.conjForm, h2.conjForm⟩)))

theorem serreDuality_mk (β : zeroOneForms M) (ω : holomorphicOneForms M) :
    serreDuality M (Submodule.Quotient.mk β) ω = integral (wedge β.1 ω.1) := rfl

variable (M) in
/-- **`dim H^{0,1}(M) = g`**, the dimension of the space of holomorphic 1-forms. -/
theorem finrank_dolbeaultCohomology :
    finrank ℂ (DolbeaultCohomology M) = finrank ℂ (holomorphicOneForms M) :=
  (serreDuality M).finrank_eq.trans Subspace.dual_finrank_eq

end RiemannSurface
