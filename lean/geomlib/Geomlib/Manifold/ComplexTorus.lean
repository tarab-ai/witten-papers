/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Manifold.ComplexCurve
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Geometry.Manifold.Complex
import Mathlib.Geometry.Manifold.Instances.Quotient
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Complex tori of dimension 1

* `ComplexTorus Λ`: the quotient `ℂ / Λ` by a lattice `Λ`, with the structure of a complex manifold
  that Mathlib gives to quotients. It is compact, connected and a Hausdorff space.
* `ComplexTorus.hasMFDerivAt_mk`: the derivative of the projection `ℂ → ℂ / Λ` is the identity of
  `ℂ`, and `ComplexTorus.contMDiff_iff_comp_mk`: the smooth functions on `ℂ / Λ` are the smooth
  periodic functions on `ℂ`.
* `ComplexTorus.dzForm`: the holomorphic form `dz`, and
  `RiemannSurface.IsHolomorphicOneForm.exists_eq_smul_dzForm`: **every holomorphic 1-form on `ℂ / Λ`
  is `c dz` with a number `c`**.
* `ComplexTorus.diffeomorphCircleProd`: the torus `ℂ / (2π ℤ + 2π i ℤ)` is diffeomorphic to the
  product of two circles.
-/

open Set Filter Topology Module
open RiemannSurface
open scoped Manifold

/-- smooth, i.e. `C^∞` -/
local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

/-- **The complex torus `ℂ / Λ`** for a lattice `Λ` in `ℂ`. Its structure of a complex manifold is
the one of Mathlib on the quotient of a manifold by a group. -/
abbrev ComplexTorus (Λ : Submodule ℤ ℂ) : Type := AddAction.orbitRel.Quotient Λ ℂ

namespace ComplexTorus

variable (Λ : Submodule ℤ ℂ)

/-- The projection `ℂ → ℂ / Λ`. -/
def mk (z : ℂ) : ComplexTorus Λ := Quotient.mk _ z

variable {Λ} in
theorem mk_eq_mk_iff {z w : ℂ} : mk Λ z = mk Λ w ↔ ∃ l ∈ Λ, z = l + w := by
  refine Quotient.eq.trans ⟨?_, ?_⟩
  · rintro ⟨l, hl⟩
    exact ⟨l, l.2, hl.symm⟩
  · rintro ⟨l, hl, h⟩
    exact ⟨⟨l, hl⟩, h.symm⟩

variable {Λ} in
theorem mk_add_left {l : ℂ} (hl : l ∈ Λ) (z : ℂ) : mk Λ (l + z) = mk Λ z :=
  mk_eq_mk_iff.2 ⟨l, hl, rfl⟩

theorem mk_surjective : Function.Surjective (mk Λ) := Quotient.mk_surjective

theorem continuous_mk : Continuous (mk Λ) := continuous_quotient_mk'

instance contMDiffConstVAdd : ContMDiffConstVAdd 𝓘(ℂ, ℂ) 1 Λ ℂ where
  contMDiff_const_vadd _ := (contDiff_const.add contDiff_id).contMDiff

instance : ConnectedSpace (ComplexTorus Λ) :=
  (mk_surjective Λ).connectedSpace (continuous_mk Λ)

variable [DiscreteTopology Λ]

instance properlyDiscontinuousVAdd : ProperlyDiscontinuousVAdd Λ ℂ :=
  Λ.toAddSubgroup.properlyDiscontinuousVAdd_of_tendsto_cofinite
    (AddSubgroup.tendsto_coe_cofinite_of_isDiscrete Λ.toAddSubgroup ⟨inferInstance⟩)

/-- The complex torus is compact. -/
instance [IsZLattice ℝ Λ] : CompactSpace (ComplexTorus Λ) := by
  let b := (Free.chooseBasis ℤ Λ).ofZLatticeBasis ℝ Λ
  have h1 := (ZSpan.fundamentalDomain_isBounded b).isCompact_closure
  refine ⟨(h1.image (continuous_mk Λ)).of_isClosed_subset isClosed_univ fun x _ => ?_⟩
  obtain ⟨z, rfl⟩ := mk_surjective Λ x
  refine ⟨ZSpan.fract b z, subset_closure (ZSpan.fract_mem_fundamentalDomain b z), ?_⟩
  have h2 : (ZSpan.floor b z : ℂ) ∈ Λ :=
    (Basis.ofZLatticeBasis_span ℝ Λ (Free.chooseBasis ℤ Λ)).le (ZSpan.floor b z).2
  exact mk_eq_mk_iff.2 ⟨-(ZSpan.floor b z : ℂ), neg_mem h2, by rw [ZSpan.fract]; abel⟩

example [IsZLattice ℝ Λ] : T2Space (ComplexTorus Λ) := inferInstance

example : IsManifold 𝓘(ℂ, ℂ) 1 (ComplexTorus Λ) := inferInstance

/-- In every preferred chart the projection is the inverse of the chart. -/
theorem chartAt_symm_apply (x : ComplexTorus Λ) (y : ℂ) : (chartAt ℂ x).symm y = mk Λ y :=
  congrFun (IsLocalHomeomorph.localInverseAt_symm _ _) y

/-- **The derivative of the projection** `ℂ → ℂ / Λ` is the identity: the tangent spaces of `ℂ / Λ`
are identified with `ℂ`, by the preferred charts, and the changes of these charts are locally
translations. -/
theorem hasMFDerivAt_mk (y : ℂ) :
    HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (mk Λ) y (ContinuousLinearMap.id ℝ ℂ) := by
  refine ⟨(continuous_mk Λ).continuousAt, ?_⟩
  have hx := mem_chart_source ℂ (mk Λ y)
  have hy := (chartAt ℂ (mk Λ y)).map_source hx
  -- the chart at the point `mk y` is a translation of the chart at `y`
  obtain ⟨l, hl, h1⟩ : ∃ l ∈ Λ, chartAt ℂ (mk Λ y) (mk Λ y) = l + y := by
    refine mk_eq_mk_iff.1 ?_
    rw [← chartAt_symm_apply, (chartAt ℂ (mk Λ y)).left_inv hx]
  have h2 : ∀ᶠ z in 𝓝 y, chartAt ℂ (mk Λ y) (mk Λ z) = l + z := by
    have h3 : ∀ᶠ z in 𝓝 y, l + z ∈ (chartAt ℂ (mk Λ y)).target :=
      (continuous_const.add continuous_id).continuousAt.eventually_mem
        ((chartAt ℂ (mk Λ y)).open_target.mem_nhds (by rw [h1] at hy; exact hy))
    filter_upwards [h3] with z hz
    have h4 := (chartAt ℂ (mk Λ y)).right_inv hz
    rwa [chartAt_symm_apply, mk_add_left hl] at h4
  refine HasFDerivAt.hasFDerivWithinAt ?_
  exact ((hasFDerivAt_id y).const_add l).congr_of_eventuallyEq h2

/-- The projection `ℂ → ℂ / Λ` is smooth. -/
theorem contMDiff_mk : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (mk Λ) := by
  intro y
  have hx := mem_chart_source ℂ (mk Λ y)
  have hy := (chartAt ℂ (mk Λ y)).map_source hx
  obtain ⟨l, hl, h1⟩ : ∃ l ∈ Λ, chartAt ℂ (mk Λ y) (mk Λ y) = l + y := by
    refine mk_eq_mk_iff.1 ?_
    rw [← chartAt_symm_apply, (chartAt ℂ (mk Λ y)).left_inv hx]
  rw [h1] at hy
  have h2 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (chartAt ℂ (mk Λ y)).symm (l + y) :=
    (contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (mk Λ y))).contMDiffAt
      ((chartAt ℂ (mk Λ y)).open_target.mem_nhds hy)
  rw [show ((chartAt ℂ (mk Λ y)).symm : ℂ → ComplexTorus Λ) = mk Λ from
    funext (chartAt_symm_apply Λ _)] at h2
  have h3 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (fun z : ℂ => l + z) y :=
    (contDiff_const.add contDiff_id).contMDiff.contMDiffAt
  exact (h2.comp y h3).congr_of_eventuallyEq (Eventually.of_forall fun z => (mk_add_left hl z).symm)

variable {Λ} in
/-- A function on `ℂ / Λ` is smooth if and only if it is smooth as a periodic function on `ℂ`. -/
theorem contMDiff_iff_comp_mk {E H N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace N] [ChartedSpace H N]
    {f : ComplexTorus Λ → N} :
    ContMDiff 𝓘(ℝ, ℂ) I ∞ f ↔ ContMDiff 𝓘(ℝ, ℂ) I ∞ (f ∘ mk Λ) := by
  refine ⟨fun h => h.comp (contMDiff_mk Λ), fun h x => ?_⟩
  have hx := mem_chart_source ℂ x
  have h1 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (chartAt ℂ x) x :=
    contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas x) hx
  refine ((h (chartAt ℂ x x)).comp x h1).congr_of_eventuallyEq
    (eventually_of_mem ((chartAt ℂ x).open_source.mem_nhds hx) fun p hp => ?_)
  rw [Function.comp_apply, Function.comp_apply, ← chartAt_symm_apply Λ x, (chartAt ℂ x).left_inv hp]

/-- A form on `ℂ / Λ` in a preferred chart: the values are the same. -/
theorem formInChart_chartAt {n : ℕ}
    (γ : ∀ x : ComplexTorus Λ, TangentSpace 𝓘(ℝ, ℂ) x [⋀^Fin n]→L[ℝ] ℂ) (x : ComplexTorus Λ) (y : ℂ)
    (v : Fin n → ℂ) :
    formInChart 𝓘(ℝ, ℂ) (chartAt ℂ x) γ y v = γ (mk Λ y) v := by
  have h1 : ((chartAt ℂ x).symm : ℂ → ComplexTorus Λ) = mk Λ := funext (chartAt_symm_apply Λ x)
  have h2 (w : ℂ) : (chartDerivSymm 𝓘(ℝ, ℂ) (chartAt ℂ x) y w : ℂ) = w :=
    (congrArg (fun f : ℂ → ComplexTorus Λ => (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f y : ℂ →L[ℝ] ℂ) w) h1).trans
      (congrArg (fun A : ℂ →L[ℝ] ℂ => A w) (hasMFDerivAt_mk Λ y).mfderiv)
  let G : ComplexTorus Λ → ℂ [⋀^Fin n]→L[ℝ] ℂ := γ
  exact congrArg₂ (fun (p : ComplexTorus Λ) (u : Fin n → ℂ) => G p u) (chartAt_symm_apply Λ x y)
    (funext fun i => h2 (v i))

/-- **The form `dz` on `ℂ / Λ`.** In the identification of the tangent spaces with `ℂ` it is the
identity. -/
noncomputable def dzForm (x : ComplexTorus Λ) : TangentSpace 𝓘(ℝ, ℂ) x [⋀^Fin 1]→L[ℝ] ℂ :=
  dz

theorem isHolomorphicOneForm_dzForm : IsHolomorphicOneForm (dzForm Λ) := by
  rintro _ ⟨q, rfl⟩
  refine ⟨fun _ => 1, differentiableOn_const 1, fun z _ => ?_⟩
  ext v
  refine (formInChart_chartAt Λ (dzForm Λ) q z v).trans ?_
  rw [one_smul]
  rfl

variable {Λ} in
/-- The holomorphic 1-forms on `ℂ / Λ` are the multiples of `dz`. -/
theorem _root_.RiemannSurface.IsHolomorphicOneForm.exists_eq_smul_dzForm [IsZLattice ℝ Λ]
    {ω : ∀ x : ComplexTorus Λ, TangentSpace 𝓘(ℝ, ℂ) x [⋀^Fin 1]→L[ℝ] ℂ}
    (h : IsHolomorphicOneForm ω) : ∃ c : ℂ, ω = c • dzForm Λ := by
  let G : ComplexTorus Λ → ℂ [⋀^Fin 1]→L[ℝ] ℂ := ω
  have h1 (x : ComplexTorus Λ) : ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (chartAt ℂ x).target ∧
      ∀ p ∈ (chartAt ℂ x).source, G p = g (chartAt ℂ x p) • dz := by
    obtain ⟨g, hg, h2⟩ := h _ (chart_mem_atlas ℂ x)
    refine ⟨g, hg, fun p hp => ?_⟩
    rw [← h2 _ ((chartAt ℂ x).map_source hp)]
    ext v
    rw [formInChart_chartAt Λ ω x, ← chartAt_symm_apply Λ x, (chartAt ℂ x).left_inv hp]
    rfl
  -- the coefficient of `ω` is a holomorphic function on a compact connected manifold
  have hf : MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) fun x => G x ![1] := by
    intro x
    obtain ⟨g, hg, h2⟩ := h1 x
    have hx := mem_chart_source ℂ x
    have h3 : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (g ∘ chartAt ℂ x) x :=
      ((hg.differentiableAt ((chartAt ℂ x).open_target.mem_nhds
        ((chartAt ℂ x).map_source hx))).mdifferentiableAt).comp x
        ((contMDiffAt_of_mem_maximalAtlas (n := 1) (IsManifold.chart_mem_maximalAtlas x)
          hx).mdifferentiableAt one_ne_zero)
    refine h3.congr_of_eventuallyEq (eventually_of_mem ((chartAt ℂ x).open_source.mem_nhds hx)
      fun p hp => ?_)
    simp [h2 p hp]
  obtain ⟨c, hc⟩ := hf.exists_eq_const_of_compactSpace
  refine ⟨c, funext fun x => ?_⟩
  obtain ⟨g, -, h2⟩ := h1 x
  have h3 := h2 x (mem_chart_source ℂ x)
  have h4 : g (chartAt ℂ x x) = c := by
    have h5 := congrFun hc x
    simpa [h3] using h5
  rw [h4] at h3
  exact h3

theorem dzForm_ne_zero : dzForm Λ ≠ 0 := fun h => by
  have h1 := DFunLike.congr_fun (congrFun h (mk Λ 0)) ![(1 : ℂ)]
  exact one_ne_zero (α := ℂ) h1

/-! ### The product of two circles -/

/-- The lattice `2π ℤ + 2π i ℤ`. -/
noncomputable def squareLattice : Submodule ℤ ℂ :=
  Submodule.span ℤ (range (Complex.basisOneI.map
    (LinearEquiv.smulOfNeZero ℝ ℂ (2 * Real.pi) Real.two_pi_pos.ne')))

theorem mem_squareLattice_iff {z : ℂ} :
    z ∈ squareLattice ↔ ∃ m n : ℤ, z = (2 * Real.pi) • (m + n * Complex.I : ℂ) := by
  refine (Submodule.mem_span_range_iff_exists_fun ℤ).trans ⟨?_, ?_⟩
  · rintro ⟨c, rfl⟩
    refine ⟨c 0, c 1, ?_⟩
    simp [Fin.sum_univ_two]
    ring
  · rintro ⟨m, n, rfl⟩
    refine ⟨![m, n], ?_⟩
    simp [Fin.sum_univ_two]
    ring

instance : DiscreteTopology squareLattice :=
  inferInstanceAs (DiscreteTopology (Submodule.span ℤ (range (Complex.basisOneI.map
    (LinearEquiv.smulOfNeZero ℝ ℂ (2 * Real.pi) Real.two_pi_pos.ne')))))

instance : IsZLattice ℝ squareLattice :=
  inferInstanceAs (IsZLattice ℝ (Submodule.span ℤ (range (Complex.basisOneI.map
    (LinearEquiv.smulOfNeZero ℝ ℂ (2 * Real.pi) Real.two_pi_pos.ne')))))

/-- The map `x + i y ↦ (e^{ix}, e^{iy})`. -/
noncomputable def expProd (z : ℂ) : Circle × Circle := (Circle.exp z.re, Circle.exp z.im)

theorem expProd_eq_iff {z w : ℂ} : expProd z = expProd w ↔ ∃ l ∈ squareLattice, z = l + w := by
  rw [expProd, expProd, Prod.mk.injEq, Circle.exp_eq_exp, Circle.exp_eq_exp]
  constructor
  · rintro ⟨⟨m, hm⟩, n, hn⟩
    refine ⟨_, mem_squareLattice_iff.2 ⟨m, n, rfl⟩, Complex.ext ?_ ?_⟩
    · simp [hm]
      ring
    · simp [hn]
      ring
  · rintro ⟨l, hl, rfl⟩
    obtain ⟨m, n, rfl⟩ := mem_squareLattice_iff.1 hl
    refine ⟨⟨m, ?_⟩, n, ?_⟩
    · simp
      ring
    · simp
      ring

theorem contMDiff_expProd : ContMDiff 𝓘(ℝ, ℂ) ((𝓡 1).prod (𝓡 1)) ∞ expProd :=
  (contMDiff_circleExp.comp Complex.reCLM.contDiff.contMDiff).prodMk
    (contMDiff_circleExp.comp Complex.imCLM.contDiff.contMDiff)

/-- The angle, measured from `s`, is a smooth function near `e^{is}`. -/
private theorem contMDiffAt_arg (s : ℝ) : ContMDiffAt (𝓡 1) 𝓘(ℝ, ℝ) ∞
    (fun z : Circle => s + Complex.arg (z * Circle.exp (-s) : Circle)) (Circle.exp s) := by
  have : Fact (finrank ℝ ℂ = 1 + 1) := finrank_real_complex_fact'
  have h1 : ContMDiffAt (𝓡 1) 𝓘(ℝ, ℂ) ∞ (fun z : Circle => ((z * Circle.exp (-s) : Circle) : ℂ))
      (Circle.exp s) :=
    ((contMDiff_coe_sphere (E := ℂ) (n := 1)).comp
      (contMDiff_mul_right (I := 𝓡 1) (a := Circle.exp (-s)))).contMDiffAt
  have h2 : ((Circle.exp s * Circle.exp (-s) : Circle) : ℂ) = 1 := by
    rw [← Circle.exp_add, add_neg_cancel, Circle.exp_zero, Circle.coe_one]
  have h3 : ContDiffAt ℝ ∞ Complex.log ((Circle.exp s * Circle.exp (-s) : Circle) : ℂ) := by
    rw [h2]
    exact (Complex.contDiffAt_log Complex.one_mem_slitPlane).restrict_scalars ℝ
  have h4 : ContDiff ℝ ∞ fun w : ℂ => s + w.im := contDiff_const.add Complex.imCLM.contDiff
  refine (h4.contMDiff.contMDiffAt.comp _ (ContMDiffAt.comp (Circle.exp s) h3.contMDiffAt
    h1)).congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)
  rw [Function.comp_apply, Function.comp_apply, Complex.log_im]

/-- The map of `ℂ / (2π ℤ + 2π i ℤ)` to the product of two circles. -/
noncomputable def toCircleProd : ComplexTorus squareLattice → Circle × Circle :=
  Quotient.lift expProd fun _ _ h => expProd_eq_iff.2 (mk_eq_mk_iff.1 (Quotient.sound h))

@[simp]
theorem toCircleProd_mk (z : ℂ) : toCircleProd (mk _ z) = expProd z := rfl

/-- The inverse map, by means of the angles measured from `s` and `t`. -/
private noncomputable def ofCircleProd (s t : ℝ) (p : Circle × Circle) :
    ComplexTorus squareLattice :=
  mk _ (((s + Complex.arg (p.1 * Circle.exp (-s) : Circle) : ℝ) : ℂ) +
    ((t + Complex.arg (p.2 * Circle.exp (-t) : Circle) : ℝ) : ℂ) * Complex.I)

private theorem toCircleProd_ofCircleProd (s t : ℝ) (p : Circle × Circle) :
    toCircleProd (ofCircleProd s t p) = p := by
  have h (s : ℝ) (z : Circle) :
      Circle.exp (s + Complex.arg (z * Circle.exp (-s) : Circle)) = z := by
    rw [Circle.exp_add, Circle.exp_arg, mul_left_comm, ← Circle.exp_add, add_neg_cancel,
      Circle.exp_zero, mul_one]
  rw [ofCircleProd, toCircleProd_mk, expProd]
  refine Prod.ext ?_ ?_
  · simpa using h s p.1
  · simpa using h t p.2

theorem bijective_toCircleProd : Function.Bijective toCircleProd := by
  refine ⟨fun x y h => ?_, fun p => ⟨_, toCircleProd_ofCircleProd 0 0 p⟩⟩
  obtain ⟨z, rfl⟩ := mk_surjective _ x
  obtain ⟨w, rfl⟩ := mk_surjective _ y
  exact mk_eq_mk_iff.2 (expProd_eq_iff.1 h)

/-- **The torus `ℂ / (2π ℤ + 2π i ℤ)` is diffeomorphic to the product of two circles.** -/
noncomputable def diffeomorphCircleProd :
    ComplexTorus squareLattice ≃ₘ^∞⟮𝓘(ℝ, ℂ), (𝓡 1).prod (𝓡 1)⟯ Circle × Circle where
  toEquiv := .ofBijective toCircleProd bijective_toCircleProd
  contMDiff_toFun := contMDiff_iff_comp_mk.2 contMDiff_expProd
  contMDiff_invFun := by
    intro p
    obtain ⟨x, rfl⟩ := bijective_toCircleProd.2 p
    obtain ⟨z, rfl⟩ := mk_surjective _ x
    have h1 : ((Equiv.ofBijective toCircleProd bijective_toCircleProd).symm :
        Circle × Circle → ComplexTorus squareLattice) = ofCircleProd z.re z.im := funext fun q =>
      (Equiv.symm_apply_eq _).2 (toCircleProd_ofCircleProd _ _ q).symm
    refine ContMDiffAt.congr_of_eventuallyEq (f := ofCircleProd z.re z.im) ?_ (.of_eq h1)
    refine (contMDiff_mk _).contMDiffAt.comp _ ?_
    have h2 := ContMDiffAt.comp (expProd z) (contMDiffAt_arg z.re)
      (contMDiffAt_fst (I := 𝓡 1) (J := 𝓡 1))
    have h3 := ContMDiffAt.comp (expProd z) (contMDiffAt_arg z.im)
      (contMDiffAt_snd (I := 𝓡 1) (J := 𝓡 1))
    have h4 : ContDiff ℝ ∞ fun w : ℝ × ℝ => (w.1 : ℂ) + (w.2 : ℂ) * Complex.I :=
      (Complex.ofRealCLM.contDiff.comp contDiff_fst).add
        ((Complex.ofRealCLM.contDiff.comp contDiff_snd).mul contDiff_const)
    exact h4.contMDiff.contMDiffAt.comp _ (h2.prodMk_space h3)

end ComplexTorus
