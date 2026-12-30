/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Hodge.DbarPerturbation
import Geomlib.Manifold.ComplexTorus
import Mathlib.Analysis.Complex.Liouville

/-!
# The operator `∂̄ + c dz̄` on a complex torus

Let `Λ` be a lattice in `ℂ` and `c` a complex number. The theorems of
`Geomlib.Hodge.DbarPerturbation` are applied to one function and the constant form `a = c dz̄`.

* `HodgeExamples.exists_eq_character_of_dbarAdd_eq_zero`: the solutions of `∂̄f + c f dz̄ = 0` are
  multiples of the function `e^{c̄ z - c z̄}`. So there are none except zero, if this function does
  not have the periods `Λ` (`HodgeExamples.eq_zero_of_dbarAdd_eq_zero`).
* `HodgeExamples.exists_dbarAdd_eq_complexTorus`: in this case the equation `∂̄f + c f dz̄ = β` has
  a solution for all smooth `(0,1)`-forms `β`, because the adjoint equation has no solution either.
  For `c = 0` there is the obstruction `∫ β ∧ dz = 0`.
* `HodgeExamples.exists_character_ne_one`: there is such a number `c` for every lattice.
-/

open Set Filter Module RiemannSurface
open scoped Manifold Topology ComplexConjugate

/-- smooth, i.e. `C^∞` -/
local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace HodgeExamples

variable {Λ : Submodule ℤ ℂ} [DiscreteTopology Λ] {f : ComplexTorus Λ → ℂ} {c : ℂ}

/-- The operator `∂̄` on `ℂ / Λ` is that on `ℂ`, for periodic functions. -/
theorem dbar_comp_mk (hf : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f) (z : ℂ) (v : Fin 1 → ℂ) :
    dbar (f ∘ ComplexTorus.mk Λ) z v = dbar f (ComplexTorus.mk Λ z) v := by
  have h1 : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (f ∘ ComplexTorus.mk Λ) z _ :=
    ((hf.mdifferentiable (by simp) (ComplexTorus.mk Λ z)).hasMFDerivAt).comp z
      (ComplexTorus.hasMFDerivAt_mk Λ z)
  have h2 (w : ℂ) : (mvfderiv 𝓘(ℝ, ℂ) (f ∘ ComplexTorus.mk Λ) z : ℂ →L[ℝ] ℂ) w =
      (mvfderiv 𝓘(ℝ, ℂ) f (ComplexTorus.mk Λ z) : ℂ →L[ℝ] ℂ) w :=
    congrArg (fun A : ℂ →L[ℝ] ℂ => A w) h1.mfderiv
  exact congrArg₂ (fun p q : ℂ => 2⁻¹ * (p + Complex.I * q)) (h2 (v 0)) (h2 (Complex.I * v 0))

private theorem hasFDerivAt_character (c z : ℂ) :
    HasFDerivAt (fun z : ℂ => Complex.exp (c * conj z - conj c * z))
      (Complex.exp (c * conj z - conj c * z) • (c • (Complex.conjCLE : ℂ →L[ℝ] ℂ) -
        conj c • ContinuousLinearMap.id ℝ ℂ)) z :=
  ((Complex.conjCLE.hasFDerivAt.const_mul c).sub ((hasFDerivAt_id z).const_mul (conj c))).cexp

/-- `∂̄ e^{c z̄ - c̄ z} = c e^{c z̄ - c̄ z} dz̄`. -/
private theorem dbar_character (c z : ℂ) (v : Fin 1 → ℂ) :
    dbar (fun z : ℂ => Complex.exp (c * conj z - conj c * z)) z v =
      c * Complex.exp (c * conj z - conj c * z) * conj (v 0) := by
  have h2 (w : ℂ) : (mvfderiv 𝓘(ℝ, ℂ) (fun z : ℂ => Complex.exp (c * conj z - conj c * z)) z :
      ℂ →L[ℝ] ℂ) w = Complex.exp (c * conj z - conj c * z) * (c * conj w - conj c * w) :=
    congrArg (fun A : ℂ →L[ℝ] ℂ => A w) (hasFDerivAt_character c z).hasMFDerivAt.mfderiv
  refine (congrArg₂ (fun p q : ℂ => 2⁻¹ * (p + Complex.I * q)) (h2 (v 0))
    (h2 (Complex.I * v 0))).trans ?_
  rw [map_mul, Complex.conj_I]
  linear_combination (-Complex.exp (c * conj z - conj c * z) * (c * conj (v 0) + conj c * v 0) / 2)
    * Complex.I_mul_I

/-- `e^{c z̄ - c̄ z}` has absolute value 1. -/
private theorem norm_character (c z : ℂ) : ‖Complex.exp (c * conj z - conj c * z)‖ = 1 := by
  rw [Complex.norm_exp]
  simp [mul_comm]

/-- **The solutions of `∂̄f + c f dz̄ = 0` on `ℂ / Λ`** are multiples of `e^{c̄ z - c z̄}`. The
product of `f` with `e^{c z̄ - c̄ z}` is a bounded holomorphic function on `ℂ`, so it is
constant. -/
theorem exists_eq_character_of_dbarAdd_eq_zero [IsZLattice ℝ Λ]
    (hf : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f)
    (h : ∀ x, dbar f x = -(c * f x) • conjForm (ComplexTorus.dzForm Λ) x) :
    ∃ k : ℂ, ∀ z, f (ComplexTorus.mk Λ z) = k * Complex.exp (conj c * z - c * conj z) := by
  let E (z : ℂ) : ℂ := Complex.exp (c * conj z - conj c * z)
  let F (z : ℂ) : ℂ := f (ComplexTorus.mk Λ z)
  have hE (z : ℂ) : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) E z :=
    (hasFDerivAt_character c z).differentiableAt.mdifferentiableAt
  have hF (z : ℂ) : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) F z :=
    (ComplexTorus.contMDiff_iff_comp_mk.1 hf).mdifferentiable (by simp) z
  have h1 : Differentiable ℂ fun z => E z * F z := fun z => by
    refine ((dbar_eq_zero_iff ((hE z).mul (hF z))).1 ?_).differentiableAt
    refine ContinuousAlternatingMap.ext fun (v : Fin 1 → ℂ) => ?_
    have h2 : dbar F z v = -(c * F z) * conj (v 0) :=
      (dbar_comp_mk hf z v).trans (DFunLike.congr_fun (h (ComplexTorus.mk Λ z)) v)
    refine (DFunLike.congr_fun (dbar_mul (hE z) (hF z)) v).trans ?_
    change E z * dbar F z v + F z * dbar E z v = 0
    rw [h2, dbar_character c z v]
    ring
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuous.continuousOn
  obtain ⟨k, hk⟩ := h1.exists_const_forall_eq_of_bounded (isBounded_iff_forall_norm_le.2
    ⟨C, forall_mem_range.2 fun z => by
      rw [norm_mul, norm_character, one_mul]; exact hC _ (mem_univ _)⟩)
  refine ⟨k, fun z => ?_⟩
  rw [← hk z, mul_right_comm, ← Complex.exp_add]
  simp [F]

/-- **`∂̄ + c dz̄` is injective on `ℂ / Λ`** if the function `e^{c̄ z - c z̄}` does not have the
periods `Λ`. -/
theorem eq_zero_of_dbarAdd_eq_zero [IsZLattice ℝ Λ]
    (hc : ∃ l ∈ Λ, Complex.exp (conj c * l - c * conj l) ≠ 1)
    (hf : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f)
    (h : ∀ x, dbar f x = -(c * f x) • conjForm (ComplexTorus.dzForm Λ) x) : f = 0 := by
  obtain ⟨k, hk⟩ := exists_eq_character_of_dbarAdd_eq_zero hf h
  obtain ⟨l, hl, h1⟩ := hc
  have h2 := hk (l + 0)
  rw [ComplexTorus.mk_add_left hl, hk 0] at h2
  have h3 : k = 0 := by
    by_contra h3
    simp only [add_zero, map_zero, mul_zero, sub_zero, Complex.exp_zero, mul_one] at h2
    exact h1 (mul_left_cancel₀ h3 (h2.symm.trans (mul_one k).symm))
  funext x
  obtain ⟨z, rfl⟩ := ComplexTorus.mk_surjective Λ x
  rw [hk, h3, zero_mul, Pi.zero_apply]

/-- The coefficient of a smooth form on `ℂ / Λ` is a smooth function. -/
private theorem contMDiff_coefficient
    {w : ∀ x : ComplexTorus Λ, TangentSpace 𝓘(ℝ, ℂ) x [⋀^Fin 1]→L[ℝ] ℂ}
    (hw : ContMDiffFormOn 𝓘(ℝ, ℂ) ∞ w univ) :
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ fun x => w x ![(1 : ℂ)] := fun x => by
  have hx := mem_chart_source ℂ x
  have h1 := hw.contDiffAt isOpen_univ (isSmoothChart_chartAt x) hx (mem_univ x)
  have h2 : ContDiffAt ℝ ∞ (fun y => formInChart 𝓘(ℝ, ℂ) (chartAt ℂ x) w y ![(1 : ℂ)])
      (chartAt ℂ x x) :=
    (ContinuousAlternatingMap.apply ℝ ℂ ℂ ![(1 : ℂ)]).contDiff.contDiffAt.comp _ h1
  refine (h2.contMDiffAt.comp x (contMDiffAt_of_mem_maximalAtlas
    (IsManifold.chart_mem_maximalAtlas x) hx)).congr_of_eventuallyEq
      (eventually_of_mem ((chartAt ℂ x).open_source.mem_nhds hx) fun p hp => ?_)
  refine Eq.trans ?_ (ComplexTorus.formInChart_chartAt Λ w x (chartAt ℂ x p) _).symm
  rw [← ComplexTorus.chartAt_symm_apply Λ x, (chartAt ℂ x).left_inv hp]
  rfl

/-- **The adjoint equation** `dw = c dz̄ ∧ w` for `w = g dz` is `∂̄g = c g dz̄`. -/
private theorem dbar_coefficient
    {w : ∀ x : ComplexTorus Λ, TangentSpace 𝓘(ℝ, ℂ) x [⋀^Fin 1]→L[ℝ] ℂ}
    (hw : ContMDiffFormOn 𝓘(ℝ, ℂ) ∞ w univ) (hw' : IsOneZero w) {x : ComplexTorus Λ}
    (h : mextDeriv 𝓘(ℝ, ℂ) w x = wedge (fun x => c • conjForm (ComplexTorus.dzForm Λ) x) w x) :
    dbar (fun x => w x ![(1 : ℂ)]) x =
      (c * w x ![(1 : ℂ)]) • conjForm (ComplexTorus.dzForm Λ) x := by
  have hdz := isHolomorphicOneForm_iff.1 (ComplexTorus.isHolomorphicOneForm_dzForm Λ)
  let g (x : ComplexTorus Λ) : ℂ := w x ![(1 : ℂ)]
  have h1 : w = fun x => g x • ComplexTorus.dzForm Λ x := funext fun x => by
    refine oneForm_ext (α := w x) (β := (g x • dz : ℂ [⋀^Fin 1]→L[ℝ] ℂ)) (mul_one _).symm ?_
    have h3 := hw' x (1 : ℂ)
    rw [tangentI_apply, mul_one] at h3
    exact h3.trans (mul_comm _ _)
  have h2 : mextDeriv 𝓘(ℝ, ℂ) w x = wedge (dbar g) (ComplexTorus.dzForm Λ) x := by
    rw [h1, mextDeriv_smul_complex ((contMDiff_coefficient hw).mdifferentiable (by simp) x)
      (hdz.1.mdifferentiableFormAt isOpen_univ (by simp) (mem_univ x)), hdz.2.2, smul_zero,
      add_zero, wedge_mvfderiv hdz.2.1]
  -- the values of the two sides on `(1, i)`
  have h3 := (wedge_apply _ _ x _).symm.trans
    ((DFunLike.congr_fun (h2.symm.trans h) ![(1 : ℂ), Complex.I]).trans (wedge_apply _ _ x _))
  have h4 := isZeroOne_dbar g x (1 : ℂ)
  have h5 := hw' x (1 : ℂ)
  rw [tangentI_apply, mul_one] at h4 h5
  change dbar g x ![(1 : ℂ)] * Complex.I - dbar g x ![Complex.I] * 1 =
    c * conj (1 : ℂ) * w x ![Complex.I] - c * conj Complex.I * w x ![(1 : ℂ)] at h3
  rw [h4, h5, map_one, Complex.conj_I] at h3
  have h6 : dbar g x ![(1 : ℂ)] = c * g x := by
    have h7 : 2 * Complex.I * (dbar g x ![(1 : ℂ)] - c * g x) = 0 := by
      linear_combination h3
    exact sub_eq_zero.1 ((mul_eq_zero.1 h7).resolve_left (by simp))
  refine oneForm_ext (α := dbar g x) (β := ((c * g x) • dzbar : ℂ [⋀^Fin 1]→L[ℝ] ℂ)) ?_ ?_
  · exact h6.trans (by simp)
  · exact (h4.trans (congrArg (-Complex.I * ·) h6)).trans (by simp [mul_comm])

/-- **The equation `∂̄f + c f dz̄ = β` has a solution on `ℂ / Λ`** for all smooth `(0,1)`-forms `β`,
if the function `e^{c̄ z - c z̄}` does not have the periods `Λ`. For `c = 0` this is wrong, see
`HodgeExamples.not_exists_dbar_eq_conjForm_dzForm`. -/
theorem exists_dbarAdd_eq_complexTorus [IsZLattice ℝ Λ]
    (hc : ∃ l ∈ Λ, Complex.exp (conj c * l - c * conj l) ≠ 1)
    {β : ∀ x : ComplexTorus Λ, TangentSpace 𝓘(ℝ, ℂ) x [⋀^Fin 1]→L[ℝ] ℂ}
    (hβ : ContMDiffFormOn 𝓘(ℝ, ℂ) ∞ β univ) (hβ' : IsZeroOne β) :
    ∃ f : ComplexTorus Λ → ℂ, ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f ∧
      ∀ x, dbar f x + (c * f x) • conjForm (ComplexTorus.dzForm Λ) x = β x := by
  have hdz := isHolomorphicOneForm_iff.1 (ComplexTorus.isHolomorphicOneForm_dzForm Λ)
  let a : Fin 1 → Fin 1 → ∀ x : ComplexTorus Λ, TangentSpace 𝓘(ℝ, ℂ) x [⋀^Fin 1]→L[ℝ] ℂ :=
    fun _ _ x => c • conjForm (ComplexTorus.dzForm Λ) x
  have ha : ∀ i j, ContMDiffFormOn 𝓘(ℝ, ℂ) ∞ (a i j) univ := fun _ _ =>
    hdz.1.conjForm.smul_complex le_rfl contMDiffOn_const
  have ha' : ∀ i j, IsZeroOne (a i j) := fun _ _ x v => by
    have h1 := hdz.2.1.conjForm x v
    simp only [a, _root_.smul_apply, smul_eq_mul, h1]
    ring
  obtain ⟨F, hF, h1⟩ := (exists_dbarAdd_eq_iff ha ha' (β := fun _ : Fin 1 => β) (fun _ => hβ)
    fun _ => hβ').2 fun w hw hw' hdw => by
      have h2 := eq_zero_of_dbarAdd_eq_zero (c := -c) ?_ (contMDiff_coefficient (hw 0)) fun x => ?_
      · have h4 : w 0 = 0 := funext fun x => by
          have h5 : w 0 x ![(1 : ℂ)] = 0 := congrFun h2 x
          have h6 := hw' 0 x (1 : ℂ)
          rw [h5, mul_zero, tangentI_apply, mul_one] at h6
          exact oneForm_ext (α := w 0 x) (β := 0) h5 h6
        have h5 : wedge β (w 0) = fun _ => 0 :=
          funext fun x => ContinuousAlternatingMap.ext fun v => by simp [h4, wedge_apply]
        rw [Fin.sum_univ_one, h5]
        simpa using integral_smul (M := ComplexTorus Λ) 0 fun _ => 0
      · obtain ⟨l, hl, h3⟩ := hc
        refine ⟨l, hl, fun h4 => h3 ?_⟩
        rw [← inv_inj, inv_one, ← Complex.exp_neg, ← h4]
        congr 1
        rw [map_neg]
        ring
      · rw [neg_mul, neg_neg]
        exact dbar_coefficient (hw 0) (hw' 0) ((hdw 0 x).trans (Fin.sum_univ_one _))
  refine ⟨F 0, hF 0, fun x => ?_⟩
  have h2 := congrFun (congrFun h1 0) x
  rw [dbarAdd, Fin.sum_univ_one] at h2
  rw [← h2, mul_comm, mul_smul]

/-- **For every lattice there is a number `c` that satisfies the hypothesis**: for `l ∈ Λ`, `l ≠ 0`,
take `c = i π l / (2 |l|²)`. Then `e^{c̄ l - c l̄} = e^{-iπ} = -1`. -/
theorem exists_character_ne_one [IsZLattice ℝ Λ] :
    ∃ c : ℂ, ∃ l ∈ Λ, Complex.exp (conj c * l - c * conj l) ≠ 1 := by
  obtain ⟨l, hl, h0⟩ : ∃ l ∈ Λ, l ≠ 0 := by
    by_contra! h
    have h1 : Submodule.span ℝ (Λ : Set ℂ) = ⊥ := Submodule.span_eq_bot.2 h
    rw [IsZLattice.span_top] at h1
    exact top_ne_bot h1
  have h1 : l * conj l ≠ 0 := mul_ne_zero h0 (by simpa using h0)
  refine ⟨Complex.I * Real.pi / (2 * conj l), l, hl, ?_⟩
  have h2 : conj (Complex.I * Real.pi / (2 * conj l)) * l -
      Complex.I * Real.pi / (2 * conj l) * conj l = -(Real.pi * Complex.I) := by
    have h3 : conj l ≠ 0 := right_ne_zero_of_mul h1
    simp only [map_div₀, map_mul, Complex.conj_I, Complex.conj_ofReal, Complex.conj_conj,
      map_ofNat]
    field_simp
    ring
  rw [h2, Complex.exp_neg, Complex.exp_pi_mul_I]
  norm_num

end HodgeExamples
