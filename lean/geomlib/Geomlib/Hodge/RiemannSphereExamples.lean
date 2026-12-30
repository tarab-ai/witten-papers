/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Hodge.RiemannRochExamples
import Geomlib.Manifold.RiemannSphereDiffeo

/-!
# Examples on the Riemann sphere

The Riemann sphere `OnePoint ℂ` is the compact connected Riemann surface of genus 0. The theorems of
this library with the hypothesis `g = 0` apply to it.

* `RiemannSphere.finrank_holomorphicOneForms`: **the genus is 0.**
* `RiemannSphere.finrank_sections_tangentLine`: there are three independent holomorphic vector
  fields, and no holomorphic quadratic differential except zero.
* `RiemannSphere.exists_dbar_trivialBundle_and_not_tangentHom`: the equation `∂̄f = β` with values
  in `ℂ²` has always a solution, with values in `Hom(T, ℂ²)` not always.
* `RiemannSphere.finrank_deRham_one`, `RiemannSphere.exists_dbar_eq`: `H¹ = 0`, and every smooth
  `(0,1)`-form is `∂̄f`. Here we use the diffeomorphism with the unit sphere of `ℝ³`
  (`RiemannSphere.diffeomorphSphere`).
* `RiemannSphere.finrank_sections_twist`: `h⁰(O(D)) = deg D + 1` for `deg D ≥ -1`.
* `RiemannSphere.mem_sections_twist_infty_iff`: the functions with at most a simple pole in `∞` are
  the functions `a + b z`. So `z` has **exactly one simple pole**
  (`RiemannSphere.coordinate_mem_sections`). On a torus there is no such function: there the space
  of the functions with at most one simple pole in a given point has the dimension 1, by
  `HodgeExamples.finrank_sections_twist_complexTorus`.
-/

open Set Filter Module Topology OnePoint
open RiemannSurface
open scoped Manifold

/-- smooth, i.e. `C^∞` -/
local notation "C^∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace RiemannSphere

/-! ### The genus -/

/-- **The genus of the Riemann sphere is 0.** -/
theorem finrank_holomorphicOneForms : finrank ℂ (holomorphicOneForms (OnePoint ℂ)) = 0 := by
  have h : holomorphicOneForms (OnePoint ℂ) = ⊥ :=
    (Submodule.eq_bot_iff _).2 fun _ h => IsHolomorphicOneForm.eq_zero_of_onePoint h
  rw [h, finrank_bot]

/-- **Example** for `RiemannSurface.finrank_sections_tangentLine_of_eq_zero`. On the Riemann sphere
there are three independent holomorphic vector fields, and no quadratic differential except zero:
`h⁰(T) = 3` and `h⁰(K²) = 0`. -/
theorem finrank_sections_tangentLine : finrank ℂ (tangentLine (OnePoint ℂ)).sections = 3 ∧
    (quadraticLine (OnePoint ℂ)).sections = ⊥ :=
  finrank_sections_tangentLine_of_eq_zero finrank_holomorphicOneForms

/-- `deg T = 2` and `deg K = -2`. -/
theorem degree_tangentLine_and_cotangentLine :
    (tangentLine (OnePoint ℂ)).degree = 2 ∧ (cotangentLine (OnePoint ℂ)).degree = -2 := by
  rw [degree_tangentLine, degree_cotangentLine, finrank_holomorphicOneForms]
  exact ⟨rfl, rfl⟩

/-- **Example** for `HodgeExamples.exists_dbar_trivialBundle_and_not_tangentHom`. On the Riemann
sphere every equation `∂̄f = β` with values in `ℂ²` has a solution, but not every one with values in
`Hom(T, ℂ²)`. -/
theorem exists_dbar_trivialBundle_and_not_tangentHom :
    (∀ β, (trivialBundle (OnePoint ℂ) (Fin 2)).IsSmoothForm β →
      ∃ f, (trivialBundle (OnePoint ℂ) (Fin 2)).IsSmooth f ∧
        (trivialBundle (OnePoint ℂ) (Fin 2)).dbar f = β) ∧
    ∃ β, ((tangentLine (OnePoint ℂ)).hom (trivialBundle (OnePoint ℂ) (Fin 2))).IsSmoothForm β ∧
      ¬∃ f, ((tangentLine (OnePoint ℂ)).hom (trivialBundle (OnePoint ℂ) (Fin 2))).IsSmooth f ∧
        ((tangentLine (OnePoint ℂ)).hom (trivialBundle (OnePoint ℂ) (Fin 2))).dbar f = β :=
  HodgeExamples.exists_dbar_trivialBundle_and_not_tangentHom finrank_holomorphicOneForms

/-! ### The diffeomorphism with the unit sphere -/

/-- **Example** for `HodgeExamples.finrank_deRham_one_of_sphere`. The first Betti number of the
Riemann sphere is 0. -/
theorem finrank_deRham_one : finrank ℝ (DeRhamCohomology 𝓘(ℝ, ℂ) (OnePoint ℂ) ℝ 1 ℝ) = 0 :=
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩
  HodgeExamples.finrank_deRham_one_of_sphere diffeomorphSphere

/-- **Example** for `HodgeExamples.exists_dbar_eq_of_sphere`. On the Riemann sphere every smooth
`(0,1)`-form is `∂̄f` with a smooth function `f`. -/
theorem exists_dbar_eq {β : ∀ p : OnePoint ℂ, TangentSpace 𝓘(ℝ, ℂ) p [⋀^Fin 1]→L[ℝ] ℂ}
    (hβ : ContMDiffFormOn 𝓘(ℝ, ℂ) C^∞ β univ) (hβ' : IsZeroOne β) :
    ∃ f : OnePoint ℂ → ℂ, ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) C^∞ f ∧ dbar f = β :=
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩
  (HodgeExamples.exists_dbar_eq_of_sphere diffeomorphSphere).2 β hβ hβ'

/-! ### Functions with poles -/

/-- **The functions on the sphere with the divisor at least `-D`** are a space of dimension
`deg D + 1`, if `deg D ≥ -1`. -/
theorem finrank_sections_twist {D : OnePoint ℂ →₀ ℤ} (hD : -1 ≤ D.degree) :
    (finrank ℂ ((trivialLine (OnePoint ℂ)).twist D).sections : ℤ) = D.degree + 1 := by
  have h := (SerrePair.trivialCotangent.twist D).finrank_sections_of_lt_degree (by
    rw [degree_trivialLine_twist, finrank_holomorphicOneForms]
    lia)
  rw [degree_trivialLine_twist, finrank_holomorphicOneForms] at h
  lia

/-- The function `a + b z`, as a section of `O([∞])`. Its value at `∞` is the coefficient `b` of
`1 / w`, where `w = 1 / z`. -/
private theorem elim_mem_sections (a b : ℂ) : (fun p : OnePoint ℂ => p.elim b fun z => a + b * z) ∈
    ((trivialLine (OnePoint ℂ)).twist (Finsupp.single ∞ 1)).sections := by
  refine HolomorphicBundle.mem_sections_iff_coord.2 fun p i => ?_
  have hp := mem_chart_source ℂ p
  have h0 : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (chartAt ℂ p) p :=
    mdifferentiableAt_atlas (chart_mem_atlas ℂ p) hp
  induction p using OnePoint.rec with
  | infty =>
    have h1 : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (fun p => a * chartInfty p + b) ∞ :=
      ((mdifferentiableAt_const (c := a)).mul h0).add mdifferentiableAt_const
    refine h1.congr_of_eventuallyEq
      (eventually_of_mem (chartInfty.open_source.mem_nhds hp) fun x hx => ?_)
    rw [HolomorphicBundle.coord_twist]
    change twistFactor _ ∞ x * x.elim b (fun z => a + b * z) = a * chartInfty x + b
    induction x using OnePoint.rec with
    | infty =>
      rw [twistFactor_self, chartInfty_infty, mul_zero, zero_add, one_mul]
      rfl
    | coe z =>
      have hz : z ≠ 0 := by
        rw [chartInfty_source] at hx
        exact fun h => hx (congrArg _ h)
      have h2 : localCoord ∞ (z : OnePoint ℂ) = z⁻¹ := by
        rw [localCoord, chartAt_infty, chartInfty_infty, chartInfty_coe hz, sub_zero]
      rw [twistFactor_of_ne (coe_ne_infty z), h2, Finsupp.single_eq_same, zpow_one,
        chartInfty_coe hz]
      change z⁻¹ * (a + b * z) = a * z⁻¹ + b
      field_simp
  | coe z =>
    have h1 : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (fun p => a + b * chartZero p) (z : OnePoint ℂ) :=
      mdifferentiableAt_const.add ((mdifferentiableAt_const (c := b)).mul h0)
    refine h1.congr_of_eventuallyEq
      (eventually_of_mem (chartZero.open_source.mem_nhds hp) fun x hx => ?_)
    rw [HolomorphicBundle.coord_twist,
      twistFactor_eq_one (Finsupp.single_eq_of_ne (coe_ne_infty z)), one_mul]
    induction x using OnePoint.rec with
    | infty =>
      rw [chartZero_source] at hx
      exact (hx rfl).elim
    | coe x => exact congrArg (a + b * ·) (chartZero_coe x).symm

/-- **The functions with at most a simple pole in `∞`** are the functions `a + b z`. The value at
`∞` of a section of `O([∞])` is the coefficient `b` of the pole. -/
theorem mem_sections_twist_infty_iff {f : OnePoint ℂ → ℂ} :
    f ∈ ((trivialLine (OnePoint ℂ)).twist (Finsupp.single ∞ 1)).sections ↔
      ∃ a b : ℂ, f ∞ = b ∧ ∀ z : ℂ, f z = a + b * z := by
  have hext {f : OnePoint ℂ → ℂ} {a b : ℂ} (h : f ∞ = b) (h' : ∀ z : ℂ, f z = a + b * z) :
      f = fun p : OnePoint ℂ => p.elim b fun z => a + b * z := by
    funext p
    induction p using OnePoint.rec with
    | infty => exact h
    | coe z => exact h' z
  constructor
  · intro hf
    let L : ℂ × ℂ →ₗ[ℂ] ((trivialLine (OnePoint ℂ)).twist (Finsupp.single ∞ 1)).sections :=
      { toFun c := ⟨_, elim_mem_sections c.1 c.2⟩
        map_add' c c' := Subtype.ext <| Eq.symm <| hext (b := c.2 + c'.2) rfl fun z => by
          change (c.1 + c.2 * z) + (c'.1 + c'.2 * z) = c.1 + c'.1 + (c.2 + c'.2) * z
          ring
        map_smul' r c := Subtype.ext <| Eq.symm <| hext (b := r * c.2) rfl fun z => by
          change r * (c.1 + c.2 * z) = r * c.1 + r * c.2 * z
          ring }
    have h1 : Function.Injective L := by
      refine (injective_iff_map_eq_zero L).2 fun c hc => ?_
      have h2 : c.2 = 0 := congrFun (congrArg Subtype.val hc) ∞
      have h3 : c.1 + c.2 * 0 = 0 := congrFun (congrArg Subtype.val hc) ((0 : ℂ) : OnePoint ℂ)
      rw [mul_zero, add_zero] at h3
      exact Prod.ext h3 h2
    have h2 : finrank ℂ ((trivialLine (OnePoint ℂ)).twist (Finsupp.single ∞ 1)).sections = 2 := by
      have h := finrank_sections_twist (D := Finsupp.single ∞ 1) (by simp)
      rw [Finsupp.degree_single] at h
      lia
    have := Module.finite_of_finrank_eq_succ h2
    obtain ⟨c, hc⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by
      rw [h2, finrank_prod, finrank_self])).1 h1 ⟨f, hf⟩
    exact ⟨c.1, c.2, (congrFun (congrArg Subtype.val hc) ∞).symm,
      fun z => (congrFun (congrArg Subtype.val hc) (z : OnePoint ℂ)).symm⟩
  · rintro ⟨a, b, h, h'⟩
    rw [hext h h']
    exact elim_mem_sections a b

/-- **A function with exactly one simple pole**: the coordinate `z` is holomorphic on `ℂ`, and at
`∞` it is `1 / w`, so as a section of `O([∞])` it has there the value `1`. -/
theorem coordinate_mem_sections : (fun p : OnePoint ℂ => p.elim 1 id) ∈
    ((trivialLine (OnePoint ℂ)).twist (Finsupp.single ∞ 1)).sections :=
  mem_sections_twist_infty_iff.2 ⟨0, 1, rfl, fun z => ((zero_add _).trans (one_mul z)).symm⟩

end RiemannSphere
