/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Manifold.TwoSided
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Homotopy.Lifting

/-!
# Logarithms of maps to the circle

Context (true and complete): pure mathematics, topology. Nothing here concerns cryptography or
security.

A space `M` has logarithms if every continuous map `g : M → U(1)` is of the form `g = e^{if}` with a
continuous real function `f`. This is the vanishing of the first Čech cohomology with integer
coefficients, in the form in which it is used.

## Main definitions

* `HasLogarithms M`.

## Main statements

* `hasLogarithms_of_simplyConnected`: simply connected, locally path-connected spaces.
* `hasLogarithms_of_cover`: a union of two open sets with a connected intersection.
* `HasLogarithms.of_homotopy`: a space that is dominated by a space with logarithms.
* `hasLogarithms_sphere`, `hasLogarithms_ball_diff`: the sphere of dimension `≥ 2` and the punctured
  ball of dimension `≥ 3`.
-/

open Set Metric Module
open scoped unitInterval

/-- Every map to the circle has a logarithm. -/
def HasLogarithms (M : Type*) [TopologicalSpace M] : Prop :=
  ∀ g : C(M, Circle), ∃ f : C(M, ℝ), ∀ x, g x = Circle.exp (f x)

/-- A simply connected, locally path-connected space has logarithms. -/
theorem hasLogarithms_of_simplyConnected (M : Type*) [TopologicalSpace M] [SimplyConnectedSpace M]
    [LocallyPathConnectedSpace M] : HasLogarithms M := by
  intro g
  obtain ⟨a⟩ : Nonempty M := inferInstance
  obtain ⟨f, ⟨-, hf⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts g a
    (Complex.arg (g a)) (Circle.exp_arg _)
  exact ⟨f, fun x => (congrFun hf x).symm⟩

/-- A union of two open sets with logarithms and a connected intersection has logarithms. -/
theorem hasLogarithms_of_cover {M : Type*} [TopologicalSpace M] {U V : Set M} (hU : IsOpen U)
    (hV : IsOpen V) (hUV : U ∪ V = univ) (h1 : HasLogarithms U) (h2 : HasLogarithms V)
    (hc : IsConnected (U ∩ V)) : HasLogarithms M := by
  classical
  intro g
  obtain ⟨f1, hf1⟩ := h1 (g.comp ⟨Subtype.val, continuous_subtypeVal⟩)
  obtain ⟨f2, hf2⟩ := h2 (g.comp ⟨Subtype.val, continuous_subtypeVal⟩)
  obtain ⟨a, haU, haV⟩ := hc.nonempty
  have h3 : Circle.exp (f1 ⟨a, haU⟩) = Circle.exp (f2 ⟨a, haV⟩) := by
    rw [← hf1, ← hf2]
    rfl
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h3
  have key : ∀ x (hxU : x ∈ U) (hxV : x ∈ V), f1 ⟨x, hxU⟩ = f2 ⟨x, hxV⟩ + m * (2 * Real.pi) := by
    have : PreconnectedSpace (U ∩ V : Set M) := isPreconnected_iff_preconnectedSpace.1
      hc.isPreconnected
    have h4 := Circle.isCoveringMap_exp.eq_of_comp_eq (A := (U ∩ V : Set M))
      (g₁ := fun x => f1 ⟨x.1, x.2.1⟩) (g₂ := fun x => f2 ⟨x.1, x.2.2⟩ + m * (2 * Real.pi))
      (by fun_prop) (by fun_prop) (by
        funext x
        have h5 := hf1 ⟨x.1, x.2.1⟩
        have h6 := hf2 ⟨x.1, x.2.2⟩
        simp only [Function.comp_apply]
        rw [Circle.exp_add, Circle.exp_int_mul_two_pi, mul_one, ← h5, ← h6]
        rfl) ⟨a, haU, haV⟩ hm
    exact fun x hxU hxV => congrFun h4 ⟨x, hxU, hxV⟩
  let F : M → ℝ := fun x => if h : x ∈ U then f1 ⟨x, h⟩ else
    if h : x ∈ V then f2 ⟨x, h⟩ + m * (2 * Real.pi) else 0
  have hF1 : ∀ x (h : x ∈ U), F x = f1 ⟨x, h⟩ := fun x h => dite_eq_left h
  have hF2 : ∀ x (h : x ∈ V), F x = f2 ⟨x, h⟩ + m * (2 * Real.pi) := fun x h => by
    by_cases h' : x ∈ U
    · rw [hF1 x h', key x h' h]
    · simp only [F, dite_eq_right h', dite_eq_left h]
  have hx : ∀ x, x ∈ U ∨ x ∈ V := fun x => by
    have := mem_univ x
    rwa [← hUV] at this
  have c1 : ContinuousOn F U := continuousOn_iff_continuous_domRestrict.2
    (f1.continuous.congr fun x => (hF1 x.1 x.2).symm)
  have c2 : ContinuousOn F V := continuousOn_iff_continuous_domRestrict.2
    ((f2.continuous.add continuous_const).congr fun x => (hF2 x.1 x.2).symm)
  refine ⟨⟨F, continuous_iff_continuousAt.2 fun x => ?_⟩, fun x => ?_⟩
  · rcases hx x with h | h
    · exact c1.continuousAt (hU.mem_nhds h)
    · exact c2.continuousAt (hV.mem_nhds h)
  · change g x = Circle.exp (F x)
    rcases hx x with h | h
    · rw [hF1 x h, ← hf1]
      rfl
    · rw [hF2 x h, Circle.exp_add, Circle.exp_int_mul_two_pi, mul_one, ← hf2]
      rfl

/-- If the identity of `M` is homotopic to a map that factors through a space with logarithms, then
`M` has logarithms. -/
theorem HasLogarithms.of_homotopy {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    (hN : HasLogarithms N) (r : C(M, N)) (i : C(N, M)) (H : C(I × M, M))
    (h0 : ∀ x, H (0, x) = i (r x)) (h1 : ∀ x, H (1, x) = x) : HasLogarithms M := by
  intro g
  obtain ⟨f, hf⟩ := hN (g.comp i)
  have h2 : ∀ a, (g.comp H) (0, a) = Circle.exp ((f.comp r) a) := fun a => by
    rw [ContinuousMap.comp_apply, h0]
    exact hf (r a)
  refine ⟨(Circle.isCoveringMap_exp.liftHomotopy (g.comp H) (f.comp r) h2).comp
    ((ContinuousMap.const M 1).prodMk (ContinuousMap.id M)), fun x => ?_⟩
  have h3 := congrFun (Circle.isCoveringMap_exp.liftHomotopy_lifts (g.comp H) (f.comp r) h2) (1, x)
  rw [Function.comp_apply, ContinuousMap.comp_apply, h1] at h3
  exact h3.symm

/-- The sphere of dimension `n ≥ 2` has logarithms. -/
theorem hasLogarithms_sphere {n : ℕ} (hn : 2 ≤ n) :
    HasLogarithms (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) := ⟨by simp⟩
  have : LocallyPathConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin n)) _
  obtain ⟨v⟩ : Nonempty (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
    (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype
  have h1 : ∀ v : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
      HasLogarithms ({v}ᶜ : Set (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)) := fun v => by
    have := simplyConnectedSpace_sphere_compl_singleton n v
    have : LocallyPathConnectedSpace
        ({v}ᶜ : Set (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)) :=
      isOpen_compl_singleton.locallyPathConnectedSpace
    exact hasLogarithms_of_simplyConnected _
  have hv : v ≠ -v := ne_neg_of_mem_unit_sphere ℝ v
  refine hasLogarithms_of_cover (U := {v}ᶜ) (V := {-v}ᶜ) isOpen_compl_singleton
    isOpen_compl_singleton ?_ (h1 v) (h1 (-v)) ⟨?_, isPreconnected_sphere_compl_pair hn v⟩
  · rw [← compl_inter, compl_univ_iff, singleton_inter_eq_empty]
    exact hv
  · have h2 : ∀ i : Fin (n + 1), ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 := fun i => by simp
    let u : Fin (n + 1) → sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 := fun i =>
      ⟨EuclideanSpace.single i 1, mem_sphere_zero_iff_norm.2 (h2 i)⟩
    have h01 : (1 : Fin (n + 1)) ≠ 0 := by
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      exact one_ne_zero
    have h3 : u 1 ≠ u 0 := fun h => by
      have h4 := congrArg (fun z => z.1 (0 : Fin (n + 1))) h
      simp [u, h01.symm] at h4
    have h5 : u 1 ≠ -u 0 := fun h => by
      have h4 := congrArg (fun z => z.1 (0 : Fin (n + 1))) h
      simp [u, h01.symm] at h4
    by_cases h6 : u 0 ∈ ({v}ᶜ ∩ {-v}ᶜ : Set (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1))
    · exact ⟨_, h6⟩
    · refine ⟨u 1, fun h7 => h6 ?_, fun h7 => h6 ?_⟩
      · rw [mem_singleton_iff] at h7
        subst h7
        exact ⟨h3.symm, fun h => h5 (by rw [mem_singleton_iff.1 h, neg_neg])⟩
      · rw [mem_singleton_iff, eq_comm, neg_eq_iff_eq_neg] at h7
        subst h7
        exact ⟨fun h => h5 (by rw [mem_singleton_iff.1 h, neg_neg]),
          fun h => h3 (by rw [mem_singleton_iff.1 h, neg_neg])⟩

/-- The punctured ball of dimension `n ≥ 3` has logarithms. -/
theorem hasLogarithms_ball_diff {n : ℕ} (hn : 3 ≤ n) {r : ℝ} (hr : 0 < r) :
    HasLogarithms (ball (0 : EuclideanSpace ℝ (Fin n)) r \ {0} : Set _) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have hx0 : ∀ x : (ball (0 : EuclideanSpace ℝ (Fin (k + 1))) r \ {0} : Set _), ‖x.1‖ ≠ 0 :=
    fun x => norm_ne_zero_iff.2 x.2.2
  have hxr : ∀ x : (ball (0 : EuclideanSpace ℝ (Fin (k + 1))) r \ {0} : Set _), ‖x.1‖ < r :=
    fun x => by simpa using x.2.1
  let ρ : C((ball (0 : EuclideanSpace ℝ (Fin (k + 1))) r \ {0} : Set _),
      sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) :=
    ⟨fun x => ⟨‖x.1‖⁻¹ • x.1, by simp [norm_smul, hx0 x]⟩, by
      refine Continuous.subtype_mk ?_ _
      exact (continuous_subtypeVal.norm.inv₀ hx0).smul continuous_subtypeVal⟩
  let i : C(sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1,
      (ball (0 : EuclideanSpace ℝ (Fin (k + 1))) r \ {0} : Set _)) :=
    ⟨fun x => ⟨(r / 2) • x.1, by
      have h1 : ‖x.1‖ = 1 := by simp
      refine ⟨?_, ?_⟩
      · rw [mem_ball_zero_iff, norm_smul, h1, mul_one, Real.norm_of_nonneg (by positivity)]
        linarith
      · rw [mem_singleton_iff, ← norm_eq_zero, norm_smul, h1, mul_one,
          Real.norm_of_nonneg (by positivity)]
        positivity⟩, by fun_prop⟩
  let c : I × (ball (0 : EuclideanSpace ℝ (Fin (k + 1))) r \ {0} : Set _) → ℝ := fun z =>
    (1 - (z.1 : ℝ)) * ((r / 2) * ‖z.2.1‖⁻¹) + z.1
  have hc : Continuous c := by
    have : Continuous fun z : I × (ball (0 : EuclideanSpace ℝ (Fin (k + 1))) r \ {0} : Set _) =>
      ‖z.2.1‖⁻¹ := (by fun_prop : Continuous fun z :
        I × (ball (0 : EuclideanSpace ℝ (Fin (k + 1))) r \ {0} : Set _) => ‖z.2.1‖).inv₀
          fun z => hx0 z.2
    fun_prop
  have hcn : ∀ z, 0 < c z ∧ c z * ‖z.2.1‖ < r := fun z => by
    have h1 := hx0 z.2
    have h2 : 0 < ‖z.2.1‖ := (norm_nonneg _).lt_of_ne' h1
    have h3 := hxr z.2
    have h4 := z.1.2.1
    have h5 := z.1.2.2
    have h6 : c z * ‖z.2.1‖ = (1 - (z.1 : ℝ)) * (r / 2) + z.1 * ‖z.2.1‖ := by
      simp only [c]
      field_simp
    constructor
    · have : 0 < c z * ‖z.2.1‖ := by
        rw [h6]
        rcases h4.eq_or_lt with h | h
        · rw [← h]
          linarith
        · have := mul_pos h h2
          nlinarith
      exact pos_of_mul_pos_left this h2.le
    · rw [h6]
      nlinarith
  refine (hasLogarithms_sphere (n := k) (by omega)).of_homotopy ρ i
    ⟨fun z => ⟨c z • z.2.1, ?_, ?_⟩, ?_⟩ (fun x => ?_) (fun x => ?_)
  · rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (hcn z).1.le]
    exact (hcn z).2
  · rw [mem_singleton_iff, smul_eq_zero, not_or]
    exact ⟨(hcn z).1.ne', z.2.2.2⟩
  · exact (hc.smul (by fun_prop)).subtype_mk _
  · refine Subtype.ext ?_
    change c (0, x) • x.1 = (r / 2) • ‖x.1‖⁻¹ • x.1
    simp [c, smul_smul]
  · refine Subtype.ext ?_
    change c (1, x) • x.1 = x.1
    simp [c]
