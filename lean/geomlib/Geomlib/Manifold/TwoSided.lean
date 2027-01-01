/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Analysis.SignNearZero
import Geomlib.Manifold.Lipschitz
import Geomlib.Manifold.Riemannian.HypersurfaceArea
import Geomlib.Topology.LocalSign
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# The two sides of a closed hypersurface

A closed hypersurface `S` of a simply connected manifold has two sides: there is a function `c`
with the values `1` and `-1` outside `S`, locally constant there, which near every point of `S` is
the sign of a local equation of `S`. The same is true for the sphere of dimension `n ≥ 2`, which is
the union of two simply connected open sets with a connected intersection.

## Main definitions

* `IsSideFunction I S c`: the function `c` distinguishes the two sides of `S`.

## Main statements

* `IsHypersurface.exists_isSideFunction`: existence on a simply connected manifold;
  `IsHypersurface.exists_isSideFunction_sphere`: existence on the sphere.
* `IsSideFunction.isDomainWithBoundary`: `{c ≤ 0}` is a closed domain with the boundary `S`.
* `IsSideFunction.eq_or_eq_neg`: on a connected manifold `c` is unique up to the sign.
* `IsSideFunction.smul_eq`: a perfect group of diffeomorphisms that preserves `S` preserves `c`.
-/

open Set Filter Manifold Metric Module
open scoped Topology ContDiff

/-! ### Signs of real numbers -/

/-- The sign of a function that is continuous and not zero at `x` is constant near `x`. -/
theorem ContinuousAt.eventually_sign_eq {X : Type*} [TopologicalSpace X] {f : X → ℝ} {x : X}
    (hf : ContinuousAt f x) (h : f x ≠ 0) :
    ∃ σ : ℤˣ, ∀ᶠ y in 𝓝 x, Real.sign (f y) = ((σ : ℤ) : ℝ) := by
  rcases lt_or_gt_of_ne h with h1 | h1
  · refine ⟨-1, (hf.eventually_lt_const h1).mono fun y hy => ?_⟩
    rw [Real.sign_of_neg hy]
    norm_num
  · refine ⟨1, (hf.eventually_const_lt h1).mono fun y hy => ?_⟩
    rw [Real.sign_of_pos hy]
    norm_num

private theorem sign_units_mul (σ : ℤˣ) (r : ℝ) :
    Real.sign (((σ : ℤ) : ℝ) * r) = ((σ : ℤ) : ℝ) * Real.sign r := by
  rcases Int.units_eq_one_or σ with rfl | rfl
  · simp
  · simp [Real.sign_neg]

private theorem units_ne_zero (σ : ℤˣ) : ((σ : ℤ) : ℝ) ≠ 0 := by exact_mod_cast σ.ne_zero

private theorem units_mul_self (σ : ℤˣ) : ((σ : ℤ) : ℝ) * ((σ : ℤ) : ℝ) = 1 := by
  rcases Int.units_eq_one_or σ with rfl | rfl <;> norm_num

/-! ### Side functions -/

section side

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- **A function that distinguishes the two sides of `S`**: it is locally constant with the values
`1` and `-1` outside `S`, and near every point of `S` it is the sign of a local equation of `S`, up
to a factor `±1`. -/
structure IsSideFunction (S : Set M) (c : M → ℝ) : Prop where
  eventually_eq : ∀ x ∉ S, ∃ σ : ℤˣ, ∀ᶠ y in 𝓝 x, c y = ((σ : ℤ) : ℝ)
  eventually_eq_sign : ∀ U f, IsLocalEquation I S U f → ∀ x ∈ S ∩ U,
    ∃ σ : ℤˣ, ∀ᶠ y in 𝓝 x, c y = ((σ : ℤ) : ℝ) * Real.sign (f y)

variable {I} {S U U' : Set M} {f f' c c' : M → ℝ} {x : M}

theorem IsLocalEquation.continuousAt (h : IsLocalEquation I S U f) (hx : x ∈ U) :
    ContinuousAt f x :=
  (h.contMDiffOn.continuousOn).continuousAt (h.isOpen.mem_nhds hx)

/-- A local equation of a hypersurface is not zero at some points near each point. -/
theorem IsLocalEquation.frequently_ne (h : IsLocalEquation I S U f) (hx : x ∈ U) :
    ∃ᶠ y in 𝓝 x, f y ≠ 0 := by
  intro h1
  have h2 : f =ᶠ[𝓝 x] fun _ => (0 : ℝ) := h1.mono fun y hy => not_not.1 hy
  refine h.mfderiv_ne x hx ?_
  rw [h2.mfderiv_eq, mfderiv_const]
  exact ContinuousLinearMap.comp_zero _

/-- The restriction of a local equation to a smaller open set, with a sign. -/
theorem IsLocalEquation.units_mul (h : IsLocalEquation I S U f) (σ : ℤˣ) {V : Set M}
    (hV : IsOpen V) (hVU : V ⊆ U) : IsLocalEquation I S V fun y => ((σ : ℤ) : ℝ) * f y := by
  rcases Int.units_eq_one_or σ with rfl | rfl
  · simpa using (⟨hV, h.contMDiffOn.mono hVU, fun x hx => h.eq_zero x (hVU hx),
      fun x hx => h.mfderiv_ne x (hVU hx)⟩ : IsLocalEquation I S V f)
  · have h1 : (fun y => (((-1 : ℤˣ) : ℤ) : ℝ) * f y) = -f := by
      funext y
      simp
    rw [h1]
    refine ⟨hV, (h.contMDiffOn.mono hVU).neg, fun x hx => ?_, fun x hx h2 => ?_⟩
    · rw [h.eq_zero x (hVU hx), Pi.neg_apply, neg_eq_zero]
    · rw [mfderiv_neg] at h2
      exact h.mfderiv_ne x (hVU hx) (neg_eq_zero.1 h2)

variable [IsManifold I ∞ M] [BoundarylessManifold I M]

/-- The signs of two local equations of `S` are equal or opposite near each common point. -/
theorem IsLocalEquation.exists_sign (h : IsLocalEquation I S U f) (h' : IsLocalEquation I S U' f')
    (hx : x ∈ U ∩ U') :
    ∃ σ : ℤˣ, ∀ᶠ y in 𝓝 x, Real.sign (f' y) = ((σ : ℤ) : ℝ) * Real.sign (f y) := by
  by_cases hxS : x ∈ S
  · have hs := mem_interiorChartAt_source (I := I) x
    have he := isSmoothChart_interiorChartAt (I := I) x
    set e := interiorChartAt I x
    have hc : ∀ {V : Set M} {g : M → ℝ}, IsLocalEquation I S V g → x ∈ V →
        ContDiffAt ℝ 1 (g ∘ e.symm) (e x) := fun {V g} hg hxV =>
      ((hg.contDiffOn_comp_symm he).contDiffAt
        ((isOpen_chartSet e hg.isOpen).mem_nhds (mem_chartSet_of_mem hs hxV))).of_le (by simp)
    have h1 : ∀ᶠ z in 𝓝 (e x), z ∈ chartSet e (U ∩ U') :=
      (isOpen_chartSet e (h.isOpen.inter h'.isOpen)).mem_nhds (mem_chartSet_of_mem hs hx)
    obtain ⟨σ, hσ⟩ := ContDiffAt.exists_sign_eq_of_zero_iff (hc h hx.1) (hc h' hx.2)
      (by rw [Function.comp_apply, e.left_inv hs]; exact (h.eq_zero x hx.1).1 hxS)
      (h1.mono fun z hz h0 => (h'.eq_zero _ hz.2.2).1 ((h.eq_zero _ hz.2.1).2 h0))
      (h.fderiv_ne_zero he hs hx.1) (h'.fderiv_ne_zero he hs hx.2)
    refine ⟨σ, ?_⟩
    filter_upwards [(e.continuousAt hs).eventually hσ, e.open_source.mem_nhds hs] with y hy hys
    rwa [Function.comp_apply, Function.comp_apply, e.left_inv hys] at hy
  · obtain ⟨σ, hσ⟩ := (h.continuousAt hx.1).eventually_sign_eq
      fun h0 => hxS ((h.eq_zero x hx.1).2 h0)
    obtain ⟨τ, hτ⟩ := (h'.continuousAt hx.2).eventually_sign_eq
      fun h0 => hxS ((h'.eq_zero x hx.2).2 h0)
    refine ⟨τ * σ, ?_⟩
    filter_upwards [hσ, hτ] with y hy hy'
    rw [hy, hy']
    push_cast
    linear_combination (-((τ : ℤ) : ℝ)) * units_mul_self σ

variable (I S) in
/-- The domains of the local equations of `S`, and the complement of `S`. -/
private def signSet : Option {p : Set M × (M → ℝ) // IsLocalEquation I S p.1 p.2} → Set M
  | none => Sᶜ
  | some p => p.1.1

variable (I S) in
/-- The signs of the local equations of `S`, and the function `1` on the complement of `S`. -/
private noncomputable def signFun :
    Option {p : Set M × (M → ℝ) // IsLocalEquation I S p.1 p.2} → M → ℝ
  | none => 1
  | some p => fun y => Real.sign (p.1.2 y)

/-- The signs of the local equations form a family of functions that agree up to signs. -/
private theorem IsHypersurface.isLocalSignFamily (hS : IsHypersurface I S) :
    IsLocalSignFamily (signSet I S) (signFun I S) := by
  refine ⟨?_, fun x => ?_, ?_, ?_⟩
  · rintro (_ | p)
    exacts [hS.1.isOpen_compl, p.2.isOpen]
  · by_cases hx : x ∈ S
    · obtain ⟨U, f, hxU, hf⟩ := hS.2 x hx
      exact ⟨some ⟨(U, f), hf⟩, hxU⟩
    · exact ⟨none, hx⟩
  · rintro (_ | p) (_ | q) x hx
    · exact ⟨1, .of_forall fun y => by simp⟩
    · obtain ⟨σ, hσ⟩ := (q.2.continuousAt hx.2).eventually_sign_eq
        fun h0 => hx.1 ((q.2.eq_zero x hx.2).2 h0)
      exact ⟨σ, hσ.mono fun y hy => hy.trans (mul_one _).symm⟩
    · obtain ⟨σ, hσ⟩ := (p.2.continuousAt hx.1).eventually_sign_eq
        fun h0 => hx.2 ((p.2.eq_zero x hx.1).2 h0)
      refine ⟨σ, hσ.mono fun y hy => ?_⟩
      change (1 : ℝ) = _ * Real.sign (p.1.2 y)
      rw [hy, units_mul_self]
    · exact p.2.exists_sign q.2 hx
  · rintro (_ | p) x hx
    · exact Eventually.frequently (.of_forall fun y => one_ne_zero)
    · exact (p.2.frequently_ne hx).mono fun y hy h0 => hy (Real.sign_eq_zero_iff.1 h0)

omit [IsManifold I ∞ M] [BoundarylessManifold I M] in
private theorem isSideFunction_of_signFamily
    (h : ∀ i, ∀ x ∈ signSet I S i, ∃ σ : ℤˣ, ∀ᶠ y in 𝓝 x, c y = ((σ : ℤ) : ℝ) * signFun I S i y) :
    IsSideFunction I S c := by
  refine ⟨fun x hx => ?_, fun U f hf x hx => h (some ⟨(U, f), hf⟩) x hx.2⟩
  obtain ⟨σ, hσ⟩ := h none x hx
  exact ⟨σ, hσ.mono fun y hy => hy.trans (mul_one _)⟩

/-- **A closed hypersurface of a simply connected manifold has two sides.** -/
theorem IsHypersurface.exists_isSideFunction [SimplyConnectedSpace M]
    [LocallyPathConnectedSpace M] (hS : IsHypersurface I S) : ∃ c, IsSideFunction I S c := by
  obtain ⟨c, hc⟩ := hS.isLocalSignFamily.exists_global
  exact ⟨c, isSideFunction_of_signFamily hc⟩

/-- A closed hypersurface has two sides if the manifold is the union of two simply connected open
sets with a connected intersection. -/
theorem IsHypersurface.exists_isSideFunction_of_cover [LocallyPathConnectedSpace M]
    (hS : IsHypersurface I S) {N₁ N₂ : Set M} (h1 : IsOpen N₁) (h2 : IsOpen N₂)
    (hsc1 : SimplyConnectedSpace N₁) (hsc2 : SimplyConnectedSpace N₂) (hcov : N₁ ∪ N₂ = univ)
    (hconn : IsPreconnected (N₁ ∩ N₂)) : ∃ c, IsSideFunction I S c := by
  obtain ⟨c, hc⟩ := hS.isLocalSignFamily.exists_global_of_cover h1 h2 hsc1 hsc2 hcov hconn
  exact ⟨c, isSideFunction_of_signFamily hc⟩

namespace IsSideFunction

omit [IsManifold I ∞ M] [BoundarylessManifold I M] in
/-- A side function has the values `1` and `-1` outside `S`. -/
theorem eq_one_or_eq_neg_one (hc : IsSideFunction I S c) (hx : x ∉ S) : c x = 1 ∨ c x = -1 := by
  obtain ⟨σ, hσ⟩ := hc.eventually_eq x hx
  rcases Int.units_eq_one_or σ with rfl | rfl
  · exact Or.inl (by simpa using hσ.self_of_nhds)
  · exact Or.inr (by simpa using hσ.self_of_nhds)

omit [IsManifold I ∞ M] [BoundarylessManifold I M] in
/-- A side function vanishes exactly on `S`. -/
theorem eq_zero_iff (hS : IsHypersurface I S) (hc : IsSideFunction I S c) : c x = 0 ↔ x ∈ S := by
  constructor
  · intro h
    by_contra hx
    rcases hc.eq_one_or_eq_neg_one hx with h1 | h1 <;> rw [h1] at h <;> norm_num at h
  · intro hx
    obtain ⟨U, f, hxU, hf⟩ := hS.2 x hx
    obtain ⟨σ, hσ⟩ := hc.eventually_eq_sign U f hf x ⟨hx, hxU⟩
    rw [hσ.self_of_nhds, (hf.eq_zero x hxU).1 hx, Real.sign_zero, mul_zero]

omit [IsManifold I ∞ M] [BoundarylessManifold I M] in
theorem frequently_ne (hS : IsHypersurface I S) (hc : IsSideFunction I S c) (x : M) :
    ∃ᶠ y in 𝓝 x, c y ≠ 0 := by
  by_cases hx : x ∈ S
  · obtain ⟨U, f, hxU, hf⟩ := hS.2 x hx
    refine ((hf.frequently_ne hxU).and_eventually (hf.isOpen.mem_nhds hxU)).mono fun y hy h0 => ?_
    exact hy.1 ((hf.eq_zero y hy.2).1 ((hc.eq_zero_iff hS).1 h0))
  · have h1 : ∀ᶠ y in 𝓝 x, y ∈ Sᶜ := hS.1.isOpen_compl.mem_nhds hx
    exact (h1.mono fun y hy h0 => hy ((hc.eq_zero_iff hS).1 h0)).frequently

/-- **The closed side**: `{c ≤ 0}` is a closed domain with the smooth boundary `S`. -/
theorem isDomainWithBoundary (hS : IsHypersurface I S) (hc : IsSideFunction I S c) :
    IsDomainWithBoundary I {x | c x ≤ 0} S := by
  have hclosed : IsClosed {x | c x ≤ 0} := by
    refine ⟨isOpen_iff_mem_nhds.2 fun x hx => ?_⟩
    have hx : 0 < c x := not_le.1 hx
    obtain ⟨σ, hσ⟩ := hc.eventually_eq x fun h => hx.ne' ((hc.eq_zero_iff hS).2 h)
    filter_upwards [hσ] with y hy
    rw [hσ.self_of_nhds, ← hy] at hx
    exact not_le.2 hx
  refine ⟨hclosed, ?_, fun x hx => ?_⟩
  · rw [hclosed.frontier_eq]
    ext x
    refine ⟨fun hx => ?_, fun hx => ⟨((hc.eq_zero_iff hS).2 hx).le, fun hx1 => ?_⟩⟩
    · by_contra hxS
      obtain ⟨σ, hσ⟩ := hc.eventually_eq x hxS
      refine hx.2 (mem_interior_iff_mem_nhds.2 ?_)
      have hx1 : c x ≤ 0 := hx.1
      filter_upwards [hσ] with y hy
      rw [hσ.self_of_nhds, ← hy] at hx1
      exact hx1
    · obtain ⟨U, f, hxU, hf⟩ := hS.2 x hx
      obtain ⟨σ, hσ⟩ := hc.eventually_eq_sign U f hf x ⟨hx, hxU⟩
      have hg := hf.units_mul σ hf.isOpen Subset.rfl
      refine hg.mfderiv_ne x hxU (IsLocalExtr.mvfderiv_eq_zero (I := I) (Or.inr ?_))
      have h0 : f x = 0 := (hf.eq_zero x hxU).1 hx
      filter_upwards [hσ, mem_interior_iff_mem_nhds.1 hx1] with y hy hy1
      have hy2 : c y ≤ 0 := hy1
      rw [hy, ← sign_units_mul] at hy2
      rw [h0, mul_zero]
      by_contra! h3
      rw [Real.sign_of_pos h3] at hy2
      norm_num at hy2
  · obtain ⟨U, f, hxU, hf⟩ := hS.2 x hx
    obtain ⟨σ, hσ⟩ := hc.eventually_eq_sign U f hf x ⟨hx, hxU⟩
    obtain ⟨V, hV, hVo, hxV⟩ := eventually_nhds_iff.1 (hσ.and (hf.isOpen.mem_nhds hxU))
    refine ⟨V, _, hxV, hf.units_mul σ hVo fun y hy => (hV y hy).2, fun y hy => ?_⟩
    change c y ≤ 0 ↔ _
    rw [(hV y hy).1, ← sign_units_mul]
    rcases lt_trichotomy (((σ : ℤ) : ℝ) * f y) 0 with h1 | h1 | h1
    · simp [Real.sign_of_neg h1, h1.le]
    · simp [h1]
    · rw [Real.sign_of_pos h1]
      exact iff_of_false (by norm_num) (not_le.2 h1)

omit [IsManifold I ∞ M] [BoundarylessManifold I M] in
/-- **On a connected manifold the side function is unique up to the sign.** -/
theorem eq_or_eq_neg [PreconnectedSpace M] (hS : IsHypersurface I S) (hc : IsSideFunction I S c)
    (hc' : IsSideFunction I S c') : ∃ σ : ℤˣ, ∀ x, c' x = ((σ : ℤ) : ℝ) * c x := by
  obtain ⟨σ, hσ⟩ := eq_or_eq_neg_of_locally isPreconnected_univ (c := c) (c' := c')
    (fun x _ => hc.frequently_ne hS x) fun x _ => by
      by_cases hx : x ∈ S
      · obtain ⟨U, f, hxU, hf⟩ := hS.2 x hx
        obtain ⟨σ, hσ⟩ := hc.eventually_eq_sign U f hf x ⟨hx, hxU⟩
        obtain ⟨τ, hτ⟩ := hc'.eventually_eq_sign U f hf x ⟨hx, hxU⟩
        refine ⟨τ * σ, ?_⟩
        filter_upwards [hσ, hτ] with y hy hy'
        rw [hy, hy']
        push_cast
        linear_combination (-((τ : ℤ) : ℝ) * Real.sign (f y)) * units_mul_self σ
      · obtain ⟨σ, hσ⟩ := hc.eventually_eq x hx
        obtain ⟨τ, hτ⟩ := hc'.eventually_eq x hx
        refine ⟨τ * σ, ?_⟩
        filter_upwards [hσ, hτ] with y hy hy'
        rw [hy, hy']
        push_cast
        linear_combination (-((τ : ℤ) : ℝ)) * units_mul_self σ
  exact ⟨σ, fun x => (hσ x (mem_univ x)).self_of_nhds⟩

section action

variable {G : Type*} [Group G] [MulAction G M]

omit [IsManifold I ∞ M] [BoundarylessManifold I M] in
/-- A diffeomorphism that preserves `S` maps side functions to side functions. -/
theorem comp_smul (hc : IsSideFunction I S c)
    (hG : ∀ g : G, ContMDiff I I ∞ fun x : M => g • x) (hGS : ∀ (g : G), ∀ x ∈ S, g • x ∈ S)
    (g : G) : IsSideFunction I S fun x => c (g • x) := by
  have hiff : ∀ (g : G) (x : M), g • x ∈ S ↔ x ∈ S := fun g x =>
    ⟨fun h => by simpa using hGS g⁻¹ _ h, hGS g x⟩
  refine ⟨fun x hx => ?_, fun U f hf x hx => ?_⟩
  · obtain ⟨σ, hσ⟩ := hc.eventually_eq (g • x) fun h => hx ((hiff g x).1 h)
    exact ⟨σ, (hG g).continuous.continuousAt.eventually hσ⟩
  · -- the local equation `f ∘ g⁻¹`
    let φ : M → M := fun y => g⁻¹ • y
    have hφ : ContMDiff I I ∞ φ := hG g⁻¹
    have h1 : IsLocalEquation I S (φ ⁻¹' U) (f ∘ φ) := by
      refine ⟨hf.isOpen.preimage hφ.continuous,
        hf.contMDiffOn.comp hφ.contMDiffOn Subset.rfl, fun y hy => ?_, fun y hy h2 => ?_⟩
      · rw [← hiff g⁻¹ y]
        exact hf.eq_zero _ hy
      · refine hf.mfderiv_ne (φ y) hy ?_
        have h3 : f = (f ∘ φ) ∘ fun z => g • z := by
          funext z
          simp [φ]
        have hfd : MDifferentiableAt I 𝓘(ℝ, ℝ) f (φ y) :=
          ((hf.contMDiffOn _ hy).contMDiffAt (hf.isOpen.mem_nhds hy)).mdifferentiableAt (by simp)
        have hgy : g • φ y = y := smul_inv_smul g y
        have h4 : MDifferentiableAt I 𝓘(ℝ, ℝ) (f ∘ φ) (g • φ y) := by
          rw [hgy]
          exact hfd.comp y (hφ.mdifferentiableAt (by simp))
        rw [h3, mfderiv_comp (φ y) h4 ((hG g).mdifferentiableAt (by simp))]
        have h5 : mfderiv I 𝓘(ℝ, ℝ) (f ∘ φ) (g • φ y) = 0 := by
          rw [hgy]
          exact h2
        rw [h5]
        exact ContinuousLinearMap.zero_comp _
    obtain ⟨σ, hσ⟩ := hc.eventually_eq_sign _ _ h1 (g • x)
      ⟨hGS g x hx.1, by simpa [φ] using hx.2⟩
    refine ⟨σ, ((hG g).continuous.continuousAt.eventually hσ).mono fun y hy => ?_⟩
    simpa [φ] using hy

omit [IsManifold I ∞ M] [BoundarylessManifold I M] in
/-- **A perfect group of diffeomorphisms that preserves `S` preserves the sides of `S`.** -/
theorem smul_eq [PreconnectedSpace M] (hS : IsHypersurface I S) (hc : IsSideFunction I S c)
    (hG : ∀ g : G, ContMDiff I I ∞ fun x : M => g • x) (hGS : ∀ (g : G), ∀ x ∈ S, g • x ∈ S)
    (hperf : commutator G = ⊤) (g : G) (x : M) : c (g • x) = c x := by
  choose χ hχ using fun g => hc.eq_or_eq_neg hS (hc.comp_smul hG hGS g)
  obtain ⟨p, hp⟩ := (hc.frequently_ne hS x).exists
  have hmul : ∀ g h, χ (g * h) = χ g * χ h := fun g h => by
    have h1 : c ((g * h) • p) = ((χ g : ℤ) : ℝ) * (((χ h : ℤ) : ℝ) * c p) := by
      rw [mul_smul]
      exact (hχ g (h • p)).trans (congrArg _ (hχ h p))
    have h2 : c ((g * h) • p) = ((χ (g * h) : ℤ) : ℝ) * c p := hχ (g * h) p
    rw [h1, ← mul_assoc] at h2
    have h3 := mul_right_cancel₀ hp h2
    exact Units.ext (by exact_mod_cast h3.symm)
  let X : G →* ℤˣ := MonoidHom.mk' χ hmul
  have h1 : g ∈ X.ker := Group.Abelianization.commutator_le_ker X (hperf ▸ Subgroup.mem_top g)
  have h2 : χ g = 1 := h1
  have h3 : c (g • x) = ((χ g : ℤ) : ℝ) * c x := hχ g x
  rw [h3, h2]
  simp

end action

end IsSideFunction

/-- Example: the sign distinguishes the two sides of the point `0` on the line. -/
example : IsSideFunction 𝓘(ℝ, ℝ) ({0} : Set ℝ) Real.sign := by
  have h0 : IsLocalEquation 𝓘(ℝ, ℝ) ({0} : Set ℝ) univ id := by
    refine ⟨isOpen_univ, contMDiff_id.contMDiffOn, fun x _ => Iff.rfl, fun x _ h => ?_⟩
    rw [mfderiv_eq_fderiv, fderiv_id] at h
    have h1 : (1 : ℝ) = 0 := congrArg (fun L : ℝ →L[ℝ] ℝ => L 1) h
    norm_num at h1
  exact ⟨fun x hx => continuousAt_id.eventually_sign_eq hx,
    fun U f hf x hx => hf.exists_sign h0 ⟨hx.2, mem_univ x⟩⟩

end side

/-! ### The sphere -/

section sphere

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
  [Fact (finrank ℝ E = n + 1)]

variable (n) in
include n in
/-- The sphere without a point is simply connected. -/
theorem simplyConnectedSpace_sphere_compl_singleton (v : sphere (0 : E) 1) :
    SimplyConnectedSpace ({v}ᶜ : Set (sphere (0 : E) 1)) := by
  let e := (stereographic' n v).toHomeomorphSourceTarget
  rw [stereographic'_source, stereographic'_target] at e
  have : ContractibleSpace (univ : Set (EuclideanSpace ℝ (Fin n))) :=
    (Homeomorph.Set.univ _).contractibleSpace
  have := e.contractibleSpace
  infer_instance

/-- The sphere of dimension `n ≥ 2` without two opposite points is connected. -/
theorem isPreconnected_sphere_compl_pair (hn : 2 ≤ n) (v : sphere (0 : E) 1) :
    IsPreconnected ({v}ᶜ ∩ {-v}ᶜ : Set (sphere (0 : E) 1)) := by
  let e := stereographic' n v
  have hv : -v ∈ e.source := by
    rw [stereographic'_source]
    exact (ne_neg_of_mem_unit_sphere ℝ v).symm
  have h1 : ({v}ᶜ ∩ {-v}ᶜ : Set (sphere (0 : E) 1)) = e.symm '' {e (-v)}ᶜ := by
    ext x
    constructor
    · rintro ⟨hx, hx'⟩
      have hxs : x ∈ e.source := by rwa [stereographic'_source]
      exact ⟨e x, fun h => hx' (e.injOn hxs hv h), e.left_inv hxs⟩
    · rintro ⟨y, hy, rfl⟩
      have hyt : y ∈ e.target := by rw [stereographic'_target]; exact mem_univ y
      refine ⟨?_, fun h => hy ?_⟩
      · have := e.map_target hyt
        rwa [stereographic'_source] at this
      · have h2 : e.symm y = -v := h
        rw [mem_singleton_iff, ← h2, e.right_inv hyt]
  rw [h1]
  refine (isConnected_compl_singleton_of_one_lt_rank ?_ _).isPreconnected.image _
    (e.continuousOn_symm.mono fun y _ => ?_)
  · rw [← finrank_eq_rank, finrank_euclideanSpace_fin]
    exact_mod_cast hn
  · rw [stereographic'_target]
    exact mem_univ y

/-- **A closed hypersurface of the sphere of dimension `n ≥ 2` has two sides.** -/
theorem IsHypersurface.exists_isSideFunction_sphere (hn : 2 ≤ n) {S : Set (sphere (0 : E) 1)}
    (hS : IsHypersurface (𝓡 n) S) : ∃ c, IsSideFunction (𝓡 n) S c := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨v, -⟩
  · exact ⟨1, fun x _ => ⟨1, .of_forall fun y => by simp⟩, fun U f _ x hx => absurd hx.1 id⟩
  have : LocallyPathConnectedSpace (sphere (0 : E) 1) :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin n)) _
  refine hS.exists_isSideFunction_of_cover (N₁ := {v}ᶜ) (N₂ := {-v}ᶜ) isOpen_compl_singleton
    isOpen_compl_singleton (simplyConnectedSpace_sphere_compl_singleton n v)
    (simplyConnectedSpace_sphere_compl_singleton n (-v)) ?_
    (isPreconnected_sphere_compl_pair hn v)
  refine eq_univ_of_forall fun x => ?_
  by_cases hx : x = v
  · refine Or.inr fun h => ne_neg_of_mem_unit_sphere ℝ v ?_
    rw [← hx]
    exact h.trans (by rw [hx])
  · exact Or.inl hx

end sphere
