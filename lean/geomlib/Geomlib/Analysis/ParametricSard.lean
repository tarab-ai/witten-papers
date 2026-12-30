/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Mathlib.Algebra.Module.LinearMap.FiniteRange
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Sard's theorem for families of maps

Let `Z` and `W` be Banach spaces, `P` a finite-dimensional space, and `Φ : Z × P → W` a map of class
`C¹` near a point `a`. Suppose that the derivative of `Φ` at `a` is surjective, and that its
restriction to `Z` is the sum of an isomorphism and an operator with finite-dimensional range. Then,
near `a`, for almost all `p` the map `Φ (·, p)` has a surjective derivative at all its zeros. This
is the theorem of Sard and Smale for maps of index `0`, in the form in which it is applied to
families; in index `0` one derivative is enough.

## Main statements

* `LinearMap.finrank_ker_eq_of_hasFiniteRange_sub`: the dimension of the kernel of a surjective
  map `Z × P → W` whose restriction to `Z` is an isomorphism up to finite range.
* `exists_measure_not_surjective_eq_zero`: the theorem above.
-/

open Set Filter Topology MeasureTheory
open scoped ContDiff

/-- The kernel of a surjective linear map `Z × P → W` has the dimension of `P`, if the restriction
to `Z` is an isomorphism up to a map with finite-dimensional range. -/
theorem LinearMap.finrank_ker_eq_of_hasFiniteRange_sub {Z W P : Type*} [AddCommGroup Z]
    [Module ℝ Z] [AddCommGroup W] [Module ℝ W] [AddCommGroup P] [Module ℝ P]
    [FiniteDimensional ℝ P] (f : Z × P →ₗ[ℝ] W) (J : Z ≃ₗ[ℝ] W)
    (hf : Function.Surjective f)
    (hfin : (f ∘ₗ LinearMap.inl ℝ Z P - (J : Z →ₗ[ℝ] W)).HasFiniteRange) :
    FiniteDimensional ℝ (LinearMap.ker f) ∧
      Module.finrank ℝ (LinearMap.ker f) = Module.finrank ℝ P := by
  -- `V` contains the range of `f - J ∘ fst`
  let R : Z × P →ₗ[ℝ] W := f - J.toLinearMap ∘ₗ LinearMap.fst ℝ Z P
  have hR : R.HasFiniteRange := by
    have : R = (f ∘ₗ LinearMap.inl ℝ Z P - (J : Z →ₗ[ℝ] W)) ∘ₗ LinearMap.fst ℝ Z P +
        (f ∘ₗ LinearMap.inr ℝ Z P) ∘ₗ LinearMap.snd ℝ Z P := by
      refine LinearMap.ext fun q => ?_
      have : f q = f (q.1, 0) + f (0, q.2) := by rw [← map_add]; simp
      simp only [R, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply, this,
        LinearMap.fst_apply, LinearMap.snd_apply, LinearMap.inl_apply, LinearMap.inr_apply]
      abel
    rw [this]
    exact (hfin.comp_right _).add (LinearMap.HasFiniteRange.of_finite_dom.comp_right _)
  let V : Submodule ℝ W := LinearMap.range R
  have hV : FiniteDimensional ℝ V := Module.Finite.of_fg hR
  have hfR (q : Z × P) : f q = J q.1 + R q := by simp [R]
  let g : V × P →ₗ[ℝ] V := LinearMap.codRestrict V
    (f ∘ₗ LinearMap.prodMap (J.symm.toLinearMap ∘ₗ V.subtype) LinearMap.id) fun q => by
      rw [LinearMap.comp_apply, hfR]
      exact V.add_mem (by simp) (LinearMap.mem_range_self R _)
  have hg : Function.Surjective g := by
    rintro ⟨y, hy⟩
    obtain ⟨q, hq⟩ := hf y
    have h1 : J q.1 ∈ V := by
      have : J q.1 = y - R q := by rw [← hq, hfR, add_sub_cancel_right]
      rw [this]
      exact V.sub_mem hy (LinearMap.mem_range_self R _)
    refine ⟨(⟨J q.1, h1⟩, q.2), Subtype.ext ?_⟩
    change f (J.symm (J q.1), q.2) = y
    rw [J.symm_apply_apply]
    exact hq
  let i : LinearMap.ker g ≃ₗ[ℝ] LinearMap.ker f := by
    refine LinearEquiv.ofBijective (LinearMap.codRestrict _
      (LinearMap.prodMap (J.symm.toLinearMap ∘ₗ V.subtype) LinearMap.id ∘ₗ
        (LinearMap.ker g).subtype) fun q => ?_) ⟨?_, ?_⟩
    · exact congrArg Subtype.val q.2
    · rintro ⟨⟨a, p⟩, h1⟩ ⟨⟨b, q⟩, h2⟩ h
      have h' : (J.symm (a : W), p) = (J.symm (b : W), q) := congrArg Subtype.val h
      have h3 := J.symm.injective (Prod.ext_iff.1 h').1
      have h4 : p = q := (Prod.ext_iff.1 h').2
      exact Subtype.ext (Prod.ext (Subtype.ext h3) h4)
    · rintro ⟨⟨z, p⟩, hz⟩
      have h1 : J z ∈ V := by
        have : J z = - R (z, p) := by
          have := hfR (z, p)
          rw [LinearMap.mem_ker.1 hz] at this
          exact eq_neg_of_add_eq_zero_left this.symm
        rw [this]
        exact V.neg_mem (LinearMap.mem_range_self R _)
      refine ⟨⟨(⟨J z, h1⟩, p), ?_⟩, ?_⟩
      · refine Subtype.ext ?_
        change f (J.symm (J z), p) = 0
        rw [J.symm_apply_apply]
        exact hz
      · refine Subtype.ext (Prod.ext ?_ rfl)
        exact J.symm_apply_apply z
  refine ⟨Module.Finite.equiv i, ?_⟩
  have h1 := LinearMap.finrank_range_add_finrank_ker g
  rw [LinearMap.range_eq_top.2 hg, finrank_top, Module.finrank_prod] at h1
  rw [← i.finrank_eq]
  omega
/-- Sard's theorem for a map between two spaces of the same finite dimension. -/
theorem measure_image_eq_zero_of_not_surjective {T P : Type*} [NormedAddCommGroup T]
    [NormedSpace ℝ T] [FiniteDimensional ℝ T]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] [MeasurableSpace P]
    [BorelSpace P] (μ : Measure P) [μ.IsAddHaarMeasure]
    (hd : Module.finrank ℝ T = Module.finrank ℝ P) {g : T → P} {g' : T → T →L[ℝ] P} {S : Set T}
    (hg : ∀ s ∈ S, HasFDerivAt g (g' s) s) (hS : ∀ s ∈ S, ¬ Function.Surjective (g' s)) :
    μ (g '' S) = 0 := by
  let e : P ≃L[ℝ] T := ContinuousLinearEquiv.ofFinrankEq hd.symm
  have h1 : g '' S = (g ∘ e) '' (e ⁻¹' S) := by
    rw [image_comp, image_preimage_eq _ e.surjective]
  rw [h1]
  refine addHaar_image_eq_zero_of_det_fderivWithin_eq_zero μ
    (f' := fun x => g' (e x) ∘L (e : P →L[ℝ] T))
    (fun x hx => ((hg _ hx).comp x e.hasFDerivAt).hasFDerivWithinAt) fun x hx => ?_
  by_contra h2
  refine hS _ hx fun y => ?_
  have h3 := (LinearMap.equivOfDetNeZero _ h2).surjective y
  obtain ⟨w, hw⟩ := h3
  exact ⟨e w, hw⟩

/-- **Sard's theorem for a family of maps of index `0`.** Let `Φ : Z × P → W` be of class `C¹` near
`a`. If the derivative of `Φ` at `a` is surjective, then for almost all `p` near `a.2` the
derivative of `Φ (·, p)` is surjective at the zeros near `a.1`. -/
theorem exists_measure_not_surjective_eq_zero {Z W P : Type*} [NormedAddCommGroup Z]
    [NormedSpace ℝ Z] [CompleteSpace Z]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W] [NormedAddCommGroup P]
    [NormedSpace ℝ P] [FiniteDimensional ℝ P] [MeasurableSpace P] [BorelSpace P] (μ : Measure P)
    [μ.IsAddHaarMeasure] {Φ : Z × P → W} {a : Z × P} (hΦ : ContDiffAt ℝ 1 Φ a)
    (hs : Function.Surjective (fderiv ℝ Φ a)) (J : Z ≃L[ℝ] W)
    (hJ : ((fderiv ℝ Φ a ∘L .inl ℝ Z P - (J : Z →L[ℝ] W) : Z →L[ℝ] W) :
      Z →ₗ[ℝ] W).HasFiniteRange) :
    ∃ N ∈ 𝓝 a, μ {p | ∃ z, (z, p) ∈ N ∧ Φ (z, p) = 0 ∧
      ¬ Function.Surjective (fderiv ℝ Φ (z, p) ∘L .inl ℝ Z P)} = 0 := by
  have : CompleteSpace P := FiniteDimensional.completeSpace ℝ P
  obtain ⟨hfin, hrank⟩ := LinearMap.finrank_ker_eq_of_hasFiniteRange_sub
    (fderiv ℝ Φ a).toLinearMap J.toLinearEquiv hs hJ
  let T := (fderiv ℝ Φ a).ker
  have hT : T.ClosedComplemented := Submodule.ClosedComplemented.of_finiteDimensional _
  obtain ⟨q, hq⟩ := hT
  let Θ : Z × P → W × T := fun y => (Φ y, q y)
  have hΘ : ContDiffAt ℝ 1 Θ a := hΦ.prodMk q.contDiff.contDiffAt
  have hΘd {y : Z × P} (hy : DifferentiableAt ℝ Φ y) :
      HasFDerivAt Θ ((fderiv ℝ Φ y).prod q) y := hy.hasFDerivAt.prodMk q.hasFDerivAt
  have hdiff : ∀ᶠ y in 𝓝 a, DifferentiableAt ℝ Φ y :=
    (hΦ.eventually (by simp)).mono fun y hy => hy.differentiableAt one_ne_zero
  have hbij : Function.Bijective (fderiv ℝ Θ a) := by
    rw [(hΘd hdiff.self_of_nhds).fderiv]
    constructor
    · refine (injective_iff_map_eq_zero _).2 fun y hy => ?_
      have h1 : fderiv ℝ Φ a y = 0 := (Prod.ext_iff.1 hy).1
      have h2 : q y = 0 := (Prod.ext_iff.1 hy).2
      have h3 := hq ⟨y, h1⟩
      rw [h2] at h3
      exact (congrArg Subtype.val h3).symm
    · rintro ⟨w, s⟩
      obtain ⟨y, hy⟩ := hs w
      refine ⟨y - (q y : Z × P) + s, Prod.ext ?_ ?_⟩
      · have h1 : fderiv ℝ Φ a (q y : Z × P) = 0 := (q y).2
        have h2 : fderiv ℝ Φ a (s : Z × P) = 0 := s.2
        simp [h1, h2, hy]
      · simp [hq]
  let L : (Z × P) ≃L[ℝ] (W × T) := ContinuousLinearEquiv.ofBijective _
    (LinearMap.ker_eq_bot.2 hbij.1) (LinearMap.range_eq_top.2 hbij.2)
  have hL : HasFDerivAt Θ (L : Z × P →L[ℝ] W × T) a :=
    (hΘ.differentiableAt one_ne_zero).hasFDerivAt
  let e := hΘ.toOpenPartialHomeomorph Θ hL one_ne_zero
  have he : ∀ y, e y = Θ y := fun y => rfl
  have ha : a ∈ e.source := hΘ.mem_toOpenPartialHomeomorph_source hL one_ne_zero
  have hinv : ∀ᶠ y in 𝓝 a, (fderiv ℝ Θ y).IsInvertible :=
    (hΘ.continuousAt_fderiv one_ne_zero).tendsto.eventually
      (ContinuousLinearMap.IsInvertible.eventually_nhds ⟨L, rfl⟩)
  refine ⟨e.source ∩ {y | DifferentiableAt ℝ Φ y ∧ (fderiv ℝ Θ y).IsInvertible},
    inter_mem (e.open_source.mem_nhds ha) (hdiff.and hinv), ?_⟩
  let g : T → P := fun s => (e.symm (0, s)).2
  let g' : T → T →L[ℝ] P := fun s => .snd ℝ Z P ∘L
    ((fderiv ℝ Θ (e.symm (0, s))).inverse ∘L .inr ℝ W T)
  let S : Set T := {s | ((0 : W), s) ∈ e.target ∧ DifferentiableAt ℝ Φ (e.symm (0, s)) ∧
    (fderiv ℝ Θ (e.symm (0, s))).IsInvertible ∧ ¬ Function.Surjective (g' s)}
  have hS : μ (g '' S) = 0 := by
    refine measure_image_eq_zero_of_not_surjective μ hrank (g' := g') (fun s hs => ?_)
      fun s hs => hs.2.2.2
    obtain ⟨h1, hd, ⟨M, hM⟩, -⟩ := hs
    have h2 : HasFDerivAt e (M : Z × P →L[ℝ] W × T) (e.symm (0, s)) := by
      rw [hM]
      exact (hΘd hd).differentiableAt.hasFDerivAt
    have h3 := e.hasFDerivAt_symm h1 h2
    have h4 : g' s = .snd ℝ Z P ∘L ((M.symm : W × T →L[ℝ] Z × P) ∘L .inr ℝ W T) := by
      simp only [g', ← hM, ContinuousLinearMap.inverse_equiv]
    rw [h4]
    exact hasFDerivAt_snd.comp s (h3.comp s (hasFDerivAt_prodMk_right (0 : W) s))
  refine measure_mono_null ?_ hS
  rintro p ⟨z, ⟨hz, hzd, hzi⟩, h0, hns⟩
  have h1 : e (z, p) = (0, q (z, p)) := Prod.ext h0 rfl
  have h2 : e.symm (0, q (z, p)) = (z, p) := by rw [← h1, e.left_inv hz]
  refine ⟨q (z, p), ⟨h1 ▸ e.map_source hz, by rwa [h2], by rwa [h2],
    fun hsurj => hns fun w => ?_⟩, by simp only [g, h2]⟩
  obtain ⟨M, hM⟩ := hzi
  have hM' (y : Z × P) : M y = (fderiv ℝ Φ (z, p) y, q y) := by
    have : (M : Z × P →L[ℝ] W × T) y = fderiv ℝ Θ (z, p) y := by rw [hM]
    rw [(hΘd hzd).fderiv] at this
    exact this
  obtain ⟨s, hs⟩ := hsurj (M.symm (w, 0)).2
  have hs' : (M.symm (0, s)).2 = (M.symm (w, 0)).2 := by
    rw [← hs]
    simp only [g', h2, ← hM, ContinuousLinearMap.inverse_equiv]
    rfl
  refine ⟨(M.symm (w, 0)).1 - (M.symm (0, s)).1, ?_⟩
  have h5 : ((M.symm (w, 0)).1 - (M.symm (0, s)).1, (0 : P)) = M.symm (w, 0) - M.symm (0, s) :=
    Prod.ext rfl (by rw [Prod.snd_sub, hs', sub_self])
  change fderiv ℝ Φ (z, p) ((M.symm (w, 0)).1 - (M.symm (0, s)).1, (0 : P)) = w
  rw [h5]
  have h6 := hM' (M.symm (w, 0) - M.symm (0, s))
  rw [map_sub, M.apply_symm_apply, M.apply_symm_apply] at h6
  have h7 := (Prod.ext_iff.1 h6).1
  simpa using h7.symm

/-- Example: for almost all `p` near `0`, the zeros of `x² + p` near `0` are nondegenerate. (For
`p = 0` the zero `x = 0` is degenerate.) -/
example : ∃ N ∈ 𝓝 ((0 : ℝ), (0 : ℝ)), volume {p : ℝ | ∃ x, (x, p) ∈ N ∧ x ^ 2 + p = 0 ∧
    ¬ Function.Surjective (fderiv ℝ (fun q : ℝ × ℝ => q.1 ^ 2 + q.2) (x, p) ∘L
      .inl ℝ ℝ ℝ)} = 0 := by
  have hΦ : ContDiffAt ℝ 1 (fun q : ℝ × ℝ => q.1 ^ 2 + q.2) (0, 0) := by fun_prop
  refine exists_measure_not_surjective_eq_zero volume hΦ (fun y => ⟨(0, y), ?_⟩)
    (ContinuousLinearEquiv.refl ℝ ℝ) LinearMap.HasFiniteRange.of_finite_dom
  have h1 : HasFDerivAt (fun q : ℝ × ℝ => q.1 ^ 2 + q.2) _ (0, 0) :=
    ((hasFDerivAt_fst (𝕜 := ℝ) (p := ((0 : ℝ), (0 : ℝ)))).pow 2).add (hasFDerivAt_snd (𝕜 := ℝ))
  rw [h1.fderiv]
  simp
