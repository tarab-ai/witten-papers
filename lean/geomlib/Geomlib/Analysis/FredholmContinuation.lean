/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ImplicitFunction.ProdDomain
import Mathlib.Analysis.Normed.Operator.Fredholm.Open
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.Topology.Separation.Hausdorff
import Geomlib.Analysis.ParametricSard

/-!
# Continuation of a zero of a family of Fredholm maps

Let `F : [0, 1] × X → Y` be a family of maps between Banach spaces, of class `C²`, and let `K` be a
compact set of zeros of `F` which is open in the set of all zeros. Suppose that the partial
derivatives of `F` with respect to `x` at the points of `K` are Fredholm operators of index `0`. If
`K` has exactly one point over `t = 0`, and the partial derivative is invertible there, then `K` has
a point over every `t`. No bound for the inverses is assumed: `K` may have folds.

## Main statement

* `exists_mem_of_isCompact_of_isFredholm`

## Proof

The number of zeros over `t`, modulo `2`, does not depend on `t`, after a small perturbation.

* The perturbations are `F (t, x) + y + T x`, with `y` and `T` in finite-dimensional spaces. For
  almost all `(y, T)` every zero `(t, x)` at which the partial derivative has a kernel vector `v` is
  a nondegenerate zero of the system `F (t, x) = 0`, `D_x F (t, x) v = 0`, `l v = 1`
  (`exists_null_near`, by Sard's theorem for families). Such a zero is a fold: the zeros near it
  form a curve on which `t` has a nondegenerate maximum or minimum.
* For `t` close to `t₀`, a zero over `t₀` with invertible partial derivative continues to exactly
  one zero, and a fold to two zeros or none (`localCount_of_isInvertible`, `localCount_of_fold`).
  So the parity of the number of zeros with invertible partial derivative is locally constant
  (`parity_eq`).
* The parity is `1` over `t = 0`; if `K` had no point over `t`, it would be `0` there.
-/

open Set Filter Topology Metric MeasureTheory
open scoped ContDiff

namespace FredholmContinuation

section Algebra
variable {X Y Z W P : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup W]
  [NormedSpace ℝ W] [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- A bijective operator between Banach spaces is invertible. -/
theorem isInvertible_of_bijective [CompleteSpace X] [CompleteSpace Y] {L : X →L[ℝ] Y}
    (h : Function.Bijective L) : L.IsInvertible :=
  ⟨ContinuousLinearEquiv.ofBijective L (LinearMap.ker_eq_bot.2 h.1) (LinearMap.range_eq_top.2 h.2),
    rfl⟩

/-- In index `0` the kernel and the cokernel have the same dimension. -/
theorem finrank_ker_eq_coker {L : X →L[ℝ] Y} (h0 : L.index = 0) :
    Module.finrank ℝ L.ker = Module.finrank ℝ (Y ⧸ L.range) := by
  have h := LinearMap.index_eq_finrank_sub (f := L.toLinearMap)
  rw [h0] at h
  omega

/-- A Fredholm operator of index `0` becomes invertible after adding an operator with
finite-dimensional range. -/
theorem exists_finiteRank [CompleteSpace X] [CompleteSpace Y] {L : X →L[ℝ] Y}
    (hL : L.IsFredholm) (h0 : L.index = 0) :
    ∃ R : X →L[ℝ] Y, FiniteDimensional ℝ R.range ∧ (L + R).IsInvertible := by
  obtain ⟨pkg⟩ := hL.nonempty_fredholmPackage
  have := pkg.decDom.finite_X₀
  have := pkg.decCodom.finite_X₀
  have hd : Module.finrank ℝ pkg.decDom.X₀ = Module.finrank ℝ pkg.decCodom.X₀ := by
    rw [← (Submodule.quotientEquivOfIsCompl _ _ pkg.decCodom.isTopCompl.isCompl).finrank_eq,
      ← pkg.ker_eq, ← pkg.range_eq]
    exact finrank_ker_eq_coker h0
  let e : pkg.decDom.X₀ ≃L[ℝ] pkg.decCodom.X₀ := ContinuousLinearEquiv.ofFinrankEq hd
  let q := pkg.decDom.X₀.projectionOntoL pkg.decDom.X₁ pkg.decDom.isTopCompl.symm
  let R : X →L[ℝ] Y := pkg.decCodom.X₀.subtypeL ∘L (e : _ →L[ℝ] _) ∘L q
  refine ⟨R, ?_, ?_⟩
  · have : R.range ≤ pkg.decCodom.X₀ := by
      rintro _ ⟨x, rfl⟩
      exact (e (q x)).2
    exact Submodule.finiteDimensional_of_le this
  · have hdom := pkg.decDom.isTopCompl.isCompl
    have hcod := pkg.decCodom.isTopCompl.isCompl
    have hval (x : X) : (L + R) x = (pkg.equiv (pkg.decDom.proj x) : Y) + (e (q x) : Y) := by
      conv_lhs => rw [pkg.eq_equiv]
      rfl
    refine isInvertible_of_bijective ⟨(injective_iff_map_eq_zero _).2 fun x hx => ?_, fun y => ?_⟩
    · rw [hval] at hx
      have h1 : (pkg.equiv (pkg.decDom.proj x) : Y) = 0 :=
        Submodule.disjoint_def.1 hcod.disjoint _ (Subtype.prop _)
          (by rw [eq_neg_of_add_eq_zero_left hx]; exact Submodule.neg_mem _ (Subtype.prop _))
      rw [h1, zero_add] at hx
      have h2 : pkg.decDom.proj x = 0 := by simpa using h1
      have h3 : q x = 0 := by simpa using hx
      exact Submodule.disjoint_def.1 hdom.disjoint _
        ((Submodule.projectionOntoL_apply_eq_zero_iff _).1 h3)
        ((Submodule.projectionOntoL_apply_eq_zero_iff _).1 h2)
    · obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 (hcod.sup_eq_top.symm ▸ mem_univ y :
        y ∈ pkg.decCodom.X₁ ⊔ pkg.decCodom.X₀)
      refine ⟨(pkg.equiv.symm ⟨a, ha⟩ : X) + (e.symm ⟨b, hb⟩ : X), ?_⟩
      have h1 : pkg.decDom.proj ((pkg.equiv.symm ⟨a, ha⟩ : X) + (e.symm ⟨b, hb⟩ : X)) =
          pkg.equiv.symm ⟨a, ha⟩ := by
        rw [map_add, Submodule.projectionOntoL_apply_left, Submodule.projectionOntoL_apply_right,
          add_zero]
      have h2 : q ((pkg.equiv.symm ⟨a, ha⟩ : X) + (e.symm ⟨b, hb⟩ : X)) = e.symm ⟨b, hb⟩ := by
        rw [map_add, Submodule.projectionOntoL_apply_left, Submodule.projectionOntoL_apply_right,
          zero_add]
      rw [hval, h1, h2]
      simp

/-- An injective Fredholm operator of index `0` is invertible. -/
theorem isInvertible_of_injective {L : X →L[ℝ] Y}
    (hL : L.IsFredholm) (h0 : L.index = 0)
    (hi : Function.Injective L) : L.IsInvertible := by
  refine ContinuousLinearMap.isInvertible_iff_isFredholm_and_bijective.2 ⟨hL, hi, ?_⟩
  have h1 := finrank_ker_eq_coker h0
  rw [LinearMap.ker_eq_bot.2 hi, finrank_bot] at h1
  have := hL.finite_coker
  have h2 := Module.finrank_zero_iff.1 h1.symm
  exact LinearMap.range_eq_top.1 (Submodule.Quotient.subsingleton_iff.1 h2)

/-- A surjective Fredholm operator of index `0` is injective. -/
theorem injective_of_surjective {L : X →L[ℝ] Y} (hL : L.IsFredholm) (h0 : L.index = 0)
    (hs : Function.Surjective L) : Function.Injective L := by
  have h1 := finrank_ker_eq_coker h0
  have h3 : Subsingleton (Y ⧸ L.range) :=
    Submodule.Quotient.subsingleton_iff.2 (LinearMap.range_eq_top.2 hs)
  rw [Module.finrank_zero_of_subsingleton (M := Y ⧸ L.range)] at h1
  have := hL.finite_ker
  exact LinearMap.ker_eq_bot.1 (Submodule.finrank_eq_zero.1 h1)

/-- If the range of an operator of index `0` has codimension at most one, then its kernel is a line
or zero. -/
theorem exists_eq_smul {L : X →L[ℝ] Y} (hL : L.IsFredholm) (h0 : L.index = 0) {g : Y}
    (hg : ∀ y, ∃ a : ℝ, ∃ x, y = a • g + L x) {v : X} (hv : v ≠ 0) (hLv : L v = 0) {u : X}
    (hu : L u = 0) : ∃ a : ℝ, u = a • v := by
  have := hL.finite_ker
  have h1 : Module.finrank ℝ (Y ⧸ L.range) ≤ 1 := by
    refine finrank_le_one (L.range.mkQ g) fun w => ?_
    obtain ⟨y, rfl⟩ := L.range.mkQ_surjective w
    obtain ⟨a, x, rfl⟩ := hg y
    refine ⟨a, ?_⟩
    have : L.range.mkQ (L x) = 0 := by simp
    rw [map_add, this, add_zero, map_smul]
  rw [← finrank_ker_eq_coker h0] at h1
  obtain ⟨w, hw⟩ := finrank_le_one_iff.1 h1
  obtain ⟨a, ha⟩ := hw ⟨v, hLv⟩
  obtain ⟨b, hb⟩ := hw ⟨u, hu⟩
  have ha' : a • (w : X) = v := congrArg Subtype.val ha
  have hb' : b • (w : X) = u := congrArg Subtype.val hb
  have ha0 : a ≠ 0 := by rintro rfl; exact hv (by simpa using ha'.symm)
  exact ⟨b / a, by rw [← ha', ← hb', smul_smul, div_mul_cancel₀ _ ha0]⟩

end Algebra

section Compact
/-- If the derivative of `f` at `a` is bounded below up to an operator `N` into a finite-dimensional
space, then the zeros of `f` near `a` form a compact set. -/
theorem exists_isCompact_zeros {E Y G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup G]
    [NormedSpace ℝ G] [FiniteDimensional ℝ G] {f : E → Y} (hf : Continuous f) {f' : E →L[ℝ] Y}
    {a : E} (hf' : HasStrictFDerivAt f f' a) (N : E →L[ℝ] G) {c : ℝ}
    (hc : ∀ z, ‖z‖ ≤ c * (‖f' z‖ + ‖N z‖)) :
    ∃ r > 0, IsCompact (closedBall a r ∩ f ⁻¹' {0}) := by
  have := FiniteDimensional.proper ℝ G
  obtain ⟨d, hd, hcd⟩ : ∃ d : NNReal, 0 < d ∧ c * d ≤ 1 / 2 := by
    have h0 : 0 < 1 / (2 * (|c| + 1)) := by positivity
    refine ⟨Real.toNNReal (1 / (2 * (|c| + 1))), Real.toNNReal_pos.2 h0, ?_⟩
    · rw [Real.coe_toNNReal _ h0.le, mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [le_abs_self c]
  obtain ⟨s, hs, h1⟩ := hf'.approximates_deriv_on_nhds (c := d) (Or.inr hd)
  obtain ⟨r, hr, hrs⟩ := nhds_basis_closedBall.mem_iff.1 hs
  refine ⟨r, hr, ?_⟩
  set S := closedBall a r ∩ f ⁻¹' {0}
  have hS : IsClosed S := isClosed_closedBall.inter (isClosed_singleton.preimage hf)
  have hlip (z : S) (w : S) : dist (z : E) w ≤ 2 * |c| * dist (N z) (N w) := by
    have h2 := h1 z (hrs z.2.1) w (hrs w.2.1)
    have hz : f z = 0 := z.2.2
    have hw : f w = 0 := w.2.2
    rw [hz, hw, sub_zero, zero_sub, norm_neg] at h2
    have h3 := hc ((z : E) - w)
    rw [map_sub N] at h3
    rw [dist_eq_norm, dist_eq_norm]
    have h4 := norm_nonneg ((z : E) - w)
    have h5 : c * (‖f' ((z : E) - w)‖ + ‖N z - N w‖) ≤
        1 / 2 * ‖(z : E) - w‖ + |c| * ‖N z - N w‖ := by
      rcases le_total 0 c with h | h
      · rw [abs_of_nonneg h]
        nlinarith [mul_le_mul_of_nonneg_left h2 h, mul_le_mul_of_nonneg_right hcd h4]
      · have := mul_nonneg (abs_nonneg c) (norm_nonneg (N z - N w))
        nlinarith [mul_nonneg_of_nonpos_of_nonpos h (neg_nonpos.2 (add_nonneg
          (norm_nonneg (f' ((z : E) - w))) (norm_nonneg (N z - N w))))]
    linarith
  have hanti : AntilipschitzWith ⟨2 * |c|, by positivity⟩ (fun z : S => N z) :=
    AntilipschitzWith.of_le_mul_dist fun z w => hlip z w
  have : CompleteSpace S := hS.completeSpace_coe
  have hemb : IsClosedEmbedding (fun z : S => N z) :=
    hanti.isClosedEmbedding (N.uniformContinuous.comp uniformContinuous_subtypeVal)
  have hcpt : IsCompact ((fun z : S => N z) ⁻¹' closedBall 0 (‖N‖ * (‖a‖ + r))) :=
    hemb.isCompact_preimage (isCompact_closedBall _ _)
  have huniv : (fun z : S => N z) ⁻¹' closedBall 0 (‖N‖ * (‖a‖ + r)) = univ := by
    refine eq_univ_of_forall fun z => ?_
    rw [mem_preimage, mem_closedBall_zero_iff]
    refine (N.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    have h6 := norm_sub_norm_le (z : E) a
    have h7 : ‖(z : E) - a‖ ≤ r := mem_closedBall_iff_norm.1 z.2.1
    linarith
  rw [huniv] at hcpt
  exact isCompact_iff_compactSpace.2 ⟨hcpt⟩

/-- A closed set which is locally compact at the points of a compact set `K` is compact near `K`. -/
theorem exists_isCompact_near {E : Type*} [PseudoMetricSpace E] {K S : Set E} (hK : IsCompact K)
    (h : ∀ a ∈ K, ∃ r > 0, IsCompact (closedBall a r ∩ S)) :
    ∃ r > 0, ∀ T : Set E, IsClosed T → T ⊆ cthickening r K → IsCompact (T ∩ S) := by
  choose! r hr hrS using h
  obtain ⟨t, htK, ht⟩ := hK.elim_nhds_subcover (fun a => ball a (r a))
    fun a ha => ball_mem_nhds a (hr a ha)
  obtain ⟨d, hd, hdK⟩ := hK.exists_cthickening_subset_open
    (isOpen_biUnion fun a (_ : a ∈ t) => isOpen_ball) ht
  refine ⟨d, hd, fun T hT hTK => ?_⟩
  have h1 : IsCompact (⋃ a ∈ t, closedBall a (r a) ∩ S) :=
    t.isCompact_biUnion fun a ha => hrS a (htK a ha)
  have h2 : T ∩ S = (⋃ a ∈ t, closedBall a (r a) ∩ S) ∩ T := by
    ext z
    constructor
    · rintro ⟨hz, hzS⟩
      obtain ⟨a, ha, hza⟩ := mem_iUnion₂.1 (hdK (hTK hz))
      exact ⟨mem_iUnion₂.2 ⟨a, ha, ball_subset_closedBall hza, hzS⟩, hz⟩
    · rintro ⟨hz, hzT⟩
      obtain ⟨a, ha, hza⟩ := mem_iUnion₂.1 hz
      exact ⟨hzT, hza.2⟩
  rw [h2]
  exact h1.inter_right hT

/-- The fibres of a compact set over points near `p₀` lie in every neighbourhood of the fibre over
`p₀`. -/
theorem eventually_of_compact {A P : Type*} [TopologicalSpace A] [TopologicalSpace P] [T2Space P]
    {S O : Set (A × P)} (hS : IsCompact S) (hO : IsOpen O) {p₀ : P}
    (h : ∀ a, (a, p₀) ∈ S → (a, p₀) ∈ O) : ∀ᶠ p in 𝓝 p₀, ∀ a, (a, p) ∈ S → (a, p) ∈ O := by
  have h1 : IsClosed (Prod.snd '' (S \ O)) := ((hS.diff hO).image continuous_snd).isClosed
  filter_upwards [h1.isOpen_compl.mem_nhds (x := p₀) (by
    rintro ⟨⟨a, p⟩, ⟨h2, h3⟩, rfl⟩
    exact h3 (h a h2))] with p hp a ha
  by_contra h2
  exact hp ⟨(a, p), ⟨ha, h2⟩, rfl⟩
end Compact
variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y]

/-- A Fredholm operator of index `0`. -/
def IsIndexZero (L : X →L[ℝ] Y) : Prop := L.IsFredholm ∧ L.index = 0

/-- The perturbations `y + T x` with `y ∈ C` and `T ∈ A` suffice at a zero with partial derivative
`L`. -/
structure IsAdapted (C : Submodule ℝ Y) (A : Submodule ℝ (X →L[ℝ] Y)) (L : X →L[ℝ] Y) : Prop where
  range : ∀ y, ∃ x, y - L x ∈ C
  ker : ∀ v ≠ 0, L v = 0 → ∀ y, ∃ x, ∃ T ∈ A, y = L x + T v

theorem IsAdapted.mono {C C' : Submodule ℝ Y} {A A' : Submodule ℝ (X →L[ℝ] Y)} {L : X →L[ℝ] Y}
    (h : IsAdapted C A L) (hC : C ≤ C') (hA : A ≤ A') : IsAdapted C' A' L where
  range y := (h.range y).imp fun _ hx => hC hx
  ker v hv hLv y := by
    obtain ⟨x, T, hT, hy⟩ := h.ker v hv hLv y
    exact ⟨x, T, hA hT, hy⟩

/-- The partial derivative of `G` with respect to the second variable. -/
noncomputable def dx (G : ℝ × X → Y) (z : ℝ × X) : X →L[ℝ] Y := fderiv ℝ G z ∘L .inr ℝ ℝ X

theorem dx_apply (G : ℝ × X → Y) (z : ℝ × X) (v : X) : dx G z v = fderiv ℝ G z (0, v) := rfl

theorem fderiv_apply_eq (G : ℝ × X → Y) (z h : ℝ × X) :
    fderiv ℝ G z h = h.1 • fderiv ℝ G z (1, 0) + dx G z h.2 := by
  rw [dx_apply, ← map_smul, ← map_add]
  congr 1
  ext <;> simp

theorem continuous_dx {G : ℝ × X → Y} (hG : ContDiff ℝ 2 G) : Continuous (dx G) :=
  (hG.continuous_fderiv two_ne_zero).clm_comp continuous_const

/-- The derivative of `(z, v) ↦ (G z, dx G z v)` at `(z, v)` is surjective. -/
def IsGeneric (G : ℝ × X → Y) (z : ℝ × X) (v : X) : Prop :=
  ∀ y₁ y₂, ∃ a w, fderiv ℝ G z a = y₁ ∧ fderiv ℝ (fderiv ℝ G) z a (0, v) + dx G z w = y₂

section Perturbation
variable (F : ℝ × X → Y) {C : Submodule ℝ Y} {A : Submodule ℝ (X →L[ℝ] Y)}

/-- The perturbation of `F` by `x ↦ y + T x`. -/
def pert (p : C × A) (z : ℝ × X) : Y := F z + ((p.1 : Y) + (p.2 : X →L[ℝ] Y) z.2)

/-- The map whose zeros with `v ≠ 0` are the zeros of the perturbation at which the partial
derivative has the kernel vector `v`. -/
noncomputable def foldMap (q : ((ℝ × X) × X) × (C × A)) : Y × Y :=
  (F q.1.1 + ((q.2.1 : Y) + (q.2.2 : X →L[ℝ] Y) q.1.1.2),
    fderiv ℝ F q.1.1 (0, q.1.2) + (q.2.2 : X →L[ℝ] Y) q.1.2)

variable {F}

theorem pert_zero : pert F (0 : C × A) = F := by
  funext z
  simp [pert]

theorem hasFDerivAt_pert (hF : ContDiff ℝ 2 F) (p : C × A) (z : ℝ × X) :
    HasFDerivAt (pert F p) (fderiv ℝ F z + (p.2 : X →L[ℝ] Y) ∘L .snd ℝ ℝ X) z := by
  refine (hF.differentiable two_ne_zero z).hasFDerivAt.add ?_
  exact ((p.2 : X →L[ℝ] Y).hasFDerivAt.comp z hasFDerivAt_snd).const_add _

theorem fderiv_pert (hF : ContDiff ℝ 2 F) (p : C × A) :
    fderiv ℝ (pert F p) = fun z => fderiv ℝ F z + (p.2 : X →L[ℝ] Y) ∘L .snd ℝ ℝ X :=
  funext fun z => (hasFDerivAt_pert hF p z).fderiv

theorem dx_pert (hF : ContDiff ℝ 2 F) (p : C × A) (z : ℝ × X) :
    dx (pert F p) z = dx F z + p.2 := by
  rw [dx, fderiv_pert hF]
  ext v
  rfl

theorem fderiv_fderiv_pert (hF : ContDiff ℝ 2 F) (p : C × A) :
    fderiv ℝ (fderiv ℝ (pert F p)) = fderiv ℝ (fderiv ℝ F) := by
  rw [fderiv_pert hF]
  funext z
  exact fderiv_add_const _

theorem contDiff_pert (hF : ContDiff ℝ 2 F) (p : C × A) : ContDiff ℝ 2 (pert F p) :=
  hF.add (contDiff_const.add ((p.2 : X →L[ℝ] Y).contDiff.comp contDiff_snd))

theorem foldMap_eq (hF : ContDiff ℝ 2 F) (z : ℝ × X) (v : X) (p : C × A) :
    foldMap F ((z, v), p) = (pert F p z, dx (pert F p) z v) := by
  rw [dx_pert hF]
  rfl

theorem contDiff_foldMap (hF : ContDiff ℝ 2 F) :
    ContDiff ℝ 1 (foldMap F : ((ℝ × X) × X) × (C × A) → Y × Y) := by
  have h1 : ContDiff ℝ 1 (fun q : ((ℝ × X) × X) × (C × A) => q.1.1) := contDiff_fst.fst
  have h2 : ContDiff ℝ 1 (fun q : ((ℝ × X) × X) × (C × A) => q.1.2) := contDiff_fst.snd
  have h3 : ContDiff ℝ 1 (fun q : ((ℝ × X) × X) × (C × A) => (q.2.1 : Y)) :=
    C.subtypeL.contDiff.comp contDiff_snd.fst
  have h4 : ContDiff ℝ 1 (fun q : ((ℝ × X) × X) × (C × A) => (q.2.2 : X →L[ℝ] Y)) :=
    A.subtypeL.contDiff.comp contDiff_snd.snd
  refine ContDiff.prodMk ?_ ?_
  · exact ((hF.of_le one_le_two).comp h1).add (h3.add (h4.clm_apply h1.snd))
  · exact (((hF.fderiv_right (m := 1) le_rfl).comp h1).clm_apply
      (contDiff_const.prodMk h2)).add (h4.clm_apply h2)

theorem fderiv_foldMap (hF : ContDiff ℝ 2 F) (q h : ((ℝ × X) × X) × (C × A)) :
    fderiv ℝ (foldMap F) q h =
      (fderiv ℝ F q.1.1 h.1.1 + ((h.2.1 : Y) + ((q.2.2 : X →L[ℝ] Y) h.1.1.2 +
          (h.2.2 : X →L[ℝ] Y) q.1.1.2)),
        (dx F q.1.1 h.1.2 + fderiv ℝ (fderiv ℝ F) q.1.1 h.1.1 (0, q.1.2)) +
          ((q.2.2 : X →L[ℝ] Y) h.1.2 + (h.2.2 : X →L[ℝ] Y) q.1.2)) := by
  have h1 : HasFDerivAt (fun q : ((ℝ × X) × X) × (C × A) => q.1.1) _ q :=
    (hasFDerivAt_fst (𝕜 := ℝ) (p := q)).fst
  have h2 : HasFDerivAt (fun q : ((ℝ × X) × X) × (C × A) => q.1.2) _ q :=
    (hasFDerivAt_fst (𝕜 := ℝ) (p := q)).snd
  have h3 : HasFDerivAt (fun q : ((ℝ × X) × X) × (C × A) => (q.2.1 : Y)) _ q :=
    C.subtypeL.hasFDerivAt.comp q (hasFDerivAt_snd (𝕜 := ℝ) (p := q)).fst
  have h4 : HasFDerivAt (fun q : ((ℝ × X) × X) × (C × A) => (q.2.2 : X →L[ℝ] Y)) _ q :=
    A.subtypeL.hasFDerivAt.comp q (hasFDerivAt_snd (𝕜 := ℝ) (p := q)).snd
  have h5 := (hF.differentiable two_ne_zero q.1.1).hasFDerivAt.comp q h1
  have h6 := ((hF.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero
    q.1.1).hasFDerivAt.comp q h1
  have h7 := (h5.add (h3.add (h4.clm_apply h1.snd))).prodMk
    ((h6.clm_apply ((hasFDerivAt_const (0 : ℝ) q).prodMk h2)).add (h4.clm_apply h2))
  have h8 : fderiv ℝ (foldMap F) q = _ := h7.fderiv
  rw [h8]
  rfl

end Perturbation

/-- A linear map which vanishes on the kernel of a map into a finite-dimensional space has finite
range. -/
theorem hasFiniteRange_of_ker {V U G : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup U]
    [Module ℝ U] [AddCommGroup G] [Module ℝ G] [FiniteDimensional ℝ G] {f : V →ₗ[ℝ] U}
    (N : V →ₗ[ℝ] G) (h : ∀ x, N x = 0 → f x = 0) : f.HasFiniteRange := by
  have h1 : N.ker.CoFG := LinearMap.ker_coFG_iff_hasFiniteRange.2 (by simp)
  exact LinearMap.ker_coFG_iff_hasFiniteRange.1 (h1.of_le h)

variable [CompleteSpace X]

theorem isOpen_isIndexZero : IsOpen {L : X →L[ℝ] Y | IsIndexZero L} :=
  isOpen_iff_mem_nhds.2 fun L hL => by
    filter_upwards [hL.1.eventually_nhds, hL.1.eventually_nhds_index_eq] with M h1 h2
    exact ⟨h1, h2.trans hL.2⟩

variable [CompleteSpace Y]

/-- For a compact set of Fredholm operators of index `0`, finite-dimensional spaces of
perturbations suffice. -/
theorem exists_adapted {S : Set (X →L[ℝ] Y)} (hS : IsCompact S) (h : ∀ L ∈ S, IsIndexZero L) :
    ∃ (C : Submodule ℝ Y) (A : Submodule ℝ (X →L[ℝ] Y)), FiniteDimensional ℝ C ∧
      FiniteDimensional ℝ A ∧ (∀ T ∈ A, ∀ x, T x ∈ C) ∧ ∀ L ∈ S, IsAdapted C A L := by
  refine hS.induction_on (p := fun S => ∃ (C : Submodule ℝ Y) (A : Submodule ℝ (X →L[ℝ] Y)),
    FiniteDimensional ℝ C ∧ FiniteDimensional ℝ A ∧ (∀ T ∈ A, ∀ x, T x ∈ C) ∧
      ∀ L ∈ S, IsAdapted C A L) ?_ ?_ ?_ fun L hL => ?_
  · exact ⟨⊥, ⊥, inferInstance, inferInstance, fun T hT x => by simp [(Submodule.mem_bot ℝ).1 hT],
      fun L hL => hL.elim⟩
  · rintro s t hst ⟨C, A, h1, h2, h3, h4⟩
    exact ⟨C, A, h1, h2, h3, fun L hL => h4 L (hst hL)⟩
  · rintro s t ⟨C, A, h1, h2, h3, h4⟩ ⟨C', A', h1', h2', h3', h4'⟩
    refine ⟨C ⊔ C', A ⊔ A', inferInstance, inferInstance, fun T hT x => ?_, ?_⟩
    · obtain ⟨T₁, hT₁, T₂, hT₂, rfl⟩ := Submodule.mem_sup.1 hT
      exact Submodule.add_mem_sup (h3 _ hT₁ x) (h3' _ hT₂ x)
    · rintro L (hL | hL)
      · exact (h4 L hL).mono le_sup_left le_sup_left
      · exact (h4' L hL).mono le_sup_right le_sup_right
  · obtain ⟨R, hR, hinv⟩ := exists_finiteRank (h L hL).1 (h L hL).2
    let C := R.range
    let R' : X →L[ℝ] C := R.codRestrict C fun x => LinearMap.mem_range_self _ x
    let c : (C →L[ℝ] C) →ₗ[ℝ] (X →L[ℝ] Y) :=
      { toFun := fun T => C.subtypeL ∘L (T ∘L R')
        map_add' := fun T T' => by ext x; simp
        map_smul' := fun a T => by ext x; simp }
    have hnear : ∀ᶠ M in 𝓝[S] L, (M + R).IsInvertible := by
      have h1 : Tendsto (fun M : X →L[ℝ] Y => M + R) (𝓝 L) (𝓝 (L + R)) :=
        (continuous_id.add continuous_const).tendsto L
      exact (h1.eventually hinv.eventually_nhds).filter_mono nhdsWithin_le_nhds
    refine ⟨_, hnear, C, LinearMap.range c, hR, inferInstance, ?_, ?_⟩
    · rintro _ ⟨T, rfl⟩ x
      exact (T (R' x)).2
    · intro M hM
      have hM' : (M + R).IsInvertible := hM
      constructor
      · intro y
        obtain ⟨x, hx⟩ := hM'.surjective y
        refine ⟨x, ?_⟩
        have : y - M x = R x := by rw [← hx, _root_.add_apply, add_sub_cancel_left]
        rw [this]
        exact LinearMap.mem_range_self _ x
      · intro v hv hMv y
        obtain ⟨x, hx⟩ := hM'.surjective y
        have hRv : R' v ≠ 0 := fun h0 => hv <| (injective_iff_map_eq_zero _).1 hM'.injective v (by
          have : R v = 0 := congrArg Subtype.val h0
          rw [_root_.add_apply, hMv, this, add_zero])
        obtain ⟨f, hf⟩ := SeparatingDual.exists_eq_one (R := ℝ) hRv
        refine ⟨x, c (f.smulRight (R' x)), LinearMap.mem_range_self _ _, ?_⟩
        have : c (f.smulRight (R' x)) v = f (R' v) • R x := rfl
        rw [this, hf, one_smul, ← hx, _root_.add_apply]
section Perturbation
variable {F : ℝ × X → Y} {C : Submodule ℝ Y} {A : Submodule ℝ (X →L[ℝ] Y)}

/-- The zeros of `foldMap F` near `(k, 0, 0)` form a compact set. -/
theorem exists_isCompact_foldMap [FiniteDimensional ℝ C] [FiniteDimensional ℝ A]
    (hF : ContDiff ℝ 2 F) {k : ℝ × X} (hk : IsIndexZero (dx F k)) :
    ∃ r > 0, IsCompact (closedBall (((k, 0), 0) : ((ℝ × X) × X) × (C × A)) r ∩
      foldMap F ⁻¹' {0}) := by
  have := FiniteDimensional.completeSpace ℝ C
  have := FiniteDimensional.completeSpace ℝ A
  obtain ⟨R, hR, S, hS⟩ := exists_finiteRank hk.1 hk.2
  let R' : X →L[ℝ] R.range := R.codRestrict _ fun x => LinearMap.mem_range_self _ x
  have hR' (x : X) : ‖R' x‖ = ‖R x‖ := rfl
  let N : ((ℝ × X) × X) × (C × A) →L[ℝ] (ℝ × R.range) × (R.range × (C × A)) :=
    ((ContinuousLinearMap.id ℝ ℝ).prodMap R').prodMap (.id ℝ (R.range × (C × A))) ∘L
      ((ContinuousLinearEquiv.prodAssoc ℝ (ℝ × X) R.range (C × A) : _ →L[ℝ] _) ∘L
        ((ContinuousLinearMap.id ℝ (ℝ × X)).prodMap R').prodMap (.id ℝ (C × A)))
  have hN (h : ((ℝ × X) × X) × (C × A)) : N h = ((h.1.1.1, R' h.1.1.2), (R' h.1.2, h.2)) := rfl
  let K := ‖(S.symm : Y →L[ℝ] X)‖
  have hK : 0 ≤ K := norm_nonneg _
  have hSK (x : X) : ‖x‖ ≤ K * (‖dx F k x‖ + ‖R x‖) := by
    have h1 : S x = dx F k x + R x := by
      rw [← _root_.add_apply, ← hS]
      rfl
    calc ‖x‖ = ‖(S.symm : Y →L[ℝ] X) (S x)‖ := by simp
      _ ≤ K * ‖S x‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ K * (‖dx F k x‖ + ‖R x‖) := by
        rw [h1]
        exact mul_le_mul_of_nonneg_left (norm_add_le _ _) hK
  let c := ‖fderiv ℝ F k (1, 0)‖
  have hc : 0 ≤ c := norm_nonneg _
  refine exists_isCompact_zeros (contDiff_foldMap hF).continuous
    ((contDiff_foldMap hF).hasStrictFDerivAt one_ne_zero) N
    (c := 1 + K * (3 + c + ‖k.2‖)) fun h => ?_
  have hh := fderiv_foldMap (A := A) (C := C) hF ((k, 0), 0) h
  set D := fderiv ℝ (foldMap F : ((ℝ × X) × X) × (C × A) → Y × Y) ((k, 0), 0) h
  have hD1 : D.1 = fderiv ℝ F k h.1.1 + ((h.2.1 : Y) + (h.2.2 : X →L[ℝ] Y) k.2) := by
    rw [hh]; simp
  have hD2 : D.2 = dx F k h.1.2 := by
    have h1 : fderiv ℝ (fderiv ℝ F) k h.1.1 (0, 0) = 0 := map_zero _
    rw [hh]; simp [h1]
  have hn1 : ‖h.1.1.1‖ ≤ ‖N h‖ := (norm_fst_le (N h).1).trans (norm_fst_le _)
  have hn2 : ‖R h.1.1.2‖ ≤ ‖N h‖ := (norm_snd_le (N h).1).trans (norm_fst_le _)
  have hn3 : ‖R h.1.2‖ ≤ ‖N h‖ := (norm_fst_le (N h).2).trans (norm_snd_le _)
  have hn4 : ‖h.2‖ ≤ ‖N h‖ := (norm_snd_le (N h).2).trans (norm_snd_le _)
  have hn5 : ‖(h.2.1 : Y)‖ ≤ ‖N h‖ := (norm_fst_le h.2).trans hn4
  have hn6 : ‖(h.2.2 : X →L[ℝ] Y)‖ ≤ ‖N h‖ := (norm_snd_le h.2).trans hn4
  have hd1 : ‖D.1‖ ≤ ‖D‖ := norm_fst_le _
  have hd2 : ‖D.2‖ ≤ ‖D‖ := norm_snd_le _
  have hN0 := norm_nonneg (N h)
  have hD0 := norm_nonneg D
  have hk0 := norm_nonneg k.2
  have e1 : ‖dx F k h.1.1.2‖ ≤ ‖D‖ + ‖N h‖ * (c + 1 + ‖k.2‖) := by
    have e2 : dx F k h.1.1.2 = D.1 - (h.1.1.1 • fderiv ℝ F k (1, 0) +
        ((h.2.1 : Y) + (h.2.2 : X →L[ℝ] Y) k.2)) := by
      rw [hD1, fderiv_apply_eq F k h.1.1]; abel
    have e3 : ‖h.1.1.1 • fderiv ℝ F k (1, 0)‖ ≤ ‖N h‖ * c := by
      rw [norm_smul]; exact mul_le_mul_of_nonneg_right hn1 hc
    have e4 : ‖(h.2.2 : X →L[ℝ] Y) k.2‖ ≤ ‖N h‖ * ‖k.2‖ :=
      (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right hn6 hk0)
    rw [e2]
    refine (norm_sub_le _ _).trans ?_
    have e5 := norm_add_le (h.1.1.1 • fderiv ℝ F k (1, 0)) ((h.2.1 : Y) + (h.2.2 : X →L[ℝ] Y) k.2)
    have e6 := norm_add_le (h.2.1 : Y) ((h.2.2 : X →L[ℝ] Y) k.2)
    linarith
  have b1 : ‖h.1.1.2‖ ≤ (1 + K * (3 + c + ‖k.2‖)) * (‖D‖ + ‖N h‖) := by
    have h1 := (hSK h.1.1.2).trans (mul_le_mul_of_nonneg_left (add_le_add e1 hn2) hK)
    nlinarith [mul_nonneg hK hD0, mul_nonneg hK hN0, mul_nonneg (mul_nonneg hK hD0) hc,
      mul_nonneg (mul_nonneg hK hD0) hk0]
  have b2 : ‖h.1.2‖ ≤ (1 + K * (3 + c + ‖k.2‖)) * (‖D‖ + ‖N h‖) := by
    have h1 := (hSK h.1.2).trans (mul_le_mul_of_nonneg_left
      (add_le_add (hD2 ▸ hd2) hn3) hK)
    nlinarith [mul_nonneg hK hD0, mul_nonneg hK hN0, mul_nonneg (mul_nonneg hK hD0) hc,
      mul_nonneg (mul_nonneg hK hD0) hk0, mul_nonneg (mul_nonneg hK hN0) hc,
      mul_nonneg (mul_nonneg hK hN0) hk0]
  have b3 : ‖N h‖ ≤ (1 + K * (3 + c + ‖k.2‖)) * (‖D‖ + ‖N h‖) := by
    have : 0 ≤ K * (3 + c + ‖k.2‖) * (‖D‖ + ‖N h‖) := by positivity
    linarith
  exact norm_prod_le_iff.2 ⟨norm_prod_le_iff.2 ⟨norm_prod_le_iff.2 ⟨hn1.trans b3, b1⟩, b2⟩,
    hn4.trans b3⟩

/-- Near a zero with a kernel vector `v`, almost all perturbations are generic. -/
theorem exists_null_near [FiniteDimensional ℝ C] [FiniteDimensional ℝ A]
    [MeasurableSpace (C × A)] [BorelSpace (C × A)] (μ : Measure (C × A)) [μ.IsAddHaarMeasure]
    (hCA : ∀ T ∈ A, ∀ x, T x ∈ C) (hF : ContDiff ℝ 2 F) {k : ℝ × X} (hk : IsIndexZero (dx F k))
    (hA : IsAdapted C A (dx F k)) {v : X} (hv : v ≠ 0) (hkv : dx F k v = 0) :
    ∃ N : Set (((ℝ × X) × X) × (C × A)), IsOpen N ∧ ((k, v), 0) ∈ N ∧
      μ {p | ∃ z w, ((z, w), p) ∈ N ∧ foldMap F ((z, w), p) = 0 ∧
        ¬ IsGeneric (pert F p) z w} = 0 := by
  obtain ⟨l, hl⟩ := SeparatingDual.exists_eq_one (R := ℝ) hv
  let Φ : ((ℝ × X) × X) × (C × A) → (Y × Y) × ℝ := fun q => (foldMap F q, l q.1.2 - 1)
  have hΦ : ContDiff ℝ 1 Φ := (contDiff_foldMap hF).prodMk
    ((l.contDiff.comp contDiff_fst.snd).sub contDiff_const)
  have hΦ' (q h : ((ℝ × X) × X) × (C × A)) :
      fderiv ℝ Φ q h = (fderiv ℝ (foldMap F) q h, l h.1.2) := by
    have h1 := ((contDiff_foldMap hF).differentiable one_ne_zero q).hasFDerivAt (𝕜 := ℝ)
    have h2 := ((l.hasFDerivAt.comp q (hasFDerivAt_fst (𝕜 := ℝ) (p := q)).snd).sub_const 1)
    have h3 : fderiv ℝ Φ q = _ := (h1.prodMk h2).fderiv
    rw [h3]
    rfl
  have hsurj : Function.Surjective (fderiv ℝ Φ ((k, v), 0)) := by
    rintro ⟨⟨y₁, y₂⟩, r⟩
    obtain ⟨x, hx⟩ := hA.range y₁
    obtain ⟨w, T, hT, hw⟩ := hA.ker v hv hkv (y₂ - fderiv ℝ (fderiv ℝ F) k (0, x) (0, v))
    let b : C := ⟨y₁ - dx F k x, hx⟩ - ⟨T k.2, hCA T hT _⟩
    refine ⟨(((0, x), w + (r - l w) • v), (b, ⟨T, hT⟩)), ?_⟩
    rw [hΦ', fderiv_foldMap hF]
    refine Prod.ext (Prod.ext ?_ ?_) ?_
    · change fderiv ℝ F k (0, x) + ((y₁ - dx F k x - T k.2) + ((0 : X →L[ℝ] Y) x + T k.2)) = y₁
      rw [dx_apply, _root_.zero_apply]
      abel
    · change (dx F k (w + (r - l w) • v) + fderiv ℝ (fderiv ℝ F) k (0, x) (0, v)) +
        ((0 : X →L[ℝ] Y) _ + T v) = y₂
      rw [map_add, map_smul, hkv, smul_zero, add_zero, _root_.zero_apply, zero_add, add_right_comm,
        ← hw, sub_add_cancel]
    · change l (w + (r - l w) • v) = r
      rw [map_add, map_smul, hl, smul_eq_mul, mul_one, add_sub_cancel]
  obtain ⟨R, hR, S, hS⟩ := exists_finiteRank hk.1 hk.2
  have hSx (x : X) : S x = dx F k x + R x := by
    rw [← _root_.add_apply, ← hS]
    rfl
  let J₀ : (ℝ × X) × X →L[ℝ] (Y × Y) × ℝ :=
    (((S : X →L[ℝ] Y) ∘L (.snd ℝ ℝ X ∘L .fst ℝ (ℝ × X) X)).prod
      (((fderiv ℝ (fderiv ℝ F) k).flip (0, v)) ∘L (.inr ℝ ℝ X ∘L (.snd ℝ ℝ X ∘L .fst ℝ (ℝ × X) X)) +
        (S : X →L[ℝ] Y) ∘L .snd ℝ (ℝ × X) X)).prod (.fst ℝ ℝ X ∘L .fst ℝ (ℝ × X) X)
  have hJ₀ (h : (ℝ × X) × X) : J₀ h = ((S h.1.2, fderiv ℝ (fderiv ℝ F) k (0, h.1.2) (0, v) + S h.2),
    h.1.1) := rfl
  have hJ : Function.Bijective J₀ := by
    constructor
    · refine (injective_iff_map_eq_zero _).2 ?_
      rintro ⟨⟨t, x⟩, w⟩ h
      rw [hJ₀] at h
      have h1 : t = 0 := (Prod.ext_iff.1 h).2
      have h2 : S x = 0 := (Prod.ext_iff.1 (Prod.ext_iff.1 h).1).1
      have h3 : x = 0 := by simpa using h2
      have h4 : fderiv ℝ (fderiv ℝ F) k (0, x) (0, v) + S w = 0 :=
        (Prod.ext_iff.1 (Prod.ext_iff.1 h).1).2
      have h5 : ((0 : ℝ), (0 : X)) = 0 := rfl
      rw [h3, h5, map_zero, _root_.zero_apply, zero_add] at h4
      have h6 : w = 0 := by simpa using h4
      rw [h1, h3, h6]
      rfl
    · rintro ⟨⟨y₁, y₂⟩, t⟩
      refine ⟨((t, S.symm y₁), S.symm (y₂ - fderiv ℝ (fderiv ℝ F) k (0, S.symm y₁) (0, v))), ?_⟩
      rw [hJ₀]
      simp
  let R' : X →ₗ[ℝ] R.range := R.toLinearMap.rangeRestrict
  obtain ⟨N₀, hN₀, hμ⟩ := exists_measure_not_surjective_eq_zero μ hΦ.contDiffAt hsurj
    (ContinuousLinearEquiv.ofBijective J₀ (LinearMap.ker_eq_bot.2 hJ.1)
      (LinearMap.range_eq_top.2 hJ.2)) (by
      refine hasFiniteRange_of_ker (G := (ℝ × R.range) × (R.range × ℝ))
        (((LinearMap.id.prodMap R').comp (LinearMap.fst ℝ (ℝ × X) X)).prod
          ((R'.prod l.toLinearMap).comp (LinearMap.snd ℝ (ℝ × X) X))) ?_
      rintro ⟨⟨t, x⟩, w⟩ h
      have h1 : t = 0 := congrArg (fun q => q.1.1) h
      have h2 : R x = 0 := congrArg (fun q => (q.1.2 : Y)) h
      have h3 : R w = 0 := congrArg (fun q => (q.2.1 : Y)) h
      have h4 : l w = 0 := congrArg (fun q => q.2.2) h
      change fderiv ℝ Φ ((k, v), 0) (((t, x), w), 0) - J₀ ((t, x), w) = 0
      rw [hJ₀, hΦ', fderiv_foldMap hF, hSx, hSx, h1, h2, h3, h4, sub_eq_zero]
      refine Prod.ext (Prod.ext ?_ ?_) rfl
      · simp [dx_apply]
      · simp [add_comm])
  let m : ((ℝ × X) × X) × (C × A) → ((ℝ × X) × X) × (C × A) :=
    fun q => ((q.1.1, (l q.1.2)⁻¹ • q.1.2), q.2)
  have hl0 : l v ≠ 0 := by rw [hl]; exact one_ne_zero
  have hm : ContinuousAt m ((k, v), 0) := by
    have h1 : ContinuousAt (fun q : ((ℝ × X) × X) × (C × A) => (l q.1.2)⁻¹) ((k, v), 0) :=
      ContinuousAt.inv₀ (l.continuous.comp continuous_fst.snd).continuousAt hl0
    exact (continuous_fst.fst.continuousAt.prodMk
      (h1.smul continuous_fst.snd.continuousAt)).prodMk continuous_snd.continuousAt
  have hmk : m ((k, v), 0) = ((k, v), 0) := by simp [m, hl]
  have hne : ∀ᶠ q : ((ℝ × X) × X) × (C × A) in 𝓝 ((k, v), 0), l q.1.2 ≠ 0 :=
    (l.continuous.comp continuous_fst.snd).continuousAt.eventually_ne hl0
  obtain ⟨N, hN, hNo, hkN⟩ := _root_.mem_nhds_iff.1
    (inter_mem (hm.preimage_mem_nhds (hmk.symm ▸ hN₀)) hne)
  refine ⟨N, hNo, hkN, measure_mono_null ?_ hμ⟩
  rintro p ⟨z, w, hN', h0, hgen⟩
  obtain ⟨h1, h2⟩ : m ((z, w), p) ∈ N₀ ∧ l w ≠ 0 := hN hN'
  rw [foldMap_eq hF] at h0
  have h3 : pert F p z = 0 := (Prod.ext_iff.1 h0).1
  have h4 : dx (pert F p) z w = 0 := (Prod.ext_iff.1 h0).2
  refine ⟨(z, (l w)⁻¹ • w), h1, ?_, fun hs => hgen fun y₁ y₂ => ?_⟩
  · refine Prod.ext ?_ ?_
    · change foldMap F ((z, (l w)⁻¹ • w), p) = 0
      rw [foldMap_eq hF, h3, map_smul, h4, smul_zero]
      rfl
    · change l ((l w)⁻¹ • w) - 1 = 0
      rw [map_smul, smul_eq_mul, inv_mul_cancel₀ h2, sub_self]
  · obtain ⟨⟨a, u⟩, hu⟩ := hs ((y₁, (l w)⁻¹ • y₂), 0)
    have h5 : fderiv ℝ Φ ((z, (l w)⁻¹ • w), p) ((a, u), 0) = ((y₁, (l w)⁻¹ • y₂), 0) := hu
    rw [hΦ', fderiv_foldMap hF] at h5
    have h6 : fderiv ℝ F z a + ((0 : Y) + ((p.2 : X →L[ℝ] Y) a.2 + (0 : X →L[ℝ] Y) z.2)) = y₁ :=
      (Prod.ext_iff.1 (Prod.ext_iff.1 h5).1).1
    have h7 : (dx F z u + fderiv ℝ (fderiv ℝ F) z a (0, (l w)⁻¹ • w)) + ((p.2 : X →L[ℝ] Y) u +
        (0 : X →L[ℝ] Y) ((l w)⁻¹ • w)) = (l w)⁻¹ • y₂ :=
      (Prod.ext_iff.1 (Prod.ext_iff.1 h5).1).2
    refine ⟨a, l w • u, ?_, ?_⟩
    · rw [← h6, (hasFDerivAt_pert hF p z).fderiv]
      simp
    · have h8 : ((0 : ℝ), (l w)⁻¹ • w) = (l w)⁻¹ • ((0 : ℝ), w) := by simp
      rw [h8, map_smul, _root_.zero_apply, add_zero] at h7
      have h9 : l w • (l w)⁻¹ • y₂ = y₂ := smul_inv_smul₀ h2 y₂
      rw [← h9, ← h7, dx_pert hF, fderiv_fderiv_pert hF, map_smul, smul_add, smul_add,
        smul_inv_smul₀ h2, _root_.add_apply, smul_add]
      abel
end Perturbation

section Count

/-- A function with a nondegenerate critical point at `0` takes the values near the critical value
an even number of times. -/
theorem exists_even {f f' : ℝ → ℝ} {a : ℝ} (hf : ∀ᶠ s in 𝓝 0, HasDerivAt f (f' s) s)
    (h0 : f' 0 = 0) (ha : HasDerivAt f' a 0) (ha0 : a ≠ 0) :
    ∃ d₀ > 0, ∀ d ∈ Ioo 0 d₀, (∀ s ∈ Ioo (-d) d, s ≠ 0 → f' s ≠ 0 ∧ f s ≠ f 0) ∧
      ∀ᶠ t in 𝓝[≠] (f 0), {s ∈ Ioo (-d) d | f s = t}.Finite ∧
        Even {s ∈ Ioo (-d) d | f s = t}.ncard := by
  wlog hpos : 0 < a generalizing f f' a
  · obtain ⟨d₀, hd₀, h⟩ := this (f := fun s => - f s) (f' := fun s => - f' s) (a := -a)
      (hf.mono fun s hs => hs.neg) (by simp [h0]) ha.neg (neg_ne_zero.2 ha0)
      (neg_pos.2 (lt_of_le_of_ne (not_lt.1 hpos) ha0))
    refine ⟨d₀, hd₀, fun d hd => ⟨fun s hs hs0 => ?_, ?_⟩⟩
    · obtain ⟨h1, h2⟩ := (h d hd).1 s hs hs0
      exact ⟨neg_ne_zero.1 h1, fun h3 => h2 (by rw [h3])⟩
    · have h1 : Tendsto (fun t : ℝ => -t) (𝓝[≠] (f 0)) (𝓝[≠] (-f 0)) :=
        tendsto_nhdsWithin_iff.2 ⟨continuous_neg.continuousAt.mono_left nhdsWithin_le_nhds,
          eventually_mem_nhdsWithin.mono fun t ht h => ht (neg_injective h)⟩
      filter_upwards [h1.eventually (h d hd).2] with t ht
      simpa only [neg_inj] using ht
  have h1 : ∀ᶠ s in 𝓝[≠] (0 : ℝ), 0 < f' s * s := by
    filter_upwards [(hasDerivAt_iff_tendsto_slope.1 ha).eventually (lt_mem_nhds hpos),
      eventually_mem_nhdsWithin] with s hs hs0
    rw [slope_def_field, h0, sub_zero, sub_zero] at hs
    have h2 := mul_pos hs (mul_self_pos.2 hs0)
    rwa [← mul_assoc, div_mul_cancel₀ _ hs0] at h2
  obtain ⟨d₀, hd₀, h2⟩ := Metric.eventually_nhds_iff.1 (hf.and (eventually_nhdsWithin_iff.1 h1))
  refine ⟨d₀, hd₀, fun d hd => ?_⟩
  have h3 (s : ℝ) (hs : s ∈ Icc (-d) d) : HasDerivAt f (f' s) s ∧ (s ≠ 0 → 0 < f' s * s) :=
    h2 (by rw [Real.dist_0_eq_abs]; exact (abs_le.2 hs).trans_lt hd.2)
  have hcont : ContinuousOn f (Icc (-d) d) := fun s hs =>
    (h3 s hs).1.continuousAt.continuousWithinAt
  have hd0 : -d ≤ 0 := by linarith [hd.1]
  have hmono : StrictMonoOn f (Icc 0 d) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 d) (hcont.mono (Icc_subset_Icc_left hd0)) ?_
    intro s hs
    rw [interior_Icc] at hs
    obtain ⟨h4, h5⟩ := h3 s ⟨hd0.trans hs.1.le, hs.2.le⟩
    rw [h4.deriv]
    exact pos_of_mul_pos_left (h5 hs.1.ne') hs.1.le
  have hanti : StrictAntiOn f (Icc (-d) 0) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc (-d) 0)
      (hcont.mono (Icc_subset_Icc_right hd.1.le)) ?_
    intro s hs
    rw [interior_Icc] at hs
    obtain ⟨h4, h5⟩ := h3 s ⟨hs.1.le, hs.2.le.trans hd.1.le⟩
    rw [h4.deriv]
    exact neg_of_mul_pos_left (h5 hs.2.ne) hs.2.le
  have h0r : (0 : ℝ) ∈ Icc 0 d := ⟨le_rfl, hd.1.le⟩
  have h0l : (0 : ℝ) ∈ Icc (-d) 0 := ⟨hd0, le_rfl⟩
  have hgt (s : ℝ) (hs : s ∈ Icc (-d) d) (hs0 : s ≠ 0) : f 0 < f s := by
    rcases lt_or_gt_of_ne hs0 with h | h
    · exact hanti ⟨hs.1, h.le⟩ h0l h
    · exact hmono h0r ⟨h.le, hs.2⟩ h
  refine ⟨fun s hs hs0 => ⟨fun h => ?_, (hgt s ⟨hs.1.le, hs.2.le⟩ hs0).ne'⟩, ?_⟩
  · have := (h3 s ⟨hs.1.le, hs.2.le⟩).2 hs0
    rw [h, zero_mul] at this
    exact this.false
  have hfd := hgt d ⟨hd0.trans hd.1.le, le_rfl⟩ hd.1.ne'
  have hfd' := hgt (-d) ⟨le_rfl, hd0.trans hd.1.le⟩ (neg_ne_zero.2 hd.1.ne')
  filter_upwards [eventually_mem_nhdsWithin, nhdsWithin_le_nhds (gt_mem_nhds hfd),
    nhdsWithin_le_nhds (gt_mem_nhds hfd')] with t ht htd htd'
  rcases lt_or_gt_of_ne ht with h | h
  · have : {s ∈ Ioo (-d) d | f s = t} = ∅ := by
      refine eq_empty_of_forall_notMem fun s hs => ?_
      rcases eq_or_ne s 0 with rfl | hs0
      · exact h.ne' hs.2
      · exact (h.trans (hgt s ⟨hs.1.1.le, hs.1.2.le⟩ hs0)).ne' hs.2
    rw [this]
    simp
  · obtain ⟨r, hr, hrt⟩ := intermediate_value_Icc hd.1.le
      (hcont.mono (Icc_subset_Icc_left hd0)) ⟨h.le, htd.le⟩
    obtain ⟨l, hl, hlt⟩ := intermediate_value_Icc' hd0
      (hcont.mono (Icc_subset_Icc_right hd.1.le)) ⟨h.le, htd'.le⟩
    have hr0 : 0 < r := lt_of_le_of_ne hr.1 fun h5 => h.ne (by rw [← hrt, ← h5])
    have hrd : r < d := lt_of_le_of_ne hr.2 fun h5 => htd.ne (by rw [← hrt, h5])
    have hl0 : l < 0 := lt_of_le_of_ne hl.2 fun h5 => h.ne (by rw [← hlt, h5])
    have hld : -d < l := lt_of_le_of_ne hl.1 fun h5 => htd'.ne (by rw [← hlt, ← h5])
    have : {s ∈ Ioo (-d) d | f s = t} = {l, r} := by
      ext s
      constructor
      · rintro ⟨hs, hst⟩
        rcases le_total s 0 with h5 | h5
        · exact Or.inl (hanti.injOn ⟨hs.1.le, h5⟩ hl (hst.trans hlt.symm))
        · exact Or.inr (hmono.injOn ⟨h5, hs.2.le⟩ hr (hst.trans hrt.symm))
      · rintro (rfl | rfl)
        · exact ⟨⟨hld, hl0.trans hd.1⟩, hlt⟩
        · exact ⟨⟨(neg_lt_zero.2 hd.1).trans hr0, hrd⟩, hrt⟩
    rw [this]
    exact ⟨toFinite _, by rw [ncard_pair (hl0.trans hr0).ne]; exact even_two⟩

open Classical in
/-- Near the zero `z` of `G`, the number of zeros of `G (t, ·)` for `t ≠ z.1` is odd if `z` is a
nondegenerate zero of `G (z.1, ·)`, and even if it is not. -/
def LocalCount (G : ℝ × X → Y) (z : ℝ × X) : Prop :=
  ∀ B₀ ∈ 𝓝 z.2, ∃ B ∈ 𝓝 z.2, B ⊆ B₀ ∧ (∀ x ∈ B, G (z.1, x) = 0 → x = z.2) ∧
    ∀ᶠ t in 𝓝[≠] z.1, {x ∈ B | G (t, x) = 0}.Finite ∧
      (∀ x ∈ B, G (t, x) = 0 → (dx G (t, x)).IsInvertible) ∧
      ({x ∈ B | G (t, x) = 0}.ncard : ZMod 2) = if (dx G z).IsInvertible then 1 else 0

/-- A zero with invertible partial derivative continues to exactly one zero. -/
theorem localCount_of_isInvertible {G : ℝ × X → Y} (hG : ContDiff ℝ 2 G) {z : ℝ × X}
    (hz : G z = 0) (hi : (dx G z).IsInvertible) : LocalCount G z := by
  intro B₀ hB₀
  have h0 : HasStrictFDerivAt G (fderiv ℝ G z) z := hG.hasStrictFDerivAt two_ne_zero
  have h1 := h0.eventually_apply_eq_iff_implicitFunctionOfProdDomain hi
  have h2 := h0.tendsto_implicitFunctionOfProdDomain hi
  set g := h0.implicitFunctionOfProdDomain hi
  have h3 : ∀ᶠ w in 𝓝 z, (dx G w).IsInvertible :=
    (continuous_dx hG).continuousAt.eventually hi.eventually_nhds
  obtain ⟨J, hJ, B', hB', hJB⟩ := mem_nhds_prod_iff.1 (h1.and h3)
  have h4 (t : ℝ) (ht : t ∈ J) (x : X) (hx : x ∈ B') :
      (G (t, x) = 0 ↔ g t = x) ∧ (dx G (t, x)).IsInvertible := by
    have h5 : (G (t, x) = G z ↔ g t = x) ∧ (dx G (t, x)).IsInvertible := hJB (mk_mem_prod ht hx)
    rwa [hz] at h5
  have h6 : g z.1 = z.2 :=
    (h4 z.1 (mem_of_mem_nhds hJ) z.2 (mem_of_mem_nhds hB')).1.1 hz
  refine ⟨B' ∩ B₀, inter_mem hB' hB₀, inter_subset_right, fun x hx h => ?_, ?_⟩
  · rw [← h6, (h4 z.1 (mem_of_mem_nhds hJ) x hx.1).1.1 h]
  · filter_upwards [nhdsWithin_le_nhds hJ, nhdsWithin_le_nhds (h2 (inter_mem hB' hB₀))]
      with t ht hgt
    have h7 : {x ∈ B' ∩ B₀ | G (t, x) = 0} = {g t} := by
      ext x
      constructor
      · rintro ⟨hx, h⟩
        exact ((h4 t ht x hx.1).1.1 h).symm
      · rintro rfl
        exact ⟨hgt, (h4 t ht _ hgt.1).1.2 rfl⟩
    rw [h7, ncard_singleton, ite_eq_left hi]
    exact ⟨finite_singleton _, fun x hx _ => (h4 t ht x hx.1).2, Nat.cast_one⟩

/-- A generic zero with a kernel vector `v` is a fold: near it there are two zeros or none. -/
theorem localCount_of_fold {G : ℝ × X → Y} (hG : ContDiff ℝ 2 G) {z : ℝ × X}
    (hz : G z = 0) (h0 : IsIndexZero (dx G z)) {v : X} (hv : v ≠ 0) (hGv : dx G z v = 0)
    (hgen : IsGeneric G z v) : LocalCount G z := by
  have hns : ¬ Function.Surjective (dx G z) := fun hs =>
    hv ((injective_iff_map_eq_zero _).1 (injective_of_surjective h0.1 h0.2 hs) v hGv)
  have hni : ¬ (dx G z).IsInvertible := fun hi => hns hi.surjective
  have hker {u : X} (hu : dx G z u = 0) : ∃ c : ℝ, u = c • v := by
    refine exists_eq_smul h0.1 h0.2 (g := fderiv ℝ G z (1, 0)) (fun y => ?_) hv hGv hu
    obtain ⟨a, -, ha, -⟩ := hgen y 0
    exact ⟨a.1, a.2, by rw [← ha]; exact fderiv_apply_eq G z a⟩
  have ht (x : X) : fderiv ℝ G z (1, 0) ≠ dx G z x := by
    refine fun h => hns fun y => ?_
    obtain ⟨a, -, ha, -⟩ := hgen y 0
    exact ⟨a.1 • x + a.2, by rw [map_add, map_smul, ← h, ← ha]; exact (fderiv_apply_eq G z a).symm⟩
  have hker' {a : ℝ × X} (ha : fderiv ℝ G z a = 0) : ∃ c : ℝ, a = c • ((0 : ℝ), v) := by
    rw [fderiv_apply_eq] at ha
    have h1 : a.1 = 0 := by
      by_contra h1
      refine ht (-(a.1⁻¹ • a.2)) ?_
      rw [map_neg, map_smul, eq_neg_iff_add_eq_zero, ← smul_right_inj h1, smul_add, smul_zero,
        smul_inv_smul₀ h1, ha]
    rw [h1, zero_smul, zero_add] at ha
    obtain ⟨c, hc⟩ := hker ha
    exact ⟨c, Prod.ext (by simp [h1]) (by simp [hc])⟩
  have hB (x : X) : fderiv ℝ (fderiv ℝ G) z (0, v) (0, v) ≠ dx G z x := by
    refine fun h => hns fun y => ?_
    obtain ⟨a, w, ha, hw⟩ := hgen 0 y
    obtain ⟨c, rfl⟩ := hker' ha
    refine ⟨c • x + w, ?_⟩
    rw [map_add, map_smul, ← h, ← hw, map_smul, _root_.smul_apply]
  obtain ⟨l, hl⟩ := SeparatingDual.exists_eq_one (R := ℝ) hv
  -- the zeros of `G` form a curve, with parameter `l (x - z.2)`
  let Θ : ℝ × X → Y × ℝ := fun w => (G w, l (w.2 - z.2))
  have hΘ : ContDiff ℝ 2 Θ := hG.prodMk (l.contDiff.comp (contDiff_snd.sub contDiff_const))
  have hΘ' (w h : ℝ × X) : fderiv ℝ Θ w h = (fderiv ℝ G w h, l h.2) := by
    have h1 := (hG.differentiable two_ne_zero w).hasFDerivAt
    have h2 := l.hasFDerivAt.comp w ((hasFDerivAt_snd (𝕜 := ℝ) (p := w)).sub_const z.2)
    have h3 : fderiv ℝ Θ w = _ := (h1.prodMk h2).fderiv
    rw [h3]
    rfl
  have hbij : Function.Bijective (fderiv ℝ Θ z) := by
    constructor
    · refine (injective_iff_map_eq_zero _).2 fun h hh => ?_
      rw [hΘ'] at hh
      obtain ⟨c, rfl⟩ := hker' (Prod.ext_iff.1 hh).1
      have h2 : l (c • v) = 0 := (Prod.ext_iff.1 hh).2
      rw [map_smul, hl, smul_eq_mul, mul_one] at h2
      rw [h2, zero_smul]
    · rintro ⟨y, r⟩
      obtain ⟨a, -, ha, -⟩ := hgen y 0
      refine ⟨a + (r - l a.2) • ((0 : ℝ), v), ?_⟩
      have h1 : fderiv ℝ G z ((0 : ℝ), v) = 0 := hGv
      rw [hΘ', map_add, map_smul, h1, smul_zero, add_zero, ha]
      simp [hl]
  let M : (ℝ × X) ≃L[ℝ] (Y × ℝ) := ContinuousLinearEquiv.ofBijective _
    (LinearMap.ker_eq_bot.2 hbij.1) (LinearMap.range_eq_top.2 hbij.2)
  have hM : HasFDerivAt Θ (M : ℝ × X →L[ℝ] Y × ℝ) z :=
    (hΘ.differentiable two_ne_zero z).hasFDerivAt
  let e := hΘ.contDiffAt.toOpenPartialHomeomorph Θ hM two_ne_zero
  have hzs : z ∈ e.source := hΘ.contDiffAt.mem_toOpenPartialHomeomorph_source hM two_ne_zero
  have hez : e z = (0, 0) := by
    change (G z, l (z.2 - z.2)) = (0, 0)
    rw [hz, sub_self, map_zero]
  let g : ℝ → ℝ × X := fun s => e.symm (0, s)
  have hg0 : g 0 = z := by
    change e.symm (0, 0) = z
    rw [← hez, e.left_inv hzs]
  have hgC : ContDiffAt ℝ 2 g 0 := by
    have h1 : ContDiffAt ℝ 2 e.symm (0, 0) := by
      rw [← hez]
      exact hΘ.contDiffAt.to_localInverse hM two_ne_zero
    exact h1.comp (0 : ℝ) (contDiff_const.prodMk contDiff_id).contDiffAt
  have hgd : ∀ᶠ s in 𝓝 (0 : ℝ), HasDerivAt g (deriv g s) s := by
    filter_upwards [hgC.eventually (by simp)] with s hs
    exact (hs.differentiableAt two_ne_zero).hasDerivAt
  have hgt : ∀ᶠ s in 𝓝 (0 : ℝ), ((0 : Y), s) ∈ e.target := by
    have h1 : ((0 : Y), (0 : ℝ)) ∈ e.target := hez ▸ e.map_source hzs
    exact (Continuous.prodMk continuous_const continuous_id).continuousAt.eventually
      (e.open_target.mem_nhds h1)
  have hgG (s : ℝ) (hs : ((0 : Y), s) ∈ e.target) : G (g s) = 0 ∧ l ((g s).2 - z.2) = s :=
    Prod.ext_iff.1 (e.right_inv hs : Θ (g s) = (0, s))
  have hgD : ∀ᶠ s in 𝓝 (0 : ℝ), fderiv ℝ G (g s) (deriv g s) = 0 ∧ l (deriv g s).2 = 1 := by
    filter_upwards [hgd, hgt.eventually_nhds] with s hs hs'
    have h1 := (hΘ.differentiable two_ne_zero (g s)).hasFDerivAt.comp_hasDerivAt s hs
    have h2 : Θ ∘ g =ᶠ[𝓝 s] fun s => ((0 : Y), s) := by
      filter_upwards [hs'] with r hr using e.right_inv hr
    have h3 := h1.unique
      (((hasDerivAt_const s (0 : Y)).prodMk (hasDerivAt_id s)).congr_of_eventuallyEq h2)
    rw [hΘ'] at h3
    exact Prod.ext_iff.1 h3
  have hg1 : deriv g 0 = (0, v) := by
    obtain ⟨h1, h2⟩ := hgD.self_of_nhds
    rw [hg0] at h1
    obtain ⟨c, hc⟩ := hker' h1
    rw [hc, Prod.smul_snd, map_smul, hl, smul_eq_mul, mul_one] at h2
    rw [hc, h2, one_smul]
  have hg2 : HasDerivAt (deriv g) (deriv (deriv g) 0) 0 := by
    have h1 : ContDiffAt ℝ 1 (deriv g) 0 := hgC.derivWithin le_rfl
    exact (h1.differentiableAt one_ne_zero).hasDerivAt
  have hg3 : (deriv (deriv g) 0).1 ≠ 0 := by
    intro h1
    have h2 : HasDerivAt (fun s => fderiv ℝ G (g s) (deriv g s))
        (fderiv ℝ (fderiv ℝ G) z (0, v) (0, v) + fderiv ℝ G z (deriv (deriv g) 0)) 0 := by
      have h3 : HasFDerivAt (fderiv ℝ G) (fderiv ℝ (fderiv ℝ G) (g 0)) (g 0) :=
        ((hG.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero _).hasFDerivAt
      have h4 := (h3.comp_hasDerivAt (0 : ℝ) hgd.self_of_nhds).clm_apply hg2
      rw [Function.comp_apply, hg0, hg1] at h4
      exact h4
    have h5 := h2.unique ((hasDerivAt_const (0 : ℝ) (0 : Y)).congr_of_eventuallyEq
      (hgD.mono fun s hs => hs.1))
    rw [fderiv_apply_eq G z (deriv (deriv g) 0), h1, zero_smul, zero_add] at h5
    exact hB (-(deriv (deriv g) 0).2) (by rw [map_neg]; exact eq_neg_of_add_eq_zero_left h5)
  obtain ⟨d₀, hd₀, hd⟩ := exists_even (f := fun s => (g s).1) (f' := fun s => (deriv g s).1)
    (hgd.mono fun s hs => hs.fst) (by rw [hg1]) hg2.fst hg3
  have hf0 : (g 0).1 = z.1 := by rw [hg0]
  -- choice of the neighbourhood
  intro B₀ hB₀
  obtain ⟨J, hJ, B₁, hB₁, hJB⟩ := mem_nhds_prod_iff.1 (e.open_source.mem_nhds hzs)
  have hinj : ∀ᶠ w in 𝓝 z, (fderiv ℝ Θ w).IsInvertible ∧ IsIndexZero (dx G w) :=
    ((hΘ.continuous_fderiv two_ne_zero).continuousAt.eventually
      (ContinuousLinearMap.IsInvertible.eventually_nhds ⟨M, rfl⟩)).and
      ((continuous_dx hG).continuousAt.eventually (isOpen_isIndexZero.mem_nhds h0))
  have hgcont : Tendsto g (𝓝 0) (𝓝 z) := by
    have := hgC.continuousAt.tendsto
    rwa [hg0] at this
  have hJBn : ∀ᶠ w in 𝓝 z, w ∈ J ×ˢ (B₁ ∩ B₀) := prod_mem_nhds hJ (inter_mem hB₁ hB₀)
  have hall := (hgt.and hgD).and (hgcont.eventually (hJBn.and hinj))
  obtain ⟨d₁, hd₁, h1⟩ := Metric.eventually_nhds_iff.1 hall
  obtain ⟨d, hd2, hd3⟩ := exists_between (lt_min hd₀ hd₁)
  obtain ⟨hcrit, heven⟩ := hd d ⟨hd2, hd3.trans_le (min_le_left _ _)⟩
  have h2 (s : ℝ) (hs : s ∈ Ioo (-d) d) := h1 (y := s) (by
    rw [Real.dist_0_eq_abs]
    exact (abs_lt.2 hs).trans (hd3.trans_le (min_le_right _ _)))
  let B : Set X := (B₁ ∩ B₀) ∩ {x | l (x - z.2) ∈ Ioo (-d) d}
  have hBn : B ∈ 𝓝 z.2 := by
    refine inter_mem (inter_mem hB₁ hB₀) ?_
    have h3 : ContinuousAt (fun x => l (x - z.2)) z.2 := by fun_prop
    exact h3.preimage_mem_nhds (Ioo_mem_nhds (by simpa using hd2) (by simpa using hd2))
  have h3 (t : ℝ) (ht : t ∈ J) (x : X) (hx : x ∈ B) (h : G (t, x) = 0) :
      g (l (x - z.2)) = (t, x) := by
    have h4 : e (t, x) = (0, l (x - z.2)) := Prod.ext h rfl
    change e.symm (0, l (x - z.2)) = (t, x)
    rw [← h4]
    exact e.left_inv (hJB (mk_mem_prod ht hx.1.1))
  have h4 (t : ℝ) (ht : t ∈ J) : {x ∈ B | G (t, x) = 0} =
      (fun s => (g s).2) '' {s ∈ Ioo (-d) d | (g s).1 = t} := by
    ext x
    constructor
    · rintro ⟨hx, h⟩
      have h5 := h3 t ht x hx h
      exact ⟨_, ⟨hx.2, by rw [h5]⟩, by simp only [h5]⟩
    · rintro ⟨s, ⟨hs, rfl⟩, rfl⟩
      obtain ⟨⟨h5, -⟩, h6, -⟩ := h2 s hs
      obtain ⟨h7, h8⟩ := hgG s h5
      exact ⟨⟨h6.2, by rw [mem_ofPred_eq, h8]; exact hs⟩, h7⟩
  refine ⟨B, hBn, inter_subset_left.trans inter_subset_right, fun x hx h => ?_, ?_⟩
  · have h5 := h3 z.1 (mem_of_mem_nhds hJ) x hx h
    have h6 : l (x - z.2) = 0 := by
      by_contra h6
      refine (hcrit _ hx.2 h6).2 ?_
      rw [h5, hg0]
    rw [h6, hg0] at h5
    exact (Prod.ext_iff.1 h5).2.symm
  · rw [hf0] at heven
    filter_upwards [heven, nhdsWithin_le_nhds hJ, eventually_mem_nhdsWithin]
      with t ⟨hfin, hev⟩ ht htz
    have hinjOn : InjOn (fun s => (g s).2) {s ∈ Ioo (-d) d | (g s).1 = t} := by
      intro s hs r hr hsr
      rw [← (hgG s (h2 s hs.1).1.1).2, ← (hgG r (h2 r hr.1).1.1).2]
      exact congrArg (fun x => l (x - z.2)) hsr
    refine ⟨?_, fun x hx h => ?_, ?_⟩
    · rw [h4 t ht]
      exact hfin.image _
    · have h5 := h3 t ht x hx h
      set s := l (x - z.2)
      have hs0 : s ≠ 0 := by
        rintro h6
        rw [h6, hg0] at h5
        exact htz (by rw [h5]; rfl)
      obtain ⟨⟨-, h6, h7⟩, -, h8, h9⟩ := h2 s hx.2
      have h10 := (hcrit s hx.2 hs0).1
      rw [← h5]
      refine isInvertible_of_injective h9.1 h9.2 ((injective_iff_map_eq_zero _).2 fun u hu => ?_)
      have h11 : ((0 : ℝ), u) - l u • deriv g s = 0 := by
        refine (injective_iff_map_eq_zero _).1 h8.injective _ ?_
        have h12 : fderiv ℝ G (g s) (0, u) = 0 := hu
        rw [hΘ', map_sub, map_smul, h6, h12, smul_zero, sub_zero]
        simp [h7]
      have h13 : l u = 0 := by
        have h14 := congrArg Prod.fst h11
        simpa [h10] using h14
      rw [h13, zero_smul, sub_zero] at h11
      exact (Prod.ext_iff.1 h11).2
    · rw [h4 t ht, hinjOn.ncard_image, ite_eq_right hni]
      exact (ZMod.natCast_eq_zero_iff_even).2 hev

open Classical in
/-- The parity of the number of regular points over `t` does not depend on `t`. -/
theorem parity_eq {T : Type*} [TopologicalSpace T] [T2Space T] {Z reg : Set (ℝ × T)}
    (hZ : IsCompact Z) {I : Set ℝ} (hI : IsPreconnected I)
    (hloc : ∀ z ∈ Z, ∀ B₀ ∈ 𝓝 z.2, ∃ B ∈ 𝓝 z.2, B ⊆ B₀ ∧ (∀ x ∈ B, (z.1, x) ∈ Z → x = z.2) ∧
      ∀ᶠ t in 𝓝[I \ {z.1}] z.1, {x ∈ B | (t, x) ∈ Z}.Finite ∧
        (∀ x ∈ B, (t, x) ∈ Z → (t, x) ∈ reg) ∧
        ({x ∈ B | (t, x) ∈ Z}.ncard : ZMod 2) = if z ∈ reg then 1 else 0) {s t : ℝ} (hs : s ∈ I)
    (ht : t ∈ I) : ({x | (s, x) ∈ Z ∧ (s, x) ∈ reg}.ncard : ZMod 2) =
      ({x | (t, x) ∈ Z ∧ (t, x) ∈ reg}.ncard : ZMod 2) := by
  let _ : TopologicalSpace (ZMod 2) := ⊥
  have : DiscreteTopology (ZMod 2) := ⟨rfl⟩
  refine hI.constant (f := fun t => ({x | (t, x) ∈ Z ∧ (t, x) ∈ reg}.ncard : ZMod 2)) ?_ hs ht
  intro t _
  refine tendsto_nhds_of_eventually_eq ?_
  suffices h : ∀ᶠ r in 𝓝[I \ {t}] t, ({x | (r, x) ∈ Z ∧ (r, x) ∈ reg}.ncard : ZMod 2) =
      ({x | (t, x) ∈ Z ∧ (t, x) ∈ reg}.ncard : ZMod 2) by
    rw [eventually_nhdsWithin_iff] at h ⊢
    filter_upwards [h] with r hr hrI
    rcases eq_or_ne r t with rfl | hne
    · rfl
    · exact hr ⟨hrI, hne⟩
  -- the fibre over `t` is finite
  let Zt : Set T := {x | (t, x) ∈ Z}
  have hZt : Zt.Finite := by
    have h1 : IsCompact Zt := by
      have h2 : Zt = Prod.snd '' (Z ∩ Prod.fst ⁻¹' {t}) := by
        ext x
        constructor
        · exact fun hx => ⟨(t, x), ⟨hx, rfl⟩, rfl⟩
        · rintro ⟨⟨r, y⟩, ⟨hy, hr⟩, rfl⟩
          obtain rfl : r = t := hr
          exact hy
      rw [h2]
      exact (hZ.inter_right (isClosed_singleton.preimage continuous_fst)).image continuous_snd
    have h2 (x : T) (hx : x ∈ Zt) : ∃ B ∈ 𝓝 x, ∀ y ∈ B, (t, y) ∈ Z → y = x := by
      obtain ⟨B, hB, -, h3, -⟩ := hloc (t, x) hx univ univ_mem
      exact ⟨B, hB, h3⟩
    choose! B hB hBx using h2
    obtain ⟨S, hSZ, hS⟩ := h1.elim_nhds_subcover B hB
    refine S.finite_toSet.subset fun y hy => ?_
    obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.1 (hS hy)
    rwa [hBx x (hSZ x hx) y hyx hy]
  obtain ⟨U, hU, hUd⟩ := hZt.t2_separation
  have h1 (x : T) (hx : x ∈ Zt) := hloc (t, x) hx (U x) ((hU x).2.mem_nhds (hU x).1)
  choose! B hB hBU hBx hBt using h1
  have h2 : ∀ᶠ r in 𝓝 t, ∀ x, (r, x) ∈ Z → ∃ y ∈ Zt, x ∈ B y := by
    have h3 : IsCompact (Prod.swap '' Z) := hZ.image continuous_swap
    have h4 : IsOpen ((⋃ y ∈ Zt, interior (B y)) ×ˢ (univ : Set ℝ)) :=
      (isOpen_biUnion fun _ _ => isOpen_interior).prod isOpen_univ
    filter_upwards [eventually_of_compact h3 h4 (p₀ := t) (by
      rintro x ⟨⟨r, y⟩, hy, h5⟩
      obtain ⟨rfl, rfl⟩ : y = x ∧ r = t := Prod.ext_iff.1 h5
      exact ⟨mem_iUnion₂.2 ⟨y, hy, mem_interior_iff_mem_nhds.2 (hB y hy)⟩, trivial⟩)] with r hr x hx
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (hr x ⟨(r, x), hx, rfl⟩).1
    exact ⟨y, hy, interior_subset hxy⟩
  filter_upwards [nhdsWithin_le_nhds h2, (eventually_all_finite hZt).2 hBt] with r hr hr'
  have h3 : {x | (r, x) ∈ Z ∧ (r, x) ∈ reg} = ⋃ y ∈ Zt, {x ∈ B y | (r, x) ∈ Z} := by
    ext x
    constructor
    · rintro ⟨hx, -⟩
      obtain ⟨y, hy, hxy⟩ := hr x hx
      exact mem_iUnion₂.2 ⟨y, hy, hxy, hx⟩
    · intro hx
      obtain ⟨y, hy, hxy, hx⟩ := mem_iUnion₂.1 hx
      exact ⟨hx, (hr' y hy).2.1 x hxy hx⟩
  have h4 : {x | (t, x) ∈ Z ∧ (t, x) ∈ reg} = (hZt.toFinset.filter fun x => (t, x) ∈ reg) := by
    ext x
    simp [Zt]
  rw [h3, hZt.ncard_biUnion (fun y hy => (hr' y hy).1), h4, ncard_coe_finset,
    finsum_mem_eq_finite_toFinset_sum _ hZt, Nat.cast_sum, Finset.card_filter, Nat.cast_sum]
  · refine Finset.sum_congr rfl fun y hy => ?_
    rw [(hr' y (hZt.mem_toFinset.1 hy)).2.2]
    split_ifs <;> simp
  · intro x hx y hy hxy
    exact (hUd hx hy hxy).mono ((sep_subset _ _).trans (hBU x hx))
      ((sep_subset _ _).trans (hBU y hy))
end Count

section Main
variable {F : ℝ × X → Y}

/-- For small `p` the perturbation has exactly one zero over `t = 0` near `x₀`. -/
theorem exists_unique_near {C : Submodule ℝ Y} {A : Submodule ℝ (X →L[ℝ] Y)}
    [FiniteDimensional ℝ C] [FiniteDimensional ℝ A] (hF : ContDiff ℝ 2 F) {x₀ : X}
    (h0 : F (0, x₀) = 0) (hinv : (dx F (0, x₀)).IsInvertible) :
    ∃ g : C × A → X, Tendsto g (𝓝 0) (𝓝 x₀) ∧ ∃ B ∈ 𝓝 x₀, ∀ᶠ p in 𝓝 0, ∀ x ∈ B,
      (pert F p (0, x) = 0 ↔ x = g p) ∧ (dx (pert F p) (0, x)).IsInvertible := by
  have := FiniteDimensional.completeSpace ℝ C
  have := FiniteDimensional.completeSpace ℝ A
  let H : (C × A) × X → Y := fun q => pert F q.1 (0, q.2)
  have h1 : ContDiff ℝ 1 (fun q : (C × A) × X => (q.1.1 : Y)) :=
    C.subtypeL.contDiff.comp contDiff_fst.fst
  have h2 : ContDiff ℝ 1 (fun q : (C × A) × X => (q.1.2 : X →L[ℝ] Y)) :=
    A.subtypeL.contDiff.comp contDiff_fst.snd
  have hH : ContDiff ℝ 1 H := ((hF.of_le one_le_two).comp (contDiff_const.prodMk contDiff_snd)).add
    (h1.add (h2.clm_apply contDiff_snd))
  have h3 : HasStrictFDerivAt H (fderiv ℝ H (0, x₀)) (0, x₀) := hH.hasStrictFDerivAt one_ne_zero
  have h4 : fderiv ℝ H (0, x₀) ∘L .inr ℝ (C × A) X = dx F (0, x₀) := by
    have h5 : HasFDerivAt (fun x => H (0, x)) (fderiv ℝ H (0, x₀) ∘L .inr ℝ (C × A) X) x₀ :=
      h3.hasFDerivAt.comp x₀ (hasFDerivAt_prodMk_right (0 : C × A) x₀)
    have h6 : HasFDerivAt (fun x => F (0, x)) (dx F (0, x₀)) x₀ :=
      (hF.differentiable two_ne_zero (0, x₀)).hasFDerivAt.comp x₀ (hasFDerivAt_prodMk_right 0 x₀)
    have h7 : (fun x => H (0, x)) = fun x => F (0, x) := by
      funext x
      simp [H, pert]
    rw [h7] at h5
    exact h5.unique h6
  have hi : (fderiv ℝ H (0, x₀) ∘L .inr ℝ (C × A) X).IsInvertible := h4 ▸ hinv
  have hH0 : H (0, x₀) = 0 := by simp [H, pert, h0]
  have h5 := h3.eventually_apply_eq_iff_implicitFunctionOfProdDomain hi
  have h6 : ∀ᶠ q : (C × A) × X in 𝓝 (0, x₀), (dx (pert F q.1) (0, q.2)).IsInvertible := by
    have h7 : Continuous fun q : (C × A) × X => dx (pert F q.1) (0, q.2) := by
      simp only [dx_pert hF]
      exact ((continuous_dx hF).comp (continuous_const.prodMk continuous_snd)).add h2.continuous
    refine h7.continuousAt.eventually (ContinuousLinearMap.IsInvertible.eventually_nhds ?_)
    change (dx (pert F 0) (0, x₀)).IsInvertible
    rw [dx_pert hF]
    simpa using hinv
  obtain ⟨V, hV, B, hB, hVB⟩ := mem_nhds_prod_iff.1 (h5.and h6)
  refine ⟨_, h3.tendsto_implicitFunctionOfProdDomain hi, B, hB, ?_⟩
  filter_upwards [hV] with p hp x hx
  obtain ⟨h7, h8⟩ := hVB (mk_mem_prod hp hx)
  rw [hH0] at h7
  exact ⟨h7.trans eq_comm, h8⟩

/-- The zeros of all perturbations of size at most `r` in the `r`-neighbourhood of `K` over
`[0, 1]`, together with the kernel vectors of length at most `r`. -/
def zeroSet (F : ℝ × X → Y) (K : Set (ℝ × X)) (r : ℝ) (C : Submodule ℝ Y)
    (A : Submodule ℝ (X →L[ℝ] Y)) : Set (((ℝ × X) × X) × (C × A)) :=
  {q | (q.1.1 ∈ cthickening r K ∧ q.1.1.1 ∈ Icc (0 : ℝ) 1 ∧ ‖q.1.2‖ ≤ r ∧ ‖q.2‖ ≤ r) ∧
    foldMap F q = 0}

/-- The set of these zeros is compact for small `r`. -/
theorem exists_isCompact_zeroSet {C : Submodule ℝ Y} {A : Submodule ℝ (X →L[ℝ] Y)}
    [FiniteDimensional ℝ C] [FiniteDimensional ℝ A] (hF : ContDiff ℝ 2 F) {K O : Set (ℝ × X)}
    (hK : IsCompact K) (hO : IsOpen O) (hKO : K ⊆ O) (hfred : ∀ q ∈ K, IsIndexZero (dx F q)) :
    ∃ r > 0, IsCompact (zeroSet F K r C A) ∧ cthickening r K ⊆ O := by
  have hK₀ : IsCompact ((fun k => (((k, 0), 0) : ((ℝ × X) × X) × (C × A))) '' K) :=
    hK.image (by fun_prop)
  obtain ⟨ρ₀, hρ₀, hcpt⟩ := exists_isCompact_near hK₀ (S := foldMap F ⁻¹' {0}) (by
    rintro _ ⟨k, hk, rfl⟩
    exact exists_isCompact_foldMap hF (hfred k hk))
  obtain ⟨ρ₁, hρ₁, hρO⟩ := hK.exists_cthickening_subset_open hO hKO
  obtain ⟨ρ, hρ, hρ01⟩ := exists_between (lt_min hρ₀ hρ₁)
  refine ⟨ρ, hρ, hcpt {q | q.1.1 ∈ cthickening ρ K ∧ q.1.1.1 ∈ Icc (0 : ℝ) 1 ∧ ‖q.1.2‖ ≤ ρ ∧
    ‖q.2‖ ≤ ρ} ?_ ?_, (cthickening_mono (hρ01.trans_le (min_le_right _ _)).le K).trans hρO⟩
  · have h1 : IsClosed {q : ((ℝ × X) × X) × (C × A) | q.1.1 ∈ cthickening ρ K} :=
      isClosed_cthickening.preimage continuous_fst.fst
    have h2 : IsClosed {q : ((ℝ × X) × X) × (C × A) | q.1.1.1 ∈ Icc (0 : ℝ) 1} :=
      isClosed_Icc.preimage continuous_fst.fst.fst
    exact h1.and (h2.and ((isClosed_le continuous_fst.snd.norm continuous_const).and
      (isClosed_le continuous_snd.norm continuous_const)))
  · rintro ⟨⟨z, v⟩, p⟩ ⟨hz, -, hv, hp⟩
    have hz' : z ∈ cthickening ρ K := hz
    rw [hK.cthickening_eq_biUnion_closedBall hρ.le] at hz'
    obtain ⟨k, hk, hzk⟩ := mem_iUnion₂.1 hz'
    refine mem_cthickening_of_dist_le _ ((k, 0), 0) _ _ ⟨k, hk, rfl⟩ ?_
    refine le_trans ?_ (hρ01.trans_le (min_le_left _ _)).le
    exact max_le (max_le hzk (by simpa using hv)) (by simpa using hp)

omit [CompleteSpace X] [CompleteSpace Y] in
theorem mem_zeroSet (hF : ContDiff ℝ 2 F) {K : Set (ℝ × X)} {r : ℝ} {C : Submodule ℝ Y}
    {A : Submodule ℝ (X →L[ℝ] Y)} (z : ℝ × X) (v : X) (p : C × A) :
    ((z, v), p) ∈ zeroSet F K r C A ↔
      (z ∈ cthickening r K ∧ z.1 ∈ Icc (0 : ℝ) 1 ∧ ‖v‖ ≤ r ∧ ‖p‖ ≤ r) ∧ pert F p z = 0 ∧
        dx (pert F p) z v = 0 := by
  rw [← Prod.mk_eq_zero, ← foldMap_eq hF]
  rfl

/-- Almost all small perturbations are generic at all their zeros near `K`. -/
theorem exists_null_generic {C : Submodule ℝ Y} {A : Submodule ℝ (X →L[ℝ] Y)}
    [FiniteDimensional ℝ C] [FiniteDimensional ℝ A] [MeasurableSpace (C × A)]
    [BorelSpace (C × A)] (μ : Measure (C × A)) [μ.IsAddHaarMeasure]
    (hCA : ∀ T ∈ A, ∀ x, T x ∈ C) (hF : ContDiff ℝ 2 F) {K : Set (ℝ × X)}
    (hfred : ∀ q ∈ K, IsIndexZero (dx F q)) (hadapt : ∀ q ∈ K, IsAdapted C A (dx F q)) {r : ℝ}
    (hr : 0 < r) (hW : IsCompact (zeroSet F K r C A))
    (hW0 : ∀ z v, ((z, v), 0) ∈ zeroSet F K r C A → z ∈ K) :
    ∃ N : Set (C × A), μ N = 0 ∧ ∀ᶠ p in 𝓝 0, p ∉ N → ∀ z v, ((z, v), p) ∈ zeroSet F K r C A →
      ‖v‖ = r → IsGeneric (pert F p) z v := by
  set W := zeroSet F K r C A
  let W' := W ∩ {q | ‖q.1.2‖ = r}
  have hW' : IsCompact W' := hW.inter_right (isClosed_eq continuous_fst.snd.norm continuous_const)
  let S : Set ((ℝ × X) × X) := {a | (a, 0) ∈ W'}
  have hS : IsCompact S := by
    have h1 : S = Prod.fst '' (W' ∩ Prod.snd ⁻¹' {0}) := by
      ext a
      constructor
      · exact fun ha => ⟨(a, 0), ⟨ha, rfl⟩, rfl⟩
      · rintro ⟨⟨b, p⟩, ⟨hb, hp⟩, rfl⟩
        obtain rfl : p = 0 := hp
        exact hb
    rw [h1]
    exact (hW'.inter_right (isClosed_singleton.preimage continuous_snd)).image continuous_fst
  have h1 (a : (ℝ × X) × X) (ha : a ∈ S) : ∃ N : Set (((ℝ × X) × X) × (C × A)),
      IsOpen N ∧ (a, 0) ∈ N ∧ μ {p | ∃ z w, ((z, w), p) ∈ N ∧ foldMap F ((z, w), p) = 0 ∧
        ¬ IsGeneric (pert F p) z w} = 0 := by
    have hak : a.1 ∈ K := hW0 a.1 a.2 ha.1
    have h2 : dx F a.1 a.2 = 0 := by
      have := ((mem_zeroSet hF a.1 a.2 0).1 ha.1).2.2
      rwa [pert_zero] at this
    have h3 : a.2 ≠ 0 := by
      have h4 : ‖a.2‖ = r := ha.2
      rw [← norm_pos_iff, h4]
      exact hr
    exact exists_null_near μ hCA hF (hfred _ hak) (hadapt _ hak) h3 h2
  choose! N hNo hNa hNμ using h1
  obtain ⟨s, hsS, hs⟩ := hS.elim_nhds_subcover (fun a => {b | (b, (0 : C × A)) ∈ N a})
    fun a ha => ((hNo a ha).preimage (by fun_prop : Continuous fun b => (b, (0 : C × A)))).mem_nhds
      (hNa a ha)
  refine ⟨⋃ a ∈ s, {p | ∃ z w, ((z, w), p) ∈ N a ∧ foldMap F ((z, w), p) = 0 ∧
    ¬ IsGeneric (pert F p) z w}, (measure_biUnion_null_iff s.countable_toSet).2 fun a ha =>
      hNμ a (hsS a ha), ?_⟩
  have h4 : IsOpen (⋃ a ∈ s, N a) := isOpen_biUnion fun a ha => hNo a (hsS a ha)
  filter_upwards [eventually_of_compact hW' h4 (p₀ := 0) fun a ha => by
    obtain ⟨b, hb, hab⟩ := mem_iUnion₂.1 (hs ha)
    exact mem_iUnion₂.2 ⟨b, hb, hab⟩] with p hp hpN z v ha hρa
  by_contra hgen
  obtain ⟨b, hb, hab⟩ := mem_iUnion₂.1 (hp (z, v) ⟨ha, hρa⟩)
  exact hpN (mem_iUnion₂.2 ⟨b, hb, z, v, hab, ha.2, hgen⟩)

/-- For a generic perturbation the parity of the number of nondegenerate zeros over `t` does not
depend on `t`. -/
theorem parity_zeros {C : Submodule ℝ Y} {A : Submodule ℝ (X →L[ℝ] Y)} (hF : ContDiff ℝ 2 F)
    {K : Set (ℝ × X)} {r : ℝ} (hr : 0 < r) (hW : IsCompact (zeroSet F K r C A)) {p : C × A}
    (hp : ‖p‖ ≤ r) (h1 : ∀ z v, ((z, v), p) ∈ zeroSet F K r C A → z ∈ thickening r K)
    (h2 : ∀ z v, ((z, v), p) ∈ zeroSet F K r C A → IsIndexZero (dx (pert F p) z))
    (h3 : ∀ z v, ((z, v), p) ∈ zeroSet F K r C A → ‖v‖ = r → IsGeneric (pert F p) z v)
    {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    ({x | (((s, x), 0), p) ∈ zeroSet F K r C A ∧ (dx (pert F p) (s, x)).IsInvertible}.ncard :
      ZMod 2) =
      {x | (((t, x), 0), p) ∈ zeroSet F K r C A ∧ (dx (pert F p) (t, x)).IsInvertible}.ncard := by
  let Z : Set (ℝ × X) := {z | ((z, 0), p) ∈ zeroSet F K r C A}
  have hZmem (z : ℝ × X) : z ∈ Z ↔
      (z ∈ cthickening r K ∧ z.1 ∈ Icc (0 : ℝ) 1) ∧ pert F p z = 0 := by
    change ((z, 0), p) ∈ zeroSet F K r C A ↔ _
    rw [mem_zeroSet hF]
    simp only [norm_zero, hr.le, hp, map_zero, and_true]
  have hZ : IsCompact Z := by
    have h1 : Z = (fun q : ((ℝ × X) × X) × (C × A) => q.1.1) ''
        (zeroSet F K r C A ∩ ({q | q.1.2 = 0} ∩ {q | q.2 = p})) := by
      ext z
      constructor
      · exact fun hz => ⟨((z, 0), p), ⟨hz, rfl, rfl⟩, rfl⟩
      · rintro ⟨⟨⟨z, v⟩, r⟩, ⟨hz, hv, hr⟩, rfl⟩
        obtain rfl : v = 0 := hv
        obtain rfl : r = p := hr
        exact hz
    rw [h1]
    exact (hW.inter_right ((isClosed_eq continuous_fst.snd continuous_const).inter
      (isClosed_eq continuous_snd continuous_const))).image continuous_fst.fst
  have hG := contDiff_pert hF p
  have hcount (z : ℝ × X) (hz : z ∈ Z) : LocalCount (pert F p) z := by
    have hz0 := ((hZmem z).1 hz).2
    by_cases hi : (dx (pert F p) z).IsInvertible
    · exact localCount_of_isInvertible hG hz0 hi
    have h4 : IsIndexZero (dx (pert F p) z) := h2 z 0 hz
    have h5 : ¬ Function.Injective (dx (pert F p) z) := fun h =>
      hi (isInvertible_of_injective h4.1 h4.2 h)
    rw [injective_iff_map_eq_zero] at h5
    push Not at h5
    obtain ⟨v, hv, hv0⟩ := h5
    have h6 : ‖(r / ‖v‖) • v‖ = r := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity),
        div_mul_cancel₀ _ (norm_ne_zero_iff.2 hv0)]
    have h7 : dx (pert F p) z ((r / ‖v‖) • v) = 0 := by rw [map_smul, hv, smul_zero]
    have h8 : (r / ‖v‖) • v ≠ 0 := by
      rw [← norm_pos_iff, h6]
      exact hr
    refine localCount_of_fold hG hz0 h4 h8 h7 (h3 z ((r / ‖v‖) • v) ?_ h6)
    obtain ⟨⟨h9, h10⟩, -⟩ := (hZmem z).1 hz
    exact (mem_zeroSet hF _ _ _).2 ⟨⟨h9, h10, h6.le, hp⟩, hz0, h7⟩
  refine parity_eq (reg := {z | (dx (pert F p) z).IsInvertible}) hZ isPreconnected_Icc
    (fun z hz B₀ hB₀ => ?_) hs ht
  obtain ⟨J, hJ, B₂, hB₂, hJB⟩ := mem_nhds_prod_iff.1
    (isOpen_thickening.mem_nhds (h1 z 0 hz) : thickening r K ∈ 𝓝 z)
  obtain ⟨B', hB', hsub, h4, h5⟩ := hcount z hz (B₀ ∩ B₂) (inter_mem hB₀ hB₂)
  have h6 (r : ℝ) (hr : r ∈ J) (hr' : r ∈ Icc (0 : ℝ) 1) (x : X) (hx : x ∈ B') :
      (r, x) ∈ Z ↔ pert F p (r, x) = 0 := by
    rw [hZmem]
    exact and_iff_right ⟨thickening_subset_cthickening _ K (hJB (mk_mem_prod hr (hsub hx).2)), hr'⟩
  refine ⟨B', hB', hsub.trans inter_subset_left, fun x hx h => h4 x hx
    ((h6 z.1 (mem_of_mem_nhds hJ) ((hZmem z).1 hz).1.2 x hx).1 h), ?_⟩
  have h7 : 𝓝[Icc 0 1 \ {z.1}] z.1 ≤ 𝓝[≠] z.1 := nhdsWithin_mono _ fun r hr => hr.2
  filter_upwards [h7 h5, nhdsWithin_le_nhds hJ, eventually_mem_nhdsWithin] with r hr hrJ hrI
  have h8 : {x ∈ B' | (r, x) ∈ Z} = {x ∈ B' | pert F p (r, x) = 0} := by
    ext x
    exact and_congr_right fun hx => h6 r hrJ hrI.1 x hx
  rw [h8]
  exact ⟨hr.1, fun x hx h => hr.2.1 x hx ((h6 r hrJ hrI.1 x hx).1 h), hr.2.2⟩

/-- The continuation theorem for a map which is defined for all `t`. -/
theorem exists_mem_of_contDiff (hF : ContDiff ℝ 2 F) {K O : Set (ℝ × X)}
    (hK : IsCompact K) (hO : IsOpen O) (hKO : K = {q | q ∈ O ∧ q.1 ∈ Icc 0 1 ∧ F q = 0})
    (hfred : ∀ q ∈ K, IsIndexZero (dx F q)) {x₀ : X} (h₀ : ∀ x, (0, x) ∈ K ↔ x = x₀)
    (hinv : (dx F (0, x₀)).IsInvertible) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ∃ x, (t, x) ∈ K := by
  by_contra hno
  push Not at hno
  obtain ⟨C, A, hC, hA, hCA, hadapt⟩ := exists_adapted (hK.image (continuous_dx hF)) (by
    rintro _ ⟨q, hq, rfl⟩
    exact hfred q hq)
  obtain ⟨ρ, hρ, hW, hρO⟩ := exists_isCompact_zeroSet (C := C) (A := A) hF hK hO
    (fun q hq => (hKO ▸ hq :).1) hfred
  have hW0 (z : ℝ × X) (v : X) (h : ((z, v), (0 : C × A)) ∈ zeroSet F K ρ C A) : z ∈ K := by
    obtain ⟨⟨h1, h2, -⟩, h3, -⟩ := (mem_zeroSet hF _ _ _).1 h
    rw [pert_zero] at h3
    rw [hKO]
    exact ⟨hρO h1, h2, h3⟩
  -- properties of all small perturbations
  have o1 : IsOpen {q : ((ℝ × X) × X) × (C × A) | q.1.1 ∈ thickening ρ K} :=
    isOpen_thickening.preimage continuous_fst.fst
  have e1 := eventually_of_compact hW o1 (p₀ := 0) fun a ha =>
    self_subset_thickening hρ K (hW0 a.1 a.2 ha)
  have o2 : IsOpen {q : ((ℝ × X) × X) × (C × A) |
      IsIndexZero (dx F q.1.1 + (q.2.2 : X →L[ℝ] Y))} := by
    have h1 : Continuous fun q : ((ℝ × X) × X) × (C × A) => dx F q.1.1 + (q.2.2 : X →L[ℝ] Y) :=
      ((continuous_dx hF).comp continuous_fst.fst).add
        (continuous_subtypeVal.comp continuous_snd.snd)
    exact isOpen_isIndexZero.preimage h1
  have e2 := eventually_of_compact hW o2 (p₀ := 0) fun a ha => by
    have h1 : dx F a.1 + ((0 : A) : X →L[ℝ] Y) = dx F a.1 := by
      rw [ZeroMemClass.coe_zero, add_zero]
    have h2 := hfred _ (hW0 a.1 a.2 ha)
    rw [← h1] at h2
    exact h2
  have o3 : IsOpen {q : ((ℝ × X) × X) × (C × A) | q.1.1.1 ≠ t} :=
    isOpen_ne.preimage continuous_fst.fst.fst
  have e3 := eventually_of_compact hW o3 (p₀ := 0) fun a ha h => hno a.1.2 (by
    have h1 : a.1.1 = t := h
    rw [← h1]
    exact hW0 a.1 a.2 ha)
  let _ : MeasurableSpace (C × A) := borel _
  have : BorelSpace (C × A) := ⟨rfl⟩
  let μ : Measure (C × A) := Measure.addHaar
  obtain ⟨N, hN, e4⟩ := exists_null_generic μ hCA hF hfred
    (fun q hq => hadapt _ ⟨q, hq, rfl⟩) hρ hW hW0
  have h0K : (0, x₀) ∈ K := (h₀ x₀).2 rfl
  have hF0 : F (0, x₀) = 0 := by
    have h1 := h0K
    rw [hKO] at h1
    exact h1.2.2
  obtain ⟨g, hg, B, hB, hgB⟩ := exists_unique_near (C := C) (A := A) hF hF0 hinv
  have e5 := eventually_of_compact hW (O := {q | q.1.1.1 ≠ 0} ∪ {q | q.1.1.2 ∈ interior B})
    ((isOpen_ne.preimage continuous_fst.fst.fst).union
      (isOpen_interior.preimage continuous_fst.fst.snd)) (p₀ := 0) (fun a ha => by
        by_cases h : a.1.1 = 0
        · right
          have h1 : (0, a.1.2) ∈ K := by
            rw [← h]
            exact hW0 a.1 a.2 ha
          have h2 : a.1.2 = x₀ := (h₀ _).1 h1
          change a.1.2 ∈ interior B
          rw [h2]
          exact mem_interior_iff_mem_nhds.2 hB
        · exact Or.inl h)
  have e6 : ∀ᶠ p in 𝓝 (0 : C × A), g p ∈ B ∧ (0, g p) ∈ thickening ρ K := by
    refine (hg.eventually hB).and ?_
    have h1 : Tendsto (fun p => ((0 : ℝ), g p)) (𝓝 0) (𝓝 (0, x₀)) :=
      tendsto_const_nhds.prodMk_nhds hg
    exact h1.eventually (isOpen_thickening.mem_nhds (self_subset_thickening hρ K h0K))
  have e7 : ∀ᶠ p in 𝓝 (0 : C × A), ‖p‖ ≤ ρ := by
    filter_upwards [closedBall_mem_nhds (0 : C × A) hρ] with p hp using by simpa using hp
  -- the choice of the perturbation
  have hall := (e1.and (e2.and e3)).and (e4.and ((e5.and e6).and (e7.and hgB)))
  have hfreq : ∃ᶠ p in 𝓝 (0 : C × A), p ∉ N := fun h => by
    simp only [not_not] at h
    exact (Measure.measure_pos_of_mem_nhds μ h).ne' hN
  obtain ⟨p, hpN, ⟨p1, p2, p3⟩, p4, ⟨p5, p6⟩, p7, p8⟩ := (hfreq.and_eventually hall).exists
  have hpar := parity_zeros hF hρ hW p7 (fun z v h => p1 (z, v) h)
    (fun z v h => by rw [dx_pert hF]; exact p2 (z, v) h) (p4 hpN)
    (left_mem_Icc.2 zero_le_one) ht
  have h1 : {x | (((0, x), 0), p) ∈ zeroSet F K ρ C A ∧ (dx (pert F p) (0, x)).IsInvertible} =
      {g p} := by
    ext x
    constructor
    · rintro ⟨hx, -⟩
      have h2 : x ∈ B := by
        rcases p5 ((0, x), 0) hx with h | h
        · exact absurd rfl h
        · exact interior_subset h
      exact (p8 x h2).1.1 ((mem_zeroSet hF _ _ _).1 hx).2.1
    · rintro rfl
      exact ⟨(mem_zeroSet hF _ _ _).2 ⟨⟨thickening_subset_cthickening ρ K p6.2,
        left_mem_Icc.2 zero_le_one, by rw [norm_zero]; exact hρ.le, p7⟩,
        (p8 _ p6.1).1.2 rfl, map_zero _⟩, (p8 _ p6.1).2⟩
  have h2 : {x | (((t, x), 0), p) ∈ zeroSet F K ρ C A ∧ (dx (pert F p) (t, x)).IsInvertible} = ∅ :=
    eq_empty_of_forall_notMem fun x hx => p3 ((t, x), 0) hx.1 rfl
  rw [h1, h2, ncard_singleton, ncard_empty] at hpar
  exact absurd hpar (by decide)
end Main

end FredholmContinuation

open FredholmContinuation in
/-- **Continuation of a zero by parity.** `F` is of class `C²` on `[0, 1] × X`, its partial
derivatives with respect to `x` at the zeros in `K` are Fredholm operators of index `0`, and `K` is
a compact set of zeros which is open in the set of all zeros. If `K` has exactly one point over
`t = 0`, and the partial derivative is invertible there, then `K` has a point over every `t`.
(The degree modulo `2` of `F (t, ·)` near `K` is `1` for all `t`.) -/
theorem exists_mem_of_isCompact_of_isFredholm {X Y : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {F : ℝ × X → Y} (hF : ContDiffOn ℝ 2 F (Icc 0 1 ×ˢ univ)) {K O : Set (ℝ × X)}
    (hK : IsCompact K) (hO : IsOpen O) (hKO : K = {q | q ∈ O ∧ q.1 ∈ Icc 0 1 ∧ F q = 0})
    (hfred : ∀ q ∈ K, (fderiv ℝ (fun x => F (q.1, x)) q.2).IsFredholm ∧
      (fderiv ℝ (fun x => F (q.1, x)) q.2).index = 0)
    {x₀ : X} (h₀ : ∀ x, (0, x) ∈ K ↔ x = x₀)
    (hinv : (fderiv ℝ (fun x => F (0, x)) x₀).IsInvertible) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ∃ x, (t, x) ∈ K := by
  -- the substitution `t = sin² (π s / 2)` gives a map which is defined for all `s`
  let φ : ℝ → ℝ := fun s => Real.sin (Real.pi / 2 * s) ^ 2
  have hφ : ContDiff ℝ 2 φ := by fun_prop
  have hφI (s : ℝ) : φ s ∈ Icc (0 : ℝ) 1 := ⟨sq_nonneg _, Real.sin_sq_le_one _⟩
  have hφ0 : φ 0 = 0 := by simp [φ]
  have hφ1 : φ 1 = 1 := by simp [φ]
  let m : ℝ × X → ℝ × X := fun q => (φ q.1, q.2)
  have hm : ContDiff ℝ 2 m := (hφ.comp contDiff_fst).prodMk contDiff_snd
  let G : ℝ × X → Y := fun q => F (m q)
  have hG : ContDiff ℝ 2 G := hF.comp_contDiff hm fun q => ⟨hφI _, trivial⟩
  have hdx (s : ℝ) (x : X) : dx G (s, x) = fderiv ℝ (fun x => F (φ s, x)) x :=
    (((hG.differentiable two_ne_zero (s, x)).hasFDerivAt.comp x
      (hasFDerivAt_prodMk_right s x)).fderiv).symm
  obtain ⟨s, hs, hst⟩ : ∃ s ∈ Icc (0 : ℝ) 1, φ s = t := by
    have := intermediate_value_Icc (zero_le_one' ℝ) hφ.continuous.continuousOn
    rw [hφ0, hφ1] at this
    exact this ht
  have hKm : IsCompact (Icc (0 : ℝ) 1 ×ˢ (Prod.snd '' K) ∩ m ⁻¹' K) :=
    (isCompact_Icc.prod (hK.image continuous_snd)).inter_right
      (hK.isClosed.preimage hm.continuous)
  obtain ⟨x, hx⟩ := exists_mem_of_contDiff hG hKm (hO.preimage hm.continuous) (by
    ext q
    constructor
    · rintro ⟨h1, h2⟩
      have h3 : m q ∈ K := h2
      rw [hKO] at h3
      exact ⟨h3.1, h1.1, h3.2.2⟩
    · rintro ⟨h1, h2, h3⟩
      have h4 : m q ∈ K := by
        rw [hKO]
        exact ⟨h1, hφI _, h3⟩
      exact ⟨⟨h2, ⟨m q, h4, rfl⟩⟩, h4⟩) (by
    rintro ⟨s, x⟩ ⟨-, hq⟩
    have h1 := hfred _ hq
    rw [IsIndexZero, hdx]
    exact h1) (x₀ := x₀) (fun x => by
      rw [← h₀]
      constructor
      · rintro ⟨-, h⟩
        rw [mem_preimage] at h
        simpa only [m, hφ0] using h
      · intro h
        have h1 : m (0, x) ∈ K := by simpa only [m, hφ0] using h
        exact ⟨⟨left_mem_Icc.2 zero_le_one, ⟨_, h, rfl⟩⟩, h1⟩) (by
    rw [hdx, hφ0]
    exact hinv) hs
  refine ⟨x, ?_⟩
  have h1 : m (s, x) ∈ K := hx.2
  simpa only [m, hst] using h1

/-- The zeros of `x³ - x + 2 (1 - t)` for `0 ≤ t ≤ 1`: one zero for `t = 0`, three zeros for
`t = 1`, and a fold at `t = 1 - 1 / (3 √3)`, `x = 1 / √3`, so that the implicit function theorem
does not apply everywhere. -/
example {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ∃ x : ℝ, (t, x) ∈ {q : ℝ × ℝ | q.1 ∈ Icc (0 : ℝ) 1 ∧ q.2 ^ 3 - q.2 + 2 * (1 - q.1) = 0} := by
  have hF : ContDiff ℝ 2 fun q : ℝ × ℝ => q.2 ^ 3 - q.2 + 2 * (1 - q.1) := by fun_prop
  have hd (t x : ℝ) : HasDerivAt (fun x : ℝ => x ^ 3 - x + 2 * (1 - t)) (3 * x ^ 2 - 1) x := by
    simpa using ((hasDerivAt_pow 3 x).sub (hasDerivAt_id x)).add_const (2 * (1 - t))
  have hfr (L : ℝ →L[ℝ] ℝ) : L.IsFredholm := by
    have h1 := ContinuousLinearMap.IsFredholm.id (𝕜 := ℝ) (E := ℝ) |>.add_hasFiniteRange
      (v := L - .id ℝ ℝ) LinearMap.HasFiniteRange.of_finite_dom
    rwa [add_sub_cancel] at h1
  have hcont : Continuous fun x : ℝ => x ^ 3 - x + 2 * (1 - 0) := by fun_prop
  obtain ⟨x₀, hx₀, h0⟩ : ∃ x₀ ∈ Icc (-2 : ℝ) (-1), x₀ ^ 3 - x₀ + 2 * (1 - 0) = 0 :=
    intermediate_value_Icc (by norm_num) hcont.continuousOn ⟨by norm_num, by norm_num⟩
  refine exists_mem_of_isCompact_of_isFredholm hF.contDiffOn (O := univ) ?_ isOpen_univ
    (by ext q; simp) (fun q _ => ⟨?_, ?_⟩) (x₀ := x₀) (fun x => ?_) ?_ ht
  · refine ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
      (isCompact_Icc (a := (-2 : ℝ)) (b := 2))).of_isClosed_subset ?_ ?_
    · exact (isClosed_Icc.preimage continuous_fst).inter
        (isClosed_eq hF.continuous continuous_const)
    · rintro ⟨t, x⟩ ⟨ht, hx⟩
      have h1 : 0 ≤ t := ht.1
      have h2 : t ≤ 1 := ht.2
      have h3 : x ^ 3 - x + 2 * (1 - t) = 0 := hx
      refine ⟨ht, ?_, ?_⟩
      · by_contra h
        have h4 : x < -2 := not_le.1 h
        nlinarith [mul_pos_of_neg_of_neg (by linarith : x < 0) (by linarith : x + 2 < 0),
          sq_nonneg x]
      · by_contra h
        have h4 : 2 < x := not_le.1 h
        nlinarith [mul_pos (by linarith : 0 < x) (by linarith : 0 < x - 2), sq_nonneg x]
  · exact hfr _
  · rw [LinearMap.index_eq_of_finiteDimensional, sub_self]
  · constructor
    · rintro ⟨-, hx⟩
      have h1 : x ^ 3 - x + 2 * (1 - 0) = 0 := hx
      have h2 : x < -1 := by
        by_contra h
        have h3 : -1 ≤ x := not_lt.1 h
        nlinarith [sq_nonneg (x - 1), mul_nonneg (by linarith : 0 ≤ x + 1) (sq_nonneg (x - 1 / 2))]
      have h3 : (x - x₀) * (x ^ 2 + x * x₀ + x₀ ^ 2 - 1) = 0 := by linear_combination h1 - h0
      rcases mul_eq_zero.1 h3 with h | h
      · exact sub_eq_zero.1 h
      · nlinarith [hx₀.2, mul_pos_of_neg_of_neg (by linarith : x < 0)
          (by linarith [hx₀.2] : x₀ < 0), sq_nonneg x₀]
    · rintro rfl
      exact ⟨left_mem_Icc.2 zero_le_one, h0⟩
  · rw [(hd 0 x₀).hasFDerivAt.fderiv]
    have h1 : 3 * x₀ ^ 2 - 1 ≠ 0 := by nlinarith [hx₀.2]
    exact ⟨ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 _ h1), by ext; simp⟩
