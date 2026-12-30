/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Hodge.RiemannRoch
import Mathlib.GroupTheory.CosetCover

/-!
# Holomorphic line bundles: the degree and the theorem of Riemann and Roch

Let `L` be a holomorphic line bundle on a compact connected Riemann surface `M` of genus `g`, the
dimension of the space `holomorphicOneForms M`, and let `L'` be its partner in Serre duality
(`SerrePair`), for example `Hom(L, K)`.

## Main definitions

* `HolomorphicBundle.HasDivisor s D`: the meromorphic section `s` of `L` has the divisor `D`.
* `HolomorphicBundle.degree`: the degree of `L`.

## Main results

* `eventually_eq_zero_or_exists_eq_pow_mul`: the order of a zero of a holomorphic function.
  `HolomorphicBundle.eq_zero_of_eventually_eq_zero`: the identity theorem for the holomorphic
  sections of a vector bundle.
* `HolomorphicBundle.exists_hasDivisor_of_mem_sections`: a holomorphic section that is not zero has
  a divisor `D ≥ 0`. `HolomorphicBundle.exists_hasDivisor`: every line bundle has a meromorphic
  section.
* `finrank_sections_twist_sub`: **the theorem of Riemann and Roch for divisors**,
  `h⁰(O(D)) - h⁰(K(-D)) = 1 - g + deg D`.
* `SerrePair.finrank_sections_sub_eq_degree`: **the theorem of Riemann and Roch for line bundles**,
  `h⁰(L) - h⁰(L') = deg L + 1 - g`.
* `HolomorphicBundle.HasDivisor.degree_eq`: all meromorphic sections have the same degree.
  `HolomorphicBundle.degree_twist`: `deg L(D) = deg L + deg D`. `SerrePair.degree_add_degree`:
  `deg L + deg L' = 2g - 2`.
* `HolomorphicBundle.degree_hom`: `deg Hom(L, G) = deg G - deg L`. `degree_trivialLine_twist`,
  `degree_cotangentLine`, `degree_tangentLine`, `degree_quadraticLine`: **the degrees of `O(D)`,
  `K`, `T` and `K²`** are `deg D`, `2g - 2`, `2 - 2g` and `4g - 4`.
* `HolomorphicBundle.sections_eq_bot_of_degree_neg`,
  `HolomorphicBundle.ne_zero_of_degree_eq_zero`: a line bundle of negative degree has no holomorphic
  section except zero, and in degree zero a section that is not zero has no zeros.
* `HolomorphicBundle.exists_apply_ne_zero_of_le_degree`: the holomorphic sections of a line bundle
  of degree at least `2g` have no common zero.
* `HolomorphicBundle.exists_simple_zeros`: a space of holomorphic sections without common zero
  contains a section with simple zeros only, and with no zero in a given finite set.

**The proofs.** The product with a meromorphic section `s` with the divisor `D` is a holomorphic
isomorphism `O(D) → L`, and it makes `L'` a partner of `O(D)`. So the theorem for `L` follows from
that for `O(D)`. For sections with simple zeros take `f` and `g` in the space without common zeros;
only finitely many of the sections `g - c f` have a zero of order at least 2, because in such a
point the determinant `f g' - g f'` is zero.
-/

open Set Filter Module
open scoped Manifold Topology RiemannSurface

namespace RiemannSurface

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ, ℂ) 1 M]

/-! ### The order of a zero -/

section order

variable {p : M} {f : M → ℂ}

/-- A function that is holomorphic near `p` is analytic in the chart at `p`. -/
theorem analyticAt_comp_chart_symm
    (hf : ∀ᶠ x in 𝓝 p, MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) f x) :
    AnalyticAt ℂ (f ∘ (chartAt ℂ p).symm) (chartAt ℂ p p) := by
  have hp := mem_chart_source ℂ p
  refine Complex.analyticAt_iff_eventually_differentiableAt.2 ?_
  have h1 := ((chartAt ℂ p).continuousAt_symm ((chartAt ℂ p).map_source hp))
  rw [ContinuousAt, (chartAt ℂ p).left_inv hp] at h1
  filter_upwards [h1.eventually hf, (chartAt ℂ p).open_target.mem_nhds
    ((chartAt ℂ p).map_source hp)] with z hz hz'
  exact (hz.comp z (mdifferentiableAt_atlas_symm (chart_mem_atlas ℂ p) hz')).differentiableAt

/-- **The order of a zero**: a function `f` that is holomorphic near `p` is zero near `p`, or it is
`z ^ n k` with the coordinate `z` at `p` and a holomorphic function `k` with `k(p) ≠ 0`. -/
theorem eventually_eq_zero_or_exists_eq_pow_mul
    (hf : ∀ᶠ x in 𝓝 p, MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) f x) :
    (∀ᶠ x in 𝓝 p, f x = 0) ∨ ∃ (n : ℕ) (k : M → ℂ),
      (∀ᶠ x in 𝓝 p, MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) k x) ∧ k p ≠ 0 ∧
        ∀ᶠ x in 𝓝 p, f x = localCoord p x ^ n * k x := by
  have hp := mem_chart_source ℂ p
  have hc : Tendsto (chartAt ℂ p) (𝓝 p) (𝓝 (chartAt ℂ p p)) := (chartAt ℂ p).continuousAt hp
  have hs := (chartAt ℂ p).open_source.mem_nhds hp
  have h1 := analyticAt_comp_chart_symm hf
  by_cases h0 : ∀ᶠ z in 𝓝 (chartAt ℂ p p), (f ∘ (chartAt ℂ p).symm) z = 0
  · refine .inl ?_
    filter_upwards [hc.eventually h0, hs] with x hx hx'
    rwa [Function.comp_apply, (chartAt ℂ p).left_inv hx'] at hx
  · obtain ⟨n, k, h2, h3, h4⟩ := h1.exists_eventuallyEq_pow_smul_ne_zero_iff.2 h0
    refine .inr ⟨n, k ∘ chartAt ℂ p, ?_, h3, ?_⟩
    · filter_upwards [hc.eventually (Complex.analyticAt_iff_eventually_differentiableAt.1 h2), hs]
        with x hx hx'
      exact hx.mdifferentiableAt.comp x (mdifferentiableAt_atlas (chart_mem_atlas ℂ p) hx')
    · filter_upwards [hc.eventually h4, hs] with x hx hx'
      rwa [Function.comp_apply, (chartAt ℂ p).left_inv hx'] at hx

omit [IsManifold 𝓘(ℂ, ℂ) 1 M] in
/-- The zeros of `z ^ n k` with `k(p) ≠ 0` are isolated. -/
theorem eventually_pow_mul_ne_zero {k : M → ℂ} (hk : ContinuousAt k p) (h0 : k p ≠ 0) (n : ℕ) :
    ∀ᶠ x in 𝓝[≠] p, localCoord p x ^ n * k x ≠ 0 := by
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (hk.eventually_ne h0),
    mem_nhdsWithin_of_mem_nhds ((chartAt ℂ p).open_source.mem_nhds (mem_chart_source ℂ p))]
    with x hx hk hx'
  exact mul_ne_zero (pow_ne_zero _ (localCoord_ne_zero hx' hx)) hk

omit [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ, ℂ) 1 M] in
/-- In a compact space a set without accumulation points is finite. -/
theorem finite_of_forall_eventually_notMem [CompactSpace M] {S : Set M}
    (h : ∀ p, ∀ᶠ x in 𝓝[≠] p, x ∉ S) : S.Finite := by
  by_contra h0
  obtain ⟨p, hp⟩ := Set.Infinite.exists_accPt_principal h0
  exact accPt_iff_frequently_nhdsNE.1 hp (h p)

/-- If a function has a zero of order at least 2 in `x`, then it and its derivative in the chart at
a point `p` near `x` are zero in `x`. -/
private theorem deriv_eq_zero_of_eq_pow_mul {x : M} (hx : x ∈ (chartAt ℂ p).source) {k : M → ℂ}
    (hk : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) k x) {n : ℕ} (hn : 2 ≤ n)
    (h : ∀ᶠ y in 𝓝 x, f y = localCoord x y ^ n * k y) :
    HasDerivAt (f ∘ (chartAt ℂ p).symm) 0 (chartAt ℂ p x) := by
  have hx' := (chartAt ℂ p).map_source hx
  have hs : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (chartAt ℂ p).symm (chartAt ℂ p x) :=
    mdifferentiableAt_atlas_symm (chart_mem_atlas ℂ p) hx'
  have h1 := (chartAt ℂ p).continuousAt_symm hx'
  have h2 := (chartAt ℂ p).left_inv hx
  rw [ContinuousAt, h2] at h1
  have h3 : DifferentiableAt ℂ (localCoord x ∘ (chartAt ℂ p).symm) (chartAt ℂ p x) :=
    MDifferentiableAt.differentiableAt <| MDifferentiableAt.comp _
      (by rw [h2]; exact mdifferentiableAt_localCoord (mem_chart_source ℂ x)) hs
  have h4 : DifferentiableAt ℂ (k ∘ (chartAt ℂ p).symm) (chartAt ℂ p x) :=
    MDifferentiableAt.differentiableAt <| MDifferentiableAt.comp _ (by rwa [h2]) hs
  have h5 := (h3.hasDerivAt.pow n).mul h4.hasDerivAt
  have h6 : (localCoord x ∘ (chartAt ℂ p).symm) (chartAt ℂ p x) = 0 := by
    rw [Function.comp_apply, h2, localCoord_self]
  refine (h5.congr_of_eventuallyEq (h1.eventually h)).congr_deriv ?_
  rw [Pi.pow_apply, h6, zero_pow (by lia), zero_pow (by lia)]
  ring

/-- **The determinant of Wronski.** If `a b' - b a'` is zero near `z`, then in every neighbourhood
of `z` there is a point near which `b` is a multiple of `a`. -/
private theorem exists_eventually_eq_mul {a b : ℂ → ℂ} {z : ℂ} (ha : AnalyticAt ℂ a z)
    (hb : AnalyticAt ℂ b z) (h0 : ¬ ∀ᶠ w in 𝓝 z, a w = 0)
    (h : ∀ᶠ w in 𝓝 z, a w * deriv b w - b w * deriv a w = 0) {U : Set ℂ} (hU : U ∈ 𝓝 z) :
    ∃ w ∈ U, ∃ c, ∀ᶠ w' in 𝓝 w, b w' = c * a w' := by
  obtain ⟨w, hw, ha1, hb1, hw1, hwU⟩ := ((Filter.not_eventually.1 h0).and_eventually
    (ha.eventually_analyticAt.eventually_nhds.and (hb.eventually_analyticAt.eventually_nhds.and
      (h.eventually_nhds.and hU)))).exists
  refine ⟨w, hwU, b w / a w, ?_⟩
  obtain ⟨r, hr, h1⟩ := Metric.eventually_nhds_iff_ball.1
    (ha1.and (hb1.and (hw1.and (ha1.self_of_nhds.continuousAt.eventually_ne hw))))
  have h2 (y : ℂ) (hy : y ∈ Metric.ball w r) : HasDerivAt (fun y => b y / a y) 0 y := by
    obtain ⟨h3, h4, h5, h6⟩ := h1 y hy
    refine (h4.differentiableAt.hasDerivAt.div h3.differentiableAt.hasDerivAt h6).congr_deriv ?_
    rw [div_eq_zero_iff]
    left
    linear_combination h5
  filter_upwards [Metric.ball_mem_nhds w hr] with y hy
  have h3 := Metric.isOpen_ball.is_const_of_deriv_eq_zero (convex_ball w r).isPreconnected
    (fun y hy => (h2 y hy).differentiableAt.differentiableWithinAt) (fun y hy => (h2 y hy).deriv)
    hy (Metric.mem_ball_self hr)
  rw [← h3, div_mul_cancel₀ _ (h1 y hy).2.2.2]

end order

/-! ### Holomorphic isomorphisms -/

section iso

variable {ι κ κ' : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype κ']
  [DecidableEq κ'] {E G G' : M → Type*} [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
  [∀ x, AddCommGroup (G x)] [∀ x, Module ℂ (G x)] [∀ x, AddCommGroup (G' x)] [∀ x, Module ℂ (G' x)]
  {𝓔 : HolomorphicBundle ι E} {𝓖 : HolomorphicBundle κ G} {𝓖' : HolomorphicBundle κ' G'}
  {A : ∀ x, E x →ₗ[ℂ] G x}

/-- A holomorphic homomorphism `E → G` is also a holomorphic homomorphism `E(D) → G(D)`. -/
theorem HolomorphicBundle.mem_sections_hom_twist [T1Space M] (hA : A ∈ (𝓔.hom 𝓖).sections)
    (D : M →₀ ℤ) : A ∈ ((𝓔.twist D).hom (𝓖.twist D)).sections := by
  refine mem_sections_hom_iff.2 fun x i k => ?_
  refine (mem_sections_hom_iff.1 hA x i k).congr_of_eventuallyEq ?_
  filter_upwards [(chartAt ℂ x).open_source.mem_nhds (mem_chart_source ℂ x)] with z hz
  rw [twist_coeff, twist_vec, map_smul, map_smul]
  exact mul_inv_cancel_left₀ (twistFactor_ne_zero hz) _

/-- A holomorphic isomorphism of bundles gives an isomorphism of the spaces of holomorphic
sections. -/
noncomputable def HolomorphicBundle.sectionsEquiv (hA : A ∈ (𝓔.hom 𝓖).sections)
    (h : ∀ x, Function.Bijective (A x)) : 𝓔.sections ≃ₗ[ℂ] 𝓖.sections where
  toFun f := ⟨fun x => A x (f.1 x), hom_apply_mem_sections hA f.2⟩
  map_add' _ _ := Subtype.ext (funext fun x => map_add (A x) _ _)
  map_smul' _ _ := Subtype.ext (funext fun x => map_smul (A x) _ _)
  invFun g := ⟨fun x => (LinearEquiv.ofBijective (A x) (h x)).symm (g.1 x),
    hom_apply_mem_sections (A := fun x => ((LinearEquiv.ofBijective (A x) (h x)).symm : _ →ₗ[ℂ] _))
      (inverse_mem_sections hA (fun x => (LinearEquiv.ofBijective (A x) (h x)).symm_apply_apply)
        fun x => (LinearEquiv.ofBijective (A x) (h x)).apply_symm_apply) g.2⟩
  left_inv _ := Subtype.ext (funext fun x =>
    (LinearEquiv.ofBijective (A x) (h x)).symm_apply_apply _)
  right_inv _ := Subtype.ext (funext fun x =>
    (LinearEquiv.ofBijective (A x) (h x)).apply_symm_apply _)

/-- If `G` and `G'` are partners in Serre duality and `A : E → G` is a holomorphic isomorphism, then
`E` and `G'` are partners with the pairing `P(A v, w)`. -/
noncomputable def SerrePair.compIso (P : SerrePair 𝓖 𝓖') (hA : A ∈ (𝓔.hom 𝓖).sections)
    (h : ∀ x, Function.Bijective (A x)) : SerrePair 𝓔 𝓖' where
  pair x := P.pair x ∘ₗ A x
  holomorphic := HolomorphicBundle.comp_mem_sections P.holomorphic hA
  left_injective x v hv := (h x).1 ((P.left_injective x _ hv).trans (map_zero _).symm)
  right_injective x w hw := P.right_injective x w fun v => by
    obtain ⟨v, rfl⟩ := (h x).2 v
    exact hw v

/-- Two partners of the same bundle have the same number of holomorphic sections. -/
theorem SerrePair.finrank_sections_eq [CompactSpace M] [T2Space M] (P : SerrePair 𝓔 𝓖)
    (P' : SerrePair 𝓔 𝓖') : finrank ℂ 𝓖.sections = finrank ℂ 𝓖'.sections :=
  P.finrank_cohomologyOne.symm.trans P'.finrank_cohomologyOne

end iso

namespace HolomorphicBundle

/-! ### The identity theorem -/

section identity

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {E : M → Type*} [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℂ (E x)] {𝓔 : HolomorphicBundle ι E} {f : ∀ x, E x}

omit [IsManifold 𝓘(ℂ, ℂ) 1 M] in
/-- The coordinates of a holomorphic section in the frame at `p` are holomorphic near `p`. -/
theorem eventually_mdifferentiableAt_coord (hf : f ∈ 𝓔.sections) (p : M) (i : ι) :
    ∀ᶠ x in 𝓝 p, MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (𝓔.coord p f i) x :=
  (eventually_of_mem (𝓔.baseSet_mem_nhds (𝓔.mem_baseSet p))) fun _ hx =>
    mdifferentiableAt_of_mem_sections hf hx i

/-- **The identity theorem** for the holomorphic sections of a vector bundle on a connected Riemann
surface: a section that is zero near one point is zero. -/
theorem eq_zero_of_eventually_eq_zero [PreconnectedSpace M] (hf : f ∈ 𝓔.sections) {p : M}
    (h : ∀ᶠ x in 𝓝 p, f x = 0) : f = 0 := by
  have h1 : IsClopen {x | ∀ᶠ z in 𝓝 x, f z = 0} := by
    refine ⟨isClosed_of_closure_subset fun x hx => ?_, isOpen_setOfPred_eventually_nhds⟩
    by_cases hxZ : x ∈ {x | ∀ᶠ z in 𝓝 x, f z = 0}
    · exact hxZ
    have h2 (i : ι) : ∀ᶠ z in 𝓝 x, 𝓔.coord x f i z = 0 := by
      refine (eventually_eq_zero_or_exists_eq_pow_mul
        (eventually_mdifferentiableAt_coord hf x i)).resolve_right ?_
      rintro ⟨n, k, hk, hk0, h3⟩
      have h4 := eventually_nhdsWithin_iff.1
        (eventually_pow_mul_ne_zero hk.self_of_nhds.continuousAt hk0 n)
      obtain ⟨y, ⟨h5, h6⟩, h7⟩ := (mem_closure_iff_nhds.1 hx _ (h4.and h3))
      have hy : y ≠ x := fun h => hxZ (h ▸ h7)
      exact h5 hy (h6.symm.trans (by rw [coord, h7.self_of_nhds, map_zero, Pi.zero_apply]))
    filter_upwards [𝓔.baseSet_mem_nhds (𝓔.mem_baseSet x), eventually_all.2 h2] with z hz hz'
    exact (𝓔.frame x).ext_coeff hz fun i => (hz' i).trans (by rw [map_zero, Pi.zero_apply])
  have h2 := h1.eq_univ ⟨p, h⟩
  exact funext fun x => (h2.symm ▸ mem_univ x : x ∈ {x | ∀ᶠ z in 𝓝 x, f z = 0}).self_of_nhds

end identity

/-! ### The divisor of a meromorphic section of a line bundle -/

variable [T2Space M] {L : M → Type*} [∀ x, AddCommGroup (L x)] [∀ x, Module ℂ (L x)]
  {𝓛 : HolomorphicBundle (Fin 1) L}

/-- **The meromorphic section `s` of the line bundle `L` has the divisor `D`**: `s` is a holomorphic
section of `L(-D)` without zeros. In a point `p` with `D(p) = 0` the section is holomorphic and not
zero. In the frame at a point `p` it is `z ^ D(p) k` outside of `p`, with a holomorphic function
`k`, and its value in `p` is the vector with the coordinate `k(p) ≠ 0`. -/
def HasDivisor (𝓛 : HolomorphicBundle (Fin 1) L) (s : ∀ x, L x) (D : M →₀ ℤ) : Prop :=
  s ∈ (𝓛.twist (-D)).sections ∧ ∀ x, s x ≠ 0

/-- **The divisor of a holomorphic section.** On a compact connected Riemann surface a holomorphic
section `f ≠ 0` of a line bundle has a divisor `D ≥ 0`: its points are the zeros of `f`, and there
the values of `f` can be changed so that it becomes a section `s` of `L(-D)` without zeros. -/
theorem exists_hasDivisor_of_mem_sections [CompactSpace M] [PreconnectedSpace M] {f : ∀ x, L x}
    (hf : f ∈ 𝓛.sections) (h0 : f ≠ 0) :
    ∃ s D, 𝓛.HasDivisor s D ∧ 0 ≤ D ∧ (∀ x, D x = 0 ↔ f x ≠ 0) ∧ ∀ x, D x = 0 → s x = f x := by
  have h1 (p : M) := (eventually_eq_zero_or_exists_eq_pow_mul
    (eventually_mdifferentiableAt_coord hf p 0)).resolve_left fun h => h0 <|
      eq_zero_of_eventually_eq_zero hf (p := p) <| by
        filter_upwards [𝓛.baseSet_mem_nhds (𝓛.mem_baseSet p), h] with z hz hz'
        exact (𝓛.frame p).ext_coeff hz fun i => Subsingleton.elim 0 i ▸ hz'.trans
          (by rw [map_zero, Pi.zero_apply])
  choose n k hk hk0 hn using h1
  have h2 (p : M) : f p = 0 ↔ n p ≠ 0 := by
    have h3 : 𝓛.coord p f 0 p = 0 ↔ f p = 0 := by
      refine ⟨fun h => (𝓛.frame p).ext_coeff (𝓛.mem_baseSet p) fun i =>
        Subsingleton.elim 0 i ▸ h.trans (by rw [map_zero, Pi.zero_apply]), fun h => ?_⟩
      rw [coord, h, map_zero, Pi.zero_apply]
    rw [← h3, (hn p).self_of_nhds, localCoord_self, mul_eq_zero, or_iff_left (hk0 p)]
    simp
  have hfin : (Function.support n).Finite := by
    refine finite_of_forall_eventually_notMem fun p => ?_
    filter_upwards [eventually_pow_mul_ne_zero (hk p).self_of_nhds.continuousAt (hk0 p) (n p),
      mem_nhdsWithin_of_mem_nhds (hn p)] with x hx hx' h3
    refine hx (hx'.symm.trans ?_)
    rw [coord, (h2 x).2 h3, map_zero, Pi.zero_apply]
  let D : M →₀ ℤ := Finsupp.ofSupportFinite (fun x => (n x : ℤ))
    (hfin.subset fun x hx => by simpa using hx)
  have hD (x : M) : D x = n x := rfl
  obtain ⟨g, hg, rfl⟩ := (exists_inclusion_eq_iff (𝓔 := 𝓛) (Z := D)).2 fun p =>
    ⟨fun _ => k p, fun _ => hk p, (hn p).mono fun x hx i => by
      rw [Subsingleton.elim i 0, hx, hD, zpow_natCast]⟩
  have h3 (x : M) : D x = 0 ↔ inclusion L (-D) 0 x (g x) ≠ 0 := by
    rw [ne_eq, h2, not_not, hD, Nat.cast_eq_zero]
  have h4 {x : M} (hx : D x = 0) : inclusion L (-D) 0 x (g x) = g x :=
    inclusion_apply_of_eq (by simp [hx]) _
  refine ⟨g, D, ⟨hg, fun p => ?_⟩, fun x => Int.natCast_nonneg _, h3, fun x hx => (h4 hx).symm⟩
  -- the value of `g` in `p` has the coordinate `k(p)`
  obtain ⟨k', h5, h6, h7⟩ := mem_sections_twist_iff.1 hg p
  have : NeBot (𝓝[≠] p) := neBot_nhdsNE_of_chartedSpace p
  have h8 : k' 0 p = k p p := by
    refine tendsto_nhds_unique (l := 𝓝[≠] p) (((h5 0).self_of_nhds.continuousAt.tendsto).mono_left
      nhdsWithin_le_nhds) ((((hk p).self_of_nhds.continuousAt.tendsto).mono_left
        nhdsWithin_le_nhds).congr' ?_)
    filter_upwards [self_mem_nhdsWithin, h7, mem_nhdsWithin_of_mem_nhds (hn p),
      mem_nhdsWithin_of_mem_nhds ((isOpen_setOf_eq_or D p).mem_nhds (.inl rfl)),
      mem_nhdsWithin_of_mem_nhds ((chartAt ℂ p).open_source.mem_nhds (mem_chart_source ℂ p))]
      with x hx h9 h10 h11 h12
    have h13 := h9 0
    rw [_root_.neg_apply, neg_neg, hD, zpow_natCast] at h13
    rw [coord, h4 (h11.resolve_left hx)] at h10
    exact mul_left_cancel₀ (pow_ne_zero _ (localCoord_ne_zero h12 hx)) (h10.symm.trans h13)
  intro h
  refine hk0 p (h8.symm.trans ((h6 0).symm.trans ?_))
  rw [coord, h, map_zero, Pi.zero_apply]

/-- A holomorphic section that is not zero has finitely many zeros. -/
theorem finite_setOf_eq_zero [CompactSpace M] [PreconnectedSpace M] {f : ∀ x, L x}
    (hf : f ∈ 𝓛.sections) (h0 : f ≠ 0) : {x | f x = 0}.Finite := by
  obtain ⟨s, D, -, -, h1, -⟩ := exists_hasDivisor_of_mem_sections hf h0
  refine D.support.finite_toSet.subset fun x hx => ?_
  exact Finsupp.mem_support_iff.2 fun h2 => (h1 x).1 h2 hx

/-- The product with the section `s`. -/
private noncomputable def mulSection (s : ∀ x, L x) (x : M) : ℂ →ₗ[ℂ] L x :=
  LinearMap.toSpanSingleton ℂ (L x) (s x)

variable {s : ∀ x, L x} {D : M →₀ ℤ}

/-- The product with `s` is a holomorphic isomorphism `O(D) → L` if `s` has the divisor `D`. -/
private theorem HasDivisor.mulSection_mem_sections (hs : 𝓛.HasDivisor s D) :
    mulSection s ∈ (((trivialLine M).twist D).hom 𝓛).sections := by
  have h1 : mulSection s ∈ ((trivialLine M).hom (𝓛.twist (-D))).sections := by
    refine mem_sections_hom_iff.2 fun x i k => ?_
    refine (mem_sections_iff_coord.1 hs.1 x k).congr_of_eventuallyEq (.of_forall fun z => ?_)
    exact congrArg (((𝓛.twist (-D)).frame x).coeff z · k) (one_smul ℂ (s z))
  have h2 := (𝓛.sameStructure_twist_twist (-D) D).1
  rw [neg_add_cancel] at h2
  exact comp_mem_sections 𝓛.sameStructure_twist_zero.1
    (comp_mem_sections h2 (mem_sections_hom_twist h1 D))

private theorem HasDivisor.bijective_mulSection (hs : 𝓛.HasDivisor s D) (x : M) :
    Function.Bijective (mulSection s x) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun c hc => (smul_eq_zero.1 hc).resolve_right (hs.2 x),
    fun v => ?_⟩
  exact exists_smul_eq_of_finrank_eq_one ((𝓛.frame x).finrank_eq (𝓛.mem_baseSet x)) (hs.2 x) v

end HolomorphicBundle

/-! ### The theorem of Riemann and Roch for line bundles -/

variable [CompactSpace M] [T2Space M] {L L' : M → Type*} [∀ x, AddCommGroup (L x)]
  [∀ x, Module ℂ (L x)] [∀ x, AddCommGroup (L' x)] [∀ x, Module ℂ (L' x)]
  {𝓛 : HolomorphicBundle (Fin 1) L} {𝓛' : HolomorphicBundle (Fin 1) L'}

omit [T2Space M] in
/-- The holomorphic functions on a compact connected Riemann surface are constant:
`h⁰(O) = 1`. -/
theorem finrank_sections_trivialLine [ConnectedSpace M] :
    finrank ℂ (trivialLine M).sections = 1 := by
  have e : (trivialLine M).sections ≃ₗ[ℂ] ℂ :=
    { toFun := fun f => f.1 (Classical.arbitrary M)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun c => ⟨fun _ => c, mem_sections_trivialLine.2 mdifferentiable_const⟩
      left_inv := fun f => Subtype.ext (funext fun x =>
        (mem_sections_trivialLine.1 f.2).apply_eq_of_compactSpace _ _)
      right_inv := fun _ => rfl }
  rw [e.finrank_eq, finrank_self]

/-- **The theorem of Riemann and Roch for divisors** on a compact connected Riemann surface `M` of
genus `g`, the number of the linearly independent holomorphic 1-forms:
`h⁰(O(D)) - h⁰(K(-D)) = 1 - g + deg D`. -/
theorem finrank_sections_twist_sub [ConnectedSpace M] (D : M →₀ ℤ) :
    (finrank ℂ ((trivialLine M).twist D).sections : ℤ) -
      finrank ℂ ((cotangentLine M).twist (-D)).sections =
        1 - finrank ℂ (holomorphicOneForms M) + D.degree := by
  have h := (SerrePair.trivialCotangent (M := M)).finrank_sections_sub D
  rw [finrank_sections_trivialLine, (cotangentSectionsEquiv M).finrank_eq] at h
  simpa using h

namespace HolomorphicBundle

variable [ConnectedSpace M]

/-- **The theorem of Riemann and Roch for a line bundle** with a meromorphic section that has the
divisor `D`: `h⁰(L) - h⁰(L') = deg D + 1 - g`, where `L'` is the partner of `L`, for example
`Hom(L, K)`. -/
theorem HasDivisor.finrank_sections_sub {s : ∀ x, L x} {D : M →₀ ℤ} (hs : 𝓛.HasDivisor s D)
    (P : SerrePair 𝓛 𝓛') : (finrank ℂ 𝓛.sections : ℤ) - finrank ℂ 𝓛'.sections =
      D.degree + 1 - finrank ℂ (holomorphicOneForms M) := by
  have h1 := hs.mulSection_mem_sections
  rw [← (sectionsEquiv h1 hs.bijective_mulSection).finrank_eq,
    (P.compIso h1 hs.bijective_mulSection).finrank_sections_eq
      (SerrePair.trivialCotangent.twist D), finrank_sections_twist_sub]
  ring

/-- **Every holomorphic line bundle has a meromorphic section** that is not zero: for a point `p`
and large `n` the bundle `L(np)` has a holomorphic section by the theorem of Riemann and Roch. -/
theorem exists_hasDivisor (𝓛 : HolomorphicBundle (Fin 1) L) : ∃ s D, 𝓛.HasDivisor s D := by
  let p : M := Classical.arbitrary M
  let n : ℤ := finrank ℂ 𝓛.homCotangent.sections + 1
  have h1 := (SerrePair.canonical 𝓛).finrank_sections_sub (Finsupp.single p n)
  have h2 : finrank ℂ (𝓛.twist (Finsupp.single p n)).sections ≠ 0 := fun h => by
    rw [h, Finsupp.degree_single, Fintype.card_fin] at h1
    lia
  have : Nontrivial (𝓛.twist (Finsupp.single p n)).sections :=
    Module.nontrivial_of_finrank_pos (Nat.pos_of_ne_zero h2)
  obtain ⟨f, hf⟩ := exists_ne (0 : (𝓛.twist (Finsupp.single p n)).sections)
  obtain ⟨s, D, hs, -⟩ := exists_hasDivisor_of_mem_sections f.2 fun h => hf (Subtype.ext h)
  refine ⟨s, D - Finsupp.single p n, ?_, hs.2⟩
  rw [neg_sub, sub_eq_add_neg, ← (𝓛.sameStructure_twist_twist _ _).sections_eq]
  exact hs.1

/-- **The degree of a line bundle**: the degree of the divisor of any meromorphic section
(`HasDivisor.degree_eq`). -/
noncomputable def degree (𝓛 : HolomorphicBundle (Fin 1) L) : ℤ :=
  𝓛.exists_hasDivisor.choose_spec.choose.degree

/-- **All meromorphic sections of a line bundle have the same degree.** -/
theorem HasDivisor.degree_eq {s : ∀ x, L x} {D : M →₀ ℤ} (hs : 𝓛.HasDivisor s D) :
    D.degree = 𝓛.degree := by
  have h1 := hs.finrank_sections_sub (SerrePair.canonical 𝓛)
  have h2 := 𝓛.exists_hasDivisor.choose_spec.choose_spec.finrank_sections_sub
    (SerrePair.canonical 𝓛)
  change _ = 𝓛.degree + 1 - _ at h2
  lia

/-- `deg L(D) = deg L + deg D`. -/
theorem degree_twist (𝓛 : HolomorphicBundle (Fin 1) L) (D : M →₀ ℤ) :
    (𝓛.twist D).degree = 𝓛.degree + D.degree := by
  obtain ⟨s, D', hs⟩ := 𝓛.exists_hasDivisor
  have h1 : (𝓛.twist D).HasDivisor s (D' + D) := by
    refine ⟨?_, hs.2⟩
    rw [(𝓛.sameStructure_twist_twist _ _).sections_eq, neg_add_rev, add_neg_cancel_left]
    exact hs.1
  rw [← h1.degree_eq, ← hs.degree_eq, map_add]

/-- **A line bundle of negative degree has no holomorphic section** except zero. -/
theorem sections_eq_bot_of_degree_neg (h : 𝓛.degree < 0) : 𝓛.sections = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun f hf => by_contra fun h0 => ?_
  obtain ⟨s, D, hs, hD, -⟩ := exists_hasDivisor_of_mem_sections hf h0
  rw [← hs.degree_eq] at h
  exact h.not_ge (Finset.sum_nonneg fun x _ => hD x)

/-- **In degree zero** a holomorphic section that is not zero has no zeros. -/
theorem ne_zero_of_degree_eq_zero (h : 𝓛.degree = 0) {f : ∀ x, L x} (hf : f ∈ 𝓛.sections)
    (h0 : f ≠ 0) (x : M) : f x ≠ 0 := by
  obtain ⟨s, D, hs, hD, h1, -⟩ := exists_hasDivisor_of_mem_sections hf h0
  rw [← hs.degree_eq] at h
  refine (h1 x).1 (by_contra fun hx => hx ?_)
  exact (Finset.sum_eq_zero_iff_of_nonneg fun x _ => hD x).1 h x (Finsupp.mem_support_iff.2 hx)

/-- **In degree zero** the space of holomorphic sections has the dimension 0 or 1. -/
theorem finrank_sections_eq_one_of_degree_eq_zero (h : 𝓛.degree = 0) (h0 : 𝓛.sections ≠ ⊥) :
    finrank ℂ 𝓛.sections = 1 := by
  obtain ⟨f, hf, hf0⟩ := (Submodule.ne_bot_iff _).1 h0
  let x : M := Classical.arbitrary M
  refine finrank_eq_one (⟨f, hf⟩ : 𝓛.sections) (fun h1 => hf0 (congrArg Subtype.val h1)) fun g => ?_
  obtain ⟨c, hc⟩ := exists_smul_eq_of_finrank_eq_one ((𝓛.frame x).finrank_eq (𝓛.mem_baseSet x))
    (ne_zero_of_degree_eq_zero h hf hf0 x) (g.1 x)
  refine ⟨c, Subtype.ext (sub_eq_zero.1 (by_contra fun h1 => ?_))⟩
  exact ne_zero_of_degree_eq_zero h (sub_mem (Submodule.smul_mem _ c hf) g.2) h1 x
    (sub_eq_zero.2 hc)

/-! ### Sections with simple zeros -/

omit [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ, ℂ) 1 M] [CompactSpace M] [T2Space M]
  [ConnectedSpace M] in
/-- If finitely many points are given and in each of them one of the sections of `V` is not zero,
then one section of `V` is not zero in all of them. -/
private theorem exists_forall_ne_zero {V : Submodule ℂ (∀ x, L x)} (h : ∀ x, ∃ f ∈ V, f x ≠ 0)
    {T : Set M} (hT : T.Finite) : ∃ f ∈ V, ∀ x ∈ T, f x ≠ 0 := by
  classical
  let N (x : M) : Subspace ℂ V := LinearMap.ker (LinearMap.proj x ∘ₗ V.subtype)
  have h1 : (⊤ : Subspace ℂ V) ∉ hT.toFinset.image N := fun h2 => by
    obtain ⟨x, -, hx⟩ := Finset.mem_image.1 h2
    obtain ⟨f, hf, hfx⟩ := h x
    exact hfx (LinearMap.mem_ker.1 (hx ▸ Submodule.mem_top : (⟨f, hf⟩ : V) ∈ N x))
  obtain ⟨f, hf⟩ := (Set.ne_univ_iff_exists_notMem _).1 (Subspace.biUnion_ne_univ_of_top_notMem h1)
  refine ⟨f.1, f.2, fun x hx h0 => hf (mem_iUnion₂.2 ⟨N x, ?_, LinearMap.mem_ker.2 h0⟩)⟩
  exact Finset.mem_image_of_mem N (hT.mem_toFinset.2 hx)

/-- The section `g` has a zero of order at least 2 in `x`. -/
private def HasDoubleZero (𝓛 : HolomorphicBundle (Fin 1) L) (g : ∀ x, L x) (x : M) : Prop :=
  ∃ n, 2 ≤ n ∧ ∃ k : M → ℂ, MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) k x ∧
    ∀ᶠ y in 𝓝 x, 𝓛.coord x g 0 y = localCoord x y ^ n * k y

omit [T2Space M] in
/-- Let `f` and `g` be holomorphic sections such that no `g - c f` is zero. Then only finitely many
points are zeros of order at least 2 of one of the sections `g - c f`. -/
private theorem finite_doubleZeros {f g : ∀ x, L x} (hf : f ∈ 𝓛.sections) (hg : g ∈ 𝓛.sections)
    (h0 : f ≠ 0) (h : ∀ c : ℂ, g - c • f ≠ 0) :
    {x | ∃ c : ℂ, 𝓛.HasDoubleZero (g - c • f) x}.Finite := by
  refine finite_of_forall_eventually_notMem fun p => ?_
  let φ := chartAt ℂ p
  have hp : p ∈ φ.source := mem_chart_source ℂ p
  let a := 𝓛.coord p f 0 ∘ φ.symm
  let b := 𝓛.coord p g 0 ∘ φ.symm
  have ha : AnalyticAt ℂ a (φ p) :=
    analyticAt_comp_chart_symm (eventually_mdifferentiableAt_coord hf p 0)
  have hb : AnalyticAt ℂ b (φ p) :=
    analyticAt_comp_chart_symm (eventually_mdifferentiableAt_coord hg p 0)
  have hφ : Tendsto φ (𝓝 p) (𝓝 (φ p)) := φ.continuousAt hp
  -- a section is zero near `x` if its coordinate is
  have key {u : ∀ x, L x} {x : M} (hx : x ∈ (𝓛.frame p).baseSet)
      (hu : ∀ᶠ y in 𝓝 x, 𝓛.coord p u 0 y = 0) : ∀ᶠ y in 𝓝 x, u y = 0 := by
    filter_upwards [𝓛.baseSet_mem_nhds hx, hu] with y hy hy'
    exact (𝓛.frame p).ext_coeff hy fun i =>
      Subsingleton.elim 0 i ▸ hy'.trans (by rw [map_zero, Pi.zero_apply])
  have ha0 : ¬ ∀ᶠ z in 𝓝 (φ p), a z = 0 := fun h1 => h0 <|
    eq_zero_of_eventually_eq_zero hf (p := p) <| key (𝓛.mem_baseSet p) <| by
      filter_upwards [hφ.eventually h1, φ.open_source.mem_nhds hp] with x hx hx'
      simpa only [a, Function.comp_apply, φ.left_inv hx'] using hx
  rcases (((ha.mul hb.deriv).sub (hb.mul ha.deriv))).eventually_eq_zero_or_eventually_ne_zero with
    h1 | h1
  · -- the determinant is zero near `p`
    exfalso
    obtain ⟨z, ⟨hz, hz'⟩, c, hc⟩ := exists_eventually_eq_mul ha hb ha0 h1
      ((φ.isOpen_inter_preimage_symm (𝓛.frame p).isOpen_baseSet).mem_nhds
        ⟨φ.map_source hp, by simpa [φ.left_inv hp] using 𝓛.mem_baseSet p⟩)
    refine h c (eq_zero_of_eventually_eq_zero (sub_mem hg (Submodule.smul_mem _ c hf))
      (p := φ.symm z) (key hz' ?_))
    have h2 : Tendsto φ (𝓝 (φ.symm z)) (𝓝 z) := by
      have h3 : Tendsto φ (𝓝 (φ.symm z)) (𝓝 (φ (φ.symm z))) := φ.continuousAt (φ.map_target hz)
      rwa [φ.right_inv hz] at h3
    filter_upwards [h2.eventually hc, φ.open_source.mem_nhds (φ.map_target hz)] with y hy hy'
    simp only [a, b, Function.comp_apply, φ.left_inv hy'] at hy
    change (𝓛.frame p).coeff y (g y - c • f y) 0 = 0
    rw [map_sub, map_smul]
    exact sub_eq_zero.2 hy
  · -- the determinant is not zero near `p`
    have h2 : ∀ᶠ x in 𝓝[≠] p, a (φ x) * deriv b (φ x) - b (φ x) * deriv a (φ x) ≠ 0 := by
      rw [eventually_nhdsWithin_iff] at h1 ⊢
      filter_upwards [hφ.eventually h1, φ.open_source.mem_nhds hp] with x hx hx' hxp
      exact hx fun h3 => hxp (φ.injOn hx' hp h3)
    filter_upwards [h2, mem_nhdsWithin_of_mem_nhds (φ.open_source.mem_nhds hp),
      mem_nhdsWithin_of_mem_nhds (𝓛.baseSet_mem_nhds (𝓛.mem_baseSet p)),
      mem_nhdsWithin_of_mem_nhds (hφ.eventually ha.eventually_analyticAt),
      mem_nhdsWithin_of_mem_nhds (hφ.eventually hb.eventually_analyticAt)]
      with x hx hxs hxb hxa hxb'
    rintro ⟨c, n, hn, k, hk, h3⟩
    have h4 : ∀ᶠ y in 𝓝 x, 𝓛.coord p (g - c • f) 0 y =
        localCoord x y ^ n * (𝓛.change p x 0 0 y * k y) := by
      filter_upwards [h3, 𝓛.coord_eventuallyEq p (𝓛.mem_baseSet x) (g - c • f) 0] with y hy hy'
      rw [hy', Fin.sum_univ_one, hy]
      ring
    have h5 := deriv_eq_zero_of_eq_pow_mul hxs
      ((𝓛.mdifferentiableAt_change hxb (𝓛.mem_baseSet x) 0 0).mul hk) hn h4
    have h6 : 𝓛.coord p (g - c • f) 0 ∘ φ.symm = fun z => b z - c * a z := funext fun z => by
      change (𝓛.frame p).coeff _ (g _ - c • f _) 0 = _
      rw [map_sub, map_smul]
      rfl
    have h7 : b (φ x) - c * a (φ x) = 0 := by
      rw [← congrFun h6 (φ x), Function.comp_apply, φ.left_inv hxs, h4.self_of_nhds,
        localCoord_self, zero_pow (by lia), zero_mul]
    have h8 : deriv b (φ x) - c * deriv a (φ x) = 0 :=
      ((h6 ▸ h5).unique (hxb'.differentiableAt.hasDerivAt.sub
        (hxa.differentiableAt.hasDerivAt.const_mul c))).symm
    exact hx (by linear_combination a (φ x) * h8 - deriv a (φ x) * h7)

/-- **A section with simple zeros.** Let `V` be a space of holomorphic sections of a line bundle
that have no common zero, and let `S` be a finite set of points. Then there is a section `f` in `V`
that has only simple zeros and no zero in `S`: its divisor `D` has the values 0 and 1 only. -/
theorem exists_simple_zeros {V : Submodule ℂ (∀ x, L x)} (hV : V ≤ 𝓛.sections)
    (h : ∀ x, ∃ f ∈ V, f x ≠ 0) {S : Set M} (hS : S.Finite) :
    ∃ f ∈ V, (∀ x ∈ S, f x ≠ 0) ∧ ∃ s D, 𝓛.HasDivisor s D ∧ 0 ≤ D ∧ (∀ x, D x ≤ 1) ∧
      (∀ x, D x = 0 ↔ f x ≠ 0) ∧ ∀ x, D x = 0 → s x = f x := by
  by_cases hz : ∃ f ∈ V, ∀ x, f x ≠ 0
  · obtain ⟨f, hf, h1⟩ := hz
    obtain ⟨s, D, hs, hD, h2, h3⟩ := exists_hasDivisor_of_mem_sections (hV hf)
      fun h0 => h1 (Classical.arbitrary M) (congrFun h0 _)
    exact ⟨f, hf, fun x _ => h1 x, s, D, hs, hD, fun x => by simp [(h2 x).2 (h1 x)], h2, h3⟩
  push Not at hz
  obtain ⟨f, hf, hfx⟩ := h (Classical.arbitrary M)
  have hf0 : f ≠ 0 := fun h0 => hfx (congrFun h0 _)
  obtain ⟨x₀, hx₀⟩ := hz f hf
  obtain ⟨g, hg, hgT⟩ := exists_forall_ne_zero h ((finite_setOf_eq_zero (hV hf) hf0).union hS)
  have h1 (c : ℂ) : (g - c • f) x₀ ≠ 0 := by
    change g x₀ - c • f x₀ ≠ 0
    rw [hx₀, smul_zero, sub_zero]
    exact hgT x₀ (.inl hx₀)
  have h2 := finite_doubleZeros (hV hf) (hV hg) hf0 fun c h0 => h1 c (congrFun h0 x₀)
  -- the values of `c` that must be avoided
  have h3 : {c : ℂ | ∃ x ∈ {x | ∃ c : ℂ, 𝓛.HasDoubleZero (g - c • f) x} ∪ S,
      (g - c • f) x = 0}.Finite := by
    refine ((h2.union hS).biUnion (t := fun x => {c : ℂ | (g - c • f) x = 0})
      fun x hx => Set.Subsingleton.finite fun c hc c' hc' => ?_).subset fun c hc => by
        obtain ⟨x, hx, hc⟩ := hc
        exact mem_iUnion₂.2 ⟨x, hx, hc⟩
    have h4 : g x = c • f x := sub_eq_zero.1 hc
    have h5 : g x = c' • f x := sub_eq_zero.1 hc'
    by_cases hx0 : f x = 0
    · exact absurd (h4.trans (by rw [hx0, smul_zero])) (hgT x (.inl hx0))
    · exact smul_left_injective ℂ hx0 (h4.symm.trans h5)
  obtain ⟨c, hc⟩ := h3.infinite_compl.nonempty
  have h4 : ∀ x ∈ {x | ∃ c : ℂ, 𝓛.HasDoubleZero (g - c • f) x} ∪ S, (g - c • f) x ≠ 0 :=
    fun x hx h0 => hc ⟨x, hx, h0⟩
  have hmem : g - c • f ∈ V := sub_mem hg (Submodule.smul_mem _ c hf)
  obtain ⟨s, D, hs, hD, h5, h6⟩ := exists_hasDivisor_of_mem_sections (hV hmem)
    fun h0 => h1 c (congrFun h0 x₀)
  refine ⟨g - c • f, hmem, fun x hx => h4 x (.inr hx), s, D, hs, hD, fun x => ?_, h5, h6⟩
  by_contra hx
  have h7 : (g - c • f) x = 0 := by_contra fun h0 => by
    have := (h5 x).2 h0
    lia
  refine h4 x (.inl ⟨c, ?_⟩) h7
  have h8 : (fun x => inclusion L (-D) 0 x (s x)) = g - c • f := funext fun y => by
    by_cases hy : D y = 0
    · rw [inclusion_apply_of_eq (by simp [hy]), h6 y hy]
    · rw [inclusion_apply_of_ne (by simpa using hy)]
      exact (by_contra fun h0 => hy ((h5 y).2 fun h9 => h0 h9.symm))
  obtain ⟨k, hk, h9⟩ := exists_inclusion_eq_iff.1 ⟨s, hs.1, h8⟩ x
  refine ⟨(D x).toNat, by lia, k 0, (hk 0).self_of_nhds, h9.mono fun y hy => ?_⟩
  rw [hy 0, ← zpow_natCast, Int.toNat_of_nonneg (hD x)]

end HolomorphicBundle

namespace SerrePair

variable [ConnectedSpace M] (P : SerrePair 𝓛 𝓛')

include P in
/-- **The theorem of Riemann and Roch for a line bundle** `L` on a compact connected Riemann surface
of genus `g`: `h⁰(L) - h⁰(L') = deg L + 1 - g`, where `L'` is the partner of `L`, for example
`Hom(L, K)`. -/
theorem finrank_sections_sub_eq_degree : (finrank ℂ 𝓛.sections : ℤ) - finrank ℂ 𝓛'.sections =
    𝓛.degree + 1 - finrank ℂ (holomorphicOneForms M) := by
  obtain ⟨s, D, hs⟩ := 𝓛.exists_hasDivisor
  rw [← hs.degree_eq, hs.finrank_sections_sub P]

include P in
/-- **The degrees of `L` and of its partner** `L'` have the sum `2g - 2`. -/
theorem degree_add_degree :
    𝓛.degree + 𝓛'.degree = 2 * finrank ℂ (holomorphicOneForms M) - 2 := by
  have h1 := P.finrank_sections_sub_eq_degree
  have h2 := P.symm.finrank_sections_sub_eq_degree
  lia

include P in
/-- **Above the degree `2g - 2`** the number of holomorphic sections is `deg L + 1 - g`. -/
theorem finrank_sections_of_lt_degree (h : 2 * (finrank ℂ (holomorphicOneForms M) : ℤ) - 2 <
    𝓛.degree) : (finrank ℂ 𝓛.sections : ℤ) = 𝓛.degree + 1 - finrank ℂ (holomorphicOneForms M) := by
  have h1 : 𝓛'.sections = ⊥ := HolomorphicBundle.sections_eq_bot_of_degree_neg <| by
    have := P.degree_add_degree
    lia
  have h2 := P.finrank_sections_sub_eq_degree
  rwa [h1, finrank_bot, Nat.cast_zero, sub_zero] at h2

end SerrePair

variable {G : M → Type*} [∀ x, AddCommGroup (G x)] [∀ x, Module ℂ (G x)]
  {𝓖 : HolomorphicBundle (Fin 1) G} [ConnectedSpace M]

namespace HolomorphicBundle

/-! ### The degree of isomorphic bundles and of `Hom(L, G)` -/

/-- Isomorphic line bundles have the same degree. -/
theorem degree_eq_of_bijective {A : ∀ x, L x →ₗ[ℂ] G x} (hA : A ∈ (𝓛.hom 𝓖).sections)
    (h : ∀ x, Function.Bijective (A x)) : 𝓛.degree = 𝓖.degree := by
  have h1 := ((SerrePair.canonical 𝓖).compIso hA h).finrank_sections_sub_eq_degree
  have h2 := (SerrePair.canonical 𝓖).finrank_sections_sub_eq_degree
  rw [(sectionsEquiv hA h).finrank_eq] at h1
  lia

/-- **`deg Hom(L, G) = deg G - deg L`** for line bundles. -/
theorem degree_hom (𝓛 : HolomorphicBundle (Fin 1) L) (𝓖 : HolomorphicBundle (Fin 1) G)
    (e : Fin 1 × Fin 1 ≃ Fin 1) : ((𝓛.hom 𝓖).reindex e).degree = 𝓖.degree - 𝓛.degree := by
  obtain ⟨s, D, hs⟩ := 𝓛.exists_hasDivisor
  -- the map `B ↦ B s` is an isomorphism `Hom(L, G) → G(-D)`
  have h1 : (fun x => LinearMap.applyₗ (s x)) ∈
      (((𝓛.hom 𝓖).reindex e).hom (𝓖.twist (-D))).sections := by
    refine mem_sections_hom_iff.2 fun x i k => ?_
    refine (mem_sections_iff_coord.1 hs.1 x 0).congr_of_eventuallyEq ?_
    filter_upwards [𝓛.baseSet_mem_nhds (𝓛.mem_baseSet x),
      ((𝓛.hom 𝓖).reindex e).baseSet_mem_nhds (((𝓛.hom 𝓖).reindex e).mem_baseSet x)] with z hz hz'
    refine congrArg (twistFactor (-D) x z * ·) ?_
    refine (coeff_hom_apply (𝓔 := 𝓛) (𝓖 := 𝓖) hz
      ((((𝓛.hom 𝓖).reindex e).frame x).vec i z) (s z) k).trans ?_
    have h2 := (((𝓛.hom 𝓖).reindex e).frame x).coeff_vec_apply hz' (e (k, 0)) i
    rw [ite_eq_left (Subsingleton.elim _ _)] at h2
    rw [Fin.sum_univ_one]
    refine (congrArg (· * _) ?_).trans (one_mul _)
    refine Eq.trans ?_ h2
    exact congrArg (((𝓛.hom 𝓖).frame x).coeff z _) (e.symm_apply_apply _).symm
  have h2 (x : M) : Function.Bijective (LinearMap.applyₗ (s x) : (L x →ₗ[ℂ] G x) →ₗ[ℂ] G x) := by
    have := (𝓖.frame x).finiteDimensional (𝓖.mem_baseSet x)
    have h3 := (𝓖.frame x).finrank_eq (𝓖.mem_baseSet x)
    have h4 := (((𝓛.hom 𝓖).reindex e).frame x).finrank_eq (((𝓛.hom 𝓖).reindex e).mem_baseSet x)
    have := (((𝓛.hom 𝓖).reindex e).frame x).finiteDimensional
      (((𝓛.hom 𝓖).reindex e).mem_baseSet x)
    have h5 : Function.Injective (LinearMap.applyₗ (s x) : (L x →ₗ[ℂ] G x) →ₗ[ℂ] G x) := by
      refine (injective_iff_map_eq_zero _).2 fun B hB => LinearMap.ext fun v => ?_
      obtain ⟨c, rfl⟩ := exists_smul_eq_of_finrank_eq_one
        ((𝓛.frame x).finrank_eq (𝓛.mem_baseSet x)) (hs.2 x) v
      rw [map_smul, show B (s x) = 0 from hB, smul_zero, LinearMap.zero_apply]
    exact ⟨h5, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (h4.trans h3.symm)).1 h5⟩
  rw [degree_eq_of_bijective h1 h2, degree_twist, map_neg, hs.degree_eq, sub_eq_add_neg]

end HolomorphicBundle

/-! ### The degrees of the bundles `O`, `K`, `T` and `K²` -/

variable (M) in
/-- The degree of the trivial line bundle `O` is 0. -/
@[simp]
theorem degree_trivialLine : (trivialLine M).degree = 0 := by
  have h : (trivialLine M).HasDivisor (fun _ => 1) 0 := by
    refine ⟨?_, fun _ => one_ne_zero⟩
    rw [neg_zero, (trivialLine M).sameStructure_twist_zero.sections_eq]
    exact mem_sections_trivialLine.2 mdifferentiable_const
  rw [← h.degree_eq, map_zero]

/-- **`deg O(D) = deg D`.** -/
@[simp]
theorem degree_trivialLine_twist (D : M →₀ ℤ) : ((trivialLine M).twist D).degree = D.degree := by
  rw [HolomorphicBundle.degree_twist, degree_trivialLine, zero_add]

variable (M) in
/-- **The degree of the cotangent bundle is `2g - 2`.** -/
theorem degree_cotangentLine :
    (cotangentLine M).degree = 2 * finrank ℂ (holomorphicOneForms M) - 2 := by
  have h := (SerrePair.trivialCotangent (M := M)).degree_add_degree
  rwa [degree_trivialLine, zero_add] at h

variable (M) in
/-- **The degree of the tangent bundle is `2 - 2g`**, the Euler number of the surface. -/
theorem degree_tangentLine :
    (tangentLine M).degree = 2 - 2 * finrank ℂ (holomorphicOneForms M) := by
  have h := (tangentLine M).degree_hom (trivialLine M) (Equiv.uniqueProd (Fin 1) (Fin 1))
  have h1 := degree_cotangentLine M
  rw [degree_trivialLine] at h
  change (cotangentLine M).degree = _ at h
  lia

variable (M) in
/-- The degree of `K²` is `4g - 4`. -/
theorem degree_quadraticLine :
    (quadraticLine M).degree = 4 * finrank ℂ (holomorphicOneForms M) - 4 := by
  have h := (SerrePair.tangentQuadratic M).degree_add_degree
  have h1 := degree_tangentLine M
  lia

/-! ### Bundles without base points -/

namespace HolomorphicBundle

/-- **A line bundle of degree at least `2g` has no base points**: in every point one of its
holomorphic sections is not zero. -/
theorem exists_apply_ne_zero_of_le_degree
    (h : 2 * (finrank ℂ (holomorphicOneForms M) : ℤ) ≤ 𝓛.degree) (p : M) :
    ∃ f ∈ 𝓛.sections, f p ≠ 0 := by
  by_contra! h0
  have h1 : LinearMap.range (𝓛.evalSection p) = ⊥ :=
    LinearMap.range_eq_bot.2 (LinearMap.ext fun f => h0 f.1 f.2)
  have h2 := finrank_sections_twist_neg_single (𝓔 := 𝓛) p
  have h3 := (SerrePair.canonical 𝓛).finrank_sections_of_lt_degree (by lia)
  have h4 := (SerrePair.canonical (𝓛.twist (-Finsupp.single p 1))).finrank_sections_of_lt_degree
    (by rw [degree_twist, map_neg, Finsupp.degree_single]; lia)
  rw [degree_twist, map_neg, Finsupp.degree_single] at h4
  rw [h1, finrank_bot] at h2
  lia

/-- A holomorphic section with simple zeros has as many zeros as the degree of the bundle. -/
theorem HasDivisor.ncard_eq_degree {f s : ∀ x, L x} {D : M →₀ ℤ} (hs : 𝓛.HasDivisor s D)
    (h0 : 0 ≤ D) (h1 : ∀ x, D x ≤ 1) (h : ∀ x, D x = 0 ↔ f x ≠ 0) :
    ({x | f x = 0}.ncard : ℤ) = 𝓛.degree := by
  have h2 : {x | f x = 0} = (D.support : Set M) := by
    ext x
    rw [mem_ofPred_eq, Finset.mem_coe, Finsupp.mem_support_iff, ne_eq, h x, not_not]
  rw [h2, ncard_coe_finset, ← hs.degree_eq, Finsupp.degree, Finset.card_eq_sum_ones, Nat.cast_sum]
  refine Finset.sum_congr rfl fun x hx => ?_
  have h3 := Finsupp.mem_support_iff.1 hx
  have h4 : 0 ≤ D x := h0 x
  have h5 := h1 x
  lia

end HolomorphicBundle

end RiemannSurface
