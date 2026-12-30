/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Hodge.LineBundle
import Geomlib.Hodge.SerreDualityExamples
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-!
# Examples for the theorem of Riemann and Roch

Let `M` be a compact connected Riemann surface of genus `g = dim H⁰(K)`.

* **The trivial bundle of rank `r`**: `h⁰ = r`, `h¹ = r g`, and `h⁰ - h¹ = r (1 - g)`.
* **Quadratic differentials**: `h⁰(K²) = 3g - 3` for `g ≥ 2`
  (`RiemannSurface.finrank_sections_quadraticLine`), and for those that vanish on a divisor `Z`
  `h⁰(K²(-Z)) = 3g - 3 - deg Z + h⁰(T(Z))`. In genus 0 there are none, and the space of the
  holomorphic vector fields has dimension 3; for `g ≥ 2` there is no holomorphic vector field.
* `RiemannSurface.exists_cotangentLine_apply_ne_zero`: **for `g ≥ 1` the holomorphic 1-forms have no
  common zero.**
* Sections with simple zeros, none of them in a given finite set
  (`HolomorphicBundle.exists_simple_zeros`): a holomorphic 1-form with `2g - 2` zeros for `g ≥ 1`,
  and a quadratic differential with `4g - 4` zeros for `g ≥ 2`.
* **The torus `ℂ / Λ`**: the functions with a pole of order at most `n ≥ 1` in one point are a space
  of dimension `n` (`HodgeExamples.finrank_sections_twist_complexTorus`). There is a function with a
  double pole and two different simple zeros.
-/

open Set Filter Module
open scoped Manifold Topology RiemannSurface

namespace RiemannSurface

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ, ℂ) 1 M]
  [CompactSpace M] [T2Space M] [ConnectedSpace M]

/-! ### Trivial bundles -/

section trivialBundle

variable (M) (κ : Type*) [Fintype κ] [DecidableEq κ]

/-- **The theorem of Riemann and Roch for the trivial bundle of rank `r`**:
`h⁰ - h¹ = r (1 - g)`. -/
theorem finrank_sections_trivialBundle_sub :
    (finrank ℂ (trivialBundle M κ).sections : ℤ) - finrank ℂ (trivialBundle M κ).CohomologyOne =
      Fintype.card κ * (1 - finrank ℂ (holomorphicOneForms M)) := by
  rw [HodgeExamples.finrank_sections_trivialBundle,
    HodgeExamples.finrank_cohomologyOne_trivialBundle]
  push_cast
  ring

end trivialBundle

/-! ### Quadratic differentials -/

/-- **The quadratic differentials that vanish on `Z`**:
`h⁰(K²(-Z)) = 3g - 3 - deg Z + h⁰(T(Z))`. -/
theorem finrank_sections_quadraticLine_twist_neg (Z : M →₀ ℤ) :
    (finrank ℂ ((quadraticLine M).twist (-Z)).sections : ℤ) =
      3 * finrank ℂ (holomorphicOneForms M) - 3 - Z.degree +
        finrank ℂ ((tangentLine M).twist Z).sections := by
  have h := ((SerrePair.tangentQuadratic M).twist Z).finrank_sections_sub_eq_degree
  rw [HolomorphicBundle.degree_twist, degree_tangentLine] at h
  lia

/-- **The number of the holomorphic quadratic differentials is `3g - 3`** for `g ≥ 2`. -/
theorem finrank_sections_quadraticLine (hg : 2 ≤ finrank ℂ (holomorphicOneForms M)) :
    finrank ℂ (quadraticLine M).sections = 3 * finrank ℂ (holomorphicOneForms M) - 3 := by
  have h := (SerrePair.tangentQuadratic M).symm.finrank_sections_of_lt_degree (by
    rw [degree_quadraticLine]
    lia)
  rw [degree_quadraticLine] at h
  lia

/-- On the torus, and for every surface of genus 1, `h⁰(K²) = h⁰(T)`. -/
example (hg : finrank ℂ (holomorphicOneForms M) = 1) :
    finrank ℂ (quadraticLine M).sections = finrank ℂ (tangentLine M).sections := by
  have h := (SerrePair.tangentQuadratic M).finrank_sections_sub_eq_degree
  rw [degree_tangentLine] at h
  lia

/-- For `g ≥ 2` there is no holomorphic vector field except zero. -/
theorem sections_tangentLine_eq_bot (hg : 2 ≤ finrank ℂ (holomorphicOneForms M)) :
    (tangentLine M).sections = ⊥ :=
  HolomorphicBundle.sections_eq_bot_of_degree_neg (by
    rw [degree_tangentLine]
    lia)

/-- In genus 0 there are three independent holomorphic vector fields, and no quadratic
differentials. -/
theorem finrank_sections_tangentLine_of_eq_zero (hg : finrank ℂ (holomorphicOneForms M) = 0) :
    finrank ℂ (tangentLine M).sections = 3 ∧ (quadraticLine M).sections = ⊥ := by
  have h := (SerrePair.tangentQuadratic M).finrank_sections_of_lt_degree (by
    rw [degree_tangentLine]
    lia)
  rw [degree_tangentLine] at h
  refine ⟨by lia, HolomorphicBundle.sections_eq_bot_of_degree_neg ?_⟩
  rw [degree_quadraticLine]
  lia

/-- **A quadratic differential with `4g - 4` simple zeros**, none of them in a given finite set, for
`g ≥ 2`. -/
theorem exists_quadraticLine_simple_zeros (hg : 2 ≤ finrank ℂ (holomorphicOneForms M)) {S : Set M}
    (hS : S.Finite) : ∃ f ∈ (quadraticLine M).sections, (∀ x ∈ S, f x ≠ 0) ∧
      {x | f x = 0}.ncard = 4 * finrank ℂ (holomorphicOneForms M) - 4 := by
  obtain ⟨f, hf, h1, s, D, hs, h0, h2, h3, -⟩ := HolomorphicBundle.exists_simple_zeros le_rfl
    (HolomorphicBundle.exists_apply_ne_zero_of_le_degree (𝓛 := quadraticLine M) (by
      rw [degree_quadraticLine]
      lia)) hS
  have h4 := hs.ncard_eq_degree h0 h2 h3
  rw [degree_quadraticLine] at h4
  exact ⟨f, hf, h1, by lia⟩

/-! ### The holomorphic 1-forms have no common zero -/

omit [CompactSpace M] [ConnectedSpace M] in
/-- The product of a section of `O(D)` with a section of `E(-D)` is a section of `E`. -/
theorem HolomorphicBundle.smul_mem_sections {ι : Type*} [Fintype ι] [DecidableEq ι]
    {E : M → Type*} [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)] {𝓔 : HolomorphicBundle ι E}
    {D : M →₀ ℤ} {f : M → ℂ} {w : ∀ x, E x} (hf : f ∈ ((trivialLine M).twist D).sections)
    (hw : w ∈ (𝓔.twist (-D)).sections) : (fun x => f x • w x) ∈ 𝓔.sections := by
  refine mem_sections_iff_coord.2 fun q i => ?_
  refine ((mem_sections_iff_coord.1 hf q 0).mul
    (mem_sections_iff_coord.1 hw q i)).congr_of_eventuallyEq ?_
  filter_upwards [(chartAt ℂ q).open_source.mem_nhds (mem_chart_source ℂ q)] with x hx
  rw [Pi.mul_apply, coord_twist, coord_twist, twistFactor_neg, mul_mul_mul_comm,
    mul_inv_cancel₀ (twistFactor_ne_zero hx), one_mul]
  change (𝓔.frame q).coeff x (f x • w x) i = f x * _
  rw [map_smul]
  rfl

/-- Let all holomorphic sections of the line bundle `L` be zero in `p`, and let there be one that is
not the zero section. Then all sections `f` of `O(p)` are constant outside of `p`: the product with
`f` maps the space of sections of `L` to itself, so it has an eigenvector `ω`, and `f ω = c ω` gives
`f = c`. -/
private theorem exists_eq_const_of_forall_apply_eq_zero {L : M → Type*} [∀ x, AddCommGroup (L x)]
    [∀ x, Module ℂ (L x)] {𝓛 : HolomorphicBundle (Fin 1) L} {p : M} (h : 𝓛.sections ≠ ⊥)
    (h0 : ∀ ω ∈ 𝓛.sections, ω p = 0) {f e : M → ℂ}
    (hf : f ∈ ((trivialLine M).twist (Finsupp.single p 1)).sections)
    (he : e ∈ ((trivialLine M).twist (Finsupp.single p 1)).sections) (he' : ∀ x ≠ p, e x = 1) :
    ∃ c : ℂ, c • e = f := by
  let V := (𝓛.twist (-Finsupp.single p 1)).sections
  -- every section of `L` is one of `L(-p)`
  let j : V →ₗ[ℂ] ∀ x, L x :=
    (LinearMap.pi fun x => HolomorphicBundle.inclusion L (-Finsupp.single p 1) 0 x ∘ₗ
      LinearMap.proj x) ∘ₗ V.subtype
  have hj (w : V) : j w ∈ 𝓛.sections := by
    rw [← 𝓛.sameStructure_twist_zero.sections_eq]
    exact HolomorphicBundle.hom_apply_mem_sections (𝓛.inclusion_mem_sections (by simp)) w.2
  have hj' : Function.Bijective (j.codRestrict 𝓛.sections hj) := by
    refine ⟨(injective_iff_map_eq_zero _).2 fun w hw => Subtype.ext
      (HolomorphicBundle.eq_zero_of_inclusion_eq_zero w.2 (congrFun (congrArg Subtype.val hw))),
      fun ω => ?_⟩
    obtain ⟨w, hw, h1⟩ :=
      (HolomorphicBundle.exists_inclusion_single_eq_iff ω.2 p).2 (h0 ω.1 ω.2)
    exact ⟨⟨w, hw⟩, Subtype.ext h1⟩
  let J := LinearEquiv.ofBijective _ hj'
  -- an eigenvector of the product with `f`
  let T : V →ₗ[ℂ] 𝓛.sections :=
    { toFun := fun w => ⟨fun x => f x • w.1 x, HolomorphicBundle.smul_mem_sections hf w.2⟩
      map_add' := fun _ _ => Subtype.ext (funext fun _ => smul_add _ _ _)
      map_smul' := fun c w => Subtype.ext (funext fun x => smul_comm (f x) c (w.1 x)) }
  have : Nontrivial 𝓛.sections := Submodule.nontrivial_iff_ne_bot.2 h
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue (T ∘ₗ (J.symm : 𝓛.sections →ₗ[ℂ] V))
  obtain ⟨ω, hω⟩ := hc.exists_hasEigenvector
  obtain ⟨w, rfl⟩ := J.surjective ω
  have h2 (x : M) : f x • w.1 x = c • (J w).1 x := by
    have h3 := congrFun (congrArg Subtype.val hω.apply_eq_smul) x
    change f x • (J.symm (J w)).1 x = _ at h3
    rwa [J.symm_apply_apply] at h3
  have hw : w.1 ≠ 0 := fun h => hω.2 (by rw [show w = 0 from Subtype.ext h, map_zero])
  refine ⟨c, by_contra fun h1 => ?_⟩
  -- a point in which neither `c - f` nor `ω` is zero
  have hfin := (HolomorphicBundle.finite_setOf_eq_zero (sub_mem (Submodule.smul_mem _ c he) hf)
    (sub_ne_zero.2 h1)).union (HolomorphicBundle.finite_setOf_eq_zero w.2 hw)
  have := neBot_nhdsNE_of_chartedSpace p
  have h3 := (hfin.sdiff (t := {p})).isClosed.isOpen_compl.mem_nhds
    (show p ∈ _ from fun h => h.2 rfl)
  obtain ⟨x, hx, hxp⟩ := (𝓝[≠] p).nonempty_of_mem
    (inter_mem (mem_nhdsWithin_of_mem_nhds h3) self_mem_nhdsWithin)
  have h4 : (J w).1 x = w.1 x := HolomorphicBundle.inclusion_apply_of_eq
    (by simp [Finsupp.single_eq_of_ne hxp]) _
  have h5 : (c * e x - f x) • w.1 x = 0 := by
    rw [he' x hxp, mul_one, sub_smul, h2 x, h4, sub_self]
  exact hx ⟨smul_eq_zero.1 h5, hxp⟩

/-- **For `g ≥ 1` the holomorphic 1-forms have no common zero.** If all of them were zero in `p`,
then `O(p)` would have a section that is not constant, by the theorem of Riemann and Roch. -/
theorem exists_cotangentLine_apply_ne_zero (hg : finrank ℂ (holomorphicOneForms M) ≠ 0) (p : M) :
    ∃ ω ∈ (cotangentLine M).sections, ω p ≠ 0 := by
  by_contra! h0
  have h1 := HolomorphicBundle.finrank_sections_twist_neg_single (𝓔 := cotangentLine M) p
  have h2 := finrank_sections_twist_sub (Finsupp.single p (1 : ℤ))
  have h3 := (cotangentSectionsEquiv M).finrank_eq
  rw [LinearMap.range_eq_bot.2 (LinearMap.ext fun f => h0 f.1 f.2), finrank_bot] at h1
  rw [Finsupp.degree_single] at h2
  let e : ((trivialLine M).twist (Finsupp.single p 1)).sections :=
    ⟨fun x => HolomorphicBundle.inclusion (fun _ : M => ℂ) 0 (Finsupp.single p 1) x 1,
      HolomorphicBundle.hom_apply_mem_sections (f := fun _ => 1)
        ((trivialLine M).inclusion_mem_sections (by simp)) (by
          rw [(trivialLine M).sameStructure_twist_zero.sections_eq]
          exact mem_sections_trivialLine.2 mdifferentiable_const)⟩
  have h4 : (cotangentLine M).sections ≠ ⊥ := fun h => hg (by rw [← h3, h, finrank_bot])
  have h5 := finrank_le_one e fun f => by
    obtain ⟨c, hc⟩ := exists_eq_const_of_forall_apply_eq_zero h4 h0 f.2 e.2
      fun x hx => HolomorphicBundle.inclusion_apply_of_eq (Finsupp.single_eq_of_ne hx).symm _
    exact ⟨c, Subtype.ext hc⟩
  lia

/-- **A holomorphic 1-form with `2g - 2` simple zeros**, none of them in a given finite set, for
`g ≥ 1`. The zeros are simple, since their number is the degree of `K`. -/
theorem exists_cotangentLine_simple_zeros (hg : finrank ℂ (holomorphicOneForms M) ≠ 0) {S : Set M}
    (hS : S.Finite) : ∃ ω ∈ (cotangentLine M).sections, ω ≠ 0 ∧ (∀ x ∈ S, ω x ≠ 0) ∧
      {x | ω x = 0}.ncard = 2 * finrank ℂ (holomorphicOneForms M) - 2 := by
  obtain ⟨p⟩ : Nonempty M := inferInstance
  obtain ⟨ω, hω, h1, s, D, hs, h0, h2, h3, -⟩ := HolomorphicBundle.exists_simple_zeros le_rfl
    (exists_cotangentLine_apply_ne_zero hg) (hS.insert p)
  have h4 := hs.ncard_eq_degree h0 h2 h3
  rw [degree_cotangentLine] at h4
  exact ⟨ω, hω, fun h => h1 p (mem_insert p S) (congrFun h p),
    fun x hx => h1 x (mem_insert_of_mem p hx), by lia⟩

end RiemannSurface

namespace HodgeExamples

open RiemannSurface

variable (Λ : Submodule ℤ ℂ) [DiscreteTopology Λ] [IsZLattice ℝ Λ]

/-! ### The complex torus -/

/-- **The functions on the torus with a pole of order at most `n` in `p`** are a space of dimension
`n`, for `n ≥ 1`. For `n = 1` these are the constant functions; for `n = 2` there is a function with
a double pole, such as that of Weierstrass. -/
theorem finrank_sections_twist_complexTorus (p : ComplexTorus Λ) {n : ℕ} (hn : n ≠ 0) :
    finrank ℂ ((trivialLine (ComplexTorus Λ)).twist (Finsupp.single p (n : ℤ))).sections = n := by
  have h := (SerrePair.trivialCotangent.twist
    (Finsupp.single p (n : ℤ))).finrank_sections_of_lt_degree (by
      rw [degree_trivialLine_twist, Finsupp.degree_single,
        finrank_holomorphicOneForms_complexTorus]
      lia)
  rw [degree_trivialLine_twist, Finsupp.degree_single, finrank_holomorphicOneForms_complexTorus]
    at h
  lia

/-- **A function on the torus with a double pole in `p` and two different simple zeros** outside of
a given finite set `S`: as a section of `O(2p)` its value in `p`, the coefficient of `z ^ (-2)`, is
not zero. -/
theorem exists_two_simple_zeros_complexTorus (p : ComplexTorus Λ) {S : Set (ComplexTorus Λ)}
    (hS : S.Finite) :
    ∃ f ∈ ((trivialLine (ComplexTorus Λ)).twist (Finsupp.single p 2)).sections, f p ≠ 0 ∧
      (∀ x ∈ S, f x ≠ 0) ∧ {x | f x = 0}.ncard = 2 := by
  obtain ⟨f, hf, h1, s, D, hs, h0, h2, h3, -⟩ := HolomorphicBundle.exists_simple_zeros le_rfl
    (HolomorphicBundle.exists_apply_ne_zero_of_le_degree
      (𝓛 := (trivialLine (ComplexTorus Λ)).twist (Finsupp.single p 2)) (by
        rw [degree_trivialLine_twist, Finsupp.degree_single,
          finrank_holomorphicOneForms_complexTorus]
        lia)) (hS.insert p)
  have h4 := hs.ncard_eq_degree h0 h2 h3
  rw [degree_trivialLine_twist, Finsupp.degree_single] at h4
  exact ⟨f, hf, h1 p (mem_insert p S), fun x hx => h1 x (mem_insert_of_mem p hx), by lia⟩

end HodgeExamples
