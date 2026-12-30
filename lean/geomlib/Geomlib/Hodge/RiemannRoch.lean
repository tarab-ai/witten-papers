/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Hodge.SerreDuality
import Geomlib.Manifold.Residue

/-!
# The theorem of Riemann and Roch for the bundles `E(D)`

Let `E` be a holomorphic vector bundle of rank `r` on a compact Riemann surface `M`, let `E'` be its
partner with the pairing `P : E × E' → K` (`RiemannSurface.SerrePair`), and let `D` be a divisor.
The holomorphic sections of `E(D)` are the meromorphic sections of `E` with poles of order at most
`D` (`Geomlib.Manifold.DivisorTwist`). The surface need not be connected.

* `SerrePair.finrank_sections_sub`: **the theorem of Riemann and Roch**,
  `h⁰(E(D)) - h⁰(E'(-D)) = h⁰(E) - h⁰(E') + r deg D`.
* `HolomorphicBundle.finrank_sections_sub_cohomologyOne`: the same with the first cohomology,
  `h⁰(E(D)) - h¹(E(D)) = h⁰(E) - h¹(E) + r deg D`.

**The proof** adds one point `p` to the divisor at a time.

* `SerrePair.integral_wedge_dbar_twist_single`: **the residue.** For a smooth section `f` of `E(p)`
  that is holomorphic near `p`, and a holomorphic section `w` of `E'`, the integral
  `∫ P(∂̄f ∧ w)` is `-2πi P(f(p), w(p))`.
* `SerrePair.exists_mem_sections_twist_single_iff`: so **a vector `v` of the fibre at `p` is the
  value of a holomorphic section of `E(p)` if and only if it is orthogonal to the values `w(p)`** of
  the holomorphic sections `w` of `E'`. For "if" take a smooth section `s` of `E(p)` with
  `s(p) = v`, holomorphic near `p`. By Serre duality the equation `∂̄f = ∂̄s` has a smooth solution
  `f` in `E`, and `s - f`, with the value `v` in `p`, is the section.
* `HolomorphicBundle.finrank_sections_twist_neg_single`: `h⁰(E(-p))` is `h⁰(E)` minus the dimension
  of the space of the values in `p`. This is applied to `E'` and to `E(p)`.
-/

open Set Filter Module
open scoped Manifold Topology RiemannSurface

local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace RiemannSurface

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ, ℂ) 1 M]
  {ι ι' : Type*} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
  {E E' : M → Type*} [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
  [∀ x, AddCommGroup (E' x)] [∀ x, Module ℂ (E' x)]

namespace HolomorphicBundle

/-! ### The values of the holomorphic sections in a point -/

/-- **The step of one point**: `h⁰(E(-p))` is `h⁰(E)` minus the dimension of the space of the values
in `p`. -/
theorem finrank_sections_twist_neg_single [T1Space M] {𝓔 : HolomorphicBundle ι E}
    [FiniteDimensional ℂ 𝓔.sections] (p : M) :
    finrank ℂ (𝓔.twist (-Finsupp.single p 1)).sections +
      finrank ℂ (LinearMap.range (𝓔.evalSection p)) = finrank ℂ 𝓔.sections := by
  let S := (𝓔.twist (-Finsupp.single p 1)).sections
  let L : (∀ x, E x) →ₗ[ℂ] ∀ x, E x :=
    LinearMap.pi fun x => inclusion E (-Finsupp.single p 1) 0 x ∘ₗ LinearMap.proj x
  have h1 : Function.Injective (L ∘ₗ S.subtype) := (injective_iff_map_eq_zero _).2 fun g hg =>
    Subtype.ext (eq_zero_of_inclusion_eq_zero g.2 (congrFun hg))
  have h2 : LinearMap.range (L ∘ₗ S.subtype) =
      (LinearMap.ker (𝓔.evalSection p)).map 𝓔.sections.subtype := by
    ext f
    constructor
    · rintro ⟨g, rfl⟩
      have h3 : L g.1 ∈ 𝓔.sections := by
        rw [← 𝓔.sameStructure_twist_zero.sections_eq]
        exact hom_apply_mem_sections (𝓔.inclusion_mem_sections (by simp)) g.2
      exact ⟨⟨_, h3⟩, (exists_inclusion_single_eq_iff h3 p).1 ⟨g.1, g.2, rfl⟩, rfl⟩
    · rintro ⟨f, hf, rfl⟩
      obtain ⟨g, hg, h4⟩ := (exists_inclusion_single_eq_iff f.2 p).2 hf
      exact ⟨⟨g, hg⟩, h4⟩
  rw [← LinearMap.finrank_range_add_finrank_ker (𝓔.evalSection p), add_comm,
    ← Submodule.finrank_map_subtype_eq 𝓔.sections, ← h2, LinearMap.finrank_range_of_inj h1]

end HolomorphicBundle

namespace SerrePair

open HolomorphicBundle

variable {𝓔 : HolomorphicBundle ι E} {𝓔' : HolomorphicBundle ι' E'} [CompactSpace M] [T2Space M]
  (P : SerrePair 𝓔 𝓔')

/-! ### The residue of a section of `E(p)` -/

/-- The case of the form `∂̄χ ⊗ f`, where `f` is holomorphic near `p` as a section of `E(p)`. -/
private theorem integral_wedge_tensor {p : M} {χ : M → ℂ}
    (hχ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ χ) (h1 : ∀ᶠ x in 𝓝 p, χ x = 1) {U : Set M} (hU : IsOpen U)
    (hU' : U ⊆ ((𝓔.twist (Finsupp.single p 1)).frame p).baseSet) (hs : tsupport χ ⊆ U)
    {f : ∀ x, E x} (hf : ∀ i, MDifferentiableOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ)
      ((𝓔.twist (Finsupp.single p 1)).coord p f i) U) {w : ∀ x, E' x} (hw : w ∈ 𝓔'.sections) :
    integral (P.wedge (tensor (dbar χ) f) w) =
      -(2 * Real.pi * Complex.I) * P.pair p (f p) (w p) (tangentOne p) := by
  let u (x : M) : TangentSpace 𝓘(ℂ, ℂ) x →ₗ[ℂ] ℂ := P.pair x (f x) (w x)
  let v (x : M) := (P.pair x).flip (w x)
  have hv : v ∈ 𝓔.homCotangent.sections := hom_apply_mem_sections P.flip_mem_sections hw
  let k (x : M) : ℂ :=
    ∑ i, (𝓔.twist (Finsupp.single p 1)).coord p f i x * 𝓔.homCotangent.coord p v i x
  have hU1 : U ⊆ (chartAt ℂ p).source := fun x hx => (hU' hx).1.2
  have hp : p ∈ U := hs (subset_tsupport χ (by simp [h1.self_of_nhds]))
  -- `P(f, w)` is `(k / z) dz` outside of `p`, and `k dz` in `p`
  have h2 (x : M) (hx : x ∈ U) (c : ℂ) (hc : twistFactor (Finsupp.single p 1) p x = c) :
      (cotangentLine M).coord p u 0 x = c⁻¹ * k x := by
    rw [coord_cotangentLine]
    change P.pair x (f x) (w x) _ = _
    conv_lhs => rw [← ((𝓔.twist (Finsupp.single p 1)).frame p).sum_coeff x (hU' hx) (f x)]
    rw [map_sum, LinearMap.sum_apply, LinearMap.sum_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [twist_vec, hc, map_smul, map_smul, LinearMap.smul_apply, LinearMap.smul_apply,
      LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, mul_left_comm]
    rfl
  have h3 : k p = P.pair p (f p) (w p) (tangentOne p) := by
    have h4 := h2 p hp 1 (twistFactor_self _ p)
    rw [coord_cotangentLine_self, inv_one, one_mul] at h4
    exact h4.symm
  have h5 : P.wedge (tensor (dbar χ) f) w =
      RiemannSurface.wedge (dbar χ) fun x => toOneForm (u x) :=
    funext fun x => by
      have h6 : RiemannSurface.wedge (dbar χ) (fun x => toOneForm (u x)) x =
          ((dbar χ x ![(1 : ℂ)] * u x (tangentOne x)) •
            ContinuousAlternatingMap.wedgeOne dzbar dz : ℂ [⋀^Fin 2]→L[ℝ] ℂ) :=
        (congrArg (fun α : ℂ [⋀^Fin 1]→L[ℝ] ℂ => ContinuousAlternatingMap.wedgeOne (V := ℂ) α
          (toOneForm (u x))) ((isZeroOne_dbar χ).eq_smul_dzbar x)).trans
            (wedgeOne_smul_dzbar_smul_dz _ _)
      refine Eq.trans (congrArg (· • ContinuousAlternatingMap.wedgeOne dzbar dz) ?_) h6.symm
      rw [tensor_apply_one, map_smul, LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul]
  rw [h5, ← h3]
  refine integral_dbar_wedge_div (IsManifold.chart_mem_maximalAtlas p) hU hU1 hχ h1 hs ?_ ?_
  · refine fun x hx => (mdifferentiableAt_sum Finset.univ fun i _ =>
      ((hf i).mdifferentiableAt (hU.mem_nhds hx)).mul
        (mdifferentiableAt_of_mem_sections hv ?_ i)).mdifferentiableWithinAt
    refine ⟨(hU' hx).1.1, ?_⟩
    rw [cotangentLine_baseSet]
    exact hU1 hx
  · intro x hx hxp
    rw [toOneForm_eq_smul_mpullbackForm p u (hU1 hx), h2 x hx (localCoord p x)
      (by rw [twistFactor_of_ne hxp, Finsupp.single_eq_same, zpow_one]), localCoord, mul_comm,
      div_eq_mul_inv]

/-- **The residue of a section of `E(p)`.** Let `f` be a smooth section of `E(p)`, holomorphic near
`p`. Then `∫ P(∂̄f ∧ w) = -2πi P(f(p), w(p))` for all holomorphic sections `w` of `E'`. -/
theorem integral_wedge_dbar_twist_single {p : M} {f : ∀ x, E x}
    (hf : (𝓔.twist (Finsupp.single p 1)).IsSmooth f)
    (h0 : ∀ᶠ x in 𝓝 p, (𝓔.twist (Finsupp.single p 1)).dbar f x = 0) {w : ∀ x, E' x}
    (hw : w ∈ 𝓔'.sections) : integral (P.wedge ((𝓔.twist (Finsupp.single p 1)).dbar f) w) =
      -(2 * Real.pi * Complex.I) * P.pair p (f p) (w p) (tangentOne p) := by
  let G := 𝓔.twist (Finsupp.single p 1)
  have hD {x : M} (hx : Finsupp.single p (1 : ℤ) x ≠ 0) : x = p := by
    by_contra h
    exact hx (Finsupp.single_eq_of_ne h)
  obtain ⟨U, hU, hUo, hpU⟩ := eventually_nhds_iff.1
    (h0.and (G.baseSet_mem_nhds (G.mem_baseSet p)))
  obtain ⟨χ, h1, h2, h3⟩ := exists_contMDiff_eventually_eq_one (hUo.mem_nhds hpU)
  -- the part of `f` that is zero near `p` is a section of `E`
  let g : ∀ x, E x := fun x => f x - χ x • f x
  have hg : G.IsSmooth g := hf.sub (hf.smul h1)
  have hg0 : ∀ᶠ x in 𝓝 p, g x = 0 := h2.mono fun x hx => by
    rw [show g x = f x - χ x • f x from rfl, hx, one_smul, sub_self]
  have hg' : 𝓔.IsSmooth g := hg.of_twist fun x hx => hD hx ▸ hg0
  have h4 (x : M) : G.dbar g x = 𝓔.dbar g x := by
    by_cases hx : Finsupp.single p (1 : ℤ) x = 0
    · exact dbar_twist_of_eq_zero hx g
    · obtain rfl := hD hx
      have h5 (𝓖 : HolomorphicBundle ι E) : 𝓖.dbar g x = 0 :=
        (HolomorphicBundle.dbar_congr (f' := 0) hg0).trans (dbar_eq_zero (zero_mem _) x)
      rw [h5, h5]
  -- the other part has the form `∂̄χ ⊗ f`
  have h5 : IsSmoothForm 𝓔 (tensor (RiemannSurface.dbar χ) f) := by
    refine (hf.tensor (isZeroOne_dbar χ) (contMDiffFormOn_dbar_of_isOpen isOpen_univ
      h1.contMDiffOn)).of_twist fun x hx => ?_
    obtain rfl := hD hx
    filter_upwards [h2.eventually_nhds] with z hz
    refine zeroOneForm_ext ?_
    rw [tensor_apply_one, RiemannSurface.dbar_congr (f' := fun _ => 1) hz, dbar_const,
      _root_.zero_apply, zero_smul, LinearMap.zero_apply]
  have h6 : G.dbar f = tensor (RiemannSurface.dbar χ) f + 𝓔.dbar g := by
    funext x
    have h7 : χ x • G.dbar f x = 0 := by
      by_cases hx : x ∈ U
      · rw [(hU x hx).1, smul_zero]
      · rw [image_eq_zero_of_notMem_tsupport fun h => hx (h3 h), zero_smul]
    have h8 := congrFun (dbar_smul_eq h1 hf) x
    rw [Pi.add_apply, h7, zero_add] at h8
    rw [Pi.add_apply, ← h4, dbar_sub hf (hf.smul h1), h8, add_sub_cancel]
  have h7 (i : ι) : MDifferentiableOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (G.coord p f i) U := fun x hx => by
    obtain ⟨h8, h9⟩ := hU x hx
    refine ((dbar_eq_zero_iff (hf.mdifferentiableAt h9 i)).1 ?_).mdifferentiableWithinAt
    rw [← coordForm_dbar hf h9]
    refine (congrArg (· • dzbar) ?_).trans (zero_smul ℂ _)
    rw [h8, LinearMap.zero_apply, map_zero, Pi.zero_apply]
  change integral (P.wedge (G.dbar f) w) = _
  rw [h6, integral_wedge_add_left h5 hg'.dbar (isSmooth_of_mem_sections hw),
    integral_wedge_dbar_of_mem_sections hg' hw, add_zero]
  exact P.integral_wedge_tensor h1 h2 hUo (fun x hx => (hU x hx).2) h3 h7 hw

/-! ### The theorem -/

/-- **The values in `p` of the sections of `E(p)`** are the vectors that are orthogonal to the
values in `p` of the sections of `E'`. -/
theorem exists_mem_sections_twist_single_iff (p : M) (v : E p) :
    (∃ f ∈ (𝓔.twist (Finsupp.single p 1)).sections, f p = v) ↔
      ∀ w ∈ 𝓔'.sections, P.pair p v (w p) = 0 := by
  let G := 𝓔.twist (Finsupp.single p 1)
  have h0 : (0 : M →₀ ℤ) ≤ Finsupp.single p 1 := by simp
  constructor
  · rintro ⟨f, hf, rfl⟩ w hw
    have h1 := P.integral_wedge_dbar_twist_single (isSmooth_of_mem_sections hf)
      (.of_forall (dbar_eq_zero hf)) hw
    rw [(mem_sections_iff.1 hf).2, ← zero_smul ℂ (0 : ZeroOneForm E), integral_wedge_smul_left,
      zero_mul, eq_comm, mul_eq_zero] at h1
    exact linearMap_ext_tangentOne (h1.resolve_left (by simp [Real.pi_ne_zero]))
  intro h
  obtain ⟨s, hs, hs0, rfl⟩ : ∃ s, G.IsSmooth s ∧ (∀ᶠ x in 𝓝 p, G.dbar s x = 0) ∧ s p = v :=
    G.exists_isSmooth_dbar_eq_zero p v
  have h1 : 𝓔.IsSmoothForm (G.dbar s) := hs.dbar.of_twist fun x hx => by
    obtain rfl : x = p := by
      by_contra h
      exact hx (Finsupp.single_eq_of_ne h)
    exact hs0
  obtain ⟨f, hf, hfs⟩ := (P.exists_dbar_eq_iff h1).2 fun w hw => by
    rw [P.integral_wedge_dbar_twist_single hs hs0 hw, h w hw, LinearMap.zero_apply, mul_zero]
  refine ⟨fun x => s x - inclusion E 0 (Finsupp.single p 1) x (f x),
    mem_sections_iff.2 ⟨hs.sub (hf.inclusion_zero h0), funext fun x => ?_⟩, ?_⟩
  · rw [dbar_sub hs (hf.inclusion_zero h0), dbar_inclusion_zero h0 hf, hfs]
    refine sub_eq_zero.2 (LinearMap.ext fun t => Eq.symm ?_)
    rw [LinearMap.comp_apply]
    by_cases hx : x = p
    · subst hx
      rw [hs0.self_of_nhds, LinearMap.zero_apply, map_zero]
    · exact inclusion_apply_of_eq (Finsupp.single_eq_of_ne hx).symm _
  · exact (congrArg (s p - ·) (inclusion_apply_of_ne (by simp) _)).trans (sub_zero _)

include P in
/-- The case of one point: `h⁰(E(p)) - h⁰(E'(-p)) = h⁰(E) - h⁰(E') + r`. -/
private theorem finrank_sections_sub_single (p : M) :
    (finrank ℂ (𝓔.twist (Finsupp.single p 1)).sections : ℤ) -
      finrank ℂ (𝓔'.twist (-Finsupp.single p 1)).sections =
        finrank ℂ 𝓔.sections - finrank ℂ 𝓔'.sections + Fintype.card ι := by
  have := (𝓔.frame p).finiteDimensional (𝓔.mem_baseSet p)
  have := (𝓔'.frame p).finiteDimensional (𝓔'.mem_baseSet p)
  have h1 := finrank_sections_twist_neg_single (𝓔 := 𝓔') p
  have h2 := finrank_sections_twist_neg_single (𝓔 := 𝓔.twist (Finsupp.single p 1)) p
  rw [(𝓔.sameStructure_twist_twist _ _).sections_eq, add_neg_cancel,
    𝓔.sameStructure_twist_zero.sections_eq] at h2
  -- the values of the sections of `E(p)` are orthogonal to the values of the sections of `E'`
  let B : E' p →ₗ[ℂ] Module.Dual ℂ (E p) :=
    (LinearMap.applyₗ (tangentOne p)).compRight ℂ ∘ₗ (P.pair p).flip
  have hB : Function.Injective B := (injective_iff_map_eq_zero _).2 fun v' h =>
    P.right_injective p v' fun v => linearMap_ext_tangentOne (LinearMap.congr_fun h v)
  let V := (LinearMap.range (𝓔'.evalSection p)).map B
  have h3 : LinearMap.range ((𝓔.twist (Finsupp.single p 1)).evalSection p) =
      V.dualCoannihilator := by
    ext v
    rw [Submodule.mem_dualCoannihilator]
    refine Iff.trans ⟨?_, ?_⟩ ((P.exists_mem_sections_twist_single_iff p v).trans ⟨?_, ?_⟩)
    · rintro ⟨f, hf⟩
      exact ⟨f.1, f.2, hf⟩
    · rintro ⟨f, hf, h⟩
      exact ⟨⟨f, hf⟩, h⟩
    · rintro h _ ⟨_, ⟨w, rfl⟩, rfl⟩
      exact LinearMap.congr_fun (h w.1 w.2) (tangentOne p)
    · exact fun h w hw => linearMap_ext_tangentOne (h _ ⟨_, ⟨⟨w, hw⟩, rfl⟩, rfl⟩)
  have h4 := Subspace.finrank_add_finrank_dualCoannihilator_eq V
  rw [← h3, ← (Submodule.equivMapOfInjective B hB _).finrank_eq,
    (𝓔.frame p).finrank_eq (𝓔.mem_baseSet p)] at h4
  omega

include P in
/-- **The theorem of Riemann and Roch for the bundles `E(D)`**, where `E` is a holomorphic vector
bundle of rank `r` and `E'` its partner: `h⁰(E(D)) - h⁰(E'(-D)) = h⁰(E) - h⁰(E') + r deg D`. -/
theorem finrank_sections_sub (D : M →₀ ℤ) :
    (finrank ℂ (𝓔.twist D).sections : ℤ) - finrank ℂ (𝓔'.twist (-D)).sections =
      finrank ℂ 𝓔.sections - finrank ℂ 𝓔'.sections + Fintype.card ι * D.degree := by
  let Q (D : M →₀ ℤ) : Prop := (finrank ℂ (𝓔.twist D).sections : ℤ) -
    finrank ℂ (𝓔'.twist (-D)).sections =
      finrank ℂ 𝓔.sections - finrank ℂ 𝓔'.sections + Fintype.card ι * D.degree
  have step (D : M →₀ ℤ) (p : M) : Q D ↔ Q (D + Finsupp.single p 1) := by
    have h1 := (P.twist D).finrank_sections_sub_single p
    rw [(𝓔.sameStructure_twist_twist _ _).sections_eq,
      (𝓔'.sameStructure_twist_twist _ _).sections_eq, ← neg_add] at h1
    have h2 : (D + Finsupp.single p 1).degree = D.degree + 1 := by simp
    simp only [Q, h1, h2, mul_add, mul_one]
    constructor <;> intro h <;> linarith
  have h1 (D : M →₀ ℤ) (p : M) (n : ℤ) : Q D → Q (Finsupp.single p n + D) := by
    intro h
    induction n using Int.induction_on with
    | zero => simpa using h
    | succ n ih =>
      rw [Finsupp.single_add, add_right_comm]
      exact (step _ p).1 ih
    | pred n ih =>
      refine (step _ p).2 ?_
      rwa [add_right_comm, ← Finsupp.single_add, sub_add_cancel]
  change Q D
  induction D using Finsupp.induction with
  | zero =>
    change (finrank ℂ (𝓔.twist 0).sections : ℤ) - finrank ℂ (𝓔'.twist (-0)).sections = _
    rw [neg_zero, 𝓔.sameStructure_twist_zero.sections_eq,
      𝓔'.sameStructure_twist_zero.sections_eq, map_zero, mul_zero, add_zero]
  | single_add p n D _ _ ih => exact h1 D p n ih

end SerrePair

/-- **The theorem of Riemann and Roch for the bundles `E(D)`**, with the first cohomology:
`h⁰(E(D)) - h¹(E(D)) = h⁰(E) - h¹(E) + r deg D`, where `r` is the rank of `E`. -/
theorem HolomorphicBundle.finrank_sections_sub_cohomologyOne [CompactSpace M] [T2Space M]
    (𝓔 : HolomorphicBundle ι E) (D : M →₀ ℤ) :
    (finrank ℂ (𝓔.twist D).sections : ℤ) - finrank ℂ (𝓔.twist D).CohomologyOne =
      finrank ℂ 𝓔.sections - finrank ℂ 𝓔.CohomologyOne + Fintype.card ι * D.degree := by
  rw [((SerrePair.canonical 𝓔).twist D).finrank_cohomologyOne,
    (SerrePair.canonical 𝓔).finrank_cohomologyOne]
  exact (SerrePair.canonical 𝓔).finrank_sections_sub D

end RiemannSurface
