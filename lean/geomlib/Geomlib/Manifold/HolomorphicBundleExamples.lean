/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Manifold.ComplexTorus
import Geomlib.Manifold.SerrePair

/-!
# Holomorphic vector bundles, examples

These examples check the signs and the constants in the definitions of `E(D)` and of the pairing for
Serre duality.

* `HolomorphicBundleExamples.zpow_mem_sections`: on `ℂ` the function `z ^ (-n)` is a holomorphic
  section of `O(n [0])`. So `O([0])` has the section `1 / z`, and `O(-[0])` has the section `z`.
* `HolomorphicBundleExamples.tendsto_of_mem_sections`: the value of a section `f` of `O(n [0])` in
  `0` is the limit of `zⁿ f(z)`. So `1 / z`, as a section of `O([0])`, has the value `1` in `0`
  (`eq_one_of_inv_mem_sections`), and `1 / z²` is not a section of `O([0])`
  (`zpow_neg_two_notMem_sections`).
* `HolomorphicBundleExamples.sections_twist_neg_single_eq_bot`: `H⁰(O(-p)) = 0` on a compact
  connected Riemann surface, for example on a complex torus.
* `HolomorphicBundleExamples.wedge_dbar_conj`: `P(∂̄f ∧ dz) = d(f dz)` for `f = z̄`, computed on
  both sides: on the vectors `1`, `i` the value is `2i`.
* `HolomorphicBundleExamples.smul_dz_mem_sections_iff`: on `ℂ` the form `g dz` is a holomorphic
  section of `K` if and only if the function `g` is holomorphic. The proof uses only the pairing of
  `ℂ` and `K`.
-/

open Set Filter Module RiemannSurface HolomorphicBundle
open scoped Manifold Topology RiemannSurface

namespace HolomorphicBundleExamples

/-! ### The bundles `O(n [0])` on `ℂ` -/

private theorem localCoord_complex (p x : ℂ) : localCoord p x = x - p := rfl

/-- **`z ^ (-n)`, with the value `1` in `0`, is a holomorphic section of `O(n [0])`.** -/
theorem zpow_mem_sections (n : ℤ) : (fun z : ℂ => if z = 0 then (1 : ℂ) else z ^ (-n)) ∈
    ((trivialLine ℂ).twist (Finsupp.single 0 n)).sections := by
  refine mem_sections_twist_iff.2 fun p => ?_
  by_cases hp : p = 0
  · subst hp
    refine ⟨fun _ _ => 1, fun _ => .of_forall fun x => mdifferentiableAt_const,
      fun _ => ite_eq_left rfl, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with x hx _
    refine (ite_eq_right hx).trans ?_
    rw [localCoord_complex, sub_zero, Finsupp.single_eq_same, mul_one]
  · refine ⟨fun _ z => z ^ (-n), fun _ => ?_, fun _ => ite_eq_right hp, ?_⟩
    · filter_upwards [isOpen_ne.mem_nhds hp] with x hx
      exact (differentiableAt_id.zpow (.inl hx)).mdifferentiableAt
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_ne.mem_nhds hp)] with x hx _
      refine (ite_eq_right hx).trans ?_
      rw [Finsupp.single_eq_of_ne hp, neg_zero, zpow_zero, one_mul]

/-- **The value in `0` of a section `f` of `O(n [0])` is the limit of `zⁿ f(z)`.** -/
theorem tendsto_of_mem_sections {n : ℤ} {f : ℂ → ℂ}
    (hf : f ∈ ((trivialLine ℂ).twist (Finsupp.single 0 n)).sections) :
    Tendsto (fun z => z ^ n * f z) (𝓝[≠] 0) (𝓝 (f 0)) := by
  obtain ⟨k, h1, h2, h3⟩ := mem_sections_twist_iff.1 hf 0
  have h4 : f 0 = k 0 0 := h2 0
  rw [h4]
  refine Tendsto.congr' ?_
    ((h1 0).self_of_nhds.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  filter_upwards [h3, self_mem_nhdsWithin] with z hz hz0
  have h5 : f z = _ := hz 0
  rw [h5, localCoord_complex, sub_zero, Finsupp.single_eq_same, ← mul_assoc, ← zpow_add₀ hz0,
    add_neg_cancel, zpow_zero, one_mul]

/-- The function `1 / z` with the value `c` in `0` is a section of `O([0])` only for `c = 1`. -/
theorem eq_one_of_inv_mem_sections {c : ℂ} (h : (fun z : ℂ => if z = 0 then c else z⁻¹) ∈
    ((trivialLine ℂ).twist (Finsupp.single 0 1)).sections) : c = 1 := by
  have h1 := tendsto_of_mem_sections h
  rw [ite_eq_left rfl] at h1
  refine tendsto_nhds_unique h1 (tendsto_const_nhds.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with z (hz : z ≠ 0)
  rw [ite_eq_right hz, zpow_one, mul_inv_cancel₀ hz]

/-- **`1 / z²` is not a section of `O([0])`**, for any value `c` in `0`. -/
theorem zpow_neg_two_notMem_sections (c : ℂ) : (fun z : ℂ => if z = 0 then c else z ^ (-2 : ℤ)) ∉
    ((trivialLine ℂ).twist (Finsupp.single 0 1)).sections := fun h => by
  have h1 := (tendsto_id.mono_left nhdsWithin_le_nhds).mul (tendsto_of_mem_sections h)
  refine zero_ne_one (tendsto_nhds_unique (zero_mul (_ : ℂ) ▸ h1) (tendsto_const_nhds.congr' ?_))
  filter_upwards [self_mem_nhdsWithin] with z (hz : z ≠ 0)
  rw [ite_eq_right hz, id, ← mul_assoc]
  field_simp

/-! ### Compact surfaces -/

/-- **`H⁰(O(-p)) = 0`** on a compact connected Riemann surface: a holomorphic function is constant,
and here it has a zero. -/
theorem sections_twist_neg_single_eq_bot {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℂ, ℂ) 1 M] [CompactSpace M] [ConnectedSpace M] [T1Space M] (p : M) :
    ((trivialLine M).twist (-Finsupp.single p 1)).sections = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun f hf => eq_zero_of_inclusion_eq_zero (D' := 0) hf ?_
  have h0 : -Finsupp.single p (1 : ℤ) ≤ 0 := by simp
  have h1 := hom_apply_mem_sections (inclusion_mem_sections (trivialLine M) h0) hf
  rw [(sameStructure_twist_zero (trivialLine M)).sections_eq] at h1
  have h2 := (exists_inclusion_single_eq_iff h1 p).1 ⟨f, hf, rfl⟩
  obtain ⟨c, hc⟩ := (mem_sections_trivialLine.1 h1).exists_eq_const_of_compactSpace
  exact fun x => (congrFun hc x).trans ((congrFun hc p).symm.trans h2)

/-- The case of a complex torus. -/
example (Λ : Submodule ℤ ℂ) [DiscreteTopology Λ] [IsZLattice ℝ Λ] (p : ComplexTorus Λ) :
    ((trivialLine (ComplexTorus Λ)).twist (-Finsupp.single p 1)).sections = ⊥ :=
  sections_twist_neg_single_eq_bot p

/-! ### The factor `2i` -/

/-- `(dz̄ ∧ dz)(1, i) = 2i`. -/
theorem wedgeOne_dzbar_dz_apply :
    ContinuousAlternatingMap.wedgeOne dzbar dz ![(1 : ℂ), Complex.I] = 2 * Complex.I := by
  rw [ContinuousAlternatingMap.wedgeOne_apply]
  simp only [dz_apply, dzbar_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, map_one, Complex.conj_I]
  ring

/-- `d(z̄ dz)(1, i) = 2i`, from the definition of the exterior derivative. -/
theorem extDeriv_conj_smul_dz (x : ℂ) :
    extDeriv (fun z : ℂ => starRingEnd ℂ z • dz) x ![(1 : ℂ), Complex.I] = 2 * Complex.I := by
  have h : HasFDerivAt (fun z : ℂ => starRingEnd ℂ z • dz)
      (Complex.conjCLE.toContinuousLinearMap.smulRight dz) x :=
    Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.smul_const dz
  rw [extDeriv, h.fderiv, ContinuousAlternatingMap.alternatizeUncurryFin_apply, Fin.sum_univ_two]
  change (-1 : ℤ) ^ 0 • (starRingEnd ℂ 1 * Complex.I) +
    (-1 : ℤ) ^ 1 • (starRingEnd ℂ Complex.I * 1) = 2 * Complex.I
  simp [two_mul]

/-- `∂̄(z̄)` has the value `1` on the vector `1`. -/
theorem dbar_conj (x : ℂ) :
    (trivialLine ℂ).dbar (fun z => starRingEnd ℂ z) x (tangentOne x) = (1 : ℂ) := by
  have h : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun z : ℂ => starRingEnd ℂ z) x =
      Complex.conjCLE.toContinuousLinearMap :=
    mfderiv_eq_fderiv.trans Complex.conjCLE.toContinuousLinearMap.fderiv
  have key (L : ℂ →L[ℝ] ℂ) (hL : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun z : ℂ => starRingEnd ℂ z) x = L) :
      RiemannSurface.dbar (fun z : ℂ => starRingEnd ℂ z) x ![(1 : ℂ)] =
        2⁻¹ * (L 1 + Complex.I * L (Complex.I * 1)) := by
    subst hL
    exact dbar_apply _ _ _
  refine (dbar_trivialLine (fun z : ℂ => starRingEnd ℂ z) x).trans ((key _ h).trans ?_)
  change (2⁻¹ : ℂ) * (starRingEnd ℂ 1 + Complex.I * starRingEnd ℂ (Complex.I * 1)) = 1
  rw [map_one, mul_one, Complex.conj_I, mul_neg, Complex.I_mul_I]
  norm_num

/-- **`P(∂̄f ∧ dz) = d(f dz)`** for `f = z̄`, where the right side is computed from the definition
of the exterior derivative. The value of both sides on the vectors `1`, `i` is `2i`. -/
theorem wedge_dbar_conj (x : ℂ) :
    (SerrePair.trivialCotangent (M := ℂ)).wedge ((trivialLine ℂ).dbar fun z => starRingEnd ℂ z)
      (fun _ => (LinearMap.id : ℂ →ₗ[ℂ] ℂ)) x ![(1 : ℂ), Complex.I] =
        extDeriv (fun z : ℂ => starRingEnd ℂ z • dz) x ![(1 : ℂ), Complex.I] := by
  rw [extDeriv_conj_smul_dz, ← wedgeOne_dzbar_dz_apply]
  refine (congrArg (· * ContinuousAlternatingMap.wedgeOne dzbar dz ![(1 : ℂ), Complex.I])
    (?_ : _ = (1 : ℂ))).trans (one_mul _)
  exact (mul_one _).trans (dbar_conj x)

/-! ### The pairing determines the partner -/

/-- **On `ℂ` the form `g dz` is a holomorphic section of `K` if and only if `g` is holomorphic.**
Example for `SerrePair.mem_sections_iff_pair`, with the pairing of `ℂ` and `K`. -/
theorem smul_dz_mem_sections_iff {g : ℂ → ℂ} :
    (fun z => g z • (LinearMap.id : ℂ →ₗ[ℂ] ℂ)) ∈ (cotangentLine ℂ).sections ↔
      Differentiable ℂ g := by
  have h1 (x : ℂ) : (fun z => SerrePair.trivialCotangent.pair z (((trivialLine ℂ).frame x).vec 0 z)
      (g z • (LinearMap.id : ℂ →ₗ[ℂ] ℂ)) (((tangentLine ℂ).frame x).vec 0 z)) = g := by
    funext z
    have h2 : ((tangentLine ℂ).frame x).vec 0 z = (1 : ℂ) :=
      (one_mul (M := ℂ) _).symm.trans ((tangentLine_vec x (mem_univ z) 0 1).symm.trans
        (DFunLike.congr_fun (mfderiv_id (I := 𝓘(ℝ, ℂ)) (x := z)) (1 : ℂ)))
    refine (one_mul _).trans ((congrArg (g z * ·) h2).trans (mul_one _))
  refine SerrePair.trivialCotangent.mem_sections_iff_pair.trans
    (forall_congr' fun x => ⟨fun h => ?_, fun h i => ?_⟩)
  · have h2 := h 0
    rw [h1] at h2
    exact h2.differentiableAt
  · rw [Subsingleton.elim i 0, h1]
    exact h.mdifferentiableAt

/-- **Example** for `SerrePair.sameStructure`. Let `𝓛` be a holomorphic structure on the family of
the cotangent spaces such that the product of functions with elements of `𝓛` is holomorphic. Then
the holomorphic sections of `𝓛` are the holomorphic 1-forms. -/
example {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ, ℂ) 1 M] {κ : Type*}
    [Fintype κ] [DecidableEq κ]
    {𝓛 : HolomorphicBundle κ fun x : M => TangentSpace 𝓘(ℂ, ℂ) x →ₗ[ℂ] ℂ}
    (P : SerrePair (trivialLine M) 𝓛) (h : P.pair = SerrePair.trivialCotangent.pair)
    {u : ∀ x : M, TangentSpace 𝓘(ℂ, ℂ) x →ₗ[ℂ] ℂ} :
    u ∈ 𝓛.sections ↔ IsHolomorphicOneForm fun x => toOneForm (u x) := by
  rw [← (SerrePair.trivialCotangent.sameStructure P h).sections_eq, mem_sections_cotangentLine]

end HolomorphicBundleExamples
