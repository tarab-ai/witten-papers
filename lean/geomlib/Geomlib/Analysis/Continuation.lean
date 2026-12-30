/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.ImplicitFunction.ProdDomain
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

/-!
# Continuation methods

Two theorems which carry the solvability of an equation along a connected set of parameters.

## Main results

* `ContinuousLinearMap.isInvertible_of_norm_le_of_surjective`: a surjective operator with
  `‖x‖ ≤ C ‖A x‖` is invertible.
* `ContinuousLinearMap.isInvertible_of_continuous_of_norm_le`: the **method of continuity** for a
  family of linear operators with a common bound `‖x‖ ≤ C ‖A t x‖`.
* `ContinuousLinearMap.isInvertible_of_norm_le_of_dual`: an operator with such a bound is invertible
  if its transpose is injective.
* `exists_zero_of_isCompact_zeros`, `existsUnique_zero_of_isCompact_zeros`: **continuation** for the
  zeros of a nonlinear family `F (t, x)`, `t ∈ [0, 1]`, if at each zero `F` is strictly
  differentiable in `(t, x)` with an invertible partial derivative in `x`, and the set of all zeros
  is compact.
-/

open Set Filter Metric
open scoped Topology

/-! ### Linear operators -/

namespace ContinuousLinearMap

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y] {A : X →L[ℝ] Y} {C : ℝ}

theorem injective_of_norm_le (hC : ∀ x, ‖x‖ ≤ C * ‖A x‖) : Function.Injective A := by
  refine (injective_iff_map_eq_zero A).2 fun x hx => norm_le_zero_iff.1 ?_
  simpa [hx] using hC x

/-- A surjective operator with `‖x‖ ≤ C ‖A x‖` is invertible. No completeness is needed. -/
theorem isInvertible_of_norm_le_of_surjective (hC : ∀ x, ‖x‖ ≤ C * ‖A x‖)
    (hA : Function.Surjective A) : A.IsInvertible := by
  set e : X ≃ₗ[ℝ] Y := LinearEquiv.ofBijective A.toLinearMap ⟨injective_of_norm_le hC, hA⟩
  refine ⟨e.toContinuousLinearEquivOfBounds ‖A‖ C (fun x => A.le_opNorm x) (fun y => ?_), ?_⟩
  · have h1 : A (e.symm y) = y := e.apply_symm_apply y
    have h2 := hC (e.symm y)
    rwa [h1] at h2
  · ext x
    rfl

/-- The bound for the inverse. -/
theorem IsInvertible.norm_inverse_apply_le (hA : A.IsInvertible) (hC : ∀ x, ‖x‖ ≤ C * ‖A x‖)
    (y : Y) : ‖A.inverse y‖ ≤ C * ‖y‖ := by
  have h1 : A (A.inverse y) = y := (hA.inverse_apply_eq.1 rfl).symm
  have h2 := hC (A.inverse y)
  rwa [h1] at h2

variable [CompleteSpace X]

/-- **Method of continuity.** Let `A t : X → Y` be a family of operators which depends continuously
on `t` in a connected space, with `‖x‖ ≤ C ‖A t x‖` for all `t` and `x`. If one of the operators is
surjective, then all of them are invertible. -/
theorem isInvertible_of_continuous_of_norm_le {T : Type*} [TopologicalSpace T]
    [PreconnectedSpace T] {A : T → X →L[ℝ] Y} (hA : Continuous A) {C : ℝ}
    (hC : ∀ t x, ‖x‖ ≤ C * ‖A t x‖) {t₀ : T} (h₀ : Function.Surjective (A t₀)) (t : T) :
    (A t).IsInvertible := by
  set S : Set T := {t | (A t).IsInvertible} with hS
  have hopen : IsOpen S := isOpen_setOfPred_isInvertible.preimage hA
  have hclosed : IsClosed S := by
    refine isClosed_of_closure_subset fun t ht => ?_
    have hlim : Tendsto (fun s => |C| * ‖A s - A t‖) (𝓝 t) (𝓝 0) := by
      have h1 : Continuous fun s => |C| * ‖A s - A t‖ := by fun_prop
      simpa using h1.tendsto t
    obtain ⟨s, hs, hsS⟩ := ((mem_closure_iff_frequently.1 ht).and_eventually
      (hlim.eventually (gt_mem_nhds one_pos))).exists
    obtain ⟨e, he⟩ := hs
    -- `B = 1 - (A s)⁻¹ (A s - A t)` is invertible by the Neumann series, and `A t = A s ∘ B`
    set D : X →L[ℝ] X := (e.symm : Y →L[ℝ] X) ∘L (A s - A t) with hD
    have hsD : ∀ x, A s (D x) = (A s - A t) x := fun x =>
      (congrArg (fun T : X →L[ℝ] Y => T (D x)) he).symm.trans (e.apply_symm_apply _)
    have hDn : ‖D‖ < 1 := by
      refine (ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_).trans_lt hsS
      have h1 := hC s (D x)
      rw [hsD] at h1
      calc ‖D x‖ ≤ C * ‖(A s - A t) x‖ := h1
        _ ≤ |C| * (‖A s - A t‖ * ‖x‖) :=
          mul_le_mul (le_abs_self C) (le_opNorm _ _) (norm_nonneg _) (abs_nonneg C)
        _ = |C| * ‖A s - A t‖ * ‖x‖ := by ring
    obtain ⟨B, hB⟩ := isUnit_one_sub_of_norm_lt_one hDn
    have h1 : A t = A s ∘L (1 - D) := by
      ext x
      have h3 : (A s ∘L (1 - D)) x = A s x - A s (D x) := map_sub (A s) x (D x)
      rw [h3, hsD, sub_apply, sub_sub_cancel]
    have h2 : (1 - D : X →L[ℝ] X).IsInvertible :=
      ⟨ContinuousLinearEquiv.unitsEquiv ℝ X B, by ext x; rw [← hB]; rfl⟩
    change (A t).IsInvertible
    rw [h1, ← he]
    exact isInvertible_equiv.comp h2
  have huniv := IsClopen.eq_univ ⟨hclosed, hopen⟩
    ⟨t₀, isInvertible_of_norm_le_of_surjective (hC t₀) h₀⟩
  exact huniv.ge (mem_univ t)

/-- The method of continuity for the segment between two operators. -/
theorem isInvertible_of_segment {A₀ A₁ : X →L[ℝ] Y}
    (hC : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, ‖x‖ ≤ C * ‖((1 - t) • A₀ + t • A₁) x‖)
    (h₀ : Function.Surjective A₀) : A₁.IsInvertible := by
  have : PreconnectedSpace (Icc (0 : ℝ) 1) :=
    isPreconnected_iff_preconnectedSpace.1 isPreconnected_Icc
  have h := isInvertible_of_continuous_of_norm_le
    (A := fun t : Icc (0 : ℝ) 1 => (1 - (t : ℝ)) • A₀ + (t : ℝ) • A₁) (by fun_prop)
    (fun t x => hC t t.2 x) (t₀ := ⟨0, by simp⟩) (by simpa using h₀) ⟨1, by simp⟩
  simpa using h

/-- An operator with `‖x‖ ≤ C ‖A x‖` is invertible, if no functional except `0` vanishes on its
range. -/
theorem isInvertible_of_norm_le_of_dual (hC : ∀ x, ‖x‖ ≤ C * ‖A x‖)
    (h : ∀ ψ : StrongDual ℝ Y, ψ ∘L A = 0 → ψ = 0) : A.IsInvertible := by
  refine isInvertible_of_norm_le_of_surjective hC fun y => ?_
  by_contra hy
  have hanti : AntilipschitzWith |C|.toNNReal A := A.antilipschitz_of_bound fun x => by
    rw [Real.coe_toNNReal _ (abs_nonneg C)]
    exact (hC x).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (norm_nonneg _))
  have hcl : IsClosed (range A) := hanti.isClosed_range A.uniformContinuous
  have hconv : Convex ℝ (range A) := by
    have h1 := (A.toLinearMap.range).convex
    rwa [LinearMap.coe_range] at h1
  obtain ⟨ψ, u, hu, hψ⟩ := geometric_hahn_banach_point_closed hconv hcl hy
  -- a functional which is bounded below on a subspace vanishes there
  have h0 : ψ ∘L A = 0 := by
    ext x
    by_contra hx
    have hx' : ψ (A x) ≠ 0 := hx
    have h1 := hψ (A (((u - 1) / ψ (A x)) • x)) (mem_range_self _)
    rw [map_smul, map_smul, smul_eq_mul, div_mul_cancel₀ _ hx'] at h1
    linarith
  have h1 := hψ (A 0) (mem_range_self _)
  rw [h ψ h0] at hu h1
  simp only [zero_apply] at hu h1
  linarith

end ContinuousLinearMap

/-! ### Zeros of a nonlinear family -/

section Zeros

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] {F : ℝ × X → Y} {U : Set X}

/-- The continuation of a zero, from the implicit function theorem. -/
private theorem exists_branch {t₀ : ℝ} {x₀ : X} {A : ℝ × X →L[ℝ] Y}
    (hA : HasStrictFDerivAt F A (t₀, x₀)) (hA' : (A ∘L ContinuousLinearMap.inr ℝ ℝ X).IsInvertible)
    (h₀ : F (t₀, x₀) = 0) : ∃ φ : ℝ → X, Tendsto φ (𝓝 t₀) (𝓝 x₀) ∧ (∀ᶠ t in 𝓝 t₀, F (t, φ t) = 0) ∧
      ∀ᶠ p in 𝓝 (t₀, x₀), F p = 0 → φ p.1 = p.2 := by
  refine ⟨hA.implicitFunctionOfProdDomain hA', hA.tendsto_implicitFunctionOfProdDomain hA', ?_, ?_⟩
  · have := hA.eventually_apply_implicitFunctionOfProdDomain hA'
    rwa [h₀] at this
  · have := hA.eventually_apply_eq_iff_implicitFunctionOfProdDomain hA'
    rw [h₀] at this
    exact this.mono fun p hp h => hp.1 h

variable (hU : IsOpen U)
  (hF : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ U, F (t, x) = 0 → ∃ A : ℝ × X →L[ℝ] Y,
    HasStrictFDerivAt F A (t, x) ∧ (A ∘L ContinuousLinearMap.inr ℝ ℝ X).IsInvertible)
  (hK : IsCompact {p : ℝ × X | p.1 ∈ Icc (0 : ℝ) 1 ∧ p.2 ∈ U ∧ F p = 0})

include hU hF hK

/-- **Continuation, existence.** Let the set of zeros `(t, x)` of `F` with `t ∈ [0, 1]` and `x` in
the open set `U` be compact. At each of them let `F` be strictly differentiable as a function of the
pair `(t, x)`, with an invertible partial derivative in `x`; for `t = 0` and `t = 1` this concerns
also parameters outside of `[0, 1]`. If `F (0, ·)` has a zero in `U`, then `F (t, ·)` has one for
every `t ∈ [0, 1]`. -/
theorem exists_zero_of_isCompact_zeros (h₀ : ∃ x ∈ U, F (0, x) = 0) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : ∃ x ∈ U, F (t, x) = 0 := by
  have : PreconnectedSpace (Icc (0 : ℝ) 1) :=
    isPreconnected_iff_preconnectedSpace.1 isPreconnected_Icc
  set S : Set (Icc (0 : ℝ) 1) := {t | ∃ x ∈ U, F (t, x) = 0} with hS
  have hclosed : IsClosed S := by
    have h1 : S = Subtype.val ⁻¹'
        (Prod.fst '' {p : ℝ × X | p.1 ∈ Icc (0 : ℝ) 1 ∧ p.2 ∈ U ∧ F p = 0}) := by
      ext s
      constructor
      · rintro ⟨x, hx, h⟩
        exact ⟨(s, x), ⟨s.2, hx, h⟩, rfl⟩
      · rintro ⟨⟨r, x⟩, ⟨-, hx, h⟩, rfl⟩
        exact ⟨x, hx, h⟩
    rw [h1]
    exact (hK.image continuous_fst).isClosed.preimage continuous_subtypeVal
  have hopen : IsOpen S := by
    refine isOpen_iff_mem_nhds.2 fun s hs => ?_
    obtain ⟨x, hx, h⟩ := hs
    obtain ⟨A, hA, hA'⟩ := hF s s.2 x hx h
    obtain ⟨φ, hφ, hφ0, -⟩ := exists_branch hA hA' h
    have h1 : ∀ᶠ r : ℝ in 𝓝 s, ∃ x ∈ U, F (r, x) = 0 :=
      (hφ0.and (hφ.eventually (hU.mem_nhds hx))).mono fun r hr => ⟨φ r, hr.2, hr.1⟩
    exact continuous_subtypeVal.continuousAt.eventually h1
  have huniv := IsClopen.eq_univ ⟨hclosed, hopen⟩ ⟨⟨0, by simp⟩, h₀⟩
  exact huniv.ge (mem_univ (⟨t, ht⟩ : Icc (0 : ℝ) 1))

/-- **Continuation, uniqueness.** If under the hypotheses of `exists_zero_of_isCompact_zeros` on `F`
and on the set of its zeros the map `F (0, ·)` has exactly one zero in `U`, then `F (t, ·)` has
exactly one for every `t ∈ [0, 1]`. -/
theorem existsUnique_zero_of_isCompact_zeros (h₀ : ∃! x, x ∈ U ∧ F (0, x) = 0) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : ∃! x, x ∈ U ∧ F (t, x) = 0 := by
  have : PreconnectedSpace (Icc (0 : ℝ) 1) :=
    isPreconnected_iff_preconnectedSpace.1 isPreconnected_Icc
  obtain ⟨x, hx, h⟩ := exists_zero_of_isCompact_zeros hU hF hK
    (h₀.exists.imp fun x hx => hx) ht
  refine ⟨x, ⟨hx, h⟩, fun y hy => ?_⟩
  by_contra hne
  -- the set of parameters with two different zeros
  set S : Set (Icc (0 : ℝ) 1) :=
    {t | ∃ x ∈ U, ∃ y ∈ U, F (t, x) = 0 ∧ F (t, y) = 0 ∧ y ≠ x} with hS
  set Z : Set (ℝ × X) := {p : ℝ × X | p.1 ∈ Icc (0 : ℝ) 1 ∧ p.2 ∈ U ∧ F p = 0} with hZ
  have hopen : IsOpen S := by
    refine isOpen_iff_mem_nhds.2 fun s hs => ?_
    obtain ⟨x, hx, y, hy, h, h', hne⟩ := hs
    obtain ⟨A, hA, hA'⟩ := hF s s.2 x hx h
    obtain ⟨φ, hφ, hφ0, -⟩ := exists_branch hA hA' h
    obtain ⟨B, hB, hB'⟩ := hF s s.2 y hy h'
    obtain ⟨ψ, hψ, hψ0, -⟩ := exists_branch hB hB' h'
    have h1 : ∀ᶠ r : ℝ in 𝓝 s, ∃ x ∈ U, ∃ y ∈ U, F (r, x) = 0 ∧ F (r, y) = 0 ∧ y ≠ x := by
      have hne' : ∀ᶠ r : ℝ in 𝓝 s, ψ r ≠ φ r :=
        (hψ.prodMk_nhds hφ).eventually (isClosed_diagonal.isOpen_compl.mem_nhds hne)
      filter_upwards [hφ0, hψ0, hφ.eventually (hU.mem_nhds hx), hψ.eventually (hU.mem_nhds hy),
        hne'] with r h1 h2 h3 h4 h5
      exact ⟨φ r, h3, ψ r, h4, h1, h2, h5⟩
    exact continuous_subtypeVal.continuousAt.eventually h1
  have hclosed : IsClosed S := by
    -- the zeros near a zero are determined by the parameter
    have hN : ∀ p ∈ Z, ∃ N : Set (ℝ × X), IsOpen N ∧ p ∈ N ∧
        ∀ q ∈ N ∩ Z, ∀ q' ∈ N ∩ Z, q.1 = q'.1 → q = q' := by
      rintro ⟨s, x⟩ ⟨hs, hx, h⟩
      obtain ⟨A, hA, hA'⟩ := hF s hs x hx h
      obtain ⟨φ, -, -, hφ⟩ := exists_branch hA hA' h
      obtain ⟨N, hN, hNo, hpN⟩ := _root_.eventually_nhds_iff.1 hφ
      refine ⟨N, hNo, hpN, fun q hq q' hq' he => Prod.ext he ?_⟩
      rw [← hN q hq.1 hq.2.2.2, ← hN q' hq'.1 hq'.2.2.2, he]
    choose! N hNo hpN hNu using hN
    set W : Set ((ℝ × X) × (ℝ × X)) :=
      (Z ×ˢ Z ∩ {q | q.1.1 = q.2.1}) \ ⋃ p ∈ Z, N p ×ˢ N p with hW
    have hWc : IsCompact W := by
      refine ((hK.prod hK).inter_right (isClosed_eq (by fun_prop) (by fun_prop))).diff ?_
      exact isOpen_biUnion fun p hp => (hNo p hp).prod (hNo p hp)
    have h1 : S = Subtype.val ⁻¹' ((fun q : (ℝ × X) × (ℝ × X) => q.1.1) '' W) := by
      ext s
      constructor
      · rintro ⟨x, hx, y, hy, h, h', hne⟩
        refine ⟨((s, x), (s, y)), ⟨⟨⟨⟨s.2, hx, h⟩, ⟨s.2, hy, h'⟩⟩, rfl⟩, fun hmem => ?_⟩, rfl⟩
        obtain ⟨p, hp, h1, h2⟩ := mem_iUnion₂.1 hmem
        have := hNu p hp _ ⟨h1, s.2, hx, h⟩ _ ⟨h2, s.2, hy, h'⟩ rfl
        exact hne (Prod.ext_iff.1 this).2.symm
      · rintro ⟨⟨⟨r, x⟩, ⟨r', y⟩⟩, ⟨⟨⟨⟨hr, hx, h⟩, ⟨hr', hy, h'⟩⟩, he⟩, hmem⟩, hrs⟩
        simp only [mem_ofPred_eq] at he hrs
        subst he
        rw [hrs] at h h'
        refine ⟨x, hx, y, hy, h, h', fun hxy => hmem ?_⟩
        subst hxy
        exact mem_iUnion₂.2 ⟨(r, y), ⟨hr, hx, by rw [hrs]; exact h⟩,
          hpN _ ⟨hr, hx, by rw [hrs]; exact h⟩, hpN _ ⟨hr, hx, by rw [hrs]; exact h⟩⟩
    rw [h1]
    exact (hWc.image (by fun_prop)).isClosed.preimage continuous_subtypeVal
  have huniv := IsClopen.eq_univ ⟨hclosed, hopen⟩ ⟨⟨t, ht⟩, x, hx, y, hy.1, h, hy.2, hne⟩
  obtain ⟨x', hx', y', hy', h1, h2, h3⟩ := huniv.ge (mem_univ (⟨0, by simp⟩ : Icc (0 : ℝ) 1))
  exact h3 (h₀.unique ⟨hy', h2⟩ ⟨hx', h1⟩)

end Zeros

/-! ### Examples -/

/-- The method of continuity for `x ↦ (1 + t) x`, `t ∈ [0, 1]`, on the line. The last operator maps
`1` to `2`. -/
example : ((2 : ℝ) • ContinuousLinearMap.id ℝ ℝ).IsInvertible ∧
    ((2 : ℝ) • ContinuousLinearMap.id ℝ ℝ) 1 = 2 := by
  refine ⟨ContinuousLinearMap.isInvertible_of_segment (A₀ := ContinuousLinearMap.id ℝ ℝ) (C := 1)
    (fun t ht x => ?_) Function.surjective_id, by simp⟩
  have h : ((1 - t) • ContinuousLinearMap.id ℝ ℝ + t • (2 : ℝ) • ContinuousLinearMap.id ℝ ℝ) x =
      (1 + t) * x := by simp; ring
  have h1 : 0 ≤ 1 + t := by linarith [ht.1]
  rw [h, one_mul, norm_mul, Real.norm_of_nonneg h1]
  exact le_mul_of_one_le_left (norm_nonneg x) (by linarith [ht.1])

/-- For every `t ∈ [0, 1]` there is exactly one real `x` with `x ^ 3 + x = t`. For `t = 0` it is
`0`; for `t = 1` it is not `0`. -/
example {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : ∃! x : ℝ, x ∈ univ ∧ x ^ 3 + x - t = 0 := by
  have hF : ∀ (t x : ℝ), HasStrictFDerivAt (fun p : ℝ × ℝ => p.2 ^ 3 + p.2 - p.1)
      ((3 * x ^ 2 + 1) • ContinuousLinearMap.snd ℝ ℝ ℝ - ContinuousLinearMap.fst ℝ ℝ ℝ) (t, x) := by
    intro t x
    have h2 : HasStrictFDerivAt (fun p : ℝ × ℝ => p.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) (t, x) :=
      hasStrictFDerivAt_snd
    refine HasStrictFDerivAt.congr_fderiv (((h2.pow 3).fun_add h2).fun_sub hasStrictFDerivAt_fst) ?_
    ext <;> simp
  refine existsUnique_zero_of_isCompact_zeros (F := fun p : ℝ × ℝ => p.2 ^ 3 + p.2 - p.1)
    isOpen_univ (fun t _ x _ _ => ⟨_, hF t x, ?_⟩) ?_ ⟨0, by simp, fun y hy => ?_⟩ ht
  · have h1 : ∀ v : ℝ, (((3 * x ^ 2 + 1) • ContinuousLinearMap.snd ℝ ℝ ℝ -
        ContinuousLinearMap.fst ℝ ℝ ℝ) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ) v =
        (3 * x ^ 2 + 1) * v := fun v => by simp
    have h2 : 0 < 3 * x ^ 2 + 1 := by positivity
    refine ContinuousLinearMap.isInvertible_of_norm_le_of_surjective (C := 1) (fun v => ?_)
      fun y => ⟨y / (3 * x ^ 2 + 1), by rw [h1]; field_simp⟩
    rw [h1, one_mul, norm_mul, Real.norm_of_nonneg h2.le]
    exact le_mul_of_one_le_left (norm_nonneg v) (by linarith [sq_nonneg x])
  · refine (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset
      (s := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ?_ ?_
    · exact (isClosed_Icc.preimage continuous_fst).inter
        (isClosed_univ.inter (isClosed_eq (by fun_prop) continuous_const))
    · rintro ⟨s, x⟩ ⟨hs, -, h⟩
      have h' : x * (x ^ 2 + 1) = s := by linarith
      have h1 : 0 ≤ x := by
        by_contra! hx
        have := mul_neg_of_neg_of_pos hx (by positivity : 0 < x ^ 2 + 1)
        linarith [hs.1]
      exact ⟨hs, h1, by nlinarith [hs.2, pow_nonneg h1 3]⟩
  · have h : y * (y ^ 2 + 1) = 0 := by linarith [hy.2]
    exact (mul_eq_zero.1 h).resolve_right (by positivity)
