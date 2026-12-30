/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Duality for complexes of two terms

This is the linear algebra of the duality for the cohomology of a homomorphism `θ : E → G` of
holomorphic vector bundles on a compact Riemann surface. The operator `∂̄` on the sections of `E` is
a linear map `d : A₀ → A₁`, from the sections to the `(0,1)`-forms, and the operator on the dual
bundle `E* ⊗ K` is a linear map `d' : A₀' → A₁'`. The integral over the surface pairs `A₁` with
`A₀'` and `A₀` with `A₁'`. What is used of the analysis is in the structure `DualOperators`: Stokes'
theorem, Serre duality for both bundles, that the pairings separate the points of `A₀` and `A₀'`,
and that the kernels have finite dimension. The spaces themselves have infinite dimension.

Let `e : B₀ → B₁` and `e' : B₀' → B₁'` be a second pair, for `G`. A homomorphism is a pair of maps
`θ₀ : A₀ → B₀`, `θ₁ : A₁ → B₁` with `e θ₀ = θ₁ d`, and its transpose is `θ₀' : B₀' → A₀'`,
`θ₁' : B₁' → A₁'`. The complex of `θ` is
`A₀ → A₁ × B₀ → B₁`, `χ ↦ (d χ, θ₀ χ)`, `(a, ψ) ↦ e ψ - θ₁ a`.
Its cohomology in degree 0 is `ker d ⊓ ker θ₀`; in degree 1 and 2 it is `TwoTermComplex.H1` and
`TwoTermComplex.H2`.

## Main definitions

* `DualOperators d d'`: the operators `d` and `d'` are dual to each other.
* `TwoTermComplex.closed`, `TwoTermComplex.exact`, `TwoTermComplex.H1`, `TwoTermComplex.H2`.

## Main results

* `DualOperators.exists_eq_add_iff`: `β` is zero in the second cohomology if and only if it is
  orthogonal to the kernel of `θ₀'` on `ker e'`.
* `DualOperators.exact_iff`: the pairing of the first cohomology of `θ` with that of the transposed
  complex is not degenerate.
* `TwoTermComplex.finiteDimensional_H1`, `TwoTermComplex.finrank_H1`: the first cohomology has
  finite dimension, and its dimension in terms of those of kernels.
* `TwoTermComplex.euler_eq`: the Euler number of the complex is the index of `d` minus that of `e`.
-/

open Module LinearMap

variable {K : Type*} [Field K] {A₀ A₁ A₀' A₁' B₀ B₁ B₀' B₁' : Type*}
  [AddCommGroup A₀] [Module K A₀] [AddCommGroup A₁] [Module K A₁]
  [AddCommGroup A₀'] [Module K A₀'] [AddCommGroup A₁'] [Module K A₁']
  [AddCommGroup B₀] [Module K B₀] [AddCommGroup B₁] [Module K B₁]
  [AddCommGroup B₀'] [Module K B₀'] [AddCommGroup B₁'] [Module K B₁']

/-- Two operators `d : A₀ → A₁` and `d' : A₀' → A₁'` with pairings of `A₁` with `A₀'` and of `A₀`
with `A₁'`, such that each is minus the transpose of the other, and `d f = b` is solvable if `b` is
orthogonal to the kernel of `d'`, and conversely; the kernels have finite dimension. -/
structure DualOperators (d : A₀ →ₗ[K] A₁) (d' : A₀' →ₗ[K] A₁') where
  /-- The pairing of `A₁` with `A₀'`. -/
  pair₁ : A₁ →ₗ[K] A₀' →ₗ[K] K
  /-- The pairing of `A₀` with `A₁'`. -/
  pair₀ : A₀ →ₗ[K] A₁' →ₗ[K] K
  stokes : ∀ f w, pair₁ (d f) w + pair₀ f (d' w) = 0
  mem_range : ∀ b, (∀ w, d' w = 0 → pair₁ b w = 0) → b ∈ range d
  mem_range' : ∀ b, (∀ f, d f = 0 → pair₀ f b = 0) → b ∈ range d'
  separating₁ : ∀ w, (∀ b, pair₁ b w = 0) → w = 0
  separating₀ : ∀ f, (∀ b, pair₀ f b = 0) → f = 0
  finite : FiniteDimensional K (ker d)
  finite' : FiniteDimensional K (ker d')

private theorem map_mem_ker {V V' W W' : Type*} [AddCommGroup V] [Module K V] [AddCommGroup V']
    [Module K V'] [AddCommGroup W] [Module K W] [AddCommGroup W'] [Module K W'] {f : V →ₗ[K] V'}
    {g : W →ₗ[K] W'} {t : V →ₗ[K] W} {t' : V' →ₗ[K] W'} (h : g ∘ₗ t = t' ∘ₗ f) (v : V)
    (hv : v ∈ ker f) : t v ∈ ker g := by
  have h2 := congr($h v)
  rwa [LinearMap.comp_apply, LinearMap.comp_apply, mem_ker.1 hv, map_zero] at h2

private theorem finrank_range_restrict {V V' : Type*} [AddCommGroup V] [Module K V]
    [AddCommGroup V'] [Module K V'] (f : V →ₗ[K] V') {p : Submodule K V} {q : Submodule K V'}
    [FiniteDimensional K p] (h : ∀ x ∈ p, f x ∈ q) :
    finrank K (range (f.restrict h)) + finrank K (p ⊓ ker f : Submodule K V) = finrank K p := by
  rw [← finrank_range_add_finrank_ker (f.restrict h), LinearMap.ker_restrict,
    ← Submodule.map_comap_subtype, Submodule.finrank_map_subtype_eq]

namespace DualOperators

variable {d : A₀ →ₗ[K] A₁} {d' : A₀' →ₗ[K] A₁'}

section One

variable (P : DualOperators d d')

/-- The same operators in the other order. -/
def symm : DualOperators d' d where
  pair₁ := P.pair₀.flip
  pair₀ := P.pair₁.flip
  stokes w f := by simpa [add_comm] using P.stokes f w
  mem_range := P.mem_range'
  mem_range' := P.mem_range
  separating₁ := P.separating₀
  separating₀ := P.separating₁
  finite := P.finite'
  finite' := P.finite

/-- `d f = b` is solvable if and only if `b` is orthogonal to the kernel of `d'`. -/
theorem mem_range_iff {b : A₁} : b ∈ range d ↔ ∀ w, d' w = 0 → P.pair₁ b w = 0 := by
  refine ⟨?_, P.mem_range b⟩
  rintro ⟨f, rfl⟩ w hw
  simpa [hw] using P.stokes f w

/-- Every functional on the kernel of `d'` is the pairing with an element of `A₁`. With
`mem_range_iff` this says that the cokernel of `d` is the dual space of the kernel of `d'`. -/
theorem exists_pair₁_eq (ℓ : Dual K (ker d')) : ∃ a, ∀ w : ker d', P.pair₁ a w = ℓ w := by
  have := P.finite'
  let N : ker d' →ₗ[K] Dual K A₁ := P.pair₁.flip ∘ₗ (ker d').subtype
  have hN : Function.Injective N := by
    refine (injective_iff_map_eq_zero N).2 fun w hw => Subtype.ext (P.separating₁ _ fun b => ?_)
    exact congr($hw b)
  obtain ⟨a, ha⟩ := LinearMap.flip_surjective_iff₁.2 hN ℓ
  exact ⟨a, fun w => congr($ha w)⟩

end One

variable {e : B₀ →ₗ[K] B₁} {e' : B₀' →ₗ[K] B₁'}

/-! ### The second cohomology -/

section Complex

variable {θ₀ : A₀ →ₗ[K] B₀} {θ₁ : A₁ →ₗ[K] B₁} {θ₀' : B₀' →ₗ[K] A₀'} {θ₁' : B₁' →ₗ[K] A₁'}

/-- **The second cohomology.** `β` is a sum `θ₁ a + e ψ` if and only if it is orthogonal to the
elements of the kernel of `e'` that are zero under `θ₀'`. -/
theorem exists_eq_add_iff (P : DualOperators d d') (Q : DualOperators e e')
    (hθ' : d' ∘ₗ θ₀' = θ₁' ∘ₗ e') (h₁ : ∀ a w, Q.pair₁ (θ₁ a) w = P.pair₁ a (θ₀' w)) {β : B₁} :
    (∃ a ψ, β = θ₁ a + e ψ) ↔ ∀ w, e' w = 0 → θ₀' w = 0 → Q.pair₁ β w = 0 := by
  constructor
  · rintro ⟨a, ψ, rfl⟩ w hw hw'
    rw [map_add, LinearMap.add_apply, h₁, hw', map_zero, zero_add]
    exact Q.mem_range_iff.1 ⟨ψ, rfl⟩ w hw
  · intro h
    obtain ⟨ℓ, hℓ⟩ : (Q.pair₁ β).domRestrict (ker e') ∈
        range (θ₀'.restrict (map_mem_ker hθ')).dualMap := by
      rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker, Submodule.mem_dualAnnihilator]
      exact fun w hw => h w w.2 congr(($hw : A₀'))
    obtain ⟨a, ha⟩ := P.exists_pair₁_eq ℓ
    obtain ⟨ψ, hψ⟩ := Q.mem_range (β - θ₁ a) fun w hw => by
      have h2 := congr($hℓ ⟨w, hw⟩)
      have h3 := ha ⟨θ₀' w, map_mem_ker hθ' w hw⟩
      rw [map_sub, LinearMap.sub_apply, h₁, h3, sub_eq_zero]
      exact h2.symm
    exact ⟨a, ψ, by rw [hψ]; abel⟩

/-! ### The first cohomology -/

/-- **The pairing of the first cohomology groups is not degenerate.** A pair `(a, ψ)` has the form
`(d χ, θ₀ χ)` if and only if `⟨a, ψ'⟩ + ⟨ψ, b⟩ = 0` for all pairs `(b, ψ')` with `d' ψ' = θ₁' b`,
which are the closed elements of the transposed complex. It is not necessary to assume that `(a, ψ)`
is closed. -/
theorem exact_iff (P : DualOperators d d') (Q : DualOperators e e')
    (h₀ : ∀ f b, Q.pair₀ (θ₀ f) b = P.pair₀ f (θ₁' b)) {a : A₁} {ψ : B₀} :
    (∃ χ, d χ = a ∧ θ₀ χ = ψ) ↔
      ∀ b ψ', d' ψ' = θ₁' b → P.pair₁ a ψ' + Q.pair₀ ψ b = 0 := by
  constructor
  · rintro ⟨χ, rfl, rfl⟩ b ψ' hb
    rw [h₀, ← hb, P.stokes]
  · intro h
    obtain ⟨χ₀, rfl⟩ := P.mem_range a fun w hw => by simpa using h 0 w (by simpa using hw)
    -- the functionals `⟨θ₀ f, ·⟩` with `d f = 0` are a space of finite dimension
    have := P.finite
    let N : ker d →ₗ[K] Dual K B₁' := Q.pair₀ ∘ₗ θ₀ ∘ₗ (ker d).subtype
    obtain ⟨χ₁, h1⟩ : Q.pair₀ (ψ - θ₀ χ₀) ∈ range N := by
      rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := range N),
        Submodule.mem_dualAnnihilator]
      intro b hb
      rw [Submodule.mem_dualCoannihilator] at hb
      obtain ⟨ψ', hψ'⟩ := P.mem_range' (θ₁' b) fun f hf => by
        rw [← h₀]
        exact hb _ ⟨⟨f, hf⟩, rfl⟩
      have h2 := h b ψ' hψ'
      have h3 := P.stokes χ₀ ψ'
      rw [hψ', ← h₀] at h3
      rw [map_sub, LinearMap.sub_apply, sub_eq_zero]
      exact add_left_cancel (h2.trans h3.symm)
    refine ⟨χ₀ + χ₁, by rw [map_add, show d χ₁ = 0 from χ₁.2, add_zero], ?_⟩
    have h4 : θ₀ χ₁ = ψ - θ₀ χ₀ := sub_eq_zero.1 <| Q.separating₀ _ fun b => by
      rw [map_sub, LinearMap.sub_apply, sub_eq_zero]
      exact congr($h1 b)
    rw [map_add, h4]
    abel

/-- The pairing of the first cohomology groups is not degenerate in the second variable: a pair
`(b, ψ')` has the form `(e' w, θ₀' w)` if and only if it is orthogonal to all pairs `(a, ψ)` with
`e ψ = θ₁ a`. -/
theorem exact_iff_right (P : DualOperators d d') (Q : DualOperators e e')
    (h₁ : ∀ a w, Q.pair₁ (θ₁ a) w = P.pair₁ a (θ₀' w)) {b : B₁'} {ψ' : A₀'} :
    (∃ w, e' w = b ∧ θ₀' w = ψ') ↔ ∀ a ψ, e ψ = θ₁ a → P.pair₁ a ψ' + Q.pair₀ ψ b = 0 := by
  rw [Q.symm.exact_iff P.symm (θ₁' := θ₁) fun f b => (h₁ b f).symm]
  exact forall₃_congr fun a ψ _ => by rw [add_comm]; rfl

end Complex

end DualOperators

namespace TwoTermComplex

variable (d : A₀ →ₗ[K] A₁) (e : B₀ →ₗ[K] B₁) (θ₀ : A₀ →ₗ[K] B₀) (θ₁ : A₁ →ₗ[K] B₁)

/-- The closed elements of degree 1 of the complex of `θ : (A₀ → A₁) → (B₀ → B₁)`: the pairs
`(a, ψ)` with `e ψ = θ₁ a`. -/
def closed : Submodule K (A₁ × B₀) := ker (e ∘ₗ snd K A₁ B₀ - θ₁ ∘ₗ fst K A₁ B₀)

/-- The exact elements of degree 1: the pairs `(d χ, θ₀ χ)`. -/
def exact : Submodule K (A₁ × B₀) := range (d.prod θ₀)

/-- The first cohomology: the closed elements of degree 1 modulo the exact ones. -/
abbrev H1 : Type _ := closed e θ₁ ⧸ (exact d θ₀).comap (closed e θ₁).subtype

variable {d e θ₀ θ₁}

@[simp]
theorem mem_closed {a : A₁ × B₀} : a ∈ closed e θ₁ ↔ e a.2 = θ₁ a.1 := by
  simp [closed, sub_eq_zero]

@[simp]
theorem mem_exact {a : A₁ × B₀} : a ∈ exact d θ₀ ↔ ∃ χ, d χ = a.1 ∧ θ₀ χ = a.2 := by
  simp [exact, Prod.ext_iff]

theorem exact_le_closed (hθ : e ∘ₗ θ₀ = θ₁ ∘ₗ d) : exact d θ₀ ≤ closed e θ₁ := fun a ha => by
  obtain ⟨χ, h1, h2⟩ := mem_exact.1 ha
  rw [mem_closed, ← h1, ← h2]
  exact congr($hθ χ)

/-- The second cohomology: `B₁` modulo the sums `θ₁ a + e ψ`. -/
abbrev H2 (e : B₀ →ₗ[K] B₁) (θ₁ : A₁ →ₗ[K] B₁) : Type _ := B₁ ⧸ (range θ₁ ⊔ range e)

/-! ### The dimension of the first cohomology

The sequence `ker d → ker e → H1 → Dual (ker d') → Dual (ker e')` is exact at `ker e`, `H1` and
`Dual (ker d')`. -/

/-- The class of `(0, ψ)`, for `ψ` in the kernel of `e`. -/
private def inclH1 : ker e →ₗ[K] H1 d e θ₀ θ₁ :=
  Submodule.mkQ _ ∘ₗ ((inr K A₁ B₀) ∘ₗ (ker e).subtype).codRestrict (closed e θ₁) fun ψ => by
    simp

variable {d' : A₀' →ₗ[K] A₁'} {e' : B₀' →ₗ[K] B₁'} {θ₀' : B₀' →ₗ[K] A₀'} {θ₁' : B₁' →ₗ[K] A₁'}

/-- The pairing of the class of `(a, ψ)` with the kernel of `d'` is that of `a`. -/
private def evalH1 (P : DualOperators d d') : H1 d e θ₀ θ₁ →ₗ[K] Dual K (ker d') :=
  Submodule.liftQ _ (((ker d').subtype.dualMap ∘ₗ P.pair₁) ∘ₗ fst K A₁ B₀ ∘ₗ
    (closed e θ₁).subtype) <| by
    rintro ⟨a, ha⟩ h
    obtain ⟨χ, h1, -⟩ := mem_exact.1 (Submodule.mem_comap.1 h)
    ext w
    exact P.mem_range_iff.1 ⟨χ, h1⟩ w w.2

private theorem evalH1_mk (P : DualOperators d d') (x : closed e θ₁) (w : ker d') :
    evalH1 (θ₀ := θ₀) P (Submodule.Quotient.mk x) w = P.pair₁ x.1.1 w := rfl

private theorem ker_inclH1 (h : ∀ f ∈ ker d, θ₀ f ∈ ker e) :
    ker (inclH1 (d := d) (e := e) (θ₀ := θ₀) (θ₁ := θ₁)) = range (θ₀.restrict h) := by
  ext ψ
  refine (Submodule.Quotient.mk_eq_zero _).trans ?_
  rw [Submodule.mem_comap, mem_exact]
  constructor
  · rintro ⟨χ, h1, h2⟩
    exact ⟨⟨χ, h1⟩, Subtype.ext h2⟩
  · rintro ⟨χ, rfl⟩
    exact ⟨χ, χ.2, rfl⟩

private theorem range_inclH1 (P : DualOperators d d') (hθ : e ∘ₗ θ₀ = θ₁ ∘ₗ d) :
    range (inclH1 (d := d) (e := e) (θ₀ := θ₀) (θ₁ := θ₁)) = ker (evalH1 P) := by
  refine le_antisymm ?_ fun x hx => ?_
  · rintro _ ⟨ψ, rfl⟩
    ext w
    change P.pair₁ 0 w = 0
    simp
  · obtain ⟨⟨⟨a, ψ⟩, hc⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    obtain ⟨χ, rfl⟩ := P.mem_range a fun w hw => congr($hx ⟨w, hw⟩)
    rw [mem_closed] at hc
    have h1 := congr($hθ χ)
    refine ⟨⟨ψ - θ₀ χ, ?_⟩, ((Submodule.Quotient.eq _).2 ?_).symm⟩
    · rw [mem_ker, map_sub, hc]
      exact sub_eq_zero.2 h1.symm
    · rw [Submodule.mem_comap, mem_exact]
      exact ⟨χ, (sub_zero _).symm, (sub_sub_cancel _ _).symm⟩

private theorem range_evalH1 (P : DualOperators d d') (Q : DualOperators e e')
    (h₁ : ∀ a w, Q.pair₁ (θ₁ a) w = P.pair₁ a (θ₀' w)) (h : ∀ w ∈ ker e', θ₀' w ∈ ker d') :
    range (evalH1 (θ₀ := θ₀) (θ₁ := θ₁) (e := e) P) =
      (range (θ₀'.restrict h)).dualAnnihilator := by
  ext ℓ
  rw [Submodule.mem_dualAnnihilator]
  constructor
  · rintro ⟨x, rfl⟩ _ ⟨w, rfl⟩
    obtain ⟨⟨⟨a, ψ⟩, hc⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    change P.pair₁ a (θ₀' w) = 0
    rw [← h₁, ← mem_closed.1 hc]
    exact Q.mem_range_iff.1 ⟨ψ, rfl⟩ w w.2
  · intro hℓ
    obtain ⟨a, ha⟩ := P.exists_pair₁_eq ℓ
    obtain ⟨ψ, hψ⟩ := Q.mem_range (θ₁ a) fun w hw => by
      rw [h₁]
      exact (ha ⟨θ₀' w, h w hw⟩).trans (hℓ _ ⟨⟨w, hw⟩, rfl⟩)
    exact ⟨Submodule.Quotient.mk ⟨(a, ψ), mem_closed.2 hψ⟩, LinearMap.ext ha⟩

/-- The first cohomology has finite dimension. -/
theorem finiteDimensional_H1 (P : DualOperators d d') (Q : DualOperators e e')
    (hθ : e ∘ₗ θ₀ = θ₁ ∘ₗ d) : FiniteDimensional K (H1 d e θ₀ θ₁) := by
  have := P.finite'
  have := Q.finite
  have : FiniteDimensional K (ker (evalH1 (e := e) (θ₀ := θ₀) (θ₁ := θ₁) P)) := by
    rw [← range_inclH1 P hθ]
    infer_instance
  have : FiniteDimensional K (H1 d e θ₀ θ₁ ⧸ ker (evalH1 (e := e) (θ₀ := θ₀) (θ₁ := θ₁) P)) :=
    Module.Finite.equiv (quotKerEquivRange _).symm
  exact Module.Finite.of_submodule_quotient (ker (evalH1 P))

/-- **The dimension of the first cohomology** is `k + k' - (h - h') + (g - g')`, where `h`, `h'`,
`g`, `g'` are the dimensions of the kernels of `d`, `d'`, `e`, `e'`, and `k` and `k'` are those of
the kernel of `θ₀` on `ker d` and of the kernel of `θ₀'` on `ker e'`. -/
theorem finrank_H1 (P : DualOperators d d') (Q : DualOperators e e') (hθ : e ∘ₗ θ₀ = θ₁ ∘ₗ d)
    (hθ' : d' ∘ₗ θ₀' = θ₁' ∘ₗ e') (h₁ : ∀ a w, Q.pair₁ (θ₁ a) w = P.pair₁ a (θ₀' w)) :
    (finrank K (H1 d e θ₀ θ₁) : ℤ) =
      finrank K (ker d ⊓ ker θ₀ : Submodule K A₀) + finrank K (ker e' ⊓ ker θ₀' : Submodule K B₀') -
        (finrank K (ker d) - finrank K (ker d')) + (finrank K (ker e) - finrank K (ker e')) := by
  have := P.finite
  have := P.finite'
  have := Q.finite
  have := Q.finite'
  have := finiteDimensional_H1 P Q hθ
  have a1 := finrank_range_add_finrank_ker (evalH1 (e := e) (θ₀ := θ₀) (θ₁ := θ₁) P)
  have a2 := finrank_range_add_finrank_ker (inclH1 (d := d) (e := e) (θ₀ := θ₀) (θ₁ := θ₁))
  have a3 := Subspace.finrank_add_finrank_dualAnnihilator_eq
    (range (θ₀'.restrict (map_mem_ker hθ')))
  have a4 := finrank_range_restrict θ₀ (map_mem_ker hθ)
  have a5 := finrank_range_restrict θ₀' (map_mem_ker hθ')
  rw [range_evalH1 P Q h₁ (map_mem_ker hθ')] at a1
  rw [range_inclH1 P hθ, ker_inclH1 (map_mem_ker hθ)] at a2
  omega

/-! ### The second cohomology and the Euler number -/

/-- The pairing of `B₁` with the kernel of `θ₀'` on `ker e'`. -/
private def evalH2 (Q : DualOperators e e') (θ₀' : B₀' →ₗ[K] A₀') :
    B₁ →ₗ[K] Dual K (ker e' ⊓ ker θ₀' : Submodule K B₀') :=
  (ker e' ⊓ ker θ₀').subtype.dualMap ∘ₗ Q.pair₁

private theorem ker_evalH2 (P : DualOperators d d') (Q : DualOperators e e')
    (hθ' : d' ∘ₗ θ₀' = θ₁' ∘ₗ e') (h₁ : ∀ a w, Q.pair₁ (θ₁ a) w = P.pair₁ a (θ₀' w)) :
    ker (evalH2 Q θ₀') = range θ₁ ⊔ range e := by
  ext β
  have h : β ∈ range θ₁ ⊔ range e ↔ ∃ a ψ, β = θ₁ a + e ψ := by
    simp [Submodule.mem_sup, eq_comm]
  rw [h, P.exists_eq_add_iff Q hθ' h₁]
  exact ⟨fun hβ w hw hw' => congr($hβ ⟨w, hw, hw'⟩), fun hβ => LinearMap.ext fun w =>
    hβ w w.2.1 w.2.2⟩

private theorem surjective_evalH2 (Q : DualOperators e e') :
    Function.Surjective (evalH2 Q θ₀') := fun ℓ => by
  obtain ⟨ℓ', hℓ'⟩ := LinearMap.dualMap_surjective_of_injective
    (Submodule.inclusion_injective (inf_le_left : ker e' ⊓ ker θ₀' ≤ ker e')) ℓ
  obtain ⟨b, hb⟩ := Q.exists_pair₁_eq ℓ'
  exact ⟨b, LinearMap.ext fun w => (hb ⟨w, w.2.1⟩).trans congr($hℓ' w)⟩

/-- The second cohomology is the dual space of the kernel of `θ₀'` on `ker e'`: the class of `β`
corresponds to the functional `w ↦ ⟨β, w⟩`. -/
noncomputable def equivH2 (P : DualOperators d d') (Q : DualOperators e e')
    (hθ' : d' ∘ₗ θ₀' = θ₁' ∘ₗ e') (h₁ : ∀ a w, Q.pair₁ (θ₁ a) w = P.pair₁ a (θ₀' w)) :
    H2 e θ₁ ≃ₗ[K] Dual K (ker e' ⊓ ker θ₀' : Submodule K B₀') :=
  (Submodule.quotEquivOfEq _ _ (ker_evalH2 P Q hθ' h₁).symm).trans
    ((evalH2 Q θ₀').quotKerEquivOfSurjective (surjective_evalH2 Q))

theorem equivH2_mk (P : DualOperators d d') (Q : DualOperators e e')
    (hθ' : d' ∘ₗ θ₀' = θ₁' ∘ₗ e') (h₁ : ∀ a w, Q.pair₁ (θ₁ a) w = P.pair₁ a (θ₀' w)) (β : B₁)
    (w : (ker e' ⊓ ker θ₀' : Submodule K B₀')) :
    equivH2 P Q hθ' h₁ (Submodule.Quotient.mk β) w = Q.pair₁ β w := rfl

/-- **The Euler number** of the complex of `θ` is the index of `d` minus the index of `e`, where the
index of `d` is `dim (ker d) - dim (ker d')`. -/
theorem euler_eq (P : DualOperators d d') (Q : DualOperators e e') (hθ : e ∘ₗ θ₀ = θ₁ ∘ₗ d)
    (hθ' : d' ∘ₗ θ₀' = θ₁' ∘ₗ e') (h₁ : ∀ a w, Q.pair₁ (θ₁ a) w = P.pair₁ a (θ₀' w)) :
    (finrank K (ker d ⊓ ker θ₀ : Submodule K A₀) : ℤ) - finrank K (H1 d e θ₀ θ₁) +
        finrank K (H2 e θ₁) =
      (finrank K (ker d) - finrank K (ker d')) - (finrank K (ker e) - finrank K (ker e')) := by
  rw [finrank_H1 P Q hθ hθ' h₁, (equivH2 P Q hθ' h₁).finrank_eq, Subspace.dual_finrank_eq]
  ring

end TwoTermComplex
