/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Manifold.DivisorTwist
import Geomlib.Manifold.HolomorphicBundleMathlib

/-!
# The pairing of Serre duality

Let `E` and `E'` be holomorphic vector bundles on a Riemann surface and `K` its cotangent bundle.
A `SerrePair` is a holomorphic pairing `E × E' → K` that is not degenerate in any point. So `E'` is
`E* ⊗ K`, but it can be given in another form. Examples: `ℂ` and `K`; `T` and `K²`. An
example that is not proved in this file: the endomorphisms of a bundle `V` and `End V ⊗ K` with the
trace.

* `SerrePair`, with `SerrePair.symm` (the roles of `E` and `E'` can be exchanged) and
  `SerrePair.canonical` (the pair `E`, `Hom(E, K)`).
* `SerrePair.ofPairing`: a pairing with holomorphic values on the vectors of the frames.
* `SerrePair.mem_sections_iff_pair`: **the pairing determines the structure of `E'`**. A section `w`
  of `E'` is holomorphic if and only if the functions `P(eᵢ, w)(∂/∂z)` are holomorphic. So the
  theorems about `E'` do not depend on the choice of the pair (`SerrePair.sameStructure`).
* `SerrePair.twist`: the same pairing is one of `E(D)` and `E'(-D)`.
* `SerrePair.wedge`: the 2-form `P(β ∧ w)` of a `(0,1)`-form `β` with values in `E` and a section
  `w` of `E'`.
* `SerrePair.integral_wedge_dbar`: **Stokes' theorem**, `∫ P(∂̄f ∧ w) = -∫ P(∂̄w ∧ f)`.
* `SerrePair.eq_zero_of_forall_integral_wedge`,
  `SerrePair.eq_zero_of_forall_integral_wedge_right`: **the integrals separate** the smooth forms
  and the smooth sections.
* `SerrePair.wedge_inclusion`: the homomorphism `E → E(Z)` does not change the integrals with the
  sections of `E'(-Z)`.
* `SerrePair.trivialCotangent`, `SerrePair.tangentQuadratic`: the pairs `ℂ`, `K` and `T`, `K²`. For
  the first one `P(∂̄f ∧ w)` is the product of 1-forms (`SerrePair.wedge_trivialCotangent`).
-/

open Set Filter Module
open scoped Manifold Topology RiemannSurface

local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace RiemannSurface

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ, ℂ) 1 M]
  {ι ι' : Type*} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
  {E E' : M → Type*} [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
  [∀ x, AddCommGroup (E' x)] [∀ x, Module ℂ (E' x)]

/-- **A pairing for Serre duality**: a holomorphic pairing of `E` and `E'` with values in the
cotangent bundle `K` that is not degenerate at any point. So `E'` is `E* ⊗ K`, and the roles of `E`
and `E'` can be exchanged. Examples: `ℂ` and `K`, see `SerrePair.trivialCotangent`; `T` and `K²`,
see `SerrePair.tangentQuadratic`. -/
structure SerrePair (𝓔 : HolomorphicBundle ι E) (𝓔' : HolomorphicBundle ι' E') where
  /-- The pairing in the point `x`. -/
  pair : ∀ x, E x →ₗ[ℂ] E' x →ₗ[ℂ] TangentSpace 𝓘(ℂ, ℂ) x →ₗ[ℂ] ℂ
  holomorphic : pair ∈ (𝓔.hom (𝓔'.hom (cotangentLine M))).sections
  left_injective : ∀ x v, (∀ v', pair x v v' = 0) → v = 0
  right_injective : ∀ x v', (∀ v, pair x v v' = 0) → v' = 0

namespace SerrePair

variable {𝓔 : HolomorphicBundle ι E} {𝓔' : HolomorphicBundle ι' E'}

/-- **A pairing with values in `K` is holomorphic** if and only if near every point its values on
the vectors of the frames and on `∂/∂z` are holomorphic functions. -/
theorem mem_sections_pairing_iff
    {P : ∀ x, E x →ₗ[ℂ] E' x →ₗ[ℂ] TangentSpace 𝓘(ℂ, ℂ) x →ₗ[ℂ] ℂ} :
    P ∈ (𝓔.hom (𝓔'.hom (cotangentLine M))).sections ↔ ∀ x i j,
      MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (fun z => P z ((𝓔.frame x).vec i z)
        ((𝓔'.frame x).vec j z) (((tangentLine M).frame x).vec 0 z)) x := by
  refine HolomorphicBundle.mem_sections_iff_coord.trans ⟨fun h x i j => h x ((0, j), i),
    fun h x q => ?_⟩
  obtain ⟨⟨k, j⟩, i⟩ := q
  rw [Subsingleton.elim k 0]
  exact h x i j

/-- A Serre pair from its values on the vectors of the frames and on `∂/∂z`. -/
def ofPairing (P : ∀ x, E x →ₗ[ℂ] E' x →ₗ[ℂ] TangentSpace 𝓘(ℂ, ℂ) x →ₗ[ℂ] ℂ)
    (h : ∀ x i j, MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (fun z => P z ((𝓔.frame x).vec i z)
      ((𝓔'.frame x).vec j z) (((tangentLine M).frame x).vec 0 z)) x)
    (hl : ∀ x v, (∀ v', P x v v' = 0) → v = 0) (hr : ∀ x v', (∀ v, P x v v' = 0) → v' = 0) :
    SerrePair 𝓔 𝓔' :=
  ⟨P, mem_sections_pairing_iff.2 h, hl, hr⟩

/-- The roles of the two bundles can be exchanged. -/
noncomputable def symm (P : SerrePair 𝓔 𝓔') : SerrePair 𝓔' 𝓔 where
  pair x := (P.pair x).flip
  holomorphic := mem_sections_pairing_iff.2 fun x i j =>
    mem_sections_pairing_iff.1 P.holomorphic x j i
  left_injective := P.right_injective
  right_injective := P.left_injective

@[simp]
theorem symm_pair (P : SerrePair 𝓔 𝓔') (x : M) (v : E x) (v' : E' x) :
    P.symm.pair x v' v = P.pair x v v' := rfl

@[simp]
theorem symm_symm (P : SerrePair 𝓔 𝓔') : P.symm.symm = P := rfl

variable (𝓔) in
/-- **The pair `E`, `Hom(E, K)`.** -/
noncomputable def canonical : SerrePair 𝓔 𝓔.homCotangent where
  pair x := LinearMap.id.flip
  holomorphic := by
    refine mem_sections_pairing_iff.2 fun x i j => ?_
    refine (mdifferentiableAt_const (c := if i = j then (1 : ℂ) else 0)).congr_of_eventuallyEq ?_
    filter_upwards [𝓔.homCotangent.baseSet_mem_nhds (𝓔.homCotangent.mem_baseSet x)] with z hz
    exact (𝓔.homCotangent.frame x).coeff_vec_apply hz i j
  left_injective x v h := (Module.forall_dual_apply_eq_zero_iff ℂ v).1 fun φ => by
    have h1 := h (φ.smulRight (LinearMap.id : ℂ →ₗ[ℂ] ℂ))
    have h2 := LinearMap.congr_fun h1 (1 : ℂ)
    exact (mul_one (φ v)).symm.trans h2
  right_injective x v' h := LinearMap.ext h

@[simp]
theorem canonical_pair (x : M) (v : E x) (ℓ : E x →ₗ[ℂ] TangentSpace 𝓘(ℂ, ℂ) x →ₗ[ℂ] ℂ) :
    (canonical 𝓔).pair x v ℓ = ℓ v := rfl

/-- The pair `ℂ`, `K`: the product of a number with a linear functional. -/
noncomputable def trivialCotangent : SerrePair (trivialLine M) (cotangentLine M) where
  pair x := LinearMap.lsmul ℂ _
  holomorphic := by
    refine mem_sections_pairing_iff.2 fun x i j => ?_
    refine (mdifferentiableAt_const (c := (1 : ℂ))).congr_of_eventuallyEq ?_
    filter_upwards [(cotangentLine M).baseSet_mem_nhds ((cotangentLine M).mem_baseSet x)] with z hz
    have h1 := ((cotangentLine M).frame x).coeff_vec_apply hz 0 j
    rw [ite_eq_left (Subsingleton.elim _ _)] at h1
    exact (one_mul _).trans h1
  left_injective x v h := by
    have h1 := LinearMap.congr_fun (h (LinearMap.id : ℂ →ₗ[ℂ] ℂ)) (1 : ℂ)
    exact (mul_one v).symm.trans h1
  right_injective x v' h := by
    have h1 := h (1 : ℂ)
    exact (one_smul ℂ v').symm.trans h1

/-! ### The pairing determines the structure of the partner -/

variable (P : SerrePair 𝓔 𝓔')

/-- The map `E' → Hom(E, K)` given by the pairing is a homomorphism of holomorphic bundles. -/
theorem flip_mem_sections : (fun x => (P.pair x).flip) ∈ (𝓔'.hom 𝓔.homCotangent).sections :=
  HolomorphicBundle.mem_sections_hom_iff.2 fun x j i =>
    mem_sections_pairing_iff.1 P.holomorphic x i j

theorem flip_injective (x : M) : Function.Injective (P.pair x).flip :=
  (injective_iff_map_eq_zero _).2 fun v' h => P.right_injective x v' fun v =>
    LinearMap.congr_fun h v

include P in
private theorem card_le (x : M) : Fintype.card ι' ≤ Fintype.card ι := by
  rw [← (𝓔'.frame x).finrank_eq (𝓔'.mem_baseSet x),
    ← (𝓔.homCotangent.frame x).finrank_eq (𝓔.homCotangent.mem_baseSet x)]
  have := (𝓔.homCotangent.frame x).finiteDimensional (𝓔.homCotangent.mem_baseSet x)
  exact LinearMap.finrank_le_finrank_of_injective (P.flip_injective x)

include P in
/-- The two bundles have the same rank. -/
theorem card_eq [Nonempty M] : Fintype.card ι = Fintype.card ι' :=
  let ⟨x⟩ := ‹Nonempty M›
  le_antisymm (P.symm.card_le x) (P.card_le x)

/-- **The isomorphism `E' ≅ Hom(E, K)`** given by the pairing, in the point `x`. -/
noncomputable def dualEquiv (x : M) :
    E' x ≃ₗ[ℂ] E x →ₗ[ℂ] TangentSpace 𝓘(ℂ, ℂ) x →ₗ[ℂ] ℂ :=
  haveI := (𝓔'.frame x).finiteDimensional (𝓔'.mem_baseSet x)
  haveI := (𝓔.homCotangent.frame x).finiteDimensional (𝓔.homCotangent.mem_baseSet x)
  haveI : Nonempty M := ⟨x⟩
  LinearEquiv.ofInjectiveOfFinrankEq (P.pair x).flip (P.flip_injective x)
    (((𝓔'.frame x).finrank_eq (𝓔'.mem_baseSet x)).trans (P.card_eq.symm.trans
      ((𝓔.homCotangent.frame x).finrank_eq (𝓔.homCotangent.mem_baseSet x)).symm))

@[simp]
theorem dualEquiv_apply (x : M) (v' : E' x) (v : E x) : P.dualEquiv x v' v = P.pair x v v' := rfl

@[simp]
theorem pair_dualEquiv_symm (x : M) (v : E x)
    (ℓ : E x →ₗ[ℂ] TangentSpace 𝓘(ℂ, ℂ) x →ₗ[ℂ] ℂ) :
    P.pair x v ((P.dualEquiv x).symm ℓ) = ℓ v :=
  LinearMap.congr_fun ((P.dualEquiv x).apply_symm_apply ℓ) v

/-- The inverse of the isomorphism `E' ≅ Hom(E, K)` is holomorphic. -/
theorem dualEquiv_symm_mem_sections :
    (fun x => ((P.dualEquiv x).symm : _ →ₗ[ℂ] E' x)) ∈ (𝓔.homCotangent.hom 𝓔').sections :=
  HolomorphicBundle.inverse_mem_sections P.flip_mem_sections
    (fun x => (P.dualEquiv x).symm_apply_apply) fun x => (P.dualEquiv x).apply_symm_apply

/-- **The pairing determines the holomorphic structure of `E'`**: a section `w` of `E'` is
holomorphic if and only if near every point the functions `P(eᵢ, w)(∂/∂z)` are holomorphic, where
`e` is the frame of `E`. -/
theorem mem_sections_iff_pair {w : ∀ x, E' x} : w ∈ 𝓔'.sections ↔
    ∀ x i, MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (fun z => P.pair z ((𝓔.frame x).vec i z) (w z)
      (((tangentLine M).frame x).vec 0 z)) x := by
  have h1 : (fun x => (P.pair x).flip (w x)) ∈ 𝓔.homCotangent.sections ↔
      ∀ x i, MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (fun z => P.pair z ((𝓔.frame x).vec i z) (w z)
        (((tangentLine M).frame x).vec 0 z)) x := HolomorphicBundle.mem_sections_iff_coord
  rw [← h1]
  refine ⟨HolomorphicBundle.hom_apply_mem_sections P.flip_mem_sections, fun h => ?_⟩
  have h2 := HolomorphicBundle.hom_apply_mem_sections P.dualEquiv_symm_mem_sections h
  exact (funext fun x => (P.dualEquiv x).symm_apply_apply (w x)) ▸ h2

/-- Two holomorphic structures on the family `E'` for which the same pairing with `E` is holomorphic
are the same. -/
theorem sameStructure {κ : Type*} [Fintype κ] [DecidableEq κ] {𝓔'' : HolomorphicBundle κ E'}
    (P' : SerrePair 𝓔 𝓔'') (h : P'.pair = P.pair) : 𝓔'.SameStructure 𝓔'' := by
  have h1 := HolomorphicBundle.comp_mem_sections P'.dualEquiv_symm_mem_sections P.flip_mem_sections
  have h2 := HolomorphicBundle.comp_mem_sections P.dualEquiv_symm_mem_sections P'.flip_mem_sections
  rw [← h] at h1
  rw [h] at h2
  have h3 (x : M) : ((P'.dualEquiv x).symm : _ →ₗ[ℂ] E' x) ∘ₗ (P'.pair x).flip = LinearMap.id :=
    LinearMap.ext (P'.dualEquiv x).symm_apply_apply
  have h4 (x : M) : ((P.dualEquiv x).symm : _ →ₗ[ℂ] E' x) ∘ₗ (P.pair x).flip = LinearMap.id :=
    LinearMap.ext (P.dualEquiv x).symm_apply_apply
  exact ⟨funext h3 ▸ h1, funext h4 ▸ h2⟩

/-! ### The bundles `E(D)` and `E'(-D)` -/

/-- **The same pairing is one of `E(D)` and `E'(-D)`.** -/
noncomputable def twist [T1Space M] (D : M →₀ ℤ) : SerrePair (𝓔.twist D) (𝓔'.twist (-D)) where
  pair := P.pair
  holomorphic := by
    refine mem_sections_pairing_iff.2 fun x i j => ?_
    refine (mem_sections_pairing_iff.1 P.holomorphic x i j).congr_of_eventuallyEq ?_
    filter_upwards [(chartAt ℂ x).open_source.mem_nhds (mem_chart_source ℂ x)] with z hz
    rw [HolomorphicBundle.twist_vec, HolomorphicBundle.twist_vec, twistFactor_neg, inv_inv,
      map_smul, map_smul, LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.smul_apply,
      smul_inv_smul₀ (twistFactor_ne_zero hz)]
  left_injective := P.left_injective
  right_injective := P.right_injective

@[simp]
theorem twist_pair [T1Space M] (D : M →₀ ℤ) : (P.twist D).pair = P.pair := rfl

/-! ### The product of a `(0,1)`-form with a section -/

/-- **The 2-form `P(β ∧ w)`**, for a `(0,1)`-form `β` with values in `E` and a section `w` of
`E'`. -/
noncomputable def wedge (β : ZeroOneForm E) (w : ∀ x, E' x) (x : M) :
    TangentSpace 𝓘(ℝ, ℂ) x [⋀^Fin 2]→L[ℝ] ℂ :=
  (P.pair x (β x (tangentOne x)) (w x) (tangentOne x) •
    ContinuousAlternatingMap.wedgeOne dzbar dz : ℂ [⋀^Fin 2]→L[ℝ] ℂ)

variable {P} {β β' : ZeroOneForm E} {w w' : ∀ x, E' x} {f : ∀ x, E x}

theorem wedge_add_left : P.wedge (β + β') w = fun x => P.wedge β w x + P.wedge β' w x := by
  funext x
  refine Eq.trans (congrArg (· • ContinuousAlternatingMap.wedgeOne dzbar dz) ?_) (add_smul _ _ _)
  rw [Pi.add_apply, LinearMap.add_apply, map_add, LinearMap.add_apply, LinearMap.add_apply]

theorem wedge_smul_left (c : ℂ) : P.wedge (c • β) w = fun x => c • P.wedge β w x := by
  funext x
  refine Eq.trans (congrArg (· • ContinuousAlternatingMap.wedgeOne dzbar dz) ?_) (mul_smul _ _ _)
  rw [Pi.smul_apply, LinearMap.smul_apply, map_smul, LinearMap.smul_apply, LinearMap.smul_apply,
    smul_eq_mul]

theorem wedge_add_right : P.wedge β (w + w') = fun x => P.wedge β w x + P.wedge β w' x := by
  funext x
  refine Eq.trans (congrArg (· • ContinuousAlternatingMap.wedgeOne dzbar dz) ?_) (add_smul _ _ _)
  rw [Pi.add_apply, map_add, LinearMap.add_apply]

theorem wedge_smul_right (c : ℂ) : P.wedge β (c • w) = fun x => c • P.wedge β w x := by
  funext x
  refine Eq.trans (congrArg (· • ContinuousAlternatingMap.wedgeOne dzbar dz) ?_) (mul_smul _ _ _)
  rw [Pi.smul_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]

/-- In the frame at `y` the form `P(β ∧ w)` is the sum of `βᵢ ∧ P(eᵢ, w)`. -/
theorem wedge_eq_sum (P : SerrePair 𝓔 𝓔') (β : ZeroOneForm E) (w : ∀ x, E' x) {x y : M}
    (hx : x ∈ (𝓔.frame y).baseSet) : P.wedge β w x = ∑ i, RiemannSurface.wedge
      (𝓔.coordForm y β i) (fun z => toOneForm (P.pair z ((𝓔.frame y).vec i z) (w z))) x := by
  have h1 (i : ι) : RiemannSurface.wedge (𝓔.coordForm y β i)
      (fun z => toOneForm (P.pair z ((𝓔.frame y).vec i z) (w z))) x =
        (((𝓔.frame y).coeff x (β x (tangentOne x)) i * P.pair x ((𝓔.frame y).vec i x) (w x)
          (tangentOne x)) • ContinuousAlternatingMap.wedgeOne dzbar dz : ℂ [⋀^Fin 2]→L[ℝ] ℂ) :=
    wedgeOne_smul_dzbar_smul_dz _ _
  refine Eq.trans ?_ (Finset.sum_congr rfl fun i _ => (h1 i).symm)
  refine Eq.trans (congrArg (· • ContinuousAlternatingMap.wedgeOne dzbar dz) ?_)
    (Finset.sum_smul ..)
  conv_lhs => rw [← (𝓔.frame y).sum_coeff x hx (β x (tangentOne x))]
  rw [map_sum, LinearMap.sum_apply, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul]

/-- The form `P(β ∧ w)` is smooth. -/
theorem contMDiffFormOn_wedge (hβ : 𝓔.IsSmoothForm β) (hw : 𝓔'.IsSmooth w) :
    ContMDiffFormOn 𝓘(ℝ, ℂ) ∞ (P.wedge β w) univ := by
  have h1 := (HolomorphicBundle.isSmooth_of_mem_sections P.flip_mem_sections).hom_apply hw
  refine .of_locally le_rfl fun y _ => ⟨(𝓔.homCotangent.frame y).baseSet,
    (𝓔.homCotangent.frame y).isOpen_baseSet, 𝓔.homCotangent.mem_baseSet y, ?_⟩
  refine (ContMDiffFormOn.finset_sum Finset.univ fun i _ => ((hβ y i).mono fun z hz => ?_).wedge
    (contMDiffFormOn_toOneForm_of_coord (p := y) (fun z hz => ?_) fun z hz => ?_)).congr
      fun z hz => P.wedge_eq_sum β w (y := y) ?_
  · exact hz.1
  · rw [← cotangentLine_baseSet]
    exact hz.2
  · exact h1.contMDiffAt hz i
  · exact hz.1

/-- **The homomorphism `E → E(Z)` does not change the integrals.** For a `(0,1)`-form `β` with
values in `E` and a section `w` of `E'(-Z)` the 2-forms of the pair `E(Z)`, `E'(-Z)` and of the pair
`E`, `E'` are equal. -/
theorem wedge_inclusion [T1Space M] (Z : M →₀ ℤ) (β : ZeroOneForm E) (w : ∀ x, E' x) :
    (P.twist Z).wedge (fun x => (HolomorphicBundle.inclusion E 0 Z x).comp (β x)) w =
      P.wedge β fun x => HolomorphicBundle.inclusion E' (-Z) 0 x (w x) := by
  funext x
  refine congrArg (· • ContinuousAlternatingMap.wedgeOne dzbar dz) ?_
  change P.pair x (HolomorphicBundle.inclusion E 0 Z x (β x (tangentOne x))) (w x) _ =
    P.pair x (β x (tangentOne x)) (HolomorphicBundle.inclusion E' (-Z) 0 x (w x)) _
  by_cases h : Z x = 0
  · rw [HolomorphicBundle.inclusion_apply_of_eq (D := 0) (D' := Z) (by simp [h]),
      HolomorphicBundle.inclusion_apply_of_eq (D := -Z) (D' := 0) (by simp [h])]
  · rw [HolomorphicBundle.inclusion_apply_of_ne (D := 0) (D' := Z) (by simpa using Ne.symm h),
      HolomorphicBundle.inclusion_apply_of_ne (D := -Z) (D' := 0) (by simpa using h)]
    simp

/-- `d P(f, w) = P(∂̄f ∧ w) + P(∂̄w ∧ f)`. -/
theorem mextDeriv_pair (hf : 𝓔.IsSmooth f) (hw : 𝓔'.IsSmooth w) (x : M) :
    mextDeriv 𝓘(ℝ, ℂ) (fun x => toOneForm (P.pair x (f x) (w x))) x =
      P.wedge (𝓔.dbar f) w x + P.symm.wedge (𝓔'.dbar w) f x := by
  have h1 := HolomorphicBundle.isSmooth_of_mem_sections P.holomorphic
  have h2 := h1.hom_apply hf
  have h3 : (cotangentLine M).dbar (fun x => P.pair x (f x) (w x)) x (tangentOne x) =
      P.pair x (𝓔.dbar f x (tangentOne x)) (w x) + P.pair x (f x) (𝓔'.dbar w x (tangentOne x)) := by
    rw [HolomorphicBundle.dbar_hom_apply h2 hw,
      HolomorphicBundle.dbar_hom_apply_of_mem_sections P.holomorphic hf]
    rfl
  refine (mextDeriv_toOneForm (h2.hom_apply hw) x).trans ?_
  refine Eq.trans (congrArg (· • ContinuousAlternatingMap.wedgeOne dzbar dz) ?_) (add_smul _ _ _)
  rw [h3]
  rfl

section compact

variable [CompactSpace M] [T2Space M]

theorem integral_wedge_add_left (hβ : 𝓔.IsSmoothForm β) (hβ' : 𝓔.IsSmoothForm β')
    (hw : 𝓔'.IsSmooth w) :
    integral (P.wedge (β + β') w) = integral (P.wedge β w) + integral (P.wedge β' w) := by
  rw [wedge_add_left]
  exact integral_add ((contMDiffFormOn_wedge hβ hw).of_le (by simp))
    ((contMDiffFormOn_wedge hβ' hw).of_le (by simp))

theorem integral_wedge_smul_left (c : ℂ) :
    integral (P.wedge (c • β) w) = c * integral (P.wedge β w) := by
  rw [wedge_smul_left]
  exact integral_smul c _

theorem integral_wedge_add_right (hβ : 𝓔.IsSmoothForm β) (hw : 𝓔'.IsSmooth w)
    (hw' : 𝓔'.IsSmooth w') :
    integral (P.wedge β (w + w')) = integral (P.wedge β w) + integral (P.wedge β w') := by
  rw [wedge_add_right]
  exact integral_add ((contMDiffFormOn_wedge hβ hw).of_le (by simp))
    ((contMDiffFormOn_wedge hβ hw').of_le (by simp))

theorem integral_wedge_smul_right (c : ℂ) :
    integral (P.wedge β (c • w)) = c * integral (P.wedge β w) := by
  rw [wedge_smul_right]
  exact integral_smul c _

/-- **Stokes' theorem for the pairing**: `∫ P(∂̄f ∧ w) = -∫ P(∂̄w ∧ f)`. -/
theorem integral_wedge_dbar (hf : 𝓔.IsSmooth f) (hw : 𝓔'.IsSmooth w) :
    integral (P.wedge (𝓔.dbar f) w) = -integral (P.symm.wedge (𝓔'.dbar w) f) := by
  have h1 := HolomorphicBundle.isSmooth_of_mem_sections P.holomorphic
  have h2 := integral_mextDeriv ((contMDiffFormOn_toOneForm ((h1.hom_apply hf).hom_apply hw)).of_le
    (by simp))
  rw [show mextDeriv 𝓘(ℝ, ℂ) _ = _ from funext (mextDeriv_pair (P := P) hf hw), integral_add
    ((contMDiffFormOn_wedge hf.dbar hw).of_le (by simp))
    ((contMDiffFormOn_wedge hw.dbar hf).of_le (by simp))] at h2
  exact eq_neg_of_add_eq_zero_left h2

/-- `∫ P(∂̄f ∧ w) = 0` for a holomorphic section `w`. -/
theorem integral_wedge_dbar_of_mem_sections (hf : 𝓔.IsSmooth f) (hw : w ∈ 𝓔'.sections) :
    integral (P.wedge (𝓔.dbar f) w) = 0 := by
  have h1 : P.symm.wedge (𝓔'.dbar w) f = fun x => (0 : ℂ) • P.symm.wedge (𝓔'.dbar w) f x := by
    funext x
    rw [zero_smul, SerrePair.wedge, HolomorphicBundle.dbar_eq_zero hw]
    refine (congrArg (· • ContinuousAlternatingMap.wedgeOne dzbar dz) ?_).trans (zero_smul _ _)
    simp
  rw [integral_wedge_dbar hf (HolomorphicBundle.isSmooth_of_mem_sections hw), h1, integral_smul,
    zero_mul, neg_zero]

/-! ### Separation -/

private theorem eq_zero_of_smul_wedgeOne {c : ℂ}
    (h : (c • ContinuousAlternatingMap.wedgeOne dzbar dz : ℂ [⋀^Fin 2]→L[ℝ] ℂ) = 0) : c = 0 := by
  have h1 := DFunLike.congr_fun h ![1, Complex.I]
  rw [_root_.smul_apply, ContinuousAlternatingMap.wedgeOne_apply] at h1
  simpa [dz_apply, dzbar_apply, ← two_mul] using h1

/-- If the integrals `∫ P(β ∧ g w)` are zero for all smooth functions `g`, then `P(β ∧ w) = 0`. -/
private theorem pair_eq_zero (hβ : 𝓔.IsSmoothForm β) (hw : 𝓔'.IsSmooth w)
    (h : ∀ g : M → ℂ, ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ g →
      integral (P.wedge β fun x => g x • w x) = 0) (x : M) :
    P.pair x (β x (tangentOne x)) (w x) (tangentOne x) = 0 := by
  have h1 : P.wedge β w = 0 := eq_zero_of_forall_integral_smul
    ((contMDiffFormOn_wedge hβ hw).of_le (by simp)) fun g hg => by
      refine Eq.trans (congrArg integral (funext fun x => ?_))
        (h (fun x => (g x : ℂ)) (Complex.ofRealCLM.contDiff.contMDiff.comp hg))
      refine (smul_smul _ _ _).trans (congrArg (· • ContinuousAlternatingMap.wedgeOne dzbar dz) ?_)
      rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
  exact eq_zero_of_smul_wedgeOne (congrFun h1 x)

/-- **The integrals separate the smooth `(0,1)`-forms.** If `∫ P(β ∧ w) = 0` for all smooth sections
`w` of `E'`, then `β = 0`. -/
theorem eq_zero_of_forall_integral_wedge (hβ : 𝓔.IsSmoothForm β)
    (h : ∀ w, 𝓔'.IsSmooth w → integral (P.wedge β w) = 0) : β = 0 := by
  refine funext fun x => zeroOneForm_ext ?_
  rw [Pi.zero_apply, LinearMap.zero_apply]
  refine P.left_injective x _ fun v' => linearMap_ext_tangentOne ?_
  obtain ⟨w, hw, rfl⟩ := HolomorphicBundle.exists_isSmooth_eq (𝓔 := 𝓔') x v'
  exact pair_eq_zero hβ hw (fun g hg => h _ (hw.smul hg)) x

/-- **The integrals separate the smooth sections.** If `∫ P(β ∧ w) = 0` for all smooth
`(0,1)`-forms `β` with values in `E`, then `w = 0`. -/
theorem eq_zero_of_forall_integral_wedge_right (hw : 𝓔'.IsSmooth w)
    (h : ∀ β, 𝓔.IsSmoothForm β → integral (P.wedge β w) = 0) : w = 0 := by
  refine funext fun x => P.right_injective x _ fun v => linearMap_ext_tangentOne ?_
  obtain ⟨f, hf, rfl⟩ := HolomorphicBundle.exists_isSmooth_eq (𝓔 := 𝓔) x v
  -- a smooth form `γ` of type `(0,1)` that is not zero in `x`
  obtain ⟨u, hu, hu'⟩ := HolomorphicBundle.exists_isSmooth_eq (𝓔 := cotangentLine M) x
    (LinearMap.id : ℂ →ₗ[ℂ] ℂ)
  let γ := conjForm fun x => toOneForm (u x)
  have hγ : IsZeroOne γ := (isOneZero_toOneForm u).conjForm
  have hγ' : ContMDiffFormOn 𝓘(ℝ, ℂ) ∞ γ univ := (contMDiffFormOn_toOneForm hu).conjForm
  have h1 : γ x ![(1 : ℂ)] = 1 := by
    refine (congrArg (starRingEnd ℂ) ((toOneForm_apply (u x) ![(1 : ℂ)]).trans ?_)).trans
      (map_one _)
    exact LinearMap.congr_fun hu' (1 : ℂ)
  have h2 := pair_eq_zero (P := P) (hf.tensor hγ hγ') hw (fun g hg => ?_) x
  · rw [HolomorphicBundle.tensor_apply_one, h1, one_smul] at h2
    exact h2
  · have h3 : P.wedge (HolomorphicBundle.tensor γ f) (fun x => g x • w x) =
        P.wedge (HolomorphicBundle.tensor γ fun x => g x • f x) w := by
      funext z
      refine congrArg (· • ContinuousAlternatingMap.wedgeOne dzbar dz) ?_
      rw [HolomorphicBundle.tensor_apply_one, HolomorphicBundle.tensor_apply_one, smul_comm]
      simp only [map_smul, LinearMap.smul_apply]
    rw [h3]
    exact h _ ((hf.smul hg).tensor hγ hγ')

end compact

/-! ### The examples `ℂ`, `K` and `T`, `K²` -/

variable (M) in
/-- **The pair `T`, `K²`.** -/
noncomputable def tangentQuadratic : SerrePair (tangentLine M) (quadraticLine M) :=
  canonical (tangentLine M)

/-- For the pair `ℂ`, `K` the 2-form `P(∂̄f ∧ w)` is the product `∂̄f ∧ w` of 1-forms. -/
theorem wedge_trivialCotangent (f : M → ℂ) (w : ∀ x : M, TangentSpace 𝓘(ℂ, ℂ) x →ₗ[ℂ] ℂ) :
    trivialCotangent.wedge ((trivialLine M).dbar f) w =
      RiemannSurface.wedge (RiemannSurface.dbar f) fun x => toOneForm (w x) := by
  funext x
  have h1 := (isZeroOne_dbar f).eq_smul_dzbar x
  refine Eq.trans ?_ ((congrArg (fun α : ℂ [⋀^Fin 1]→L[ℝ] ℂ =>
    ContinuousAlternatingMap.wedgeOne α (w x (tangentOne x) • dz)) h1).trans
      (wedgeOne_smul_dzbar_smul_dz _ _)).symm
  refine congrArg (· • ContinuousAlternatingMap.wedgeOne dzbar dz) ?_
  exact congrArg (· * w x (tangentOne x)) (dbar_trivialLine f x)

end SerrePair

end RiemannSurface
