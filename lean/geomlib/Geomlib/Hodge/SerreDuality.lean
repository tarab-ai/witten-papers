/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Hodge.DbarPerturbation
import Geomlib.Hodge.RiemannSurface
import Geomlib.Manifold.SerrePair

/-!
# Serre duality for holomorphic vector bundles

Let `E` be a holomorphic vector bundle on a compact Riemann surface `M`, and let `E'` be the partner
of `E` with the pairing `P : E × E' → K` (`RiemannSurface.SerrePair`), for example `Hom(E, K)`. The
theorems have no metric and no space `L²` in their statements.

* `HolomorphicBundle.finiteDimensional_sections`: **the space `H⁰(E)` of holomorphic sections has
  finite dimension.**
* `SerrePair.exists_dbar_eq_iff`: **the equation `∂̄f = β`** for a smooth `(0,1)`-form `β` with
  values in `E` has a smooth solution `f` if and only if `∫ P(β ∧ w) = 0` for every holomorphic
  section `w` of `E'`.
* `SerrePair.exists_forall_integral_eq`: every linear functional on `H⁰(E')` is `w ↦ ∫ P(β ∧ w)` for
  such a form `β`.
* `HolomorphicBundle.CohomologyOne`: the first cohomology `H¹(E)`, the smooth `(0,1)`-forms modulo
  the forms `∂̄f`. `SerrePair.serreDuality`: **`H¹(E)` is the dual of `H⁰(E')`**, by
  `[β] ↦ (w ↦ ∫ P(β ∧ w))`. So it has finite dimension, and `SerrePair.finrank_cohomologyOne`:
  `dim H¹(E) = dim H⁰(E')`. With `SerrePair.symm` the same holds with `E` and `E'` exchanged.
* `RiemannSurface.serreDuality_trivialCotangent`: for the pair `ℂ`, `K` this is
  `RiemannSurface.serreDuality`.

**The proof** reduces the statements to those about the operator `∂̄ + a` on functions with values
in `ℂⁿ`, where `a` is a matrix of smooth `(0,1)`-forms (`Geomlib.Hodge.DbarPerturbation`).

* `HolomorphicBundle.exists_trivialEmbedding`: **`E` is a smooth direct summand of a trivial
  bundle**: there are smooth homomorphisms `ι : E → ℂⁿ` and `π : ℂⁿ → E` with `πι = 1`.
* `HolomorphicBundle.TrivialEmbedding.operator`: the operator
  `𝒟U = ι ∂̄(πU) + (1 - ιπ) ∂̄((1 - ιπ)U)` on the sections of the trivial bundle. It is `∂̄ + a`
  (`TrivialEmbedding.dbarAdd_matrix`), and `𝒟ι = ι∂̄`, `π𝒟 = ∂̄π`. So a solution `U` of `𝒟U = ιβ`
  gives the solution `πU` of `∂̄f = β`.
* `SerrePair.exists_isSmooth_wedge_eq`: the solutions `W` of the transposed equation give sections
  `w` of `E'` with `P(β ∧ w) = ∑ (ιβ)ₖ ∧ Wₖ`. They are holomorphic by Stokes' theorem and the
  separation theorem.
-/

open Set Filter Module
open scoped Manifold Topology RiemannSurface

local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace RiemannSurface

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ, ℂ) 1 M]
  {ι ι' κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] [Fintype κ]
  [DecidableEq κ] {E E' : M → Type*} [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
  [∀ x, AddCommGroup (E' x)] [∀ x, Module ℂ (E' x)]

namespace HolomorphicBundle

/-! ### Smooth homomorphisms -/

section smoothHom

variable {G : M → Type*} [∀ x, AddCommGroup (G x)] [∀ x, Module ℂ (G x)]
  {𝓔 : HolomorphicBundle ι E} {𝓖 : HolomorphicBundle κ G}

/-- The composition of smooth homomorphisms is smooth. -/
theorem IsSmooth.hom_comp {μ : Type*} [Fintype μ] [DecidableEq μ] {H : M → Type*}
    [∀ x, AddCommGroup (H x)] [∀ x, Module ℂ (H x)] {𝓗 : HolomorphicBundle μ H}
    {B : ∀ x, G x →ₗ[ℂ] H x} {A : ∀ x, E x →ₗ[ℂ] G x} (hB : (𝓖.hom 𝓗).IsSmooth B)
    (hA : (𝓔.hom 𝓖).IsSmooth A) : (𝓔.hom 𝓗).IsSmooth fun x => (B x).comp (A x) := by
  refine isSmooth_iff.2 fun x q => ?_
  exact (contMDiffAt_finsetSum fun j _ => (isSmooth_iff.1 hB x (q.1, j)).mul_complex
    (isSmooth_iff.1 hA x (j, q.2))).congr_of_eventuallyEq
      (eventually_of_mem (𝓖.baseSet_mem_nhds (𝓖.mem_baseSet x)) fun z hz =>
        coeff_hom_apply hz (B z) (A z ((𝓔.frame x).vec q.2 z)) q.1)

/-- A homomorphism from a trivial bundle is smooth if and only if its columns are smooth
sections. -/
theorem isSmooth_hom_trivialBundle {A : ∀ x : M, (κ → ℂ) →ₗ[ℂ] E x} :
    ((trivialBundle M κ).hom 𝓔).IsSmooth A ↔
      ∀ k, 𝓔.IsSmooth fun x => A x (Pi.single k 1) :=
  ⟨fun h k => isSmooth_iff.2 fun x i => isSmooth_iff.1 h x (i, k), fun h =>
    isSmooth_iff.2 fun x q => isSmooth_iff.1 (h q.2) x q.1⟩

theorem isSmooth_const_trivialBundle (c : κ → ℂ) : (trivialBundle M κ).IsSmooth fun _ => c :=
  isSmooth_trivialBundle.2 fun _ => contMDiff_const

theorem dbar_const_trivialBundle (c : κ → ℂ) (x : M) :
    (trivialBundle M κ).dbar (fun _ => c) x = 0 := by
  have h1 : (fun _ => c) ∈ (trivialBundle M κ).sections :=
    (mem_sections_trivialBundle (F := fun _ : M => c)).2 fun k => mdifferentiable_const (c := c k)
  exact dbar_eq_zero h1 x

end smoothHom

/-! ### The embedding of a bundle in a trivial bundle -/

/-- **A smooth embedding of the bundle `E` in the trivial bundle** with the fibre `κ → ℂ`, together
with a smooth projection to `E`. By `exists_trivialEmbedding` it exists if `M` is compact. The two
homomorphisms are not holomorphic in general. -/
structure TrivialEmbedding (𝓔 : HolomorphicBundle ι E) (κ : Type*) [Fintype κ]
    [DecidableEq κ] where
  /-- the embedding -/
  incl : ∀ x, E x →ₗ[ℂ] κ → ℂ
  /-- the projection -/
  proj : ∀ x, (κ → ℂ) →ₗ[ℂ] E x
  isSmooth_incl : (𝓔.hom (trivialBundle M κ)).IsSmooth incl
  isSmooth_proj : ((trivialBundle M κ).hom 𝓔).IsSmooth proj
  proj_incl : ∀ x v, proj x (incl x v) = v

variable (𝓔 : HolomorphicBundle ι E)

/-- The coordinates in the frame at `y`, multiplied by a smooth function with support in the domain
of this frame, are a smooth homomorphism. -/
private theorem contMDiffAt_mul_change {χ : M → ℂ} (hχ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ χ) {y : M}
    (hs : tsupport χ ⊆ (𝓔.frame y).baseSet) (i j : ι) (x : M) :
    ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (fun z => χ z * 𝓔.change y x i j z) x := by
  by_cases hx : x ∈ tsupport χ
  · exact (hχ x).mul_complex (𝓔.contMDiffAt_change (hs hx) (𝓔.mem_baseSet x) i j)
  · refine (contMDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
    filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hx] with z hz
    simp [hz]

/-- **A holomorphic vector bundle on a compact Riemann surface is a smooth direct summand of a
trivial bundle.** -/
theorem exists_trivialEmbedding [CompactSpace M] [T2Space M] :
    ∃ n : ℕ, Nonempty (𝓔.TrivialEmbedding (Fin n)) := by
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun y => (𝓔.frame y).baseSet)
    (fun y => (𝓔.frame y).isOpen_baseSet) fun x _ => mem_iUnion.2 ⟨x, 𝓔.mem_baseSet x⟩
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, ℂ) isClosed_univ
    (fun y : t => (𝓔.frame y).baseSet) (fun y => (𝓔.frame y).isOpen_baseSet) fun x hx => by
      simpa using ht hx
  -- the sum of the squares of the functions
  let S (x : M) : ℝ := ∑ y, ρ y x ^ 2
  have hS (x : M) : S x ≠ 0 := by
    intro h
    have h1 := ρ.sum_eq_one (mem_univ x)
    rw [finsum_eq_sum_of_fintype, Finset.sum_eq_zero fun y _ =>
      pow_eq_zero_iff two_ne_zero |>.1 ((Finset.sum_eq_zero_iff_of_nonneg fun y _ =>
        sq_nonneg (ρ y x)).1 h y (Finset.mem_univ y))] at h1
    exact zero_ne_one h1
  have hS' : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ S :=
    contMDiff_finsetSum fun y _ => (ρ y).contMDiff.pow 2
  let χ (y : t) (x : M) : ℂ := (ρ y x : ℂ)
  let σ (y : t) (x : M) : ℂ := (((S x)⁻¹ * ρ y x : ℝ) : ℂ)
  have hχ (y : t) : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (χ y) :=
    Complex.ofRealCLM.contDiff.contMDiff.comp (ρ y).contMDiff
  have hσ (y : t) : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (σ y) :=
    Complex.ofRealCLM.contDiff.contMDiff.comp ((hS'.inv₀ hS).mul (ρ y).contMDiff)
  have hχs (y : t) : tsupport (χ y) ⊆ (𝓔.frame y).baseSet :=
    (closure_mono fun z hz => by
      intro h
      exact hz (by simp [χ, h])).trans (hρ y)
  have hσs (y : t) : tsupport (σ y) ⊆ (𝓔.frame y).baseSet :=
    (closure_mono fun z hz => by
      intro h
      exact hz (by simp [σ, h])).trans (hρ y)
  let e : t × ι ≃ Fin (Fintype.card (t × ι)) := Fintype.equivFin (t × ι)
  refine ⟨_, ⟨{
    incl := fun x => LinearMap.pi fun k => χ (e.symm k).1 x •
      ((LinearMap.proj (e.symm k).2 : (ι → ℂ) →ₗ[ℂ] ℂ) ∘ₗ (𝓔.frame (e.symm k).1).coeff x)
    proj := fun x => Fintype.linearCombination ℂ fun k =>
      σ (e.symm k).1 x • (𝓔.frame (e.symm k).1).vec (e.symm k).2 x
    isSmooth_incl := isSmooth_iff.2 fun x q =>
      𝓔.contMDiffAt_mul_change (hχ (e.symm q.1).1) (hχs _) (e.symm q.1).2 q.2 x
    isSmooth_proj := isSmooth_hom_trivialBundle.2 fun k => by
      simpa [Fintype.linearCombination_apply_single] using
        isSmooth_smul_vec (hσ (e.symm k).1) (hσs _) (e.symm k).2
    proj_incl := fun x v => ?_ }⟩⟩
  rw [Fintype.linearCombination_apply, ← e.sum_comp, Fintype.sum_prod_type]
  simp only [e.symm_apply_apply, LinearMap.pi_apply, LinearMap.smul_apply, LinearMap.comp_apply,
    LinearMap.proj_apply, smul_eq_mul]
  have h1 (y : t) : ∑ i, (χ y x * (𝓔.frame y).coeff x v i) • σ y x • (𝓔.frame y).vec i x =
      ((((S x)⁻¹ * ρ y x ^ 2 : ℝ)) : ℂ) • v := by
    by_cases hy : x ∈ (𝓔.frame y).baseSet
    · conv_rhs => rw [← (𝓔.frame y).sum_coeff x hy v, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_smul, smul_smul]
      congr 1
      simp only [χ, σ]
      push_cast
      ring
    · have h2 : ρ y x = 0 := by
        by_contra h
        exact hy (hρ y (subset_closure h))
      simp [χ, h2]
  rw [Finset.sum_congr rfl fun y _ => h1 y, ← Finset.sum_smul, ← Complex.ofReal_sum,
    ← Finset.mul_sum, inv_mul_cancel₀ (hS x), Complex.ofReal_one, one_smul]

/-! ### The operator `∂̄ + a` on the trivial bundle -/

/-- The components of a `(0,1)`-form with values in the trivial bundle, as 1-forms with complex
values. -/
noncomputable def _root_.RiemannSurface.formComponent (β : ZeroOneForm fun _ : M => κ → ℂ) (k : κ) :
    ∀ x : M, TangentSpace 𝓘(ℝ, ℂ) x [⋀^Fin 1]→L[ℝ] ℂ :=
  fun x => (β x (tangentOne x) k • dzbar : ℂ [⋀^Fin 1]→L[ℝ] ℂ)

section formComponent

variable {β γ : ZeroOneForm fun _ : M => κ → ℂ}

omit [IsManifold 𝓘(ℂ, ℂ) 1 M] [Fintype κ] [DecidableEq κ] in
theorem _root_.RiemannSurface.formComponent_apply (β : ZeroOneForm fun _ : M => κ → ℂ) (k : κ)
    (x : M) (v : Fin 1 → ℂ) :
    formComponent β k x v = β x (tangentOne x) k * starRingEnd ℂ (v 0) := rfl

omit [IsManifold 𝓘(ℂ, ℂ) 1 M] in
theorem _root_.RiemannSurface.isZeroOne_smul_dzbar (g : M → ℂ) :
    IsZeroOne fun x : M => (g x • dzbar : ℂ [⋀^Fin 1]→L[ℝ] ℂ) := fun x v => by
  have h1 (c w : ℂ) : c * starRingEnd ℂ (Complex.I * w) = -Complex.I * (c * starRingEnd ℂ w) := by
    rw [map_mul, Complex.conj_I]
    ring
  exact h1 _ v

omit [IsManifold 𝓘(ℂ, ℂ) 1 M] [Fintype κ] [DecidableEq κ] in
theorem _root_.RiemannSurface.isZeroOne_formComponent (β : ZeroOneForm fun _ : M => κ → ℂ) (k : κ) :
    IsZeroOne (formComponent β k) := isZeroOne_smul_dzbar _

theorem IsSmoothForm.formComponent (h : (trivialBundle M κ).IsSmoothForm β) (k : κ) :
    ContMDiffFormOn 𝓘(ℝ, ℂ) ∞ (formComponent β k) univ :=
  .of_locally le_rfl fun y _ => ⟨univ, isOpen_univ, mem_univ y, h y k⟩

omit [IsManifold 𝓘(ℂ, ℂ) 1 M] [Fintype κ] [DecidableEq κ] in
/-- A form is determined by its components. -/
theorem _root_.RiemannSurface.eq_of_formComponent_eq
    (h : ∀ k, formComponent β k = formComponent γ k) : β = γ :=
  funext fun x => zeroOneForm_ext (E := fun _ : M => κ → ℂ) (funext fun k => by
    have h1 := (formComponent_apply β k x ![1]).symm.trans
      ((DFunLike.congr_fun (congrFun (h k) x) ![(1 : ℂ)]).trans (formComponent_apply γ k x ![1]))
    simpa using h1)

end formComponent

namespace TrivialEmbedding

variable {𝓔} (J : 𝓔.TrivialEmbedding κ)

/-- The projection of the trivial bundle to the complement of `E`. -/
def compl (x : M) : (κ → ℂ) →ₗ[ℂ] κ → ℂ := LinearMap.id - J.incl x ∘ₗ J.proj x

omit [IsManifold 𝓘(ℂ, ℂ) 1 M] in
theorem compl_apply (x : M) (u : κ → ℂ) : J.compl x u = u - J.incl x (J.proj x u) := rfl

omit [IsManifold 𝓘(ℂ, ℂ) 1 M] in
@[simp]
theorem compl_incl (x : M) (v : E x) : J.compl x (J.incl x v) = 0 := by
  rw [compl_apply, J.proj_incl, sub_self]

omit [IsManifold 𝓘(ℂ, ℂ) 1 M] in
@[simp]
theorem proj_compl (x : M) (u : κ → ℂ) : J.proj x (J.compl x u) = 0 := by
  rw [compl_apply, map_sub, J.proj_incl, sub_self]

theorem isSmooth_compl :
    ((trivialBundle M κ).hom (trivialBundle M κ)).IsSmooth J.compl :=
  isSmooth_hom_trivialBundle.2 fun k => (isSmooth_const_trivialBundle (Pi.single k 1)).sub
    (J.isSmooth_incl.hom_apply (isSmooth_hom_trivialBundle.1 J.isSmooth_proj k))

/-- **The operator `𝒟U = ι ∂̄(πU) + (1 - ιπ) ∂̄((1 - ιπ)U)`** on the sections of the trivial bundle,
where `ι` is the embedding of `E` and `π` the projection. It is `∂̄ + a` with a matrix `a` of smooth
forms (`operator_eq`), and on `E` it is the operator `∂̄` of `E` (`operator_incl`,
`proj_operator`). -/
noncomputable def operator (U : M → κ → ℂ) : ZeroOneForm fun _ : M => κ → ℂ := fun x =>
  (J.incl x).comp (𝓔.dbar (fun x => J.proj x (U x)) x) +
    (J.compl x).comp ((trivialBundle M κ).dbar (fun x => J.compl x (U x)) x)

/-- **`𝒟 ι = ι ∂̄`.** -/
theorem operator_incl (f : ∀ x, E x) :
    J.operator (fun x => J.incl x (f x)) = fun x => (J.incl x).comp (𝓔.dbar f x) := by
  funext x
  have h1 : (trivialBundle M κ).dbar (fun x => J.compl x (J.incl x (f x))) x = 0 := by
    rw [show (fun x => J.compl x (J.incl x (f x))) = 0 from funext fun x => J.compl_incl x _]
    exact dbar_eq_zero (zero_mem _) x
  rw [operator, h1, LinearMap.comp_zero, add_zero]
  simp only [J.proj_incl]

omit [IsManifold 𝓘(ℂ, ℂ) 1 M] in
/-- **`π 𝒟 = ∂̄ π`.** -/
theorem proj_operator (U : M → κ → ℂ) (x : M) :
    (J.proj x).comp (J.operator U x) = 𝓔.dbar (fun x => J.proj x (U x)) x :=
  LinearMap.ext fun v => by
    rw [operator, LinearMap.comp_apply, LinearMap.add_apply, map_add, LinearMap.comp_apply,
      LinearMap.comp_apply, J.proj_incl, proj_compl, add_zero]

/-- The matrix `a` of the operator `𝒟 = ∂̄ + a`. Its columns are the values of `𝒟` on the constant
sections. -/
noncomputable def matrix (i j : κ) : ∀ x : M, TangentSpace 𝓘(ℝ, ℂ) x [⋀^Fin 1]→L[ℝ] ℂ :=
  formComponent (J.operator fun _ => Pi.single j 1) i

theorem isSmoothForm_operator {U : M → κ → ℂ} (hU : (trivialBundle M κ).IsSmooth U) :
    (trivialBundle M κ).IsSmoothForm (J.operator U) :=
  (IsSmoothForm.hom_apply J.isSmooth_incl (J.isSmooth_proj.hom_apply hU).dbar).add
    (IsSmoothForm.hom_apply J.isSmooth_compl (J.isSmooth_compl.hom_apply hU).dbar)

theorem contMDiffFormOn_matrix (i j : κ) : ContMDiffFormOn 𝓘(ℝ, ℂ) ∞ (J.matrix i j) univ :=
  (J.isSmoothForm_operator (isSmooth_const_trivialBundle _)).formComponent i

omit [IsManifold 𝓘(ℂ, ℂ) 1 M] in
theorem isZeroOne_matrix (i j : κ) : IsZeroOne (J.matrix i j) := isZeroOne_formComponent _ i

/-- **`𝒟 = ∂̄ + a`**, with a matrix `a` of forms. -/
theorem operator_eq {U : M → κ → ℂ} (hU : (trivialBundle M κ).IsSmooth U) (x : M) :
    J.operator U x (tangentOne x) = (trivialBundle M κ).dbar U x (tangentOne x) +
      ∑ j, U x j • J.operator (fun _ => Pi.single j 1) x (tangentOne x) := by
  -- the rule of Leibniz for the two terms
  have key {U : M → κ → ℂ} (hU : (trivialBundle M κ).IsSmooth U) :
      J.operator U x (tangentOne x) = (trivialBundle M κ).dbar U x (tangentOne x) +
        (J.incl x (((trivialBundle M κ).hom 𝓔).dbar J.proj x (tangentOne x) (U x)) +
          J.compl x (((trivialBundle M κ).hom (trivialBundle M κ)).dbar J.compl x (tangentOne x)
            (U x))) := by
    set d := (trivialBundle M κ).dbar U x (tangentOne x) with hd
    have h1 : J.incl x (J.proj x d) + J.compl x (J.compl x d) = d := by
      rw [compl_apply _ _ (J.compl x d), proj_compl, map_zero, sub_zero, compl_apply]
      abel
    rw [operator, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      dbar_hom_apply J.isSmooth_proj hU, dbar_hom_apply J.isSmooth_compl hU, ← hd, map_add, map_add]
    conv_rhs => rw [← h1]
    abel
  rw [key hU]
  congr 1
  have h2 (j : κ) : J.operator (fun _ => Pi.single j 1) x (tangentOne x) =
      J.incl x (((trivialBundle M κ).hom 𝓔).dbar J.proj x (tangentOne x) (Pi.single j 1)) +
        J.compl x (((trivialBundle M κ).hom (trivialBundle M κ)).dbar J.compl x (tangentOne x)
          (Pi.single j 1)) := by
    rw [key (isSmooth_const_trivialBundle _), dbar_const_trivialBundle, LinearMap.zero_apply,
      zero_add]
  simp only [h2, smul_add, ← map_smul, Finset.sum_add_distrib, ← map_sum]
  rw [← pi_eq_sum_univ' (U x)]

/-- The equation `𝒟U = β` in components, for the operator `dbarAdd` with the matrix `a`. -/
theorem dbarAdd_matrix {U : M → κ → ℂ} (hU : (trivialBundle M κ).IsSmooth U) :
    dbarAdd J.matrix (fun k x => U x k) = formComponent (J.operator U) := by
  funext k x
  have h1 := (isZeroOne_dbar fun x => U x k).eq_smul_dzbar x
  refine (congrArg₂ (· + ·) h1 (Finset.sum_congr rfl fun j _ => smul_smul _ _ _)).trans ?_
  refine (congrArg _ (Finset.sum_smul ..).symm).trans ((add_smul _ _ _).symm.trans ?_)
  refine congrArg (· • dzbar) ?_
  rw [J.operator_eq hU, Pi.add_apply, dbar_trivialBundle, Finset.sum_apply]
  rfl

end TrivialEmbedding

/-! ### The space of holomorphic sections has finite dimension -/

/-- **The space `H⁰(E)` of holomorphic sections has finite dimension** on a compact Riemann
surface. -/
instance finiteDimensional_sections [CompactSpace M] [T2Space M] :
    FiniteDimensional ℂ 𝓔.sections := by
  obtain ⟨n, ⟨J⟩⟩ := 𝓔.exists_trivialEmbedding
  let L : 𝓔.sections →ₗ[ℂ] Fin n → M → ℂ :=
    { toFun := fun f k x => J.incl x (f.1 x) k
      map_add' := fun f g => by
        ext k x
        simp
      map_smul' := fun c f => by
        ext k x
        simp }
  have h1 : FiniteDimensional ℂ L.range := by
    refine finiteDimensional_ker_dbarAdd J.contMDiffFormOn_matrix _ ?_
    rintro _ ⟨⟨f, hf⟩, rfl⟩
    have h2 := J.isSmooth_incl.hom_apply (isSmooth_of_mem_sections hf)
    refine ⟨isSmooth_trivialBundle.1 h2, (J.dbarAdd_matrix h2).trans ?_⟩
    rw [J.operator_incl, show 𝓔.dbar f = 0 from (mem_sections_iff.1 hf).2]
    funext k x
    ext v
    refine (formComponent_apply _ k x v).trans ?_
    simp
  refine .of_injective L.rangeRestrict fun f g h => Subtype.ext (funext fun x => ?_)
  have h2 := congrArg Subtype.val h
  rw [← J.proj_incl x (f.1 x), ← J.proj_incl x (g.1 x)]
  exact congrArg (J.proj x) (funext fun k => congrFun (congrFun h2 k) x)

end HolomorphicBundle

/-! ### Forms of type `(1,0)` as sections of the cotangent bundle -/

omit [IsManifold 𝓘(ℂ, ℂ) 1 M] in
/-- A 1-form of type `(1,0)` is given by complex linear functionals on the tangent spaces. -/
theorem IsOneZero.exists_eq_toOneForm {α : ∀ x : M, TangentSpace 𝓘(ℝ, ℂ) x [⋀^Fin 1]→L[ℝ] ℂ}
    (h : IsOneZero α) : ∃ u : ∀ x : M, TangentSpace 𝓘(ℂ, ℂ) x →ₗ[ℂ] ℂ,
      (fun x => toOneForm (u x)) = α := by
  refine ⟨fun x => α x ![(1 : ℂ)] • (LinearMap.id : ℂ →ₗ[ℂ] ℂ), funext fun x => ?_⟩
  exact (congrArg (· • dz) (mul_one (α x ![(1 : ℂ)]))).trans (h.eq_smul_dz x).symm

/-- **The smooth sections of `K` are the smooth 1-forms of type `(1,0)`.** -/
theorem isSmooth_cotangentLine_iff {u : ∀ x : M, TangentSpace 𝓘(ℂ, ℂ) x →ₗ[ℂ] ℂ} :
    (cotangentLine M).IsSmooth u ↔
      ContMDiffFormOn 𝓘(ℝ, ℂ) ∞ (fun x => toOneForm (u x)) univ := by
  refine ⟨contMDiffFormOn_toOneForm, fun h => HolomorphicBundle.isSmooth_iff.2 fun x i => ?_⟩
  rw [Subsingleton.elim i 0]
  have hx := mem_chart_source ℂ x
  have hs := isSmoothChart_chartAt x
  have h1 := h.contDiffAt isOpen_univ hs hx (mem_univ x)
  have h2 := (ContinuousAlternatingMap.apply ℝ ℂ ℂ ![(1 : ℂ)]).contDiff.contDiffAt.comp _ h1
  have h3 := h2.contMDiffAt.comp x (hs.contMDiffOn.contMDiffAt
    ((chartAt ℂ x).open_source.mem_nhds hx))
  refine h3.congr_of_eventuallyEq (eventually_of_mem ((chartAt ℂ x).open_source.mem_nhds hx)
    fun z hz => ?_)
  have h4 := DFunLike.congr_fun (formInChart_toOneForm x u ((chartAt ℂ x).map_source hz))
    ![(1 : ℂ)]
  rw [(chartAt ℂ x).left_inv hz] at h4
  exact (mul_one _).symm.trans h4.symm

namespace SerrePair

variable {𝓔 : HolomorphicBundle ι E} {𝓔' : HolomorphicBundle ι' E'} (P : SerrePair 𝓔 𝓔')

/-! ### The equation `∂̄f = β` -/

/-- For forms `W` of type `(1,0)` there is a smooth section `w` of `E'` with
`P(β ∧ w) = ∑ (ιβ)ₖ ∧ Wₖ` for all `(0,1)`-forms `β` with values in `E`, where `ι` is an embedding of
`E` in a trivial bundle. -/
theorem exists_isSmooth_wedge_eq (J : 𝓔.TrivialEmbedding κ)
    {W : κ → ∀ x : M, TangentSpace 𝓘(ℝ, ℂ) x [⋀^Fin 1]→L[ℝ] ℂ}
    (hW : ∀ k, ContMDiffFormOn 𝓘(ℝ, ℂ) ∞ (W k) univ) (hW' : ∀ k, IsOneZero (W k)) :
    ∃ w, 𝓔'.IsSmooth w ∧ ∀ β : ZeroOneForm E, P.wedge β w = fun x => ∑ k,
      RiemannSurface.wedge (formComponent (fun x => (J.incl x).comp (β x)) k) (W k) x := by
  choose u hu using fun k => (hW' k).exists_eq_toOneForm
  let Ω (x : M) : (κ → ℂ) →ₗ[ℂ] TangentSpace 𝓘(ℂ, ℂ) x →ₗ[ℂ] ℂ :=
    Fintype.linearCombination ℂ fun k => u k x
  have h1 : ((trivialBundle M κ).hom (cotangentLine M)).IsSmooth Ω :=
    HolomorphicBundle.isSmooth_hom_trivialBundle.2 fun k => by
      simpa [Ω, Fintype.linearCombination_apply_single] using
        isSmooth_cotangentLine_iff.2 (by rw [hu k]; exact hW k)
  have h2 : 𝓔.homCotangent.IsSmooth fun x => (Ω x).comp (J.incl x) :=
    (HolomorphicBundle.isSmooth_reindex _).2 (h1.hom_comp J.isSmooth_incl)
  refine ⟨fun x => (P.dualEquiv x).symm ((Ω x).comp (J.incl x)),
    (HolomorphicBundle.isSmooth_of_mem_sections P.dualEquiv_symm_mem_sections).hom_apply h2,
      fun β => funext fun x => ?_⟩
  have h3 (k : κ) : RiemannSurface.wedge (formComponent (fun x => (J.incl x).comp (β x)) k)
      (W k) x = ((J.incl x (β x (tangentOne x)) k * u k x (tangentOne x)) •
        ContinuousAlternatingMap.wedgeOne dzbar dz : ℂ [⋀^Fin 2]→L[ℝ] ℂ) := by
    rw [← hu k]
    exact wedgeOne_smul_dzbar_smul_dz _ _
  refine Eq.trans ?_ (Finset.sum_congr rfl fun k _ => (h3 k).symm)
  refine Eq.trans (congrArg (· • ContinuousAlternatingMap.wedgeOne dzbar dz) ?_)
    (Finset.sum_smul ..)
  rw [P.pair_dualEquiv_symm, LinearMap.comp_apply, Fintype.linearCombination_apply,
    LinearMap.sum_apply]
  rfl

variable [CompactSpace M] [T2Space M]

/-- **The condition for `∂̄f = β`.** On a compact Riemann surface a smooth `(0,1)`-form `β` with
values in `E` is `∂̄f` for a smooth section `f` of `E` if and only if `∫ P(β ∧ w) = 0` for all
holomorphic sections `w` of `E'`. -/
theorem exists_dbar_eq_iff {β : ZeroOneForm E} (hβ : 𝓔.IsSmoothForm β) :
    (∃ f, 𝓔.IsSmooth f ∧ 𝓔.dbar f = β) ↔
      ∀ w ∈ 𝓔'.sections, integral (P.wedge β w) = 0 := by
  constructor
  · rintro ⟨f, hf, rfl⟩ w hw
    exact integral_wedge_dbar_of_mem_sections hf hw
  intro h
  obtain ⟨n, ⟨J⟩⟩ := 𝓔.exists_trivialEmbedding
  -- the form `ιβ` with values in the trivial bundle
  have key {β : ZeroOneForm E} (hβ : 𝓔.IsSmoothForm β) := exists_dbarAdd_eq_iff
    J.contMDiffFormOn_matrix J.isZeroOne_matrix (β := formComponent fun x => (J.incl x).comp (β x))
      (HolomorphicBundle.IsSmoothForm.hom_apply J.isSmooth_incl hβ).formComponent
      (isZeroOne_formComponent _)
  -- the sum of the integrals is an integral over the pairing
  have hint {β : ZeroOneForm E} (hβ : 𝓔.IsSmoothForm β)
      {W : Fin n → ∀ x : M, TangentSpace 𝓘(ℝ, ℂ) x [⋀^Fin 1]→L[ℝ] ℂ}
      (hW : ∀ k, ContMDiffFormOn 𝓘(ℝ, ℂ) ∞ (W k) univ) :
      ∑ k, integral (RiemannSurface.wedge (formComponent (fun x => (J.incl x).comp (β x)) k)
        (W k)) = integral fun x => ∑ k, RiemannSurface.wedge
          (formComponent (fun x => (J.incl x).comp (β x)) k) (W k) x :=
    (integral_sum Finset.univ fun k _ => (((HolomorphicBundle.IsSmoothForm.hom_apply J.isSmooth_incl
      hβ).formComponent k).wedge (hW k)).of_le (by simp)).symm
  obtain ⟨F, hF, h1⟩ := (key hβ).2 fun W hW hW' hd => by
    obtain ⟨w, hw, hPw⟩ := P.exists_isSmooth_wedge_eq J hW hW'
    rw [hint hβ hW, ← hPw]
    refine h w (HolomorphicBundle.mem_sections_iff.2 ⟨hw, ?_⟩)
    refine P.symm.eq_zero_of_forall_integral_wedge hw.dbar fun f hf => ?_
    rw [← neg_eq_zero, ← integral_wedge_dbar hf hw, hPw, ← hint hf.dbar hW]
    refine (key hf.dbar).1 ⟨fun k x => J.incl x (f x) k, ?_, ?_⟩ W hW hW' hd
    · exact isSmooth_trivialBundle.1 (J.isSmooth_incl.hom_apply hf)
    · rw [J.dbarAdd_matrix (J.isSmooth_incl.hom_apply hf), J.operator_incl]
  have hF' : (trivialBundle M (Fin n)).IsSmooth fun x k => F k x := isSmooth_trivialBundle.2 hF
  refine ⟨fun x => J.proj x fun k => F k x, J.isSmooth_proj.hom_apply hF', funext fun x => ?_⟩
  have h2 := eq_of_formComponent_eq (congrFun ((J.dbarAdd_matrix hF').symm.trans h1))
  rw [← J.proj_operator, h2]
  exact LinearMap.ext fun v => J.proj_incl x _

end SerrePair

/-! ### The first cohomology -/

namespace HolomorphicBundle

variable (𝓔 : HolomorphicBundle ι E)

/-- The space of the smooth `(0,1)`-forms with values in `E`. -/
def smoothForms : Submodule ℂ (ZeroOneForm E) where
  carrier := {β | 𝓔.IsSmoothForm β}
  zero_mem' := isSmoothForm_zero
  add_mem' := IsSmoothForm.add
  smul_mem' := fun c _ h => h.const_smul c

/-- The space of the forms `∂̄f`, for the smooth sections `f` of `E`. -/
def exactForms : Submodule ℂ (ZeroOneForm E) where
  carrier := {β | ∃ f, 𝓔.IsSmooth f ∧ 𝓔.dbar f = β}
  zero_mem' := ⟨0, isSmooth_zero, funext fun x => dbar_eq_zero (zero_mem _) x⟩
  add_mem' := by
    rintro _ _ ⟨f, hf, rfl⟩ ⟨f', hf', rfl⟩
    exact ⟨_, hf.add hf', funext fun x => dbar_add hf hf' x⟩
  smul_mem' := by
    rintro c _ ⟨f, hf, rfl⟩
    exact ⟨_, hf.smul contMDiff_const, funext fun x => dbar_const_smul hf c x⟩

omit [IsManifold 𝓘(ℂ, ℂ) 1 M] in
variable {𝓔} in
theorem mem_smoothForms {β : ZeroOneForm E} : β ∈ 𝓔.smoothForms ↔ 𝓔.IsSmoothForm β := Iff.rfl

variable {𝓔} in
theorem mem_exactForms {β : ZeroOneForm E} :
    β ∈ 𝓔.exactForms ↔ ∃ f, 𝓔.IsSmooth f ∧ 𝓔.dbar f = β := Iff.rfl

theorem exactForms_le_smoothForms : 𝓔.exactForms ≤ 𝓔.smoothForms := by
  rintro _ ⟨f, hf, rfl⟩
  exact hf.dbar

/-- **The first cohomology `H¹(E)`** of a holomorphic vector bundle: the smooth `(0,1)`-forms with
values in `E` modulo the forms `∂̄f` of the smooth sections `f`. -/
abbrev CohomologyOne : Type _ :=
  𝓔.smoothForms ⧸ 𝓔.exactForms.comap 𝓔.smoothForms.subtype

end HolomorphicBundle

namespace SerrePair

variable {𝓔 : HolomorphicBundle ι E} {𝓔' : HolomorphicBundle ι' E'} [CompactSpace M] [T2Space M]
  (P : SerrePair 𝓔 𝓔')

/-- The bilinear form `(β, w) ↦ ∫ P(β ∧ w)` for smooth `(0,1)`-forms `β` with values in `E` and
holomorphic sections `w` of `E'`. -/
noncomputable def integralPairing : 𝓔.smoothForms →ₗ[ℂ] 𝓔'.sections →ₗ[ℂ] ℂ :=
  LinearMap.mk₂ ℂ (fun β w => integral (P.wedge β.1 w.1))
    (fun β β' w => integral_wedge_add_left β.2 β'.2
      (HolomorphicBundle.isSmooth_of_mem_sections w.2))
    (fun c _ _ => integral_wedge_smul_left c)
    (fun β w w' => integral_wedge_add_right β.2 (HolomorphicBundle.isSmooth_of_mem_sections w.2)
      (HolomorphicBundle.isSmooth_of_mem_sections w'.2))
    (fun c _ _ => integral_wedge_smul_right c)

@[simp]
theorem integralPairing_apply (β : 𝓔.smoothForms) (w : 𝓔'.sections) :
    P.integralPairing β w = integral (P.wedge β.1 w.1) := rfl

theorem integralPairing_surjective : Function.Surjective P.integralPairing :=
  LinearMap.flip_injective_iff₂.1 ((injective_iff_map_eq_zero _).2 fun w hw => Subtype.ext
    (P.eq_zero_of_forall_integral_wedge_right (HolomorphicBundle.isSmooth_of_mem_sections w.2)
      fun β hβ => LinearMap.congr_fun hw ⟨β, hβ⟩))

theorem ker_integralPairing : LinearMap.ker P.integralPairing =
    𝓔.exactForms.comap 𝓔.smoothForms.subtype := by
  ext β
  exact LinearMap.mem_ker.trans <| LinearMap.ext_iff.trans <|
    ⟨fun h => (P.exists_dbar_eq_iff β.2).2 fun w hw => h ⟨w, hw⟩, fun h w =>
      (P.exists_dbar_eq_iff β.2).1 h w.1 w.2⟩

/-- **Every linear functional on the holomorphic sections** of `E'` is `w ↦ ∫ P(β ∧ w)` for a smooth
`(0,1)`-form `β` with values in `E`. -/
theorem exists_forall_integral_eq (ℓ : 𝓔'.sections →ₗ[ℂ] ℂ) :
    ∃ β, 𝓔.IsSmoothForm β ∧ ∀ w : 𝓔'.sections, integral (P.wedge β w.1) = ℓ w :=
  let ⟨β, hβ⟩ := P.integralPairing_surjective ℓ
  ⟨β.1, β.2, LinearMap.congr_fun hβ⟩

/-- **Serre duality** for holomorphic vector bundles on a compact Riemann surface: the pairing
`([β], w) ↦ ∫ P(β ∧ w)` between `H¹(E)` and `H⁰(E')` is perfect. -/
noncomputable def serreDuality : 𝓔.CohomologyOne ≃ₗ[ℂ] Module.Dual ℂ 𝓔'.sections :=
  (Submodule.quotEquivOfEq _ _ P.ker_integralPairing.symm).trans
    (P.integralPairing.quotKerEquivOfSurjective P.integralPairing_surjective)

@[simp]
theorem serreDuality_mk (β : 𝓔.smoothForms) (w : 𝓔'.sections) :
    P.serreDuality (Submodule.Quotient.mk β) w = integral (P.wedge β.1 w.1) := rfl

include P in
/-- **`dim H¹(E) = dim H⁰(E')`.** -/
theorem finrank_cohomologyOne : finrank ℂ 𝓔.CohomologyOne = finrank ℂ 𝓔'.sections :=
  P.serreDuality.finrank_eq.trans Subspace.dual_finrank_eq

end SerrePair

/-- **`H¹(E)` has finite dimension.** -/
instance HolomorphicBundle.finiteDimensional_cohomologyOne [CompactSpace M] [T2Space M]
    (𝓔 : HolomorphicBundle ι E) : FiniteDimensional ℂ 𝓔.CohomologyOne :=
  (SerrePair.canonical 𝓔).serreDuality.symm.finiteDimensional

/-! ### The trivial line bundle -/

section trivialLine

variable (M) in
private noncomputable def cotangentSectionsHom :
    (cotangentLine M).sections →ₗ[ℂ] holomorphicOneForms M where
  toFun u := ⟨fun x => toOneForm (u.1 x), mem_sections_cotangentLine.1 u.2⟩
  map_add' _ _ := Subtype.ext (funext fun _ => add_smul _ _ _)
  map_smul' _ _ := Subtype.ext (funext fun _ => mul_smul _ _ _)

variable (M) in
/-- **The holomorphic sections of the cotangent bundle are the holomorphic 1-forms.** -/
noncomputable def cotangentSectionsEquiv :
    (cotangentLine M).sections ≃ₗ[ℂ] holomorphicOneForms M :=
  .ofBijective (cotangentSectionsHom M) <| by
    constructor
    · refine fun u u' h => Subtype.ext (funext fun x => linearMap_ext_tangentOne ?_)
      have h1 := DFunLike.congr_fun (congrFun (congrArg Subtype.val h) x) ![(1 : ℂ)]
      exact (toOneForm_apply _ _).symm.trans (h1.trans (toOneForm_apply _ _))
    · rintro ⟨α, hα⟩
      obtain ⟨u, rfl⟩ := (isHolomorphicOneForm_iff.1 hα).2.1.exists_eq_toOneForm
      exact ⟨⟨u, mem_sections_cotangentLine.2 hα⟩, rfl⟩

theorem cotangentSectionsEquiv_apply (u : (cotangentLine M).sections) :
    (cotangentSectionsEquiv M u).1 = fun x => toOneForm (u.1 x) := rfl

variable (M) in
private noncomputable def trivialLineFormsHom :
    (trivialLine M).smoothForms →ₗ[ℂ] zeroOneForms M where
  toFun β := ⟨fun x => (β.1 x (tangentOne x) • dzbar : ℂ [⋀^Fin 1]→L[ℝ] ℂ),
    .of_locally le_rfl fun y _ => ⟨univ, isOpen_univ, mem_univ y, β.2 y 0⟩,
    isZeroOne_smul_dzbar _⟩
  map_add' _ _ := Subtype.ext (funext fun _ => add_smul _ _ _)
  map_smul' _ _ := Subtype.ext (funext fun _ => mul_smul _ _ _)

variable (M) in
/-- The smooth `(0,1)`-forms with values in the trivial line bundle are the smooth 1-forms of type
`(0,1)`. -/
noncomputable def trivialLineFormsEquiv : (trivialLine M).smoothForms ≃ₗ[ℂ] zeroOneForms M :=
  .ofBijective (trivialLineFormsHom M) <| by
    constructor
    · refine fun β β' h => Subtype.ext (funext fun x => zeroOneForm_ext (E := fun _ : M => ℂ) ?_)
      have h1 := DFunLike.congr_fun (congrFun (congrArg Subtype.val h) x) ![(1 : ℂ)]
      have h2 (c : ℂ) : (c • dzbar : ℂ [⋀^Fin 1]→L[ℝ] ℂ) ![(1 : ℂ)] = c := by simp
      exact (h2 _).symm.trans (h1.trans (h2 _))
    · rintro ⟨γ, h1, h2⟩
      refine ⟨⟨HolomorphicBundle.tensor γ fun _ => (1 : ℂ),
        (isSmooth_trivialLine.2 contMDiff_const).tensor h2 h1⟩, Subtype.ext (funext fun x => ?_)⟩
      refine Eq.trans (congrArg (· • dzbar) ?_) (h2.eq_smul_dzbar x).symm
      exact (HolomorphicBundle.tensor_apply_one γ (fun _ => (1 : ℂ)) x).trans (mul_one _)

theorem trivialLineFormsEquiv_apply (β : (trivialLine M).smoothForms) :
    (trivialLineFormsEquiv M β).1 =
      fun x => (β.1 x (tangentOne x) • dzbar : ℂ [⋀^Fin 1]→L[ℝ] ℂ) := rfl

/-- The forms `∂̄f` of the trivial line bundle are the forms `∂̄f` of the smooth functions. -/
theorem trivialLineFormsEquiv_mem_dbarExactForms_iff {β : (trivialLine M).smoothForms} :
    (trivialLineFormsEquiv M β).1 ∈ dbarExactForms M ↔ β.1 ∈ (trivialLine M).exactForms := by
  have key (f : M → ℂ) (x : M) :
      ((trivialLine M).dbar f x (tangentOne x) • dzbar : ℂ [⋀^Fin 1]→L[ℝ] ℂ) = dbar f x :=
    (congrArg (· • dzbar) (dbar_trivialLine f x)).trans
      ((isZeroOne_dbar f).eq_smul_dzbar x).symm
  constructor
  · rintro ⟨f, hf, h⟩
    have h1 := isSmooth_trivialLine.2 hf
    have h2 : trivialLineFormsEquiv M ⟨_, h1.dbar⟩ = trivialLineFormsEquiv M β :=
      Subtype.ext ((funext (key f)).trans h)
    exact ⟨f, h1, congrArg Subtype.val ((trivialLineFormsEquiv M).injective h2)⟩
  · rintro ⟨f, hf, h⟩
    refine ⟨f, isSmooth_trivialLine.1 hf, ?_⟩
    rw [trivialLineFormsEquiv_apply, ← h]
    exact (funext (key f)).symm

variable (M) in
/-- **`H¹` of the trivial line bundle is the Dolbeault cohomology `H^{0,1}(M)`.** -/
noncomputable def cohomologyOneTrivialLine :
    (trivialLine M).CohomologyOne ≃ₗ[ℂ] DolbeaultCohomology M :=
  Submodule.Quotient.equiv _ _ (trivialLineFormsEquiv M) <| by
    ext γ
    obtain ⟨β, rfl⟩ := (trivialLineFormsEquiv M).surjective γ
    refine (Submodule.mem_map_equiv ..).trans ?_
    rw [LinearEquiv.symm_apply_apply]
    exact trivialLineFormsEquiv_mem_dbarExactForms_iff.symm

/-- **For the trivial line bundle the duality is `RiemannSurface.serreDuality`.** -/
theorem serreDuality_trivialCotangent [CompactSpace M] [T2Space M]
    (c : (trivialLine M).CohomologyOne) (w : (cotangentLine M).sections) :
    SerrePair.trivialCotangent.serreDuality c w =
      serreDuality M (cohomologyOneTrivialLine M c) (cotangentSectionsEquiv M w) := by
  obtain ⟨β, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  exact congrArg integral (funext fun x => (wedgeOne_smul_dzbar_smul_dz _ _).symm)

end trivialLine

end RiemannSurface
