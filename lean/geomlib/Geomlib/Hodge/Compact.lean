/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Hodge.Duality
import Geomlib.Manifold.L2.HodgeDecomposition
import Geomlib.Operators.GreenOperator

/-!
# Hodge theory on compact manifolds

On a compact Riemannian manifold the exterior derivative has closed range in `L²` in every degree,
and the harmonic forms `h`, `dh = 0` and `δh = 0`, represent the cohomology. No regularity theorem
is used, and the manifold need not be orientable. The measure may be any measure that is locally
comparable with Haar measure in the charts, and the metric need only be continuous. The forms have
values in a finite-dimensional space `F`.

## Main definitions

* `LpForm.harmonic`: the harmonic forms.
* `LpForm.green`: the Green operator of the Hodge Laplacian, in every degree.

## Main statements

* `LpForm.isClosed_range_extDeriv`, `LpForm.isClosed_range_codiff`: closed ranges;
  `LpForm.exists_gap_extDeriv`, `LpForm.exists_gap_codiff`: the same as an inequality.
* `LpForm.harmonicEquivLoc`: every class of closed forms, modulo the exact ones, contains exactly
  one harmonic form; `LpForm.harmonicEquivQuotient` is the same for the coclosed forms modulo the
  coexact ones.
* `LpForm.finiteDimensional_harmonic`, `LpForm.finiteDimensional_locClosed_quotient` and
  `LpForm.finrank_harmonic`: the harmonic forms and the cohomology have the same finite dimension.
* `LpForm.finrank_harmonic_zero`: on a connected manifold the harmonic forms of degree 0 have the
  dimension of `F`.
* `LpForm.exists_harmonic_add_extDeriv_add_codiff_of_compactSpace`: the Hodge decomposition.
* `LpForm.exists_eq_harmonic_add_green`: `u = h + dδGu + δdGu`.
* `LpForm.inner_green`: `⟪Gu, u⟫ = ‖δGu‖² + ‖dGu‖²`; `LpForm.green_eq_zero_iff`: the kernel of `G`
  is the space of harmonic forms.
* `LpForm.green_eq_inv_smul_of_mem_graph_hodgeLaplacian`: `Gx = c⁻¹ x` if `Δx = c x` and `c ≠ 0`.
* `LpForm.green_mem_graph_extDeriv`, `LpForm.green_mem_graph_codiff`: `G` commutes with `d` and `δ`.
* `LpForm.green_mem_graph_hodgeLaplacian`, `LpForm.green_eq_sub_of_mem_graph_hodgeLaplacian`:
  `Δ G = 1 - P` and `G Δ ⊆ 1 - P` for the Laplace operator `Δ = dδ + δd` of
  `Geomlib.Manifold.L2.Codiff`; the theorems with `adjointCompSelf` are those for degree 0, where
  `Δ = δd`.
* `LpForm.exists_mem_graph_hodgeLaplacian_iff`: the Fredholm alternative, `Δ x = z` has a solution
  if and only if `z` is orthogonal to the harmonic forms. Then exactly one solution is orthogonal to
  the harmonic forms: `LpForm.existsUnique_mem_graph_hodgeLaplacian`.
* `LpForm.exists_mem_graph_extDeriv_codiff_green`, `LpForm.exists_mem_graph_codiff_extDeriv_green`:
  the primitive `δGv` of a closed form `v`, and `δ(dGv) = v` for a coclosed form, if `v` is
  orthogonal to the harmonic forms.
* `LpForm.exists_norm_le_of_mem_orthogonal_harmonic`, `LpForm.exists_norm_le_of_integral_eq_zero`:
  Poincaré's inequality `‖u‖ ≤ C (‖du‖ + ‖δu‖)`.
-/

open Set Filter MeasureTheory Module Bundle Metric
open scoped Manifold Topology ENNReal NNReal LinearPMap

local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

/-! ### Complexes of operators on Hilbert spaces -/

section operators

variable {𝕜 H₀ H₁ H₂ : Type*} [RCLike 𝕜] [NormedAddCommGroup H₀] [InnerProductSpace 𝕜 H₀]
  [CompleteSpace H₀] [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁]

private theorem eq_of_eq_add_of_mem_orthogonal {N : Submodule 𝕜 H₁} {v h a : H₁} (hh : h ∈ N)
    (hv : v ∈ Nᗮ) (ha : a ∈ Nᗮ) (h1 : v = h + a) : v = a := by
  have h2 := Submodule.sub_mem _ hv ha
  rw [h1, add_sub_cancel_right] at h2
  rw [h1, inner_self_eq_zero.1 (h2 h hh), zero_add]

namespace LinearPMap

variable {A : H₀ →ₗ.[𝕜] H₁}

/-- The kernel of `A†` is orthogonal to the range of `A`. -/
theorem inner_eq_zero_of_mem_ker_adjoint (hA : Dense (A.domain : Set H₀)) {x y : H₁}
    {w : H₀} (hx : x ∈ A†.ker) (h : (w, y) ∈ A.graph) : inner 𝕜 x y = 0 := by
  obtain ⟨z, rfl, rfl⟩ := (mem_graph_iff _).1 h
  exact (mem_ker_adjoint_iff hA).1 hx z

/-- The kernel of `A` is orthogonal to the range of `A†`. -/
theorem inner_eq_zero_of_mem_ker (hA : Dense (A.domain : Set H₀)) {x y : H₀} {w : H₁}
    (hx : x ∈ A.ker) (h : (w, y) ∈ A†.graph) : inner 𝕜 x y = 0 := by
  obtain ⟨z, rfl, rfl⟩ := (mem_graph_iff _).1 h
  obtain ⟨x, rfl, h0⟩ := mem_ker_iff.1 hx
  rw [← inner_conj_symm, adjoint_isFormalAdjoint hA z x, h0, inner_zero_right, _root_.map_zero]

variable [CompleteSpace H₁] [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂] {B : H₁ →ₗ.[𝕜] H₂}

/-- **The inequality of Poincaré in a complex of operators.** Let `B A = 0`, and let `B` and `A†`
have the gaps `ε₁` and `ε₂` on the orthogonal complements of their kernels. Then `‖u‖` is bounded by
`‖B u‖` and `‖A† u‖` for all `u` that are orthogonal to `ker B ⊓ ker A†`. -/
theorem norm_le_of_gap (hAB : ∀ x, A x ∈ B.ker) (hA : Dense (A.domain : Set H₀))
    (hB : B.IsClosed) {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂)
    (h1 : ∀ u v, (u, v) ∈ B.graph → u ∈ B.kerᗮ → ε₁ * ‖u‖ ≤ ‖v‖)
    (h2 : ∀ u w, (u, w) ∈ A†.graph → u ∈ A†.kerᗮ → ε₂ * ‖u‖ ≤ ‖w‖) {u : H₁} {v : H₂} {w : H₀}
    (hu : u ∈ (B.ker ⊓ A†.ker)ᗮ) (huv : (u, v) ∈ B.graph) (huw : (u, w) ∈ A†.graph) :
    ‖u‖ ≤ (ε₁⁻¹ + ε₂⁻¹) * (‖v‖ + ‖w‖) := by
  have : CompleteSpace B.ker := (isClosed_ker hB).completeSpace_coe
  have h3 : B.kerᗮ ≤ A†.ker := orthogonal_ker_le_ker_adjoint hAB hA
  -- `P u` is the closed part, and `u - P u` is orthogonal to the kernel of `B`
  have ha : B.ker.starProjection u ∈ B.ker := Submodule.starProjection_apply_mem _ _
  have hb : u - B.ker.starProjection u ∈ B.kerᗮ := Submodule.sub_starProjection_mem_orthogonal u
  have h4 : (u - B.ker.starProjection u, v) ∈ B.graph := by
    have h := Submodule.sub_mem _ huv (mem_ker_iff_mem_graph.1 ha)
    rwa [Prod.mk_sub_mk, sub_zero] at h
  have h5 : (B.ker.starProjection u, w) ∈ A†.graph := by
    have h := Submodule.sub_mem _ huw (mem_ker_iff_mem_graph.1 (h3 hb))
    rwa [Prod.mk_sub_mk, sub_zero, sub_sub_cancel] at h
  have h6 : B.ker.starProjection u ∈ A†.kerᗮ := fun k hk => by
    have hk1 : B.ker.starProjection k ∈ B.ker := Submodule.starProjection_apply_mem _ _
    have hk2 : k - B.ker.starProjection k ∈ B.kerᗮ := Submodule.sub_starProjection_mem_orthogonal k
    have hk3 : B.ker.starProjection k ∈ B.ker ⊓ A†.ker :=
      ⟨hk1, by simpa using Submodule.sub_mem _ hk (h3 hk2)⟩
    have e1 : inner 𝕜 (B.ker.starProjection k) (B.ker.starProjection u) = 0 := by
      have e2 := hu _ hk3
      rwa [← sub_add_cancel u (B.ker.starProjection u), inner_add_right, hb _ hk1, zero_add] at e2
    rw [← sub_add_cancel k (B.ker.starProjection k), inner_add_left, e1, add_zero,
      ← inner_conj_symm, hk2 _ ha, _root_.map_zero]
  have h7 := h1 _ _ h4 hb
  have h8 := h2 _ _ h5 h6
  have h9 := norm_add_le (u - B.ker.starProjection u) (B.ker.starProjection u)
  rw [sub_add_cancel] at h9
  rw [← le_inv_mul_iff₀ hε₁] at h7
  rw [← le_inv_mul_iff₀ hε₂] at h8
  have h10 := mul_nonneg (inv_pos.2 hε₁).le (norm_nonneg w)
  have h11 := mul_nonneg (inv_pos.2 hε₂).le (norm_nonneg v)
  linarith

end LinearPMap

end operators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [MeasurableSpace M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [BorelSpace M] [IsManifold I ∞ M] [BoundarylessManifold I M] [SecondCountableTopology M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F] {n : ℕ}
  {μ : Measure M} {O : Set M}
  {𝕜 : Type*} [RCLike 𝕜] [InnerProductSpace 𝕜 F] [IsScalarTower ℝ 𝕜 F]

namespace LpForm

/-! ### Harmonic forms -/

variable (I F μ O 𝕜) in
/-- **The harmonic forms** in `L²` on the open set `O`: the forms `h` with `dh = 0` and `δh = 0`. In
degree 0 the second condition is empty.

The operator `δ` is the adjoint of the maximal operator `d` on `L²(O)`. If `M` has small cut-offs
and `O = M`, for example if `M` is complete, `δh = 0` means that `h` is weakly coclosed; see
`LpForm.mem_harmonic_succ_iff_of_hasSmallCutoffs`. In general it is a stronger condition, which
contains a boundary condition: on the interval `(-1, 1)` the form `dx` is closed and weakly
coclosed, but it is not in `harmonic`, since it is not orthogonal to `dx = d(x)`; see
`HodgeExamples.dt_notMem_harmonic`. For closed and weakly coclosed forms on `O` see
`MHasWeakExtDeriv.exists_contMDiffFormOn_of_codiff`. -/
noncomputable def harmonic : ∀ n : ℕ, Submodule 𝕜 (LpForm I F n 2 μ)
  | 0 => (extDeriv I F 0 2 μ O 𝕜).ker
  | n + 1 => (extDeriv I F (n + 1) 2 μ O 𝕜).ker ⊓ (codiff I F n μ O 𝕜).ker

omit [T2Space M] in
theorem harmonic_zero : harmonic I F μ O 𝕜 0 = (extDeriv I F 0 2 μ O 𝕜).ker := rfl

omit [T2Space M] in
theorem harmonic_succ : harmonic I F μ O 𝕜 (n + 1) =
    (extDeriv I F (n + 1) 2 μ O 𝕜).ker ⊓ (codiff I F n μ O 𝕜).ker := rfl

omit [T2Space M] in
theorem harmonic_le_ker : ∀ n : ℕ, harmonic I F μ O 𝕜 n ≤ (extDeriv I F n 2 μ O 𝕜).ker
  | 0 => le_rfl
  | _ + 1 => inf_le_left

omit [T2Space M] in
/-- A harmonic form is a closed form locally in `L²`. -/
theorem mem_locClosed_of_mem_harmonic (hμ : IsLocallyHaarOn I univ μ) {h : LpForm I F n 2 μ}
    (hh : h ∈ harmonic I F μ univ 𝕜 n) :
    (h : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F) ∈ locClosed I F n μ 𝕜 isOpen_univ := by
  refine ⟨h.memLpForm.locMemLpFormOn univ, ?_⟩
  have h1 : MHasWeakExtDeriv I univ h (0 : LpForm I F (n + 1) 2 μ) :=
    (mem_graph_extDeriv_iff (𝕜 := 𝕜) hμ).1
      (LinearPMap.mem_ker_iff_mem_graph.1 (harmonic_le_ker n hh))
  exact h1.congr_ae hμ subset_rfl (Eventually.of_forall fun _ _ => rfl)
    ((coeFn_zero (I := I) (F := F) (n := n + 1) (p := 2) (μ := μ)).mono fun x hx _ => hx)

/-! ### Closed ranges -/

variable [CompactSpace M]

omit [CompleteSpace F] [MeasurableSpace E] [BorelSpace E] [T2Space M] in
theorem compactlySupportedIn_univ : compactlySupportedIn I F n 2 μ univ 𝕜 = ⊤ :=
  eq_top_iff.2 (le_of_eq_of_le (supportedIn_univ (I := I) (F := F) (n := n) (p := 2) (μ := μ)
    (𝕜 := 𝕜)).symm (supportedIn_le_compactlySupportedIn isCompact_univ subset_rfl))

omit [T2Space M] in
theorem compactCoexact_univ :
    compactCoexact I F n μ univ 𝕜 = (codiff I F n μ univ 𝕜).toFun.range := by
  ext φ
  constructor
  · rintro ⟨ψ, -, h⟩
    obtain ⟨x, -, hx⟩ := (LinearPMap.mem_graph_iff _).1 h
    exact ⟨x, hx⟩
  · rintro ⟨x, rfl⟩
    exact ⟨x, compactlySupportedIn_univ (I := I) (F := F) (μ := μ) (𝕜 := 𝕜) ▸ Submodule.mem_top,
      LinearPMap.mem_graph _ x⟩

omit [T2Space M] in
theorem compactCoclosed_univ_zero : compactCoclosed I F μ univ 𝕜 0 = ⊤ :=
  compactlySupportedIn_univ

omit [T2Space M] in
theorem compactCoclosed_univ_succ :
    compactCoclosed I F μ univ 𝕜 (n + 1) = (codiff I F n μ univ 𝕜).ker := by
  ext φ
  rw [mem_compactCoclosed_succ_iff, compactlySupportedIn_univ, LinearPMap.mem_ker_iff_mem_graph]
  exact and_iff_right Submodule.mem_top

theorem orthogonal_compactCoexact_univ (hμ : IsLocallyHaarOn I univ μ) :
    (compactCoexact I F n μ univ 𝕜)ᗮ = (extDeriv I F n 2 μ univ 𝕜).ker := by
  have h := LinearPMap.ker_adjoint (dense_domain_codiff (F := F) (n := n) (𝕜 := 𝕜) hμ)
  rw [compactCoexact_univ, ← h, adjoint_codiff hμ]

/-- The harmonic forms on a compact manifold are the coclosed forms orthogonal to the coexact
forms. -/
theorem harmonic_eq_inf (hμ : IsLocallyHaarOn I univ μ) : ∀ n : ℕ, harmonic I F μ univ 𝕜 n =
    compactCoclosed I F μ univ 𝕜 n ⊓ (compactCoexact I F n μ univ 𝕜)ᗮ
  | 0 => by
    rw [orthogonal_compactCoexact_univ hμ, compactCoclosed_univ_zero, top_inf_eq, harmonic_zero]
  | _ + 1 => by
    rw [orthogonal_compactCoexact_univ hμ, compactCoclosed_univ_succ, harmonic_succ, inf_comm]

variable [FiniteDimensional 𝕜 F]

theorem isClosed_compactCoexact_univ (hμ : IsLocallyHaarOn I univ μ) (n : ℕ) :
    IsClosed (compactCoexact I F n μ univ 𝕜 : Set (LpForm I F n 2 μ)) := by
  have h := isClosed_compactCoexact_inf (F := F) (𝕜 := 𝕜) hμ isOpen_univ isCompact_univ
    subset_rfl n
  rwa [supportedIn_univ, inf_top_eq] at h

/-- **On a compact manifold the range of the codifferential is closed.** -/
theorem isClosed_range_codiff (hμ : IsLocallyHaarOn I univ μ) (n : ℕ) :
    IsClosed (range (codiff I F n μ univ 𝕜)) := by
  have h := isClosed_compactCoexact_univ (F := F) (𝕜 := 𝕜) hμ n
  rw [compactCoexact_univ] at h
  exact h

/-- **On a compact manifold the range of the exterior derivative is closed.** -/
theorem isClosed_range_extDeriv (hμ : IsLocallyHaarOn I univ μ) (n : ℕ) :
    IsClosed (range (extDeriv I F n 2 μ univ 𝕜)) := by
  rw [← adjoint_codiff hμ]
  exact LinearPMap.isClosed_range_adjoint (isClosed_codiff hμ) (dense_domain_codiff hμ)
    (isClosed_range_codiff hμ n)

/-! ### Finite dimension, duality -/

variable (I F n μ 𝕜) in
/-- On a compact manifold the harmonic forms are isomorphic to the coclosed forms modulo the coexact
forms. The isomorphism maps a harmonic form to its class. For the closed forms modulo the exact
forms see `LpForm.harmonicEquivLoc`. -/
noncomputable def harmonicEquivQuotient (hμ : IsLocallyHaarOn I univ μ) :
    harmonic I F μ univ 𝕜 n ≃ₗ[𝕜] compactCoclosed I F μ univ 𝕜 n ⧸
      (compactCoexact I F n μ univ 𝕜).comap (compactCoclosed I F μ univ 𝕜 n).subtype :=
  LinearEquiv.ofBijective
    (Submodule.mkQ _ ∘ₗ Submodule.inclusion ((harmonic_eq_inf hμ n).le.trans inf_le_left)) <| by
    constructor
    · rw [injective_iff_map_eq_zero]
      intro x hx
      have h1 := (Submodule.Quotient.mk_eq_zero _).1 hx
      have h2 := ((harmonic_eq_inf hμ n).le x.2).2
      exact Subtype.ext (inner_self_eq_zero.1 ((Submodule.mem_orthogonal _ _).1 h2 _ h1))
    · intro y
      obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ y
      have := (isClosed_compactCoexact_univ (F := F) (𝕜 := 𝕜) hμ n).completeSpace_coe
      have h1 := (compactCoexact I F n μ univ 𝕜).starProjection_apply_mem (z : LpForm I F n 2 μ)
      have h2 := (compactCoexact I F n μ univ 𝕜).sub_starProjection_mem_orthogonal
        (z : LpForm I F n 2 μ)
      refine ⟨⟨_, (harmonic_eq_inf hμ n).ge
        ⟨Submodule.sub_mem _ z.2 (compactCoexact_le hμ n h1), h2⟩⟩, (Submodule.Quotient.eq _).2 ?_⟩
      change _ - _ - (z : LpForm I F n 2 μ) ∈ compactCoexact I F n μ univ 𝕜
      rw [sub_sub_cancel_left]
      exact Submodule.neg_mem _ h1

theorem harmonicEquivQuotient_apply (hμ : IsLocallyHaarOn I univ μ) {h : LpForm I F n 2 μ}
    (h1 : h ∈ harmonic I F μ univ 𝕜 n) (h2 : h ∈ compactCoclosed I F μ univ 𝕜 n) :
    harmonicEquivQuotient I F n μ 𝕜 hμ ⟨h, h1⟩ = Submodule.Quotient.mk ⟨h, h2⟩ := rfl

/-- **The harmonic forms on a compact manifold are a space of finite dimension.** -/
theorem finiteDimensional_harmonic (hμ : IsLocallyHaarOn I univ μ) (n : ℕ) :
    FiniteDimensional 𝕜 (harmonic I F μ univ 𝕜 n) := by
  have h := finiteDimensional_compactCoclosed_quotient (F := F) (𝕜 := 𝕜) hμ isOpen_univ
    isCompact_univ subset_rfl n
  rw [supportedIn_univ, inf_top_eq] at h
  exact (harmonicEquivQuotient I F n μ 𝕜 hμ).symm.finiteDimensional

/-! ### The Hodge decomposition -/

/-- **The Hodge decomposition on a compact manifold**, in positive degree: every form in `L²` is the
sum of a harmonic form, an exact form and a coexact form. By `isOrtho_harmonic_range_extDeriv` and
`isOrtho_range_extDeriv_range_codiff` the three parts are orthogonal. -/
theorem exists_harmonic_add_extDeriv_add_codiff_of_compactSpace (hμ : IsLocallyHaarOn I univ μ)
    (u : LpForm I F (n + 1) 2 μ) : ∃ h ∈ harmonic I F μ univ 𝕜 (n + 1),
      ∃ (x : (extDeriv I F n 2 μ univ 𝕜).domain) (y : (codiff I F (n + 1) μ univ 𝕜).domain),
        u = h + extDeriv I F n 2 μ univ 𝕜 x + codiff I F (n + 1) μ univ 𝕜 y :=
  exists_harmonic_add_extDeriv_add_codiff hμ (isClosed_range_extDeriv hμ n)
    (isClosed_range_extDeriv hμ (n + 1)) u

/-- **The Hodge decomposition on a compact manifold**, in degree 0. -/
theorem exists_harmonic_add_codiff_of_compactSpace (hμ : IsLocallyHaarOn I univ μ)
    (u : LpForm I F 0 2 μ) : ∃ h ∈ harmonic I F μ univ 𝕜 0,
      ∃ y : (codiff I F 0 μ univ 𝕜).domain, u = h + codiff I F 0 μ univ 𝕜 y := by
  obtain ⟨h, hh, b, hb, rfl⟩ := exists_mem_ker_extDeriv_add (𝕜 := 𝕜) hμ u
  have h1 : IsClosed ((codiff I F 0 μ univ 𝕜).toFun.range : Set (LpForm I F 0 2 μ)) :=
    isClosed_range_codiff hμ 0
  rw [h1.submodule_topologicalClosure_eq] at hb
  obtain ⟨y, rfl⟩ := hb
  exact ⟨h, hh, y, rfl⟩

/-! ### The harmonic form in a class -/

omit [FiniteDimensional 𝕜 F] in
/-- A harmonic form on a compact manifold that is exact is zero. -/
theorem eq_zero_of_mem_harmonic_of_mem_locExact (hμ : IsLocallyHaarOn I univ μ)
    {h : LpForm I F n 2 μ} (hh : h ∈ harmonic I F μ univ 𝕜 n)
    (he : (h : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F) ∈ locExact I F μ 𝕜 isOpen_univ n) :
    h = 0 := by
  cases n with
  | zero =>
    refine LpForm.ext ?_
    filter_upwards [he, coeFn_zero (I := I) (F := F) (n := 0) (p := 2) (μ := μ)] with x hx h0
    rw [hx trivial, h0]
  | succ n =>
    obtain ⟨-, v, hv, h1⟩ := he
    have h2 := hv.memLpForm isCompact_univ subset_rfl
      (Eventually.of_forall fun x hx => (hx trivial).elim)
    have h3 : (h2.toLp, h) ∈ (extDeriv I F n 2 μ univ 𝕜).graph := by
      rw [mem_graph_extDeriv_iff hμ]
      exact h1.congr_ae hμ subset_rfl ((coeFn_toLp h2).mono fun _ hx _ => hx.symm)
        (Eventually.of_forall fun _ _ => rfl)
    obtain ⟨y, -, h4⟩ := ((extDeriv I F n 2 μ univ 𝕜).mem_graph_iff).1 h3
    exact inner_self_eq_zero.1 (Submodule.isOrtho_iff_inner_eq.1
      (isOrtho_harmonic_range_extDeriv (𝕜 := 𝕜) hμ) h hh h
        (Submodule.le_topologicalClosure _ ⟨y, h4⟩))

/-- Every closed form on a compact manifold differs from a harmonic form by an exact form. -/
theorem exists_mem_harmonic_sub (hμ : IsLocallyHaarOn I univ μ)
    {u : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F}
    (hu : u ∈ locClosed I F n μ 𝕜 isOpen_univ) :
    ∃ h ∈ harmonic I F μ univ 𝕜 n, (h - u : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F) ∈
      locExact I F μ 𝕜 isOpen_univ n := by
  have h1 := hu.1.memLpForm isCompact_univ subset_rfl
    (Eventually.of_forall fun x hx => (hx trivial).elim)
  have h2 : h1.toLp ∈ (extDeriv I F n 2 μ univ 𝕜).ker := by
    rw [LinearPMap.mem_ker_iff_mem_graph, mem_graph_extDeriv_iff hμ]
    exact hu.2.congr_ae hμ subset_rfl ((coeFn_toLp h1).mono fun _ hx _ => hx.symm)
      ((coeFn_zero (I := I) (F := F) (n := n + 1) (p := 2) (μ := μ)).mono fun x hx _ => hx.symm)
  cases n with
  | zero => exact ⟨h1.toLp, h2, (coeFn_toLp h1).mono fun x hx _ => sub_eq_zero.2 hx⟩
  | succ n =>
    obtain ⟨h, hh, x, y, h3⟩ := exists_harmonic_add_extDeriv_add_codiff_of_compactSpace (𝕜 := 𝕜) hμ
      h1.toLp
    set b := codiff I F (n + 1) μ univ 𝕜 y
    -- the coexact part of a closed form is zero
    have h4 : b ∈ (extDeriv I F (n + 1) 2 μ univ 𝕜).ker := by
      have h5 : b = h1.toLp - h - extDeriv I F n 2 μ univ 𝕜 x := by rw [h3]; abel
      rw [h5]
      exact sub_mem (sub_mem h2 (harmonic_le_ker _ hh)) (extDeriv_mem_ker_extDeriv hμ x)
    have h5 : b = 0 := inner_self_eq_zero.1 (Submodule.isOrtho_iff_inner_eq.1
      (isOrtho_ker_extDeriv_range_codiff (𝕜 := 𝕜) hμ) b h4 b
        (Submodule.le_topologicalClosure _ ⟨y, rfl⟩))
    rw [h5, add_zero] at h3
    have h6 := (mem_graph_extDeriv_iff hμ).1 (LinearPMap.mem_graph _ x)
    refine ⟨h, hh, h.memLpForm.locMemLpFormOn univ |>.sub hu.1, fun z => -(x : LpForm I F n 2 μ) z,
      ((x : LpForm I F n 2 μ).memLpForm.locMemLpFormOn univ).neg, h6.neg.congr_ae hμ subset_rfl
        (Eventually.of_forall fun _ _ => rfl) ?_⟩
    filter_upwards [coeFn_toLp h1, coeFn_add h (extDeriv I F n 2 μ univ 𝕜 x)] with z hz1 hz2 _
    have h7 : u z = h z + extDeriv I F n 2 μ univ 𝕜 x z := by rw [← hz1, h3, hz2]
    rw [Pi.sub_apply, h7, sub_add_cancel_left]

/-- The class of a harmonic form. -/
private noncomputable def harmonicToLoc (hμ : IsLocallyHaarOn I univ μ) :
    harmonic I F μ univ 𝕜 n →ₗ[𝕜] locClosed I F n μ 𝕜 (isOpen_univ : IsOpen (univ : Set M)) ⧸
      (locExact I F μ 𝕜 isOpen_univ n).comap (locClosed I F n μ 𝕜 isOpen_univ).subtype where
  toFun h := Submodule.Quotient.mk ⟨h, mem_locClosed_of_mem_harmonic hμ h.2⟩
  map_add' h h' := (Submodule.Quotient.eq _).2 <| mem_locExact_of_ae_eq_zero (𝕜 := 𝕜)
    (hO := isOpen_univ) hμ subset_rfl ((coeFn_add h.1 h'.1).mono fun _ hx _ => sub_eq_zero.2 hx)
  map_smul' c h := (Submodule.Quotient.eq _).2 <| mem_locExact_of_ae_eq_zero (𝕜 := 𝕜)
    (hO := isOpen_univ) hμ subset_rfl ((coeFn_smul c h.1).mono fun _ hx _ => sub_eq_zero.2 hx)

variable (F n 𝕜) in
/-- **Every class contains exactly one harmonic form**: on a compact manifold the harmonic forms are
isomorphic to the closed forms locally in `L²` modulo the exact ones. A harmonic form is mapped to
its class. -/
noncomputable def harmonicEquivLoc (hμ : IsLocallyHaarOn I univ μ) :
    harmonic I F μ univ 𝕜 n ≃ₗ[𝕜] locClosed I F n μ 𝕜 (isOpen_univ : IsOpen (univ : Set M)) ⧸
      (locExact I F μ 𝕜 isOpen_univ n).comap (locClosed I F n μ 𝕜 isOpen_univ).subtype :=
  .ofBijective (harmonicToLoc hμ) <| by
    constructor
    · rw [injective_iff_map_eq_zero]
      exact fun h h0 => Subtype.ext (eq_zero_of_mem_harmonic_of_mem_locExact hμ h.2
        ((Submodule.Quotient.mk_eq_zero ((locExact I F μ 𝕜 isOpen_univ n).comap
          (locClosed I F n μ 𝕜 isOpen_univ).subtype)).1 h0))
    · intro c
      obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ c
      obtain ⟨h, hh, h1⟩ := exists_mem_harmonic_sub hμ u.2
      exact ⟨⟨h, hh⟩, (Submodule.Quotient.eq _).2 h1⟩

theorem harmonicEquivLoc_apply (hμ : IsLocallyHaarOn I univ μ) (h : harmonic I F μ univ 𝕜 n) :
    harmonicEquivLoc F n 𝕜 hμ h =
      Submodule.Quotient.mk ⟨h, mem_locClosed_of_mem_harmonic hμ h.2⟩ := rfl

/-- **The cohomology of a compact manifold has finite dimension**: the closed forms locally in `L²`
modulo the exact ones, in every degree. -/
theorem finiteDimensional_locClosed_quotient (hμ : IsLocallyHaarOn I univ μ) (n : ℕ) :
    FiniteDimensional 𝕜 (locClosed I F n μ 𝕜 (isOpen_univ : IsOpen (univ : Set M)) ⧸
      (locExact I F μ 𝕜 isOpen_univ n).comap (locClosed I F n μ 𝕜 isOpen_univ).subtype) :=
  have := finiteDimensional_harmonic (F := F) (𝕜 := 𝕜) hμ n
  (harmonicEquivLoc F n 𝕜 hμ).finiteDimensional

/-- **The dimension of the harmonic forms is the dimension of the cohomology**, of the closed forms
modulo the exact ones. So it does not depend on the metric and on the measure:
`DeRhamCohomology.finrank_harmonic` is the same statement for the de Rham cohomology, which is
defined without them. -/
theorem finrank_harmonic (hμ : IsLocallyHaarOn I univ μ) (n : ℕ) :
    finrank 𝕜 (harmonic I F μ univ 𝕜 n) = finrank 𝕜 (locClosed I F n μ 𝕜 isOpen_univ ⧸
      (locExact I F μ 𝕜 isOpen_univ n).comap (locClosed I F n μ 𝕜 isOpen_univ).subtype) :=
  (harmonicEquivLoc F n 𝕜 hμ).finrank_eq

/-- On a connected compact manifold the harmonic forms of degree 0 have the dimension of `F`. -/
theorem finrank_harmonic_zero [ConnectedSpace M] (hμ : IsLocallyHaarOn I univ μ) :
    finrank 𝕜 (harmonic I F μ univ 𝕜 0) = finrank 𝕜 F := by
  rw [finrank_harmonic hμ, finrank_locClosed_zero_quotient hμ isOpen_univ isPreconnected_univ
    univ_nonempty]

/-! ### The gap -/

/-- **Poincaré's inequality**: on a compact manifold `δ ‖u‖ ≤ ‖du‖` for the forms `u` orthogonal to
the closed forms, with a constant `δ > 0`. -/
theorem exists_gap_extDeriv (hμ : IsLocallyHaarOn I univ μ) (n : ℕ) :
    ∃ δ > 0, ∀ (u : LpForm I F n 2 μ) (v : LpForm I F (n + 1) 2 μ),
      (u, v) ∈ (extDeriv I F n 2 μ univ 𝕜).graph → u ∈ (extDeriv I F n 2 μ univ 𝕜).kerᗮ →
        δ * ‖u‖ ≤ ‖v‖ := by
  have h1 := isClosed_extDeriv (F := F) (n := n) (p := 2) (𝕜 := 𝕜) hμ
  have h2 := isClosed_range_extDeriv (F := F) (𝕜 := 𝕜) hμ n
  obtain ⟨δ, hδ, h⟩ := (LinearPMap.isClosed_range_iff_exists_gap h1).1 h2
  refine ⟨δ, hδ, fun u v huv hu => ?_⟩
  obtain ⟨x, rfl, rfl⟩ := (LinearPMap.mem_graph_iff _).1 huv
  exact h x hu

/-- On a compact manifold `δ ‖u‖ ≤ ‖δu‖` for the forms `u` orthogonal to the coclosed forms, with a
constant `δ > 0`. -/
theorem exists_gap_codiff (hμ : IsLocallyHaarOn I univ μ) (n : ℕ) :
    ∃ δ > 0, ∀ (u : LpForm I F (n + 1) 2 μ) (v : LpForm I F n 2 μ),
      (u, v) ∈ (codiff I F n μ univ 𝕜).graph → u ∈ (codiff I F n μ univ 𝕜).kerᗮ →
        δ * ‖u‖ ≤ ‖v‖ := by
  have h1 := isClosed_codiff (F := F) (n := n) (𝕜 := 𝕜) hμ
  have h2 := isClosed_range_codiff (F := F) (𝕜 := 𝕜) hμ n
  obtain ⟨δ, hδ, h⟩ := (LinearPMap.isClosed_range_iff_exists_gap h1).1 h2
  refine ⟨δ, hδ, fun u v huv hu => ?_⟩
  obtain ⟨x, rfl, rfl⟩ := (LinearPMap.mem_graph_iff _).1 huv
  exact h x hu

/-! ### The Green operator -/

omit [CompactSpace M] [T2Space M] [CompleteSpace F] [FiniteDimensional 𝕜 F] in
variable (I F μ 𝕜) in
/-- The operator before `extDeriv I F n 2 μ univ 𝕜` in the complex: the exterior derivative in
degree `n - 1`, and zero for `n = 0`. -/
private noncomputable def previous : ∀ n : ℕ, LpForm I F (n - 1) 2 μ →ₗ.[𝕜] LpForm I F n 2 μ
  | 0 => ((0 : LpForm I F 0 2 μ →L[𝕜] LpForm I F 0 2 μ) :
      LpForm I F 0 2 μ →ₗ[𝕜] LpForm I F 0 2 μ).toPMap ⊤
  | n + 1 => extDeriv I F n 2 μ univ 𝕜

omit [CompactSpace M] [FiniteDimensional 𝕜 F] in
private theorem dense_previous (hμ : IsLocallyHaarOn I univ μ) : ∀ n : ℕ,
    Dense ((previous I F μ 𝕜 n).domain : Set (LpForm I F (n - 1) 2 μ))
  | 0 => dense_univ
  | _ + 1 => dense_domain_extDeriv hμ (by simp)

omit [CompactSpace M] [FiniteDimensional 𝕜 F] [T2Space M] in
private theorem isClosed_previous (hμ : IsLocallyHaarOn I univ μ) :
    ∀ n : ℕ, (previous I F μ 𝕜 n).IsClosed
  | 0 => LinearPMap.isClosed_toPMap 0
  | _ + 1 => isClosed_extDeriv hμ

omit [CompactSpace M] [FiniteDimensional 𝕜 F] [T2Space M] in
private theorem previous_mem_ker (hμ : IsLocallyHaarOn I univ μ) : ∀ (n : ℕ)
    (x : (previous I F μ 𝕜 n).domain), previous I F μ 𝕜 n x ∈ (extDeriv I F n 2 μ univ 𝕜).ker
  | 0, _ => Submodule.zero_mem _
  | _ + 1, x => extDeriv_mem_ker_extDeriv hμ x

private theorem isClosed_range_previous (hμ : IsLocallyHaarOn I univ μ) :
    ∀ n : ℕ, IsClosed (range (previous I F μ 𝕜 n))
  | 0 => by
    have h : range (previous I F μ 𝕜 0) = {0} :=
      eq_singleton_iff_unique_mem.2 ⟨⟨0, rfl⟩, by rintro _ ⟨x, rfl⟩; rfl⟩
    rw [h]
    exact isClosed_singleton
  | n + 1 => isClosed_range_extDeriv hμ n

omit [CompactSpace M] [FiniteDimensional 𝕜 F] [T2Space M] in
private theorem ker_inf_ker_adjoint_previous : ∀ n : ℕ,
    (extDeriv I F n 2 μ univ 𝕜).ker ⊓ (previous I F μ 𝕜 n)†.ker = harmonic I F μ univ 𝕜 n
  | 0 => by
    rw [harmonic_zero, inf_eq_left]
    intro x _
    refine (LinearPMap.mem_ker_adjoint_iff dense_univ).2 fun y => ?_
    exact inner_zero_right _
  | _ + 1 => rfl

private theorem isClosed_range_root (hμ : IsLocallyHaarOn I univ μ) (n : ℕ) :
    IsClosed (range (LinearPMap.laplaceRoot (previous I F μ 𝕜 n) (extDeriv I F n 2 μ univ 𝕜))) :=
  LinearPMap.isClosed_range_laplaceRoot (dense_previous hμ n) (isClosed_previous hμ n)
    (isClosed_extDeriv hμ) (previous_mem_ker hμ n) (isClosed_range_previous hμ n)
    (isClosed_range_extDeriv hμ n)

variable (I F μ 𝕜) in
/-- **The Green operator** of the Laplace operator `dδ + δd` on a compact manifold, in degree `n`:
the inverse of the Laplace operator on the orthogonal complement of the harmonic forms, extended by
zero to the harmonic forms. -/
noncomputable def green (hμ : IsLocallyHaarOn I univ μ) (n : ℕ) :
    LpForm I F n 2 μ →L[𝕜] LpForm I F n 2 μ :=
  LinearPMap.hodgeGreenOperator (A := previous I F μ 𝕜 n) (B := extDeriv I F n 2 μ univ 𝕜)
    (dense_previous hμ n) (isClosed_extDeriv hμ)
    (isClosed_range_root hμ n)

/-- The Green operator is self-adjoint. -/
theorem isSelfAdjoint_green (hμ : IsLocallyHaarOn I univ μ) (n : ℕ) :
    IsSelfAdjoint (green I F μ 𝕜 hμ n) :=
  LinearPMap.isSelfAdjoint_hodgeGreenOperator (A := previous I F μ 𝕜 n)
    (B := extDeriv I F n 2 μ univ 𝕜) (dense_previous hμ n) (isClosed_extDeriv hμ)
    (isClosed_range_root hμ n)

/-- The Green operator is positive. -/
theorem isPositive_green (hμ : IsLocallyHaarOn I univ μ) (n : ℕ) :
    (green I F μ 𝕜 hμ n).IsPositive :=
  LinearPMap.isPositive_hodgeGreenOperator (A := previous I F μ 𝕜 n)
    (B := extDeriv I F n 2 μ univ 𝕜) (dense_previous hμ n) (isClosed_extDeriv hμ)
    (isClosed_range_root hμ n)

/-- The values of the Green operator are orthogonal to the harmonic forms. -/
theorem green_mem_orthogonal (hμ : IsLocallyHaarOn I univ μ) (u : LpForm I F n 2 μ) :
    green I F μ 𝕜 hμ n u ∈ (harmonic I F μ univ 𝕜 n)ᗮ := by
  rw [← ker_inf_ker_adjoint_previous]
  exact LinearPMap.hodgeGreenOperator_mem_orthogonal (A := previous I F μ 𝕜 n)
    (B := extDeriv I F n 2 μ univ 𝕜) (dense_previous hμ n) (isClosed_extDeriv hμ)
    (isClosed_range_root hμ n) u

/-- **The kernel of the Green operator** is the space of harmonic forms. -/
theorem green_eq_zero_iff (hμ : IsLocallyHaarOn I univ μ) {h : LpForm I F n 2 μ} :
    green I F μ 𝕜 hμ n h = 0 ↔ h ∈ harmonic I F μ univ 𝕜 n := by
  rw [← ker_inf_ker_adjoint_previous]
  exact LinearPMap.hodgeGreenOperator_eq_zero_iff (A := previous I F μ 𝕜 n)
    (B := extDeriv I F n 2 μ univ 𝕜) (dense_previous hμ n) (isClosed_previous hμ n)
    (dense_domain_extDeriv hμ (by simp)) (isClosed_extDeriv hμ) (previous_mem_ker hμ n)
    (isClosed_range_root hμ n)

/-- The Green operator is zero on the harmonic forms. -/
theorem green_eq_zero (hμ : IsLocallyHaarOn I univ μ) {h : LpForm I F n 2 μ}
    (hh : h ∈ harmonic I F μ univ 𝕜 n) : green I F μ 𝕜 hμ n h = 0 :=
  (green_eq_zero_iff hμ).2 hh

private theorem exists_green_mem_graph (hμ : IsLocallyHaarOn I univ μ) (u : LpForm I F n 2 μ) :
    ∃ h ∈ harmonic I F μ univ 𝕜 n, (green I F μ 𝕜 hμ n u, u - h) ∈
      (LinearPMap.hodgeLaplacian (previous I F μ 𝕜 n) (extDeriv I F n 2 μ univ 𝕜)).graph := by
  have h1 := LinearPMap.isClosed_harmonic (A := previous I F μ 𝕜 n)
    (B := extDeriv I F n 2 μ univ 𝕜) (dense_previous hμ n) (isClosed_extDeriv hμ)
  have := h1.completeSpace_coe
  refine ⟨_, (ker_inf_ker_adjoint_previous n).le (Submodule.starProjection_apply_mem _ u), ?_⟩
  exact LinearPMap.hodgeGreenOperator_mem_graph (A := previous I F μ 𝕜 n)
    (B := extDeriv I F n 2 μ univ 𝕜) (dense_previous hμ n) (isClosed_previous hμ n)
    (dense_domain_extDeriv hμ (by simp)) (isClosed_extDeriv hμ) (previous_mem_ker hμ n)
    (isClosed_range_root hμ n) u

/-- **`u = h + dδGu + δdGu`** with a harmonic form `h`, for every form `u` in `L²` of positive
degree on a compact manifold: with `v = δGu` and `w = dGu`, the forms `a = dv` and `b = δw` are the
exact and the coexact part of `u`. -/
theorem exists_eq_harmonic_add_green (hμ : IsLocallyHaarOn I univ μ)
    (u : LpForm I F (n + 1) 2 μ) : ∃ h ∈ harmonic I F μ univ 𝕜 (n + 1), ∃ v w a b,
      (green I F μ 𝕜 hμ (n + 1) u, v) ∈ (codiff I F n μ univ 𝕜).graph ∧
      (green I F μ 𝕜 hμ (n + 1) u, w) ∈ (extDeriv I F (n + 1) 2 μ univ 𝕜).graph ∧
      (v, a) ∈ (extDeriv I F n 2 μ univ 𝕜).graph ∧
      (w, b) ∈ (codiff I F (n + 1) μ univ 𝕜).graph ∧ u = h + a + b := by
  obtain ⟨h, hh, h1⟩ := exists_green_mem_graph (𝕜 := 𝕜) hμ u
  obtain ⟨w, v, b, a, h2, h3, h4, h5, h6⟩ := (LinearPMap.mem_graph_hodgeLaplacian_iff
    (A := previous I F μ 𝕜 (n + 1)) (B := extDeriv I F (n + 1) 2 μ univ 𝕜)
    (dense_previous hμ (n + 1)) (isClosed_previous hμ (n + 1)) (dense_domain_extDeriv hμ (by simp))
    (isClosed_extDeriv hμ) (previous_mem_ker hμ (n + 1))).1 h1
  refine ⟨h, hh, v, w, a, b, h3, h2, h5, h4, ?_⟩
  rw [add_assoc, add_comm a b, ← h6, add_sub_cancel]

/-- **`u = h + δdGu`** with a harmonic form `h`, for every form `u` in `L²` of degree 0 on a compact
manifold. -/
theorem exists_eq_harmonic_add_green_zero (hμ : IsLocallyHaarOn I univ μ) (u : LpForm I F 0 2 μ) :
    ∃ h ∈ harmonic I F μ univ 𝕜 0, ∃ w b,
      (green I F μ 𝕜 hμ 0 u, w) ∈ (extDeriv I F 0 2 μ univ 𝕜).graph ∧
      (w, b) ∈ (codiff I F 0 μ univ 𝕜).graph ∧ u = h + b := by
  obtain ⟨h, hh, h1⟩ := exists_green_mem_graph (𝕜 := 𝕜) hμ u
  obtain ⟨w, v, b, a, h2, -, h4, h5, h6⟩ := (LinearPMap.mem_graph_hodgeLaplacian_iff
    (A := previous I F μ 𝕜 0) (B := extDeriv I F 0 2 μ univ 𝕜)
    (dense_previous hμ 0) (isClosed_previous hμ 0) (dense_domain_extDeriv hμ (by simp))
    (isClosed_extDeriv hμ) (previous_mem_ker hμ 0)).1 h1
  have h7 : a = 0 := by
    obtain ⟨x, -, hx⟩ := (LinearPMap.mem_graph_iff _).1 h5
    exact hx.symm
  refine ⟨h, hh, w, b, h2, h4, ?_⟩
  rw [h7, add_zero] at h6
  rw [← h6, add_sub_cancel]

omit [CompactSpace M] [FiniteDimensional 𝕜 F] in
private theorem inner_eq_of_mem_graph (hμ : IsLocallyHaarOn I univ μ) {x a : LpForm I F n 2 μ}
    {y b : LpForm I F (n + 1) 2 μ} (h : (x, y) ∈ (extDeriv I F n 2 μ univ 𝕜).graph)
    (h' : (b, a) ∈ (codiff I F n μ univ 𝕜).graph) : inner 𝕜 y b = inner 𝕜 x a :=
  (mem_graph_codiff_iff_inner hμ).1 h' x y ((mem_graph_extDeriv_iff hμ).1 h)

/-- **`⟪Gu, u⟫ = ‖δGu‖² + ‖dGu‖²`**, in positive degree. -/
theorem inner_green (hμ : IsLocallyHaarOn I univ μ) {u : LpForm I F (n + 1) 2 μ}
    {v : LpForm I F n 2 μ} {w : LpForm I F (n + 2) 2 μ}
    (hv : (green I F μ 𝕜 hμ (n + 1) u, v) ∈ (codiff I F n μ univ 𝕜).graph)
    (hw : (green I F μ 𝕜 hμ (n + 1) u, w) ∈ (extDeriv I F (n + 1) 2 μ univ 𝕜).graph) :
    inner 𝕜 (green I F μ 𝕜 hμ (n + 1) u) u = ((‖v‖ ^ 2 + ‖w‖ ^ 2 : ℝ) : 𝕜) := by
  obtain ⟨h, hh, v', w', a, b, h1, h2, h3, h4, h5⟩ := exists_eq_harmonic_add_green (𝕜 := 𝕜) hμ u
  obtain rfl := (codiff I F n μ univ 𝕜).mem_graph_snd_inj h1 hv rfl
  obtain rfl := (extDeriv I F (n + 1) 2 μ univ 𝕜).mem_graph_snd_inj h2 hw rfl
  have h6 := inner_eq_of_mem_graph hμ h3 h1
  have h7 := inner_eq_of_mem_graph hμ h2 h4
  have h8 := (Submodule.mem_orthogonal' _ _).1 (green_mem_orthogonal (𝕜 := 𝕜) hμ u) h hh
  set g := green I F μ 𝕜 hμ (n + 1) u
  calc inner 𝕜 g u = inner 𝕜 g (h + a + b) := congrArg (inner 𝕜 g) h5
    _ = starRingEnd 𝕜 (inner 𝕜 a g) + inner 𝕜 g b := by
        rw [inner_add_right, inner_add_right, h8, zero_add, inner_conj_symm]
    _ = _ := by
        rw [h6, ← h7, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K]
        simp

/-- **`⟪Gu, u⟫ = ‖dGu‖²`** in degree 0. -/
theorem inner_green_zero (hμ : IsLocallyHaarOn I univ μ) {u : LpForm I F 0 2 μ}
    {w : LpForm I F 1 2 μ}
    (hw : (green I F μ 𝕜 hμ 0 u, w) ∈ (extDeriv I F 0 2 μ univ 𝕜).graph) :
    inner 𝕜 (green I F μ 𝕜 hμ 0 u) u = ((‖w‖ ^ 2 : ℝ) : 𝕜) := by
  obtain ⟨h, hh, w', b, h2, h4, h5⟩ := exists_eq_harmonic_add_green_zero (𝕜 := 𝕜) hμ u
  obtain rfl := (extDeriv I F 0 2 μ univ 𝕜).mem_graph_snd_inj h2 hw rfl
  have h7 := inner_eq_of_mem_graph hμ h2 h4
  have h8 := (Submodule.mem_orthogonal' _ _).1 (green_mem_orthogonal (𝕜 := 𝕜) hμ u) h hh
  set g := green I F μ 𝕜 hμ 0 u
  calc inner 𝕜 g u = inner 𝕜 g (h + b) := congrArg (inner 𝕜 g) h5
    _ = _ := by
        rw [inner_add_right, h8, zero_add, ← h7, inner_self_eq_norm_sq_to_K]
        simp

/-! ### The Green operator and the Laplace operator -/

omit [CompactSpace M] [FiniteDimensional 𝕜 F] in
private theorem hodgeLaplacian_previous_zero (hμ : IsLocallyHaarOn I univ μ) :
    LinearPMap.hodgeLaplacian (previous I F μ 𝕜 0) (extDeriv I F 0 2 μ univ 𝕜) =
      (extDeriv I F 0 2 μ univ 𝕜).adjointCompSelf :=
  LinearPMap.hodgeLaplacian_zero_left (H₀ := LpForm I F 0 2 μ) (B := extDeriv I F 0 2 μ univ 𝕜)
    (dense_domain_extDeriv hμ (by simp)) (isClosed_extDeriv hμ)

private theorem green_mem_graph (hμ : IsLocallyHaarOn I univ μ) (n : ℕ)
    [h : (harmonic I F μ univ 𝕜 n).HasOrthogonalProjection] (z : LpForm I F n 2 μ) :
    (green I F μ 𝕜 hμ n z, z - (harmonic I F μ univ 𝕜 n).starProjection z) ∈
      (LinearPMap.hodgeLaplacian (previous I F μ 𝕜 n) (extDeriv I F n 2 μ univ 𝕜)).graph := by
  have h1 := ker_inf_ker_adjoint_previous (I := I) (F := F) (μ := μ) (𝕜 := 𝕜) n
  revert h
  rw [← h1]
  intro h
  exact LinearPMap.hodgeGreenOperator_mem_graph (A := previous I F μ 𝕜 n)
    (B := extDeriv I F n 2 μ univ 𝕜) (dense_previous hμ n) (isClosed_previous hμ n)
    (dense_domain_extDeriv hμ (by simp)) (isClosed_extDeriv hμ) (previous_mem_ker hμ n)
    (isClosed_range_root hμ n) z

private theorem green_eq_sub (hμ : IsLocallyHaarOn I univ μ) (n : ℕ)
    [h : (harmonic I F μ univ 𝕜 n).HasOrthogonalProjection] {x z : LpForm I F n 2 μ}
    (hx : (x, z) ∈ (LinearPMap.hodgeLaplacian (previous I F μ 𝕜 n)
      (extDeriv I F n 2 μ univ 𝕜)).graph) :
    green I F μ 𝕜 hμ n z = x - (harmonic I F μ univ 𝕜 n).starProjection x := by
  have h1 := ker_inf_ker_adjoint_previous (I := I) (F := F) (μ := μ) (𝕜 := 𝕜) n
  revert h
  rw [← h1]
  intro h
  exact LinearPMap.hodgeGreenOperator_eq_sub (A := previous I F μ 𝕜 n)
    (B := extDeriv I F n 2 μ univ 𝕜) (dense_previous hμ n) (isClosed_previous hμ n)
    (dense_domain_extDeriv hμ (by simp)) (isClosed_extDeriv hμ) (previous_mem_ker hμ n)
    (isClosed_range_root hμ n) hx

private theorem green_eq_inv_smul (hμ : IsLocallyHaarOn I univ μ) (n : ℕ) {x : LpForm I F n 2 μ}
    {c : 𝕜} (hc : c ≠ 0) (hx : (x, c • x) ∈ (LinearPMap.hodgeLaplacian (previous I F μ 𝕜 n)
      (extDeriv I F n 2 μ univ 𝕜)).graph) : green I F μ 𝕜 hμ n x = c⁻¹ • x :=
  LinearPMap.hodgeGreenOperator_eq_inv_smul (A := previous I F μ 𝕜 n)
    (B := extDeriv I F n 2 μ univ 𝕜) (dense_previous hμ n) (isClosed_previous hμ n)
    (dense_domain_extDeriv hμ (by simp)) (isClosed_extDeriv hμ) (previous_mem_ker hμ n)
    (isClosed_range_root hμ n) hc hx

private theorem exists_mem_graph_iff (hμ : IsLocallyHaarOn I univ μ) (n : ℕ)
    {z : LpForm I F n 2 μ} : (∃ x, (x, z) ∈
      (LinearPMap.hodgeLaplacian (previous I F μ 𝕜 n) (extDeriv I F n 2 μ univ 𝕜)).graph) ↔
      z ∈ (harmonic I F μ univ 𝕜 n)ᗮ := by
  rw [← ker_inf_ker_adjoint_previous]
  exact LinearPMap.exists_mem_graph_hodgeLaplacian_iff (A := previous I F μ 𝕜 n)
    (B := extDeriv I F n 2 μ univ 𝕜) (dense_previous hμ n) (isClosed_previous hμ n)
    (dense_domain_extDeriv hμ (by simp)) (isClosed_extDeriv hμ) (previous_mem_ker hμ n)
    (isClosed_range_root hμ n)

/-- The space of harmonic forms on a compact manifold has an orthogonal projection. -/
theorem hasOrthogonalProjection_harmonic (hμ : IsLocallyHaarOn I univ μ) (n : ℕ) :
    (harmonic I F μ univ 𝕜 n).HasOrthogonalProjection :=
  have := finiteDimensional_harmonic (F := F) (𝕜 := 𝕜) hμ n
  inferInstance

/-- **The Green operator is a right inverse of the Laplace operator**: `Δ G z = z - P z` in positive
degree, where `P` is the orthogonal projection onto the harmonic forms. The kernel of `Δ` is the
space of harmonic forms, by `LpForm.ker_hodgeLaplacian`. -/
theorem green_mem_graph_hodgeLaplacian (hμ : IsLocallyHaarOn I univ μ)
    [(harmonic I F μ univ 𝕜 (n + 1)).HasOrthogonalProjection] (z : LpForm I F (n + 1) 2 μ) :
    (green I F μ 𝕜 hμ (n + 1) z, z - (harmonic I F μ univ 𝕜 (n + 1)).starProjection z) ∈
      (LinearPMap.hodgeLaplacian (extDeriv I F n 2 μ univ 𝕜)
        (extDeriv I F (n + 1) 2 μ univ 𝕜)).graph :=
  green_mem_graph hμ (n + 1) z

/-- **The Green operator is a left inverse of the Laplace operator**: if `Δ x = z`, then
`G z = x - P x`, in positive degree. -/
theorem green_eq_sub_of_mem_graph_hodgeLaplacian (hμ : IsLocallyHaarOn I univ μ)
    [(harmonic I F μ univ 𝕜 (n + 1)).HasOrthogonalProjection] {x z : LpForm I F (n + 1) 2 μ}
    (h : (x, z) ∈ (LinearPMap.hodgeLaplacian (extDeriv I F n 2 μ univ 𝕜)
      (extDeriv I F (n + 1) 2 μ univ 𝕜)).graph) :
    green I F μ 𝕜 hμ (n + 1) z = x - (harmonic I F μ univ 𝕜 (n + 1)).starProjection x :=
  green_eq_sub hμ (n + 1) h

/-- **Eigenforms**, in positive degree: if `Δx = c x` with `c ≠ 0`, then `Gx = c⁻¹ x`. -/
theorem green_eq_inv_smul_of_mem_graph_hodgeLaplacian (hμ : IsLocallyHaarOn I univ μ)
    {x : LpForm I F (n + 1) 2 μ} {c : 𝕜} (hc : c ≠ 0)
    (h : (x, c • x) ∈ (LinearPMap.hodgeLaplacian (extDeriv I F n 2 μ univ 𝕜)
      (extDeriv I F (n + 1) 2 μ univ 𝕜)).graph) : green I F μ 𝕜 hμ (n + 1) x = c⁻¹ • x :=
  green_eq_inv_smul hμ (n + 1) hc h

/-- **`Δ G z = z - P z` in degree 0**, where the Laplace operator is `δd` and `P` is the orthogonal
projection onto the harmonic functions. The kernel of `δd` is the kernel of `d`, by
`LinearPMap.ker_adjointCompSelf`. -/
theorem green_mem_graph_adjointCompSelf (hμ : IsLocallyHaarOn I univ μ)
    [(harmonic I F μ univ 𝕜 0).HasOrthogonalProjection] (z : LpForm I F 0 2 μ) :
    (green I F μ 𝕜 hμ 0 z, z - (harmonic I F μ univ 𝕜 0).starProjection z) ∈
      (extDeriv I F 0 2 μ univ 𝕜).adjointCompSelf.graph := by
  rw [← hodgeLaplacian_previous_zero hμ]
  exact green_mem_graph hμ 0 z

/-- **`G Δ x = x - P x` in degree 0**. -/
theorem green_eq_sub_of_mem_graph_adjointCompSelf (hμ : IsLocallyHaarOn I univ μ)
    [(harmonic I F μ univ 𝕜 0).HasOrthogonalProjection] {x z : LpForm I F 0 2 μ}
    (h : (x, z) ∈ (extDeriv I F 0 2 μ univ 𝕜).adjointCompSelf.graph) :
    green I F μ 𝕜 hμ 0 z = x - (harmonic I F μ univ 𝕜 0).starProjection x := by
  rw [← hodgeLaplacian_previous_zero hμ] at h
  exact green_eq_sub hμ 0 h

/-- **Eigenfunctions**: if `δdx = c x` with `c ≠ 0`, then `Gx = c⁻¹ x`. -/
theorem green_eq_inv_smul_of_mem_graph_adjointCompSelf (hμ : IsLocallyHaarOn I univ μ)
    {x : LpForm I F 0 2 μ} {c : 𝕜} (hc : c ≠ 0)
    (h : (x, c • x) ∈ (extDeriv I F 0 2 μ univ 𝕜).adjointCompSelf.graph) :
    green I F μ 𝕜 hμ 0 x = c⁻¹ • x := by
  rw [← hodgeLaplacian_previous_zero hμ] at h
  exact green_eq_inv_smul hμ 0 hc h

/-- **The Fredholm alternative** in positive degree: on a compact manifold the equation `Δ x = z`
has a solution if and only if `z` is orthogonal to the harmonic forms. A solution is `G z`. -/
theorem exists_mem_graph_hodgeLaplacian_iff (hμ : IsLocallyHaarOn I univ μ)
    {z : LpForm I F (n + 1) 2 μ} :
    (∃ x, (x, z) ∈ (LinearPMap.hodgeLaplacian (extDeriv I F n 2 μ univ 𝕜)
      (extDeriv I F (n + 1) 2 μ univ 𝕜)).graph) ↔ z ∈ (harmonic I F μ univ 𝕜 (n + 1))ᗮ :=
  exists_mem_graph_iff hμ (n + 1)

/-- **The solution of `Δ x = z`** that is orthogonal to the harmonic forms exists and is unique, if
`z` is orthogonal to the harmonic forms, in positive degree. The solution is `G z`. -/
theorem existsUnique_mem_graph_hodgeLaplacian (hμ : IsLocallyHaarOn I univ μ)
    {z : LpForm I F (n + 1) 2 μ} (hz : z ∈ (harmonic I F μ univ 𝕜 (n + 1))ᗮ) :
    ∃! x, x ∈ (harmonic I F μ univ 𝕜 (n + 1))ᗮ ∧ (x, z) ∈ (LinearPMap.hodgeLaplacian
      (extDeriv I F n 2 μ univ 𝕜) (extDeriv I F (n + 1) 2 μ univ 𝕜)).graph := by
  have := finiteDimensional_harmonic (F := F) (𝕜 := 𝕜) hμ (n + 1)
  have key {x : LpForm I F (n + 1) 2 μ} (h : (x, z) ∈ (LinearPMap.hodgeLaplacian
      (extDeriv I F n 2 μ univ 𝕜) (extDeriv I F (n + 1) 2 μ univ 𝕜)).graph) :=
    green_eq_sub_of_mem_graph_hodgeLaplacian hμ h
  refine ⟨green I F μ 𝕜 hμ (n + 1) z, ⟨?_, ?_⟩, fun x ⟨hx, h⟩ => ?_⟩
  · obtain ⟨x, h⟩ := (exists_mem_graph_hodgeLaplacian_iff hμ).2 hz
    exact key h ▸ Submodule.sub_starProjection_mem_orthogonal x
  · have h := green_mem_graph_hodgeLaplacian (𝕜 := 𝕜) hμ z
    rwa [(Submodule.starProjection_apply_eq_zero_iff _).2 hz, sub_zero] at h
  · rw [key h, (Submodule.starProjection_apply_eq_zero_iff _).2 hx, sub_zero]

/-- **The Fredholm alternative** in degree 0: on a compact manifold the equation `δd x = z` has a
solution if and only if `z` is orthogonal to the harmonic functions. -/
theorem exists_mem_graph_adjointCompSelf_iff (hμ : IsLocallyHaarOn I univ μ)
    {z : LpForm I F 0 2 μ} :
    (∃ x, (x, z) ∈ (extDeriv I F 0 2 μ univ 𝕜).adjointCompSelf.graph) ↔
      z ∈ (harmonic I F μ univ 𝕜 0)ᗮ := by
  rw [← hodgeLaplacian_previous_zero hμ]
  exact exists_mem_graph_iff hμ 0

/-- On a connected compact manifold a function in `L²` is orthogonal to the harmonic functions if
and only if its integral is zero. -/
theorem mem_orthogonal_harmonic_zero_iff [ConnectedSpace M] (hμ : IsLocallyHaarOn I univ μ)
    {z : LpForm I F 0 2 μ} : z ∈ (harmonic I F μ univ 𝕜 0)ᗮ ↔ ∫ x, z x 0 ∂μ = 0 := by
  have := (isClosed_compactCoexact_univ (F := F) (𝕜 := 𝕜) hμ 0).completeSpace_coe
  rw [harmonic_zero, ← orthogonal_compactCoexact_univ hμ, Submodule.orthogonal_orthogonal,
    mem_compactCoexact_zero_iff_of_isPreconnected hμ isOpen_univ isPreconnected_univ
      (compactlySupportedIn_univ.ge trivial)]

/-- **Poisson's equation** on a connected compact manifold: `δd x = z` has a solution if and only if
the integral of `z` is zero. -/
theorem exists_mem_graph_adjointCompSelf_iff_integral_eq_zero [ConnectedSpace M]
    (hμ : IsLocallyHaarOn I univ μ) {z : LpForm I F 0 2 μ} :
    (∃ x, (x, z) ∈ (extDeriv I F 0 2 μ univ 𝕜).adjointCompSelf.graph) ↔ ∫ x, z x 0 ∂μ = 0 := by
  rw [exists_mem_graph_adjointCompSelf_iff hμ, mem_orthogonal_harmonic_zero_iff hμ]

/-- **The Green operator commutes with the exterior derivative**: if `du = v` then `dGu = Gv`. -/
theorem green_mem_graph_extDeriv (hμ : IsLocallyHaarOn I univ μ) {u : LpForm I F n 2 μ}
    {v : LpForm I F (n + 1) 2 μ} (h : (u, v) ∈ (extDeriv I F n 2 μ univ 𝕜).graph) :
    (green I F μ 𝕜 hμ n u, green I F μ 𝕜 hμ (n + 1) v) ∈ (extDeriv I F n 2 μ univ 𝕜).graph :=
  LinearPMap.hodgeGreenOperator_mem_graph_of_mem_graph (A := previous I F μ 𝕜 n)
    (B := extDeriv I F n 2 μ univ 𝕜) (C := extDeriv I F (n + 1) 2 μ univ 𝕜)
    (dense_previous hμ n) (isClosed_previous hμ n)
    (dense_domain_extDeriv hμ (by simp)) (isClosed_extDeriv hμ) (dense_domain_extDeriv hμ (by simp))
    (isClosed_extDeriv hμ) (previous_mem_ker hμ n) (extDeriv_mem_ker_extDeriv hμ)
    (isClosed_range_root hμ n) (isClosed_range_root hμ (n + 1)) h

/-- **The Green operator commutes with the codifferential**: if `δv = u` then `δGv = Gu`. -/
theorem green_mem_graph_codiff (hμ : IsLocallyHaarOn I univ μ) {u : LpForm I F n 2 μ}
    {v : LpForm I F (n + 1) 2 μ} (h : (v, u) ∈ (codiff I F n μ univ 𝕜).graph) :
    (green I F μ 𝕜 hμ (n + 1) v, green I F μ 𝕜 hμ n u) ∈ (codiff I F n μ univ 𝕜).graph :=
  LinearPMap.hodgeGreenOperator_mem_graph_adjoint_of_mem_graph (A := previous I F μ 𝕜 n)
    (B := extDeriv I F n 2 μ univ 𝕜) (C := extDeriv I F (n + 1) 2 μ univ 𝕜)
    (dense_previous hμ n)
    (isClosed_previous hμ n) (dense_domain_extDeriv hμ (by simp)) (isClosed_extDeriv hμ)
    (dense_domain_extDeriv hμ (by simp)) (isClosed_extDeriv hμ) (previous_mem_ker hμ n)
    (extDeriv_mem_ker_extDeriv hμ)
    (isClosed_range_root hμ n) (isClosed_range_root hμ (n + 1)) h

/-- **The canonical primitive.** On a compact manifold let `v` be a closed form of positive degree
in `L²` that is orthogonal to the harmonic forms. Then `v = d w` with `w = δ G v`. -/
theorem exists_mem_graph_extDeriv_codiff_green (hμ : IsLocallyHaarOn I univ μ)
    {v : LpForm I F (n + 1) 2 μ} (hv : v ∈ (extDeriv I F (n + 1) 2 μ univ 𝕜).ker)
    (h : v ∈ (harmonic I F μ univ 𝕜 (n + 1))ᗮ) : ∃ w,
      (green I F μ 𝕜 hμ (n + 1) v, w) ∈ (codiff I F n μ univ 𝕜).graph ∧
        (w, v) ∈ (extDeriv I F n 2 μ univ 𝕜).graph := by
  obtain ⟨k, hk, w, w', a, b, h1, h2, h3, h4, h5⟩ := exists_eq_harmonic_add_green (𝕜 := 𝕜) hμ v
  have h0 : (v, (0 : LpForm I F (n + 2) 2 μ)) ∈ (extDeriv I F (n + 1) 2 μ univ 𝕜).graph :=
    LinearPMap.mem_ker_iff_mem_graph.1 hv
  have h6 := _root_.map_zero (green I F μ 𝕜 hμ (n + 2)) ▸ green_mem_graph_extDeriv hμ h0
  have h7 : w' = 0 := (extDeriv I F (n + 1) 2 μ univ 𝕜).mem_graph_snd_inj h2 h6 rfl
  have h8 : b = 0 := (codiff I F (n + 1) μ univ 𝕜).mem_graph_snd_inj h4 (Submodule.zero_mem _) h7
  have h9 : a ∈ (harmonic I F μ univ 𝕜 (n + 1))ᗮ := fun x hx =>
    LinearPMap.inner_eq_zero_of_mem_ker_adjoint (A := extDeriv I F n 2 μ univ 𝕜)
      (dense_domain_extDeriv hμ (by simp)) hx.2 h3
  have h10 : v = a := eq_of_eq_add_of_mem_orthogonal hk h h9 (h5.trans (by rw [h8, add_zero]))
  exact ⟨w, h1, h10 ▸ h3⟩

/-- **The canonical coprimitive.** On a compact manifold let `v` be a coclosed form of positive
degree in `L²` that is orthogonal to the harmonic forms. Then `v = δ w` with `w = d G v`. -/
theorem exists_mem_graph_codiff_extDeriv_green (hμ : IsLocallyHaarOn I univ μ)
    {v : LpForm I F (n + 1) 2 μ} (hv : v ∈ (codiff I F n μ univ 𝕜).ker)
    (h : v ∈ (harmonic I F μ univ 𝕜 (n + 1))ᗮ) : ∃ w,
      (green I F μ 𝕜 hμ (n + 1) v, w) ∈ (extDeriv I F (n + 1) 2 μ univ 𝕜).graph ∧
        (w, v) ∈ (codiff I F (n + 1) μ univ 𝕜).graph := by
  obtain ⟨k, hk, w', w, a, b, h1, h2, h3, h4, h5⟩ := exists_eq_harmonic_add_green (𝕜 := 𝕜) hμ v
  have h0 : (v, (0 : LpForm I F n 2 μ)) ∈ (codiff I F n μ univ 𝕜).graph :=
    LinearPMap.mem_ker_iff_mem_graph.1 hv
  have h6 := _root_.map_zero (green I F μ 𝕜 hμ n) ▸ green_mem_graph_codiff hμ h0
  have h7 : w' = 0 := (codiff I F n μ univ 𝕜).mem_graph_snd_inj h1 h6 rfl
  have h8 : a = 0 := (extDeriv I F n 2 μ univ 𝕜).mem_graph_snd_inj h3 (Submodule.zero_mem _) h7
  have h9 : b ∈ (harmonic I F μ univ 𝕜 (n + 1))ᗮ := fun x hx =>
    LinearPMap.inner_eq_zero_of_mem_ker (A := extDeriv I F (n + 1) 2 μ univ 𝕜)
      (dense_domain_extDeriv hμ (by simp)) hx.1 h4
  have h10 : v = b := eq_of_eq_add_of_mem_orthogonal hk h h9 (h5.trans (by rw [h8, add_zero]))
  exact ⟨w, h2, h10 ▸ h4⟩

/-! ### Poincaré's inequality -/

/-- **Poincaré's inequality for forms**: on a compact manifold `‖u‖ ≤ C (‖du‖ + ‖δu‖)` for all forms
`u` of positive degree that are orthogonal to the harmonic forms. -/
theorem exists_norm_le_of_mem_orthogonal_harmonic (hμ : IsLocallyHaarOn I univ μ) (n : ℕ) :
    ∃ C : ℝ, ∀ u ∈ (harmonic I F μ univ 𝕜 (n + 1))ᗮ, ∀ (v : LpForm I F (n + 2) 2 μ)
      (w : LpForm I F n 2 μ), (u, v) ∈ (extDeriv I F (n + 1) 2 μ univ 𝕜).graph →
        (u, w) ∈ (codiff I F n μ univ 𝕜).graph → ‖u‖ ≤ C * (‖v‖ + ‖w‖) := by
  obtain ⟨ε₁, hε₁, h1⟩ := exists_gap_extDeriv (F := F) (𝕜 := 𝕜) hμ (n + 1)
  obtain ⟨ε₂, hε₂, h2⟩ := exists_gap_codiff (F := F) (𝕜 := 𝕜) hμ n
  exact ⟨ε₁⁻¹ + ε₂⁻¹, fun u hu v w huv huw => LinearPMap.norm_le_of_gap
    (A := extDeriv I F n 2 μ univ 𝕜) (B := extDeriv I F (n + 1) 2 μ univ 𝕜)
    (extDeriv_mem_ker_extDeriv hμ) (dense_domain_extDeriv hμ (by simp)) (isClosed_extDeriv hμ)
    hε₁ hε₂ h1 h2 hu huv huw⟩

/-- **Poincaré's inequality**: on a connected compact manifold `‖u‖ ≤ C ‖du‖` for all functions `u`
with `∫ u = 0`. -/
theorem exists_norm_le_of_integral_eq_zero [ConnectedSpace M] (𝕜 : Type*) [RCLike 𝕜]
    [InnerProductSpace 𝕜 F] [IsScalarTower ℝ 𝕜 F] [FiniteDimensional 𝕜 F]
    (hμ : IsLocallyHaarOn I univ μ) : ∃ C : ℝ, ∀ (u : LpForm I F 0 2 μ) (v : LpForm I F 1 2 μ),
      (u, v) ∈ (extDeriv I F 0 2 μ univ 𝕜).graph → ∫ x, u x 0 ∂μ = 0 → ‖u‖ ≤ C * ‖v‖ := by
  obtain ⟨ε, hε, h⟩ := exists_gap_extDeriv (F := F) (𝕜 := 𝕜) hμ 0
  refine ⟨ε⁻¹, fun u v huv hu => (le_inv_mul_iff₀ hε).2 (h u v huv ?_)⟩
  exact (mem_orthogonal_harmonic_zero_iff hμ).2 hu

end LpForm
