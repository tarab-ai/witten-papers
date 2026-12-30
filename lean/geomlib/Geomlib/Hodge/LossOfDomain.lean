/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Hodge.Duality

/-!
# Bounded linear primitives with loss of domain

A closed range for `d` on an open set `O` cannot be expected without conditions on the boundary of
`O`. But if the domain may become smaller, everything is bounded: for a compact subset `K` of `O`
there is a bounded operator `h` such that `d (h u) = u` on the interior of `K` for all exact forms
`u`. The bounds involve only the values on a larger compact subset `K'` of `O`.

The operator `h` is the adjoint of the solution operator of least norm for the equation `δψ = φ`,
with `φ` supported in `K` and `ψ` supported in `K'`; see `LpForm.exists_codiff_primitive_bound`.

## Main definitions

* `LpForm.Contraction`: for open sets `A ⊆ A' ⊆ B`, bounded operators `p` and `κ` with
  `u - p u = d (κ u) + κ (d u)` on `A` for `u` and `du` in `L²`, where `p` has values in
  finite-dimensional spaces `N n` of closed forms on `A'`.

## Main statements

* `LpForm.exists_clm_primitive`: `d (h u) = u - P u` on the interior of `K` for all `u` in `L²`; `P`
  is a projection to coclosed forms with compact support, and `P u = 0` for exact `u`.
* `LpForm.exists_clm_primitive_of_closed`: the same for closed `u`, with `P` of finite rank;
  in degree 0 `LpForm.exists_finiteRank_eq_of_closed`.
* `LpForm.exists_primitive_norm_le`: exact forms, locally in `L²`, have primitives with bounds.
* `LpForm.exists_locClosed_sub_mem_locExact`: closed forms on a neighbourhood of a large compact
  subset of `O` have the same classes on `K` as closed forms on `O`.
* `LpForm.nonempty_contraction`: contractions exist if the closures of `A` and `A'` are compact and
  contained in `A'` and `B`. `LpForm.Contraction.equiv`: the space `N n` is the image of the
  cohomology of `B` in that of `A'`.
* `LpForm.finiteDimensional_map_locClosed`: this image has finite dimension.
-/

open Set Filter MeasureTheory Module Bundle Metric
open scoped Manifold Topology ENNReal NNReal InnerProductSpace

local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

/-! ### The adjoint of the solution of least norm -/

section abstract

variable {𝕜 X Y : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [InnerProductSpace 𝕜 X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace 𝕜 Y] [CompleteSpace Y]

/-- Let `D` be a closed operator, `X'` and `S` closed subspaces, and assume that every `y ∈ S` is
`D x` with `x ∈ X'` and `‖x‖ ≤ C ‖y‖`. The solution of least norm is a bounded linear map
`G : S → X'`. Its adjoint `h` satisfies `⟪D x, h u⟫ = ⟪x, u - P u⟫`, where `P` is the orthogonal
projection to the kernel of `D` in `X'`. -/
private theorem exists_adjoint_primitive {D : X →ₗ.[𝕜] Y} (hD : D.IsClosed) {X' : Submodule 𝕜 X}
    (hX : IsClosed (X' : Set X)) {S : Submodule 𝕜 Y} (hS : IsClosed (S : Set Y)) {C : ℝ}
    (hC : ∀ y ∈ S, ∃ x ∈ X', (x, y) ∈ D.graph ∧ ‖x‖ ≤ C * ‖y‖) :
    ∃ (h : X →L[𝕜] Y) (P : X →L[𝕜] X), (∀ u, h u ∈ S) ∧ (∀ u, P u ∈ X' ⊓ D.ker) ∧
      (∀ u, ∀ φ ∈ X' ⊓ D.ker, ⟪φ, u - P u⟫_𝕜 = 0) ∧
      (∀ x ∈ X', ∀ y ∈ S, (x, y) ∈ D.graph → ∀ u, ⟪y, h u⟫_𝕜 = ⟪x, u - P u⟫_𝕜) ∧
      ∀ u, (∀ x ∈ X', ⟪x, u⟫_𝕜 = 0) → h u = 0 ∧ P u = 0 := by
  have : CompleteSpace S := hS.completeSpace_coe
  have hN : IsClosed ((X' ⊓ D.ker : Submodule 𝕜 X) : Set X) := hX.inter (LinearPMap.isClosed_ker hD)
  have : CompleteSpace ↥(X' ⊓ D.ker) := hN.completeSpace_coe
  set N := X' ⊓ D.ker with hNdef
  have h0 (x : X) (y : Y) (x' : X) (hx : x ∈ X') (hx' : x' ∈ X') (h : (x, y) ∈ D.graph)
      (h' : (x', y) ∈ D.graph) : x - x' ∈ N := by
    refine ⟨X'.sub_mem hx hx', LinearPMap.mem_ker_iff_mem_graph.2 ?_⟩
    have h1 := D.graph.sub_mem h h'
    rwa [Prod.mk_sub_mk, sub_self] at h1
  choose! s hs hsD hsC using hC
  -- the solution of least norm
  have h1 (x : X) (hx : x ∈ N) : x - N.starProjection x = 0 := by
    rw [Submodule.starProjection_eq_self_iff.2 hx, sub_self]
  let G₀ : S →ₗ[𝕜] X :=
    { toFun := fun y => s y - N.starProjection (s y)
      map_add' := fun y z => by
        have h2 := h1 _ (h0 _ _ _ (hs _ (y + z).2) (X'.add_mem (hs _ y.2) (hs _ z.2))
          (hsD _ (y + z).2) (D.graph.add_mem (hsD _ y.2) (hsD _ z.2)))
        rw [map_sub, map_add] at h2
        rw [← sub_eq_zero, ← h2]
        abel
      map_smul' := fun c y => by
        have h2 := h1 _ (h0 _ _ _ (hs _ (c • y).2) (X'.smul_mem c (hs _ y.2))
          (hsD _ (c • y).2) (D.graph.smul_mem c (hsD _ y.2)))
        rw [map_sub, map_smul] at h2
        rw [RingHom.id_apply, smul_sub, ← sub_eq_zero, ← h2]
        abel }
  let G : S →L[𝕜] X := G₀.mkContinuous C fun y => by
    refine le_trans ?_ (hsC y y.2)
    change ‖s y - N.starProjection (s y)‖ ≤ ‖s y‖
    rw [← Submodule.starProjection_orthogonal_val]
    exact Submodule.norm_starProjection_apply_le _ _
  have hG (y : S) : G y = s y - N.starProjection (s y) := rfl
  have hGX (y : S) : G y ∈ X' :=
    X'.sub_mem (hs _ y.2) (Submodule.starProjection_apply_mem N (s y)).1
  refine ⟨S.subtypeL ∘L ContinuousLinearMap.adjoint G, N.starProjection,
    fun u => (ContinuousLinearMap.adjoint G u).2, fun u => Submodule.starProjection_apply_mem N u,
    fun u φ hφ => Submodule.sub_starProjection_mem_orthogonal u φ hφ, fun x hx y hy hxy u => ?_,
    fun u hu => ⟨?_, ?_⟩⟩
  · have h2 : ⟪y, (S.subtypeL ∘L ContinuousLinearMap.adjoint G) u⟫_𝕜 = ⟪G ⟨y, hy⟩, u⟫_𝕜 :=
      (ContinuousLinearMap.adjoint_inner_right G ⟨y, hy⟩ u)
    have h3 := h1 _ (h0 x y _ hx (hs y hy) hxy (hsD y hy))
    have h4 : G ⟨y, hy⟩ = x - N.starProjection x := by
      rw [hG, ← sub_eq_zero, ← neg_eq_zero, ← h3, map_sub]
      abel
    rw [h2, h4, inner_sub_left, inner_sub_right, Submodule.inner_starProjection_left_eq_right]
  · have h2 : ContinuousLinearMap.adjoint G u = 0 := ext_inner_left 𝕜 fun y => by
      rw [ContinuousLinearMap.adjoint_inner_right, hu _ (hGX y), inner_zero_right]
    change ((ContinuousLinearMap.adjoint G u : S) : Y) = 0
    rw [h2, Submodule.coe_zero]
  · refine (Submodule.starProjection_apply_eq_zero_iff N).2 fun φ hφ => hu φ hφ.1

end abstract

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [MeasurableSpace M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [BorelSpace M] [IsManifold I ∞ M] [BoundarylessManifold I M] [SecondCountableTopology M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F] {n : ℕ}
  {μ : Measure M} {O : Set M} {K : Set M}
  {𝕜 : Type*} [RCLike 𝕜] [InnerProductSpace 𝕜 F] [IsScalarTower ℝ 𝕜 F] [FiniteDimensional 𝕜 F]

namespace LpForm

/-! ### Primitives on compact sets -/

omit [MeasurableSpace E] [BorelSpace E] [T2Space M] [CompleteSpace F] [FiniteDimensional 𝕜 F] in
/-- The inner product with a form that vanishes outside `K` depends only on the values on `K`. -/
private theorem inner_eq_of_mem_supportedIn {φ u u' : LpForm I F n 2 μ}
    (hφ : φ ∈ supportedIn I F n 2 μ K 𝕜) (h : ∀ᵐ x ∂μ, x ∈ K → u x = u' x) :
    inner 𝕜 φ u = inner 𝕜 φ u' := by
  rw [← inner_conj_symm, ← inner_conj_symm (𝕜 := 𝕜) φ u', inner_def, inner_def,
    integral_formInner_congr_left hφ h]

omit [FiniteDimensional 𝕜 F] in
/-- The weak exterior derivative on the interior of a compact subset of `O` can be tested with
coexact forms that vanish outside this subset. -/
private theorem mhasWeakExtDeriv_interior (hμ : IsLocallyHaarOn I univ μ) (hK : IsCompact K)
    (hKO : K ⊆ O) {v : LpForm I F n 2 μ} {u : LpForm I F (n + 1) 2 μ}
    (h : ∀ ψ ∈ supportedIn I F (n + 1) 2 μ K 𝕜, ∀ ζ ∈ compactCoexact I F n μ O 𝕜 ⊓
      supportedIn I F n 2 μ K 𝕜, (ψ, ζ) ∈ (codiff I F n μ univ 𝕜).graph →
        inner 𝕜 ζ v = inner 𝕜 ψ u) : MHasWeakExtDeriv I (interior K) v u := by
  refine (mhasWeakExtDeriv_iff_forall_codiff 𝕜 hμ isOpen_interior
    (v.memLpForm.locMemLpFormOn _) (u.memLpForm.locMemLpFormOn _)).2 fun ψ hψ ζ hg => ?_
  obtain ⟨L, hL, hLK, hψL⟩ := hψ
  have hψK := supportedIn_mono (hLK.trans interior_subset) hψL
  have h1 := h ψ hψK ζ ⟨⟨ψ, ⟨K, hK, hKO, hψK⟩, hg⟩,
    mem_supportedIn_of_mem_graph_codiff hμ hK hg hψK⟩ hg
  rw [← inner_def, ← inner_def, ← inner_conj_symm, h1, inner_conj_symm]

/-- **Bounded linear primitives.** Let `K` be a compact subset of the open set `O`. There are a
compact subset `K'` of `O` and bounded operators `h`, from forms of degree `n + 1` to forms of
degree `n`, and `P` such that `d (h u) = u - P u` on the interior of `K`, for **every** form `u` in
`L²`. Here `P` is the orthogonal projection to the coclosed forms with compact support in `O` that
vanish outside `K'`; it is zero on the exact forms. The form `h u` vanishes outside `K`, and `h u`
and `P u` depend only on the restriction of `u` to `K'`. -/
theorem exists_clm_primitive (hμ : IsLocallyHaarOn I univ μ) (hO : IsOpen O) (hK : IsCompact K)
    (hKO : K ⊆ O) (n : ℕ) :
    ∃ (K' : Set M) (h : LpForm I F (n + 1) 2 μ →L[𝕜] LpForm I F n 2 μ)
      (P : LpForm I F (n + 1) 2 μ →L[𝕜] LpForm I F (n + 1) 2 μ),
      IsCompact K' ∧ K ⊆ K' ∧ K' ⊆ O ∧ (∀ u, h u ∈ supportedIn I F n 2 μ K 𝕜) ∧
      (∀ u, P u ∈ compactCoclosed I F μ O 𝕜 (n + 1) ⊓ supportedIn I F (n + 1) 2 μ K' 𝕜) ∧
      (∀ u, ∀ φ ∈ compactCoclosed I F μ O 𝕜 (n + 1) ⊓ supportedIn I F (n + 1) 2 μ K' 𝕜,
        inner 𝕜 φ (u - P u) = 0) ∧
      (∀ u u' : LpForm I F (n + 1) 2 μ, (∀ᵐ x ∂μ, x ∈ K' → u x = u' x) →
        h u = h u' ∧ P u = P u') ∧
      (∀ u ∈ locExact I F μ 𝕜 hO (n + 1), ∀ u' : LpForm I F (n + 1) 2 μ,
        (∀ᵐ x ∂μ, x ∈ K' → u' x = u x) → P u' = 0) ∧
      ∀ u : LpForm I F (n + 1) 2 μ,
        MHasWeakExtDeriv I (interior K) (h u) fun x => u x - P u x := by
  obtain ⟨K', C, hK', hKK', hK'O, hC⟩ :=
    exists_codiff_primitive_bound (F := F) (𝕜 := 𝕜) hμ hO hK hKO n
  obtain ⟨h, P, h1, h2, h3, h4, h5⟩ := exists_adjoint_primitive (D := codiff I F n μ univ 𝕜)
    (isClosed_codiff hμ) (isClosed_supportedIn hK'.measurableSet)
    (isClosed_compactCoexact_inf hμ hO hK hKO n) hC
  have h6 : supportedIn I F (n + 1) 2 μ K' 𝕜 ⊓ (codiff I F n μ univ 𝕜).ker =
      compactCoclosed I F μ O 𝕜 (n + 1) ⊓ supportedIn I F (n + 1) 2 μ K' 𝕜 :=
    le_antisymm (fun φ hφ => ⟨mem_compactCoclosed_succ_iff.2
      ⟨supportedIn_le_compactlySupportedIn hK' hK'O hφ.1,
        LinearPMap.mem_ker_iff_mem_graph.1 hφ.2⟩, hφ.1⟩) fun φ hφ =>
          ⟨hφ.2, LinearPMap.mem_ker_iff_mem_graph.2 (mem_compactCoclosed_succ_iff.1 hφ.1).2⟩
  rw [h6] at h2 h3
  refine ⟨K', h, P, hK', hKK', hK'O, fun u => (h1 u).2, h2, h3, fun u u' huu' => ?_,
    fun u hu u' huu' => ?_, fun u => ?_⟩
  · have h7 := h5 (u - u') fun φ hφ => ?_
    · rw [map_sub, map_sub, sub_eq_zero, sub_eq_zero] at h7
      exact h7
    · have h8 : ∀ᵐ x ∂μ, x ∈ K' → (u - u') x = (0 : LpForm I F (n + 1) 2 μ) x := by
        filter_upwards [huu', coeFn_sub u u', coeFn_zero (I := I) (F := F) (n := n + 1) (p := 2)
          (μ := μ)] with x h8 h9 h10 hx
        rw [h9, h10, h8 hx, sub_self]
      rw [inner_eq_of_mem_supportedIn hφ h8, inner_zero_right]
  · have h7 : inner 𝕜 (P u') u' = 0 := by
      rw [← inner_conj_symm, inner_def, integral_formInner_congr_left (h2 u').2 huu',
        (mem_locExact_iff hμ hO hu.1).1 hu _ (h2 u').1, map_zero]
    have h8 := h3 u' _ (h2 u')
    rw [inner_sub_right, h7, zero_sub, neg_eq_zero] at h8
    exact inner_self_eq_zero (𝕜 := 𝕜).1 h8
  · refine (mhasWeakExtDeriv_interior (𝕜 := 𝕜) (u := u - P u) hμ hK hKO fun ψ hψ ζ hζ hg =>
      h4 ψ (supportedIn_mono hKK' hψ) ζ hζ hg u).congr_ae hμ (subset_univ _)
        (.of_forall fun _ _ => rfl) ((coeFn_sub u (P u)).mono fun x hx _ => hx)

/-! ### Finitely many conditions -/

/-- The part of a closed form that is seen by the coclosed forms with support in `L` is determined
by a bounded operator of finite rank. -/
private theorem exists_finiteRank (hμ : IsLocallyHaarOn I univ μ) (hO : IsOpen O) (hK : IsCompact K)
    (hKO : K ⊆ O) (n : ℕ) :
    ∃ (K' : Set M) (P : LpForm I F n 2 μ →L[𝕜] LpForm I F n 2 μ),
      IsCompact K' ∧ K ⊆ K' ∧ K' ⊆ O ∧ FiniteDimensional 𝕜 P.range ∧
      (∀ u, P u ∈ compactCoclosed I F μ O 𝕜 n ⊓ supportedIn I F n 2 μ K 𝕜) ∧
      (∀ u u' : LpForm I F n 2 μ, (∀ᵐ x ∂μ, x ∈ K → u x = u' x) → P u = P u') ∧
      ∀ (u : LpForm I F n 2 μ) (U : Set M), K' ⊆ U → MHasWeakExtDeriv I U u (fun _ => 0) →
        ∀ φ ∈ compactCoclosed I F μ O 𝕜 n ⊓ supportedIn I F n 2 μ K 𝕜, inner 𝕜 φ (u - P u) = 0 := by
  obtain ⟨K', C, hK', hKK', hK'O, hC⟩ :=
    exists_codiff_primitive_bound (F := F) (𝕜 := 𝕜) hμ hO hK hKO n
  have h1 := finiteDimensional_compactCoclosed_quotient (F := F) (𝕜 := 𝕜) hμ hO hK hKO n
  have h2 := isClosed_compactCoexact_inf (F := F) (𝕜 := 𝕜) hμ hO hK hKO n
  set Z := compactCoclosed I F μ O 𝕜 n ⊓ supportedIn I F n 2 μ K 𝕜 with hZ
  set S := compactCoexact I F n μ O 𝕜 ⊓ supportedIn I F n 2 μ K 𝕜 with hS
  have hSZ : S ≤ Z := inf_le_inf_right _ (compactCoexact_le hμ n)
  have : CompleteSpace S := h2.completeSpace_coe
  let W : Submodule 𝕜 (LpForm I F n 2 μ) := Z ⊓ Sᗮ
  have hW : FiniteDimensional 𝕜 W := by
    refine FiniteDimensional.of_injective (((compactCoexact I F n μ O 𝕜).comap Z.subtype).mkQ ∘ₗ
      Submodule.inclusion (inf_le_left : W ≤ Z)) (LinearMap.ker_eq_bot.1 ?_)
    refine (Submodule.eq_bot_iff _).2 fun w hw => ?_
    have h3 : (w : LpForm I F n 2 μ) ∈ compactCoexact I F n μ O 𝕜 := by
      have h4 := LinearMap.mem_ker.1 hw
      rw [LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h4
      exact h4
    have h4 : (w : LpForm I F n 2 μ) ∈ S := ⟨h3, w.2.1.2⟩
    exact Subtype.ext (inner_self_eq_zero (𝕜 := 𝕜).1 (w.2.2 _ h4))
  refine ⟨K', W.starProjection, hK', hKK', hK'O, ?_, fun u =>
    (Submodule.starProjection_apply_mem W u).1, fun u u' h => ?_, fun u U hU hu φ hφ => ?_⟩
  · rw [Submodule.range_starProjection]
    exact hW
  · rw [← sub_eq_zero, ← map_sub, Submodule.starProjection_apply_eq_zero_iff]
    intro φ hφ
    rw [inner_sub_right, inner_eq_of_mem_supportedIn hφ.1.2 h, sub_self]
  · have h3 : S.starProjection φ ∈ S := Submodule.starProjection_apply_mem S φ
    have h4 : φ - S.starProjection φ ∈ W :=
      ⟨Z.sub_mem hφ (hSZ h3), Submodule.sub_starProjection_mem_orthogonal φ⟩
    have h5 : inner 𝕜 (φ - S.starProjection φ) (u - W.starProjection u) = 0 :=
      Submodule.sub_starProjection_mem_orthogonal u _ h4
    have h6 : inner 𝕜 (S.starProjection φ) (W.starProjection u) = 0 :=
      (Submodule.starProjection_apply_mem W u).2 _ h3
    have h7 : inner 𝕜 (S.starProjection φ) u = 0 := by
      obtain ⟨ψ, hψ, hg, -⟩ := hC _ h3
      have h8 := hu.integral_formInner_codiff hμ (u.memLpForm.locMemLpFormOn U) .zero
        (supportedIn_le_compactlySupportedIn hK' hU hψ) hg
      simp_rw [formInner_zero_left, integral_zero] at h8
      rw [← inner_conj_symm, inner_def, h8, map_zero]
    rw [inner_sub_left, inner_sub_right (S.starProjection φ), h6, h7, sub_zero, sub_zero] at h5
    exact h5

/-- **Closed forms, up to finitely many conditions, have bounded primitives.** Let `K` be a compact
subset of the open set `O`. There are a compact subset `K'` of `O`, a bounded operator `h` from
forms of degree `n + 1` to forms of degree `n` and a bounded operator `P` **of finite rank** such
that `d (h u) = u - P u` on the interior of `K`, for all forms `u` in `L²` that are closed on a
neighbourhood of `K'`. The values of `P` are coclosed forms with compact support in `O`. -/
theorem exists_clm_primitive_of_closed (hμ : IsLocallyHaarOn I univ μ) (hO : IsOpen O)
    (hK : IsCompact K) (hKO : K ⊆ O) (n : ℕ) :
    ∃ (K' : Set M) (h : LpForm I F (n + 1) 2 μ →L[𝕜] LpForm I F n 2 μ)
      (P : LpForm I F (n + 1) 2 μ →L[𝕜] LpForm I F (n + 1) 2 μ),
      IsCompact K' ∧ K ⊆ K' ∧ K' ⊆ O ∧ FiniteDimensional 𝕜 P.range ∧
      (∀ u, h u ∈ supportedIn I F n 2 μ K 𝕜) ∧ (∀ u, P u ∈ compactCoclosed I F μ O 𝕜 (n + 1)) ∧
      (∀ u u' : LpForm I F (n + 1) 2 μ, (∀ᵐ x ∂μ, x ∈ K' → u x = u' x) →
        h u = h u' ∧ P u = P u') ∧
      ∀ (u : LpForm I F (n + 1) 2 μ) (U : Set M), K' ⊆ U → MHasWeakExtDeriv I U u (fun _ => 0) →
        MHasWeakExtDeriv I (interior K) (h u) fun x => u x - P u x := by
  obtain ⟨L, h, P₁, hL, hKL, hLO, h1, h2, h3, h4, -, h5⟩ :=
    exists_clm_primitive (F := F) (𝕜 := 𝕜) hμ hO hK hKO n
  obtain ⟨K', P, hK', hLK', hK'O, h6, h7, h8, h9⟩ :=
    exists_finiteRank (F := F) (𝕜 := 𝕜) hμ hO hL hLO (n + 1)
  refine ⟨K', h, P, hK', hKL.trans hLK', hK'O, h6, h1, fun u => (h7 u).1, fun u u' huu' => ?_,
    fun u U hU hu => ?_⟩
  · have h10 := huu'.mono fun x hx hxL => hx (hLK' hxL)
    exact ⟨(h4 u u' h10).1, h8 u u' h10⟩
  · have h10 : P₁ u - P u = 0 := by
      have h11 := Submodule.sub_mem _ (h2 u) (h7 u)
      refine inner_self_eq_zero (𝕜 := 𝕜).1 ?_
      have h12 := h3 u _ h11
      have h13 := h9 u U hU hu _ h11
      rw [← sub_eq_zero.2 (h13.trans h12.symm), ← inner_sub_right]
      exact congrArg _ (by abel)
    rw [← sub_eq_zero.1 h10]
    exact h5 u

/-- **Closed functions are determined by finitely many values.** In degree 0 a closed form is
locally constant, and on a compact set it is given by a bounded operator of finite rank, which
depends only on the values on `K`. -/
theorem exists_finiteRank_eq_of_closed (hμ : IsLocallyHaarOn I univ μ) (hO : IsOpen O)
    (hK : IsCompact K) (hKO : K ⊆ O) :
    ∃ (K' : Set M) (P : LpForm I F 0 2 μ →L[𝕜] LpForm I F 0 2 μ),
      IsCompact K' ∧ K ⊆ K' ∧ K' ⊆ O ∧ FiniteDimensional 𝕜 P.range ∧
      (∀ u, P u ∈ supportedIn I F 0 2 μ K 𝕜) ∧
      (∀ u u' : LpForm I F 0 2 μ, (∀ᵐ x ∂μ, x ∈ K → u x = u' x) → P u = P u') ∧
      ∀ (u : LpForm I F 0 2 μ) (U : Set M), K' ⊆ U → MHasWeakExtDeriv I U u (fun _ => 0) →
        ∀ᵐ x ∂μ, x ∈ K → u x = P u x := by
  obtain ⟨K', P, hK', hKK', hK'O, h1, h2, h2', h3⟩ :=
    exists_finiteRank (F := F) (𝕜 := 𝕜) hμ hO hK hKO 0
  refine ⟨K', P, hK', hKK', hK'O, h1, fun u => (h2 u).2, h2', fun u U hU hu => ?_⟩
  have h4 := exists_mem_supportedIn_eq 𝕜 ((u - P u).memLpForm.locMemLpFormOn O) hK hKO
  obtain ⟨φ, hφ, h5⟩ := h4
  have h6 := h3 u U hU hu φ ⟨supportedIn_le_compactlySupportedIn hK hKO hφ, hφ⟩
  rw [inner_eq_of_mem_supportedIn hφ (h5.mono fun x hx hxK => (hx hxK).symm),
    inner_self_eq_zero] at h6
  filter_upwards [h5, coeFn_sub u (P u), coeFn_zero (I := I) (F := F) (n := 0) (p := 2)
    (μ := μ)] with x h7 h8 h9 hx
  rw [← sub_eq_zero, ← h8, ← h7 hx, h6, h9]

/-- **Exact forms have primitives with bounds.** Let `K` be a compact subset of the open set `O`.
There are a compact subset `K'` of `O` and a constant `C` such that every form `u` of positive
degree that is exact on `O` (all forms locally in `L²`) has a primitive `v` on the interior of `K`
with `‖v‖ ≤ C ‖u‖`, where the second norm is that of `L²(K')`. -/
theorem exists_primitive_norm_le (hμ : IsLocallyHaarOn I univ μ) (hO : IsOpen O) (hK : IsCompact K)
    (hKO : K ⊆ O) (n : ℕ) : ∃ (K' : Set M) (C : ℝ), IsCompact K' ∧ K ⊆ K' ∧ K' ⊆ O ∧
      ∀ u ∈ locExact I F μ 𝕜 hO (n + 1), ∃ v ∈ supportedIn I F n 2 μ K 𝕜,
        MHasWeakExtDeriv I (interior K) v u ∧
          ‖v‖ ≤ C * (eLpNorm (fun x => formNorm (u x)) 2 (μ.restrict K')).toReal := by
  obtain ⟨K', h, P, hK', hKK', hK'O, h1, -, -, -, h4, h5⟩ :=
    exists_clm_primitive (F := F) (𝕜 := 𝕜) hμ hO hK hKO n
  refine ⟨K', ‖h‖, hK', hKK', hK'O, fun u hu => ?_⟩
  obtain ⟨φ, hφ, h6⟩ := exists_mem_supportedIn_eq 𝕜 (mem_locExact_succ_iff.1 hu).1 hK' hK'O
  have h8 := h4 u hu φ h6
  refine ⟨h φ, h1 φ, ?_, (h.le_opNorm φ).trans_eq (congrArg _ ?_)⟩
  · refine (h5 φ).congr_ae hμ (subset_univ _) (.of_forall fun _ _ => rfl) ?_
    rw [h8]
    filter_upwards [h6, coeFn_zero (I := I) (F := F) (n := n + 1) (p := 2)
      (μ := μ)] with x h9 h10 hx
    rw [h10, sub_zero, h9 (hKK' (interior_subset hx))]
  · rw [norm_def, ← eLpNorm_indicator_eq_eLpNorm_restrict hK'.measurableSet.nullMeasurableSet]
    refine congrArg _ (eLpNorm_congr_ae ?_)
    filter_upwards [h6, mem_supportedIn_iff.1 hφ] with x h9 h10
    by_cases hx : x ∈ K'
    · rw [indicator_of_mem hx, h9 hx]
    · rw [indicator_of_notMem hx, h10 hx, formNorm_zero]

/-! ### Closed forms on two open sets -/

/-- For all degrees together: the coexact forms with support in `K` have primitives with support in
one compact subset of `O`. -/
private theorem exists_common_support (hμ : IsLocallyHaarOn I univ μ) (hO : IsOpen O)
    (hK : IsCompact K) (hKO : K ⊆ O) : ∃ K' : Set M, IsCompact K' ∧ K ⊆ K' ∧ K' ⊆ O ∧
      ∀ n, ∀ φ ∈ compactCoexact I F n μ O 𝕜 ⊓ supportedIn I F n 2 μ K 𝕜,
        ∃ ψ ∈ supportedIn I F (n + 1) 2 μ K' 𝕜, (ψ, φ) ∈ (codiff I F n μ univ 𝕜).graph := by
  choose L C hL hKL hLO h using fun n =>
    exists_codiff_primitive_bound (F := F) (𝕜 := 𝕜) hμ hO hK hKO n
  refine ⟨⋃ n ∈ Finset.range (finrank ℝ E + 1), L n,
    (Finset.range _).isCompact_biUnion fun n _ => hL n,
    (hKL 0).trans (subset_biUnion_of_mem (u := L)
      (Finset.mem_coe.2 (Finset.mem_range.2 (by simp)))),
    iUnion₂_subset fun n _ => hLO n, fun n φ hφ => ?_⟩
  by_cases hn : n < finrank ℝ E + 1
  · obtain ⟨ψ, hψ, hg, -⟩ := h n φ hφ
    exact ⟨ψ, supportedIn_mono (subset_biUnion_of_mem (u := L)
      (Finset.mem_coe.2 (Finset.mem_range.2 hn))) hψ, hg⟩
  · refine ⟨0, Submodule.zero_mem _, ?_⟩
    rw [eq_zero_of_finrank_lt (by omega) φ]
    exact Submodule.zero_mem _

/-- A linear functional on `A` that vanishes on `A ⊓ B` extends to a functional that vanishes on
`B`. -/
private theorem exists_extend_of_inf {X : Type*} [AddCommGroup X] [Module 𝕜 X]
    {A B : Submodule 𝕜 X} (f : A →ₗ[𝕜] 𝕜) (hf : ∀ x : A, (x : X) ∈ B → f x = 0) :
    ∃ g : X →ₗ[𝕜] 𝕜, (∀ x : A, g x = f x) ∧ ∀ x ∈ B, g x = 0 := by
  let q : A →ₗ[𝕜] X ⧸ B := B.mkQ ∘ₗ A.subtype
  have h1 : LinearMap.ker q ≤ LinearMap.ker f := fun x hx => by
    refine hf x ?_
    have h2 := LinearMap.mem_ker.1 hx
    rwa [LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h2
  let f' : LinearMap.range q →ₗ[𝕜] 𝕜 :=
    (Submodule.liftQ _ f h1) ∘ₗ q.quotKerEquivRange.symm.toLinearMap
  obtain ⟨g, hg⟩ := f'.exists_extend
  refine ⟨g ∘ₗ B.mkQ, fun x => ?_, fun x hx => ?_⟩
  · have h2 := LinearMap.congr_fun hg ⟨q x, x, rfl⟩
    refine h2.trans ?_
    change Submodule.liftQ _ f h1 (q.quotKerEquivRange.symm ⟨q x, x, rfl⟩) = f x
    rw [show (⟨q x, x, rfl⟩ : LinearMap.range q) = q.quotKerEquivRange (Submodule.Quotient.mk x)
      from rfl, LinearEquiv.symm_apply_apply, Submodule.liftQ_apply]
  · rw [LinearMap.comp_apply, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero B).2 hx, map_zero]

/-- **The restriction of closed forms to a compact subset.** Let `K` be a compact subset of the open
set `O`. There is a compact subset `K'` of `O` such that every closed form on a neighbourhood `U` of
`K'` agrees on every open subset of `K` with a closed form on `O`, up to an exact form. So the
closed forms on `U` and on `O` have the same image in the cohomology of an open subset of `K`. -/
theorem exists_locClosed_sub_mem_locExact (hμ : IsLocallyHaarOn I univ μ) (hO : IsOpen O)
    (hK : IsCompact K) (hKO : K ⊆ O) : ∃ K' : Set M, IsCompact K' ∧ K ⊆ K' ∧ K' ⊆ O ∧
      ∀ {U V : Set M} (hU : IsOpen U) (hV : IsOpen V), K' ⊆ U → V ⊆ K → ∀ n,
        ∀ w ∈ locClosed I F n μ 𝕜 hU, ∃ w' ∈ locClosed I F n μ 𝕜 hO,
          w - w' ∈ locExact I F μ 𝕜 hV n := by
  obtain ⟨K', hK', hKK', hK'O, h⟩ := exists_common_support (F := F) (𝕜 := 𝕜) hμ hO hK hKO
  refine ⟨K', hK', hKK', hK'O, fun {U V} hU hV hKU hVK n w hw => ?_⟩
  have hwV : LocMemLpFormOn I w 2 μ V := hw.1.mono (hVK.trans (hKK'.trans hKU))
  -- the pairing with `w` on the coclosed forms with compact support in `V`
  let A := compactCoclosed I F μ V 𝕜 n
  let f : A →ₗ[𝕜] 𝕜 := (pairing 𝕜 hwV).comp (Submodule.inclusion (compactCoclosed_le n))
  obtain ⟨g, hg, hg0⟩ := exists_extend_of_inf (B := compactCoexact I F n μ O 𝕜) f fun φ hφ => by
    have h1 : (φ : LpForm I F n 2 μ) ∈ supportedIn I F n 2 μ K 𝕜 := by
      obtain ⟨L, -, hLV, h2⟩ := compactCoclosed_le n φ.2
      exact supportedIn_mono (hLV.trans hVK) h2
    obtain ⟨ψ, hψ, h2⟩ := h n φ ⟨hφ, h1⟩
    refine (hw.2.integral_formInner_codiff hμ hw.1 .zero
      (supportedIn_le_compactlySupportedIn hK' hKU hψ) h2).trans ?_
    simp
  obtain ⟨w', h1, h2, h3⟩ := exists_closed_eq (F := F) (n := n) hμ hO
    (g ∘ₗ (compactCoclosed I F μ O 𝕜 n).subtype) fun φ hφ => hg0 φ hφ
  refine ⟨w', ⟨h1, h2⟩, ?_⟩
  have h4 : LocMemLpFormOn I w' 2 μ V := h1.mono (hVK.trans hKO)
  refine (mem_locExact_iff hμ hV (hwV.sub h4)).2 fun φ hφ => ?_
  have h5 := (h3 ⟨φ, compactCoclosed_mono (hVK.trans hKO) n hφ⟩).trans (hg ⟨φ, hφ⟩)
  have h6 : ∫ x, formInner 𝕜 (w x) (φ x) ∂μ = f ⟨φ, hφ⟩ := rfl
  have hφ' := compactCoclosed_le n hφ
  change ∫ x, formInner 𝕜 (w x - w' x) (φ x) ∂μ = 0
  simp_rw [formInner_sub_left]
  rw [integral_sub (integrable_formInner_of_mem hwV hφ') (integrable_formInner_of_mem h4 hφ'),
    h6, ← h5, sub_self]

/-! ### The weak derivative on elements of `L²` -/

section graph

variable {U V : Set M}

variable (F n 𝕜) in
/-- The pairs `(u, v)` of forms in `L²` with `du = v` on `U`. -/
private def derivGraph (hμ : IsLocallyHaarOn I univ μ) (hU : IsOpen U) :
    Submodule 𝕜 (LpForm I F n 2 μ × LpForm I F (n + 1) 2 μ) where
  carrier := {z | MHasWeakExtDeriv I U z.1 z.2}
  add_mem' {a b} ha hb := (MHasWeakExtDeriv.add ha hb).congr_ae hμ (subset_univ _)
    ((coeFn_add a.1 b.1).mono fun _ h _ => h.symm) ((coeFn_add a.2 b.2).mono fun _ h _ => h.symm)
  zero_mem' := (MHasWeakExtDeriv.zero hU).congr_ae hμ (subset_univ _)
    (coeFn_zero.mono fun _ h _ => h.symm) (coeFn_zero.mono fun _ h _ => h.symm)
  smul_mem' c a ha := (MHasWeakExtDeriv.const_smul c ha).congr_ae hμ (subset_univ _)
    ((coeFn_smul c a.1).mono fun _ h _ => h.symm) ((coeFn_smul c a.2).mono fun _ h _ => h.symm)

variable (F n 𝕜) in
/-- The forms in `L²` that are exact on `U`. -/
private def exactOn (hμ : IsLocallyHaarOn I univ μ) (hU : IsOpen U) :
    Submodule 𝕜 (LpForm I F n 2 μ) where
  carrier := {x | (x : ∀ y : M, TangentSpace I y [⋀^Fin n]→L[ℝ] F) ∈ locExact I F μ 𝕜 hU n}
  add_mem' {a b} ha hb := mem_locExact_congr_ae hμ (subset_univ _) (add_mem ha hb)
    ((coeFn_add a b).mono fun _ h _ => h.symm)
  zero_mem' := mem_locExact_of_ae_eq_zero hμ (subset_univ _) (coeFn_zero.mono fun _ h _ => h)
  smul_mem' c a ha := mem_locExact_congr_ae hμ (subset_univ _) (Submodule.smul_mem _ c ha)
    ((coeFn_smul c a).mono fun _ h _ => h.symm)

omit [CompleteSpace F] [T2Space M] [FiniteDimensional 𝕜 F] in
private theorem sub_mem_derivGraph_iff (hμ : IsLocallyHaarOn I univ μ) (hU : IsOpen U)
    {a : LpForm I F n 2 μ} {b c : LpForm I F (n + 1) 2 μ} : (a, b - c) ∈ derivGraph F n 𝕜 hμ hU ↔
      MHasWeakExtDeriv I U a fun x => b x - c x :=
  ⟨fun h => MHasWeakExtDeriv.congr_ae h hμ (subset_univ _) (.of_forall fun _ _ => rfl)
    ((coeFn_sub b c).mono fun _ h _ => h),
    fun h => h.congr_ae hμ (subset_univ _) (.of_forall fun _ _ => rfl)
      ((coeFn_sub b c).mono fun _ h _ => h.symm)⟩

omit [CompleteSpace F] [T2Space M] [FiniteDimensional 𝕜 F] in
private theorem zero_mem_derivGraph_iff (hμ : IsLocallyHaarOn I univ μ) (hU : IsOpen U)
    {a : LpForm I F n 2 μ} : (a, (0 : LpForm I F (n + 1) 2 μ)) ∈ derivGraph F n 𝕜 hμ hU ↔
      MHasWeakExtDeriv I U a fun _ => 0 :=
  ⟨fun h => MHasWeakExtDeriv.congr_ae h hμ (subset_univ _) (.of_forall fun _ _ => rfl)
    (coeFn_zero.mono fun _ h _ => h),
    fun h => h.congr_ae hμ (subset_univ _) (.of_forall fun _ _ => rfl)
      (coeFn_zero.mono fun _ h _ => h.symm)⟩

omit [T2Space M] [FiniteDimensional 𝕜 F] in
private theorem derivGraph_dd (hμ : IsLocallyHaarOn I univ μ) (hU : IsOpen U)
    {a : LpForm I F n 2 μ} {b : LpForm I F (n + 1) 2 μ} (h : (a, b) ∈ derivGraph F n 𝕜 hμ hU) :
    (b, (0 : LpForm I F (n + 2) 2 μ)) ∈ derivGraph F (n + 1) 𝕜 hμ hU :=
  (zero_mem_derivGraph_iff hμ hU).2 (MHasWeakExtDeriv.weak_dd h)

omit [CompleteSpace F] [T2Space M] [FiniteDimensional 𝕜 F] in
private theorem derivGraph_mono (hμ : IsLocallyHaarOn I univ μ) (hU : IsOpen U) (hV : IsOpen V)
    (hVU : V ⊆ U) : derivGraph F n 𝕜 hμ hU ≤ derivGraph F n 𝕜 hμ hV :=
  fun _ h => MHasWeakExtDeriv.mono h hVU hV

omit [CompleteSpace F] [FiniteDimensional 𝕜 F] in
private theorem mem_exactOn_of_mem_derivGraph (hμ : IsLocallyHaarOn I univ μ) (hU : IsOpen U)
    {a : LpForm I F n 2 μ} {b : LpForm I F (n + 1) 2 μ} (h : (a, b) ∈ derivGraph F n 𝕜 hμ hU) :
    b ∈ exactOn F (n + 1) 𝕜 hμ hU :=
  ⟨b.memLpForm.locMemLpFormOn U, a, a.memLpForm.locMemLpFormOn U, h⟩

omit [FiniteDimensional 𝕜 F] in
private theorem derivGraph_of_mem_exactOn (hμ : IsLocallyHaarOn I univ μ) (hU : IsOpen U)
    {a : LpForm I F n 2 μ} (h : a ∈ exactOn F n 𝕜 hμ hU) :
    (a, (0 : LpForm I F (n + 1) 2 μ)) ∈ derivGraph F n 𝕜 hμ hU := by
  refine (zero_mem_derivGraph_iff hμ hU).2 ?_
  cases n with
  | zero =>
    exact (MHasWeakExtDeriv.zero hU).congr_ae hμ (subset_univ _)
      (Eventually.mono h fun _ hx hxU => (hx hxU).symm) (.of_forall fun _ _ => rfl)
  | succ n =>
    obtain ⟨-, v, -, hv⟩ := h
    exact hv.weak_dd

omit [CompleteSpace F] [FiniteDimensional 𝕜 F] in
private theorem sub_mem_exactOn_iff (hμ : IsLocallyHaarOn I univ μ) (hU : IsOpen U)
    {a b : LpForm I F n 2 μ} : a - b ∈ exactOn F n 𝕜 hμ hU ↔
      (fun x => a x - b x) ∈ locExact I F μ 𝕜 hU n :=
  ⟨fun h => mem_locExact_congr_ae hμ (subset_univ _) h ((coeFn_sub a b).mono fun _ h _ => h),
    fun h => mem_locExact_congr_ae hμ (subset_univ _) h
      ((coeFn_sub a b).mono fun _ h _ => h.symm)⟩

end graph

/-! ### The two steps of the contraction -/

section steps

variable {B : Set M}

/-- First step: `u - R u = d (h u) + h (d u)` with a form `R u` that is closed on `int K`, and
`R (d u) = 0`. The operators depend only on the values on `B`. -/
private theorem exists_first_step (hμ : IsLocallyHaarOn I univ μ) (hB : IsOpen B) (hK : IsCompact K)
    (hKB : K ⊆ B) :
    ∃ (h : ∀ n, LpForm I F (n + 1) 2 μ →L[𝕜] LpForm I F n 2 μ)
      (R : ∀ n, LpForm I F n 2 μ × LpForm I F (n + 1) 2 μ →L[𝕜] LpForm I F n 2 μ),
      (∀ n u v, (u, v) ∈ derivGraph F n 𝕜 hμ hB →
        (R n (u, v), 0) ∈ derivGraph F n 𝕜 hμ (isOpen_interior (s := K))) ∧
      (∀ n u v, (u, v) ∈ derivGraph F n 𝕜 hμ hB → R (n + 1) (v, 0) = 0) ∧
      (∀ u v, R 0 (u, v) = u - h 0 v) ∧
      (∀ n u v, (h n u, u - R (n + 1) (u, v) - h (n + 1) v) ∈
        derivGraph F n 𝕜 hμ (isOpen_interior (s := K))) ∧
      (∀ n u u', (∀ᵐ x ∂μ, x ∈ B → u x = u' x) → h n u = h n u') ∧
      ∀ n u u' v v', (∀ᵐ x ∂μ, x ∈ B → u x = u' x) → (∀ᵐ x ∂μ, x ∈ B → v x = v' x) →
        ∀ᵐ x ∂μ, x ∈ B → R n (u, v) x = R n (u', v') x := by
  choose K' h P hK' hKK' hK'B h1 h2 h3 h4 h5 h6 using fun n =>
    exists_clm_primitive (F := F) (𝕜 := 𝕜) hμ hB hK hKB n
  have hP (n : ℕ) (u : LpForm I F n 2 μ) (v : LpForm I F (n + 1) 2 μ)
      (huv : (u, v) ∈ derivGraph F n 𝕜 hμ hB) : P n v = 0 :=
    h5 n v (mem_exactOn_of_mem_derivGraph hμ hB huv) v (.of_forall fun _ _ => rfl)
  have h6' (n : ℕ) (u : LpForm I F (n + 1) 2 μ) : (h n u, u - P n u) ∈
      derivGraph F n 𝕜 hμ (isOpen_interior (s := K)) := (sub_mem_derivGraph_iff hμ _).2 (h6 n u)
  obtain ⟨R, hR0, hRs⟩ : ∃ R : ∀ n, LpForm I F n 2 μ × LpForm I F (n + 1) 2 μ →L[𝕜]
      LpForm I F n 2 μ, (∀ u v, R 0 (u, v) = u - h 0 v) ∧
        ∀ n u v, R (n + 1) (u, v) = P n u - h (n + 1) v :=
    ⟨fun
      | 0 => ContinuousLinearMap.fst 𝕜 _ _ - h 0 ∘L ContinuousLinearMap.snd 𝕜 _ _
      | n + 1 => P n ∘L ContinuousLinearMap.fst 𝕜 _ _ -
          h (n + 1) ∘L ContinuousLinearMap.snd 𝕜 _ _, fun _ _ => rfl, fun _ _ _ => rfl⟩
  have hKB' : interior K ⊆ B := interior_subset.trans hKB
  have hloc (n : ℕ) (u u' : LpForm I F (n + 1) 2 μ) (hu : ∀ᵐ x ∂μ, x ∈ B → u x = u' x) :
      h n u = h n u' ∧ P n u = P n u' := h4 n u u' (hu.mono fun _ hx hx' => hx (hK'B n hx'))
  refine ⟨h, R, ?_, fun n u v huv => ?_, hR0, fun n u v => ?_, fun n u u' hu => (hloc n u u' hu).1,
    ?_⟩
  · rintro (_ | n) u v huv
    · have h7 := h6' 0 v
      rw [hP 0 u v huv, sub_zero] at h7
      have h8 := sub_mem (derivGraph_mono hμ hB isOpen_interior hKB' huv) h7
      rwa [Prod.mk_sub_mk, sub_self, ← hR0] at h8
    · have h7 := h6' (n + 1) v
      rw [hP (n + 1) u v huv, sub_zero] at h7
      have h8 := sub_mem (sub_mem (derivGraph_mono hμ hB isOpen_interior hKB' huv) h7)
        (derivGraph_dd hμ _ (h6' n u))
      rw [Prod.mk_sub_mk, Prod.mk_sub_mk, sub_self, sub_zero] at h8
      rwa [hRs, show P n u - h (n + 1) v = u - h (n + 1) v - (u - P n u) by abel]
  · rw [hRs, hP n u v huv, map_zero, sub_zero]
  · have h7 := h6' n u
    rwa [hRs, show u - (P n u - h (n + 1) v) - h (n + 1) v = u - P n u by abel]
  · rintro (_ | n) u u' v v' hu hv
    · rw [hR0, hR0, (hloc 0 v v' hv).1]
      filter_upwards [hu, coeFn_sub u (h 0 v'), coeFn_sub u' (h 0 v')] with x h7 h8 h9 hx
      rw [h8, h9, h7 hx]
    · rw [hRs, hRs, (hloc n u u' hu).2, (hloc (n + 1) v v' hv).1]
      exact .of_forall fun _ _ => rfl

/-- Second step: up to an operator of finite rank, the forms that are closed on the open set `U`
are exact on the interior of the compact subset `K` of `U`, with bounded primitives. The operators
depend only on the values on `U`. -/
private theorem exists_second_step (hμ : IsLocallyHaarOn I univ μ) {U : Set M} (hU : IsOpen U)
    (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ (h : ∀ n, LpForm I F (n + 1) 2 μ →L[𝕜] LpForm I F n 2 μ)
      (Q : ∀ n, LpForm I F n 2 μ →L[𝕜] LpForm I F n 2 μ), (∀ n, FiniteDimensional 𝕜 (Q n).range) ∧
      (∀ x, (x, 0) ∈ derivGraph F 0 𝕜 hμ hU → ∀ᵐ y ∂μ, y ∈ K → x y = Q 0 x y) ∧
      (∀ n x, (x, 0) ∈ derivGraph F (n + 1) 𝕜 hμ hU →
        (h n x, x - Q (n + 1) x) ∈ derivGraph F n 𝕜 hμ (isOpen_interior (s := K))) ∧
      (∀ n x x', (∀ᵐ y ∂μ, y ∈ U → x y = x' y) → h n x = h n x') ∧
      ∀ n x x', (∀ᵐ y ∂μ, y ∈ U → x y = x' y) → Q n x = Q n x' := by
  obtain ⟨L₀, P₀, -, -, hL₀, h1, -, h1', h2⟩ :=
    exists_finiteRank_eq_of_closed (F := F) (𝕜 := 𝕜) hμ hU hK hKU
  choose L h P hL hKL hLU h3 h4 h5 h6 h7 using fun n =>
    exists_clm_primitive_of_closed (F := F) (𝕜 := 𝕜) hμ hU hK hKU n
  have hloc (n : ℕ) (u u' : LpForm I F (n + 1) 2 μ) (hu : ∀ᵐ x ∂μ, x ∈ U → u x = u' x) :
      h n u = h n u' ∧ P n u = P n u' := h6 n u u' (hu.mono fun _ hx hx' => hx (hLU n hx'))
  refine ⟨h, fun | 0 => P₀ | n + 1 => P n, ?_, fun x hx => ?_, fun n x hx => ?_,
    fun n x x' hx => (hloc n x x' hx).1, ?_⟩
  · rintro (_ | n)
    exacts [h1, h3 n]
  · exact h2 x U hL₀ ((zero_mem_derivGraph_iff hμ hU).1 hx)
  · exact (sub_mem_derivGraph_iff hμ _).2 (h7 n x U (hLU n) ((zero_mem_derivGraph_iff hμ hU).1 hx))
  · rintro (_ | n) x x' hx
    · exact h1' x x' (hx.mono fun _ hy hy' => hy (hKU hy'))
    · exact (hloc n x x' hx).2

/-- Third step: the exact forms on `V` have bounded primitives on `A`. -/
private theorem exists_third_step (hμ : IsLocallyHaarOn I univ μ) {A V : Set M} (hA : IsOpen A)
    (hV : IsOpen V) (hAc : IsCompact (closure A)) (hAV : closure A ⊆ V) :
    ∃ h : ∀ n, LpForm I F (n + 1) 2 μ →L[𝕜] LpForm I F n 2 μ,
      ∀ n, ∀ x ∈ exactOn F (n + 1) 𝕜 hμ hV, (h n x, x) ∈ derivGraph F n 𝕜 hμ hA := by
  choose K h P hK _ _ _ _ _ _ h1 h2 using fun n =>
    exists_clm_primitive (F := F) (𝕜 := 𝕜) hμ hV hAc hAV n
  refine ⟨h, fun n x hx => ?_⟩
  have h3 := (sub_mem_derivGraph_iff (𝕜 := 𝕜) hμ isOpen_interior).2 (h2 n x)
  rw [h1 n x hx x (.of_forall fun _ _ => rfl), sub_zero] at h3
  exact derivGraph_mono hμ isOpen_interior hA (hA.subset_interior_iff.2 subset_closure) h3

end steps

/-! ### Contraction to a finite-dimensional complex -/

variable (I F μ 𝕜) in
/-- **A contraction of the `L²` de Rham complex, with loss of domain.** The sets `A ⊆ A' ⊆ B` are
open. The data are finite-dimensional spaces `N n` of closed forms on `A'` and bounded operators
`p n` and `κ n`. They are defined on pairs `(u, v)`, where `v` is thought to be the weak exterior
derivative of `u` on `B`; on these pairs the norm of `L² × L²` is the norm of the graph of `d`. For
`dv = 0` the value on `v` is that on the pair `(v, 0)`. The operators depend only on the values of
`u` and `v` on `B`. The formula is `u - p u = d (κ u) + κ (d u)` on `A`. The space `N n` is
isomorphic to the image of the cohomology of `B` in that of `A'`; see `LpForm.Contraction.equiv`. -/
structure Contraction (A A' B : Set M) (hA' : IsOpen A') (hB : IsOpen B) where
  subset_middle : A ⊆ A'
  middle_subset : A' ⊆ B
  /-- The finite-dimensional space of closed forms on `A'`. -/
  N : ∀ n : ℕ, Submodule 𝕜 (LpForm I F n 2 μ)
  /-- The operator to `N n`. If `u` is closed, `p (u, 0)` is the element of `N n` in the class of
  `u` on `A'`, by `sub_mem_locExact` and `eq_zero_of_exact`. The elements of `N n` need not be
  closed on `B`, so `p` is not a projection. -/
  p : ∀ n : ℕ, LpForm I F n 2 μ × LpForm I F (n + 1) 2 μ →L[𝕜] LpForm I F n 2 μ
  /-- The homotopy. -/
  κ : ∀ n : ℕ, LpForm I F (n + 1) 2 μ × LpForm I F (n + 2) 2 μ →L[𝕜] LpForm I F n 2 μ
  finiteDimensional (n : ℕ) : FiniteDimensional 𝕜 (N n)
  /-- `p` depends only on the values on `B`. -/
  p_congr (n : ℕ) (u u' : LpForm I F n 2 μ) (v v' : LpForm I F (n + 1) 2 μ) :
    (∀ᵐ x ∂μ, x ∈ B → u x = u' x) → (∀ᵐ x ∂μ, x ∈ B → v x = v' x) → p n (u, v) = p n (u', v')
  /-- `κ` depends only on the values on `B`. -/
  κ_congr (n : ℕ) (u u' : LpForm I F (n + 1) 2 μ) (v v' : LpForm I F (n + 2) 2 μ) :
    (∀ᵐ x ∂μ, x ∈ B → u x = u' x) → (∀ᵐ x ∂μ, x ∈ B → v x = v' x) → κ n (u, v) = κ n (u', v')
  closed (n : ℕ) : ∀ x ∈ N n, MHasWeakExtDeriv I A' x fun _ => 0
  p_mem (n : ℕ) (u : LpForm I F n 2 μ) (v : LpForm I F (n + 1) 2 μ) :
    MHasWeakExtDeriv I B u v → p n (u, v) ∈ N n
  /-- `p (d u) = 0`. -/
  p_extDeriv (n : ℕ) (u : LpForm I F n 2 μ) (v : LpForm I F (n + 1) 2 μ) :
    MHasWeakExtDeriv I B u v → p (n + 1) (v, 0) = 0
  /-- `u - p u = κ (d u)` in degree 0. -/
  homotopy_zero (u : LpForm I F 0 2 μ) (v : LpForm I F 1 2 μ) :
    MHasWeakExtDeriv I B u v → ∀ᵐ x ∂μ, x ∈ A → u x - p 0 (u, v) x = κ 0 (v, 0) x
  /-- `u - p u - κ (d u) = d (κ u)` in positive degree. -/
  homotopy_succ (n : ℕ) (u : LpForm I F (n + 1) 2 μ) (v : LpForm I F (n + 2) 2 μ) :
    MHasWeakExtDeriv I B u v → MHasWeakExtDeriv I A (κ n (u, v))
      fun x => u x - p (n + 1) (u, v) x - κ (n + 1) (v, 0) x
  /-- An element of `N n` that is exact on `A'` is zero. -/
  eq_zero_of_exact (n : ℕ) : ∀ x ∈ N n, (x : ∀ y : M, TangentSpace I y [⋀^Fin n]→L[ℝ] F) ∈
    locExact I F μ 𝕜 hA' n → x = 0
  /-- `p u` is in the class of `u`, if `u` is closed. -/
  sub_mem_locExact (n : ℕ) (u : LpForm I F n 2 μ) : MHasWeakExtDeriv I B u (fun _ => 0) →
    (fun x => u x - p n (u, 0) x) ∈ locExact I F μ 𝕜 hA' n
  /-- The class of an element of `N n` comes from `B`. -/
  exists_locClosed (n : ℕ) : ∀ x ∈ N n, ∃ w ∈ locClosed I F n μ 𝕜 hB,
    (fun y => w y - x y) ∈ locExact I F μ 𝕜 hA' n
  /-- The class of a closed form on `B` contains an element of `N n`. -/
  exists_mem (n : ℕ) : ∀ w ∈ locClosed I F n μ 𝕜 hB, ∃ x ∈ N n,
    (fun y => w y - x y) ∈ locExact I F μ 𝕜 hA' n

/-- **There are contractions of the `L²` de Rham complex to finite-dimensional complexes.** Let
`A ⊆ A' ⊆ B` be open sets such that the closures of `A` and `A'` are compact and contained in `A'`
and `B`. No condition on the boundaries is needed. -/
theorem nonempty_contraction (hμ : IsLocallyHaarOn I univ μ) {A A' B : Set M} (hA : IsOpen A)
    (hA' : IsOpen A') (hB : IsOpen B) (hAc : IsCompact (closure A)) (hAA' : closure A ⊆ A')
    (hAc' : IsCompact (closure A')) (hAB : closure A' ⊆ B) :
    Nonempty (Contraction I F μ 𝕜 A A' B hA' hB) := by
  have := Manifold.locallyCompact_of_finiteDimensional (M := M) I
  -- closed forms on `U = interior K₁` and on `B` have the same classes on `A'`
  obtain ⟨L, hL, hAL, hLB, hext⟩ :=
    exists_locClosed_sub_mem_locExact (F := F) (𝕜 := 𝕜) hμ hB hAc' hAB
  obtain ⟨K₁, hK₁, hLK₁, hK₁B⟩ := exists_compact_between hL hB hLB
  have hU : IsOpen (interior K₁) := isOpen_interior
  have hUB : interior K₁ ⊆ B := interior_subset.trans hK₁B
  have hAU : A' ⊆ interior K₁ := subset_closure.trans (hAL.trans hLK₁)
  have hAi : A' ⊆ interior (closure A') := hA'.subset_interior_iff.2 subset_closure
  have hAA : A ⊆ A' := subset_closure.trans hAA'
  obtain ⟨h₁, R, hR1, hR2, hR3, hR4, hh₁, hR5⟩ := exists_first_step (F := F) (𝕜 := 𝕜) hμ hB hK₁ hK₁B
  obtain ⟨h₂, Q, hQ, hQ0, hQs, hh₂, hQ1⟩ :=
    exists_second_step (F := F) (𝕜 := 𝕜) hμ hU hAc' (hAL.trans hLK₁)
  obtain ⟨h₃, h₃d⟩ := exists_third_step (F := F) (𝕜 := 𝕜) hμ hA hA' hAc hAA'
  have hx1 (n : ℕ) (x : LpForm I F n 2 μ) (hx : (x, 0) ∈ derivGraph F n 𝕜 hμ hU) :
      x - Q n x ∈ exactOn F n 𝕜 hμ hA' := by
    cases n with
    | zero =>
      exact (sub_mem_exactOn_iff hμ hA').2 ((hQ0 x hx).mono fun y hy hyA =>
        sub_eq_zero.2 (hy (subset_closure hyA)))
    | succ n =>
      exact mem_exactOn_of_mem_derivGraph hμ hA'
        (derivGraph_mono hμ isOpen_interior hA' hAi (hQs n x hx))
  -- the finite-dimensional spaces
  let N₀ (n : ℕ) : Submodule 𝕜 (LpForm I F n 2 μ) :=
    ((derivGraph F n 𝕜 hμ hU).comap (LinearMap.inl 𝕜 (LpForm I F n 2 μ)
      (LpForm I F (n + 1) 2 μ))).map (Q n).toLinearMap
  have hN₀ (n : ℕ) : FiniteDimensional 𝕜 (N₀ n) := by
    have := hQ n
    exact Submodule.finiteDimensional_of_le (S₂ := (Q n).range) LinearMap.map_le_range
  let N₁ (n : ℕ) : Submodule 𝕜 (LpForm I F n 2 μ) := N₀ n ⊓ exactOn F n 𝕜 hμ hA'
  have hN₁ (n : ℕ) : FiniteDimensional 𝕜 (N₁ n) := Submodule.finiteDimensional_of_le inf_le_left
  let pr (n : ℕ) : LpForm I F n 2 μ →L[𝕜] LpForm I F n 2 μ := (N₁ n).starProjection
  have hpr (n : ℕ) (x : LpForm I F n 2 μ) : pr n x ∈ N₁ n := Submodule.starProjection_apply_mem _ x
  let N (n : ℕ) : Submodule 𝕜 (LpForm I F n 2 μ) := N₀ n ⊓ (N₁ n)ᗮ
  have hN (n : ℕ) (x : LpForm I F n 2 μ) (hx : x ∈ N₀ n) : x - pr n x ∈ N n :=
    ⟨sub_mem hx (hpr n x).1, Submodule.sub_starProjection_mem_orthogonal x⟩
  let p₀ (n : ℕ) := Q n ∘L R n
  have hp₀ (n : ℕ) (u : LpForm I F n 2 μ) (v : LpForm I F (n + 1) 2 μ)
      (h : (u, v) ∈ derivGraph F n 𝕜 hμ hB) : p₀ n (u, v) ∈ N₀ n := ⟨R n (u, v), hR1 n u v h, rfl⟩
  have hp₀' (n : ℕ) (u : LpForm I F n 2 μ) (v : LpForm I F (n + 1) 2 μ)
      (h : (u, v) ∈ derivGraph F n 𝕜 hμ hB) : p₀ (n + 1) (v, 0) = 0 := by
    change Q (n + 1) (R (n + 1) (v, 0)) = 0
    rw [hR2 n u v h, map_zero]
  let p (n : ℕ) := p₀ n - pr n ∘L p₀ n
  have hp (n : ℕ) (z) : p n z = p₀ n z - pr n (p₀ n z) := rfl
  let κ (n : ℕ) := h₁ n ∘L ContinuousLinearMap.fst 𝕜 (LpForm I F (n + 1) 2 μ)
    (LpForm I F (n + 2) 2 μ) + h₂ n ∘L R (n + 1) + h₃ n ∘L pr (n + 1) ∘L p₀ (n + 1)
  have hκ (n : ℕ) (z) : κ n z =
      h₁ n z.1 + h₂ n (R (n + 1) z) + h₃ n (pr (n + 1) (p₀ (n + 1) z)) := rfl
  have hκ' (n : ℕ) (u : LpForm I F n 2 μ) (v : LpForm I F (n + 1) 2 μ)
      (h : (u, v) ∈ derivGraph F n 𝕜 hμ hB) : κ n (v, 0) = h₁ n v := by
    rw [hκ, hR2 n u v h, hp₀' n u v h, map_zero, map_zero, map_zero, add_zero, add_zero]
  -- `R u - p u` is exact on `A'`
  have hx2 (n : ℕ) (x : LpForm I F n 2 μ) (hx : (x, 0) ∈ derivGraph F n 𝕜 hμ hU) :
      x - (Q n x - pr n (Q n x)) ∈ exactOn F n 𝕜 hμ hA' := by
    rw [← sub_add]
    exact add_mem (hx1 n x hx) (hpr n _).2
  -- the operators depend only on the values on `B`
  have hR6 (n : ℕ) (u u' : LpForm I F n 2 μ) (v v' : LpForm I F (n + 1) 2 μ)
      (hu : ∀ᵐ x ∂μ, x ∈ B → u x = u' x) (hv : ∀ᵐ x ∂μ, x ∈ B → v x = v' x) :
      ∀ᵐ x ∂μ, x ∈ interior K₁ → R n (u, v) x = R n (u', v') x :=
    (hR5 n u u' v v' hu hv).mono fun _ hx hx' => hx (hUB hx')
  have hp1 (n : ℕ) (u u' : LpForm I F n 2 μ) (v v' : LpForm I F (n + 1) 2 μ)
      (hu : ∀ᵐ x ∂μ, x ∈ B → u x = u' x) (hv : ∀ᵐ x ∂μ, x ∈ B → v x = v' x) :
      p₀ n (u, v) = p₀ n (u', v') := hQ1 n _ _ (hR6 n u u' v v' hu hv)
  refine ⟨{ N := N, p := p, κ := κ
            subset_middle := hAA, middle_subset := subset_closure.trans hAB
            p_congr := fun n u u' v v' hu hv => by rw [hp, hp, hp1 n u u' v v' hu hv]
            κ_congr := fun n u u' v v' hu hv => by
              rw [hκ, hκ, hp1 (n + 1) u u' v v' hu hv, hh₂ n _ _ (hR6 (n + 1) u u' v v' hu hv)]
              exact congrArg (· + _ + _) (hh₁ n u u' hu)
            finiteDimensional := fun n => Submodule.finiteDimensional_of_le inf_le_left
            closed := ?_, p_mem := fun n u v h => hN n _ (hp₀ n u v h), p_extDeriv := ?_
            homotopy_zero := ?_, homotopy_succ := ?_, eq_zero_of_exact := ?_
            sub_mem_locExact := ?_, exists_locClosed := ?_, exists_mem := ?_ }⟩
  · rintro n _ ⟨⟨x, hx, rfl⟩, -⟩
    change (x, (0 : LpForm I F (n + 1) 2 μ)) ∈ derivGraph F n 𝕜 hμ hU at hx
    have h1 := sub_mem (derivGraph_mono hμ hU hA' hAU hx)
      (derivGraph_of_mem_exactOn hμ hA' (hx1 n x hx))
    rw [Prod.mk_sub_mk, sub_sub_cancel, sub_zero] at h1
    exact (zero_mem_derivGraph_iff hμ hA').1 h1
  · intro n u v h
    rw [hp, hp₀' n u v h, map_zero, sub_zero]
  · intro u v h
    have h1 := hx2 0 (R 0 (u, v)) (hR1 0 u v h)
    have h2 : u - p 0 (u, v) - κ 0 (v, 0) ∈ exactOn F 0 𝕜 hμ hA' := by
      rw [hκ' 0 u v h]
      rwa [show u - p 0 (u, v) - h₁ 0 v = R 0 (u, v) - p 0 (u, v) by rw [hR3]; abel]
    have h3 := (sub_mem_exactOn_iff hμ hA').1 h2
    filter_upwards [h3, coeFn_sub u (p 0 (u, v))] with x h4 h5 hx
    rw [← h5]
    exact sub_eq_zero.1 (h4 (hAA hx))
  · intro n u v h
    have h1 := derivGraph_mono hμ isOpen_interior hA (hAA.trans hAU) (hR4 n u v)
    have h2 := derivGraph_mono hμ isOpen_interior hA (hAA.trans hAi)
      (hQs n _ (hR1 (n + 1) u v h))
    have h3 := h₃d n _ (hpr (n + 1) (p₀ (n + 1) (u, v))).2
    have h4 := add_mem (add_mem h1 h2) h3
    rw [Prod.mk_add_mk, Prod.mk_add_mk] at h4
    have h5 : (κ n (u, v), u - p (n + 1) (u, v) - κ (n + 1) (v, 0)) ∈ derivGraph F n 𝕜 hμ hA := by
      rw [hκ' (n + 1) u v h, show u - p (n + 1) (u, v) - h₁ (n + 1) v =
        u - R (n + 1) (u, v) - h₁ (n + 1) v + (R (n + 1) (u, v) - Q (n + 1) (R (n + 1) (u, v))) +
          pr (n + 1) (p₀ (n + 1) (u, v)) by
        rw [hp, show p₀ (n + 1) (u, v) = Q (n + 1) (R (n + 1) (u, v)) from rfl]; abel]
      exact h4
    refine ((sub_mem_derivGraph_iff hμ hA).1 h5).congr_ae hμ (subset_univ _)
      (.of_forall fun _ _ => rfl) ?_
    filter_upwards [coeFn_sub u (p (n + 1) (u, v))] with x h6 _
    rw [h6]
  · intro n x hx hx'
    exact inner_self_eq_zero (𝕜 := 𝕜).1 (hx.2 x ⟨hx.1, hx'⟩)
  · intro n u hu
    have h0 : (u, (0 : LpForm I F (n + 1) 2 μ)) ∈ derivGraph F n 𝕜 hμ hB :=
      (zero_mem_derivGraph_iff hμ hB).2 hu
    refine (sub_mem_exactOn_iff hμ hA').1 ?_
    have h1 := hx2 n (R n (u, 0)) (hR1 n u 0 h0)
    have h2 : u - R n (u, 0) ∈ exactOn F n 𝕜 hμ hA' := by
      cases n with
      | zero =>
        rw [hR3, map_zero, sub_zero, sub_self]
        exact Submodule.zero_mem _
      | succ n =>
        have h3 := hR4 n u 0
        rw [map_zero, sub_zero] at h3
        exact mem_exactOn_of_mem_derivGraph hμ hA' (derivGraph_mono hμ isOpen_interior hA' hAU h3)
    have h4 := add_mem h2 h1
    rwa [sub_add_sub_cancel] at h4
  · rintro n _ ⟨⟨x, hx, rfl⟩, -⟩
    change (x, (0 : LpForm I F (n + 1) 2 μ)) ∈ derivGraph F n 𝕜 hμ hU at hx
    obtain ⟨w, hw, h1⟩ := hext hU hA' hLK₁ subset_closure n x
      ⟨x.memLpForm.locMemLpFormOn _, (zero_mem_derivGraph_iff hμ hU).1 hx⟩
    refine ⟨w, hw, ?_⟩
    have h2 := sub_mem ((sub_mem_exactOn_iff hμ hA').1 (hx1 n x hx)) h1
    convert h2 using 1
    funext y
    exact (sub_sub_sub_cancel_left _ _ _).symm
  · intro n w hw
    obtain ⟨x, hx, h1⟩ := exists_mem_supportedIn_eq 𝕜 hw.1 hK₁ hK₁B
    have h2 : (x, (0 : LpForm I F (n + 1) 2 μ)) ∈ derivGraph F n 𝕜 hμ hU :=
      (zero_mem_derivGraph_iff hμ hU).2 ((hw.2.mono hUB hU).congr_ae hμ (subset_univ _)
        (h1.mono fun y hy hyU => (hy (interior_subset hyU)).symm) (.of_forall fun _ _ => rfl))
    refine ⟨Q n x - pr n (Q n x), hN n _ ⟨x, h2, rfl⟩, ?_⟩
    refine mem_locExact_congr_ae hμ (subset_univ _)
      ((sub_mem_exactOn_iff hμ hA').1 (hx2 n x h2)) (h1.mono fun y hy hyA => ?_)
    rw [hy (interior_subset (hAU hyA))]

section contraction

variable {A A' B : Set M} {hA' : IsOpen A'} {hB : IsOpen B}

/-- The class of an element of `N n` on `A'`. -/
private noncomputable def Contraction.toMap (hμ : IsLocallyHaarOn I univ μ)
    (c : Contraction I F μ 𝕜 A A' B hA' hB) (n : ℕ) :
    c.N n →ₗ[𝕜] (locClosed I F n μ 𝕜 hB).map (locExact I F μ 𝕜 hA' n).mkQ where
  toFun x := ⟨Submodule.Quotient.mk x.1, by
    obtain ⟨w, hw, h⟩ := c.exists_locClosed n x x.2
    exact ⟨w, hw, (Submodule.Quotient.eq _).2 h⟩⟩
  map_add' x y := Subtype.ext <| (Submodule.Quotient.eq _).2 <| mem_locExact_of_ae_eq_zero
    hμ (subset_univ _) ((coeFn_add x.1 y.1).mono fun _ hx _ => sub_eq_zero.2 hx)
  map_smul' a x := Subtype.ext <| (Submodule.Quotient.eq _).2 <| mem_locExact_of_ae_eq_zero
    hμ (subset_univ _) ((coeFn_smul a x.1).mono fun _ hx _ => sub_eq_zero.2 hx)

/-- **The space `N n` of a contraction is the image of the cohomology of `B` in the cohomology of
`A'`.** An element of `N n` is mapped to its class on `A'`. -/
noncomputable def Contraction.equiv (hμ : IsLocallyHaarOn I univ μ)
    (c : Contraction I F μ 𝕜 A A' B hA' hB) (n : ℕ) :
    c.N n ≃ₗ[𝕜] (locClosed I F n μ 𝕜 hB).map (locExact I F μ 𝕜 hA' n).mkQ :=
  .ofBijective (c.toMap hμ n) <| by
    constructor
    · rw [injective_iff_map_eq_zero]
      exact fun x hx => Subtype.ext (c.eq_zero_of_exact n x x.2
        ((Submodule.Quotient.mk_eq_zero _).1 (congrArg Subtype.val hx)))
    · rintro ⟨_, w, hw, rfl⟩
      obtain ⟨x, hx, h⟩ := c.exists_mem n w hw
      exact ⟨⟨x, hx⟩, Subtype.ext ((Submodule.Quotient.eq _).2 h).symm⟩

omit [CompleteSpace F] [FiniteDimensional 𝕜 F] in
theorem Contraction.equiv_apply (hμ : IsLocallyHaarOn I univ μ)
    (c : Contraction I F μ 𝕜 A A' B hA' hB) (n : ℕ) (x : c.N n) :
    (c.equiv hμ n x : (∀ y : M, TangentSpace I y [⋀^Fin n]→L[ℝ] F) ⧸ locExact I F μ 𝕜 hA' n) =
      Submodule.Quotient.mk ((x : LpForm I F n 2 μ) :
        ∀ y : M, TangentSpace I y [⋀^Fin n]→L[ℝ] F) := rfl

/-- **Restriction to a relatively compact open subset has finite rank on the cohomology.** -/
theorem finiteDimensional_map_locClosed (hμ : IsLocallyHaarOn I univ μ) (hA' : IsOpen A')
    (hB : IsOpen B) (hAc' : IsCompact (closure A')) (hAB : closure A' ⊆ B) (n : ℕ) :
    FiniteDimensional 𝕜 ((locClosed I F n μ 𝕜 hB).map (locExact I F μ 𝕜 hA' n).mkQ) := by
  obtain ⟨c⟩ := nonempty_contraction (F := F) (𝕜 := 𝕜) hμ isOpen_empty hA' hB (by simp) (by simp)
    hAc' hAB
  have := c.finiteDimensional n
  exact (c.equiv hμ n).finiteDimensional

end contraction

end LpForm
