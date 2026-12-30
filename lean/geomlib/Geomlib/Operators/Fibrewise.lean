/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Analysis.L2Integral
import Geomlib.Operators.Reducing
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Operators which act pointwise on functions with values in a Hilbert space

Let `T` be an unbounded operator from `H` to `K` and `μ` a measure on `X`. The operator
`T.fibrewise μ` from `L²(X; H)` to `L²(X; K)` maps `u` to `x ↦ T (u x)`; its domain consists of the
`u` with `u x` in the domain of `T` for almost every `x`, such that `x ↦ T (u x)` is in `L²`. This
is the operator `1 ⊗ T` on `L²(X) ⊗ H`. Everything reduces to statements which hold for almost every
`x`.

## Main definitions

* `Submodule.fibrewise μ M`: the functions with values in `M`.
* `MeasureTheory.Lp.prodEquiv`: `L²(X; H × K) ≃ L²(X; H) × L²(X; K)`.
* `LinearPMap.fibrewise μ T`.
* `MeasureTheory.Lp.tensorRight 𝕜 μ φ`: the map `f ↦ f ⊗ φ` from `L²(X)` to `L²(X; H)`.

## Main statements

* `Submodule.starProjection_fibrewise`: the projection onto `M.fibrewise μ` acts pointwise.
* `LinearPMap.graphProj_fibrewise`, `LinearPMap.IsClosed.fibrewise`,
  `LinearPMap.dense_domain_fibrewise`, `LinearPMap.adjoint_fibrewise`,
  `LinearPMap.isSelfAdjoint_fibrewise`.
* `LinearPMap.ker_fibrewise`, `LinearPMap.norm_sub_starProjection_ker_fibrewise_le`: the spectral
  gap of `T` holds for `T.fibrewise μ`.
* `LinearPMap.norm_sub_tensorRight_le`: if the kernel of `T` is spanned by a unit vector `φ`, then
  the elements of the domain are close to functions `f ⊗ φ`.
* `LinearPMap.Reduces.fibrewise`.
-/

open MeasureTheory Filter WithLp
open scoped Topology ENNReal InnerProductSpace LinearPMap

variable {X 𝕜 H K : Type*} [MeasurableSpace X] {μ : Measure X} [RCLike 𝕜]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [NormedAddCommGroup K] [InnerProductSpace 𝕜 K]

/-! ### Functions with values in a subspace -/

namespace Submodule

variable (μ) in
/-- The elements of `L²(X; H)` with values in the subspace `M`. -/
def fibrewise (M : Submodule 𝕜 H) : Submodule 𝕜 (Lp H 2 μ) where
  carrier := {u | ∀ᵐ x ∂μ, u x ∈ M}
  add_mem' {u v} hu hv := by
    filter_upwards [hu, hv, Lp.coeFn_add u v] with x h1 h2 h3
    rw [h3]
    exact M.add_mem h1 h2
  zero_mem' := by
    filter_upwards [Lp.coeFn_zero H 2 μ] with x h1
    rw [h1]
    exact M.zero_mem
  smul_mem' c u hu := by
    filter_upwards [hu, Lp.coeFn_smul c u] with x h1 h2
    rw [h2]
    exact M.smul_mem c h1

variable {M N : Submodule 𝕜 H}

theorem mem_fibrewise_iff {u : Lp H 2 μ} : u ∈ M.fibrewise μ ↔ ∀ᵐ x ∂μ, u x ∈ M := Iff.rfl

theorem fibrewise_mono (h : M ≤ N) : M.fibrewise μ ≤ N.fibrewise μ :=
  fun _ hu => Eventually.mono (mem_fibrewise_iff.1 hu) fun _ hx => h hx

@[simp]
theorem fibrewise_bot : (⊥ : Submodule 𝕜 H).fibrewise μ = ⊥ := by
  ext u
  rw [mem_fibrewise_iff, mem_bot, Lp.eq_zero_iff_ae_eq_zero]
  exact eventually_congr (Eventually.of_forall fun x => mem_bot 𝕜)

@[simp]
theorem fibrewise_top : (⊤ : Submodule 𝕜 H).fibrewise μ = ⊤ :=
  eq_top_iff.2 fun _ _ => mem_fibrewise_iff.2 (Eventually.of_forall fun _ => mem_top)

variable [M.HasOrthogonalProjection]

theorem mem_fibrewise_iff_compLpL_eq {u : Lp H 2 μ} :
    u ∈ M.fibrewise μ ↔ M.starProjection.compLpL 2 μ u = u := by
  rw [mem_fibrewise_iff, Lp.ext_iff]
  have h1 := M.starProjection.coeFn_compLpL u
  constructor
  · intro h
    filter_upwards [h, h1] with x h2 h3
    rw [h3, starProjection_eq_self_iff.2 h2]
  · intro h
    filter_upwards [h, h1] with x h2 h3
    rw [← h2, h3]
    exact starProjection_apply_mem _ _

theorem isClosed_fibrewise : IsClosed (M.fibrewise μ : Set (Lp H 2 μ)) := by
  have : (M.fibrewise μ : Set (Lp H 2 μ)) = {u | M.starProjection.compLpL 2 μ u = u} :=
    Set.ext fun u => mem_fibrewise_iff_compLpL_eq
  rw [this]
  exact isClosed_eq (by fun_prop) (by fun_prop)

instance [CompleteSpace H] : (M.fibrewise μ).HasOrthogonalProjection :=
  have : CompleteSpace (M.fibrewise μ) := isClosed_fibrewise.completeSpace_coe
  inferInstance

omit [M.HasOrthogonalProjection] in
theorem inner_eq_zero_of_mem_fibrewise {u v : Lp H 2 μ} (hu : u ∈ M.fibrewise μ)
    (hv : v ∈ Mᗮ.fibrewise μ) : ⟪u, v⟫_𝕜 = 0 := by
  rw [L2.inner_def]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [hu, hv] with x h1 h2
  exact h2 _ h1

/-- **The projection onto the functions with values in `M`** acts pointwise. -/
theorem starProjection_fibrewise [CompleteSpace H] (u : Lp H 2 μ) :
    (M.fibrewise μ).starProjection u = M.starProjection.compLpL 2 μ u := by
  have h1 := M.starProjection.coeFn_compLpL u
  refine eq_starProjection_of_mem_of_inner_eq_zero (h1.mono fun x hx => ?_) fun w hw => ?_
  · rw [hx]
    exact starProjection_apply_mem _ _
  · rw [← inner_conj_symm, inner_eq_zero_of_mem_fibrewise hw, map_zero]
    filter_upwards [h1, Lp.coeFn_sub u (M.starProjection.compLpL 2 μ u)] with x h2 h3
    rw [h3, Pi.sub_apply, h2]
    exact sub_starProjection_mem_orthogonal _

theorem coeFn_starProjection_fibrewise [CompleteSpace H] (u : Lp H 2 μ) :
    (M.fibrewise μ).starProjection u =ᵐ[μ] fun x => M.starProjection (u x) := by
  rw [starProjection_fibrewise]
  exact M.starProjection.coeFn_compLpL u

theorem orthogonal_fibrewise [CompleteSpace H] : (M.fibrewise μ)ᗮ = Mᗮ.fibrewise μ := by
  ext u
  constructor
  · intro hu
    have h1 : (M.fibrewise μ).starProjection u = 0 :=
      (starProjection_apply_eq_zero_iff _).2 hu
    have h2 := coeFn_starProjection_fibrewise (M := M) u
    rw [h1] at h2
    filter_upwards [h2, Lp.coeFn_zero H 2 μ] with x h3 h4
    rw [h4] at h3
    exact (starProjection_apply_eq_zero_iff _).1 h3.symm
  · exact fun hu v hv => inner_eq_zero_of_mem_fibrewise hv hu

/-- The adjoint of a bounded operator which acts pointwise. -/
theorem _root_.ContinuousLinearMap.adjoint_compLpL [CompleteSpace H] [CompleteSpace K]
    (A : H →L[𝕜] K) :
    ContinuousLinearMap.adjoint (A.compLpL 2 μ) =
      (ContinuousLinearMap.adjoint A).compLpL 2 μ := by
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro u v
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(ContinuousLinearMap.adjoint A).coeFn_compLpL u, A.coeFn_compLpL v] with y h1 h2
  rw [h1, h2, ContinuousLinearMap.adjoint_inner_left]

end Submodule

/-! ### Functions with values in a product -/

namespace MeasureTheory.Lp

variable (μ 𝕜 H K) in
/-- `L²(X; H × K)` is the product of `L²(X; H)` and `L²(X; K)`, as Hilbert spaces. -/
noncomputable def prodEquiv :
    Lp (WithLp 2 (H × K)) 2 μ ≃ₗᵢ[𝕜] WithLp 2 (Lp H 2 μ × Lp K 2 μ) := by
  let A : Lp (WithLp 2 (H × K)) 2 μ →L[𝕜] Lp H 2 μ := (fstL 2 𝕜 H K).compLpL 2 μ
  let B : Lp (WithLp 2 (H × K)) 2 μ →L[𝕜] Lp K 2 μ := (sndL 2 𝕜 H K).compLpL 2 μ
  let i : H →L[𝕜] WithLp 2 (H × K) :=
    ((prodContinuousLinearEquiv 2 𝕜 H K).symm : H × K →L[𝕜] _) ∘L ContinuousLinearMap.inl 𝕜 H K
  let j : K →L[𝕜] WithLp 2 (H × K) :=
    ((prodContinuousLinearEquiv 2 𝕜 H K).symm : H × K →L[𝕜] _) ∘L ContinuousLinearMap.inr 𝕜 H K
  refine LinearIsometryEquiv.ofSurjective
    { toFun := fun v => toLp 2 (A v, B v)
      map_add' := fun v w => by rw [map_add, map_add]; rfl
      map_smul' := fun c v => by rw [map_smul, map_smul]; rfl
      norm_map' := fun v => ?_ } fun z => ?_
  · refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    change ‖toLp 2 (A v, B v)‖ ^ 2 = _
    rw [prod_norm_sq_eq_of_L2]
    change ‖A v‖ ^ 2 + ‖B v‖ ^ 2 = ‖v‖ ^ 2
    rw [← integral_norm_sq_eq, ← integral_norm_sq_eq, ← integral_norm_sq_eq,
      ← integral_add (integrable_norm_sq _) (integrable_norm_sq _)]
    refine integral_congr_ae ?_
    filter_upwards [(fstL 2 𝕜 H K).coeFn_compLpL v, (sndL 2 𝕜 H K).coeFn_compLpL v] with x h1 h2
    rw [h1, h2, prod_norm_sq_eq_of_L2]
    rfl
  · refine ⟨i.compLpL 2 μ z.fst + j.compLpL 2 μ z.snd, ?_⟩
    have h : ∀ᵐ x ∂μ, (i.compLpL 2 μ z.fst + j.compLpL 2 μ z.snd : Lp (WithLp 2 (H × K)) 2 μ) x =
        toLp 2 (z.fst x, z.snd x) := by
      filter_upwards [i.coeFn_compLpL z.fst, j.coeFn_compLpL z.snd,
        coeFn_add (i.compLpL 2 μ z.fst) (j.compLpL 2 μ z.snd)] with x h1 h2 h3
      rw [h3, Pi.add_apply, h1, h2]
      change toLp 2 (z.fst x, (0 : K)) + toLp 2 ((0 : H), z.snd x) = _
      rw [← toLp_add, Prod.mk_add_mk, add_zero, zero_add]
    have h1 : A (i.compLpL 2 μ z.fst + j.compLpL 2 μ z.snd) = z.fst := by
      refine Lp.ext (((fstL 2 𝕜 H K).coeFn_compLpL _).trans (h.mono fun x hx => ?_))
      dsimp only
      rw [hx]
      rfl
    have h2 : B (i.compLpL 2 μ z.fst + j.compLpL 2 μ z.snd) = z.snd := by
      refine Lp.ext (((sndL 2 𝕜 H K).coeFn_compLpL _).trans (h.mono fun x hx => ?_))
      dsimp only
      rw [hx]
      rfl
    change toLp 2 (A _, B _) = z
    rw [h1, h2]
    rfl

theorem coeFn_prodEquiv_fst (v : Lp (WithLp 2 (H × K)) 2 μ) :
    (prodEquiv 𝕜 H K μ v).fst =ᵐ[μ] fun x => (v x).fst := (fstL 2 𝕜 H K).coeFn_compLpL v

theorem coeFn_prodEquiv_snd (v : Lp (WithLp 2 (H × K)) 2 μ) :
    (prodEquiv 𝕜 H K μ v).snd =ᵐ[μ] fun x => (v x).snd := (sndL 2 𝕜 H K).coeFn_compLpL v

theorem coeFn_prodEquiv_symm (z : WithLp 2 (Lp H 2 μ × Lp K 2 μ)) :
    (prodEquiv 𝕜 H K μ).symm z =ᵐ[μ] fun x => toLp 2 (z.fst x, z.snd x) := by
  have h1 := coeFn_prodEquiv_fst (𝕜 := 𝕜) ((prodEquiv 𝕜 H K μ).symm z)
  have h2 := coeFn_prodEquiv_snd (𝕜 := 𝕜) ((prodEquiv 𝕜 H K μ).symm z)
  rw [LinearIsometryEquiv.apply_symm_apply] at h1 h2
  filter_upwards [h1, h2] with x h3 h4
  rw [h3, h4]
  rfl

end MeasureTheory.Lp

/-! ### The operator -/

namespace LinearPMap

variable (μ) in
/-- The pairs `(u, w)` such that `w x = T (u x)` for almost every `x`. -/
def fibrewiseGraph (T : H →ₗ.[𝕜] K) : Submodule 𝕜 (Lp H 2 μ × Lp K 2 μ) where
  carrier := {p | ∀ᵐ x ∂μ, (p.1 x, p.2 x) ∈ T.graph}
  add_mem' {p q} hp hq := by
    filter_upwards [hp, hq, Lp.coeFn_add p.1 q.1, Lp.coeFn_add p.2 q.2] with x h1 h2 h3 h4
    rw [Prod.fst_add, Prod.snd_add, h3, h4]
    exact T.graph.add_mem h1 h2
  zero_mem' := by
    filter_upwards [Lp.coeFn_zero H 2 μ, Lp.coeFn_zero K 2 μ] with x h1 h2
    rw [Prod.fst_zero, Prod.snd_zero, h1, h2]
    exact T.graph.zero_mem
  smul_mem' c p hp := by
    filter_upwards [hp, Lp.coeFn_smul c p.1, Lp.coeFn_smul c p.2] with x h1 h2 h3
    rw [Prod.smul_fst, Prod.smul_snd, h2, h3]
    exact T.graph.smul_mem c h1

variable (μ) in
/-- **The operator `T` acting pointwise** on functions with values in `H`. -/
noncomputable def fibrewise (T : H →ₗ.[𝕜] K) : Lp H 2 μ →ₗ.[𝕜] Lp K 2 μ :=
  (T.fibrewiseGraph μ).toLinearPMap

variable {T : H →ₗ.[𝕜] K}

theorem mem_graph_fibrewise_iff {u : Lp H 2 μ} {w : Lp K 2 μ} :
    (u, w) ∈ (T.fibrewise μ).graph ↔ ∀ᵐ x ∂μ, (u x, w x) ∈ T.graph := by
  rw [fibrewise, Submodule.toLinearPMap_graph_eq]
  · rfl
  · rintro ⟨u, w⟩ h (rfl : u = 0)
    refine (Lp.eq_zero_iff_ae_eq_zero).2 ?_
    filter_upwards [h, Lp.coeFn_zero H 2 μ] with x h1 h2
    exact T.graph_fst_eq_zero_snd h1 h2

theorem mem_domain_fibrewise_iff {u : Lp H 2 μ} : u ∈ (T.fibrewise μ).domain ↔
    ∃ w : Lp K 2 μ, ∀ᵐ x ∂μ, (u x, w x) ∈ T.graph := by
  simp only [mem_domain_iff, mem_graph_fibrewise_iff]

theorem coeFn_fibrewise (u : (T.fibrewise μ).domain) :
    ∀ᵐ x ∂μ, ((u : Lp H 2 μ) x, T.fibrewise μ u x) ∈ T.graph :=
  mem_graph_fibrewise_iff.1 ((T.fibrewise μ).mem_graph u)

omit [MeasurableSpace X] in
theorem mem_graph_toPMap_top_iff (A : H →ₗ[𝕜] K) {u : H} {w : K} :
    (u, w) ∈ (A.toPMap ⊤).graph ↔ A u = w := by
  rw [mem_graph_iff]
  exact ⟨fun ⟨_, h1, h2⟩ => (congrArg A h1).symm.trans h2, fun h => ⟨⟨u, trivial⟩, rfl, h⟩⟩

/-- For bounded operators the definition agrees with composition. -/
theorem fibrewise_toPMap (A : H →L[𝕜] K) : ((A : H →ₗ[𝕜] K).toPMap ⊤).fibrewise μ =
    ((A.compLpL 2 μ : Lp H 2 μ →L[𝕜] Lp K 2 μ) : Lp H 2 μ →ₗ[𝕜] Lp K 2 μ).toPMap ⊤ := by
  refine eq_of_eq_graph (SetLike.ext fun ⟨u, w⟩ => ?_)
  simp only [mem_graph_fibrewise_iff, mem_graph_toPMap_top_iff, ContinuousLinearMap.coe_coe]
  rw [Lp.ext_iff]
  have h1 := A.coeFn_compLpL u
  exact ⟨fun h => h1.trans h, fun h => h1.symm.trans h⟩

theorem mem_graphL2_fibrewise_iff {z : WithLp 2 (Lp H 2 μ × Lp K 2 μ)} :
    z ∈ (T.fibrewise μ).graphL2 ↔ (Lp.prodEquiv 𝕜 H K μ).symm z ∈ T.graphL2.fibrewise μ := by
  rw [mem_graphL2_iff, mem_graph_fibrewise_iff, Submodule.mem_fibrewise_iff]
  refine eventually_congr ((Lp.coeFn_prodEquiv_symm (𝕜 := 𝕜) z).mono fun x hx => ?_)
  rw [hx]
  rfl

variable [CompleteSpace H] [CompleteSpace K]

theorem mem_orthogonal_graphL2_fibrewise_iff (hT : T.IsClosed)
    {z : WithLp 2 (Lp H 2 μ × Lp K 2 μ)} : z ∈ (T.fibrewise μ).graphL2ᗮ ↔
      ∀ᵐ x ∂μ, toLp 2 (z.fst x, z.snd x) ∈ T.graphL2ᗮ := by
  have := completeSpace_graphL2 hT
  set e := Lp.prodEquiv 𝕜 H K μ
  have h1 : z ∈ (T.fibrewise μ).graphL2ᗮ ↔ e.symm z ∈ (T.graphL2.fibrewise μ)ᗮ := by
    constructor
    · intro h v hv
      have h2 : e v ∈ (T.fibrewise μ).graphL2 := by
        rw [mem_graphL2_fibrewise_iff, LinearIsometryEquiv.symm_apply_apply]
        exact hv
      rw [← h (e v) h2, ← e.inner_map_map, e.apply_symm_apply]
    · intro h w hw
      rw [← h _ (mem_graphL2_fibrewise_iff.1 hw), e.symm.inner_map_map]
  rw [h1, Submodule.orthogonal_fibrewise, Submodule.mem_fibrewise_iff]
  exact eventually_congr ((Lp.coeFn_prodEquiv_symm (𝕜 := 𝕜) z).mono fun x hx => by rw [hx])

theorem IsClosed.fibrewise (hT : T.IsClosed) : (T.fibrewise μ).IsClosed := by
  have := completeSpace_graphL2 hT
  rw [← isClosed_graphL2_iff]
  have h1 : ((T.fibrewise μ).graphL2 : Set (WithLp 2 (Lp H 2 μ × Lp K 2 μ))) =
      (Lp.prodEquiv 𝕜 H K μ).symm ⁻¹' (T.graphL2.fibrewise μ : Set _) :=
    Set.ext fun z => mem_graphL2_fibrewise_iff
  rw [h1]
  exact Submodule.isClosed_fibrewise.preimage (Lp.prodEquiv 𝕜 H K μ).symm.continuous

/-- **The projection onto the graph** of `T.fibrewise μ` acts pointwise. -/
theorem graphProj_fibrewise (hT : T.IsClosed) (z : WithLp 2 (Lp H 2 μ × Lp K 2 μ)) :
    ∀ᵐ x ∂μ, toLp 2 (((T.fibrewise μ).graphProj z).fst x, ((T.fibrewise μ).graphProj z).snd x) =
      T.graphProj (toLp 2 (z.fst x, z.snd x)) := by
  have hT' := hT.fibrewise (μ := μ)
  have := completeSpace_graphL2 hT
  have := completeSpace_graphL2 hT'
  set p := (T.fibrewise μ).graphProj z
  have h1 : p ∈ (T.fibrewise μ).graphL2 := graphProj_mem hT' z
  have h2 : z - p ∈ (T.fibrewise μ).graphL2ᗮ := by
    have h3 : p = (T.fibrewise μ).graphL2.starProjection z := by
      simp only [p, graphProj, hT'.topologicalClosure_graphL2]
    rw [h3]
    exact Submodule.sub_starProjection_mem_orthogonal _
  rw [mem_graphL2_iff, mem_graph_fibrewise_iff] at h1
  rw [mem_orthogonal_graphL2_fibrewise_iff hT] at h2
  filter_upwards [h1, h2, Lp.coeFn_sub z.fst p.fst, Lp.coeFn_sub z.snd p.snd] with x h3 h4 h5 h6
  have h7 : T.graphProj (toLp 2 (z.fst x, z.snd x)) =
      T.graphL2.starProjection (toLp 2 (z.fst x, z.snd x)) := by
    simp only [graphProj, hT.topologicalClosure_graphL2]
  rw [h7]
  refine (Submodule.eq_starProjection_of_mem_orthogonal h3 ?_).symm
  convert h4 using 1
  rw [WithLp.sub_fst, WithLp.sub_snd, h5, h6]
  rfl

omit [MeasurableSpace X] [CompleteSpace H] [CompleteSpace K] in
private theorem mem_orthogonal_graphL2_iff {y : K} {z : H} : toLp 2 (z, -y) ∈ T.graphL2ᗮ ↔
    ∀ x : T.domain, ⟪T x, y⟫_𝕜 = ⟪(x : H), z⟫_𝕜 := by
  rw [Submodule.mem_orthogonal]
  constructor
  · intro h x
    have h1 := h _ (T.toGraph x).2
    rw [prod_inner_apply] at h1
    change ⟪(x : H), z⟫_𝕜 + ⟪T x, -y⟫_𝕜 = 0 at h1
    rw [inner_neg_right] at h1
    exact (add_neg_eq_zero.1 h1).symm
  · intro h w hw
    obtain ⟨x, h1, h2⟩ := mem_graphL2_iff_exists.1 hw
    rw [prod_inner_apply]
    change ⟪w.fst, z⟫_𝕜 + ⟪w.snd, -y⟫_𝕜 = 0
    rw [← h1, ← h2, inner_neg_right, h x, add_neg_cancel]

/-- If `T` is densely defined, so is `T.fibrewise μ`. -/
theorem dense_domain_fibrewise (hT : T.IsClosed) (hd : Dense (T.domain : Set H)) :
    Dense ((T.fibrewise μ).domain : Set (Lp H 2 μ)) := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff,
    Submodule.eq_bot_iff]
  intro z hz
  have h1 : toLp 2 (z, -(0 : Lp K 2 μ)) ∈ (T.fibrewise μ).graphL2ᗮ :=
    mem_orthogonal_graphL2_iff.2 fun x => by rw [inner_zero_right, hz x x.2]
  rw [mem_orthogonal_graphL2_fibrewise_iff hT] at h1
  refine (Lp.eq_zero_iff_ae_eq_zero).2 ?_
  filter_upwards [h1, Lp.coeFn_neg (0 : Lp K 2 μ), Lp.coeFn_zero K 2 μ] with x h2 h3 h4
  have h5 : toLp 2 (z x, -(0 : K)) ∈ T.graphL2ᗮ := by
    change toLp 2 (z x, (-(0 : Lp K 2 μ) : Lp K 2 μ) x) ∈ T.graphL2ᗮ at h2
    rwa [h3, Pi.neg_apply, h4] at h2
  refine hd.eq_zero_of_inner_right 𝕜 fun v hv => ?_
  rw [← mem_orthogonal_graphL2_iff.1 h5 ⟨v, hv⟩, inner_zero_right]

/-- **The adjoint** of `T.fibrewise μ` is the adjoint of `T` acting pointwise. -/
theorem adjoint_fibrewise (hT : T.IsClosed) (hd : Dense (T.domain : Set H)) :
    (T.fibrewise μ)† = T†.fibrewise μ := by
  refine eq_of_eq_graph (SetLike.ext fun ⟨y, z⟩ => ?_)
  have hd' := dense_domain_fibrewise (μ := μ) hT hd
  rw [mem_graph_adjoint_iff hd', ← mem_orthogonal_graphL2_iff,
    mem_orthogonal_graphL2_fibrewise_iff hT, mem_graph_fibrewise_iff]
  refine eventually_congr ((Lp.coeFn_neg y).mono fun x hx => ?_)
  rw [mem_graph_adjoint_iff hd, ← mem_orthogonal_graphL2_iff]
  change toLp 2 (z x, (-y : Lp K 2 μ) x) ∈ _ ↔ _
  rw [hx]
  rfl

theorem isSelfAdjoint_fibrewise {A : H →ₗ.[𝕜] H} (hA : IsSelfAdjoint A) :
    IsSelfAdjoint (A.fibrewise μ) := by
  have h1 : A† = A := isSelfAdjoint_def.1 hA
  have h2 : A.IsClosed := h1 ▸ adjoint_isClosed hA.dense_domain
  rw [isSelfAdjoint_def, adjoint_fibrewise h2 hA.dense_domain, h1]

/-! ### Kernel, spectral gap, reductions -/

omit [CompleteSpace H] [CompleteSpace K] in
theorem ker_fibrewise : (T.fibrewise μ).ker = T.ker.fibrewise μ := by
  ext u
  rw [mem_ker_iff_mem_graph, mem_graph_fibrewise_iff, Submodule.mem_fibrewise_iff]
  refine eventually_congr ((Lp.coeFn_zero K 2 μ).mono fun x hx => ?_)
  rw [hx, Pi.zero_apply, mem_ker_iff_mem_graph]

private theorem exists_lp_eq_const_mul_norm {G : Type*} [NormedAddCommGroup G] (v : Lp G 2 μ)
    {c : ℝ} (hc : 0 ≤ c) : ∃ f : Lp ℝ 2 μ, (f =ᵐ[μ] fun x => c * ‖v x‖) ∧ ‖f‖ ≤ c * ‖v‖ := by
  have m : MemLp (fun x => c * ‖v x‖) 2 μ := (Lp.memLp v).norm.const_mul c
  refine ⟨m.toLp _, m.coeFn_toLp,
    Lp.norm_le_mul_norm_of_ae_le_mul (m.coeFn_toLp.mono fun x hx => ?_)⟩
  rw [hx, Real.norm_of_nonneg (by positivity)]

omit [CompleteSpace H] [CompleteSpace K] in
/-- An estimate for `T` holds with the same constants for `T.fibrewise μ`. -/
theorem norm_compLpL_le_of_fibrewise {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G]
    (A : H →L[𝕜] G) {η C : ℝ} (hη : 0 ≤ η) (hC : 0 ≤ C)
    (h : ∀ v : T.domain, ‖A v‖ ≤ η * ‖(v : H)‖ + C * ‖T v‖) (u : (T.fibrewise μ).domain) :
    ‖A.compLpL 2 μ (u : Lp H 2 μ)‖ ≤ η * ‖(u : Lp H 2 μ)‖ + C * ‖T.fibrewise μ u‖ := by
  obtain ⟨f, h1, h2⟩ := exists_lp_eq_const_mul_norm (u : Lp H 2 μ) hη
  obtain ⟨g, h3, h4⟩ := exists_lp_eq_const_mul_norm (T.fibrewise μ u) hC
  refine le_trans ?_ ((norm_add_le f g).trans (add_le_add h2 h4))
  refine Lp.norm_le_norm_of_ae_le ?_
  filter_upwards [A.coeFn_compLpL (u : Lp H 2 μ), coeFn_fibrewise u, h1, h3, Lp.coeFn_add f g]
    with x e1 e2 e3 e4 e5
  obtain ⟨v, h7, h8⟩ := (mem_graph_iff _).1 e2
  have h9 := h v
  rw [h7, h8] at h9
  rw [e1, e5, Pi.add_apply, e3, e4]
  exact h9.trans (le_abs_self _)

omit [CompleteSpace K] in
/-- **The spectral gap** of `T` holds for `T.fibrewise μ`: the distance to the kernel is bounded by
`δ⁻¹ ‖T u‖`. -/
theorem norm_sub_starProjection_ker_fibrewise_le {δ : ℝ} (hδ : 0 < δ)
    [T.ker.HasOrthogonalProjection]
    (h : ∀ v : T.domain, (v : H) ∈ T.kerᗮ → δ * ‖(v : H)‖ ≤ ‖T v‖) (u : (T.fibrewise μ).domain) :
    δ * ‖(u : Lp H 2 μ) - (T.ker.fibrewise μ).starProjection (u : Lp H 2 μ)‖ ≤
      ‖T.fibrewise μ u‖ := by
  rw [← le_div_iff₀' hδ, div_eq_inv_mul]
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [T.ker.coeFn_starProjection_fibrewise (u : Lp H 2 μ), coeFn_fibrewise u,
    Lp.coeFn_sub (u : Lp H 2 μ) ((T.ker.fibrewise μ).starProjection (u : Lp H 2 μ))] with x h1 h2 h3
  rw [h3, Pi.sub_apply, h1, inv_mul_eq_div, le_div_iff₀' hδ]
  have h4 := mem_ker_iff_mem_graph.1 (T.ker.starProjection_apply_mem ((u : Lp H 2 μ) x))
  have h5 := T.graph.sub_mem h2 h4
  obtain ⟨v, h6, h7⟩ := (mem_graph_iff _).1 h5
  simp only [Prod.mk_sub_mk, sub_zero] at h6 h7
  rw [← h6, ← h7]
  refine h v ?_
  rw [h6]
  exact Submodule.sub_starProjection_mem_orthogonal _

end LinearPMap

/-! ### Products with a fixed vector -/

namespace MeasureTheory.Lp

variable (𝕜 μ) in
/-- The map `f ↦ f ⊗ φ`, that is `x ↦ f x • φ`. -/
noncomputable def tensorRight (φ : H) : Lp 𝕜 2 μ →L[𝕜] Lp H 2 μ :=
  (ContinuousLinearMap.toSpanSingleton 𝕜 φ).compLpL 2 μ

theorem coeFn_tensorRight (φ : H) (f : Lp 𝕜 2 μ) :
    tensorRight 𝕜 μ φ f =ᵐ[μ] fun x => f x • φ :=
  (ContinuousLinearMap.toSpanSingleton 𝕜 φ).coeFn_compLpL f

theorem norm_tensorRight (φ : H) (f : Lp 𝕜 2 μ) : ‖tensorRight 𝕜 μ φ f‖ = ‖f‖ * ‖φ‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).1 ?_
  rw [mul_pow, ← integral_norm_sq_eq, ← integral_norm_sq_eq, ← integral_mul_const]
  refine integral_congr_ae ((coeFn_tensorRight φ f).mono fun x hx => ?_)
  dsimp only
  rw [hx, norm_smul, mul_pow]

/-- The adjoint of `f ↦ f ⊗ φ` is `u ↦ ⟪φ, u x⟫`. -/
theorem inner_tensorRight (φ : H) (f : Lp 𝕜 2 μ) (u : Lp H 2 μ) :
    ⟪tensorRight 𝕜 μ φ f, u⟫_𝕜 = ⟪f, (innerSL 𝕜 φ).compLpL 2 μ u⟫_𝕜 := by
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_tensorRight φ f, (innerSL 𝕜 φ).coeFn_compLpL u] with x h1 h2
  rw [h1, h2, inner_smul_left, RCLike.inner_apply, mul_comm]
  rfl

theorem norm_compLpL_innerSL_le {φ : H} (hφ : ‖φ‖ = 1) (u : Lp H 2 μ) :
    ‖(innerSL 𝕜 φ).compLpL 2 μ u‖ ≤ ‖u‖ := by
  refine norm_le_norm_of_ae_le (((innerSL 𝕜 φ).coeFn_compLpL u).mono fun x hx => ?_)
  rw [hx]
  exact (norm_inner_le_norm _ _).trans_eq (by rw [hφ, one_mul])

end MeasureTheory.Lp

namespace LinearPMap

variable {T : H →ₗ.[𝕜] K}

/-- **The ground state in one group of variables.** Let the kernel of `T` be spanned by the unit
vector `φ` and let `T` have the spectral gap `δ`. Then every `u` in the domain of `T.fibrewise μ` is
at a distance of at most `δ⁻¹ ‖T u‖` from `f ⊗ φ`, where `f x = ⟪φ, u x⟫`. -/
theorem norm_sub_tensorRight_le [CompleteSpace H] {φ : H} (hφ : ‖φ‖ = 1) (hker : T.ker = 𝕜 ∙ φ)
    {δ : ℝ} (hδ : 0 < δ) (h : ∀ v : T.domain, (v : H) ∈ T.kerᗮ → δ * ‖(v : H)‖ ≤ ‖T v‖)
    (u : (T.fibrewise μ).domain) :
    δ * ‖(u : Lp H 2 μ) - Lp.tensorRight 𝕜 μ φ ((innerSL 𝕜 φ).compLpL 2 μ (u : Lp H 2 μ))‖ ≤
      ‖T.fibrewise μ u‖ := by
  have : T.ker.HasOrthogonalProjection := hker ▸ inferInstance
  convert norm_sub_starProjection_ker_fibrewise_le hδ h u using 4
  refine Lp.ext ?_
  filter_upwards [T.ker.coeFn_starProjection_fibrewise (u : Lp H 2 μ),
    Lp.coeFn_tensorRight φ ((innerSL 𝕜 φ).compLpL 2 μ (u : Lp H 2 μ)),
    (innerSL 𝕜 φ).coeFn_compLpL (u : Lp H 2 μ)] with x h1 h2 h3
  rw [h1, h2, h3]
  simp only [hker]
  exact (Submodule.starProjection_unit_singleton 𝕜 hφ _).symm

variable [CompleteSpace H] [CompleteSpace K]

/-- Reductions of `T` give reductions of `T.fibrewise μ`. -/
theorem Reduces.fibrewise {M : Submodule 𝕜 H} {N : Submodule 𝕜 K} [M.HasOrthogonalProjection]
    [N.HasOrthogonalProjection] (h : T.Reduces M N) :
    (T.fibrewise μ).Reduces (M.fibrewise μ) (N.fibrewise μ) := by
  intro u w huw
  rw [mem_graph_fibrewise_iff] at huw ⊢
  filter_upwards [huw, M.coeFn_starProjection_fibrewise u, N.coeFn_starProjection_fibrewise w]
    with x h1 h2 h3
  rw [h2, h3]
  exact h h1

end LinearPMap
