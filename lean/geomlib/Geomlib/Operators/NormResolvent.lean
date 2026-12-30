/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Operators.Gap

/-!
# Convergence in the gap topology and convergence of the resolvents

Let `T i` and `T₀` be closed operators in a Hilbert space `H`, and let `z` be a point of the
resolvent set of `T₀`. We prove that the projections onto the graphs of the `T i` converge in norm
to the projection onto the graph of `T₀` if and only if `z` is eventually in the resolvent set of
`T i` and `(z - T i)⁻¹` converges in norm to `(z - T₀)⁻¹`. In particular the second condition does
not depend on `z`.

For self-adjoint operators every number `z` that is not real is in all the resolvent sets. So for
them convergence in the gap topology is convergence of the resolvents in norm.

Both directions are quantitative. Let `R` and `R₀` be the resolvents at `z`. Then
`‖P - P₀‖ ≤ (1 + ‖z‖)² ‖R - R₀‖` for the projections onto the graphs, and `‖R - R₀‖ ≤ C ‖P - P₀‖`
with a constant that depends only on `‖z‖` and `‖R₀‖`, if `‖P - P₀‖` is small.

## Main definitions

* `LinearPMap.resolventCLM A z`: the resolvent `(z - A)⁻¹` of a closed operator, as a bounded
  operator. As a linear map it is Mathlib's `LinearPMap.resolventLM`.

## Main statements

* `IsSelfAdjoint.mem_resolventSet`, `IsSelfAdjoint.norm_resolventCLM_le`: self-adjoint operators.
* `LinearPMap.norm_graphProj_sub_le_resolventCLM`, `LinearPMap.norm_resolventCLM_sub_le`: the two
  estimates.
* `LinearPMap.tendsto_graphProj_iff_resolventCLM`: **the gap topology and the resolvents**.
* `IsSelfAdjoint.tendsto_graphProj_iff_resolventCLM`: the same for self-adjoint operators.

## References

* T. Kato, *Perturbation theory for linear operators*, IV, Theorem 2.25.
* M. Reed, B. Simon, *Methods of modern mathematical physics I*, Section VIII.7.
-/

open Filter Topology WithLp
open scoped LinearPMap InnerProductSpace

variable {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

namespace LinearPMap

variable {A : H →ₗ.[𝕜] H} {z : 𝕜}

/-! ### The resolvent as a bounded operator -/

/-- The point `z` is in the resolvent set if and only if the equation `z x - A x = f` has exactly
one solution for every `f`. -/
theorem mem_resolventSet_iff_existsUnique :
    z ∈ A.resolventSet ↔ ∀ f, ∃! x, (x, z • x - f) ∈ A.graph := by
  have h1 (x : H) (hx : x ∈ A.domain) (f : H) :
      (z • LinearMap.id (R := 𝕜) (M := H) +ᵥ -A) ⟨x, hx⟩ = f ↔ (x, z • x - f) ∈ A.graph := by
    change z • x + -A ⟨x, hx⟩ = f ↔ _
    rw [mem_graph_iff, ← sub_eq_add_neg]
    constructor
    · rintro rfl
      exact ⟨⟨x, hx⟩, rfl, (sub_sub_cancel _ _).symm⟩
    · rintro ⟨y, rfl, h⟩
      rw [Subtype.coe_eta, h, sub_sub_cancel]
  rw [mem_resolventSet_iff, Function.bijective_iff_existsUnique]
  refine forall_congr' fun f => ⟨?_, ?_⟩
  · rintro ⟨x, hx, h⟩
    refine ⟨x, (h1 x x.2 f).1 hx, fun y hy => ?_⟩
    have hy' : y ∈ A.domain := mem_domain_of_mem_graph hy
    exact congrArg Subtype.val (h ⟨y, hy'⟩ ((h1 y hy' f).2 hy))
  · rintro ⟨x, hx, h⟩
    have hx' : x ∈ A.domain := mem_domain_of_mem_graph hx
    exact ⟨⟨x, hx'⟩, (h1 x hx' f).2 hx, fun y hy => Subtype.ext (h y ((h1 y y.2 f).1 hy))⟩

open Classical in
/-- **The resolvent** `(z - A)⁻¹` as a bounded operator. It is defined to be `0` if `z` is not in
the resolvent set, or if the resolvent is not continuous. For closed operators the second case does
not occur, see `LinearPMap.resolventCLM_apply`. -/
noncomputable def resolventCLM (A : H →ₗ.[𝕜] H) (z : 𝕜) : H →L[𝕜] H :=
  if h : Continuous (A.resolventLM z) then ⟨A.resolventLM z, h⟩ else 0

variable [CompleteSpace H]

theorem resolventCLM_apply (hA : A.IsClosed) (hz : z ∈ A.resolventSet) (f : H) :
    A.resolventCLM z f = A.resolventLM z f := by
  rw [resolventCLM, dite_eq_left (continuous_resolventLM hA hz)]
  rfl

theorem mem_graph_resolventCLM (hA : A.IsClosed) (hz : z ∈ A.resolventSet) (f : H) :
    (A.resolventCLM z f, z • A.resolventCLM z f - f) ∈ A.graph := by
  rw [resolventCLM_apply hA hz]
  refine (mem_graph_iff _).2 ⟨⟨_, resolventLM_apply_mem_domain hz f⟩, rfl, ?_⟩
  rw [eq_sub_iff_add_eq, add_comm, ← eq_sub_iff_add_eq]
  exact (smul_resolventLM_apply_sub_apply hz f).symm

/-- `x = (z - A)⁻¹ f` if and only if `A x = z x - f`. -/
theorem resolventCLM_apply_eq_iff (hA : A.IsClosed) (hz : z ∈ A.resolventSet) {f x : H} :
    A.resolventCLM z f = x ↔ (x, z • x - f) ∈ A.graph :=
  ⟨fun h => h ▸ mem_graph_resolventCLM hA hz f, fun h =>
    (mem_resolventSet_iff_existsUnique.1 hz f).unique (mem_graph_resolventCLM hA hz f) h⟩

/-- For a bounded operator this is the resolvent of Mathlib. -/
theorem resolventCLM_toPMap (B : H →L[𝕜] H) (hz : z ∈ resolventSet 𝕜 (B : H →ₗ[𝕜] H)) (f : H) :
    ((B : H →ₗ[𝕜] H).toPMap ⊤).resolventCLM z f = resolvent (B : H →ₗ[𝕜] H) z f := by
  rw [resolventCLM_apply (isClosed_toPMap B) (by rwa [LinearMap.resolventSet_toPMap]),
    LinearMap.resolventLM_toPMap_eq_resolvent]

/-! ### Norms in the graph -/

omit [CompleteSpace H] in
private theorem norm_le_add (m : WithLp 2 (H × H)) : ‖m‖ ≤ ‖m.fst‖ + ‖m.snd‖ := by
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [prod_norm_sq_eq_of_L2]
  nlinarith [norm_nonneg m.fst, norm_nonneg m.snd]

omit [CompleteSpace H] in
private theorem norm_smul_fst_sub_snd_le (z : 𝕜) (m : WithLp 2 (H × H)) :
    ‖z • m.fst - m.snd‖ ≤ (1 + ‖z‖) * ‖m‖ := by
  calc ‖z • m.fst - m.snd‖ ≤ ‖z‖ * ‖m.fst‖ + ‖m.snd‖ :=
        (norm_sub_le _ _).trans_eq (by rw [norm_smul])
    _ ≤ ‖z‖ * ‖m‖ + ‖m‖ := by gcongr; exacts [WithLp.norm_fst_le _ m, WithLp.norm_snd_le _ m]
    _ = _ := by ring

omit [CompleteSpace H] in
private theorem norm_le_of_smul_fst_sub_snd (z : 𝕜) (m : WithLp 2 (H × H)) :
    ‖m‖ ≤ (1 + ‖z‖) * ‖m.fst‖ + ‖z • m.fst - m.snd‖ := by
  have h1 : ‖m.snd‖ ≤ ‖z‖ * ‖m.fst‖ + ‖z • m.fst - m.snd‖ := by
    calc ‖m.snd‖ = ‖z • m.fst - (z • m.fst - m.snd)‖ := by rw [sub_sub_cancel]
      _ ≤ _ := (norm_sub_le _ _).trans_eq (by rw [norm_smul])
  linarith [norm_le_add m]

/-- A criterion for points of the resolvent set of a closed operator: an estimate for the solutions
of `z x - A x = f`, and a dense range. -/
theorem mem_resolventSet_of_norm_le (hA : A.IsClosed) {c : ℝ}
    (h1 : ∀ x y : H, (x, y) ∈ A.graph → ‖x‖ ≤ c * ‖z • x - y‖)
    (h2 : ∀ g : H, (∀ x y : H, (x, y) ∈ A.graph → ⟪z • x - y, g⟫_𝕜 = 0) → g = 0) :
    z ∈ A.resolventSet := by
  have := completeSpace_graphL2 hA
  let S : A.graphL2 →L[𝕜] H := (z • fstL 2 𝕜 H H - sndL 2 𝕜 H H) ∘L A.graphL2.subtypeL
  have hS (m : A.graphL2) : S m = z • (m : WithLp 2 (H × H)).fst - (m : WithLp 2 (H × H)).snd := rfl
  have h3 (m : A.graphL2) : ‖m‖ ≤ ((1 + ‖z‖) * c + 1).toNNReal * ‖S m‖ := by
    refine (norm_le_of_smul_fst_sub_snd z (m : WithLp 2 (H × H))).trans ?_
    have h4 := h1 _ _ (mem_graphL2_iff.1 m.2)
    rw [← hS] at h4 ⊢
    calc _ ≤ (1 + ‖z‖) * (c * ‖S m‖) + ‖S m‖ := by gcongr
      _ = ((1 + ‖z‖) * c + 1) * ‖S m‖ := by ring
      _ ≤ _ := by gcongr; exact Real.le_coe_toNNReal _
  have h5 : _root_.IsClosed (S.range : Set H) :=
    (S.antilipschitz_of_bound h3).isClosed_range S.uniformContinuous
  have h6 : S.range = ⊤ := by
    have := h5.completeSpace_coe
    rw [← Submodule.orthogonal_eq_bot_iff, Submodule.eq_bot_iff]
    intro g hg
    exact h2 g fun x y hxy => hg _ ⟨⟨toLp 2 (x, y), mem_graphL2_iff.2 hxy⟩, rfl⟩
  rw [mem_resolventSet_iff_existsUnique]
  intro f
  obtain ⟨m, hm⟩ := LinearMap.range_eq_top.1 h6 f
  have hm' : z • (m : WithLp 2 (H × H)).fst - (m : WithLp 2 (H × H)).snd = f := hm
  refine ⟨(m : WithLp 2 (H × H)).fst, ?_, fun x hx => ?_⟩
  · change (_, _) ∈ A.graph
    rw [← hm', sub_sub_cancel]
    exact mem_graphL2_iff.1 m.2
  · have h7 := h1 _ _ (A.graph.sub_mem hx (mem_graphL2_iff.1 m.2))
    have h8 : z • (x - (m : WithLp 2 (H × H)).fst) - (z • x - f - (m : WithLp 2 (H × H)).snd) =
        0 := by
      rw [← hm', smul_sub]
      abel
    rw [h8, norm_zero, mul_zero] at h7
    exact sub_eq_zero.1 (norm_le_zero_iff.1 h7)

/-! ### The two estimates -/

section estimates

variable {T T₀ : H →ₗ.[𝕜] H}

private theorem norm_sub_graphProj_le_norm_sub (hT : T.IsClosed) {m m' : WithLp 2 (H × H)}
    (h : m' ∈ T.graphL2) : ‖m - T.graphProj m‖ ≤ ‖m - m'‖ := by
  have h1 : m - T.graphProj m = (m - m') - T.graphProj (m - m') := by
    rw [ContinuousLinearMap.map_sub, (graphProj_eq_self_iff hT).2 h]
    abel
  rw [h1, graphProj, ← Submodule.starProjection_orthogonal_val]
  exact Submodule.norm_starProjection_apply_le _ _

/-- If every point of the graph of `T` has a distance at most `c ‖m‖` from the graph of `T₀`, and
conversely, then the projections onto the graphs differ by at most `c`. -/
theorem norm_graphProj_sub_le_of_forall (hT : T.IsClosed) (hT₀ : T₀.IsClosed) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ m ∈ T.graphL2, ‖m - T₀.graphProj m‖ ≤ c * ‖m‖)
    (h₀ : ∀ m ∈ T₀.graphL2, ‖m - T.graphProj m‖ ≤ c * ‖m‖) :
    ‖T.graphProj - T₀.graphProj‖ ≤ c := by
  have key {A B : H →ₗ.[𝕜] H} (hA : A.IsClosed)
      (hAB : ∀ m ∈ A.graphL2, ‖m - B.graphProj m‖ ≤ c * ‖m‖) :
      ‖B.graphL2.topologicalClosureᗮ.starProjection ∘L A.graphL2.topologicalClosure.starProjection‖
        ≤ c := by
    refine ContinuousLinearMap.opNorm_le_bound _ hc fun m => ?_
    rw [ContinuousLinearMap.comp_apply, Submodule.starProjection_orthogonal_val]
    refine (hAB _ (graphProj_mem hA m)).trans ?_
    gcongr
    exact Submodule.norm_starProjection_apply_le _ _
  exact (Submodule.norm_starProjection_sub_le _ _).trans (max_le (key hT h) (key hT₀ h₀))

/-- **From the resolvents to the graphs**: `‖P - P₀‖ ≤ (1 + ‖z‖)² ‖(z - T)⁻¹ - (z - T₀)⁻¹‖`. -/
theorem norm_graphProj_sub_le_resolventCLM (hT : T.IsClosed) (hT₀ : T₀.IsClosed)
    (hz : z ∈ T.resolventSet) (hz₀ : z ∈ T₀.resolventSet) : ‖T.graphProj - T₀.graphProj‖ ≤
      (1 + ‖z‖) ^ 2 * ‖T.resolventCLM z - T₀.resolventCLM z‖ := by
  have key {A B : H →ₗ.[𝕜] H} (hA : A.IsClosed) (hB : B.IsClosed) (hzA : z ∈ A.resolventSet)
      (hzB : z ∈ B.resolventSet) (m : WithLp 2 (H × H)) (hm : m ∈ A.graphL2) :
      ‖m - B.graphProj m‖ ≤ (1 + ‖z‖) ^ 2 * ‖A.resolventCLM z - B.resolventCLM z‖ * ‖m‖ := by
    set f := z • m.fst - m.snd with hf
    set x := B.resolventCLM z f with hx
    have h1 : A.resolventCLM z f = m.fst := by
      rw [resolventCLM_apply_eq_iff hA hzA, hf, sub_sub_cancel]
      exact hm
    have h2 : toLp 2 (x, z • x - f) ∈ B.graphL2 := mem_graph_resolventCLM hB hzB f
    have h3 : m.snd - (z • x - f) = z • (m.fst - x) := by
      rw [hf, smul_sub]
      abel
    calc ‖m - B.graphProj m‖ ≤ ‖m - toLp 2 (x, z • x - f)‖ :=
          norm_sub_graphProj_le_norm_sub hB h2
      _ ≤ ‖m.fst - x‖ + ‖m.snd - (z • x - f)‖ := norm_le_add _
      _ = (1 + ‖z‖) * ‖(A.resolventCLM z - B.resolventCLM z) f‖ := by
          rw [h3, norm_smul, _root_.sub_apply, h1]
          ring
      _ ≤ (1 + ‖z‖) * (‖A.resolventCLM z - B.resolventCLM z‖ * ((1 + ‖z‖) * ‖m‖)) := by
          gcongr
          exact ContinuousLinearMap.le_opNorm_of_le _ (norm_smul_fst_sub_snd_le z m)
      _ = _ := by ring
  refine norm_graphProj_sub_le_of_forall hT hT₀ (by positivity) (key hT hT₀ hz hz₀) ?_
  rw [norm_sub_rev (T.resolventCLM z)]
  exact key hT₀ hT hz₀ hz

/-- The distance of `x` from `(z - T₀)⁻¹ (z x - T x)`, for `x` in the domain of `T`. -/
private theorem norm_sub_resolventCLM_le (hT : T.IsClosed) (hT₀ : T₀.IsClosed)
    (hz₀ : z ∈ T₀.resolventSet) {x y : H} (h : (x, y) ∈ T.graph) :
    ‖x - T₀.resolventCLM z (z • x - y)‖ ≤ ‖T.graphProj - T₀.graphProj‖ *
      (1 + (1 + ‖z‖) * ‖T₀.resolventCLM z‖) * ((1 + ‖z‖) * ‖x‖ + ‖z • x - y‖) := by
  set m : WithLp 2 (H × H) := toLp 2 (x, y) with hm
  set m₀ := T₀.graphProj m with hm₀
  have h1 : ‖m - m₀‖ ≤ ‖T.graphProj - T₀.graphProj‖ * ‖m‖ := by
    have h2 : m - m₀ = (T.graphProj - T₀.graphProj) m := by
      rw [_root_.sub_apply, (graphProj_eq_self_iff hT).2 (show m ∈ T.graphL2 from h)]
    rw [h2]
    exact ContinuousLinearMap.le_opNorm _ _
  have h2 : T₀.resolventCLM z (z • m₀.fst - m₀.snd) = m₀.fst := by
    rw [resolventCLM_apply_eq_iff hT₀ hz₀, sub_sub_cancel]
    exact graphProj_mem hT₀ m
  have h3 : x - T₀.resolventCLM z (z • x - y) =
      (m - m₀).fst - T₀.resolventCLM z (z • (m - m₀).fst - (m - m₀).snd) := by
    have h4 : z • (m - m₀).fst - (m - m₀).snd = (z • x - y) - (z • m₀.fst - m₀.snd) := by
      change z • (x - m₀.fst) - (y - m₀.snd) = _
      rw [smul_sub]
      abel
    rw [h4, _root_.map_sub _ (z • x - y), h2]
    change _ = (x - m₀.fst) - _
    abel
  calc _ ≤ ‖(m - m₀).fst‖ + ‖T₀.resolventCLM z (z • (m - m₀).fst - (m - m₀).snd)‖ :=
        h3 ▸ norm_sub_le _ _
    _ ≤ ‖m - m₀‖ + ‖T₀.resolventCLM z‖ * ((1 + ‖z‖) * ‖m - m₀‖) := add_le_add
        (WithLp.norm_fst_le _ _)
        (ContinuousLinearMap.le_opNorm_of_le _ (norm_smul_fst_sub_snd_le z (m - m₀)))
    _ = (1 + (1 + ‖z‖) * ‖T₀.resolventCLM z‖) * ‖m - m₀‖ := by ring
    _ ≤ (1 + (1 + ‖z‖) * ‖T₀.resolventCLM z‖) * (‖T.graphProj - T₀.graphProj‖ *
        ((1 + ‖z‖) * ‖x‖ + ‖z • x - y‖)) := by
        gcongr
        exact h1.trans (by gcongr; exact norm_le_of_smul_fst_sub_snd z m)
    _ = _ := by ring

/-- **From the graphs to the resolvents.** Let `z` be in the resolvent set of `T₀`, and let `a` be
the number `‖P - P₀‖ (1 + (1 + ‖z‖) ‖(z - T₀)⁻¹‖)`. If `(1 + ‖z‖) a ≤ 1 / 2`, then `z` is in the
resolvent set of `T`, and there is an estimate for the difference of the resolvents. -/
theorem norm_resolventCLM_sub_le (hT : T.IsClosed) (hT₀ : T₀.IsClosed) (hz₀ : z ∈ T₀.resolventSet)
    {a : ℝ} (ha : a = ‖T.graphProj - T₀.graphProj‖ * (1 + (1 + ‖z‖) * ‖T₀.resolventCLM z‖))
    (h : (1 + ‖z‖) * a ≤ 1 / 2) : z ∈ T.resolventSet ∧
      ‖T.resolventCLM z - T₀.resolventCLM z‖ ≤
        2 * a * (1 + (1 + ‖z‖) * ‖T₀.resolventCLM z‖) := by
  have ha0 : 0 ≤ a := by rw [ha]; positivity
  set M := ‖T₀.resolventCLM z‖ with hM
  have h1 (x y : H) (hxy : (x, y) ∈ T.graph) :
      ‖x - T₀.resolventCLM z (z • x - y)‖ ≤ a * ((1 + ‖z‖) * ‖x‖ + ‖z • x - y‖) := by
    rw [ha]
    exact norm_sub_resolventCLM_le hT hT₀ hz₀ hxy
  have h2 (x y : H) (hxy : (x, y) ∈ T.graph) : ‖x‖ ≤ 2 * (M + a) * ‖z • x - y‖ := by
    have h3 : ‖x‖ ≤ ‖x - T₀.resolventCLM z (z • x - y)‖ + M * ‖z • x - y‖ := by
      have h4 := norm_add_le (x - T₀.resolventCLM z (z • x - y)) (T₀.resolventCLM z (z • x - y))
      rw [sub_add_cancel] at h4
      exact h4.trans (by gcongr; exact ContinuousLinearMap.le_opNorm _ _)
    have h5 := mul_le_mul_of_nonneg_right h (norm_nonneg x)
    nlinarith [h1 x y hxy]
  have hz : z ∈ T.resolventSet := by
    refine mem_resolventSet_of_norm_le hT h2 fun g hg => ?_
    -- a point of the graph of `T` close to `(v, T₀ v)`, where `z v - T₀ v = g`
    set v := T₀.resolventCLM z g with hv
    set m₀ : WithLp 2 (H × H) := toLp 2 (v, z • v - g) with hm₀
    have h3 : m₀ ∈ T₀.graphL2 := mem_graph_resolventCLM hT₀ hz₀ g
    set m := T.graphProj m₀ with hm
    have h4 : m - m₀ = (T.graphProj - T₀.graphProj) m₀ := by
      rw [_root_.sub_apply, (graphProj_eq_self_iff hT₀).2 h3]
    have h5 : (z • m.fst - m.snd) - g = z • (m - m₀).fst - (m - m₀).snd := by
      change _ = z • (m.fst - v) - (m.snd - (z • v - g))
      rw [smul_sub]
      abel
    have h6 : ‖m₀‖ ≤ (1 + (1 + ‖z‖) * M) * ‖g‖ := by
      have h7 := norm_le_of_smul_fst_sub_snd z m₀
      have h8 : z • m₀.fst - m₀.snd = g := sub_sub_cancel _ _
      have h9 : ‖m₀.fst‖ ≤ M * ‖g‖ := ContinuousLinearMap.le_opNorm _ _
      rw [h8] at h7
      calc _ ≤ (1 + ‖z‖) * (M * ‖g‖) + ‖g‖ := h7.trans (by gcongr)
        _ = _ := by ring
    have h7 : ‖(z • m.fst - m.snd) - g‖ ≤ 1 / 2 * ‖g‖ := by
      calc _ ≤ (1 + ‖z‖) * (‖T.graphProj - T₀.graphProj‖ * ((1 + (1 + ‖z‖) * M) * ‖g‖)) := by
            rw [h5]
            refine (norm_smul_fst_sub_snd_le z _).trans ?_
            gcongr
            rw [h4]
            exact ContinuousLinearMap.le_opNorm_of_le _ h6
        _ = (1 + ‖z‖) * a * ‖g‖ := by rw [ha]; ring
        _ ≤ _ := by gcongr
    have h8 : ‖g‖ ^ 2 ≤ 1 / 2 * ‖g‖ * ‖g‖ := by
      have h9 : ⟪(z • m.fst - m.snd) - g, g⟫_𝕜 = -((‖g‖ ^ 2 : ℝ) : 𝕜) := by
        rw [inner_sub_left, hg m.fst m.snd (graphProj_mem hT m₀), zero_sub,
          inner_self_eq_norm_sq_to_K, RCLike.ofReal_pow]
      have h10 := norm_inner_le_norm (𝕜 := 𝕜) ((z • m.fst - m.snd) - g) g
      rw [h9, norm_neg, RCLike.norm_ofReal, abs_of_nonneg (sq_nonneg _)] at h10
      exact h10.trans (by gcongr)
    rw [← norm_eq_zero]
    nlinarith [norm_nonneg g]
  refine ⟨hz, ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun f => ?_⟩
  have h3 := mem_graph_resolventCLM hT hz f
  have h4 := h1 _ _ h3
  have h5 := h2 _ _ h3
  rw [sub_sub_cancel] at h4 h5
  rw [_root_.sub_apply]
  calc _ ≤ a * ((1 + ‖z‖) * (2 * (M + a) * ‖f‖) + ‖f‖) := h4.trans (by gcongr)
    _ = 2 * a * ((1 + ‖z‖) * M * ‖f‖) + 2 * a * ‖f‖ * ((1 + ‖z‖) * a) + a * ‖f‖ := by ring
    _ ≤ 2 * a * ((1 + ‖z‖) * M * ‖f‖) + 2 * a * ‖f‖ * (1 / 2) + a * ‖f‖ := by gcongr
    _ = _ := by ring

end estimates

/-! ### Convergence -/

variable {l : Filter ι} {T : ι → H →ₗ.[𝕜] H} {T₀ : H →ₗ.[𝕜] H}

/-- **The gap topology and the resolvents.** Let `T i` and `T₀` be closed, and let `z` be in the
resolvent set of `T₀`. Then `T i` converges to `T₀` in the gap topology if and only if `z` is
eventually in the resolvent set of `T i` and `(z - T i)⁻¹` converges to `(z - T₀)⁻¹` in norm. -/
theorem tendsto_graphProj_iff_resolventCLM (hT : ∀ i, (T i).IsClosed) (hT₀ : T₀.IsClosed)
    (hz₀ : z ∈ T₀.resolventSet) :
    Tendsto (fun i => (T i).graphProj) l (𝓝 T₀.graphProj) ↔
      (∀ᶠ i in l, z ∈ (T i).resolventSet) ∧
        Tendsto (fun i => (T i).resolventCLM z) l (𝓝 (T₀.resolventCLM z)) := by
  constructor
  · intro h
    rw [tendsto_iff_norm_sub_tendsto_zero] at h
    set C := 1 + (1 + ‖z‖) * ‖T₀.resolventCLM z‖
    have h1 : Tendsto (fun i => ‖(T i).graphProj - T₀.graphProj‖ * C) l (𝓝 0) := by
      simpa using h.mul_const C
    have h2 : ∀ᶠ i in l, (1 + ‖z‖) * (‖(T i).graphProj - T₀.graphProj‖ * C) ≤ 1 / 2 := by
      have h3 := h1.const_mul (1 + ‖z‖)
      rw [mul_zero] at h3
      exact h3.eventually_le_const (by norm_num)
    have h3 := h2.mono fun i hi => norm_resolventCLM_sub_le (hT i) hT₀ hz₀ rfl hi
    refine ⟨h3.mono fun i hi => hi.1, tendsto_iff_norm_sub_tendsto_zero.2 ?_⟩
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) (h3.mono fun i hi => hi.2) ?_
    simpa using (h1.const_mul 2).mul_const C
  · rintro ⟨h1, h2⟩
    rw [tendsto_iff_norm_sub_tendsto_zero] at h2 ⊢
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) (h1.mono fun i hi =>
      norm_graphProj_sub_le_resolventCLM (hT i) hT₀ hi hz₀) ?_
    simpa using h2.const_mul ((1 + ‖z‖) ^ 2)

/-- Convergence of the resolvents in norm does not depend on the point `z`. -/
theorem tendsto_resolventCLM_of_tendsto (hT : ∀ i, (T i).IsClosed) (hT₀ : T₀.IsClosed) {w : 𝕜}
    (hz₀ : z ∈ T₀.resolventSet) (hw₀ : w ∈ T₀.resolventSet)
    (hz : ∀ᶠ i in l, z ∈ (T i).resolventSet)
    (h : Tendsto (fun i => (T i).resolventCLM z) l (𝓝 (T₀.resolventCLM z))) :
    Tendsto (fun i => (T i).resolventCLM w) l (𝓝 (T₀.resolventCLM w)) :=
  ((tendsto_graphProj_iff_resolventCLM hT hT₀ hw₀).1
    ((tendsto_graphProj_iff_resolventCLM hT hT₀ hz₀).2 ⟨hz, h⟩)).2

end LinearPMap

/-! ### Self-adjoint operators -/

namespace IsSelfAdjoint

open LinearPMap

variable [CompleteSpace H] {A : H →ₗ.[𝕜] H} {z : 𝕜}

/-- `|Im z| ‖x‖ ≤ ‖z x - A x‖` for a self-adjoint operator `A`. -/
theorem abs_im_mul_norm_le (hA : IsSelfAdjoint A) {x y : H} (h : (x, y) ∈ A.graph) :
    |RCLike.im z| * ‖x‖ ≤ ‖z • x - y‖ := by
  obtain ⟨u, rfl, rfl⟩ := (mem_graph_iff _).1 h
  have h1 : RCLike.im ⟪A u, (u : H)⟫_𝕜 = 0 := by
    rw [← RCLike.conj_eq_iff_im, inner_conj_symm]
    exact (hA.isEssentiallySelfAdjoint.isFormalAdjoint u u).symm
  have h2 : RCLike.im ⟪z • (u : H) - A u, (u : H)⟫_𝕜 = -(RCLike.im z * ‖(u : H)‖ ^ 2) := by
    rw [inner_sub_left, inner_smul_left, inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow,
      _root_.map_sub, h1, sub_zero, RCLike.im_mul_ofReal, RCLike.conj_im, neg_mul]
  have h3 : |RCLike.im z| * ‖(u : H)‖ ^ 2 ≤ ‖z • (u : H) - A u‖ * ‖(u : H)‖ := by
    rw [← abs_of_nonneg (sq_nonneg ‖(u : H)‖), ← abs_mul, ← abs_neg, ← h2]
    exact (RCLike.abs_im_le_norm _).trans (norm_inner_le_norm _ _)
  rcases (norm_nonneg (u : H)).eq_or_lt with h4 | h4
  · rw [← h4, mul_zero]
    exact norm_nonneg _
  · refine le_of_mul_le_mul_right ?_ h4
    rwa [mul_assoc, ← sq]

/-- **A number that is not real is in the resolvent set of a self-adjoint operator.** -/
theorem mem_resolventSet (hA : IsSelfAdjoint A) (hz : RCLike.im z ≠ 0) : z ∈ A.resolventSet := by
  refine mem_resolventSet_of_norm_le hA.isClosed (c := |RCLike.im z|⁻¹) (fun x y h => ?_)
    fun g hg => ?_
  · rw [← div_eq_inv_mul, le_div_iff₀' (abs_pos.2 hz)]
    exact hA.abs_im_mul_norm_le h
  · -- `g` is an eigenvector of `A† = A` for the eigenvalue `conj z`
    have h1 : (g, (starRingEnd 𝕜) z • g) ∈ A†.graph := by
      rw [mem_graph_adjoint_iff hA.dense_domain]
      intro x
      have h2 := hg _ _ (A.mem_graph x)
      rw [inner_sub_left, inner_smul_left, sub_eq_zero] at h2
      rw [inner_smul_right, h2]
    rw [isSelfAdjoint_def.1 hA] at h1
    have h3 := hA.abs_im_mul_norm_le (z := (starRingEnd 𝕜) z) h1
    rw [sub_self, norm_zero, RCLike.conj_im, abs_neg] at h3
    exact norm_eq_zero.1 (le_antisymm
      (nonpos_of_mul_nonpos_right h3 (abs_pos.2 hz)) (norm_nonneg _))

/-- The norm of the resolvent of a self-adjoint operator is at most `1 / |Im z|`. -/
theorem norm_resolventCLM_le (hA : IsSelfAdjoint A) (hz : RCLike.im z ≠ 0) :
    ‖A.resolventCLM z‖ ≤ |RCLike.im z|⁻¹ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun f => ?_
  have h := hA.abs_im_mul_norm_le (z := z)
    (mem_graph_resolventCLM hA.isClosed (hA.mem_resolventSet hz) f)
  rw [sub_sub_cancel] at h
  rwa [← div_eq_inv_mul, le_div_iff₀' (abs_pos.2 hz)]

/-- **Self-adjoint operators**: convergence in the gap topology is convergence of the resolvents in
norm, at any point `z` that is not real. -/
theorem tendsto_graphProj_iff_resolventCLM {l : Filter ι} {T : ι → H →ₗ.[𝕜] H} {T₀ : H →ₗ.[𝕜] H}
    (hT : ∀ i, IsSelfAdjoint (T i)) (hT₀ : IsSelfAdjoint T₀) (hz : RCLike.im z ≠ 0) :
    Tendsto (fun i => (T i).graphProj) l (𝓝 T₀.graphProj) ↔
      Tendsto (fun i => (T i).resolventCLM z) l (𝓝 (T₀.resolventCLM z)) :=
  (LinearPMap.tendsto_graphProj_iff_resolventCLM (fun i => (hT i).isClosed) hT₀.isClosed
    (hT₀.mem_resolventSet hz)).trans
      (and_iff_right (Eventually.of_forall fun i => (hT i).mem_resolventSet hz))

end IsSelfAdjoint
