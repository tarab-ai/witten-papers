/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Operators.Fredholm
import Mathlib.Analysis.Normed.Operator.Fredholm.Open
import Mathlib.Topology.LocallyConstant.Basic

/-!
# Convergence of closed operators in the gap topology, and stability of the index

Closed operators `T i` converge to a closed operator `T₀` in the gap topology if the orthogonal
projections onto their graphs converge in norm, `(T i).graphProj → T₀.graphProj`. This topology is
the right one for the index: Fredholm operators form an open set on which the index is locally
constant.

## Main results

* `Submodule.norm_starProjection_sub_le`: the distance of two projections.
* `ContinuousLinearMap.eventually_isFredholm_domRestrict`: restrictions of a bounded operator to
  converging subspaces.
* `LinearPMap.IsFredholm.eventually_index_eq`: **stability of the index** in the gap topology;
  `LinearPMap.index_eq_of_preconnectedSpace`: the index is constant along connected families.
* `LinearPMap.norm_graphProj_sub_le`, `LinearPMap.tendsto_graphProj_of_relBounded`: small relatively
  bounded changes are small in the gap topology.
* `LinearPMap.tendsto_graphProj_of_tendsto`: norm convergence of bounded operators implies
  convergence in the gap topology; `LinearPMap.tendsto_graphProj_vadd`: the same for the sums with
  a closed operator.
* `LinearPMap.HasCompactEmbedding.isFredholm_and_index_vadd_clm`: if `T` and `T†` have compact
  embedding, the index of `T + B` for bounded `B` is the index of `T`.
* `LinearPMap.tendsto_graphProj_part`: convergence passes to the parts in reducing subspaces.
* `LinearPMap.HasCompactEmbedding.of_tendsto_graphProj`: compact embedding passes to limits.
* `LinearPMap.eventually_count_le`, `LinearPMap.eventually_le_count`: semicontinuity of the number
  of eigenvalues below a bound.
-/

open Filter Topology WithLp
open scoped LinearPMap InnerProductSpace

variable {𝕜 : Type*} [RCLike 𝕜]

/-! ### The distance of two projections -/

section projections

variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace 𝕜 G] [CompleteSpace G]

/-- The distance of the orthogonal projections onto `U` and `V` is at most the maximum of the two
one-sided gaps. -/
theorem Submodule.norm_starProjection_sub_le (U V : Submodule 𝕜 G) [U.HasOrthogonalProjection]
    [V.HasOrthogonalProjection] : ‖U.starProjection - V.starProjection‖ ≤
      max ‖Vᗮ.starProjection ∘L U.starProjection‖ ‖Uᗮ.starProjection ∘L V.starProjection‖ := by
  set a := ‖Vᗮ.starProjection ∘L U.starProjection‖
  set b := ‖Uᗮ.starProjection ∘L V.starProjection‖
  have ha : 0 ≤ a := norm_nonneg _
  have hadj : ‖U.starProjection ∘L Vᗮ.starProjection‖ = a := by
    rw [← ContinuousLinearMap.adjoint.norm_map, ContinuousLinearMap.adjoint_comp,
      ContinuousLinearMap.isSelfAdjoint_iff'.1 (isSelfAdjoint_starProjection U),
      ContinuousLinearMap.isSelfAdjoint_iff'.1 (isSelfAdjoint_starProjection Vᗮ)]
  refine ContinuousLinearMap.opNorm_le_bound _ (le_max_of_le_left ha) fun x => ?_
  have h1 : (U.starProjection - V.starProjection) x =
      U.starProjection (Vᗮ.starProjection x) - Uᗮ.starProjection (V.starProjection x) := by
    change U.starProjection x - V.starProjection x = _
    rw [Submodule.starProjection_orthogonal_val, Submodule.starProjection_orthogonal_val,
      _root_.map_sub]
    abel
  have h2 : ‖U.starProjection (Vᗮ.starProjection x)‖ ≤ a * ‖Vᗮ.starProjection x‖ := by
    have h3 := (U.starProjection ∘L Vᗮ.starProjection).le_opNorm (Vᗮ.starProjection x)
    rw [hadj, ContinuousLinearMap.comp_apply,
      Submodule.starProjection_eq_self_iff.2 (Vᗮ.starProjection_apply_mem x)] at h3
    exact h3
  have h4 : ‖Uᗮ.starProjection (V.starProjection x)‖ ≤ b * ‖V.starProjection x‖ := by
    have h3 := (Uᗮ.starProjection ∘L V.starProjection).le_opNorm (V.starProjection x)
    rw [ContinuousLinearMap.comp_apply,
      Submodule.starProjection_eq_self_iff.2 (V.starProjection_apply_mem x)] at h3
    exact h3
  refine le_of_sq_le_sq ?_ (mul_nonneg (le_max_of_le_left ha) (norm_nonneg _))
  have h5 : ⟪U.starProjection (Vᗮ.starProjection x),
      Uᗮ.starProjection (V.starProjection x)⟫_𝕜 = 0 :=
    (Uᗮ.starProjection_apply_mem _) _ (U.starProjection_apply_mem _)
  rw [h1, norm_sub_sq (𝕜 := 𝕜), h5, _root_.map_zero, mul_zero, sub_zero, mul_pow,
    Submodule.norm_sq_eq_add_norm_sq_starProjection x V]
  calc _ ≤ (a * ‖Vᗮ.starProjection x‖) ^ 2 + (b * ‖V.starProjection x‖) ^ 2 := by gcongr
    _ ≤ (max a b * ‖Vᗮ.starProjection x‖) ^ 2 + (max a b * ‖V.starProjection x‖) ^ 2 := by
      gcongr
      exacts [le_max_left _ _, le_max_right _ _]
    _ = _ := by ring

variable {K ι : Type*} [NormedAddCommGroup K] [NormedSpace 𝕜 K]

/-- If the orthogonal projections onto closed subspaces `M i` converge in norm to the projection
onto `M₀`, and `A` restricted to `M₀` is Fredholm, then `A` restricted to `M i` is eventually
Fredholm, with the same index. -/
theorem ContinuousLinearMap.eventually_isFredholm_domRestrict (A : G →L[𝕜] K) {l : Filter ι}
    {M : ι → Submodule 𝕜 G} {M₀ : Submodule 𝕜 G} [∀ i, CompleteSpace (M i)] [CompleteSpace M₀]
    (hlim : Tendsto (fun i => (M i).starProjection) l (𝓝 M₀.starProjection))
    (h₀ : (A ∘L M₀.subtypeL).IsFredholm) :
    ∀ᶠ i in l, (A ∘L (M i).subtypeL).IsFredholm ∧
      (A ∘L (M i).subtypeL).index = (A ∘L M₀.subtypeL).index := by
  -- the operators `W i` map `M₀` onto `M i` and converge to `1`
  set P₀ := M₀.starProjection
  let W : ι → G →L[𝕜] G := fun i =>
    (M i).starProjection ∘L P₀ + (1 - (M i).starProjection) ∘L (1 - P₀)
  have hP₀ : P₀ ∘L P₀ = P₀ := M₀.isIdempotentElem_starProjection
  have hW : Tendsto W l (𝓝 1) := by
    have h1 : P₀ ∘L P₀ + (1 - P₀) ∘L (1 - P₀) = 1 := by
      have : (1 - P₀) ∘L (1 - P₀) = 1 - P₀ - P₀ + P₀ ∘L P₀ := by
        ext x
        simp
        abel
      rw [this, hP₀]
      abel
    rw [← h1]
    have c : Continuous fun Q : G →L[𝕜] G => Q ∘L P₀ + (1 - Q) ∘L (1 - P₀) := by fun_prop
    exact (c.tendsto P₀).comp hlim
  have hinv : ∀ᶠ i in l, (W i).IsInvertible := by
    have h1 : (1 : G →L[𝕜] G).IsInvertible := ⟨ContinuousLinearEquiv.refl 𝕜 G, rfl⟩
    exact hW.eventually h1.eventually_nhds
  have hS : Tendsto (fun i => (A ∘L W i) ∘L M₀.subtypeL) l (𝓝 (A ∘L M₀.subtypeL)) := by
    have c : Continuous fun Q : G →L[𝕜] G => (A ∘L Q) ∘L M₀.subtypeL := by fun_prop
    exact (c.tendsto 1).comp hW
  filter_upwards [hinv, hS.eventually h₀.eventually_nhds,
    hS.eventually h₀.eventually_nhds_index_eq] with i hi hF hind
  have hWP (x : G) : W i (P₀ x) = (M i).starProjection (W i x) := by
    have e1 : P₀ (P₀ x) = P₀ x := congrArg (fun T : G →L[𝕜] G => T x) hP₀
    have e2 (y : G) : (M i).starProjection ((M i).starProjection y) = (M i).starProjection y :=
      congrArg (fun T : G →L[𝕜] G => T y) (M i).isIdempotentElem_starProjection
    simp [W, e1, e2]
  have hmaps (x : M₀) : W i x ∈ M i := by
    have h2 : P₀ (x : G) = x := Submodule.starProjection_eq_self_iff.2 x.2
    rw [← h2, hWP]
    exact Submodule.starProjection_apply_mem _ _
  let V : M₀ →L[𝕜] M i := (W i ∘L M₀.subtypeL).codRestrict (M i) hmaps
  have hVb : Function.Bijective V := by
    constructor
    · intro x y hxy
      exact Subtype.ext (hi.bijective.1 (congrArg Subtype.val hxy))
    · intro y
      obtain ⟨z, hz⟩ := hi.bijective.2 (y : G)
      refine ⟨⟨P₀ z, Submodule.starProjection_apply_mem _ _⟩, Subtype.ext ?_⟩
      change W i (P₀ z) = y
      rw [hWP, hz]
      exact Submodule.starProjection_eq_self_iff.2 y.2
  let e : M₀ ≃L[𝕜] M i := ContinuousLinearEquiv.ofBijective V
    (LinearMap.ker_eq_bot.2 hVb.1) (LinearMap.range_eq_top.2 hVb.2)
  have hcomp : (A ∘L W i) ∘L M₀.subtypeL = (A ∘L (M i).subtypeL) ∘L (e : M₀ →L[𝕜] M i) := by
    ext x
    rfl
  rw [hcomp] at hF hind
  have hF' : (A ∘L (M i).subtypeL).IsFredholm := isFredholm_comp_equiv.1 hF
  refine ⟨hF', ?_⟩
  rw [hF'.index_comp e.isFredholm] at hind
  have h0 : (e : M₀ →L[𝕜] M i).index = 0 := LinearMap.index_of_bijective hVb
  rw [h0, add_zero] at hind
  exact hind

end projections

namespace LinearPMap

variable {H K ι : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace 𝕜 K] [CompleteSpace K]
  {T T' : H →ₗ.[𝕜] K}

/-- For closed `T`, `graphProj T` is the projection onto the graph itself. -/
theorem graphProj_eq_starProjection (hT : T.IsClosed) [CompleteSpace T.graphL2] :
    T.graphProj = T.graphL2.starProjection := by
  ext1 z
  refine (Submodule.eq_starProjection_of_mem_of_inner_eq_zero (K := T.graphL2)
    (graphProj_mem hT z) fun w hw => ?_).symm
  rw [← (graphProj_eq_self_iff hT).2 hw, ← inner_graphProj, ContinuousLinearMap.map_sub,
    (graphProj_eq_self_iff hT).2 (graphProj_mem hT z), sub_self, inner_zero_left]

/-! ### Stability of the index -/

/-- **Stability of the index.** If the closed operators `T i` converge in the gap topology to a
Fredholm operator `T₀`, then `T i` is eventually Fredholm with the same index. -/
theorem IsFredholm.eventually_index_eq {l : Filter ι} {T : ι → H →ₗ.[𝕜] K} {T₀ : H →ₗ.[𝕜] K}
    (h₀ : T₀.IsFredholm) (hT : ∀ i, (T i).IsClosed)
    (hlim : Tendsto (fun i => (T i).graphProj) l (𝓝 T₀.graphProj)) :
    ∀ᶠ i in l, (T i).IsFredholm ∧ (T i).index = T₀.index := by
  have h1 (i : ι) : CompleteSpace (T i).graphL2 := completeSpace_graphL2 (hT i)
  have h2 : CompleteSpace T₀.graphL2 := completeSpace_graphL2 h₀.isClosed
  rw [graphProj_eq_starProjection h₀.isClosed] at hlim
  have h3 := (sndL 2 𝕜 H K).eventually_isFredholm_domRestrict (M := fun i => (T i).graphL2)
    (hlim.congr fun i => graphProj_eq_starProjection (hT i)) h₀.isFredholm_graphSnd
  refine h3.mono fun i hi => ⟨⟨hT i, hi.1⟩, ?_⟩
  rw [index_eq_index_graphSnd, index_eq_index_graphSnd]
  exact hi.2

/-- The index of a continuous family of Fredholm operators over a connected space is constant. -/
theorem index_eq_of_preconnectedSpace {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    {T : X → H →ₗ.[𝕜] K} (hT : ∀ x, (T x).IsFredholm) (hc : Continuous fun x => (T x).graphProj)
    (x y : X) : (T x).index = (T y).index := by
  have h1 : IsLocallyConstant fun x => (T x).index :=
    (IsLocallyConstant.iff_eventually_eq _).2 fun x =>
      ((hT x).eventually_index_eq (fun x => (hT x).isClosed) (hc.tendsto x)).mono fun _ h => h.2
  exact h1.apply_eq_of_preconnectedSpace x y

/-! ### Relatively bounded changes -/

/-- One-sided gap: if `‖T' u - T u‖ ≤ a (‖u‖ + ‖T u‖)` on a core of `T`, the graph of `T` is close
to the graph of `T'`. -/
theorem norm_sub_graphProj_le (hT : T.IsClosed) (hT' : T'.IsClosed) {S : Submodule 𝕜 H}
    (hS : T.HasCore S) (hS' : S ≤ T'.domain) {a : ℝ} (ha : 0 ≤ a)
    (h : ∀ (u : H) (hu : u ∈ S), ‖T' ⟨u, hS' hu⟩ - T ⟨u, hS.le_domain hu⟩‖ ≤
      a * (‖u‖ + ‖T ⟨u, hS.le_domain hu⟩‖)) (z : WithLp 2 (H × K)) (hz : z ∈ T.graphL2) :
    ‖z - T'.graphProj z‖ ≤ 2 * a * ‖z‖ := by
  obtain ⟨x, hx⟩ := T.toGraph_surjective ⟨z, hz⟩
  obtain rfl : (T.toGraph x : WithLp 2 (H × K)) = z := congrArg Subtype.val hx
  obtain ⟨u, hu, h1, h2⟩ := (hasCore_iff_exists_seq hT hS.le_domain).1 hS x
  have hlim : Tendsto (fun n => (T.toGraph (u n) : WithLp 2 (H × K))) atTop
      (𝓝 (T.toGraph x : WithLp 2 (H × K))) :=
    ((prodContinuousLinearEquiv 2 𝕜 H K).symm.continuous.tendsto _).comp (h1.prodMk_nhds h2)
  refine le_of_tendsto_of_tendsto
    ((hlim.sub ((T'.graphProj.continuous.tendsto _).comp hlim)).norm) (hlim.norm.const_mul _)
    (Eventually.of_forall fun n => ?_)
  -- compare with the point `(u, T' u)` of the graph of `T'`
  set w : WithLp 2 (H × K) := (T.toGraph (u n)).1 with hw
  set w' : WithLp 2 (H × K) := (T'.toGraph ⟨u n, hS' (hu n)⟩).1 with hw'
  have h3 : ‖w - T'.graphProj w‖ ≤ ‖w - w'‖ := by
    have h4 : w - T'.graphProj w = (w - w') - T'.graphProj (w - w') := by
      rw [ContinuousLinearMap.map_sub, (graphProj_eq_self_iff hT').2 (T'.toGraph _).2]
      abel
    rw [h4, graphProj, ← Submodule.starProjection_orthogonal_val]
    exact Submodule.norm_starProjection_apply_le _ _
  have h5 : ‖w - w'‖ = ‖T' ⟨u n, hS' (hu n)⟩ - T (u n)‖ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    rw [prod_norm_sq_eq_of_L2, norm_sub_rev (T' _)]
    have h6 : (w - w').fst = 0 := sub_self _
    rw [h6, norm_zero, zero_pow two_ne_zero, zero_add]
    rfl
  have h6 := norm_sq_toGraph (T := T) (u n)
  have h7 : ‖(u n : H)‖ ≤ ‖w‖ := le_of_sq_le_sq
    ((le_add_of_nonneg_right (sq_nonneg _)).trans_eq h6.symm) (norm_nonneg _)
  have h8 : ‖T (u n)‖ ≤ ‖w‖ := le_of_sq_le_sq
    ((le_add_of_nonneg_left (sq_nonneg _)).trans_eq h6.symm) (norm_nonneg _)
  calc _ ≤ ‖T' ⟨u n, hS' (hu n)⟩ - T (u n)‖ := h3.trans_eq h5
    _ ≤ a * (‖(u n : H)‖ + ‖T (u n)‖) := h (u n) (hu n)
    _ ≤ a * (‖w‖ + ‖w‖) := by gcongr
    _ = 2 * a * ‖w‖ := by ring

/-- **Relatively bounded changes are small in the gap topology.** Let `S` be a core of both closed
operators `T` and `T'`, and let `‖T' u - T u‖ ≤ ε (‖u‖ + ‖T u‖)` on `S`, with `ε < 1`. Then the
projections onto the graphs differ by at most `2 ε / (1 - ε)`. -/
theorem norm_graphProj_sub_le (hT : T.IsClosed) (hT' : T'.IsClosed) {S : Submodule 𝕜 H}
    (hS : T.HasCore S) (hS' : T'.HasCore S) {ε : ℝ} (hε : 0 ≤ ε) (hε' : ε < 1)
    (h : ∀ (u : H) (hu : u ∈ S), ‖T' ⟨u, hS'.le_domain hu⟩ - T ⟨u, hS.le_domain hu⟩‖ ≤
      ε * (‖u‖ + ‖T ⟨u, hS.le_domain hu⟩‖)) :
    ‖T'.graphProj - T.graphProj‖ ≤ 2 * (ε / (1 - ε)) := by
  have hpos : 0 < 1 - ε := by linarith
  have h0 : ε ≤ ε / (1 - ε) := by
    rw [le_div_iff₀ hpos]
    nlinarith
  -- the same estimate with the roles exchanged
  have h' (u : H) (hu : u ∈ S) : ‖T ⟨u, hS.le_domain hu⟩ - T' ⟨u, hS'.le_domain hu⟩‖ ≤
      ε / (1 - ε) * (‖u‖ + ‖T' ⟨u, hS'.le_domain hu⟩‖) := by
    have h1 := h u hu
    rw [norm_sub_rev] at h1
    have h2 : ‖T ⟨u, hS.le_domain hu⟩‖ ≤ ‖T' ⟨u, hS'.le_domain hu⟩‖ +
        ‖T ⟨u, hS.le_domain hu⟩ - T' ⟨u, hS'.le_domain hu⟩‖ := by
      have := norm_add_le (T' ⟨u, hS'.le_domain hu⟩)
        (T ⟨u, hS.le_domain hu⟩ - T' ⟨u, hS'.le_domain hu⟩)
      rwa [add_sub_cancel] at this
    rw [div_mul_eq_mul_div, le_div_iff₀ hpos]
    nlinarith
  have key {A B : H →ₗ.[𝕜] K} (hA : A.IsClosed) {c : ℝ} (hc : 0 ≤ c)
      (hAB : ∀ z ∈ A.graphL2, ‖z - B.graphProj z‖ ≤ 2 * c * ‖z‖) :
      ‖B.graphL2.topologicalClosureᗮ.starProjection ∘L A.graphL2.topologicalClosure.starProjection‖
        ≤ 2 * c := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z => ?_
    rw [ContinuousLinearMap.comp_apply, Submodule.starProjection_orthogonal_val]
    refine (hAB _ (graphProj_mem hA z)).trans ?_
    gcongr
    exact Submodule.norm_starProjection_apply_le _ _
  refine (Submodule.norm_starProjection_sub_le _ _).trans (max_le ?_ ?_)
  · exact key hT' (hε.trans h0) (norm_sub_graphProj_le hT' hT hS' hS.le_domain (hε.trans h0) h')
  · refine (key hT hε (norm_sub_graphProj_le hT hT' hS hS'.le_domain hε h)).trans ?_
    gcongr

/-- Convergence in the gap topology for operators with a common core, if the difference is
relatively bounded with a bound that tends to zero. -/
theorem tendsto_graphProj_of_relBounded {l : Filter ι} {T : ι → H →ₗ.[𝕜] K} {T₀ : H →ₗ.[𝕜] K}
    (hT : ∀ i, (T i).IsClosed) (hT₀ : T₀.IsClosed) {S : Submodule 𝕜 H}
    (hS : ∀ i, (T i).HasCore S) (hS₀ : T₀.HasCore S) {ε : ι → ℝ} (hε : ∀ i, 0 ≤ ε i)
    (hlim : Tendsto ε l (𝓝 0))
    (h : ∀ᶠ i in l, ∀ (u : H) (hu : u ∈ S),
      ‖T i ⟨u, (hS i).le_domain hu⟩ - T₀ ⟨u, hS₀.le_domain hu⟩‖ ≤
        ε i * (‖u‖ + ‖T₀ ⟨u, hS₀.le_domain hu⟩‖)) :
    Tendsto (fun i => (T i).graphProj) l (𝓝 T₀.graphProj) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h1 : Tendsto (fun i => 2 * (ε i / (1 - ε i))) l (𝓝 0) := by
    have := (hlim.div (hlim.const_sub 1) (by norm_num)).const_mul 2
    simpa using this
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h1
  filter_upwards [h, hlim.eventually_lt_const one_pos] with i hi hi'
  exact norm_graphProj_sub_le hT₀ (hT i) hS₀ (hS i) (hε i) hi' hi

omit [CompleteSpace H] [CompleteSpace K] in
/-- The domain is a core of a closed operator. -/
theorem IsClosed.hasCore_domain (hT : T.IsClosed) : T.HasCore T.domain :=
  (hasCore_iff_exists_seq hT le_rfl).2 fun x =>
    ⟨fun _ => x, fun _ => x.2, tendsto_const_nhds, tendsto_const_nhds⟩

/-- Bounded operators which converge in norm converge in the gap topology. -/
theorem tendsto_graphProj_of_tendsto {l : Filter ι} {A : ι → H →L[𝕜] K} {A₀ : H →L[𝕜] K}
    (h : Tendsto A l (𝓝 A₀)) :
    Tendsto (fun i => ((A i : H →ₗ[𝕜] K).toPMap ⊤).graphProj) l
      (𝓝 ((A₀ : H →ₗ[𝕜] K).toPMap ⊤).graphProj) := by
  refine tendsto_graphProj_of_relBounded (fun i => isClosed_toPMap (A i)) (isClosed_toPMap A₀)
    (S := ⊤) (fun i => (isClosed_toPMap (A i)).hasCore_domain)
    (isClosed_toPMap A₀).hasCore_domain (fun _ => norm_nonneg _)
    (tendsto_iff_norm_sub_tendsto_zero.1 h) (Eventually.of_forall fun i u _ => ?_)
  exact ((A i - A₀).le_opNorm u).trans
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (norm_nonneg _)) (norm_nonneg _))

omit [CompleteSpace H] [CompleteSpace K] in
/-- The sum of a closed and a bounded operator is closed. -/
theorem IsClosed.vadd_clm (hT : T.IsClosed) (B : H →L[𝕜] K) :
    ((B : H →ₗ[𝕜] K) +ᵥ T).IsClosed := by
  have h1 : (((B : H →ₗ[𝕜] K) +ᵥ T).graph : Set (H × K)) =
      (fun p : H × K => (p.1, p.2 - B p.1)) ⁻¹' (T.graph : Set (H × K)) := by
    ext ⟨x, y⟩
    exact mem_graph_vadd_iff (T := T) (B : H →ₗ[𝕜] K)
  rw [LinearPMap.IsClosed, h1]
  exact _root_.IsClosed.preimage (by fun_prop) hT

/-! ### Sums with bounded operators -/

/-- If the bounded operators `A i` converge in norm to `A₀`, then the sums `T + A i` converge to
`T + A₀` in the gap topology. -/
theorem tendsto_graphProj_vadd (hT : T.IsClosed) {l : Filter ι} {A : ι → H →L[𝕜] K}
    {A₀ : H →L[𝕜] K} (h : Tendsto A l (𝓝 A₀)) :
    Tendsto (fun i => ((A i : H →ₗ[𝕜] K) +ᵥ T).graphProj) l
      (𝓝 ((A₀ : H →ₗ[𝕜] K) +ᵥ T).graphProj) := by
  refine tendsto_graphProj_of_relBounded (fun i => hT.vadd_clm (A i)) (hT.vadd_clm A₀)
    (S := T.domain) (fun i => (hT.vadd_clm (A i)).hasCore_domain) (hT.vadd_clm A₀).hasCore_domain
    (fun _ => norm_nonneg _) (tendsto_iff_norm_sub_tendsto_zero.1 h)
    (Eventually.of_forall fun i u hu => ?_)
  change ‖(A i u + T ⟨u, hu⟩) - (A₀ u + T ⟨u, hu⟩)‖ ≤ _
  rw [add_sub_add_right_eq_sub]
  exact ((A i - A₀).le_opNorm u).trans
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (norm_nonneg _)) (norm_nonneg _))

omit [CompleteSpace H] [CompleteSpace K] in
/-- Compact embedding is not changed by the addition of a bounded operator. -/
theorem HasCompactEmbedding.vadd_clm (h : T.HasCompactEmbedding) (B : H →L[𝕜] K) :
    ((B : H →ₗ[𝕜] K) +ᵥ T).HasCompactEmbedding := by
  refine hasCompactEmbedding_iff_seq.2 fun u C h1 h2 => ?_
  have hC : 0 ≤ C := (norm_nonneg _).trans (h1 0)
  refine hasCompactEmbedding_iff_seq.1 h (fun n => ⟨u n, (u n).2⟩) (C + ‖B‖ * C)
    (fun n => (h1 n).trans (le_add_of_nonneg_right (by positivity))) fun n => ?_
  have h3 : T ⟨u n, (u n).2⟩ = ((B : H →ₗ[𝕜] K) +ᵥ T) (u n) - B (u n) := by
    change _ = B (u n) + T ⟨u n, (u n).2⟩ - B (u n)
    rw [add_sub_cancel_left]
  rw [h3]
  refine (norm_sub_le _ _).trans (add_le_add (h2 n) ((B.le_opNorm _).trans ?_))
  exact mul_le_mul_of_nonneg_left (h1 n) (norm_nonneg _)

/-- **The index does not change if a bounded operator is added** to an operator `T` such that `T`
and `T†` have compact embedding. -/
theorem HasCompactEmbedding.isFredholm_and_index_vadd_clm (hT : T.IsClosed)
    (hd : Dense (T.domain : Set H)) (h : T.HasCompactEmbedding) (h' : T†.HasCompactEmbedding)
    (B : H →L[𝕜] K) : ((B : H →ₗ[𝕜] K) +ᵥ T).IsFredholm ∧
      ((B : H →ₗ[𝕜] K) +ᵥ T).index = T.index := by
  have h1 (A : H →L[𝕜] K) : ((A : H →ₗ[𝕜] K) +ᵥ T).IsFredholm := by
    refine (h.vadd_clm A).isFredholm (hT.vadd_clm A) hd ?_
    rw [adjoint_vadd A hd]
    exact h'.vadd_clm _
  refine ⟨h1 B, ?_⟩
  -- the index is constant along `T + c B`, where `c` is a real number
  have h2 := index_eq_of_preconnectedSpace
    (T := fun c : ℝ => (((c : 𝕜) • B : H →L[𝕜] K) : H →ₗ[𝕜] K) +ᵥ T) (fun c => h1 _)
    (continuous_iff_continuousAt.2 fun c => tendsto_graphProj_vadd hT
      (Continuous.tendsto (by fun_prop) c)) 1 0
  simpa using h2

/-! ### Reducing subspaces -/

/-- The parts of two operators in common reducing subspaces are not farther apart than the
operators. -/
theorem Reduces.norm_graphProj_part_sub_le {M : Submodule 𝕜 H} {N : Submodule 𝕜 K}
    [CompleteSpace M] [CompleteSpace N] (h : T.Reduces M N) (h' : T'.Reduces M N)
    (hT : T.IsClosed) (hT' : T'.IsClosed) :
    ‖(T.part M N).graphProj - (T'.part M N).graphProj‖ ≤ ‖T.graphProj - T'.graphProj‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun z => ?_
  have h1 : prodSubtypeL2 M N (((T.part M N).graphProj - (T'.part M N).graphProj) z) =
      (T.graphProj - T'.graphProj) (prodSubtypeL2 M N z) := by
    change prodSubtypeL2 M N ((T.part M N).graphProj z - (T'.part M N).graphProj z) =
      T.graphProj (prodSubtypeL2 M N z) - T'.graphProj (prodSubtypeL2 M N z)
    rw [_root_.map_sub, h.graphProj_part hT, h'.graphProj_part hT']
  rw [← (prodSubtypeL2 M N).norm_map, h1, ← (prodSubtypeL2 M N).norm_map z]
  exact ContinuousLinearMap.le_opNorm _ _

/-- Convergence in the gap topology passes to the parts in common reducing subspaces. -/
theorem tendsto_graphProj_part {l : Filter ι} {T : ι → H →ₗ.[𝕜] K} {T₀ : H →ₗ.[𝕜] K}
    {M : Submodule 𝕜 H} {N : Submodule 𝕜 K} [CompleteSpace M] [CompleteSpace N]
    (h : ∀ i, (T i).Reduces M N) (h₀ : T₀.Reduces M N) (hT : ∀ i, (T i).IsClosed)
    (hT₀ : T₀.IsClosed) (hlim : Tendsto (fun i => (T i).graphProj) l (𝓝 T₀.graphProj)) :
    Tendsto (fun i => ((T i).part M N).graphProj) l (𝓝 (T₀.part M N).graphProj) :=
  tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _)
    (fun i => (h i).norm_graphProj_part_sub_le h₀ (hT i) hT₀)
    (tendsto_iff_norm_sub_tendsto_zero.1 hlim))

/-! ### Compact embedding and counting under convergence -/

/-- A closed operator has compact embedding if and only if the first coordinate of the projection
onto its graph is compact. -/
theorem hasCompactEmbedding_iff_graphProj (hT : T.IsClosed) :
    T.HasCompactEmbedding ↔ IsCompactOperator (fstL 2 𝕜 H K ∘L T.graphProj) := by
  constructor
  · intro h
    exact h.comp_clm (T.graphProj.codRestrict T.graphL2 (graphProj_mem hT))
  · intro h
    have h1 := h.comp_clm T.graphL2.subtypeL
    have h2 : ⇑(fstL 2 𝕜 H K ∘L T.graphProj) ∘ ⇑T.graphL2.subtypeL = T.graphFst := by
      ext z
      change (T.graphProj z).fst = _
      rw [(graphProj_eq_self_iff hT).2 z.2]
      rfl
    rwa [h2] at h1

/-- Compact embedding passes to limits in the gap topology. -/
theorem HasCompactEmbedding.of_tendsto_graphProj {l : Filter ι} [l.NeBot] {T : ι → H →ₗ.[𝕜] K}
    {T₀ : H →ₗ.[𝕜] K} (h : ∀ i, (T i).HasCompactEmbedding) (hT : ∀ i, (T i).IsClosed)
    (hT₀ : T₀.IsClosed) (hlim : Tendsto (fun i => (T i).graphProj) l (𝓝 T₀.graphProj)) :
    T₀.HasCompactEmbedding := by
  rw [hasCompactEmbedding_iff_graphProj hT₀]
  have hc : Continuous fun Q : WithLp 2 (H × K) →L[𝕜] WithLp 2 (H × K) => fstL 2 𝕜 H K ∘L Q := by
    fun_prop
  exact isCompactOperator_of_tendsto ((hc.tendsto _).comp hlim)
    (Eventually.of_forall fun i => (hasCompactEmbedding_iff_graphProj (hT i)).1 (h i))

/-- Comparison of the numbers of eigenvalues of two operators with close graphs. -/
theorem count_le_count_of_norm_graphProj_sub (hT : T.IsClosed) (hT' : T'.IsClosed) {E E' : ℝ}
    (hE : 0 ≤ E) (hE' : 0 ≤ E')
    (h : ‖T'.graphProj - T.graphProj‖ * √(1 + E) * (1 + √E') ≤ √E' - √E) :
    T.count E ≤ T'.count E' := by
  set η := ‖T'.graphProj - T.graphProj‖
  let J : T.domain →ₗ[𝕜] T'.domain := T'.graphEquiv.symm.toLinearMap ∘ₗ
    ((T'.graphProj.codRestrict T'.graphL2 (graphProj_mem hT') : _ →L[𝕜] T'.graphL2) :
      _ →ₗ[𝕜] T'.graphL2) ∘ₗ T.graphL2.subtype ∘ₗ T.toGraph
  have hJ (u : T.domain) :
      (T'.toGraph (J u) : WithLp 2 (H × K)) = T'.graphProj (T.toGraph u) := by
    rw [← graphEquiv_apply]
    exact congrArg Subtype.val (T'.graphEquiv.apply_symm_apply _)
  refine count_le_count_of_linearMap J fun u hu => ?_
  have hu0 : 0 < ‖(u : H)‖ := by
    refine (norm_nonneg _).lt_of_ne' fun h0 => ?_
    rw [h0, zero_pow two_ne_zero, mul_zero] at hu
    exact (sq_nonneg _).not_gt hu
  -- the distance of `(u, T u)` and its projection
  set r := η * √(1 + E) with hr
  have h1 : ‖(T'.toGraph (J u) : WithLp 2 (H × K)) - T.toGraph u‖ ≤ r * ‖(u : H)‖ := by
    have h2 : (T'.toGraph (J u) : WithLp 2 (H × K)) - T.toGraph u =
        (T'.graphProj - T.graphProj) (T.toGraph u : WithLp 2 (H × K)) := by
      change _ = T'.graphProj _ - T.graphProj _
      rw [hJ, (graphProj_eq_self_iff hT).2 (T.toGraph u).2]
    have h3 : ‖(T.toGraph u : WithLp 2 (H × K))‖ ≤ √(1 + E) * ‖(u : H)‖ := by
      refine le_of_sq_le_sq ?_ (by positivity)
      rw [mul_pow, Real.sq_sqrt (by positivity), add_mul, one_mul]
      refine (norm_sq_toGraph (T := T) u).trans_le ?_
      gcongr
    rw [h2]
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    rw [hr, mul_assoc]
    gcongr
  have h4 : ‖(J u : H) - u‖ ≤ r * ‖(u : H)‖ := by
    refine le_trans (le_of_sq_le_sq ?_ (norm_nonneg _)) h1
    rw [prod_norm_sq_eq_of_L2]
    exact le_add_of_nonneg_right (sq_nonneg _)
  have h5 : ‖T' (J u) - T u‖ ≤ r * ‖(u : H)‖ := by
    refine le_trans (le_of_sq_le_sq ?_ (norm_nonneg _)) h1
    rw [prod_norm_sq_eq_of_L2]
    exact le_add_of_nonneg_left (sq_nonneg _)
  have h6 : ‖T u‖ < √E * ‖(u : H)‖ := by
    refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
    rwa [mul_pow, Real.sq_sqrt hE]
  have h7 : (1 - r) * ‖(u : H)‖ ≤ ‖(J u : H)‖ := by
    have := norm_sub_norm_le (u : H) (J u)
    rw [norm_sub_rev] at this
    linarith
  have h8 : ‖T' (J u)‖ < √E' * ‖(J u : H)‖ := by
    have h9 := norm_sub_norm_le (T' (J u)) (T u)
    have h10 : (√E + r) * ‖(u : H)‖ ≤ √E' * ((1 - r) * ‖(u : H)‖) := by
      rw [← mul_assoc]
      gcongr
      linarith
    have h11 := mul_le_mul_of_nonneg_left h7 (Real.sqrt_nonneg E')
    linarith
  calc ‖T' (J u)‖ ^ 2 < (√E' * ‖(J u : H)‖) ^ 2 := by gcongr
    _ = E' * ‖(J u : H)‖ ^ 2 := by rw [mul_pow, Real.sq_sqrt hE']

private theorem eventually_small {l : Filter ι} {T : ι → H →ₗ.[𝕜] K} {T₀ : H →ₗ.[𝕜] K}
    (hlim : Tendsto (fun i => (T i).graphProj) l (𝓝 T₀.graphProj)) {E E' : ℝ} (hE : 0 ≤ E)
    (h : E < E') :
    ∀ᶠ i in l, ‖(T i).graphProj - T₀.graphProj‖ * √(1 + E) * (1 + √E') ≤ √E' - √E := by
  have h1 : Tendsto (fun i => ‖(T i).graphProj - T₀.graphProj‖ * √(1 + E) * (1 + √E')) l
      (𝓝 0) := by
    simpa using ((tendsto_iff_norm_sub_tendsto_zero.1 hlim).mul_const √(1 + E)).mul_const (1 + √E')
  exact (h1.eventually_lt_const (sub_pos.2 (Real.sqrt_lt_sqrt hE h))).mono fun _ => le_of_lt

/-- **Semicontinuity**, from above: in the gap topology, the operators `T i` have eventually at most
as many eigenvalues below `E` as the limit has below any `E' > E`. -/
theorem eventually_count_le {l : Filter ι} {T : ι → H →ₗ.[𝕜] K} {T₀ : H →ₗ.[𝕜] K}
    (hT : ∀ i, (T i).IsClosed) (hT₀ : T₀.IsClosed)
    (hlim : Tendsto (fun i => (T i).graphProj) l (𝓝 T₀.graphProj)) {E E' : ℝ} (h : E < E') :
    ∀ᶠ i in l, (T i).count E ≤ T₀.count E' := by
  rcases le_total E 0 with hE | hE
  · exact Eventually.of_forall fun i => by simp [count_of_nonpos hE]
  · refine (eventually_small hlim hE h).mono fun i hi => ?_
    rw [norm_sub_rev] at hi
    exact count_le_count_of_norm_graphProj_sub (hT i) hT₀ hE (hE.trans h.le) hi

/-- **Semicontinuity**, from below: in the gap topology, the operators `T i` have eventually at
least as many eigenvalues below `E'` as the limit has below any `E < E'`. -/
theorem eventually_le_count {l : Filter ι} {T : ι → H →ₗ.[𝕜] K} {T₀ : H →ₗ.[𝕜] K}
    (hT : ∀ i, (T i).IsClosed) (hT₀ : T₀.IsClosed)
    (hlim : Tendsto (fun i => (T i).graphProj) l (𝓝 T₀.graphProj)) {E E' : ℝ} (h : E < E') :
    ∀ᶠ i in l, T₀.count E ≤ (T i).count E' := by
  rcases le_total E 0 with hE | hE
  · exact Eventually.of_forall fun i => by simp [count_of_nonpos hE]
  · exact (eventually_small hlim hE h).mono fun i hi =>
      count_le_count_of_norm_graphProj_sub hT₀ (hT i) hE (hE.trans h.le) hi

end LinearPMap
