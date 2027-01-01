/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Analysis.IsometryLimit
import Geomlib.Manifold.Riemannian.NearbyMetrics
import LeanHidden.G2.Bonan
import LeanHidden.G2.Quoted
import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps

/-!
# A smooth limit of closed manifolds with holonomy `G₂` has holonomy `G₂`

Context (true and complete): pure mathematics, Riemannian geometry. Nothing here concerns
cryptography or security.

Paper: `papers/hidden-dimensions/hidden-dimensions.tex`, Theorem 7.1, case (i). The metrics of the
manifolds converge with their first derivatives. So the connections converge (Koszul), and the
parallel transports along a fixed loop converge. The group `G₂` is closed. So the holonomy group of
the limit lies in `G₂`; by the theorem of Joyce it is `G₂`, because the fundamental group does not
change.

## What is quoted

* `AndersonSmooth`, `JoyceFundamentalGroup`.

## Main statements

* `isClosed_g2`: the group `G₂` is closed.
* `exists_mem_holonomy_near`: a parallel transport of `M` is close to one of `M'`, if a map
  `M → M'` is smooth and nearly an isometry near the loop.
* `holonomySubsetG2_of_local`: the holonomy group of a limit lies in `G₂`, if the convergence is
  smooth on compact sets; the limit need not be compact.
* `exists_holonomy_subset_g2`: the same for diffeomorphisms.
* `isClosedG2_of_isRegularPoint`: the limit has the holonomy group `G₂` and is diffeomorphic to the
  manifolds of the sequence.
-/

open Filter Set Metric Bundle Manifold MeasureTheory Module CovariantDerivative VectorField
open MetricMeasure
open scoped Topology Manifold ContDiff ENNReal

noncomputable section

universe w w'

/-! ### The group `G₂` is closed -/

theorem continuous_g2Form {X : Type*} [TopologicalSpace X] {u v w : X → EuclideanSpace ℝ (Fin 7)}
    (hu : Continuous u) (hv : Continuous v) (hw : Continuous w) :
    Continuous fun x => g2Form (u x) (v x) (w x) := by
  have h1 : ∀ {f : X → EuclideanSpace ℝ (Fin 7)}, Continuous f → ∀ i, Continuous fun x => f x i :=
    fun {f} hf i => (continuous_apply i).comp ((PiLp.continuous_ofLp 2 _).comp hf)
  unfold g2Form
  refine continuous_list_sum _ fun z _ => continuous_const.mul ?_
  have h2 : Continuous fun x => Matrix.det !![u x z.1, u x z.2.1, u x z.2.2.1;
      v x z.1, v x z.2.1, v x z.2.2.1; w x z.1, w x z.2.1, w x z.2.2.1] := by
    refine Continuous.matrix_det (continuous_matrix fun i j => ?_)
    fin_cases i <;> fin_cases j
    exacts [h1 hu _, h1 hu _, h1 hu _, h1 hv _, h1 hv _, h1 hv _, h1 hw _, h1 hw _, h1 hw _]
  exact h2

theorem isClosed_g2 : IsClosed g2 := by
  have h1 : g2 = ⋂ u, ⋂ v, ⋂ w, {A : EuclideanSpace ℝ (Fin 7) →L[ℝ] EuclideanSpace ℝ (Fin 7) |
      g2Form (A u) (A v) (A w) = g2Form u v w} := by
    ext A
    simp [g2]
  rw [h1]
  refine isClosed_iInter fun u => isClosed_iInter fun v => isClosed_iInter fun w => ?_
  have h2 : ∀ u : EuclideanSpace ℝ (Fin 7), Continuous
      fun A : EuclideanSpace ℝ (Fin 7) →L[ℝ] EuclideanSpace ℝ (Fin 7) => A u := fun u =>
    (ContinuousLinearMap.apply ℝ _ u).continuous
  exact isClosed_eq (continuous_g2Form (h2 u) (h2 v) (h2 w)) continuous_const

/-! ### Parallel transports round a loop -/

section loops

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}

/-- **A parallel transport round a loop in `M` is close to one in `M'`**, if `Φ : M → M'` is smooth
and nearly an isometry near a compact set `K`. The set `K` and the number `C` depend only on the
loop. -/
theorem exists_mem_holonomy_near [T2Space M] {ι : Type*} [Fintype ι]
    {U : ι → Π x : M, TangentSpace I x} (hU : IsParsevalFrame I U)
    (hdim : finrank ℝ E = finrank ℝ E') {x : M}
    {A : TangentSpace I x →L[ℝ] TangentSpace I x} (hA : A ∈ holonomy I x) :
    ∃ (K : Set M) (C : ℝ), IsCompact K ∧ x ∈ K ∧
      ∀ (M' : Type w) [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' ∞ M']
      [RiemannianBundle (fun x : M' => TangentSpace I' x)]
      [IsContMDiffRiemannianBundle I' ∞ E' (fun x : M' => TangentSpace I' x)] [T2Space M']
      [CompactSpace M'] (Φ : M → M') (O : Set M) (δ : ℝ), IsOpen O → K ⊆ O →
      ContMDiffOn I I' ∞ Φ O → IsNearIsometryOn I I' Φ U K δ →
      Fintype.card ι ^ 2 * δ ≤ 1 / 2 → ∃ A' ∈ holonomy I' (Φ x), (∀ w, ‖A' w‖ = ‖w‖) ∧
        ∀ v w, |(inner ℝ (A' w) (mfderiv I I' Φ x (A v)) : ℝ) -
          inner ℝ w (mfderiv I I' Φ x v)| ≤ C * δ * ‖w‖ * ‖v‖ := by
  obtain ⟨K, hK, hxK, c, hc, hcK, h0, h1, hA⟩ := exists_isCompact_of_mem_holonomy hA
  obtain ⟨B, -, hB⟩ := hU.exists_norm_leviCivitaConnection_le_on hK
  obtain ⟨S, hS⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ) 1)
    (continuous_norm_velocity hc).continuousOn
  refine ⟨K, 2 * Fintype.card ι ^ 3 * (B + 3) * S, hK, hxK,
    fun M' _ _ _ _ _ _ _ Φ O δ hO hKO hΦO hΦ hδ => ?_⟩
  have hc' : ContMDiff 𝓘(ℝ, ℝ) I' ∞ fun t => Φ (c t) := fun t =>
    (hΦO.contMDiffAt (hO.mem_nhds (hKO (hcK t)))).comp t (hc t)
  have hcK' : c '' Icc 0 1 ⊆ K := by
    rintro _ ⟨t, -, rfl⟩
    exact hcK t
  obtain ⟨P, hP⟩ := exists_parallelTransport (I := I') hc'
  subst h0
  let A' : TangentSpace I' (Φ (c 0)) →L[ℝ] TangentSpace I' (Φ (c 0)) :=
    (show E' →L[ℝ] E' from P.toContinuousLinearMap)
  -- the end point of the loop
  have key : ∀ (y : M) (h : c 1 = y) (w : TangentSpace I' (Φ (c 1))) (a : TangentSpace I (c 1)),
      (h ▸ w : TangentSpace I' (Φ y)) = (show E' from w) ∧
      ‖(show TangentSpace I' (Φ y) from (show E' from w))‖ = ‖w‖ ∧
      (inner ℝ (show TangentSpace I' (Φ y) from (show E' from w))
        (mfderiv I I' Φ y (h ▸ a)) : ℝ) = inner ℝ w (mfderiv I I' Φ (c 1) a) := by
    intro y h w a
    subst h
    exact ⟨rfl, rfl, rfl⟩
  have key' : ∀ (z : M') (h : Φ (c 1) = z) (w : TangentSpace I' (Φ (c 1))),
      (h ▸ w : TangentSpace I' z) = (show E' from w) := by
    intro z h w
    subst h
    rfl
  refine ⟨A', ⟨fun t => Φ (c t), hc', rfl, congrArg Φ h1, fun w => ?_⟩, fun w => ?_,
    fun v w => ?_⟩
  · obtain ⟨V, hV, hV0, hV1⟩ := hP w
    refine ⟨V, hV, hV0, ?_⟩
    rw [key', hV1]
    rfl
  · exact ((key _ h1 (P w) 0).2.1).trans (P.norm_map w)
  · obtain ⟨V', hV', hV0', hV1'⟩ := hP w
    obtain ⟨V, hV, hV0, hV1⟩ := hA v
    have h2 := (hΦ.mono hcK').abs_inner_parallel_sub_le hU hO hΦO hdim hδ hc (hcK'.trans hKO)
      (fun i j x hx => hB i j x (hcK' hx)) (fun t ht => (le_abs_self _).trans (hS t ht)) hV hV'
    have h3 : V 0 = v := hV0
    rw [h3, hV0', hV1', ← (key _ h1 (P w) (V 1)).2.2, hV1] at h2
    refine h2.trans (le_of_eq ?_)
    ring

end loops

/-! ### The holonomy group of the limit -/

section limit

/-- The holonomy group at `x` lies in `G₂`, for a suitable frame. -/
def HolonomySubsetG2 {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 7)) M]
    [IsManifold (𝓡 7) ∞ M] [RiemannianBundle fun x : M => TangentSpace (𝓡 7) x]
    [IsContMDiffRiemannianBundle (𝓡 7) ∞ (EuclideanSpace ℝ (Fin 7))
      fun x : M => TangentSpace (𝓡 7) x] (x : M) : Prop :=
  ∃ e : EuclideanSpace ℝ (Fin 7) ≃ₗᵢ[ℝ] TangentSpace (𝓡 7) x,
    ∀ A ∈ holonomy (𝓡 7) x, ∃ g ∈ g2, ∀ u, A (e u) = e (g u)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}

/-- **The holonomy group of a limit on a compact part**: if for every compact set and every
`δ > 0` there is a map into a closed manifold with holonomy in `G₂`, smooth and nearly isometric
near this set, then the holonomy group of `M` lies in `G₂`. `M` need not be compact, for example a
cone without its vertex. -/
theorem holonomySubsetG2_of_local {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace H M] [IsManifold I ∞ M] [RiemannianBundle fun x : M => TangentSpace I x]
    [IsContMDiffRiemannianBundle I ∞ E fun x : M => TangentSpace I x]
    (hdim : Module.finrank ℝ E = 7) {ι : Type*} [Fintype ι] {U : ι → Π x : M, TangentSpace I x}
    (hU : IsParsevalFrame I U)
    (h : ∀ K : Set M, IsCompact K → ∀ δ : ℝ, 0 < δ → ∃ (M' : Type w) (_ : TopologicalSpace M')
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin 7)) M') (_ : IsManifold (𝓡 7) ∞ M')
      (_ : RiemannianBundle fun x : M' => TangentSpace (𝓡 7) x)
      (_ : IsContMDiffRiemannianBundle (𝓡 7) ∞ (EuclideanSpace ℝ (Fin 7))
        fun x : M' => TangentSpace (𝓡 7) x) (_ : T2Space M') (_ : CompactSpace M')
      (Φ : M → M') (O : Set M), IsOpen O ∧ K ⊆ O ∧ ContMDiffOn I (𝓡 7) ∞ Φ O ∧
        IsNearIsometryOn I (𝓡 7) Φ U K δ ∧ ∀ y : M', HolonomySubsetG2 y) (x : M) :
    ∃ e : EuclideanSpace ℝ (Fin 7) ≃ₗᵢ[ℝ] TangentSpace I x,
      ∀ A ∈ holonomy I x, ∃ g ∈ g2, ∀ u, A (e u) = e (g u) := by
  classical
  have hfin : FiniteDimensional ℝ (TangentSpace I x) := inferInstanceAs (FiniteDimensional ℝ E)
  have hdim' : finrank ℝ E = finrank ℝ (EuclideanSpace ℝ (Fin 7)) := by
    rw [hdim, finrank_euclideanSpace_fin]
  have h1 := fun (A : TangentSpace I x →L[ℝ] TangentSpace I x) (hA : A ∈ holonomy I x) =>
    exists_mem_holonomy_near.{w} (I' := 𝓡 7) hU hdim' hA
  choose! K C hK hxK hKC using h1
  refine exists_linearIsometryEquiv_of_forall_finset (T := TangentSpace I x)
    (F := EuclideanSpace ℝ (Fin 7)) hdim' isClosed_g2 fun s hs => ?_
  -- the compact set with the loops of the elements of `s`
  let L : Set M := {x} ∪ ⋃ A ∈ s, K A
  have hL : IsCompact L := isCompact_singleton.union (s.isCompact_biUnion fun A hA => hK A (hs hA))
  have hKL : ∀ A ∈ s, K A ⊆ L := fun A hA =>
    (subset_biUnion_of_mem (u := K) (Finset.mem_coe.2 hA)).trans subset_union_right
  have hxL : x ∈ L := Or.inl rfl
  set N : ℝ := (Fintype.card ι : ℝ) with hN
  have hδ₀ : 0 < 1 / (2 * (N ^ 2 + 1)) := by positivity
  refine exists_linearIsometryEquiv_of_forall_approx (T := TangentSpace I x)
    (F := EuclideanSpace ℝ (Fin 7)) (S := ↑s) hdim' isClosed_g2 (C₀ := N ^ 2) C hδ₀ fun δ hδ => ?_
  obtain ⟨M', _, _, _, _, _, _, _, Φ, O, hO, hLO, hΦO, hΦ, hol⟩ := h L hL δ hδ.1
  obtain ⟨e, he⟩ := hol (Φ x)
  have hδ' : N ^ 2 * δ ≤ 1 / 2 := by
    have h2 := mul_le_mul_of_nonneg_left hδ.2.le (sq_nonneg N)
    refine h2.trans ?_
    rw [mul_one_div, div_le_div_iff₀ (by positivity) two_pos]
    linarith
  refine ⟨(e.symm.toContinuousLinearEquiv : TangentSpace (𝓡 7) (Φ x) →L[ℝ] _).comp
    (mfderiv I (𝓡 7) Φ x), fun v => ?_, fun A hA => ?_⟩
  · have h3 := hΦ.abs_norm_sq_sub_le hU hxL v
    rw [← e.symm.norm_map (mfderiv I (𝓡 7) Φ x v)] at h3
    exact h3
  · obtain ⟨A', hA', hn, hA''⟩ := hKC A (hs hA) M' Φ O δ hO ((hKL A hA).trans hLO) hΦO
      (hΦ.mono (hKL A hA)) hδ'
    obtain ⟨g, hg, hge⟩ := he A' hA'
    refine ⟨g, hg, fun u => ?_, fun u v => ?_⟩
    · rw [← e.norm_map (g u), ← hge, hn, e.norm_map]
    · have h4 := hA'' v (e u)
      have h5 : ∀ (a : EuclideanSpace ℝ (Fin 7)) (b : TangentSpace (𝓡 7) (Φ x)),
          (inner ℝ a (e.symm b) : ℝ) = inner ℝ (e a) b := fun a b => by
        rw [← e.inner_map_map, e.apply_symm_apply]
      rw [hge, e.norm_map] at h4
      have h6 := h5 (g u) (mfderiv I (𝓡 7) Φ x (A v))
      have h7 := h5 u (mfderiv I (𝓡 7) Φ x v)
      rw [← h6, ← h7] at h4
      exact h4

/-- **The holonomy group of a limit lies in `G₂`**: if for every `δ > 0` there are a compact
manifold `M'` with holonomy group in `G₂` and a diffeomorphism `M → M'` that is an isometry up to
`δ`, with the first derivatives, then the holonomy group of `M` lies in `G₂`. -/
theorem exists_holonomy_subset_g2 {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 7)) M] [IsManifold (𝓡 7) ∞ M]
    [RiemannianBundle fun x : M => TangentSpace (𝓡 7) x]
    [IsContMDiffRiemannianBundle (𝓡 7) ∞ (EuclideanSpace ℝ (Fin 7))
      fun x : M => TangentSpace (𝓡 7) x] [T2Space M] {ι : Type*} [Fintype ι]
    {U : ι → Π x : M, TangentSpace (𝓡 7) x} (hU : IsParsevalFrame (𝓡 7) U)
    (h : ∀ δ : ℝ, 0 < δ → ∃ (M' : Type w) (_ : TopologicalSpace M')
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin 7)) M') (_ : IsManifold (𝓡 7) ∞ M')
      (_ : RiemannianBundle fun x : M' => TangentSpace (𝓡 7) x)
      (_ : IsContMDiffRiemannianBundle (𝓡 7) ∞ (EuclideanSpace ℝ (Fin 7))
        fun x : M' => TangentSpace (𝓡 7) x) (_ : T2Space M') (_ : CompactSpace M')
      (Φ : M ≃ₘ^∞⟮𝓡 7, 𝓡 7⟯ M'), IsNearIsometry Φ U δ ∧ ∀ y : M', HolonomySubsetG2 y) (x : M) :
    HolonomySubsetG2 x := by
  refine holonomySubsetG2_of_local.{w} finrank_euclideanSpace_fin hU (fun K _ δ hδ => ?_) x
  obtain ⟨M', i1, i2, i3, i4, i5, i6, i7, Φ, hΦ, hol⟩ := h δ hδ
  exact ⟨M', i1, i2, i3, i4, i5, i6, i7, Φ, univ, isOpen_univ, subset_univ K,
    Φ.contMDiff.contMDiffOn, hΦ.isNearIsometryOn K, hol⟩

end limit

/-! ### The fundamental group -/

/-- If a space has finite fundamental groups, so has every space homeomorphic to it. -/
theorem finite_fundamentalGroup_of_homeomorph {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (e : X ≃ₜ Y) (h : ∀ y : Y, Finite (FundamentalGroup Y y)) (x : X) :
    Finite (FundamentalGroup X x) := by
  have h1 := h (e x)
  let F := FundamentalGroupoidFunctor.equivOfHomotopyEquiv e.toHomotopyEquiv
  refine Finite.of_injective (FundamentalGroup.map e.toContinuousMap x) fun p q hpq => ?_
  have h2 : F.functor.map p.asHom = F.functor.map q.asHom := congrArg (fun a => a.asHom) hpq
  exact CategoryTheory.End.ext (F.functor.map_injective h2)

/-- A finite set that contains given families. -/
theorem exists_finset_of_families {α ι κ : Type*} [Fintype ι] [Fintype κ] (U : ι → α)
    (B : κ → α) : ∃ s : Finset α, (∀ i, U i ∈ s) ∧ (∀ p, B p ∈ s) ∧
      ∀ w ∈ s, (∃ i, U i = w) ∨ ∃ p, B p = w := by
  classical
  refine ⟨Finset.univ.image U ∪ Finset.univ.image B, fun i => ?_, fun p => ?_, fun w hw => ?_⟩
  · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ p))
  · simpa using hw

/-! ### Theorem 7.1, case (i) -/

/-- **A limit with only regular points has holonomy `G₂`.** Let `M i` be closed manifolds with
holonomy group `G₂` and volume at least `v > 0`, which converge to a compact space `X`. If all
points of `X` are regular, `X` is a closed manifold with holonomy group `G₂`, and it is
diffeomorphic to `M i` for large `i`. -/
theorem isClosedG2_of_isRegularPoint (smooth : AndersonSmooth.{w, w'} 7)
    (joyce : JoyceFundamentalGroup.{w})
    (joyce' : JoyceFundamentalGroup.{w'}) {M : ℕ → Type w} [∀ i, MetricSpace (M i)]
    [∀ i, MeasurableSpace (M i)] [∀ i, BorelSpace (M i)] (hM : ∀ i, IsClosedG2 (M i))
    {X : Type w'} [MetricSpace X] [CompactSpace X] {f : ∀ i, M i → X} {ε : ℕ → ℝ} {v : ℝ≥0∞}
    (hε : Tendsto ε atTop (𝓝 0)) (hf : ∀ i, IsApproxIsometry (ε i) (f i)) (hv0 : 0 < v)
    (hv : ∀ i, v ≤ vol 7 (M i) univ) (hX : ∀ x : X, IsRegularPoint.{w'} 7 x) :
    IsClosedG2 X ∧ ∀ᶠ i in atTop, AreDiffeomorphic 7 X (M i) := by
  classical
  have hconn : ∀ i, ConnectedSpace (M i) := fun i => (hM i).2.1
  have hXc : ConnectedSpace X := connectedSpace_of_isApproxIsometry hε hf
  have hflat : ∀ i, IsClosedRicciFlat 7 (M i) := fun i =>
    bonanTorsionFree _ (hM i).isClosedTorsionFreeG2
  obtain ⟨i1, i2, i3, i4, i5, -, hs⟩ := smooth M X f ε v hflat hε hf hv0 hv hX
  -- the diffeomorphisms
  have hdiff : ∀ᶠ i in atTop, AreDiffeomorphic 7 X (M i) := by
    filter_upwards [hs ∅ (by simp) 1 one_pos] with i hi
    obtain ⟨-, -, j1, j2, j3, j4, j5, -⟩ := hM i
    obtain ⟨Φ, -⟩ := hi
    exact ⟨i1, i2, i3, i4, i5, j1, j2, j3, j4, j5, ⟨Φ⟩⟩
  refine ⟨?_, hdiff⟩
  -- the holonomy group lies in `G₂`
  have htf : IsClosedTorsionFreeG2 X := by
    refine ⟨inferInstance, inferInstance, i1, i2, i3, i4, i5, ?_⟩
    obtain ⟨N, U, hU⟩ := exists_isParsevalFrame (𝓡 7) X
    refine exists_holonomy_subset_g2.{w} hU fun δ hδ => ?_
    obtain ⟨s, hUs, hBs, hs'⟩ := exists_finset_of_families U
      fun p : Fin N × Fin N => mlieBracket (𝓡 7) (U p.1) (U p.2)
    have hsm : ∀ W ∈ s, ContMDiff (𝓡 7) (𝓡 7).tangent ∞
        fun x => (⟨x, W x⟩ : TangentBundle (𝓡 7) X) := by
      intro W hW
      rcases hs' W hW with ⟨i, rfl⟩ | ⟨p, rfl⟩
      · exact hU.contMDiff i
      · exact fun x => contMDiffAt_mlieBracket (hU.contMDiff p.1 x) (hU.contMDiff p.2 x)
    obtain ⟨i, hi⟩ := (hs s hsm δ hδ).exists
    obtain ⟨hc, -, j1, j2, j3, j4, j5, hol⟩ := hM i
    obtain ⟨Φ, hΦ⟩ := hi
    refine ⟨M i, inferInstance, j1, j2, j3, j4, inferInstance, hc, Φ, ⟨?_, ?_, ?_⟩, fun y => ?_⟩
    · exact fun a b x => ((hΦ _ (hUs a) _ (hUs b)).1 x).le
    · exact fun a b c x => ((hΦ _ (hUs a) _ (hUs b)).2 _ (hUs c) x).le
    · exact fun a b c x => ((hΦ _ (hUs a) _ (hBs (b, c))).1 x).le
    · obtain ⟨e, he⟩ := hol y
      exact ⟨e, fun A hA => (he A).1 hA⟩
  -- the fundamental group
  obtain ⟨i, hi⟩ := hdiff.exists
  obtain ⟨Ψ⟩ := hi.nonempty_homeomorph
  exact (joyce' X htf).2 (finite_fundamentalGroup_of_homeomorph Ψ
    ((joyce _ (hM i).isClosedTorsionFreeG2).1 (hM i)))

end
