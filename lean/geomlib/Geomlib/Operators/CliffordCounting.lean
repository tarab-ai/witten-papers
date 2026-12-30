/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Operators.CliffordSectors
import Geomlib.Operators.CountingByIndex
import Geomlib.Operators.FirstOrderExamples
import Geomlib.Operators.Localisation

/-!
# The number of zero vectors, counted by the index

We consider the supercharges `D(h, m) = θ(E p - h B(z) + m L z)` of
`Geomlib.Operators.CliffordSectors`, with `B` homogeneous of degree 2. Zero vectors `F` of
`D(1, 0)` give approximate zero vectors of `D(h, 1)` for large `h`: dilate `F` to the scale
`h^(-1/3)`, where the mass term is small, and cut off at `|z| ~ 1`. Suppose that these are all the
low-energy vectors in a sector near the origin, that all the others are described by a space `V`,
and that all of them are even. Then the index of `D(h, 1)` counts them, and this gives the number of
the zero vectors of `D(1, 0)`.

## Main statements

* `CliffordModel.isSupercharge_massD`, `CliffordModel.superIndex_part_eq_sectorIndex`: `D(h, m)` is
  a supercharge for the parity, and the index in a sector is the super-index of its part.
* `CliffordModel.exists_lowEnergy_of_zero`: the approximate zero vectors; the variant
  `exists_lowEnergy_of_zero_radial` also gives the formula.
* `CliffordModel.finrank_zero_add_finrank`: `dim K + dim V = d`.
* `CliffordModel.finrank_zero_le_numEven`: only the lower bound for the number of the small
  eigenvalues.
* `LinearPMap.IsSupercharge.eventually_equiv_ker_part`, `finrank_eq_index_part`,
  `finrank_le_count_part`: the counting for supercharges in a Hilbert space and a reducing subspace.

## Examples

The examples in `Geomlib.Operators.CliffordCountingExamples` have `K = 0` or `Z = 0`. An example
with `K ≠ 0` and `Z ≠ 0` is the Witten complex on `Z = ℂ` for the superpotential
`W = h z³ / 3 + m z² / 2`, that is `W = z³ / 3 + z² / 2` for `h = m = 1`: `K` has the dimension 2,
`V = 0` and `d = 2`, for the parity for which the forms of degree 1 are even. This is by reasoning
on paper and is not checked in Lean.
-/

open Filter Topology MeasureTheory Set ContinuousLinearMap
open scoped LinearPMap ContDiff InnerProductSpace

/-! ### The index of the part of a supercharge -/

namespace LinearPMap

variable {𝕜 H K H' K' : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [NormedAddCommGroup K] [InnerProductSpace 𝕜 K] [NormedAddCommGroup H'] [InnerProductSpace 𝕜 H']
  [NormedAddCommGroup K'] [InnerProductSpace 𝕜 K']

theorem mem_range_toFun_iff {T : H →ₗ.[𝕜] K} {y : K} :
    y ∈ T.toFun.range ↔ ∃ x, (x, y) ∈ T.graph := by
  simp only [mem_graph_iff]
  exact ⟨fun ⟨x, hx⟩ => ⟨x, x, rfl, hx⟩, fun ⟨_, x, _, hx⟩ => ⟨x, hx⟩⟩

/-- Operators whose graphs correspond under linear isomorphisms have the same index. -/
theorem index_eq_of_equiv {T : H →ₗ.[𝕜] K} {T' : H' →ₗ.[𝕜] K'} (e : H ≃ₗ[𝕜] H') (f : K ≃ₗ[𝕜] K')
    (h : ∀ x y, (e x, f y) ∈ T'.graph ↔ (x, y) ∈ T.graph) : T'.index = T.index := by
  have h1 : T.ker.map (e : H →ₗ[𝕜] H') = T'.ker := by
    ext x
    rw [Submodule.mem_map_equiv, mem_ker_iff_mem_graph, mem_ker_iff_mem_graph, ← h,
      _root_.map_zero, LinearEquiv.apply_symm_apply]
  have h2 : T.toFun.range.map (f : K →ₗ[𝕜] K') = T'.toFun.range := by
    ext y
    rw [Submodule.mem_map_equiv, mem_range_toFun_iff, mem_range_toFun_iff]
    constructor
    · rintro ⟨x, hx⟩
      exact ⟨e x, by simpa using (h x _).2 hx⟩
    · rintro ⟨x, hx⟩
      exact ⟨e.symm x, (h _ _).1 (by simpa using hx)⟩
  rw [index_eq_finrank_sub, index_eq_finrank_sub, ← h1, LinearEquiv.finrank_map_eq,
    (Submodule.Quotient.equiv _ _ f h2).finrank_eq]

/-- The super-index of the part of `Q` in an invariant subspace `M` is the index of the part from
the even to the odd vectors of `M`. -/
theorem superIndex_part (γ : H →L[𝕜] H) (Q : H →ₗ.[𝕜] H) {M : Submodule 𝕜 H}
    (hM : ∀ x ∈ M, γ x ∈ M) : superIndex (γ.restrict hM) (Q.part M M) =
      (Q.part (M ⊓ γ.evenPart) (M ⊓ γ.oddPart)).index := by
  let e {N : Submodule 𝕜 H} {N' : Submodule 𝕜 M} (h : ∀ x : M, x ∈ N' ↔ (x : H) ∈ N) :
      (M ⊓ N : Submodule 𝕜 H) ≃ₗ[𝕜] N' :=
    { toFun := fun x => ⟨⟨x, x.2.1⟩, (h _).2 x.2.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun x => ⟨x.1.1, x.1.2, (h _).1 x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  refine index_eq_of_equiv (e fun x => Subtype.ext_iff) (e fun x => Subtype.ext_iff) fun x y => ?_
  rw [evenToOdd, mem_graph_part_iff, mem_graph_part_iff, mem_graph_part_iff]
  rfl

/-- **Counting by the index in a subspace** `M`, which reduces the supercharges `D n` and is
invariant under the grading. The even vectors `J n v` are asymptotically isometric in `v` with
`D n (J n v) → 0`, and every sequence of unit vectors in `M` with `D n ψ_n → 0` is, along a
subsequence, asymptotic to some `J n v`. If `L` has finite dimension or the index is bounded, then
for large `n` the dimension of `L` is the index, the zero vectors of `D n` in `M` are even, and
`J n` followed by the projection to them is an isomorphism `e`. -/
theorem IsSupercharge.eventually_equiv_ker_part [CompleteSpace H] {γ : H →L[𝕜] H}
    {D : ℕ → H →ₗ.[𝕜] H} {M : Submodule 𝕜 H} [CompleteSpace M]
    (h : ∀ n, IsSupercharge γ (D n)) (hr : ∀ n, (D n).Reduces M M) (hM : ∀ x ∈ M, γ x ∈ M)
    (hc : ∀ n, ((D n).part M M).HasCompactEmbedding)
    {L : Type*} [NormedAddCommGroup L] [InnerProductSpace 𝕜 L] (J : ℕ → L →ₗ[𝕜] H)
    (hJ : ∀ n v, J n v ∈ M ⊓ γ.evenPart) (h1 : ∀ v, Tendsto (fun n => ‖J n v‖) atTop (𝓝 ‖v‖))
    (h2 : ∀ v, ∃ w : ℕ → H, (∀ n, (J n v, w n) ∈ (D n).graph) ∧ Tendsto w atTop (𝓝 0))
    (h3 : ∀ φ : ℕ → ℕ, StrictMono φ → ∀ ψ w : ℕ → H, (∀ k, ψ k ∈ M) → (∀ k, ‖ψ k‖ = 1) →
      (∀ k, (ψ k, w k) ∈ (D (φ k)).graph) → Tendsto w atTop (𝓝 0) →
        ∃ j : ℕ → ℕ, StrictMono j ∧ ∃ v,
          Tendsto (fun k => ‖ψ (j k) - J (φ (j k)) v‖) atTop (𝓝 0))
    (hfin : FiniteDimensional 𝕜 L ∨
      ∃ d : ℤ, ∀ n, ((D n).part (M ⊓ γ.evenPart) (M ⊓ γ.oddPart)).index ≤ d) :
    FiniteDimensional 𝕜 L ∧ ∀ᶠ n in atTop,
      ((D n).part (M ⊓ γ.evenPart) (M ⊓ γ.oddPart)).index = Module.finrank 𝕜 L ∧
        (D n).ker ⊓ M ≤ γ.evenPart ∧ ∃ e : L ≃ₗ[𝕜] ((D n).ker ⊓ M : Submodule 𝕜 H),
          ∀ v, ∀ x ∈ (D n).ker ⊓ M, ⟪x, J n v - e v⟫_𝕜 = 0 := by
  let Q (n : ℕ) : M →ₗ.[𝕜] M := (D n).part M M
  have hQ (n : ℕ) (u : (Q n).domain) : (((u : M) : H), ((Q n u : M) : H)) ∈ (D n).graph :=
    mem_graph_part_iff.1 (LinearPMap.mem_graph _ u)
  have hdom (n : ℕ) (v : L) : J n v ∈ (D n).domain := by
    obtain ⟨w, hw, -⟩ := h2 v
    exact mem_domain_of_mem_graph (hw n)
  let J' (n : ℕ) : L →ₗ[𝕜] (Q n).domain :=
    LinearMap.codRestrict _ (LinearMap.codRestrict M (J n) fun v => (hJ n v).1) fun v =>
      (hr n).mem_domain_part_iff.2 (hdom n v)
  have hJ' (n : ℕ) (v : L) : ((J' n v : M) : H) = J n v := rfl
  -- a low-energy sequence of the operators `Q n`
  have hlow (φ : ℕ → ℕ) (hφ : StrictMono φ) (v : ∀ k, (Q (φ k)).domain)
      (hv : ∀ k, ‖(v k : M)‖ = 1) (hv' : Tendsto (fun k => ‖Q (φ k) (v k)‖) atTop (𝓝 0)) :
      ∃ j : ℕ → ℕ, StrictMono j ∧ ∃ x : L,
        Tendsto (fun k => ‖(v (j k) : M) - J' (φ (j k)) x‖) atTop (𝓝 0) :=
    h3 φ hφ (fun k => (v k : M)) (fun k => (Q (φ k) (v k) : M)) (fun k => (v k : M).2) hv
      (fun k => hQ _ _) (tendsto_zero_iff_norm_tendsto_zero.2 hv')
  have hker (n : ℕ) (x : M) : x ∈ (Q n).ker ↔ (x : H) ∈ (D n).ker := mem_ker_part_iff
  have key := eventually_equiv_ker (Q := Q) (γ := γ.restrict hM)
    (fun n => (h n).part (hr n) hM) hc J' (fun n v => Subtype.ext (hJ n v).2) h1 (fun v => ?_)
    (fun φ hφ v hv1 hv2 hv3 => ?_) (fun φ hφ v hv1 _ hv3 => hlow φ hφ v hv1 hv3)
    (hfin.imp_right fun ⟨d, hd⟩ => ⟨d, fun n => (superIndex_part γ (D n) hM).le.trans (hd n)⟩)
  · refine ⟨key.1, key.2.mono fun n ⟨hn, hn1, e, he⟩ => ⟨?_, ?_, ?_⟩⟩
    · rw [← superIndex_part γ (D n) hM]
      exact hn
    · exact fun x hx => congrArg Subtype.val (hn1 ((hker n ⟨x, hx.2⟩).2 hx.1))
    · let f : (Q n).ker ≃ₗ[𝕜] ((D n).ker ⊓ M : Submodule 𝕜 H) :=
        { toFun := fun x => ⟨x.1, (hker n _).1 x.2, x.1.2⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl
          invFun := fun x => ⟨⟨x, x.2.2⟩, (hker n _).2 x.2.1⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      exact ⟨e.trans f, fun v x hx => he v ⟨x, hx.2⟩ ((hker n _).2 hx.1)⟩
  · obtain ⟨w, hw, hw'⟩ := h2 v
    refine (tendsto_zero_iff_norm_tendsto_zero.1 hw').congr fun n => ?_
    exact congrArg norm ((D n).mem_graph_snd_inj (hw n) (hQ n _) rfl)
  · -- an odd unit vector has at least the distance one from the even vectors
    obtain ⟨j, -, x, hx⟩ := hlow φ hφ v hv1 hv3
    refine absurd (ge_of_tendsto' hx fun k => ?_) (not_le.2 one_pos)
    set a : H := ((v (j k) : M) : H)
    have ha : a ∈ γ.evenPartᗮ := by
      rw [(h 0).isGrading.orthogonal_evenPart]
      exact congrArg Subtype.val (hv2 (j k))
    have h6 : ⟪a, a - J (φ (j k)) x⟫_𝕜 = 1 := by
      rw [inner_sub_right, inner_eq_zero_symm.1 (ha _ (hJ _ x).2), sub_zero,
        inner_self_eq_norm_sq_to_K, show ‖a‖ = 1 from hv1 (j k)]
      simp
    calc (1 : ℝ) = ‖⟪a, a - J (φ (j k)) x⟫_𝕜‖ := by rw [h6, norm_one]
      _ ≤ ‖a‖ * ‖a - J (φ (j k)) x‖ := norm_inner_le_norm _ _
      _ = _ := by rw [show ‖a‖ = 1 from hv1 (j k), one_mul]; rfl

/-- **Counting by the index in a subspace** `M`, which reduces the supercharges `D n` and is
invariant under the grading. The even vectors `J n v` are asymptotically isometric in `v` with
`D n (J n v) → 0`, and every sequence of unit vectors in `M` with `D n ψ_n → 0` is, along a
subsequence, asymptotic to some `J n v`. Then the dimension of `L` is the index. -/
theorem IsSupercharge.finrank_eq_index_part [CompleteSpace H] {γ : H →L[𝕜] H}
    {D : ℕ → H →ₗ.[𝕜] H} {M : Submodule 𝕜 H} [CompleteSpace M] {d : ℤ}
    (h : ∀ n, IsSupercharge γ (D n)) (hr : ∀ n, (D n).Reduces M M) (hM : ∀ x ∈ M, γ x ∈ M)
    (hc : ∀ n, ((D n).part M M).HasCompactEmbedding)
    (hd : ∀ n, ((D n).part (M ⊓ γ.evenPart) (M ⊓ γ.oddPart)).index = d)
    {L : Type*} [NormedAddCommGroup L] [InnerProductSpace 𝕜 L] (J : ℕ → L →ₗ[𝕜] H)
    (hJ : ∀ n v, J n v ∈ M ⊓ γ.evenPart) (h1 : ∀ v, Tendsto (fun n => ‖J n v‖) atTop (𝓝 ‖v‖))
    (h2 : ∀ v, ∃ w : ℕ → H, (∀ n, (J n v, w n) ∈ (D n).graph) ∧ Tendsto w atTop (𝓝 0))
    (h3 : ∀ φ : ℕ → ℕ, StrictMono φ → ∀ ψ w : ℕ → H, (∀ k, ψ k ∈ M) → (∀ k, ‖ψ k‖ = 1) →
      (∀ k, (ψ k, w k) ∈ (D (φ k)).graph) → Tendsto w atTop (𝓝 0) →
        ∃ j : ℕ → ℕ, StrictMono j ∧ ∃ v,
          Tendsto (fun k => ‖ψ (j k) - J (φ (j k)) v‖) atTop (𝓝 0)) :
    FiniteDimensional 𝕜 L ∧ (Module.finrank 𝕜 L : ℤ) = d := by
  obtain ⟨hfin, hev⟩ := eventually_equiv_ker_part h hr hM hc J hJ h1 h2 h3
    (.inr ⟨d, fun n => (hd n).le⟩)
  obtain ⟨n, hn, -⟩ := hev.exists
  exact ⟨hfin, by rw [← hn, hd]⟩

/-- The lower bound for the number of the even eigenvalues in a subspace `M`: even vectors `J a v`
which are asymptotically isometric in `v` with `D a (J a v) → 0`. -/
theorem IsSupercharge.finrank_le_count_part [CompleteSpace H] {γ : H →L[𝕜] H} {α : Type*}
    {l : Filter α} {D : α → H →ₗ.[𝕜] H} {M : Submodule 𝕜 H} [CompleteSpace M]
    (h : ∀ a, IsSupercharge γ (D a)) (hr : ∀ a, (D a).Reduces M M)
    {L : Type*} [NormedAddCommGroup L] [InnerProductSpace 𝕜 L] [FiniteDimensional 𝕜 L]
    (J : α → L →ₗ[𝕜] H) (hJ : ∀ a v, J a v ∈ M ⊓ γ.evenPart)
    (hJ' : ∀ᶠ a in l, ∀ v, J a v ∈ (D a).domain) (h1 : ∀ v, Tendsto (fun a => ‖J a v‖) l (𝓝 ‖v‖))
    (h2 : ∀ v, ∃ w : α → H, (∀ᶠ a in l, (J a v, w a) ∈ (D a).graph) ∧ Tendsto w l (𝓝 0))
    {E : ℝ} (hE : 0 < E) : ∀ᶠ a in l, (Module.finrank 𝕜 L : ℕ∞) ≤
      ((D a).part (M ⊓ γ.evenPart) (M ⊓ γ.oddPart)).count E := by
  classical
  have hdom {a : α} {x : H} (hx : x ∈ M ⊓ γ.evenPart) (hx' : x ∈ (D a).domain) :
      (⟨x, hx⟩ : (M ⊓ γ.evenPart : Submodule 𝕜 H)) ∈
        ((D a).part (M ⊓ γ.evenPart) (M ⊓ γ.oddPart)).domain :=
    mem_domain_part_iff.2 ⟨hx', (hr a).apply_mem (x := ⟨x, hx'⟩) hx.1,
      (h a).reduces.apply_mem (x := ⟨x, hx'⟩) hx.2⟩
  let J' (a : α) : L →ₗ[𝕜] ((D a).part (M ⊓ γ.evenPart) (M ⊓ γ.oddPart)).domain :=
    if ha : ∀ v, J a v ∈ (D a).domain then
      LinearMap.codRestrict _ (LinearMap.codRestrict _ (J a) (hJ a)) fun v => hdom (hJ a v) (ha v)
    else 0
  have h3 {a : α} (ha : ∀ v, J a v ∈ (D a).domain) (v : L) :
      ((J' a v : (M ⊓ γ.evenPart : Submodule 𝕜 H)) : H) = J a v := by
    simp only [J', dite_eq_left ha]
    rfl
  refine eventually_finrank_le_count J' (fun v => (h1 v).congr' ?_) (fun v => ?_) hE
  · filter_upwards [hJ'] with a ha
    exact congrArg norm (h3 ha v).symm
  · obtain ⟨w, hw, hw'⟩ := h2 v
    refine (tendsto_zero_iff_norm_tendsto_zero.1 hw').congr' ?_
    filter_upwards [hJ', hw] with a ha hwa
    exact congrArg norm ((D a).mem_graph_snd_inj hwa
      (mem_graph_part_iff.1 (LinearPMap.mem_graph _ (J' a v))) (h3 ha v).symm)

end LinearPMap

namespace CliffordModel

variable {Z Θ S : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]
  [MeasurableSpace Z] [BorelSpace Z] [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ]
  [FiniteDimensional ℝ Θ] [NormedAddCommGroup S] [InnerProductSpace ℂ S] [FiniteDimensional ℂ S]
  {θ : Θ →ₗ[ℝ] S →L[ℂ] S} {E : Z →L[ℝ] Θ} {B : Z → Θ} {L : Z →L[ℝ] Θ} {P : S →L[ℂ] S}
  {M K : Submodule ℂ (States Z S)}

/-! ### The supercharges -/

omit [FiniteDimensional ℝ Θ] [FiniteDimensional ℂ S] in
theorem IsParity.isGrading (hP : IsParity θ P) :
    (P.compLpL 2 volume : States Z S →L[ℂ] States Z S).IsGrading where
  isSymmetric u v := by
    have h1 := P.coeFn_compLpL (μ := (volume : Measure Z)) u
    have h2 := P.coeFn_compLpL (μ := (volume : Measure Z)) v
    change ⟪P.compLpL 2 volume u, v⟫_ℂ = ⟪u, P.compLpL 2 volume v⟫_ℂ
    rw [L2.inner_def, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [h1, h2] with z h1 h2
    rw [h1, h2, hP.symm]
  apply_apply u := by
    have h1 := P.coeFn_compLpL (μ := (volume : Measure Z)) u
    have h2 := P.coeFn_compLpL (μ := (volume : Measure Z)) (P.compLpL 2 volume u)
    refine Lp.ext ?_
    filter_upwards [h1, h2] with z h1 h2
    rw [h2, h1, hP.sq]

omit [FiniteDimensional ℂ S] in
theorem isLocallyBounded_massD (hB : Continuous B) (h m : ℝ) :
    (massD θ E B L h m).IsLocallyBounded (volume : Measure Z) :=
  isLocallyBounded_superOp E volume (by fun_prop)

omit [FiniteDimensional ℂ S] in
theorem mem_evenStates_iff {ψ : States Z S} :
    ψ ∈ evenStates P ↔ ∀ᵐ z, P (ψ z) = ψ z := by
  have h1 := P.coeFn_compLpL (μ := (volume : Measure Z)) ψ
  refine (Lp.ext_iff (f := P.compLpL 2 volume ψ) (g := ψ)).trans ?_
  exact ⟨fun h => h1.symm.trans h, fun h => h1.trans h⟩

omit [FiniteDimensional ℝ Θ] [FiniteDimensional ℂ S] [MeasurableSpace Z] [BorelSpace Z] in
/-- The parity anticommutes with `D(h, m)`. -/
theorem apply_parity (hP : IsParity θ P) {h m : ℝ} {φ : Z → S} {z : Z}
    (hφ : DifferentiableAt ℝ φ z) : (massD θ E B L h m).apply (fun z => P (φ z)) z =
      -P ((massD θ E B L h m).apply φ z) := by
  have h1 : fderiv ℝ (fun z => P (φ z)) z = (P.restrictScalars ℝ) ∘L fderiv ℝ φ z :=
    ((P.restrictScalars ℝ).hasFDerivAt.comp z hφ.hasFDerivAt).fderiv
  rw [massD, superOp_apply _ _ _ (stdOrthonormalBasis ℝ Z),
    superOp_apply _ _ _ (stdOrthonormalBasis ℝ Z), h1]
  simp only [ContinuousLinearMap.comp_apply, coe_restrictScalars', P.map_add, P.map_neg,
    P.map_smul, map_sum P, hP.anti, Finset.sum_neg_distrib, smul_neg, neg_neg]
  rw [neg_add, neg_neg]

/-- `D(h, m)` is a supercharge for the parity. -/
theorem isSupercharge_massD (hθ : IsCliffordRep θ) (hB : Continuous B) (hP : IsParity θ P)
    (h m : ℝ) : LinearPMap.IsSupercharge (P.compLpL 2 volume)
      ((massD θ E B L h m).closedOp (volume : Measure Z)) := by
  have := FiniteDimensional.completeSpace ℂ S
  have hD := isLocallyBounded_massD (θ := θ) (E := E) (L := L) hB h m
  have key {u w : States Z S} (huw : (u, w) ∈ ((massD θ E B L h m).closedOp volume).graph) :
      (P.compLpL 2 volume u, -P.compLpL 2 volume w) ∈
        ((massD θ E B L h m).closedOp volume).graph := by
    refine (FirstOrder.mem_graph_closedOp_iff hD).2 fun φ hφ hc => ?_
    have h1 := (FirstOrder.mem_graph_closedOp_iff hD).1 huw (fun z => P (φ z))
      ((P.contDiff.restrict_scalars ℝ).comp hφ)
      (hc.mono' fun z hz => subset_tsupport _ fun h' => hz (by simp [h']))
    rw [show (massD θ E B L h m).formalAdjoint = massD θ E B L h m from
      superOp_formalAdjoint E hθ] at h1 ⊢
    have h2 (z : Z) : ⟪(massD θ E B L h m).apply (fun z => P (φ z)) z, u z⟫_ℂ =
        -⟪(massD θ E B L h m).apply φ z, P (u z)⟫_ℂ := by
      rw [apply_parity hP (hφ.differentiable (by simp) z), inner_neg_left, hP.symm]
    simp only [h2, integral_neg] at h1
    have h3 : ∫ z, ⟪φ z, (-P.compLpL 2 volume w : States Z S) z⟫_ℂ = -∫ z, ⟪P (φ z), w z⟫_ℂ := by
      rw [← integral_neg]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_neg (P.compLpL 2 volume w), P.coeFn_compLpL w] with z h3 h4
      rw [h3, Pi.neg_apply, h4, inner_neg_right, hP.symm]
    rw [h3, h1, neg_neg]
    exact integral_congr_ae ((P.coeFn_compLpL u).mono fun z hz => by simp only [hz])
  refine ⟨hP.isGrading, isSelfAdjoint_massD hθ hB h m, fun hx => ?_, fun x => ?_⟩
  · obtain ⟨u, hu, -⟩ := (LinearPMap.mem_graph_iff _).1
      (key (LinearPMap.mem_graph _ ⟨_, hx⟩))
    exact (congrArg (· ∈ ((massD θ E B L h m).closedOp volume).domain) hu).mp u.2
  · obtain ⟨u, hu, hu'⟩ := (LinearPMap.mem_graph_iff _).1 (key (LinearPMap.mem_graph _ x))
    exact (congrArg _ (Subtype.ext hu.symm)).trans hu'

omit [FiniteDimensional ℂ S] in
/-- The index in a sector is the super-index of the part of `D(h, m)`. -/
theorem superIndex_part_eq_sectorIndex (D : FirstOrder ℂ Z S S)
    (hM : ∀ ψ ∈ M, P.compLpL 2 volume ψ ∈ M) :
    LinearPMap.superIndex ((P.compLpL 2 volume).restrict hM) ((D.closedOp volume).part M M) =
      sectorIndex P M D :=
  LinearPMap.superIndex_part _ _ hM

/-! ### Functions at the scale `h^(-1/3)` -/

omit [FiniteDimensional ℂ S] in
theorem coeFn_toScale {h : ℝ} (hh : 0 < h) (u : States Z S) : toScale h u =ᵐ[volume]
    fun z => ((√(|h ^ (1 / 3 : ℝ)| ^ Module.finrank ℝ Z) : ℝ) : ℂ) • u (h ^ (1 / 3 : ℝ) • z) := by
  rw [toScale, dite_eq_left hh]
  exact Lp.coeFn_dilation (Real.rpow_pos_of_pos hh _).ne' u

omit [FiniteDimensional ℂ S] in
theorem toScale_mem_evenStates {ψ : States Z S} (hψ : ψ ∈ evenStates P) (h : ℝ) :
    toScale h ψ ∈ evenStates P := by
  rcases le_or_gt h 0 with hh | hh
  · rwa [toScale, dite_eq_right hh.not_gt]
  · refine mem_evenStates_iff.2 ?_
    filter_upwards [coeFn_toScale hh ψ, (Measure.quasiMeasurePreserving_smul volume
      (Real.rpow_pos_of_pos hh (1 / 3)).ne').ae (mem_evenStates_iff.1 hψ)] with z h1 h2
    rw [h1, map_smul, h2]

theorem tendsto_scale : Tendsto (fun h : ℝ => (h ^ (1 / 3 : ℝ))⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (tendsto_rpow_atTop (by norm_num))

omit [FiniteDimensional ℂ S] in
/-- Bounded continuous multiplication operators which vanish at the origin are small on functions
at the scale `h^(-1/3)`. -/
theorem tendsto_multLp_toScale {g : Z → S →L[ℂ] S} (hg : MemLp g ⊤ volume) (hc : Continuous g)
    {C : ℝ} (hC : ∀ z, ‖g z‖ ≤ C) (h0 : g 0 = 0) (F : States Z S) :
    Tendsto (fun h => ‖multLp g hg (toScale h F)‖) atTop (𝓝 0) := by
  have hgc (r : ℝ) : Continuous fun z => g (r • z) := hc.comp (continuous_const_smul r)
  have hg' (r : ℝ) : MemLp (fun z => g (r • z)) ⊤ volume :=
    memLp_top_of_bound (hgc r).aestronglyMeasurable C (.of_forall fun z => hC _)
  -- the dilation in front
  have h1 : ∀ᶠ h : ℝ in atTop, ‖multLp g hg (toScale h F)‖ ^ 2 =
      ∫ z, ‖g ((h ^ (1 / 3 : ℝ))⁻¹ • z) (F z)‖ ^ 2 := by
    filter_upwards [eventually_gt_atTop 0] with h hh
    have hr : h ^ (1 / 3 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hh _).ne'
    set G : States Z S := multLp _ (hg' (h ^ (1 / 3 : ℝ))⁻¹) F
    have h2 : multLp g hg (toScale h F) = toScale h G := by
      refine Lp.ext ?_
      filter_upwards [coeFn_multLp hg (toScale h F), coeFn_toScale hh F, coeFn_toScale hh G,
        (Measure.quasiMeasurePreserving_smul volume hr).ae (coeFn_multLp (hg' _) F)]
        with z h2 h3 h4 h5
      rw [h2, h3, h4, h5, map_smul, inv_smul_smul₀ hr]
    rw [h2, LinearIsometryEquiv.norm_map, ← Lp.integral_norm_sq_eq]
    refine integral_congr_ae ((coeFn_multLp (hg' (h ^ (1 / 3 : ℝ))⁻¹) F).mono fun z hz => ?_)
    exact congrArg (fun x : S => ‖x‖ ^ 2) hz
  have h2 : Tendsto (fun h : ℝ => ∫ z, ‖g ((h ^ (1 / 3 : ℝ))⁻¹ • z) (F z)‖ ^ 2) atTop (𝓝 0) := by
    have h3 : Integrable fun z => C ^ 2 * ‖F z‖ ^ 2 :=
      ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable F)).1 (Lp.memLp F)).const_mul _
    have h4 (h : ℝ) : AEStronglyMeasurable
        (fun z => ‖g ((h ^ (1 / 3 : ℝ))⁻¹ • z) (F z)‖ ^ 2) volume :=
      (memLp_mult (hg' _) (Lp.memLp F)).aestronglyMeasurable.norm.pow 2
    have h5 (h : ℝ) (z : Z) : ‖‖g ((h ^ (1 / 3 : ℝ))⁻¹ • z) (F z)‖ ^ 2‖ ≤ C ^ 2 * ‖F z‖ ^ 2 := by
      rw [Real.norm_of_nonneg (by positivity), ← mul_pow]
      gcongr
      exact ContinuousLinearMap.le_of_opNorm_le _ (hC _) _
    have h6 (z : Z) : Tendsto (fun h : ℝ => ‖g ((h ^ (1 / 3 : ℝ))⁻¹ • z) (F z)‖ ^ 2) atTop
        (𝓝 0) := by
      have h7 : Tendsto (fun h : ℝ => (h ^ (1 / 3 : ℝ))⁻¹ • z) atTop (𝓝 0) := by
        simpa using tendsto_scale.smul_const z
      have h8 : Tendsto (fun h : ℝ => g ((h ^ (1 / 3 : ℝ))⁻¹ • z)) atTop (𝓝 0) :=
        (hc.tendsto' 0 0 h0).comp h7
      simpa using (((ContinuousLinearMap.apply ℂ S (F z)).continuous.tendsto _).comp h8).norm.pow 2
    have h7 := tendsto_integral_filter_of_dominated_convergence (fun z => C ^ 2 * ‖F z‖ ^ 2)
      (.of_forall h4) (.of_forall fun h => .of_forall (h5 h)) h3 (.of_forall h6)
    rwa [integral_zero] at h7
  have h3 := (h2.congr' (h1.mono fun h hh => hh.symm)).sqrt
  simpa [Real.sqrt_sq (norm_nonneg _)] using h3

/-- `B(r z) = r² B(z)`: the dilation maps zero vectors of `D(1, 0)` to zero vectors of
`D(h, 0)`. -/
theorem toScale_mem_graph (hθ : IsCliffordRep θ) (hB : Continuous B)
    (hB2 : ∀ (r : ℝ) z, B (r • z) = r ^ 2 • B z) {h : ℝ} (hh : 0 < h) {F : States Z S}
    (hF : (F, 0) ∈ ((massD θ E B L 1 0).closedOp volume).graph) :
    (toScale h F, 0) ∈ ((massD θ E B L h 0).closedOp volume).graph := by
  set r := h ^ (1 / 3 : ℝ) with hr'
  have hr : 0 < r := Real.rpow_pos_of_pos hh _
  have hr3 : h = r ^ 3 := by
    rw [hr', ← Real.rpow_natCast, ← Real.rpow_mul hh.le]
    norm_num
  have hD := isLocallyBounded_massD (θ := θ) (E := E) (L := L) hB
  -- the dilation of `D(h, 0)` is `r D(1, 0)`
  have h1 : (massD θ E B L h 0).dilate r = superOp θ (r • E) fun z => -(r • B z) := by
    refine congrArg₂ FirstOrder.mk ?_ (funext fun z => ?_)
    · refine ContinuousLinearMap.ext fun T => ?_
      change (r : ℂ) • (superOp θ E _).symbol T = (superOp θ (r • E) fun z => -(r • B z)).symbol T
      rw [FirstOrder.symbol_eq_sum_symbolVec (stdOrthonormalBasis ℝ Z),
        FirstOrder.symbol_eq_sum_symbolVec (stdOrthonormalBasis ℝ Z), Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [symbolVec_superOp, symbolVec_superOp, _root_.smul_apply, _root_.smul_apply,
        _root_.smul_apply, map_smul, _root_.smul_apply, smul_comm, Complex.coe_smul]
    · change θ (-(h • B (r⁻¹ • z)) + (0 : ℝ) • L (r⁻¹ • z)) = θ (-(r • B z))
      rw [zero_smul, add_zero, hB2, smul_smul, hr3]
      congr 3
      field_simp
  have h2 (φ : Z → S) (z : Z) : (superOp θ (r • E) fun z => -(r • B z)).apply φ z =
      (r : ℂ) • (massD θ E B L 1 0).apply φ z := by
    rw [massD, superOp_apply _ _ _ (stdOrthonormalBasis ℝ Z),
      superOp_apply _ _ _ (stdOrthonormalBasis ℝ Z)]
    simp only [_root_.smul_apply, map_smul, map_neg, one_smul, zero_smul, add_zero, neg_apply,
      smul_add, smul_neg, ← Finset.smul_sum, Complex.coe_smul, smul_comm Complex.I]
  rw [toScale, dite_eq_left hh, ← map_zero (Lp.dilation (𝕜 := ℂ) S volume hr.ne')]
  refine (FirstOrder.dilation_mem_graph_closedOp_iff (hD h 0) hr.ne').2 ?_
  rw [h1, FirstOrder.mem_graph_closedOp_iff (isLocallyBounded_superOp _ volume (by fun_prop))]
  intro φ hφ hc
  have h3 := (FirstOrder.mem_graph_closedOp_iff (hD 1 0)).1 hF φ hφ hc
  rw [show (massD θ E B L 1 0).formalAdjoint = massD θ E B L 1 0 from
    superOp_formalAdjoint E hθ] at h3
  rw [superOp_formalAdjoint _ hθ]
  have h4 : ∫ z, ⟪φ z, (0 : States Z S) z⟫_ℂ = 0 :=
    integral_eq_zero_of_ae ((Lp.coeFn_zero S 2 volume).mono fun z hz => by
      simp only [hz, Pi.zero_apply, inner_zero_right])
  simp only [h2, inner_smul_left, integral_const_mul]
  rw [← h3, h4, mul_zero]

/-- The cut-off function on the line, `1` for `|s| ≤ 1` and `0` for `|s| ≥ 2`. -/
private noncomputable def bump (s : ℝ) : ℝ := Real.smoothTransition (2 - s ^ 2)

omit [FiniteDimensional ℝ Z] [MeasurableSpace Z] [BorelSpace Z] in
private theorem contDiff_bump_norm : ContDiff ℝ ∞ fun z : Z => bump ‖z‖ :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_norm_sq ℝ))

private theorem continuous_bump : Continuous bump :=
  Real.smoothTransition.continuous.comp (by fun_prop)

private theorem bump_mem (s : ℝ) : bump s ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

private theorem bump_zero : bump 0 = 1 := Real.smoothTransition.one_of_one_le (by norm_num)

private theorem hasCompactSupport_bump : HasCompactSupport bump :=
  .intro (isCompact_closedBall (0 : ℝ) 2) fun s hs => by
    rw [mem_closedBall_zero_iff, Real.norm_eq_abs, not_le] at hs
    refine Real.smoothTransition.zero_of_nonpos ?_
    have := (sq_lt_sq₀ (by norm_num) (abs_nonneg s)).2 hs
    rw [sq_abs] at this
    linarith

omit [MeasurableSpace Z] [BorelSpace Z] in
private theorem hasCompactSupport_bump_norm : HasCompactSupport fun z : Z => bump ‖z‖ :=
  .intro (isCompact_closedBall (0 : Z) 2) fun z hz => by
    rw [mem_closedBall_zero_iff, not_le] at hz
    refine Real.smoothTransition.zero_of_nonpos ?_
    have := (sq_lt_sq₀ (by norm_num) (norm_nonneg z)).2 hz
    linarith

/-- The mass term is a bounded perturbation on functions `u` with `θ(L z) u ∈ L²`. -/
theorem mass_mem_graph (hθ : IsCliffordRep θ) (hB : Continuous B) {h : ℝ} {u w w' : States Z S}
    (hu : (u, w) ∈ ((massD θ E B L h 0).closedOp volume).graph)
    (hw' : w' =ᵐ[volume] fun z => θ (L z) (u z)) :
    (u, w + w') ∈ ((massD θ E B L h 1).closedOp volume).graph := by
  have := FiniteDimensional.completeSpace ℂ S
  set D' := superOp θ (0 : Z →L[ℝ] Θ) L with hD
  have hD' : D'.IsLocallyBounded volume := isLocallyBounded_superOp 0 volume L.continuous
  have h1 : massD θ E B L h 1 = massD θ E B L h 0 + D' := by
    have h2 : D'.symbol = 0 := by
      refine ContinuousLinearMap.ext fun T => ?_
      rw [FirstOrder.symbol_eq_sum_symbolVec (stdOrthonormalBasis ℝ Z)]
      simp [D', symbolVec_superOp]
    refine congrArg₂ FirstOrder.mk ?_ (funext fun z => ?_)
    · rw [h2, add_zero]
      rfl
    · change θ (-(h • B z) + (1 : ℝ) • L z) = θ (-(h • B z) + (0 : ℝ) • L z) + θ (L z)
      rw [← map_add, one_smul, zero_smul, add_zero]
  rw [h1]
  refine FirstOrder.add_mem_graph_closedOp (isLocallyBounded_massD hB h 0) hD' hu ?_
  refine (FirstOrder.mem_graph_closedOp_iff hD').2 fun φ _ _ => ?_
  refine integral_congr_ae (hw'.mono fun z hz => ?_)
  simp only [hz, hD, superOp_formalAdjoint _ hθ, superOp_apply _ _ _ (stdOrthonormalBasis ℝ Z)]
  simp [hθ.inner_left]

/-- **Zero vectors of the model without mass give low-energy vectors.** If `B` is homogeneous of
degree 2, there are linear maps `J_h` on the zero space of `D(1, 0)`: dilation by `h^(1/3)` and a
fixed radial cut-off. They are asymptotically equal to the dilation, `D(h, 1) J_h F → 0`, and they
preserve every sector and the parity. The function `χ` is the cut-off. -/
theorem exists_lowEnergy_of_zero_radial (hθ : IsCliffordRep θ) (hB : Continuous B)
    (hB2 : ∀ (r : ℝ) z, B (r • z) = r ^ 2 • B z) :
    ∃ (χ : ℝ → ℝ) (J : ℝ → ((massD θ E B L 1 0).closedOp volume).ker →ₗ[ℂ] States Z S),
      (∀ (h : ℝ) F, J h F =ᵐ[volume] fun z => χ ‖z‖ • toScale h F.1 z) ∧
      (∀ F, Tendsto (fun h => ‖J h F - toScale h F.1‖) atTop (𝓝 0)) ∧
      (∀ F, ∃ w : ℝ → States Z S, (∀ h, 0 < h →
        (J h F, w h) ∈ ((massD θ E B L h 1).closedOp volume).graph) ∧ Tendsto w atTop (𝓝 0)) ∧
      (∀ (P : S →L[ℂ] S) h F, F.1 ∈ evenStates P → J h F ∈ evenStates P) ∧
      ∀ P M, IsSector θ E B L P M → ∀ h F, F.1 ∈ M → J h F ∈ M := by
  have := FiniteDimensional.completeSpace ℂ S
  set cut : Z → ℝ := fun z => bump ‖z‖
  have hcut : ContDiff ℝ ∞ cut := contDiff_bump_norm
  have hcutc : HasCompactSupport cut := hasCompactSupport_bump_norm
  have hcut0 : cut 0 = 1 := by simp only [cut, norm_zero, bump_zero]
  have hb : MemLp cut ⊤ volume := hcut.continuous.memLp_of_hasCompactSupport hcutc
  obtain ⟨C, hC⟩ := hcut.lipschitzWith_of_hasCompactSupport hcutc (by simp)
  set D₀ := massD θ E B L 1 0
  let J (h : ℝ) : D₀.closedOp volume |>.ker →ₗ[ℂ] States Z S :=
    (smulLp ℂ cut hb).toLinearMap ∘ₗ (toScale h).toLinearEquiv.toLinearMap ∘ₗ Submodule.subtype _
  have hJ (h : ℝ) (F) : J h F = smulLp ℂ cut hb (toScale h F.1) := rfl
  refine ⟨bump, J, fun h F => coeFn_smulLp ℂ hb (toScale h F.1), fun F => ?_, fun F => ?_,
    fun P h F hF => ?_, fun P M hM h F hF => ?_⟩
  · -- the cut-off is `1` near the origin
    set g : Z → S →L[ℂ] S := fun z => ((cut z - 1 : ℝ) : ℂ) • ContinuousLinearMap.id ℂ S
    have hg : Continuous g := by fun_prop
    have hgC (z : Z) : ‖g z‖ ≤ 1 := by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
      refine (mul_le_of_le_one_right (abs_nonneg _) ContinuousLinearMap.norm_id_le).trans ?_
      obtain ⟨h1, h2⟩ := bump_mem ‖z‖
      rw [abs_le]
      constructor <;> linarith
    have hg' : MemLp g ⊤ volume := memLp_top_of_bound hg.aestronglyMeasurable 1 (.of_forall hgC)
    refine (tendsto_multLp_toScale hg' hg hgC (by simp [g, hcut0]) F.1).congr fun h => ?_
    congr 1
    refine Lp.ext ?_
    rw [hJ]
    filter_upwards [coeFn_multLp hg' (toScale h F.1), coeFn_smulLp ℂ hb (toScale h F.1),
      Lp.coeFn_sub (smulLp ℂ cut hb (toScale h F.1)) (toScale h F.1)] with z h1 h2 h3
    rw [h1, h3, Pi.sub_apply, h2, _root_.smul_apply, id_apply, Complex.coe_smul, sub_smul,
      one_smul]
  · -- the terms with the derivative of the cut-off and with the mass vanish at the origin
    set g : Z → S →L[ℂ] S := fun z => D₀.symbolAt (fderiv ℝ cut z) + (cut z : ℂ) • θ (L z)
    have hg : Continuous g := by
      refine (D₀.continuous_symbolAt.comp (hcut.continuous_fderiv (by simp))).add
        ((Complex.continuous_ofReal.comp hcut.continuous).smul ?_)
      exact (LinearMap.toContinuousLinearMap θ).continuous.comp L.continuous
    have hgc : HasCompactSupport g := by
      refine HasCompactSupport.add ?_ ?_
      · exact (hcutc.fderiv ℝ).comp_left D₀.symbolAt_zero
      · exact (hcutc.comp_left Complex.ofReal_zero).smul_right
    have hg0 : g 0 = 0 := by
      have h1 : fderiv ℝ cut 0 = 0 := IsLocalMax.fderiv_eq_zero (.of_forall fun y => by
        rw [hcut0]
        exact (bump_mem ‖y‖).2)
      simp only [g, h1, FirstOrder.symbolAt_zero, map_zero, smul_zero, add_zero]
    obtain ⟨C', hC'⟩ := hgc.exists_bound_of_continuous hg
    have hg' : MemLp g ⊤ volume := hg.memLp_of_hasCompactSupport hgc
    refine ⟨fun h => multLp g hg' (toScale h F.1), fun h hh => ?_,
      tendsto_zero_iff_norm_tendsto_zero.2 (tendsto_multLp_toScale hg' hg hC' hg0 F.1)⟩
    have h1 := FirstOrder.smulLp_mem_graph_closedOp (isLocallyBounded_massD hB h 0)
      (toScale_mem_graph hθ hB hB2 hh (LinearPMap.mem_ker_iff_mem_graph.1 F.2)) hC hb
    rw [map_zero, zero_add, ← hJ] at h1
    have h2 : Continuous fun z => θ (L z) :=
      (LinearMap.toContinuousLinearMap θ).continuous.comp L.continuous
    have h3 : MemLp (fun z => (cut z : ℂ) • θ (L z)) ⊤ volume :=
      ((Complex.continuous_ofReal.comp hcut.continuous).smul h2).memLp_of_hasCompactSupport
        (hcutc.comp_left Complex.ofReal_zero).smul_right
    convert mass_mem_graph hθ hB h1 (w' := multLp _ h3 (toScale h F.1)) ?_ using 2
    · refine Lp.ext ?_
      filter_upwards [coeFn_multLp hg' (toScale h F.1), coeFn_multLp h3 (toScale h F.1),
        Lp.coeFn_add (multLp _ ((massD θ E B L h 0).memLp_symbolAt_fderiv hC) (toScale h F.1))
          (multLp _ h3 (toScale h F.1)),
        coeFn_multLp ((massD θ E B L h 0).memLp_symbolAt_fderiv hC) (toScale h F.1)]
        with z h4 h5 h6 h7
      rw [h4, h6, Pi.add_apply, h5, h7]
      rfl
    · filter_upwards [coeFn_multLp h3 (toScale h F.1), coeFn_smulLp ℂ hb (toScale h F.1)]
        with z h4 h5
      rw [h4, hJ, h5, _root_.smul_apply, ContinuousLinearMap.map_smul_of_tower, Complex.coe_smul]
  · refine mem_evenStates_iff.2 ?_
    filter_upwards [coeFn_smulLp ℂ hb (toScale h F.1),
      mem_evenStates_iff.1 (toScale_mem_evenStates hF h)] with z h1 h2
    rw [hJ, h1, ContinuousLinearMap.map_smul_of_tower, h2]
  · refine hM.radial bump continuous_bump hasCompactSupport_bump _ ((hM.scale h _).2 hF) _ ?_
    exact coeFn_smulLp ℂ hb (toScale h F.1)

/-- **Zero vectors of the model without mass give low-energy vectors.** If `B` is homogeneous of
degree 2, there are linear maps `J_h` on the zero space of `D(1, 0)`: dilation by `h^(1/3)` and a
fixed radial cut-off. They are asymptotically equal to the dilation, `D(h, 1) J_h F → 0`, and they
preserve every sector and the parity. -/
theorem exists_lowEnergy_of_zero (hθ : IsCliffordRep θ) (hB : Continuous B)
    (hB2 : ∀ (r : ℝ) z, B (r • z) = r ^ 2 • B z) :
    ∃ J : ℝ → ((massD θ E B L 1 0).closedOp volume).ker →ₗ[ℂ] States Z S,
      (∀ F, Tendsto (fun h => ‖J h F - toScale h F.1‖) atTop (𝓝 0)) ∧
      (∀ F, ∃ w : ℝ → States Z S, (∀ h, 0 < h →
        (J h F, w h) ∈ ((massD θ E B L h 1).closedOp volume).graph) ∧ Tendsto w atTop (𝓝 0)) ∧
      (∀ (P : S →L[ℂ] S) h F, F.1 ∈ evenStates P → J h F ∈ evenStates P) ∧
      ∀ P M, IsSector θ E B L P M → ∀ h F, F.1 ∈ M → J h F ∈ M := by
  obtain ⟨-, J, -, hJ⟩ := exists_lowEnergy_of_zero_radial (E := E) (L := L) hθ hB hB2
  exact ⟨J, hJ⟩

omit [FiniteDimensional ℂ S] in
theorem tendsto_norm_of_sub_toScale {F : States Z S} {ψ : ℝ → States Z S}
    (h : Tendsto (fun h => ‖ψ h - toScale h F‖) atTop (𝓝 0)) :
    Tendsto (fun h => ‖ψ h‖) atTop (𝓝 ‖F‖) := by
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (fun a => ?_) h)
  rw [← (toScale a).norm_map F]
  exact abs_norm_sub_norm_le _ _

omit [FiniteDimensional ℂ S] in
/-- Functions at the scale `h^(-1/3)` are asymptotically orthogonal to functions without mass at
this scale. -/
theorem tendsto_inner_toScale (F : States Z S) {ψ : ℝ → States Z S} {C : ℝ}
    (hC : ∀ᶠ h in atTop, ‖ψ h‖ ≤ C)
    (hψ : ∀ R : ℝ, Tendsto (fun h : ℝ => eLpNorm (ψ h) 2
      (volume.restrict (Metric.closedBall 0 (R * h ^ (-(1 / 3) : ℝ))))) atTop (𝓝 0)) :
    Tendsto (fun h => ⟪toScale h F, ψ h⟫_ℂ) atTop (𝓝 0) := by
  have hC0 : 0 ≤ C := by
    obtain ⟨h, hh⟩ := hC.exists
    exact (norm_nonneg _).trans hh
  rw [NormedAddGroup.tendsto_nhds_zero]
  intro ε hε
  -- a function `u` with compact support near `F`
  obtain ⟨u, ⟨φ, hu, hc, -⟩, hu'⟩ := (Lp.dense_hasCompactSupport_contDiff (F := S)
    (μ := (volume : Measure Z)) (p := 2) (by simp)).exists_dist_lt F
      (show 0 < ε / (2 * (C + 1)) by positivity)
  obtain ⟨R, hR⟩ := hc.isCompact.isBounded.subset_closedBall 0
  have h1 : ∀ᶠ h : ℝ in atTop, ‖⟪toScale h u, ψ h⟫_ℂ‖ ≤ ‖u‖ * (eLpNorm (ψ h) 2
      (volume.restrict (Metric.closedBall 0 (R * h ^ (-(1 / 3) : ℝ))))).toReal := by
    filter_upwards [eventually_gt_atTop 0] with h hh
    have hr : 0 < h ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hh _
    have h2 : ∀ᵐ z, z ∉ Metric.closedBall (0 : Z) (R * h ^ (-(1 / 3) : ℝ)) → toScale h u z = 0 := by
      filter_upwards [coeFn_toScale hh u, (Measure.quasiMeasurePreserving_smul volume hr.ne').ae hu]
        with z h2 h3 hz
      rw [h2, h3, image_eq_zero_of_notMem_tsupport (f := φ), smul_zero]
      intro h4
      have h5 := hR h4
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hr.le] at h5
      rw [mem_closedBall_zero_iff, not_le, Real.rpow_neg hh.le, ← div_eq_mul_inv, div_lt_iff₀ hr,
        mul_comm] at hz
      exact absurd h5 hz.not_ge
    have h3 : ⟪toScale h u, ψ h⟫_ℂ = ∫ z in Metric.closedBall 0 (R * h ^ (-(1 / 3) : ℝ)),
        ⟪toScale h u z, ψ h z⟫_ℂ := by
      rw [L2.inner_def]
      refine (setIntegral_eq_integral_of_ae_compl_eq_zero (h2.mono fun z hz hz' => ?_)).symm
      rw [hz hz', inner_zero_left]
    have m1 : MemLp (toScale h u) 2 volume := Lp.memLp _
    have m2 : MemLp (ψ h) 2 volume := Lp.memLp _
    rw [h3]
    refine (norm_integral_le_of_norm_le ((m1.restrict _).norm.integrable_mul (m2.restrict _).norm)
      (.of_forall fun z => norm_inner_le_norm _ _)).trans ?_
    refine ((m1.restrict _).integral_norm_mul_norm_le (m2.restrict _)).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ ENNReal.toReal_nonneg
    rw [← (toScale h).norm_map u, Lp.norm_def]
    exact ENNReal.toReal_mono m1.eLpNorm_ne_top (eLpNorm_mono_measure _ Measure.restrict_le_self)
  have h2 : Tendsto (fun h : ℝ => ‖u‖ * (eLpNorm (ψ h) 2
      (volume.restrict (Metric.closedBall 0 (R * h ^ (-(1 / 3) : ℝ))))).toReal) atTop (𝓝 0) := by
    simpa using ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (hψ R)).const_mul ‖u‖
  filter_upwards [h1, h2.eventually (gt_mem_nhds (half_pos hε)), hC] with h h1 h2 h3
  have h4 : ⟪toScale h F, ψ h⟫_ℂ = ⟪toScale h (F - u), ψ h⟫_ℂ + ⟪toScale h u, ψ h⟫_ℂ := by
    rw [map_sub, inner_sub_left, sub_add_cancel]
  have h5 : ‖⟪toScale h (F - u), ψ h⟫_ℂ‖ ≤ ε / 2 := by
    refine (norm_inner_le_norm _ _).trans ?_
    rw [LinearIsometryEquiv.norm_map, ← dist_eq_norm]
    calc dist F u * ‖ψ h‖ ≤ ε / (2 * (C + 1)) * (C + 1) := by
          gcongr
          linarith
      _ = ε / 2 := by field_simp
  rw [h4]
  exact (norm_add_le _ _).trans_lt (by linarith)

/-! ### Counting -/

/-- **The number of the zero vectors is the index.** `K` is the space of the zero vectors of
`D(1, 0)` in the sector `M`. `K` is even, `D(h, 1)` has compact resolvent and the index `d` on the
sector for all `h > 0`, and every low-energy sequence splits into a vector of `K` at the scale
`h^(-1/3)` and one of the approximate zero vectors `Ψ_h v`, `v ∈ V`, away from the origin. Then
`dim K + dim V = d`. -/
theorem finrank_zero_add_finrank (hθ : IsCliffordRep θ) (hB : Continuous B)
    (hB2 : ∀ (r : ℝ) z, B (r • z) = r ^ 2 • B z) (hP : IsParity θ P)
    (hM : IsSector θ E B L P M) (hK : K = ((massD θ E B L 1 0).closedOp volume).ker ⊓ M)
    (heven : K ≤ evenStates P) {d : ℤ} (hc : ∀ h, 0 < h → CompactOn M (massD θ E B L h 1))
    (hd : ∀ h, 0 < h → sectorIndex P M (massD θ E B L h 1) = d)
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    {Ψ : ℝ → V →ₗ[ℂ] States Z S} (hΨ : IsTrial P (fun h => massD θ E B L h 1) M Ψ)
    (hsplit : SplitsInto (fun h => massD θ E B L h 1) M K Ψ) :
    FiniteDimensional ℂ K ∧ (Module.finrank ℂ K : ℤ) + Module.finrank ℂ V = d := by
  obtain ⟨J, hJ1, hJ2, hJ3, hJ4⟩ := exists_lowEnergy_of_zero (L := L) (E := E) hθ hB hB2
  have := hM.isClosed.completeSpace_coe
  have hKk : K ≤ ((massD θ E B L 1 0).closedOp volume).ker := hK.le.trans inf_le_left
  have hKM : K ≤ M := hK.le.trans inf_le_right
  -- for large `h` the trial vectors are in the domain and in the sector
  have h1 : ∀ᶠ h in atTop, 0 < h ∧ (∀ v, Ψ h v ∈ M ⊓ evenStates P) ∧
      ∀ v, Ψ h v ∈ ((massD θ E B L h 1).closedOp volume).domain := by
    have h2 (i) : ∀ᶠ h in atTop, Ψ h (Module.finBasis ℂ V i) ∈
        ((massD θ E B L h 1).closedOp volume).domain := by
      obtain ⟨w, hw, -⟩ := hΨ.energy (Module.finBasis ℂ V i)
      exact hw.mono fun h hh => LinearPMap.mem_domain_of_mem_graph hh
    filter_upwards [eventually_gt_atTop 0, hΨ.mem, eventually_all.2 h2] with h hh h3 h4
    refine ⟨hh, h3, fun v => ?_⟩
    rw [← (Module.finBasis ℂ V).sum_repr v, map_sum]
    exact Submodule.sum_mem _ fun i _ => by
      rw [map_smul]
      exact Submodule.smul_mem _ _ (h4 i)
  obtain ⟨N, hN⟩ := eventually_atTop.1 h1
  set h : ℕ → ℝ := fun n => N + n
  have hh (n : ℕ) := hN (h n) (by simp [h])
  have hht : Tendsto h atTop atTop := tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop
  -- the space of the approximate zero vectors
  let J₀ (h : ℝ) : WithLp 2 (K × V) →ₗ[ℂ] States Z S :=
    (J h ∘ₗ Submodule.inclusion hKk).coprod (Ψ h) ∘ₗ (WithLp.linearEquiv 2 ℂ (K × V)).toLinearMap
  have hJ₀ (h) (x) : J₀ h x = J h ⟨x.fst, hKk x.fst.2⟩ + Ψ h x.snd := rfl
  have key := LinearPMap.IsSupercharge.finrank_eq_index_part (γ := P.compLpL 2 volume)
    (D := fun n => (massD θ E B L (h n) 1).closedOp volume) (M := M) (d := d)
    (fun n => isSupercharge_massD hθ hB hP _ _) (fun n => hM.reduces hθ hB _ _) hM.parity
    (fun n => hc _ (hh n).1) (fun n => hd _ (hh n).1) (fun n => J₀ (h n))
    (fun n x => ⟨M.add_mem (hJ4 P M hM _ _ (hKM x.fst.2)) ((hh n).2.1 _).1,
      Submodule.add_mem _ (hJ3 P _ _ (heven x.fst.2)) ((hh n).2.1 _).2⟩)
    (fun x => ?_) (fun x => ?_) (fun φ hφ ψ w hψ hψ1 hw hw' => ?_)
  · obtain ⟨h2, h3⟩ := key
    have h4 : FiniteDimensional ℂ (K × V) :=
      (WithLp.linearEquiv 2 ℂ (K × V)).finiteDimensional
    have h5 : FiniteDimensional ℂ K :=
      .of_injective (LinearMap.inl ℂ K V) LinearMap.inl_injective
    refine ⟨h5, ?_⟩
    rw [← h3, (WithLp.linearEquiv 2 ℂ (K × V)).finrank_eq, Module.finrank_prod, Nat.cast_add]
  · -- the maps are asymptotically isometric
    refine Tendsto.comp (g := fun h => ‖J₀ h x‖) ?_ hht
    set F := x.fst
    set v := x.snd
    have h2 := hJ1 ⟨F, hKk F.2⟩
    have h3 : Tendsto (fun h => ‖J h ⟨F, hKk F.2⟩‖) atTop (𝓝 ‖(F : States Z S)‖) :=
      tendsto_norm_of_sub_toScale h2
    have h4 : Tendsto (fun h => ⟪J h ⟨F, hKk F.2⟩, Ψ h v⟫_ℂ) atTop (𝓝 0) := by
      have h5 : Tendsto (fun h => ⟪J h ⟨F, hKk F.2⟩ - toScale h (F : States Z S), Ψ h v⟫_ℂ) atTop
          (𝓝 0) := by
        refine squeeze_zero_norm (fun h => norm_inner_le_norm _ _) ?_
        simpa using h2.mul (hΨ.norm v)
      have h6 := tendsto_inner_toScale (F : States Z S) (ψ := fun h => Ψ h v) (C := ‖v‖ + 1)
        ((hΨ.norm v).eventually (ge_mem_nhds (by simp))) (hΨ.escape v)
      refine (by simpa using h5.add h6 : Tendsto _ _ _).congr fun h => ?_
      rw [← inner_add_left, sub_add_cancel]
    have h5 := ((h3.pow 2).add ((Complex.continuous_re.tendsto _).comp h4 |>.const_mul 2)).add
      ((hΨ.norm v).pow 2)
    have h6 : ‖x‖ = √(‖(F : States Z S)‖ ^ 2 + 2 * (0 : ℂ).re + ‖v‖ ^ 2) := by
      rw [Complex.zero_re, mul_zero, add_zero, ← Real.sqrt_sq (norm_nonneg x),
        WithLp.prod_norm_sq_eq_of_L2]
      rfl
    rw [h6]
    refine h5.sqrt.congr fun h => ?_
    rw [hJ₀, ← Real.sqrt_sq (norm_nonneg (_ + _)), norm_add_sq (𝕜 := ℂ)]
    rfl
  · -- the images under the supercharges tend to zero
    obtain ⟨w, hw, hw'⟩ := hJ2 ⟨x.fst, hKk x.fst.2⟩
    obtain ⟨w₂, hw₂, hw₂'⟩ := hΨ.energy x.snd
    choose w₁ hw₁ using fun n => LinearPMap.mem_domain_iff.1 ((hh n).2.2 x.snd)
    refine ⟨fun n => w (h n) + w₁ n, fun n => Submodule.add_mem _ (hw _ (hh n).1) (hw₁ n), ?_⟩
    have h2 : Tendsto w₁ atTop (𝓝 0) := (hw₂'.comp hht).congr'
      ((hht.eventually hw₂).mono fun n hn => LinearPMap.mem_graph_snd_inj _ hn (hw₁ n) rfl)
    simpa using (hw'.comp hht).add h2
  · obtain ⟨j, hj, F, hF, v, hlim⟩ := hsplit (h ∘ φ) ψ
      ⟨hht.comp hφ.tendsto_atTop, fun n => (hh _).1, hψ, hψ1, w, hw, hw'⟩
    refine ⟨j, hj, WithLp.toLp 2 (⟨F, hF⟩, v), ?_⟩
    have h2 := (hJ1 ⟨F, hKk hF⟩).comp ((hht.comp hφ.tendsto_atTop).comp hj.tendsto_atTop)
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) (by simpa using hlim.add h2)
    rw [hJ₀]
    have h3 (a b c d : States Z S) : a - (b + c) = a - d - c - (b - d) := by abel
    rw [h3 _ _ _ (toScale (h (φ (j n))) F)]
    exact norm_sub_le _ _

/-- Only the lower bound: `dim K` is at most the number of the small even eigenvalues. -/
theorem finrank_zero_le_numEven (hθ : IsCliffordRep θ) (hB : Continuous B)
    (hB2 : ∀ (r : ℝ) z, B (r • z) = r ^ 2 • B z) (hP : IsParity θ P)
    (hM : IsSector θ E B L P M) (hK : K = ((massD θ E B L 1 0).closedOp volume).ker ⊓ M)
    (heven : K ≤ evenStates P) (V : Submodule ℂ (States Z S)) (hV : V ≤ K) [FiniteDimensional ℂ V]
    {E₀ : ℝ} (hE : 0 < E₀) :
    ∀ᶠ h in atTop, (Module.finrank ℂ V : ℕ∞) ≤ numEven P M (massD θ E B L h 1) E₀ := by
  obtain ⟨J, hJ1, hJ2, hJ3, hJ4⟩ := exists_lowEnergy_of_zero (L := L) (E := E) hθ hB hB2
  have := hM.isClosed.completeSpace_coe
  have hVk : V ≤ ((massD θ E B L 1 0).closedOp volume).ker := hV.trans (hK.le.trans inf_le_left)
  refine LinearPMap.IsSupercharge.finrank_le_count_part (γ := P.compLpL 2 volume)
    (D := fun h => (massD θ E B L h 1).closedOp volume) (M := M)
    (fun h => isSupercharge_massD hθ hB hP _ _) (fun h => hM.reduces hθ hB _ _)
    (fun h => J h ∘ₗ Submodule.inclusion hVk) (fun h v => ⟨hJ4 P M hM _ _
      (hK.le.trans inf_le_right (hV v.2)), hJ3 P _ _ (heven (hV v.2))⟩) ?_ (fun v => ?_)
    (fun v => ?_) hE
  · filter_upwards [eventually_gt_atTop 0] with h hh v
    obtain ⟨w, hw, -⟩ := hJ2 ⟨v, hVk v.2⟩
    exact LinearPMap.mem_domain_of_mem_graph (hw h hh)
  · exact tendsto_norm_of_sub_toScale (hJ1 ⟨v, hVk v.2⟩)
  · obtain ⟨w, hw, hw'⟩ := hJ2 ⟨v, hVk v.2⟩
    exact ⟨w, (eventually_gt_atTop 0).mono hw, hw'⟩

end CliffordModel
