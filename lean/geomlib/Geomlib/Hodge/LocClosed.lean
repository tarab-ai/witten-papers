/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Hodge.Support
import Geomlib.Manifold.Star.Star

/-!
# Closed and exact forms that are locally in `L²`, and the sequence at infinity

The complex of the forms that are locally in `L²` on an open set `O`, with the weak exterior
derivative. There is no condition at the boundary of `O` or at infinity.

## Main definitions

* `LpForm.locClosed`, `LpForm.locExact`: the closed and the exact forms, as subspaces of the space
  of all forms. Two forms that are equal almost everywhere on `O` have the same class.

## Main statements

* `LpForm.mem_locClosed_of_finrank_le`: every form of degree at least the dimension is closed.
* `MHasWeakExtDeriv.exists_extension`: a form with a weak derivative near infinity agrees near
  infinity with a form on all of `O`.
* The exact sequence of the cohomology with compact support, the cohomology and the cohomology near
  infinity, as statements on forms:
  * `LpForm.exists_mem_locExact_sdiff_iff`: a class of `O` is zero near infinity if and only if it
    contains a form with compact support.
  * `LpForm.exists_extension_compact_primitive_iff`: the boundary map, from the cohomology near
    infinity to the cohomology with compact support, and its kernel.
  * `MHasWeakExtDeriv.exists_compact_primitive_iff` and
    `MHasWeakExtDeriv.exists_compact_primitive_iff_locExact`: the kernel for a form that is defined
    on `O`: `dv` is the derivative of a form with compact support if and only if `v` is, outside a
    compact set, the sum of a closed form on `O` and an exact form.

  The third place needs no theorem: if a form `dv` on `O` has compact support, then `v` is closed
  near infinity.
-/

open Set Filter MeasureTheory Module Bundle Metric
open ContinuousAlternatingMap (oneWedge)
open scoped Manifold Topology ENNReal NNReal

local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [MeasurableSpace M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [BorelSpace M] [IsManifold I ∞ M] [BoundarylessManifold I M] [SecondCountableTopology M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {n : ℕ}
  {μ : Measure M} {O U : Set M} {K : Set M}
  {𝕜 : Type*} [RCLike 𝕜] [InnerProductSpace 𝕜 F] [IsScalarTower ℝ 𝕜 F]

namespace LpForm

/-! ### Closed and exact forms -/

variable (I F n μ 𝕜) in
/-- **The closed forms that are locally in `L²`** on the open set `O`. -/
def locClosed (hO : IsOpen O) : Submodule 𝕜 (∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F) where
  carrier := {u | LocMemLpFormOn I u 2 μ O ∧ MHasWeakExtDeriv I O u fun _ => 0}
  zero_mem' := ⟨.zero, .zero hO⟩
  add_mem' h h' := ⟨h.1.add h'.1,
    (h.2.add h'.2).congr (fun _ _ => rfl) fun _ _ => add_zero _⟩
  smul_mem' c _ h := ⟨h.1.const_smul c,
    (h.2.const_smul c).congr (fun _ _ => rfl) fun _ _ => smul_zero _⟩

variable (I F μ 𝕜) in
/-- **The exact forms that are locally in `L²`** on the open set `O`, with primitives that are
locally in `L²`. In degree 0 these are the functions that are zero almost everywhere on `O`. -/
def locExact (hO : IsOpen O) :
    ∀ n : ℕ, Submodule 𝕜 (∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F)
  | 0 =>
    { carrier := {u | ∀ᵐ x ∂μ, x ∈ O → u x = 0}
      zero_mem' := (Eventually.of_forall fun _ _ => rfl : ∀ᵐ x ∂μ, x ∈ O → _ = _)
      add_mem' := fun {u v} (hu : ∀ᵐ x ∂μ, x ∈ O → u x = 0) (hv : ∀ᵐ x ∂μ, x ∈ O → v x = 0) =>
        hu.mp (hv.mono fun x h' h hx => by rw [Pi.add_apply, h hx, h' hx, add_zero])
      smul_mem' := fun c u (hu : ∀ᵐ x ∂μ, x ∈ O → u x = 0) =>
        hu.mono fun x h hx => by rw [Pi.smul_apply, h hx, smul_zero] }
  | n + 1 =>
    { carrier := {u | LocMemLpFormOn I u 2 μ O ∧
        ∃ v : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F, LocMemLpFormOn I v 2 μ O ∧
          MHasWeakExtDeriv I O v u}
      zero_mem' := ⟨.zero, fun _ => 0, .zero, .zero hO⟩
      add_mem' := by
        rintro u u' ⟨h, v, h1, h2⟩ ⟨h', v', h1', h2'⟩
        exact ⟨h.add h', _, h1.add h1', h2.add h2'⟩
      smul_mem' := by
        rintro c u ⟨h, v, h1, h2⟩
        exact ⟨h.const_smul c, _, h1.const_smul c, h2.const_smul c⟩ }

theorem mem_locClosed_iff {hO : IsOpen O} {u : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F} :
    u ∈ locClosed I F n μ 𝕜 hO ↔
      LocMemLpFormOn I u 2 μ O ∧ MHasWeakExtDeriv I O u fun _ => 0 := Iff.rfl

theorem mem_locExact_zero_iff {hO : IsOpen O} {u : ∀ x : M, TangentSpace I x [⋀^Fin 0]→L[ℝ] F} :
    u ∈ locExact I F μ 𝕜 hO 0 ↔ ∀ᵐ x ∂μ, x ∈ O → u x = 0 := Iff.rfl

theorem mem_locExact_succ_iff {hO : IsOpen O}
    {u : ∀ x : M, TangentSpace I x [⋀^Fin (n + 1)]→L[ℝ] F} : u ∈ locExact I F μ 𝕜 hO (n + 1) ↔
    LocMemLpFormOn I u 2 μ O ∧ ∃ v, LocMemLpFormOn I v 2 μ O ∧ MHasWeakExtDeriv I O v u := Iff.rfl

/-- A closed form on `O` is closed on every open subset of `O`. -/
theorem locClosed_mono {hO : IsOpen O} (hU : IsOpen U) (h : U ⊆ O) :
    locClosed I F n μ 𝕜 hO ≤ locClosed I F n μ 𝕜 hU := fun _ hu => ⟨hu.1.mono h, hu.2.mono h hU⟩

/-- An exact form on `O` is exact on every open subset of `O`. -/
theorem locExact_mono {hO : IsOpen O} (hU : IsOpen U) (h : U ⊆ O) :
    ∀ n : ℕ, locExact I F μ 𝕜 hO n ≤ locExact I F μ 𝕜 hU n
  | 0 => fun _ (hu : ∀ᵐ x ∂μ, x ∈ O → _) => hu.mono fun _ hx hxU => hx (h hxU)
  | _ + 1 => fun _ ⟨hu, v, hv, hvu⟩ => ⟨hu.mono h, v, hv.mono h, hvu.mono h hU⟩

variable [T2Space M]

/-- Closedness does not depend on the values on a set of measure zero. -/
theorem mem_locClosed_congr_ae {hO : IsOpen O} (hμ : IsLocallyHaarOn I O μ)
    {u v : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F} (hu : u ∈ locClosed I F n μ 𝕜 hO)
    (h : ∀ᵐ x ∂μ, x ∈ O → u x = v x) : v ∈ locClosed I F n μ 𝕜 hO :=
  ⟨hu.1.congr_ae h, hu.2.congr_ae hμ subset_rfl h (.of_forall fun _ _ => rfl)⟩

/-- **Exact forms are closed.** -/
theorem locExact_le_locClosed [CompleteSpace F] (hμ : IsLocallyHaarOn I O μ) (hO : IsOpen O) :
    ∀ n : ℕ, locExact I F μ 𝕜 hO n ≤ locClosed I F n μ 𝕜 hO
  | 0 => fun _ (hu : ∀ᵐ x ∂μ, x ∈ O → _) => mem_locClosed_congr_ae hμ
      (Submodule.zero_mem (locClosed I F 0 μ 𝕜 hO)) (hu.mono fun _ hx hxO => (hx hxO).symm)
  | _ + 1 => fun _ ⟨hu, _, _, h⟩ => ⟨hu, h.weak_dd⟩

/-- A form that is zero almost everywhere is exact. -/
theorem mem_locExact_of_ae_eq_zero {hO : IsOpen O} (hμ : IsLocallyHaarOn I U μ)
    (hOU : O ⊆ U) : ∀ {n : ℕ} {u : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F},
      (∀ᵐ x ∂μ, x ∈ O → u x = 0) → u ∈ locExact I F μ 𝕜 hO n
  | 0, _, hu => hu
  | _ + 1, _, hu =>
    have h1 := hu.mono fun _ hx hxO => (hx hxO).symm
    ⟨LocMemLpFormOn.zero.congr_ae h1, fun _ => 0, .zero,
      (MHasWeakExtDeriv.zero hO).congr_ae hμ hOU (.of_forall fun _ _ => rfl) h1⟩

/-- Being exact depends only on the values almost everywhere on `O`. -/
theorem mem_locExact_congr_ae {hO : IsOpen O} (hμ : IsLocallyHaarOn I U μ) (hOU : O ⊆ U)
    {u v : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F} (hu : u ∈ locExact I F μ 𝕜 hO n)
    (h : ∀ᵐ x ∂μ, x ∈ O → u x = v x) : v ∈ locExact I F μ 𝕜 hO n := by
  have h1 : v - u ∈ locExact I F μ 𝕜 hO n := mem_locExact_of_ae_eq_zero hμ hOU
    (h.mono fun x hx hxO => sub_eq_zero.2 (hx hxO).symm)
  simpa using add_mem h1 hu

omit [T2Space M] [MeasurableSpace E] [BorelSpace E] in
/-- There are no forms of degree greater than the dimension of the manifold. -/
theorem eq_zero_of_finrank_lt {p : ℝ≥0∞} [Fact (1 ≤ p)] (hn : finrank ℝ E < n)
    (u : LpForm I F n p μ) : u = 0 :=
  ext (coeFn_zero.mono fun x hx => by
    rw [hx]
    exact ContinuousAlternatingMap.eq_zero_of_finrank_lt (V := TangentSpace I x) hn _)

/-- A form of degree at least the dimension of the manifold is closed. -/
theorem mem_locClosed_of_finrank_le [CompleteSpace F] {hO : IsOpen O}
    (hμ : IsLocallyHaarOn I univ μ) (hn : finrank ℝ E ≤ n)
    {u : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F} (hu : LocMemLpFormOn I u 2 μ O) :
    u ∈ locClosed I F n μ 𝕜 hO := by
  refine ⟨hu, (mhasWeakExtDeriv_iff_forall_codiff 𝕜 hμ hO hu .zero).2 fun ψ hψ ζ hζ => ?_⟩
  -- there are no forms of degree `n + 1`
  have h2 : ζ = 0 := (codiff I F n μ univ 𝕜).mem_graph_snd_inj hζ (Submodule.zero_mem _)
    (eq_zero_of_finrank_lt (Nat.lt_succ_of_le hn) ψ)
  subst h2
  rw [integral_eq_zero_of_ae, integral_eq_zero_of_ae]
  · exact .of_forall fun x => by simp
  · exact coeFn_zero.mono fun x hx => by
      beta_reduce
      rw [hx, formInner_zero_right, Pi.zero_apply]

/-- In degrees at least the dimension of the manifold every form in `L²` is in the kernel of the
exterior derivative. -/
theorem ker_extDeriv_eq_top_of_finrank_le [CompleteSpace F] (hμ : IsLocallyHaarOn I univ μ)
    (hn : finrank ℝ E ≤ n) : (extDeriv I F n 2 μ univ 𝕜).ker = ⊤ := by
  refine eq_top_iff.2 fun u _ => LinearPMap.mem_ker_iff_mem_graph.2
    ((mem_graph_extDeriv_iff hμ).2 ?_)
  exact (mem_locClosed_of_finrank_le (𝕜 := 𝕜) (hO := isOpen_univ) hμ hn
    (u.memLpForm.locMemLpFormOn univ)).2.congr_ae hμ subset_rfl (.of_forall fun _ _ => rfl)
      (coeFn_zero.mono fun _ hx _ => hx.symm)

end LpForm

/-! ### The sequence at infinity -/

section infinity

variable [T2Space M] [CompleteSpace F] {v w : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F}
  {u : ∀ x : M, TangentSpace I x [⋀^Fin (n + 1)]→L[ℝ] F}

/-- **Extension from a neighbourhood of infinity.** Let `dv = u` on the complement in `O` of a
compact subset of `O`. Then there are `v'` and `u'` on `O` with `dv' = u'`, which agree with `v` and
`u` outside a compact subset of `O`. If `u` is closed on `O`, then `u - dv'` is therefore a closed
form with compact support. -/
theorem MHasWeakExtDeriv.exists_extension (hO : IsOpen O) (hK : IsCompact K) (hKO : K ⊆ O)
    (h : MHasWeakExtDeriv I (O \ K) v u) (hv : LocMemLpFormOn I v 2 μ (O \ K))
    (hu : LocMemLpFormOn I u 2 μ (O \ K)) :
    ∃ v' u', MHasWeakExtDeriv I O v' u' ∧ LocMemLpFormOn I v' 2 μ O ∧ LocMemLpFormOn I u' 2 μ O ∧
      ∃ K', IsCompact K' ∧ K ⊆ K' ∧ K' ⊆ O ∧ ∀ x ∉ K', v' x = v x ∧ u' x = u x := by
  have := Manifold.locallyCompact_of_finiteDimensional (M := M) I
  obtain ⟨χ, hχ, hχc, hχO, h1, -⟩ := hK.exists_cutoff (I := I) hO hKO
  obtain ⟨W, hW, hKW, hW1⟩ := eventually_nhdsSet_iff_exists.1 h1
  have hχ' : ContMDiff I 𝓘(ℝ, ℝ) ∞ fun x => 1 - χ x := contMDiff_const.sub hχ
  have hOK : IsOpen (O \ K) := hO.sdiff hK.isClosed
  have hL := hχ'.mlocallyLipschitzOn hOK
  have h2 (x : M) (hx : x ∈ W) : (1 - χ x) • v x = 0 := by rw [hW1 x hx, sub_self, zero_smul]
  have h3 (x : M) (hx : x ∈ W) :
      oneWedge (mvfderiv I (fun x => 1 - χ x) x) (v x) + (1 - χ x) • u x = 0 := by
    have h4 : mvfderiv I (fun x => 1 - χ x) x = 0 :=
      IsLocalExtr.mvfderiv_eq_zero (Or.inl (Filter.mem_of_superset (hW.mem_nhds hx) fun y hy => by
        change 1 - χ x ≤ 1 - χ y
        rw [hW1 x hx, hW1 y hy]))
    rw [h4, hW1 x hx, sub_self, zero_smul, add_zero]
    ext
    simp
  have key {m : ℕ} {z : ∀ x : M, TangentSpace I x [⋀^Fin m]→L[ℝ] F}
      (hz : LocMemLpFormOn I z 2 μ (O \ K)) (h0 : ∀ x ∈ W, z x = 0) : LocMemLpFormOn I z 2 μ O := by
    refine .of_locally (fun x hx => ?_) hO
    by_cases hxK : x ∈ K
    · refine ⟨W, hW.mem_nhds (hKW hxK), LocMemLpFormOn.zero.congr_ae ?_⟩
      exact .of_forall fun y hy => (h0 y hy.1).symm
    · exact ⟨O \ K, hOK.mem_nhds ⟨hx, hxK⟩, hz.mono inter_subset_left⟩
  refine ⟨fun x => (1 - χ x) • v x,
    fun x => oneWedge (mvfderiv I (fun x => 1 - χ x) x) (v x) + (1 - χ x) • u x, ?_,
    key (hv.smul hχ'.continuous.continuousOn) h2,
    key ((hv.oneWedge_mvfderiv hL hOK).add (hu.smul hχ'.continuous.continuousOn)) h3,
    tsupport χ, hχc, ?_, hχO, fun x hx => ?_⟩
  · refine .of_locally hO fun x hx => ?_
    by_cases hxK : x ∈ K
    · exact ⟨W, hKW hxK, (MHasWeakExtDeriv.zero hW).congr (fun y hy => (h2 y hy).symm)
        fun y hy => (h3 y hy).symm⟩
    · exact ⟨O \ K, ⟨hx, hxK⟩, h.lipschitz_smul hL⟩
  · intro x hx
    refine subset_tsupport χ ?_
    rw [Function.mem_support, hW1 x (hKW hx)]
    exact one_ne_zero
  · have h5 : mvfderiv I (fun x => 1 - χ x) x = 0 :=
      IsLocalExtr.mvfderiv_eq_zero (Or.inr (Filter.mem_of_superset
        ((isClosed_tsupport χ).isOpen_compl.mem_nhds hx) fun y hy => by
          change 1 - χ y ≤ 1 - χ x
          rw [image_eq_zero_of_notMem_tsupport hy, image_eq_zero_of_notMem_tsupport hx]))
    beta_reduce
    rw [h5, image_eq_zero_of_notMem_tsupport hx, sub_zero, one_smul, one_smul]
    refine ⟨rfl, ?_⟩
    ext
    simp

omit [T2Space M] [CompleteSpace F] in
/-- **The boundary map.** Let `dv = u` on `O`. The form `u` is the derivative of a form with compact
support in `O` if and only if `v` agrees outside a compact subset of `O` with a closed form on
`O`. -/
theorem MHasWeakExtDeriv.exists_compact_primitive_iff (h : MHasWeakExtDeriv I O v u)
    (hv : LocMemLpFormOn I v 2 μ O) :
    (∃ v', MHasWeakExtDeriv I O v' u ∧ LocMemLpFormOn I v' 2 μ O ∧
      ∃ K, IsCompact K ∧ K ⊆ O ∧ ∀ᵐ x ∂μ, x ∈ O \ K → v' x = 0) ↔
    ∃ w, MHasWeakExtDeriv I O w (fun _ => 0) ∧ LocMemLpFormOn I w 2 μ O ∧
      ∃ K, IsCompact K ∧ K ⊆ O ∧ ∀ᵐ x ∂μ, x ∈ O \ K → v x = w x := by
  constructor
  · rintro ⟨v', h', hv', K, hK, hKO, h0⟩
    refine ⟨fun x => v x - v' x, (h.sub h').congr (fun _ _ => rfl) fun _ _ => sub_self _,
      hv.sub hv', K, hK, hKO, h0.mono fun x hx hxK => ?_⟩
    beta_reduce
    rw [hx hxK, sub_zero]
  · rintro ⟨w, h', hw, K, hK, hKO, h0⟩
    refine ⟨fun x => v x - w x, (h.sub h').congr (fun _ _ => rfl) fun _ _ => sub_zero _,
      hv.sub hw, K, hK, hKO, h0.mono fun x hx hxK => ?_⟩
    beta_reduce
    rw [hx hxK, sub_self]

/-- **Exactness at the cohomology near infinity.** Let `dv = u` on `O`. The form `u` is the
derivative of a form with compact support in `O` if and only if `v` is, outside a compact subset of
`O`, the sum of a closed form on `O` and of an exact form. In degree 0 the only exact form is zero.
-/
theorem MHasWeakExtDeriv.exists_compact_primitive_iff_locExact (𝕜 : Type*) [RCLike 𝕜]
    [InnerProductSpace 𝕜 F] [IsScalarTower ℝ 𝕜 F] (hμ : IsLocallyHaarOn I U μ) (hOU : O ⊆ U)
    (h : MHasWeakExtDeriv I O v u) (hv : LocMemLpFormOn I v 2 μ O) :
    (∃ v', MHasWeakExtDeriv I O v' u ∧ LocMemLpFormOn I v' 2 μ O ∧
      ∃ K, IsCompact K ∧ K ⊆ O ∧ ∀ᵐ x ∂μ, x ∈ O \ K → v' x = 0) ↔
    ∃ w, MHasWeakExtDeriv I O w (fun _ => 0) ∧ LocMemLpFormOn I w 2 μ O ∧
      ∃ (K : Set M) (hK : IsCompact K), K ⊆ O ∧
        (fun x => v x - w x) ∈ LpForm.locExact I F μ 𝕜 (h.isOpen.sdiff hK.isClosed) n := by
  rw [h.exists_compact_primitive_iff hv]
  constructor
  · rintro ⟨w, h', hw, K, hK, hKO, h0⟩
    refine ⟨w, h', hw, K, hK, hKO, ?_⟩
    refine LpForm.mem_locExact_of_ae_eq_zero hμ (sdiff_subset.trans hOU)
      (h0.mono fun x hx hxK => ?_)
    rw [hx hxK, sub_self]
  · rintro ⟨w, h', hw, K, hK, hKO, h0⟩
    cases n with
    | zero => exact ⟨w, h', hw, K, hK, hKO,
        (LpForm.mem_locExact_zero_iff.1 h0).mono fun x hx hxK => sub_eq_zero.1 (hx hxK)⟩
    | succ n =>
      obtain ⟨h1, e, he, h2⟩ := LpForm.mem_locExact_succ_iff.1 h0
      obtain ⟨e', y, h3, -, hy, K', hK', -, hKO', h4⟩ := h2.exists_extension h.isOpen hK hKO he h1
      refine ⟨fun x => w x + y x, (h'.add h3.weak_dd).congr (fun _ _ => rfl)
        fun _ _ => add_zero _, hw.add hy, K', hK', hKO', .of_forall fun x hx => ?_⟩
      beta_reduce
      rw [(h4 x hx.2).2, add_sub_cancel]

/-- **Exactness at the cohomology of `O`.** The closed form `u` on `O` is exact outside a compact
subset of `O` if and only if its class contains a form with compact support in `O`. -/
theorem LpForm.exists_mem_locExact_sdiff_iff (hμ : IsLocallyHaarOn I U μ) (hOU : O ⊆ U)
    {hO : IsOpen O}
    (hv : v ∈ locClosed I F n μ 𝕜 hO) :
    (∃ (K : Set M) (hK : IsCompact K), K ⊆ O ∧
      v ∈ locExact I F μ 𝕜 (hO.sdiff hK.isClosed) n) ↔
    ∃ v₀ ∈ locClosed I F n μ 𝕜 hO,
      (∃ K, IsCompact K ∧ K ⊆ O ∧ ∀ᵐ x ∂μ, x ∈ O \ K → v₀ x = 0) ∧
        v - v₀ ∈ locExact I F μ 𝕜 hO n := by
  constructor
  · rintro ⟨K, hK, hKO, h⟩
    cases n with
    | zero => exact ⟨v, hv, ⟨K, hK, hKO, h⟩, by rw [sub_self]; exact Submodule.zero_mem _⟩
    | succ n =>
      obtain ⟨h1, w, h2, h3⟩ := h
      obtain ⟨w', v', a1, a2, a3, K', a4, -, a5, a6⟩ := h3.exists_extension hO hK hKO h2 h1
      refine ⟨v - v', Submodule.sub_mem _ hv ⟨a3, a1.weak_dd⟩, ⟨K', a4, a5, ?_⟩, ?_⟩
      · exact .of_forall fun x hx => sub_eq_zero.2 (a6 x hx.2).2.symm
      · rw [sub_sub_cancel]
        exact ⟨a3, w', a2, a1⟩
  · rintro ⟨v₀, -, ⟨K, hK, hKO, h0⟩, h⟩
    refine ⟨K, hK, hKO, mem_locExact_congr_ae hμ (sdiff_subset.trans hOU)
      (locExact_mono (hO.sdiff hK.isClosed) sdiff_subset n h) (h0.mono fun x hx hxO => ?_)⟩
    rw [Pi.sub_apply, hx hxO, sub_zero]

/-- **The boundary map, and exactness at the cohomology near infinity.** Let the form `v` be closed
outside a compact subset of `O`. Then `v` agrees near infinity with a form `v'` on all of `O` whose
derivative `u'` has compact support in `O`. The boundary map maps the class of `v` to the class of
`u'`, and this class is zero, i.e. `u'` is the derivative of a form with compact support, if and
only if `v` is near infinity the sum of a closed form on `O` and an exact form. -/
theorem LpForm.exists_extension_compact_primitive_iff (hμ : IsLocallyHaarOn I U μ) (hOU : O ⊆ U)
    (hO : IsOpen O) (hK : IsCompact K) (hKO : K ⊆ O)
    (hv : v ∈ locClosed I F n μ 𝕜 (hO.sdiff hK.isClosed)) :
    ∃ v' u', MHasWeakExtDeriv I O v' u' ∧ LocMemLpFormOn I v' 2 μ O ∧ LocMemLpFormOn I u' 2 μ O ∧
      (∃ K', IsCompact K' ∧ K' ⊆ O ∧ ∀ x ∉ K', v' x = v x ∧ u' x = 0) ∧
      ((∃ w, MHasWeakExtDeriv I O w u' ∧ LocMemLpFormOn I w 2 μ O ∧
        ∃ K, IsCompact K ∧ K ⊆ O ∧ ∀ᵐ x ∂μ, x ∈ O \ K → w x = 0) ↔
      ∃ w ∈ locClosed I F n μ 𝕜 hO, ∃ (K₁ : Set M) (hK₁ : IsCompact K₁), K₁ ⊆ O ∧
        v - w ∈ locExact I F μ 𝕜 (hO.sdiff hK₁.isClosed) n) := by
  obtain ⟨v', u', a1, a2, a3, K', a4, -, a5, a6⟩ := hv.2.exists_extension hO hK hKO hv.1 .zero
  refine ⟨v', u', a1, a2, a3, ⟨K', a4, a5, a6⟩, ?_⟩
  rw [a1.exists_compact_primitive_iff_locExact 𝕜 hμ hOU a2]
  -- `v` and `v'` may be exchanged, after an enlargement of the compact set
  have key (w f g : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F) (hfg : ∀ x ∉ K', f x = g x) :
      (∃ (K₁ : Set M) (hK₁ : IsCompact K₁), K₁ ⊆ O ∧
        f - w ∈ locExact I F μ 𝕜 (hO.sdiff hK₁.isClosed) n) →
      ∃ (K₁ : Set M) (hK₁ : IsCompact K₁), K₁ ⊆ O ∧
        g - w ∈ locExact I F μ 𝕜 (hO.sdiff hK₁.isClosed) n := by
    rintro ⟨K₁, hK₁, h1, h2⟩
    refine ⟨K₁ ∪ K', hK₁.union a4, union_subset h1 a5, mem_locExact_congr_ae hμ
      (sdiff_subset.trans hOU)
      (locExact_mono (hO.sdiff (hK₁.union a4).isClosed)
        (sdiff_subset_sdiff_right subset_union_left) n h2) (.of_forall fun x hx => ?_)⟩
    rw [Pi.sub_apply, Pi.sub_apply, hfg x fun h => hx.2 (.inr h)]
  constructor
  · rintro ⟨w, h1, h2, h3⟩
    exact ⟨w, ⟨h2, h1⟩, key w v' v (fun x hx => (a6 x hx).1) h3⟩
  · rintro ⟨w, ⟨h2, h1⟩, h3⟩
    exact ⟨w, h1, h2, key w v v' (fun x hx => (a6 x hx).1.symm) h3⟩

end infinity
