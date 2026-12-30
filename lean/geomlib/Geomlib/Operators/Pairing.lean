/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Operators.Fredholm

/-!
# Pairing of the eigenvalues of `T† T` and `T T†`

The non-zero eigenvalues of `T† T` and of `T T†` agree, with their multiplicities. We prove this in
the variational form, for the numbers `T.count E` and `T†.count E`, for every Fredholm operator. No
spectral theorem and no compactness is needed, and `E` may lie inside a continuous spectrum, where
both numbers are infinite.

## Main results

* `LinearPMap.Reduces.count_eq_add`: the number `count` is additive for reducing subspaces.
* `LinearPMap.Reduces.isFredholm_iff`, `LinearPMap.Reduces.index_eq_add`: the Fredholm property and
  the index for reducing subspaces.
* `LinearPMap.count_le_count_adjoint`: if `T†` is bijective, then `T.count E ≤ T†.count E`.
* `LinearPMap.IsFredholm.count_add_finrank_ker_adjoint`: for a Fredholm operator and `E > 0`,
  `T.count E + dim ker T† = T†.count E + dim ker T`.
* `LinearPMap.IsFredholm.index_eq_count_sub_count`: if the two numbers are finite, their difference
  is the index of `T`, for every `E > 0`.
-/

open Filter Topology WithLp
open scoped LinearPMap InnerProductSpace

variable {𝕜 H K : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [NormedAddCommGroup K] [InnerProductSpace 𝕜 K]

theorem ENat.add_le_of_forall_natCast_le {a b c : ℕ∞}
    (h : ∀ n m : ℕ, (n : ℕ∞) ≤ a → (m : ℕ∞) ≤ b → ((n + m : ℕ) : ℕ∞) ≤ c) : a + b ≤ c := by
  induction a using ENat.recTopCoe with
  | top =>
    refine le_top.trans (ENat.forall_natCast_le_iff_le.1 fun n _ => ?_)
    simpa using h n 0 le_top (by simp)
  | coe n =>
    induction b using ENat.recTopCoe with
    | top =>
      refine le_top.trans (ENat.forall_natCast_le_iff_le.1 fun m _ => ?_)
      simpa using h 0 m (by simp) le_top
    | coe m => simpa using h n m le_rfl le_rfl

namespace LinearPMap

variable {T : H →ₗ.[𝕜] K} {M : Submodule 𝕜 H} {N : Submodule 𝕜 K} {E : ℝ}

/-! ### Additivity for reducing subspaces -/

variable (T M N) in
/-- The inclusion of the domain of the part of `T` in the domain of `T`. -/
def partIncl : (T.part M N).domain →ₗ[𝕜] T.domain where
  toFun x := ⟨(x : M), mem_domain_of_mem_domain_part x.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem coe_partIncl (x : (T.part M N).domain) : (T.partIncl M N x : H) = (x : M) := rfl

theorem apply_partIncl (x : (T.part M N).domain) :
    T (T.partIncl M N x) = (T.part M N x : K) := rfl

theorem norm_part_apply (x : (T.part M N).domain) : ‖T.part M N x‖ = ‖T (T.partIncl M N x)‖ := rfl

variable [M.HasOrthogonalProjection] [N.HasOrthogonalProjection]

/-- The projection of the domain of `T` onto the domain of the part of `T`. -/
noncomputable def Reduces.domProj (h : T.Reduces M N) :
    T.domain →ₗ[𝕜] (T.part M N).domain where
  toFun u := ⟨⟨_, M.starProjection_apply_mem (u : H)⟩, h.mem_domain_part_iff.2 (h.mem_domain u.2)⟩
  map_add' u v := Subtype.ext (Subtype.ext (_root_.map_add M.starProjection (u : H) v))
  map_smul' c u := Subtype.ext (Subtype.ext (_root_.map_smul M.starProjection c (u : H)))

theorem Reduces.norm_sq_domProj (h : T.Reduces M N) (u : T.domain) : ‖(u : H)‖ ^ 2 =
    ‖(h.domProj u : M)‖ ^ 2 + ‖(h.orthogonal.domProj u : (Mᗮ : Submodule 𝕜 H))‖ ^ 2 :=
  Submodule.norm_sq_eq_add_norm_sq_starProjection _ _

theorem Reduces.norm_sq_apply_domProj (h : T.Reduces M N) (u : T.domain) :
    ‖T u‖ ^ 2 = ‖T.part M N (h.domProj u)‖ ^ 2 +
      ‖T.part Mᗮ Nᗮ (h.orthogonal.domProj u)‖ ^ 2 := h.norm_sq_apply u

omit [M.HasOrthogonalProjection] [N.HasOrthogonalProjection] in
/-- Two operators with orthogonal domains and ranges: a lower bound. -/
theorem add_count_part_le_count :
    (T.part M N).count E + (T.part Mᗮ Nᗮ).count E ≤ T.count E := by
  refine ENat.add_le_of_forall_natCast_le fun n m hn hm => ?_
  obtain ⟨v, hv⟩ := natCast_le_count_iff.1 hn
  obtain ⟨w, hw⟩ := natCast_le_count_iff.1 hm
  have h := card_le_count (T := T) (E := E)
    (Sum.elim (fun i => T.partIncl M N (v i)) fun j => T.partIncl Mᗮ Nᗮ (w j)) fun c hc => by
      rw [Fintype.sum_sum_type]
      simp only [Sum.elim_inl, Sum.elim_inr]
      set x := ∑ i, c (Sum.inl i) • v i with hx
      set y := ∑ j, c (Sum.inr j) • w j with hy
      have h1 : ∑ i, c (Sum.inl i) • T.partIncl M N (v i) = T.partIncl M N x := by
        rw [hx, _root_.map_sum]
        exact Finset.sum_congr rfl fun i _ => (_root_.map_smul _ _ _).symm
      have h2 : ∑ j, c (Sum.inr j) • T.partIncl Mᗮ Nᗮ (w j) = T.partIncl Mᗮ Nᗮ y := by
        rw [hy, _root_.map_sum]
        exact Finset.sum_congr rfl fun i _ => (_root_.map_smul _ _ _).symm
      have h3 : ⟪T (T.partIncl M N x), T (T.partIncl Mᗮ Nᗮ y)⟫_𝕜 = 0 :=
        (T.part Mᗮ Nᗮ y).2 _ (T.part M N x).2
      have h4 : ⟪(T.partIncl M N x : H), (T.partIncl Mᗮ Nᗮ y : H)⟫_𝕜 = 0 :=
        (y : (Mᗮ : Submodule 𝕜 H)).2 _ (x : M).2
      rw [h1, h2, map_add, Submodule.coe_add, norm_add_sq (𝕜 := 𝕜), norm_add_sq (𝕜 := 𝕜), h3, h4,
        _root_.map_zero, mul_zero, add_zero, add_zero, mul_add]
      by_cases h5 : (fun i => c (Sum.inl i)) = 0
      · have h6 : (fun j => c (Sum.inr j)) ≠ 0 := fun h6 => hc (funext fun k => by
          rcases k with i | j
          exacts [congrFun h5 i, congrFun h6 j])
        have h7 : x = 0 := Finset.sum_eq_zero fun i _ => by
          rw [congrFun h5 i, Pi.zero_apply, zero_smul]
        rw [h7, _root_.map_zero, map_zero, Submodule.coe_zero, norm_zero, norm_zero,
          zero_pow two_ne_zero, mul_zero, zero_add, zero_add]
        exact hw _ h6
      · refine add_lt_add_of_lt_of_le (hv _ h5) ?_
        by_cases h6 : (fun j => c (Sum.inr j)) = 0
        · have h7 : y = 0 := Finset.sum_eq_zero fun j _ => by
            rw [congrFun h6 j, Pi.zero_apply, zero_smul]
          rw [h7, _root_.map_zero, map_zero, Submodule.coe_zero, norm_zero, norm_zero,
            zero_pow two_ne_zero, mul_zero]
        · exact (hw _ h6).le
  simpa using h

/-- **Additivity**: if `M`, `N` reduce `T`, the number of eigenvalues of `T† T` below `E` is the sum
of the numbers for the two parts. -/
theorem Reduces.count_eq_add (h : T.Reduces M N) :
    T.count E = (T.part M N).count E + (T.part Mᗮ Nᗮ).count E := by
  refine le_antisymm ?_ add_count_part_le_count
  by_cases h1 : (T.part M N).count E = ⊤
  · rw [h1, top_add]
    exact le_top
  by_cases h2 : (T.part Mᗮ Nᗮ).count E = ⊤
  · rw [h2, add_top]
    exact le_top
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 h1
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.1 h2
  obtain ⟨l, hl⟩ := count_le_natCast_iff.1 hn.ge
  obtain ⟨l', hl'⟩ := count_le_natCast_iff.1 hm.ge
  have h3 := count_le_finrank (T := T) (E := E)
    ((l ∘ₗ h.domProj).prod (l' ∘ₗ h.orthogonal.domProj)) fun u hu => by
      have h4 := hl _ (congrArg Prod.fst hu)
      have h5 := hl' _ (congrArg Prod.snd hu)
      rw [h.norm_sq_domProj, h.norm_sq_apply_domProj, mul_add]
      exact add_le_add h4 h5
  rw [← hn, ← hm]
  simpa using h3

/-! ### Kernels -/

section ker

variable [CompleteSpace H] [CompleteSpace K]

omit [CompleteSpace K] in
/-- The kernels of `T` and of its adjoint reduce `T`. -/
theorem reduces_ker (hd : Dense (T.domain : Set H)) [T.ker.HasOrthogonalProjection]
    [T†.ker.HasOrthogonalProjection] : T.Reduces T.ker T†.ker := by
  intro x y hxy
  obtain ⟨u, rfl, rfl⟩ := (mem_graph_iff _).1 hxy
  have h1 : T†.ker.starProjection (T u) = 0 := by
    rw [Submodule.starProjection_apply_eq_zero_iff, ker_adjoint hd]
    exact Submodule.le_orthogonal_orthogonal _ ⟨u, rfl⟩
  obtain ⟨v, hv, hv'⟩ := mem_ker_iff.1 (T.ker.starProjection_apply_mem (u : H))
  exact (mem_graph_iff _).2 ⟨v, hv.symm, hv'.trans h1.symm⟩

omit [CompleteSpace H] [CompleteSpace K] [N.HasOrthogonalProjection] in
/-- On the kernel of `T`, every vector is counted. -/
theorem count_part_ker [FiniteDimensional 𝕜 T.ker] (hE : 0 < E) :
    (T.part T.ker N).count E = Module.finrank 𝕜 T.ker := by
  refine le_antisymm ?_ ?_
  · refine count_le_finrank (T.part T.ker N).domain.subtype fun u hu => ?_
    have h1 : ((u : T.ker) : T.ker) = 0 := hu
    rw [h1, norm_zero, zero_pow two_ne_zero, mul_zero]
    exact sq_nonneg _
  · have h1 : (T.part T.ker N).ker = ⊤ := by
      ext x
      simp only [mem_ker_part_iff, Submodule.mem_top, iff_true]
      exact x.2
    have h2 : Module.finrank 𝕜 (T.part T.ker N).ker = Module.finrank 𝕜 T.ker := by
      rw [h1, finrank_top]
    rw [← h2]
    exact finrank_ker_le_count hE

/-! ### Fredholm operators and reducing subspaces -/

omit [CompleteSpace H] [CompleteSpace K] [M.HasOrthogonalProjection]
  [N.HasOrthogonalProjection] in
theorem finrank_ker_part :
    Module.finrank 𝕜 (T.part M N).ker = Module.finrank 𝕜 (M ⊓ T.ker : Submodule 𝕜 H) := by
  have h1 : (T.part M N).ker = T.ker.comap M.subtype := by
    ext x
    exact mem_ker_part_iff
  rw [h1, ← Submodule.map_comap_subtype, Submodule.finrank_map_subtype_eq]

/-- If `M`, `N` reduce `T`, then `T` is Fredholm if and only if both parts are. -/
theorem Reduces.isFredholm_iff [CompleteSpace M] [CompleteSpace N] (h : T.Reduces M N)
    (hT : T.IsClosed) (hd : Dense (T.domain : Set H)) :
    T.IsFredholm ↔ (T.part M N).IsFredholm ∧ (T.part Mᗮ Nᗮ).IsFredholm := by
  have h' := h.adjoint hd
  rw [isFredholm_iff_count hT hd, isFredholm_iff_count hT.part (h.dense_domain_part hd),
    isFredholm_iff_count hT.part (h.orthogonal.dense_domain_part hd), h.adjoint_part hd,
    h.orthogonal.adjoint_part hd]
  constructor
  · rintro ⟨E, hE, h1, h2⟩
    rw [h.count_eq_add, ENat.add_lt_top] at h1
    rw [h'.count_eq_add, ENat.add_lt_top] at h2
    exact ⟨⟨E, hE, h1.1, h2.1⟩, ⟨E, hE, h1.2, h2.2⟩⟩
  · rintro ⟨⟨E, hE, h1, h2⟩, ⟨E', hE', h3, h4⟩⟩
    refine ⟨min E E', lt_min hE hE', ?_, ?_⟩
    · rw [h.count_eq_add, ENat.add_lt_top]
      exact ⟨(count_mono (min_le_left _ _)).trans_lt h1,
        (count_mono (min_le_right _ _)).trans_lt h3⟩
    · rw [h'.count_eq_add, ENat.add_lt_top]
      exact ⟨(count_mono (min_le_left _ _)).trans_lt h2,
        (count_mono (min_le_right _ _)).trans_lt h4⟩

omit [CompleteSpace H] in
/-- The dimension of a subspace which is invariant under the projection onto `M` is the sum of the
dimensions of its intersections with `M` and with `Mᗮ`. -/
theorem _root_.Submodule.finrank_eq_add_of_starProjection_mem {S : Submodule 𝕜 H}
    [FiniteDimensional 𝕜 S] (h : ∀ x ∈ S, M.starProjection x ∈ S) : Module.finrank 𝕜 S =
      Module.finrank 𝕜 (M ⊓ S : Submodule 𝕜 H) + Module.finrank 𝕜 (Mᗮ ⊓ S : Submodule 𝕜 H) := by
  have h1 : (M ⊓ S) ⊔ (Mᗮ ⊓ S) = S := by
    refine le_antisymm (sup_le inf_le_right inf_le_right) fun x hx => ?_
    have h2 := h x hx
    rw [← add_sub_cancel (M.starProjection x) x]
    refine Submodule.add_mem_sup ⟨M.starProjection_apply_mem x, h2⟩
      ⟨?_, S.sub_mem hx h2⟩
    exact Submodule.sub_starProjection_mem_orthogonal x
  have h2 : (M ⊓ S) ⊓ (Mᗮ ⊓ S) = ⊥ := by
    rw [eq_bot_iff, ← M.inf_orthogonal_eq_bot]
    exact inf_le_inf inf_le_left inf_le_left
  have : FiniteDimensional 𝕜 (M ⊓ S : Submodule 𝕜 H) :=
    Submodule.finiteDimensional_of_le inf_le_right
  have : FiniteDimensional 𝕜 (Mᗮ ⊓ S : Submodule 𝕜 H) :=
    Submodule.finiteDimensional_of_le inf_le_right
  have h3 := Submodule.finrank_sup_add_finrank_inf_eq (M ⊓ S) (Mᗮ ⊓ S)
  rwa [h1, h2, finrank_bot, add_zero] at h3

/-- **The index is additive** for reducing subspaces. -/
theorem Reduces.index_eq_add [CompleteSpace M] [CompleteSpace N] (h : T.Reduces M N)
    (hT : T.IsFredholm) (hd : Dense (T.domain : Set H)) :
    T.index = (T.part M N).index + (T.part Mᗮ Nᗮ).index := by
  obtain ⟨h1, h2⟩ := (h.isFredholm_iff hT.isClosed hd).1 hT
  have := hT.finiteDimensional_ker
  have := hT.finiteDimensional_ker_adjoint hd
  have h3 : ∀ x ∈ T.ker, M.starProjection x ∈ T.ker := fun x hx => by
    rw [mem_ker_iff_mem_graph] at hx ⊢
    simpa using h hx
  have h4 : ∀ y ∈ T†.ker, N.starProjection y ∈ T†.ker := fun y hy => by
    rw [mem_ker_iff_mem_graph] at hy ⊢
    simpa using h.adjoint hd hy
  rw [hT.index_eq hd, h1.index_eq (h.dense_domain_part hd),
    h2.index_eq (h.orthogonal.dense_domain_part hd), h.adjoint_part hd,
    h.orthogonal.adjoint_part hd, finrank_ker_part, finrank_ker_part, finrank_ker_part,
    finrank_ker_part, Submodule.finrank_eq_add_of_starProjection_mem h3,
    Submodule.finrank_eq_add_of_starProjection_mem h4]
  push_cast
  ring

/-! ### The non-zero eigenvalues -/

omit [CompleteSpace K] in
/-- If the adjoint of the densely defined operator `T` is bijective from its domain to `H`, then
`T.count E ≤ T†.count E`: a subspace for `T` is mapped by the inverse of `T†` to one for `T†`. -/
theorem count_le_count_adjoint (hd : Dense (T.domain : Set H))
    (h : Function.Bijective T†) : T.count E ≤ T†.count E := by
  let e : T†.domain ≃ₗ[𝕜] H := LinearEquiv.ofBijective T†.toFun h
  refine count_le_count_of_linearMap (e.symm.toLinearMap ∘ₗ T.domain.subtype) fun x hx => ?_
  set y := e.symm (x : H) with hy
  have h1 : T† y = x := e.apply_symm_apply _
  change ‖T† y‖ ^ 2 < E * ‖(y : K)‖ ^ 2
  have hx0 : 0 < ‖(x : H)‖ := by
    refine (norm_nonneg _).lt_of_ne' fun h0 => ?_
    rw [h0, zero_pow two_ne_zero, mul_zero] at hx
    exact (sq_nonneg _).not_gt hx
  have hy0 : 0 < ‖(y : K)‖ := by
    refine norm_pos_iff.2 fun h0 => hx0.ne' ?_
    rw [← h1, show y = 0 from Subtype.ext h0, map_zero, norm_zero]
  -- `‖x‖² = ⟪T† y, x⟫ = ⟪y, T x⟫ ≤ ‖y‖ ‖T x‖`
  have h2 : ‖(x : H)‖ ^ 2 ≤ ‖(y : K)‖ * ‖T x‖ := by
    have h3 : ⟪T† y, (x : H)⟫_𝕜 = ⟪(y : K), T x⟫_𝕜 := adjoint_isFormalAdjoint hd y x
    rw [h1] at h3
    rw [← inner_self_eq_norm_sq (𝕜 := 𝕜), h3]
    exact re_inner_le_norm _ _
  rw [h1]
  have h4 : (‖(x : H)‖ ^ 2) ^ 2 < E * ‖(y : K)‖ ^ 2 * ‖(x : H)‖ ^ 2 := by
    calc (‖(x : H)‖ ^ 2) ^ 2 ≤ (‖(y : K)‖ * ‖T x‖) ^ 2 := by gcongr
      _ = ‖(y : K)‖ ^ 2 * ‖T x‖ ^ 2 := by ring
      _ < ‖(y : K)‖ ^ 2 * (E * ‖(x : H)‖ ^ 2) := by gcongr
      _ = _ := by ring
  rw [sq (‖(x : H)‖ ^ 2)] at h4
  exact lt_of_mul_lt_mul_right h4 (sq_nonneg _)

/-- For an operator with closed range, the part between the complements of the kernels is
bijective. -/
theorem bijective_part_ker_orthogonal (hT : T.IsClosed) (hd : Dense (T.domain : Set H))
    (hr : _root_.IsClosed (Set.range T)) : Function.Bijective (T.part T.kerᗮ T†.kerᗮ) := by
  have : CompleteSpace T.ker := (isClosed_ker hT).completeSpace_coe
  constructor
  · change Function.Injective (T.part T.kerᗮ T†.kerᗮ).toFun
    rw [injective_iff_map_eq_zero]
    intro x hx
    have h1 : T (T.partIncl _ _ x) = 0 := congrArg Subtype.val hx
    have h2 : (x : (T.kerᗮ : Submodule 𝕜 H)).1 ∈ T.ker := mem_ker_iff.2 ⟨_, rfl, h1⟩
    exact Subtype.ext (Subtype.ext (inner_self_eq_zero.1 ((x : (T.kerᗮ : Submodule 𝕜 H)).2 _ h2)))
  · intro y
    have h1 : (y : K) ∈ T.toFun.range := by
      have h2 : _root_.IsClosed (T.toFun.range : Set K) := hr
      have h3 : T†.kerᗮ = T.toFun.range := by
        rw [ker_adjoint hd, Submodule.orthogonal_orthogonal_eq_closure,
          h2.submodule_topologicalClosure_eq]
      exact h3.le y.2
    obtain ⟨x, hx⟩ := h1
    obtain ⟨u, hu, hu'⟩ := T.exists_apply_eq_of_mem_ker_orthogonal x
    have h2 : T u = y := hu'.trans hx
    exact ⟨⟨⟨u, hu⟩, LinearPMap.mem_domain_part_iff.2 ⟨u.2, by
      rw [Subtype.coe_eta, h2]
      exact y.2⟩⟩, Subtype.ext h2⟩

namespace IsFredholm

/-- **Pairing of eigenvalues.** For a Fredholm operator the numbers of non-zero eigenvalues of
`T† T` and of `T T†` below `E` agree: `T.count E + dim ker T† = T†.count E + dim ker T`. -/
theorem count_add_finrank_ker_adjoint (hT : T.IsFredholm) (hd : Dense (T.domain : Set H))
    (hE : 0 < E) : T.count E + Module.finrank 𝕜 T†.ker = T†.count E + Module.finrank 𝕜 T.ker := by
  have hcl := hT.isClosed
  have hd' := adjoint_dense hcl.isClosable hd
  have hcl' := adjoint_isClosed hd
  have hTT : T†† = T := hcl.adjoint_adjoint hd
  have := hT.finiteDimensional_ker
  have := hT.finiteDimensional_ker_adjoint hd
  have h1 := reduces_ker hd
  have h2 : T†.Reduces T†.ker T.ker := h1.adjoint hd
  set B := T.part T.kerᗮ T†.kerᗮ with hB
  have hBd : Dense (B.domain : Set (T.kerᗮ : Submodule 𝕜 H)) := h1.orthogonal.dense_domain_part hd
  have hBa : B† = T†.part T†.kerᗮ T.kerᗮ := h1.orthogonal.adjoint_part hd
  have hBc : B.IsClosed := hcl.part
  have hb : Function.Bijective B := bijective_part_ker_orthogonal hcl hd hT.isClosed_range
  have hb' : Function.Bijective B† := by
    rw [hBa]
    have h3 := bijective_part_ker_orthogonal hcl' hd'
      (isClosed_range_adjoint hcl hd hT.isClosed_range)
    rwa [hTT] at h3
  have h3 : B.count E = B†.count E := by
    refine le_antisymm (count_le_count_adjoint hBd hb') ?_
    have h4 := count_le_count_adjoint (T := B†) (E := E) (adjoint_dense hBc.isClosable hBd) (by
      rw [hBc.adjoint_adjoint hBd]
      exact hb)
    rwa [hBc.adjoint_adjoint hBd] at h4
  rw [h1.count_eq_add, h2.count_eq_add, count_part_ker hE, count_part_ker hE, ← hBa, ← hB, h3]
  ring

/-- **The index by counting.** For a Fredholm operator and every `E > 0` for which the numbers of
eigenvalues of `T† T` and of `T T†` below `E` are finite, their difference is the index. -/
theorem index_eq_count_sub_count (hT : T.IsFredholm) (hd : Dense (T.domain : Set H))
    (hE : 0 < E) {n m : ℕ} (hn : T.count E = n) (hm : T†.count E = m) :
    T.index = (n : ℤ) - m := by
  have h1 := hT.count_add_finrank_ker_adjoint hd hE
  rw [hn, hm] at h1
  have h2 : n + Module.finrank 𝕜 T†.ker = m + Module.finrank 𝕜 T.ker := by exact_mod_cast h1
  rw [hT.index_eq hd]
  omega

end IsFredholm

end ker

end LinearPMap
