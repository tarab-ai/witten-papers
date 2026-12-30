/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Operators.EigenBasis
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# The number of eigenvalues below a bound

For an operator `T : H →ₗ.[𝕜] K` and a real number `E` we define `T.count E : ℕ∞` as the supremum
of the dimensions of the subspaces `L` of the domain with `‖T x‖ ^ 2 < E * ‖x‖ ^ 2` for all
`x ≠ 0` in `L`. This is the variational expression for the number of eigenvalues of `T† T` which
are smaller than `E`, with multiplicity. The definition needs no spectral theorem.

## Main definitions

* `LinearPMap.IsBelow T E L`: `‖T x‖ ^ 2 < E * ‖x‖ ^ 2` for all `x ≠ 0` in the subspace `L`.
* `LinearPMap.count T E`

## Main results

* `LinearPMap.natCast_le_count_iff`, `LinearPMap.card_le_count`: lower bounds by finite families
  of vectors.
* `LinearPMap.count_le_finrank`, `LinearPMap.count_le_natCast_iff`: upper bounds by finitely many
  linear conditions (Glazman's lemma).
* `LinearPMap.IsClosable.count_closure`, `LinearPMap.HasCore.count_domRestrict`: the number does
  not change if `T` is replaced by its closure, or restricted to a core.
* `LinearPMap.hasCompactEmbedding_iff_count_lt_top`: a closed operator has compact embedding if
  and only if all numbers `T.count E` are finite.
* `LinearPMap.count_le_sum`: localisation.
* `LinearPMap.IsSingularBasis.count_eq_encard`: `T.count E` is the number of the singular values
  with `s i ^ 2 < E`.
* `LinearPMap.count_eq_rank_ker`: the case where `T` has a gap above its kernel.
* `LinearPMap.card_le_count_of_gram`: lower bounds by almost orthonormal vectors.
-/

open Filter Topology WithLp
open scoped LinearPMap InnerProductSpace

variable {𝕜 H K : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [NormedAddCommGroup K] [InnerProductSpace 𝕜 K]

namespace LinearPMap

/-! ### Definition -/

/-- `‖T x‖ ^ 2 < E * ‖x‖ ^ 2` for all vectors `x ≠ 0` of `L`. -/
def IsBelow (T : H →ₗ.[𝕜] K) (E : ℝ) (L : Submodule 𝕜 T.domain) : Prop :=
  ∀ x ∈ L, x ≠ 0 → ‖T x‖ ^ 2 < E * ‖(x : H)‖ ^ 2

/-- The number of eigenvalues of `T† T` below `E`, by the variational principle: the supremum of
the dimensions of the subspaces of the domain on which `‖T x‖ ^ 2 < E * ‖x‖ ^ 2`. -/
noncomputable def count (T : H →ₗ.[𝕜] K) (E : ℝ) : ℕ∞ :=
  ⨆ (L : Submodule 𝕜 T.domain) (_ : T.IsBelow E L), Cardinal.toENat (Module.rank 𝕜 L)

variable {T : H →ₗ.[𝕜] K} {E : ℝ}

theorem IsBelow.mono {E' : ℝ} {L L' : Submodule 𝕜 T.domain} (h : T.IsBelow E L) (hL : L' ≤ L)
    (hE : E ≤ E') : T.IsBelow E' L' := fun x hx h0 =>
  (h x (hL hx) h0).trans_le (mul_le_mul_of_nonneg_right hE (sq_nonneg _))

theorem IsBelow.rank_le_count {L : Submodule 𝕜 T.domain} (h : T.IsBelow E L) :
    Cardinal.toENat (Module.rank 𝕜 L) ≤ T.count E :=
  le_iSup₂_of_le L h le_rfl

theorem count_mono : Monotone T.count := fun _ _ hE =>
  iSup₂_le fun _ hL => (hL.mono le_rfl hE).rank_le_count

/-! ### Lower bounds -/

/-- A finite family `v` of vectors in the domain with `‖T x‖ ^ 2 < E * ‖x‖ ^ 2` for all non-trivial
linear combinations `x` gives a lower bound. (The hypothesis contains the linear independence.) -/
theorem card_le_count {ι : Type*} [Fintype ι] (v : ι → T.domain)
    (h : ∀ c : ι → 𝕜, c ≠ 0 →
      ‖T (∑ i, c i • v i)‖ ^ 2 < E * ‖((∑ i, c i • v i : T.domain) : H)‖ ^ 2) :
    (Fintype.card ι : ℕ∞) ≤ T.count E := by
  have hli : LinearIndependent 𝕜 v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    by_contra! hne
    have h1 := h c (fun h0 => hne.elim fun i hi => hi (congrFun h0 i))
    rw [hc, map_zero, Submodule.coe_zero, norm_zero, norm_zero, zero_pow two_ne_zero,
      mul_zero] at h1
    exact lt_irrefl _ h1
  have hb : T.IsBelow E (Submodule.span 𝕜 (Set.range v)) := by
    intro x hx hx0
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun 𝕜).1 hx
    refine h c fun h0 => hx0 ?_
    simp [h0]
  refine le_trans (le_of_eq ?_) hb.rank_le_count
  have := Module.Finite.span_of_finite 𝕜 (Set.finite_range v)
  rw [← Module.finrank_eq_rank, finrank_span_eq_card hli, Cardinal.toENat_nat]

/-- The number `T.count E` is at least `N` if and only if there are `N` vectors in the domain such
that `‖T x‖ ^ 2 < E * ‖x‖ ^ 2` for all non-trivial linear combinations `x`. -/
theorem natCast_le_count_iff {N : ℕ} : (N : ℕ∞) ≤ T.count E ↔
    ∃ v : Fin N → T.domain, ∀ c : Fin N → 𝕜, c ≠ 0 →
      ‖T (∑ i, c i • v i)‖ ^ 2 < E * ‖((∑ i, c i • v i : T.domain) : H)‖ ^ 2 := by
  constructor
  · intro h
    obtain ⟨L, hL, hL'⟩ : ∃ L : Submodule 𝕜 T.domain, T.IsBelow E L ∧
        (N : ℕ∞) ≤ Cardinal.toENat (Module.rank 𝕜 L) := by
      cases N with
      | zero => exact ⟨⊥, fun x hx h0 => absurd ((Submodule.mem_bot 𝕜).1 hx) h0, by simp⟩
      | succ n =>
        have h1 : (n : ℕ∞) < T.count E := lt_of_lt_of_le (by exact_mod_cast n.lt_succ_self) h
        obtain ⟨L, h2⟩ := lt_iSup_iff.1 h1
        obtain ⟨hL, h3⟩ := lt_iSup_iff.1 h2
        exact ⟨L, hL, by simpa using Order.add_one_le_of_lt h3⟩
    rw [Cardinal.natCast_le_toENat] at hL'
    obtain ⟨f, hf⟩ := exists_linearIndependent_of_le_rank hL'
    refine ⟨fun i => f i, fun c hc => ?_⟩
    have h1 : ∑ i, c i • (f i : T.domain) = ((∑ i, c i • f i : L) : T.domain) := by
      rw [Submodule.coe_sum]
      rfl
    rw [h1]
    refine hL _ (Subtype.property _) fun h0 => hc (funext fun i => ?_)
    exact Fintype.linearIndependent_iff.1 hf c (Subtype.ext h0) i
  · rintro ⟨v, hv⟩
    simpa using card_le_count v hv

/-- Comparison of two operators by a linear map `J` between their domains which preserves the
inequality in the definition of `count`. -/
theorem count_le_count_of_linearMap {H' K' : Type*} [NormedAddCommGroup H']
    [InnerProductSpace 𝕜 H'] [NormedAddCommGroup K'] [InnerProductSpace 𝕜 K']
    {T' : H' →ₗ.[𝕜] K'} {E' : ℝ} (J : T.domain →ₗ[𝕜] T'.domain)
    (h : ∀ u, ‖T u‖ ^ 2 < E * ‖(u : H)‖ ^ 2 → ‖T' (J u)‖ ^ 2 < E' * ‖(J u : H')‖ ^ 2) :
    T.count E ≤ T'.count E' := by
  refine ENat.forall_natCast_le_iff_le.1 fun N hN => ?_
  obtain ⟨v, hv⟩ := natCast_le_count_iff.1 hN
  refine natCast_le_count_iff.2 ⟨fun i => J (v i), fun c hc => ?_⟩
  have h1 : ∑ i, c i • J (v i) = J (∑ i, c i • v i) := by
    rw [_root_.map_sum]
    exact Finset.sum_congr rfl fun i _ => (_root_.map_smul _ _ _).symm
  rw [h1]
  exact h _ (hv c hc)

/-- The number `count` depends only on the domain with the two norms `‖u‖` and `‖T u‖`. -/
theorem count_eq_of_linearEquiv {H' K' : Type*} [NormedAddCommGroup H'] [InnerProductSpace 𝕜 H']
    [NormedAddCommGroup K'] [InnerProductSpace 𝕜 K'] {T' : H' →ₗ.[𝕜] K'}
    (J : T.domain ≃ₗ[𝕜] T'.domain) (h : ∀ u, ‖(J u : H')‖ = ‖(u : H)‖)
    (h' : ∀ u, ‖T' (J u)‖ = ‖T u‖) (E : ℝ) : T.count E = T'.count E := by
  refine le_antisymm (count_le_count_of_linearMap J.toLinearMap fun u hu => ?_)
    (count_le_count_of_linearMap J.symm.toLinearMap fun u hu => ?_)
  · rw [LinearEquiv.coe_toLinearMap, h, h']
    exact hu
  · rwa [LinearEquiv.coe_toLinearMap, ← h, ← h', J.apply_symm_apply]

/-- An extension of the operator has at least as many eigenvalues below `E`. -/
theorem count_le_of_le {T' : H →ₗ.[𝕜] K} (h : T ≤ T') : T.count E ≤ T'.count E := by
  refine ENat.forall_natCast_le_iff_le.1 fun N hN => ?_
  obtain ⟨v, hv⟩ := natCast_le_count_iff.1 hN
  refine natCast_le_count_iff.2 ⟨fun i => ⟨v i, h.1 (v i).2⟩, fun c hc => ?_⟩
  have h1 : ((∑ i, c i • v i : T.domain) : H) =
      (∑ i, c i • (⟨v i, h.1 (v i).2⟩ : T'.domain) : T'.domain) := by
    rw [Submodule.coe_sum, Submodule.coe_sum]
    rfl
  rw [← h1, ← h.2 h1]
  exact hv c hc

/-! ### Closures and cores -/

/-- If every vector of the domain of `T'` is a limit, in the graph norm, of vectors of the domain
of `T ≤ T'`, the two operators have the same number of eigenvalues below `E`. -/
theorem count_eq_of_approx {T' : H →ₗ.[𝕜] K} (h : T ≤ T') (happrox : ∀ x : T'.domain,
    ∃ u : ℕ → T.domain, Tendsto (fun n => (u n : H)) atTop (𝓝 x) ∧
      Tendsto (fun n => T (u n)) atTop (𝓝 (T' x))) : T.count E = T'.count E := by
  refine le_antisymm (count_le_of_le h) (ENat.forall_natCast_le_iff_le.1 fun N hN => ?_)
  obtain ⟨v, hv⟩ := natCast_le_count_iff.1 hN
  choose u hu hu' using fun i => happrox (v i)
  -- the inequality depends only on the values of `x` and `T x`
  let q : (Fin N → H × K) → (Fin N → 𝕜) → ℝ := fun z c =>
    ‖∑ i, c i • (z i).2‖ ^ 2 - E * ‖∑ i, c i • (z i).1‖ ^ 2
  have hq : Continuous fun p : (Fin N → H × K) × (Fin N → 𝕜) => q p.1 p.2 := by
    fun_prop
  have hqT (S : H →ₗ.[𝕜] K) (w : Fin N → S.domain) (c : Fin N → 𝕜) :
      q (fun i => (w i, S (w i))) c =
        ‖S (∑ i, c i • w i)‖ ^ 2 - E * ‖((∑ i, c i • w i : S.domain) : H)‖ ^ 2 := by
    rw [Submodule.coe_sum, ← toFun_eq_coe, _root_.map_sum]
    simp only [_root_.map_smul, Submodule.coe_smul]
    rfl
  have hlim : Tendsto (fun n i => ((u i n : H), T (u i n))) atTop
      (𝓝 fun i => ((v i : H), T' (v i))) :=
    tendsto_pi_nhds.2 fun i => (hu i).prodMk_nhds (hu' i)
  have h1 : ∀ᶠ z in 𝓝 (fun i => ((v i : H), T' (v i))),
      ∀ c ∈ Metric.sphere (0 : Fin N → 𝕜) 1, q z c < 0 := by
    refine (isCompact_sphere _ _).eventually_forall_of_forall_eventually fun c hc => ?_
    refine hq.continuousAt.eventually_lt continuousAt_const ?_
    change q (fun i => ((v i : H), T' (v i))) c < 0
    rw [hqT]
    exact sub_neg.2 (hv c (ne_zero_of_mem_unit_sphere ⟨c, hc⟩))
  obtain ⟨n, hn⟩ := (hlim.eventually h1).exists
  refine natCast_le_count_iff.2 ⟨fun i => u i n, fun c hc => ?_⟩
  -- by homogeneity it is enough to know the inequality on the sphere
  have hc0 : 0 < ‖c‖ := norm_pos_iff.2 hc
  have h2 := hn (((‖c‖⁻¹ : ℝ) : 𝕜) • c) (by
    rw [mem_sphere_zero_iff_norm, norm_smul, RCLike.norm_ofReal, abs_inv, abs_norm,
      inv_mul_cancel₀ hc0.ne'])
  have h3 : q (fun i => ((u i n : H), T (u i n))) (((‖c‖⁻¹ : ℝ) : 𝕜) • c) =
      (‖c‖⁻¹) ^ 2 * q (fun i => ((u i n : H), T (u i n))) c := by
    simp only [q, Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum, norm_smul,
      RCLike.norm_ofReal, abs_inv, abs_norm, mul_pow]
    ring
  rw [h3, hqT] at h2
  exact sub_neg.1 ((pos_iff_neg_of_mul_neg h2).1 (by positivity))

theorem IsClosable.count_closure (hT : T.IsClosable) : T.closure.count E = T.count E :=
  (count_eq_of_approx T.le_closure fun x => hT.exists_seq x).symm

/-- It is enough to consider subspaces of a core. -/
theorem HasCore.count_domRestrict (hT : T.IsClosed) {S : Submodule 𝕜 H} (hS : T.HasCore S) :
    (T.domRestrict S).count E = T.count E := by
  refine count_eq_of_approx domRestrict_le fun x => ?_
  obtain ⟨u, hu, h1, h2⟩ := (hasCore_iff_exists_seq hT hS.le_domain).1 hS x
  exact ⟨fun n => ⟨u n, hu n, (u n).2⟩, h1, h2⟩

/-! ### Upper bounds -/

/-- **Glazman's lemma**, first half: if `E * ‖u‖ ^ 2 ≤ ‖T u‖ ^ 2` for all `u` in the kernel of a
linear map to a space of dimension `N`, then `T.count E ≤ N`. -/
theorem count_le_finrank {V : Type*} [AddCommGroup V] [Module 𝕜 V] [FiniteDimensional 𝕜 V]
    (l : T.domain →ₗ[𝕜] V) (h : ∀ u, l u = 0 → E * ‖(u : H)‖ ^ 2 ≤ ‖T u‖ ^ 2) :
    T.count E ≤ Module.finrank 𝕜 V := by
  refine ENat.forall_natCast_le_iff_le.1 fun N hN => ?_
  obtain ⟨v, hv⟩ := natCast_le_count_iff.1 hN
  by_contra! hlt
  have hlt' : Module.finrank 𝕜 V < N := by exact_mod_cast hlt
  let f : (Fin N → 𝕜) →ₗ[𝕜] V := l ∘ₗ Fintype.linearCombination 𝕜 v
  have h1 : f.ker ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by simpa using hlt')
  obtain ⟨c, hc, hc0⟩ := (Submodule.ne_bot_iff _).1 h1
  have h2 := h _ (LinearMap.mem_ker.1 hc)
  rw [Fintype.linearCombination_apply] at h2
  exact (hv c hc0).not_ge h2

/-- An upper bound by the dimension of a subspace `M` such that `E * ‖u‖ ^ 2 ≤ ‖T u‖ ^ 2` for all
`u ⟂ M` in the domain. -/
theorem count_le_finrank_of_orthogonal (M : Submodule 𝕜 H) [FiniteDimensional 𝕜 M]
    (h : ∀ u : T.domain, (u : H) ∈ Mᗮ → E * ‖(u : H)‖ ^ 2 ≤ ‖T u‖ ^ 2) :
    T.count E ≤ Module.finrank 𝕜 M :=
  count_le_finrank ((M.orthogonalProjectionOnto : H →ₗ[𝕜] M) ∘ₗ T.domain.subtype)
    fun u hu => h u (Submodule.orthogonalProjectionOnto_eq_zero_iff.1 hu)

/-- **Glazman's lemma**, second half: if `T.count E ≤ N`, there are `N` linear conditions,
continuous for the graph norm, which imply `E * ‖u‖ ^ 2 ≤ ‖T u‖ ^ 2`. -/
theorem exists_clm_of_count_le {N : ℕ} (h : T.count E ≤ N) :
    ∃ l : T.graphL2 →L[𝕜] (Fin N → 𝕜),
      ∀ u : T.domain, l (T.toGraph u) = 0 → E * ‖(u : H)‖ ^ 2 ≤ ‖T u‖ ^ 2 := by
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.1 (ne_top_of_le_ne_top (ENat.natCast_ne_top N) h)
  have hmN : m ≤ N := by
    rw [← hm] at h
    exact_mod_cast h
  obtain ⟨v, hv⟩ := natCast_le_count_iff.1 hm.le
  -- the conditions are `⟪T (v i), T u⟫ = E * ⟪v i, u⟫`
  let w : Fin m → T.graphL2 →L[𝕜] 𝕜 := fun i =>
    (innerSL 𝕜 (T (v i))) ∘L T.graphSnd - (E : 𝕜) • (innerSL 𝕜 (v i : H)) ∘L T.graphFst
  have hw (i : Fin m) (u : T.domain) :
      w i (T.toGraph u) = ⟪T (v i), T u⟫_𝕜 - E * ⟪(v i : H), (u : H)⟫_𝕜 := rfl
  refine ⟨ContinuousLinearMap.pi fun i => if hi : (i : ℕ) < m then w ⟨i, hi⟩ else 0,
    fun u hu => ?_⟩
  have h1 (i : Fin m) : ⟪T (v i), T u⟫_𝕜 = E * ⟪(v i : H), (u : H)⟫_𝕜 := by
    have h2 := congrFun hu ⟨i, i.2.trans_le hmN⟩
    simp only [ContinuousLinearMap.coe_pi', i.2, dite_true, Pi.zero_apply] at h2
    rw [← sub_eq_zero, ← hw]
    exact h2
  by_contra! hlt
  -- otherwise `u` could be added to the vectors `v i`
  have h3 : ((m + 1 : ℕ) : ℕ∞) ≤ T.count E := by
    refine natCast_le_count_iff.2 ⟨Fin.cons u v, fun c hc => ?_⟩
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    set x : T.domain := ∑ i : Fin m, c i.succ • v i with hx
    have h4 : ⟪T x, T u⟫_𝕜 = E * ⟪(x : H), (u : H)⟫_𝕜 := by
      rw [hx, Submodule.coe_sum, ← toFun_eq_coe, _root_.map_sum, sum_inner, sum_inner,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [_root_.map_smul, Submodule.coe_smul, inner_smul_left, inner_smul_left, toFun_eq_coe,
        h1]
      ring
    have h5 : RCLike.re ⟪T (c 0 • u), T x⟫_𝕜 = E * RCLike.re ⟪((c 0 • u : T.domain) : H), x⟫_𝕜 := by
      rw [map_smul, Submodule.coe_smul, inner_re_symm, inner_smul_right, h4,
        inner_re_symm (c 0 • (u : H)), inner_smul_right, mul_left_comm, RCLike.re_ofReal_mul]
    rw [map_add, Submodule.coe_add, norm_add_sq (𝕜 := 𝕜), norm_add_sq (𝕜 := 𝕜), h5, map_smul,
      Submodule.coe_smul, norm_smul, norm_smul]
    have h6 : ‖T x‖ ^ 2 ≤ E * ‖(x : H)‖ ^ 2 := by
      by_cases h0 : (fun i : Fin m => c i.succ) = 0
      · have : x = 0 := by
          rw [hx]
          exact Finset.sum_eq_zero fun i _ => by rw [congrFun h0 i, Pi.zero_apply, zero_smul]
        rw [this, map_zero, Submodule.coe_zero, norm_zero, norm_zero]
        simp
      · exact (hv _ h0).le
    by_cases h7 : c 0 = 0
    · -- then the other coefficients are not all zero
      have h0 : (fun i : Fin m => c i.succ) ≠ 0 := fun h0 => hc (by
        ext i
        refine Fin.cases h7 (fun j => congrFun h0 j) i)
      have h8 : ‖T x‖ ^ 2 < E * ‖(x : H)‖ ^ 2 := hv _ h0
      rw [h7, zero_smul, norm_zero, inner_zero_left, _root_.map_zero]
      simpa using h8
    · have h8 : 0 < ‖c 0‖ ^ 2 := by positivity
      nlinarith [mul_lt_mul_of_pos_left hlt h8]
  rw [← hm] at h3
  exact absurd h3 (by exact_mod_cast (Nat.lt_succ_self m).not_ge)

/-- **Glazman's lemma**: `T.count E ≤ N` if and only if there are `N` linear conditions on the
domain which imply `E * ‖u‖ ^ 2 ≤ ‖T u‖ ^ 2`. -/
theorem count_le_natCast_iff {N : ℕ} : T.count E ≤ N ↔
    ∃ l : T.domain →ₗ[𝕜] (Fin N → 𝕜), ∀ u, l u = 0 → E * ‖(u : H)‖ ^ 2 ≤ ‖T u‖ ^ 2 := by
  constructor
  · intro h
    obtain ⟨l, hl⟩ := exists_clm_of_count_le h
    exact ⟨(l : T.graphL2 →ₗ[𝕜] (Fin N → 𝕜)) ∘ₗ T.toGraph, hl⟩
  · rintro ⟨l, hl⟩
    simpa using count_le_finrank l hl

theorem count_eq_zero_iff :
    T.count E = 0 ↔ ∀ u : T.domain, E * ‖(u : H)‖ ^ 2 ≤ ‖T u‖ ^ 2 := by
  rw [← nonpos_iff_eq_zero, ← Nat.cast_zero, count_le_natCast_iff]
  constructor
  · rintro ⟨l, hl⟩ v
    exact hl v (Subsingleton.elim _ _)
  · exact fun h => ⟨0, fun _ _ => h _⟩

theorem count_of_nonpos (hE : E ≤ 0) : T.count E = 0 :=
  count_eq_zero_iff.2 fun _ =>
    (mul_nonpos_of_nonpos_of_nonneg hE (sq_nonneg _)).trans (sq_nonneg _)

/-- The kernel of `T` contributes for every `E > 0`. -/
theorem finrank_ker_le_count [FiniteDimensional 𝕜 T.ker] (hE : 0 < E) :
    (Module.finrank 𝕜 T.ker : ℕ∞) ≤ T.count E := by
  let b := Module.finBasis 𝕜 T.ker
  choose v hv hv' using fun i => mem_ker_iff.1 (b i).2
  have h := card_le_count (E := E) v fun c hc => by
    have h1 : T (∑ i, c i • v i) = 0 := by
      rw [← toFun_eq_coe, _root_.map_sum]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [_root_.map_smul, toFun_eq_coe, hv', smul_zero]
    have h2 : ((∑ i, c i • v i : T.domain) : H) = ((∑ i, c i • b i : T.ker) : H) := by
      rw [Submodule.coe_sum, Submodule.coe_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [Submodule.coe_smul, Submodule.coe_smul, hv]
    have h3 : ∑ i, c i • b i ≠ 0 := fun h0 =>
      hc (funext (Fintype.linearIndependent_iff.1 b.linearIndependent c h0))
    rw [h1, h2, norm_zero, zero_pow two_ne_zero]
    exact mul_pos hE (pow_pos (norm_pos_iff.2 fun h0 => h3 (Subtype.ext h0)) 2)
  simpa using h

/-! ### Compact embedding -/

/-- If `T` has compact embedding, there are finitely many eigenvalues below every bound. -/
theorem HasCompactEmbedding.count_lt_top (hT : T.HasCompactEmbedding) (E : ℝ) :
    T.count E < ⊤ := by
  rw [lt_top_iff_ne_top]
  intro htop
  -- otherwise there is an infinite orthonormal sequence on which `T` is bounded
  obtain ⟨f, hf, hf'⟩ := exists_seq_of_forall_finset_exists
    (fun x : T.domain => ‖(x : H)‖ = 1 ∧ ‖T x‖ ^ 2 ≤ E) (fun x y => ⟪(x : H), (y : H)⟫_𝕜 = 0)
    fun s _ => by
      have h1 : ((s.card + 1 : ℕ) : ℕ∞) ≤ T.count E := htop ▸ le_top
      by_contra! hcon
      have h2 : T.count E ≤ s.card := by
        have h3 := count_le_finrank (T := T) (E := E) (V := s → 𝕜)
          (LinearMap.pi fun x => (innerₛₗ 𝕜 ((x : T.domain) : H)) ∘ₗ T.domain.subtype)
          fun u hu => by
            rcases eq_or_ne u 0 with rfl | hu0
            · simp
            have hpos : 0 < ‖(u : H)‖ := norm_pos_iff.2 fun h => hu0 (Subtype.ext h)
            by_contra! hlt
            obtain ⟨x, hx, hx'⟩ := hcon (((‖(u : H)‖⁻¹ : ℝ) : 𝕜) • u) (by
              rw [Submodule.coe_smul, map_smul, norm_smul, norm_smul, RCLike.norm_ofReal,
                abs_inv, abs_norm, mul_pow, inv_pow]
              refine ⟨inv_mul_cancel₀ hpos.ne', ?_⟩
              rw [inv_mul_le_iff₀ (by positivity), mul_comm]
              exact hlt.le)
            refine hx' ?_
            rw [Submodule.coe_smul, inner_smul_right]
            have h4 : ⟪(x : H), (u : H)⟫_𝕜 = 0 := congrFun hu ⟨x, hx⟩
            rw [h4, mul_zero]
        simpa using h3
      exact absurd (h1.trans h2) (by exact_mod_cast (Nat.lt_succ_self _).not_ge)
  have horth : Orthonormal 𝕜 fun n => (f n : H) := by
    refine ⟨fun n => (hf n).1, fun m n hmn => ?_⟩
    rcases hmn.lt_or_gt with h | h
    · exact hf' m n h
    · exact inner_eq_zero_symm.1 (hf' n m h)
  have := hT.finite_of_orthonormal horth (√E) fun n =>
    ⟨(f n).2, Real.le_sqrt_of_sq_le (hf n).2⟩
  exact not_finite ℕ

/-- **Compact embedding by counting.** A closed operator has compact embedding if and only if the
number of eigenvalues of `T† T` below every bound is finite. -/
theorem hasCompactEmbedding_iff_count_lt_top [CompleteSpace H] [CompleteSpace K]
    (hT : T.IsClosed) : T.HasCompactEmbedding ↔ ∀ E, T.count E < ⊤ := by
  refine ⟨fun h E => h.count_lt_top E, fun h => ?_⟩
  have := completeSpace_graphL2 hT
  refine hasCompactEmbedding_of_approx fun ε hε => ?_
  obtain ⟨N, hN⟩ := ENat.ne_top_iff_exists.1 (h (ε⁻¹ ^ 2)).ne
  obtain ⟨l, hl⟩ := exists_clm_of_count_le hN.ge
  -- project onto the orthogonal complement of the kernel of `l`
  set Z : Submodule 𝕜 T.graphL2 := (l : T.graphL2 →ₗ[𝕜] (Fin N → 𝕜)).ker with hZ
  have hZc : _root_.IsClosed (Z : Set T.graphL2) := l.isClosed_ker
  have : CompleteSpace Z := hZc.completeSpace_coe
  have hfin : FiniteDimensional 𝕜 Zᗮ := by
    refine FiniteDimensional.of_injective ((l : T.graphL2 →ₗ[𝕜] (Fin N → 𝕜)) ∘ₗ Zᗮ.subtype) ?_
    rw [injective_iff_map_eq_zero]
    intro z hz
    have h1 : (z : T.graphL2) ∈ Z := hz
    exact Subtype.ext (inner_self_eq_zero.1 (z.2 z h1))
  have : LocallyCompactSpace Zᗮ := by
    have := FiniteDimensional.proper_rclike 𝕜 Zᗮ
    infer_instance
  refine ⟨T.graphFst ∘L Zᗮ.subtypeL ∘L Zᗮ.orthogonalProjectionOnto, ?_, fun x => ?_⟩
  · have h1 : IsCompactOperator (id : Zᗮ → Zᗮ) :=
      isCompactOperator_id_iff_locallyCompactSpace.2 inferInstance
    exact (h1.comp_clm Zᗮ.orthogonalProjectionOnto).clm_comp (T.graphFst ∘L Zᗮ.subtypeL)
  · obtain ⟨y, hy⟩ := T.toGraph_surjective (Z.starProjection (T.toGraph x))
    have h1 : (x : H) - (T.graphFst ∘L Zᗮ.subtypeL ∘L Zᗮ.orthogonalProjectionOnto)
        (T.toGraph x) = y := by
      have h2 := Z.starProjection_add_starProjection_orthogonal (T.toGraph x)
      have h3 := congrArg T.graphFst h2
      rw [_root_.map_add, ← hy, graphFst_toGraph, graphFst_toGraph] at h3
      exact (eq_sub_of_add_eq h3).symm
    rw [h1]
    have h4 : y.1 = y ∧ l (T.toGraph y) = 0 := ⟨rfl, by
      rw [hy]
      exact Z.starProjection_apply_mem _⟩
    have h5 := hl y h4.2
    have h6 : ‖T.toGraph y‖ ≤ ‖T.toGraph x‖ := by
      rw [hy]
      exact Z.norm_starProjection_apply_le _
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow]
    calc ‖(y : H)‖ ^ 2 = ε ^ 2 * (ε⁻¹ ^ 2 * ‖(y : H)‖ ^ 2) := by field_simp
      _ ≤ ε ^ 2 * ‖T.toGraph y‖ ^ 2 := by
        gcongr
        rw [norm_sq_toGraph]
        exact h5.trans (le_add_of_nonneg_left (sq_nonneg _))
      _ ≤ ε ^ 2 * ‖T.toGraph x‖ ^ 2 := by gcongr

/-! ### Localisation -/

/-- **Localised counting.** Let `J j : H → H' j` be finitely many linear maps with
`∑ ‖J j u‖ ^ 2 = ‖u‖ ^ 2`, which map the domain of `T` into the domains of operators `T' j`, such
that `∑ ‖T' j (J j u)‖ ^ 2 ≤ ‖T u‖ ^ 2 + C * ‖u‖ ^ 2`. Then the number of eigenvalues of `T† T`
below `E` is at most the sum of the numbers for the operators `T' j` and `E + C`. -/
theorem count_le_sum {ι : Type*} [Fintype ι] {H' K' : ι → Type*}
    [∀ j, NormedAddCommGroup (H' j)] [∀ j, InnerProductSpace 𝕜 (H' j)]
    [∀ j, NormedAddCommGroup (K' j)] [∀ j, InnerProductSpace 𝕜 (K' j)]
    (T' : ∀ j, H' j →ₗ.[𝕜] K' j) (J : ∀ j, H →ₗ[𝕜] H' j) (C : ℝ)
    (hJ : ∀ u : T.domain, ∑ j, ‖J j u‖ ^ 2 = ‖(u : H)‖ ^ 2)
    (hdom : ∀ (u : T.domain) (j : ι), J j u ∈ (T' j).domain)
    (h : ∀ u : T.domain,
      ∑ j, ‖T' j ⟨J j u, hdom u j⟩‖ ^ 2 ≤ ‖T u‖ ^ 2 + C * ‖(u : H)‖ ^ 2) :
    T.count E ≤ ∑ j, (T' j).count (E + C) := by
  by_cases htop : ∃ j, (T' j).count (E + C) = ⊤
  · obtain ⟨j, hj⟩ := htop
    refine le_top.trans (hj.ge.trans ?_)
    exact Finset.single_le_sum (f := fun j => (T' j).count (E + C)) (fun _ _ => zero_le)
      (Finset.mem_univ j)
  · push Not at htop
    choose N hN using fun j => ENat.ne_top_iff_exists.1 (htop j)
    choose l hl using fun j => count_le_natCast_iff.1 (hN j).ge
    let f : T.domain →ₗ[𝕜] (∀ j, Fin (N j) → 𝕜) := LinearMap.pi fun j =>
      l j ∘ₗ ((J j ∘ₗ T.domain.subtype).codRestrict (T' j).domain fun u => hdom u j)
    have h1 := count_le_finrank (T := T) (E := E) f fun u hu => by
      have h2 (j : ι) := hl j ⟨J j u, hdom u j⟩ (congrFun hu j)
      have h3 := (Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => h2 j).trans (h u)
      rw [← Finset.mul_sum] at h3
      have h4 : ∑ j, ‖((⟨J j u, hdom u j⟩ : (T' j).domain) : H' j)‖ ^ 2 = ‖(u : H)‖ ^ 2 := hJ u
      rw [h4] at h3
      linarith
    refine h1.trans (le_of_eq ?_)
    rw [Module.finrank_pi_fintype]
    push_cast
    exact Finset.sum_congr rfl fun j _ => by rw [← hN j, Module.finrank_fin_fun]

/-- Comparison of two operators by an isometry. -/
theorem count_le_count_of_isometry {H' K' : Type*} [NormedAddCommGroup H']
    [InnerProductSpace 𝕜 H'] [NormedAddCommGroup K'] [InnerProductSpace 𝕜 K']
    (T' : H' →ₗ.[𝕜] K') (J : H →ₗᵢ[𝕜] H') (C : ℝ) (hdom : ∀ u : T.domain, J u ∈ T'.domain)
    (h : ∀ u : T.domain, ‖T' ⟨J u, hdom u⟩‖ ^ 2 ≤ ‖T u‖ ^ 2 + C * ‖(u : H)‖ ^ 2) :
    T.count E ≤ T'.count (E + C) := by
  have := count_le_sum (T := T) (E := E) (ι := Unit) (fun _ => T') (fun _ => J.toLinearMap) C
    (fun u => by simp) (fun u _ => hdom u) (fun u => by simpa using h u)
  simpa using this

/-! ### Comparison with eigenvalues -/

/-- **The number of eigenvalues.** If `b` is a Hilbert basis which diagonalises `T† T`, with values
`s i ^ 2`, then `T.count E` is the number of the `i` with `s i ^ 2 < E`. -/
theorem IsSingularBasis.count_eq_encard [CompleteSpace K] {ι : Type*} {b : HilbertBasis ι 𝕜 H}
    {s : ι → ℝ} (hb : T.IsSingularBasis b s) (hT : T.IsClosed) (E : ℝ) :
    T.count E = {i | s i ^ 2 < E}.encard := by
  classical
  refine le_antisymm ?_ (ENat.forall_natCast_le_iff_le.1 fun N hN => ?_)
  · by_cases hfin : {i | s i ^ 2 < E}.Finite
    · have := hfin.fintype
      have h1 := count_le_finrank (T := T) (E := E) (V := {i | s i ^ 2 < E} → 𝕜)
        (LinearMap.pi fun i => (innerₛₗ 𝕜 (b i)) ∘ₗ T.domain.subtype) fun u hu => by
          refine hasSum_le (fun i => ?_) ((b.hasSum_norm_inner_sq (u : H)).mul_left E)
            (hb.hasSum_norm_sq hT u)
          by_cases hi : s i ^ 2 < E
          · have h2 : ⟪b i, (u : H)⟫_𝕜 = 0 := congrFun hu ⟨i, hi⟩
            rw [h2, norm_zero]
            simp
          · exact mul_le_mul_of_nonneg_right (not_lt.1 hi) (sq_nonneg _)
      refine h1.trans (le_of_eq ?_)
      rw [Module.finrank_fintype_fun_eq_card, Set.encard_eq_coe_toFinset_card,
        Set.toFinset_card]
    · rw [Set.encard_eq_top_iff.2 hfin]
      exact le_top
  · obtain ⟨t, ht, ht'⟩ := Set.exists_subset_encard_eq hN
    have hfin : t.Finite := Set.finite_of_encard_eq_coe ht'
    obtain ⟨F, rfl⟩ := hfin.exists_finset_coe
    rw [Set.encard_coe_eq_coe_finsetCard] at ht'
    rw [← ht', ← Fintype.card_coe]
    refine card_le_count (fun i : F => ⟨b i, hb.mem_domain i⟩) fun c hc => ?_
    -- extend the coefficients by zero
    let c' : ι → 𝕜 := fun i => if hi : i ∈ F then c ⟨i, hi⟩ else 0
    have h1 (i : F) : c i = c' i := by simp [c']
    have h2 : ∑ i : F, c i • (⟨b i, hb.mem_domain i⟩ : T.domain) =
        ∑ i ∈ F, c' i • ⟨b i, hb.mem_domain i⟩ := by
      rw [← Finset.sum_coe_sort F]
      exact Finset.sum_congr rfl fun i _ => by rw [h1]
    have h3 : ((∑ i ∈ F, c' i • (⟨b i, hb.mem_domain i⟩ : T.domain) : T.domain) : H) =
        ∑ i ∈ F, c' i • b i := by
      rw [Submodule.coe_sum]
      rfl
    have h4 : ‖∑ i ∈ F, c' i • b i‖ ^ 2 = ∑ i ∈ F, ‖c' i‖ ^ 2 := by
      have h5 := b.orthonormal.inner_sum c' c' F
      rw [inner_self_eq_norm_sq_to_K] at h5
      simp only [RCLike.conj_mul] at h5
      exact_mod_cast h5
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.1 hc
    rw [h2, h3, h4, ← toFun_eq_coe, _root_.map_sum]
    simp only [_root_.map_smul, toFun_eq_coe]
    rw [hb.norm_sq_sum, Finset.mul_sum]
    refine Finset.sum_lt_sum
      (fun i hi => mul_le_mul_of_nonneg_right (ht hi).le (sq_nonneg _)) ⟨i₀, i₀.2, ?_⟩
    refine mul_lt_mul_of_pos_right (ht i₀.2) ?_
    rw [← h1]
    exact pow_pos (norm_pos_iff.2 hi₀) 2

/-- Below a gap, `T.count E` is the dimension of the kernel. -/
theorem count_eq_rank_ker [FiniteDimensional 𝕜 T.ker] {δ : ℝ} (hδ : 0 ≤ δ) (hE : 0 < E)
    (hE' : E ≤ δ ^ 2) (h : ∀ u : T.domain, (u : H) ∈ T.kerᗮ → δ * ‖(u : H)‖ ≤ ‖T u‖) :
    T.count E = Module.finrank 𝕜 T.ker := by
  refine le_antisymm (count_le_finrank_of_orthogonal T.ker fun u hu => ?_)
    (finrank_ker_le_count hE)
  calc E * ‖(u : H)‖ ^ 2 ≤ δ ^ 2 * ‖(u : H)‖ ^ 2 := by gcongr
    _ = (δ * ‖(u : H)‖) ^ 2 := by ring
    _ ≤ ‖T u‖ ^ 2 := by
      have := h u hu
      gcongr

/-! ### Almost orthonormal vectors -/

/-- Vectors `v i` which are almost orthonormal, and on which `T` is small, give a lower bound. -/
theorem card_le_count_of_almost_orthonormal {ι : Type*} [Fintype ι] (v : ι → T.domain)
    {η ε : ℝ} (hE : 0 < E) (hε : ε < E * (1 - η))
    (h1 : ∀ c : ι → 𝕜, (1 - η) * ∑ i, ‖c i‖ ^ 2 ≤ ‖((∑ i, c i • v i : T.domain) : H)‖ ^ 2)
    (h2 : ∀ c : ι → 𝕜, ‖T (∑ i, c i • v i)‖ ^ 2 ≤ ε * ∑ i, ‖c i‖ ^ 2) :
    (Fintype.card ι : ℕ∞) ≤ T.count E := by
  refine card_le_count v fun c hc => ?_
  have h3 : 0 < ∑ i, ‖c i‖ ^ 2 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hc
    exact Finset.sum_pos' (fun _ _ => sq_nonneg _)
      ⟨i, Finset.mem_univ i, pow_pos (norm_pos_iff.2 hi) 2⟩
  calc ‖T (∑ i, c i • v i)‖ ^ 2 ≤ ε * ∑ i, ‖c i‖ ^ 2 := h2 c
    _ < E * (1 - η) * ∑ i, ‖c i‖ ^ 2 := by gcongr
    _ = E * ((1 - η) * ∑ i, ‖c i‖ ^ 2) := by ring
    _ ≤ _ := by
      have := h1 c
      gcongr

/-- A linear combination of vectors whose Gram matrix is close to a multiple `a` of the unit
matrix. -/
theorem _root_.abs_norm_sq_sum_smul_sub_le {ι : Type*} [Fintype ι] [DecidableEq ι] (v : ι → H)
    {a η : ℝ} (h : ∀ i j, ‖⟪v i, v j⟫_𝕜 - if i = j then (a : 𝕜) else 0‖ ≤ η) (c : ι → 𝕜) :
    |‖∑ i, c i • v i‖ ^ 2 - a * ∑ i, ‖c i‖ ^ 2| ≤ Fintype.card ι * η * ∑ i, ‖c i‖ ^ 2 := by
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
  · simp
  have hη : 0 ≤ η := (norm_nonneg _).trans (h i₀ i₀)
  have h1 : ((‖∑ i, c i • v i‖ ^ 2 - a * ∑ i, ‖c i‖ ^ 2 : ℝ) : 𝕜) =
      ∑ i, ∑ j, (starRingEnd 𝕜) (c i) * c j * (⟪v i, v j⟫_𝕜 - if i = j then (a : 𝕜) else 0) := by
    simp only [mul_sub, Finset.sum_sub_distrib, mul_ite, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true, RCLike.conj_mul]
    rw [RCLike.ofReal_sub, RCLike.ofReal_pow, ← inner_self_eq_norm_sq_to_K, sum_inner]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [inner_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [inner_smul_left, inner_smul_right, mul_assoc]
    · push_cast
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [← RCLike.norm_ofReal (K := 𝕜), h1]
  calc _ ≤ ∑ i, ∑ j, ‖c i‖ * ‖c j‖ * η := by
        refine norm_sum_le_of_le _ fun i _ => norm_sum_le_of_le _ fun j _ => ?_
        rw [norm_mul, norm_mul, RCLike.norm_conj]
        gcongr
        exact h i j
    _ = η * (∑ i, ‖c i‖) ^ 2 := by
        rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
    _ ≤ η * (Fintype.card ι * ∑ i, ‖c i‖ ^ 2) := by
        gcongr
        have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset ι)) (f := fun i => ‖c i‖)
        simpa using this
    _ = _ := by ring

/-- Lower bound by the two Gram matrices: `|⟪v i, v j⟫ - δ_ij| ≤ η`, `|⟪T v i, T v j⟫| ≤ ε` and
`N ε < E (1 - N η)`, where `N` is the number of the vectors. -/
theorem card_le_count_of_gram {ι : Type*} [Fintype ι] [DecidableEq ι] (v : ι → T.domain)
    {η ε : ℝ} (hE : 0 < E) (hε : Fintype.card ι * ε < E * (1 - Fintype.card ι * η))
    (h1 : ∀ i j, ‖⟪(v i : H), (v j : H)⟫_𝕜 - if i = j then 1 else 0‖ ≤ η)
    (h2 : ∀ i j, ‖⟪T (v i), T (v j)⟫_𝕜‖ ≤ ε) : (Fintype.card ι : ℕ∞) ≤ T.count E := by
  refine card_le_count_of_almost_orthonormal v hE hε (fun c => ?_) fun c => ?_
  · have h3 := abs_norm_sq_sum_smul_sub_le (𝕜 := 𝕜) (fun i => (v i : H)) (a := 1) (η := η)
      (by simpa using h1) c
    have h4 := (abs_le.1 h3).1
    rw [Submodule.coe_sum]
    simp only [Submodule.coe_smul]
    linarith
  · have h3 := abs_norm_sq_sum_smul_sub_le (𝕜 := 𝕜) (fun i => T (v i)) (a := 0) (η := ε)
      (by simpa using h2) c
    have h4 := (abs_le.1 h3).2
    rw [← toFun_eq_coe, _root_.map_sum]
    simp only [_root_.map_smul, toFun_eq_coe]
    linarith

end LinearPMap
