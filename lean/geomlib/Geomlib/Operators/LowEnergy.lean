/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Operators.Diagonal
import Geomlib.Operators.WeakLimit

/-!
# Eigenvalues near zero along a family of operators

Let `T n` be operators between Hilbert spaces which may depend on `n`. We bound the number
`(T n).count E` of eigenvalues of `(T n)† (T n)` below a small `E`, for all large `n`, by the
dimension of a fixed space `L`:

* from above, if there are linear maps `P n` from the domains to `L` such that no sequence of unit
  vectors with `P n (v n) = 0` satisfies `T n (v n) → 0`;
* from below, if there are almost isometric linear maps `J n` from `L` to the domains with
  `T n (J n v) → 0`.

## Main results

* `LinearPMap.eventually_count_le_finrank`: the upper bound.
* `LinearPMap.eventually_card_le_count`, `LinearPMap.eventually_finrank_le_count`: the lower bound.
* `LinearPMap.eventually_count_le_finrank_ker`: the upper bound with the kernel of a limit operator;
  `LinearPMap.finiteDimensional_ker_of_tendsto`: this kernel has finite dimension.
* `LinearPMap.IsFredholm.count_eq_index`, `LinearPMap.index_le_finrank_ker`: consequences for the
  index.
-/

open Filter Topology WithLp
open scoped LinearPMap InnerProductSpace

variable {𝕜 : Type*} [RCLike 𝕜]

namespace LinearPMap

/-! ### Upper and lower bounds -/

section families

variable {H K : ℕ → Type*} [∀ n, NormedAddCommGroup (H n)] [∀ n, InnerProductSpace 𝕜 (H n)]
  [∀ n, NormedAddCommGroup (K n)] [∀ n, InnerProductSpace 𝕜 (K n)]
  {T : ∀ n, H n →ₗ.[𝕜] K n}

/-- **Upper bound.** Let `P n` be linear maps from the domains of the operators `T n` to a space `L`
of finite dimension. If along no subsequence there are unit vectors `v` with `P v = 0` and
`T v → 0`, then for some `E > 0` the operators `T n` have eventually at most `dim L` eigenvalues
below `E`. -/
theorem eventually_count_le_finrank {L : Type*} [AddCommGroup L] [Module 𝕜 L]
    [FiniteDimensional 𝕜 L] (P : ∀ n, (T n).domain →ₗ[𝕜] L)
    (h : ∀ φ : ℕ → ℕ, StrictMono φ → ∀ v : ∀ k, (T (φ k)).domain,
      (∀ k, ‖(v k : H (φ k))‖ = 1) → (∀ k, P (φ k) (v k) = 0) →
        ¬Tendsto (fun k => ‖T (φ k) (v k)‖) atTop (𝓝 0)) :
    ∃ E > 0, ∀ᶠ n in atTop, (T n).count E ≤ Module.finrank 𝕜 L := by
  by_contra! hcon
  -- unit vectors with small images along a subsequence
  have h1 (k : ℕ) : ∃ᶠ n in atTop, ∃ v : (T n).domain, ‖(v : H n)‖ = 1 ∧ P n v = 0 ∧
      ‖T n v‖ < 1 / ((k : ℝ) + 1) := by
    have hk : (0 : ℝ) < 1 / ((k : ℝ) + 1) := Nat.one_div_pos_of_nat
    refine (hcon ((1 / ((k : ℝ) + 1)) ^ 2) (by positivity)).mono fun n hn => ?_
    by_contra! h2
    refine hn.not_ge (count_le_finrank (P n) fun u hu => ?_)
    rcases eq_or_ne (u : H n) 0 with h0 | h0
    · rw [h0, norm_zero, zero_pow two_ne_zero, mul_zero]
      exact sq_nonneg _
    · have h3 : 0 < ‖(u : H n)‖ := norm_pos_iff.2 h0
      have h4 := h2 (((‖(u : H n)‖⁻¹ : ℝ) : 𝕜) • u) (by
        rw [Submodule.coe_smul, norm_smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.2 h3),
          inv_mul_cancel₀ h3.ne']) (by rw [_root_.map_smul, hu, smul_zero])
      rw [map_smul, norm_smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.2 h3), inv_mul_eq_div,
        le_div_iff₀ h3] at h4
      rw [← mul_pow]
      gcongr
  obtain ⟨φ, hφ, h2⟩ := extraction_forall_of_frequently h1
  choose v hv1 hv2 hv3 using h2
  exact h φ hφ v hv1 hv2 (squeeze_zero (fun _ => norm_nonneg _) (fun k => (hv3 k).le)
    tendsto_one_div_add_atTop_nhds_zero_nat)

end families

section families'

variable {α : Type*} {l : Filter α} {H K : α → Type*} [∀ a, NormedAddCommGroup (H a)]
  [∀ a, InnerProductSpace 𝕜 (H a)] [∀ a, NormedAddCommGroup (K a)]
  [∀ a, InnerProductSpace 𝕜 (K a)] {T : ∀ a, H a →ₗ.[𝕜] K a}

/-- **Lower bound.** Let `v a i`, for `i` in a finite set, be vectors in the domain of `T a` which
become orthonormal, with `T a (v a i) → 0`. Then for every `E > 0` the operators `T a` have
eventually at least as many eigenvalues below `E`. -/
theorem eventually_card_le_count {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : ∀ a, ι → (T a).domain)
    (h1 : ∀ i j, Tendsto (fun a => ⟪(v a i : H a), (v a j : H a)⟫_𝕜) l
      (𝓝 (if i = j then 1 else 0)))
    (h2 : ∀ i, Tendsto (fun a => ‖T a (v a i)‖) l (𝓝 0)) {E : ℝ} (hE : 0 < E) :
    ∀ᶠ a in l, (Fintype.card ι : ℕ∞) ≤ (T a).count E := by
  set N : ℝ := ((Fintype.card ι : ℕ) : ℝ) with hN
  have hN0 : 0 ≤ N := Nat.cast_nonneg _
  set η : ℝ := 1 / (2 * (N + 1)) with hη
  set ε : ℝ := E / (4 * (N + 1)) with hε
  have hη0 : 0 < η := by positivity
  have hε0 : 0 < ε := by positivity
  have h3 : ∀ᶠ a in l, ∀ i j,
      ‖⟪(v a i : H a), (v a j : H a)⟫_𝕜 - if i = j then 1 else 0‖ < η :=
    eventually_all.2 fun i => eventually_all.2 fun j =>
      (tendsto_iff_norm_sub_tendsto_zero.1 (h1 i j)).eventually_lt_const hη0
  have h4 : ∀ᶠ a in l, ∀ i, ‖T a (v a i)‖ < √ε :=
    eventually_all.2 fun i => (h2 i).eventually_lt_const (Real.sqrt_pos.2 hε0)
  filter_upwards [h3, h4] with a ha ha'
  refine card_le_count_of_gram (v a) (η := η) (ε := ε) hE ?_ (fun i j => (ha i j).le)
    fun i j => ?_
  · have h5 : N * η ≤ 1 / 2 := by
      rw [hη, mul_one_div, div_le_div_iff₀ (by positivity) two_pos]
      linarith
    have h6 : N * ε < E / 2 := by
      rw [hε, mul_div_assoc', div_lt_div_iff₀ (by positivity) two_pos]
      nlinarith
    calc N * ε < E / 2 := h6
      _ = E * (1 - 1 / 2) := by ring
      _ ≤ E * (1 - N * η) := by gcongr
  · calc ‖⟪T a (v a i), T a (v a j)⟫_𝕜‖ ≤ ‖T a (v a i)‖ * ‖T a (v a j)‖ := norm_inner_le_norm _ _
      _ ≤ √ε * √ε := by gcongr <;> exact (ha' _).le
      _ = ε := Real.mul_self_sqrt hε0.le

/-- **Lower bound**, for linear maps `J a` from a fixed space `L` of finite dimension to the domains
of the operators `T a`: it is enough that `‖J a v‖ → ‖v‖` and `T a (J a v) → 0` for each `v`. -/
theorem eventually_finrank_le_count {L : Type*} [NormedAddCommGroup L] [InnerProductSpace 𝕜 L]
    [FiniteDimensional 𝕜 L] (J : ∀ a, L →ₗ[𝕜] (T a).domain)
    (h1 : ∀ v, Tendsto (fun a => ‖(J a v : H a)‖) l (𝓝 ‖v‖))
    (h2 : ∀ v, Tendsto (fun a => ‖T a (J a v)‖) l (𝓝 0)) {E : ℝ} (hE : 0 < E) :
    ∀ᶠ a in l, (Module.finrank 𝕜 L : ℕ∞) ≤ (T a).count E := by
  classical
  let b := stdOrthonormalBasis 𝕜 L
  have h3 (v w : L) : Tendsto (fun a => ⟪(J a v : H a), (J a w : H a)⟫_𝕜) l (𝓝 ⟪v, w⟫_𝕜) := by
    -- polarization
    have h4 (a : α) : ⟪(J a v : H a), (J a w : H a)⟫_𝕜 =
        ((‖(J a (v + w) : H a)‖ : 𝕜) ^ 2 - (‖(J a (v - w) : H a)‖ : 𝕜) ^ 2 +
          ((‖(J a (v - (RCLike.I : 𝕜) • w) : H a)‖ : 𝕜) ^ 2 -
            (‖(J a (v + (RCLike.I : 𝕜) • w) : H a)‖ : 𝕜) ^ 2) * RCLike.I) / 4 := by
      rw [inner_eq_sum_norm_sq_div_four]
      simp only [_root_.map_add, _root_.map_sub, _root_.map_smul, Submodule.coe_add,
        Submodule.coe_sub, Submodule.coe_smul]
    simp only [h4]
    rw [inner_eq_sum_norm_sq_div_four v w]
    have h5 (z : L) : Tendsto (fun a => (‖(J a z : H a)‖ : 𝕜) ^ 2) l (𝓝 ((‖z‖ : 𝕜) ^ 2)) :=
      ((RCLike.continuous_ofReal.tendsto _).comp (h1 z)).pow 2
    exact (((h5 _).sub (h5 _)).add (((h5 _).sub (h5 _)).mul_const _)).div_const _
  have h6 := eventually_card_le_count (T := T) (l := l) (fun a i => J a (b i))
    (fun i j => by
      have := h3 (b i) (b j)
      rwa [orthonormal_iff_ite.1 b.orthonormal] at this) (fun i => h2 (b i)) hE
  simpa using h6

end families'

/-! ### Comparison with a limit operator -/

section limit

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace 𝕜 K] {T : ℕ → H →ₗ.[𝕜] K} {T₀ : H →ₗ.[𝕜] K}

omit [CompleteSpace H] in
/-- **Upper bound by the kernel of a limit operator.** Suppose that every sequence of unit vectors
`v k` in the domains of a subsequence of `T` with `T (v k) → 0` has a subsequence which converges to
a vector of `ker T₀`. If this kernel has finite dimension, then for some `E > 0` the operators `T n`
have eventually at most `dim ker T₀` eigenvalues below `E`. For the condition that the limit lies in
the kernel see `LinearPMap.mem_ker_of_hasCore_adjoint`. -/
theorem eventually_count_le_finrank_ker [FiniteDimensional 𝕜 T₀.ker]
    (h : ∀ φ : ℕ → ℕ, StrictMono φ → ∀ v : ∀ k, (T (φ k)).domain, (∀ k, ‖(v k : H)‖ = 1) →
      Tendsto (fun k => ‖T (φ k) (v k)‖) atTop (𝓝 0) →
        ∃ (ψ : ℕ → ℕ) (w : H), StrictMono ψ ∧ w ∈ T₀.ker ∧
          Tendsto (fun k => (v (ψ k) : H)) atTop (𝓝 w)) :
    ∃ E > 0, ∀ᶠ n in atTop, (T n).count E ≤ Module.finrank 𝕜 T₀.ker := by
  refine eventually_count_le_finrank (T := T)
    (fun n => (T₀.ker.orthogonalProjectionOnto : H →ₗ[𝕜] T₀.ker) ∘ₗ (T n).domain.subtype)
    fun φ hφ v hv1 hv2 hv3 => ?_
  obtain ⟨ψ, w, -, hw, hlim⟩ := h φ hφ v hv1 hv3
  -- the limit is a unit vector in the kernel and orthogonal to the kernel
  have h1 : ‖w‖ = 1 := tendsto_nhds_unique hlim.norm (by simp only [hv1]; exact tendsto_const_nhds)
  have h2 : w ∈ T₀.kerᗮ := by
    refine (T₀.ker.isClosed_orthogonal).mem_of_tendsto hlim (Eventually.of_forall fun k => ?_)
    exact Submodule.orthogonalProjectionOnto_eq_zero_iff.1 (hv2 (ψ k))
  have h3 : w = 0 := inner_self_eq_zero.1 (h2 w hw)
  rw [h3, norm_zero] at h1
  exact zero_ne_one h1

/-- The kernel of the limit operator has finite dimension, if moreover `T n u → T₀ u` for the
vectors `u` of a core of `T₀`. Without this condition the kernel can be infinite-dimensional: take
`T n = 1` and `T₀ = 0`. -/
theorem finiteDimensional_ker_of_tendsto (hT₀ : T₀.IsClosed) {S : Submodule 𝕜 H}
    (hS : T₀.HasCore S)
    (hlim : ∀ (u : H) (hu : u ∈ S), ∃ y : ℕ → K, (∀ᶠ n in atTop, (u, y n) ∈ (T n).graph) ∧
      Tendsto y atTop (𝓝 (T₀ ⟨u, hS.le_domain hu⟩)))
    (h : ∀ φ : ℕ → ℕ, StrictMono φ → ∀ v : ∀ k, (T (φ k)).domain, (∀ k, ‖(v k : H)‖ = 1) →
      Tendsto (fun k => ‖T (φ k) (v k)‖) atTop (𝓝 0) →
        ∃ (ψ : ℕ → ℕ) (w : H), StrictMono ψ ∧ Tendsto (fun k => (v (ψ k) : H)) atTop (𝓝 w)) :
    FiniteDimensional 𝕜 T₀.ker := by
  have : CompleteSpace T₀.ker := (isClosed_ker hT₀).completeSpace_coe
  obtain ⟨s, b, hb⟩ := exists_hilbertBasis 𝕜 T₀.ker
  by_cases hs : Finite s
  · have := Fintype.ofFinite s
    exact b.toOrthonormalBasis.toBasis.finiteDimensional_of_finite
  exfalso
  have : Infinite s := not_finite_iff_infinite.1 hs
  -- an orthonormal sequence in the kernel
  let e : ℕ → T₀.ker := fun n => b (Infinite.natEmbedding s n)
  have he : Orthonormal 𝕜 e := b.orthonormal.comp _ (Infinite.natEmbedding s).injective
  have he1 (k : ℕ) : ‖(e k : H)‖ = 1 := he.1 k
  -- approximate its members by vectors of the core
  have h1 (k : ℕ) : ∃ᶠ n in atTop, ∃ v : (T n).domain, ‖(v : H)‖ = 1 ∧
      ‖T n v‖ < 4 * (1 / ((k : ℝ) + 1)) ∧ ‖(v : H) - e k‖ < 2 * (1 / ((k : ℝ) + 1)) := by
    set δ : ℝ := 1 / ((k : ℝ) + 1) with hδ
    have hδ0 : 0 < δ := Nat.one_div_pos_of_nat
    have hδ1 : 0 < δ / 2 := by positivity
    have hδ2 : δ ≤ 1 := by
      rw [hδ, div_le_one (by positivity)]
      linarith [Nat.cast_nonneg (α := ℝ) k]
    obtain ⟨x, hx, hx'⟩ := mem_ker_iff.1 (e k).2
    obtain ⟨u, hu, hu1, hu2⟩ := hS.exists_norm_sub_lt hT₀ x hδ1
    rw [hx', zero_sub, norm_neg] at hu2
    rw [← hx] at hu1
    obtain ⟨y, hy, hy'⟩ := hlim u hu
    have h2 : ∀ᶠ n in atTop, ‖y n‖ < δ := hy'.norm.eventually_lt_const (by
      change ‖T₀ u‖ < δ
      linarith)
    refine (hy.and h2).frequently.mono fun n hn => ?_
    obtain ⟨v, hv, hv'⟩ := (mem_graph_iff _).1 hn.1
    simp only at hv hv'
    have h3 : 1 / 2 ≤ ‖(u : H)‖ := by
      have := norm_sub_norm_le (e k : H) u
      rw [he1] at this
      linarith
    have h4 : 0 < ‖(u : H)‖ := by linarith
    refine ⟨((‖(u : H)‖⁻¹ : ℝ) : 𝕜) • v, ?_, ?_, ?_⟩
    · rw [Submodule.coe_smul, hv, norm_smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.2 h4),
        inv_mul_cancel₀ h4.ne']
    · rw [map_smul, hv', norm_smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.2 h4),
        inv_mul_eq_div, div_lt_iff₀ h4]
      nlinarith [hn.2]
    · have h5 : ‖((‖(u : H)‖⁻¹ : ℝ) : 𝕜) • (u : H) - u‖ = |1 - ‖(u : H)‖| := by
        have : ((‖(u : H)‖⁻¹ : ℝ) : 𝕜) • (u : H) - u =
            ((‖(u : H)‖⁻¹ - 1 : ℝ) : 𝕜) • (u : H) := by
          push_cast
          rw [sub_smul, one_smul]
        have h7 : |‖(u : H)‖⁻¹ - 1| * ‖(u : H)‖ = |(‖(u : H)‖⁻¹ - 1) * ‖(u : H)‖| := by
          rw [abs_mul, abs_of_pos h4]
        rw [this, norm_smul, RCLike.norm_ofReal, h7, sub_mul, inv_mul_cancel₀ h4.ne', one_mul]
      have h6 : |1 - ‖(u : H)‖| ≤ ‖(e k : H) - u‖ := by
        rw [← he1 k]
        exact abs_norm_sub_norm_le _ _
      rw [Submodule.coe_smul, hv]
      calc ‖((‖(u : H)‖⁻¹ : ℝ) : 𝕜) • (u : H) - e k‖
          ≤ ‖((‖(u : H)‖⁻¹ : ℝ) : 𝕜) • (u : H) - u‖ + ‖(u : H) - e k‖ :=
            norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ < 2 * δ := by
            rw [h5, norm_sub_rev (u : H)]
            linarith
  obtain ⟨φ, hφ, h2⟩ := extraction_forall_of_frequently h1
  choose v hv1 hv2 hv3 using h2
  have h0 := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  obtain ⟨ψ, w, hψ, hw⟩ := h φ hφ v hv1 (squeeze_zero (fun _ => norm_nonneg _)
    (fun k => (hv2 k).le) (by simpa using h0.const_mul 4))
  -- the orthonormal sequence would have a convergent subsequence
  have h3 : Tendsto (fun k => (e (ψ k) : H)) atTop (𝓝 w) := by
    have h4 : Tendsto (fun k => (v (ψ k) : H) - e (ψ k)) atTop (𝓝 0) :=
      squeeze_zero_norm (fun k => (hv3 (ψ k)).le)
        ((by simpa using h0.const_mul 2 :
          Tendsto (fun k : ℕ => 2 * (1 / ((k : ℝ) + 1))) atTop (𝓝 0)).comp hψ.tendsto_atTop)
    simpa using hw.sub h4
  have h4 : Orthonormal 𝕜 fun k => (e (ψ k) : H) :=
    (he.comp_linearIsometry T₀.ker.subtypeₗᵢ).comp ψ hψ.injective
  have h5 : w = 0 := eq_of_weaklyTendsto (𝕜 := 𝕜) h3.weaklyTendsto fun y => by
    rw [← Nat.cofinite_eq_atTop]
    exact h4.weaklyTendsto_zero y
  have h6 := h3.norm
  simp only [he1, h5, norm_zero] at h6
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h6)

end limit

/-! ### The index -/

section index

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace 𝕜 K] [CompleteSpace K]

/-- If the Fredholm operator `T` is such that `T T†` has no eigenvalue below `E`, then the numbers
of eigenvalues of `T† T` below every `E'` with `0 < E' ≤ E`, the dimension of the kernel and the
index agree. -/
theorem IsFredholm.count_eq_index {T : H →ₗ.[𝕜] K} (hT : T.IsFredholm)
    (hd : Dense (T.domain : Set H)) {E E' : ℝ} (h : T†.count E = 0) (hE' : 0 < E')
    (hE : E' ≤ E) :
    T.count E' = Module.finrank 𝕜 T.ker ∧ T.index = Module.finrank 𝕜 T.ker := by
  have h1 : T†.count E' = 0 := le_antisymm ((count_mono hE).trans h.le) zero_le
  have := hT.finiteDimensional_ker_adjoint hd
  have h2 : Module.finrank 𝕜 T†.ker = 0 := by
    have h3 := (finrank_ker_le_count (T := T†) hE').trans h1.le
    exact_mod_cast le_antisymm h3 zero_le
  have h3 := hT.count_add_finrank_ker_adjoint hd hE'
  rw [h1, h2, Nat.cast_zero, add_zero, zero_add] at h3
  refine ⟨h3, ?_⟩
  rw [hT.index_eq hd, h2, Nat.cast_zero, sub_zero]

/-- The index of a Fredholm operator is at most the number of eigenvalues of `T† T` below `E`, for
every `E > 0`. -/
theorem IsFredholm.index_le_of_count_le {T : H →ₗ.[𝕜] K} (hT : T.IsFredholm)
    (hd : Dense (T.domain : Set H)) {E : ℝ} (hE : 0 < E) {N : ℕ} (h : T.count E ≤ N) :
    T.index ≤ N := by
  have := hT.finiteDimensional_ker
  have h1 : Module.finrank 𝕜 T.ker ≤ N := by
    exact_mod_cast (finrank_ker_le_count (T := T) hE).trans h
  rw [hT.index_eq hd]
  omega

/-- If Fredholm operators `T n` have the same index `d`, and the number of their eigenvalues near
zero is eventually at most the dimension of the kernel of `T₀`, as in
`LinearPMap.eventually_count_le_finrank_ker`, then `d ≤ dim ker T₀`. -/
theorem index_le_finrank_ker {T : ℕ → H →ₗ.[𝕜] K} {T₀ : H →ₗ.[𝕜] K} (hT : ∀ n, (T n).IsFredholm)
    (hd : ∀ n, Dense ((T n).domain : Set H)) {d : ℤ} (hi : ∀ n, (T n).index = d)
    (h : ∃ E > 0, ∀ᶠ n in atTop, (T n).count E ≤ Module.finrank 𝕜 T₀.ker) :
    d ≤ Module.finrank 𝕜 T₀.ker := by
  obtain ⟨E, hE, h1⟩ := h
  obtain ⟨n, hn⟩ := h1.exists
  exact (hi n).ge.trans ((hT n).index_le_of_count_le (hd n) hE hn)

end index

/-- Example: the diagonal operators with the entries `1 / (n + 1), 1, 1, 1, …` have, for some
`E > 0`, eventually exactly one eigenvalue below `E`. -/
example {H : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
    (b : HilbertBasis ℕ 𝕜 H) :
    ∃ E > 0, ∀ᶠ n : ℕ in atTop,
      (diagOp b fun i => if i = 0 then ((1 / ((n : ℝ) + 1) : ℝ) : 𝕜) else 1).count E = 1 := by
  set T : ℕ → H →ₗ.[𝕜] H :=
    fun n => diagOp b fun i => if i = 0 then ((1 / ((n : ℝ) + 1) : ℝ) : 𝕜) else 1
  -- on the orthogonal complement of `b 0` the operators are the identity
  obtain ⟨E, hE, h1⟩ := eventually_count_le_finrank (T := T)
    (fun n => (innerSL 𝕜 (b 0) : H →ₗ[𝕜] 𝕜) ∘ₗ (T n).domain.subtype) fun φ _ v hv1 hv2 hv3 => by
      have h2 (k : ℕ) : ‖T (φ k) (v k)‖ = 1 := by
        rw [← hv1 k]
        refine congrArg _ (b.ext_inner fun i => ?_)
        rw [inner_diagOp_apply]
        by_cases hi : i = 0
        · have h3 : ⟪b 0, (v k : H)⟫_𝕜 = 0 := hv2 k
          rw [hi, h3, mul_zero]
        · simp [hi]
      simp only [h2] at hv3
      exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hv3)
  refine ⟨E, hE, ?_⟩
  have h0 (n : ℕ) := mem_eigenspace_iff_exists.1 (basis_mem_eigenspace_diagOp (b := b)
    (a := fun i => if i = 0 then ((1 / ((n : ℝ) + 1) : ℝ) : 𝕜) else 1) 0)
  have h2 := eventually_card_le_count (T := T) (l := atTop) (ι := Unit)
    (fun n _ => ⟨b 0, (h0 n).1⟩)
    (fun _ _ => by
      simp [inner_self_eq_norm_sq_to_K, b.orthonormal.1]) (fun _ => by
      have h3 (n : ℕ) : ‖T n ⟨b 0, (h0 n).1⟩‖ = 1 / ((n : ℝ) + 1) := by
        rw [(h0 n).2, norm_smul, b.orthonormal.1, mul_one, ite_eq_left rfl, RCLike.norm_ofReal,
          abs_of_pos Nat.one_div_pos_of_nat]
      simp only [h3]
      exact tendsto_one_div_add_atTop_nhds_zero_nat) hE
  filter_upwards [h1, h2] with n hn hn'
  rw [Module.finrank_self, Nat.cast_one] at hn
  rw [Fintype.card_unit, Nat.cast_one] at hn'
  exact le_antisymm hn hn'

end LinearPMap
