/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Operators.Reducing
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension
import Mathlib.LinearAlgebra.Resolvent

/-!
# Operators whose domain is compactly embedded

An operator `T : H →ₗ.[𝕜] K` *has compact embedding* if the map `x ↦ x` from its domain, with the
graph norm, to `H` is compact: every sequence for which `u n` and `T (u n)` are bounded has a
subsequence that converges in `H`. For a self-adjoint operator this is the property that the
resolvent is compact.

## Main definitions

* `LinearPMap.HasCompactEmbedding T`

## Main results

* `isCompactOperator_iff_seq`: compactness of a linear map by sequences.
* `ContinuousLinearMap.isCompactOperator_adjoint_iff`: Schauder's theorem for Hilbert spaces.
* `LinearPMap.hasCompactEmbedding_iff_seq`, `LinearPMap.hasCompactEmbedding_of_hasCore`:
  characterisation by sequences, in the domain and in a core.
* `LinearPMap.hasCompactEmbedding_iff_resolventSq`,
  `LinearPMap.hasCompactEmbedding_adjointCompSelf_iff`,
  `LinearPMap.hasCompactEmbedding_iff_resolventLM`: compact embedding by means of `(1 + T† T)⁻¹`,
  of `T† T`, and of the resolvent of `T`.
* `LinearPMap.HasCompactEmbedding.finiteDimensional_ker`,
  `LinearPMap.HasCompactEmbedding.exists_gap`, `LinearPMap.HasCompactEmbedding.isClosed_range`.
* `LinearPMap.HasCompactEmbedding.of_isometry`: comparison of two operators.
-/

open Filter Topology WithLp
open scoped LinearPMap InnerProductSpace

/-! ### Compact linear maps and sequences -/

section Seq

variable {𝕜 V W : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [NormedSpace 𝕜 V]
  [NormedAddCommGroup W] [NormedSpace 𝕜 W]

/-- A linear map is compact if and only if the image of every bounded sequence has a convergent
subsequence. -/
theorem isCompactOperator_iff_seq (f : V →ₗ[𝕜] W) :
    IsCompactOperator f ↔ ∀ (u : ℕ → V) (C : ℝ), (∀ n, ‖u n‖ ≤ C) →
      ∃ (w : W) (φ : ℕ → ℕ), StrictMono φ ∧ Tendsto (fun n => f (u (φ n))) atTop (𝓝 w) := by
  constructor
  · intro hf u C hC
    obtain ⟨S, hS, hS'⟩ := hf.image_closedBall_subset_compact C
    obtain ⟨w, _, φ, hφ, h⟩ := hS.tendsto_subseq (x := fun n => f (u n))
      fun n => hS' ⟨u n, by simpa using hC n, rfl⟩
    exact ⟨w, φ, hφ, h⟩
  · intro h
    rw [isCompactOperator_iff_isCompact_closure_image_closedBall f zero_lt_one,
      isCompact_iff_isSeqCompact]
    intro y hy
    have h1 (n : ℕ) : ∃ x : V, ‖x‖ ≤ 1 ∧ dist (y n) (f x) < 1 / ((n : ℝ) + 1) := by
      obtain ⟨_, ⟨x, hx, rfl⟩, hx'⟩ := Metric.mem_closure_iff.1 (hy n) _ Nat.one_div_pos_of_nat
      exact ⟨x, by simpa using hx, hx'⟩
    choose x hx hx' using h1
    obtain ⟨w, φ, hφ, hw⟩ := h x 1 hx
    have h2 : Tendsto (fun n => y (φ n)) atTop (𝓝 w) := by
      refine (tendsto_iff_of_dist ?_).2 hw
      refine squeeze_zero (fun _ => dist_nonneg) (fun n => (hx' (φ n)).le) ?_
      exact tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
    exact ⟨w, isClosed_closure.mem_of_tendsto h2 (Eventually.of_forall fun n => hy _), φ, hφ, h2⟩

theorem LinearIsometry.cauchySeq_comp_iff (J : V →ₗᵢ[𝕜] W) {u : ℕ → V} :
    CauchySeq (fun n => J (u n)) ↔ CauchySeq u := by
  rw [CauchySeq, CauchySeq, ← J.isometry.isUniformInducing.cauchy_map_iff, Filter.map_map]
  rfl

end Seq

variable {𝕜 H K : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [NormedAddCommGroup K] [InnerProductSpace 𝕜 K]

/-! ### Schauder's theorem for Hilbert spaces -/

namespace ContinuousLinearMap

variable [CompleteSpace H] [CompleteSpace K]

/-- If `A A†` is compact, so is `A†`. -/
theorem isCompactOperator_adjoint_of_comp {A : H →L[𝕜] K}
    (hA : IsCompactOperator (A ∘L adjoint A)) : IsCompactOperator (adjoint A) := by
  refine (isCompactOperator_iff_seq (adjoint A : K →ₗ[𝕜] H)).2 fun u C hC => ?_
  obtain ⟨w, φ, hφ, h⟩ :=
    (isCompactOperator_iff_seq ((A ∘L adjoint A : K →L[𝕜] K) : K →ₗ[𝕜] K)).1 hA u C hC
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  have h1 : CauchySeq fun n => adjoint A (u (φ n)) := by
    have h2 := h.cauchySeq
    rw [Metric.cauchySeq_iff'] at h2 ⊢
    intro ε hε
    have hpos : 0 < ε ^ 2 / (2 * C + 1) := by positivity
    refine (h2 _ hpos).imp fun N hN n hn => ?_
    have h3 := hN n hn
    rw [dist_eq_norm] at h3 ⊢
    refine lt_of_pow_lt_pow_left₀ 2 hε.le ?_
    set v := u (φ n) - u (φ N) with hv
    have h4 : ‖v‖ ≤ 2 * C := (norm_sub_le _ _).trans (by linarith [hC (φ n), hC (φ N)])
    have h5 : ‖A (adjoint A v)‖ < ε ^ 2 / (2 * C + 1) := by
      rw [hv, _root_.map_sub, _root_.map_sub]
      exact h3
    have h6 : ‖adjoint A v‖ ^ 2 ≤ ‖A (adjoint A v)‖ * ‖v‖ := by
      rw [← inner_self_eq_norm_sq (𝕜 := 𝕜), adjoint_inner_right]
      exact re_inner_le_norm _ _
    rw [← _root_.map_sub]
    calc ‖adjoint A v‖ ^ 2 ≤ ‖A (adjoint A v)‖ * ‖v‖ := h6
      _ ≤ ‖A (adjoint A v)‖ * (2 * C + 1) := by gcongr; linarith
      _ < ε ^ 2 / (2 * C + 1) * (2 * C + 1) := by gcongr
      _ = ε ^ 2 := by field_simp
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete h1
  exact ⟨x, φ, hφ, hx⟩

/-- **Schauder's theorem** for Hilbert spaces: an operator is compact if and only if its adjoint
is. -/
theorem isCompactOperator_adjoint_iff {A : H →L[𝕜] K} :
    IsCompactOperator (adjoint A) ↔ IsCompactOperator A := by
  refine ⟨fun h => ?_, fun h => isCompactOperator_adjoint_of_comp (h.comp_clm (adjoint A))⟩
  have h1 : IsCompactOperator (adjoint A ∘L adjoint (adjoint A)) :=
    h.comp_clm (adjoint (adjoint A))
  have h2 := isCompactOperator_adjoint_of_comp h1
  rwa [adjoint_adjoint] at h2

end ContinuousLinearMap

namespace LinearPMap

variable {T : H →ₗ.[𝕜] K}

/-! ### Definition, and characterisation by sequences -/

variable (T) in
/-- The domain of `T`, with the graph norm, is compactly embedded in `H`. -/
def HasCompactEmbedding : Prop := IsCompactOperator T.graphFst

/-- Compact embedding by sequences. -/
theorem hasCompactEmbedding_iff_seq : T.HasCompactEmbedding ↔
    ∀ (u : ℕ → T.domain) (C : ℝ), (∀ n, ‖(u n : H)‖ ≤ C) → (∀ n, ‖T (u n)‖ ≤ C) →
      ∃ (w : H) (φ : ℕ → ℕ), StrictMono φ ∧ Tendsto (fun n => (u (φ n) : H)) atTop (𝓝 w) := by
  refine (isCompactOperator_iff_seq (T.graphFst : T.graphL2 →ₗ[𝕜] H)).trans ⟨?_, ?_⟩
  · intro h u C h1 h2
    refine h (fun n => T.toGraph (u n)) (C + C) fun n => ?_
    have hC : 0 ≤ C := (norm_nonneg _).trans (h1 0)
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [norm_sq_toGraph]
    nlinarith [h1 n, h2 n, norm_nonneg (u n : H), norm_nonneg (T (u n))]
  · intro h z C hC
    choose u hu using fun n => T.toGraph_surjective (z n)
    have h1 (n : ℕ) : ‖(u n : H)‖ ^ 2 + ‖T (u n)‖ ^ 2 ≤ C ^ 2 := by
      rw [← norm_sq_toGraph, hu]
      gcongr
      exact hC n
    have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
    obtain ⟨w, φ, hφ, hw⟩ := h u C
      (fun n => le_of_sq_le_sq (by linarith [h1 n, sq_nonneg ‖T (u n)‖]) hC0)
      (fun n => le_of_sq_le_sq (by linarith [h1 n, sq_nonneg ‖(u n : H)‖]) hC0)
    exact ⟨w, φ, hφ, hw.congr fun n => by rw [← hu]; rfl⟩

theorem HasCompactEmbedding.exists_seq (hT : T.HasCompactEmbedding) (u : ℕ → T.domain) (C : ℝ)
    (h1 : ∀ n, ‖(u n : H)‖ ≤ C) (h2 : ∀ n, ‖T (u n)‖ ≤ C) :
    ∃ (w : H) (φ : ℕ → ℕ), StrictMono φ ∧ Tendsto (fun n => (u (φ n) : H)) atTop (𝓝 w) :=
  hasCompactEmbedding_iff_seq.1 hT u C h1 h2

/-- Vectors of the domain are approximated by vectors of a core. -/
theorem HasCore.exists_norm_sub_lt (hT : T.IsClosed)
    {S : Submodule 𝕜 H} (hS : T.HasCore S) (x : T.domain) {ε : ℝ} (hε : 0 < ε) :
    ∃ y : T.domain, (y : H) ∈ S ∧ ‖(x : H) - y‖ < ε ∧ ‖T x - T y‖ < ε := by
  obtain ⟨u, hu, h1, h2⟩ := (hasCore_iff_exists_seq hT hS.le_domain).1 hS x
  obtain ⟨n, hn1, hn2⟩ := ((Metric.tendsto_nhds.1 h1 ε hε).and
    (Metric.tendsto_nhds.1 h2 ε hε)).exists
  exact ⟨u n, hu n, by rwa [← dist_eq_norm, dist_comm], by rwa [← dist_eq_norm, dist_comm]⟩

/-- It is enough to test sequences in a core. -/
theorem hasCompactEmbedding_of_hasCore (hT : T.IsClosed)
    {S : Submodule 𝕜 H} (hS : T.HasCore S)
    (h : ∀ (u : ℕ → T.domain) (C : ℝ), (∀ n, (u n : H) ∈ S) → (∀ n, ‖(u n : H)‖ ≤ C) →
      (∀ n, ‖T (u n)‖ ≤ C) →
      ∃ (w : H) (φ : ℕ → ℕ), StrictMono φ ∧ Tendsto (fun n => (u (φ n) : H)) atTop (𝓝 w)) :
    T.HasCompactEmbedding := by
  rw [hasCompactEmbedding_iff_seq]
  intro u C h1 h2
  choose v hv h3 h4 using fun n : ℕ =>
    hS.exists_norm_sub_lt hT (u n) (ε := 1 / ((n : ℝ) + 1)) Nat.one_div_pos_of_nat
  have hle (n : ℕ) : 1 / ((n : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith [n.cast_nonneg (α := ℝ)]
  have h5 (n : ℕ) : ‖(v n : H)‖ ≤ C + 1 := by
    have := norm_sub_norm_le (v n : H) (u n)
    rw [norm_sub_rev] at this
    linarith [h1 n, h3 n, hle n]
  have h6 (n : ℕ) : ‖T (v n)‖ ≤ C + 1 := by
    have := norm_sub_norm_le (T (v n)) (T (u n))
    rw [norm_sub_rev] at this
    linarith [h2 n, h4 n, hle n]
  obtain ⟨w, φ, hφ, hw⟩ := h v (C + 1) hv h5 h6
  refine ⟨w, φ, hφ, (tendsto_iff_of_dist ?_).2 hw⟩
  refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_)
    (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop)
  rw [dist_eq_norm]
  exact (h3 (φ n)).le

/-- **Comparison.** Let `J : H → H'` be an isometry which maps a core of `T` into the domain of an
operator `T'` with compact embedding, and let `‖T' J u‖ ≤ C (‖u‖ + ‖T u‖)` on the core. Then `T`
has compact embedding. -/
theorem HasCompactEmbedding.of_isometry [CompleteSpace H] {H' K' : Type*}
    [NormedAddCommGroup H'] [InnerProductSpace 𝕜 H'] [NormedAddCommGroup K']
    [InnerProductSpace 𝕜 K'] {T' : H' →ₗ.[𝕜] K'} (hT' : T'.HasCompactEmbedding)
    (hT : T.IsClosed) {S : Submodule 𝕜 H} (hS : T.HasCore S) (J : H →ₗᵢ[𝕜] H') (C : ℝ)
    (h : ∀ u : T.domain, (u : H) ∈ S →
      ∃ hu : J u ∈ T'.domain, ‖T' ⟨J u, hu⟩‖ ≤ C * (‖(u : H)‖ + ‖T u‖)) :
    T.HasCompactEmbedding := by
  refine hasCompactEmbedding_of_hasCore hT hS fun u D hu h1 h2 => ?_
  choose h3 h4 using fun n => h (u n) (hu n)
  have hD : 0 ≤ D := (norm_nonneg _).trans (h1 0)
  obtain ⟨w, φ, hφ, hw⟩ := hT'.exists_seq (fun n => ⟨J (u n), h3 n⟩) (D + |C| * (D + D))
    (fun n => by
      rw [J.norm_map]
      have := h1 n
      have h5 : 0 ≤ |C| * (D + D) := by positivity
      linarith)
    (fun n => by
      refine (h4 n).trans ?_
      have h5 : C * (‖(u n : H)‖ + ‖T (u n)‖) ≤ |C| * (D + D) := by
        gcongr
        exacts [le_abs_self C, h1 n, h2 n]
      linarith)
  have h5 : CauchySeq fun n => (u (φ n) : H) := by
    have := hw.cauchySeq
    exact J.cauchySeq_comp_iff.1 this
  obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete h5
  exact ⟨v, φ, hφ, hv⟩

/-- Comparison of two operators on the same space. -/
theorem HasCompactEmbedding.of_le [CompleteSpace H] {K' : Type*}
    [NormedAddCommGroup K'] [InnerProductSpace 𝕜 K'] {T' : H →ₗ.[𝕜] K'}
    (hT' : T'.HasCompactEmbedding) (hT : T.IsClosed) {S : Submodule 𝕜 H} (hS : T.HasCore S)
    (C : ℝ) (h : ∀ u : T.domain, (u : H) ∈ S →
      ∃ hu : (u : H) ∈ T'.domain, ‖T' ⟨u, hu⟩‖ ≤ C * (‖(u : H)‖ + ‖T u‖)) :
    T.HasCompactEmbedding :=
  hT'.of_isometry hT hS LinearIsometry.id C h

/-- A closable operator has compact embedding if and only if its closure has. -/
theorem hasCompactEmbedding_closure_iff [CompleteSpace H] (hT : T.IsClosable) :
    T.closure.HasCompactEmbedding ↔ T.HasCompactEmbedding := by
  constructor
  · intro h
    rw [hasCompactEmbedding_iff_seq]
    intro u C h1 h2
    refine h.exists_seq (fun n => ⟨u n, T.le_closure.1 (u n).2⟩) C h1 fun n => ?_
    rw [← T.le_closure.2 (x := u n) rfl]
    exact h2 n
  · intro h
    refine h.of_le hT.closure_isClosed T.closureHasCore 1 fun u hu => ⟨hu, ?_⟩
    rw [T.le_closure.2 (x := ⟨u, hu⟩) (y := u) rfl, one_mul]
    exact le_add_of_nonneg_left (norm_nonneg _)

/-- **Approximation by compact operators.** If for every `ε > 0` there is a compact operator `R`
from the graph of `T` to `H` with `‖x - R (x, T x)‖ ≤ ε ‖(x, T x)‖` on the domain of `T`, then `T`
has compact embedding. -/
theorem hasCompactEmbedding_of_approx [CompleteSpace H] (h : ∀ ε > 0, ∃ R : T.graphL2 →L[𝕜] H,
    IsCompactOperator R ∧ ∀ x : T.domain, ‖(x : H) - R (T.toGraph x)‖ ≤ ε * ‖T.toGraph x‖) :
    T.HasCompactEmbedding := by
  choose! R hR hR' using fun n : ℕ => h (1 / ((n : ℝ) + 1)) Nat.one_div_pos_of_nat
  refine isCompactOperator_of_tendsto (l := atTop) (F := R) ?_ (Eventually.of_forall hR)
  refine (tendsto_iff_norm_sub_tendsto_zero (E := T.graphL2 →L[𝕜] H)).2 ?_
  refine squeeze_zero (fun _ => ContinuousLinearMap.opNorm_nonneg _) (fun n => ?_)
    tendsto_one_div_add_atTop_nhds_zero_nat
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z => ?_
  obtain ⟨x, rfl⟩ := T.toGraph_surjective z
  change ‖R n (T.toGraph x) - (x : H)‖ ≤ _
  rw [norm_sub_rev]
  exact hR' n x

/-! ### Orthonormal families and subspaces on which `T` is bounded -/

/-- An operator with compact embedding is bounded only on finite orthonormal families. -/
theorem HasCompactEmbedding.finite_of_orthonormal (hT : T.HasCompactEmbedding) {ι : Type*}
    {v : ι → H} (hv : Orthonormal 𝕜 v) (C : ℝ)
    (h : ∀ i, ∃ hi : v i ∈ T.domain, ‖T ⟨v i, hi⟩‖ ≤ C) : Finite ι := by
  by_contra hinf
  rw [not_finite_iff_infinite] at hinf
  choose h1 h2 using h
  have e : ℕ ↪ ι := Infinite.natEmbedding ι
  have hC : 0 ≤ C := (norm_nonneg _).trans (h2 (e 0))
  obtain ⟨w, φ, hφ, hw⟩ := hT.exists_seq (fun n => ⟨v (e n), h1 _⟩) (1 + C)
    (fun n => by rw [hv.1]; linarith) (fun n => (h2 _).trans (by linarith))
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff'.1 hw.cauchySeq 1 one_pos
  have h3 := hN (N + 1) N.le_succ
  have h4 : e (φ (N + 1)) ≠ e (φ N) := fun h => (hφ N.lt_succ_self).ne' (e.injective h)
  rw [dist_eq_norm] at h3
  have h5 : ‖v (e (φ (N + 1))) - v (e (φ N))‖ ^ 2 = 2 := by
    rw [norm_sub_sq (𝕜 := 𝕜), hv.2 h4, hv.1, hv.1]
    norm_num
  nlinarith [norm_nonneg (v (e (φ (N + 1))) - v (e (φ N)))]

/-- An operator with compact embedding is bounded only on subspaces of finite dimension. -/
theorem HasCompactEmbedding.finiteDimensional_of_norm_apply_le (hT : T.HasCompactEmbedding)
    {L : Submodule 𝕜 H} (C : ℝ)
    (h : ∀ x ∈ L, ∃ hx : x ∈ T.domain, ‖T ⟨x, hx⟩‖ ≤ C * ‖x‖) : FiniteDimensional 𝕜 L := by
  by_contra hinf
  obtain ⟨v, hv⟩ : ∃ v : ℕ → L, Orthonormal 𝕜 v := by
    let b := Module.Basis.ofVectorSpace 𝕜 L
    have : Infinite (Module.Basis.ofVectorSpaceIndex 𝕜 L) := by
      rw [← not_finite_iff_infinite]
      exact fun _ => hinf (Module.Finite.of_basis b)
    exact ⟨_, InnerProductSpace.gramSchmidtNormed_orthonormal
      (b.linearIndependent.comp _ (Infinite.natEmbedding _).injective)⟩
  have h1 : Orthonormal 𝕜 fun n => (v n : H) := hv.comp_linearIsometry L.subtypeₗᵢ
  have := hT.finite_of_orthonormal h1 C fun n => by
    obtain ⟨h2, h3⟩ := h (v n) (v n).2
    exact ⟨h2, by rwa [h1.1, mul_one] at h3⟩
  exact not_finite ℕ

/-! ### Bounded operators -/

/-- An everywhere defined bounded operator has compact embedding only on a space of finite
dimension. -/
theorem hasCompactEmbedding_toPMap_iff (A : H →L[𝕜] K) :
    ((A : H →ₗ[𝕜] K).toPMap ⊤).HasCompactEmbedding ↔ FiniteDimensional 𝕜 H := by
  constructor
  · intro h
    refine FiniteDimensional.of_isCompactOperator_id (𝕜 := 𝕜) ?_
    refine (isCompactOperator_iff_seq (LinearMap.id : H →ₗ[𝕜] H)).2 fun u C hC => ?_
    have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
    refine h.exists_seq (fun n => ⟨u n, trivial⟩) (C + ‖A‖ * C) (fun n => ?_) fun n => ?_
    · have := mul_nonneg (norm_nonneg A) hC0
      linarith [hC n]
    · have : ‖A (u n)‖ ≤ ‖A‖ * C := A.le_opNorm_of_le (hC n)
      exact this.trans (by linarith)
  · intro _
    have := FiniteDimensional.proper_rclike 𝕜 H
    rw [hasCompactEmbedding_iff_seq]
    intro u C h1 _
    obtain ⟨w, _, φ, hφ, h⟩ := (isCompact_closedBall (0 : H) C).tendsto_subseq
      (x := fun n => (u n : H)) fun n => by simpa using h1 n
    exact ⟨w, φ, hφ, h⟩

/-! ### Reduced operators -/

/-- The parts of an operator with compact embedding have compact embedding. -/
theorem HasCompactEmbedding.part {M : Submodule 𝕜 H} {N : Submodule 𝕜 K} [CompleteSpace M]
    (hT : T.HasCompactEmbedding) :
    (T.part M N).HasCompactEmbedding := by
  rw [hasCompactEmbedding_iff_seq]
  intro u C h1 h2
  obtain ⟨w, φ, hφ, hw⟩ := hT.exists_seq
    (fun n => ⟨(u n : M), mem_domain_of_mem_domain_part (u n).2⟩) C h1 h2
  have h3 : CauchySeq fun n => (u (φ n) : M) :=
    M.subtypeₗᵢ.cauchySeq_comp_iff.1 hw.cauchySeq
  obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete h3
  exact ⟨v, φ, hφ, hv⟩

/-- If `M`, `N` reduce `T` and the two parts of `T` have compact embedding, so has `T`. -/
theorem Reduces.hasCompactEmbedding {M : Submodule 𝕜 H} {N : Submodule 𝕜 K}
    [M.HasOrthogonalProjection] [N.HasOrthogonalProjection] (h : T.Reduces M N)
    (h1 : (T.part M N).HasCompactEmbedding) (h2 : (T.part Mᗮ Nᗮ).HasCompactEmbedding) :
    T.HasCompactEmbedding := by
  rw [hasCompactEmbedding_iff_seq]
  intro u C h3 h4
  have h' := h.orthogonal
  obtain ⟨v, φ, hφ, hv⟩ := h1.exists_seq
    (fun n => ⟨⟨_, M.starProjection_apply_mem (u n)⟩,
      h.mem_domain_part_iff.2 (h.mem_domain (u n).2)⟩) C
    (fun n => (M.norm_starProjection_apply_le _).trans (h3 n))
    (fun n => by
      refine le_trans (le_of_eq ?_) ((N.norm_starProjection_apply_le _).trans (h4 n))
      rw [← h.map_proj]
      rfl)
  obtain ⟨w, ψ, hψ, hw⟩ := h2.exists_seq
    (fun n => ⟨⟨_, Mᗮ.starProjection_apply_mem (u (φ n))⟩,
      h'.mem_domain_part_iff.2 (h'.mem_domain (u (φ n)).2)⟩) C
    (fun n => (Mᗮ.norm_starProjection_apply_le _).trans (h3 _))
    (fun n => by
      refine le_trans (le_of_eq ?_) ((Nᗮ.norm_starProjection_apply_le _).trans (h4 (φ n)))
      rw [← h'.map_proj]
      rfl)
  refine ⟨v + w, φ ∘ ψ, hφ.comp hψ, ?_⟩
  have h5 := (((continuous_subtypeVal.tendsto _).comp hv).comp hψ.tendsto_atTop).add
    ((continuous_subtypeVal.tendsto _).comp hw)
  refine h5.congr fun n => ?_
  exact Submodule.starProjection_add_starProjection_orthogonal _

/-! ### Kernel, gap, range -/

section ker

variable [CompleteSpace H]

omit [CompleteSpace H] in
/-- The kernel of an operator with compact embedding is finite-dimensional. -/
theorem HasCompactEmbedding.finiteDimensional_ker (hT : T.HasCompactEmbedding) :
    FiniteDimensional 𝕜 T.ker := by
  refine hT.finiteDimensional_of_norm_apply_le 0 fun x hx => ?_
  obtain ⟨y, rfl, hy⟩ := mem_ker_iff.1 hx
  exact ⟨y.2, by rw [Subtype.coe_eta, hy, norm_zero, zero_mul]⟩

omit [CompleteSpace H] in
/-- A closed operator with compact embedding is bounded below on the orthogonal complement of its
kernel. -/
theorem HasCompactEmbedding.exists_gap (hT : T.HasCompactEmbedding) (hc : T.IsClosed) :
    ∃ δ > 0, ∀ u : T.domain, (u : H) ∈ T.kerᗮ → δ * ‖(u : H)‖ ≤ ‖T u‖ := by
  by_contra! hcon
  choose! v hv hv' using fun n : ℕ => hcon (1 / ((n : ℝ) + 1)) Nat.one_div_pos_of_nat
  have hv0 (n : ℕ) : 0 < ‖(v n : H)‖ := by
    rw [norm_pos_iff]
    intro h0
    have h1 : v n = 0 := Subtype.ext h0
    have h2 := hv' n
    rw [h1, map_zero, Submodule.coe_zero, norm_zero, norm_zero, mul_zero] at h2
    exact lt_irrefl _ h2
  -- normalise
  set u : ℕ → T.domain := fun n => ((‖(v n : H)‖⁻¹ : ℝ) : 𝕜) • v n with hu
  have h1 (n : ℕ) : ‖(u n : H)‖ = 1 := by
    rw [hu]
    simp only [Submodule.coe_smul, norm_smul, RCLike.norm_ofReal, abs_inv, abs_norm]
    exact inv_mul_cancel₀ (hv0 n).ne'
  have h2 (n : ℕ) : ‖T (u n)‖ ≤ 1 / ((n : ℝ) + 1) := by
    rw [hu]
    simp only [map_smul, norm_smul, RCLike.norm_ofReal, abs_inv, abs_norm]
    rw [inv_mul_le_iff₀ (hv0 n), mul_comm]
    exact (hv' n).le
  have h3 (n : ℕ) : ‖T (u n)‖ ≤ 1 := (h2 n).trans (by
    rw [div_le_one (by positivity)]
    linarith [n.cast_nonneg (α := ℝ)])
  have h4 : Tendsto (fun n => T (u n)) atTop (𝓝 0) :=
    squeeze_zero_norm h2 tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨w, φ, hφ, hw⟩ := hT.exists_seq u 1 (fun n => (h1 n).le) h3
  have h5 : (w, (0 : K)) ∈ T.graph :=
    hc.mem_graph_of_tendsto hw (h4.comp hφ.tendsto_atTop)
  have h6 : w ∈ T.ker := by
    obtain ⟨y, hy, hy'⟩ := (mem_graph_iff _).1 h5
    exact mem_ker_iff.2 ⟨y, hy.symm, hy'⟩
  have h7 : w ∈ T.kerᗮ := (Submodule.isClosed_orthogonal _).mem_of_tendsto hw
    (Eventually.of_forall fun n => T.kerᗮ.smul_mem _ (hv _))
  have h8 : w = 0 := inner_self_eq_zero.1 (h7 w h6)
  have h9 : ‖w‖ = 1 := tendsto_nhds_unique hw.norm (by simp only [h1]; exact tendsto_const_nhds)
  rw [h8, norm_zero] at h9
  exact zero_ne_one h9

omit [CompleteSpace H] in
/-- Every value of `T` is attained at a vector orthogonal to the kernel. -/
theorem exists_apply_eq_of_mem_ker_orthogonal [T.ker.HasOrthogonalProjection] (x : T.domain) :
    ∃ y : T.domain, (y : H) ∈ T.kerᗮ ∧ T y = T x := by
  obtain ⟨z, hz, hz'⟩ := mem_ker_iff.1 (T.ker.starProjection_apply_mem (x : H))
  refine ⟨x - z, ?_, by rw [map_sub, hz', sub_zero]⟩
  rw [Submodule.coe_sub, ← hz]
  exact Submodule.sub_starProjection_mem_orthogonal _

/-- An operator which is bounded below on the complement of its kernel has closed range. -/
theorem isClosed_range_of_gap (hc : T.IsClosed) {δ : ℝ} (hδ : 0 < δ)
    (h : ∀ u : T.domain, (u : H) ∈ T.kerᗮ → δ * ‖(u : H)‖ ≤ ‖T u‖) :
    _root_.IsClosed (Set.range T) := by
  have : CompleteSpace T.ker := (isClosed_ker hc).completeSpace_coe
  refine isClosed_of_closure_subset fun w hw => ?_
  obtain ⟨z, hz, hlim⟩ := mem_closure_iff_seq_limit.1 hw
  have h1 (n : ℕ) : ∃ y : T.domain, (y : H) ∈ T.kerᗮ ∧ T y = z n := by
    obtain ⟨x, hx⟩ := hz n
    obtain ⟨y, hy, hy'⟩ := T.exists_apply_eq_of_mem_ker_orthogonal x
    exact ⟨y, hy, hy'.trans hx⟩
  choose y hy hy' using h1
  have h2 : CauchySeq fun n => (y n : H) := by
    have h3 := hlim.cauchySeq
    rw [Metric.cauchySeq_iff'] at h3 ⊢
    intro ε hε
    refine (h3 (δ * ε) (by positivity)).imp fun N hN n hn => ?_
    have h4 := hN n hn
    rw [dist_eq_norm] at h4 ⊢
    rw [← hy', ← hy', ← map_sub] at h4
    have h5 := h (y n - y N) (T.kerᗮ.sub_mem (hy n) (hy N))
    exact lt_of_mul_lt_mul_left (h5.trans_lt h4) hδ.le
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete h2
  have h3 : (x, w) ∈ T.graph :=
    hc.mem_graph_of_tendsto hx (by simpa only [hy'] using hlim)
  obtain ⟨x', _, hx'⟩ := (mem_graph_iff _).1 h3
  exact ⟨x', hx'⟩

/-- A closed operator with compact embedding has closed range. -/
theorem HasCompactEmbedding.isClosed_range (hT : T.HasCompactEmbedding)
    (hc : T.IsClosed) : _root_.IsClosed (Set.range T) := by
  obtain ⟨δ, hδ, h⟩ := hT.exists_gap hc
  exact isClosed_range_of_gap hc hδ h

end ker

/-! ### Compact embedding by means of resolvents -/

section resolvent

variable [CompleteSpace H] [CompleteSpace K]

/-- For closed `T`, the operator `resolventSq T` is `j j†`, where `j` is the inclusion of the
domain with the graph norm. -/
theorem resolventSq_eq_comp_adjoint [CompleteSpace T.graphL2] (hT : T.IsClosed) :
    T.resolventSq = T.graphFst ∘L ContinuousLinearMap.adjoint T.graphFst := by
  ext f
  set g : T.graphL2 := ⟨_, graphProj_mem hT (toLp 2 (f, 0))⟩ with hg
  have h : ContinuousLinearMap.adjoint T.graphFst f = g := by
    refine ext_inner_right 𝕜 fun z => ?_
    rw [ContinuousLinearMap.adjoint_inner_left, Submodule.coe_inner, hg, inner_graphProj,
      (graphProj_eq_self_iff hT).2 z.2, prod_inner_apply]
    simp only [inner_zero_left, add_zero]
    rfl
  rw [ContinuousLinearMap.comp_apply, h]
  rfl

/-- A closed operator has compact embedding if and only if `(1 + T† T)⁻¹` is compact. -/
theorem hasCompactEmbedding_iff_resolventSq (hT : T.IsClosed) :
    T.HasCompactEmbedding ↔ IsCompactOperator T.resolventSq := by
  have := completeSpace_graphL2 hT
  rw [resolventSq_eq_comp_adjoint hT]
  constructor
  · exact fun h => h.comp_clm _
  · exact fun h => ContinuousLinearMap.isCompactOperator_adjoint_iff.1
      (ContinuousLinearMap.isCompactOperator_adjoint_of_comp h)

/-- A closed, densely defined operator `T` has compact embedding if and only if `T† T` has. -/
theorem hasCompactEmbedding_adjointCompSelf_iff (hT : T.IsClosed)
    (hd : Dense (T.domain : Set H)) :
    T.adjointCompSelf.HasCompactEmbedding ↔ T.HasCompactEmbedding := by
  constructor
  · intro h
    rw [hasCompactEmbedding_iff_resolventSq hT]
    refine (isCompactOperator_iff_seq (T.resolventSq : H →ₗ[𝕜] H)).2 fun f C hC => ?_
    have h1 (n : ℕ) : (T.resolventSq (f n), f n - T.resolventSq (f n)) ∈
        T.adjointCompSelf.graph := by
      rw [mem_graph_adjointCompSelf_iff_resolventSq hT hd, add_sub_cancel]
    choose y hy hy' using fun n => (mem_graph_iff _).1 (h1 n)
    have h2 (n : ℕ) : ‖T.resolventSq (f n)‖ ≤ ‖T.resolventSq‖ * C :=
      T.resolventSq.le_opNorm_of_le (hC n)
    have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
    obtain ⟨w, φ, hφ, hw⟩ := h.exists_seq y (C + ‖T.resolventSq‖ * C)
      (fun n => by rw [hy]; linarith [h2 n])
      (fun n => by rw [hy']; exact (norm_sub_le _ _).trans (add_le_add (hC n) (h2 n)))
    exact ⟨w, φ, hφ, hw.congr fun n => hy _⟩
  · intro h
    rw [hasCompactEmbedding_iff_seq]
    intro u C h1 h2
    refine h.exists_seq (fun n => ⟨u n, domain_adjointCompSelf_le (u n).2⟩) C h1 fun n => ?_
    have hC0 : 0 ≤ C := (norm_nonneg _).trans (h1 0)
    refine le_of_sq_le_sq ?_ hC0
    rw [← inner_self_eq_norm_sq (𝕜 := 𝕜), ← inner_adjointCompSelf hd (u n) ⟨u n, _⟩]
    refine (re_inner_le_norm _ _).trans ?_
    rw [sq]
    exact mul_le_mul (h2 n) (h1 n) (norm_nonneg _) hC0

omit [CompleteSpace K] in
/-- The resolvent of a closed operator is continuous. -/
theorem continuous_resolventLM {A : H →ₗ.[𝕜] H} (hA : A.IsClosed) {z : 𝕜}
    (hz : z ∈ A.resolventSet) : Continuous (A.resolventLM z) := by
  refine LinearMap.continuous_of_isClosed_graph _ ?_
  have : ((A.resolventLM z).graph : Set (H × H)) =
      (fun p : H × H => (p.2, z • p.2 - p.1)) ⁻¹' (A.graph : Set (H × H)) := by
    ext ⟨y, x⟩
    simp only [SetLike.mem_coe, LinearMap.mem_graph_iff, Set.mem_preimage]
    constructor
    · rintro rfl
      refine (mem_graph_iff _).2 ⟨⟨_, resolventLM_apply_mem_domain hz y⟩, rfl, ?_⟩
      rw [eq_sub_iff_add_eq, add_comm, ← eq_sub_iff_add_eq]
      exact (smul_resolventLM_apply_sub_apply hz y).symm
    · intro h
      obtain ⟨u, hu, hu'⟩ := (mem_graph_iff _).1 h
      simp only at hu hu'
      subst hu
      exact (resolventLM_apply_eq hz u.2 (by rw [Subtype.coe_eta, hu', sub_sub_cancel])).symm
  rw [this]
  exact _root_.IsClosed.preimage (by fun_prop) hA

omit [CompleteSpace K] in
/-- A closed operator has compact embedding if and only if one of its resolvents is compact. -/
theorem hasCompactEmbedding_iff_resolventLM {A : H →ₗ.[𝕜] H} (hA : A.IsClosed) {z : 𝕜}
    (hz : z ∈ A.resolventSet) : A.HasCompactEmbedding ↔ IsCompactOperator (A.resolventLM z) := by
  have hc := continuous_resolventLM hA hz
  set R : H →L[𝕜] H := ⟨A.resolventLM z, hc⟩ with hR
  constructor
  · intro h
    refine (isCompactOperator_iff_seq (A.resolventLM z)).2 fun f C hC => ?_
    have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
    have h1 (n : ℕ) : ‖A.resolventLM z (f n)‖ ≤ ‖R‖ * C := R.le_opNorm_of_le (hC n)
    refine h.exists_seq (fun n => ⟨_, resolventLM_apply_mem_domain hz (f n)⟩)
      (‖R‖ * C + (‖z‖ * (‖R‖ * C) + C)) (fun n => ?_) fun n => ?_
    · have : 0 ≤ ‖z‖ * (‖R‖ * C) := by positivity
      linarith [h1 n]
    · have h2 := smul_resolventLM_apply_sub_apply hz (f n)
      rw [sub_eq_iff_eq_add, add_comm, ← sub_eq_iff_eq_add] at h2
      rw [← h2]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_smul]
      have h3 : 0 ≤ ‖R‖ * C := by positivity
      have h4 := mul_le_mul_of_nonneg_left (h1 n) (norm_nonneg z)
      linarith [hC n]
  · intro h
    rw [hasCompactEmbedding_iff_seq]
    intro u C h1 h2
    obtain ⟨w, φ, hφ, hw⟩ := (isCompactOperator_iff_seq (A.resolventLM z)).1 h
      (fun n => z • (u n : H) - A (u n)) (‖z‖ * C + C) fun n => by
        refine (norm_sub_le _ _).trans ?_
        rw [norm_smul]
        exact add_le_add (mul_le_mul_of_nonneg_left (h1 n) (norm_nonneg z)) (h2 n)
    exact ⟨w, φ, hφ, hw.congr fun n => resolventLM_apply_eq hz (u _).2 rfl⟩

end resolvent

end LinearPMap
