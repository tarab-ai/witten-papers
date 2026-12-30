/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Operators.FriedrichsExtension
import Geomlib.Operators.Gap

/-!
# Forms with a compactly embedded domain

Let `q` be a closed semibounded form with a dense domain in the Hilbert space `H`, and `A` its
operator. The domain of `q`, with the norm `‖x‖² = q(x, x) + c ‖x‖²`, is compactly embedded in `H`
if and only if the domain of `A` is. Then `H` has a Hilbert basis of eigenvectors of `A`, and the
eigenvalues tend to `+∞`.

## Main results

* `SemiboundedForm.IsClosed.hasCompactEmbedding_operator_iff`,
  `SemiboundedForm.IsClosed.hasCompactEmbedding_operator_iff_seq`: compact embedding, by means of
  the operator `T` with `‖T x‖² = q(x, x) + c ‖x‖²`, and by sequences.
* `SemiboundedForm.IsClosed.exists_hilbertBasis_eigenvectors`: the spectral theorem.

## References

* M. Reed, B. Simon, *Methods of modern mathematical physics IV*, Theorem XIII.64.
-/

open Filter Topology
open scoped LinearPMap InnerProductSpace

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

namespace SemiboundedForm

variable {q : SemiboundedForm 𝕜 H} {c : ℝ}

/-- **Compact embedding of the domain of a form**: the operator `A` of the form has compact
embedding if and only if the operator `T` with `‖T x‖² = q(x, x) + c ‖x‖²` has. -/
theorem IsClosed.hasCompactEmbedding_operator_iff (hq : q.IsClosed)
    (hd : Dense (q.domain : Set H)) (hc : q.IsShift c) :
    q.operator.HasCompactEmbedding ↔ (toLinearPMap hc).HasCompactEmbedding := by
  have hd' : Dense ((toLinearPMap hc).domain : Set H) := hd
  have h1 := operator_ofLinearPMap hd'
  rw [ofLinearPMap_toLinearPMap] at h1
  rw [← LinearPMap.hasCompactEmbedding_adjointCompSelf_iff ((isClosed_toLinearPMap_iff hc).2 hq)
    hd', ← h1]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [operator_shift hd]
    exact h.vadd_clm _
  · have h2 : q = (q.shift c).shift (-c) := by rw [shift_shift, add_neg_cancel, shift_zero]
    rw [h2, operator_shift (q := q.shift c) hd]
    exact h.vadd_clm _

/-- **Compact embedding by sequences**: a sequence which is bounded in `H`, and for which the values
of the form are bounded, has a subsequence which converges in `H`. -/
theorem IsClosed.hasCompactEmbedding_operator_iff_seq (hq : q.IsClosed)
    (hd : Dense (q.domain : Set H)) : q.operator.HasCompactEmbedding ↔
      ∀ (u : ℕ → q.domain) (C : ℝ), (∀ n, ‖(u n : H)‖ ≤ C) → (∀ n, q.quad (u n) ≤ C) →
        ∃ (w : H) (φ : ℕ → ℕ), StrictMono φ ∧ Tendsto (fun n => (u (φ n) : H)) atTop (𝓝 w) := by
  obtain ⟨c, hc⟩ := q.exists_isShift
  have h0 (x : q.domain) : ‖toLinearPMap hc x‖ ^ 2 = q.quad x + c * ‖(x : H)‖ ^ 2 := by
    have h1 := congrArg RCLike.re (inner_toLinearPMap hc x x)
    rwa [← norm_sq_eq_re_inner, map_add, inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow,
      ← RCLike.ofReal_mul, RCLike.ofReal_re] at h1
  rw [hq.hasCompactEmbedding_operator_iff hd hc, LinearPMap.hasCompactEmbedding_iff_seq]
  constructor
  · intro h u C h1 h2
    have hC : 0 ≤ C := (norm_nonneg _).trans (h1 0)
    refine h u (max C √(C + |c| * C ^ 2)) (fun n => (h1 n).trans (le_max_left _ _))
      fun n => le_max_of_le_right (Real.le_sqrt_of_sq_le ?_)
    rw [h0]
    gcongr
    exacts [h2 n, le_abs_self c, h1 n]
  · intro h (u : ℕ → q.domain) C h1 h2
    refine h u (max C (C ^ 2 + |c| * C ^ 2)) (fun n => (h1 n).trans (le_max_left _ _))
      fun n => le_max_of_le_right ?_
    have h3 := pow_le_pow_left₀ (norm_nonneg _) (h2 n) 2
    rw [h0] at h3
    have h4 : -c * ‖(u n : H)‖ ^ 2 ≤ |c| * C ^ 2 := by
      gcongr
      exacts [neg_le_abs c, h1 n]
    linarith

/-- **The spectral theorem for forms with a compactly embedded domain.** There is a Hilbert basis of
eigenvectors of the operator of the form, and the eigenvalues tend to `+∞`. -/
theorem IsClosed.exists_hilbertBasis_eigenvectors (hq : q.IsClosed)
    (hd : Dense (q.domain : Set H)) (h : q.operator.HasCompactEmbedding) :
    ∃ (ι : Type) (b : HilbertBasis ι 𝕜 H) (l : ι → ℝ),
      (∀ i, b i ∈ q.operator.eigenspace (l i : 𝕜)) ∧ Tendsto l cofinite atTop := by
  obtain ⟨ι, b, l, hb, hl⟩ := (hq.isSelfAdjoint_operator hd).exists_hilbertBasis_eigenvectors h
  refine ⟨ι, b, l, hb, tendsto_atTop.2 fun M => ?_⟩
  obtain ⟨a, ha⟩ := q.bddBelow
  have h1 (i : ι) : a ≤ l i := by
    obtain ⟨hi, h2⟩ := LinearPMap.mem_eigenspace_iff_exists.1 (hb i)
    have h3 := (hq.isLowerBound_iff_operator hd).1 ha ⟨b i, hi⟩
    rwa [h2, inner_smul_left, inner_self_eq_norm_sq_to_K, b.orthonormal.1 i, RCLike.conj_ofReal,
      RCLike.ofReal_one, one_pow, one_pow, mul_one, mul_one, RCLike.ofReal_re] at h3
  filter_upwards [tendsto_atTop.1 hl (max M (|a| + 1))] with i hi
  rcases le_abs'.1 hi with h2 | h2
  · linarith [le_max_right M (|a| + 1), neg_abs_le a, h1 i]
  · exact (le_max_left _ _).trans h2

end SemiboundedForm
