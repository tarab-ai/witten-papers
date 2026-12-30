/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Operators.Diagonal
import Geomlib.Operators.NormResolvent

/-!
# Bounded operators that converge to an unbounded operator

Let `T₀` be the operator with the eigenvectors `b i` and the eigenvalues `i = 0, 1, 2, …` in a
Hilbert space with the basis `b`. It is self-adjoint and not bounded. The operators `T n` with the
eigenvalues `(n + 1) i / (n + 1 + i)` are bounded. We have `(z - T n)⁻¹ → (z - T₀)⁻¹` in norm for
`z = √-1`, with the distance at most `1 / (n + 1)`. So `T n → T₀` in the gap topology. Here there is
no relatively bounded change with a small bound: the domains are different.

* `LinearPMap.norm_resolventCLM_diagOp_sub_le`: the distance of the resolvents of two diagonal
  operators.
* `LinearPMap.tendsto_graphProj_diagOp_yosida`: the example.
* `LinearPMap.norm_resolventCLM_diagOp_natCast`: for `z = k + t √-1`, where `k` is an eigenvalue of
  `T₀`, the norm of the resolvent is `1 / |t|`. So the bound `IsSelfAdjoint.norm_resolventCLM_le`
  is attained.
-/

open Filter Topology
open scoped LinearPMap InnerProductSpace

namespace LinearPMap

variable {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [CompleteSpace H] {b : HilbertBasis ι 𝕜 H} {z : 𝕜}

theorem sub_mul_inner_resolventCLM_diagOp {a : ι → 𝕜} (hz : z ∈ (diagOp b a).resolventSet) (f : H)
    (i : ι) : (z - a i) * ⟪b i, (diagOp b a).resolventCLM z f⟫_𝕜 = ⟪b i, f⟫_𝕜 := by
  have h := mem_graph_diagOp_iff.1 (mem_graph_resolventCLM isClosed_diagOp hz f) i
  rw [inner_sub_right, inner_smul_right] at h
  linear_combination h

theorem sub_ne_zero_of_mem_resolventSet_diagOp {a : ι → 𝕜} (hz : z ∈ (diagOp b a).resolventSet)
    (i : ι) : z - a i ≠ 0 := by
  intro h
  have h1 := sub_mul_inner_resolventCLM_diagOp hz (b i) i
  rw [h, zero_mul, inner_self_eq_norm_sq_to_K, b.orthonormal.1] at h1
  simp at h1

/-- The distance of the resolvents of two diagonal operators. -/
theorem norm_resolventCLM_diagOp_sub_le {a a' : ι → 𝕜} (hz : z ∈ (diagOp b a).resolventSet)
    (hz' : z ∈ (diagOp b a').resolventSet) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ i, ‖a i - a' i‖ ≤ c * (‖z - a i‖ * ‖z - a' i‖)) :
    ‖(diagOp b a).resolventCLM z - (diagOp b a').resolventCLM z‖ ≤ c := by
  refine ContinuousLinearMap.opNorm_le_bound _ hc fun f => ?_
  set x := ((diagOp b a).resolventCLM z - (diagOp b a').resolventCLM z) f with hx
  have h1 (i : ι) : ‖⟪b i, x⟫_𝕜‖ ≤ c * ‖⟪b i, f⟫_𝕜‖ := by
    have h2 := sub_mul_inner_resolventCLM_diagOp hz f i
    have h3 := sub_mul_inner_resolventCLM_diagOp hz' f i
    have h4 : 0 < ‖z - a i‖ * ‖z - a' i‖ :=
      mul_pos (norm_pos_iff.2 (sub_ne_zero_of_mem_resolventSet_diagOp hz i))
        (norm_pos_iff.2 (sub_ne_zero_of_mem_resolventSet_diagOp hz' i))
    have h5 : ((z - a i) * (z - a' i)) * ⟪b i, x⟫_𝕜 = (a i - a' i) * ⟪b i, f⟫_𝕜 := by
      rw [hx, _root_.sub_apply, inner_sub_right]
      linear_combination (z - a' i) * h2 - (z - a i) * h3
    have h6 := congrArg norm h5
    rw [norm_mul, norm_mul, norm_mul] at h6
    refine le_of_mul_le_mul_left ?_ h4
    rw [h6]
    calc _ ≤ c * (‖z - a i‖ * ‖z - a' i‖) * ‖⟪b i, f⟫_𝕜‖ := by gcongr; exact h i
      _ = _ := by ring
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow]
  refine hasSum_le (fun i => ?_) (b.hasSum_norm_inner_sq x)
    ((b.hasSum_norm_inner_sq f).mul_left (c ^ 2))
  rw [← mul_pow]
  gcongr
  exact h1 i

/-- **Bounded operators that converge to an unbounded operator in the gap topology.** The operators
with the eigenvalues `(n + 1) i / (n + 1 + i)` are defined everywhere. They converge to the operator
with the eigenvalues `i`. This operator is not bounded: it has compact embedding. -/
theorem tendsto_graphProj_diagOp_yosida {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (b : HilbertBasis ℕ ℂ H) :
    Tendsto (fun n : ℕ => (diagOp b fun i => (((n + 1) * i / (n + 1 + i) : ℝ) : ℂ)).graphProj) atTop
        (𝓝 (diagOp b fun i => ((i : ℝ) : ℂ)).graphProj) ∧
      (∀ n : ℕ, (diagOp b fun i => (((n + 1) * i / (n + 1 + i) : ℝ) : ℂ)).domain = ⊤) ∧
        (diagOp b fun i => ((i : ℝ) : ℂ)).HasCompactEmbedding := by
  have hT (a : ℕ → ℝ) : IsSelfAdjoint (diagOp b fun i => (a i : ℂ)) :=
    isSelfAdjoint_diagOp fun _ => Complex.conj_ofReal _
  have hI : RCLike.im Complex.I ≠ 0 := by simp
  have hn (s : ℝ) (hs : 0 ≤ s) : s ≤ ‖Complex.I - (s : ℂ)‖ := by
    have h := Complex.abs_re_le_norm (Complex.I - (s : ℂ))
    simpa [abs_of_nonneg hs] using h
  refine ⟨?_, fun n => ?_, ?_⟩
  · rw [IsSelfAdjoint.tendsto_graphProj_iff_resolventCLM (fun n => hT _) (hT _) hI,
      tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_)
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    refine norm_resolventCLM_diagOp_sub_le ((hT _).mem_resolventSet hI)
      ((hT _).mem_resolventSet hI) (by positivity) fun i => ?_
    have h1 : ((n : ℝ) + 1) * i / (n + 1 + i) - i =
        -(1 / ((n : ℝ) + 1) * (((n : ℝ) + 1) * i / (n + 1 + i) * i)) := by
      have : (n : ℝ) + 1 + i ≠ 0 := by positivity
      field_simp
      ring
    rw [← Complex.ofReal_sub, Complex.norm_real, h1, norm_neg, Real.norm_of_nonneg (by positivity)]
    gcongr
    · exact hn _ (by positivity)
    · exact hn _ (by positivity)
  · rw [Submodule.eq_top_iff']
    intro x
    rw [mem_domain_diagOp_iff]
    refine Summable.of_nonneg_of_le (fun i => by positivity) (fun i => ?_)
      ((b.hasSum_norm_inner_sq x).summable.mul_left (((n : ℝ) + 1) ^ 2))
    gcongr
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
    gcongr
    linarith
  · rw [hasCompactEmbedding_diagOp_iff, Nat.cofinite_eq_atTop]
    refine tendsto_natCast_atTop_atTop.congr fun n => ?_
    rw [Complex.norm_real, Real.norm_of_nonneg (Nat.cast_nonneg _)]

/-- **The bound `1 / |Im z|` for the resolvent of a self-adjoint operator is attained**: for the
operator with the eigenvalues `0, 1, 2, …` and `z = k + t √-1` the norm is `1 / |t|`. -/
theorem norm_resolventCLM_diagOp_natCast {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (b : HilbertBasis ℕ ℂ H) (k : ℕ) {t : ℝ} (ht : t ≠ 0) :
    ‖(diagOp b fun i => ((i : ℝ) : ℂ)).resolventCLM (k + t * Complex.I)‖ = |t|⁻¹ := by
  have hT : IsSelfAdjoint (diagOp b fun i => ((i : ℝ) : ℂ)) :=
    isSelfAdjoint_diagOp fun _ => Complex.conj_ofReal _
  have hz : RCLike.im ((k : ℂ) + t * Complex.I) = t := by simp
  refine le_antisymm ?_ ?_
  · simpa only [hz] using hT.norm_resolventCLM_le (z := (k : ℂ) + t * Complex.I) (by rwa [hz])
  · have h1 := congrArg norm (sub_mul_inner_resolventCLM_diagOp
      (hT.mem_resolventSet (z := (k : ℂ) + t * Complex.I) (by rwa [hz])) (b k) k)
    rw [Complex.ofReal_natCast, add_sub_cancel_left, norm_mul, norm_mul, Complex.norm_I, mul_one,
      Complex.norm_real, Real.norm_eq_abs, inner_self_eq_norm_sq_to_K, b.orthonormal.1] at h1
    have h2 := (norm_inner_le_norm (𝕜 := ℂ) (b k) ((diagOp b fun i => ((i : ℝ) : ℂ)).resolventCLM
      (k + t * Complex.I) (b k))).trans (mul_le_mul_of_nonneg_left
        (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _))
    rw [b.orthonormal.1, one_mul, mul_one] at h2
    refine (inv_le_iff_one_le_mul₀' (abs_pos.2 ht)).2 ?_
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h2 (abs_nonneg t))
    rw [h1]
    simp

end LinearPMap
