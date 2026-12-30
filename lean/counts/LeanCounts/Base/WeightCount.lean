import LeanCounts.Base.QuiverComplex
/-! # The number of weights in `(0,1)` from the eigenvalues of `X`

Context: pure mathematics (matrices, linear algebra). Nothing here concerns cryptography or
security.

Source: `papers/one-bound-state/one-bound-state.tex`, Section 5 (the paragraphs "Linearisation" and "Proof of
Theorem 5.1") and formula (4.3) of `papers/orientifold/orientifold.tex`.

* `Vac.numWeights_eq`: if `X` is diagonal with the eigenvalues `x i`, then the number of weights is
  `2 (∑ i j, ([w + x i - x j ∈ (0,1)] - [x i - x j ∈ (0,1)]) + ∑ i f, [w + m f - x i ∈ (0,1)])`. The
  factor 2 comes from the pairs `x`, `1 - x`. -/

open Matrix

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 100] LieAlgebra.ofAssociativeAlgebra

namespace Counts
namespace Vac
variable {E Φ : Type} [Fintype E] [DecidableEq E] [Fintype Φ] [DecidableEq Φ] {w c : ℝ} {m : Φ → ℝ}

theorem lie_diagonal_iff {x : E → ℝ} {s : ℝ} {ξ : Matrix E E ℂ} :
    ⁅diagonal fun i => (x i : ℂ), ξ⁆ = (s : ℂ) • ξ ↔ ξ ∈ suppSub fun i j => x i - x j = s := by
  have h : ∀ i j, (⁅diagonal fun i => (x i : ℂ), ξ⁆ i j = ((s : ℂ) • ξ) i j ↔
      (ξ i j ≠ 0 → x i - x j = s)) := fun i j => by
    rw [Ring.lie_def, Matrix.sub_apply, diagonal_mul, mul_diagonal, Matrix.smul_apply, smul_eq_mul,
      mul_comm (ξ i j), ← sub_mul]
    refine ⟨fun h1 h0 => ?_, fun h1 => ?_⟩
    · have := mul_right_cancel₀ h0 h1; exact_mod_cast this
    · by_cases h0 : ξ i j = 0
      · rw [h0, mul_zero, mul_zero]
      · rw [← h1 h0]; push_cast; rfl
  exact ⟨fun h1 i j => (h i j).1 (congrFun₂ h1 i j), fun h1 => by ext i j; exact (h i j).2 (h1 i j)⟩

theorem homS_diagonal (z : Vac E Φ w c m) {x : E → ℝ} (hX : z.X = diagonal fun i => (x i : ℂ))
    (s : ℝ) : z.homS s = suppSub fun i j => x i - x j = s := by
  ext ξ; rw [mem_homS, hX]; exact lie_diagonal_iff

theorem diagonal_mul_iff {x : E → ℝ} {y : Φ → ℝ} {M : Matrix E Φ ℂ} :
    (diagonal fun i => (x i : ℂ)) * M = M * (diagonal fun f => (y f : ℂ)) ↔
      M ∈ suppSub fun i f => x i = y f := by
  have h : ∀ i f, (((diagonal fun i => (x i : ℂ)) * M) i f =
      (M * (diagonal fun f => (y f : ℂ))) i f ↔ (M i f ≠ 0 → x i = y f)) := fun i f => by
    rw [diagonal_mul, mul_diagonal, mul_comm (M i f)]
    refine ⟨fun h1 h0 => ?_, fun h1 => ?_⟩
    · have := mul_right_cancel₀ h0 h1; exact_mod_cast this
    · by_cases h0 : M i f = 0
      · rw [h0, mul_zero, mul_zero]
      · rw [h1 h0]
  exact ⟨fun h1 i j => (h i j).1 (congrFun₂ h1 i j), fun h1 => by ext i j; exact (h i j).2 (h1 i j)⟩

theorem mul_diagonal_iff {x : E → ℝ} {y : Φ → ℝ} {M : Matrix Φ E ℂ} :
    -(M * diagonal fun i => (x i : ℂ)) = (diagonal fun f => (y f : ℂ)) * M ↔
      M ∈ suppSub fun f i => -x i = y f := by
  have h : ∀ f i, ((-(M * diagonal fun i => (x i : ℂ))) f i =
      ((diagonal fun f => (y f : ℂ)) * M) f i ↔ (M f i ≠ 0 → -x i = y f)) := fun f i => by
    rw [Matrix.neg_apply, diagonal_mul, mul_diagonal, mul_comm (M f i), ← neg_mul]
    refine ⟨fun h1 h0 => ?_, fun h1 => ?_⟩
    · have := mul_right_cancel₀ h0 h1; exact_mod_cast this
    · by_cases h0 : M f i = 0
      · rw [h0, mul_zero, mul_zero]
      · rw [← h1 h0]; push_cast; rfl
  exact ⟨fun h1 i j => (h i j).1 (congrFun₂ h1 i j), fun h1 => by ext i j; exact (h i j).2 (h1 i j)⟩

theorem cplx_diagonal (z : Vac E Φ w c m) {x : E → ℝ} (hX : z.X = diagonal fun i => (x i : ℂ))
    (s : ℝ) : z.cplx s = ((suppSub fun i j => x i - x j = w + s).prod
      (suppSub fun i j => x i - x j = 1 - w + s)).prod
      ((suppSub fun i f => x i = w + m f + s).prod
        (suppSub fun f i => -x i = 1 - w - m f + s)) := by
  ext p
  rw [mem_cplx, hX, lie_diagonal_iff, lie_diagonal_iff, diagonal_mul_iff, mul_diagonal_iff]
  simp only [Submodule.mem_prod, and_assoc]

theorem finrank_prod' {V V' : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup V'] [Module ℂ V'] [FiniteDimensional ℂ V'] (S : Submodule ℂ V)
    (S' : Submodule ℂ V') :
    Module.finrank ℂ (S.prod S') = Module.finrank ℂ S + Module.finrank ℂ S' := by
  rw [(Submodule.prodEquiv S S').finrank_eq, Module.finrank_prod]

/-- the indices of the weights: the entries of `a`, `b`, `i`, `j`, of `ξ` and of the equation -/
abbrev WIdx (E Φ : Type) := ((E × E) ⊕ (E × E)) ⊕ (((E × Φ) ⊕ (Φ × E)) ⊕ ((E × E) ⊕ (E × E)))

theorem sum_ite_congr {ι : Type*} [Fintype ι] {P Q : ι → Prop} [DecidablePred P] [DecidablePred Q]
    (h : ∀ i, P i ↔ Q i) (a : ℤ) : (∑ i, if P i then a else 0) = ∑ i, if Q i then a else 0 :=
  Finset.sum_congr rfl fun i _ => if_congr (h i) rfl rfl

/-- the degree `s` of the entry, for a diagonal matrix `X` with the eigenvalues `x` -/
def degree (w : ℝ) (m : Φ → ℝ) (x : E → ℝ) : WIdx E Φ → ℝ :=
  Sum.elim (Sum.elim (fun p => x p.1 - x p.2 - w) (fun p => x p.1 - x p.2 - (1 - w)))
    (Sum.elim (Sum.elim (fun p => x p.1 - w - m p.2) (fun p => -x p.2 - (1 - w - m p.1)))
      (Sum.elim (fun p => x p.1 - x p.2) (fun p => x p.1 - x p.2 - 1)))

/-- the sign with which the entry is counted -/
def sgn : WIdx E Φ → ℤ := Sum.elim (fun _ => 1) (Sum.elim (fun _ => 1) (fun _ => -1))

theorem h1_eq_sum (z : Vac E Φ w c m) {x : E → ℝ} (hX : z.X = diagonal fun i => (x i : ℂ)) :
    ∀ s ∈ Set.Ioo (-1 : ℝ) 0, (z.h1 s : ℤ) = ∑ i, if degree w m x i = s then sgn i else 0 := by
  intro s hs
  rw [z.h1_eq hs, z.homS_diagonal hX, z.homS_diagonal hX, z.cplx_diagonal hX, finrank_prod',
    finrank_prod', finrank_prod']
  push_cast
  simp only [finrank_suppSub, Fintype.sum_sum_type, degree, sgn, Sum.elim_inl, Sum.elim_inr]
  have h1 : ∀ {ι : Type} [Fintype ι] {P Q : ι → Prop} [DecidablePred P] [DecidablePred Q],
      (∀ i, P i ↔ Q i) → -(∑ i, if P i then (1 : ℤ) else 0) = ∑ i, if Q i then -1 else 0 :=
    fun h => by
      rw [sum_ite_congr h, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ => by split_ifs <;> simp
  rw [sub_sub, sub_eq_add_neg, neg_add, add_assoc (_ + _) (_ + _)]
  refine congrArg₂ _ (congrArg₂ _ ?_ ?_) (congrArg₂ _ (congrArg₂ _ ?_ ?_)
    (congrArg₂ _ (h1 fun p => Iff.rfl) (h1 fun p => ?_)))
  · exact sum_ite_congr (fun p => ⟨fun h => by linarith, fun h => by linarith⟩) 1
  · exact sum_ite_congr (fun p => ⟨fun h => by linarith, fun h => by linarith⟩) 1
  · exact sum_ite_congr (fun p => ⟨fun h => by linarith, fun h => by linarith⟩) 1
  · exact sum_ite_congr (fun p => ⟨fun h => by linarith, fun h => by linarith⟩) 1
  · exact ⟨fun h => by linarith, fun h => by linarith⟩

/-- the number of weights in `(0,1)`, for a diagonal matrix `X` -/
theorem numWeights_eq (z : Vac E Φ w c m) {x : E → ℝ} (hX : z.X = diagonal fun i => (x i : ℂ)) :
    (z.numWeights : ℤ) = 2 * (∑ i, ∑ j, (inI (w + (x i - x j)) - inI (x i - x j)) +
      ∑ i, ∑ f, inI (w + m f - x i)) := by
  rw [numWeights, finsum_count _ _ _ (z.h1_eq_sum hX)]
  simp only [Fintype.sum_sum_type, degree, sgn, Sum.elim_inl, Sum.elim_inr, one_mul, neg_mul,
    Finset.sum_neg_distrib, Fintype.sum_prod_type]
  have hs : ∀ F G : ℝ → ℤ, (∀ t, F (-t) = G t) →
      ∑ i, ∑ j, F (x i - x j) = ∑ i, ∑ j, G (x i - x j) := fun F G h => by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [← h, neg_sub]
  have hc : ∀ F G : ℝ → ℤ, (∀ t, F t = G t) →
      ∑ i, ∑ j, F (x i - x j) = ∑ i, ∑ j, G (x i - x j) := fun F G h => by rw [funext h]
  rw [hs (fun t => inI (-(t - w))) (fun t => inI (w + t)) fun t => by congr 1; ring,
    hc (fun t => inI (-(t - (1 - w)))) (fun t => inI (w + t)) fun t => by
      rw [← inI_one_sub]; congr 1; ring,
    hs (fun t => inI (-t)) inI fun t => by rw [neg_neg],
    hc (fun t => inI (-(t - 1))) inI fun t => by rw [← inI_one_sub]; congr 1; ring,
    Finset.sum_comm (s := (Finset.univ : Finset Φ))]
  have h3 : ∑ i, ∑ f, inI (-(x i - w - m f)) = ∑ i, ∑ f, inI (w + m f - x i) :=
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun f _ => by congr 1; ring
  have h4 : ∑ i, ∑ f, inI (-(-x i - (1 - w - m f))) = ∑ i, ∑ f, inI (w + m f - x i) :=
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun f _ => by
      rw [← inI_one_sub]; congr 1; ring
  rw [h3, h4]
  simp only [Finset.sum_sub_distrib]
  ring

theorem finite_weights (z : Vac E Φ w c m) :
    (Set.Ioo (-1 : ℝ) 0 ∩ Function.support z.h1).Finite := by
  obtain ⟨x, z', hz, hX⟩ := z.exists_diagonal
  rw [show z.h1 = z'.h1 from funext fun s => (hz.h1_eq s).symm]
  exact finite_support_of_count _ _ _ (z'.h1_eq_sum hX)

/-- Two different weights in `(0,1)`. -/
theorem add_le_numWeights (z : Vac E Φ w c m) {s t : ℝ} (hs : s ∈ Set.Ioo (-1 : ℝ) 0)
    (ht : t ∈ Set.Ioo (-1 : ℝ) 0) (hst : s ≠ t) : z.h1 s + z.h1 t ≤ z.numWeights := by
  have hf := z.finite_weights
  rw [numWeights, ← finsum_mem_inter_support, finsum_mem_eq_finite_toFinset_sum _ hf,
    ← Finset.sum_pair hst]
  refine Finset.sum_le_sum_of_ne_zero fun r hr h0 => ?_
  rw [Set.Finite.mem_toFinset]
  rcases Finset.mem_insert.1 hr with rfl | hr
  · exact ⟨hs, h0⟩
  · obtain rfl := Finset.mem_singleton.1 hr
    exact ⟨ht, h0⟩

/-- The trace of the real equation. -/
theorem nsq_sub_nsq_strings (z : Vac E Φ w c m) {x : E → ℝ}
    (hX : z.X = diagonal fun i => (x i : ℂ)) : nsq z.I - nsq z.J = 4 * ∑ i, (x i + c) := by
  have h := congrArg trace z.realEq
  have h0 : ∀ M : Matrix E E ℂ, trace ⁅M, Mᴴ⁆ = 0 := fun M => by
    rw [Ring.lie_def, trace_sub, trace_mul_comm, sub_self]
  rw [trace_sub, trace_add, trace_add, h0, h0, trace_mul_comm, trace_conjTranspose_mul_self,
    trace_conjTranspose_mul_self, trace_smul, trace_add, hX, trace_diagonal, trace_smul,
    trace_one, zero_add, zero_add] at h
  have h1 : ((nsq z.I - nsq z.J : ℝ) : ℂ) = ((4 * ∑ i, (x i + c) : ℝ) : ℂ) := by
    push_cast; rw [h, Finset.sum_add_distrib]
    simp only [smul_eq_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  exact Complex.ofReal_injective h1

/-- The eigenvalues can be put in any order. -/
theorem exists_reindex (z : Vac E Φ w c m) {x : E → ℝ} (hX : z.X = diagonal fun i => (x i : ℂ))
    (e : E ≃ E) : ∃ z', z.Equiv z' ∧ z'.X = diagonal fun i => (x (e i) : ℂ) := by
  let U : Matrix E E ℂ := of fun i j => if e i = j then 1 else 0
  have h : ∀ (y : E → ℂ) (i j : E), (U * diagonal y * Uᴴ) i j = if i = j then y (e i) else 0 := by
    intro y i j
    rw [Matrix.mul_apply, Finset.sum_eq_single (e i)]
    · by_cases hij : i = j
      · simp [U, mul_diagonal, hij]
      · simp [U, mul_diagonal, hij, Ne.symm hij]
    · intro l _ hl; simp [U, mul_diagonal, hl.symm]
    · simp
  have hU : U ∈ unitaryGroup E ℂ := by
    rw [mem_unitaryGroup_iff, star_eq_conjTranspose]
    ext i j
    have := h (fun _ => 1) i j
    rwa [diagonal_one, Matrix.mul_one] at this
  refine ⟨z.conj _ hU, z.equiv_conj _ hU, ?_⟩
  change U * z.X * Uᴴ = _
  rw [hX]
  ext i j
  rw [h, diagonal_apply]

end Vac
end Counts
