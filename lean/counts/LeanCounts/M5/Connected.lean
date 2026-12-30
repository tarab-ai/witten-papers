import LeanCounts.Base.WeightCount
import LeanCounts.M5.QuadraticForms
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.NumberTheory.Real.Irrational
/-! # Contributing solutions are irreducible, their eigenvalues form one chain

Context: pure mathematics (matrices, linear algebra). Nothing here concerns cryptography or
security.

Source: `papers/one-bound-state/one-bound-state.tex`, proof of Theorem 5.1. The paper uses the list of all
zeros (Lemma 5.2); the proof here does not need it.

* `Vac.finrank_le_h1`: closed fluctuations that are not exact are counted in `H¹`.
* `Vac.four_le_numWeights`: if `A` and `B` are block matrices for a decomposition of the
  eigenvectors of `X`, then `H¹` contains the weights `w` and `1 - w` twice (one centre of mass for
  each block).
* `Vac.contributes_iff_weights`: a solution contributes if and only if the weights of `H¹` in
  `(0,1)` are `w` and `1 - w`, each once.
* `Vac.exists_shift`: so for a contributing solution all eigenvalues of `X` differ by `a + b w`,
  `|b| < k`.
* `Vac.exists_chain`: up to gauge equivalence `X = diag (x₀ + i (1 - w))`, and no string gives a
  weight in `(0,1)`. This uses Lemma 4.3 of the orientifold paper. -/

open Matrix

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 100] LieAlgebra.ofAssociativeAlgebra

namespace Counts
namespace Vac

/-- The number of weights is 2 for the solutions that contribute to the index: by Lemma 5.3 a zero
contributes 1 if no weight lies in `(0,1)` except the pair `(w, 1 - w)` of the centre of mass, and 0
otherwise. -/
def Contributes {E Φ : Type} [Fintype E] [DecidableEq E] [Fintype Φ] [DecidableEq Φ] {w c : ℝ}
    {m : Φ → ℝ} (z : Vac E Φ w c m) : Prop := z.numWeights = 2

section
variable {E Φ : Type} [Fintype E] [DecidableEq E] [Fintype Φ] [DecidableEq Φ] {w c : ℝ} {m : Φ → ℝ}

theorem Equiv.contributes_iff {z z' : Vac E Φ w c m} (h : z.Equiv z') :
    z'.Contributes ↔ z.Contributes := by rw [Contributes, Contributes, h.numWeights_eq]

/-- Closed fluctuations that are not exact are counted in `H¹`. -/
theorem finrank_le_h1 (z : Vac E Φ w c m) {s : ℝ} (Q : Submodule ℂ (Fluct E Φ))
    (h1 : Q ≤ LinearMap.ker z.d₁ ⊓ z.cplx s) (h2 : Disjoint Q ((z.homS s).map z.d₀)) :
    Module.finrank ℂ Q ≤ z.h1 s := by
  have h3 : (z.homS s).map z.d₀ ≤ LinearMap.ker z.d₁ ⊓ z.cplx s := by
    rintro _ ⟨ξ, hξ, rfl⟩
    exact ⟨z.d₁_d₀ ξ, z.d₀_mem hξ⟩
  have h4 := Submodule.finrank_sup_add_finrank_inf_eq Q ((z.homS s).map z.d₀)
  rw [h2.eq_bot, finrank_bot, add_zero] at h4
  have h5 := Submodule.finrank_mono (sup_le h1 h3)
  rw [Vac.h1]; omega

/-- A diagonal matrix commutes with a block matrix if it is constant on the blocks. -/
theorem lie_diagonal_eq_zero {d : E → ℂ} {M : Matrix E E ℂ} (h : ∀ i j, M i j ≠ 0 → d i = d j) :
    ⁅diagonal d, M⁆ = 0 := by
  ext i j
  rw [Ring.lie_def, Matrix.sub_apply, diagonal_mul, mul_diagonal, Matrix.zero_apply]
  by_cases h0 : M i j = 0
  · rw [h0]; ring
  · rw [h i j h0]; ring

/-- If `a†` commutes with `A`, then `a = [ξ, A]` only for `a = 0`. -/
theorem eq_zero_of_eq_lie {a ξ A : Matrix E E ℂ} (h : ⁅aᴴ, A⁆ = 0) (ha : a = ⁅ξ, A⁆) : a = 0 := by
  have h1 : (aᴴ * a).trace = 0 := by
    have h2 : aᴴ * ⁅ξ, A⁆ = ⁅aᴴ * ξ, A⁆ := by
      have h3 : aᴴ * A = A * aᴴ := sub_eq_zero.1 h
      rw [Ring.lie_def, Ring.lie_def, Matrix.mul_sub, Matrix.mul_assoc, ← Matrix.mul_assoc aᴴ A, h3,
        Matrix.mul_assoc]
    rw [congrArg (aᴴ * ·) ha, h2, Ring.lie_def, trace_sub, trace_mul_comm, sub_self]
  rw [trace_conjTranspose_mul_self, Complex.ofReal_eq_zero, nsq_eq_zero_iff] at h1
  exact h1

/-- the diagonal matrices that are constant on `S` and on the complement -/
def blockDiag (S : Set E) [DecidablePred (· ∈ S)] : ℂ × ℂ →ₗ[ℂ] Matrix E E ℂ where
  toFun p := diagonal fun i => if i ∈ S then p.1 else p.2
  map_add' p q := by
    rw [diagonal_add]; congr 1; ext i; split_ifs <;> rfl
  map_smul' r p := by
    rw [RingHom.id_apply, ← diagonal_smul]; congr 1; ext i; rw [Pi.smul_apply]; split_ifs <;> rfl

theorem blockDiag_injective {S : Set E} [DecidablePred (· ∈ S)] {i j : E} (hi : i ∈ S)
    (hj : j ∉ S) : Function.Injective (blockDiag S) := by
  refine (injective_iff_map_eq_zero _).2 fun p hp => ?_
  have h1 := congrFun₂ hp i i
  have h2 := congrFun₂ hp j j
  simp only [blockDiag, LinearMap.coe_mk, AddHom.coe_mk, diagonal_apply_eq, hi, hj, ite_true,
    ite_false, Matrix.zero_apply] at h1 h2
  exact Prod.ext h1 h2

theorem conjTranspose_blockDiag (S : Set E) [DecidablePred (· ∈ S)] (p : ℂ × ℂ) :
    (blockDiag S p)ᴴ = blockDiag S (star p) := by
  change (diagonal _)ᴴ = diagonal _
  rw [diagonal_conjTranspose]; congr 1; ext i; simp only [Pi.star_apply]; split_ifs <;> rfl

theorem lie_blockDiag {S : Set E} [DecidablePred (· ∈ S)] {M : Matrix E E ℂ}
    (h : ∀ i j, M i j ≠ 0 → (i ∈ S ↔ j ∈ S)) (p : ℂ × ℂ) : ⁅blockDiag S p, M⁆ = 0 :=
  lie_diagonal_eq_zero fun i j h0 => by simp only [h i j h0]

theorem closed_a (z : Vac E Φ w c m) {a : Matrix E E ℂ} (hX : ⁅z.X, a⁆ = 0) (hB : ⁅a, z.B⁆ = 0) :
    ((a, 0), 0) ∈ LinearMap.ker z.d₁ ⊓ z.cplx (-w) := by
  refine ⟨?_, ?_⟩
  · rw [SetLike.mem_coe, LinearMap.mem_ker]; simp [d₁, hB]
  · rw [SetLike.mem_coe, mem_cplx]; simp [hX]

theorem closed_b (z : Vac E Φ w c m) {b : Matrix E E ℂ} (hX : ⁅z.X, b⁆ = 0) (hA : ⁅z.A, b⁆ = 0) :
    ((0, b), 0) ∈ LinearMap.ker z.d₁ ⊓ z.cplx (-(1 - w)) := by
  refine ⟨?_, ?_⟩
  · rw [SetLike.mem_coe, LinearMap.mem_ker]; simp [d₁, hA]
  · rw [SetLike.mem_coe, mem_cplx]; simp [hX]

section
variable {S : Set E} [DecidablePred (· ∈ S)] {i j : E}

theorem finrank_range_blockDiag (hi : i ∈ S) (hj : j ∉ S) {V : Type*} [AddCommGroup V] [Module ℂ V]
    {f : Matrix E E ℂ →ₗ[ℂ] V} (hf : Function.Injective f) :
    Module.finrank ℂ (LinearMap.range (f ∘ₗ blockDiag S)) = 2 := by
  rw [LinearMap.finrank_range_of_inj (f := f ∘ₗ blockDiag S) (hf.comp (blockDiag_injective hi hj))]
  simp

theorem two_le_h1_a (z : Vac E Φ w c m) (hi : i ∈ S) (hj : j ∉ S)
    (hX : ∀ p, ⁅z.X, blockDiag S p⁆ = 0) (hA : ∀ p, ⁅blockDiag S p, z.A⁆ = 0)
    (hB : ∀ p, ⁅blockDiag S p, z.B⁆ = 0) : 2 ≤ z.h1 (-w) := by
  let f : Matrix E E ℂ →ₗ[ℂ] Fluct E Φ := LinearMap.inl ℂ _ _ ∘ₗ LinearMap.inl ℂ _ _
  have hf : Function.Injective f := LinearMap.inl_injective.comp LinearMap.inl_injective
  rw [← finrank_range_blockDiag hi hj hf]
  refine z.finrank_le_h1 _ ?_ ?_
  · rintro _ ⟨p, rfl⟩
    exact z.closed_a (a := blockDiag S p) (hX p) (hB p)
  · rw [Submodule.disjoint_def]
    rintro _ ⟨p, rfl⟩ ⟨ξ, _, hξ⟩
    have h3 : blockDiag S p = ⁅ξ, z.A⁆ := (congrArg (fun q => q.1.1) hξ).symm
    rw [LinearMap.comp_apply, eq_zero_of_eq_lie (by rw [conjTranspose_blockDiag]; exact hA _) h3,
      map_zero]

theorem two_le_h1_b (z : Vac E Φ w c m) (hi : i ∈ S) (hj : j ∉ S)
    (hX : ∀ p, ⁅z.X, blockDiag S p⁆ = 0) (hA : ∀ p, ⁅blockDiag S p, z.A⁆ = 0)
    (hB : ∀ p, ⁅blockDiag S p, z.B⁆ = 0) : 2 ≤ z.h1 (-(1 - w)) := by
  let f : Matrix E E ℂ →ₗ[ℂ] Fluct E Φ := LinearMap.inl ℂ _ _ ∘ₗ LinearMap.inr ℂ _ _
  have hf : Function.Injective f := LinearMap.inl_injective.comp LinearMap.inr_injective
  rw [← finrank_range_blockDiag hi hj hf]
  refine z.finrank_le_h1 _ ?_ ?_
  · rintro _ ⟨p, rfl⟩
    exact z.closed_b (b := blockDiag S p) (hX p) (by rw [← lie_skew, hA, neg_zero])
  · rw [Submodule.disjoint_def]
    rintro _ ⟨p, rfl⟩ ⟨ξ, _, hξ⟩
    have h3 : blockDiag S p = ⁅ξ, z.B⁆ := (congrArg (fun q => q.1.2) hξ).symm
    rw [LinearMap.comp_apply, eq_zero_of_eq_lie (by rw [conjTranspose_blockDiag]; exact hB _) h3,
      map_zero]
end

/-- Two blocks: the weights `w` and `1 - w` occur twice. The strings play no role. -/
theorem four_le_numWeights (z : Vac E Φ w c m) (hw : 0 < w) (hw' : 2 * w < 1) {x : E → ℝ}
    (hX : z.X = diagonal fun i => (x i : ℂ)) {S : Set E} {i j : E} (hi : i ∈ S) (hj : j ∉ S)
    (hA : ∀ i j, z.A i j ≠ 0 → (i ∈ S ↔ j ∈ S)) (hB : ∀ i j, z.B i j ≠ 0 → (i ∈ S ↔ j ∈ S)) :
    4 ≤ z.numWeights := by
  classical
  have hXS : ∀ p, ⁅z.X, blockDiag S p⁆ = 0 := fun p => by
    rw [hX, Ring.lie_def]; change diagonal _ * diagonal _ - diagonal _ * diagonal _ = 0
    rw [diagonal_mul_diagonal, diagonal_mul_diagonal, sub_eq_zero]
    congr 1; ext i; exact mul_comm _ _
  have h1 := z.two_le_h1_a hi hj hXS (lie_blockDiag hA) (lie_blockDiag hB)
  have h2 := z.two_le_h1_b hi hj hXS (lie_blockDiag hA) (lie_blockDiag hB)
  have h3 := z.add_le_numWeights (s := -w) (t := -(1 - w)) ⟨by linarith, by linarith⟩
    ⟨by linarith, by linarith⟩ (by intro h; linarith)
  omega

/-- The centre of mass: the weights `w` and `1 - w` always occur. -/
theorem one_le_h1 [Nonempty E] (z : Vac E Φ w c m) :
    1 ≤ z.h1 (-w) ∧ 1 ≤ z.h1 (-(1 - w)) := by
  have h0 : ∀ M : Matrix E E ℂ, ⁅(1 : Matrix E E ℂ), M⁆ = 0 := fun M => by
    rw [Ring.lie_def, one_mul, mul_one, sub_self]
  have h0' : ∀ M : Matrix E E ℂ, ⁅M, (1 : Matrix E E ℂ)⁆ = 0 := fun M => by
    rw [Ring.lie_def, one_mul, mul_one, sub_self]
  have hne : (1 : Matrix E E ℂ) ≠ 0 := one_ne_zero
  have hs : ∀ (r : ℂ) (ξ M : Matrix E E ℂ), r • (1 : Matrix E E ℂ) = ⁅ξ, M⁆ →
      r • 1 = (0 : Matrix E E ℂ) := fun r ξ M h => eq_zero_of_eq_lie (by
      rw [conjTranspose_smul, conjTranspose_one, smul_lie, h0, smul_zero]) h
  constructor
  · have hv : (((1, 0), 0) : Fluct E Φ) ≠ 0 := fun h => hne (congrArg (fun q => q.1.1) h)
    rw [← finrank_span_singleton (K := ℂ) hv]
    refine z.finrank_le_h1 _ ?_ ?_
    · rw [Submodule.span_singleton_le_iff_mem]; exact z.closed_a (h0' _) (h0 _)
    · rw [Submodule.disjoint_def]
      rintro _ hx ⟨ξ, _, hξ⟩
      obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hx
      have h1 := hs r ξ z.A (congrArg (fun q => q.1.1) hξ).symm
      refine Prod.ext (Prod.ext h1 ?_) ?_ <;> exact smul_zero r
  · have hv : (((0, 1), 0) : Fluct E Φ) ≠ 0 := fun h => hne (congrArg (fun q => q.1.2) h)
    rw [← finrank_span_singleton (K := ℂ) hv]
    refine z.finrank_le_h1 _ ?_ ?_
    · rw [Submodule.span_singleton_le_iff_mem]; exact z.closed_b (h0' _) (h0' _)
    · rw [Submodule.disjoint_def]
      rintro _ hx ⟨ξ, _, hξ⟩
      obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hx
      have h1 := hs r ξ z.B (congrArg (fun q => q.1.2) hξ).symm
      refine Prod.ext (Prod.ext ?_ h1) ?_ <;> exact smul_zero r

/-- `Contributes` says what the paper says: the weights of `H¹` in `(0,1)` are `w` and `1 - w`, each
once. -/
theorem contributes_iff_weights [Nonempty E] (z : Vac E Φ w c m) (hw : 0 < w) (hw' : 2 * w < 1) :
    z.Contributes ↔ z.h1 (-w) = 1 ∧ z.h1 (-(1 - w)) = 1 ∧
      ∀ s ∈ Set.Ioo (-1 : ℝ) 0, s ≠ -w → s ≠ -(1 - w) → z.h1 s = 0 := by
  have hf := z.finite_weights
  obtain ⟨ha, hb⟩ := z.one_le_h1
  have hma : -w ∈ hf.toFinset := hf.mem_toFinset.2 ⟨⟨by linarith, by linarith⟩, by
    rw [Function.mem_support]; omega⟩
  have hmb : -(1 - w) ∈ hf.toFinset.erase (-w) := Finset.mem_erase.2 ⟨by intro h; linarith,
    hf.mem_toFinset.2 ⟨⟨by linarith, by linarith⟩, by rw [Function.mem_support]; omega⟩⟩
  have h1 : z.numWeights = z.h1 (-w) + (z.h1 (-(1 - w)) +
      ∑ s ∈ (hf.toFinset.erase (-w)).erase (-(1 - w)), z.h1 s) := by
    rw [Finset.add_sum_erase _ _ hmb, Finset.add_sum_erase _ _ hma, numWeights,
      ← finsum_mem_inter_support, finsum_mem_eq_finite_toFinset_sum _ hf]
  have h2 : ∑ s ∈ (hf.toFinset.erase (-w)).erase (-(1 - w)), z.h1 s = 0 ↔
      ∀ s ∈ Set.Ioo (-1 : ℝ) 0, s ≠ -w → s ≠ -(1 - w) → z.h1 s = 0 := by
    rw [Finset.sum_eq_zero_iff]
    refine ⟨fun h s hs h3 h4 => ?_, fun h s hs => ?_⟩
    · by_contra h5
      exact h5 (h s (Finset.mem_erase.2 ⟨h4, Finset.mem_erase.2 ⟨h3, hf.mem_toFinset.2 ⟨hs, h5⟩⟩⟩))
    · obtain ⟨h4, h5⟩ := Finset.mem_erase.1 hs
      obtain ⟨h3, h6⟩ := Finset.mem_erase.1 h5
      exact h s (hf.mem_toFinset.1 h6).1 h3 h4
  rw [← h2, Contributes, h1]
  omega

/-- For a contributing solution the eigenvalues are connected by steps `w` and `1 - w`. -/
theorem exists_shift (z : Vac E Φ w c m) (hz : z.Contributes) (hw : 0 < w) (hw' : 2 * w < 1)
    {x : E → ℝ} (hX : z.X = diagonal fun i => (x i : ℂ)) (i j : E) :
    ∃ a b : ℤ, x j - x i = a + b * w ∧ |b| < Fintype.card E := by
  let G : SimpleGraph E := SimpleGraph.fromRel fun i j => z.A i j ≠ 0 ∨ z.B i j ≠ 0
  have hA : ∀ i j, z.A i j ≠ 0 → x i - x j = w := fun i j => by
    have := z.eqA; rw [hX] at this; exact lie_diagonal_iff.1 this i j
  have hB : ∀ i j, z.B i j ≠ 0 → x i - x j = 1 - w := fun i j => by
    have := z.eqB; rw [hX] at this; exact lie_diagonal_iff.1 this i j
  -- one step
  have h1 : ∀ i j, G.Adj i j → ∃ a b : ℤ, x j - x i = a + b * w ∧ |b| ≤ 1 := by
    intro i j h
    rw [SimpleGraph.fromRel_adj] at h
    rcases h.2 with (h | h) | (h | h)
    · exact ⟨0, -1, by have := hA i j h; push_cast; linarith, by simp⟩
    · exact ⟨-1, 1, by have := hB i j h; push_cast; linarith, by simp⟩
    · exact ⟨0, 1, by have := hA j i h; push_cast; linarith, by simp⟩
    · exact ⟨1, -1, by have := hB j i h; push_cast; linarith, by simp⟩
  have h2 : ∀ {i j : E} (p : G.Walk i j), ∃ a b : ℤ, x j - x i = a + b * w ∧ |b| ≤ p.length := by
    intro i j p
    induction p with
    | nil => exact ⟨0, 0, by simp, by simp⟩
    | cons h p ih =>
      obtain ⟨a, b, h3, h4⟩ := ih
      obtain ⟨a', b', h5, h6⟩ := h1 _ _ h
      refine ⟨a + a', b + b', by push_cast; linarith, ?_⟩
      rw [SimpleGraph.Walk.length_cons]
      have := abs_add_le b b'
      push_cast; omega
  -- the graph is connected
  have h3 : G.Reachable i j := by
    by_contra h
    have h4 := z.four_le_numWeights hw hw' hX (S := {l | G.Reachable i l}) (i := i) (j := j)
      (SimpleGraph.Reachable.refl i) h (fun a b hab => ?_) fun a b hab => ?_
    · rw [Contributes] at hz; omega
    · by_cases h5 : a = b
      · rw [h5]
      · have h6 : G.Adj a b := (SimpleGraph.fromRel_adj _ _ _).2 ⟨h5, Or.inl (Or.inl hab)⟩
        exact ⟨fun h => h.trans h6.reachable, fun h => h.trans h6.symm.reachable⟩
    · by_cases h5 : a = b
      · rw [h5]
      · have h6 : G.Adj a b := (SimpleGraph.fromRel_adj _ _ _).2 ⟨h5, Or.inl (Or.inr hab)⟩
        exact ⟨fun h => h.trans h6.reachable, fun h => h.trans h6.symm.reachable⟩
  obtain ⟨p, hp⟩ := h3.exists_isPath
  obtain ⟨a, b, h4, h5⟩ := h2 p
  exact ⟨a, b, h4, h5.trans_lt (by exact_mod_cast hp.length_lt)⟩

end

/-! ### One chain -/

theorem eq_of_irrational {w : ℝ} (hw : Irrational w) {a b a' b' : ℤ}
    (h : (a : ℝ) + b * w = a' + b' * w) : a = a' ∧ b = b' := by
  have hb : b = b' := by
    by_contra hne
    have h1 : ((b - b' : ℤ) : ℝ) ≠ 0 := by exact_mod_cast sub_ne_zero.2 hne
    refine hw ⟨((a' - a : ℤ) : ℚ) / ((b - b' : ℤ) : ℚ), ?_⟩
    push_cast at h1 ⊢
    rw [div_eq_iff h1]; linarith
  subst hb
  exact ⟨by exact_mod_cast add_right_cancel h, rfl⟩

/-- the multiplicities of the values of `f` -/
noncomputable def mult {ι : Type*} [Fintype ι] (f : ι → ℤ × ℤ) : ℤ × ℤ →₀ ℕ :=
  ∑ i, Finsupp.single (f i) 1

theorem mult_apply {ι : Type*} [Fintype ι] (f : ι → ℤ × ℤ) (p : ℤ × ℤ) :
    mult f p = (Finset.univ.filter fun i => f i = p).card := by
  rw [mult, sum_apply, Finset.card_filter]
  exact Finset.sum_congr rfl fun i _ => by rw [Finsupp.single_apply]; exact if_congr eq_comm rfl rfl

theorem mult_sum {ι : Type*} [Fintype ι] (f : ι → ℤ × ℤ) (F : ℤ × ℤ → ℤ) :
    ((mult f).sum fun p a => (a : ℤ) * F p) = ∑ i, F (f i) := by
  rw [mult, ← Finsupp.sum_finsetSum_index]
  · exact Finset.sum_congr rfl fun i _ => by rw [Finsupp.sum_single_index] <;> simp
  · simp
  · intro p a b; push_cast; ring

theorem exists_of_mem_mult {ι : Type*} [Fintype ι] {f : ι → ℤ × ℤ} {p : ℤ × ℤ}
    (h : p ∈ (mult f).support) : ∃ i, f i = p := by
  rw [Finsupp.mem_support_iff, mult_apply, Finset.card_ne_zero] at h
  obtain ⟨i, hi⟩ := h
  exact ⟨i, (Finset.mem_filter.1 hi).2⟩

theorem mult_ne_zero {ι : Type*} [Fintype ι] (f : ι → ℤ × ℤ) (i : ι) : mult f (f i) ≠ 0 := by
  rw [mult_apply, Finset.card_ne_zero]
  exact ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, rfl⟩⟩

theorem line_mult_ne_zero {ι : Type*} [Fintype ι] (f : ι → ℤ × ℤ) (i : ι) :
    line (mult f) ((f i).1 + (f i).2) ≠ 0 := fun h0 => by
  have h1 : ((mult f (f i) : ℕ) : ℤ) = 0 := by
    have h2 := DFunLike.congr_fun h0 (f i).1
    rwa [line_apply, add_sub_cancel_left] at h2
  exact mult_ne_zero f i (by exact_mod_cast h1)

/-- If the sum of the Tits forms is 1, then the points `f i` form an interval on one line, each
once. -/
theorem exists_interval {k : ℕ} (hk : 1 ≤ k) (f : Fin k → ℤ × ℤ)
    (h : ∑ᶠ σ, titsFormA (line (mult f) σ) ≤ 1) :
    ∃ (σ p : ℤ) (e : Fin k ≃ Fin k), ∀ i, f (e i) = (p + i, σ - (p + i)) := by
  classical
  rw [finsum_eq_sum_of_support_subset _ (finite_line _)] at h
  have h0 : ∀ i, 1 ≤ titsFormA (line (mult f) ((f i).1 + (f i).2)) := fun i =>
    titsFormA_pos (line_mult_ne_zero f i)
  have hm : ∀ i, (f i).1 + (f i).2 ∈ (mult f).support.image fun p => p.1 + p.2 := fun i =>
    Finset.mem_image.2 ⟨f i, Finsupp.mem_support_iff.2 (mult_ne_zero f i), rfl⟩
  -- one line
  let i₀ : Fin k := ⟨0, hk⟩
  let σ := (f i₀).1 + (f i₀).2
  have h1 : ∀ i, (f i).1 + (f i).2 = σ := fun i => by
    by_contra hne
    have h2 := Finset.add_le_sum (fun σ _ => titsFormA_nonneg (line (mult f) σ)) (hm i) (hm i₀) hne
    have := h0 i; have := h0 i₀
    linarith
  have h2 : titsFormA (line (mult f) σ) = 1 := by
    have h2 := Finset.single_le_sum (fun σ _ => titsFormA_nonneg (line (mult f) σ)) (hm i₀)
    have := h0 i₀
    exact le_antisymm (h2.trans h) this
  -- one interval
  obtain ⟨p, q, hpq, h3⟩ := (titsFormA_eq_one_iff fun i => by
    rw [line_apply]; exact Int.natCast_nonneg _).1 h2
  have h4 : ∀ j, (Finset.univ.filter fun i => (f i).1 = j).card =
      if p ≤ j ∧ j ≤ q then 1 else 0 := by
    intro j
    have h5 := h3 j
    rw [line_apply, mult_apply] at h5
    have h6 : (Finset.univ.filter fun i => f i = (j, σ - j)) =
        Finset.univ.filter fun i => (f i).1 = j := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.ext_iff]
      have := h1 i
      constructor
      · exact fun h => h.1
      · exact fun h => ⟨h, by omega⟩
    rw [h6] at h5
    split_ifs at h5 ⊢ <;> exact_mod_cast h5
  have hinj : Function.Injective fun i => (f i).1 := fun i i' hii => by
    have h5 := h4 (f i).1
    have h6 : (Finset.univ.filter fun l => (f l).1 = (f i).1).card ≤ 1 := by
      rw [h5]; split_ifs <;> simp
    exact Finset.card_le_one.1 h6 i (by simp) i' (by simpa using hii.symm)
  have himg : Finset.univ.image (fun i => (f i).1) = Finset.Icc p q := by
    ext j
    rw [Finset.mem_image, Finset.mem_Icc]
    have h5 := h4 j
    constructor
    · rintro ⟨i, _, rfl⟩
      by_contra hc
      rw [ite_eq_right hc, Finset.card_eq_zero] at h5
      exact Finset.notMem_empty i (h5 ▸ Finset.mem_filter.2 ⟨Finset.mem_univ i, rfl⟩)
    · intro hj
      rw [ite_eq_left hj] at h5
      obtain ⟨i, hi⟩ := Finset.card_pos.1 (h5 ▸ Nat.one_pos)
      exact ⟨i, Finset.mem_univ i, (Finset.mem_filter.1 hi).2⟩
  have hcard : (q + 1 - p).toNat = k := by
    rw [← Int.card_Icc, ← himg, Finset.card_image_of_injective _ hinj, Finset.card_univ,
      Fintype.card_fin]
  have hmem : ∀ i, p ≤ (f i).1 ∧ (f i).1 ≤ q := fun i => by
    rw [← Finset.mem_Icc, ← himg]; exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
  let g : Fin k → Fin k := fun i => ⟨((f i).1 - p).toNat, by have := hmem i; omega⟩
  have hg : Function.Injective g := fun i i' h => hinj <| by
    have h5 := congrArg Fin.val h
    have := hmem i; have := hmem i'
    simp only [g] at h5 ⊢
    omega
  refine ⟨σ, p, (Equiv.ofBijective g (Finite.injective_iff_bijective.1 hg)).symm, fun i => ?_⟩
  obtain ⟨l, rfl⟩ := (Equiv.ofBijective g (Finite.injective_iff_bijective.1 hg)).surjective i
  rw [Equiv.symm_apply_apply]
  have h5 : (p + ((g l : ℕ) : ℤ)) = (f l).1 := by
    have := hmem l; simp only [g]; omega
  change f l = (p + ((g l : ℕ) : ℤ), σ - (p + ((g l : ℕ) : ℤ)))
  rw [h5, ← h1 l, add_sub_cancel_left]

/-- the eigenvalues `x₀ + i (1 - w)` of one chain -/
def chainX (w x₀ : ℝ) (i : ℕ) : ℝ := x₀ + i * (1 - w)

/-- A contributing solution has the eigenvalues `x₀ + i (1 - w)`, and the exponents of the strings
do not lie in `(0,1)`. -/
theorem exists_chain {k : ℕ} (hk : 1 ≤ k) {Φ : Type} [Fintype Φ] [DecidableEq Φ] {w c : ℝ}
    {m : Φ → ℝ} (hw : 0 < w) (hw' : (2 * k + 1) * w < 1)
    (hirr : Irrational w) (z : Vac (Fin k) Φ w c m)
    (hz : z.Contributes) :
    ∃ (x₀ : ℝ) (z' : Vac (Fin k) Φ w c m), z.Equiv z' ∧
      (z'.X = diagonal fun i : Fin k => (chainX w x₀ i : ℂ)) ∧
      ∀ (i : Fin k) f, inI (w + m f - chainX w x₀ i) = 0 := by
  obtain ⟨x, z₁, hz₁, hX⟩ := z.exists_diagonal
  have hc := hz₁.contributes_iff.2 hz
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h2w : 2 * w < 1 := by nlinarith
  let i₀ : Fin k := ⟨0, hk⟩
  choose a b hab _ using z₁.exists_shift hc hw h2w hX i₀
  let f : Fin k → ℤ × ℤ := fun i => (a i, b i)
  have hd : ∀ i j, x i - x j = (a i - a j : ℤ) + (b i - b j : ℤ) * w := fun i j => by
    have := hab i; have := hab j; push_cast; linarith
  have hb : ∀ i j, |b i - b j| < k := fun i j => by
    obtain ⟨a', b', h1, h2⟩ := z₁.exists_shift hc hw h2w hX j i
    rw [hd] at h1
    rw [(eq_of_irrational hirr h1).2]
    rwa [Fintype.card_fin] at h2
  have h1 := z₁.numWeights_eq hX
  rw [show z₁.numWeights = 2 from hc] at h1
  have h2 : ∑ i, ∑ j, (inI (w + (x i - x j)) - inI (x i - x j)) =
      ∑ᶠ σ, titsFormA (line (mult f) σ) := by
    rw [← pair_count hw (mult f)]
    · have h3 : ∀ p : ℤ × ℤ, ((mult f).sum fun q b => (b : ℤ) *
          (inI (w + ((p.1 - q.1 : ℤ) + (p.2 - q.2 : ℤ) * w)) -
            inI ((p.1 - q.1 : ℤ) + (p.2 - q.2 : ℤ) * w))) = ∑ j,
          (inI (w + ((p.1 - (f j).1 : ℤ) + (p.2 - (f j).2 : ℤ) * w)) -
            inI ((p.1 - (f j).1 : ℤ) + (p.2 - (f j).2 : ℤ) * w)) := fun p => mult_sum f _
      simp only [mul_assoc, ← Finsupp.mul_sum, h3]
      rw [mult_sum f]
      simp only [hd, f]
    · intro p hp q hq
      obtain ⟨i, rfl⟩ := exists_of_mem_mult hp
      obtain ⟨j, rfl⟩ := exists_of_mem_mult hq
      have h3 : |((b i - b j : ℤ) : ℝ)| < k := by exact_mod_cast hb i j
      have h4 : (0 : ℝ) ≤ k * w := by positivity
      change (|((b i - b j : ℤ) : ℝ)| + 1) * w < 1
      nlinarith
  have h3 : ∀ i, 0 ≤ ∑ f, inI (w + m f - x i) := fun i => Finset.sum_nonneg fun f _ => inI_nonneg _
  have h4 : 0 ≤ ∑ i, ∑ f, inI (w + m f - x i) := Finset.sum_nonneg fun i _ => h3 i
  obtain ⟨σ, p, e, he⟩ := exists_interval hk f (by push_cast at h1; omega)
  have h5 : ∑ i, ∑ f, inI (w + m f - x i) = 0 := by
    have h6 : 1 ≤ ∑ᶠ σ, titsFormA (line (mult f) σ) := by
      rw [finsum_eq_sum_of_support_subset _ (finite_line _)]
      exact le_trans (titsFormA_pos (line_mult_ne_zero f i₀)) (Finset.single_le_sum
        (fun σ _ => titsFormA_nonneg (line (mult f) σ)) (Finset.mem_image.2
          ⟨f i₀, Finsupp.mem_support_iff.2 (mult_ne_zero f i₀), rfl⟩))
    push_cast at h1; omega
  obtain ⟨z₂, hz₂, hX₂⟩ := z₁.exists_reindex hX e
  have hx : ∀ i, x (e i) = chainX w (x i₀ + σ * w + p * (1 - w)) i := fun i => by
    have h6 := hab (e i)
    have h7 : a (e i) = p + i := congrArg Prod.fst (he i)
    have h8 : b (e i) = σ - (p + i) := congrArg Prod.snd (he i)
    rw [h7, h8] at h6
    push_cast at h6
    rw [chainX]; linarith
  refine ⟨x i₀ + σ * w + p * (1 - w), z₂, hz₁.trans hz₂, hX₂.trans ?_, fun i f => ?_⟩
  · congr 1; ext i; rw [hx]
  · rw [← hx]
    have h6 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => h3 i).1 h5 (e i) (Finset.mem_univ _)
    exact (Finset.sum_eq_zero_iff_of_nonneg fun f _ => inI_nonneg _).1 h6 f (Finset.mem_univ f)

end Vac
end Counts
