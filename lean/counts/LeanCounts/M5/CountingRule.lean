import LeanCounts.M5.FermionSpectrum
import Mathlib.Data.Finsupp.Interval
import Mathlib.Data.Finsupp.Order
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Instances.Real.Lemmas
/-! # The counting rule

Context: pure mathematics (linear algebra, counts of states). Nothing here concerns cryptography or
security.

Claim 6.3, second part: Lemma 5.3 of `papers/one-bound-state/one-bound-state.tex`, its weight part.

* `Quantum`, with `ε = ω + r` (the energy in `(D⁰)²`) and `τ = (3r + r')/4` (the charge that
  vanishes on the states which are counted), where `r = ζ - 2J₊`, `r' = ζ + 2J₊`.
* `quantumPlus`, `quantumMinus`: the quanta of a level of the fermion matrix with `J₋ = 0` and with
  `J₊ = 0`. `quanta_table` is the table of the paper.
* `Fock B F`: finite combinations of occupation states of the bosons `B` and the fermions `F`.
* `IsModelCharge`: what the paper knows about the quadratic model `D⁰`: `(D⁰)² = K₀ + ∑ ε n`, and
  `D⁰` is symmetric, odd and commutes with `τ`. **This is assumed.**
* `counting_rule`: if `ε ≤ 0` implies `τ < 0`, then on the states with `τ = 0` there is exactly one
  zero vector, the state without quanta, if all `ε ≥ 0`, and none otherwise. There is a gap.
* `apply_eq_zero_of_weak`: the same for arbitrary functions of the occupation numbers which are
  orthogonal to the range of `D⁰`, in particular for the vectors of the Hilbert space in the kernel
  of the adjoint of `D⁰`.
* `rule`: Lemma 5.3. The bosons satisfy `ω ≥ |r|, |r'|` (**assumed**, `IsBosonic`); each level of
  the fermion matrix is good or belongs to `H¹` (`fermion_spectrum`). There is one zero vector if no
  weight of `H¹` lies in `(0,1)`, and none otherwise.

Not in this file: that the quadratic model of `D_u` has this form, the mirror symmetry `Γ_μ` which
gives the quanta with `J₋ = ±1/2`, and that the state without quanta is neutral and even. -/

namespace Counts

/-- A quantum: energy `ω` and the charges `r, r'` of the paper. -/
structure Quantum where
  /-- the energy in the quadratic part of `H` -/
  ω : ℝ
  /-- `ζ - 2J₊` -/
  r : ℝ
  /-- `ζ + 2J₊` -/
  r' : ℝ

namespace Quantum
/-- energy in `(D⁰)²` -/
def ε (q : Quantum) : ℝ := q.ω + q.r
/-- the charge that vanishes on admissible states -/
noncomputable def τ (q : Quantum) : ℝ := (3 * q.r + q.r') / 4
/-- the quantum with charge `ζ` and `J₊ = j` : `r = ζ - 2j`, `r' = ζ + 2j` -/
def mk' (ω ζ j : ℝ) : Quantum := ⟨ω, ζ - 2 * j, ζ + 2 * j⟩
/-- bosonic quanta satisfy `ω ≥ |r|, |r'|` -/
def IsBosonic (q : Quantum) : Prop := 0 < q.ω ∧ |q.r| ≤ q.ω ∧ |q.r'| ≤ q.ω

/-- `τ = ζ - J₊` -/
theorem τ_mk' (ω ζ j : ℝ) : (mk' ω ζ j).τ = ζ - j := by simp only [τ, mk']; ring

theorem IsBosonic.ε_nonneg {q : Quantum} (h : q.IsBosonic) : 0 ≤ q.ε := by
  have := neg_abs_le q.r; have := h.2.1; rw [ε]; linarith

theorem IsBosonic.τ_neg {q : Quantum} (h : q.IsBosonic) (h0 : q.ε ≤ 0) : q.τ < 0 := by
  have h1 := h.1; have h2 := (le_abs_self q.r').trans h.2.2
  rw [ε] at h0; rw [τ]; linarith
end Quantum

/-- The quantum with `J₋ = 0` of a fermion level `l` of charge `ζ`, `J₊ = 1/2`: the level itself if
`l > 0`, its hole if `l < 0`. -/
noncomputable def quantumPlus (ζ l : ℝ) : Quantum :=
  if 0 < l then .mk' l ζ (1 / 2) else .mk' (-l) (-ζ) (-(1 / 2))
/-- The quantum with `J₊ = 0`: `Γ_μ` maps the level `l` to the level `-l`. -/
noncomputable def quantumMinus (ζ l : ℝ) : Quantum :=
  if 0 < l then .mk' l (-ζ) 0 else .mk' (-l) ζ 0

/-- The table in the proof of Lemma 5.3: a dual pair of classes of `H¹` with `0 < ζ < 1/2`, that is,
two levels `l = ζ` and `l = -ζ` of the charges `ζ` and `-ζ`, gives four quanta. -/
theorem quanta_table {ζ : ℝ} (h : 0 < ζ) :
    ((quantumPlus ζ ζ).ε = 2 * ζ - 1 ∧ (quantumPlus ζ ζ).τ = ζ - 1 / 2) ∧
    (quantumPlus (-ζ) (-ζ)).ε = 2 * ζ + 1 ∧
    ((quantumMinus ζ ζ).ε = 0 ∧ (quantumMinus ζ ζ).τ = -ζ) ∧
    ((quantumMinus (-ζ) (-ζ)).ε = 0 ∧ (quantumMinus (-ζ) (-ζ)).τ = -ζ) := by
  have h' : ¬ 0 < -ζ := by linarith
  simp only [quantumPlus, quantumMinus, h, h', ite_true, ite_false, Quantum.τ_mk']
  simp only [Quantum.ε, Quantum.mk']
  refine ⟨⟨?_, ?_⟩, ?_, ⟨?_, ?_⟩, ?_, ?_⟩ <;> first | trivial | ring

/-- The levels which do not come from `H¹`. -/
theorem quantumPlus_good {ζ l : ℝ} (h : GoodMode ζ l) :
    0 ≤ (quantumPlus ζ l).ε ∧ ((quantumPlus ζ l).ε ≤ 0 → (quantumPlus ζ l).τ < 0) := by
  obtain ⟨h1, h2, h3⟩ := h
  rw [quantumPlus]
  split_ifs with hl
  · have h4 := (le_max_right ζ (1 - ζ)).trans (h2 hl)
    rw [abs_of_pos hl] at h1
    rw [Quantum.τ_mk', Quantum.ε, Quantum.mk']
    exact ⟨by linarith, fun h => by linarith⟩
  · have hl' : l < 0 := lt_of_le_of_ne (not_lt.1 hl) fun h => by rw [h, abs_zero] at h1; linarith
    have h4 := (le_max_right (-ζ) (1 + ζ)).trans (le_neg.1 (h3 hl'))
    rw [Quantum.τ_mk', Quantum.ε, Quantum.mk']
    exact ⟨by linarith, fun h => by linarith⟩

theorem quantumMinus_good {ζ l : ℝ} (h : GoodMode ζ l) :
    0 ≤ (quantumMinus ζ l).ε ∧ ((quantumMinus ζ l).ε ≤ 0 → (quantumMinus ζ l).τ < 0) := by
  obtain ⟨h1, h2, h3⟩ := h
  rw [quantumMinus]
  split_ifs with hl
  · have h4 := (le_max_left ζ (1 - ζ)).trans (h2 hl)
    rw [Quantum.τ_mk', Quantum.ε, Quantum.mk']
    exact ⟨by linarith, fun h => by linarith⟩
  · have hl' : l < 0 := lt_of_le_of_ne (not_lt.1 hl) fun h => by rw [h, abs_zero] at h1; linarith
    have h4 := (le_max_left (-ζ) (1 + ζ)).trans (le_neg.1 (h3 hl'))
    rw [Quantum.τ_mk', Quantum.ε, Quantum.mk']
    exact ⟨by linarith, fun h => by linarith⟩

/-- the algebraic Fock space: occupation numbers of bosons, sets of filled fermions -/
abbrev Fock (B F : Type*) := ((B →₀ ℕ) × Finset F) →₀ ℂ

section FockSpace
variable {B F : Type*} [Fintype B]

/-- `∑ x_j n_j` on an occupation state -/
def total (x : B ⊕ F → ℝ) (n : (B →₀ ℕ) × Finset F) : ℝ :=
  ∑ b, x (.inl b) * n.1 b + ∑ f ∈ n.2, x (.inr f)

@[simp] theorem total_vacuum (x : B ⊕ F → ℝ) : total x (0, ∅) = 0 := by simp [total]

/-- the states of charge zero -/
def neutral (t : B ⊕ F → ℝ) : Submodule ℂ (Fock B F) :=
  Finsupp.supported ℂ ℂ {n | total t n = 0}

/-- The inputs of the paper on the operator `D⁰`: its square is `K₀ + ∑ ε n`, it is symmetric, odd
and commutes with the charge `∑ t n`. -/
structure IsModelCharge (e t : B ⊕ F → ℝ) (K₀ : ℝ) (D : Fock B F →ₗ[ℂ] Fock B F) : Prop where
  sq : ∀ n, D (D (Finsupp.single n 1)) = ((K₀ + total e n : ℝ) : ℂ) • Finsupp.single n 1
  symm : ∀ x y, (D x).sum (fun n a => star a * y n) = x.sum (fun n a => star a * D y n)
  odd : ∀ n m, D (Finsupp.single n 1) m ≠ 0 → (n.2.card + m.2.card) % 2 = 1
  neutral : ∀ n m, D (Finsupp.single n 1) m ≠ 0 → total t m = total t n

variable {e t : B ⊕ F → ℝ} {K₀ : ℝ} {D : Fock B F →ₗ[ℂ] Fock B F}

/-- `(D⁰)²` is multiplication with `K₀ + ∑ ε n`. -/
theorem IsModelCharge.sq_apply (hD : IsModelCharge e t K₀ D) (x : Fock B F)
    (n : (B →₀ ℕ) × Finset F) : D (D x) n = ((K₀ + total e n : ℝ) : ℂ) * x n := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, add_apply, hx, hy, add_apply, mul_add]
  | single m a =>
    have : Finsupp.single m a = a • Finsupp.single m (1 : ℂ) := by simp
    rw [this, map_smul, map_smul, hD.sq]
    by_cases h : m = n
    · subst h; simp; ring
    · simp [h]

/-- `⟨Dn, Dn⟩ = K₀ + ∑ ε n` -/
theorem IsModelCharge.sum_normSq (hD : IsModelCharge e t K₀ D) (n : (B →₀ ℕ) × Finset F) :
    (D (Finsupp.single n 1)).sum (fun _ a => ‖a‖ ^ 2) = K₀ + total e n := by
  have h := hD.symm (D (Finsupp.single n 1)) (Finsupp.single n 1)
  rw [hD.sq, Finsupp.smul_single, smul_eq_mul, mul_one, Finsupp.sum_single_index (by simp)] at h
  have h2 : (D (Finsupp.single n 1)).sum (fun m a => star a * D (Finsupp.single n 1) m) =
      (((D (Finsupp.single n 1)).sum fun _ a => ‖a‖ ^ 2 : ℝ) : ℂ) := by
    rw [Finsupp.sum, Finsupp.sum, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
  rw [h2] at h
  simpa using (Complex.ofReal_injective (by simpa using h)).symm

theorem IsModelCharge.nonneg (hD : IsModelCharge e t K₀ D) (n : (B →₀ ℕ) × Finset F) :
    0 ≤ K₀ + total e n := by
  rw [← hD.sum_normSq n]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem IsModelCharge.apply_eq_zero (hD : IsModelCharge e t K₀ D) {n : (B →₀ ℕ) × Finset F}
    (h : K₀ + total e n = 0) : D (Finsupp.single n 1) = 0 := by
  have h1 := hD.sum_normSq n
  rw [h, Finsupp.sum, Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _] at h1
  ext m
  by_contra hm
  have := h1 m (Finsupp.mem_support_iff.2 hm)
  exact hm (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this))

/-- A state all of whose quanta have negative charge is not neutral, unless there are none. -/
theorem eq_vacuum {n : (B →₀ ℕ) × Finset F} (h1 : ∀ b, n.1 b ≠ 0 → t (.inl b) < 0)
    (h2 : ∀ f ∈ n.2, t (.inr f) < 0) (h : total t n = 0) : n = (0, ∅) := by
  have h3 : ∀ b ∈ Finset.univ, t (.inl b) * n.1 b ≤ 0 := fun b _ => by
    by_cases hb : n.1 b = 0
    · simp [hb]
    · exact mul_nonpos_of_nonpos_of_nonneg (h1 b hb).le (by positivity)
  have h4 : ∀ f ∈ n.2, t (.inr f) ≤ 0 := fun f hf => (h2 f hf).le
  have h5 := Finset.sum_nonpos h3
  have h6 := Finset.sum_nonpos h4
  rw [total] at h
  have h7 := (Finset.sum_eq_zero_iff_of_nonpos h3).1 (by linarith)
  have h8 := (Finset.sum_eq_zero_iff_of_nonpos h4).1 (by linarith)
  refine Prod.ext (Finsupp.ext fun b => ?_) (Finset.eq_empty_of_forall_notMem fun f hf => ?_)
  · by_contra hb
    have := h7 b (Finset.mem_univ b)
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h (h1 b hb).ne
    · exact hb (by exact_mod_cast h)
  · exact absurd (h8 f hf) (h2 f hf).ne

/-- The energy of a boson in `(D⁰)²` is not negative. -/
theorem IsModelCharge.boson_nonneg (hD : IsModelCharge e t K₀ D) (b : B) : 0 ≤ e (.inl b) := by
  classical
  by_contra! h
  obtain ⟨N, hN⟩ := exists_nat_gt (K₀ / -e (.inl b))
  have h1 := hD.nonneg (Finsupp.single b N, ∅)
  have h2 : total e (Finsupp.single b N, ∅) = e (.inl b) * N := by
    simp [total, Finsupp.single_apply]
  rw [div_lt_iff₀ (by linarith)] at hN
  rw [h2] at h1
  linarith

/-- Which neutral states have the energy zero, if all `ε ≥ 0`. -/
theorem eq_vacuum_of_nonneg (ht : ∀ j, e j ≤ 0 → t j < 0) (he : ∀ j, 0 ≤ e j)
    {n : (B →₀ ℕ) × Finset F} (h0 : total t n = 0) (h : total e n = 0) : n = (0, ∅) := by
  have h3 : ∀ b ∈ Finset.univ, 0 ≤ e (.inl b) * n.1 b := fun b _ =>
    mul_nonneg (he _) (by positivity)
  have h4 : ∀ f ∈ n.2, 0 ≤ e (.inr f) := fun f _ => he _
  have h5 := Finset.sum_nonneg h3
  have h6 := Finset.sum_nonneg h4
  rw [total] at h
  have h7 := (Finset.sum_eq_zero_iff_of_nonneg h3).1 (by linarith)
  have h8 := (Finset.sum_eq_zero_iff_of_nonneg h4).1 (by linarith)
  refine eq_vacuum (fun b hb => ht _ ?_) (fun f hf => ht _ (h8 f hf).le) h0
  exact ((mul_eq_zero.1 (h7 b (Finset.mem_univ b))).resolve_right (by exact_mod_cast hb)).le

/-- If some `ε < 0`, no neutral state has the energy zero. -/
theorem IsModelCharge.ne_zero_of_neg (hD : IsModelCharge e t K₀ D)
    (ht : ∀ j, e j ≤ 0 → t j < 0) (he : ∃ j, e j < 0) {n : (B →₀ ℕ) × Finset F}
    (h0 : total t n = 0) : K₀ + total e n ≠ 0 := by
  classical
  intro h
  have hf : ∀ f, e (.inr f) < 0 → f ∈ n.2 := fun f hf => by
    by_contra hc
    have h1 := hD.nonneg (n.1, insert f n.2)
    have h2 : total e (n.1, insert f n.2) = total e n + e (.inr f) := by
      simp only [total, Finset.sum_insert hc]; ring
    linarith
  have h1 : n = (0, ∅) := by
    refine eq_vacuum (fun b hb => ht _ ?_) (fun f hf => ht _ ?_) h0
    · by_contra! hc
      have h1 := hD.nonneg (n.1 - Finsupp.single b 1, n.2)
      have h2 : total e n = total e (n.1 - Finsupp.single b 1, n.2) + e (.inl b) := by
        have h3 : n.1 = (n.1 - Finsupp.single b 1) + Finsupp.single b 1 := by
          rw [tsub_add_cancel_of_le]
          exact Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hb)
        have h4 : ∑ x, e (.inl x) * (n.1 x : ℝ) =
            ∑ x, e (.inl x) * ((n.1 - Finsupp.single b 1 : B →₀ ℕ) x : ℝ) + e (.inl b) := by
          conv_lhs => rw [h3]
          simp [mul_add, Finset.sum_add_distrib, Finsupp.single_apply]
        rw [total, total, h4]; ring
      linarith
    · by_contra! hc
      have h1 := hD.nonneg (n.1, n.2.erase f)
      have h2 : total e n = total e (n.1, n.2.erase f) + e (.inr f) := by
        simp only [total]; rw [← Finset.sum_erase_add _ _ hf]; ring
      linarith
  obtain ⟨j, hj⟩ := he
  rcases j with b | f
  · exact absurd (hD.boson_nonneg b) (not_le.2 hj)
  · have := hf f hj
    rw [h1] at this; simp at this

/-- `K₀ = 0`, if all `ε ≥ 0`: else `D⁰|0⟩` would be an odd multiple of `|0⟩`. -/
theorem IsModelCharge.zero_point (hD : IsModelCharge e t K₀ D) (ht : ∀ j, e j ≤ 0 → t j < 0)
    (he : ∀ j, 0 ≤ e j) : K₀ = 0 := by
  by_contra hK
  have h1 : D (Finsupp.single (0, ∅) 1) = 0 := by
    ext m
    by_contra hm
    rw [zero_apply] at hm
    have h2 := hD.sq_apply (D (Finsupp.single (0, ∅) 1)) m
    rw [hD.sq, map_smul, total_vacuum, add_zero, smul_apply, smul_eq_mul] at h2
    have h3 := mul_right_cancel₀ hm h2
    have h4 : K₀ = K₀ + total e m := by exact_mod_cast h3
    have h5 := eq_vacuum_of_nonneg ht he (n := m) (by simpa using hD.neutral _ _ hm) (by linarith)
    have := hD.odd _ _ hm
    rw [h5] at this; simp at this
  have h2 := hD.sq (0, ∅)
  rw [h1, map_zero, total_vacuum, add_zero] at h2
  have := congrArg (fun x : Fock B F => x (0, ∅)) h2
  simp at this
  exact hK (by exact_mod_cast this.symm)

/-- The energies on the neutral states have a gap above zero. -/
theorem IsModelCharge.gap [Fintype F] (hD : IsModelCharge e t K₀ D) (ht : ∀ j, e j ≤ 0 → t j < 0) :
    ∃ g > 0, ∀ n, total t n = 0 → K₀ + total e n ≠ 0 → g ≤ K₀ + total e n := by
  classical
  -- a combination of `ε` and `τ` that is positive on all bosons
  obtain ⟨A, hA, hA0⟩ : ∃ A : ℝ, (∀ b, t (.inl b) < A * e (.inl b)) ∧ 0 ≤ A := by
    have h1 : ∀ᶠ A : ℝ in Filter.atTop, ∀ b, t (.inl b) < A * e (.inl b) := by
      refine Filter.eventually_all.2 fun b => ?_
      rcases (hD.boson_nonneg b).eq_or_lt with h | h
      · exact .of_forall fun A => by rw [← h, mul_zero]; exact ht _ h.ge
      · filter_upwards [Filter.eventually_gt_atTop (t (.inl b) / e (.inl b))] with A hA
        exact (div_lt_iff₀ h).1 hA
    exact (h1.and (Filter.eventually_ge_atTop 0)).exists
  set Q : ℝ := A * (1 - K₀ + ∑ f, |e (.inr f)|) + ∑ f, |t (.inr f)| with hQ
  let m : B →₀ ℕ := Finsupp.equivFunOnFinite.symm fun b => ⌊Q / (A * e (.inl b) - t (.inl b))⌋₊
  have hfin : {n : (B →₀ ℕ) × Finset F | total t n = 0 ∧ K₀ + total e n ≤ 1}.Finite := by
    refine ((Set.finite_Iic m).prod Set.finite_univ).subset fun n hn => ⟨fun b => ?_, trivial⟩
    obtain ⟨h0, h1⟩ := hn
    have h2 : ∑ b, (A * e (.inl b) - t (.inl b)) * n.1 b ≤ Q := by
      have h3 : ∑ b, (A * e (.inl b) - t (.inl b)) * n.1 b =
          A * (∑ b, e (.inl b) * n.1 b) - ∑ b, t (.inl b) * n.1 b := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun b _ => by ring
      have h4 : -∑ f ∈ n.2, e (.inr f) ≤ ∑ f, |e (.inr f)| := by
        rw [← Finset.sum_neg_distrib]
        exact (Finset.sum_le_sum fun f _ => neg_le_abs _).trans
          (Finset.sum_le_univ_sum_of_nonneg fun f => abs_nonneg _)
      have h5 : ∑ f ∈ n.2, t (.inr f) ≤ ∑ f, |t (.inr f)| :=
        (Finset.sum_le_sum fun f _ => le_abs_self _).trans
          (Finset.sum_le_univ_sum_of_nonneg fun f => abs_nonneg _)
      rw [total] at h0 h1
      have h6 := mul_le_mul_of_nonneg_left (show ∑ b, e (.inl b) * n.1 b ≤
        1 - K₀ + ∑ f, |e (.inr f)| by linarith) hA0
      rw [h3, hQ]; linarith
    have h3 : (A * e (.inl b) - t (.inl b)) * n.1 b ≤ Q :=
      (Finset.single_le_sum (f := fun b => (A * e (.inl b) - t (.inl b)) * (n.1 b : ℝ))
        (fun b _ => mul_nonneg (sub_nonneg.2 (hA b).le) (by positivity))
        (Finset.mem_univ b)).trans h2
    change n.1 b ≤ ⌊Q / (A * e (.inl b) - t (.inl b))⌋₊
    refine Nat.le_floor ?_
    rw [le_div_iff₀ (sub_pos.2 (hA b)), mul_comm]; exact h3
  have h1 : ∀ᶠ g : ℝ in nhdsWithin 0 (Set.Ioi 0),
      ∀ n ∈ {n | total t n = 0 ∧ K₀ + total e n ≤ 1}, K₀ + total e n ≠ 0 → g ≤ K₀ + total e n := by
    refine (Filter.eventually_all_finite hfin).2 fun n _ => ?_
    by_cases h : K₀ + total e n = 0
    · exact .of_forall fun g h' => absurd h h'
    · have h2 : 0 < K₀ + total e n := lt_of_le_of_ne (hD.nonneg n) (Ne.symm h)
      filter_upwards [Ioo_mem_nhdsGT h2] with g hg _ using hg.2.le
  obtain ⟨g, hg, hg0, hg1⟩ := (h1.and (Ioo_mem_nhdsGT (zero_lt_one (α := ℝ)))).exists
  refine ⟨g, hg0, fun n hn hn' => ?_⟩
  by_cases h : K₀ + total e n ≤ 1
  · exact hg n ⟨hn, h⟩ hn'
  · linarith

/-- The counting rule in the form in which it is used: if every quantum with `ε ≤ 0` has `τ < 0`,
then on the states of charge zero `D⁰` has exactly one zero vector, the state without quanta, if all
`ε ≥ 0`, and none otherwise; and there is a gap. -/
theorem counting_rule [Fintype F] (hD : IsModelCharge e t K₀ D) (ht : ∀ j, e j ≤ 0 → t j < 0) :
    ((∀ j, 0 ≤ e j) →
      K₀ = 0 ∧ LinearMap.ker D ⊓ neutral t = Submodule.span ℂ {Finsupp.single (0, ∅) 1}) ∧
    ((∃ j, e j < 0) → LinearMap.ker D ⊓ neutral t = ⊥) ∧
    ∃ g > 0, ∀ n, total t n = 0 → K₀ + total e n ≠ 0 → g ≤ K₀ + total e n := by
  have key : ∀ x ∈ LinearMap.ker D ⊓ neutral t, ∀ n, x n ≠ 0 →
      total t n = 0 ∧ K₀ + total e n = 0 := fun x hx n hn => by
    refine ⟨(Finsupp.mem_supported _ _).1 hx.2 (Finsupp.mem_support_iff.2 hn), ?_⟩
    have := hD.sq_apply x n
    rw [LinearMap.mem_ker.1 hx.1, map_zero, zero_apply] at this
    exact_mod_cast (mul_eq_zero.1 this.symm).resolve_right hn
  refine ⟨fun he => ?_, fun he => ?_, hD.gap ht⟩
  · have hK := hD.zero_point ht he
    refine ⟨hK, le_antisymm (fun x hx => ?_) ?_⟩
    · have h1 : x = Finsupp.single (0, ∅) (x (0, ∅)) := by
        ext n
        by_cases h : n = (0, ∅)
        · subst h; simp
        · rw [Finsupp.single_eq_of_ne h]
          by_contra hn
          obtain ⟨h1, h2⟩ := key x hx n hn
          exact h (eq_vacuum_of_nonneg ht he h1 (by rwa [hK, zero_add] at h2))
      rw [Submodule.mem_span_singleton]
      exact ⟨x (0, ∅), by rw [Finsupp.smul_single, smul_eq_mul, mul_one, ← h1]⟩
    · rw [Submodule.span_singleton_le_iff_mem]
      refine ⟨LinearMap.mem_ker.2 (hD.apply_eq_zero (by simp [hK])), ?_⟩
      exact Finsupp.single_mem_supported _ _ (by simp)
  · rw [Submodule.eq_bot_iff]
    intro x hx
    ext n
    by_contra hn
    obtain ⟨h1, h2⟩ := key x hx n hn
    exact hD.ne_zero_of_neg ht he h1 h2

/-- The Hilbert space has no more zero vectors: a function `x` of the occupation numbers, square
summable or not, which is orthogonal to the range of `D⁰` vanishes on all states of an energy which
is not zero. -/
theorem IsModelCharge.apply_eq_zero_of_weak (hD : IsModelCharge e t K₀ D)
    {x : (B →₀ ℕ) × Finset F → ℂ} (hx : ∀ y, (D y).sum (fun n a => star a * x n) = 0)
    {n : (B →₀ ℕ) × Finset F} (hn : K₀ + total e n ≠ 0) : x n = 0 := by
  have h := hx (D (Finsupp.single n 1))
  rw [hD.sq, Finsupp.smul_single, smul_eq_mul, mul_one, Finsupp.sum_single_index (by simp)] at h
  refine (mul_eq_zero.1 h).resolve_left ?_
  exact star_ne_zero.2 (by exact_mod_cast hn)

end FockSpace

/-- Lemma 5.3 of `one-bound-state.tex`: `b` = data of the bosonic quanta, `z` = pairs `(ζ, λ)` of
the fermion levels with `J₊ = 1/2`; each level is either good or belongs to a class of `H¹` (`λ =
ζ`), whose weight is `1/2 + ζ`. The generic parameters of the paper give `ζ ≠ 0`, `|ζ| ≠ 1/2`; the
classes come in dual pairs. The first part of the conclusion says that the space of the zero vectors
is finite-dimensional; so the value 0 of the dimension means that there is no zero vector. -/
theorem rule {B F : Type*} [Fintype B] [Fintype F]
    (b : B → Quantum) (hb : ∀ i, (b i).IsBosonic)
    (z : F → ℝ × ℝ) (coh : F → Prop)
    (hgood : ∀ i, ¬ coh i → GoodMode (z i).1 (z i).2)
    (hcoh : ∀ i, coh i → (z i).2 = (z i).1 ∧ (z i).1 ≠ 0 ∧ |(z i).1| ≠ 1 / 2)
    (hdual : ∀ i, coh i → ∃ j, coh j ∧ (z j).1 = -(z i).1)
    {K₀ : ℝ} {D : Fock B (F ⊕ F) →ₗ[ℂ] Fock B (F ⊕ F)}
    (hD : IsModelCharge
      (Sum.elim (fun i => (b i).ε) (Sum.elim (fun i => (quantumPlus (z i).1 (z i).2).ε)
        (fun i => (quantumMinus (z i).1 (z i).2).ε)))
      (Sum.elim (fun i => (b i).τ) (Sum.elim (fun i => (quantumPlus (z i).1 (z i).2).τ)
        (fun i => (quantumMinus (z i).1 (z i).2).τ))) K₀ D) :
    Module.Finite ℂ ↥(LinearMap.ker D ⊓ neutral
      (Sum.elim (fun i => (b i).τ) (Sum.elim (fun i => (quantumPlus (z i).1 (z i).2).τ)
        (fun i => (quantumMinus (z i).1 (z i).2).τ)))) ∧
    Module.finrank ℂ ↥(LinearMap.ker D ⊓ neutral
      (Sum.elim (fun i => (b i).τ) (Sum.elim (fun i => (quantumPlus (z i).1 (z i).2).τ)
        (fun i => (quantumMinus (z i).1 (z i).2).τ)))) =
      open Classical in if ∃ i, coh i ∧ 1 / 2 + (z i).1 ∈ Set.Ioo (0:ℝ) 1 then 0 else 1 := by
  -- the levels of `H¹` outside of `(0,1)` are good
  have hg : ∀ i, 1 / 2 + (z i).1 ∉ Set.Ioo (0:ℝ) 1 → GoodMode (z i).1 (z i).2 := fun i h => by
    by_cases hc : coh i
    · obtain ⟨h1, -, h3⟩ := hcoh i hc
      have h4 : 1 / 2 < |(z i).1| := by
        refine lt_of_le_of_ne ?_ (Ne.symm h3)
        by_contra! h5
        rw [abs_lt] at h5
        exact h ⟨by linarith, by linarith⟩
      rw [h1]
      refine ⟨h4, fun h => ?_, fun h => ?_⟩
      · rw [abs_of_pos h] at h4; exact max_le le_rfl (by linarith)
      · rw [abs_of_neg h] at h4; rw [le_neg]; exact max_le le_rfl (by linarith)
    · exact hgood i hc
  have ht : ∀ j, (Sum.elim (fun i => (b i).ε) (Sum.elim (fun i => (quantumPlus (z i).1 (z i).2).ε)
        (fun i => (quantumMinus (z i).1 (z i).2).ε))) j ≤ 0 →
      (Sum.elim (fun i => (b i).τ) (Sum.elim (fun i => (quantumPlus (z i).1 (z i).2).τ)
        (fun i => (quantumMinus (z i).1 (z i).2).τ))) j < 0 := by
    have hi : ∀ i, ((quantumPlus (z i).1 (z i).2).ε ≤ 0 → (quantumPlus (z i).1 (z i).2).τ < 0) ∧
        ((quantumMinus (z i).1 (z i).2).ε ≤ 0 → (quantumMinus (z i).1 (z i).2).τ < 0) := fun i => by
      by_cases h : 1 / 2 + (z i).1 ∈ Set.Ioo (0:ℝ) 1 ∧ coh i
      · obtain ⟨h1, h2, -⟩ := hcoh i h.2
        have h3 := h.1.2
        rw [h1]
        rcases lt_or_gt_of_ne h2 with h4 | h4
        · obtain ⟨-, h5, -, -, h6⟩ := quanta_table (neg_pos.2 h4)
          rw [neg_neg] at h5 h6
          exact ⟨fun h => by linarith, fun _ => by linarith⟩
        · obtain ⟨⟨-, h5⟩, -, ⟨-, h6⟩, -⟩ := quanta_table h4
          exact ⟨fun _ => by linarith, fun _ => by linarith⟩
      · have h1 : GoodMode (z i).1 (z i).2 := by
          rw [not_and_or] at h
          exact h.elim (hg i) (hgood i)
        exact ⟨(quantumPlus_good h1).2, (quantumMinus_good h1).2⟩
    rintro (i | i | i) h
    · exact (hb i).τ_neg h
    · exact (hi i).1 h
    · exact (hi i).2 h
  obtain ⟨h1, h2, -⟩ := counting_rule hD ht
  split_ifs with h
  · obtain ⟨i, hi, hi1⟩ := h
    have key : ∀ i, coh i → 0 < (z i).1 → 1 / 2 + (z i).1 < 1 → ∃ j, (Sum.elim (fun i => (b i).ε)
        (Sum.elim (fun i => (quantumPlus (z i).1 (z i).2).ε)
          (fun i => (quantumMinus (z i).1 (z i).2).ε))) j < 0 := fun i hi h3 h4 => by
      refine ⟨.inr (.inl i), ?_⟩
      obtain ⟨⟨h5, -⟩, -⟩ := quanta_table h3
      rw [Sum.elim_inr, Sum.elim_inl, (hcoh i hi).1, h5]; linarith
    have h5 := h2 <| by
      rcases lt_or_gt_of_ne (hcoh i hi).2.1 with h4 | h4
      · obtain ⟨j, hj, hj1⟩ := hdual i hi
        exact key j hj (by linarith) (by have := hi1.1; linarith)
      · exact key i hi h4 hi1.2
    rw [h5]
    exact ⟨inferInstance, finrank_bot ..⟩
  · suffices h3 : _ from by
      rw [(h1 h3).2]
      exact ⟨inferInstance, finrank_span_singleton (by simp)⟩
    push Not at h
    have hi : ∀ i, GoodMode (z i).1 (z i).2 := fun i => by
      by_cases hc : coh i
      · exact hg i (h i hc)
      · exact hgood i hc
    rintro (i | i | i)
    · exact (hb i).ε_nonneg
    · exact (quantumPlus_good (hi i)).1
    · exact (quantumMinus_good (hi i)).1

end Counts
