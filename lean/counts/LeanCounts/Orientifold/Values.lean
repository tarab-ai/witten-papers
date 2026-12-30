import LeanCounts.Orientifold.HalfClass
/-! # The number `ϰ` of the solutions

Context: pure mathematics (matrices, linear algebra). Nothing here concerns cryptography or
security.

Source: `papers/orientifold/orientifold.tex`, Section 4: `ϰ = 0` for the solutions of the
cases (1), (2), (3).

* `dbl_kappa2`: formula (4.3) for a solution on `V ⊕ V*`.
* `isHalf_sym`, `kappa2_sym`: the solution without strings for `Sp(k)`.
* `Dominant`, `kappa2_string`: a string of mass `ν a ≠ 0`, if `ν a` is larger than the other masses.
* `kappa2_half`: a string of mass 0. -/

open Matrix Counts.Vac

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 100] LieAlgebra.ofAssociativeAlgebra

namespace Counts
namespace Orientifold

variable {E F Φ : Type} [Fintype E] [DecidableEq E] [Fintype F] [DecidableEq F] [Fintype Φ]
  [DecidableEq Φ]

/-- the four terms of formula (4.3) for the exponents `2x` -/
noncomputable def diagWeight (w t : ℝ) : ℤ :=
  inI (w + t) + inI (1 - w + t) + (inI t + inI (1 + t))

theorem diagWeight_neg (w t : ℝ) : diagWeight w (-t) = diagWeight w t := by
  rw [diagWeight, diagWeight, ← inI_one_sub (w + -t), ← inI_one_sub (1 - w + -t),
    ← inI_one_sub (-t), ← inI_one_sub (1 + -t)]
  ring_nf

section
variable {K : Kind} {η : Matrix Φ Φ ℂ} {w : ℝ} {ν : Φ → ℝ} {y : F → ℝ} {b α : Matrix F F ℂ}
    {ι : Matrix F Φ ℂ}

theorem dbl_X (h : IsHalf K η w ν y b α ι) :
    (dbl h).X = diagonal fun i => ((Sum.elim y (fun i => -y i) i : ℝ) : ℂ) := by
  change fromBlocks _ _ _ _ = _
  rw [show (-diagonal fun i => (y i : ℂ)) = diagonal fun i => -(y i : ℂ) from (diagonal_neg _),
    fromBlocks_diagonal]
  congr 1; ext i; rcases i with i | i <;> simp

theorem dbl_kappa2 (h : IsHalf K η w ν y b α ι) : (dbl h).kappa2 K + 2 =
    (∑ i, ∑ j, pairWeight w (y i - y j)) + (∑ i, ∑ j, pairWeight w (y i + y j)) +
      K.sign * (∑ i, diagWeight w (y i + y i)) +
      ∑ i, ∑ f, (inI (1 / 2 + ν f + y i) + inI (1 / 2 + ν f - y i)) := by
  have h1 := two_mul_kappa2_add K w ν (Sum.elim y fun i => -y i)
  rw [← (dbl h).kappa2_eq (dbl_X h)] at h1
  have e1 : ∀ i j, pairWeight w (-y i - y j) = pairWeight w (y i + y j) := fun i j => by
    rw [← pairWeight_neg]; congr 1; ring
  have e2 : ∀ i j, pairWeight w (-y i + y j) = pairWeight w (y i - y j) := fun i j => by
    rw [← pairWeight_neg]; congr 1; ring
  have e3 : ∀ i, diagWeight w (-y i - y i) = diagWeight w (y i + y i) := fun i => by
    rw [← diagWeight_neg]; congr 1; ring
  change _ = _ + K.sign * (∑ i, diagWeight w _) + _ at h1
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, e1, e2, e3,
    ← sub_eq_add_neg, Finset.sum_add_distrib] at h1 ⊢
  linarith

end

/-- the pairs of eigenvalues of one chain -/
theorem sum_pairWeight_chain {n : ℕ} (hn : 1 ≤ n) {w : ℝ} (hw : 0 < w) (hw' : n * w < 1) (x₀ : ℝ) :
    ∑ i : Fin n, ∑ j : Fin n, pairWeight w (chainX w x₀ i - chainX w x₀ j) = 2 := by
  have h1 := sum_pairs_chain hn hw hw' x₀
  have h2 : ∀ d : ℝ, pairWeight w d = (inI (w + d) - inI d) + (inI (w + -d) - inI (-d)) :=
    fun d => by
      rw [pairWeight, ← inI_one_sub (1 - w + d), ← inI_one_sub (1 + d),
        show 1 - (1 - w + d) = w + -d by ring, show 1 - (1 + d) = -d by ring]
      ring
  simp only [h2, neg_sub, Finset.sum_add_distrib]
  have h3 : ∑ i : Fin n, ∑ j : Fin n, (inI (w + (chainX w x₀ j - chainX w x₀ i)) -
      inI (chainX w x₀ j - chainX w x₀ i)) = 1 := by rw [Finset.sum_comm]; exact h1
  rw [h1, h3]; rfl

/-- the numbers on the line of the chain that begins at `1/2` -/
theorem pairWeight_line {w : ℝ} (hw : 0 < w) (hw' : 4 * w < 1) (m : ℤ) :
    pairWeight w (1 + m * (1 - w)) = 0 := by
  rcases lt_trichotomy m (-1) with h | h | h
  · rcases lt_trichotomy m (-2) with h' | h' | h'
    · have h1 : (m : ℝ) + 3 ≤ 0 := by exact_mod_cast (by omega : m + 3 ≤ 0)
      have h2 : ((m : ℝ) + 3) * (1 - w) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h1 (by linarith)
      rw [pairWeight, inI_eq_zero (Or.inl (by linarith)), inI_eq_zero (Or.inl (by linarith)),
        inI_eq_zero (Or.inl (by linarith)), inI_eq_zero (Or.inl (by linarith))]; rfl
    · subst h'
      push_cast
      rw [pairWeight, inI_eq_zero (Or.inl (by linarith)), inI_eq_one (by linarith) (by linarith),
        inI_eq_zero (Or.inl (by linarith)), inI_eq_one (by linarith) (by linarith)]; rfl
    · omega
  · subst h
    push_cast
    rw [pairWeight, inI_eq_one (by linarith) (by linarith), inI_eq_zero (Or.inr (by linarith)),
      inI_eq_one (by linarith) (by linarith), inI_eq_zero (Or.inr (by linarith))]; rfl
  · have h1 : (0 : ℝ) ≤ m := by exact_mod_cast (by omega : 0 ≤ m)
    have h2 : (m : ℝ) * (1 - w) ≥ 0 := mul_nonneg h1 (by linarith)
    rw [pairWeight, inI_eq_zero (Or.inr (by linarith)), inI_eq_zero (Or.inr (by linarith)),
      inI_eq_zero (Or.inr (by linarith)), inI_eq_zero (Or.inr (by linarith))]; rfl

theorem diagWeight_line {w : ℝ} (hw : 0 < w) (hw' : 4 * w < 1) (m : ℤ) :
    diagWeight w (m * (1 - w)) =
      2 * (if m = 0 then 1 else 0) + (if m = 1 then 1 else 0) + if m = -1 then 1 else 0 := by
  rcases lt_trichotomy m 0 with h | h | h
  · rcases lt_or_ge m (-1) with h' | h'
    · have h1 : (m : ℝ) + 2 ≤ 0 := by exact_mod_cast (by omega : m + 2 ≤ 0)
      have h2 : ((m : ℝ) + 2) * (1 - w) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h1 (by linarith)
      rw [diagWeight, inI_eq_zero (Or.inl (by linarith)), inI_eq_zero (Or.inl (by linarith)),
        inI_eq_zero (Or.inl (by linarith)), inI_eq_zero (Or.inl (by linarith)),
        ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]; rfl
    · obtain rfl : m = -1 := by omega
      push_cast
      rw [diagWeight, inI_eq_zero (Or.inl (by linarith)), inI_eq_zero (Or.inl (by linarith)),
        inI_eq_zero (Or.inl (by linarith)), inI_eq_one (by linarith) (by linarith)]; rfl
  · subst h
    push_cast
    rw [diagWeight, inI_eq_one (by linarith) (by linarith), inI_eq_one (by linarith) (by linarith),
      inI_eq_zero (Or.inl (by linarith)), inI_eq_zero (Or.inr (by linarith))]; rfl
  · rcases lt_or_ge 1 m with h' | h'
    · have h1 : (0 : ℝ) ≤ m - 2 := by exact_mod_cast (by omega : 0 ≤ m - 2)
      have h2 : 0 ≤ ((m : ℝ) - 2) * (1 - w) := mul_nonneg h1 (by linarith)
      rw [diagWeight, inI_eq_zero (Or.inr (by linarith)), inI_eq_zero (Or.inr (by linarith)),
        inI_eq_zero (Or.inr (by linarith)), inI_eq_zero (Or.inr (by linarith)),
        ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]; rfl
    · obtain rfl : m = 1 := by omega
      push_cast
      rw [diagWeight, inI_eq_zero (Or.inr (by linarith)), inI_eq_zero (Or.inr (by linarith)),
        inI_eq_one (by linarith) (by linarith), inI_eq_zero (Or.inr (by linarith))]; rfl

/-- the lowest eigenvalue of a chain that is symmetric about 0 -/
noncomputable def symX (n : ℕ) (w : ℝ) : ℝ := -((n - 1) * (1 - w) / 2)

theorem symX_rev {n : ℕ} (w : ℝ) (i : Fin n) :
    chainX w (symX n w) (i.rev : ℕ) = -chainX w (symX n w) i := by
  have h1 : ((i.rev : ℕ) : ℝ) = n - 1 - i := by
    rw [Fin.val_rev, Nat.cast_sub (by omega)]; push_cast; ring
  rw [chainX, chainX, h1, symX]; ring

theorem sum_pairWeight_sym {n : ℕ} (hn : 1 ≤ n) {w : ℝ} (hw : 0 < w) (hw' : n * w < 1) :
    ∑ i : Fin n, ∑ j : Fin n, pairWeight w (chainX w (symX n w) i + chainX w (symX n w) j) = 2 := by
  rw [← sum_pairWeight_chain hn hw hw' (symX n w)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Equiv.sum_comp Fin.revPerm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Fin.revPerm_apply, symX_rev, sub_eq_add_neg]

theorem sum_diagWeight_sym {n : ℕ} (hn : 1 ≤ n) {w : ℝ} (hw : 0 < w) (hw' : 4 * w < 1) :
    ∑ i : Fin n, diagWeight w (chainX w (symX n w) i + chainX w (symX n w) i) = 2 := by
  have h1 : ∀ i : Fin n, chainX w (symX n w) i + chainX w (symX n w) i =
      ((2 * (i : ℕ) + 1 - n : ℤ) : ℝ) * (1 - w) := fun i => by
    rw [chainX, symX]; push_cast; ring
  simp only [h1, diagWeight_line hw hw', Finset.sum_add_distrib, ← Finset.mul_sum]
  obtain ⟨m, hm | hm⟩ := Nat.even_or_odd' n
  · rw [Finset.sum_eq_zero fun i _ => ite_eq_right (by omega),
      Finset.sum_eq_single (⟨m, by omega⟩ : Fin n),
      Finset.sum_eq_single (⟨m - 1, by omega⟩ : Fin n),
      ite_eq_left (by simp only; omega), ite_eq_left (by simp only; omega)]
    · rfl
    · intro i _ hi; exact ite_eq_right fun h => hi (Fin.ext (by simp only; omega))
    · simp
    · intro i _ hi; exact ite_eq_right fun h => hi (Fin.ext (by simp only; omega))
    · simp
  · rw [Finset.sum_eq_single (⟨m, by omega⟩ : Fin n), Finset.sum_eq_zero fun i _ => ?_,
      Finset.sum_eq_zero fun i _ => ?_, ite_eq_left (by simp only; omega)]
    · rfl
    · exact ite_eq_right (by omega)
    · exact ite_eq_right (by omega)
    · intro i _ hi; exact ite_eq_right fun h => hi (Fin.ext (by simp only; omega))
    · simp

section
variable {K : Kind} {g : Matrix E E ℂ} {η : Matrix Φ Φ ℂ} {w : ℝ} {ν : Φ → ℝ}

/-- the solution with one chain and without strings -/
theorem isHalf_sym (K : Kind) (η : Matrix Φ Φ ℂ) (ν : Φ → ℝ) {n : ℕ} (hn : 1 ≤ n) (hw : w < 1) :
    IsHalf K η w ν (fun i : Fin n => chainX w (symX n w) i)
      (shift n fun j => ((√(tail n (symX n w) (1 - w) (j + 1)) : ℝ) : ℂ)) 0
      (firstRow n fun _ => ((0 : ℝ) : ℂ)) := by
  have h0 : ∀ j : ℕ, tail n (symX n w) (1 - w) j = 2 * ((n - j) * j) * (1 - w) := fun j => by
    rw [tail, symX]; ring
  refine isHalf_chain hn _ (fun _ => 0) (fun a h => absurd rfl h) (fun a _ h => absurd rfl h) ?_
    fun j _ hj => ?_
  · rw [h0]; simp
  · rw [h0]
    have h1 : (j : ℝ) ≤ n := by exact_mod_cast hj.le
    exact mul_nonneg (mul_nonneg two_pos.le (mul_nonneg (by linarith) (Nat.cast_nonneg _)))
      (by linarith)

theorem kappa2_sym [IsEmpty Φ] {n : ℕ} (hn : 1 ≤ n) (hw : w < 1) (hw0 : 0 < w) (hw' : 4 * w < 1)
    (hnw : n * w < 1) : (dbl (isHalf_sym .sp η ν hn hw)).kappa2 .sp = 0 := by
  have h1 := dbl_kappa2 (isHalf_sym .sp η ν hn hw)
  rw [sum_pairWeight_chain hn hw0 hnw, sum_pairWeight_sym hn hw0 hnw, sum_diagWeight_sym hn hw0 hw',
    Kind.sign] at h1
  simp only [Finset.univ_eq_empty, Finset.sum_empty, Finset.sum_const_zero] at h1
  linarith

/-- The mass `ν a` is larger than all others. -/
def Dominant (ν : Φ → ℝ) (a : Φ) : Prop := ∀ b, b ≠ a → ν b ≠ -ν a → |ν b| < ν a

theorem kappa2_string (hF : Forms K g η ν) {n : ℕ} (hn : 1 ≤ n) {a : Φ} (h1 : -(1 / 2) < ν a)
    (hw : w < 1) (hη : η a a = 0) (hw0 : 0 < w) (hw' : 4 * w < 1) (hnw : n * w < 1)
    (hm : ∀ b, 2 * |ν b| < w) (hinj : Function.Injective ν) (ha : ν a ≠ 0) (hd : Dominant ν a)
    (hK : K = .o → 0 < ν a) : (dbl (isHalf_string (K := K) hn a h1 hw hη)).kappa2 K = 0 := by
  have h2 := dbl_kappa2 (isHalf_string (K := K) hn a h1 hw hη)
  have hb : ∀ b, -(w / 2) < ν b ∧ ν b < w / 2 := fun b => abs_lt.1 (by linarith [hm b])
  have hi : ∀ i : ℕ, i ≠ 0 → 1 - w ≤ i * (1 - w) := fun i h => by
    have h3 : (1 : ℝ) ≤ i := by exact_mod_cast Nat.one_le_iff_ne_zero.2 h
    nlinarith
  have hi0 : ∀ i : ℕ, 0 ≤ (i : ℝ) * (1 - w) := fun i =>
    mul_nonneg (Nat.cast_nonneg _) (by linarith)
  obtain ⟨hb1, hb2⟩ := hb a
  let i₀ : Fin n := ⟨0, hn⟩
  -- the pairs in `V`
  have e1 : ∑ i : Fin n, ∑ j : Fin n, pairWeight w (chainX w (1 / 2 + ν a) i +
      chainX w (1 / 2 + ν a) j) = -if ν a < 0 then 1 else 0 := by
    have h3 : ∀ i j : Fin n, pairWeight w (chainX w (1 / 2 + ν a) i + chainX w (1 / 2 + ν a) j) =
        if i = i₀ ∧ j = i₀ then (-if ν a < 0 then 1 else 0) else 0 := fun i j => by
      have h4 := hi0 i
      have h5 := hi0 j
      rw [chainX, chainX, pairWeight, inI_eq_zero (x := w + _) (Or.inr (by linarith)),
        inI_eq_zero (x := 1 - w + _) (Or.inr (by linarith)),
        inI_eq_zero (x := 1 + _) (Or.inr (by linarith)), add_zero, add_zero, zero_sub]
      split_ifs with h6 h7
      · rw [h6.1, h6.2, inI_eq_one] <;> simp only [i₀] <;> push_cast <;> linarith
      · rw [inI_eq_zero (Or.inr (by linarith))]
      · rw [inI_eq_zero, neg_zero]
        right
        by_cases h7 : i = i₀
        · have := hi j fun h8 => h6 ⟨h7, Fin.ext h8⟩
          linarith
        · have := hi i fun h8 => h7 (Fin.ext h8)
          linarith
    simp only [h3]
    rw [Finset.sum_eq_single i₀ (fun i _ hi => Finset.sum_eq_zero fun j _ =>
        ite_eq_right fun h => hi h.1) (by simp),
      Finset.sum_eq_single i₀ (fun j _ hj => ite_eq_right fun h => hj h.2) (by simp),
      ite_eq_left ⟨rfl, rfl⟩]
  have e2 : ∑ i : Fin n, diagWeight w (chainX w (1 / 2 + ν a) i + chainX w (1 / 2 + ν a) i) =
      if ν a < 0 then 1 else 0 := by
    rw [Finset.sum_eq_single i₀ (fun i _ hi' => ?_) (by simp)]
    · rw [chainX, diagWeight, inI_eq_zero (x := w + _) (Or.inr (by simp [i₀]; linarith)),
        inI_eq_zero (x := 1 - w + _) (Or.inr (by simp [i₀]; linarith)),
        inI_eq_zero (x := 1 + _) (Or.inr (by simp [i₀]; linarith)), add_zero, add_zero, zero_add]
      split_ifs with h7
      · rw [inI_eq_one] <;> simp only [i₀] <;> push_cast <;> linarith
      · rw [inI_eq_zero (Or.inr (by simp [i₀]; linarith))]
    · have h4 := hi i fun h8 => hi' (Fin.ext h8)
      rw [chainX, diagWeight, inI_eq_zero (x := w + _) (Or.inr (by linarith)),
        inI_eq_zero (x := 1 - w + _) (Or.inr (by linarith)),
        inI_eq_zero (x := 1 + _) (Or.inr (by linarith)), inI_eq_zero (Or.inr (by linarith))]
      rfl
  have e3 : ∑ i : Fin n, ∑ f, (inI (1 / 2 + ν f + chainX w (1 / 2 + ν a) i) +
      inI (1 / 2 + ν f - chainX w (1 / 2 + ν a) i)) =
      ∑ f, ((if ν f < -ν a then 1 else 0) + if ν a < ν f then 1 else 0) := by
    rw [Finset.sum_eq_single i₀ (fun i _ hi' => Finset.sum_eq_zero fun f _ => ?_) (by simp)]
    · refine Finset.sum_congr rfl fun f _ => ?_
      obtain ⟨hf1, hf2⟩ := hb f
      rw [show chainX w (1 / 2 + ν a) (i₀ : ℕ) = 1 / 2 + ν a by simp [chainX, i₀]]
      congr 1
      · split_ifs with h7
        · exact inI_eq_one (by linarith) (by linarith)
        · exact inI_eq_zero (Or.inr (by linarith))
      · split_ifs with h7
        · exact inI_eq_one (by linarith) (by linarith)
        · exact inI_eq_zero (Or.inl (by linarith))
    · have h4 := hi i fun h8 => hi' (Fin.ext h8)
      obtain ⟨hf1, hf2⟩ := hb f
      rw [chainX, inI_eq_zero (Or.inr (by linarith)), inI_eq_zero (Or.inl (by linarith))]; rfl
  have e4 : ∑ f, ((if ν f < -ν a then 1 else 0) + if ν a < ν f then (1 : ℤ) else 0) =
      if ν a < 0 then 2 else 0 := by
    obtain ⟨a', -, ha'⟩ := hF.exists_partner a
    by_cases h3 : ν a < 0
    · have h4 : ∀ f, f = a ∨ f = a' := fun f => by
        by_contra h5
        push Not at h5
        have := hd f h5.1 fun h6 => h5.2 (hinj (by rw [h6, ha']))
        linarith [abs_nonneg (ν f)]
      have h5 : a ≠ a' := fun h6 => by rw [← h6] at ha'; linarith
      have h6 : (Finset.univ : Finset Φ) = {a, a'} := by
        ext f; simpa using h4 f
      rw [h6, Finset.sum_pair h5, ha', ite_eq_left (by linarith), ite_eq_right (lt_irrefl _),
        ite_eq_right (lt_irrefl _), ite_eq_left (by linarith)]
      rfl
    · rw [ite_eq_right h3]
      refine Finset.sum_eq_zero fun f _ => ?_
      have h4 : |ν f| ≤ ν a := by
        have h6 : 0 < ν a := lt_of_le_of_ne (not_lt.1 h3) (Ne.symm ha)
        by_cases h4 : f = a
        · rw [h4, abs_of_pos h6]
        · by_cases h5 : ν f = -ν a
          · rw [h5, abs_neg, abs_of_pos h6]
          · exact (hd f h4 h5).le
      have h5 := abs_le.1 h4
      rw [ite_eq_right (not_lt.2 h5.1), ite_eq_right (not_lt.2 h5.2)]; rfl
  rw [sum_pairWeight_chain hn hw0 hnw, e1, e2, e3, e4] at h2
  cases K with
  | sp =>
    simp only [Kind.sign] at h2
    split_ifs at h2 <;> linarith
  | o =>
    have h3 := hK rfl
    rw [ite_eq_right (not_lt.2 h3.le), ite_eq_right (not_lt.2 h3.le)] at h2
    linarith

theorem kappa2_half {p : ℕ} (hp : 0 < p) {a : Φ} (hΦ : ∀ b, b = a) (hν : ν a = 0)
    (hη : ‖η a a‖ = 1) {t : ℕ → ℝ} (ht : Moment p w t) (hw0 : 0 < w) (hw' : 4 * w < 1)
    (hnw : (4 * p + 1) * w < 1) : (dbl (isHalf_half (a := a) hν hη ht)).kappa2 .sp = 0 := by
  have h2 := dbl_kappa2 (isHalf_half (a := a) hν hη ht)
  have hp' : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have e0 : ∑ i : Fin (2 * p), ∑ j : Fin (2 * p), pairWeight w (halfX w p i - halfX w p j) = 2 := by
    rw [← sum_pairWeight_chain (n := 2 * p) (by omega) hw0 (by push_cast; nlinarith)
      (1 / 2 - p * (1 - w))]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    congr 1; rw [halfX, halfX, chainX, chainX]; ring
  have e1 : ∀ i j : Fin (2 * p), pairWeight w (halfX w p i + halfX w p j) = 0 := fun i j => by
    rw [← pairWeight_line hw0 hw' ((i : ℤ) + j - 2 * p)]
    congr 1; rw [halfX, halfX]; push_cast; ring
  have e2 : ∀ i : Fin (2 * p), ∑ f, (inI (1 / 2 + ν f + halfX w p i) +
      inI (1 / 2 + ν f - halfX w p i)) = diagWeight w (halfX w p i + halfX w p i) := fun i => by
    rw [Finset.sum_eq_single a (fun b _ hb => absurd (hΦ b) hb) (by simp), hν, add_zero,
      ← inI_one_sub (1 / 2 - halfX w p i),
      show 1 - (1 / 2 - halfX w p i) = 1 / 2 + halfX w p i by ring]
    have h3 : |(((p : ℤ) - (i : ℕ) : ℤ) : ℝ)| ≤ p := by
      have h4 : |(p : ℤ) - (i : ℕ)| ≤ p := abs_le.2 ⟨by omega, by omega⟩
      exact_mod_cast h4
    have h5 := string_cancel hw0 ((i : ℤ) - p) ((p : ℤ) - (i : ℕ)) (by nlinarith)
    rw [show (1 / 2 + (((i : ℤ) - p : ℤ) : ℝ) + (((p : ℤ) - (i : ℕ) : ℤ) : ℝ) * w) = halfX w p i by
      rw [halfX]; push_cast; ring] at h5
    simp only at h5
    rw [diagWeight, ← h5]; ring
  simp only [e1, e2, Finset.sum_const_zero, e0, Kind.sign] at h2
  linarith

end

end Orientifold
end Counts
