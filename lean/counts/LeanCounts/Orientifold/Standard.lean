import LeanCounts.Orientifold.EigenFrame
/-! # The solutions with a string of mass `ν ≠ 0`

Context: pure mathematics (matrices, linear algebra). Nothing here concerns cryptography or
security.

Source: `papers/orientifold/orientifold.tex`, Section 4, case (2), formula (4.6).

* `isHalf_chain`: the solution with one chain. The squares of the entries are the sums
  `4 x_j + 4 x_{j+1} + …` from the top.
* `chain_eq`: they are determined by the real equation.
* `isHalf_string`: the solution with a chain that starts at `1/2 + ν a`.
* `Vac.exists_iso_string`: a zero with `ϰ = 0` and a string of mass `ν a ≠ 0` is this solution. -/

open Matrix Counts.Vac

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 100] LieAlgebra.ofAssociativeAlgebra

namespace Counts
namespace Orientifold

variable {E F Φ : Type} [Fintype E] [DecidableEq E] [Fintype F] [DecidableEq F] [Fintype Φ]
  [DecidableEq Φ]

/-! ### Entries of the weight equations -/

theorem lie_diag_iff {x : F → ℝ} {r : ℝ} {b : Matrix F F ℂ} :
    ⁅diagonal fun i => (x i : ℂ), b⁆ = (r : ℂ) • b ↔ ∀ i j, b i j ≠ 0 → x i = x j + r := by
  rw [lie_diagonal_iff]
  exact forall₂_congr fun i j => imp_congr_right fun _ =>
    ⟨fun h => by linarith, fun h => by linarith⟩

theorem anti_diag_iff {x : F → ℝ} {r : ℝ} {α : Matrix F F ℂ} :
    (diagonal fun i => (x i : ℂ)) * α + α * (diagonal fun i => (x i : ℂ)) = (r : ℂ) • α ↔
      ∀ i j, α i j ≠ 0 → x i + x j = r := by
  rw [← Matrix.ext_iff]
  refine forall₂_congr fun i j => ?_
  rw [Matrix.add_apply, diagonal_mul, mul_diagonal, Matrix.smul_apply, smul_eq_mul]
  constructor
  · intro h h0
    have h1 : ((x i + x j - r : ℝ) : ℂ) * α i j = 0 := by push_cast; linear_combination h
    have h2 := (mul_eq_zero.1 h1).resolve_right h0
    have h3 : x i + x j - r = 0 := by exact_mod_cast h2
    linarith
  · intro h
    by_cases h0 : α i j = 0
    · rw [h0]; ring
    · rw [← h h0]; push_cast; ring

theorem string_diag_iff {x : F → ℝ} {ν : Φ → ℝ} {ι : Matrix F Φ ℂ} :
    (diagonal fun i => (x i : ℂ)) * ι = ι * (diagonal fun a => ((1 / 2 + ν a : ℝ) : ℂ)) ↔
      ∀ i a, ι i a ≠ 0 → x i = 1 / 2 + ν a := diagonal_mul_iff

/-! ### One chain -/

section
variable {K : Kind} {η : Matrix Φ Φ ℂ} {w : ℝ} {ν : Φ → ℝ} {n : ℕ}

/-- Solution with one chain, `b j = √(tail (j+1))`, and one string at the first place. -/
theorem isHalf_chain (hn : 1 ≤ n) (x₀ : ℝ) (δ : Φ → ℝ) (hδ : ∀ a, δ a ≠ 0 → x₀ = 1 / 2 + ν a)
    (hη : ∀ a a', δ a ≠ 0 → δ a' ≠ 0 → η a a' = 0) (hs : ∑ a, δ a ^ 2 = tail n x₀ (1 - w) 0)
    (hT : ∀ j, 1 ≤ j → j < n → 0 ≤ tail n x₀ (1 - w) j) :
    IsHalf K η w ν (fun i : Fin n => chainX w x₀ i)
      (shift n fun j => ((√(tail n x₀ (1 - w) (j + 1)) : ℝ) : ℂ)) 0
      (firstRow n fun a => (δ a : ℂ)) where
  b_wt := lie_diag_iff.2 fun i j h => by
    simp only [shift, of_apply, ne_eq, ite_eq_right_iff, not_forall] at h
    simp only [chainX, h.1]; push_cast; ring
  α_wt := by rw [Matrix.mul_zero, Matrix.zero_mul, add_zero, smul_zero]
  α_tr := by rw [transpose_zero, smul_zero]
  ι_wt := string_diag_iff.2 fun i g h => by
    simp only [firstRow, of_apply, ne_eq, ite_eq_right_iff, not_forall] at h
    rw [chainX, h.1, hδ g (by exact_mod_cast h.2)]; push_cast; ring
  complexEq := by
    have h1 : firstRow n (fun a => (δ a : ℂ)) * η * (firstRow n fun a => (δ a : ℂ))ᵀ = 0 := by
      ext i j
      rw [Matrix.mul_apply, Matrix.zero_apply]
      refine Finset.sum_eq_zero fun a' _ => ?_
      rw [Matrix.mul_apply, Finset.sum_mul]
      refine Finset.sum_eq_zero fun a _ => ?_
      by_cases h1 : δ a = 0
      · simp [firstRow, h1]
      · by_cases h2 : δ a' = 0
        · simp [firstRow, h2]
        · rw [hη a a' h1 h2]; ring
    rw [h1, Matrix.zero_mul, Matrix.mul_zero, sub_zero, smul_zero, add_zero]
  realEq := by
    rw [Matrix.zero_mul, zero_add, real_shift, ← diagonal_smul]
    congr 1; ext i
    have h1 : ∀ m ≤ n, norms n (fun j => ((√(tail n x₀ (1 - w) (j + 1)) : ℝ) : ℂ))
        (fun a => (δ a : ℂ)) m = tail n x₀ (1 - w) m := by
      intro m hm
      rw [norms]
      split_ifs with h2 h3
      · rw [h2, ← hs]; simp
      · rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, Nat.sub_add_cancel (by omega),
          Real.sq_sqrt (hT m (by omega) h3)]
      · obtain rfl : m = n := by omega
        rw [tail]; ring
    rw [h1 _ i.2.le, h1 _ i.2, tail_sub]
    simp [chainX]

/-- The real equation determines the entries, if they are nonnegative. -/
theorem chain_eq (hn : 1 ≤ n) {x₀ : ℝ} {β : ℕ → ℝ} {u : Φ → ℂ}
    (h : ⁅shift n fun j => (β j : ℂ), (shift n fun j => (β j : ℂ))ᴴ⁆ +
      firstRow n u * (firstRow n u)ᴴ = (4 : ℂ) • diagonal fun i : Fin n => (chainX w x₀ i : ℂ))
      (hβ : ∀ j, j + 1 < n → 0 ≤ β j) :
    (∑ a, ‖u a‖ ^ 2 = tail n x₀ (1 - w) 0) ∧
      (shift n fun j => (β j : ℂ)) = shift n fun j => ((√(tail n x₀ (1 - w) (j + 1)) : ℝ) : ℂ) := by
  have h0 : ∀ m ≤ n, norms n (fun j => (β j : ℂ)) u m = tail n x₀ (1 - w) m := by
    refine eq_tail (fun i hi => ?_) (by
      rw [norms, ite_eq_right (by omega), ite_eq_right (lt_irrefl n)])
    have h1 := h
    rw [real_shift] at h1
    have h2 := congrFun₂ h1 ⟨i, hi⟩ ⟨i, hi⟩
    rw [diagonal_apply_eq, Matrix.smul_apply, diagonal_apply_eq, smul_eq_mul] at h2
    have h3 : norms n (fun j => (β j : ℂ)) u i - norms n (fun j => (β j : ℂ)) u (i + 1) =
        4 * chainX w x₀ i := by exact_mod_cast h2
    rw [h3, chainX]
  constructor
  · rw [← h0 0 (by omega), norms, ite_eq_left rfl]
  · ext i j
    simp only [shift, of_apply]
    split_ifs with hij
    · have h2 : (j : ℕ) + 1 < n := hij ▸ i.2
      have h3 := h0 (j + 1) h2.le
      rw [norms, ite_eq_right (Nat.succ_ne_zero _), ite_eq_left h2, Nat.add_sub_cancel,
        Complex.norm_real, Real.norm_eq_abs, sq_abs] at h3
      rw [← h3, Real.sqrt_sq (hβ _ h2)]
    · rfl

theorem IsHalf.chain_eq (hn : 1 ≤ n) {x₀ : ℝ} {β : ℕ → ℝ} {u : Φ → ℂ}
    (h : IsHalf K η w ν (fun i : Fin n => chainX w x₀ i) (shift n fun j => (β j : ℂ)) 0
      (firstRow n u)) (hβ : ∀ j, j + 1 < n → 0 ≤ β j) :
    (∑ a, ‖u a‖ ^ 2 = tail n x₀ (1 - w) 0) ∧
      (shift n fun j => (β j : ℂ)) = shift n fun j => ((√(tail n x₀ (1 - w) (j + 1)) : ℝ) : ℂ) :=
  Orientifold.chain_eq hn (by
    have h1 := h.realEq
    rwa [Matrix.zero_mul, zero_add] at h1) hβ

theorem tail_nonneg_of_pos {x₀ : ℝ} (hx : 0 < x₀) (hw : w < 1) {j : ℕ} (hj : j < n) :
    0 < tail n x₀ (1 - w) j := by
  have h1 : (j : ℝ) + 1 ≤ n := by exact_mod_cast hj
  have h2 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have h3 : 0 ≤ (1 - w) * (j + n - 1) := mul_nonneg (by linarith) (by linarith)
  rw [tail]
  exact mul_pos (by linarith) (by linarith)

/-- the string with the entry `√(tail 0)` in the column `a` -/
noncomputable def oneString (n : ℕ) (w : ℝ) (ν : Φ → ℝ) (a : Φ) : Φ → ℝ :=
  Pi.single a √(tail n (1 / 2 + ν a) (1 - w) 0)

/-- **The solution with a chain that starts at `1/2 + ν a`** -/
theorem isHalf_string (hn : 1 ≤ n) (a : Φ) (hν : -(1 / 2) < ν a) (hw : w < 1) (hη : η a a = 0) :
    IsHalf K η w ν (fun i : Fin n => chainX w (1 / 2 + ν a) i)
      (shift n fun j => ((√(tail n (1 / 2 + ν a) (1 - w) (j + 1)) : ℝ) : ℂ)) 0
      (firstRow n fun b => (oneString n w ν a b : ℂ)) := by
  have hne : ∀ b, oneString n w ν a b ≠ 0 → b = a := fun b h => by
    by_contra h'; exact h (Pi.single_eq_of_ne h' _)
  refine isHalf_chain hn _ _ (fun b h => by rw [hne b h]) (fun b b' h h' => ?_) ?_ fun j _ hj =>
    (tail_nonneg_of_pos (by linarith) hw hj).le
  · rw [hne b h, hne b' h', hη]
  · rw [Finset.sum_eq_single a (fun b _ hb => by
      rw [oneString, Pi.single_eq_of_ne hb]; ring) (by simp), oneString, Pi.single_eq_same,
      Real.sq_sqrt (tail_nonneg_of_pos (by linarith) hw (by omega)).le]

end

theorem Forms.η_diag_of_ne {K : Kind} {g : Matrix E E ℂ} {η : Matrix Φ Φ ℂ} {ν : Φ → ℝ}
    (hF : Forms K g η ν) {a : Φ} (ha : ν a ≠ 0) : η a a = 0 := by
  by_contra h
  have := hF.η_ν a a h
  exact ha (by linarith)

namespace Vac
variable {g : Matrix E E ℂ} {η : Matrix Φ Φ ℂ} {w : ℝ} {ν : Φ → ℝ} {K : Kind}
  {z : Vac g η w ν} {x : E → ℝ}

/-- **Case (2) of Theorem 4.1**: a zero with a string of mass `ν a ≠ 0` is the solution with a chain
that starts at `1/2 + ν a`. -/
theorem exists_iso_string (hF : Forms K g η ν) (hX : z.X = diagonal fun i => (x i : ℂ))
    (hκ : z.kappa2 K = 0) (hw : Param E w ν) {i₀ : E} {a : Φ} (h : z.I i₀ a ≠ 0) (ha : ν a ≠ 0) :
    ∃ (n : ℕ) (hn : 1 ≤ n) (h1 : -(1 / 2) < ν a) (h2 : w < 1)
      (T : Matrix E (Fin n ⊕ Fin n) ℂ),
      z.Iso T (dbl (isHalf_string (K := K) hn a h1 h2 (hF.η_diag_of_ne ha))) := by
  classical
  have : Nonempty E := ⟨i₀⟩
  have hw0 := hw.pos
  have h8 := hw.eight
  have hm := abs_lt.1 (show |ν a| < w / 2 by linarith [hw.mass a])
  obtain ⟨n, e, hn, he, hx, hcl⟩ := exists_chain_of_string hF hX hκ hw h ha
  have hν : -(1 / 2) < ν a := by linarith [hm.1]
  refine ⟨n, hn, hν, by linarith, ?_⟩
  set c := 1 / 2 + ν a with hc
  obtain ⟨a', -, ha'⟩ := hF.exists_partner a
  -- `c` and `-c` are in different classes
  have h2c : ∀ p q : ℤ, c + c ≠ p + q * w := fun p q hpq => by
    have h1 : a = a' := hw.inj a a' (p - 1) q (by rw [ha']; push_cast; linarith)
    rw [← h1] at ha'
    exact ha (by linarith)
  have hR : ∀ i, i ∈ Set.range e → ∃ p q : ℤ, x i = c + p + q * w := fun i hi => by
    rcases hcl i with h1 | h1
    · exact h1.2
    · exact absurd hi h1.1
  have hR' : ∀ i, i ∉ Set.range e → ∃ p q : ℤ, x i = -(c + p + q * w) := fun i hi => by
    rcases hcl i with h1 | h1
    · exact absurd h1.1 hi
    · exact h1.2
  -- a difference in `ℤ + ℤ w` stays in the class
  have hsame : ∀ i j (p q : ℤ), x i = x j + (p + q * w) →
      (i ∈ Set.range e ↔ j ∈ Set.range e) := by
    intro i j p q h1
    by_cases hi : i ∈ Set.range e <;> by_cases hj : j ∈ Set.range e
    · exact iff_of_true hi hj
    · obtain ⟨p₁, q₁, h2⟩ := hR i hi
      obtain ⟨p₂, q₂, h3⟩ := hR' j hj
      exact absurd (by push_cast; linarith) (h2c (p - p₁ - p₂) (q - q₁ - q₂))
    · obtain ⟨p₁, q₁, h2⟩ := hR' i hi
      obtain ⟨p₂, q₂, h3⟩ := hR j hj
      exact absurd (by push_cast; linarith) (h2c (-p - p₁ - p₂) (-q - q₁ - q₂))
    · exact iff_of_false hi hj
  have hg : ∀ i j, g i j ≠ 0 → (i ∈ Set.range e ↔ j ∉ Set.range e) := by
    intro i j hij
    have h1 := add_eq_zero hX hij
    by_cases hi : i ∈ Set.range e <;> by_cases hj : j ∈ Set.range e
    · obtain ⟨p₁, q₁, h2⟩ := hR i hi
      obtain ⟨p₂, q₂, h3⟩ := hR j hj
      exact absurd (by push_cast; linarith) (h2c (-p₁ - p₂) (-q₁ - q₂))
    · exact iff_of_true hi hj
    · exact iff_of_false hi (not_not_intro hj)
    · obtain ⟨p₁, q₁, h2⟩ := hR' i hi
      obtain ⟨p₂, q₂, h3⟩ := hR' j hj
      exact absurd (by push_cast; linarith) (h2c (-p₁ - p₂) (-q₁ - q₂))
  have hB : ∀ i j, z.B i j ≠ 0 → (i ∈ Set.range e ↔ j ∈ Set.range e) := fun i j hij =>
    hsame i j 1 (-1) (by have := raisesB hX i j hij; push_cast; linarith)
  -- no arrow `A` ends at the chain or starts there
  have hA' : ∀ i j, z.A i j ≠ 0 → i ∉ Set.range e ∧ j ∉ Set.range e := by
    intro i j hij
    have h1 := raisesA hX i j hij
    have h2 := hsame i j 0 1 (by push_cast; linarith)
    suffices ¬(i ∈ Set.range e ∧ j ∈ Set.range e) from by tauto
    rintro ⟨⟨l, rfl⟩, ⟨l', rfl⟩⟩
    rw [hx, hx, chainX, chainX] at h1
    have h3 := eq_of_irrational hw.irr (a := (l : ℤ) - l') (b := (l' : ℤ) - l) (a' := 0) (b' := 1)
      (by push_cast; linarith)
    omega
  -- only the column `a`, only at the first place
  have hI : ∀ i b, z.I i b ≠ 0 → i ∈ Set.range e ∧ b = a := by
    intro i b hib
    have h1 := eig_of_string hX hib
    rcases flavour_of_string hF hX hκ hw h hib with h2 | h2
    · refine ⟨?_, h2⟩
      by_contra hi
      obtain ⟨p, q, h3⟩ := hR' i hi
      rw [h2] at h1
      exact h2c (-p) (-q) (by push_cast; linarith)
    · exfalso
      obtain ⟨j, hj⟩ := exists_neg hF hX i
      by_cases hjr : j ∈ Set.range e
      · obtain ⟨l, rfl⟩ := hjr
        have h4 : (0 : ℝ) ≤ l * (1 - w) := mul_nonneg (Nat.cast_nonneg _) (by linarith)
        rw [hx, chainX, h1, h2] at hj
        linarith
      · obtain ⟨p, q, h3⟩ := hR' j hjr
        exact h2c (1 - p) (-q) (by push_cast; linarith)
  let e' : ℕ → E := fun j => if hj : j < n then e ⟨j, hj⟩ else i₀
  have he' : ∀ i : Fin n, e' i = e i := fun i => by simp only [e', i.2, dite_true]
  obtain ⟨d, hd, hd0, hdj⟩ := exists_phases (fun j => z.B (e' (j + 1)) (e' j)) (z.I (e' 0) a) 0
  obtain ⟨α, hh, T, hT⟩ := exists_dbl_pick hF hX (d := fun i : Fin n => d i) he (fun i => hd i) hx
    hg hB (fun i j hij => (hA' i j hij).2) fun i b hib => (hI i b hib).1
  have hα : α = 0 := by
    ext i j
    by_contra h0
    have h1 := anti_diag_iff.1 hh.α_wt i j h0
    rw [chainX, chainX] at h1
    exact h2c (-(i : ℤ) - j) (1 + i + j) (by push_cast; linarith)
  have hb : (of fun i j : Fin n => star (d i) * z.B (e i) (e j) * d j) =
      shift n fun j => ((‖z.B (e' (j + 1)) (e' j)‖ : ℝ) : ℂ) := by
    ext i j
    simp only [of_apply, shift]
    split_ifs with hij
    · rw [← hdj j, ← hij, he', he']
    · rw [show z.B (e i) (e j) = 0 from ?_, mul_zero, zero_mul]
      by_contra h0
      have h1 := raisesB hX _ _ h0
      rw [hx, hx, chainX, chainX] at h1
      have h3 := eq_of_irrational hw.irr (a := (i : ℤ) - j) (b := (j : ℤ) - i) (a' := 1)
        (b' := -1) (by push_cast; linarith)
      omega
  have hι : (of fun (i : Fin n) b => star (d i) * z.I (e i) b) =
      firstRow n (Pi.single a ((‖z.I (e' 0) a‖ : ℝ) : ℂ)) := by
    ext i b
    simp only [of_apply, firstRow]
    split_ifs with hi
    · by_cases hb : b = a
      · subst hb
        rw [Pi.single_eq_same, ← hd0, ← hi, he']
      · rw [Pi.single_eq_of_ne hb, show z.I (e i) b = 0 from
          by_contra fun h0 => hb (hI _ _ h0).2, mul_zero]
    · rw [show z.I (e i) b = 0 from ?_, mul_zero]
      by_contra h0
      have h1 := eig_of_string hX h0
      rw [(hI _ _ h0).2, hx, chainX] at h1
      have h2 : (1 : ℝ) ≤ (i : ℕ) := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hi
      nlinarith
  subst hα
  revert hh hT
  rw [hb, hι]
  intro hh hT
  obtain ⟨h1, h2⟩ := hh.chain_eq hn fun j _ => norm_nonneg _
  have h3 : (Pi.single a ((‖z.I (e' 0) a‖ : ℝ) : ℂ) : Φ → ℂ) =
      fun b => (oneString n w ν a b : ℂ) := by
    rw [Finset.sum_eq_single a (fun b _ hb => by rw [Pi.single_eq_of_ne hb]; simp) (by simp),
      Pi.single_eq_same, Complex.norm_real, norm_norm] at h1
    ext b
    by_cases hb : b = a
    · subst hb
      rw [oneString, Pi.single_eq_same, Pi.single_eq_same, ← h1, Real.sqrt_sq (norm_nonneg _)]
    · rw [oneString, Pi.single_eq_of_ne hb, Pi.single_eq_of_ne hb]; simp
  revert hh hT
  rw [h2, h3]
  intro hh hT
  exact ⟨T, hT⟩

end Vac
end Orientifold
end Counts
