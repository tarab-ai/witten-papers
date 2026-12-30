import LeanCounts.M5.Connected
/-! # The solutions with one chain of eigenvalues

Context: pure mathematics (matrices, linear algebra). Nothing here concerns cryptography or
security.

Source: `papers/one-bound-state/one-bound-state.tex`, proof of Theorem 5.1, and the solution (V) of
`papers/orientifold/orientifold.tex`: `X = diag (x₀ + i (1 - w))`, `A = 0`, `J = 0`, `B` has
entries only directly below the diagonal, `I` only in the first row.

* `shift b`, `firstRow u`: these matrices. `real_shift`: their contribution to the real equation.
* `tail`: the solution of `γ i - γ (i + 1) = 4 (x₀ + i (1 - w) + c)`, `γ k = 0`.
* `Vac.chainVac`: the solution with real entries `B (i+1) i = √(tail (i+1))`, `I 0 g = δ g`, `∑ δ g²
  = tail 0`.
* `Vac.equiv_chainVac`: each solution of this form is gauge equivalent to it; the phases are removed
  by a diagonal unitary matrix.
* `Vac.chainVac_numWeights`: the number of weights if no string gives a weight in `(0,1)`.
* `Vac.chainVac_h1_zero`: `H¹(C₀) = 0`. -/

open Matrix

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 100] LieAlgebra.ofAssociativeAlgebra

namespace Counts

section
variable {k : ℕ} {Φ : Type} [Fintype Φ]

/-- the matrix with the entries `b j` at `(j + 1, j)` -/
def shift (k : ℕ) (b : ℕ → ℂ) : Matrix (Fin k) (Fin k) ℂ :=
  of fun i j => if (i : ℕ) = j + 1 then b j else 0

/-- the matrix with the first row `u` and zeros elsewhere -/
def firstRow (k : ℕ) (u : Φ → ℂ) : Matrix (Fin k) Φ ℂ :=
  of fun i g => if (i : ℕ) = 0 then u g else 0

theorem shift_mul_conjTranspose (b : ℕ → ℂ) (i j : Fin k) :
    (shift k b * (shift k b)ᴴ) i j =
      if i = j then (if (i : ℕ) = 0 then 0 else ((‖b (i - 1)‖ ^ 2 : ℝ) : ℂ)) else 0 := by
  rw [Matrix.mul_apply]
  simp only [conjTranspose_apply, shift, of_apply]
  by_cases hi : (i : ℕ) = 0
  · rw [Finset.sum_eq_zero fun l _ => by rw [ite_eq_right (by omega), zero_mul]]
    simp [hi]
  · have hl : (i : ℕ) - 1 < k := by omega
    rw [Finset.sum_eq_single ⟨i - 1, hl⟩]
    · rw [ite_eq_left (by simp only; omega)]
      by_cases hij : i = j
      · subst hij
        rw [ite_eq_left (by simp only; omega), ite_eq_left rfl, ite_eq_right hi, Complex.star_def,
          Complex.mul_conj, Complex.normSq_eq_norm_sq]
      · rw [ite_eq_right (by simp only; intro h; apply hij; ext; omega), star_zero, mul_zero,
          ite_eq_right hij]
    · intro l _ hne
      rw [ite_eq_right, zero_mul]
      intro h; apply hne; ext; simp only; omega
    · simp

theorem conjTranspose_mul_shift (b : ℕ → ℂ) (i j : Fin k) :
    ((shift k b)ᴴ * shift k b) i j =
      if i = j then (if (i : ℕ) + 1 < k then ((‖b i‖ ^ 2 : ℝ) : ℂ) else 0) else 0 := by
  rw [Matrix.mul_apply]
  simp only [conjTranspose_apply, shift, of_apply]
  by_cases hi : (i : ℕ) + 1 < k
  · rw [Finset.sum_eq_single ⟨i + 1, hi⟩]
    · rw [ite_eq_left rfl]
      by_cases hij : i = j
      · subst hij
        rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_left hi, Complex.star_def, mul_comm,
          Complex.mul_conj, Complex.normSq_eq_norm_sq]
      · rw [ite_eq_right (by simp only; intro h; apply hij; ext; omega), mul_zero, ite_eq_right hij]
    · intro l _ hne
      rw [ite_eq_right (c := (l : ℕ) = i + 1) (fun h => hne (Fin.ext h)), star_zero, zero_mul]
    · simp
  · rw [Finset.sum_eq_zero fun l _ => by rw [ite_eq_right (c := (l : ℕ) = i + 1) (by omega),
      star_zero, zero_mul]]
    simp [hi]

theorem firstRow_mul_conjTranspose (u : Φ → ℂ) (i j : Fin k) :
    (firstRow k u * (firstRow k u)ᴴ) i j =
      if i = j then (if (i : ℕ) = 0 then ((∑ g, ‖u g‖ ^ 2 : ℝ) : ℂ) else 0) else 0 := by
  rw [Matrix.mul_apply]
  simp only [conjTranspose_apply, firstRow, of_apply]
  by_cases hi : (i : ℕ) = 0
  · by_cases hij : i = j
    · subst hij
      simp only [hi, ite_true]
      push_cast
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
    · have hj : (j : ℕ) ≠ 0 := fun h => hij (Fin.ext (by omega))
      simp [hij, hj]
  · simp [hi]

/-- the squared norms of the entries, in the order of the chain: `I`, `B 1 0`, `B 2 1`, … -/
noncomputable def norms (k : ℕ) (b : ℕ → ℂ) (u : Φ → ℂ) (n : ℕ) : ℝ :=
  if n = 0 then ∑ g, ‖u g‖ ^ 2 else if n < k then ‖b (n - 1)‖ ^ 2 else 0

/-- The left side of the real equation for `A = 0`, `J = 0`. -/
theorem real_shift (b : ℕ → ℂ) (u : Φ → ℂ) :
    ⁅shift k b, (shift k b)ᴴ⁆ + firstRow k u * (firstRow k u)ᴴ =
      diagonal fun i : Fin k => ((norms k b u i - norms k b u (i + 1) : ℝ) : ℂ) := by
  ext i j
  rw [Ring.lie_def, Matrix.add_apply, Matrix.sub_apply, shift_mul_conjTranspose,
    conjTranspose_mul_shift, firstRow_mul_conjTranspose, diagonal_apply]
  by_cases hij : i = j
  · simp only [hij, ite_true, norms, j.2, Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
    split_ifs <;> push_cast <;> ring
  · simp [hij]

/-- The solution of `γ i - γ (i + 1) = 4 (y + i r)`, `γ k = 0`. In the paper: the sum of `4 (x_j +
c)` over `j ≥ i`. -/
noncomputable def tail (k : ℕ) (y r : ℝ) (i : ℕ) : ℝ := 4 * (k - i) * (y + r * (i + k - 1) / 2)

theorem tail_sub (y r : ℝ) (i : ℕ) : tail k y r i - tail k y r (i + 1) = 4 * (y + i * r) := by
  rw [tail, tail]; push_cast; ring

theorem eq_tail {y r : ℝ} {γ : ℕ → ℝ} (h : ∀ i < k, γ i - γ (i + 1) = 4 * (y + i * r))
    (hk : γ k = 0) : ∀ i ≤ k, γ i = tail k y r i := by
  intro i hi
  induction hi using Nat.decreasingInduction with
  | self => rw [hk, tail]; ring
  | of_succ i hi ih =>
    have h1 := h i hi
    have h2 := tail_sub (k := k) y r i
    linarith

end

namespace Vac
variable {k : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {w c : ℝ} {m : Φ → ℝ}

/-- The solution with real entries. -/
noncomputable def chainVac (hk : 1 ≤ k) (x₀ : ℝ) (δ : Φ → ℝ) (hδ : ∀ g, δ g ≠ 0 → x₀ = w + m g)
    (hs : ∑ g, δ g ^ 2 = tail k (x₀ + c) (1 - w) 0)
    (hT : ∀ n, 1 ≤ n → n < k → 0 ≤ tail k (x₀ + c) (1 - w) n) : Vac (Fin k) Φ w c m where
  X := diagonal fun i => (chainX w x₀ i : ℂ)
  A := 0
  B := shift k fun n => (√(tail k (x₀ + c) (1 - w) (n + 1)) : ℂ)
  I := firstRow k fun g => (δ g : ℂ)
  J := 0
  herm := by rw [IsHermitian, diagonal_conjTranspose, star_ofReal]
  eqA := by rw [lie_zero, smul_zero]
  eqB := lie_diagonal_iff.2 fun i j h => by
    simp only [shift, of_apply, ne_eq, ite_eq_right_iff, not_forall] at h
    simp only [chainX, h.1]; push_cast; ring
  eqI := diagonal_mul_iff.2 fun i g h => by
    simp only [firstRow, of_apply, ne_eq, ite_eq_right_iff, not_forall] at h
    rw [chainX, h.1, hδ g (by exact_mod_cast h.2)]; push_cast; ring
  eqJ := by rw [Matrix.zero_mul, Matrix.mul_zero, neg_zero]
  complexEq := by rw [zero_lie, Matrix.mul_zero, add_zero]
  realEq := by
    rw [zero_lie, zero_add, Matrix.mul_zero, sub_zero, real_shift, ← diagonal_one,
      ← diagonal_smul, diagonal_add, ← diagonal_smul]
    congr 1; ext i
    have h1 : ∀ n ≤ k, norms k (fun n => (√(tail k (x₀ + c) (1 - w) (n + 1)) : ℂ))
        (fun g => (δ g : ℂ)) n = tail k (x₀ + c) (1 - w) n := by
      intro n hn
      rw [norms]
      split_ifs with h2 h3
      · rw [h2, ← hs]; simp
      · rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, Nat.sub_add_cancel (by omega),
          Real.sq_sqrt (hT n (by omega) h3)]
      · obtain rfl : n = k := by omega
        rw [tail]; ring
    rw [h1 _ i.2.le, h1 _ i.2, tail_sub]
    simp [chainX]; ring

/-- the solutions with one chain, with arbitrary phases -/
structure IsChain (z : Vac (Fin k) Φ w c m) (x₀ : ℝ) (b : ℕ → ℂ) (u : Φ → ℂ) : Prop where
  X : z.X = diagonal fun i : Fin k => (chainX w x₀ i : ℂ)
  A : z.A = 0
  B : z.B = shift k b
  I : z.I = firstRow k u
  J : z.J = 0

theorem chainVac_isChain (hk : 1 ≤ k) (x₀ : ℝ) (δ : Φ → ℝ) (hδ : ∀ g, δ g ≠ 0 → x₀ = w + m g)
    (hs : ∑ g, δ g ^ 2 = tail k (x₀ + c) (1 - w) 0)
    (hT : ∀ n, 1 ≤ n → n < k → 0 ≤ tail k (x₀ + c) (1 - w) n) :
    IsChain (chainVac hk x₀ δ hδ hs hT) x₀ (fun n => (√(tail k (x₀ + c) (1 - w) (n + 1)) : ℂ))
      fun g => (δ g : ℂ) := ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- The real equation determines the absolute values. -/
theorem IsChain.norms_eq {z : Vac (Fin k) Φ w c m} {x₀ : ℝ} {b : ℕ → ℂ} {u : Φ → ℂ}
    (h : IsChain z x₀ b u) (hk : 1 ≤ k) : ∀ n ≤ k, norms k b u n = tail k (x₀ + c) (1 - w) n := by
  refine eq_tail (fun i hi => ?_) (by
    rw [norms, ite_eq_right (by omega), ite_eq_right (lt_irrefl k)])
  have h1 := z.realEq
  rw [h.A, h.B, h.I, h.J, h.X, zero_lie, zero_add, Matrix.mul_zero, sub_zero, real_shift] at h1
  have h2 := congrFun₂ h1 ⟨i, hi⟩ ⟨i, hi⟩
  rw [diagonal_apply_eq, Matrix.smul_apply, Matrix.add_apply, diagonal_apply_eq, Matrix.smul_apply,
    one_apply_eq, smul_eq_mul, smul_eq_mul, mul_one] at h2
  have h3 : norms k b u i - norms k b u (i + 1) = 4 * (chainX w x₀ i + c) := by exact_mod_cast h2
  rw [h3, chainX]; ring

/-- The phases can be removed by a diagonal unitary matrix. -/
theorem IsChain.equiv_chainVac {z : Vac (Fin k) Φ w c m} {x₀ : ℝ} {b : ℕ → ℂ} {u : Φ → ℂ}
    (h : IsChain z x₀ b u) (hk : 1 ≤ k) {δ : Φ → ℝ} (hδ : ∀ g, δ g ≠ 0 → x₀ = w + m g)
    (hs : ∑ g, δ g ^ 2 = tail k (x₀ + c) (1 - w) 0)
    (hT : ∀ n, 1 ≤ n → n < k → 0 ≤ tail k (x₀ + c) (1 - w) n) {t : ℂ} (ht : ‖t‖ = 1)
    (hu : ∀ g, t * u g = δ g) : z.Equiv (chainVac hk x₀ δ hδ hs hT) := by
  choose ph hph hph' using fun a : ℂ => RCLike.exists_norm_eq_mul_self a
  let d : ℕ → ℂ := fun n => Nat.rec t (fun n a => a * ph (b n)) n
  have hd : ∀ n, ‖d n‖ = 1 := fun n => by
    induction n with
    | zero => exact ht
    | succ n ih => change ‖d n * ph (b n)‖ = 1; rw [norm_mul, ih, hph, one_mul]
  have hd' : ∀ n, d n * star (d n) = 1 := fun n => by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hd]; simp
  let U : Matrix (Fin k) (Fin k) ℂ := diagonal fun i => d i
  have hU : U ∈ unitaryGroup (Fin k) ℂ := by
    rw [mem_unitaryGroup_iff, star_eq_conjTranspose, diagonal_conjTranspose, diagonal_mul_diagonal,
      ← diagonal_one]
    congr 1; ext i; exact hd' i
  have hUM : ∀ (M : Matrix (Fin k) (Fin k) ℂ) i j, (U * M * Uᴴ) i j = d i * M i j * star (d j) :=
    fun M i j => by rw [diagonal_conjTranspose, mul_diagonal, diagonal_mul]; rfl
  refine ⟨U, hU, ?_, ?_, ?_, ?_, ?_⟩
  · ext i j
    rw [hUM, h.X]
    change diagonal _ i j = _
    rw [diagonal_apply]
    split_ifs with hij
    · subst hij; rw [mul_comm (d i), mul_assoc, hd', mul_one]
    · simp
  · rw [h.A, Matrix.mul_zero, Matrix.zero_mul]; rfl
  · ext i j
    rw [hUM, h.B]
    change shift k (fun n => (√(tail k (x₀ + c) (1 - w) (n + 1)) : ℂ)) i j = _
    simp only [shift, of_apply]
    split_ifs with hij
    · have h1 : ‖b j‖ ^ 2 = tail k (x₀ + c) (1 - w) (j + 1) := by
        have h2 : (j : ℕ) + 1 < k := hij ▸ i.2
        rw [← h.norms_eq hk _ h2.le, norms, ite_eq_right (Nat.succ_ne_zero _), ite_eq_left h2,
          Nat.add_sub_cancel]
      rw [← h1, Real.sqrt_sq (norm_nonneg _), hij]
      change _ = d j * ph (b j) * b j * star (d j)
      have h2 : d j * ph (b j) * b j * star (d j) = d j * star (d j) * (ph (b j) * b j) := by ring
      rw [h2, hd', one_mul, ← hph']; rfl
    · simp
  · ext i g
    rw [h.I, diagonal_mul]
    change firstRow k (fun g => (δ g : ℂ)) i g = _
    simp only [firstRow, of_apply]
    split_ifs with hi
    · rw [hi, ← hu]; rfl
    · simp
  · rw [h.J, Matrix.zero_mul]; rfl

/-- the pairs of eigenvalues of one chain -/
theorem sum_pairs_chain (hk : 1 ≤ k) (hw : 0 < w) (hw' : k * w < 1) (x₀ : ℝ) :
    ∑ i : Fin k, ∑ j : Fin k, (inI (w + (chainX w x₀ i - chainX w x₀ j)) -
      inI (chainX w x₀ i - chainX w x₀ j)) = 1 := by
  have h1 : ∀ i j : Fin k, inI (w + (chainX w x₀ i - chainX w x₀ j)) -
      inI (chainX w x₀ i - chainX w x₀ j) =
        (if i = j then 1 else 0) - if (i : ℕ) = j + 1 then 1 else 0 := fun i j => by
    have h2 : chainX w x₀ i - chainX w x₀ j =
        ((i : ℤ) - (j : ℤ) : ℤ) + (-((i : ℤ) - j) : ℤ) * w := by
      rw [chainX, chainX]; push_cast; ring
    have h3 : |((-((i : ℤ) - j) : ℤ) : ℝ)| + 1 ≤ k := by
      have := i.2; have := j.2
      have h4 : |(-((i : ℤ) - j) : ℤ)| + 1 ≤ k := by
        rw [abs_neg]
        rcases abs_cases ((i : ℤ) - j) with h | h <;> omega
      exact_mod_cast h4
    rw [h2, inI_sub_inI hw _ _ (by nlinarith)]
    congr 1
    · exact if_congr (by rw [Fin.ext_iff]; omega) rfl rfl
    · exact if_congr (by omega) rfl rfl
  simp only [h1, Finset.sum_sub_distrib]
  have h2 : ∑ i : Fin k, ∑ j : Fin k, (if i = j then (1 : ℤ) else 0) = k := by simp
  have h3 : ∑ i : Fin k, ∑ j : Fin k, (if (i : ℕ) = j + 1 then (1 : ℤ) else 0) = k - 1 := by
    rw [Finset.sum_comm]
    have h4 : ∀ j : Fin k, ∑ i : Fin k, (if (i : ℕ) = j + 1 then (1 : ℤ) else 0) =
        if (j : ℕ) + 1 < k then 1 else 0 := fun j => by
      split_ifs with hj
      · rw [Finset.sum_eq_single ⟨j + 1, hj⟩]
        · simp
        · intro i _ hi; exact ite_eq_right fun h => hi (Fin.ext h)
        · simp
      · exact Finset.sum_eq_zero fun i _ => ite_eq_right (by omega)
    simp only [h4]
    rw [Fin.sum_univ_eq_sum_range fun n => if n + 1 < k then (1 : ℤ) else 0]
    obtain ⟨l, rfl⟩ : ∃ l, k = l + 1 := ⟨k - 1, by omega⟩
    rw [Finset.sum_range_succ, ite_eq_right (lt_irrefl _),
      Finset.sum_congr rfl fun n hn => ite_eq_left (by simpa using hn)]
    simp
  rw [h2, h3]; ring

/-- A chain contributes if and only if the exponents of the strings do not lie in `(0,1)`. -/
theorem IsChain.contributes_iff {z : Vac (Fin k) Φ w c m} {x₀ : ℝ} {b : ℕ → ℂ} {u : Φ → ℂ}
    (h : IsChain z x₀ b u) (hk : 1 ≤ k) (hw : 0 < w) (hw' : k * w < 1) :
    z.Contributes ↔ ∀ (i : Fin k) g, inI (w + m g - chainX w x₀ i) = 0 := by
  have h1 := z.numWeights_eq h.X
  rw [sum_pairs_chain hk hw hw'] at h1
  have h2 : ∀ i : Fin k, 0 ≤ ∑ g, inI (w + m g - chainX w x₀ i) := fun i =>
    Finset.sum_nonneg fun g _ => inI_nonneg _
  have h3 : z.Contributes ↔ ∑ i : Fin k, ∑ g, inI (w + m g - chainX w x₀ i) = 0 := by
    rw [Contributes]; omega
  rw [h3, Finset.sum_eq_zero_iff_of_nonneg fun i _ => h2 i]
  refine ⟨fun h4 i g => ?_, fun h4 i _ => Finset.sum_eq_zero fun g _ => h4 i g⟩
  exact (Finset.sum_eq_zero_iff_of_nonneg fun g _ => inI_nonneg _).1 (h4 i (Finset.mem_univ i)) g
    (Finset.mem_univ g)

/-- `H¹(C₀) = 0`, if all entries of `B` below the diagonal are not zero and `I` generates the
weights 0 of the strings. -/
theorem IsChain.h1_zero {z : Vac (Fin k) Φ w c m} {x₀ : ℝ} {b : ℕ → ℂ} {u : Φ → ℂ}
    (h : IsChain z x₀ b u) (hk : 1 ≤ k) (hirr : Irrational w) (hb : ∀ n, n + 1 < k → b n ≠ 0)
    (hI : ∀ v : Φ → ℂ, (∀ g, v g ≠ 0 → x₀ = w + m g) → ∃ t : ℂ, ∀ g, v g = t * u g)
    (hI' : ∀ (i : Fin k) g, (i : ℕ) ≠ 0 → chainX w x₀ i ≠ w + m g)
    (hJ : ∀ (i : Fin k) g, chainX w x₀ i ≠ w + m g - 1) : z.h1 0 = 0 := by
  rw [Vac.h1, Nat.sub_eq_zero_iff_le]
  refine Submodule.finrank_mono ?_
  rintro ⟨⟨p, q⟩, ⟨v, y⟩⟩ ⟨-, hp⟩
  rw [SetLike.mem_coe, z.cplx_diagonal h.X] at hp
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hp
  have hd : ∀ i j : ℕ, chainX w x₀ i - chainX w x₀ j =
      ((i : ℤ) - j : ℤ) + (-((i : ℤ) - j) : ℤ) * w :=
    fun i j => by rw [chainX, chainX]; push_cast; ring
  have hp : p = 0 := by
    ext i j
    by_contra hne
    have h5 : chainX w x₀ i - chainX w x₀ j = w + 0 := h1 i j hne
    rw [hd] at h5
    have := eq_of_irrational (a' := 0) (b' := 1) hirr (h5.trans (by push_cast; ring))
    omega
  have hq : ∀ i j : Fin k, q i j ≠ 0 → (i : ℕ) = j + 1 := fun i j hne => by
    have h5 : chainX w x₀ i - chainX w x₀ j = 1 - w + 0 := h2 i j hne
    rw [hd] at h5
    have := eq_of_irrational (a' := 1) (b' := -1) hirr (h5.trans (by push_cast; ring))
    omega
  have hv : ∀ (i : Fin k) g, v i g ≠ 0 → (i : ℕ) = 0 := fun i g hne => by
    by_contra h0
    exact hI' i g h0 ((h3 i g hne).trans (add_zero _))
  have hy : y = 0 := by
    ext g i
    by_contra hne
    have h5 : -chainX w x₀ i = 1 - w - m g + 0 := h4 g i hne
    exact hJ i g (by linarith)
  obtain ⟨t, ht⟩ := hI (fun g => v ⟨0, hk⟩ g) fun g hne => by
    have h5 : chainX w x₀ (0 : ℕ) = w + m g + 0 := h3 ⟨0, hk⟩ g hne
    rw [chainX] at h5; push_cast at h5; linarith
  let q' : ℕ → ℂ := fun n => if h : n + 1 < k then q ⟨n + 1, h⟩ ⟨n, by omega⟩ else 0
  let ξ : ℕ → ℂ := fun n => Nat.rec t (fun n a => a + q' n / b n) n
  refine ⟨diagonal fun i => ξ i, ?_, ?_⟩
  · rw [SetLike.mem_coe, z.homS_diagonal h.X]
    intro i j hij
    rw [diagonal_apply, ne_eq, ite_eq_right_iff, not_forall] at hij
    obtain ⟨rfl, -⟩ := hij
    exact sub_self _
  · change ((⁅diagonal _, z.A⁆, ⁅diagonal _, z.B⁆), (diagonal _ * z.I, -(z.J * diagonal _))) = _
    rw [h.A, h.B, h.I, h.J, hp, hy, lie_zero, Matrix.zero_mul, neg_zero]
    refine Prod.ext (Prod.ext rfl ?_) (Prod.ext ?_ rfl)
    · ext i j
      change ⁅diagonal _, shift k b⁆ i j = q i j
      rw [Ring.lie_def, Matrix.sub_apply, diagonal_mul, mul_diagonal]
      simp only [shift, of_apply]
      split_ifs with hij
      · have h5 : ξ i = ξ j + q i j / b j := by
          rw [hij]
          change ξ j + q' j / b j = _
          have h6 : q' j = q i j := by
            simp only [q']
            rw [dite_eq_left (hij ▸ i.2)]
            congr 1; exact Fin.ext hij.symm
          rw [h6]
        have h6 := hb j (hij ▸ i.2)
        rw [h5]; field_simp; ring
      · by_contra hne
        exact hij (hq i j fun h0 => hne (by rw [h0]; simp))
    · ext i g
      change ((diagonal fun i : Fin k => ξ i) * firstRow k u) i g = v i g
      rw [diagonal_mul]
      simp only [firstRow, of_apply]
      split_ifs with hi
      · rw [hi]
        change t * u g = v i g
        rw [← ht]; congr 1; exact Fin.ext hi.symm
      · by_contra hne
        exact hi (hv i g fun h0 => hne (by rw [h0, mul_zero]))

end Vac
end Counts
