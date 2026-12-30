import LeanCounts.Orientifold.Spectrum
/-! # Frames of basis vectors

Context: pure mathematics (matrices, linear algebra). Nothing here concerns cryptography or
security.

Source: `papers/orientifold/orientifold.tex`, Section 4: the subspace `V` in the cases (2)
and (3) is spanned by eigenvectors of `X`.

* `pick`: the matrix whose columns are basis vectors times phases; `isFrame_pick`: a frame.
* `Vac.exists_dbl_pick`: a solution in such a frame.
* `exists_phases`: phases that make the entries of a chain and of one string positive. -/

open Matrix Counts.Vac

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 100] LieAlgebra.ofAssociativeAlgebra

namespace Counts
namespace Orientifold

variable {E F Φ : Type} [Fintype E] [DecidableEq E] [Fintype F] [DecidableEq F] [Fintype Φ]
  [DecidableEq Φ]

theorem star_mul_of_norm {a : ℂ} (h : ‖a‖ = 1) : star a * a = 1 := by
  rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, h]; simp

/-! ### Frames of basis vectors -/

/-- the matrix with the columns `d j` times the basis vector `e j` -/
def pick (e : F → E) (d : F → ℂ) : Matrix E F ℂ := of fun i j => if i = e j then d j else 0

section
variable {e : F → E} {d : F → ℂ}

omit [Fintype F] [DecidableEq F] in
theorem mul_pick {ι : Type*} (M : Matrix ι E ℂ) (i : ι) (j : F) :
    (M * pick e d) i j = M i (e j) * d j := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (e j)]
  · simp [pick]
  · intro b _ hb; simp [pick, hb]
  · simp

omit [Fintype F] [DecidableEq F] in
theorem pick_conjTranspose_mul {ι : Type*} (M : Matrix E ι ℂ) (i : F) (j : ι) :
    ((pick e d)ᴴ * M) i j = star (d i) * M (e i) j := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (e i)]
  · simp [pick]
  · intro b _ hb; simp [pick, hb]
  · simp

variable (he : Function.Injective e) (hd : ∀ i, ‖d i‖ = 1)

include he hd in
theorem pick_iso : (pick e d)ᴴ * pick e d = 1 := by
  ext i j
  rw [pick_conjTranspose_mul, Matrix.one_apply]
  by_cases h : i = j
  · rw [ite_eq_left h, h, pick, of_apply, ite_eq_left rfl, star_mul_of_norm (hd _)]
  · rw [ite_eq_right h, pick, of_apply, ite_eq_right fun h' => h (he h'), mul_zero]

include he hd in
theorem pick_mul_conjTranspose [DecidablePred (· ∈ Set.range e)] :
    pick e d * (pick e d)ᴴ = diagonal fun i => if i ∈ Set.range e then 1 else 0 := by
  ext i j
  rw [Matrix.mul_apply, diagonal_apply]
  simp only [conjTranspose_apply, pick, of_apply]
  by_cases hi : i ∈ Set.range e
  · obtain ⟨l, rfl⟩ := hi
    rw [Finset.sum_eq_single l]
    · by_cases h : e l = j
      · subst h
        rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_left ⟨l, rfl⟩, mul_comm,
          star_mul_of_norm (hd _)]
      · rw [ite_eq_right (c := j = e l) fun h' => h h'.symm, star_zero, mul_zero, ite_eq_right h]
    · intro b _ hb
      rw [ite_eq_right fun h => hb (he h.symm), zero_mul]
    · simp
  · rw [Finset.sum_eq_zero fun l _ => by rw [ite_eq_right fun h => hi ⟨l, h.symm⟩, zero_mul],
      ite_eq_right hi, ite_self]

/-- Basis vectors give a frame if the form pairs the chosen and the other basis vectors. -/
theorem isFrame_pick {K : Kind} {g : Matrix E E ℂ} {η : Matrix Φ Φ ℂ} {ν : Φ → ℝ}
    (hF : Forms K g η ν) (he : Function.Injective e) (hd : ∀ i, ‖d i‖ = 1)
    (hg : ∀ i j, g i j ≠ 0 → (i ∈ Set.range e ↔ j ∉ Set.range e)) : IsFrame g (pick e d) := by
  classical
  refine ⟨pick_iso he hd, ?_, ?_⟩
  · ext i j
    rw [mul_pick, Matrix.zero_apply]
    have h1 : ((pick e d)ᵀ * g) i (e j) = d i * g (e i) (e j) := by
      rw [Matrix.mul_apply, Finset.sum_eq_single (e i)]
      · simp [pick]
      · intro b _ hb; simp [pick, hb]
      · simp
    by_cases h : g (e i) (e j) = 0
    · rw [h1, h]; ring
    · exact absurd ⟨j, rfl⟩ ((hg _ _ h).1 ⟨i, rfl⟩)
  · rw [pick_mul_conjTranspose he hd, diagonal_transpose]
    have h1 : (diagonal fun i => if i ∈ Set.range e then (1 : ℂ) else 0) * g =
        g * diagonal fun i => if i ∈ Set.range e then (0 : ℂ) else 1 := by
      ext i j
      rw [diagonal_mul, mul_diagonal]
      by_cases h : g i j = 0
      · rw [h]; ring
      · have := hg i j h
        by_cases hj : j ∈ Set.range e
        · rw [ite_eq_right fun hi => this.1 hi hj, ite_eq_left hj]; ring
        · rw [ite_eq_left (this.2 hj), ite_eq_right hj]; ring
    rw [Matrix.mul_assoc, h1, ← Matrix.mul_assoc, hF.g_unit, Matrix.one_mul, diagonal_add,
      ← diagonal_one]
    congr 1; ext i; split_ifs <;> simp

end

namespace Vac
variable {g : Matrix E E ℂ} {η : Matrix Φ Φ ℂ} {w : ℝ} {ν : Φ → ℝ} {K : Kind}
  {z : Vac g η w ν} {x : E → ℝ}

/-- A solution in the frame of the basis vectors `e i`, with phases `d i`. -/
theorem exists_dbl_pick (hF : Forms K g η ν) (hX : z.X = diagonal fun i => (x i : ℂ)) {e : F → E}
    {d : F → ℂ} (he : Function.Injective e) (hd : ∀ i, ‖d i‖ = 1) {y : F → ℝ}
    (hy : ∀ i, x (e i) = y i) (hg : ∀ i j, g i j ≠ 0 → (i ∈ Set.range e ↔ j ∉ Set.range e))
    (hB : ∀ i j, z.B i j ≠ 0 → (i ∈ Set.range e ↔ j ∈ Set.range e))
    (hA : ∀ i j, z.A i j ≠ 0 → j ∉ Set.range e) (hI : ∀ i a, z.I i a ≠ 0 → i ∈ Set.range e) :
    ∃ (α : Matrix F F ℂ) (hh : IsHalf K η w ν y
        (of fun i j => star (d i) * z.B (e i) (e j) * d j) α
        (of fun i a => star (d i) * z.I (e i) a)) (T : Matrix E (F ⊕ F) ℂ), z.Iso T (dbl hh) := by
  have hfr := isFrame_pick hF he hd hg
  have hph : ∀ l, d l * star (d l) = 1 := fun l => by rw [mul_comm, star_mul_of_norm (hd _)]
  have hX' : z.X * pick e d = pick e d * diagonal fun i => (y i : ℂ) := by
    ext i j
    rw [mul_pick, mul_diagonal, hX, diagonal_apply, pick, of_apply]
    split_ifs with h
    · rw [h, hy]; ring
    · ring
  have hB₁ : z.B * pick e d = pick e d * of fun i j => star (d i) * z.B (e i) (e j) * d j := by
    ext i j
    rw [mul_pick, Matrix.mul_apply]
    by_cases hi : i ∈ Set.range e
    · obtain ⟨l, rfl⟩ := hi
      rw [Finset.sum_eq_single l]
      · simp only [pick, of_apply, ite_true]
        rw [← mul_assoc, ← mul_assoc, hph, one_mul]
      · intro b _ hb'
        rw [pick, of_apply, ite_eq_right fun h => hb' (he h.symm), zero_mul]
      · simp
    · rw [Finset.sum_eq_zero fun l _ => by
        rw [pick, of_apply, ite_eq_right fun h => hi ⟨l, h.symm⟩, zero_mul]]
      by_cases h : z.B i (e j) = 0
      · rw [h, zero_mul]
      · exact absurd ((hB _ _ h).2 ⟨j, rfl⟩) hi
  have hB₂ : (pick e d)ᴴ * z.B =
      (of fun i j => star (d i) * z.B (e i) (e j) * d j) * (pick e d)ᴴ := by
    ext i j
    rw [pick_conjTranspose_mul, Matrix.mul_apply]
    by_cases hj : j ∈ Set.range e
    · obtain ⟨l, rfl⟩ := hj
      rw [Finset.sum_eq_single l]
      · simp only [pick, of_apply, conjTranspose_apply, ite_true]
        rw [mul_assoc, hph, mul_one]
      · intro b _ hb'
        rw [conjTranspose_apply, pick, of_apply, of_apply, ite_eq_right fun h => hb' (he h.symm),
          star_zero, mul_zero]
      · simp
    · rw [Finset.sum_eq_zero fun l _ => by
        rw [conjTranspose_apply, pick, of_apply, of_apply, ite_eq_right fun h => hj ⟨l, h.symm⟩,
          star_zero, mul_zero]]
      by_cases h : z.B (e i) j = 0
      · rw [h, mul_zero]
      · exact absurd ((hB _ _ h).1 ⟨i, rfl⟩) hj
  have hA' : z.A * pick e d = 0 := by
    ext i j
    rw [mul_pick, Matrix.zero_apply]
    by_cases h : z.A i (e j) = 0
    · rw [h, zero_mul]
    · exact absurd ⟨j, rfl⟩ (hA _ _ h)
  have hI' : z.I = pick e d * of fun i a => star (d i) * z.I (e i) a := by
    ext i a
    rw [Matrix.mul_apply]
    by_cases hi : i ∈ Set.range e
    · obtain ⟨l, rfl⟩ := hi
      rw [Finset.sum_eq_single l]
      · simp only [pick, of_apply, ite_true]
        rw [← mul_assoc, hph, one_mul]
      · intro b _ hb'
        rw [pick, of_apply, ite_eq_right fun h => hb' (he h.symm), zero_mul]
      · simp
    · rw [Finset.sum_eq_zero fun l _ => by
        rw [pick, of_apply, ite_eq_right fun h => hi ⟨l, h.symm⟩, zero_mul]]
      by_contra h
      exact hi (hI _ _ h)
  obtain ⟨hh, h⟩ := hfr.exists_dbl hF z hX' hB₁ hB₂ hA' hI'
  exact ⟨_, hh, _, h⟩

end Vac

/-- Phases that make the entries of a chain and one string positive. -/
theorem exists_phases (β : ℕ → ℂ) (c : ℂ) (r : ℕ) : ∃ d : ℕ → ℂ, (∀ i, ‖d i‖ = 1) ∧
    star (d r) * c = ‖c‖ ∧ ∀ j, star (d (j + 1)) * β j * d j = ‖β j‖ := by
  let ph : ℂ → ℂ := fun c => if c = 0 then 1 else c / ‖c‖
  have h1 : ∀ c, ‖ph c‖ = 1 := fun c => by
    simp only [ph]; split_ifs with h
    · simp
    · rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 h)]
  have h2 : ∀ c, star (ph c) * c = ‖c‖ := fun c => by
    simp only [ph]; split_ifs with h
    · simp [h]
    · have h3 : (‖c‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 h
      have h4 : star (‖c‖ : ℂ) = ‖c‖ := Complex.conj_ofReal _
      rw [star_div₀, h4, div_mul_eq_mul_div, mul_comm, Complex.star_def, Complex.mul_conj,
        Complex.normSq_eq_norm_sq]
      push_cast; field_simp
  let d₀ : ℕ → ℂ := fun i => Nat.rec 1 (fun j d => ph (β j) * d) i
  have hd : ∀ j, d₀ (j + 1) = ph (β j) * d₀ j := fun j => rfl
  have h3 : ∀ i, ‖d₀ i‖ = 1 := fun i => by
    induction i with
    | zero => exact norm_one
    | succ i ih => rw [hd, norm_mul, h1, ih, one_mul]
  have h4 : ∀ i, star (d₀ i) * d₀ i = 1 := fun i => star_mul_of_norm (h3 i)
  let μ := ph (star (d₀ r) * c)
  have hμ : star μ * μ = 1 := star_mul_of_norm (h1 _)
  refine ⟨fun i => d₀ i * μ, fun i => by rw [norm_mul, h3, h1, one_mul], ?_, fun j => ?_⟩
  · rw [star_mul', mul_comm (star _), mul_assoc, h2, norm_mul, norm_star, h3, one_mul]
  · rw [star_mul', hd, star_mul']
    calc star (ph (β j)) * star (d₀ j) * star μ * β j * (d₀ j * μ) =
          (star (ph (β j)) * β j) * (star (d₀ j) * d₀ j) * (star μ * μ) := by ring
      _ = _ := by rw [h2, h4, hμ, mul_one, mul_one]

end Orientifold
end Counts
