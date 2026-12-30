/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import LeanWalls.AnyTwo.Cover

/-!
# Walls between any two vacua: the symmetries of the equation on the cover

Context: pure mathematics (an elliptic system on a branched cover of a strip).
Paper: `papers/walls-any-two/walls-any-two.tex`, Section 3, set-up ("The symmetries are compatible
with the monodromy, and map (BC) and (S) to themselves") and the formulas for the data in the proof
of Lemma 3.3 (label `fl`).

* `residual_deck`, `residual_symm₁`, `residual_symm₂`: the difference of both sides of (S) under the
  monodromy and under the two symmetries (iv).
* `coverEq_deck`, `coverEq_symm₁`, `coverEq_symm₂`: the same for the equation in the coordinate `χ`.
  They need no regularity: `du` is any field of linear maps with the symmetries of a derivative.
* `HasSymmetries.coverEq`: if `u` has the monodromy and the symmetries (iv), then `coverEq N ε u du`
  has the symmetries `HasDataSymmetries`. So the map `F` of Theorem 3.1 has its values in
  `dataSpace`, and this is its target.
-/

open Filter Set
open scoped ComplexConjugate Topology

namespace WallAnyTwo

/-! ### The height and the residual -/

section residual

variable {ε η : ℝ} {u ux uη : ℂ × ℂ}

/-- The reflection `η ↦ -η` with exchange of `A` and `B` changes the sign of the height. -/
theorem heightFn_neg (ε η : ℝ) (A B : ℂ) : heightFn ε (-η) B A = -heightFn ε η A B := by
  refine heightFn_eq ?_
  have h1 := heightEq_heightFn (ε := ε) (A := A) (B := B) η
  rw [heightEq] at h1 ⊢
  rw [mul_neg, neg_neg]
  linear_combination -h1

theorem norm_eq_one_of_conj {E : ℂ} (hE : conj E = E⁻¹) (hE0 : E ≠ 0) : ‖E‖ = 1 := by
  have h2 : (‖E‖ : ℂ) ^ 2 = 1 := by rw [← Complex.mul_conj', hE, mul_inv_cancel₀ hE0]
  have h3 : ‖E‖ ^ 2 = 1 := by exact_mod_cast h2
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg E) two_ne_zero).1 h3

/-- The residual under the monodromy `(A, B) ↦ (E A, E⁻¹ B)`, `|E| = 1`. -/
theorem residual_deck {E : ℂ} (hE : conj E = E⁻¹) (hE0 : E ≠ 0) :
    residual ε η (E * u.1, E⁻¹ * u.2) (E * ux.1, E⁻¹ * ux.2) (E * uη.1, E⁻¹ * uη.2) =
      (E * (residual ε η u ux uη).1, E⁻¹ * (residual ε η u ux uη).2) := by
  have h1 := norm_eq_one_of_conj hE hE0
  have h4 : ‖E * u.1‖ = ‖u.1‖ := by rw [norm_mul, h1, one_mul]
  have h5 : ‖E⁻¹ * u.2‖ = ‖u.2‖ := by rw [norm_mul, norm_inv, h1, inv_one, one_mul]
  simp only [residual, heightFn_congr h4 h5, h4, h5, map_mul, map_inv₀, hE, inv_inv]
  refine Prod.ext ?_ ?_ <;> simp only <;> field_simp

/-- The residual under the first symmetry of (iv). -/
theorem residual_symm₁ : residual ε η (conj u.1, conj u.2) (-conj ux.1, -conj ux.2)
    (conj uη.1, conj uη.2) = (conj (residual ε η u ux uη).1, conj (residual ε η u ux uη).2) := by
  have h4 : ‖conj u.1‖ = ‖u.1‖ := Complex.norm_conj _
  have h5 : ‖conj u.2‖ = ‖u.2‖ := Complex.norm_conj _
  simp only [residual, heightFn_congr h4 h5, h4, h5, map_sub, map_add, map_mul, map_div₀, map_pow,
    map_neg, Complex.conj_ofReal, Complex.conj_I, Complex.conj_conj]
  refine Prod.ext ?_ ?_ <;> simp only <;> ring

/-- The residual under the second symmetry of (iv). -/
theorem residual_symm₂ {c : ℂ} (hc : conj c = c⁻¹) (hc0 : c ≠ 0) :
    residual ε (-η) (c⁻¹ * u.2, c * u.1) (c⁻¹ * ux.2, c * ux.1) (-(c⁻¹ * uη.2), -(c * uη.1)) =
      (-(c⁻¹ * (residual ε η u ux uη).2), -(c * (residual ε η u ux uη).1)) := by
  have h1 := norm_eq_one_of_conj hc hc0
  have h4 : ‖c⁻¹ * u.2‖ = ‖u.2‖ := by rw [norm_mul, norm_inv, h1, inv_one, one_mul]
  have h5 : ‖c * u.1‖ = ‖u.1‖ := by rw [norm_mul, h1, one_mul]
  simp only [residual, heightFn_congr h4 h5, heightFn_neg, h4, h5, map_mul, map_inv₀, hc, inv_inv,
    mul_neg, neg_neg, add_right_comm (1 : ℝ) (ε ^ 2 * (‖u.2‖ ^ 2 * _))]
  refine Prod.ext ?_ ?_ <;> simp only <;> field_simp <;> ring

end residual

/-! ### The data -/

section data

variable {N : ℕ} {l η₀ ε : ℝ} {u : ℂ → ℂ × ℂ} {du : ℂ → ℂ →L[ℝ] ℂ × ℂ} {χ : ℂ}

theorem conj_exp_eq_inv {z : ℂ} (hz : conj z = -z) :
    conj (Complex.exp z) = (Complex.exp z)⁻¹ := by
  rw [← Complex.exp_conj, hz, Complex.exp_neg]

/-- The data under the deck group, for any map `u` with "derivative" `du` with the monodromy. -/
theorem coverEq_deck (hN : N ≠ 0)
    (hu : u (Complex.exp (2 * Real.pi * Complex.I / N) * χ) =
      (Complex.exp (2 * Real.pi * l * Complex.I) * (u χ).1,
        Complex.exp (-(2 * Real.pi * l * Complex.I)) * (u χ).2))
    (hdu : ∀ v, du (Complex.exp (2 * Real.pi * Complex.I / N) * χ)
        (Complex.exp (2 * Real.pi * Complex.I / N) * v) =
      (Complex.exp (2 * Real.pi * l * Complex.I) * (du χ v).1,
        Complex.exp (-(2 * Real.pi * l * Complex.I)) * (du χ v).2)) :
    coverEq N ε u du (Complex.exp (2 * Real.pi * Complex.I / N) * χ) =
      (Complex.exp (2 * Real.pi * Complex.I / N) *
          (Complex.exp (2 * Real.pi * l * Complex.I) * (coverEq N ε u du χ).1),
        Complex.exp (2 * Real.pi * Complex.I / N) *
          (Complex.exp (-(2 * Real.pi * l * Complex.I)) * (coverEq N ε u du χ).2)) := by
  have hr0 := Complex.exp_ne_zero (2 * Real.pi * Complex.I / N)
  have hE0 := Complex.exp_ne_zero (2 * Real.pi * l * Complex.I)
  have hr : conj (Complex.exp (2 * Real.pi * Complex.I / N)) = _ := conj_exp_eq_inv (by
    simp [map_ofNat, neg_div])
  have hE : conj (Complex.exp (2 * Real.pi * l * Complex.I)) = _ := conj_exp_eq_inv (by
    simp [map_ofNat])
  have hrN := deck_pow hN 1
  have hpow := deck_pow hN χ
  rw [Complex.exp_neg] at hu hdu ⊢
  generalize Complex.exp (2 * Real.pi * Complex.I / N) = r at *
  generalize Complex.exp (2 * Real.pi * l * Complex.I) = E at *
  have h1 : r ^ (N - 1) = r⁻¹ := by
    refine eq_inv_of_mul_eq_one_left ?_
    rw [← pow_succ, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 hN)]
    simpa using hrN
  have hj : (N * (r * χ) ^ (N - 1) : ℂ) = r⁻¹ * (N * χ ^ (N - 1)) := by
    rw [mul_pow, h1]
    ring
  have h2 := hdu (N * χ ^ (N - 1) : ℂ)⁻¹
  have h3 := hdu (Complex.I * (N * χ ^ (N - 1) : ℂ)⁻¹)
  simp only [coverEq, hj, hpow, mul_inv r⁻¹, inv_inv, mul_left_comm Complex.I r, h2, h3, hu,
    residual_deck hE hE0, map_mul conj r⁻¹, map_mul conj E, map_mul conj E⁻¹, map_inv₀, hr, hE]
  refine Prod.ext ?_ ?_ <;> simp only <;> ring

theorem coverEq_symm₁ (hN : N ≠ 0)
    (hu : u (Complex.exp (Real.pi * Complex.I / N) * conj χ) = (conj (u χ).1, conj (u χ).2))
    (hdu : ∀ v, du (Complex.exp (Real.pi * Complex.I / N) * conj χ)
      (Complex.exp (Real.pi * Complex.I / N) * conj v) = (conj (du χ v).1, conj (du χ v).2)) :
    coverEq N ε u du (Complex.exp (Real.pi * Complex.I / N) * conj χ) =
      (Complex.exp (Real.pi * Complex.I / N) * conj (coverEq N ε u du χ).1,
        Complex.exp (Real.pi * Complex.I / N) * conj (coverEq N ε u du χ).2) := by
  have hr0 := Complex.exp_ne_zero (Real.pi * Complex.I / N)
  have hr : conj (Complex.exp (Real.pi * Complex.I / N)) = _ := conj_exp_eq_inv (by
    simp [neg_div])
  have hrN := symm_pow hN 1
  have hpow := symm_pow hN χ
  generalize Complex.exp (Real.pi * Complex.I / N) = r at *
  have h1 : r ^ (N - 1) = -r⁻¹ := by
    rw [← neg_eq_iff_eq_neg]
    refine eq_inv_of_mul_eq_one_left ?_
    rw [neg_mul, ← pow_succ, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 hN)]
    simpa [neg_eq_iff_eq_neg] using hrN
  have hj : (N * (r * conj χ) ^ (N - 1) : ℂ) = -(r⁻¹ * conj (N * χ ^ (N - 1) : ℂ)) := by
    rw [mul_pow, h1, map_mul, map_pow, Complex.conj_natCast]
    ring
  have h2 := hdu (-(N * χ ^ (N - 1) : ℂ)⁻¹)
  have h3 := hdu (Complex.I * (N * χ ^ (N - 1) : ℂ)⁻¹)
  have h4 : (-(r⁻¹ * conj (N * χ ^ (N - 1) : ℂ)))⁻¹ = r * conj (-(N * χ ^ (N - 1) : ℂ)⁻¹) := by
    rw [inv_neg, mul_inv, inv_inv, map_neg, map_inv₀, mul_neg]
  have h5 : Complex.I * (r * conj (-(N * χ ^ (N - 1) : ℂ)⁻¹)) =
      r * conj (Complex.I * (N * χ ^ (N - 1) : ℂ)⁻¹) := by
    rw [map_neg, map_mul, Complex.conj_I]
    ring
  have h6 : (-conj (χ ^ N)).im = (χ ^ N).im := by rw [Complex.neg_im, Complex.conj_im, neg_neg]
  rw [map_neg (du χ), Prod.fst_neg, Prod.snd_neg, map_neg conj (du χ _).1,
    map_neg conj (du χ _).2] at h2
  simp only [coverEq, hj, hpow, h4, h5, h6, h2, h3, hu, residual_symm₁]
  simp only [map_mul, map_neg, map_inv₀, hr, inv_inv, Complex.conj_conj, map_add, map_sub,
    map_div₀, Complex.conj_I, map_ofNat]
  refine Prod.ext ?_ ?_ <;> simp only <;> ring

theorem coverEq_symm₂ (hu : u (conj χ) = (Complex.exp (-(Real.pi * l * Complex.I)) * (u χ).2,
      Complex.exp (Real.pi * l * Complex.I) * (u χ).1))
    (hdu : ∀ v, du (conj χ) (conj v) = (Complex.exp (-(Real.pi * l * Complex.I)) * (du χ v).2,
      Complex.exp (Real.pi * l * Complex.I) * (du χ v).1)) :
    coverEq N ε u du (conj χ) =
      (Complex.exp (-(Real.pi * l * Complex.I)) * conj (coverEq N ε u du χ).1,
        -(Complex.exp (Real.pi * l * Complex.I) * conj (coverEq N ε u du χ).2)) := by
  have hc0 := Complex.exp_ne_zero (Real.pi * l * Complex.I)
  have hc : conj (Complex.exp (Real.pi * l * Complex.I)) = _ := conj_exp_eq_inv (by simp)
  rw [Complex.exp_neg] at hu hdu ⊢
  generalize Complex.exp (Real.pi * l * Complex.I) = c at *
  have hj : (N * conj χ ^ (N - 1) : ℂ) = conj (N * χ ^ (N - 1) : ℂ) := by simp
  have h1 : (conj χ ^ N).im = -(χ ^ N).im := by rw [← map_pow, Complex.conj_im]
  have h2 := hdu (N * χ ^ (N - 1) : ℂ)⁻¹
  have h3 := hdu (-(Complex.I * (N * χ ^ (N - 1) : ℂ)⁻¹))
  have h4 : Complex.I * conj (N * χ ^ (N - 1) : ℂ)⁻¹ =
      conj (-(Complex.I * (N * χ ^ (N - 1) : ℂ)⁻¹)) := by
    rw [map_neg, map_mul, Complex.conj_I, neg_mul, neg_neg]
  rw [map_neg (du χ), Prod.fst_neg, Prod.snd_neg, mul_neg, mul_neg] at h3
  simp only [coverEq, hj, h1, ← map_inv₀ conj, h4, h2, h3, hu, residual_symm₂ hc hc0]
  simp only [map_mul, map_neg, map_inv₀, hc, inv_inv, Complex.conj_conj, map_add, map_sub, map_div₀,
    Complex.conj_I, map_ofNat]
  refine Prod.ext ?_ ?_ <;> simp only <;> ring

/-- Multiplication by a complex number `c ≠ 0`, as a real linear isomorphism. -/
noncomputable def mulEquiv (c : ℂ) (hc : c ≠ 0) : ℂ ≃L[ℝ] ℂ :=
  ContinuousLinearEquiv.smulLeft (Units.mk0 c hc)

theorem mulEquiv_apply (c : ℂ) (hc : c ≠ 0) (z : ℂ) : mulEquiv c hc z = c * z := rfl

/-- The derivative of a map with a symmetry `u ∘ σ = S ∘ u`. -/
theorem fderiv_of_symm {σ : ℂ ≃L[ℝ] ℂ} {S : (ℂ × ℂ) ≃L[ℝ] (ℂ × ℂ)}
    (h : (fun χ => u (σ χ)) =ᶠ[𝓝 χ] fun χ => S (u χ)) (v : ℂ) :
    fderiv ℝ u (σ χ) (σ v) = S (fderiv ℝ u χ v) :=
  congrArg (fun L : ℂ →L[ℝ] ℂ × ℂ => L v)
    ((σ.comp_right_fderiv (f := u) (x := χ)).symm.trans (h.fderiv_eq.trans S.comp_fderiv))

/-- Both sides of the equation, for a map with the monodromy and the symmetries (iv), have the
symmetries of `dataSpace`. -/
theorem HasSymmetries.coverEq (hN : N ≠ 0) {cA cB : ℂ} (hu : HasSymmetries N l η₀ cA cB u)
    (ε : ℝ) : HasDataSymmetries N l (interior (cover N η₀)) (coverEq N ε u (fderiv ℝ u)) := by
  have hmem {χ : ℂ} (hχ : χ ∈ interior (cover N η₀)) : ∀ᶠ χ' in 𝓝 χ, χ' ∈ cover N η₀ :=
    mem_of_superset (isOpen_interior.mem_nhds hχ) interior_subset
  constructor <;> intro χ hχ
  · refine coverEq_deck hN (hu.deck χ (interior_subset hχ)) (fderiv_of_symm
      (σ := mulEquiv _ (Complex.exp_ne_zero _)) (S := (mulEquiv _ (Complex.exp_ne_zero _)).prodCongr
        (mulEquiv _ (Complex.exp_ne_zero _))) ?_)
    filter_upwards [hmem hχ] with χ' h using hu.deck χ' h
  · refine coverEq_symm₁ hN (hu.symm₁ χ (interior_subset hχ)) (fderiv_of_symm
      (σ := Complex.conjCLE.trans (mulEquiv _ (Complex.exp_ne_zero _)))
      (S := Complex.conjCLE.prodCongr Complex.conjCLE) ?_)
    filter_upwards [hmem hχ] with χ' h using hu.symm₁ χ' h
  · refine coverEq_symm₂ (hu.symm₂ χ (interior_subset hχ)) (fderiv_of_symm (σ := Complex.conjCLE)
      (S := (ContinuousLinearEquiv.prodComm ℝ ℂ ℂ).trans
        ((mulEquiv _ (Complex.exp_ne_zero _)).prodCongr (mulEquiv _ (Complex.exp_ne_zero _)))) ?_)
    filter_upwards [hmem hχ] with χ' h using hu.symm₂ χ' h

/-- An example: the reference map for the walls with `l = k / n`. -/
example {n k : ℕ} (hk : 0 < k) (hkn : 2 * k < n) (ε : ℝ) : ∃ u,
    IsReference (n / n.gcd k) (k / n) 1 u ∧
      HasDataSymmetries (n / n.gcd k) (k / n) (interior (cover (n / n.gcd k) 1))
        (coverEq (n / n.gcd k) ε u (fderiv ℝ u)) := by
  obtain ⟨u, hu⟩ := exists_isReference hk hkn one_pos
  have hn : 0 < n := by omega
  exact ⟨u, hu, hu.symm.coverEq (Nat.div_pos (Nat.le_of_dvd hn (n.gcd_dvd_left k))
    (Nat.gcd_pos_of_pos_left k hn)).ne' ε⟩

end data

end WallAnyTwo
