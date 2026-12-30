/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Three walls that meet: the form `q_ε` at the outer end is monotone in the slope

Context: pure mathematics (Clifford multiplication on `ℂ²`, a quadratic form on fields over a
torus). Paper: `papers/junction/junction.tex`, formulas (cliff), (conf), (psi2), (Sig), (kin),
(qeps) and Lemma 4.4 (label `l:mono`).

* `cliff`: the Clifford multiplication; `cliff_cliff`, `cliff_skew`: its relations.
* `IsProfile n m ψ λ`: the conformal map `n` to the sphere and the profile `ψ`.
* `kin_eq`: formula (kin), `⟨G_ε⁻¹ Σ w, Σ w⟩ = |(∂̄w)_{Π^⊥}|² + m² / (m² + ε² b) |(∂̄w)_Π|²`.
* `admissible_eq`: the set of the admissible `w` does not depend on the slope.
* `lemma_4_4`: the inequality at the slope `ε₀` implies the inequality at every slope `ε ≤ ε₀`.
* `integrable_of_contDiff`, `MonotoneExample.monotone`: an example in which all hypotheses are
  verified: `n` the inverse of the stereographic projection, `ψ = u ∘ n` with the linear solution
  `u = (h, -x)` of `𝒟 u = 0`, `λ = 1`, and all displacements of class `C¹`.

What is assumed in `lemma_4_4`: the integrability of the four functions which occur (`hint`). In the
paper this is not mentioned. It is proved here if `m` and `χ` have no zeros
(`integrable_of_contDiff`). In the paper `m` has three zeros, the cores.

Differences to the paper.
* `IsProfile` contains only what is used: `|n| = 1`, `|n₁| = |n₂| = m`, `n₁ ⊥ n₂`, the relation
  `c(n₂) = -J c(n₁)` (that is `n₁ × n₂ = -m² n`), and (psi2). The fields are not assumed to be
  periodic; the integrals are over a cell of a lattice.
* The functional `H` is any function of `w`, not only a quadratic form.
* The class of the displacements is any set `S` of pairs `(ν_h, ν_v)` that is stable under
  `ν_h ↦ r ν_h`. This is what the proof uses.
* `0 ≤ k` is not needed.
-/

open Set MeasureTheory
open scoped InnerProductSpace

namespace Junction

/-! ### A skew map that exchanges a plane with its complement -/

section exchange

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {J c : E →ₗ[ℝ] E} {m : ℝ}
  {χ : E}

theorem inner_self_eq_zero_of_skew {T : E →ₗ[ℝ] E} (hT : ∀ u v, ⟪T u, v⟫_ℝ = -⟪u, T v⟫_ℝ) (u : E) :
    ⟪T u, u⟫_ℝ = 0 := by
  have h1 := hT u u
  rw [real_inner_comm] at h1
  linarith [real_inner_comm (T u) u]

variable (hJ : ∀ u, J (J u) = -u) (hc : ∀ u, c (c u) = -(m ^ 2) • u) (hJc : ∀ u, J (c u) = -c (J u))
  (hJs : ∀ u v, ⟪J u, v⟫_ℝ = -⟪u, J v⟫_ℝ) (hcs : ∀ u v, ⟪c u, v⟫_ℝ = -⟪u, c v⟫_ℝ)

include hJ hc hJs hcs in
theorem norm_sq_exchange (u : E) : ‖J (c u)‖ ^ 2 = m ^ 2 * ‖u‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, hJs, hJ, inner_neg_right, neg_neg, hcs, hc,
    real_inner_smul_right, real_inner_self_eq_norm_sq]
  ring

include hJ hJc hJs hcs in
/-- `J c` maps the plane `span (χ, J χ)` to its complement. -/
theorem exchange_mem_orthogonal {u : E} (hu : u ∈ Submodule.span ℝ {χ, J χ}) :
    J (c u) ∈ (Submodule.span ℝ {χ, J χ})ᗮ := by
  have h1 : ⟪c χ, χ⟫_ℝ = 0 := inner_self_eq_zero_of_skew hcs χ
  have h2 : ⟪J (c χ), χ⟫_ℝ = 0 := by
    refine inner_self_eq_zero_of_skew (T := J ∘ₗ c) (fun u v => ?_) χ
    rw [LinearMap.comp_apply, hJs, hcs, neg_neg, LinearMap.comp_apply, hJc, inner_neg_right,
      neg_neg]
  have h3 : ⟪c χ, J χ⟫_ℝ = 0 := by
    have h4 := hJs (c χ) χ
    rw [h2] at h4
    linarith
  have h5 : J (c (J χ)) = c χ := by
    have h6 := hJc (c χ)
    have h7 := congrArg J (hJc χ)
    rw [hJ, map_neg] at h7
    exact (neg_injective h7).symm
  rw [Submodule.mem_orthogonal']
  intro v hv
  obtain ⟨r, s, rfl⟩ := Submodule.mem_span_pair.1 hu
  obtain ⟨r', s', rfl⟩ := Submodule.mem_span_pair.1 hv
  have h8 : ⟪J (c χ), J χ⟫_ℝ = 0 := by rw [hJs, hJ, inner_neg_right, h1, neg_zero, neg_zero]
  simp only [map_add, map_smul, h5, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, h1, h2, h3, h8, mul_zero, add_zero]

include hJ hc hJc hJs hcs in
/-- In dimension four `J c` maps the complement to the plane. -/
theorem exchange_mem [FiniteDimensional ℝ E] (hE : Module.finrank ℝ E = 4) (hm : m ≠ 0)
    (hχ : χ ≠ 0) {u : E} (hu : u ∈ (Submodule.span ℝ {χ, J χ})ᗮ) :
    J (c u) ∈ Submodule.span ℝ {χ, J χ} := by
  set K := Submodule.span ℝ {χ, J χ} with hK
  have hJχ : ⟪χ, J χ⟫_ℝ = 0 := by
    rw [real_inner_comm]
    exact inner_self_eq_zero_of_skew hJs χ
  have hJ0 : J χ ≠ 0 := fun h => hχ (by simpa [h] using hJ χ)
  -- the plane and its complement have dimension 2
  have h1 : Module.finrank ℝ K = 2 := by
    have h2 : LinearIndependent ℝ ![χ, J χ] := by
      refine linearIndependent_of_ne_zero_of_inner_eq_zero (fun i => ?_) (fun i j hij => ?_)
      · fin_cases i
        exacts [hχ, hJ0]
      · fin_cases i <;> fin_cases j
        exacts [(hij rfl).elim, hJχ, (real_inner_comm _ _).trans hJχ, (hij rfl).elim]
    have h3 := finrank_span_eq_card h2
    have h4 : range ![χ, J χ] = {χ, J χ} := by
      rw [Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, union_empty]
      rfl
    rwa [h4, Fintype.card_fin] at h3
  have h2 : Module.finrank ℝ Kᗮ = 2 := by
    have := K.finrank_add_finrank_orthogonal
    omega
  -- `J c` is injective, so it maps the plane onto the complement
  have h3 (v : E) : J (c (J (c v))) = -(m ^ 2) • v := by
    rw [hJc (J (c v)), hJ, map_neg, neg_neg, hc]
  have h4 : Function.Injective (J ∘ₗ c) := by
    intro v w hvw
    have h5 : J (c (J (c v))) = J (c (J (c w))) := congrArg (fun x => J (c x)) hvw
    rw [h3, h3] at h5
    exact smul_right_injective E (neg_ne_zero.2 (pow_ne_zero 2 hm)) h5
  have h5 : K.map (J ∘ₗ c) = Kᗮ := by
    refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
    · rintro _ ⟨v, hv, rfl⟩
      exact exchange_mem_orthogonal hJ hJc hJs hcs hv
    · rw [h2, ← h1]
      exact (Submodule.equivMapOfInjective _ h4 K).finrank_eq.symm
  rw [← h5] at hu
  obtain ⟨v, hv, rfl⟩ := hu
  rw [LinearMap.comp_apply, h3]
  exact K.smul_mem _ hv

include hJ hc hJc hJs hcs in
/-- The quadratic form of the inverse of `m² + e pr_{K^⊥}`, `K = span (χ, J χ)`, on the vector
`J c D`. -/
theorem kin_abstract [FiniteDimensional ℝ E] (hE : Module.finrank ℝ E = 4) (hm : m ≠ 0) {e : ℝ}
    (he : 0 ≤ e) (he0 : χ = 0 → e = 0) {D y : E}
    (hy : m ^ 2 • y + e • (Submodule.span ℝ {χ, J χ})ᗮ.starProjection y = -J (c D)) :
    ⟪y, -J (c D)⟫_ℝ = ‖(Submodule.span ℝ {χ, J χ})ᗮ.starProjection D‖ ^ 2 +
      m ^ 2 / (m ^ 2 + e) * ‖(Submodule.span ℝ {χ, J χ}).starProjection D‖ ^ 2 := by
  have hm2 : 0 < m ^ 2 := by positivity
  have hme : 0 < m ^ 2 + e := by linarith
  have hn := norm_sq_exchange hJ hc hJs hcs
  by_cases hχ : χ = 0
  · rw [he0 hχ, zero_smul, add_zero] at hy
    subst hχ
    have h1 : Submodule.span ℝ {(0 : E), J 0} = ⊥ := by simp
    rw [h1]
    have h2 : m ^ 2 * ⟪y, -J (c D)⟫_ℝ = m ^ 2 * ‖D‖ ^ 2 := by
      rw [← real_inner_smul_left, hy, real_inner_self_eq_norm_sq, norm_neg, hn]
    have h3 : (⊤ : Submodule ℝ E).starProjection D = D :=
      Submodule.starProjection_eq_self_iff.2 Submodule.mem_top
    simpa [h3] using mul_left_cancel₀ hm2.ne' h2
  · set K := Submodule.span ℝ {χ, J χ} with hK
    have h1 : J (c (K.starProjection D)) ∈ Kᗮ :=
      exchange_mem_orthogonal hJ hJc hJs hcs (K.starProjection_apply_mem D)
    have h2 : J (c (Kᗮ.starProjection D)) ∈ K :=
      exchange_mem hJ hc hJc hJs hcs hE hm hχ (Kᗮ.starProjection_apply_mem D)
    have h3 : J (c D) = J (c (K.starProjection D)) + J (c (Kᗮ.starProjection D)) := by
      rw [← map_add, ← map_add, K.starProjection_add_starProjection_orthogonal]
    have hnA := hn (K.starProjection D)
    have hnB := hn (Kᗮ.starProjection D)
    rw [h3] at hy ⊢
    set A' := J (c (K.starProjection D))
    set B' := J (c (Kᗮ.starProjection D))
    have h4 : ⟪A', B'⟫_ℝ = 0 := Submodule.inner_left_of_mem_orthogonal h2 h1
    have h5 : (m ^ 2 + e) * ⟪y, A'⟫_ℝ = -‖A'‖ ^ 2 := by
      have h6 := congrArg (fun x => ⟪x, A'⟫_ℝ) hy
      simp only [inner_add_left, real_inner_smul_left, inner_neg_left,
        Kᗮ.inner_starProjection_left_eq_right, Submodule.starProjection_eq_self_iff.2 h1,
        real_inner_self_eq_norm_sq] at h6
      rw [real_inner_comm A' B', h4] at h6
      linarith
    have h7 : m ^ 2 * ⟪y, B'⟫_ℝ = -‖B'‖ ^ 2 := by
      have h6 := congrArg (fun x => ⟪x, B'⟫_ℝ) hy
      have h8 : ⟪Kᗮ.starProjection y, B'⟫_ℝ = 0 :=
        Submodule.inner_left_of_mem_orthogonal h2 (Kᗮ.starProjection_apply_mem y)
      simp only [inner_add_left, real_inner_smul_left, inner_neg_left, h8, h4,
        real_inner_self_eq_norm_sq] at h6
      linarith
    rw [hnA] at h5
    rw [hnB] at h7
    rw [inner_neg_right, inner_add_right]
    have h9 : ⟪y, A'⟫_ℝ = -(m ^ 2 / (m ^ 2 + e) * ‖K.starProjection D‖ ^ 2) := by
      field_simp
      linarith
    have h10 : ⟪y, B'⟫_ℝ = -‖Kᗮ.starProjection D‖ ^ 2 :=
      mul_left_cancel₀ hm2.ne' (by linarith)
    rw [h9, h10]
    ring

end exchange

/-! ### The Clifford multiplication -/

/-- The plane with the coordinates `(x₁, x₂)` of the torus. -/
abbrev E2 := EuclideanSpace ℝ (Fin 2)
/-- `ℝ³ ∋ (h, x, y)`. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)
/-- `ℂ² ∋ (P, Q)`. -/
abbrev S4 := EuclideanSpace ℂ (Fin 2)

/-- (cliff): the Clifford multiplication `c(X) (P, Q)`. -/
noncomputable def cliff (X : E3) (u : S4) : S4 :=
  !₂[-(Complex.I * X 0 * u 0) - Complex.I * X 1 * u 1 - X 2 * u 1,
    Complex.I * X 0 * u 1 - Complex.I * X 1 * u 0 + X 2 * u 0]

theorem cliff_add (X : E3) (u v : S4) : cliff X (u + v) = cliff X u + cliff X v := by
  ext i; fin_cases i <;> simp [cliff] <;> ring

theorem cliff_smul (X : E3) (r : ℝ) (u : S4) : cliff X (r • u) = r • cliff X u := by
  ext i; fin_cases i <;> simp [cliff] <;> ring

/-- `c(X)` as a real linear map. -/
noncomputable def cliffₗ (X : E3) : S4 →ₗ[ℝ] S4 where
  toFun := cliff X
  map_add' := cliff_add X
  map_smul' := cliff_smul X

/-- The Clifford relation `c(X) c(Y) + c(Y) c(X) = -2 ⟨X, Y⟩`. -/
theorem cliff_cliff (X Y : E3) (u : S4) :
    cliff X (cliff Y u) + cliff Y (cliff X u) = -(2 * ⟪X, Y⟫_ℝ) • u := by
  have h1 : (⟪X, Y⟫_ℝ : ℝ) = X 0 * Y 0 + X 1 * Y 1 + X 2 * Y 2 := by
    simp [PiLp.inner_apply, Fin.sum_univ_three]
    ring
  rw [h1]
  ext i; fin_cases i <;> simp [cliff] <;> ring_nf <;> simp <;> ring

theorem cliff_skew (X : E3) (u v : S4) : ⟪cliff X u, v⟫_ℝ = -⟪u, cliff X v⟫_ℝ := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, cliff, Complex.inner]
  ring

theorem finrank_S4 : Module.finrank ℝ S4 = 4 := by
  rw [finrank_real_of_complex]
  simp

/-! ### The operators at the outer end -/

/-- Partial derivatives on the torus. -/
noncomputable def dd {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (k : Fin 2) (f : E2 → F)
    (z : E2) : F := fderiv ℝ f z (EuclideanSpace.single k 1)

/-- The conformal map `n` with (conf), and the profile `ψ` with (psi2). -/
structure IsProfile (n : E2 → E3) (m : E2 → ℝ) (ψ : E2 → S4) (lam : ℝ) : Prop where
  norm_n : ∀ z, ‖n z‖ = 1
  norm_dd : ∀ k z, ‖dd k n z‖ = m z
  inner_dd : ∀ z, ⟪dd 0 n z, dd 1 n z⟫_ℝ = 0
  cross : ∀ z u, cliff (dd 1 n z) u = -cliff (n z) (cliff (dd 0 n z) u)
  psi2 : ∀ z, dd 1 ψ z = cliff (n z) (dd 0 ψ z) - lam • cliff (dd 0 n z) (ψ z)

section operators

variable (n : E2 → E3) (m : E2 → ℝ) (ψ : E2 → S4) (lam ε : ℝ)

/-- `χ = ½ (ψ₁ - J ψ₂)`, `J = c(n)`. -/
noncomputable def chi (z : E2) : S4 := (2⁻¹ : ℝ) • (dd 0 ψ z - cliff (n z) (dd 1 ψ z))
/-- `Π = span (χ, J χ)`. -/
noncomputable def Pi (z : E2) : Submodule ℝ S4 :=
  Submodule.span ℝ {chi n ψ z, cliff (n z) (chi n ψ z)}
/-- `∂̄ w = w₁ + J w₂`. -/
noncomputable def dbar (w : E2 → S4) (z : E2) : S4 := dd 0 w z + cliff (n z) (dd 1 w z)
/-- (Sig): `Σ w = -J c(n_α) ∂_α w`. -/
noncomputable def Sig (w : E2 → S4) (z : E2) : S4 :=
  -cliff (n z) (cliff (dd 0 n z) (dd 0 w z) + cliff (dd 1 n z) (dd 1 w z))
/-- `G_ε = m² + ε² b (1 - pr_Π)`, `b = |χ|²`. -/
noncomputable def Gop (z : E2) (u : S4) : S4 :=
  (m z ^ 2) • u + (ε ^ 2 * ‖chi n ψ z‖ ^ 2) • (Pi n ψ z)ᗮ.starProjection u
/-- (kin), right side. -/
noncomputable def kin (w : E2 → S4) (z : E2) : ℝ :=
  ‖(Pi n ψ z)ᗮ.starProjection (dbar n w z)‖ ^ 2 +
    m z ^ 2 / (m z ^ 2 + ε ^ 2 * ‖chi n ψ z‖ ^ 2) * ‖(Pi n ψ z).starProjection (dbar n w z)‖ ^ 2

/-- (qeps): `q_ε(w) = kin_ε + 2 γ ⟨Σ w, w⟩ + γ² m² |w|²`. -/
noncomputable def qform (γ : ℝ) (w : E2 → S4) (z : E2) : ℝ :=
  kin n m ψ ε w z + 2 * γ * ⟪Sig n w z, w z⟫_ℝ + γ ^ 2 * m z ^ 2 * ‖w z‖ ^ 2

/-- The admissible `w` at the slope `ε`: `w` comes from a displacement `ν = ν_h + ν_v` of a class
`S` (a set of pairs which is stable under multiplication of `ν_h` by constants). -/
def Admissible (S : Set ((E2 → E3) × (E2 → S4))) : Set (E2 → S4) :=
  {w | ∃ ν ∈ S, w = fun z => ν.2 z - ε • ((m z ^ 2)⁻¹ • ∑ k, ⟪dd k n z, ν.1 z⟫_ℝ • dd k ψ z
    + (lam * ⟪n z, ν.1 z⟫_ℝ) • ψ z)}

end operators

variable {n : E2 → E3} {m : E2 → ℝ} {ψ : E2 → S4} {lam : ℝ}

/-- `n` and its derivatives are orthogonal, where the derivative is not zero. -/
theorem IsProfile.inner_n (h : IsProfile n m ψ lam) {z : E2} (hz : m z ≠ 0) :
    ⟪n z, dd 0 n z⟫_ℝ = 0 := by
  have h1 : DifferentiableAt ℝ n z := by
    by_contra h1
    refine hz ?_
    rw [← h.norm_dd 0 z, dd, fderiv_zero_of_not_differentiableAt h1]
    simp
  have h2 := h1.hasFDerivAt.norm_sq
  have h3 : (fun z => ‖n z‖ ^ 2) = fun _ => (1 : ℝ) := funext fun z => by rw [h.norm_n, one_pow]
  rw [h3] at h2
  have h4 := congrArg (fun L : E2 →L[ℝ] ℝ => L (EuclideanSpace.single 0 1))
    (h2.unique (hasFDerivAt_const (1 : ℝ) z))
  simpa [dd] using h4

/-- `Σ w = -J c(n₁) ∂̄ w`. -/
theorem IsProfile.Sig_eq (h : IsProfile n m ψ lam) (w : E2 → S4) {z : E2} (hz : m z ≠ 0) :
    Sig n w z = -cliff (n z) (cliff (dd 0 n z) (dbar n w z)) := by
  have h1 := cliff_cliff (n z) (dd 0 n z) (dd 1 w z)
  rw [h.inner_n hz, mul_zero, neg_zero, zero_smul] at h1
  rw [Sig, dbar, h.cross, cliff_add (dd 0 n z), ← eq_neg_of_add_eq_zero_right h1]

/-- **(kin)**: `kin_ε(w) = ⟨G_ε⁻¹ Σ w, Σ w⟩` off the cores. -/
theorem kin_eq (h : IsProfile n m ψ lam) (ε : ℝ) (w : E2 → S4) {z : E2} (hz : m z ≠ 0) {y : S4}
    (hy : Gop n m ψ ε z y = Sig n w z) : ⟪y, Sig n w z⟫_ℝ = kin n m ψ ε w z := by
  rw [h.Sig_eq w hz] at hy ⊢
  have hsq (X : E3) (u : S4) : cliff X (cliff X u) = -(‖X‖ ^ 2) • u := by
    have h1 := cliff_cliff X X u
    rw [← two_smul ℝ, real_inner_self_eq_norm_sq, ← mul_neg, mul_smul] at h1
    exact smul_right_injective S4 (two_ne_zero' ℝ) h1
  refine kin_abstract (J := cliffₗ (n z)) (c := cliffₗ (dd 0 n z)) (χ := chi n ψ z)
    (e := ε ^ 2 * ‖chi n ψ z‖ ^ 2) (fun u => ?_) (fun u => ?_) (fun u => ?_) (cliff_skew _)
    (cliff_skew _) finrank_S4 hz (by positivity) (fun h => by rw [h]; simp) hy
  · exact (hsq _ u).trans (by rw [h.norm_n, one_pow, neg_smul, one_smul])
  · exact (hsq _ u).trans (by rw [h.norm_dd])
  · have h1 := cliff_cliff (n z) (dd 0 n z) u
    rw [h.inner_n hz, mul_zero, neg_zero, zero_smul] at h1
    exact eq_neg_of_add_eq_zero_left h1

/-! ### Monotonicity -/

variable (n m ψ lam) in
/-- The set of the admissible `w` is the same for all slopes. -/
theorem admissible_eq {S : Set ((E2 → E3) × (E2 → S4))}
    (hS : ∀ ν ∈ S, ∀ r : ℝ, (r • ν.1, ν.2) ∈ S) {ε ε₀ : ℝ} (hε : ε ≠ 0) (hε₀ : ε₀ ≠ 0) :
    Admissible n m ψ lam ε S = Admissible n m ψ lam ε₀ S := by
  have key {ε ε₀ : ℝ} (hε₀ : ε₀ ≠ 0) : Admissible n m ψ lam ε S ⊆ Admissible n m ψ lam ε₀ S := by
    rintro _ ⟨ν, hν, rfl⟩
    refine ⟨_, hS ν hν (ε / ε₀), funext fun z => ?_⟩
    simp only [_root_.Pi.smul_apply, real_inner_smul_right, mul_smul (ε / ε₀), ← Finset.smul_sum]
    rw [smul_comm _ (ε / ε₀), mul_left_comm, mul_smul (ε / ε₀), ← smul_add, smul_smul,
      mul_div_cancel₀ _ hε₀]
  exact (key hε₀).antisymm (key hε)

variable (n m ψ) in
/-- `kin_ε` does not increase with `ε`. -/
theorem kin_anti {ε ε₀ : ℝ} (hε : 0 ≤ ε) (h : ε ≤ ε₀) (w : E2 → S4) (z : E2) :
    kin n m ψ ε₀ w z ≤ kin n m ψ ε w z := by
  unfold kin
  have h2 : m z ^ 2 / (m z ^ 2 + ε₀ ^ 2 * ‖chi n ψ z‖ ^ 2) ≤
      m z ^ 2 / (m z ^ 2 + ε ^ 2 * ‖chi n ψ z‖ ^ 2) := by
    rcases eq_or_ne (m z) 0 with h1 | h1
    · simp [h1]
    · have : 0 < m z ^ 2 := by positivity
      gcongr
  gcongr

variable (n m ψ) in
/-- `⟨G_ε u, u⟩` does not decrease with `ε`. -/
theorem Gop_mono {ε ε₀ : ℝ} (hε : 0 ≤ ε) (h : ε ≤ ε₀) (z : E2) (u : S4) :
    ⟪Gop n m ψ ε z u, u⟫_ℝ ≤ ⟪Gop n m ψ ε₀ z u, u⟫_ℝ := by
  have h1 : 0 ≤ ⟪(Pi n ψ z)ᗮ.starProjection u, u⟫_ℝ :=
    (Pi n ψ z)ᗮ.re_inner_starProjection_nonneg u
  simp only [Gop, inner_add_left, real_inner_smul_left]
  gcongr

variable (n m ψ lam) in
/-- **Lemma 4.4** (monotonicity). `H` is any functional which does not contain `ε`.

All four integrability hypotheses are automatic for smooth displacements `ν`, if `m` has finitely
many zeros in the cell and `χ ≠ 0` there (in the paper: the three cores, with (alphane)). The four
functions are then continuous off the zeros of `m`, and bounded: the only singular term of `w` is
`-ε m⁻² ψ_α ⟨n_α, ν_h⟩ = O(1 / m)`, and it is in `Π` up to a bounded term. So `m² |w|²` and
`⟨G_ε w, w⟩` are bounded; in `Σ w` and `kin_ε` the terms with `m⁻²` cancel because
`∂̄ (c(n₁) / m²) = -J`. This is not proved here; `integrable_of_contDiff` is the case in which `m`
and `χ` have no zeros. For fields `w` which do not come from smooth displacements they are
assumptions. -/
theorem lemma_4_4
    (b : Module.Basis (Fin 2) ℝ E2) {S : Set ((E2 → E3) × (E2 → S4))}
    (hS : ∀ ν ∈ S, ∀ r : ℝ, (r • ν.1, ν.2) ∈ S) (H : (E2 → S4) → ℝ) {γ k c ε₀ : ℝ}
    (hk' : k ≤ 1) (hc : 0 ≤ c) (hε₀ : 0 < ε₀)
    (hint : ∀ ε ∈ Ioc 0 ε₀, ∀ w ∈ Admissible n m ψ lam ε S,
      IntegrableOn (kin n m ψ ε w) (parallelepiped ℝ b) ∧
      IntegrableOn (fun z => ⟪Gop n m ψ ε z (w z), w z⟫_ℝ) (parallelepiped ℝ b) ∧
      IntegrableOn (fun z => ⟪Sig n w z, w z⟫_ℝ) (parallelepiped ℝ b) ∧
      IntegrableOn (fun z => m z ^ 2 * ‖w z‖ ^ 2) (parallelepiped ℝ b))
    (h : ∀ w ∈ Admissible n m ψ lam ε₀ S,
      k * (∫ z in parallelepiped ℝ b, kin n m ψ ε₀ w z)
        + c * (∫ z in parallelepiped ℝ b, ⟪Gop n m ψ ε₀ z (w z), w z⟫_ℝ) + H w ≤
        ∫ z in parallelepiped ℝ b, qform n m ψ ε₀ γ w z) :
    ∀ ε ∈ Ioc 0 ε₀, ∀ w ∈ Admissible n m ψ lam ε S,
      k * (∫ z in parallelepiped ℝ b, kin n m ψ ε w z)
        + c * (∫ z in parallelepiped ℝ b, ⟪Gop n m ψ ε z (w z), w z⟫_ℝ) + H w ≤
        ∫ z in parallelepiped ℝ b, qform n m ψ ε γ w z := by
  intro ε hε w hw
  have hw₀ : w ∈ Admissible n m ψ lam ε₀ S :=
    admissible_eq n m ψ lam hS hε.1.ne' hε₀.ne' ▸ hw
  obtain ⟨i1, i2, i3, i4⟩ := hint ε hε w hw
  obtain ⟨j1, j2, -, -⟩ := hint ε₀ ⟨hε₀, le_rfl⟩ w hw₀
  have hq {ε : ℝ} (hi : IntegrableOn (kin n m ψ ε w) (parallelepiped ℝ b)) :
      ∫ z in parallelepiped ℝ b, qform n m ψ ε γ w z = (∫ z in parallelepiped ℝ b, kin n m ψ ε w z)
        + 2 * γ * (∫ z in parallelepiped ℝ b, ⟪Sig n w z, w z⟫_ℝ)
        + γ ^ 2 * ∫ z in parallelepiped ℝ b, m z ^ 2 * ‖w z‖ ^ 2 := by
    have i5 : IntegrableOn (fun z => kin n m ψ ε w z + 2 * γ * ⟪Sig n w z, w z⟫_ℝ)
        (parallelepiped ℝ b) := hi.add (i3.const_mul _)
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add hi (i3.const_mul _),
      ← integral_add i5 (i4.const_mul _)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    simp only [qform]
    ring
  have h1 := integral_mono j1 i1 fun z => kin_anti n m ψ hε.1.le hε.2 w z
  have h2 := integral_mono i2 j2 fun z => Gop_mono n m ψ hε.1.le hε.2 z (w z)
  have h3 := h w hw₀
  rw [hq j1] at h3
  rw [hq i1]
  have h4 := mul_le_mul_of_nonneg_left h1 (sub_nonneg.2 hk')
  have h5 := mul_le_mul_of_nonneg_left h2 hc
  linarith

/-! ### Continuity of the integrands -/

section continuity

theorem contDiff_dd {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E2 → F}
    (hf : ContDiff ℝ 2 f) (k : Fin 2) : ContDiff ℝ 1 (dd k f) :=
  (hf.fderiv_right le_rfl).clm_apply contDiff_const

theorem continuous_dd {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E2 → F}
    (hf : ContDiff ℝ 1 f) (k : Fin 2) : Continuous (dd k f) :=
  (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const

theorem continuous_cliff {X : E2 → E3} {u : E2 → S4} (hX : Continuous X) (hu : Continuous u) :
    Continuous fun z => cliff (X z) (u z) := by
  have h1 (i) : Continuous fun z => ((X z i : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp ((PiLp.continuous_apply 2 _ i).comp hX)
  have h2 (i) : Continuous fun z => u z i := (PiLp.continuous_apply 2 _ i).comp hu
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  have h3 := h1 0
  have h4 := h1 1
  have h5 := h1 2
  have h6 := h2 0
  have h7 := h2 1
  fin_cases i <;> simp <;> fun_prop

/-- The projection to `Π`, where `χ ≠ 0`. -/
theorem starProjection_Pi {z : E2} (hn : ‖n z‖ = 1) (hχ : chi n ψ z ≠ 0) (u : S4) :
    (Pi n ψ z).starProjection u = (‖chi n ψ z‖ ^ 2)⁻¹ • (⟪chi n ψ z, u⟫_ℝ • chi n ψ z
      + ⟪cliff (n z) (chi n ψ z), u⟫_ℝ • cliff (n z) (chi n ψ z)) := by
  set χ := chi n ψ z
  set J := cliff (n z) χ with hJ
  have h0 : ‖χ‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hχ)
  have h1 : cliff (n z) J = -χ := by
    have h1 := cliff_cliff (n z) (n z) χ
    rw [← two_smul ℝ, real_inner_self_eq_norm_sq, ← mul_neg, mul_smul, hn] at h1
    simpa using smul_right_injective S4 (two_ne_zero' ℝ) h1
  have h2 : ⟪J, χ⟫_ℝ = 0 := inner_self_eq_zero_of_skew (T := cliffₗ (n z)) (cliff_skew _) χ
  have h3 : ⟪χ, J⟫_ℝ = 0 := (real_inner_comm _ _).trans h2
  have h4 : ⟪J, J⟫_ℝ = ‖χ‖ ^ 2 := by
    rw [hJ, cliff_skew, ← hJ, h1, inner_neg_right, neg_neg, real_inner_self_eq_norm_sq]
  have hP : Pi n ψ z = Submodule.span ℝ {χ, J} := rfl
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero ?_ fun v hv => ?_
  · rw [hP]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_pair.2 ⟨_, _, rfl⟩)
  · obtain ⟨r, s, rfl⟩ := Submodule.mem_span_pair.1 hv
    change ⟪u - (‖χ‖ ^ 2)⁻¹ • (⟪χ, u⟫_ℝ • χ + ⟪J, u⟫_ℝ • J), r • χ + s • J⟫_ℝ = 0
    simp only [inner_sub_left, inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right, h2, h3, h4, real_inner_self_eq_norm_sq, real_inner_comm χ u,
      real_inner_comm J u]
    field_simp
    ring

theorem continuous_chi (hn : Continuous n) (hψ : ContDiff ℝ 1 ψ) : Continuous (chi n ψ) := by
  have h1 : Continuous fun z => dd 0 ψ z - cliff (n z) (dd 1 ψ z) :=
    (continuous_dd hψ 0).sub (continuous_cliff hn (continuous_dd hψ 1))
  unfold chi
  fun_prop

theorem continuous_dbar (hn : Continuous n) {w : E2 → S4} (hw : ContDiff ℝ 1 w) :
    Continuous (dbar n w) :=
  (continuous_dd hw 0).add (continuous_cliff hn (continuous_dd hw 1))

theorem continuous_Sig (hn : ContDiff ℝ 1 n) {w : E2 → S4} (hw : ContDiff ℝ 1 w) :
    Continuous (Sig n w) :=
  (continuous_cliff hn.continuous
    ((continuous_cliff (continuous_dd hn 0) (continuous_dd hw 0)).add
      (continuous_cliff (continuous_dd hn 1) (continuous_dd hw 1)))).neg

/-- The projections to `Π` and to its complement depend continuously on the point. -/
theorem continuous_proj (hn : Continuous n) (hn1 : ∀ z, ‖n z‖ = 1) (cχ : Continuous (chi n ψ))
    (hχ : ∀ z, chi n ψ z ≠ 0) {u : E2 → S4} (hu : Continuous u) :
    Continuous (fun z => (Pi n ψ z).starProjection (u z)) ∧
      Continuous fun z => (Pi n ψ z)ᗮ.starProjection (u z) := by
  have cJ := continuous_cliff hn cχ
  have h1 : Continuous fun z => (Pi n ψ z).starProjection (u z) := by
    have c1 : Continuous fun z => (‖chi n ψ z‖ ^ 2)⁻¹ :=
      (cχ.norm.pow 2).inv₀ fun z => pow_ne_zero 2 (norm_ne_zero_iff.2 (hχ z))
    have c2 : Continuous fun z => ⟪chi n ψ z, u z⟫_ℝ := cχ.inner hu
    have c3 : Continuous fun z => ⟪cliff (n z) (chi n ψ z), u z⟫_ℝ := cJ.inner hu
    have c4 : Continuous fun z => ⟪chi n ψ z, u z⟫_ℝ • chi n ψ z := c2.smul cχ
    have c5 : Continuous fun z =>
        ⟪cliff (n z) (chi n ψ z), u z⟫_ℝ • cliff (n z) (chi n ψ z) := c3.smul cJ
    have c6 : Continuous fun z => ⟪chi n ψ z, u z⟫_ℝ • chi n ψ z
        + ⟪cliff (n z) (chi n ψ z), u z⟫_ℝ • cliff (n z) (chi n ψ z) := c4.add c5
    rw [funext fun z => starProjection_Pi (hn1 z) (hχ z) (u z)]
    exact c1.smul c6
  refine ⟨h1, ?_⟩
  simp only [Submodule.starProjection_orthogonal_val]
  exact hu.sub h1

theorem continuous_Gop (hm : Continuous m) (cχ : Continuous (chi n ψ)) {u : E2 → S4}
    (hu : Continuous u) (hQ : Continuous fun z => (Pi n ψ z)ᗮ.starProjection (u z)) (ε : ℝ) :
    Continuous fun z => Gop n m ψ ε z (u z) := by
  have h1 : Continuous fun z => m z ^ 2 := hm.pow 2
  have h2 : Continuous fun z => ε ^ 2 * ‖chi n ψ z‖ ^ 2 := (cχ.norm.pow 2).const_mul _
  have h3 : Continuous fun z => m z ^ 2 • u z := h1.smul hu
  have h4 : Continuous fun z => (ε ^ 2 * ‖chi n ψ z‖ ^ 2) • (Pi n ψ z)ᗮ.starProjection (u z) :=
    h2.smul hQ
  unfold Gop
  exact h3.add h4

theorem continuous_kin (hm : Continuous m) (hm0 : ∀ z, m z ≠ 0) (cχ : Continuous (chi n ψ))
    {w : E2 → S4} (hP : Continuous fun z => (Pi n ψ z).starProjection (dbar n w z))
    (hQ : Continuous fun z => (Pi n ψ z)ᗮ.starProjection (dbar n w z)) (ε : ℝ) :
    Continuous (kin n m ψ ε w) := by
  have h1 : Continuous fun z => m z ^ 2 := hm.pow 2
  have h2 : Continuous fun z => m z ^ 2 + ε ^ 2 * ‖chi n ψ z‖ ^ 2 :=
    h1.add ((cχ.norm.pow 2).const_mul _)
  have h3 (z) : m z ^ 2 + ε ^ 2 * ‖chi n ψ z‖ ^ 2 ≠ 0 := by
    have : 0 < m z ^ 2 := sq_pos_of_ne_zero (hm0 z)
    positivity
  exact Continuous.add (hQ.norm.pow 2) (Continuous.mul (h1.div h2 h3) (hP.norm.pow 2))

variable {b : Module.Basis (Fin 2) ℝ E2}

/-- For a smooth profile without zeros of `m` and of `χ`, all integrability hypotheses of Lemma 4.4
hold for fields `w` of class `C¹`. -/
theorem integrable_of_contDiff (h : IsProfile n m ψ lam) (hn : ContDiff ℝ 1 n)
    (hψ : ContDiff ℝ 1 ψ) (hm : Continuous m) (hm0 : ∀ z, m z ≠ 0) (hχ : ∀ z, chi n ψ z ≠ 0)
    {w : E2 → S4} (hw : ContDiff ℝ 1 w) (ε : ℝ) :
    IntegrableOn (kin n m ψ ε w) (parallelepiped ℝ b) ∧
      IntegrableOn (fun z => ⟪Gop n m ψ ε z (w z), w z⟫_ℝ) (parallelepiped ℝ b) ∧
      IntegrableOn (fun z => ⟪Sig n w z, w z⟫_ℝ) (parallelepiped ℝ b) ∧
      IntegrableOn (fun z => m z ^ 2 * ‖w z‖ ^ 2) (parallelepiped ℝ b) := by
  have key {f : E2 → ℝ} (hf : Continuous f) : IntegrableOn f (parallelepiped ℝ b) :=
    hf.continuousOn.integrableOn_compact b.parallelepiped.isCompact
  have cw := hw.continuous
  have cχ := continuous_chi hn.continuous hψ
  obtain ⟨h1, h2⟩ := continuous_proj hn.continuous h.norm_n cχ hχ (continuous_dbar hn.continuous hw)
  have h3 := (continuous_proj hn.continuous h.norm_n cχ hχ cw).2
  exact ⟨key (continuous_kin hm hm0 cχ h1 h2 ε), key ((continuous_Gop hm cχ cw h3 ε).inner cw),
    key ((continuous_Sig hn hw).inner cw), key ((hm.pow 2).mul (cw.norm.pow 2))⟩

/-- An admissible `w` which comes from a displacement of class `C¹` is of class `C¹`. -/
theorem contDiff_admissible (hn : ContDiff ℝ 2 n) (hψ : ContDiff ℝ 2 ψ) (hm : ContDiff ℝ 1 m)
    (hm0 : ∀ z, m z ≠ 0) {S : Set ((E2 → E3) × (E2 → S4))}
    (hS : ∀ ν ∈ S, ContDiff ℝ 1 ν.1 ∧ ContDiff ℝ 1 ν.2) {ε : ℝ} {w : E2 → S4}
    (hw : w ∈ Admissible n m ψ lam ε S) : ContDiff ℝ 1 w := by
  obtain ⟨ν, hν, rfl⟩ := hw
  obtain ⟨h1, h2⟩ := hS ν hν
  have hn1 := hn.of_le one_le_two
  have hψ1 := hψ.of_le one_le_two
  exact h2.sub ((((hm.pow 2).inv fun z => pow_ne_zero 2 (hm0 z)).smul
    (ContDiff.sum fun k _ => ((contDiff_dd hn k).inner ℝ h1).smul (contDiff_dd hψ k))).add
      ((contDiff_const.mul (hn1.inner ℝ h1)).smul hψ1) |>.const_smul ε)

end continuity

/-! ### An example -/

namespace MonotoneExample

/-- `δ = 1 / (1 + |z|²)`. -/
noncomputable def del (z : E2) : ℝ := (1 + z 0 ^ 2 + z 1 ^ 2)⁻¹

/-- The inverse of the stereographic projection. -/
noncomputable def sph (z : E2) : E3 := !₂[1 - 2 * del z, 2 * z 0 * del z, 2 * z 1 * del z]

/-- The solution `u = (h, -x)` of `𝒟 u = 0`, homogeneous of degree one, on the sphere. -/
noncomputable def prf (z : E2) : S4 := !₂[((1 - 2 * del z : ℝ) : ℂ), ((-(2 * z 0 * del z) : ℝ) : ℂ)]

theorem den_pos (z : E2) : 0 < 1 + z 0 ^ 2 + z 1 ^ 2 := by positivity

theorem del_pos (z : E2) : 0 < del z := inv_pos.2 (den_pos z)

theorem contDiff_coord (k : Fin 2) : ContDiff ℝ 2 fun z : E2 => z k :=
  (EuclideanSpace.proj k : E2 →L[ℝ] ℝ).contDiff

theorem contDiff_del : ContDiff ℝ 2 del :=
  ((contDiff_const.add ((contDiff_coord 0).pow 2)).add ((contDiff_coord 1).pow 2)).inv
    fun z => (den_pos z).ne'

theorem dd_coord (k l : Fin 2) (z : E2) : dd k (fun z : E2 => z l) z = if l = k then 1 else 0 := by
  have h1 : HasFDerivAt (fun z : E2 => z l) (EuclideanSpace.proj l : E2 →L[ℝ] ℝ) z :=
    (EuclideanSpace.proj l : E2 →L[ℝ] ℝ).hasFDerivAt
  rw [dd, h1.fderiv]
  simp

theorem dd_del (k : Fin 2) (z : E2) : dd k del z = -(2 * z k * del z ^ 2) := by
  have h1 (l : Fin 2) : HasFDerivAt (fun z : E2 => z l) (EuclideanSpace.proj l : E2 →L[ℝ] ℝ) z :=
    (EuclideanSpace.proj l : E2 →L[ℝ] ℝ).hasFDerivAt
  have h2 := (((hasFDerivAt_const (1 : ℝ) z).add ((h1 0).pow 2)).add ((h1 1).pow 2))
  have h3 := (hasDerivAt_inv (den_pos z).ne').comp_hasFDerivAt z h2
  rw [dd, show del = fun z : E2 => (1 + z 0 ^ 2 + z 1 ^ 2)⁻¹ from rfl]
  refine (congrArg (fun L : E2 →L[ℝ] ℝ => L (EuclideanSpace.single k 1)) h3.fderiv).trans ?_
  fin_cases k <;> simp <;> ring

theorem dd_mul {f g : E2 → ℝ} {z : E2} (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z)
    (k : Fin 2) : dd k (fun z => f z * g z) z = f z * dd k g z + g z * dd k f z := by
  rw [dd, fderiv_fun_mul hf hg]
  rfl

theorem dd_affine {f : E2 → ℝ} {z : E2} (hf : DifferentiableAt ℝ f z) (r s : ℝ) (k : Fin 2) :
    dd k (fun z => r + s * f z) z = s * dd k f z := by
  rw [dd, ((hf.hasFDerivAt.const_mul s).const_add r).fderiv]
  rfl

/-- Derivatives of the components. -/
theorem dd_apply {ι G : Type*} [Fintype ι] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : E2 → PiLp 2 fun _ : ι => G} {z : E2} (hf : DifferentiableAt ℝ f z) (k : Fin 2) (i : ι) :
    dd k f z i = dd k (fun z => f z i) z := by
  have h1 := (PiLp.proj (𝕜 := ℝ) 2 (fun _ : ι => G) i).hasFDerivAt.comp z hf.hasFDerivAt
  exact (congrArg (fun L : E2 →L[ℝ] G => L (EuclideanSpace.single k 1)) h1.fderiv).symm

theorem dd_ofReal {f : E2 → ℝ} {z : E2} (hf : DifferentiableAt ℝ f z) (k : Fin 2) :
    dd k (fun z => (f z : ℂ)) z = (dd k f z : ℝ) :=
  congrArg (fun L : E2 →L[ℝ] ℂ => L (EuclideanSpace.single k 1))
    (Complex.ofRealCLM.hasFDerivAt.comp z hf.hasFDerivAt).fderiv

/-- The components of `sph`. -/
noncomputable def crdS (i : Fin 3) (z : E2) : ℝ :=
  ![1 + -2 * del z, 0 + 2 * (z 0 * del z), 0 + 2 * (z 1 * del z)] i

theorem contDiff_crdS (i : Fin 3) : ContDiff ℝ 2 (crdS i) := by
  have h0 := contDiff_del
  have h1 := contDiff_coord 0
  have h2 := contDiff_coord 1
  fin_cases i
  · exact contDiff_const.add (contDiff_const.mul h0)
  · exact contDiff_const.add (contDiff_const.mul (h1.mul h0))
  · exact contDiff_const.add (contDiff_const.mul (h2.mul h0))

theorem sph_apply (z : E2) (i : Fin 3) : sph z i = crdS i z := by
  fin_cases i <;> simp [sph, crdS] <;> ring

theorem prf_apply (z : E2) (i : Fin 2) :
    prf z i = ((![crdS 0 z, 0 + -1 * crdS 1 z] i : ℝ) : ℂ) := by
  fin_cases i <;> simp [prf, crdS] <;> ring

theorem contDiff_sph : ContDiff ℝ 2 sph := by
  refine (contDiff_piLp 2).2 fun i => ?_
  simp only [sph_apply]
  exact contDiff_crdS i

theorem contDiff_prf : ContDiff ℝ 2 prf := by
  refine (contDiff_piLp 2).2 fun i => ?_
  simp only [prf_apply]
  refine Complex.ofRealCLM.contDiff.comp ?_
  fin_cases i
  · exact contDiff_crdS 0
  · exact contDiff_const.add (contDiff_const.mul (contDiff_crdS 1))

theorem dd_crdS (k : Fin 2) (i : Fin 3) (z : E2) : dd k (crdS i) z =
    ![4 * z k * del z ^ 2,
      2 * (if (0 : Fin 2) = k then 1 else 0) * del z - 4 * z 0 * z k * del z ^ 2,
      2 * (if (1 : Fin 2) = k then 1 else 0) * del z - 4 * z 1 * z k * del z ^ 2] i := by
  have h0 := contDiff_del.differentiable two_ne_zero z
  have h1 (l) := (contDiff_coord l).differentiable two_ne_zero z
  fin_cases i
  · refine (dd_affine h0 1 (-2) k).trans ?_
    rw [dd_del]
    simp
    ring
  · refine (dd_affine ((h1 0).mul h0) 0 2 k).trans ?_
    refine (congrArg (2 * ·) (dd_mul (h1 0) h0 k)).trans ?_
    rw [dd_del, dd_coord]
    fin_cases k <;> simp <;> ring
  · refine (dd_affine ((h1 1).mul h0) 0 2 k).trans ?_
    refine (congrArg (2 * ·) (dd_mul (h1 1) h0 k)).trans ?_
    rw [dd_del, dd_coord]
    fin_cases k <;> simp <;> ring

theorem dd_sph (k : Fin 2) (i : Fin 3) (z : E2) : dd k sph z i = dd k (crdS i) z := by
  rw [dd_apply (contDiff_sph.differentiable two_ne_zero z), funext fun z => sph_apply z i]

theorem dd_prf (k i : Fin 2) (z : E2) :
    dd k prf z i = ((![dd k (crdS 0) z, -dd k (crdS 1) z] i : ℝ) : ℂ) := by
  have h1 (i) := (contDiff_crdS i).differentiable two_ne_zero z
  rw [dd_apply (contDiff_prf.differentiable two_ne_zero z), funext fun z => prf_apply z i]
  fin_cases i
  · exact dd_ofReal (h1 0) k
  · refine (dd_ofReal ((h1 1).const_mul (-1) |>.const_add 0) k).trans ?_
    rw [dd_affine (h1 1)]
    simp

theorem isProfile : IsProfile sph (fun z => 2 * del z) prf 1 := by
  have hd (z : E2) : del z * (1 + z 0 ^ 2 + z 1 ^ 2) = 1 := inv_mul_cancel₀ (den_pos z).ne'
  refine ⟨fun z => ?_, fun k z => ?_, fun z => ?_, fun z u => ?_, fun z => ?_⟩
  · refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 ?_
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [sph_apply, crdS, Real.norm_eq_abs, sq_abs]
    simp
    linear_combination (4 * del z) * hd z
  · refine (sq_eq_sq₀ (norm_nonneg _) (by have := del_pos z; positivity)).1 ?_
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [dd_sph, dd_crdS, Real.norm_eq_abs, sq_abs]
    fin_cases k <;> simp
    · linear_combination (16 * z 0 ^ 2 * del z ^ 3) * hd z
    · linear_combination (16 * z 1 ^ 2 * del z ^ 3) * hd z
  · simp only [PiLp.inner_apply, Fin.sum_univ_three, dd_sph, dd_crdS]
    simp
    linear_combination (16 * z 0 * z 1 * del z ^ 3) * hd z
  · have hd' : (del z : ℂ) * (1 + (z 0 : ℂ) ^ 2 + (z 1 : ℂ) ^ 2) = 1 := by exact_mod_cast hd z
    ext i
    fin_cases i
    · simp [cliff, dd_sph, dd_crdS, sph_apply, crdS]
      linear_combination (-4 * Complex.I ^ 2 * del z * (2 * z 0 * del z * u 0 + u 1)) * hd' +
        (2 * del z * (4 * z 0 * z 1 ^ 2 * del z ^ 2 * u 0 + 2 * z 1 ^ 2 * del z * u 1 - u 1)) *
          Complex.I_sq
    · simp [cliff, dd_sph, dd_crdS, sph_apply, crdS]
      linear_combination (4 * Complex.I ^ 2 * del z * (-2 * z 0 * del z * u 1 + u 0)) * hd' +
        (-2 * del z * (-4 * z 0 * z 1 ^ 2 * del z ^ 2 * u 1 + 2 * z 1 ^ 2 * del z * u 0 - u 0)) *
          Complex.I_sq
  · ext i
    fin_cases i <;> simp [cliff, dd_sph, dd_prf, dd_crdS, sph_apply, prf_apply, crdS] <;> ring

theorem chi_ne_zero (z : E2) : chi sph prf z ≠ 0 := by
  intro h
  have hd := del_pos z
  have h0 : (chi sph prf z 0).re = 2 * z 0 * del z ^ 2 * (2 * z 1 ^ 2 * del z + 1) := by
    simp [chi, cliff, dd_prf, dd_crdS, sph_apply, crdS, -Complex.ofReal_pow]
    ring
  have h1 : (chi sph prf z 1).re =
      del z * (2 * z 0 ^ 2 * del z - 4 * z 1 ^ 2 * del z ^ 2 - 1) := by
    simp [chi, cliff, dd_prf, dd_crdS, sph_apply, crdS, -Complex.ofReal_pow]
    ring
  rw [h] at h0 h1
  have h2 : 0 < 2 * z 1 ^ 2 * del z + 1 := by positivity
  have h3 : z 0 = 0 := by
    have h4 : 2 * z 0 * del z ^ 2 * (2 * z 1 ^ 2 * del z + 1) = 0 := by simpa using h0.symm
    simpa [h2.ne', hd.ne'] using h4
  have h5 : del z * (2 * z 0 ^ 2 * del z - 4 * z 1 ^ 2 * del z ^ 2 - 1) = 0 := by
    simpa using h1.symm
  rw [h3] at h5
  have h6 : 0 < 4 * z 1 ^ 2 * del z ^ 2 + 1 := by positivity
  nlinarith [mul_pos hd h6]

/-- Lemma 4.4 for this profile, all displacements of class `C¹` and any cell: the form `q_ε` minus
`k` times `kin_ε` and `c` times `⟨G_ε w, w⟩` is largest for small `ε`. All hypotheses of the lemma
are verified here. -/
theorem monotone (b : Module.Basis (Fin 2) ℝ E2) {γ k c ε₀ ε : ℝ} (hk : k ≤ 1) (hc : 0 ≤ c)
    (hε₀ : 0 < ε₀) (hε : ε ∈ Ioc 0 ε₀) {w : E2 → S4}
    (hw : w ∈ Admissible sph (fun z => 2 * del z) prf 1 ε
      {ν | ContDiff ℝ 1 ν.1 ∧ ContDiff ℝ 1 ν.2}) :
    k * (∫ z in parallelepiped ℝ b, kin sph (fun z => 2 * del z) prf ε w z)
      + c * (∫ z in parallelepiped ℝ b, ⟪Gop sph (fun z => 2 * del z) prf ε z (w z), w z⟫_ℝ)
      + ((∫ z in parallelepiped ℝ b, qform sph (fun z => 2 * del z) prf ε₀ γ w z)
        - k * (∫ z in parallelepiped ℝ b, kin sph (fun z => 2 * del z) prf ε₀ w z)
        - c * ∫ z in parallelepiped ℝ b, ⟪Gop sph (fun z => 2 * del z) prf ε₀ z (w z), w z⟫_ℝ) ≤
      ∫ z in parallelepiped ℝ b, qform sph (fun z => 2 * del z) prf ε γ w z := by
  have hm : ContDiff ℝ 1 fun z => 2 * del z :=
    contDiff_const.mul (contDiff_del.of_le one_le_two)
  have hm0 (z : E2) : 2 * del z ≠ 0 := (mul_pos two_pos (del_pos z)).ne'
  refine lemma_4_4 sph (fun z => 2 * del z) prf 1 b
    (S := {ν | ContDiff ℝ 1 ν.1 ∧ ContDiff ℝ 1 ν.2}) (fun ν hν r => ⟨hν.1.const_smul r, hν.2⟩)
    (fun w => (∫ z in parallelepiped ℝ b, qform sph (fun z => 2 * del z) prf ε₀ γ w z)
        - k * (∫ z in parallelepiped ℝ b, kin sph (fun z => 2 * del z) prf ε₀ w z)
        - c * ∫ z in parallelepiped ℝ b, ⟪Gop sph (fun z => 2 * del z) prf ε₀ z (w z), w z⟫_ℝ)
    hk hc hε₀ (fun ε _ w hw => ?_) (fun w _ => by linarith) ε hε w hw
  exact integrable_of_contDiff isProfile (contDiff_sph.of_le one_le_two)
    (contDiff_prf.of_le one_le_two) hm.continuous hm0 chi_ne_zero
    (contDiff_admissible contDiff_sph contDiff_prf hm hm0 (fun ν hν => hν) hw) ε

end MonotoneExample

end Junction
