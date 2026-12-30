/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Operators.FormInequality
import LeanD0D4.D4Sector

/-!
# The lower bound for the form of three supercharges, on the form domain

Context (true and complete): pure mathematics and mathematical physics, formal proofs in Lean 4 of
operator identities for matrix models. Nothing here concerns cryptography or security.

Theorem 4.2 of the paper for all functions `ψ` in the form domain of
`𝒯 = ⅓ (D_u² + D_{v_+}² + D_{v_-}²)`: the domain of the closure of the form on smooth gauge
invariant functions with compact support.

  * `d4FormGraph`                     the pairs of `ψ` and `(D_u ψ, D_{v_+} ψ, D_{v_-} ψ)`
  * `IsGaugeInvariant.radial_smul`    radial cut-off functions preserve gauge invariance
  * `theorem_4_2_form`                the lower bound
  * `form_eq_of_sector`               `𝒯[ψ] = ‖D_u(h, m) ψ‖²` if `(J_+ - S) ψ = 0`
  * `exists_mem_d4FormGraph_sector`   functions `ψ ≠ 0` which satisfy all hypotheses

Paper: papers/one-bound-state, Theorem 4.2.

## What is assumed

**`theorem_4_2_form` assumes that `|x| ψ` is square integrable** (the hypothesis `hx`). In the paper
this follows from Lemma 4.1 (Confinement), which is not proved here. For smooth functions with
compact support the hypothesis holds, and `theorem_4_2` in `D4LowerBound` assumes nothing.

## Differences to the paper

  * The hypothesis `hx`. Without it the right side of the inequality of the paper has no meaning.
  * `H(h, 0)[ψ]` is written as `‖w‖²` for `w = D_u(h, 0) ψ`, where `D_u(h, 0)` is the closure of the
    operator on smooth functions with compact support. The theorem also gives that `ψ` is in its
    domain and that `|y| ψ` is square integrable.
  * The sign of `h` is arbitrary, and `m ≠ 0` in place of `m > 0`.
  * In `form_eq_of_sector` only the invariance under `J_+ - S` is used, in the weak sense. The space
    `𝒫` of the paper is smaller.
-/

open Finset InnerProductSpace MeasureTheory
open scoped Matrix ContDiff ENNReal
open ContinuousLinearMap (adjoint)

namespace LeanD0D4

variable {k N : ℕ} {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S]
  {θ : d4Fer k N →ₗ[ℝ] S →L[ℂ] S} {φ : d4Bos k N → S}

/-- The three supercharges `D_u`, `D_{v_+}`, `D_{v_-}`. -/
noncomputable abbrev d4Three (θ : d4Fer k N →ₗ[ℝ] S →L[ℂ] S) (h m : ℝ) (i : Fin 3) :
    FirstOrder ℂ (d4Bos k N) S S :=
  d4D θ h m (bv (threeCharges i))

/-- The form domain of `𝒯`: the closure in `L²` of the pairs `(φ, (D_u φ, D_{v_+} φ, D_{v_-} φ))`
for the smooth gauge invariant functions `φ` with compact support. A function `ψ` is in the form
domain if `(ψ, w)` is in this set for some `w`, and then `𝒯[ψ] = ⅓ ∑ i, ‖w i‖²`. -/
noncomputable def d4FormGraph (θ : d4Fer k N →ₗ[ℝ] S →L[ℂ] S) (h m : ℝ) :
    Set (Lp S 2 (volume : Measure (d4Bos k N)) ×
      (Fin 3 → Lp S 2 (volume : Measure (d4Bos k N)))) :=
  FirstOrder.formGraph (d4Three θ h m) {φ | IsGaugeInvariant θ φ} volume

/-- The product of a gauge invariant function and a function which is invariant under all rotations
is gauge invariant. -/
theorem IsGaugeInvariant.radial_smul (hg : IsGaugeInvariant θ φ) (hφ : ContDiff ℝ ∞ φ)
    {χ : d4Bos k N → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hr : ∀ z (A : d4Bos k N →L[ℝ] d4Bos k N), adjoint A = -A → fderiv ℝ χ z (A z) = 0) :
    IsGaugeInvariant θ fun z => χ z • φ z := by
  intro T z
  have h1 : adjoint ((d4 k N).onBos ((d4Colour k N).tot.adAll (WithLp.toLp 2 (T, 0)))) =
      -(d4 k N).onBos ((d4Colour k N).tot.adAll (WithLp.toLp 2 (T, 0))) := by
    rw [FieldContent.adjoint_onBos, SkewBracket.adjoint_adAll]
    ext1 z
    simp
  have h2 : rotOp θ ((d4 k N).onBos ((d4Colour k N).tot.adAll (WithLp.toLp 2 (T, 0))))
      ((d4 k N).onFer ((d4Colour k N).tot.adAll (WithLp.toLp 2 (T, 0)))) φ z = 0 := hg T z
  change rotOp θ _ _ (fun y => χ y • φ y) z = 0
  rw [rotOp_fun_smul (hχ.differentiable (by simp) z) (hφ.differentiable (by simp) z) (hr z _ h1),
    h2, smul_zero]

/-- A smooth gauge invariant function with compact support is in the form domain, and the value of
the form is `𝒯[φ]`. -/
theorem exists_mem_d4FormGraph (h m : ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hg : IsGaugeInvariant θ φ) : ∃ p ∈ d4FormGraph θ h m, p.1 =ᵐ[volume] φ ∧
      1 / 3 * ∑ i, ‖p.2 i‖ ^ 2 = d4Tform θ h m φ := by
  obtain ⟨p, hp, h1, h2⟩ := FirstOrder.exists_mem_formGraph (D := d4Three θ h m)
    (T := {φ | IsGaugeInvariant θ φ})
    (fun i => isLocallyBounded_d4D h m (bv (threeCharges i))) hg hφ hc
  refine ⟨p, hp, h1, ?_⟩
  rw [d4Tform]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [← Lp.integral_norm_sq_eq]
  exact integral_congr_ae ((h2 i).mono fun z hz => by simp only [hz])

private theorem integral_const_mul_mul (c : ℝ) (f g : d4Bos k N → ℝ) :
    ∫ z, c * f z * g z = c * ∫ z, f z * g z := by
  simp only [mul_assoc, integral_const_mul]

variable [CompleteSpace S]

/-- `theorem_4_2` in the form in which it passes to the closure. -/
private theorem test_inequality (hθ : IsCliffordRep θ) (h m : ℝ) (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) (hg : IsGaugeInvariant θ φ) :
    1 / 3 * (∫ z, ‖(d4D θ h 0 (bv 4)).apply φ z‖ ^ 2) +
      ∫ z, m ^ 2 / 12 * normSqY z * ‖φ z‖ ^ 2 ≤
        1 / 3 * (∑ i, ∫ z, ‖(d4Three θ h m i).apply φ z‖ ^ 2) +
          ∫ z, 24 * m ^ 2 * normSqX z * ‖φ z‖ ^ 2 := by
  have h2 := theorem_4_2 hθ h m hφ hc hg
  rw [d4Tform] at h2
  rw [integral_const_mul_mul, integral_const_mul_mul]
  linarith

/-- **Theorem 4.2 of the paper.** Let `ψ = p.1` be in the form domain of `𝒯`, so that
`𝒯[ψ] = ⅓ ∑ i, ‖p.2 i‖²`, and **assume that `|x| ψ` is square integrable** (`hx`; in the paper this
follows from Lemma 4.1). Then `|y| ψ` is square integrable, `ψ` is in the domain of `D_u(h, 0)`, and
`𝒯[ψ] ≥ ⅓ ‖D_u(h, 0) ψ‖² + (m²/12) ‖y ψ‖² - 24 m² ‖x ψ‖²`. -/
theorem theorem_4_2_form (hθ : IsCliffordRep θ) (h : ℝ) {m : ℝ} (hm : m ≠ 0)
    {p : Lp S 2 (volume : Measure (d4Bos k N)) × (Fin 3 → Lp S 2 (volume : Measure (d4Bos k N)))}
    (hp : p ∈ d4FormGraph θ h m) (hx : Integrable fun z => normSqX z * ‖p.1 z‖ ^ 2) :
    Integrable (fun z => normSqY z * ‖p.1 z‖ ^ 2) ∧
      ∃ w, (p.1, w) ∈ ((d4D θ h 0 (bv 4)).closedOp volume).graph ∧
        1 / 3 * ‖w‖ ^ 2 + m ^ 2 / 12 * (∫ z, normSqY z * ‖p.1 z‖ ^ 2) -
          24 * m ^ 2 * (∫ z, normSqX z * ‖p.1 z‖ ^ 2) ≤ 1 / 3 * ∑ i, ‖p.2 i‖ ^ 2 := by
  have hm2 : 0 < m ^ 2 / 12 := by positivity
  have hx' : Integrable fun z => 24 * m ^ 2 * normSqX z * ‖p.1 z‖ ^ 2 :=
    (hx.const_mul (24 * m ^ 2)).congr (.of_forall fun z => (mul_assoc _ _ _).symm)
  obtain ⟨h2, w, h3, h4⟩ := FirstOrder.form_inequality_of_test (D := d4Three θ h m)
    (P := d4D θ h 0 (bv 4)) (c := 1 / 3) (κ := 1 / 3) (a := fun z => m ^ 2 / 12 * normSqY z)
    (b := fun z => 24 * m ^ 2 * normSqX z) (by norm_num) (by norm_num) (i₀ := 0) rfl
    (fun i => isLocallyBounded_d4D h m (bv (threeCharges i))) (isLocallyBounded_d4D h 0 (bv 4))
    (continuous_normSqY.const_mul _) (continuous_normSqX.const_mul _)
    (fun z => mul_nonneg hm2.le (normSqY_nonneg z))
    (fun z => mul_nonneg (by positivity) (normSqX_nonneg z))
    (fun φ hg hφ χ hχ _ hr _ => IsGaugeInvariant.radial_smul hg hφ hχ hr)
    (fun φ hg hφ hc => test_inequality hθ h m hφ hc hg) hp hx'
  refine ⟨(h2.const_mul (m ^ 2 / 12)⁻¹).congr (.of_forall fun z => ?_), w, h3, ?_⟩
  · change (m ^ 2 / 12)⁻¹ * (m ^ 2 / 12 * normSqY z * ‖p.1 z‖ ^ 2) = _
    rw [mul_assoc (m ^ 2 / 12), inv_mul_cancel_left₀ hm2.ne']
  · rw [integral_const_mul_mul, integral_const_mul_mul] at h4
    linarith

/-- **The form on the sector**: let `ψ = p.1` be in the form domain of `𝒯` with `(J_+ - S) ψ = 0` in
the weak sense, for example an element of the space `𝒫` of the paper. Then
`𝒯[ψ] = ‖D_u(h, m) ψ‖²`, where `p.2 0 = D_u(h, m) ψ`. -/
theorem form_eq_of_sector (hθ : IsCliffordRep θ) (h m : ℝ)
    {p : Lp S 2 (volume : Measure (d4Bos k N)) × (Fin 3 → Lp S 2 (volume : Measure (d4Bos k N)))}
    (hp : p ∈ d4FormGraph θ h m)
    (hP : ∀ χ : d4Bos k N → S, ContDiff ℝ ∞ χ → HasCompactSupport χ → IsGaugeInvariant θ χ →
      ∫ z, ⟪d4J θ (chJp - chS) χ z, p.1 z⟫_ℂ = 0) :
    (p.1, p.2 0) ∈ ((d4D θ h m (bv 4)).closedOp volume).graph ∧
      1 / 3 * ∑ i, ‖p.2 i‖ ^ 2 = ‖p.2 0‖ ^ 2 := by
  have hD (i : Fin 3) := isLocallyBounded_d4D (θ := θ) h m (bv (threeCharges i))
  refine ⟨FirstOrder.mem_graph_closedOp_of_mem_formGraph
    (D := d4Three θ h m) (hD 0) hp, ?_⟩
  -- the polarised identity, first for test functions in the first argument
  have key : ∑ i, ⟪p.2 i, p.2 i⟫_ℂ = 3 * ⟪p.2 0, p.2 0⟫_ℂ := by
    have hcl : IsClosed {q : Lp S 2 (volume : Measure (d4Bos k N)) ×
        (Fin 3 → Lp S 2 (volume : Measure (d4Bos k N))) |
          ∑ i, ⟪q.2 i, p.2 i⟫_ℂ = 3 * ⟪q.2 0, p.2 0⟫_ℂ} :=
      isClosed_eq (by fun_prop) (by fun_prop)
    refine closure_minimal (fun q hq => ?_) hcl hp
    obtain ⟨χ, hg, hχ, hc, -, h2⟩ := hq
    have cD (i : Fin 3) := contDiff_d4D_apply (θ := θ) h m (bv (threeCharges i)) hχ
    have sD (i : Fin 3) := hasCompactSupport_d4D_apply (θ := θ) h m (bv (threeCharges i)) hc
    have cDD (i : Fin 3) := contDiff_d4D_apply (θ := θ) h m (bv (threeCharges i)) (cD i)
    have sDD (i : Fin 3) := hasCompactSupport_d4D_apply (θ := θ) h m (bv (threeCharges i)) (sD i)
    have e1 (i : Fin 3) : ⟪q.2 i, p.2 i⟫_ℂ =
        ∫ z, ⟪(d4D θ h m (bv (threeCharges i))).apply
          ((d4D θ h m (bv (threeCharges i))).apply χ) z, p.1 z⟫_ℂ := by
      have h3 := (FirstOrder.mem_graph_closedOp_iff (hD i)).1
        (FirstOrder.mem_graph_closedOp_of_mem_formGraph (D := d4Three θ h m) (hD i) hp) _
          (cD i) (sD i)
      have h4 : (d4D θ h m (bv (threeCharges i))).formalAdjoint =
          d4D θ h m (bv (threeCharges i)) := superOp_formalAdjoint _ hθ
      rw [h4] at h3
      rw [← h3, L2.inner_def]
      exact integral_congr_ae ((h2 i).mono fun z hz => by simp only [hz])
    have i1 (i : Fin 3) : Integrable fun z => ⟪(d4D θ h m (bv (threeCharges i))).apply
        ((d4D θ h m (bv (threeCharges i))).apply χ) z, p.1 z⟫_ℂ :=
      ((cDD i).continuous.memLp_of_hasCompactSupport (sDD i)).integrable_inner ℂ (Lp.memLp p.1)
    have h3 (z : d4Bos k N) := sum_sq_eq_sector hθ h m (hχ.of_le (by simp)) hg z
    change ∑ i, ⟪q.2 i, p.2 i⟫_ℂ = 3 * ⟪q.2 0, p.2 0⟫_ℂ
    simp only [e1]
    rw [← integral_finsetSum _ fun i _ => i1 i, ← sub_eq_zero, ← integral_const_mul,
      ← integral_sub (integrable_finsetSum _ fun i _ => i1 i) ((i1 0).const_mul 3)]
    have h4 (z : d4Bos k N) : ∑ i, ⟪(d4D θ h m (bv (threeCharges i))).apply
        ((d4D θ h m (bv (threeCharges i))).apply χ) z, p.1 z⟫_ℂ -
        3 * ⟪(d4D θ h m (bv (threeCharges 0))).apply
          ((d4D θ h m (bv (threeCharges 0))).apply χ) z, p.1 z⟫_ℂ =
        ((4 * m : ℝ) : ℂ) * ⟪d4J θ (chJp - chS) χ z, p.1 z⟫_ℂ := by
      rw [← sum_inner, h3 z, inner_add_left, ← Complex.coe_smul, ← Complex.coe_smul,
        inner_smul_left, inner_smul_left, Complex.conj_ofReal, Complex.conj_ofReal]
      simp only [threeCharges, Matrix.cons_val_zero]
      push_cast
      ring
    simp only [h4]
    rw [integral_const_mul, hP χ hχ hc hg, mul_zero]
  simp only [inner_self_eq_norm_sq_to_K, Complex.coe_algebraMap] at key
  have h1 : ∑ i, ‖p.2 i‖ ^ 2 = 3 * ‖p.2 0‖ ^ 2 := by exact_mod_cast key
  rw [h1]
  ring

/-! ### Examples for the hypotheses -/

/-- The hypotheses of the theorems of this file and of `D4LowerBound` hold for a function which is
not `0`: for all `k`, `N`, `h` and `m` the form domain contains a function `ψ ≠ 0` with
`|x| ψ ∈ L²` and `(J_+ - S) ψ = 0`. -/
theorem exists_mem_d4FormGraph_sector [Nontrivial S] (hθ : IsCliffordRep θ)
    (h m : ℝ) :
    ∃ p ∈ d4FormGraph (k := k) (N := N) θ h m, p.1 ≠ 0 ∧
      Integrable (fun z => normSqX z * ‖p.1 z‖ ^ 2) ∧
      ∀ χ : d4Bos k N → S, ContDiff ℝ ∞ χ → HasCompactSupport χ → IsGaugeInvariant θ χ →
        ∫ z, ⟪d4J θ (chJp - chS) χ z, p.1 z⟫_ℂ = 0 := by
  obtain ⟨φ, hφ, hc, h0, hg, hP⟩ := exists_sector (k := k) (N := N) hθ
  obtain ⟨p, hp, h1, -⟩ := exists_mem_d4FormGraph h m hφ hc hg
  refine ⟨p, hp, fun h2 => h0 ?_, ?_, fun χ hχ hχc _ => ?_⟩
  · refine (hφ.continuous.ae_eq_iff_eq volume continuous_const).1 (h1.symm.trans ?_)
    rw [h2]
    exact Lp.coeFn_zero _ _ _
  · exact (integrable_mul_norm_sq_of_test continuous_normSqX hφ.continuous hc).congr
      (h1.mono fun z hz => by simp only [hz])
  · have h3 : ∫ z, ⟪d4J θ (chJp - chS) χ z, φ z⟫_ℂ = ∫ z, ⟪χ z, d4J θ (chJp - chS) φ z⟫_ℂ := by
      refine integral_inner_rotOp volume hθ ?_ ?_ (hχ.of_le (by simp)) (hφ.of_le (by simp)) hc
      · rw [FieldContent.adjoint_onBos, adjoint_spin, sector_transpose, spin_neg]
        ext1 z
        simp
      · rw [FieldContent.adjoint_onFer, adjoint_spin, isGamma_Gam.transpose_spinRep,
          sector_transpose, spinRep_neg, spin_neg, FieldContent.onFer_neg]
    have h4 : ∫ z, ⟪d4J θ (chJp - chS) χ z, p.1 z⟫_ℂ = ∫ z, ⟪d4J θ (chJp - chS) χ z, φ z⟫_ℂ :=
      integral_congr_ae (h1.mono fun z hz => by simp only [hz])
    rw [h4, h3]
    simp [hP]

/-- The same, together with a representation of the Clifford relations. -/
example (k N : ℕ) (h m : ℝ) :
    let S := EuclideanSpace ℂ (Finset (Fin (Module.finrank ℝ (d4Fer k N))))
    ∃ θ : d4Fer k N →ₗ[ℝ] S →L[ℂ] S, IsCliffordRep θ ∧ ∃ p ∈ d4FormGraph θ h m, p.1 ≠ 0 ∧
      Integrable fun z => normSqX z * ‖p.1 z‖ ^ 2 := by
  intro S
  obtain ⟨θ, hθ⟩ := exists_isCliffordRep (d4Fer k N)
  obtain ⟨p, hp, h1, h2, -⟩ := exists_mem_d4FormGraph_sector hθ h m
  exact ⟨θ, hθ, p, hp, h1, h2⟩

end LeanD0D4
