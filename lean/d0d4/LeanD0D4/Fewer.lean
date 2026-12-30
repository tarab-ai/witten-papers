/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import LeanD0D4.Criterion
import LeanD0D4.Potential
import LeanD0D4.Singlets

/-!
# The models with three and five matrices (claim 8.1)

Context (true and complete): pure mathematics and mathematical physics, formal proofs in Lean 4 of
operator identities for matrix models. Nothing here concerns cryptography or security.

Paper: papers/no-bound-states, Section 2, **Lemma 2.1** (claim 8.1): the square of the supercharge
`D_v(h, m)` of the matrix models with `d = 3` and `d = 5` matrices.

  * `fewD`                  the supercharge `D_v(h, m)`, formula (2.1) of the paper
  * `fewH`                  the Hamiltonian `½p² + U + (i/2) θᵗ(c m T - h ∑ ad(x_j) γ_j) θ`
  * `lemma_2_1_three`       `d = 3`: the square on all functions of class `C²`
  * `lemma_2_1_three_inv`   `d = 3`: the square on gauge invariants, as in the paper
  * `rotOf_three_mean`      `d = 3`: the mean of `R(v)` is `0`
  * `fewH_three_eq_mean`    `d = 3`: `H` is the mean of the `D_v²`, on all functions of class `C²`
  * `fewH_three_nonneg`     `d = 3`: `H ≥ 0`
  * `lemma_2_1_five`, `lemma_2_1_five_inv`, `Xmat_mean`, `rotOf_five_mean`   the same for `d = 5`

## What is assumed

Nothing beyond the statements. `θ` is a representation of the Clifford relations
`{θ(v), θ(w)} = ⟨v, w⟩` by symmetric operators on a complex space `S` with scalar product
(`IsCliffordRep`); it exists for every number of fermions (`exists_isCliffordRep`). Gauge invariant
functions `φ ≠ 0` exist for every Lie algebra (`exists_fewInvariant`).

## Differences to the paper

* In the paper `𝔤` is compact and semisimple. Here it is a real Lie algebra of finite dimension with
  an invariant scalar product (`MetricLie`).
* The matrices `γ_i` are fixed (`gam3 ε`, `gam5 ε`), one family for each sign `ε = ± 1`. The paper
  allows every choice.
* The paper states the lemma on gauge invariants (`lemma_2_1_three_inv`, `lemma_2_1_five_inv`). The
  theorems `lemma_2_1_three`, `lemma_2_1_five` hold on all functions of class `C²` and contain the
  gauge term `h G(l(x)) φ`. That `H` is the mean of the `D_v²`, and `H ≥ 0`, hold on all functions.
* The sign `±` in "the mean of `R(v)` is `± E_45`" is `ε`, where `γ_1 γ_2 γ_3 γ_4 γ_5 = -ε`.
* `h` and `m` are arbitrary real numbers, not only `h, m ≥ 0`.
* Sign of the bilinear terms: in this file `θᵗBθ` is `∑ e f, B_ef θ(e) θ(f)`, as in the paper, that
  is, `-cliffordBilin θ B` for a skew matrix `B`. In `WallSquare.lean` it is `cliffordBilin θ B`.
-/

open Finset InnerProductSpace MeasureTheory Laplacian
open scoped Matrix ContDiff
open ContinuousLinearMap (adjoint)

namespace LeanD0D4

variable {𝔤 : Type*} [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  (C : MetricLie 𝔤)
variable {d N : ℕ} {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S]
  (θ : Bos (Fin N) 𝔤 →ₗ[ℝ] S →L[ℂ] S)
  (γ : Fin d → Matrix (Fin N) (Fin N) ℝ) (s : Fin d → ℝ) (T : Matrix (Fin N) (Fin N) ℝ)

/-! ### Definitions -/

/-- The part of order zero of the supercharge:
`-h ∑ i < j, γ_i γ_j v ⊗ [x_i, x_j] + m ∑ i, s_i γ_i T v ⊗ x_i`. -/
noncomputable def fewV (h m : ℝ) (v : Fin N → ℝ) (x : Bos (Fin d) 𝔤) : Bos (Fin N) 𝔤 :=
  WithLp.toLp 2 fun α =>
    -(h • ∑ i, ∑ j, if i < j then ((γ i * γ j) *ᵥ v) α • C.br (x i) (x j) else 0) +
      m • ∑ i, s i • ((γ i * T) *ᵥ v) α • x i

/-- **The supercharge**
`D_v(h, m) = ∑ θ(γ_i v)·p_i - h ∑ i < j, θ(γ_i γ_j v)·[x_i, x_j] + m ∑ s_i θ(γ_i T v)·x_i`,
`p = -i∇`. -/
noncomputable def fewD (h m : ℝ) (v : Fin N → ℝ) : FirstOrder ℂ (Bos (Fin d) 𝔤) S S :=
  superOp θ (vertex fun i => γ i *ᵥ v) (fewV C γ s T h m v)

/-- The generator of the gauge transformation `u ∈ 𝔤` on bosons and fermions. -/
noncomputable def fewGauge (u : 𝔤) : (Bos (Fin d) 𝔤 → S) → Bos (Fin d) 𝔤 → S :=
  rotOp θ (C.adAll u) (C.adAll u)

/-- `φ` is invariant under gauge transformations. -/
def FewInvariant (φ : Bos (Fin d) 𝔤 → S) : Prop := ∀ u x, fewGauge C θ u φ x = 0

/-- `J(R)`: the generator of the rotation `R ∈ so(d)` on bosons and fermions; on the fermions it is
`¼ ∑ K L, R_KL γ_K γ_L`. -/
noncomputable def fewJ (R : Matrix (Fin d) (Fin d) ℝ) :
    (Bos (Fin d) 𝔤 → S) → Bos (Fin d) 𝔤 → S := rotOp θ (spin R) (spin (spinRep γ R))

/-- **The Hamiltonian** `½p² + U + (i/2) θᵗ(c m T - h ∑ ad(x_j) γ_j) θ`. Here
`θᵗ B θ = ∑ e f, B_ef θ(e) θ(f)`, and this is `-cliffordBilin θ B` for a skew matrix `B`, because
`cliffordBilin θ B = ∑ e, θ(e) θ(B e)`. -/
noncomputable def fewH (c h m : ℝ) (U : Bos (Fin d) 𝔤 → ℝ) (φ : Bos (Fin d) 𝔤 → S)
    (x : Bos (Fin d) 𝔤) : S :=
  -((1 / 2 : ℝ) • Δ φ x) + U x • φ x - (Complex.I / 2) •
    cliffordBilin θ ((c * m) • spin T - h • ∑ j, spin (γ j) ∘L C.adAll (x j)) (φ x)

/-- `d = 3`: `2U = ∑_cyc |h[x_a, x_b] - 2m x_c|²` -/
noncomputable def U3 (h m : ℝ) (x : Bos (Fin 3) 𝔤) : ℝ :=
  1 / 2 * ∑ c : Fin 3, ‖h • C.br (x (c + 1)) (x (c + 2)) - (2 * m) • x c‖ ^ 2

/-- `d = 5`: `2U = ∑_cyc |h[x_a, x_b] - 2m x_c|² + ∑ h²|[x_i, x_j]|² + m²(|x_4|² + |x_5|²)`; the
first sum over the cyclic permutations of `1, 2, 3`, the second one over `i < j`, `j ≥ 4`. -/
noncomputable def U5 (h m : ℝ) (x : Bos (Fin 5) 𝔤) : ℝ :=
  1 / 2 * (‖h • C.br (x 0) (x 1) - (2 * m) • x 2‖ ^ 2 +
    ‖h • C.br (x 1) (x 2) - (2 * m) • x 0‖ ^ 2 + ‖h • C.br (x 2) (x 0) - (2 * m) • x 1‖ ^ 2 +
    ∑ i : Fin 5, ∑ j : Fin 5, (if i < j ∧ 3 ≤ j.val then h ^ 2 * ‖C.br (x i) (x j)‖ ^ 2 else 0) +
    m ^ 2 * (‖x 3‖ ^ 2 + ‖x 4‖ ^ 2))

/-- `𝒳(v) = (i/2) θᵗ (X_v ⊗ 1) θ`, a fermion bilinear in the commutant `sp(1)` of the `γ_i`. -/
noncomputable def chiOp (θ : Bos (Fin 8) 𝔤 →ₗ[ℝ] S →L[ℂ] S) (ε : ℝ) (v : Fin 8 → ℝ) :
    S →L[ℂ] S :=
  -((Complex.I / 2) • cliffordBilin θ (spin (Xmat ε v)))

/-! ### The general form -/

variable {C θ γ s T} {h m : ℝ}

/-- A sum over `i < j` as half of the sum over all pairs. -/
theorem sum_lt_eq_half {𝔤 : Type*} [AddCommGroup 𝔤] [Module ℝ 𝔤] {F : Fin d → Fin d → 𝔤}
    (h0 : ∀ i, F i i = 0) (h1 : ∀ i j, F j i = F i j) :
    ∑ i, ∑ j, (if i < j then F i j else 0) = (1 / 2 : ℝ) • ∑ i, ∑ j, F i j := by
  have h2 (i j : Fin d) : F i j = (if i < j then F i j else 0) + if j < i then F j i else 0 := by
    rcases lt_trichotomy i j with h | h | h
    · simp [h, h.le]
    · simp [h, h0]
    · simp [h, h.le, h1]
  have h3 : ∑ i, ∑ j, F i j = (2 : ℝ) • ∑ i, ∑ j, (if i < j then F i j else 0) := by
    calc ∑ i, ∑ j, F i j
        = ∑ i, ∑ j, ((if i < j then F i j else 0) + if j < i then F j i else 0) :=
          sum_congr rfl fun i _ => sum_congr rfl fun j _ => h2 i j
      _ = _ := by
          simp only [sum_add_distrib]
          rw [sum_comm (f := fun i j => if j < i then F j i else 0), two_smul]
  rw [h3, smul_smul]
  norm_num

/-- The potential part in the notation of the general theorem. -/
theorem fewV_eq (hγ : IsGamma γ) (v : Fin N → ℝ) (x : Bos (Fin d) 𝔤) :
    fewV C γ s T h m v x = -(h • C.quadF (fun K L => (1 / 2 : ℝ) • (γ K * γ L) *ᵥ v) x) +
      m • vertex (fun K => s K • (γ K * T) *ᵥ v) x := by
  ext α
  simp only [fewV, PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply, SkewBracket.quadF_apply,
    vertex_apply, Pi.smul_apply, smul_assoc, ← smul_sum]
  rw [sum_lt_eq_half (fun i => by rw [C.br_self, smul_zero]) fun i j => ?_]
  rcases eq_or_ne i j with rfl | hij
  · rfl
  · rw [C.br_swap, hγ.mul_comm_of_ne hij.symm, Matrix.neg_mulVec, Pi.neg_apply, neg_smul_neg]

theorem fewV_eq_V (hγ : IsGamma γ) (v : Fin N → ℝ) :
    fewV C γ s T h m v = (allFields (Fin d) (Fin N) 𝔤).V C.toSkewBracket γ s T h m v := by
  funext x
  rw [fewV_eq hγ, FieldContent.V, FieldContent.B, FieldContent.L, FieldContent.quad,
    FieldContent.lin_apply, FieldContent.toFer_allFields, FieldContent.toFer_allFields,
    FieldContent.bos_allFields]

theorem contDiff_fewV (hγ : IsGamma γ) (v : Fin N → ℝ) : ContDiff ℝ ∞ (fewV C γ s T h m v) := by
  rw [show fewV C γ s T h m v = _ from funext (fewV_eq hγ v)]
  have h1 : ContDiff ℝ ∞ fun x : Bos (Fin d) 𝔤 =>
      (vertex (fun K => s K • (γ K * T) *ᵥ v) x : Bos (Fin N) 𝔤) :=
    ContinuousLinearMap.contDiff _
  exact ((C.contDiff_quadF _).const_smul h).neg.add (h1.const_smul m)

/-- **The square of the supercharge**, with the potential `½ |V_v|²`. -/
theorem fewD_apply_apply (hγ : IsGamma γ) (hF : Fierz γ) (hθ : IsCliffordRep θ) {v : Fin N → ℝ}
    (hv : v ⬝ᵥ v = 1) (hR : (rotOf γ s T v)ᵀ = -rotOf γ s T v) {M : Matrix (Fin N) (Fin N) ℝ}
    (hM : ∑ K, s K • (γ K * T * Matrix.vecMulVec v v * γ K -
      γ K * Matrix.vecMulVec v v * Tᵀ * γ K) = spinRep γ (rotOf γ s T v) + M)
    {φ : Bos (Fin d) 𝔤 → S} (hφ : ContDiff ℝ 2 φ) (x : Bos (Fin d) 𝔤) :
    (fewD C θ γ s T h m v).apply ((fewD C θ γ s T h m v).apply φ) x =
      -((1 / 2 : ℝ) • Δ φ x) + (‖fewV C γ s T h m v x‖ ^ 2 / 2) • φ x - (Complex.I / 2) •
        cliffordBilin θ (m • spin M - h • ∑ j, spin (γ j) ∘L C.adAll (x j)) (φ x) +
      m • fewJ θ γ (rotOf γ s T v) φ x + h • fewGauge C θ (∑ i, (v ⬝ᵥ γ i *ᵥ v) • x i) φ x := by
  have h1 : fewD C θ γ s T h m v =
      (allFields (Fin d) (Fin N) 𝔤).D C.toSkewBracket θ γ s T h m v := by
    rw [fewD, fewV_eq_V hγ, FieldContent.D]
    congr 1
    ext x : 1
    exact (FieldContent.toFer_allFields _).symm
  have h2 := (FieldContent.compatible_allFields C.toSkewBracket v).D_apply_apply (h := h) (m := m)
    hγ hF hθ hv hR hM hφ x
  rw [h1, h2, fewV_eq_V hγ, FieldContent.G, FieldContent.J, FieldContent.onFer_allFields,
    FieldContent.onFer_allFields, FieldContent.onFer_allFields, FieldContent.onBos_allFields,
    FieldContent.onBos_allFields, FieldContent.bos_allFields, gaugePar_apply, fewJ, fewGauge]
  abel

/-- **Gauge invariant functions exist**: for every Lie algebra and every representation of the
fermions there is a smooth gauge invariant function `φ ≠ 0` with compact support. -/
theorem exists_fewInvariant (C : MetricLie 𝔤) [Nontrivial S] (hθ : IsCliffordRep θ)
    (hT : Tᵀ = -T) (hTT : T * T = -1) : ∃ φ : Bos (Fin d) 𝔤 → S,
      ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ φ ≠ 0 ∧ FewInvariant C θ φ := by
  have hJ : adjoint (spin T : Bos (Fin N) 𝔤 →L[ℝ] Bos (Fin N) 𝔤) = -spin T := by
    rw [adjoint_spin, hT, spin_neg]
  obtain ⟨ψ, hψ, hv⟩ := hθ.exists_vacuum hJ fun v => by
    rw [← ContinuousLinearMap.comp_apply, spin_comp, hTT, spin_neg, spin_one]
    rfl
  have h1 (u : 𝔤) : cliffordBilin θ (C.adAll u) ψ = 0 := by
    rw [hθ.cliffordBilin_vacuum hJ (C.adjoint_adAll u) (C.adAll_comp_spin u T).symm hv,
      trace_spin_comp_adAll]
    simp
  obtain ⟨χ, _, hχ, hc, _, hχ1, _, _, hr⟩ := exists_radial_cutoff_seq (Bos (Fin d) 𝔤)
  refine ⟨fun x => χ 0 x • ψ, (hχ 0).smul contDiff_const, (hc 0).smul_right, fun h => ?_,
    fun u x => ?_⟩
  · have h2 := congrFun h 0
    simp [hχ1 0 0, hψ] at h2
  · have h2 : rotOp θ (C.adAll u) (C.adAll u) (fun _ : Bos (Fin d) 𝔤 => ψ) x = 0 := by
      simp [rotOp, h1]
    rw [fewGauge, rotOp_fun_smul ((hχ 0).differentiable (by simp) x) (differentiableAt_const _)
      (hr 0 x _ (C.adjoint_adAll u)), h2, smul_zero]

/-! ### Three matrices -/

/-- The coefficients of the terms of third order: `±12` for the permutations of the first three
indices, and `0` else. -/
def cubTab (K L M : ℕ) : ℤ :=
  bif Nat.ble K 2 && Nat.ble L 2 && Nat.ble M 2 then
    6 * (((K : ℤ) - L) * ((L : ℤ) - M) * ((M : ℤ) - K)) else 0

/-- The potential for `d = 3`. -/
theorem norm_sq_fewV_three {ε : ℝ} (hε : ε = 1 ∨ ε = -1) {v : Fin 4 → ℝ} (hv : v ⬝ᵥ v = 1)
    (x : Bos (Fin 3) 𝔤) :
    ‖fewV C (gam3 ε) s3 (T3 ε) h m v x‖ ^ 2 / 2 = U3 C h m x := by
  have hγ := isGamma_gam3 hε
  have hTT := T3_transpose_mul hε
  obtain ⟨e, he, rfl⟩ := exists_sgnTab hε
  have hc : (PauliString.allBelow 2 fun e => Table.cubicCheck 2 4 3 (tab3 e) (fun _ => 2)
    (tabT 2 4 (tab3 e)) cubTab) = true := by decide +kernel
  rw [fewV_eq hγ, (table_gam3 e).norm_sq_potential hγ (s := s3) (fun K => by simp [s3])
    (T3_eq_eval e) hTT hv (PauliString.allBelow_iff.1 hc e he) C h m x]
  have h1 := C.br_self
  have h2 := C.br_swap (x 1) (x 0)
  have h3 := C.br_swap (x 2) (x 1)
  have h4 := C.br_swap (x 0) (x 2)
  have h5 := C.inner_br_cycle (x 1) (x 2) (x 0)
  have h6 := C.inner_br_cycle (x 2) (x 0) (x 1)
  simp [Fin.sum_univ_three, U3, s3, cubTab, h1, h2, h3, h4, norm_sub_sq_real, inner_smul_left,
    inner_smul_right, norm_smul, mul_pow]
  rw [h5, h6]
  ring

/-- **Lemma 2.1, `d = 3`, on all functions of class `C²`:**
`D_v(h, m)² = H(h, m) + m J(R(v)) + h G(∑ i, ⟨v, γ_i v⟩ x_i)`. -/
theorem lemma_2_1_three {θ : Bos (Fin 4) 𝔤 →ₗ[ℝ] S →L[ℂ] S} (hθ : IsCliffordRep θ) {ε : ℝ}
    (hε : ε = 1 ∨ ε = -1) (h m : ℝ) {v : EuclideanSpace ℝ (Fin 4)} (hv : ‖v‖ = 1)
    {φ : Bos (Fin 3) 𝔤 → S} (hφ : ContDiff ℝ 2 φ) (x : Bos (Fin 3) 𝔤) :
    (fewD C θ (gam3 ε) s3 (T3 ε) h m v).apply ((fewD C θ (gam3 ε) s3 (T3 ε) h m v).apply φ) x =
      fewH C θ (gam3 ε) (T3 ε) 3 h m (U3 C h m) φ x +
      m • fewJ θ (gam3 ε) (rotOf (gam3 ε) s3 (T3 ε) v) φ x +
      h • fewGauge C θ (∑ i, (v ⬝ᵥ gam3 ε i *ᵥ v) • x i) φ x := by
  have hv' := dot_self_of_norm_eq_one hv
  rw [fewD_apply_apply (isGamma_gam3 hε) (fierz_gam3 hε) hθ hv' (transpose_rotOf_gam3 hε v)
    (mass_gam3 hε hv') hφ x, norm_sq_fewV_three hε hv', fewH, spin_smul, smul_smul, mul_comm m]

/-- **Lemma 2.1, `d = 3`**, on gauge invariants: `D_v(h, m)² = H(h, m) + m J(R(v))`. -/
theorem lemma_2_1_three_inv {θ : Bos (Fin 4) 𝔤 →ₗ[ℝ] S →L[ℂ] S} (hθ : IsCliffordRep θ) {ε : ℝ}
    (hε : ε = 1 ∨ ε = -1) (h m : ℝ) {v : EuclideanSpace ℝ (Fin 4)} (hv : ‖v‖ = 1)
    {φ : Bos (Fin 3) 𝔤 → S} (hφ : ContDiff ℝ 2 φ) (hg : FewInvariant C θ φ) (x : Bos (Fin 3) 𝔤) :
    (fewD C θ (gam3 ε) s3 (T3 ε) h m v).apply ((fewD C θ (gam3 ε) s3 (T3 ε) h m v).apply φ) x =
      fewH C θ (gam3 ε) (T3 ε) 3 h m (U3 C h m) φ x +
      m • fewJ θ (gam3 ε) (rotOf (gam3 ε) s3 (T3 ε) v) φ x := by
  rw [lemma_2_1_three hθ hε h m hv hφ x, hg, smul_zero, add_zero]

/-- A sum of generators is the generator of the sum. -/
theorem sum_rotOp {ι : Type*} [Fintype ι] {κ : Type*} [Fintype κ]
    {θ : Bos (Fin N) 𝔤 →ₗ[ℝ] S →L[ℂ] S} (A : ι → Bos κ 𝔤 →L[ℝ] Bos κ 𝔤)
    (B : ι → Bos (Fin N) 𝔤 →L[ℝ] Bos (Fin N) 𝔤) (φ : Bos κ 𝔤 → S) (x : Bos κ 𝔤) :
    ∑ r, rotOp θ (A r) (B r) φ x = rotOp θ (∑ r, A r) (∑ r, B r) φ x := by
  simp only [rotOp, map_sum, _root_.sum_apply, smul_sum, sum_neg_distrib, ← sum_add_distrib]

theorem rotOp_zero {κ : Type*} [Fintype κ] (θ : Bos (Fin N) 𝔤 →ₗ[ℝ] S →L[ℂ] S)
    (φ : Bos κ 𝔤 → S) (x : Bos κ 𝔤) : rotOp θ 0 0 φ x = 0 := by
  simp [rotOp]

/-- **`H` is the mean of the `D_v²`** over an orthonormal basis, for `d = 3`, on all functions of
class `C²`. The gauge terms cancel in the mean because the `γ_i` have trace `0`. -/
theorem fewH_three_eq_mean {θ : Bos (Fin 4) 𝔤 →ₗ[ℝ] S →L[ℂ] S} (hθ : IsCliffordRep θ) {ε : ℝ}
    (hε : ε = 1 ∨ ε = -1) (h m : ℝ) (b : OrthonormalBasis (Fin 4) ℝ (EuclideanSpace ℝ (Fin 4)))
    {φ : Bos (Fin 3) 𝔤 → S} (hφ : ContDiff ℝ 2 φ) (x : Bos (Fin 3) 𝔤) :
    fewH C θ (gam3 ε) (T3 ε) 3 h m (U3 C h m) φ x = (1 / 4 : ℝ) • ∑ r,
      (fewD C θ (gam3 ε) s3 (T3 ε) h m (b r)).apply
        ((fewD C θ (gam3 ε) s3 (T3 ε) h m (b r)).apply φ) x := by
  have h1 : ∑ r, fewJ θ (gam3 ε) (rotOf (gam3 ε) s3 (T3 ε) (b r)) φ x = 0 := by
    simp only [fewJ]
    rw [sum_rotOp, ← spin_sum, ← spin_sum, ← spinRep_sum, rotOf_three_mean hε b, spinRep_zero,
      spin_zero, spin_zero, rotOp_zero]
  have h2 : ∑ r, fewGauge C θ (∑ i, ((b r).ofLp ⬝ᵥ gam3 ε i *ᵥ (b r).ofLp) • x i) φ x = 0 := by
    simp only [fewGauge]
    have h3 : ∑ r, ∑ i, ((b r).ofLp ⬝ᵥ gam3 ε i *ᵥ (b r).ofLp) • x i = 0 := by
      rw [sum_comm]
      simp only [← sum_smul, sum_dot_basis, trace_gam3 hε, zero_smul, sum_const_zero]
    rw [sum_rotOp, ← C.adAll_sum, ← C.adAll_sum, h3, C.adAll_zero, C.adAll_zero, rotOp_zero]
  simp only [lemma_2_1_three hθ hε h m (b.norm_eq_one _) hφ x, sum_add_distrib, ← smul_sum, h1, h2]
  simp [← Nat.cast_smul_eq_nsmul ℝ, smul_smul]

/-- **`H ≥ 0`** for `d = 3`, on smooth functions with compact support, because `H` is the mean of
the `D_v²`. -/
theorem fewH_three_nonneg [CompleteSpace S] {θ : Bos (Fin 4) 𝔤 →ₗ[ℝ] S →L[ℂ] S}
    (hθ : IsCliffordRep θ) {ε : ℝ} (hε : ε = 1 ∨ ε = -1) (h m : ℝ) [MeasurableSpace 𝔤]
    [BorelSpace 𝔤] {φ : Bos (Fin 3) 𝔤 → S} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    0 ≤ (∫ x, ⟪φ x, fewH C θ (gam3 ε) (T3 ε) 3 h m (U3 C h m) φ x⟫_ℂ).re := by
  set b := EuclideanSpace.basisFun (Fin 4) ℝ
  set D := fun r => fewD C θ (gam3 ε) s3 (T3 ε) h m (b r)
  have hV (r : Fin 4) := contDiff_fewV (C := C) (s := s3) (T := T3 ε) (h := h) (m := m)
    (isGamma_gam3 hε) (b r)
  have h1 (r : Fin 4) : Integrable fun x => ⟪φ x, (D r).apply ((D r).apply φ) x⟫_ℂ := by
    have h2 := contDiff_superOp_apply (θ := θ) (vertex fun i => gam3 ε i *ᵥ (b r).ofLp) (hV r)
      (contDiff_superOp_apply (θ := θ) (vertex fun i => gam3 ε i *ᵥ (b r).ofLp) (hV r) hφ)
    refine (hφ.continuous.inner h2.continuous).integrable_of_hasCompactSupport ?_
    exact hc.mono fun x hx h0 => hx (by simp [h0])
  have h2 (r : Fin 4) : ((∫ x, ‖(D r).apply φ x‖ ^ 2 : ℝ) : ℂ) =
      ∫ x, ⟪φ x, (D r).apply ((D r).apply φ) x⟫_ℂ :=
    integral_norm_sq_superOp_apply _ _ hθ (hV r) hφ hc
  have h3 (x : Bos (Fin 3) 𝔤) : ⟪φ x, fewH C θ (gam3 ε) (T3 ε) 3 h m (U3 C h m) φ x⟫_ℂ =
      ((1 / 4 : ℝ) : ℂ) * ∑ r, ⟪φ x, (D r).apply ((D r).apply φ) x⟫_ℂ := by
    rw [fewH_three_eq_mean hθ hε h m b (hφ.of_le (by simp)), ← Complex.coe_smul, inner_smul_right,
      inner_sum]
  have h4 : ∫ x, ⟪φ x, fewH C θ (gam3 ε) (T3 ε) 3 h m (U3 C h m) φ x⟫_ℂ =
      ((1 / 4 * ∑ r, ∫ x, ‖(D r).apply φ x‖ ^ 2 : ℝ) : ℂ) := by
    simp only [h3]
    rw [Complex.ofReal_mul, Complex.ofReal_sum, integral_const_mul,
      integral_finsetSum _ fun r _ => h1 r]
    simp only [h2]
  rw [h4, Complex.ofReal_re]
  positivity

/-! ### Five matrices -/

/-- The potential for `d = 5`. -/
theorem norm_sq_fewV_five {ε : ℝ} (hε : ε = 1 ∨ ε = -1) {v : Fin 8 → ℝ} (hv : v ⬝ᵥ v = 1)
    (x : Bos (Fin 5) 𝔤) :
    ‖fewV C (gam5 ε) s5 (T5 ε) h m v x‖ ^ 2 / 2 = U5 C h m x := by
  have hγ := isGamma_gam5 hε
  have hTT := T5_transpose_mul hε
  obtain ⟨e, he, rfl⟩ := exists_sgnTab hε
  have hc : (PauliString.allBelow 2 fun e => Table.cubicCheck 3 8 5 (tab5 e) s5Tab
    (tabT 3 8 (tab5 e)) cubTab) = true := by decide +kernel
  rw [fewV_eq hγ, (table_gam5 e).norm_sq_potential hγ s5_eq
    (T5_eq_eval e) hTT hv (PauliString.allBelow_iff.1 hc e he) C h m x]
  have h1 := C.br_self
  have h2 := C.br_swap (x 1) (x 0)
  have h3 := C.br_swap (x 2) (x 1)
  have h4 := C.br_swap (x 0) (x 2)
  have h5 := C.inner_br_cycle (x 1) (x 2) (x 0)
  have h6 := C.inner_br_cycle (x 2) (x 0) (x 1)
  have h7 (i j : Fin 5) : ‖C.br (x i) (x j)‖ = ‖C.br (x j) (x i)‖ := by rw [C.br_swap, norm_neg]
  simp [Fin.sum_univ_five, U5, s5, cubTab, h1, h2, h3, h4, h7 3 0, h7 3 1, h7 3 2, h7 4 0, h7 4 1,
    h7 4 2, h7 4 3, norm_sub_sq_real, inner_smul_left, inner_smul_right, norm_smul, mul_pow]
  rw [h5, h6]
  ring

/-- **Lemma 2.1, `d = 5`, on all functions of class `C²`:**
`D_v(h, m)² = H_0(h, m) + m (J(R(v)) + 𝒳(v)) + h G(∑ i, ⟨v, γ_i v⟩ x_i)`. -/
theorem lemma_2_1_five {θ : Bos (Fin 8) 𝔤 →ₗ[ℝ] S →L[ℂ] S} (hθ : IsCliffordRep θ) {ε : ℝ}
    (hε : ε = 1 ∨ ε = -1) (h m : ℝ) {v : EuclideanSpace ℝ (Fin 8)} (hv : ‖v‖ = 1)
    {φ : Bos (Fin 5) 𝔤 → S} (hφ : ContDiff ℝ 2 φ) (x : Bos (Fin 5) 𝔤) :
    (fewD C θ (gam5 ε) s5 (T5 ε) h m v).apply ((fewD C θ (gam5 ε) s5 (T5 ε) h m v).apply φ) x =
      fewH C θ (gam5 ε) (T5 ε) (3 / 2) h m (U5 C h m) φ x +
      m • (fewJ θ (gam5 ε) (rotOf (gam5 ε) s5 (T5 ε) v) φ x + chiOp θ ε v (φ x)) +
      h • fewGauge C θ (∑ i, (v ⬝ᵥ gam5 ε i *ᵥ v) • x i) φ x := by
  have hv' := dot_self_of_norm_eq_one hv
  rw [fewD_apply_apply (isGamma_gam5 hε) (fierz_gam5 hε) hθ hv' (transpose_rotOf_gam5 hε v)
    (mass_gam5 hε hv') hφ x, norm_sq_fewV_five hε hv', fewH, spin_add, spin_smul, chiOp]
  simp only [map_add, map_sub, map_smul, _root_.add_apply, _root_.sub_apply, _root_.smul_apply,
    _root_.neg_apply]
  module

/-- **Lemma 2.1, `d = 5`**, on gauge invariants:
`D_v(h, m)² = H_0(h, m) + m (J(R(v)) + 𝒳(v))`. -/
theorem lemma_2_1_five_inv {θ : Bos (Fin 8) 𝔤 →ₗ[ℝ] S →L[ℂ] S} (hθ : IsCliffordRep θ) {ε : ℝ}
    (hε : ε = 1 ∨ ε = -1) (h m : ℝ) {v : EuclideanSpace ℝ (Fin 8)} (hv : ‖v‖ = 1)
    {φ : Bos (Fin 5) 𝔤 → S} (hφ : ContDiff ℝ 2 φ) (hg : FewInvariant C θ φ) (x : Bos (Fin 5) 𝔤) :
    (fewD C θ (gam5 ε) s5 (T5 ε) h m v).apply ((fewD C θ (gam5 ε) s5 (T5 ε) h m v).apply φ) x =
      fewH C θ (gam5 ε) (T5 ε) (3 / 2) h m (U5 C h m) φ x +
      m • (fewJ θ (gam5 ε) (rotOf (gam5 ε) s5 (T5 ε) v) φ x + chiOp θ ε v (φ x)) := by
  rw [lemma_2_1_five hθ hε h m hv hφ x, hg, smul_zero, add_zero]

/-- The mean of `𝒳(v)` over an orthonormal basis is `0`. -/
theorem chiOp_mean (θ : Bos (Fin 8) 𝔤 →ₗ[ℝ] S →L[ℂ] S) {ε : ℝ} (hε : ε = 1 ∨ ε = -1)
    (b : OrthonormalBasis (Fin 8) ℝ (EuclideanSpace ℝ (Fin 8))) :
    ∑ r, chiOp θ ε (b r) = 0 := by
  simp only [chiOp, sum_neg_distrib, ← smul_sum, ← map_sum, ← spin_sum, Xmat_mean hε b]
  simp [spin_zero]

/-! ### Examples -/

/-- The hypotheses are satisfied for `su(2)`: there are fermions, and gauge invariant functions
`φ ≠ 0`. -/
example :
    let Θ := Bos (Fin 4) (EuclideanSpace ℝ (Fin 3))
    let S := EuclideanSpace ℂ (Finset (Fin (Module.finrank ℝ Θ)))
    ∃ θ : Θ →ₗ[ℝ] S →L[ℂ] S, IsCliffordRep θ ∧ ∃ φ : Bos (Fin 3) (EuclideanSpace ℝ (Fin 3)) → S,
      ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ φ ≠ 0 ∧ FewInvariant su2 θ φ := by
  intro Θ S
  obtain ⟨θ, hθ⟩ := exists_isCliffordRep (Bos (Fin 4) (EuclideanSpace ℝ (Fin 3)))
  exact ⟨θ, hθ, exists_fewInvariant su2 hθ (T3_transpose (.inl rfl)) (T3_mul_self (.inl rfl))⟩

/-- Rotations as sums of anticommutators for the five matrices of size 8. -/
example (C : MetricLie 𝔤) {θ : Bos (Fin 8) 𝔤 →ₗ[ℝ] S →L[ℂ] S} (hθ : IsCliffordRep θ) (h : ℝ)
    {R : Matrix (Fin 5) (Fin 5) ℝ} (hR : Rᵀ = -R) {φ : Bos (Fin 5) 𝔤 → S} {x : Bos (Fin 5) 𝔤}
    (hφ : DifferentiableAt ℝ φ x) := J_eq_sum_anticomm (isGamma_gam5 (.inl rfl)) (by simp)
      C.toSkewBracket hθ s5 (T5 1) h (EuclideanSpace.basisFun (Fin 8) ℝ) hR hφ

end LeanD0D4
