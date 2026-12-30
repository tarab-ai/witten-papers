/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import LeanD0D4.WallFlavour

/-!
# The bound states of D0-branes at the end of the world

Context (true and complete): pure mathematics and mathematical physics, formal proofs in Lean 4 of
operator identities for matrix models. Nothing here concerns cryptography or security.

The whole Theorem 1.1 of the paper on the E₈ wall is `theorem_1_1_wall`, at the end of the file. The
model and the spaces of states are in `WallModel` and `WallStates`, the action of the flavour group
in `WallFlavour`.

  * `table`                  the table of Theorem 1.1, as multiplicities of highest weights
  * `pairBound_eq`           the number of pairs of gravitons is at most `K - 1`
  * `gravSector`, `numAll`   the sector of a graviton; the number of all small eigenvalues
  * `finrank_of_split`       part 1 of Section 9: without pairs the multiplicity is the index
  * `numAll_gravSector`      part 2: which gravitons exist
  * `singlets_eq_bot`        part 3: no singlets for even `k`
  * `wall_bound_states`      the count: the multiplicity of every highest weight is the one of the
                             table
  * `theorem_1_1_wall`       Theorem 1.1

Paper: papers/e8-wall, Theorem 1.1 and Section 9. Examples, for `k = 1` and `N_f = 1`, are in
`MainWallExamples`.

## What is assumed

Lemma 2.1, formula (2.2) and Proposition 2.2 are theorems, in `WallIdentities`, `WallSquare` and
`WallStates`. The following statements of the paper are hypotheses of `wall_bound_states` and
`theorem_1_1_wall`, and they are visible there. `D_u(h, 1)`, `u = e₄`, is the supercharge with the
weights `w = ½`.

  * `conf`    Lemma 2.3: `D_u(h, 1)` has compact resolvent on every sector of fixed `q` and `T_L`,
              for all `h > 0`.
  * `index`   Theorem 3.1 (a), as multiplicities of highest weights. This joins four statements.
              - The index does not depend on `h` and on the weights (after Theorem 3.1: `D_u` is
                norm-resolvent continuous, by Lemma 2.3).
              - For small irrational weights and `h → 0` it localises at the zeros of the
                potential, and is the sum of their contributions (Section 3).
              - Lemma 3.2: the contribution of each zero, as a character of its stabiliser, with a
                sign that depends on `k` only if the stabiliser is finite. This is the hypothesis
                `Counts.Wall.IsKernelCharacter` in `lean-counts`; the sum over the zeros is
                computed there (`Counts.Wall.index_P`).
              - The step from the character of the maximal torus of `Spin(2 N_f)` to the
                multiplicities of the highest weights: the theory of characters of `so(2 N_f)`.
  * `index'`  Theorem 3.1 (b), on the sectors with `q = -½`: the index is `± 1` for
              `(T_L, J_-) = (± ½, 0)` and `0` for `(0, ± ½)`. It joins the same four statements;
              the sum over the zeros is `Counts.Wall.index_half`.
  * `seq`     Theorem 8.1 on `𝒫`, for the weights and numbers for which gravitons cannot occur:
              every low-energy sequence splits without loss of norm into a vector of `K(k, N_f)` at
              the scale `h^(-1/3)`, and nothing else.
  * `grav`    Theorem 8.1 (2): on each of the four sectors with `q = -½` there is at most one small
              eigenvalue for large `h`.
  * `pairs`   Theorem 8.1 (3) and the exchange of two equal groups in Section 9: odd low-energy
              states on `𝒫` are pairs of gravitons, so their number is at most `pairBound g K`, if
              `g` bounds the numbers of gravitons of the smaller models.

The following truths about the hypotheses are checked on paper, not in Lean.

  * In the real model all representations `S k` of the fermions are irreducible. For `S₀ ⊗ ℂⁿ` with
    `n ≥ 2` and the lift `W₀ ⊗ 1` the index is `n` times as large, so `index` and `grav` are
    false.
  * The hypotheses are about all `k` at once, because the count for `k` uses the gravitons of all
    smaller even numbers.
  * `seq` is false for `l = 0`, `N_f = 8` and even `k ≥ 4`: there are pairs of gravitons. It is not
    assumed there.
  * The sign of `q = J_+ - S` matters for `index'` and `grav`. It is the one of the paper.
  * `N_f ≥ 1` is not used in the proof; the paper has it. For `N_f ≥ 1` the two lifts `W` and `-W`
    are equivalent: a reflection of the flavours exchanges them, and exchanges `e = 1` and `e = -1`.
    For `N_f = 0` they are not. For `k = 1` there are no fields then, and `S = ℂ`: with `W = 1` one
    has `dim K = 1`, as in `table`; with `W = -1` one has `K = 0`, and `index` is false.
  * The four sectors with `q = -½` are formed with `highest Θ 0`: gravitons are singlets.
  * For `k = 1` there are no bosons, `D_u = 0`, and all invariant states are in `K(1, N_f)`.

## Differences to the paper

  * **Representations.** The theorem speaks of highest weights, not of dimensions. The numbers
    `dim (K ⊓ highest l)` determine `K`: here it is proved that `K` is irreducible if there is one
    highest-weight vector, and `0` if there is none. For the highest weight `0` it is proved that
    `dim K = 1`; this is `K(2, 6)`. That the highest weight determines an irreducible
    representation, and the dimensions 128, 120, `2^(N_f - 1)` and 14, are standard facts which are
    not proved here.
  * `e = ± 1` tells which of the two half-spinors occurs. It depends on `k` and on the choice of the
    lift `W`; the paper calls this choice a common sign.
  * The traces of the eight symmetric matrices are removed, as in the paper.
  * A graviton is an eigenvalue of `D_u(h, 1)²` that is small for large `h`, in a sector with
    `q = -½`. The spaces of limits of the paper do not occur.
  * A pair of two gravitons with `T_L = 0` and any `J_-` is counted in `pairBound`. The paper does
    not name this case. It does not occur, because there are no gravitons with `(0, ± ½)`.
  * The operators `X ∈ so(2 N_f)` are symmetric: `flavOp Θ X` is `-i` times the operator of the
    representation, so `[F(X), F(Y)] = i F([X, Y])`.
-/

open Finset InnerProductSpace MeasureTheory CliffordModel Filter Topology PauliString
open scoped Matrix ContDiff Kronecker
open ContinuousLinearMap (adjoint)

namespace LeanD0D4

/-! ### The table -/

/-- The highest weights of the two half-spinors of `so(2 N_f)`: `(½, …, ½, ± ½)`, `e = ± 1`. -/
noncomputable def spinWt {Nf : ℕ} (e : ℝ) (i : Fin Nf) : ℝ :=
  if i.val + 1 = Nf then e / 2 else 1 / 2

/-- The highest weight `(1, 0, …, 0)` of the vector of `so(2 N_f)`. -/
def vecWt {Nf : ℕ} (i : Fin Nf) : ℝ := if i.val = 0 then 1 else 0

/-- The highest weight `(1, 1, 0, …, 0)` of the adjoint representation of `so(2 N_f)`. -/
def adjWt {Nf : ℕ} (i : Fin Nf) : ℝ := if i.val < 2 then 1 else 0

open Classical in
/-- **The table of Theorem 1.1**: the multiplicity of the highest weight `l` in `K(k, N_f)`. -/
noncomputable def table (k : ℕ) {Nf : ℕ} (e : ℝ) (l : Fin Nf → ℝ) : ℕ :=
  if Nf = 8 then (if Odd k then (if l = spinWt e then 1 else 0) else if l = adjWt then 1 else 0)
  else if k = 1 then (if l = spinWt e then 1 else 0)
  else if k = 2 ∧ Nf = 7 then (if l = vecWt then 1 else 0)
  else if k = 2 ∧ Nf = 6 then (if l = 0 then 1 else 0) else 0

theorem table_le_one (k : ℕ) {Nf : ℕ} (e : ℝ) (l : Fin Nf → ℝ) : table k e l ≤ 1 := by
  unfold table
  split_ifs <;> simp

/-! ### Pairs of gravitons -/

/-- The four charges `(T_L, J_-)` of the gravitons with `q = -1/2`, times 2. -/
def fourCharges : Finset (ℤ × ℤ) := {(1, 0), (-1, 0), (0, 1), (0, -1)}

/-- The number of the states of two gravitons with `2K₁` and `2K₂` units of momentum, `K₁ + K₂ = K`,
and `T_L = 0`, if there are at most `g K' c` gravitons of each kind; for `K₁ = K₂` the exchange of
the two is a gauge transformation. -/
def pairBound (g : ℕ → ℤ × ℤ → ℕ) (K : ℕ) : ℕ :=
  (∑ K₁ ∈ Finset.Ioo 0 K with 2 * K₁ < K, ∑ c ∈ fourCharges, ∑ c' ∈ fourCharges with c.1 + c'.1 = 0,
      g K₁ c * g (K - K₁) c') +
    if Even K then g (K / 2) (1, 0) * g (K / 2) (-1, 0) +
      ∑ c ∈ fourCharges, ∑ c' ∈ fourCharges with c.1 = 0 ∧ c'.1 = 0, g (K / 2) c * g (K / 2) c'
    else 0

/-- The number of pairs: if there is one graviton of the kinds `(± 1/2, 0)` and none of the kinds
`(0, ± 1/2)`, there are at most `K - 1` pairs. -/
theorem pairBound_eq {K : ℕ} (hK : 1 ≤ K) :
    pairBound (fun _ c => if c.2 = 0 then 1 else 0) K = K - 1 := by
  have h1 : (∑ c ∈ fourCharges, ∑ c' ∈ fourCharges with c.1 + c'.1 = 0,
      (if c.2 = 0 then 1 else 0) * if c'.2 = 0 then 1 else 0) = 2 := by decide
  have h2 : (∑ c ∈ fourCharges, ∑ c' ∈ fourCharges with c.1 = 0 ∧ c'.1 = 0,
      (if c.2 = 0 then 1 else 0) * if c'.2 = 0 then 1 else 0) = 0 := by decide
  have h3 : (Finset.Ioo 0 K).filter (fun K₁ => 2 * K₁ < K) = Finset.Ioo 0 ((K + 1) / 2) := by
    ext n
    simp only [mem_filter, Finset.mem_Ioo]
    omega
  rw [pairBound, h1, h2, sum_const, h3, Nat.card_Ioo, smul_eq_mul]
  by_cases h : Even K
  · rw [ite_eq_left h]
    obtain ⟨n, rfl⟩ := h
    simp
    omega
  · rw [ite_eq_right h]
    rw [Nat.not_even_iff_odd] at h
    obtain ⟨n, rfl⟩ := h
    omega

section model

variable {k Nf : ℕ} {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S]
  [FiniteDimensional ℂ S] (Θ : WithLp 2 (wallFer k × Chi k Nf) →ₗ[ℝ] S →L[ℂ] S) (W : S ≃ₗᵢ[ℂ] S)

/-- The sector of a graviton: `q = -1/2`, the charges `(T_L, J_-) = c / 2`, a singlet of the flavour
rotations. -/
noncomputable def gravSector (c : ℤ × ℤ) : Submodule ℂ (States (wallBos k) S) :=
  wallSector Θ W (-(1 / 2)) (c.1 / 2) ⊓ wallRot Θ chJm (c.2 / 2) ⊓ highest Θ 0

/-- The number of all eigenvalues of `D_u(h, 1)²` below `E` in a sector, `u = e₄`. -/
noncomputable def numAll (M : Submodule ℂ (States (wallBos k) S)) (h E : ℝ) : ℕ∞ :=
  numEven (wallParity Θ) M (wD Θ h 1 (bv 4).ofLp) E +
    numOdd (wallParity Θ) M (wD Θ h 1 (bv 4).ofLp) E

variable {Θ W}

/-- **No loss of norm**: the multiplicity of the weight `l` is the index. -/
theorem finrank_of_split (hΘ : IsCliffordRep Θ) (hW : IsLift Θ W) {l : Fin Nf → ℝ} {d : ℤ}
    (conf : ∀ q t h, 0 < h → CompactOn (wallSector Θ W q t) (wD Θ h 1 (bv 4).ofLp))
    (index : ∀ h, 0 < h → sectorIndex (wallParity Θ) (wallSector Θ W 0 0 ⊓ highest Θ l)
      (wD Θ h 1 (bv 4).ofLp) = d)
    (seq : SplitsInto (V := EuclideanSpace ℂ (Fin 0)) (fun h => wD Θ h 1 (bv 4).ofLp)
      (wallSector Θ W 0 0 ⊓ highest Θ l) (wallZero Θ W ⊓ highest Θ l) 0) :
    FiniteDimensional ℂ ↥(wallZero Θ W ⊓ highest Θ l) ∧
      (Module.finrank ℂ ↥(wallZero Θ W ⊓ highest Θ l) : ℤ) = d := by
  have hM := (isSector_wallSector hΘ hW 0 0).inf (isSector_highest hΘ l)
  obtain ⟨h1, h2⟩ := finrank_zero_add_finrank (isCliffordRep_wθ hΘ)
    FieldContent.contDiff_B.continuous (fun r z => FieldContent.B_apply_smul r _ z)
    (isParity_wallParity hΘ) hM (wallZero_inf_highest hΘ l)
    (inf_le_left.trans ((wallZero_le hΘ).1.trans inf_le_right))
    (fun h hh => compactOn_mono (conf 0 0 h hh) inf_le_left hM.isClosed) index
    (isTrial_zero_general _ _ _) seq
  rw [finrank_euclideanSpace_fin, Nat.cast_zero, add_zero] at h2
  exact ⟨h1, h2⟩

/-- **Gravitons**: there is one small eigenvalue in each of the sectors with `(T_L, J_-) = (± ½, 0)`
and none in those with `(0, ± ½)`. -/
theorem numAll_gravSector (hΘ : IsCliffordRep Θ) (hW : IsLift Θ W)
    (conf : ∀ q t h, 0 < h → CompactOn (wallSector Θ W q t) (wD Θ h 1 (bv 4).ofLp)) {s : ℤ}
    (hs : s = 1 ∨ s = -1) {c : ℤ × ℤ}
    (index' : ∀ h, 0 < h → sectorIndex (wallParity Θ) (gravSector Θ W c)
      (wD Θ h 1 (bv 4).ofLp) = if c.2 = 0 then s else 0)
    (grav : ∃ E > 0, ∀ᶠ h in atTop, numAll Θ (gravSector Θ W c) h E ≤ 1) :
    ∃ E > 0, ∀ᶠ h in atTop, numAll Θ (gravSector Θ W c) h E = if c.2 = 0 then 1 else 0 := by
  obtain ⟨E, hE, h1⟩ := grav
  refine ⟨E, hE, ?_⟩
  filter_upwards [h1, eventually_gt_atTop 0] with h h2 hh
  have hM := ((isSector_wallSector hΘ hW (-(1 / 2)) (c.1 / 2)).inf (isSector_wallRot hΘ fixesU_chJm
    (c.2 / 2))).inf (isSector_highest hΘ 0)
  obtain ⟨n, n', h3, h4, h5⟩ := sectorIndex_eq_sub (isCliffordRep_wθ hΘ)
    FieldContent.contDiff_B.continuous (isParity_wallParity hΘ) hM
    (compactOn_mono (conf _ _ h hh) (inf_le_left.trans inf_le_left) hM.isClosed) hE
  change numAll Θ _ h E = _
  rw [numAll] at h2 ⊢
  have h6 := (index' h hh).symm.trans h5
  change numEven _ (gravSector Θ W c) (wD Θ h 1 (bv 4).ofLp) E = n at h3
  change numOdd _ (gravSector Θ W c) (wD Θ h 1 (bv 4).ofLp) E = n' at h4
  rw [h3, h4] at h2 ⊢
  norm_cast at h2 ⊢
  split_ifs at h6 ⊢ <;> omega

/-- **Singlets**: if the number of the small odd eigenvalues is at most minus the index, there are
no zero-energy states. -/
theorem singlets_eq_bot (hΘ : IsCliffordRep Θ) (hW : IsLift Θ W) {l : Fin Nf → ℝ} {n : ℕ}
    (conf : ∀ q t h, 0 < h → CompactOn (wallSector Θ W q t) (wD Θ h 1 (bv 4).ofLp))
    (index : ∀ h, 0 < h → sectorIndex (wallParity Θ) (wallSector Θ W 0 0 ⊓ highest Θ l)
      (wD Θ h 1 (bv 4).ofLp) = -n)
    (pairs : ∃ E > 0, ∀ᶠ h in atTop, numOdd (wallParity Θ) (wallSector Θ W 0 0 ⊓ highest Θ l)
      (wD Θ h 1 (bv 4).ofLp) E ≤ n) :
    wallZero Θ W ⊓ highest Θ l = ⊥ := by
  have hM := (isSector_wallSector hΘ hW 0 0).inf (isSector_highest hΘ l)
  obtain ⟨E, hE, h1⟩ := pairs
  refine (Submodule.eq_bot_iff _).2 fun ψ hψ => ?_
  have h2 := finrank_zero_le_numEven (isCliffordRep_wθ hΘ) FieldContent.contDiff_B.continuous
    (fun r z => FieldContent.B_apply_smul r _ z) (isParity_wallParity hΘ) hM
    (wallZero_inf_highest hΘ l) (inf_le_left.trans ((wallZero_le hΘ).1.trans inf_le_right))
    (ℂ ∙ ψ) ((Submodule.span_singleton_le_iff_mem _ _).2 hψ) hE
  obtain ⟨h, ⟨h3, h4⟩, hh⟩ := ((h1.and h2).and (eventually_gt_atTop 0)).exists
  obtain ⟨a, b, h5, h6, h7⟩ := sectorIndex_eq_sub (isCliffordRep_wθ hΘ)
    FieldContent.contDiff_B.continuous (isParity_wallParity hΘ) hM
    (compactOn_mono (conf _ _ h hh) inf_le_left hM.isClosed) hE
  have h8 := (index h hh).symm.trans h7
  change _ ≤ numEven _ _ (wD Θ h 1 (bv 4).ofLp) E at h4
  change numEven _ _ (wD Θ h 1 (bv 4).ofLp) E = a at h5
  change numOdd _ _ (wD Θ h 1 (bv 4).ofLp) E = b at h6
  rw [h6] at h3
  rw [h5] at h4
  norm_cast at h3 h4
  by_contra h9
  rw [finrank_span_singleton h9] at h4
  omega

end model

/-! ### Theorem 1.1 -/

section theorem11

variable {Nf : ℕ} {S : ℕ → Type*} [∀ k, NormedAddCommGroup (S k)]
  [∀ k, InnerProductSpace ℂ (S k)] [∀ k, FiniteDimensional ℂ (S k)]
  {Θ : ∀ k, WithLp 2 (wallFer k × Chi k Nf) →ₗ[ℝ] S k →L[ℂ] S k} {W : ∀ k, S k ≃ₗᵢ[ℂ] S k}
  (h8 : Nf ≤ 8) (hΘ : ∀ k, IsCliffordRep (Θ k))
  (hW : ∀ k, 1 ≤ k → IsLift (Θ k) (W k))
  -- Lemma 2.3: compact resolvent
  (conf : ∀ k, 1 ≤ k → ∀ q t h, 0 < h →
    CompactOn (wallSector (Θ k) (W k) q t) (wD (Θ k) h 1 (bv 4).ofLp))
  -- Theorem 3.1 (a): the index on `𝒫`, up to one sign for each `k`
  (index : ∀ k, 1 ≤ k → ∃ s e : ℤ, (s = 1 ∨ s = -1) ∧ (e = 1 ∨ e = -1) ∧ ∀ l h, 0 < h →
    sectorIndex (wallParity (Θ k)) (wallSector (Θ k) (W k) 0 0 ⊓ highest (Θ k) l)
      (wD (Θ k) h 1 (bv 4).ofLp) =
        s * (table k e l - if Nf = 8 ∧ Even k ∧ l = 0 then (k : ℤ) / 2 - 1 else 0))
  -- Theorem 3.1 (b): the index on the sectors `q = -1/2`
  (index' : Nf = 8 → ∀ K, 1 ≤ K → ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ ∀ c ∈ fourCharges, ∀ h, 0 < h →
    sectorIndex (wallParity (Θ (2 * K))) (gravSector (Θ (2 * K)) (W (2 * K)) c)
      (wD (Θ (2 * K)) h 1 (bv 4).ofLp) = if c.2 = 0 then s else 0)
  -- Theorem 8.1 on `𝒫`, if no pair of gravitons is possible
  (seq : ∀ k, 1 ≤ k → ∀ l : Fin Nf → ℝ, (l ≠ 0 ∨ Nf ≤ 7 ∨ Odd k) →
    SplitsInto (V := EuclideanSpace ℂ (Fin 0)) (fun h => wD (Θ k) h 1 (bv 4).ofLp)
      (wallSector (Θ k) (W k) 0 0 ⊓ highest (Θ k) l) (wallZero (Θ k) (W k) ⊓ highest (Θ k) l) 0)
  -- Theorem 8.1 (2): at most one graviton of each kind
  (grav : Nf = 8 → ∀ K, 1 ≤ K → ∀ c ∈ fourCharges, ∃ E > 0, ∀ᶠ h in atTop,
    numAll (Θ (2 * K)) (gravSector (Θ (2 * K)) (W (2 * K)) c) h E ≤ 1)
  -- Theorem 8.1 (3) and Section 9: odd low-energy states on `𝒫` are pairs of gravitons
  (pairs : Nf = 8 → ∀ K, 1 ≤ K → ∀ g : ℕ → ℤ × ℤ → ℕ,
    (∀ K' ∈ Finset.Ioo 0 K, ∀ c ∈ fourCharges, ∃ E > 0, ∀ᶠ h in atTop,
      numAll (Θ (2 * K')) (gravSector (Θ (2 * K')) (W (2 * K')) c) h E ≤ g K' c) →
    ∃ E > 0, ∀ᶠ h in atTop, numOdd (wallParity (Θ (2 * K)))
      (wallSector (Θ (2 * K)) (W (2 * K)) 0 0 ⊓ highest (Θ (2 * K)) 0)
        (wD (Θ (2 * K)) h 1 (bv 4).ofLp) E ≤ pairBound g K)

include h8 hΘ hW conf index index' seq grav pairs

/-- **The count of Section 9**: the multiplicity of every highest weight in `K(k, N_f)` is the one
of the table. The states are even and invariant under `Spin(8)`. The hypotheses are listed above;
the head of this file says where the paper proves them. -/
theorem wall_bound_states (k : ℕ) (hk : 1 ≤ k) :
    (∃ e : ℤ, (e = 1 ∨ e = -1) ∧ ∀ l,
      FiniteDimensional ℂ ↥(wallZero (Θ k) (W k) ⊓ highest (Θ k) l) ∧
      Module.finrank ℂ ↥(wallZero (Θ k) (W k) ⊓ highest (Θ k) l) = table k e l) ∧
    wallZero (Θ k) (W k) ≤ evenStates (wallParity (Θ k)) ∧
      ∀ F : Matrix (Fin 9) (Fin 9) ℝ, Fᵀ = -F → (∀ M, F 4 M = 0) →
        wallZero (Θ k) (W k) ≤ wallRot (Θ k) F 0 := by
  refine ⟨?_, (wallZero_le (hΘ k)).1.trans inf_le_right,
    fun F h1 h2 => (wallZero_le (hΘ k)).2 F ⟨h1, h2⟩⟩
  obtain ⟨s, e, hs, he, hi⟩ := index k hk
  -- the weights for which no norm is lost
  have key (l : Fin Nf → ℝ) (hl : l ≠ 0 ∨ Nf ≤ 7 ∨ Odd k) :
      FiniteDimensional ℂ ↥(wallZero (Θ k) (W k) ⊓ highest (Θ k) l) ∧
        (Module.finrank ℂ ↥(wallZero (Θ k) (W k) ⊓ highest (Θ k) l) : ℤ) = s * table k e l := by
    refine finrank_of_split (hΘ k) (hW k hk) (conf k hk) (fun h hh => ?_) (seq k hk l hl)
    rw [hi l h hh, ite_eq_right, sub_zero]
    rintro ⟨h1, h2, h3⟩
    rcases hl with hl | hl | hl
    · exact hl h3
    · omega
    · exact Nat.not_even_iff_odd.2 hl h2
  refine ⟨e, he, fun l => ?_⟩
  by_cases hl : l ≠ 0 ∨ Nf ≤ 7 ∨ Odd k
  · obtain ⟨h1, h2⟩ := key l hl
    refine ⟨h1, ?_⟩
    have h3 := table_le_one k e l
    rcases hs with rfl | rfl <;> omega
  -- the singlets for `N_f = 8` and even `k`
  rw [not_or, not_or, not_not, Nat.not_odd_iff_even] at hl
  obtain ⟨rfl, h7, K, rfl⟩ := hl
  obtain rfl : Nf = 8 := by omega
  have ha : (adjWt : Fin 8 → ℝ) ≠ 0 := fun h => by simpa [adjWt] using congrFun h 0
  have hk' : ¬Odd (K + K) := Nat.not_odd_iff_even.2 ⟨K, rfl⟩
  have ht0 : table (K + K) e (0 : Fin 8 → ℝ) = 0 := by simp [table, hk', ha.symm]
  obtain rfl : s = 1 := by
    have h1 := (key adjWt (.inl ha)).2
    have h2 : table (K + K) e (adjWt : Fin 8 → ℝ) = 1 := by simp [table, hk']
    rw [h2] at h1
    rcases hs with rfl | rfl <;> omega
  have hK : 1 ≤ K := by omega
  have hKK : 2 * K = K + K := two_mul K
  have h1 := pairs rfl K hK (fun _ c => if c.2 = 0 then 1 else 0) fun K' hK' c hc => by
    have hK1 : 1 ≤ K' := (Finset.mem_Ioo.1 hK').1
    obtain ⟨s', hs', h2⟩ := index' rfl K' hK1
    obtain ⟨E, hE, h3⟩ := numAll_gravSector (hΘ _) (hW _ (by omega)) (conf _ (by omega)) hs'
      (h2 c hc) (grav rfl K' hK1 c hc)
    refine ⟨E, hE, h3.mono fun h h4 => h4.le.trans ?_⟩
    split_ifs <;> simp
  rw [pairBound_eq hK, hKK] at h1
  have h2 := singlets_eq_bot (n := K - 1) (hΘ _) (hW _ hk) (conf _ hk) (fun h hh => ?_) h1
  · rw [h2, ht0]
    exact ⟨inferInstance, finrank_bot ℂ _⟩
  · rw [hi 0 h hh, ht0, ite_eq_left ⟨rfl, ⟨K, rfl⟩, rfl⟩]
    push_cast [Nat.cast_sub hK]
    omega

/-- **Theorem 1.1 of the paper on the E₈ wall.** Let `k ≥ 1` and `1 ≤ N_f ≤ 8`.

(a) `K(k, 8)` is a half-spinor representation of `so(16)` for odd `k`, and the adjoint
representation for even `k`; in the paper these are the `128` and the `120`.

(b) For `N_f ≤ 7`, `K(1, N_f)` is a half-spinor representation of `so(2 N_f)`, `K(2, 7)` is the
vector representation, the `14`, and `K(2, 6)` is the trivial one, of dimension 1. All other
`K(k, N_f)` are `0`.

All states are even and invariant under the rotations `Spin(8)` along the wall.

"Is a representation" is `IsFlavourIrrep`: `K(k, N_f)` is irreducible and has the highest weight
`(½, …, ½, ± ½)`, `(1, 1, 0, …, 0)`, `(1, 0, …, 0)` or `0`. An irreducible representation is
determined by its highest weight. The dimensions `128`, `120` and `14` are numbers from the paper;
they are not proved here. For `N_f = 1` the algebra `so(2)` is commutative, there are no raising
operators, and the statement says that `K(1, 1)` is spanned by one state of charge `½` or `-½`.
Which of the two half-spinors occurs depends on `k` and on the lift `W`. -/
theorem theorem_1_1_wall (k : ℕ) (hk : 1 ≤ k) :
    (Nf = 8 → Odd k → ∃ e : ℤ, (e = 1 ∨ e = -1) ∧
      IsFlavourIrrep (Θ k) (wallZero (Θ k) (W k)) (spinWt e)) ∧
    (Nf = 8 → Even k → IsFlavourIrrep (Θ k) (wallZero (Θ k) (W k)) adjWt) ∧
    (Nf ≤ 7 → k = 1 → ∃ e : ℤ, (e = 1 ∨ e = -1) ∧
      IsFlavourIrrep (Θ k) (wallZero (Θ k) (W k)) (spinWt e)) ∧
    (Nf = 7 → k = 2 → IsFlavourIrrep (Θ k) (wallZero (Θ k) (W k)) vecWt) ∧
    (Nf = 6 → k = 2 → IsFlavourIrrep (Θ k) (wallZero (Θ k) (W k)) 0 ∧
      Module.finrank ℂ (wallZero (Θ k) (W k)) = 1) ∧
    (Nf ≤ 7 → k ≠ 1 → ¬(k = 2 ∧ (Nf = 7 ∨ Nf = 6)) → wallZero (Θ k) (W k) = ⊥) ∧
    wallZero (Θ k) (W k) ≤ evenStates (wallParity (Θ k)) ∧
      ∀ F : Matrix (Fin 9) (Fin 9) ℝ, Fᵀ = -F → (∀ M, F 4 M = 0) →
        wallZero (Θ k) (W k) ≤ wallRot (Θ k) F 0 := by
  classical
  obtain ⟨⟨e, he, h1⟩, h2, h3⟩ :=
    wall_bound_states h8 hΘ hW conf index index' seq grav pairs k hk
  have key (l₀ : Fin Nf → ℝ) (h : ∀ l, table k e l = if l = l₀ then 1 else 0) :
      IsFlavourIrrep (Θ k) (wallZero (Θ k) (W k)) l₀ := by
    refine isFlavourIrrep_wallZero (hΘ k) (hW k hk) ?_ fun l hl => ?_
    · rw [(h1 l₀).2, h, ite_eq_left rfl]
    · have := (h1 l).1
      rw [← Submodule.finrank_eq_zero (R := ℂ), (h1 l).2, h, ite_eq_right hl]
  refine ⟨fun h4 h5 => ⟨e, he, key _ fun l => ?_⟩, fun h4 h5 => key _ fun l => ?_,
    fun h4 h5 => ⟨e, he, key _ fun l => ?_⟩, fun h4 h5 => key _ fun l => ?_,
    fun h4 h5 => and_iff_left_of_imp (IsFlavourIrrep.finrank_eq_one (hΘ k)) |>.2 <|
      key _ fun l => ?_, fun h4 h5 h6 => ?_, h2, h3⟩
  · simp [table, h4, h5]
  · simp [table, h4, Nat.not_odd_iff_even.2 h5]
  · simp [table, h5, show Nf ≠ 8 by omega]
  · simp [table, h4, h5]
  · simp [table, h4, h5]
  · refine wallZero_eq_bot (hΘ k) (hW k hk) fun l => ?_
    have := (h1 l).1
    rw [← Submodule.finrank_eq_zero (R := ℂ), (h1 l).2, table]
    rw [ite_eq_right (by omega), ite_eq_right h5, ite_eq_right (by tauto), ite_eq_right (by tauto)]

end theorem11

end LeanD0D4
