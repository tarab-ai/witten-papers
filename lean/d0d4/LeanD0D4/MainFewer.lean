/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Operators.CliffordIndexBound
import LeanD0D4.FewerExterior
import LeanD0D4.FewerFree

/-!
# No zero-energy states with four and eight supercharges (claim 8.4)

Context (true and complete): pure mathematics and mathematical physics, formal proofs in Lean 4 of
operator identities for matrix models. Nothing here concerns cryptography or security.

Paper: papers/no-bound-states, **Theorem 1.1**: `K_3(𝔤) = 0` and `K_5(𝔤) = 0` for every compact
semisimple Lie algebra `𝔤 ≠ 0`. `K_d(𝔤)` is the space of the square-integrable gauge-invariant
zero-energy states of the model with `d` matrices.

  * `no_zero_energy`          Theorem 1.1
  * `below_of_step`           the induction on `dim 𝔤`
  * `Theory.zero_eq_bot`      the step of the induction, for one Lie algebra
  * `Theory.NoLoss.not_odd`   there is no odd low-energy sequence with a charge `S ≤ 0`
  * `Theory.NoLoss`           the statement of Proposition 4.14
  * `Theory.Below`            the statement of the induction
  * `exists_isCartan`         a Cartan subalgebra exists

*The proof.* If `K_d(𝔤) ≠ 0`, it contains an even eigenvector with the charge `S ≤ 0` (Lemmas 2.2
and 2.3). In the sector of this charge the deformed operators `D_u(h, 1)` have the index `0`, and
there is no odd low-energy sequence for `h → ∞`: its limit would be a zero vector of the free model
on a Cartan subalgebra `𝔱`, and these have `S ≥ dim 𝔱 > 0` (Lemma 3.1). Then the dimension of the
space of the zero vectors in the sector is at most the index, which is `0`.

## What is assumed

Four statements of the paper are hypotheses of `no_zero_energy`. They are quantified over all
semisimple Lie algebras and all representations `θ` of the fermions.

* `conf` is Lemma 4.2: `D_u(h, 1)` has compact resolvent on the sectors for `h > 0`.
* `small` is Proposition 4.3: its index is `0` on the sectors with `S ≤ 0`, for `𝔤 ≠ 0`.
* `step` is Proposition 4.10 (`Theory.ExteriorFar`) and Proposition 4.14 (`Theory.NoLoss`), both
  under the condition that the theorem and the estimate `(I_𝔪)` hold for all semisimple `𝔪 ≠ 0` of
  smaller dimension.

Lemma 2.1 is proved in `Fewer.lean`, Lemmas 2.2 and 2.3 in `FewerCharges.lean`, the statement of
Lemma 3.1 in `FewerVacuum.lean` and `FewerFree.lean`, and Lemma 4.11 in `FewerExterior.lean`.

## Differences to the paper

* Both theories in one theorem, for all choices of the signs `ε`, `δ`; `S` and `S_2` for one fixed
  vector `u` (see `FewerStates.lean`).
* Proposition 4.14 is used only for sequences with `D_u(h_j, 1) ψ_j → 0`; the paper has bounded
  sequences. The limit `F` has values in the whole space `S`, on which the fermions with values in
  `𝔱` act by restriction, and it is normalized so that the factor `1/|W|` is `1`.
* The paper concludes from the index that `D_u(h, 1)²` has no small eigenvalue on the even states.
  Here the inequality `dim K ≤ index` is used (`CliffordModel.finrank_zero_le_index`).
* `𝔤` is compact semisimple: it has an invariant scalar product, and its centre is `0`.
-/

open Finset InnerProductSpace MeasureTheory CliffordModel Filter Topology
open scoped Matrix ContDiff

namespace LeanD0D4

variable {𝔤 : Type*} [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  {d N : ℕ} {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S] [FiniteDimensional ℂ S]

/-! ### Cartan subalgebras -/

section cartan

variable (C : MetricLie 𝔤)

/-- `𝔱` is a Cartan subalgebra: a maximal commutative subspace. -/
def IsCartan (𝔱 : Submodule ℝ 𝔤) : Prop :=
  (∀ x ∈ 𝔱, ∀ y ∈ 𝔱, C.br x y = 0) ∧ ∀ x, (∀ y ∈ 𝔱, C.br x y = 0) → x ∈ 𝔱

/-- No commutative ideal: the centre is zero. As the scalar product is positive, this is the
compact semisimple case. -/
def Semisimple : Prop := ∀ x, (∀ y, C.br x y = 0) → x = 0

/-- There is a Cartan subalgebra; it is not zero if `𝔤 ≠ 0`. -/
theorem exists_isCartan : ∃ 𝔱 : Submodule ℝ 𝔤, IsCartan C 𝔱 := by
  obtain ⟨𝔱, h1, h2⟩ := WellFounded.has_min (wellFounded_gt (α := Submodule ℝ 𝔤))
    {𝔱 | ∀ x ∈ 𝔱, ∀ y ∈ 𝔱, C.br x y = 0} ⟨⊥, fun x hx y _ => by
      rw [(Submodule.mem_bot ℝ).1 hx, map_zero, LinearMap.zero_apply]⟩
  refine ⟨𝔱, h1, fun x hx => ?_⟩
  by_contra hx'
  refine h2 (𝔱 ⊔ ℝ ∙ x) ?_ (left_lt_sup.2 fun h => hx' (h (Submodule.mem_span_singleton_self x)))
  intro a ha b hb
  obtain ⟨a₁, ha₁, a₂, ha₂, rfl⟩ := Submodule.mem_sup.1 ha
  obtain ⟨b₁, hb₁, b₂, hb₂, rfl⟩ := Submodule.mem_sup.1 hb
  obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 ha₂
  obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hb₂
  have h3 : C.br a₁ x = 0 := by rw [C.br_swap, hx _ ha₁, neg_zero]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, h1 _ ha₁ _ hb₁, h3,
    hx _ hb₁, C.br_self, smul_zero, add_zero]

theorem IsCartan.nontrivial [Nontrivial 𝔤] {C : MetricLie 𝔤} {𝔱 : Submodule ℝ 𝔤}
    (h : IsCartan C 𝔱) : Nontrivial 𝔱 := by
  refine Submodule.nontrivial_iff_ne_bot.2 fun h0 => ?_
  obtain ⟨x, hx⟩ := exists_ne (0 : 𝔤)
  refine hx ((Submodule.mem_bot ℝ).1 (h0 ▸ h.2 x fun y hy => ?_))
  rw [h0, Submodule.mem_bot] at hy
  rw [hy, map_zero]

end cartan

/-! ### The free model on a Cartan subalgebra -/

/-- The fermions with values in `𝔱`. -/
noncomputable def restrictTo (θ : Bos (Fin N) 𝔤 →ₗ[ℝ] S →L[ℂ] S) (𝔱 : Submodule ℝ 𝔤) :
    Bos (Fin N) 𝔱 →ₗ[ℝ] S →L[ℂ] S :=
  θ ∘ₗ
    { toFun := fun w => WithLp.toLp 2 fun α => (w α : 𝔤)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

theorem isCliffordRep_restrictTo {θ : Bos (Fin N) 𝔤 →ₗ[ℝ] S →L[ℂ] S} (hθ : IsCliffordRep θ)
    (𝔱 : Submodule ℝ 𝔤) : IsCliffordRep (restrictTo θ 𝔱) := by
  refine ⟨fun v w => (hθ.anticomm _ _).trans ?_, fun v => hθ.inner_left _⟩
  exact congrArg (fun r : ℝ => (r : ℂ) • (1 : S →L[ℂ] S))
    ((PiLp.inner_apply _ _).trans (PiLp.inner_apply v w).symm)

/-! ### The induction -/

namespace Theory

variable {Q : Theory d N} {C : MetricLie 𝔤} {θ : Bos (Fin N) 𝔤 →ₗ[ℝ] S →L[ℂ] S}

variable (Q C θ) in
/-- **Proposition 4.14 of the paper**: no norm is lost. A low-energy sequence of `𝓗_σ` has, along a
subsequence, the norm `‖F₀‖² + ‖F‖²` with `F₀ ∈ K_d(𝔤)`, and `F` a zero vector of the free model on
`𝔱` with the same charges; for odd sequences `F₀ = 0`. The statement speaks only about the limits
`F₀`, `F` and their norms, so the subsequence does not occur in it. (The paper has the factor
`1/|W|` at `‖F‖²`.) -/
def NoLoss (c : Fin Q.n → ℝ) : Prop :=
  ∀ 𝔱 : Submodule ℝ 𝔤, IsCartan C 𝔱 → ∀ (h : ℕ → ℝ) (ψ : ℕ → States (Bos (Fin d) 𝔤) S),
    IsLowEnergy (fun h => Q.D C θ h 1 Q.u) (Q.sector C θ c) h ψ →
      ∃ F₀ ∈ Q.zero C θ ⊓ Q.sector C θ c, ∃ F : States (Bos (Fin d) 𝔱) S,
        F ∈ ((Q.D (zeroLie 𝔱) (restrictTo θ 𝔱) 0 1 Q.u).closedOp volume).ker ∧
        F ∈ Q.charge (restrictTo θ 𝔱) c ∧ ‖F₀‖ ^ 2 + ‖F‖ ^ 2 = 1 ∧
        ((∀ n, ψ n ∈ oddStates (Q.parity θ)) → F₀ = 0)

/-- **No odd low-energy sequence** in a sector with `S ≤ 0`: the limit `F` would be a zero vector of
the free model with `S ≥ dim 𝔱 ≥ 1`. -/
theorem NoLoss.not_odd [Nontrivial 𝔤] (hQ : Q.IsOne) (hθ : IsCliffordRep θ) {c : Fin Q.n → ℝ}
    (h : Q.NoLoss C θ c) (hc : ∀ i, i.val = 0 → c i ≤ 0) (r : ℕ → ℝ)
    (ψ : ℕ → States (Bos (Fin d) 𝔤) S)
    (hψ : IsLowEnergy (fun h => Q.D C θ h 1 Q.u) (Q.sector C θ c) r ψ) :
    ¬∀ n, ψ n ∈ oddStates (Q.parity θ) := by
  intro hodd
  obtain ⟨𝔱, h𝔱⟩ := exists_isCartan C
  have := h𝔱.nontrivial
  obtain ⟨F₀, -, F, h1, h2, h3, h4⟩ := h 𝔱 h𝔱 r ψ hψ
  have hF : F ≠ 0 := by
    rintro rfl
    simp [h4 hodd] at h3
  obtain ⟨i, hi⟩ : ∃ i : Fin Q.n, i.val = 0 := by
    cases hQ with
    | three _ => exact ⟨(0 : Fin 1), rfl⟩
    | five _ _ => exact ⟨(0 : Fin 2), rfl⟩
  have h5 := free_charge hQ (isCliffordRep_restrictTo hθ 𝔱) hF h1 h2 i hi
  have h6 : (0 : ℝ) < Module.finrank ℝ 𝔱 := Nat.cast_pos.2 Module.finrank_pos
  linarith [hc i hi]

/-- **The step of the induction**: `K_d(𝔤) = 0`, if `D_u(h, 1)` has compact resolvent on the sectors
and the index `0` for `S ≤ 0`, and if no norm is lost in the limit `h → ∞`. -/
theorem zero_eq_bot [Nontrivial 𝔤] (hQ : Q.IsOne) (hθ : IsCliffordRep θ)
    (conf : ∀ (c : Fin Q.n → ℝ) (h : ℝ), 0 < h → CompactOn (Q.sector C θ c) (Q.D C θ h 1 Q.u))
    (small : ∀ c : Fin Q.n → ℝ, (∀ i, i.val = 0 → c i ≤ 0) → ∀ h : ℝ, 0 < h →
      sectorIndex (Q.parity θ) (Q.sector C θ c) (Q.D C θ h 1 Q.u) = 0)
    (noloss : ∀ c : Fin Q.n → ℝ, Q.NoLoss C θ c) : Q.zero C θ = ⊥ := by
  by_contra h0
  obtain ⟨ψ, hψ, hψ0⟩ := (Submodule.ne_bot_iff _).1 h0
  obtain ⟨c, hc, hne⟩ := exists_charge hQ hθ hψ hψ0
  have hG := hQ.isGood
  have hD (h m : ℝ) := D_eq_massD (C := C) (θ := θ) hG.gamma h m Q.u
  have hodd := (noloss c).not_odd hQ hθ hc
  have hconf := conf c
  have hsmall := small c hc
  simp only [hD] at hodd hconf hsmall
  have hK : Q.zero C θ ⊓ Q.charge θ c ≤ ((massD θ (Q.E 𝔤 Q.u) (Q.F C Q.u) (Q.L 𝔤 Q.u)
      1 0).closedOp volume).ker ⊓ Q.sector C θ c := by
    rw [← hD]
    exact fun F hF => ⟨Submodule.mem_iInf _ |>.1 hF.1.1 Q.u, hF.1.2, hF.2⟩
  obtain ⟨h1, h2⟩ := finrank_zero_le_index hθ (contDiff_F _).continuous (fun r x => F_smul _ r x)
    (hG.isParity hθ) (hG.isSector hθ c) hK (inf_le_left.trans (zero_le hQ hθ).1) hconf
    (fun h hh => (hsmall h hh).le) hodd
  exact hne (Submodule.finrank_eq_zero.1 (by omega))

/-- The statement of the induction: `K_d(𝔪) = 0` and `(I_𝔪)` for all semisimple `𝔪 ≠ 0` with
`dim 𝔪 < n`. -/
def Below.{u, v} (Q : Theory d N) (n : ℕ) : Prop :=
  ∀ (𝔪 : Type u) [NormedAddCommGroup 𝔪] [InnerProductSpace ℝ 𝔪] [FiniteDimensional ℝ 𝔪]
    [Nontrivial 𝔪] (C : MetricLie 𝔪) (S : Type v) [NormedAddCommGroup S] [InnerProductSpace ℂ S]
    [FiniteDimensional ℂ S] (θ : Bos (Fin N) 𝔪 →ₗ[ℝ] S →L[ℂ] S), Semisimple C → IsCliffordRep θ →
    Module.finrank ℝ 𝔪 < n → Q.zero C θ = ⊥ ∧ Q.Exterior C θ

end Theory

/-- **The induction on `dim 𝔤`** for Theorem 1.1 of the paper on fewer supercharges: for every `n`
and all semisimple `𝔪 ≠ 0` with `dim 𝔪 < n` there is no zero-energy state, and the estimate `(I_𝔪)`
holds. -/
theorem below_of_step.{u, v} {Q : Theory d N} (hQ : Q.IsOne)
    -- Lemma 4.2: compact resolvent
    (conf : ∀ (𝔤 : Type u) [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
      (C : MetricLie 𝔤) (S : Type v) [NormedAddCommGroup S] [InnerProductSpace ℂ S]
      [FiniteDimensional ℂ S] (θ : Bos (Fin N) 𝔤 →ₗ[ℝ] S →L[ℂ] S), Semisimple C →
      IsCliffordRep θ → ∀ (c : Fin Q.n → ℝ) (h : ℝ), 0 < h →
        CompactOn (Q.sector C θ c) (Q.D C θ h 1 Q.u))
    -- Proposition 4.3: the index is 0 for `S ≤ 0`
    (small : ∀ (𝔤 : Type u) [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
      [Nontrivial 𝔤] (C : MetricLie 𝔤) (S : Type v) [NormedAddCommGroup S] [InnerProductSpace ℂ S]
      [FiniteDimensional ℂ S] (θ : Bos (Fin N) 𝔤 →ₗ[ℝ] S →L[ℂ] S), Semisimple C →
      IsCliffordRep θ → ∀ c : Fin Q.n → ℝ, (∀ i, i.val = 0 → c i ≤ 0) → ∀ h : ℝ, 0 < h →
        sectorIndex (Q.parity θ) (Q.sector C θ c) (Q.D C θ h 1 Q.u) = 0)
    -- Propositions 4.10 and 4.14, each under the hypothesis of the induction
    (step : ∀ (𝔤 : Type u) [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
      [Nontrivial 𝔤] (C : MetricLie 𝔤) (S : Type v) [NormedAddCommGroup S] [InnerProductSpace ℂ S]
      [FiniteDimensional ℂ S] (θ : Bos (Fin N) 𝔤 →ₗ[ℝ] S →L[ℂ] S), Semisimple C →
      IsCliffordRep θ → Theory.Below.{u, v} Q (Module.finrank ℝ 𝔤) →
        Q.ExteriorFar C θ ∧ ∀ c : Fin Q.n → ℝ, Q.NoLoss C θ c) (n : ℕ) :
    Theory.Below.{u, v} Q n := by
  induction n with
  | zero => exact fun 𝔪 _ _ _ _ C S _ _ _ θ _ _ h => absurd h (Nat.not_lt_zero _)
  | succ n ih =>
    intro 𝔪 _ _ _ _ C S _ _ _ θ hC hθ hn
    have h1 : Theory.Below.{u, v} Q (Module.finrank ℝ 𝔪) :=
      fun 𝔪' _ _ _ _ C' S' _ _ _ θ' hC' hθ' h =>
        ih 𝔪' C' S' θ' hC' hθ' (h.trans_le (Nat.lt_succ_iff.1 hn))
    obtain ⟨h2, h3⟩ := step 𝔪 C S θ hC hθ h1
    have h4 := Theory.zero_eq_bot hQ hθ (conf 𝔪 C S θ hC hθ) (small 𝔪 C S θ hC hθ) h3
    exact ⟨h4, Theory.exterior_of_zero hQ hθ h4 h2⟩

/-- **Theorem 1.1 of the paper on fewer supercharges**: `K_3(𝔤) = 0` and `K_5(𝔤) = 0` for every
compact semisimple `𝔤 ≠ 0`. `Q` is one of the two theories (`Q.IsOne`), and the hypotheses are the
four statements of the paper that are named at the head of this file. -/
theorem no_zero_energy.{u, v} {Q : Theory d N} (hQ : Q.IsOne)
    -- Lemma 4.2: compact resolvent
    (conf : ∀ (𝔤 : Type u) [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
      (C : MetricLie 𝔤) (S : Type v) [NormedAddCommGroup S] [InnerProductSpace ℂ S]
      [FiniteDimensional ℂ S] (θ : Bos (Fin N) 𝔤 →ₗ[ℝ] S →L[ℂ] S), Semisimple C →
      IsCliffordRep θ → ∀ (c : Fin Q.n → ℝ) (h : ℝ), 0 < h →
        CompactOn (Q.sector C θ c) (Q.D C θ h 1 Q.u))
    -- Proposition 4.3: the index is 0 for `S ≤ 0`
    (small : ∀ (𝔤 : Type u) [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
      [Nontrivial 𝔤] (C : MetricLie 𝔤) (S : Type v) [NormedAddCommGroup S] [InnerProductSpace ℂ S]
      [FiniteDimensional ℂ S] (θ : Bos (Fin N) 𝔤 →ₗ[ℝ] S →L[ℂ] S), Semisimple C →
      IsCliffordRep θ → ∀ c : Fin Q.n → ℝ, (∀ i, i.val = 0 → c i ≤ 0) → ∀ h : ℝ, 0 < h →
        sectorIndex (Q.parity θ) (Q.sector C θ c) (Q.D C θ h 1 Q.u) = 0)
    -- Propositions 4.10 and 4.14, each under the hypothesis of the induction
    (step : ∀ (𝔤 : Type u) [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
      [Nontrivial 𝔤] (C : MetricLie 𝔤) (S : Type v) [NormedAddCommGroup S] [InnerProductSpace ℂ S]
      [FiniteDimensional ℂ S] (θ : Bos (Fin N) 𝔤 →ₗ[ℝ] S →L[ℂ] S), Semisimple C →
      IsCliffordRep θ → Theory.Below.{u, v} Q (Module.finrank ℝ 𝔤) →
        Q.ExteriorFar C θ ∧ ∀ c : Fin Q.n → ℝ, Q.NoLoss C θ c)
    (𝔤 : Type u) [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
    [Nontrivial 𝔤] (C : MetricLie 𝔤) (S : Type v) [NormedAddCommGroup S] [InnerProductSpace ℂ S]
    [FiniteDimensional ℂ S] (θ : Bos (Fin N) 𝔤 →ₗ[ℝ] S →L[ℂ] S) (hC : Semisimple C)
    (hθ : IsCliffordRep θ) : Q.zero C θ = ⊥ :=
  (below_of_step hQ conf small step _ 𝔤 C S θ hC hθ (Nat.lt_succ_self _)).1

/-! ### Examples -/

/-- `su(2)` is semisimple. -/
theorem semisimple_su2 : Semisimple su2 := by
  intro x hx
  have h1 (i j : Fin 3) := congrArg (· j) (hx (EuclideanSpace.single i 1))
  have h2 := h1 0 1
  have h3 := h1 0 2
  have h4 := h1 1 2
  simp [su2, cross_apply] at h2 h3 h4
  ext i
  fin_cases i <;> simp [h2, h3, h4]

/-- A semisimple Lie algebra `𝔤 ≠ 0` has at least the dimension `3`. -/
theorem Semisimple.three_le_finrank [Nontrivial 𝔤] {C : MetricLie 𝔤} (hC : Semisimple C) :
    3 ≤ Module.finrank ℝ 𝔤 := by
  obtain ⟨x, hx⟩ := exists_ne (0 : 𝔤)
  obtain ⟨y, hy⟩ : ∃ y, C.br x y ≠ 0 := by
    by_contra h
    push Not at h
    exact hx (hC x h)
  -- `x` and `y` are independent, and `[x, y]` is orthogonal to both
  have h1 : LinearIndependent ℝ ![x, y] := by
    refine LinearIndependent.pair_iff.2 fun s t h => ?_
    have h2 := congrArg (C.br x) h
    rw [map_add, map_smul, map_smul, C.br_self, smul_zero, zero_add, map_zero] at h2
    obtain rfl := (smul_eq_zero.1 h2).resolve_right hy
    rw [zero_smul, add_zero] at h
    exact ⟨(smul_eq_zero.1 h).resolve_right hx, rfl⟩
  set U := Submodule.span ℝ (Set.range ![x, y])
  have h2 : Module.finrank ℝ U = 2 := by rw [finrank_span_eq_card h1, Fintype.card_fin]
  have h3 : C.br x y ∈ Uᗮ := by
    refine (Submodule.mem_orthogonal _ _).2 fun z hz => ?_
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨i, rfl⟩ := hz
      fin_cases i
      · exact (real_inner_comm _ _).trans (C.inner_br_self_left x y)
      · refine (real_inner_comm _ _).trans ?_
        change ⟪C.br x y, y⟫_ℝ = 0
        rw [C.br_swap, inner_neg_left, C.inner_br_self_left, neg_zero]
    | zero => exact inner_zero_left _
    | add a b _ _ ha hb => rw [inner_add_left, ha, hb, add_zero]
    | smul r a _ ha => rw [real_inner_smul_left, ha, mul_zero]
  have h4 : Nontrivial Uᗮ :=
    Submodule.nontrivial_iff_ne_bot.2 ((Submodule.ne_bot_iff _).2 ⟨_, h3, hy⟩)
  have h5 := Module.finrank_pos (R := ℝ) (M := Uᗮ)
  have h6 := U.finrank_add_finrank_orthogonal
  omega

/-- **Example**: the induction begins with `su(2)`. There is no semisimple `𝔪 ≠ 0` of smaller
dimension, so the condition in `step` holds for `su(2)`, and Propositions 4.10 and 4.14 are assumed
for this algebra without any condition. -/
theorem Theory.below_su2.{u, v} (Q : Theory d N) :
    Theory.Below.{u, v} Q (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3))) := by
  intro 𝔪 _ _ _ _ C S _ _ _ θ hC _ h
  rw [finrank_euclideanSpace, Fintype.card_fin] at h
  exact absurd hC.three_le_finrank h.not_ge

/-- **Example**: `K_3(su(2)) = 0`, for all representations of the fermions, from the estimates for
`su(2)` alone. -/
example {ε : ℝ} (hε : ε = 1 ∨ ε = -1)
    {θ : Bos (Fin 4) (EuclideanSpace ℝ (Fin 3)) →ₗ[ℝ] S →L[ℂ] S} (hθ : IsCliffordRep θ)
    (conf : ∀ (c : Fin (theory3 ε).n → ℝ) (h : ℝ), 0 < h →
      CompactOn ((theory3 ε).sector su2 θ c) ((theory3 ε).D su2 θ h 1 (theory3 ε).u))
    (small : ∀ c : Fin (theory3 ε).n → ℝ, (∀ i, i.val = 0 → c i ≤ 0) → ∀ h : ℝ, 0 < h →
      sectorIndex ((theory3 ε).parity θ) ((theory3 ε).sector su2 θ c)
        ((theory3 ε).D su2 θ h 1 (theory3 ε).u) = 0)
    (noloss : ∀ c : Fin (theory3 ε).n → ℝ, (theory3 ε).NoLoss su2 θ c) :
    (theory3 ε).zero su2 θ = ⊥ :=
  Theory.zero_eq_bot (.three hε) hθ conf small noloss

end LeanD0D4
