import LeanProton.Ten
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Tactic.DeriveFintype

/-!
# Exchange of gauge bosons and baryon number

Context (true and complete): mathematical physics (proton decay in M-theory on `G₂` manifolds).
Nothing here concerns cryptography or security.

The four-fermion operators from the exchange of one gauge boson, for the gauge groups SU(5), flipped
SU(5), SU(4)×SU(2)×SU(2) and SU(3)³. The bosons are the matrices `E_ij` of the Lie algebra in the
representation of one family; the propagator at zero momentum is any matrix which is invariant under
the part of the gauge group named in the theorem. In SU(5) and flipped SU(5) the theorem `currents`
gives the two currents of every operator which changes baryon number; for the two other groups no
such operator exists (`deltaB_PS`, `deltaB_333`).
-/

open Matrix Finset Module

namespace Proton

/-- The four-fermion operator of gauge boson exchange: `T a` is the matrix of the boson `a` on the
states, `D a b` the propagator at zero momentum. Component `ψ̄_p ψ_q ψ̄_r ψ_s`. -/
def exchange {A S : Type*} [Fintype A] (T : A → Matrix S S ℂ) (D : A → A → ℂ) (p q r s : S) : ℂ :=
  ∑ a, ∑ b, D a b * (T a p q * T b r s)

/-- The change of baryon number. -/
def deltaB {S : Type*} (B : S → ℚ) (p q r s : S) : ℚ := B p - B q + (B r - B s)

/-- A component of the operator which is not zero has a pair of bosons which contributes. -/
theorem exists_of_exchange_ne_zero {A S : Type*} [Fintype A] {T : A → Matrix S S ℂ}
    {D : A → A → ℂ} {p q r s : S} (h : exchange T D p q r s ≠ 0) :
    ∃ a b, D a b ≠ 0 ∧ T a p q ≠ 0 ∧ T b r s ≠ 0 := by
  obtain ⟨a, -, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  obtain ⟨b, -, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero ha
  exact ⟨a, b, left_ne_zero_of_mul hb, left_ne_zero_of_mul (right_ne_zero_of_mul hb),
    right_ne_zero_of_mul (right_ne_zero_of_mul hb)⟩

/-- If every boson has a baryon number `β a` and the propagator conserves it, the operator conserves
baryon number. -/
theorem deltaB_eq_zero {A S : Type*} [Fintype A] {T : A → Matrix S S ℂ} {D : A → A → ℂ} {B : S → ℚ}
    {β : A → ℚ} (hT : ∀ a p q, T a p q ≠ 0 → B p - B q = β a)
    (hD : ∀ a b, D a b ≠ 0 → β a + β b = 0)
    {p q r s : S} (h : exchange T D p q r s ≠ 0) : deltaB B p q r s = 0 := by
  obtain ⟨a, b, h1, h2, h3⟩ := exists_of_exchange_ne_zero h
  rw [deltaB, hT a p q h2, hT b r s h3, hD a b h1]

/-! ### SU(5) and flipped SU(5) -/

/-- The states of `10 ⊕ 5bar`. -/
abbrev State5 := Pair ⊕ Fin 5

/-- The matrix of `g ∈ gl(5)` on `10 ⊕ 5bar`. -/
def act5 (g : Mat5) : Matrix State5 State5 ℂ := fromBlocks (lam2 g) 0 0 (-gᵀ)

/-- The kinds of states, `c` a colour index and `w` a weak one. In SU(5): `cc = u^c`, `cw = Q`,
`ww = e^c`, `cbar = d^c`, `wbar = L`. In flipped SU(5): `cc = d^c`, `cw = Q`, `ww = ν^c`,
`cbar = u^c`, `wbar = L`. -/
inductive Kind
  | cc | cw | ww | cbar | wbar
  deriving DecidableEq, Fintype

/-- The kind of a state. -/
def kind : State5 → Kind
  | .inl p => if p.1.2 < 3 then .cc else if p.1.1 < 3 then .cw else .ww
  | .inr i => if i < 3 then .cbar else .wbar

/-- Baryon number, the same function in both models. -/
def baryon5 (p : State5) : ℚ :=
  match kind p with
  | .cc => -1 / 3 | .cw => 1 / 3 | .ww => 0 | .cbar => -1 / 3 | .wbar => 0

/-- The bosons `E_ij`. -/
def T5 (a : Fin 5 × Fin 5) : Matrix State5 State5 ℂ := act5 (single a.1 a.2 1)

/-- The propagator is invariant under the diagonal matrices of SU(3)×SU(2)×U(1). -/
def IsInvariant5 (D : Fin 5 × Fin 5 → Fin 5 × Fin 5 → ℂ) : Prop :=
  ∀ a b, D a b ≠ 0 → (a.2 = b.1 ∧ a.1 = b.2) ∨ (a.1 = a.2 ∧ b.1 = b.2)

/-- The current connects two kinds. -/
def Connects (p q : State5) (k l : Kind) : Prop :=
  (kind p = k ∧ kind q = l) ∨ (kind p = l ∧ kind q = k)

/-- The same matrices with integer entries. -/
private def T5Int (a : Fin 5 × Fin 5) : State5 → State5 → ℤ
  | .inl q, .inl p =>
      (if a.1 = q.1.1 ∧ a.2 = p.1.1 then 1 else 0) * (if q.1.2 = p.1.2 then 1 else 0)
        - (if a.1 = q.1.2 ∧ a.2 = p.1.1 then 1 else 0) * (if q.1.1 = p.1.2 then 1 else 0)
        + (if a.1 = q.1.2 ∧ a.2 = p.1.2 then 1 else 0) * (if q.1.1 = p.1.1 then 1 else 0)
        - (if a.1 = q.1.1 ∧ a.2 = p.1.2 then 1 else 0) * (if q.1.2 = p.1.1 then 1 else 0)
  | .inr q, .inr p => -if a.1 = p ∧ a.2 = q then 1 else 0
  | _, _ => 0

private theorem T5_eq_cast (a : Fin 5 × Fin 5) (p q : State5) : T5 a p q = (T5Int a p q : ℂ) := by
  rcases p with p | p <;> rcases q with q | q <;>
    simp [T5, T5Int, act5, lam2, Matrix.single_apply, and_comm]

/-- The kinds of states which a boson `E_ij` can connect: `kindSteps i j k l` if it takes a state of
the kind `l` to a state of the kind `k`. The arguments `i`, `j` are `true` for a colour index and
`false` for a weak one. -/
def kindSteps : Bool → Bool → Kind → Kind → Bool
  | true, false, .cc, .cw | true, false, .cw, .ww | true, false, .wbar, .cbar => true
  | false, true, .cw, .cc | false, true, .ww, .cw | false, true, .cbar, .wbar => true
  | true, true, k, l | false, false, k, l => k = l
  | _, _, _, _ => false

private theorem steps_aux : ∀ (i j : Fin 5) (p q : State5),
    T5Int (i, j) p q = 0 ∨ kindSteps (i < 3) (j < 3) (kind p) (kind q) = true := by
  decide +kernel

/-- A matrix element of `E_ij` which is not zero connects two states of the kinds in `kindSteps`. -/
theorem kindSteps_of_ne_zero {a : Fin 5 × Fin 5} {p q : State5} (h : T5 a p q ≠ 0) :
    kindSteps (a.1 < 3) (a.2 < 3) (kind p) (kind q) = true :=
  (steps_aux a.1 a.2 p q).resolve_left fun h0 => h (by rw [T5_eq_cast, h0, Int.cast_zero])

private theorem eq_of_kindSteps : ∀ (i : Bool) (k l : Kind), kindSteps i i k l = true → k = l := by
  decide

/-- Baryon number as a function of the kind. -/
private def baryonKind : Kind → ℚ
  | .cc => -1 / 3 | .cw => 1 / 3 | .ww => 0 | .cbar => -1 / 3 | .wbar => 0

private theorem currents_aux : ∀ (i j : Bool) (k l m n : Kind), kindSteps i j k l = true →
    kindSteps j i m n = true → baryonKind k - baryonKind l + (baryonKind m - baryonKind n) ≠ 0 →
    (((k = .cc ∧ l = .cw) ∨ (k = .cw ∧ l = .cc)) ∧
        (((m = .cw ∧ n = .ww) ∨ (m = .ww ∧ n = .cw)) ∨
          ((m = .cbar ∧ n = .wbar) ∨ (m = .wbar ∧ n = .cbar)))) ∨
      (((m = .cc ∧ n = .cw) ∨ (m = .cw ∧ n = .cc)) ∧
        (((k = .cw ∧ l = .ww) ∨ (k = .ww ∧ l = .cw)) ∨
          ((k = .cbar ∧ l = .wbar) ∨ (k = .wbar ∧ l = .cbar)))) := by
  decide +kernel

/-- **The structure of the operators which change baryon number.** One current connects `cc` and
`cw` (SU(5): `u^c` and `Q`), the other one `cw` and `ww` (`Q` and `e^c`) or `cbar` and `wbar`
(`d^c` and `L`). -/
theorem currents {D : Fin 5 × Fin 5 → Fin 5 × Fin 5 → ℂ} (hD : IsInvariant5 D) {p q r s : State5}
    (h : exchange T5 D p q r s ≠ 0) (hB : deltaB baryon5 p q r s ≠ 0) :
    (Connects p q .cc .cw ∧ (Connects r s .cw .ww ∨ Connects r s .cbar .wbar)) ∨
      (Connects r s .cc .cw ∧ (Connects p q .cw .ww ∨ Connects p q .cbar .wbar)) := by
  obtain ⟨a, b, h1, h2, h3⟩ := exists_of_exchange_ne_zero h
  have hp := kindSteps_of_ne_zero h2
  have hr := kindSteps_of_ne_zero h3
  rcases hD a b h1 with ⟨h4, h5⟩ | ⟨h4, h5⟩
  · rw [← h4, ← h5] at hr
    exact currents_aux _ _ _ _ _ _ hp hr hB
  · rw [h4] at hp
    rw [h5] at hr
    have h6 : deltaB baryon5 p q r s = 0 := by
      simp only [deltaB, baryon5, eq_of_kindSteps _ _ _ hp, eq_of_kindSteps _ _ _ hr, sub_self,
        add_zero]
    exact absurd h6 hB

/-- **Two currents of 10's.** If the operator changes baryon number, a state `ww` takes part: the
`e^c` in SU(5), the `ν^c` in flipped SU(5). -/
theorem exists_ww {D : Fin 5 × Fin 5 → Fin 5 × Fin 5 → ℂ} (hD : IsInvariant5 D) {p q r s : Pair}
    (h : exchange T5 D (.inl p) (.inl q) (.inl r) (.inl s) ≠ 0)
    (hB : deltaB baryon5 (.inl p) (.inl q) (.inl r) (.inl s) ≠ 0) :
    kind (.inl p) = .ww ∨ kind (.inl q) = .ww ∨ kind (.inl r) = .ww ∨ kind (.inl s) = .ww := by
  have hk : ∀ t : Pair, kind (.inl t) ≠ .cbar := fun t => by
    simp only [kind]; split_ifs <;> decide
  have hc : ∀ t u : Pair, ¬ Connects (.inl t) (.inl u) .cbar .wbar := fun t u h =>
    h.elim (fun h => hk t h.1) fun h => hk u h.2
  rcases currents hD h hB with ⟨-, h1 | h1⟩ | ⟨-, h1 | h1⟩
  · rcases h1 with h1 | h1 <;> simp [h1]
  · exact absurd h1 (hc r s)
  · rcases h1 with h1 | h1 <;> simp [h1]
  · exact absurd h1 (hc p q)

/-- Two currents of 5bar's do not change baryon number. -/
theorem deltaB_fiveBar {D : Fin 5 × Fin 5 → Fin 5 × Fin 5 → ℂ} (hD : IsInvariant5 D)
    {p q r s : Fin 5} (h : exchange T5 D (.inr p) (.inr q) (.inr r) (.inr s) ≠ 0) :
    deltaB baryon5 (.inr p) (.inr q) (.inr r) (.inr s) = 0 := by
  by_contra hB
  have hk : ∀ t : Fin 5, kind (.inr t) ≠ .cw := fun t => by
    simp only [kind]; split_ifs <;> decide
  have hc : ∀ t u : Fin 5, ¬ Connects (.inr t) (.inr u) .cc .cw := fun t u h =>
    h.elim (fun h => hk u h.2) fun h => hk t h.1
  rcases currents hD h hB with ⟨h1, -⟩ | ⟨h1, -⟩
  · exact hc p q h1
  · exact hc r s h1

/-- The bosons of SU(5) have no baryon number: the operator `u^c → Q`, `e^c → Q` occurs. -/
theorem exists_deltaB : ∃ D, IsInvariant5 D ∧ ∃ p q r s, exchange T5 D p q r s ≠ 0 ∧
    deltaB baryon5 p q r s ≠ 0 := by
  refine ⟨fun a b => if b = a.swap then 1 else 0, fun a b h => ?_, .inl ⟨(0, 1), by decide⟩,
    .inl ⟨(1, 3), by decide⟩, .inl ⟨(3, 4), by decide⟩, .inl ⟨(0, 4), by decide⟩, ?_, ?_⟩
  · have hb : b = a.swap := by
      by_contra hne
      exact h (ite_eq_right hne)
    exact Or.inl (by simp [hb])
  · simp only [exchange, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      T5_eq_cast]
    norm_cast
  · decide +kernel

/-! ### SU(4) × SU(2) × SU(2) -/

/-- The states `(4, 2, 1) ⊕ (4bar, 1, 2)`; the index 3 of SU(4) is the lepton. -/
abbrev StatePS := (Fin 4 × Fin 2) ⊕ (Fin 4 × Fin 2)

/-- The bosons of SU(4) and of the two SU(2). -/
abbrev BosonPS := (Fin 4 × Fin 4) ⊕ (Fin 2 × Fin 2) ⊕ (Fin 2 × Fin 2)

/-- The matrices of the bosons, `E_ij` of each factor. -/
def TPS : BosonPS → Matrix StatePS StatePS ℂ
  | .inl a => fromBlocks (kronecker (single a.1 a.2 1) 1) 0 0 (-kronecker (single a.1 a.2 1)ᵀ 1)
  | .inr (.inl a) => fromBlocks (kronecker 1 (single a.1 a.2 1)) 0 0 0
  | .inr (.inr a) => fromBlocks 0 0 0 (kronecker 1 (single a.1 a.2 1))

/-- Baryon number of the states: `1/3` for the quarks, `-1/3` for the antiquarks. -/
def baryonPS : StatePS → ℚ
  | .inl p => if p.1 < 3 then 1 / 3 else 0
  | .inr p => if p.1 < 3 then -1 / 3 else 0

/-- The triality of a boson under the colour group: quark index minus quark index. -/
def trialityPS : BosonPS → ZMod 3
  | .inl a => (if a.1 < 3 then 1 else 0) - if a.2 < 3 then 1 else 0
  | .inr _ => 0

private theorem eq_of_single_ne_zero {n : Type*} [DecidableEq n] {i j p q : n}
    (h : single i j (1 : ℂ) p q ≠ 0) : i = p ∧ j = q := by
  by_contra hne
  exact h (by rw [Matrix.single_apply, ite_eq_right hne])

private theorem eq_of_one_ne_zero {n : Type*} [DecidableEq n] {p q : n}
    (h : (1 : Matrix n n ℂ) p q ≠ 0) : p = q := by
  by_contra hne
  exact h (Matrix.one_apply_ne hne)

/-- The baryon number of a boson of SU(4)×SU(2)×SU(2). -/
def betaPS : BosonPS → ℚ
  | .inl a => ((if a.1 < 3 then 1 else 0) - if a.2 < 3 then 1 else 0) / 3
  | .inr _ => 0

/-- If the trialities of two bosons add up to zero, the baryon numbers do. -/
theorem betaPS_add : ∀ a b : BosonPS, trialityPS a + trialityPS b = 0 →
    betaPS a + betaPS b = 0 := by
  decide +kernel

/-- **SU(4)×SU(2)×SU(2): gauge boson exchange conserves baryon number.** The propagator is invariant
under the centre of colour SU(3), nothing else is assumed. -/
theorem deltaB_PS {D : BosonPS → BosonPS → ℂ}
    (hD : ∀ a b, D a b ≠ 0 → trialityPS a + trialityPS b = 0) {p q r s : StatePS}
    (h : exchange TPS D p q r s ≠ 0) : deltaB baryonPS p q r s = 0 := by
  refine deltaB_eq_zero (β := betaPS) (fun a p q hT => ?_)
    (fun a b h => betaPS_add a b (hD a b h)) h
  rcases a with a | a | a <;> rcases p with p | p <;> rcases q with q | q
  · obtain ⟨h1, h2⟩ := eq_of_single_ne_zero (left_ne_zero_of_mul hT)
    simp only [baryonPS, betaPS, h1, h2]
    split_ifs <;> norm_num
  · exact absurd rfl hT
  · exact absurd rfl hT
  · obtain ⟨h1, h2⟩ := eq_of_single_ne_zero (left_ne_zero_of_mul (neg_ne_zero.1 hT))
    simp only [baryonPS, betaPS, h1, h2]
    split_ifs <;> norm_num
  · simp only [baryonPS, betaPS, eq_of_one_ne_zero (left_ne_zero_of_mul hT), sub_self]
  · exact absurd rfl hT
  · exact absurd rfl hT
  · exact absurd rfl hT
  · exact absurd rfl hT
  · exact absurd rfl hT
  · exact absurd rfl hT
  · simp only [baryonPS, betaPS, eq_of_one_ne_zero (left_ne_zero_of_mul hT), sub_self]

/-- An example for `deltaB_PS`: the propagator which pairs `E_ij` with `E_ji` is allowed, and a
boson of SU(4) which carries baryon number is exchanged. -/
theorem exists_exchange_PS : ∃ D : BosonPS → BosonPS → ℂ,
    (∀ a b, D a b ≠ 0 → trialityPS a + trialityPS b = 0) ∧
      ∃ p q r s, exchange TPS D p q r s ≠ 0 ∧ baryonPS p ≠ baryonPS q := by
  have ht : ∀ a : BosonPS,
      trialityPS a + trialityPS (a.map Prod.swap (Sum.map Prod.swap Prod.swap)) = 0 := by
    decide +kernel
  refine ⟨fun a b => if b = a.map Prod.swap (Sum.map Prod.swap Prod.swap) then 1 else 0,
    fun a b h => ?_, .inl (0, 0), .inl (3, 0), .inl (3, 0), .inl (0, 0), ?_, by decide +kernel⟩
  · have hb : b = a.map Prod.swap (Sum.map Prod.swap Prod.swap) := by
      by_contra hne
      exact h (ite_eq_right hne)
    rw [hb, ht]
  · simp only [exchange, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [Fintype.sum_eq_single (.inl (0, 3))]
    · simp [TPS]
    · intro a ha
      refine mul_eq_zero_of_left ?_ _
      rcases a with a | a | a
      · by_contra hT
        obtain ⟨h1, h2⟩ := eq_of_single_ne_zero (left_ne_zero_of_mul hT)
        exact ha (congrArg Sum.inl (Prod.ext h1 h2))
      · simp [TPS]
      · simp [TPS]

/-! ### SU(3)³ -/

/-- The states `(3, 3bar, 1) ⊕ (3bar, 1, 3) ⊕ (1, 3, 3bar)`, colour is the first factor. -/
abbrev State333 := (Fin 3 × Fin 3) ⊕ (Fin 3 × Fin 3) ⊕ (Fin 3 × Fin 3)

/-- The bosons of colour, left and right SU(3). -/
abbrev Boson333 := (Fin 3 × Fin 3) ⊕ (Fin 3 × Fin 3) ⊕ (Fin 3 × Fin 3)

/-- The matrices of the bosons of colour, left and right SU(3). -/
def T333 : Boson333 → Matrix State333 State333 ℂ
  | .inl a => fromBlocks (kronecker (single a.1 a.2 1) 1) 0 0
      (fromBlocks (-kronecker (single a.1 a.2 1)ᵀ 1) 0 0 0)
  | .inr (.inl a) => fromBlocks (-kronecker 1 (single a.1 a.2 1)ᵀ) 0 0
      (fromBlocks 0 0 0 (kronecker (single a.1 a.2 1) 1))
  | .inr (.inr a) => fromBlocks 0 0 0
      (fromBlocks (kronecker 1 (single a.1 a.2 1)) 0 0 (-kronecker 1 (single a.1 a.2 1)ᵀ))

/-- Baryon number: `1/3` for the quarks, `-1/3` for the antiquarks, `0` for the leptons. -/
def baryon333 : State333 → ℚ
  | .inl _ => 1 / 3
  | .inr (.inl _) => -1 / 3
  | .inr (.inr _) => 0

/-- **SU(3)³: gauge boson exchange conserves baryon number.** No condition on the propagator. -/
theorem deltaB_333 (D : Boson333 → Boson333 → ℂ) {p q r s : State333}
    (h : exchange T333 D p q r s ≠ 0) : deltaB baryon333 p q r s = 0 := by
  refine deltaB_eq_zero (β := fun _ => 0) (fun a p q hT => ?_) (fun _ _ _ => add_zero 0) h
  rcases a with a | a | a <;> rcases p with p | p | p <;> rcases q with q | q | q <;>
    first
      | exact sub_self _
      | exact absurd (by simp [T333]) hT

end Proton
