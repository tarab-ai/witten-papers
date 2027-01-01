import LeanProton.Flavour
import Geomlib.Algebra.FiberCount
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Charges on the two circles, heavy pairs, and the selection rule

Context (true and complete): mathematical physics (proton decay in M-theory on `G₂` manifolds).
Nothing here concerns cryptography or security.

Paper: `papers/proton-decay/proton-decay.tex`, the charges
under the discrete symmetry, heavy pairs of 10's, and the Green function of `S³/ℤ_n`.

## Model

The SU(5) gauge fields live on `Q = S³/ℤ_n`, with a Wilson line `W` of order `n`. The 10's and 5̄'s
sit at points of the two circles `S₁ = {z₂ = 0}` and `S₂ = {z₁ = 0}`. The symmetry of the model is
`(z₁, z₂) ↦ (z₁, e^{2πi/n} z₂)` together with a charge for each multiplet. It fixes the points of
both circles in `Q`; on a multiplet at a point of `S₂` it acts with an additional factor `W`. All
charges are elements of `ℤ/n`, `r : ZMod n` is the number of the Wilson line (`wilson`).
Heavy pairs are 10's and conjugate 10's with a mass matrix for each part `u^c, Q, e^c`; a light
field is a vector which the mass matrix annihilates. Anomalies and Yukawa couplings of the
additional pairs are not considered.

## Main statements

* `phase_down_sub_phase_lepton`, `same_circle`: the charges of the masses of down quark and lepton.
* `sum_mul_eq_zero_iff`, `injective_mulVec`, `injective_lightE`: with `m` 10's and `m - 1`
  conjugate 10's, `m` the order of `5r`, the three light parts lie in three different 10's.
* `amplitude_eq_zero_of_masses`: then every gauge boson amplitude with the `u^c` of this family
  vanishes, also with mixing of the doublets, if the other 10's have no mass terms with the
  conjugate 10's (`phase_ne_of_charge_eq`); `amplitude_eq_zero_of_one_split_family`: the same from the
  places of the light fields.
* `exists_partners`, `exists_allowed_same_ten`, `exists_common_ten_of_generic`: fewer than `m - 1`
  pairs do not separate the light fields; `not_exists_partners_E`: for `m - 1` pairs this is false.
* `eq_zero_of_circles`: a Green function with the symmetry vanishes between the two circles.
* `isSection_greenLens`, `greenLens_two`, `laplace_greenS3`, `tendsto_greenS3`, `finite_part`: the
  Green function of the round `S³/ℤ_n`.

## What is assumed

In `eq_zero_of_circles` the function `K` has the transformation laws of a section (`IsSection`) and
is invariant under the symmetry. The Green function of the Laplace operator on sections has both
properties, because it is unique; here they are proved for the round metric, for the explicit
function `greenLens`. That `greenLens` is the Green function is proved only for the single terms of
the sum: the equation away from the singularity (`laplace_greenS3`) and the singularity
(`tendsto_greenS3`).
-/

open Matrix Finset Module
open scoped ComplexConjugate

namespace Proton

/-! ### The charges under the Wilson line -/

section charges

variable {n : ℕ}

/-- The charge of the `i`-th vector of the 5 under the Wilson line
`W = diag(e^{2iρ}, e^{2iρ}, e^{2iρ}, e^{-3iρ}, e^{-3iρ})`, `e^{iρ} = e^{2πir/n}`, in units of
`2π/n`. -/
def wilson (r : ZMod n) : Fin 5 → ZMod n := ![2 * r, 2 * r, 2 * r, -3 * r, -3 * r]

/-- The three parts `u^c`, `Q`, `e^c` of a 10. -/
inductive Part
  | uc | Q | ec
  deriving DecidableEq, Fintype

/-- The part to which the vector `e_i ∧ e_j` belongs; the indices `0, 1, 2` are colours. -/
def part (i j : Fin 5) : Part :=
  if i < 3 then (if j < 3 then .uc else .Q) else (if j < 3 then .Q else .ec)

/-- The charge of a part of the 10 under the Wilson line. -/
def Part.charge (r : ZMod n) : Part → ZMod n
  | uc => 4 * r
  | Q => -r
  | ec => -6 * r

/-- The charges of the parts of the 10 are the sums of two charges of the 5. -/
theorem wilson_add_wilson (r : ZMod n) (i j : Fin 5) :
    wilson r i + wilson r j = (part i j).charge r := by
  fin_cases i <;> fin_cases j <;> simp [wilson, part, Part.charge] <;> ring

/-- The charge of `e_i ∧ e_j` in a 10 with the charge `s` at a point of `S₁` (`c = false`) or of
`S₂` (`c = true`). -/
def phaseTen (r : ZMod n) (c : Bool) (s : ZMod n) (i j : Fin 5) : ZMod n :=
  s + if c then wilson r i + wilson r j else 0

/-- The charge of the `i`-th component of a 5̄ with the charge `t` at a point of `S₁`
(`c = false`) or of `S₂` (`c = true`). -/
def phaseFiveBar (r : ZMod n) (c : Bool) (t : ZMod n) (i : Fin 5) : ZMod n :=
  t - if c then wilson r i else 0

/-- **Charges of the two mass terms.** In `10^{ij} 5̄_i H_j` the mass of the down quark uses
`i = 0, j = 3`, the mass of the lepton `i = 4, j = 3`. The two phases differ by `± 5ρ` if 10 and 5̄
lie on different circles, and by `0` if they lie on the same one. -/
theorem phase_down_sub_phase_lepton (r : ZMod n) (c c' cH : Bool) (s t h : ZMod n) :
    (phaseTen r c s 0 3 + phaseFiveBar r c' t 0 + phaseFiveBar r cH h 3) -
      (phaseTen r c s 4 3 + phaseFiveBar r c' t 4 + phaseFiveBar r cH h 3) =
    ((if c then 1 else 0) - if c' then 1 else 0) * (5 * r) := by
  have h0 : wilson r 0 = 2 * r := rfl
  have h3 : wilson r 3 = -3 * r := rfl
  have h4 : wilson r 4 = -3 * r := rfl
  rw [phaseTen, phaseTen, phaseFiveBar, phaseFiveBar, phaseFiveBar, h0, h3, h4]
  split_ifs <;> ring

/-- The mass of the down quark and the mass of the lepton are both allowed only if 10 and 5̄ lie on
the same circle. -/
theorem same_circle {r : ZMod n} (hr : 5 * r ≠ 0) {c c' cH : Bool} {s t h : ZMod n}
    (h1 : phaseTen r c s 0 3 + phaseFiveBar r c' t 0 + phaseFiveBar r cH h 3 = 0)
    (h2 : phaseTen r c s 4 3 + phaseFiveBar r c' t 4 + phaseFiveBar r cH h 3 = 0) : c = c' := by
  have h3 := phase_down_sub_phase_lepton r c c' cH s t h
  rw [h1, h2, sub_zero] at h3
  generalize 5 * r = d at h3 hr
  cases c <;> cases c' <;> first | rfl | simp [hr, hr.symm] at h3

end charges

section pairs

variable {n : ℕ} {I J : Type*}

/-! ### Mass matrices which the symmetry allows, and example E -/

/-- A set of multiplets: the circle on which each one lies (`true` is `S₂`), and its charge. For a
set of conjugate multiplets `charge` is minus the charge. -/
structure Placement (I : Type*) (n : ℕ) where
  onS₂ : I → Bool
  charge : I → ZMod n

/-- The charge of the part `c` of the multiplet `i`. -/
def Placement.phase (T : Placement I n) (r : ZMod n) (c : Part) (i : I) : ZMod n :=
  T.charge i + if T.onS₂ i then c.charge r else 0

/-- Mass matrices, one for each part, which the symmetry allows. -/
def IsAllowed (T : Placement I n) (B : Placement J n) (r : ZMod n)
    (M : Part → Matrix I J ℂ) : Prop :=
  ∀ c i j, M c i j ≠ 0 → T.phase r c i = B.phase r c j

/-- Example E: `m` 10's on `S₂` with the charges `s + j Δ`, `Δ = 5r`, `m` the order of `Δ`. -/
def tensE (r s : ZMod n) (m : ℕ) : Placement (ZMod m) n where
  onS₂ _ := true
  charge j := s + j.val • (5 * r)

/-- Example E: `m - 1` conjugate 10's on `S₁`. The common charge contains `-r`, the charge of the
part `Q` under the Wilson line. -/
def barsE (r s : ZMod n) (m : ℕ) : Placement {j : ZMod m // j ≠ 0} n where
  onS₂ _ := false
  charge j := s - r + j.1.val • (5 * r)

/-- Example E: the number of the 10 which holds the light field of each part. -/
def lightE {m : ℕ} : Part → ZMod m
  | .uc => -1
  | .Q => 0
  | .ec => 1

/-- Multiples of an element of order `m` with coefficients in `ℤ/m`. -/
private theorem val_nsmul_add {m : ℕ} [NeZero m] {x : ZMod n} (hm : addOrderOf x = m)
    (i j : ZMod m) : (i + j).val • x = i.val • x + j.val • x := by
  subst hm
  rw [← add_nsmul, ZMod.val_add, mod_addOrderOf_nsmul]

/-- Different elements of `ℤ/m` give different multiples of an element of order `m`. -/
private theorem val_nsmul_inj {m : ℕ} [NeZero m] {x : ZMod n} (hm : addOrderOf x = m)
    {i j : ZMod m} : i.val • x = j.val • x ↔ i = j := by
  refine ⟨fun h => ZMod.val_injective m ?_, fun h => by rw [h]⟩
  exact nsmul_injOn_Iio_addOrderOf (by simpa [hm] using i.val_lt) (by simpa [hm] using j.val_lt) h

/-- The charge of the part `c` of the 10 number `i`. -/
private theorem phase_tensE {m : ℕ} [NeZero m] {r : ZMod n} (hm : addOrderOf (5 * r) = m)
    (s : ZMod n) (c : Part) (i : ZMod m) :
    (tensE r s m).phase r c i = s - r + (i - lightE c).val • (5 * r) := by
  have h1 : (1 : ZMod m).val • (5 * r) = 5 * r := by
    rw [ZMod.val_one_eq_one_mod, ← hm, mod_addOrderOf_nsmul, one_nsmul]
  have h2 := val_nsmul_add hm (i - lightE c) (lightE c)
  rw [sub_add_cancel] at h2
  cases c
  · have h3 := val_nsmul_add hm i 1
    simp only [Placement.phase, tensE, Part.charge, lightE, sub_neg_eq_add, ite_true, h3, h1]
    ring
  · simp only [Placement.phase, tensE, Part.charge, lightE, sub_zero, ite_true]
    ring
  · simp only [Placement.phase, tensE, Part.charge, lightE, ite_true] at h2 ⊢
    rw [h2, h1]
    ring

/-- Example E: every heavy component has exactly one partner of the same charge, the light component
has none. -/
theorem phase_tensE_eq_iff {m : ℕ} [NeZero m] {r : ZMod n} (hm : addOrderOf (5 * r) = m)
    (s : ZMod n) (c : Part) (i : ZMod m) (j : {j : ZMod m // j ≠ 0}) :
    (tensE r s m).phase r c i = (barsE r s m).phase r c j ↔ (j : ZMod m) = i - lightE c := by
  rw [phase_tensE hm]
  simp only [Placement.phase, barsE, Bool.false_eq_true, ite_false, add_zero, add_right_inj]
  rw [val_nsmul_inj hm, eq_comm]

/-- **Example E, the light fields.** If all couplings which are allowed are different from zero, the
light field of the part `c` lies in the 10 with the number `lightE c`. -/
theorem sum_mul_eq_zero_iff {m : ℕ} [NeZero m] {r s : ZMod n} (hm : addOrderOf (5 * r) = m)
    {M : Part → Matrix (ZMod m) {j : ZMod m // j ≠ 0} ℂ}
    (hM : ∀ c i j, M c i j ≠ 0 ↔ (tensE r s m).phase r c i = (barsE r s m).phase r c j) (c : Part)
    (v : ZMod m → ℂ) :
    (∀ j, ∑ i, v i * M c i j = 0) ↔ ∀ i, i ≠ lightE c → v i = 0 := by
  have hM' : ∀ i j, M c i j ≠ 0 ↔ i = (j : ZMod m) + lightE c := fun i j => by
    rw [hM, phase_tensE_eq_iff hm, eq_sub_iff_add_eq, eq_comm]
  have hsum : ∀ j : {j : ZMod m // j ≠ 0},
      ∑ i, v i * M c i j = v ((j : ZMod m) + lightE c) * M c ((j : ZMod m) + lightE c) j := fun j =>
    Fintype.sum_eq_single _ fun i hi => by
      rw [not_not.1 (mt (hM' i j).1 hi), mul_zero]
  constructor
  · intro h i hi
    have h1 := h ⟨i - lightE c, sub_ne_zero.2 hi⟩
    rw [hsum] at h1
    simp only [sub_add_cancel] at h1
    exact (mul_eq_zero.1 h1).resolve_right ((hM' _ _).2 (sub_add_cancel _ _).symm)
  · intro h j
    rw [hsum, h _ fun h1 => j.2 (by simpa using h1), zero_mul]

/-- Example E: no component of the conjugate 10's is massless. -/
theorem injective_mulVec {m : ℕ} [NeZero m] {r s : ZMod n} (hm : addOrderOf (5 * r) = m)
    {M : Part → Matrix (ZMod m) {j : ZMod m // j ≠ 0} ℂ}
    (hM : ∀ c i j, M c i j ≠ 0 ↔ (tensE r s m).phase r c i = (barsE r s m).phase r c j) (c : Part) :
    Function.Injective (M c).mulVec := by
  have hM' : ∀ i j, M c i j ≠ 0 ↔ (j : ZMod m) = i - lightE c := fun i j => by
    rw [hM, phase_tensE_eq_iff hm]
  intro w w' h
  funext j
  have hrow : ∀ w : {j : ZMod m // j ≠ 0} → ℂ,
      (M c *ᵥ w) ((j : ZMod m) + lightE c) = M c ((j : ZMod m) + lightE c) j * w j := fun w =>
    Fintype.sum_eq_single _ fun j' hj' => by
      have h1 : M c ((j : ZMod m) + lightE c) j' = 0 :=
        not_not.1 (mt (hM' _ j').1 fun h1 => hj' (Subtype.ext (by simpa using h1)))
      exact mul_eq_zero_of_left h1 _
  have h1 := congrFun h ((j : ZMod m) + lightE c)
  rw [hrow, hrow] at h1
  exact mul_left_cancel₀ ((hM' _ _).2 (by simp)) h1

/-- Example E: the three light fields lie in three different 10's if the order is at least 3, that
is if the fraction of charge `5r/n` is not `0` or `1/2`. -/
theorem injective_lightE {m : ℕ} (hm : 3 ≤ m ∨ m = 0) :
    Function.Injective (lightE : Part → ZMod m) := by
  have h2 : (2 : ZMod m) ≠ 0 := by
    intro h
    have h1 : ((2 : ℕ) : ZMod m) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at h1
    rcases hm with hm | rfl
    · exact absurd (Nat.le_of_dvd two_pos h1) (by omega)
    · simp at h1
  have h1 : (1 : ZMod m) ≠ 0 := by
    intro h
    exact h2 (by rw [← one_add_one_eq_two, h, add_zero])
  have h3 : (-1 : ZMod m) ≠ 1 := by
    intro h
    exact h2 (by rw [← one_add_one_eq_two]; nth_rw 1 [← h]; exact neg_add_cancel 1)
  intro c c' h
  cases c <;> cases c' <;> simp_all [lightE, eq_comm]

/-- Example E: all light parts have one charge, that of a 10 on `S₁`. -/
theorem phase_lightE {m : ℕ} [NeZero m] {r : ZMod n} (hm : addOrderOf (5 * r) = m) (s : ZMod n)
    (c : Part) : (tensE r s m).phase r c (lightE c) = s - r := by
  rw [phase_tensE hm, sub_self, ZMod.val_zero, zero_nsmul, add_zero]

/-- If `u^c` has no common 10 with `u` and `q`, every gauge boson amplitude vanishes, for every
Green function. -/
theorem amplitude_eq_zero [Fintype I] {uc u q : I → ℂ} (h : ∀ a, uc a ≠ 0 → u a = 0 ∧ q a = 0)
    (K : I → I → ℂ) (ec : I → ℂ) : amplitude K uc u q ec = 0 := by
  refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
  by_cases ha : uc a = 0
  · simp [ha]
  · simp [h a ha]

/-- **One split family is enough, also with quark mixing.** The 10's are those of example E and two
more. `uc` is the light `u^c` of the split family, `f k` the 10 of the light doublet of the family
`k`, `u` and `q` are any two combinations of the three doublets. Then every gauge boson amplitude
with this `u^c` vanishes. -/
theorem amplitude_eq_zero_of_one_split_family {m : ℕ} [NeZero m] (hm : 2 ≤ m)
    {f : Fin 3 → ZMod m ⊕ Fin 2} (hf : f = ![.inl (lightE .Q), .inr 0, .inr 1])
    {uc u q : ZMod m ⊕ Fin 2 → ℂ} (huc : ∀ a, a ≠ .inl (lightE .uc) → uc a = 0)
    (hu : ∀ a, a ∉ Set.range f → u a = 0) (hq : ∀ a, a ∉ Set.range f → q a = 0)
    (K : ZMod m ⊕ Fin 2 → ZMod m ⊕ Fin 2 → ℂ) (ec : ZMod m ⊕ Fin 2 → ℂ) :
    amplitude K uc u q ec = 0 := by
  refine amplitude_eq_zero (fun a ha => ?_) K ec
  have : Fact (1 < m) := ⟨hm⟩
  have h1 : a ∉ Set.range f := by
    rw [not_not.1 (mt (huc a) ha), hf]
    rintro ⟨k, hk⟩
    fin_cases k <;> simp [lightE, eq_comm] at hk
  exact ⟨hu a h1, hq a h1⟩

/-- Two more 10's on `S₁` with the charge `s - r` of the light fields have no mass terms with the
conjugate 10's of example E. -/
theorem phase_ne_of_charge_eq {m : ℕ} [NeZero m] {r : ZMod n} (hm : addOrderOf (5 * r) = m) (s : ZMod n)
    {I : Type*} {T : Placement I n} {k : I} (h1 : T.onS₂ k = false) (h2 : T.charge k = s - r)
    (c : Part) (j : {j : ZMod m // j ≠ 0}) :
    T.phase r c k ≠ (barsE r s m).phase r c j := by
  have h3 : (tensE r s m).phase r c (lightE c) = T.phase r c k := by
    rw [phase_lightE hm]
    simp [Placement.phase, h1, h2]
  rw [← h3, Ne, phase_tensE_eq_iff hm, sub_self]
  exact j.2

/-- **One split family is enough, from the mass matrices.** The 10's are those of example E and
others, numbered by `I`, for which the symmetry allows no mass terms with the conjugate 10's. All
mass terms allowed within example E are present. `uc` is a light `u^c` without a part in the other
10's, `u` and `q` are any light doublets. Then every gauge boson amplitude vanishes. -/
theorem amplitude_eq_zero_of_masses {m : ℕ} [NeZero m] (hm2 : 2 ≤ m) {r s : ZMod n}
    (hm : addOrderOf (5 * r) = m) {I : Type*} [Fintype I] {T : Placement I n}
    (hT : ∀ c k j, T.phase r c k ≠ (barsE r s m).phase r c j)
    {M : Part → Matrix (ZMod m ⊕ I) {j : ZMod m // j ≠ 0} ℂ}
    (hM : ∀ c i j, M c (.inl i) j ≠ 0 ↔ (tensE r s m).phase r c i = (barsE r s m).phase r c j)
    (hM' : ∀ c k j, M c (.inr k) j ≠ 0 → T.phase r c k = (barsE r s m).phase r c j)
    {uc u q : ZMod m ⊕ I → ℂ} (huc : ∀ j, ∑ a, uc a * M .uc a j = 0) (huc' : ∀ k, uc (.inr k) = 0)
    (hu : ∀ j, ∑ a, u a * M .Q a j = 0) (hq : ∀ j, ∑ a, q a * M .Q a j = 0)
    (K : ZMod m ⊕ I → ZMod m ⊕ I → ℂ) (ec : ZMod m ⊕ I → ℂ) : amplitude K uc u q ec = 0 := by
  have h0 : ∀ c k j, M c (.inr k) j = 0 := fun c k j => by
    by_contra h
    exact hT c k j (hM' c k j h)
  have key : ∀ (c : Part) (v : ZMod m ⊕ I → ℂ), (∀ j, ∑ a, v a * M c a j = 0) →
      ∀ i, i ≠ lightE c → v (.inl i) = 0 := fun c v hv =>
    (sum_mul_eq_zero_iff hm (M := fun c i j => M c (.inl i) j) hM c fun i => v (.inl i)).1
      fun j => by simpa [Fintype.sum_sum_type, h0] using hv j
  have : Fact (1 < m) := ⟨hm2⟩
  refine amplitude_eq_zero (fun a ha => ?_) K ec
  rcases a with i | k
  · have hi : i = lightE .uc := not_not.1 (mt (key .uc uc huc i) ha)
    have h1 : i ≠ lightE .Q := by simp [hi, lightE]
    exact ⟨key .Q u hu i h1, key .Q q hq i h1⟩
  · exact absurd (huc' k) ha

/-- The zero is lost when the light `u^c` has a part `uc a ≠ 0` in a 10 that also holds parts of the
light doublets: then the leading amplitude for an `e^c` in the same 10 is not zero. -/
theorem exists_leading_ne_zero [Fintype I] [DecidableEq I] {uc u q : I → ℂ} {a : I} (h : uc a ≠ 0)
    (hu : u a ≠ 0) (hq : q a ≠ 0) : leading uc u q (Pi.single a 1) ≠ 0 := by
  have h1 : leading uc u q (Pi.single a 1) = 2 * (star (uc a) * u a * q a) := by
    rw [leading, Fintype.sum_eq_single a fun b hb => by simp [hb]]
    simp
  rw [h1]
  exact mul_ne_zero two_ne_zero (mul_ne_zero (mul_ne_zero (star_ne_zero.2 h) hu) hq)

/-! ### Fewer pairs -/

/-- A function with a period `d` of order larger than `k + 1`, which is negative at no more than
`k` places, and which is smaller than `δ(·, q₀)` at no more than `k` places, is 0. -/
private theorem eq_zero_of_periodic [NeZero n] {d : ZMod n} {k : ℕ} (hk : k + 1 < addOrderOf d)
    {f : ZMod n → ℤ} (hf : ∀ q, f (q + d) = f q) (q₀ : ZMod n)
    (h1 : ∀ S : Finset (ZMod n), (∀ q ∈ S, f q < 0) → #S ≤ k)
    (h2 : ∀ S : Finset (ZMod n), (∀ q ∈ S, (if q = q₀ then 1 else 0) - f q < 0) → #S ≤ k)
    (q : ZMod n) : f q = 0 := by
  have hf' : ∀ t : ℕ, f (q + t • d) = f q := by
    intro t
    induction t with
    | zero => simp
    | succ t ih => rw [succ_nsmul, ← add_assoc, hf, ih]
  let O : Finset (ZMod n) := (range (addOrderOf d)).image fun t => q + t • d
  have hO : #O = addOrderOf d := by
    rw [Finset.card_image_of_injOn, card_range]
    intro s hs t ht hst
    exact nsmul_injOn_Iio_addOrderOf (by simpa using hs) (by simpa using ht)
      (add_left_cancel hst)
  have hfO : ∀ x ∈ O, f x = f q := by
    intro x hx
    obtain ⟨t, -, rfl⟩ := Finset.mem_image.1 hx
    exact hf' t
  by_contra hq
  rcases lt_or_gt_of_ne hq with h | h
  · have := h1 O fun x hx => by rw [hfO x hx]; exact h
    omega
  · have h3 := h2 (O.erase q₀) fun x hx => by
      rw [Finset.mem_erase] at hx
      rw [hfO x hx.2, ite_eq_right hx.1]
      omega
    have h4 := Finset.pred_card_le_card_erase (s := O) (a := q₀)
    omega

/-- Two functions on `ℤ/n`, the sum of which, with the second one shifted by `0`, `-d` and `d`, is
each time 1 at one place and 0 elsewhere. If the order of `d` is larger than `k + 1` and both
functions are negative at no more than `k` places, one of them is 0. -/
private theorem eq_ite_or_eq_ite [NeZero n] {d : ZMod n} {k : ℕ} (hk : k + 1 < addOrderOf d)
    {a b : ZMod n → ℤ} {q₀ q₁ q₂ : ZMod n} (h0 : ∀ q, a q + b q = if q = q₀ then 1 else 0)
    (h1 : ∀ q, a q + b (q - d) = if q = q₁ then 1 else 0)
    (h2 : ∀ q, a q + b (q + d) = if q = q₂ then 1 else 0)
    (ha : ∀ S : Finset (ZMod n), (∀ q ∈ S, a q < 0) → #S ≤ k)
    (hb : ∀ S : Finset (ZMod n), (∀ q ∈ S, b q < 0) → #S ≤ k) :
    (∀ q, a q = (if q = q₀ then 1 else 0) ∧ b q = 0) ∨
      ∀ q, a q = 0 ∧ b q = if q = q₀ then 1 else 0 := by
  have h3 : q₁ = q₀ ∨ q₁ - d = q₀ := by
    have e0 := h0 q₁
    have e1 := h1 q₁
    have e2 := h2 (q₁ - d)
    have e3 := h0 (q₁ - d)
    rw [sub_add_cancel] at e2
    rw [ite_eq_left rfl] at e1
    by_contra! h
    rw [ite_eq_right h.1] at e0
    rw [ite_eq_right h.2] at e3
    split_ifs at e2 <;> omega
  rcases h3 with rfl | h3
  · left
    have hb0 := eq_zero_of_periodic hk (f := b) (fun q => by
      have e1 := h1 (q + d)
      have e2 := h0 (q + d)
      rw [add_sub_cancel_right] at e1
      omega) q₁ hb fun S hS => ha S fun q hq => by
        have := h0 q
        have := hS q hq
        omega
    intro q
    have := h0 q
    rw [hb0 q, add_zero] at this
    exact ⟨this, hb0 q⟩
  · right
    have ha0 := eq_zero_of_periodic hk (f := a) (fun q => by
      have e1 := h1 (q + d)
      have e2 := h0 q
      rw [add_sub_cancel_right] at e1
      have e3 : (q + d = q₁) ↔ q = q₀ := by rw [← h3, eq_sub_iff_add_eq]
      simp only [e3] at e1
      omega) q₀ ha fun S hS => hb S fun q hq => by
        have := h0 q
        have := hS q hq
        omega
    intro q
    have := h0 q
    rw [ha0 q, zero_add] at this
    exact ⟨ha0 q, this⟩

/-- The number of multiplets on the circle `c` with the charge `q`. -/
private def count [Fintype I] (T : Placement I n) (c : Bool) (q : ZMod n) : ℕ :=
  Fintype.card {i // (T.onS₂ i, T.charge i) = (c, q)}

/-- The numbers of multiplets on the two circles, summed over all charges. -/
private theorem sum_count [Fintype I] [NeZero n] (T : Placement I n) :
    ∑ q, count T false q + ∑ q, count T true q = Fintype.card I := by
  have h := Fintype.card_congr (Equiv.sigmaFiberEquiv fun i => (T.onS₂ i, T.charge i))
  rw [Fintype.card_sigma, Fintype.sum_prod_type, Fintype.sum_bool, add_comm] at h
  exact h

/-- The number of multiplets whose part `c` has the charge `q`, by circles. -/
private theorem card_phase_eq [Fintype I] (T : Placement I n) (r : ZMod n) (c : Part)
    (q : ZMod n) : Fintype.card {i // T.phase r c i = q} =
      count T false q + count T true (q - c.charge r) := by
  classical
  rw [count, count, Fintype.card_subtype, Fintype.card_subtype, Fintype.card_subtype,
    ← Finset.card_union_of_disjoint]
  · congr 1
    ext i
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter, Finset.mem_filter,
      Placement.phase]
    cases h : T.onS₂ i <;> simp [eq_sub_iff_add_eq]
  · rw [Finset.disjoint_filter]
    intro i _ h1 h2
    rw [h1] at h2
    simp at h2

/-- A set of places at each of which a function is at least 1 has no more elements than the sum of
the function. -/
private theorem card_le_sum [NeZero n] {f : ZMod n → ℕ} {S : Finset (ZMod n)}
    (h : ∀ q ∈ S, 0 < f q) : #S ≤ ∑ q, f q := by
  calc #S = ∑ _q ∈ S, 1 := by simp
    _ ≤ ∑ q ∈ S, f q := Finset.sum_le_sum h
    _ ≤ ∑ q, f q := Finset.sum_le_sum_of_subset (subset_univ S)

/-- **Fewer pairs.** Take any number of pairs smaller than `m - 1`, `m` the order of `5r`, on any
circles and with any charges, such that all heavy parts can get a mass. Then one 10 is left over
when each conjugate 10 is given a 10 on the same circle with the same charge. For `m - 1` pairs this
is false, see `not_exists_partners_E`. -/
theorem exists_partners [Fintype I] [Fintype J] [NeZero n] {r : ZMod n} (T : Placement I n)
    (B : Placement J n) (hIJ : Fintype.card I = Fintype.card J + 1)
    (hJ : Fintype.card J + 1 < addOrderOf (5 * r)) {M : Part → Matrix I J ℂ}
    (hM : IsAllowed T B r M) (hinj : ∀ c, Function.Injective (M c).mulVec) :
    ∃ (i₀ : I) (σ : J ≃ {i // i ≠ i₀}),
      ∀ j, T.onS₂ (σ j) = B.onS₂ j ∧ T.charge (σ j) = B.charge j := by
  have hT := sum_count T
  have hB := sum_count B
  -- the numbers of 10's minus the numbers of conjugate 10's on the two circles
  let a : ZMod n → ℤ := fun q => count T false q - count B false q
  let b : ZMod n → ℤ := fun q => count T true q - count B true q
  have hab : ∀ c : Part, ∃ q₀, ∀ q, a q + b (q - c.charge r) = if q = q₀ then 1 else 0 := by
    intro c
    refine Fintype.exists_eq_ite_of_sum_eq_one (fun q => ?_) ?_
    · have h := Matrix.card_fiber_le_of_injective_mulVec (hM c) (hinj c) q
      rw [card_phase_eq, card_phase_eq] at h
      simp only [a, b]
      omega
    · have h : ∑ q, b (q - c.charge r) = ∑ q, b q :=
        Equiv.sum_comp (Equiv.subRight (c.charge r)) b
      rw [Finset.sum_add_distrib, h]
      simp only [a, b, Finset.sum_sub_distrib, ← Nat.cast_sum]
      omega
  obtain ⟨q₀, h0⟩ := hab .Q
  obtain ⟨q₁, h1⟩ := hab .uc
  obtain ⟨q₂, h2⟩ := hab .ec
  have hmain := eq_ite_or_eq_ite hJ (a := a) (b := fun q => b (q + r))
    (fun q => by simpa [Part.charge] using h0 q)
    (fun q => by rw [← h1 q, Part.charge]; congr 2; ring)
    (fun q => by rw [← h2 q, Part.charge]; congr 2; ring)
    (fun S hS => (card_le_sum (f := count B false) fun q hq => by
      have := hS q hq
      simp only [a] at this
      omega).trans (by omega))
    (fun S hS => (card_le_sum (f := fun q => count B true (q + r)) fun q hq => by
      have := hS q hq
      simp only [b] at this
      omega).trans (by
        have h : ∑ q, count B true (q + r) = ∑ q, count B true q :=
          Equiv.sum_comp (Equiv.addRight r) (count B true)
        omega))
  have hx : ∃ x₀, ∀ x, Fintype.card {i // (T.onS₂ i, T.charge i) = x} =
      Fintype.card {j // (B.onS₂ j, B.charge j) = x} + if x = x₀ then 1 else 0 := by
    rcases hmain with h | h
    · refine ⟨(false, q₀), fun ⟨c, q⟩ => ?_⟩
      change count T c q = count B c q + _
      cases c
      · have := (h q).1
        simp only [a] at this
        simp only [Prod.mk.injEq, true_and]
        split_ifs at this ⊢ <;> omega
      · have := (h (q - r)).2
        simp only [b, sub_add_cancel] at this
        simp only [Prod.mk.injEq, Bool.true_eq_false, false_and, ite_false]
        omega
    · refine ⟨(true, q₀ + r), fun ⟨c, q⟩ => ?_⟩
      change count T c q = count B c q + _
      cases c
      · have := (h q).1
        simp only [a] at this
        simp only [Prod.mk.injEq, Bool.false_eq_true, false_and, ite_false]
        omega
      · have := (h (q - r)).2
        simp only [b, sub_add_cancel, sub_eq_iff_eq_add] at this
        simp only [Prod.mk.injEq, true_and]
        split_ifs at this ⊢ <;> omega
  obtain ⟨x₀, hx⟩ := hx
  obtain ⟨i₀, σ, -, hσ⟩ := Fintype.exists_equiv_ne_of_card_fiber hx
  exact ⟨i₀, σ, fun j => by simpa using hσ j⟩

/-- The coupling of each conjugate 10 to its partner, with the strength 1 for all parts. -/
private def pairing [DecidableEq I] {i₀ : I} (σ : J ≃ {i // i ≠ i₀}) : Matrix I J ℂ :=
  fun i j => if i = σ j then 1 else 0

/-- The couplings of partners with equal circle and equal charge are allowed. -/
private theorem isAllowed_pairing [DecidableEq I] {T : Placement I n} {B : Placement J n}
    {i₀ : I} {σ : J ≃ {i // i ≠ i₀}}
    (hσ : ∀ j, T.onS₂ (σ j) = B.onS₂ j ∧ T.charge (σ j) = B.charge j) (r : ZMod n) :
    IsAllowed T B r fun _ => pairing σ := by
  intro c i j h
  have h1 : i = σ j := by
    by_contra h2
    exact h (ite_eq_right h2)
  rw [h1, Placement.phase, Placement.phase, (hσ j).1, (hσ j).2]

/-- For fewer than `m - 1` pairs the symmetry does not separate the light fields: there are allowed
couplings for which all heavy parts are massive and all three light fields lie in one 10. -/
theorem exists_allowed_same_ten [Fintype I] [Fintype J] [NeZero n] {r : ZMod n} (T : Placement I n)
    (B : Placement J n) (hIJ : Fintype.card I = Fintype.card J + 1)
    (hJ : Fintype.card J + 1 < addOrderOf (5 * r)) {M : Part → Matrix I J ℂ}
    (hM : IsAllowed T B r M) (hinj : ∀ c, Function.Injective (M c).mulVec) :
    ∃ (i₀ : I) (M' : Part → Matrix I J ℂ), IsAllowed T B r M' ∧
      (∀ c, Function.Injective (M' c).mulVec) ∧
      ∀ c (v : I → ℂ), (∀ j, ∑ i, v i * M' c i j = 0) ↔ ∀ i, i ≠ i₀ → v i = 0 := by
  classical
  obtain ⟨i₀, σ, hσ⟩ := exists_partners T B hIJ hJ hM hinj
  refine ⟨i₀, fun _ => pairing σ, isAllowed_pairing hσ r, fun _ w w' h => ?_, fun _ v => ?_⟩
  · funext j
    have h1 : ∀ w : J → ℂ, (pairing σ *ᵥ w) (σ j) = w j := fun w => by
      simp [Matrix.mulVec, dotProduct, pairing, Subtype.val_inj]
    rw [← h1 w, ← h1 w', h]
  · have h1 : ∀ j, ∑ i, v i * pairing σ i j = v (σ j) := fun j => by simp [pairing]
    simp only [h1]
    refine ⟨fun h i hi => ?_, fun h j => h _ (σ j).2⟩
    simpa using h (σ.symm ⟨i, hi⟩)

/-- The same for almost all couplings. On the finite-dimensional space of the allowed couplings
there is a polynomial, not identically zero, such that all three light fields have a part in the 10
number `i₀` whenever it does not vanish. So the symmetry does not make the leading amplitude
vanish. -/
theorem exists_common_ten_of_generic [Fintype I] [Fintype J] [NeZero n] {r : ZMod n}
    (T : Placement I n) (B : Placement J n) (hIJ : Fintype.card I = Fintype.card J + 1)
    (hJ : Fintype.card J + 1 < addOrderOf (5 * r)) {M : Part → Matrix I J ℂ}
    (hM : IsAllowed T B r M) (hinj : ∀ c, Function.Injective (M c).mulVec) :
    ∃ (i₀ : I) (p : MvPolynomial (Part × I × J) ℂ),
      (∃ M', IsAllowed T B r M' ∧ MvPolynomial.eval (fun x => M' x.1 x.2.1 x.2.2) p ≠ 0) ∧
      ∀ M', IsAllowed T B r M' → MvPolynomial.eval (fun x => M' x.1 x.2.1 x.2.2) p ≠ 0 →
        ∀ c (v : I → ℂ), v ≠ 0 → (∀ j, ∑ i, v i * M' c i j = 0) → v i₀ ≠ 0 := by
  classical
  obtain ⟨i₀, σ, hσ⟩ := exists_partners T B hIJ hJ hM hinj
  have hdet : ∀ (M' : Part → Matrix I J ℂ) (c : Part),
      MvPolynomial.eval (fun x => M' x.1 x.2.1 x.2.2)
        (Matrix.det (Matrix.of fun j j' : J => MvPolynomial.X (c, (σ j : I), j'))) =
      Matrix.det (Matrix.of fun j j' : J => M' c (σ j) j') := by
    intro M' c
    rw [RingHom.map_det]
    congr 1
    ext j j'
    simp
  refine ⟨i₀, ∏ c, Matrix.det (Matrix.of fun j j' : J => MvPolynomial.X (c, (σ j : I), j')),
    ⟨fun _ => pairing σ, isAllowed_pairing hσ r, ?_⟩, fun M' _ hM' c v hv h hv0 => hv ?_⟩
  · rw [map_prod, Finset.prod_ne_zero_iff]
    intro c _
    have h1 : (Matrix.of fun j j' : J => pairing σ (σ j) j') = 1 := by
      ext j j'
      simp [pairing, Matrix.one_apply, Subtype.val_inj]
    refine (hdet (fun _ => pairing σ) c).trans_ne ?_
    rw [h1, Matrix.det_one]
    exact one_ne_zero
  · rw [map_prod, Finset.prod_ne_zero_iff] at hM'
    have h1 := hM' c (mem_univ c)
    rw [hdet] at h1
    have h2 : (fun j => v (σ j)) = 0 := by
      refine Matrix.eq_zero_of_vecMul_eq_zero h1 (funext fun j' => ?_)
      have h3 := h j'
      rw [← Fintype.sum_subtype_add_sum_subtype (fun i => i ≠ i₀),
        Finset.sum_eq_zero (s := univ (α := {i // ¬ i ≠ i₀})), add_zero, ← σ.sum_comp] at h3
      · exact h3
      · intro i _
        have h4 : v i = 0 := by rw [not_not.1 i.2, hv0]
        rw [h4, zero_mul]
    funext i
    by_cases hi : i = i₀
    · rw [hi, hv0, Pi.zero_apply]
    · simpa using congrFun h2 (σ.symm ⟨i, hi⟩)

/-- Without the condition on `e^c` one pair is enough: two 10's on `S₂` and one conjugate 10 on `S₁`
separate `u^c` from `Q`, but `e^c` then has two massless 10's. -/
theorem one_pair_without_ec [NeZero n] {r : ZMod n} (h1 : 3 ≤ addOrderOf (5 * r)) :
    let T : Placement (Fin 2) n := ⟨fun _ => true, ![0, 5 * r]⟩
    let B : Placement (Fin 1) n := ⟨fun _ => false, fun _ => 4 * r⟩
    (∀ i, T.phase r .uc i = B.phase r .uc 0 ↔ i = 0) ∧
      (∀ i, T.phase r .Q i = B.phase r .Q 0 ↔ i = 1) ∧
      ∀ i, T.phase r .ec i ≠ B.phase r .ec 0 := by
  have h5 : 5 * r ≠ 0 := by
    intro h
    rw [h, addOrderOf_zero] at h1
    omega
  have h10 : 10 * r ≠ 0 := by
    intro h
    have h2 : 2 • (5 * r) = 0 := by rw [← h, nsmul_eq_mul]; push_cast; ring
    have := Nat.le_of_dvd two_pos (addOrderOf_dvd_of_nsmul_eq_zero h2)
    omega
  refine ⟨fun i => ?_, fun i => ?_, fun i => ?_⟩
  · fin_cases i
    · simp [Placement.phase, Part.charge]
    · simpa [Placement.phase, Part.charge] using h5
  · fin_cases i
    · simpa [Placement.phase, Part.charge] using
        fun h : -r = 4 * r => h5 (by linear_combination -h)
    · simpa [Placement.phase, Part.charge] using
        show 5 * r + -r = 4 * r by ring
  · fin_cases i
    · simpa [Placement.phase, Part.charge] using
        fun h : -(6 * r) = 4 * r => h10 (by linear_combination -h)
    · simpa [Placement.phase, Part.charge] using
        fun h : 5 * r + -(6 * r) = 4 * r => h5 (by linear_combination -h)

/-- The number `m - 1` in `exists_partners` cannot be replaced by a larger one: in example E there
are `m - 1` pairs, all heavy parts are massive by `injective_mulVec`, and no conjugate 10 has a 10
on the same circle. -/
theorem not_exists_partners_E {m : ℕ} (hm : 2 ≤ m) (r s : ZMod n) :
    ¬ ∃ (i₀ : ZMod m) (σ : {j : ZMod m // j ≠ 0} ≃ {i : ZMod m // i ≠ i₀}),
      ∀ j, (tensE r s m).onS₂ (σ j) = (barsE r s m).onS₂ j ∧
        (tensE r s m).charge (σ j) = (barsE r s m).charge j := by
  rintro ⟨i₀, σ, h⟩
  have : Fact (1 < m) := ⟨hm⟩
  exact Bool.true_eq_false.mp (h ⟨1, one_ne_zero⟩).1

/-! Examples. -/

/-- Example E for `n = 6`, `r = 2`, `m = 3`: the order of `5r`, and couplings which satisfy the
hypothesis of `sum_mul_eq_zero_iff` and `injective_mulVec`. -/
example : addOrderOf (5 * 2 : ZMod 6) = 3 ∧
    ∃ M : Part → Matrix (ZMod 3) {j : ZMod 3 // j ≠ 0} ℂ, ∀ c i j, M c i j ≠ 0 ↔
      (tensE (2 : ZMod 6) 1 3).phase 2 c i = (barsE (2 : ZMod 6) 1 3).phase 2 c j := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  exact ⟨addOrderOf_eq_prime (by decide) (by decide), fun c i j =>
    if (tensE (2 : ZMod 6) 1 3).phase 2 c i = (barsE (2 : ZMod 6) 1 3).phase 2 c j then 1 else 0,
    fun c i j => by simp⟩

/-- Without the shift by `-r` in `barsE` the symmetry can forbid all masses of the part `Q`: this is
so for `n = 20`, `r = 1`, where `5r` has the order 4. -/
example : ∀ i j : ZMod 4, (tensE (1 : ZMod 20) 0 4).phase 1 .Q i ≠ j.val • (5 * 1) := by
  decide

/-- The hypotheses of `exists_partners` hold for two 10's on `S₁` with the charges 0 and 1 and one
conjugate 10 on `S₁` with the charge 1, for `n = 6`, `r = 2`. -/
example :
    let T : Placement (Fin 2) 6 := ⟨fun _ => false, ![0, 1]⟩
    let B : Placement (Fin 1) 6 := ⟨fun _ => false, fun _ => 1⟩
    let M : Part → Matrix (Fin 2) (Fin 1) ℂ := fun _ => !![0; 1]
    Fintype.card (Fin 2) = Fintype.card (Fin 1) + 1 ∧
      Fintype.card (Fin 1) + 1 < addOrderOf (5 * 2 : ZMod 6) ∧ IsAllowed T B 2 M ∧
      ∀ c, Function.Injective (M c).mulVec := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have h3 : addOrderOf (5 * 2 : ZMod 6) = 3 := addOrderOf_eq_prime (by decide) (by decide)
  refine ⟨rfl, by rw [h3]; decide, fun c i j h => ?_, fun c v w h => ?_⟩
  · fin_cases i <;> fin_cases j <;> simp [Placement.phase] at h ⊢
  · funext j
    fin_cases j
    simpa [Matrix.mulVec, dotProduct] using congrFun h 1

end pairs

/-! ### The selection rule and the Green function of the round `S³/ℤ_n` -/

section rule

/-- The three-sphere in `ℂ²`. -/
noncomputable abbrev S3 := Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1

/-- The map `(z₁, z₂) ↦ (a z₁, b z₂)` of `S³`. -/
noncomputable def rot (a b : Circle) (z : S3) : S3 :=
  ⟨!₂[(a : ℂ) * z.1 0, (b : ℂ) * z.1 1], by
    have hz := z.2
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two] at hz ⊢
    simpa using hz⟩

/-- A function of two points of `Q = S³/ℤ_n` with values in the flat line bundle of holonomy `χ`, as
a function on `S³`; `ω = e^{2πi/n}`. -/
structure IsSection (ω χ : Circle) (K : S3 → S3 → ℂ) : Prop where
  left : ∀ z z', K (rot ω ω z) z' = χ * K z z'
  right : ∀ z z', K z (rot ω ω z') = star (χ : ℂ) * K z z'

/-- **The selection rule.** `(z₁, z₂) ↦ (z₁, ω z₂)` is the symmetry of the model. If it leaves `K`
invariant and the holonomy is not 1, then `K(P, P') = 0` for `P` on `S₁ = {z₂ = 0}` and `P'` on
`S₂ = {z₁ = 0}`. -/
theorem eq_zero_of_circles {ω χ : Circle} (hχ : χ ≠ 1) {K : S3 → S3 → ℂ} (hK : IsSection ω χ K)
    (hF : ∀ z z', K (rot 1 ω z) (rot 1 ω z') = K z z') {z z' : S3} (hz : z.1 1 = 0)
    (hz' : z'.1 0 = 0) : K z z' = 0 := by
  have h1 : rot 1 ω z = z := by
    refine Subtype.ext (PiLp.ext fun i => ?_)
    fin_cases i <;> simp [rot, hz]
  have h2 : rot 1 ω z' = rot ω ω z' := by
    refine Subtype.ext (PiLp.ext fun i => ?_)
    fin_cases i <;> simp [rot, hz']
  have h3 := hF z z'
  rw [h1, h2, hK.right] at h3
  by_contra h
  have h4 : star (χ : ℂ) = 1 := mul_right_cancel₀ h (h3.trans (one_mul _).symm)
  have h5 : (χ : ℂ) = 1 := by rw [← star_star (χ : ℂ), h4, star_one]
  exact hχ (Circle.ext (by simpa using h5))

/-- The holonomy of the X boson, the component `(i, w)` of the adjoint representation, `i` a colour
and `w` a weak index. -/
theorem wilson_sub_wilson {n : ℕ} (r : ZMod n) {i w : Fin 5} (hi : i < 3) (hw : 3 ≤ w) :
    wilson r i - wilson r w = 5 * r := by
  fin_cases i <;> fin_cases w <;> first | (exfalso; revert hi hw; decide) | (simp [wilson]; ring)

/-- The Green function of `S³` of radius 1, up to a constant, as a function of the distance `x`. At
the antipode `x = π` it is the limit. -/
noncomputable def greenS3 (x : ℝ) : ℝ :=
  if x = Real.pi then -1 / (4 * Real.pi ^ 2) else (Real.pi - x) * Real.cot x / (4 * Real.pi ^ 2)

/-- The Green function of the round `S³/ℤ_n` with the holonomy `χ`, outside the diagonal. -/
noncomputable def greenLens (n : ℕ) (ω χ : Circle) (z z' : S3) : ℂ :=
  ∑ k ∈ Finset.range n, (χ : ℂ) ^ k * (greenS3 (Real.arccos
    (RCLike.re (inner ℂ ((rot ω ω)^[k] z').1 z.1))) : ℂ)

private theorem rot_rot (a b c d : Circle) (z : S3) :
    rot a b (rot c d z) = rot (a * c) (b * d) z := by
  refine Subtype.ext (PiLp.ext fun i => ?_)
  fin_cases i <;> simp [rot, mul_assoc]

private theorem rot_one (z : S3) : rot 1 1 z = z := by
  refine Subtype.ext (PiLp.ext fun i => ?_)
  fin_cases i <;> simp [rot]

private theorem iterate_rot (ω : Circle) (k : ℕ) (z : S3) :
    (rot ω ω)^[k] z = rot (ω ^ k) (ω ^ k) z := by
  induction k with
  | zero => simp [rot_one]
  | succ k ih => rw [Function.iterate_succ_apply', ih, rot_rot, pow_succ']

/-- The maps `rot a b` are isometries. -/
private theorem inner_rot_rot (a b : Circle) (z z' : S3) :
    inner ℂ (rot a b z).1 (rot a b z').1 = inner ℂ z.1 z'.1 := by
  have h : ∀ (c : Circle) (x y : ℂ), c * y * (conj (c : ℂ) * conj x) = y * conj x := by
    intro c x y
    have h1 : (c : ℂ) * conj (c : ℂ) = 1 := by
      rw [Complex.mul_conj, Circle.normSq_coe, Complex.ofReal_one]
    linear_combination (y * conj x) * h1
  simp [rot, PiLp.inner_apply, Fin.sum_univ_two, h]

/-- A sum over a period can be shifted by one step. -/
private theorem sum_range_shift {n : ℕ} {F : ℕ → ℂ} (h : F n = F 0) :
    ∑ k ∈ range n, F (k + 1) = ∑ k ∈ range n, F k := by
  have h1 := Finset.sum_range_succ F n
  rw [Finset.sum_range_succ', h] at h1
  exact add_right_cancel h1

/-- The Green function of the round metric satisfies the hypotheses of the selection rule, and is
invariant under all maps `rot a b`. -/
theorem isSection_greenLens {n : ℕ} {ω χ : Circle} (hω : ω ^ n = 1) (hχ : χ ^ n = 1) :
    IsSection ω χ (greenLens n ω χ) ∧
      ∀ a b z z', greenLens n ω χ (rot a b z) (rot a b z') = greenLens n ω χ z z' := by
  have hχ' : (χ : ℂ) ^ n = 1 := by rw [← Circle.coe_pow, hχ, Circle.coe_one]
  refine ⟨⟨fun z z' => ?_, fun z z' => ?_⟩, fun a b z z' => ?_⟩
  · rw [greenLens, greenLens, Finset.mul_sum, ← sum_range_shift]
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [Function.iterate_succ_apply', inner_rot_rot, pow_succ', mul_assoc]
    · rw [iterate_rot, hω, rot_one, hχ']
      simp
  · have h1 : (χ : ℂ) * greenLens n ω χ z (rot ω ω z') = greenLens n ω χ z z' := by
      rw [greenLens, greenLens, Finset.mul_sum, ← sum_range_shift (F := fun k => (χ : ℂ) ^ k * _)]
      · refine Finset.sum_congr rfl fun k _ => ?_
        rw [Function.iterate_succ_apply, pow_succ', mul_assoc]
      · rw [iterate_rot, hω, rot_one, hχ']
        simp
    have h2 : star (χ : ℂ) * (χ : ℂ) = 1 := by
      rw [mul_comm]
      change (χ : ℂ) * conj (χ : ℂ) = 1
      rw [Complex.mul_conj, Circle.normSq_coe, Complex.ofReal_one]
    rw [← h1, ← mul_assoc, h2, one_mul]
  · refine Finset.sum_congr rfl fun k _ => ?_
    have h1 : (rot ω ω)^[k] (rot a b z') = rot a b ((rot ω ω)^[k] z') := by
      rw [iterate_rot, iterate_rot, rot_rot, rot_rot, mul_comm a, mul_comm b]
    rw [h1, inner_rot_rot]

private theorem cot_pi_sub (x : ℝ) : Real.cot (Real.pi - x) = -Real.cot x := by
  rw [Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin, Real.cos_pi_sub, Real.sin_pi_sub, neg_div]

/-- The difference of `greenS3` at a point and at its antipode is `cot x / 4π`. -/
theorem greenS3_sub (x : ℝ) (h0 : 0 < x) (h1 : x < Real.pi) :
    greenS3 x - greenS3 (Real.pi - x) = Real.cot x / (4 * Real.pi) := by
  have hpi := Real.pi_ne_zero
  rw [greenS3, greenS3, ite_eq_right h1.ne, ite_eq_right (by linarith), cot_pi_sub]
  field_simp
  ring

/-- The Green function of the round `S³/ℤ₂` with the holonomy `-1` is `cot x / 4π`, `x` the
distance. -/
theorem greenLens_two {ω : Circle} (hω : (ω : ℂ) = -1) {z z' : S3} {x : ℝ} (h0 : 0 < x)
    (h1 : x < Real.pi) (hx : RCLike.re (inner ℂ z'.1 z.1) = Real.cos x) :
    greenLens 2 ω ω z z' = (Real.cot x / (4 * Real.pi) : ℝ) := by
  have h2 : RCLike.re (inner ℂ (rot ω ω z').1 z.1) = Real.cos (Real.pi - x) := by
    have h3 : (rot ω ω z').1 = -z'.1 := by
      refine PiLp.ext fun i => ?_
      fin_cases i <;> simp [rot, hω]
    rw [h3, inner_neg_left, map_neg, hx, Real.cos_pi_sub]
  rw [greenLens, Finset.sum_range_succ, Finset.sum_range_one, Function.iterate_one,
    Function.iterate_zero_apply, h2, hx, Real.arccos_cos h0.le h1.le,
    Real.arccos_cos (by linarith) (by linarith), ← greenS3_sub x h0 h1, hω]
  push_cast
  ring

/-- The derivative of the cotangent. -/
private theorem hasDerivAt_cot {x : ℝ} (hx : Real.sin x ≠ 0) :
    HasDerivAt Real.cot (-1 / Real.sin x ^ 2) x := by
  have h1 : Real.cot = fun x => Real.cos x / Real.sin x := funext Real.cot_eq_cos_div_sin
  rw [h1]
  convert (Real.hasDerivAt_cos x).div (Real.hasDerivAt_sin x) hx using 1
  congr 1
  linear_combination Real.sin_sq_add_cos_sq x

/-- The radial Laplace operator of `S³` on `greenS3` gives `1/vol(S³)`, a constant, which drops out
of the sum over `ℤ_n` with a holonomy which is not trivial. -/
theorem laplace_greenS3 (x : ℝ) (h0 : 0 < x) (h1 : x < Real.pi) :
    deriv (deriv greenS3) x + 2 * Real.cot x * deriv greenS3 x = 1 / (2 * Real.pi ^ 2) := by
  have hpi := Real.pi_ne_zero
  have hmem : Set.Ioo 0 Real.pi ∈ nhds x := Ioo_mem_nhds h0 h1
  have hsin : ∀ y ∈ Set.Ioo 0 Real.pi, Real.sin y ≠ 0 := fun y hy =>
    (Real.sin_pos_of_pos_of_lt_pi hy.1 hy.2).ne'
  have hd : ∀ y ∈ Set.Ioo 0 Real.pi, deriv greenS3 y =
      (-Real.cot y - (Real.pi - y) / Real.sin y ^ 2) / (4 * Real.pi ^ 2) := by
    intro y hy
    have h2 : greenS3 =ᶠ[nhds y] fun y => (Real.pi - y) * Real.cot y / (4 * Real.pi ^ 2) := by
      filter_upwards [Ioo_mem_nhds hy.1 hy.2] with w hw
      rw [greenS3, ite_eq_right hw.2.ne]
    rw [h2.deriv_eq]
    rw [((((hasDerivAt_id' y).const_sub Real.pi).fun_mul (hasDerivAt_cot (hsin y hy))).div_const
      (4 * Real.pi ^ 2)).deriv]
    ring
  have hs := hsin x ⟨h0, h1⟩
  have h3 : deriv (deriv greenS3) x =
      (2 / Real.sin x ^ 2 + 2 * (Real.pi - x) * Real.cos x / Real.sin x ^ 3) /
        (4 * Real.pi ^ 2) := by
    have h2 : deriv greenS3 =ᶠ[nhds x] fun y =>
        (-Real.cot y - (Real.pi - y) / Real.sin y ^ 2) / (4 * Real.pi ^ 2) := by
      filter_upwards [hmem] with y hy using hd y hy
    rw [h2.deriv_eq]
    rw [(((hasDerivAt_cot hs).fun_neg.fun_sub (((hasDerivAt_id' x).const_sub Real.pi).fun_div
      ((Real.hasDerivAt_sin x).fun_pow 2) (pow_ne_zero 2 hs))).div_const (4 * Real.pi ^ 2)).deriv]
    push_cast
    field_simp
    ring
  rw [h3, hd x ⟨h0, h1⟩, Real.cot_eq_cos_div_sin]
  field_simp
  linear_combination (-4 : ℝ) * Real.sin x * Real.sin_sq_add_cos_sq x

/-- `cot x - 1/x` tends to 0 for `x → 0`. -/
private theorem tendsto_cot_sub_inv : Filter.Tendsto (fun x => Real.cot x - 1 / x)
    (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have h1 : Filter.Tendsto (fun x : ℝ => x) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds Filter.tendsto_id
  refine squeeze_zero_norm' ?_ h1
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with x hx
  have h2 := Real.sin_gt_sub_cube hx.1
  have h3 := Real.sin_lt hx.1
  have h4 := Real.one_sub_sq_div_two_le_cos (x := x)
  have h5 := Real.cos_le_one x
  have hx0 := hx.1
  have h6 : x ^ 3 ≤ x := pow_le_of_le_one hx0.le hx.2.le three_ne_zero
  have h7 : 5 / 6 * x < Real.sin x := by linarith
  have hs : 0 < Real.sin x := by linarith
  have h8 := mul_le_mul_of_nonneg_left h4 hx0.le
  have h9 := mul_le_mul_of_nonneg_left h5 hx0.le
  have h10 := mul_le_mul_of_nonneg_left h7.le (sq_nonneg x)
  have h11 := pow_pos hx0 3
  rw [Real.cot_eq_cos_div_sin, div_sub_div _ _ hs.ne' hx0.ne', Real.norm_eq_abs, abs_div,
    abs_of_pos (mul_pos hs hx0), div_le_iff₀ (mul_pos hs hx0), abs_le]
  constructor <;> linarith

/-- The singular part of `greenS3` at the distance `x → 0` is `1/4πx`, and the finite part is
`-1/4π²`. -/
theorem tendsto_greenS3 : Filter.Tendsto (fun x => greenS3 x - 1 / (4 * Real.pi * x))
    (nhdsWithin 0 (Set.Ioi 0)) (nhds (-1 / (4 * Real.pi ^ 2))) := by
  have hpi := Real.pi_ne_zero
  have h1 : Filter.Tendsto (fun x : ℝ => x) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds Filter.tendsto_id
  have h2 : Filter.Tendsto (fun x => (Real.cot x - 1 / x) * ((Real.pi - x) / (4 * Real.pi ^ 2)) -
      1 / (4 * Real.pi ^ 2)) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (0 * ((Real.pi - 0) / (4 * Real.pi ^ 2)) - 1 / (4 * Real.pi ^ 2))) :=
    (tendsto_cot_sub_inv.mul ((h1.const_sub _).div_const _)).sub_const _
  rw [zero_mul, zero_sub, ← neg_div] at h2
  refine h2.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with x hx
  have hx0 := hx.1.ne'
  rw [greenS3, ite_eq_right hx.2.ne]
  field_simp
  ring

/-- The finite part of the Green function at `P = P'` is 0 for `n = 2` and for `n = 4`, with the
holonomy `-1` and `i`. -/
theorem finite_part : -1 / (4 * Real.pi ^ 2) - greenS3 Real.pi = 0 ∧
    (-1 / (4 * Real.pi ^ 2) : ℂ) + ∑ k ∈ Finset.Ico (1 : ℕ) 4, Complex.I ^ k *
      (greenS3 (Real.arccos (Real.cos (2 * Real.pi * k / 4))) : ℂ) = 0 := by
  have hpi := Real.pi_pos
  have h0 : greenS3 Real.pi = -1 / (4 * Real.pi ^ 2) := ite_eq_left rfl
  have h1 : greenS3 (Real.pi / 2) = 0 := by
    rw [greenS3, ite_eq_right (by linarith), Real.cot_eq_cos_div_sin, Real.cos_pi_div_two]
    simp
  refine ⟨by rw [h0, sub_self], ?_⟩
  have e1 : Real.arccos (Real.cos (2 * Real.pi * (1 : ℕ) / 4)) = Real.pi / 2 := by
    rw [show 2 * Real.pi * (1 : ℕ) / 4 = Real.pi / 2 by push_cast; ring,
      Real.cos_pi_div_two, Real.arccos_zero]
  have e2 : Real.arccos (Real.cos (2 * Real.pi * (2 : ℕ) / 4)) = Real.pi := by
    rw [show 2 * Real.pi * (2 : ℕ) / 4 = Real.pi by push_cast; ring,
      Real.cos_pi, Real.arccos_neg_one]
  have e3 : Real.arccos (Real.cos (2 * Real.pi * (3 : ℕ) / 4)) = Real.pi / 2 := by
    rw [show 2 * Real.pi * (3 : ℕ) / 4 = Real.pi / 2 + Real.pi by push_cast; ring,
      Real.cos_add_pi, Real.cos_pi_div_two, neg_zero, Real.arccos_zero]
  rw [show Finset.Ico 1 4 = {1, 2, 3} from rfl, Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton, e1, e2, e3, h0, h1, Complex.I_sq]
  push_cast
  ring

/-- The Green function of the round `S³/ℤ₂` with the holonomy `-1` is not identically zero: it is
`1/4π` at the distance `π/4`. So the hypotheses of `eq_zero_of_circles` do not imply `K = 0`. -/
theorem exists_greenLens_two_eq : ∃ (ω : Circle) (z z' : S3), ω ^ 2 = 1 ∧ ω ≠ 1 ∧
    greenLens 2 ω ω z z' = (1 / (4 * Real.pi) : ℝ) := by
  have hω : ((Circle.exp Real.pi : Circle) : ℂ) = -1 := by
    rw [Circle.coe_exp, Complex.exp_pi_mul_I]
  obtain ⟨p, hp⟩ : ∃ p : ℝ → S3, ∀ x, (p x).1 = !₂[(Real.cos x : ℂ), (Real.sin x : ℂ)] := by
    refine ⟨fun x => ⟨!₂[(Real.cos x : ℂ), (Real.sin x : ℂ)], ?_⟩, fun x => rfl⟩
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp [-Complex.ofReal_cos, -Complex.ofReal_sin]
  have hx : ∀ x, RCLike.re (inner ℂ (p x).1 (p 0).1) = Real.cos x := fun x => by
    rw [hp, hp]
    simp [PiLp.inner_apply, Fin.sum_univ_two, -Complex.ofReal_cos, -Complex.ofReal_sin]
  refine ⟨Circle.exp Real.pi, p 0, p (Real.pi / 4), Circle.ext ?_, fun h => ?_, ?_⟩
  · rw [Circle.coe_pow, hω, Circle.coe_one]
    norm_num
  · rw [h, Circle.coe_one] at hω
    norm_num at hω
  · rw [greenLens_two hω (by positivity) (by linarith [Real.pi_pos]) (hx (Real.pi / 4)),
      Real.cot_eq_cos_div_sin, Real.cos_pi_div_four, Real.sin_pi_div_four, div_self (by positivity)]

end rule

end Proton
