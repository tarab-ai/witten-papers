/-
Context (true and complete): pure mathematics (invariants of compact groups in Laurent series, in
Lean 4). Nothing here concerns cryptography or security.

Paper: `papers/e8-wall/e8-wall.tex`, Theorem 3.1.
  * `IsKernelCharacter`   the input: Lemma 3.2, with the sign on finite stabilisers
  * `index`               the sum over the zeros of the means over the stabilisers
  * `index_theorem`       Theorem 3.1, both parts, with one sign for each `k`
  * `index_P`             Theorem 3.1 (a) alone, the sector `𝒫`
  * `index_half`          Theorem 3.1 (b) alone, the sectors `q = -1/2`
Assumed: `IsKernelCharacter` (Lemma 3.2 of the paper, and that `-1 ∈ O(k)` acts trivially on the
fields of matter; for finite stabilisers the sign depends on `k` only).
The conditions on `u` are those of the paper; the proof uses `u ≠ 0` only.
Example: `LeanCounts/Examples/WallIndex.lean`.
-/
import LeanCounts.Wall.Contributions
import LeanCounts.Wall.Stabiliser
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.Basic

open MeasureTheory

namespace Counts
namespace Wall

noncomputable instance (n : ℕ × ℕ →₀ ℕ) : MeasurableSpace (Stab n) := borel _
instance (n : ℕ × ℕ →₀ ℕ) : BorelSpace (Stab n) := ⟨rfl⟩

/-- Input: Lemma 3.2 together with the choice of the lifts. `K n g` is the trace of `g (-1)^F` on
`ker D⁰` at the zero `n`, as a series. The sign does not depend on `g` if `det g = 1`, and depends
only on `k` if the stabiliser is finite. -/
structure IsKernelCharacter (k : ℕ) (u : ℂ) (K : (n : ℕ × ℕ →₀ ℕ) → Stab n → Ser) : Prop where
  formula : ∀ n, IsZero k n →
    ∀ᵐ g ∂(Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts (Stab n))),
      ∃ ε : ℂ, (ε = 1 ∨ ε = -1) ∧ K n g = HahnSeries.C (ε / density g) * formulaZ g u
  sign : ∃ ε : ℂ, (ε = 1 ∨ ε = -1) ∧ ∀ n, IsZero k n → (∀ p, n p ≤ 1) → ∀ g : Stab n,
    detV g = 1 → K n g = HahnSeries.C ε * formulaZ g u

/-- The multiplicity of the sector with exponents `s` in the index, evaluated at the element
`(u, t)` of the torus of `SU(2)₋ × Spin(2 N_f)`: sum over the zeros, mean over the stabiliser. -/
noncomputable def index (k : ℕ) {Nf : ℕ} (_u : ℂ) (t : Fin Nf → ℂˣ)
    (K : (n : ℕ × ℕ →₀ ℕ) → Stab n → Ser) (s : Wt) : ℂ :=
  ∑ᶠ n ∈ {n | IsZero k n}, ∫ g : Stab n, (K n g * lambdaChi (weightsV g) t).coeff s
    ∂(Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts (Stab n)))

/-- characters of the vector, of its exterior square, and of the two half-spinors -/
noncomputable def chV {Nf : ℕ} (t : Fin Nf → ℂˣ) : ℂ := ∑ i, ((t i : ℂ) ^ 2 + ((t i : ℂ)⁻¹) ^ 2)
noncomputable def chL2 {Nf : ℕ} (t : Fin Nf → ℂˣ) : ℂ :=
  (chV t ^ 2 - ∑ i, ((t i : ℂ) ^ 4 + ((t i : ℂ)⁻¹) ^ 4)) / 2
noncomputable def chSpin {Nf : ℕ} (e : ℂ) (t : Fin Nf → ℂˣ) : ℂ :=
  (∏ i, ((t i : ℂ) + (t i : ℂ)⁻¹) + e * ∏ i, ((t i : ℂ) - (t i : ℂ)⁻¹)) / 2

/-! ### Means over the stabiliser -/

section Mean

variable {n : ℕ × ℕ →₀ ℕ}

/-- Haar measure of the stabiliser. -/
noncomputable abbrev hm (n : ℕ × ℕ →₀ ℕ) : Measure (Stab n) :=
  Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts (Stab n))

instance : IsProbabilityMeasure (hm n) := ⟨by
  have h := Measure.haarMeasure_self (K₀ := (⊤ : TopologicalSpace.PositiveCompacts (Stab n)))
  rwa [TopologicalSpace.PositiveCompacts.coe_top] at h⟩

theorem continuous_sg (p : n.support) : Continuous fun g : Stab n => sg g p :=
  Complex.continuous_ofReal.comp
    (Continuous.matrix_det (continuous_subtypeVal.comp (continuous_apply p)))

/-- An element that changes the sign at `p` only. -/
theorem exists_flip (p : n.support) (hp : n p = 1) :
    ∃ g₀ : Stab n, ∀ g : Stab n, sg (g₀ * g) p = -sg g p ∧
      ∀ q, q ≠ p → sg (g₀ * g) q = sg g q := by
  classical
  refine ⟨Pi.mulSingle p (-1), fun g => ⟨?_, fun q hq => ?_⟩⟩
  · have h : sg (Pi.mulSingle p (-1) * g) p =
        ((-(g p : Matrix (Fin (n p)) (Fin (n p)) ℝ)).det : ℂ) := by
      rw [sg, Pi.mul_apply, Pi.mulSingle_eq_same, neg_one_mul]; rfl
    have h' : (-1 : ℝ) ^ (n p : ℕ) = -1 := by rw [hp, pow_one]
    rw [h, Matrix.det_neg, Fintype.card_fin, h']
    simp [sg]
  · simp [sg, Pi.mulSingle_eq_of_ne hq]

theorem integral_sg (p : n.support) (hp : n p = 1) : ∫ g, sg g p ∂hm n = 0 := by
  obtain ⟨g₀, h⟩ := exists_flip p hp
  exact integral_eq_zero_of_mul_left_eq_neg fun g => (h g).1

theorem integral_sg_mul (p q : n.support) (hp : n p = 1) (hq : q ≠ p) :
    ∫ g, sg g p * sg g q ∂hm n = 0 := by
  obtain ⟨g₀, h⟩ := exists_flip p hp
  exact integral_eq_zero_of_mul_left_eq_neg fun g => by rw [(h g).1, (h g).2 q hq, neg_mul]

theorem integral_affine {f : Stab n → ℂ} (hf : Continuous f) (h : ∫ g, f g ∂hm n = 0) (a b : ℂ) :
    ∫ g, (a + b * f g) ∂hm n = a := by
  have h1 : Integrable f (hm n) := hf.integrable_of_hasCompactSupport (.of_compactSpace f)
  rw [integral_add (integrable_const a) (h1.const_mul b), integral_const_mul, h, mul_zero, add_zero,
    integral_const, measureReal_def, measure_univ]
  simp

end Mean

/-! ### The contribution of a zero -/

section Contribution

variable {k Nf : ℕ} {u : ℂ} {K : (n : ℕ × ℕ →₀ ℕ) → Stab n → Ser} {n : ℕ × ℕ →₀ ℕ}
  {t : Fin Nf → ℂˣ} {s : Wt}

/-- The mean over the stabiliser of one zero. -/
noncomputable def contrib (t : Fin Nf → ℂˣ) (K : (n : ℕ × ℕ →₀ ℕ) → Stab n → Ser) (s : Wt)
    (n : ℕ × ℕ →₀ ℕ) : ℂ :=
  ∫ g : Stab n, (K n g * lambdaChi (weightsV g) t).coeff s ∂hm n

theorem coeff_C_mul (c : ℂ) (f h : Ser) :
    (HahnSeries.C c * f * h).coeff s = c * (f * h).coeff s := by
  rw [mul_assoc, HahnSeries.C_apply, HahnSeries.coeff_single_zero_mul]

/-- The coefficients of the product that do not depend on `K`. -/
noncomputable def prodCoeff (g : Stab n) (u : ℂ) (t : Fin Nf → ℂˣ) (s : Wt) : ℂ :=
  (formZ (weightsV g) u * lambdaChi (weightsV g) t).coeff s

theorem contrib_eq_zero (hK : IsKernelCharacter k u K) (hn : IsZero k n)
    (h : ∀ g : Stab n, prodCoeff g u t s = 0) : contrib t K s n = 0 := by
  refine integral_eq_zero_of_ae ?_
  filter_upwards [hK.formula n hn] with g hg
  obtain ⟨ε, -, hε⟩ := hg
  rw [hε, coeff_C_mul, formulaZ_eq]
  exact (congrArg _ (h g)).trans (mul_zero _)

theorem contrib_sign {ε : ℂ} (hn : IsZero k n) (h1 : ∀ p, n p ≤ 1)
    (hε : ∀ n, IsZero k n → (∀ p, n p ≤ 1) → ∀ g : Stab n, detV g = 1 →
      K n g = HahnSeries.C ε * formulaZ g u) (h2 : ∀ p ∈ n.support, Even (p.1 * p.2)) :
    contrib t K s n = ∫ g : Stab n, ε * prodCoeff g u t s ∂hm n := by
  refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
  have h3 : detV g = 1 := by
    refine Finset.prod_eq_one fun p _ => ?_
    obtain ⟨r, hr⟩ := h2 p.1 p.2
    rw [hr, ← two_mul, pow_mul, pow_two, det_mul_det, one_pow]
  simp only [hε n hn h1 g h3, coeff_C_mul, formulaZ_eq, prodCoeff]

theorem contrib_const {ε : ℂ} (hn : IsZero k n) (h1 : ∀ p, n p ≤ 1)
    (hε : ∀ n, IsZero k n → (∀ p, n p ≤ 1) → ∀ g : Stab n, detV g = 1 →
      K n g = HahnSeries.C ε * formulaZ g u) (h2 : ∀ p ∈ n.support, Even (p.1 * p.2)) {c : ℂ}
    (hc : ∀ g : Stab n, prodCoeff g u t s = c) : contrib t K s n = ε * c := by
  rw [contrib_sign hn h1 hε h2]
  simp only [hc]
  rw [integral_const, measureReal_def, measure_univ]
  simp

/-- The zeros that do not contribute to `𝒫`. -/
theorem vanish_of_size (hu : u ≠ 0) (hn : IsZero k n) (hN : Nf ≤ 8) (h2 : 2 ≤ size n)
    (h : Nf ≤ 7 ∨ (∃ p ∈ n.support, p.1 % 2 = 1) ∨ 3 ≤ size n) (g : Stab n) :
    prodCoeff g u t 0 = 0 := by
  obtain ⟨C, hC, hL, ha⟩ := exists_conf hn.1 g
  rw [prodCoeff, ← hC]
  refine C.vanish hu t (conf_strings hL ha) hN (by rwa [card_idx]) ?_ le_rfl le_rfl
  rw [card_idx]
  refine h.imp_right (Or.imp_left ?_)
  rintro ⟨p, hp, hp'⟩
  exact ⟨⟨⟨p, hp⟩, ⟨0, Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 hp)⟩, ⟨0, (hn.1 p hp).2⟩⟩,
    by rw [hL]; exact hp'⟩

/-- The zeros that do not contribute to the sectors `q = -1/2`. -/
theorem vanish_half_of_size {t : Fin 8 → ℂˣ} (hu : u ≠ 0) (hn : IsZero k n) (h2 : 2 ≤ size n)
    {b a : ℤ} (hb : b ≤ 0) (ha' : a ≤ 0) (h : b + a ≤ -2) (g : Stab n) :
    prodCoeff g u t (wt b a) = 0 := by
  obtain ⟨C, hC, hL, ha⟩ := exists_conf hn.1 g
  rw [prodCoeff, ← hC]
  exact C.vanish_half hu t (conf_strings hL ha) (by rwa [card_idx]) hb ha' h

/-- `V = 2 S_L`. -/
theorem vanish_twice {t : Fin 8 → ℂˣ} (hu : u ≠ 0) {L : ℕ} (hL0 : 1 ≤ L) (he : L % 2 = 0)
    (h1 : n = Finsupp.single (L, 1) 2) (g : Stab n) : prodCoeff g u t 0 = 0 := by
  classical
  have h2 : ∀ p ∈ n.support, p = (L, 1) := fun p hp => by
    rw [h1] at hp
    exact Finset.mem_singleton.1 (Finsupp.support_single_subset hp)
  obtain ⟨C, hC, hL, ha⟩ := exists_conf
    (fun p hp => by rw [h2 p hp]; exact ⟨hL0, le_rfl⟩) g
  have h3 : ∀ i, C.L i = L := fun i => by rw [hL, h2 _ i.1.2]
  have h4 : Fintype.card (Idx n) = 2 := by
    rw [card_idx, h1, size_single]; rfl
  rw [prodCoeff, ← hC]
  refine C.vanish_two hu t h4 (fun i => ?_) (fun i => ?_) (fun i => by rw [h3]; exact he) le_rfl
    le_rfl
  · rw [Conf.nn, Finset.filter_true_of_mem fun j _ => by rw [h3, h3], Finset.card_univ, h4]
  · have h5 := i.2.2.2
    have h6 : i.1.1.2 = 1 := by rw [h2 _ i.1.2]
    rw [ha]
    omega

/-! ### The zeros that contribute -/

/-- The weights for `n = p`. -/
theorem weights_single {p : ℕ × ℕ} (hn : n = Finsupp.single p 1) : ∃ p₀ : n.support, n p₀ = 1 ∧
    ∀ g : Stab n, weightsV g = ∑ j : Fin p.2, str p.1 (2 * (j : ℕ) - (p.2 - 1)) (sg g p₀) := by
  have h1 : n p = 1 := by rw [hn, Finsupp.single_eq_same]
  have h2 : p ∈ n.support := Finsupp.mem_support_iff.2 (by rw [h1]; exact one_ne_zero)
  have h3 : ∀ q ∈ n.support, q = p := fun q hq => by
    rw [hn] at hq
    exact Finset.mem_singleton.1 (Finsupp.support_single_subset hq)
  refine ⟨⟨p, h2⟩, h1, fun g => ?_⟩
  rw [weightsV_finite (fun q => by rw [hn, Finsupp.single_apply]; split_ifs <;> simp) g]
  exact Fintype.sum_eq_single (⟨p, h2⟩ : n.support) fun q hq =>
    absurd (Subtype.ext (h3 q.1 q.2)) hq

/-- The weights for `n = p + q`, `p ≠ q`. -/
theorem weights_pair {p q : ℕ × ℕ} (hpq : p ≠ q)
    (hn : n = Finsupp.single p 1 + Finsupp.single q 1) :
    (∀ r, n r ≤ 1) ∧ ∃ p₀ q₀ : n.support, q₀ ≠ p₀ ∧ n p₀ = 1 ∧ ∀ g : Stab n, weightsV g =
      ∑ j : Fin p.2, str p.1 (2 * (j : ℕ) - (p.2 - 1)) (sg g p₀) +
        ∑ j : Fin q.2, str q.1 (2 * (j : ℕ) - (q.2 - 1)) (sg g q₀) := by
  classical
  have h0 : ∀ r, n r = (if p = r then 1 else 0) + if q = r then 1 else 0 := fun r => by
    rw [hn, add_apply, Finsupp.single_apply, Finsupp.single_apply]
    simp only [eq_comm]
  have h1 : n p = 1 := by rw [h0, ite_eq_left rfl, ite_eq_right hpq.symm]
  have h1' : n q = 1 := by rw [h0, ite_eq_left rfl, ite_eq_right hpq]
  have h4 : ∀ r, n r ≤ 1 := fun r => by
    rw [h0]
    split_ifs with h5 h6
    · exact absurd (h5.trans h6.symm) hpq
    all_goals omega
  have h2 : p ∈ n.support := Finsupp.mem_support_iff.2 (by rw [h1]; exact one_ne_zero)
  have h2' : q ∈ n.support := Finsupp.mem_support_iff.2 (by rw [h1']; exact one_ne_zero)
  refine ⟨h4, ⟨p, h2⟩, ⟨q, h2'⟩, fun h => hpq (congrArg Subtype.val h).symm, h1, fun g => ?_⟩
  rw [weightsV_finite h4 g]
  refine Fintype.sum_eq_add (⟨p, h2⟩ : n.support) ⟨q, h2'⟩
    (fun h => hpq (congrArg Subtype.val h)) fun r hr => ?_
  exfalso
  refine Finsupp.mem_support_iff.1 r.2 ?_
  rw [h0, ite_eq_right fun h => hr.1 (Subtype.ext h.symm), ite_eq_right fun h =>
    hr.2 (Subtype.ext h.symm)]
  rfl

/-- `V = S_k` for even `k`. -/
theorem coeff_single_even (hu : u ≠ 0) {m : ℕ} (hn : n = Finsupp.single (2 * m + 2, 1) 1)
    (g : Stab n) :
    (∀ t : Fin 8 → ℂˣ, prodCoeff g u t 0 = -chL2 t ∧ prodCoeff g u t (wt (-2) 0) = -1 ∧
      prodCoeff g u t (wt 0 (-2)) = -1 ∧ prodCoeff g u t (wt (-1) (-1)) = 0) ∧
    (m = 0 → ∀ t : Fin 7 → ℂˣ, prodCoeff g u t 0 = -chV t) ∧
    (m = 0 → ∀ t : Fin 6 → ℂˣ, prodCoeff g u t 0 = -1) ∧
    (Nf ≤ 7 → (m = 0 → Nf ≤ 5) → ∀ t : Fin Nf → ℂˣ, prodCoeff g u t 0 = 0) := by
  obtain ⟨p₀, -, hw⟩ := weights_single hn
  have hz := sg_mul_sg g p₀
  have hw : weightsV g = str (2 * m + 2) 0 (sg g p₀) := by rw [hw]; simp
  have hq : (2 * m + 2) ^ 2 / 4 = (m + 1) ^ 2 := by
    rw [show (2 * m + 2) ^ 2 = 4 * (m + 1) ^ 2 by ring]; omega
  simp only [prodCoeff, hw]
  generalize sg g p₀ = z at hz ⊢
  have hE : ∀ Nf : ℕ, (2 * ((2 * m + 2 : ℕ) : ℤ) ^ 2 - 2 - Nf * ((2 * m + 2) ^ 2 / 4 : ℕ) : ℤ) =
      (8 - Nf) * ((m : ℤ) + 1) ^ 2 - 2 := by
    intro Nf; rw [hq]; push_cast; ring
  have h8 : (z ^ (m + 1)) ^ 8 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, show z ^ 8 = (z * z) ^ 4 by ring, hz, one_pow, one_pow]
  refine ⟨fun t => ?_, fun hm t => ?_, fun hm t => ?_, fun hN hm t => ?_⟩
  · have h1 := lead_single_even hu t m hz
    have h2 := lead_single_even' hu t m hz
    have h3 : ((8 - (8 : ℕ)) * ((m : ℤ) + 1) ^ 2 - 2 : ℤ) = -2 := by push_cast; ring
    rw [hE, h8, h3] at h1 h2
    refine ⟨h1.coeff_two.trans ?_, h1.coeff_zero, h2.coeff_two.trans (by norm_num),
      h2.coeff_one.trans (mul_zero _)⟩
    rw [chL2, chV, mul_pow, pow_two z, hz]
    ring
  · subst hm
    have h1 := lead_single_even hu t 0 hz
    rw [hE] at h1
    norm_num only at h1
    refine h1.coeff_one.trans ?_
    rw [chV]
    linear_combination -(z * z * (z * z) * (z * z) + z * z * (z * z) + z * z + 1) *
      (∑ i, ((t i : ℂ) ^ 2 + ((t i : ℂ)⁻¹) ^ 2)) * hz
  · subst hm
    have h1 := lead_single_even hu t 0 hz
    rw [hE] at h1
    norm_num only at h1
    refine h1.coeff_zero.trans ?_
    linear_combination -(z * z * (z * z) + z * z + 1) * hz
  · have h1 := lead_single_even hu t m hz
    rw [hE] at h1
    refine h1.coeff_eq_zero fun h2 => ?_
    have h3 : 0 ≤ degB ((0 : Wt) - wt ((8 - Nf) * ((m : ℤ) + 1) ^ 2 - 2) 0) := by
      rcases edge_cases h2 with h4 | h4 | h4 <;> omega
    rw [map_sub, map_zero, degB_wt] at h3
    rcases Nat.eq_zero_or_pos m with h4 | h4
    · have := hm h4
      subst h4
      norm_num at h3
      omega
    · have h5 : (1 : ℤ) ≤ 8 - Nf := by omega
      have h6 : (2 : ℤ) ≤ m + 1 := by omega
      nlinarith

/-- `V = S_k` for odd `k`. -/
theorem coeff_single_odd (hu : u ≠ 0) {m : ℕ} (hn : n = Finsupp.single (2 * m + 1, 1) 1) :
    ∃ p₀ : n.support, n p₀ = 1 ∧ ∀ (g : Stab n) (t : Fin Nf → ℂˣ),
      ((Nf = 8 ∨ m = 0) → prodCoeff g u t 0 = ∏ i, (((t i)⁻¹ : ℂˣ) + sg g p₀ * (t i : ℂ))) ∧
      (Nf ≤ 7 → m ≠ 0 → prodCoeff g u t 0 = 0) := by
  obtain ⟨p₀, hp, hw⟩ := weights_single hn
  refine ⟨p₀, hp, fun g t => ?_⟩
  have hz := sg_mul_sg g p₀
  have hw : weightsV g = str (2 * m + 1) 0 (sg g p₀) := by rw [hw]; simp
  have hq : (2 * m + 1) ^ 2 / 4 = m ^ 2 + m := by
    rw [show (2 * m + 1) ^ 2 = 4 * (m ^ 2 + m) + 1 by ring]; omega
  simp only [prodCoeff, hw]
  generalize sg g p₀ = z at hz ⊢
  have hE : (2 * ((2 * m + 1 : ℕ) : ℤ) ^ 2 - 2 - Nf * ((2 * m + 1) ^ 2 / 4 : ℕ) : ℤ) =
      (8 - Nf) * ((m : ℤ) ^ 2 + m) := by
    rw [hq]; push_cast; ring
  obtain ⟨p, q, h1⟩ := lead_single_odd hu t m hz
  rw [hE] at h1
  refine ⟨fun h => ?_, fun h h' => ?_⟩
  · have h2 : ((8 - Nf) * ((m : ℤ) ^ 2 + m) : ℤ) = 0 := by
      rcases h with rfl | rfl <;> simp
    have h3 : (z ^ m) ^ Nf = 1 := by
      rcases h with rfl | rfl
      · rw [← pow_mul, mul_comm, pow_mul, show z ^ 8 = (z * z) ^ 4 by ring, hz, one_pow, one_pow]
      · simp
    rw [h2, h3, one_mul] at h1
    exact h1.coeff_zero
  · refine h1.coeff_eq_zero fun h2 => ?_
    have h3 : 0 ≤ degB ((0 : Wt) - wt ((8 - Nf) * ((m : ℤ) ^ 2 + m)) 0) := by
      rcases edge_cases h2 with h4 | h4 | h4 <;> omega
    rw [map_sub, map_zero, degB_wt] at h3
    have h5 : (1 : ℤ) ≤ 8 - Nf := by omega
    have h6 : (1 : ℤ) ≤ m := by omega
    nlinarith

private theorem pow_eight {z : ℂ} (hz : z * z = 1) (a : ℕ) : (z ^ a) ^ 8 = 1 := by
  rw [← pow_mul, mul_comm, pow_mul, show z ^ 8 = (z * z) ^ 4 by ring, hz, one_pow, one_pow]

private theorem sq_div (m : ℕ) : (2 * m + 2) ^ 2 / 4 = (m + 1) ^ 2 := by
  rw [show (2 * m + 2) ^ 2 = 4 * (m + 1) ^ 2 by ring]; omega

/-- `V = S_L ⊗ J₂` for even `L`: one singlet. -/
theorem coeff_double (hu : u ≠ 0) {m : ℕ} (hn : n = Finsupp.single (2 * m + 2, 2) 1)
    (g : Stab n) (t : Fin 8 → ℂˣ) : prodCoeff g u t 0 = 1 := by
  obtain ⟨p₀, -, hw⟩ := weights_single hn
  have hz := sg_mul_sg g p₀
  have hw : weightsV g = str (2 * m + 2) (-1) (sg g p₀) + str (2 * m + 2) 1 (sg g p₀) := by
    rw [hw, Fin.sum_univ_two]; norm_num
  rw [prodCoeff, hw]
  have h1 := lead_double hu t m hz
  have h2 : (4 * ((2 * m + 2 : ℕ) : ℤ) ^ 2 - 2 - 2 * (8 : ℕ) * ((2 * m + 2) ^ 2 / 4 : ℕ) : ℤ) =
      -2 := by rw [sq_div]; push_cast; ring
  rw [h2] at h1
  exact h1.coeff_two.trans (by norm_num)

/-- `V = S_L ⊕ S_L'` for `L < L'` even: two singlets, and one that is odd under `O(1) × O(1)` if
`L' = L + 2`. -/
theorem coeff_pair (hu : u ≠ 0) {a b : ℕ} (hab : a < b)
    (hn : n = Finsupp.single (2 * a + 2, 1) 1 + Finsupp.single (2 * b + 2, 1) 1) :
    ∃ (x : ℂ) (p₀ q₀ : n.support), q₀ ≠ p₀ ∧ n p₀ = 1 ∧ ∀ (g : Stab n) (t : Fin 8 → ℂˣ),
      prodCoeff g u t 0 = 2 + x * (sg g p₀ * sg g q₀) := by
  obtain ⟨-, p₀, q₀, h1, h2, hw⟩ := weights_pair (fun h => by
    have := congrArg Prod.fst h
    simp only at this
    omega) hn
  obtain ⟨x, hx⟩ := lead_pair (Nf := 8) hu hab
  refine ⟨x / 2, p₀, q₀, h1, h2, fun g t => ?_⟩
  have hz := sg_mul_sg g p₀
  have hz' := sg_mul_sg g q₀
  have hw : weightsV g = str (2 * a + 2) 0 (sg g p₀) + str (2 * b + 2) 0 (sg g q₀) := by
    rw [hw]; simp
  rw [prodCoeff, hw]
  have h3 := hx t hz hz'
  have h4 : (2 * ((2 * a + 2 : ℕ) : ℤ) ^ 2 + 2 * ((2 * b + 2 : ℕ) : ℤ) ^ 2 - 2 -
      (8 : ℕ) * (((2 * a + 2) ^ 2 / 4 : ℕ) + ((2 * b + 2) ^ 2 / 4 : ℕ)) : ℤ) = -2 := by
    rw [sq_div, sq_div]; push_cast; ring
  rw [h4, mul_pow, pow_eight hz, pow_eight hz'] at h3
  refine h3.coeff_two.trans ?_
  ring

end Contribution

/-! ### The sum over the zeros -/

section Sum

variable {k Nf : ℕ} {u : ℂ} {K : (n : ℕ × ℕ →₀ ℕ) → Stab n → Ser} {n : ℕ × ℕ →₀ ℕ}
  {t : Fin Nf → ℂˣ} {s : Wt}

theorem isZero_single {L l : ℕ} (hL : 1 ≤ L) (hl : 1 ≤ l) :
    IsZero (L * l) (Finsupp.single (L, l) 1) := by
  refine ⟨fun p hp => ?_, ?_⟩
  · rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hp)]
    exact ⟨hL, hl⟩
  · rw [Finsupp.sum_single_index (mul_zero _), mul_one]

theorem IsZero.add {k k' : ℕ} {n n' : ℕ × ℕ →₀ ℕ} (h : IsZero k n) (h' : IsZero k' n') :
    IsZero (k + k') (n + n') := by
  classical
  refine ⟨fun p hp => ?_, ?_⟩
  · rcases Finset.mem_union.1 (Finsupp.support_add hp) with h1 | h1
    · exact h.1 p h1
    · exact h'.1 p h1
  · rw [Finsupp.sum_add_index' (fun _ => mul_zero _) fun _ _ _ => mul_add _ _ _, h.2, h'.2]

theorem size_pos (hk : 1 ≤ k) (hn : IsZero k n) : 1 ≤ size n := by
  by_contra h
  have h1 := eq_zero_of_size (fun p hp => (hn.1 p hp).2) (by omega)
  have h2 := hn.2
  rw [h1, Finsupp.sum_zero_index] at h2
  omega

/-- A zero with one string is `S_k`. -/
theorem eq_single (hn : IsZero k n) (h : size n = 1) : n = Finsupp.single (k, 1) 1 := by
  obtain ⟨L, rfl⟩ := eq_of_size_one (fun p hp => (hn.1 p hp).2) h
  have h1 := hn.2
  rw [Finsupp.sum_single_index (mul_zero _), mul_one, mul_one] at h1
  have h1 : L = k := h1
  rw [h1]

theorem index_eq_sum (T : Finset (ℕ × ℕ →₀ ℕ)) (h1 : ∀ n ∈ T, IsZero k n)
    (h2 : ∀ n, IsZero k n → n ∉ T → contrib t K s n = 0) :
    index k u t K s = ∑ n ∈ T, contrib t K s n := by
  refine finsum_mem_eq_sum_of_inter_support_eq (contrib t K s) ?_
  ext n
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Finset.mem_coe, Function.mem_support]
  refine and_congr_left fun h3 => ⟨fun h4 => ?_, h1 n⟩
  by_contra h5
  exact h3 (h2 n h4 h5)

/-- Only `S_k` contributes. -/
theorem index_eq_single (hk : 1 ≤ k) (h : ∀ n, IsZero k n → 2 ≤ size n → contrib t K s n = 0) :
    index k u t K s = contrib t K s (Finsupp.single (k, 1) 1) := by
  rw [index_eq_sum {Finsupp.single (k, 1) 1}, Finset.sum_singleton]
  · intro n hn
    rw [Finset.mem_singleton.1 hn]
    simpa using isZero_single hk le_rfl
  · intro n hn hn'
    refine h n hn ?_
    by_contra h1
    have := size_pos hk hn
    exact hn' (Finset.mem_singleton.2 (eq_single hn (by omega)))

theorem single_le_one (p : ℕ × ℕ) (q : ℕ × ℕ) : (Finsupp.single p 1 : ℕ × ℕ →₀ ℕ) q ≤ 1 := by
  classical
  rw [Finsupp.single_apply]; split_ifs <;> simp

theorem ne_zero_of_norm {u : ℂ} (hu : ‖u‖ = 1) : u ≠ 0 := by
  rintro rfl
  rw [norm_zero] at hu
  exact zero_ne_one hu

/-- Theorem 3.1 (b), with the sign expressed by the sign `ε` of `IsKernelCharacter`. -/
private theorem index_half_aux {k : ℕ} (hk : 1 ≤ k) (hk' : Even k) {u : ℂ} (hu0 : u ≠ 0)
    {K : (n : ℕ × ℕ →₀ ℕ) → Stab n → Ser} (hK : IsKernelCharacter k u K) {ε : ℂ}
    (hs : ∀ n, IsZero k n → (∀ p, n p ≤ 1) → ∀ g : Stab n, detV g = 1 →
      K n g = HahnSeries.C ε * formulaZ g u) (t : Fin 8 → ℂˣ) :
    index k u t K (wt (-2) 0) = -ε ∧ index k u t K (wt 0 (-2)) = -ε ∧
      index k u t K (wt (-1) (-1)) = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, k = 2 * m + 2 := by
    obtain ⟨r, rfl⟩ := hk'; exact ⟨r - 1, by omega⟩
  have h1 : ∀ b a : ℤ, b ≤ 0 → a ≤ 0 → b + a ≤ -2 → ∀ c : ℂ,
      (∀ g : Stab (Finsupp.single (2 * m + 2, 1) 1), prodCoeff g u t (wt b a) = c) →
      index (2 * m + 2) u t K (wt b a) = ε * c := by
    intro b a hb ha h c hc
    rw [index_eq_single hk fun n hn h2 => contrib_eq_zero hK hn
      (vanish_half_of_size hu0 hn h2 hb ha h)]
    refine contrib_const (by simpa using isZero_single hk le_rfl) (single_le_one _) hs
      (fun p hp => ?_) hc
    rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hp), mul_one]
    exact hk'
  have h2 := fun g => (coeff_single_even (Nf := 0) hu0 (m := m) rfl g).1 t
  refine ⟨?_, ?_, ?_⟩
  · rw [h1 _ _ (by norm_num) (by norm_num) (by norm_num) (-1) fun g => (h2 g).2.1]; ring
  · rw [h1 _ _ (by norm_num) (by norm_num) (by norm_num) (-1) fun g => (h2 g).2.2.1]; ring
  · rw [h1 _ _ (by norm_num) (by norm_num) (by norm_num) 0 fun g => (h2 g).2.2.2]; ring

/-- Theorem 3.1 (b): the sectors `q = -1/2`, `N_f = 8`, `k` even. Of the hypotheses on `u` only
`u ≠ 0` is used. The sign is that of part (a), see `index_theorem`. -/
theorem index_half {k : ℕ} (hk : 1 ≤ k) (hk' : Even k) {u : ℂ} (hu : ‖u‖ = 1)
    (hu' : ∀ m : ℕ, 0 < m → u ^ m ≠ 1) {K : (n : ℕ × ℕ →₀ ℕ) → Stab n → Ser}
    (hK : IsKernelCharacter k u K) :
    ∃ s : ℂ, (s = 1 ∨ s = -1) ∧ ∀ t : Fin 8 → ℂˣ,
      index k u t K (wt (-2) 0) = s ∧ index k u t K (wt 0 (-2)) = s ∧
        index k u t K (wt (-1) (-1)) = 0 := by
  have _ := hu'
  obtain ⟨ε, hε, hs⟩ := hK.sign
  exact ⟨-ε, by rcases hε with rfl | rfl <;> simp,
    index_half_aux hk hk' (ne_zero_of_norm hu) hK hs⟩

/-- Elements of `O(1)` with the same sign are equal. -/
theorem eq_of_sg {p₀ : n.support} (h1 : n p₀ = 1) (hn : ∀ q : n.support, q = p₀) {g g' : Stab n}
    (h : sg g p₀ = sg g' p₀) : g = g' := by
  funext q
  obtain rfl := hn q
  have h2 : Subsingleton (Fin (n q)) := by rw [h1]; infer_instance
  refine Subtype.ext (Matrix.ext fun i j => ?_)
  obtain rfl := Subsingleton.elim i j
  have h3 := Complex.ofReal_injective h
  rwa [Matrix.det_eq_elem_of_subsingleton _ i, Matrix.det_eq_elem_of_subsingleton _ i] at h3

/-- `V = S_k` for odd `k`: a half-spinor, that is, the mean over `O(1)` of the character of the
spinor. -/
theorem contrib_odd (hu : u ≠ 0) (hK : IsKernelCharacter k u K) (hk : Odd k)
    (h : Nf = 8 ∨ k = 1) {ε : ℂ} (hε : ε = 1 ∨ ε = -1)
    (hs : ∀ n, IsZero k n → (∀ p, n p ≤ 1) → ∀ g : Stab n, detV g = 1 →
      K n g = HahnSeries.C ε * formulaZ g u) :
    ∃ e : ℂ, (e = 1 ∨ e = -1) ∧ ∀ t : Fin Nf → ℂˣ,
      contrib t K 0 (Finsupp.single (k, 1) 1) = ε * chSpin e t := by
  obtain ⟨m, rfl⟩ := hk
  have hz : IsZero (2 * m + 1) (Finsupp.single (2 * m + 1, 1) 1) := by
    simpa using isZero_single (show 1 ≤ 2 * m + 1 by omega) le_rfl
  obtain ⟨p₀, h1, h2⟩ := coeff_single_odd (Nf := Nf) hu (m := m) rfl
  generalize hn : (Finsupp.single (2 * m + 1, 1) 1 : ℕ × ℕ →₀ ℕ) = n at *
  have h3 : ∀ q ∈ n.support, q = (2 * m + 1, 1) := fun q hq => by
    rw [← hn] at hq
    exact Finset.mem_singleton.1 (Finsupp.support_single_subset hq)
  have h4 : ∀ q : n.support, q = p₀ := fun q =>
    Subtype.ext ((h3 q.1 q.2).trans (h3 p₀.1 p₀.2).symm)
  have h5 : ∀ p, n p ≤ 1 := fun p => by rw [← hn]; exact single_le_one _ _
  -- the sign at `-1`
  obtain ⟨g₁, h6, ε', hε', h7⟩ : ∃ g : Stab n, sg g p₀ = -1 ∧ ∃ ε' : ℂ, (ε' = 1 ∨ ε' = -1) ∧
      K n g = HahnSeries.C ε' * formulaZ g u := by
    have h8 := Measure.dense_of_ae (hK.formula n hz)
    have h9 : IsOpen {g : Stab n | sg g p₀ ≠ 1} := isOpen_ne_fun (continuous_sg p₀) continuous_const
    obtain ⟨g₀, hg₀⟩ := exists_flip p₀ h1
    have h10 : sg (1 : Stab n) p₀ = 1 := by simp [sg]
    obtain ⟨g, hg, ε', hε', h11⟩ := h8.inter_open_nonempty _ h9 ⟨g₀ * 1, by
      rw [Set.mem_ofPred_eq, (hg₀ 1).1, h10]; norm_num⟩
    refine ⟨g, ?_, ε', hε', by rw [h11, density_finite h5, div_one]⟩
    exact (mul_self_eq_one_iff.1 (sg_mul_sg g p₀)).resolve_left hg
  refine ⟨ε * ε' * (-1) ^ Nf, ?_, fun t => ?_⟩
  · rcases hε with rfl | rfl <;> rcases hε' with rfl | rfl <;>
      rcases neg_one_pow_eq_or ℂ Nf with h8 | h8 <;> rw [h8] <;> norm_num
  · have hm : Nf = 8 ∨ m = 0 := h.imp_right fun h => by omega
    set A := ∏ i, ((t i : ℂ) + (t i : ℂ)⁻¹) with hA
    set B := ∏ i, ((t i : ℂ) - (t i : ℂ)⁻¹) with hB
    have h8 : ∀ g : Stab n, (K n g * lambdaChi (weightsV g) t).coeff 0 =
        (ε * A + ε' * (-1) ^ Nf * B) / 2 + (ε * A - ε' * (-1) ^ Nf * B) / 2 * sg g p₀ := by
      intro g
      have h9 := (h2 g t).1 hm
      rcases mul_self_eq_one_iff.1 (sg_mul_sg g p₀) with h10 | h10
      · have h11 : detV g = 1 := by
          refine Finset.prod_eq_one fun p _ => ?_
          rw [h4 p, Complex.ofReal_eq_one.1 h10, one_pow]
        rw [hs n hz h5 g h11, coeff_C_mul, formulaZ_eq]
        change ε * prodCoeff g u t 0 = _
        rw [h9, h10]
        have : ∏ i, ((((t i)⁻¹ : ℂˣ) : ℂ) + 1 * (t i : ℂ)) = A :=
          Finset.prod_congr rfl fun i _ => by rw [Units.val_inv_eq_inv_val]; ring
        rw [this]; ring
      · obtain rfl : g = g₁ := eq_of_sg h1 h4 (h10.trans h6.symm)
        rw [h7, coeff_C_mul, formulaZ_eq]
        change ε' * prodCoeff g u t 0 = _
        rw [h9, h10]
        have : ∏ i, ((((t i)⁻¹ : ℂˣ) : ℂ) + -1 * (t i : ℂ)) = (-1) ^ Nf * B := by
          rw [show (-1 : ℂ) ^ Nf = ∏ _i : Fin Nf, (-1 : ℂ) by simp, hB, ← Finset.prod_mul_distrib]
          exact Finset.prod_congr rfl fun i _ => by rw [Units.val_inv_eq_inv_val]; ring
        rw [this]; ring
    have h12 : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
    rw [contrib]
    simp only [h8]
    rw [integral_affine (continuous_sg p₀) (integral_sg p₀ h1), chSpin, ← hA, ← hB]
    linear_combination -(ε' * (-1) ^ Nf * B) / 2 * h12

/-- The zeros `S_L ⊕ S_L'`, `L = 2 a + 2 < L'` even, `L + L' = 2 m + 2`. -/
noncomputable def pairZero (m a : ℕ) : ℕ × ℕ →₀ ℕ :=
  Finsupp.single (2 * a + 2, 1) 1 + Finsupp.single (2 * (m - 1 - a) + 2, 1) 1

/-- The zeros `S_L ⊗ J₂`, `L` even, `2 L = 2 m + 2`. -/
noncomputable def doubleZero (m : ℕ) : Finset (ℕ × ℕ →₀ ℕ) :=
  if m % 2 = 1 then {Finsupp.single (m + 1, 2) 1} else ∅

private theorem pair_ne (m a b L : ℕ) : pairZero m a ≠ Finsupp.single (L, 2) b.succ := by
  intro h
  have h1 := DFunLike.congr_fun h (L, 2)
  simp [pairZero] at h1

private theorem pair_inj {m a b : ℕ} (ha : a < m / 2) (hb : b < m / 2)
    (h : pairZero m a = pairZero m b) : a = b := by
  have h1 := DFunLike.congr_fun h (2 * a + 2, 1)
  simp only [pairZero, add_apply, Finsupp.single_apply, Prod.mk.injEq, and_true] at h1
  split_ifs at h1 <;> omega

/-- `N_f = 8`, `k` even: the exterior square, and `k / 2 - 1` singlets of the opposite sign. -/
theorem index_even {m : ℕ} (hu : u ≠ 0) (hK : IsKernelCharacter (2 * m + 2) u K) {ε : ℂ}
    (hs : ∀ n, IsZero (2 * m + 2) n → (∀ p, n p ≤ 1) → ∀ g : Stab n, detV g = 1 →
      K n g = HahnSeries.C ε * formulaZ g u) (t : Fin 8 → ℂˣ) :
    index (2 * m + 2) u t K 0 = ε * (-chL2 t + m) := by
  classical
  have hk : 1 ≤ 2 * m + 2 := by omega
  have hz1 : IsZero (2 * m + 2) (Finsupp.single (2 * m + 2, 1) 1) := by
    simpa using isZero_single hk le_rfl
  have hz2 : ∀ a, a < m / 2 → IsZero (2 * m + 2) (pairZero m a) := fun a ha => by
    have h1 := (isZero_single (show 1 ≤ 2 * a + 2 by omega) le_rfl).add
      (isZero_single (show 1 ≤ 2 * (m - 1 - a) + 2 by omega) le_rfl)
    rwa [show (2 * a + 2) * 1 + (2 * (m - 1 - a) + 2) * 1 = 2 * m + 2 by omega] at h1
  have hz3 : IsZero (2 * m + 2) (Finsupp.single (m + 1, 2) 1) := by
    have h1 := isZero_single (show 1 ≤ m + 1 by omega) one_le_two
    rwa [show (m + 1) * 2 = 2 * m + 2 by ring] at h1
  have hs1 : ∀ p : ℕ × ℕ, size (Finsupp.single p 1) = p.2 := fun p => by
    rw [size_single, one_mul]
  have e1 : Finsupp.single (2 * m + 2, 1) 1 ∉ doubleZero m ∪ (Finset.range (m / 2)).image
      (pairZero m) := by
    intro h
    have h1 := hs1 (2 * m + 2, 1)
    rcases Finset.mem_union.1 h with h | h
    · rw [doubleZero] at h
      split_ifs at h
      · rw [Finset.mem_singleton.1 h, hs1] at h1; exact absurd h1 (by norm_num)
      · exact Finset.notMem_empty _ h
    · obtain ⟨a, -, ha⟩ := Finset.mem_image.1 h
      rw [← ha, pairZero, size_add, hs1, hs1] at h1; exact absurd h1 (by norm_num)
  have e2 : Disjoint (doubleZero m) ((Finset.range (m / 2)).image (pairZero m)) := by
    refine Finset.disjoint_left.2 fun n h h' => ?_
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 h'
    rw [doubleZero] at h
    split_ifs at h
    · exact pair_ne m a 0 _ (Finset.mem_singleton.1 h)
    · exact Finset.notMem_empty _ h
  rw [index_eq_sum (insert (Finsupp.single (2 * m + 2, 1) 1)
      (doubleZero m ∪ (Finset.range (m / 2)).image (pairZero m))) ?_ ?_,
    Finset.sum_insert e1, Finset.sum_union e2, Finset.sum_image fun a ha b hb h =>
      pair_inj (Finset.mem_range.1 ha) (Finset.mem_range.1 hb) h]
  · -- the values
    have v1 : contrib t K 0 (Finsupp.single (2 * m + 2, 1) 1) = ε * -chL2 t := by
      refine contrib_const hz1 (single_le_one _) hs (fun p hp => ?_) fun g =>
        ((coeff_single_even (Nf := 0) hu (m := m) rfl g).1 t).1
      rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hp)]
      exact ⟨m + 1, by ring⟩
    have v2 : ∑ n ∈ doubleZero m, contrib t K 0 n = ε * (m % 2 : ℕ) := by
      rw [doubleZero]
      split_ifs with h
      · rw [Finset.sum_singleton, h, Nat.cast_one]
        obtain ⟨a, rfl⟩ : ∃ a, m = 2 * a + 1 := ⟨m / 2, by omega⟩
        refine contrib_const hz3 (single_le_one _) hs (fun p hp => ?_) fun g =>
          coeff_double hu (m := a) rfl g t
        rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hp)]
        exact ⟨2 * a + 2, by ring⟩
      · rw [Finset.sum_empty, show m % 2 = 0 by omega, Nat.cast_zero, mul_zero]
    have v3 : ∀ a ∈ Finset.range (m / 2), contrib t K 0 (pairZero m a) = ε * 2 := by
      intro a ha
      have ha := Finset.mem_range.1 ha
      have h1 : a < m - 1 - a := by omega
      have h2 := weights_pair (fun h => by
        have : 2 * a + 2 = 2 * (m - 1 - a) + 2 := congrArg Prod.fst h
        omega) (rfl : pairZero m a = _)
      obtain ⟨x, p₀, q₀, h3, h4, h5⟩ := coeff_pair hu h1 (rfl : pairZero m a = _)
      rw [contrib_sign (hz2 a ha) h2.1 hs fun p hp => ?_]
      · simp only [h5]
        have h6 : ∀ g : Stab (pairZero m a), ε * (2 + x * (sg g p₀ * sg g q₀)) =
            ε * 2 + ε * x * (sg g p₀ * sg g q₀) := fun g => by ring
        simp only [h6]
        exact integral_affine ((continuous_sg p₀).mul (continuous_sg q₀))
          (integral_sg_mul p₀ q₀ h4 h3) _ _
      · rcases Finset.mem_union.1 (Finsupp.support_add hp) with h | h
        · rw [Finset.mem_singleton.1 (Finsupp.support_single_subset h)]
          exact ⟨a + 1, by ring⟩
        · rw [Finset.mem_singleton.1 (Finsupp.support_single_subset h)]
          exact ⟨m - 1 - a + 1, by ring⟩
    rw [v1, v2, Finset.sum_congr rfl v3, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have h1 : (m : ℂ) = 2 * (m / 2 : ℕ) + (m % 2 : ℕ) := by
      exact_mod_cast (Nat.div_add_mod m 2).symm
    linear_combination -ε * h1
  · -- all of these are zeros
    intro n hn
    rcases Finset.mem_insert.1 hn with rfl | hn
    · exact hz1
    · rcases Finset.mem_union.1 hn with hn | hn
      · rw [doubleZero] at hn
        split_ifs at hn
        · rw [Finset.mem_singleton.1 hn]; exact hz3
        · exact absurd hn (Finset.notMem_empty _)
      · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hn
        exact hz2 a (Finset.mem_range.1 ha)
  · -- the others do not contribute
    intro n hn hn'
    have hn1 : ∀ p ∈ n.support, 1 ≤ p.2 := fun p hp => (hn.1 p hp).2
    have h1 : size n ≠ 1 := fun h => hn' (Finset.mem_insert.2 (Or.inl (eq_single hn h)))
    have h2 := size_pos hk hn
    by_cases h3 : (∃ p ∈ n.support, p.1 % 2 = 1) ∨ 3 ≤ size n
    · exact contrib_eq_zero hK hn (vanish_of_size hu hn le_rfl (by omega) (Or.inr h3))
    have h4 : ∀ p ∈ n.support, p.1 % 2 = 0 := fun p hp => by
      have h5 : ¬ p.1 % 2 = 1 := fun h => h3 (Or.inl ⟨p, hp, h⟩)
      omega
    have h5 : size n = 2 := by
      have : ¬ 3 ≤ size n := fun h => h3 (Or.inr h)
      omega
    rcases eq_of_size_two hn1 h5 with ⟨L, rfl⟩ | ⟨L, L', h6, rfl⟩
    · exfalso
      have h7 : L * 2 * 1 = 2 * m + 2 := by
        have := hn.2; rwa [Finsupp.sum_single_index (mul_zero _)] at this
      have h8 : L % 2 = 0 := h4 (L, 2) (by simp)
      refine hn' (Finset.mem_insert_of_mem (Finset.mem_union_left _ ?_))
      rw [doubleZero, ite_eq_left (by omega), Finset.mem_singleton, show L = m + 1 by omega]
    · have h7 : L + L' = 2 * m + 2 := by
        have := hn.2
        rw [Finsupp.sum_add_index' (fun _ => mul_zero _) fun _ _ _ => mul_add _ _ _,
          Finsupp.sum_single_index (mul_zero _), Finsupp.sum_single_index (mul_zero _)] at this
        simpa using this
      have h8 : L % 2 = 0 := h4 (L, 1) (by simp)
      have h9 : L' % 2 = 0 := h4 (L', 1) (by simp)
      have h10 : 1 ≤ L := (hn.1 (L, 1) (by simp)).1
      rcases h6.eq_or_lt with rfl | h6
      · exact contrib_eq_zero hK hn
          (vanish_twice hu h10 h8 (Finsupp.single_add _ _ _).symm)
      · exfalso
        refine hn' (Finset.mem_insert_of_mem (Finset.mem_union_right _
          (Finset.mem_image.2 ⟨(L - 2) / 2, Finset.mem_range.2 (by omega), ?_⟩)))
        rw [pairZero, show 2 * ((L - 2) / 2) + 2 = L by omega,
          show 2 * (m - 1 - (L - 2) / 2) + 2 = L' by omega]

/-- Theorem 3.1 (a), with the sign expressed by the sign `ε` of `IsKernelCharacter`. -/
private theorem index_P_aux {k Nf : ℕ} (hk : 1 ≤ k) (h8 : Nf ≤ 8) {u : ℂ} (hu0 : u ≠ 0)
    {K : (n : ℕ × ℕ →₀ ℕ) → Stab n → Ser} (hK : IsKernelCharacter k u K) {ε : ℂ}
    (hε : ε = 1 ∨ ε = -1) (hs : ∀ n, IsZero k n → (∀ p, n p ≤ 1) → ∀ g : Stab n, detV g = 1 →
      K n g = HahnSeries.C ε * formulaZ g u) :
    ∃ e : ℂ, (e = 1 ∨ e = -1) ∧ ∀ t : Fin Nf → ℂˣ,
      index k u t K 0 = (if Odd k then ε else -ε) *
        if Nf = 8 then (if Odd k then chSpin e t else chL2 t - (k / 2 - 1))
        else if k = 1 then chSpin e t
        else if k = 2 ∧ Nf = 7 then chV t else if k = 2 ∧ Nf = 6 then 1 else 0 := by
  -- only `S_k` contributes if `N_f ≤ 7` or `k` is odd
  have h2 : Nf ≤ 7 ∨ Odd k → ∀ t : Fin Nf → ℂˣ,
      index k u t K 0 = contrib t K 0 (Finsupp.single (k, 1) 1) := by
    intro h t
    refine index_eq_single hk fun n hn h3 => contrib_eq_zero hK hn
      (vanish_of_size hu0 hn h8 h3 (h.imp_right fun h4 => Or.inl ?_))
    by_contra h5
    refine Nat.not_even_iff_odd.2 h4 ?_
    rw [← hn.2, Finsupp.sum]
    refine Finset.even_sum _ fun p hp => ?_
    have h6 : p.1 % 2 = 0 := by
      have : ¬ p.1 % 2 = 1 := fun h => h5 ⟨p, hp, h⟩
      omega
    exact ((Nat.even_iff.2 h6).mul_right _).mul_right _
  by_cases ho : Odd k ∧ (Nf = 8 ∨ k = 1)
  · obtain ⟨e, he, h3⟩ := contrib_odd (Nf := Nf) hu0 hK ho.1 ho.2 hε hs
    refine ⟨e, he, fun t => ?_⟩
    rw [h2 (Or.inr ho.1) t, h3 t, show (if Odd k then ε else -ε) = ε from ite_eq_left ho.1]
    congr 1
    by_cases h4 : Nf = 8
    · rw [ite_eq_left h4, ite_eq_left ho.1]
    · rw [ite_eq_right h4, ite_eq_left (ho.2.resolve_left h4)]
  refine ⟨1, Or.inl rfl, fun t => ?_⟩
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' k
  · obtain ⟨m, rfl⟩ : ∃ r, m = r + 1 := ⟨m - 1, by omega⟩
    have h3 : ¬ Odd (2 * (m + 1)) := by simp
    rw [show (if Odd (2 * (m + 1)) then ε else -ε) = -ε from ite_eq_right h3]
    by_cases h4 : Nf = 8
    · subst h4
      rw [ite_eq_left rfl, ite_eq_right h3]
      have h5 := index_even (m := m) hu0 hK hs t
      rw [show 2 * (m + 1) = 2 * m + 2 by ring, h5]
      push_cast
      ring
    have h5 : Nf ≤ 7 := by omega
    have h6 : IsZero (2 * m + 2) (Finsupp.single (2 * m + 2, 1) 1) := by
      simpa using isZero_single (show 1 ≤ 2 * m + 2 by omega) le_rfl
    have h7 := fun g => coeff_single_even (Nf := Nf) hu0 (m := m) rfl g
    have h9 : ∀ c : ℂ, (∀ g : Stab (Finsupp.single (2 * m + 2, 1) 1), prodCoeff g u t 0 = c) →
        contrib t K 0 (Finsupp.single (2 * m + 2, 1) 1) = ε * c := fun c hc =>
      contrib_const h6 (single_le_one _) hs (fun p hp => by
        rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hp)]
        exact ⟨m + 1, by ring⟩) hc
    rw [h2 (Or.inl h5) t, ite_eq_right h4, ite_eq_right (by omega)]
    by_cases h10 : 2 * (m + 1) = 2 ∧ Nf = 7
    · obtain ⟨h11, rfl⟩ := h10
      rw [ite_eq_left ⟨h11, rfl⟩]
      exact (h9 _ fun g => (h7 g).2.1 (by omega) t).trans (by ring)
    by_cases h12 : 2 * (m + 1) = 2 ∧ Nf = 6
    · obtain ⟨h11, rfl⟩ := h12
      rw [ite_eq_right h10, ite_eq_left ⟨h11, rfl⟩]
      exact (h9 _ fun g => (h7 g).2.2.1 (by omega) t).trans (by ring)
    · rw [ite_eq_right h10, ite_eq_right h12]
      exact (h9 _ fun g => (h7 g).2.2.2 h5 (by omega) t).trans (by ring)
  · have h3 : Odd (2 * m + 1) := ⟨m, rfl⟩
    rw [show (if Odd (2 * m + 1) then ε else -ε) = ε from ite_eq_left h3]
    have h4 : ¬ (Nf = 8 ∨ 2 * m + 1 = 1) := fun h => ho ⟨h3, h⟩
    have h5 : IsZero (2 * m + 1) (Finsupp.single (2 * m + 1, 1) 1) := by
      simpa using isZero_single hk le_rfl
    rw [h2 (Or.inr h3) t, ite_eq_right fun h => h4 (Or.inl h),
      ite_eq_right fun h => h4 (Or.inr h), ite_eq_right (by omega), ite_eq_right (by omega),
      mul_zero]
    obtain ⟨p₀, -, h6⟩ := coeff_single_odd (Nf := Nf) hu0 (m := m) rfl
    exact contrib_eq_zero hK h5 fun g => (h6 g t).2 (by omega) (by omega)

private theorem sign_cases {ε : ℂ} (hε : ε = 1 ∨ ε = -1) (k : ℕ) :
    (if Odd k then ε else -ε) = 1 ∨ (if Odd k then ε else -ε) = -1 := by
  split_ifs
  · exact hε
  · rcases hε with rfl | rfl <;> simp

/-- **Theorem 3.1**, both parts: the index is the representation in the statement up to one sign
`s` for each `k`. The sign is the same for all `N_f`, in the sector `𝒫` (part (a), `q = T_L = 0`)
and in the sectors `q = -1/2` (part (b), `N_f = 8` and `k` even). `e` says which of the two
half-spinors occurs. Of the hypotheses on `u` only `u ≠ 0` is used. -/
theorem index_theorem {k : ℕ} (hk : 1 ≤ k) {u : ℂ} (hu : ‖u‖ = 1)
    (hu' : ∀ m : ℕ, 0 < m → u ^ m ≠ 1) {K : (n : ℕ × ℕ →₀ ℕ) → Stab n → Ser}
    (hK : IsKernelCharacter k u K) :
    ∃ s : ℂ, (s = 1 ∨ s = -1) ∧
      (∀ Nf : ℕ, 1 ≤ Nf → Nf ≤ 8 → ∃ e : ℂ, (e = 1 ∨ e = -1) ∧ ∀ t : Fin Nf → ℂˣ,
        index k u t K 0 = s *
          if Nf = 8 then (if Odd k then chSpin e t else chL2 t - (k / 2 - 1))
          else if k = 1 then chSpin e t
          else if k = 2 ∧ Nf = 7 then chV t else if k = 2 ∧ Nf = 6 then 1 else 0) ∧
      (Even k → ∀ t : Fin 8 → ℂˣ,
        index k u t K (wt (-2) 0) = s ∧ index k u t K (wt 0 (-2)) = s ∧
          index k u t K (wt (-1) (-1)) = 0) := by
  have _ := hu'
  have hu0 := ne_zero_of_norm hu
  obtain ⟨ε, hε, hs⟩ := hK.sign
  refine ⟨if Odd k then ε else -ε, sign_cases hε k,
    fun Nf _ h8 => index_P_aux hk h8 hu0 hK hε hs, fun hk' => ?_⟩
  rw [ite_eq_right (Nat.not_odd_iff_even.2 hk')]
  exact index_half_aux hk hk' hu0 hK hs

/-- Theorem 3.1 (a): the sector `𝒫`, that is, `q = T_L = 0`. Of the hypotheses on `u` only `u ≠ 0`
is used. The sign depends on `k` only, see `index_theorem`. -/
theorem index_P {k Nf : ℕ} (hk : 1 ≤ k) (h1 : 1 ≤ Nf) (h8 : Nf ≤ 8) {u : ℂ} (hu : ‖u‖ = 1)
    (hu' : ∀ m : ℕ, 0 < m → u ^ m ≠ 1) {K : (n : ℕ × ℕ →₀ ℕ) → Stab n → Ser}
    (hK : IsKernelCharacter k u K) :
    ∃ s e : ℂ, (s = 1 ∨ s = -1) ∧ (e = 1 ∨ e = -1) ∧ ∀ t : Fin Nf → ℂˣ,
      index k u t K 0 = s *
        if Nf = 8 then (if Odd k then chSpin e t else chL2 t - (k / 2 - 1))
        else if k = 1 then chSpin e t
        else if k = 2 ∧ Nf = 7 then chV t else if k = 2 ∧ Nf = 6 then 1 else 0 := by
  obtain ⟨s, hs, h, -⟩ := index_theorem hk hu hu' hK
  obtain ⟨e, he, h2⟩ := h Nf h1 h8
  exact ⟨s, e, hs, he, h2⟩

end Sum

end Wall
end Counts
