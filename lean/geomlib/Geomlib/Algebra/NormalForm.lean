/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Algebra.LefschetzGrading

/-!
# The normal form of a perturbation of a raising element

Let `A` be a `ℚ`-algebra with a Lefschetz grading, with the raising element `e` and the lowering
element `f`. Let `η` be the sum of `e` and of elements of weights at most `1`. We show that exactly
one unit `u = 1 + ν`, with `ν` of weights at most `-1`, has the property that `u⁻¹ η u - e` commutes
with `f`. This is the algebraic part of the uniqueness of a normalized splitting in the sense of
Deligne.

The condition is stated without `f`, for the components of the weights `1 - a`, `a ≥ 0`: they are
killed by `(ad e) ^ a`.

## Main definitions

* `LefschetzGrading.WeightsLE n a`: the components of `a` of weight `> n` are zero.
* `LefschetzGrading.IsPerturbation η`: the component of weight `2` is `e`, and those of higher
  weight are zero.
* `LefschetzGrading.IsNormal η`: `(ad e) ^ a` kills the component of weight `1 - a`, for all `a`.

## Main results

* `LefschetzGrading.existsUnique_isNormal`: existence and uniqueness of `u`.
* `LefschetzGrading.isNormal_iff_commute`: a perturbation `η` is normal if and only if `η - e`
  commutes with `f`.
* `LefschetzGrading.IsNormal.map`, `LefschetzGrading.isNormal_scale_iff`,
  `LefschetzGrading.isNormal_conj_iff`: homomorphisms, multiples, conjugation.
* `LefschetzGrading.map_eq_of_isNormal`: a homomorphism that fixes the idempotents and maps `η` to
  a multiple of `η` fixes `u`.

## References

* P. Deligne, *Décompositions dans la catégorie dérivée*, in: Motives (Seattle 1991),
  Proc. Symp. Pure Math. 55, part 1, 1994
-/

open Finset

namespace LefschetzGrading

/-! ### Elements with bounded weights -/

section WeightsLE

variable {A : Type*} [Ring A] (L : LefschetzGrading A)

/-- The components of weight `> n` are zero. -/
def WeightsLE (n : ℤ) (a : A) : Prop := ∀ w, n < w → L.wt w a = 0

/-- The component of a product. -/
theorem wt_mul (w : ℤ) (a b : A) : L.wt w (a * b) =
    ∑ w' ∈ Icc (-(2 * L.d : ℕ) : ℤ) (2 * L.d : ℕ), L.wt (w - w') a * L.wt w' b := by
  conv_lhs => rw [← L.sum_wt b, mul_sum, map_sum]
  exact sum_congr rfl fun w' _ => L.wt_mul_right (L.hasWeight_wt w' b) w a

variable {L} {n m : ℤ} {a b : A}

theorem HasWeight.weightsLE (ha : L.HasWeight n a) : L.WeightsLE n a := fun _ hw =>
  ha.wt_eq_zero hw.ne'

namespace WeightsLE

theorem mono (ha : L.WeightsLE n a) (hnm : n ≤ m) : L.WeightsLE m a := fun w hw =>
  ha w (hnm.trans_lt hw)

theorem add (ha : L.WeightsLE n a) (hb : L.WeightsLE n b) : L.WeightsLE n (a + b) := fun w hw => by
  rw [map_add, ha w hw, hb w hw, add_zero]

theorem neg (ha : L.WeightsLE n a) : L.WeightsLE n (-a) := fun w hw => by
  rw [map_neg, ha w hw, neg_zero]

theorem sub (ha : L.WeightsLE n a) (hb : L.WeightsLE n b) : L.WeightsLE n (a - b) := fun w hw => by
  rw [map_sub, ha w hw, hb w hw, sub_zero]

theorem mul (ha : L.WeightsLE n a) (hb : L.WeightsLE m b) : L.WeightsLE (n + m) (a * b) := by
  intro w hw
  rw [L.wt_mul]
  refine sum_eq_zero fun w' _ => ?_
  rcases lt_or_ge m w' with h | h
  · rw [hb w' h, mul_zero]
  · rw [ha (w - w') (by omega), zero_mul]

/-- The highest component of a product. -/
theorem wt_mul_top (ha : L.WeightsLE n a) (hb : L.WeightsLE m b) :
    L.wt (n + m) (a * b) = L.wt n a * L.wt m b := by
  rw [L.wt_mul]
  have h0 : ∀ w', w' ≠ m → L.wt (n + m - w') a * L.wt w' b = 0 := by
    intro w' hw'
    rcases lt_or_ge m w' with h | h
    · rw [hb w' h, mul_zero]
    · rw [ha _ (by omega), zero_mul]
  by_cases hm : m ∈ Icc (-(2 * L.d : ℕ) : ℤ) (2 * L.d : ℕ)
  · rw [sum_eq_single_of_mem m hm fun w' _ => h0 w', add_sub_cancel_right]
  · rw [L.wt_eq_zero (w := m) (by rw [mem_Icc] at hm; grind), mul_zero]
    exact sum_eq_zero fun w' hw' => h0 w' (by rintro rfl; exact hm hw')

/-- An element whose weights are smaller than all weights of the ring is zero. -/
theorem eq_zero (ha : L.WeightsLE n a) (hn : n < -(2 * L.d : ℕ)) : a = 0 :=
  L.eq_zero_of_wt fun w => by
    rcases lt_or_ge n w with h | h
    · exact ha w h
    · exact L.wt_eq_zero (by rw [lt_abs]; right; omega) a

theorem pow (ha : L.WeightsLE n a) (k : ℕ) : L.WeightsLE (k * n) (a ^ k) := by
  induction k with
  | zero => simpa using HasWeight.one.weightsLE
  | succ k ih =>
    rw [pow_succ]
    convert ih.mul ha using 1
    push_cast; ring

/-- An element of negative weights is nilpotent. -/
theorem isNilpotent (ha : L.WeightsLE (-1) a) : IsNilpotent a :=
  ⟨2 * L.d + 1, (ha.pow _).eq_zero (by push_cast; omega)⟩

/-- If `ν` has negative weights, `1 + ν` is a unit. -/
theorem isUnit_one_add (ha : L.WeightsLE (-1) a) : IsUnit (1 + a) := ha.isNilpotent.isUnit_one_add

end WeightsLE

theorem weightsLE_zero : L.WeightsLE n 0 := fun _ _ => map_zero _

theorem weightsLE_two_mul_d (a : A) : L.WeightsLE (2 * L.d : ℕ) a := fun _ hw =>
  L.wt_eq_zero (lt_abs.2 (Or.inl hw)) a

variable {u v : Aˣ}

/-- The units `u` such that `u - 1` has negative weights are closed under the inverse. -/
theorem weightsLE_inv_sub_one (hu : L.WeightsLE (-1) (u - 1 : A)) :
    L.WeightsLE (-1) ((u⁻¹ : Aˣ) - 1 : A) := by
  have key : ((u⁻¹ : Aˣ) - 1 : A) = -(u - 1 : A) - (u - 1 : A) * ((u⁻¹ : Aˣ) - 1 : A) := by
    rw [sub_mul, mul_sub, u.mul_inv]; noncomm_ring
  have h (j : ℕ) : L.WeightsLE (max (-1) ((2 * L.d : ℕ) - j)) ((u⁻¹ : Aˣ) - 1 : A) := by
    induction j with
    | zero => exact (weightsLE_two_mul_d _).mono (by simp)
    | succ j ih =>
      rw [key]
      exact (hu.neg.mono (le_max_left _ _)).sub ((hu.mul ih).mono (by push_cast; omega))
  exact (h (2 * L.d + 1)).mono (by push_cast; omega)

/-- They are closed under products. -/
theorem weightsLE_mul_sub_one (hu : L.WeightsLE (-1) (u - 1 : A))
    (hv : L.WeightsLE (-1) (v - 1 : A)) : L.WeightsLE (-1) ((u * v : Aˣ) - 1 : A) := by
  have : ((u * v : Aˣ) - 1 : A) = (u - 1 : A) * (v - 1 : A) + (u - 1 : A) + (v - 1 : A) := by
    rw [Units.val_mul]; noncomm_ring
  rw [this]
  exact (((hu.mul hv).mono (by norm_num)).add hu).add hv

/-! ### Perturbations of `e` -/

variable (L) in
/-- The component of weight `2` is `e`, and the components of higher weights are zero. -/
def IsPerturbation (η : A) : Prop := L.wt 2 η = L.e ∧ ∀ w, 2 < w → L.wt w η = 0

variable {η : A}

theorem isPerturbation_e : L.IsPerturbation L.e :=
  ⟨L.hasWeight_e.wt_eq, fun _ hw => L.hasWeight_e.wt_eq_zero hw.ne'⟩

theorem IsPerturbation.weightsLE (hη : L.IsPerturbation η) : L.WeightsLE 2 η := hη.2

/-- The conjugate of a perturbation of `e` by `1 + ν`, `ν` of negative weights, is one. -/
theorem IsPerturbation.conj (hη : L.IsPerturbation η) (hu : L.WeightsLE (-1) (u - 1 : A)) :
    L.IsPerturbation (↑u⁻¹ * η * u) := by
  have h1 : L.WeightsLE 2 (↑u⁻¹ * η * u) := by
    have hu' := weightsLE_inv_sub_one hu
    have h0 (v : Aˣ) (hv : L.WeightsLE (-1) (v - 1 : A)) : L.WeightsLE 0 (v : A) := by
      simpa using (hv.mono (by norm_num)).add (HasWeight.one (L := L)).weightsLE
    simpa using ((h0 _ hu').mul hη.weightsLE).mul (h0 _ hu)
  refine ⟨?_, h1⟩
  have h2 : ↑u⁻¹ * η * u = η + (η * (u - 1 : A) - (u - 1 : A) * (↑u⁻¹ * η * u)) := by
    have : (u : A) * (↑u⁻¹ * η * u) = η * u := by rw [← mul_assoc, ← mul_assoc, u.mul_inv, one_mul]
    rw [sub_mul, this]; noncomm_ring
  rw [h2, map_add, hη.1, map_sub, (hη.weightsLE.mul hu) 2 (by norm_num),
    (hu.mul h1) 2 (by norm_num), sub_zero, add_zero]

end WeightsLE

/-! ### The normal form -/

section Normal

variable {A : Type*} [Ring A] [Algebra ℚ A] (L : LefschetzGrading A)

/-- The component of weight `1 - a` is killed by `(ad e) ^ a`, for all `a`. In particular the
component of weight `1` is zero, and the component of weight `0` commutes with `e`. -/
def IsNormal (η : A) : Prop := ∀ a : ℕ, (ad L.e ^ a) (L.wt (1 - a) η) = 0

variable {L} {η η' : A} {u : Aˣ}

/-- The condition for one weight, with the lowering element. -/
theorem ad_pow_wt_eq_zero_iff (η : A) (a : ℕ) :
    (ad L.e ^ a) (L.wt (1 - a) η) = 0 ↔ ad L.f (L.wt (1 - a) η) = 0 :=
  (L.sl2Relations.ad.apply_eq_zero_iff_pow L.boundedWeights_ad
    (L.mem_weightSpace_ad.2 (L.hasWeight_wt _ _))).symm

theorem isNormal_iff : L.IsNormal η ↔ ∀ a : ℕ, ad L.f (L.wt (1 - a) η) = 0 :=
  forall_congr' fun a => ad_pow_wt_eq_zero_iff η a

theorem wt_ad_f (w : ℤ) (x : A) : L.wt w (ad L.f x) = ad L.f (L.wt (w + 2) x) := by
  rw [ad_apply, ad_apply, map_sub, L.wt_mul_left L.hasWeight_f, L.wt_mul_right L.hasWeight_f,
    sub_neg_eq_add]

/-- A perturbation `η` of `e` is normal if and only if `η - e` commutes with `f`. -/
theorem isNormal_iff_commute (hη : L.IsPerturbation η) :
    L.IsNormal η ↔ Commute L.f (η - L.e) := by
  have h1 : Commute L.f (η - L.e) ↔ ad L.f (η - L.e) = 0 := by
    rw [ad_apply, sub_eq_zero]; rfl
  have h2 (w : ℤ) (hw : w ≠ 2) : L.wt w (η - L.e) = L.wt w η := by
    rw [map_sub, L.hasWeight_e.wt_eq_zero hw, sub_zero]
  rw [h1, isNormal_iff]
  constructor
  · intro h
    refine L.eq_zero_of_wt fun w => ?_
    rw [wt_ad_f]
    rcases lt_trichotomy (w + 2) 2 with hw | hw | hw
    · obtain ⟨a, ha⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ 1 - (w + 2) by omega)
      rw [h2 _ hw.ne, show w + 2 = 1 - a by omega, h a]
    · rw [hw, map_sub, hη.1, L.hasWeight_e.wt_eq, sub_self, map_zero]
    · rw [h2 _ hw.ne', hη.2 _ hw, map_zero]
  · intro h a
    rw [← h2 _ (by omega), show (1 : ℤ) - a = (-1 - a) + 2 by ring, ← wt_ad_f, h, map_zero]

/-- *Uniqueness.* If `η` and `η'` are normal and conjugate by `1 + ν`, `ν` of negative weights, then
`ν = 0`. -/
theorem eq_one_of_isNormal (hη : L.IsPerturbation η) (hn : L.IsNormal η)
    (hu : L.WeightsLE (-1) (u - 1 : A)) (hn' : L.IsNormal (↑u⁻¹ * η * u)) : u = 1 := by
  have hη' := hη.conj hu
  set η' : A := ↑u⁻¹ * η * u with hdef
  set ν : A := u - 1 with hν
  have key : η - η' = ν * η' - η * ν := by
    have : (u : A) * η' = η * u := by rw [hdef, ← mul_assoc, ← mul_assoc, u.mul_inv, one_mul]
    rw [hν, sub_mul, this]; noncomm_ring
  have h (n : ℕ) : L.WeightsLE (-1 - n) ν := by
    induction n with
    | zero => simpa using hu
    | succ n ih =>
      intro w hw
      rcases eq_or_lt_of_le (show -1 - (n : ℤ) ≤ w by push_cast at hw; omega) with rfl | hw'
      swap
      · exact ih w hw'
      set y := L.wt (-1 - n) ν
      have h1 : L.wt (1 - n) η - L.wt (1 - n) η' = -ad L.e y := by
        rw [← map_sub, key, map_sub]
        have e1 := ih.wt_mul_top hη'.weightsLE
        have e2 := hη.weightsLE.wt_mul_top ih
        rw [show (-1 : ℤ) - n + 2 = 1 - n by ring, hη'.1] at e1
        rw [show 2 + ((-1 : ℤ) - n) = 1 - n by ring, hη.1] at e2
        rw [e1, e2, ad_apply, neg_sub]
      refine L.sl2Relations.ad.eq_zero_of_weight_neg L.boundedWeights_ad (w := -1 - n) (by omega)
        (L.mem_weightSpace_ad.2 (L.hasWeight_wt _ _)) ?_
      rw [← neg_eq_zero, ← map_neg, ← h1, map_sub, isNormal_iff.1 hn n, isNormal_iff.1 hn' n,
        sub_self]
  have h0 : ν = 0 := (h (2 * L.d)).eq_zero (by push_cast; omega)
  exact Units.ext (sub_eq_zero.1 h0)

private theorem exists_isNormal_aux (hη : L.IsPerturbation η) (n : ℕ) :
    ∃ u : Aˣ, L.WeightsLE (-1) (u - 1 : A) ∧
      ∀ a < n, ad L.f (L.wt (1 - a) (↑u⁻¹ * η * u)) = 0 := by
  induction n with
  | zero => exact ⟨1, by simpa using weightsLE_zero, by simp⟩
  | succ n ih =>
    obtain ⟨u, hu, hn⟩ := ih
    have hη' := hη.conj hu
    set η' : A := ↑u⁻¹ * η * u with hdef
    obtain ⟨y, hy, p, -, hfp, hyp⟩ := L.sl2Relations.ad.exists_eq_add L.boundedWeights_ad
      (L.mem_weightSpace_ad.2 (L.hasWeight_wt (1 - n) η'))
    rw [show (1 : ℤ) - n - 2 = -1 - n by ring, L.mem_weightSpace_ad] at hy
    have hy1 : L.WeightsLE (-1) (-y) := hy.weightsLE.neg.mono (by omega)
    obtain ⟨v, hv⟩ := hy1.isUnit_one_add
    have hv1 : (v - 1 : A) = -y := by rw [hv]; abel
    have hvW : L.WeightsLE (-1) (v - 1 : A) := by rwa [hv1]
    have hη'' := hη'.conj hvW
    refine ⟨u * v, weightsLE_mul_sub_one hu hvW, fun a ha => ?_⟩
    have hconj : ((u * v : Aˣ)⁻¹ : Aˣ) * η * (u * v : Aˣ) = ↑v⁻¹ * η' * v := by
      rw [mul_inv_rev, Units.val_mul, Units.val_mul, hdef]; simp only [mul_assoc]
    rw [hconj]
    set η'' : A := ↑v⁻¹ * η' * v with hdef'
    have key : η'' = η' + (y * η'' - η' * y) := by
      have : (v : A) * η'' = η' * v := by
        rw [hdef', ← mul_assoc, ← mul_assoc, v.mul_inv, one_mul]
      have hv2 : (v : A) = 1 - y := by rw [hv]; abel
      rw [hv2, sub_mul, one_mul, mul_sub, mul_one] at this
      exact (sub_eq_iff_eq_add.1 this).trans (by abel)
    have hw : L.wt (1 - a) η'' = L.wt (1 - a) η' +
        (y * L.wt (n + 2 - a) η'' - L.wt (n + 2 - a) η' * y) := by
      conv_lhs => rw [key, map_add, map_sub, L.wt_mul_left hy, L.wt_mul_right hy,
        show (1 : ℤ) - a - (-1 - n) = n + 2 - a by ring]
    rw [hw]
    rcases Nat.lt_succ_iff_lt_or_eq.1 ha with ha' | rfl
    · rw [hη''.2 (n + 2 - a) (by omega), hη'.2 (n + 2 - a) (by omega), mul_zero, zero_mul, sub_zero,
        add_zero, hn a ha']
    · have h0 : ad L.e y + p + (y * L.e - L.e * y) = p := by rw [ad_apply]; abel
      rw [show (a : ℤ) + 2 - a = 2 by ring, hη''.1, hη'.1, hyp, h0, hfp]

/-- **The normal form.** Let `η` be the sum of `e` and of elements of weights at most `1`. There is
exactly one unit `u` such that `u - 1` has negative weights and `u⁻¹ η u` is normal. -/
theorem existsUnique_isNormal (hη : L.IsPerturbation η) :
    ∃! u : Aˣ, L.WeightsLE (-1) (u - 1 : A) ∧ L.IsNormal (↑u⁻¹ * η * u) := by
  obtain ⟨u, hu, hn⟩ := exists_isNormal_aux hη (2 * L.d + 2)
  have hnu : L.IsNormal (↑u⁻¹ * η * u) := isNormal_iff.2 fun a => by
    rcases lt_or_ge a (2 * L.d + 2) with ha | ha
    · exact hn a ha
    · rw [L.wt_eq_zero (by rw [lt_abs]; right; push_cast; omega), map_zero]
  refine ⟨u, ⟨hu, hnu⟩, fun v ⟨hv, hnv⟩ => ?_⟩
  have h1 : L.WeightsLE (-1) ((u⁻¹ * v : Aˣ) - 1 : A) :=
    weightsLE_mul_sub_one (weightsLE_inv_sub_one hu) hv
  have h2 : ((u⁻¹ * v : Aˣ)⁻¹ : Aˣ) * (↑u⁻¹ * η * u) * (u⁻¹ * v : Aˣ) = ↑v⁻¹ * η * v := by
    simp only [mul_inv_rev, inv_inv, Units.val_mul, mul_assoc, Units.mul_inv_cancel_left]
  have h3 := eq_one_of_isNormal (hη.conj hu) hnu h1 (by rwa [h2])
  exact (inv_mul_eq_one.1 h3).symm

/-! ### Homomorphisms, multiples, conjugation -/

omit [Algebra ℚ A] in
theorem IsPerturbation.map {B : Type*} [Ring B] (hη : L.IsPerturbation η) (φ : A →+* B) :
    (L.map φ).IsPerturbation (φ η) :=
  ⟨by rw [wt_map, hη.1, map_e], fun w hw => by rw [wt_map, hη.2 w hw, map_zero]⟩

theorem map_ad_pow {B : Type*} [Ring B] [Algebra ℚ B] (φ : A →+* B) (a x : A) (n : ℕ) :
    φ ((ad a ^ n) x) = (ad (φ a) ^ n) (φ x) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, mul_apply_eq_comp, ih, pow_succ, mul_apply_eq_comp, ad_apply, ad_apply, map_sub,
      map_mul, map_mul]

/-- A homomorphism of rings maps normal elements to normal elements. -/
theorem IsNormal.map {B : Type*} [Ring B] [Algebra ℚ B] (hn : L.IsNormal η) (φ : A →+* B) :
    (L.map φ).IsNormal (φ η) := fun a => by
  rw [wt_map, map_e, ← map_ad_pow, hn a, map_zero]

/-- To be normal depends only on the idempotents and on `e`. -/
theorem isNormal_congr {L L' : LefschetzGrading A} (hπ : L.π = L'.π) (he : L.e = L'.e) :
    L.IsNormal η ↔ L'.IsNormal η := by
  rw [IsNormal, IsNormal, wt_congr hπ, he]

section Scale

variable {R : Type*} [CommRing R] [Algebra R A]

omit [Algebra ℚ A] in
theorem wt_smul (c : R) (w : ℤ) (x : A) : L.wt w (c • x) = c • L.wt w x := by
  simp only [wt_apply, smul_sum, mul_smul_comm, smul_mul_assoc]

theorem ad_smul_pow (c : R) (a x : A) (n : ℕ) : (ad (c • a) ^ n) x = c ^ n • (ad a ^ n) x := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    have h (y : A) : (ad a ^ n) (c • y) = c • (ad a ^ n) y := by
      clear ih
      induction n generalizing y with
      | zero => simp
      | succ n ih =>
        rw [pow_succ, mul_apply_eq_comp, mul_apply_eq_comp, ad_apply, mul_smul_comm,
          smul_mul_assoc, ← smul_sub, ih, ad_apply]
    rw [pow_succ, mul_apply_eq_comp, ih, pow_succ (ad a), mul_apply_eq_comp, ad_apply (c • a),
      smul_mul_assoc, mul_smul_comm, ← smul_sub, h, ← ad_apply, smul_smul, ← pow_succ]

omit [Algebra ℚ A] in
theorem isPerturbation_scale_iff (c : Rˣ) :
    (L.scale c).IsPerturbation ((c : R) • η) ↔ L.IsPerturbation η := by
  have h (x y : A) : (c : R) • x = (c : R) • y ↔ x = y :=
    ⟨fun h => by simpa [smul_smul] using congrArg (((c⁻¹ : Rˣ) : R) • ·) h, fun h => by rw [h]⟩
  have h0 (x : A) : (c : R) • x = 0 ↔ x = 0 := by rw [← h x 0, smul_zero]
  simp only [IsPerturbation, wt_scale, wt_smul, scale_e, h, h0]

/-- If `η` and `e` are multiplied by the same unit of the coefficients, the condition does not
change. -/
theorem isNormal_scale_iff (c : Rˣ) :
    (L.scale c).IsNormal ((c : R) • η) ↔ L.IsNormal η := by
  refine forall_congr' fun a => ?_
  rw [wt_scale, wt_smul, scale_e, ad_smul_pow]
  have h (x : A) : (ad L.e ^ a) ((c : R) • x) = (c : R) • (ad L.e ^ a) x := by
    generalize a = n
    induction n generalizing x with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, mul_apply_eq_comp, mul_apply_eq_comp, ad_apply, mul_smul_comm, smul_mul_assoc,
        ← smul_sub, ih, ad_apply]
  rw [h, smul_smul, ← pow_succ, ← Units.val_pow_eq_pow_val]
  exact ⟨fun h => by simpa [smul_smul] using congrArg ((((c ^ (a + 1))⁻¹ : Rˣ) : R) • ·) h,
    fun h => by rw [h, smul_zero]⟩

end Scale

/-- Conjugation of the grading and of the element with the same unit does not change the
condition. -/
theorem isNormal_conj_iff (u : Aˣ) : (L.conj u).IsNormal (↑u * η * ↑u⁻¹) ↔ L.IsNormal η := by
  refine ⟨fun h => ?_, fun h => h.map (conjHom u)⟩
  have h1 := h.map (conjHom u⁻¹)
  have h2 (x : A) : conjHom u⁻¹ (conjHom u x) = x := by simp [mul_assoc]
  have h3 : conjHom u⁻¹ (↑u * η * ↑u⁻¹) = η := h2 η
  rw [h3] at h1
  exact (isNormal_congr (funext fun i => h2 _) (h2 _)).1 h1

/-- Let `u` be the unit that brings `η` into normal form. A homomorphism of rings that fixes the
idempotents and maps `η` to a multiple `c • η` fixes `u`. -/
theorem map_eq_of_isNormal {R : Type*} [CommRing R] [Algebra R A] (hη : L.IsPerturbation η)
    (hu : L.WeightsLE (-1) (u - 1 : A)) (hn : L.IsNormal (↑u⁻¹ * η * u)) (φ : A →+* A)
    (hφ : ∀ i, φ (L.π i) = L.π i) (c : Rˣ) (hc : φ η = (c : R) • η) : φ u = u := by
  have hwt (w : ℤ) (x : A) : L.wt w (φ x) = φ (L.wt w x) := by
    rw [← wt_map, wt_congr (L := L) (L' := L.map φ) (funext fun i => (hφ i).symm)]
  have he : φ L.e = (c : R) • L.e := by rw [← hη.1, ← hwt, hc, wt_smul]
  have h1 : L.WeightsLE (-1) ((Units.map (φ : A →* A) u : Aˣ) - 1 : A) := fun w hw => by
    have : ((Units.map (φ : A →* A) u : Aˣ) - 1 : A) = φ (u - 1 : A) := by simp
    rw [this, hwt, hu w hw, map_zero]
  have h2 : L.IsNormal (↑(Units.map (φ : A →* A) u)⁻¹ * η * ↑(Units.map (φ : A →* A) u)) := by
    rw [← isNormal_scale_iff c]
    have h3 := hn.map φ
    rw [isNormal_congr (L' := L.scale c) (funext hφ) he, map_mul, map_mul, hc] at h3
    simpa using h3
  exact congrArg Units.val ((existsUnique_isNormal hη).unique ⟨h1, h2⟩ ⟨hu, hn⟩)

end Normal

/-! ### Example: matrices of size two -/

section Example

variable {R : Type*} [CommRing R]

theorem hasWeight_matrixTwo (z : R) : (matrixTwo R).HasWeight (-2) !![0, z; 0, 0] := fun i => by
  simp only [matrixTwo]
  split_ifs <;> first | omega | (ext a b; fin_cases a <;> fin_cases b <;> simp)

theorem isPerturbation_matrixTwo (x y z : R) :
    (matrixTwo R).IsPerturbation !![x, y; 1, z] := by
  refine ⟨?_, fun w hw => (matrixTwo R).wt_eq_zero (lt_abs.2 (Or.inl hw)) _⟩
  have : Icc (-(1 : ℕ) : ℤ) (1 : ℕ) = {-1, 0, 1} := by decide
  rw [wt_apply, show (matrixTwo R).d = 1 from rfl, this]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [matrixTwo]

variable [Algebra ℚ R]

theorem isNormal_matrixTwo (x y : R) : (matrixTwo R).IsNormal !![x, y; 1, x] := by
  rw [isNormal_iff_commute (isPerturbation_matrixTwo x y x), f_matrixTwo, commute_iff_eq]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [matrixTwo]

/-- The unit that brings `!![0, -y; 1, 2 * x]` into normal form. -/
private def unitTwo (x : R) : (Matrix (Fin 2) (Fin 2) R)ˣ where
  val := !![1, -x; 0, 1]
  inv := !![1, x; 0, 1]
  val_inv := by ext i j; fin_cases i <;> fin_cases j <;> simp
  inv_val := by ext i j; fin_cases i <;> fin_cases j <;> simp

/-- For the `2 × 2` matrices with the weights `-1, 1` over a commutative `ℚ`-algebra the normal form
of `!![0, -y; 1, 2 * x]` is `!![x, x ^ 2 - y; 1, x]`, and the unit is `!![1, -x; 0, 1]`. -/
theorem isNormal_conj_matrixTwo_iff (x y : R) {η : Matrix (Fin 2) (Fin 2) R}
    (hη : η = !![0, -y; 1, 2 * x]) (u : (Matrix (Fin 2) (Fin 2) R)ˣ) :
    ((matrixTwo R).WeightsLE (-1) (u - 1 : Matrix (Fin 2) (Fin 2) R) ∧
      (matrixTwo R).IsNormal (u⁻¹.val * η * u.val)) ↔
    (u : Matrix (Fin 2) (Fin 2) R) = !![1, -x; 0, 1] := by
  have h1 : (matrixTwo R).WeightsLE (-1) ((unitTwo x : Matrix (Fin 2) (Fin 2) R) - 1) := by
    have : (unitTwo x : Matrix (Fin 2) (Fin 2) R) - 1 = !![0, -x; 0, 0] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [unitTwo]
    rw [this]
    exact (hasWeight_matrixTwo (-x)).weightsLE.mono (by norm_num)
  have h2 : (unitTwo x)⁻¹.val * η * (unitTwo x).val = !![x, x ^ 2 - y; 1, x] := by
    rw [hη]
    change !![1, x; 0, 1] * !![0, -y; 1, 2 * x] * !![1, -x; 0, 1] = _
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> ring
  have h3 := existsUnique_isNormal (hη ▸ isPerturbation_matrixTwo (0 : R) (-y) (2 * x))
  constructor
  · intro hu
    exact congrArg Units.val (h3.unique hu ⟨h1, by rw [h2]; exact isNormal_matrixTwo _ _⟩)
  · intro hu
    obtain rfl : u = unitTwo x := Units.ext hu
    exact ⟨h1, by rw [h2]; exact isNormal_matrixTwo _ _⟩

/-- An example with numbers: the normal form of `!![0, -3; 1, 2]` is `!![1, -2; 1, 1]`. The trace
`2` and the determinant `3` do not change. -/
example : (!![1, 1; 0, 1] * !![0, -3; 1, 2] * !![1, -1; 0, 1] : Matrix (Fin 2) (Fin 2) ℚ) =
    !![1, -2; 1, 1] ∧ (matrixTwo ℚ).IsNormal !![1, -2; 1, 1] := by
  refine ⟨?_, isNormal_matrixTwo 1 (-2)⟩
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num

end Example

end LefschetzGrading
