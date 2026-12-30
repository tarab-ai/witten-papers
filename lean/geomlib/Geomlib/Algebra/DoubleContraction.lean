/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Algebra.Perturbation
import Mathlib.Tactic.Ring

/-!
# Two contractions of a double complex

Let `d` and `δ` be anticommuting differentials on a module `T`. Suppose that `d` contracts `T` onto
a module `E` with a differential `δ'`, by maps `p : T → E`, `j : E → T` and a homotopy `k`, and that
`δ` has a contracting homotopy `c`, so that `δ c + c δ = 1`. Then the complex `(E, δ')` is
contractible, and a contracting homotopy is
`K = p (1 + δ k)⁻¹ c (1 + q)⁻¹ j`, `q = d c + c d`,
if `δ k` and `q` are nilpotent. A typical case is the double complex of a covering: `d` is the
exterior derivative, `δ` the differential of the cochains, `c` comes from a partition of unity and
`k` from homotopies on the sets of the covering.

In contrast to `LinearMap.IsContraction.perturb` the conditions `p k = 0` and `k k = 0` are not
needed: they fail if `k` is a mean value of homotopies.

## Main definitions

* `Module.End.altSum f n`: the sum `∑ i < n, (-f) ^ i`, the inverse of `1 + f` if `f ^ n = 0`.
* `LinearMap.zigzag`: the homotopy `K`, with the two inverses as finite sums.

## Main results

* `LinearMap.add_mul_add_mul_eq_one`: `c (1 + q)⁻¹` is a contracting homotopy for `d + δ`.
* `LinearMap.proj_inverse_comp`: `p (1 + δ k)⁻¹` is a map of complexes from `(T, d + δ)` to
  `(E, δ')`.
* `LinearMap.zigzag_homotopy`: `δ' K + K δ' = 1`.
* `DoubleContractionExample.zigzag_eq`: the covering of an interval by two copies of itself, where
  the terms with `δ k` and `q` are not zero.
-/

namespace Module.End

variable {R T : Type*} [Ring R] [AddCommGroup T] [Module R T]

/-- The sum `∑ i < n, (-f) ^ i`. If `f ^ n = 0`, this is the inverse of `1 + f`. -/
def altSum (f : Module.End R T) (n : ℕ) : Module.End R T := ∑ i ∈ Finset.range n, (-f) ^ i

theorem altSum_mul {f : Module.End R T} {n : ℕ} (h : f ^ n = 0) : altSum f n * (1 + f) = 1 := by
  have h1 := geom_sum_mul_neg (-f) n
  rwa [sub_neg_eq_add, neg_pow, h, mul_zero, sub_zero] at h1

theorem mul_altSum {f : Module.End R T} {n : ℕ} (h : f ^ n = 0) : (1 + f) * altSum f n = 1 := by
  have h1 := mul_neg_geom_sum (-f) n
  rwa [sub_neg_eq_add, neg_pow, h, mul_zero, sub_zero] at h1

theorem altSum_apply (f : Module.End R T) (n : ℕ) (x : T) :
    altSum f n x = ∑ i ∈ Finset.range n, (-1 : ℤ) ^ i • (f ^ i) x := by
  rw [altSum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [neg_pow]
  rcases neg_one_pow_eq_or (Module.End R T) i with h | h <;>
    rcases neg_one_pow_eq_or ℤ i with h' | h' <;> rcases Nat.even_or_odd i with h'' | h'' <;>
      simp [h''.neg_one_pow]

/-- A submodule that is invariant under `f` is invariant under `altSum f n`. -/
theorem altSum_mem {f : Module.End R T} {S : Submodule R T} (h : ∀ x ∈ S, f x ∈ S) (n : ℕ) {x : T}
    (hx : x ∈ S) : altSum f n x ∈ S := by
  rw [altSum_apply]
  have h1 (i : ℕ) : (f ^ i) x ∈ S := by
    induction i with
    | zero => simpa using hx
    | succ i ih =>
      rw [pow_succ']
      exact h _ ih
  exact S.sum_mem fun i _ => zsmul_mem (h1 i) _

end Module.End

namespace LinearMap

open Module.End

variable {R T E : Type*} [Ring R] [AddCommGroup T] [Module R T] [AddCommGroup E] [Module R E]
  {d δ k c : Module.End R T} {δ' : Module.End R E} {p : T →ₗ[R] E} {j : E →ₗ[R] T} {m n : ℕ}

/-- Let `D = d + δ`, with `D² = 0`, let `δ c + c δ = 1`, and let `q = d c + c d` be nilpotent. Then
`c (1 + q)⁻¹` is a contracting homotopy for `D`. -/
theorem add_mul_add_mul_eq_one (hD : (d + δ) * (d + δ) = 0) (hc : δ * c + c * δ = 1)
    (hq : (d * c + c * d) ^ n = 0) :
    (d + δ) * (c * altSum (d * c + c * d) n) + c * altSum (d * c + c * d) n * (d + δ) = 1 := by
  set q := d * c + c * d
  set Y := altSum q n
  have h1 : (d + δ) * c + c * (d + δ) = 1 + q := by
    rw [← hc]
    change _ = δ * c + c * δ + (d * c + c * d)
    noncomm_ring
  -- `1 + q` commutes with `D`
  have h2 : (d + δ) * (1 + q) = (1 + q) * (d + δ) := by
    rw [← h1]
    calc _ = (d + δ) * (d + δ) * c + (d + δ) * c * (d + δ) := by noncomm_ring
      _ = c * ((d + δ) * (d + δ)) + (d + δ) * c * (d + δ) := by rw [hD, zero_mul, mul_zero]
      _ = _ := by noncomm_ring
  have h3 : Y * (d + δ) = (d + δ) * Y :=
    calc Y * (d + δ) = Y * (d + δ) * ((1 + q) * Y) := by rw [mul_altSum hq, mul_one]
      _ = Y * ((d + δ) * (1 + q)) * Y := by noncomm_ring
      _ = Y * (1 + q) * (d + δ) * Y := by rw [h2]; noncomm_ring
      _ = (d + δ) * Y := by rw [altSum_mul hq, one_mul]
  calc _ = (d + δ) * c * Y + c * (Y * (d + δ)) := by noncomm_ring
    _ = ((d + δ) * c + c * (d + δ)) * Y := by rw [h3]; noncomm_ring
    _ = 1 := by rw [h1, mul_altSum hq]

/-- `p (1 + δ k)⁻¹` is a map of complexes from `(T, d + δ)` to `(E, δ')`. The conditions `p k = 0`
and `k k = 0` are not needed. -/
theorem proj_inverse_comp (hδ : δ * δ = 0) (hdδ : d * δ + δ * d = 0)
    (hk : d * k + k * d = 1 - j ∘ₗ p) (hpj : p ∘ₗ j = LinearMap.id) (hpd : p ∘ₗ d = 0)
    (hδj : δ ∘ₗ j = j ∘ₗ δ') (hkj : k ∘ₗ j = 0) (hn : (δ * k) ^ m = 0) :
    (p ∘ₗ altSum (δ * k) m) ∘ₗ (d + δ) = δ' ∘ₗ p ∘ₗ altSum (δ * k) m := by
  set X := altSum (δ * k) m
  have h1 : (d + δ) * (1 + δ * k) = (1 + δ * k) * d + j ∘ₗ δ' ∘ₗ p := by
    have h2 : δ * (j ∘ₗ p : Module.End R T) = j ∘ₗ δ' ∘ₗ p := by
      rw [← comp_assoc, ← hδj]
      rfl
    have h3 : d * k = 1 - j ∘ₗ p - k * d := eq_sub_of_add_eq hk
    have h4 : d * δ = -(δ * d) := eq_neg_of_add_eq_zero_left hdδ
    calc _ = d + δ + d * δ * k + δ * δ * k := by noncomm_ring
      _ = d + δ - δ * (d * k) := by rw [h4, hδ]; noncomm_ring
      _ = d + δ * k * d + δ * (j ∘ₗ p : Module.End R T) := by rw [h3]; noncomm_ring
      _ = _ := by rw [h2]; noncomm_ring
  have h5 : X ∘ₗ j = j := by
    have h6 : (1 + δ * k) ∘ₗ j = j := by
      have h7 : (δ * k) ∘ₗ j = 0 := by
        rw [Module.End.mul_eq_comp, comp_assoc, hkj, comp_zero]
      rw [add_comp, h7, add_zero]
      rfl
    calc X ∘ₗ j = X ∘ₗ (1 + δ * k) ∘ₗ j := by rw [h6]
      _ = (X * (1 + δ * k)) ∘ₗ j := rfl
      _ = j := by rw [altSum_mul hn]; rfl
  have h8 : X * (d + δ) = d * X + (X ∘ₗ j) ∘ₗ δ' ∘ₗ p ∘ₗ X := by
    calc X * (d + δ) = X * ((d + δ) * (1 + δ * k)) * X := by
          rw [mul_assoc, mul_assoc, mul_altSum hn, mul_one]
      _ = X * (1 + δ * k) * d * X + X * (j ∘ₗ δ' ∘ₗ p) * X := by rw [h1]; noncomm_ring
      _ = _ := by rw [altSum_mul hn, one_mul]; rfl
  calc (p ∘ₗ X) ∘ₗ (d + δ) = p ∘ₗ (X * (d + δ)) := rfl
    _ = (p ∘ₗ d) ∘ₗ X + (p ∘ₗ j) ∘ₗ δ' ∘ₗ p ∘ₗ X := by rw [h8, h5, comp_add]; rfl
    _ = _ := by rw [hpd, hpj, zero_comp, zero_add, id_comp]

/-- `p (1 + δ k)⁻¹ j = 1`. -/
theorem proj_inverse_incl (hpj : p ∘ₗ j = LinearMap.id) (hkj : k ∘ₗ j = 0) (hn : (δ * k) ^ m = 0) :
    (p ∘ₗ altSum (δ * k) m) ∘ₗ j = LinearMap.id := by
  have h1 : (δ * k) ∘ₗ j = 0 := by rw [Module.End.mul_eq_comp, comp_assoc, hkj, comp_zero]
  have h2 : (1 + δ * k) ∘ₗ j = j := by
    rw [add_comp, h1, add_zero]
    rfl
  calc _ = p ∘ₗ altSum (δ * k) m ∘ₗ (1 + δ * k) ∘ₗ j := by rw [h2]; rfl
    _ = p ∘ₗ (altSum (δ * k) m * (1 + δ * k)) ∘ₗ j := rfl
    _ = LinearMap.id := by rw [altSum_mul hn, ← hpj]; rfl

/-- The homotopy `p (1 + δ k)⁻¹ c (1 + q)⁻¹ j` with `q = d c + c d`; the inverses are the finite
sums `∑ i < m, (-δ k) ^ i` and `∑ i < n, (-q) ^ i`. -/
def zigzag (d δ k c : Module.End R T) (p : T →ₗ[R] E) (j : E →ₗ[R] T) (m n : ℕ) : Module.End R E :=
  p ∘ₗ altSum (δ * k) m ∘ₗ c ∘ₗ altSum (d * c + c * d) n ∘ₗ j

/-- **A double complex with two contractions.** If `d` contracts `T` onto `E` with the homotopy `k`,
and `δ` has the contracting homotopy `c`, then `zigzag d δ k c p j m n` is a contracting homotopy of
`(E, δ')`. The conditions `p k = 0` and `k k = 0` are not needed. -/
theorem zigzag_homotopy (hd : d * d = 0) (hδ : δ * δ = 0) (hdδ : d * δ + δ * d = 0)
    (hk : d * k + k * d = 1 - j ∘ₗ p) (hpj : p ∘ₗ j = LinearMap.id) (hpd : p ∘ₗ d = 0)
    (hdj : d ∘ₗ j = 0) (hδj : δ ∘ₗ j = j ∘ₗ δ') (hkj : k ∘ₗ j = 0) (hc : δ * c + c * δ = 1)
    (hm : (δ * k) ^ m = 0) (hn : (d * c + c * d) ^ n = 0) :
    δ' * zigzag d δ k c p j m n + zigzag d δ k c p j m n * δ' = 1 := by
  have hD : (d + δ) * (d + δ) = 0 := by
    calc _ = d * d + (d * δ + δ * d) + δ * δ := by noncomm_ring
      _ = 0 := by rw [hd, hδ, hdδ, add_zero, add_zero]
  have h1 := add_mul_add_mul_eq_one hD hc hn
  have h2 := proj_inverse_comp hδ hdδ hk hpj hpd hδj hkj hm
  have h3 := proj_inverse_incl (δ := δ) hpj hkj hm
  have h4 : (d + δ) ∘ₗ j = j ∘ₗ δ' := by rw [add_comp, hdj, zero_add, hδj]
  set P := p ∘ₗ altSum (δ * k) m
  set H := c * altSum (d * c + c * d) n
  have h5 : zigzag d δ k c p j m n = P ∘ₗ H ∘ₗ j := rfl
  calc _ = (δ' ∘ₗ P) ∘ₗ H ∘ₗ j + P ∘ₗ H ∘ₗ (j ∘ₗ δ') := by rw [h5]; rfl
    _ = P ∘ₗ ((d + δ) * H + H * (d + δ)) ∘ₗ j := by
        have h6 : ((d + δ) * H + H * (d + δ)) ∘ₗ j = ((d + δ) * H) ∘ₗ j + (H * (d + δ)) ∘ₗ j :=
          add_comp _ _ _
        rw [← h2, ← h4, h6]
        exact (comp_add (((d + δ) * H) ∘ₗ j) ((H * (d + δ)) ∘ₗ j) P).symm
    _ = 1 := by
        rw [h1]
        exact h3

end LinearMap

/-! ### An example -/

namespace DoubleContractionExample

open LinearMap

/-- The forms on an interval in the simplest model: `(a, b, w)` consists of the values `a`, `b` of a
function at the two ends and of the integral `w` of a form of degree 1. -/
abbrev A (R : Type*) := R × R × R

/-- The double complex of the covering of the interval by two copies `U₀`, `U₁` of itself. The
components are the forms on the interval, on `U₀`, on `U₁` and on `U₀ ∩ U₁`. -/
abbrev T (R : Type*) := A R × A R × A R × A R

/-- The cochains of the covering, with the empty simplex. -/
abbrev C (R : Type*) := R × R × R × R

variable (R : Type*) [CommRing R]

/-- The exterior derivative `(a, b, w) ↦ (0, 0, b - a)`. -/
def ext : A R →ₗ[R] A R where
  toFun x := (0, 0, x.2.1 - x.1)
  map_add' x y := by simp; ring
  map_smul' r x := by simp; ring

/-- The primitive that vanishes at the first end. -/
def prim₀ : A R →ₗ[R] A R where
  toFun x := (0, x.2.2, 0)
  map_add' x y := by simp
  map_smul' r x := by simp

/-- The primitive that vanishes at the second end. -/
def prim₁ : A R →ₗ[R] A R where
  toFun x := (-x.2.2, 0, 0)
  map_add' x y := by simp; ring
  map_smul' r x := by simp

/-- The product with the first function of the partition of unity: it is 1 at the first end. -/
def mul₀ : A R →ₗ[R] A R where
  toFun x := (x.1, 0, x.2.2)
  map_add' x y := by simp
  map_smul' r x := by simp

/-- The product with the second function of the partition of unity. -/
def mul₁ : A R →ₗ[R] A R where
  toFun x := (0, x.2.1, 0)
  map_add' x y := by simp
  map_smul' r x := by simp

/-- The exterior derivative, with the sign `(-1) ^ #I`. -/
def d : Module.End R (T R) where
  toFun x := (ext R x.1, -ext R x.2.1, -ext R x.2.2.1, ext R x.2.2.2)
  map_add' x y := by simp [add_comm]
  map_smul' r x := by simp

/-- The differential of the cochains. -/
def δ : Module.End R (T R) where
  toFun x := (0, x.1, x.1, x.2.2.1 - x.2.1)
  map_add' x y := by simp [add_sub_add_comm]
  map_smul' r x := by simp [smul_sub]

/-- The primitives, with the sign `(-1) ^ #I`. -/
def k : Module.End R (T R) where
  toFun x := (prim₀ R x.1, -prim₀ R x.2.1, -prim₁ R x.2.2.1, prim₀ R x.2.2.2)
  map_add' x y := by simp [add_comm]
  map_smul' r x := by simp

/-- The contraction from the partition of unity. -/
def c : Module.End R (T R) where
  toFun x := (mul₀ R x.2.1 + mul₁ R x.2.2.1, -mul₁ R x.2.2.2, mul₀ R x.2.2.2, 0)
  map_add' x y := by simp [add_add_add_comm, add_comm]
  map_smul' r x := by simp

/-- The values at the first end, for `U₁` at the second end. -/
def p : T R →ₗ[R] C R where
  toFun x := (x.1.1, x.2.1.1, x.2.2.1.2.1, x.2.2.2.1)
  map_add' x y := by simp
  map_smul' r x := by simp

/-- The constant functions. -/
def j : C R →ₗ[R] T R where
  toFun z := ((z.1, z.1, 0), (z.2.1, z.2.1, 0), (z.2.2.1, z.2.2.1, 0), (z.2.2.2, z.2.2.2, 0))
  map_add' x y := by simp
  map_smul' r x := by simp

/-- The differential of the cochains of the covering. -/
def δ' : Module.End R (C R) where
  toFun z := (0, z.1, z.1, z.2.2.1 - z.2.1)
  map_add' x y := by simp; ring
  map_smul' r x := by simp; ring

/-- The homotopy on the cochains, `K (z_∅, z₀, z₁, z₀₁) = (z₀, 0, z₀₁, 0)`. The value `z₀₁` comes
from the terms with `δ k` and with `q`: without them one obtains `(z₀, 0, 0, 0)`. -/
theorem zigzag_eq (z : C R) :
    zigzag (d R) (δ R) (k R) (c R) (p R) (j R) 2 2 z = (z.2.1, 0, z.2.2.2, 0) ∧
      p R (c R (j R z)) = (z.2.1, 0, 0, 0) := by
  constructor
  · simp [zigzag, Module.End.altSum, Finset.sum_range_succ, d, δ, k, c, p, j, ext, prim₀, prim₁,
      mul₀, mul₁]
  · simp [c, p, j, mul₀, mul₁]

/-- All hypotheses of `LinearMap.zigzag_homotopy` hold. -/
theorem zigzag_homotopy : δ' R * zigzag (d R) (δ R) (k R) (c R) (p R) (j R) 2 2 +
    zigzag (d R) (δ R) (k R) (c R) (p R) (j R) 2 2 * δ' R = 1 := by
  refine LinearMap.zigzag_homotopy ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    refine LinearMap.ext fun x => ?_
  · simp [d, ext]
  · simp [δ]
  · simp [d, δ, ext]
    ring
  · ext <;> simp [d, k, p, j, ext, prim₀, prim₁]
  · simp [p, j]
  · simp [p, d, ext]
  · simp [d, j, ext]
  · simp [δ, δ', j]
    rfl
  · simp [k, j, prim₀, prim₁]
  · simp [δ, c, mul₀, mul₁]
  · simp [δ, k, prim₀, prim₁, pow_two]
  · simp [d, c, ext, mul₀, mul₁, pow_two]

end DoubleContractionExample
