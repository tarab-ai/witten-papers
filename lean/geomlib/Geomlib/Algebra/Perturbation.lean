/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Algebra.HasDegree
import Mathlib.Algebra.Module.Projective
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NoncommRing

/-!
# The perturbation lemma

Let `T` be a module with an endomorphism `D` with `D * D = 0`. A *contraction* of `(T, D)` onto
`(E, d)` consists of linear maps `p : T → E`, `j : E → T` that commute with the differentials and
satisfy `p j = 1`, and of a homotopy `k` with `D k + k D = 1 - j p`, `k j = 0`, `p k = 0` and
`k k = 0`.
The perturbation lemma says: if `D + δ` is another differential on `T` and `1 + k δ` is invertible,
then there is a contraction of `(T, D + δ)` onto `E` with a new differential, and all maps are given
by formulas.

The sign of the homotopy is a convention. Here `D k + k D = 1 - j p`; other authors use
`h = -k`, so that `j p = 1 + D h + h D`, and then `1 + k δ` is `1 - h δ`. The conditions `k j = 0`,
`p k = 0` and `k k = 0` are a part of the definition here; for other authors they are the property
"special" of a deformation retract.

No grading is used in the proofs. A grading enters only as a property of the maps: with
`LinearMap.HasDegree` one reads off the degrees of the new maps from the formulas, see
`LinearMap.HasDegree.perturb`.

An example in which `k δ` is not zero, so that the new differential has a term from a zigzag, is
`MinimalModelExample.exists_isContraction_zigzag` in `Geomlib.Sheaves.LocalMapExamples`.

## Main definitions

* `LinearMap.IsContraction D d p j k`: the maps `p`, `j`, `k` form a contraction.
* `LinearMap.HasDegree 𝒱 𝒲 m f`: the map `f` sends the part of degree `q` to the part of degree
  `q + m`.
* `Module.End.Homology D`: the quotient `ker D / im D`.

## Main results

* `LinearMap.IsContraction.perturb`: the perturbation lemma. The new maps are `p Y'`, `Y j`, `Y k`
  and the new differential of `E` is `d + p δ Y j`, where `Y` is a left inverse of `1 + k δ` and
  `Y'` is a right inverse of `1 + δ k`.
* `LinearMap.IsContraction.perturb_of_pow_eq_zero`: the case in which `k δ` is nilpotent, where
  `Y = ∑ i < n, (-k δ) ^ i`.
* `LinearMap.isContraction_of_homotopy`: the conditions `k j = 0`, `p k = 0`, `k k = 0` can always
  be achieved.
* `LinearMap.exists_isContraction_homology`: over a field there is a contraction onto the homology,
  with `d = 0`; if `T` is graded and `D` has the degree `e`, the maps `p`, `j`, `k` can be chosen
  of degree `0`, `0`, `-e`.

## References

* M. Crainic, *On the perturbation lemma, and deformations*, arXiv:math/0403266, 2.4 and 3.2. The
  homotopy there is `h = -k`. In 2.4 the condition `p j = 1` is not needed; the case proved here is
  3.2, the perturbation of special deformation retracts.
-/

/-! ### Contractions -/

namespace LinearMap

variable {R T E : Type*} [Ring R] [AddCommGroup T] [Module R T] [AddCommGroup E] [Module R E]

/-- The maps `p : T → E`, `j : E → T` and `k : T → T` form a **contraction** of the module `T` with
the differential `D` onto the module `E` with the differential `d`. -/
structure IsContraction (D : Module.End R T) (d : Module.End R E) (p : T →ₗ[R] E) (j : E →ₗ[R] T)
    (k : Module.End R T) : Prop where
  mul_self : D * D = 0
  proj_comp_incl : p ∘ₗ j = LinearMap.id
  homotopy : D * k + k * D = 1 - j ∘ₗ p
  comp_incl : D ∘ₗ j = j ∘ₗ d
  proj_comp : p ∘ₗ D = d ∘ₗ p
  homotopy_comp_incl : k ∘ₗ j = 0
  proj_comp_homotopy : p ∘ₗ k = 0
  homotopy_mul_self : k * k = 0

/-- The identity is a contraction of a module with a differential onto itself. -/
theorem isContraction_id {D : Module.End R T} (hD : D * D = 0) :
    IsContraction D D LinearMap.id LinearMap.id 0 where
  mul_self := hD
  proj_comp_incl := rfl
  homotopy := by
    rw [mul_zero, zero_mul, add_zero]
    exact (sub_self _).symm
  comp_incl := rfl
  proj_comp := rfl
  homotopy_comp_incl := zero_comp _
  proj_comp_homotopy := comp_zero _
  homotopy_mul_self := mul_zero _

/-- A contraction onto the zero module is a homotopy between `1` and `0`. -/
theorem isContraction_zero_iff [Subsingleton E] {D k : Module.End R T} {d : Module.End R E}
    {p : T →ₗ[R] E} {j : E →ₗ[R] T} :
    IsContraction D d p j k ↔ D * D = 0 ∧ D * k + k * D = 1 ∧ k * k = 0 := by
  obtain rfl : p = 0 := Subsingleton.elim _ _
  have hj : j = 0 := by ext x; rw [Subsingleton.elim x 0, map_zero, map_zero]
  refine ⟨fun h => ⟨h.mul_self, by simpa using h.homotopy, h.homotopy_mul_self⟩, fun h => ?_⟩
  exact ⟨h.1, Subsingleton.elim _ _, by simpa using h.2.1, by simp [hj], by simp,
    by simp [hj], zero_comp _, h.2.2⟩

namespace IsContraction

variable {D : Module.End R T} {d : Module.End R E} {p : T →ₗ[R] E} {j : E →ₗ[R] T}
  {k : Module.End R T}

theorem proj_incl (h : IsContraction D d p j k) (x : E) : p (j x) = x :=
  LinearMap.congr_fun h.proj_comp_incl x

theorem homotopy_apply (h : IsContraction D d p j k) (x : T) :
    D (k x) + k (D x) = x - j (p x) :=
  LinearMap.congr_fun h.homotopy x

theorem homotopy_incl (h : IsContraction D d p j k) (x : E) : k (j x) = 0 :=
  LinearMap.congr_fun h.homotopy_comp_incl x

theorem proj_homotopy (h : IsContraction D d p j k) (x : T) : p (k x) = 0 :=
  LinearMap.congr_fun h.proj_comp_homotopy x

/-- The differential of the small complex is determined by the other maps. -/
theorem eq_comp (h : IsContraction D d p j k) : d = p ∘ₗ D ∘ₗ j := by
  rw [h.comp_incl, ← comp_assoc, h.proj_comp_incl, id_comp]

/-- The differential of the small complex has square `0`. -/
theorem mul_self_right (h : IsContraction D d p j k) : d * d = 0 := by
  have h1 : (p ∘ₗ D) ∘ₗ D ∘ₗ j = d * d := by
    rw [h.proj_comp, h.comp_incl]
    calc (d ∘ₗ p) ∘ₗ j ∘ₗ d = d ∘ₗ (p ∘ₗ j) ∘ₗ d := rfl
      _ = d * d := by rw [h.proj_comp_incl, id_comp]; rfl
  have h2 : (p ∘ₗ D) ∘ₗ D ∘ₗ j = p ∘ₗ (D * D) ∘ₗ j := rfl
  rw [← h1, h2, h.mul_self, zero_comp, comp_zero]

end IsContraction

/-! ### The perturbation lemma -/

section Ring

/- The part of the perturbation lemma that takes place in the ring of the endomorphisms of `T`. -/
variable {A : Type*} [Ring A] {D δ k q Y Y' : A}

private theorem left_mul_eq_mul_right (hY : Y * (1 + k * δ) = 1) (hY' : (1 + δ * k) * Y' = 1) :
    Y * k = k * Y' :=
  calc Y * k = Y * k * ((1 + δ * k) * Y') := by rw [hY', mul_one]
    _ = Y * (1 + k * δ) * k * Y' := by noncomm_ring
    _ = k * Y' := by rw [hY, one_mul]

private theorem left_eq (hY : Y * (1 + k * δ) = 1) : Y = 1 - Y * k * δ := by
  rw [eq_sub_iff_add_eq, ← hY]
  noncomm_ring

private theorem right_eq (hY : Y * (1 + k * δ) = 1) (hY' : (1 + δ * k) * Y' = 1) :
    Y' = 1 - δ * (Y * k) := by
  rw [left_mul_eq_mul_right hY hY', eq_sub_iff_add_eq, ← hY']
  noncomm_ring

private theorem perturbed_homotopy (hD : D * D = 0) (hDδ : (D + δ) * (D + δ) = 0)
    (h : D * k + k * D = 1 - q) (hY : Y * (1 + k * δ) = 1) (hY' : (1 + δ * k) * Y' = 1) :
    (D + δ) * (Y * k) + Y * k * (D + δ) = 1 - Y * q * Y' := by
  have h1 : D * δ + δ * D = -(δ * δ) := by
    rw [eq_neg_iff_add_eq_zero, ← hDδ]
    linear_combination (norm := noncomm_ring) -hD
  have h2 : (1 + k * δ) * (D + δ) * k + k * (D + δ) * (1 + δ * k) =
      (1 + k * δ) * (1 + δ * k) - q :=
    calc _ = (D * k + k * D) + δ * k + k * δ + k * (D * δ + δ * D) * k + 2 * (k * (δ * δ) * k) := by
          noncomm_ring
      _ = _ := by rw [h, h1]; noncomm_ring
  calc (D + δ) * (Y * k) + Y * k * (D + δ)
      = (Y * (1 + k * δ)) * (D + δ) * (k * Y') + Y * k * (D + δ) * ((1 + δ * k) * Y') := by
        rw [hY, hY', left_mul_eq_mul_right hY hY', one_mul, mul_one]
    _ = Y * ((1 + k * δ) * (D + δ) * k + k * (D + δ) * (1 + δ * k)) * Y' := by noncomm_ring
    _ = (Y * (1 + k * δ)) * ((1 + δ * k) * Y') - Y * q * Y' := by rw [h2]; noncomm_ring
    _ = 1 - Y * q * Y' := by rw [hY, hY', one_mul]

end Ring

namespace IsContraction

variable {D δ k Y Y' : Module.End R T} {d : Module.End R E} {p : T →ₗ[R] E} {j : E →ₗ[R] T}

/-- **The perturbation lemma.** Let `p`, `j`, `k` be a contraction of `(T, D)` onto `(E, d)` and let
`D + δ` be a differential. If `Y` is a left inverse of `1 + k δ` and `Y'` is a right inverse of
`1 + δ k`, then `p Y'`, `Y j`, `Y k` form a contraction of `(T, D + δ)` onto `E` with the
differential `d + p δ Y j`. -/
theorem perturb (h : IsContraction D d p j k) (hD : (D + δ) * (D + δ) = 0)
    (hY : Y * (1 + k * δ) = 1) (hY' : (1 + δ * k) * Y' = 1) :
    IsContraction (D + δ) (d + p ∘ₗ δ ∘ₗ Y ∘ₗ j) (p ∘ₗ Y') (Y ∘ₗ j) (Y * k) := by
  have hK := left_mul_eq_mul_right hY hY'
  -- the maps `Y j`, `p Y'` in terms of the new homotopy
  have hJ : Y ∘ₗ j = j - (Y * k) ∘ₗ δ ∘ₗ j := by
    conv_lhs => rw [left_eq hY]
    rfl
  have hP : p ∘ₗ Y' = p - p ∘ₗ δ ∘ₗ (Y * k) := by
    rw [right_eq hY hY', comp_sub]
    rfl
  have hKK : (Y * k) * (Y * k) = 0 := by
    calc Y * k * (Y * k) = Y * k * (k * Y') := by rw [← hK]
      _ = Y * (k * k) * Y' := by noncomm_ring
      _ = 0 := by rw [h.homotopy_mul_self, mul_zero, zero_mul]
  have hKj : (Y * k) ∘ₗ j = 0 := by
    rw [Module.End.mul_eq_comp, comp_assoc, h.homotopy_comp_incl, comp_zero]
  have hpK : p ∘ₗ (Y * k) = 0 := by
    rw [hK, Module.End.mul_eq_comp, ← comp_assoc, h.proj_comp_homotopy, zero_comp]
  have hKJ : (Y * k) ∘ₗ Y ∘ₗ j = 0 := by
    calc (Y * k) ∘ₗ Y ∘ₗ j = (Y * k) ∘ₗ j - (Y * k * (Y * k)) ∘ₗ δ ∘ₗ j := by
          rw [hJ, comp_sub]
          rfl
      _ = 0 := by rw [hKj, hKK, zero_comp, sub_zero]
  have hPK : (p ∘ₗ Y') ∘ₗ (Y * k) = 0 := by
    calc (p ∘ₗ Y') ∘ₗ (Y * k) = p ∘ₗ (Y * k) - (p ∘ₗ δ) ∘ₗ (Y * k * (Y * k)) := by
          rw [hP, sub_comp]
          rfl
      _ = 0 := by rw [hpK, hKK, comp_zero, sub_zero]
  have hPJ : (p ∘ₗ Y') ∘ₗ Y ∘ₗ j = LinearMap.id := by
    calc (p ∘ₗ Y') ∘ₗ Y ∘ₗ j
        = p ∘ₗ j - p ∘ₗ δ ∘ₗ (Y * k) ∘ₗ j - ((p ∘ₗ Y') ∘ₗ (Y * k)) ∘ₗ δ ∘ₗ j := by
          conv_lhs => rw [hJ, comp_sub, hP, sub_comp]
          rw [← hP]
          rfl
      _ = LinearMap.id := by
          rw [h.proj_comp_incl, hKj, hPK, comp_zero, comp_zero, zero_comp, sub_zero, sub_zero]
  have hom : (D + δ) * (Y * k) + Y * k * (D + δ) = 1 - (Y ∘ₗ j) ∘ₗ p ∘ₗ Y' :=
    perturbed_homotopy (q := j ∘ₗ p) h.mul_self hD h.homotopy hY hY'
  -- the projection commutes with the new differential
  have hcomm : (D + δ) * ((Y ∘ₗ j) ∘ₗ p ∘ₗ Y') = ((Y ∘ₗ j) ∘ₗ p ∘ₗ Y') * (D + δ) := by
    have h1 : (Y ∘ₗ j) ∘ₗ p ∘ₗ Y' = 1 - ((D + δ) * (Y * k) + Y * k * (D + δ)) := by
      rw [hom, sub_sub_cancel]
    rw [h1]
    linear_combination (norm := noncomm_ring) (Y * k) * hD - hD * (Y * k)
  have hPDK : (p ∘ₗ Y') ∘ₗ (D + δ) ∘ₗ (Y * k) = 0 := by
    calc (p ∘ₗ Y') ∘ₗ (D + δ) ∘ₗ (Y * k)
        = (p ∘ₗ Y') ∘ₗ ((D + δ) * (Y * k) + Y * k * (D + δ))
          - ((p ∘ₗ Y') ∘ₗ (Y * k)) ∘ₗ (D + δ) := by
          rw [comp_add]
          exact (add_sub_cancel_right _ _).symm
      _ = p ∘ₗ Y' - ((p ∘ₗ Y') ∘ₗ Y ∘ₗ j) ∘ₗ p ∘ₗ Y' := by
          rw [hom, hPK, zero_comp, sub_zero, comp_sub]
          rfl
      _ = 0 := by rw [hPJ, id_comp, sub_self]
  -- the new differential of `E`
  have hE : (p ∘ₗ Y') ∘ₗ (D + δ) ∘ₗ Y ∘ₗ j = d + p ∘ₗ δ ∘ₗ Y ∘ₗ j := by
    calc (p ∘ₗ Y') ∘ₗ (D + δ) ∘ₗ Y ∘ₗ j
        = (p ∘ₗ Y') ∘ₗ (D + δ) ∘ₗ j - ((p ∘ₗ Y') ∘ₗ (D + δ) ∘ₗ (Y * k)) ∘ₗ δ ∘ₗ j := by
          conv_lhs => rw [hJ, comp_sub, comp_sub]
          rfl
      _ = (p ∘ₗ D) ∘ₗ j + p ∘ₗ δ ∘ₗ (j - (Y * k) ∘ₗ δ ∘ₗ j) - p ∘ₗ δ ∘ₗ (Y * k) ∘ₗ D ∘ₗ j := by
          rw [hPDK, zero_comp, sub_zero, hP]
          ext x
          simp only [comp_apply, LinearMap.sub_apply, LinearMap.add_apply, map_add, map_sub]
          abel
      _ = d + p ∘ₗ δ ∘ₗ Y ∘ₗ j := by
          rw [← hJ, h.comp_incl, ← comp_assoc d j (Y * k), hKj, h.proj_comp, comp_assoc,
            h.proj_comp_incl, comp_id, zero_comp, comp_zero, comp_zero, sub_zero]
  refine ⟨hD, hPJ, hom, ?_, ?_, hKJ, hPK, hKK⟩
  · calc (D + δ) ∘ₗ Y ∘ₗ j = ((D + δ) * ((Y ∘ₗ j) ∘ₗ p ∘ₗ Y')) ∘ₗ Y ∘ₗ j := by
          rw [← comp_id ((D + δ) ∘ₗ Y ∘ₗ j), ← hPJ]
          rfl
      _ = (Y ∘ₗ j) ∘ₗ (p ∘ₗ Y') ∘ₗ (D + δ) ∘ₗ Y ∘ₗ j := by rw [hcomm]; rfl
      _ = _ := by rw [hE]
  · calc (p ∘ₗ Y') ∘ₗ (D + δ) = (p ∘ₗ Y') ∘ₗ (((Y ∘ₗ j) ∘ₗ p ∘ₗ Y') * (D + δ)) := by
          rw [← id_comp ((p ∘ₗ Y') ∘ₗ (D + δ)), ← hPJ]
          rfl
      _ = ((p ∘ₗ Y') ∘ₗ (D + δ) ∘ₗ Y ∘ₗ j) ∘ₗ p ∘ₗ Y' := by rw [← hcomm]; rfl
      _ = _ := by rw [hE]

/-- **The perturbation lemma** for a nilpotent `k δ`. The maps are finite sums. -/
theorem perturb_of_pow_eq_zero (h : IsContraction D d p j k) (hD : (D + δ) * (D + δ) = 0) {n : ℕ}
    (hn : (k * δ) ^ n = 0) :
    IsContraction (D + δ) (d + p ∘ₗ δ ∘ₗ (∑ i ∈ Finset.range n, (-(k * δ)) ^ i) ∘ₗ j)
      (p ∘ₗ ∑ i ∈ Finset.range (n + 1), (-(δ * k)) ^ i)
      ((∑ i ∈ Finset.range n, (-(k * δ)) ^ i) ∘ₗ j)
      ((∑ i ∈ Finset.range n, (-(k * δ)) ^ i) * k) := by
  refine h.perturb hD ?_ ?_
  · have h1 := geom_sum_mul_neg (-(k * δ)) n
    rwa [sub_neg_eq_add, neg_pow, hn, mul_zero, sub_zero] at h1
  · have h1 := mul_neg_geom_sum (-(δ * k)) (n + 1)
    have h2 : (δ * k) ^ (n + 1) = 0 := by
      rw [pow_succ, ← mul_assoc, mul_pow_mul, hn, mul_zero, zero_mul]
    rwa [sub_neg_eq_add, neg_pow, h2, mul_zero, sub_zero] at h1

end IsContraction

/-- **The degree of the new differential** in `LinearMap.IsContraction.perturb_of_pow_eq_zero`: if
the maps are homogeneous, with the degree `e` of the differentials and the degree `-e` of the
homotopy, the new differential has the degree `e`. -/
theorem HasDegree.perturb {Γ : Type*} [AddGroup Γ] {𝒯 : Γ → Submodule R T} {ℰ : Γ → Submodule R E}
    {e : Γ} {δ k : Module.End R T} {d : Module.End R E} {p : T →ₗ[R] E} {j : E →ₗ[R] T}
    (hd : HasDegree ℰ ℰ e d) (hδ : HasDegree 𝒯 𝒯 e δ) (hk : HasDegree 𝒯 𝒯 (-e) k)
    (hp : HasDegree 𝒯 ℰ 0 p) (hj : HasDegree ℰ 𝒯 0 j) (n : ℕ) :
    HasDegree ℰ ℰ e (d + p ∘ₗ δ ∘ₗ (∑ i ∈ Finset.range n, (-(k * δ)) ^ i) ∘ₗ j) := by
  have h1 := HasDegree.sum (s := Finset.range n) fun i _ =>
    (hk.mul hδ (add_neg_cancel e)).neg.pow_zero i
  exact hd.add (hp.comp' (hδ.comp' (h1.comp' hj (add_zero 0)) (zero_add e)) (add_zero e))

/-! ### Improving a homotopy -/

/-- If `k` is a homotopy between `1` and `j p`, then `k₁ D k₁` with `k₁ = (1 - j p) k (1 - j p)` is
one that satisfies also the three conditions `k j = 0`, `p k = 0` and `k k = 0`. -/
theorem isContraction_of_homotopy {D k : Module.End R T} {d : Module.End R E} {p : T →ₗ[R] E}
    {j : E →ₗ[R] T} (hD : D * D = 0) (hpj : p ∘ₗ j = LinearMap.id)
    (h : D * k + k * D = 1 - j ∘ₗ p) (hDj : D ∘ₗ j = j ∘ₗ d) (hpD : p ∘ₗ D = d ∘ₗ p) :
    IsContraction D d p j
      ((1 - j ∘ₗ p) * k * (1 - j ∘ₗ p) * D * ((1 - j ∘ₗ p) * k * (1 - j ∘ₗ p))) := by
  -- the projection `q = 1 - j p`
  obtain ⟨q, hq⟩ : ∃ q : Module.End R T, q = 1 - j ∘ₗ p := ⟨_, rfl⟩
  have hqj : q ∘ₗ j = 0 := by
    rw [hq, sub_comp, comp_assoc, hpj, comp_id]
    exact sub_self _
  have hpq : p ∘ₗ q = 0 := by
    rw [hq, comp_sub, ← comp_assoc, hpj, id_comp]
    exact sub_self _
  have hqq : q * q = q := by
    have h1 : q * q = q - (q ∘ₗ j) ∘ₗ p := by
      conv_lhs => rw [hq, mul_sub, mul_one, ← hq]
      rfl
    rw [h1, hqj, zero_comp, sub_zero]
  have hqD : D * q = q * D := by
    have h1 : D * j ∘ₗ p = j ∘ₗ p * D := by
      calc D * j ∘ₗ p = (D ∘ₗ j) ∘ₗ p := rfl
        _ = j ∘ₗ p ∘ₗ D := by rw [hDj, hpD]; rfl
        _ = j ∘ₗ p * D := rfl
    rw [hq, mul_sub, sub_mul, mul_one, one_mul, h1]
  rw [← hq] at h ⊢
  -- the first change
  obtain ⟨k₁, hk₁⟩ : ∃ k₁ : Module.End R T, k₁ = q * k * q := ⟨_, rfl⟩
  have h1 : D * k₁ + k₁ * D = q := by
    calc D * k₁ + k₁ * D = q * (D * k + k * D) * q := by
          rw [hk₁]
          linear_combination (norm := noncomm_ring) hqD * (k * q) - (q * k) * hqD
      _ = q := by rw [h, hqq, hqq]
  have hq1 : q * k₁ = k₁ := by rw [hk₁, ← mul_assoc, ← mul_assoc, hqq]
  have h1q : k₁ * q = k₁ := by rw [hk₁, mul_assoc, hqq]
  have hk₁D : k₁ * D = q - D * k₁ := eq_sub_of_add_eq' h1
  have hkj : k₁ ∘ₗ j = 0 := by
    rw [← h1q, Module.End.mul_eq_comp, comp_assoc, hqj, comp_zero]
  have hpk : p ∘ₗ k₁ = 0 := by
    rw [← hq1, Module.End.mul_eq_comp, ← comp_assoc, hpq, zero_comp]
  have hcomm : D * (k₁ * k₁) = k₁ * k₁ * D := by
    linear_combination (norm := noncomm_ring) h1 * k₁ - k₁ * h1 + hq1 - h1q
  rw [← hk₁]
  refine ⟨hD, hpj, ?_, hDj, hpD, ?_, ?_, ?_⟩
  · have h2 : D * (k₁ * D * k₁) = D * k₁ := by
      rw [hk₁D, sub_mul, hq1, mul_sub, ← mul_assoc, ← mul_assoc, hD, zero_mul, zero_mul, sub_zero]
    have h3 : k₁ * D * k₁ * D = k₁ * D := by
      rw [mul_assoc k₁ D k₁, eq_sub_of_add_eq h1, mul_sub, h1q, sub_mul, ← mul_assoc,
        mul_assoc (k₁ * k₁), hD, mul_zero, sub_zero]
    rw [h2, h3, h1, hq]
  · rw [Module.End.mul_eq_comp, comp_assoc, hkj, comp_zero]
  · rw [mul_assoc, Module.End.mul_eq_comp, ← comp_assoc, hpk, zero_comp]
  · calc k₁ * D * k₁ * (k₁ * D * k₁) = k₁ * (D * (k₁ * k₁)) * D * k₁ := by noncomm_ring
      _ = k₁ * (k₁ * k₁) * (D * D) * k₁ := by rw [hcomm]; noncomm_ring
      _ = 0 := by rw [hD, mul_zero, zero_mul]

/-- If the maps in `LinearMap.isContraction_of_homotopy` are homogeneous, the new homotopy has the
same degree as the old one. -/
theorem HasDegree.homotopy {Γ : Type*} [AddGroup Γ] {𝒯 : Γ → Submodule R T} {ℰ : Γ → Submodule R E}
    {e : Γ} {D k : Module.End R T} {p : T →ₗ[R] E} {j : E →ₗ[R] T} (hD : HasDegree 𝒯 𝒯 e D)
    (hk : HasDegree 𝒯 𝒯 (-e) k) (hp : HasDegree 𝒯 ℰ 0 p) (hj : HasDegree ℰ 𝒯 0 j) :
    HasDegree 𝒯 𝒯 (-e)
      ((1 - j ∘ₗ p) * k * (1 - j ∘ₗ p) * D * ((1 - j ∘ₗ p) * k * (1 - j ∘ₗ p))) := by
  have hq : HasDegree 𝒯 𝒯 0 (1 - j ∘ₗ p) := HasDegree.one.sub (hj.comp' hp (add_zero 0))
  have h1 : HasDegree 𝒯 𝒯 (-e) ((1 - j ∘ₗ p) * k * (1 - j ∘ₗ p)) :=
    (hq.mul hk (add_zero _)).mul hq (zero_add _)
  exact (h1.mul hD (add_neg_cancel e)).mul h1 (add_zero _)

end LinearMap

/-! ### Contractions onto the homology -/

namespace Module.End

variable {R T : Type*} [Ring R] [AddCommGroup T] [Module R T] {D k : Module.End R T}

/-- The **homology** of an endomorphism `D`: the kernel of `D` modulo the image of `D`. (The
definition is used only if `D * D = 0`, so that the image is contained in the kernel.) -/
abbrev Homology (D : Module.End R T) : Type _ :=
  LinearMap.ker D ⧸ (LinearMap.range D).submoduleOf (LinearMap.ker D)

/-- The class of an element of the kernel. -/
abbrev Homology.mk (D : Module.End R T) : LinearMap.ker D →ₗ[R] Homology D :=
  ((LinearMap.range D).submoduleOf (LinearMap.ker D)).mkQ

theorem Homology.mk_eq_zero_iff {x : LinearMap.ker D} : Homology.mk D x = 0 ↔ ∃ y, D y = x := by
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  rfl

/-- The part of degree `q` of the homology: the classes of the elements of degree `q` of the
kernel. -/
def homologyGrading {Γ : Type*} (𝒯 : Γ → Submodule R T) (D : Module.End R T) (q : Γ) :
    Submodule R (Homology D) :=
  ((𝒯 q).comap (LinearMap.ker D).subtype).map (Homology.mk D)

theorem mem_homologyGrading_iff {Γ : Type*} {𝒯 : Γ → Submodule R T} {q : Γ} {x : Homology D} :
    x ∈ homologyGrading 𝒯 D q ↔ ∃ y : LinearMap.ker D, (y : T) ∈ 𝒯 q ∧ Homology.mk D y = x :=
  Iff.rfl

end Module.End

namespace LinearMap

open Module.End (Homology homologyGrading)

section Splitting

variable {R T : Type*} [Ring R] [AddCommGroup T] [Module R T] {D k : Module.End R T}

/-- A homogeneous map `k` with `D k D = D` gives a contraction of `(T, D)` onto the homology with
the differential `0`, by homogeneous maps. The projection sends every element of the kernel of `D`
to its class. -/
theorem HasDegree.exists_isContraction_homology_of_mul_mul_eq {Γ : Type*} [AddGroup Γ]
    {𝒯 : Γ → Submodule R T} {e : Γ} (h : HasDegree 𝒯 𝒯 e D) (h' : HasDegree 𝒯 𝒯 (-e) k)
    (hD : D * D = 0) (hk : D * k * D = D) :
    ∃ (p : T →ₗ[R] Homology D) (j : Homology D →ₗ[R] T) (k' : Module.End R T),
      IsContraction D 0 p j k' ∧ (∀ x : ker D, p x = Homology.mk D x) ∧
        HasDegree 𝒯 (homologyGrading 𝒯 D) 0 p ∧ HasDegree (homologyGrading 𝒯 D) 𝒯 0 j ∧
          HasDegree 𝒯 𝒯 (-e) k' := by
  -- change `k` such that also `k D k = k` and `k k = 0`
  obtain ⟨k₂, h₂, hD₂, h₂₂, h₂'⟩ : ∃ k₂ : Module.End R T, k₂ * D * k₂ = k₂ ∧ D * k₂ * D = D ∧
      k₂ * k₂ = 0 ∧ HasDegree 𝒯 𝒯 (-e) k₂ := by
    obtain ⟨k₁, hk₁⟩ : ∃ k₁ : Module.End R T, k₁ = k * D * k := ⟨_, rfl⟩
    have h1 : k₁ * D * k₁ = k₁ := by
      calc k₁ * D * k₁ = k * (D * k * D) * k * D * k := by rw [hk₁]; noncomm_ring
        _ = k * D * k * D * k := by rw [hk]
        _ = k * (D * k * D) * k := by noncomm_ring
        _ = k₁ := by rw [hk, hk₁]
    have h2 : D * k₁ * D = D := by
      calc D * k₁ * D = D * k * D * k * D := by rw [hk₁]; noncomm_ring
        _ = D := by rw [hk, hk]
    have h3 : k₁ * D * (D * k₁) = 0 := by
      rw [mul_assoc, ← mul_assoc D, hD, zero_mul, mul_zero]
    refine ⟨k₁ - D * k₁ * k₁, ?_, ?_, ?_, ?_⟩
    · calc (k₁ - D * k₁ * k₁) * D * (k₁ - D * k₁ * k₁)
          = k₁ * D * k₁ - k₁ * D * (D * k₁) * k₁ - D * k₁ * (k₁ * D * k₁)
            + D * k₁ * (k₁ * D * (D * k₁)) * k₁ := by noncomm_ring
        _ = k₁ - D * k₁ * k₁ := by rw [h1, h3]; noncomm_ring
    · calc D * (k₁ - D * k₁ * k₁) * D = D * k₁ * D - D * D * k₁ * k₁ * D := by noncomm_ring
        _ = D := by rw [h2, hD]; noncomm_ring
    · calc (k₁ - D * k₁ * k₁) * (k₁ - D * k₁ * k₁)
          = k₁ * k₁ - k₁ * D * k₁ * k₁ - D * k₁ * k₁ * k₁
            + D * k₁ * (k₁ * D * k₁) * k₁ := by noncomm_ring
        _ = 0 := by rw [h1]; noncomm_ring
    · have h4 : HasDegree 𝒯 𝒯 (-e) k₁ :=
        hk₁ ▸ (h'.mul (h.mul h' (neg_add_cancel e)) (zero_add _) : HasDegree 𝒯 𝒯 (-e) (k * (D * k)))
      exact h4.sub ((h.mul h4 (neg_add_cancel e)).mul h4 (add_zero _))
  -- the projection onto a complement of the image of `D` in the kernel
  obtain ⟨π, hπ⟩ : ∃ π : Module.End R T, π = 1 - (D * k₂ + k₂ * D) := ⟨_, rfl⟩
  have hDπ : D * π = 0 := by
    calc D * π = D - D * D * k₂ - D * k₂ * D := by rw [hπ]; noncomm_ring
      _ = 0 := by rw [hD, hD₂]; noncomm_ring
  have hπD : π * D = 0 := by
    calc π * D = D - D * k₂ * D - k₂ * (D * D) := by rw [hπ]; noncomm_ring
      _ = 0 := by rw [hD, hD₂]; noncomm_ring
  have hkπ : k₂ * π = 0 := by
    calc k₂ * π = k₂ - k₂ * D * k₂ - k₂ * k₂ * D := by rw [hπ]; noncomm_ring
      _ = 0 := by rw [h₂, h₂₂]; noncomm_ring
  have hπk : π * k₂ = 0 := by
    calc π * k₂ = k₂ - D * (k₂ * k₂) - k₂ * D * k₂ := by rw [hπ]; noncomm_ring
      _ = 0 := by rw [h₂, h₂₂]; noncomm_ring
  have hππ : π * π = π := by
    calc π * π = π * (1 - (D * k₂ + k₂ * D)) := by rw [← hπ]
      _ = π - π * D * k₂ - π * k₂ * D := by noncomm_ring
      _ = π := by rw [hπD, hπk]; noncomm_ring
  have hmem (x : T) : π x ∈ ker D := LinearMap.congr_fun hDπ x
  have hker (x : T) (hx : x ∈ ker D) : π x = x - D (k₂ x) := by
    have h1 : k₂ (D x) = 0 := by rw [mem_ker.1 hx, map_zero]
    calc π x = x - (D (k₂ x) + k₂ (D x)) := by rw [hπ]; rfl
      _ = _ := by rw [h1, add_zero]
  let p : T →ₗ[R] Homology D := Homology.mk D ∘ₗ π.codRestrict (ker D) hmem
  let j : Homology D →ₗ[R] T := ((range D).submoduleOf (ker D)).liftQ (π ∘ₗ (ker D).subtype) (by
    rintro x ⟨y, hy⟩
    rw [mem_ker, comp_apply, ← hy]
    exact LinearMap.congr_fun hπD y)
  have hp (x : ker D) : p x = Homology.mk D x := by
    rw [← sub_eq_zero, comp_apply, ← map_sub, Homology.mk_eq_zero_iff]
    refine ⟨-k₂ x, ?_⟩
    rw [map_neg, Submodule.coe_sub, codRestrict_apply, hker x x.2]
    abel
  have hj (x : ker D) : j (Homology.mk D x) = π x := rfl
  have hjp : j ∘ₗ p = π := LinearMap.ext fun x => LinearMap.congr_fun hππ x
  refine ⟨p, j, k₂, ⟨hD, ?_, ?_, ?_, ?_, ?_, ?_, h₂₂⟩, hp, ?_⟩
  · refine LinearMap.ext fun y => ?_
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ y
    have h1 : p (π x) = Homology.mk D ⟨π x, hmem x⟩ := hp ⟨π x, hmem x⟩
    rw [comp_apply, hj, h1, id_apply, ← sub_eq_zero, ← map_sub, Homology.mk_eq_zero_iff]
    refine ⟨-k₂ x, ?_⟩
    change D (-k₂ x) = π x - x
    rw [map_neg, hker x x.2]
    abel
  · rw [hjp, hπ, sub_sub_cancel]
  · refine LinearMap.ext fun y => ?_
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ y
    exact (LinearMap.congr_fun hDπ x).trans (map_zero j).symm
  · refine LinearMap.ext fun x => ?_
    have h1 : π (D x) = 0 := LinearMap.congr_fun hπD x
    rw [zero_comp, comp_apply, comp_apply, LinearMap.zero_apply, Homology.mk_eq_zero_iff]
    exact ⟨0, by rw [map_zero, codRestrict_apply, h1]⟩
  · refine LinearMap.ext fun y => ?_
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ y
    exact LinearMap.congr_fun hkπ x
  · refine LinearMap.ext fun x => ?_
    have h1 : π (k₂ x) = 0 := LinearMap.congr_fun hπk x
    rw [comp_apply, comp_apply, LinearMap.zero_apply, Homology.mk_eq_zero_iff]
    exact ⟨0, by rw [map_zero, codRestrict_apply, h1]⟩
  · have hπ' : HasDegree 𝒯 𝒯 0 π := hπ ▸ HasDegree.one.sub
      ((h.mul h₂' (neg_add_cancel e)).add (h₂'.mul h (add_neg_cancel e)))
    refine ⟨fun q x hx => ?_, fun q y hy => ?_, h₂'⟩
    · exact ⟨⟨π x, hmem x⟩, hπ' q x hx, rfl⟩
    · obtain ⟨x, hx, rfl⟩ := hy
      exact hπ' q x hx

/-- A map `k` with `D k D = D` gives a contraction of `(T, D)` onto the homology with the
differential `0`. The projection sends every element of the kernel of `D` to its class. -/
theorem exists_isContraction_homology_of_mul_mul_eq (hD : D * D = 0) (hk : D * k * D = D) :
    ∃ (p : T →ₗ[R] Homology D) (j : Homology D →ₗ[R] T) (k' : Module.End R T),
      IsContraction D 0 p j k' ∧ ∀ x : ker D, p x = Homology.mk D x := by
  have h (e : Unit) (f : Module.End R T) :
      HasDegree (fun _ : Unit => (⊤ : Submodule R T)) (fun _ => ⊤) e f :=
    fun _ _ _ => Submodule.mem_top
  obtain ⟨p, j, k', h1, h2, -⟩ :=
    (h 0 D).exists_isContraction_homology_of_mul_mul_eq (h _ k) hD hk
  exact ⟨p, j, k', h1, h2⟩

end Splitting

section Field

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

/-- Over a field every endomorphism `D` has a generalized inverse `k`, `D k D = D`. -/
theorem exists_mul_mul_eq (D : Module.End F V) : ∃ k : Module.End F V, D * k * D = D := by
  obtain ⟨s, hs⟩ := D.rangeRestrict.exists_rightInverse_of_surjective D.range_rangeRestrict
  obtain ⟨r, hr⟩ := (range D).subtype.exists_leftInverse_of_injective (range D).ker_subtype
  refine ⟨s ∘ₗ r, LinearMap.ext fun x => ?_⟩
  have h1 : r (D x) = D.rangeRestrict x := LinearMap.congr_fun hr (D.rangeRestrict x)
  have h2 : D.rangeRestrict (s (D.rangeRestrict x)) = D.rangeRestrict x :=
    LinearMap.congr_fun hs (D.rangeRestrict x)
  calc D (s (r (D x))) = D (s (D.rangeRestrict x)) := by rw [h1]
    _ = D x := congrArg Subtype.val h2

/-- Over a field a homogeneous endomorphism `D` of a graded vector space has a homogeneous
generalized inverse. -/
theorem HasDegree.exists_mul_mul_eq {Γ : Type*} [DecidableEq Γ] [AddGroup Γ]
    {𝒱 : Γ → Submodule F V} (h𝒱 : DirectSum.IsInternal 𝒱) {e : Γ} {D : Module.End F V}
    (hD : HasDegree 𝒱 𝒱 e D) :
    ∃ k : Module.End F V, D * k * D = D ∧ HasDegree 𝒱 𝒱 (-e) k := by
  obtain ⟨k, hk⟩ := LinearMap.exists_mul_mul_eq D
  let := h𝒱.chooseDecomposition
  refine ⟨degreePart 𝒱 𝒱 (-e) k, ?_, hasDegree_degreePart 𝒱 𝒱 (-e) k⟩
  have h1 : degreePart 𝒱 𝒱 e (D ∘ₗ k ∘ₗ D) = D ∘ₗ degreePart 𝒱 𝒱 (-e) k ∘ₗ D := by
    rw [hD.degreePart_comp_left (k ∘ₗ D) (zero_add e),
      hD.degreePart_comp_right k (add_neg_cancel e)]
  have h2 : D ∘ₗ k ∘ₗ D = D := hk
  rw [h2, hD.degreePart_eq] at h1
  exact h1.symm

/-- **Contraction onto the homology.** Over a field every vector space with a differential `D` has a
contraction onto the homology of `D` with the differential `0`. The projection sends every element
of the kernel of `D` to its class. -/
theorem exists_isContraction_homology {D : Module.End F V} (hD : D * D = 0) :
    ∃ (p : V →ₗ[F] Homology D) (j : Homology D →ₗ[F] V) (k : Module.End F V),
      IsContraction D 0 p j k ∧ ∀ x : ker D, p x = Homology.mk D x := by
  obtain ⟨k, hk⟩ := exists_mul_mul_eq D
  exact exists_isContraction_homology_of_mul_mul_eq hD hk

/-- **Contraction onto the homology**, for a graded vector space with a differential of degree `e`:
the maps `p`, `j`, `k` can be chosen of degree `0`, `0`, `-e`. -/
theorem HasDegree.exists_isContraction_homology {Γ : Type*} [DecidableEq Γ] [AddGroup Γ]
    {𝒱 : Γ → Submodule F V} (h𝒱 : DirectSum.IsInternal 𝒱) {e : Γ} {D : Module.End F V}
    (hD : HasDegree 𝒱 𝒱 e D) (hDD : D * D = 0) :
    ∃ (p : V →ₗ[F] Homology D) (j : Homology D →ₗ[F] V) (k : Module.End F V),
      IsContraction D 0 p j k ∧ (∀ x : ker D, p x = Homology.mk D x) ∧
        HasDegree 𝒱 (homologyGrading 𝒱 D) 0 p ∧ HasDegree (homologyGrading 𝒱 D) 𝒱 0 j ∧
          HasDegree 𝒱 𝒱 (-e) k := by
  obtain ⟨k, hk, hk'⟩ := hD.exists_mul_mul_eq h𝒱
  exact hD.exists_isContraction_homology_of_mul_mul_eq hk' hDD hk

/-- The homology of a homogeneous differential of a graded vector space is graded. -/
theorem HasDegree.isInternal_homologyGrading {Γ : Type*} [DecidableEq Γ] [AddGroup Γ]
    {𝒱 : Γ → Submodule F V} (h𝒱 : DirectSum.IsInternal 𝒱) {e : Γ} {D : Module.End F V}
    (hD : HasDegree 𝒱 𝒱 e D) (hDD : D * D = 0) :
    DirectSum.IsInternal (homologyGrading 𝒱 D) := by
  obtain ⟨p, j, k, h, -, hp, hj, -⟩ := hD.exists_isContraction_homology h𝒱 hDD
  exact hp.isInternal_of_comp_eq_id hj h.proj_comp_incl h𝒱

end Field

end LinearMap

/-! ### An example -/

namespace PerturbationExample

open LinearMap

/-- The free module with the basis `x`, `y`, `z` and the differential `x ↦ y`. -/
def D : Module.End ℤ (Fin 3 → ℤ) := Matrix.toLin' !![0, 0, 0; 1, 0, 0; 0, 0, 0]

/-- The perturbation `x ↦ z` of the differential. -/
def δ : Module.End ℤ (Fin 3 → ℤ) := Matrix.toLin' !![0, 0, 0; 0, 0, 0; 1, 0, 0]

/-- The homotopy `y ↦ x`. -/
def k : Module.End ℤ (Fin 3 → ℤ) := Matrix.toLin' !![0, 1, 0; 0, 0, 0; 0, 0, 0]

/-- The projection to the coefficient of `z`. -/
def p : (Fin 3 → ℤ) →ₗ[ℤ] ℤ := LinearMap.proj 2

/-- The inclusion `1 ↦ z`. -/
def j : ℤ →ₗ[ℤ] (Fin 3 → ℤ) := LinearMap.toSpanSingleton ℤ _ ![0, 0, 1]

theorem D_apply (v : Fin 3 → ℤ) : D v = ![0, v 0, 0] := by
  ext i; fin_cases i <;> simp [D, Matrix.vecHead, Matrix.vecTail]

theorem δ_apply (v : Fin 3 → ℤ) : δ v = ![0, 0, v 0] := by
  ext i; fin_cases i <;> simp [δ, Matrix.vecHead, Matrix.vecTail]

theorem k_apply (v : Fin 3 → ℤ) : k v = ![v 1, 0, 0] := by
  ext i; fin_cases i <;> simp [k, Matrix.vecHead, Matrix.vecTail]

theorem p_apply (v : Fin 3 → ℤ) : p v = v 2 := rfl

theorem j_apply (n : ℤ) : j n = ![0, 0, n] := by
  ext i; fin_cases i <;> simp [j]

theorem isContraction : IsContraction D 0 p j k := by
  constructor <;> refine LinearMap.ext fun v => ?_ <;>
    first
      | (ext i; fin_cases i <;> simp [D_apply, k_apply, p_apply, j_apply])
      | simp [D_apply, k_apply, p_apply, j_apply]

theorem perturbed_mul_self : (D + δ) * (D + δ) = 0 := by
  refine LinearMap.ext fun v => ?_
  ext i; fin_cases i <;> simp [D_apply, δ_apply]

theorem k_mul_δ : k * δ = 0 := by
  refine LinearMap.ext fun v => ?_
  ext i; fin_cases i <;> simp [k_apply, δ_apply]

/-- The perturbation lemma for the differential `x ↦ y + z`. The new projection sends `y` to `-1`
and `z` to `1`, so it vanishes on `y + z`. -/
theorem isContraction_perturbed :
    IsContraction (D + δ) 0 (p - LinearMap.proj 1) j k := by
  have h := isContraction.perturb_of_pow_eq_zero perturbed_mul_self (n := 1)
    (by rw [pow_one, k_mul_δ])
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, _root_.pow_zero, pow_one, zero_add] at h
  convert h using 1
  · refine LinearMap.ext fun n => ?_
    simp [p_apply, δ_apply, j_apply]
  · refine LinearMap.ext fun v => ?_
    simp [p_apply, δ_apply, k_apply, sub_eq_add_neg]
    rfl

/-- The homotopy `y ↦ x`, `z ↦ y`, which satisfies neither `k j = 0` nor `k k = 0`. -/
def k' : Module.End ℤ (Fin 3 → ℤ) := Matrix.toLin' !![0, 1, 0; 0, 0, 1; 0, 0, 0]

theorem k'_apply (v : Fin 3 → ℤ) : k' v = ![v 1, v 2, 0] := by
  ext i; fin_cases i <;> simp [k', Matrix.vecHead, Matrix.vecTail]

theorem k'_j_ne_zero : k' ∘ₗ j ≠ 0 := fun h => by
  have h1 := congrFun (LinearMap.congr_fun h 1) 1
  simp [k'_apply, j_apply] at h1

/-- The improvement of the homotopy `k'` by `LinearMap.isContraction_of_homotopy`. -/
theorem isContraction_improved : IsContraction D 0 p j
    ((1 - j ∘ₗ p) * k' * (1 - j ∘ₗ p) * D * ((1 - j ∘ₗ p) * k' * (1 - j ∘ₗ p))) := by
  refine isContraction_of_homotopy isContraction.mul_self isContraction.proj_comp_incl ?_
    isContraction.comp_incl isContraction.proj_comp
  refine LinearMap.ext fun v => ?_
  ext i; fin_cases i <;> simp [D_apply, k'_apply, p_apply, j_apply]

/-- The grading with `x`, `y`, `z` in the degrees `0`, `1`, `2`. -/
def grading (q : ℤ) : Submodule ℤ (Fin 3 → ℤ) where
  carrier := {v | ∀ i : Fin 3, (i : ℤ) ≠ q → v i = 0}
  add_mem' ha hb i hi := by rw [Pi.add_apply, ha i hi, hb i hi, add_zero]
  zero_mem' _ _ := rfl
  smul_mem' c v hv i hi := by rw [Pi.smul_apply, hv i hi, smul_zero]

/-- The improved homotopy has the same degree `-1` as `k'`. -/
theorem hasDegree_improved : HasDegree grading grading (-1)
    ((1 - j ∘ₗ p) * k' * (1 - j ∘ₗ p) * D * ((1 - j ∘ₗ p) * k' * (1 - j ∘ₗ p))) := by
  refine HasDegree.homotopy (ℰ := fun q => (grading q).map p) (e := 1)
    (fun q v hv i hi => ?_) (fun q v hv i hi => ?_)
    (fun q v hv => ⟨v, by rwa [add_zero], rfl⟩) ?_
  · rw [D_apply]
    fin_cases i
    · rfl
    · exact hv 0 fun h => hi (by simp [← h])
    · rfl
  · rw [k'_apply]
    fin_cases i
    · exact hv 1 fun h => hi (by simp [← h])
    · exact hv 2 fun h => hi (by simp [← h])
    · rfl
  · rintro q _ ⟨v, hv, rfl⟩ i hi
    rw [j_apply]
    fin_cases i
    · rfl
    · rfl
    · exact hv 2 fun h => hi (by simp [← h])

end PerturbationExample
