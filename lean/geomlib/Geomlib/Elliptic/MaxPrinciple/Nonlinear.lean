/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Elliptic.MaxPrinciple.Strong
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Maximum principles for nonlinear operators of second order

A nonlinear operator is given by a function `F x (r, p, B)` of the point `x` and of the *second jet*
`(u x, D u x, D² u x)`; its value at `u` is `F x (secondJet u x)`.

## Main results

* `SecondOrderOp.comparison_of_strict`: comparison for a degenerate elliptic `F`, with a
  strict inequality; `F` need not be differentiable.
* `SecondOrderOp.exists_app_sub_eq`: the difference `F[u] - F[v]` is `L (u - v)` for a linear
  operator `L`, whose coefficients at `x` are the partial derivatives of `F x` at one point of the
  segment between the jets. This uses the mean value theorem and no integrals; the coefficients of
  `L` need not be continuous, which the maximum principles for linear operators allow.
* `SecondOrderOp.app_jetMean_sub`: the same with the mean of the derivatives over the segment, whose
  coefficients are regular when `F`, `u` and `v` are.
* `le_of_nonlinear_le`, `eqOn_of_nonlinear_eq`, `eqOn_of_nonlinear_touch`, `hopf_nonlinear`:
  comparison, uniqueness, the strong comparison principle and Hopf's lemma for nonlinear operators.
* `le_of_nonlinear_le_of_locally`, `eqOn_of_nonlinear_eq_of_locally`: comparison and uniqueness if
  the operator is only locally uniformly elliptic along `u` and `v`.
* `exists_norm_sub_norm_eq`: `‖p‖ - ‖q‖ = (p - q) b` with `‖b‖ ≤ 1`, so that equations which contain
  `‖D u‖` are linear for differences as well.

## References

* [D. Gilbarg, N. Trudinger, *Elliptic Partial Differential Equations of Second Order*],
  Sections 10.1 and 17.1.
-/

open Filter Set Metric MeasureTheory
open EllipticFunctional (innerBilin innerBilin_apply)
open scoped Topology InnerProductSpace

/-! ### Jets -/

namespace SecondOrderOp

section Jets

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The space of second jets `(r, p, B)` of real functions on `E`. -/
def SecondJet (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] : Type _ :=
  ℝ × (E →L[ℝ] ℝ) × (E →L[ℝ] E →L[ℝ] ℝ)

noncomputable instance : NormedAddCommGroup (SecondJet E) :=
  inferInstanceAs (NormedAddCommGroup (ℝ × (E →L[ℝ] ℝ) × (E →L[ℝ] E →L[ℝ] ℝ)))

noncomputable instance : NormedSpace ℝ (SecondJet E) :=
  inferInstanceAs (NormedSpace ℝ (ℝ × (E →L[ℝ] ℝ) × (E →L[ℝ] E →L[ℝ] ℝ)))

namespace SecondJet

/-- The jets `(r, 0, 0)`. -/
noncomputable def inl₀ : ℝ →L[ℝ] SecondJet E :=
  ContinuousLinearMap.inl ℝ ℝ ((E →L[ℝ] ℝ) × (E →L[ℝ] E →L[ℝ] ℝ))

/-- The jets `(0, p, 0)`. -/
noncomputable def inl₁ : (E →L[ℝ] ℝ) →L[ℝ] SecondJet E :=
  (ContinuousLinearMap.inr ℝ ℝ ((E →L[ℝ] ℝ) × (E →L[ℝ] E →L[ℝ] ℝ))).comp
    (ContinuousLinearMap.inl ℝ (E →L[ℝ] ℝ) (E →L[ℝ] E →L[ℝ] ℝ))

/-- The jets `(0, 0, B)`. -/
noncomputable def inl₂ : (E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] SecondJet E :=
  (ContinuousLinearMap.inr ℝ ℝ ((E →L[ℝ] ℝ) × (E →L[ℝ] E →L[ℝ] ℝ))).comp
    (ContinuousLinearMap.inr ℝ (E →L[ℝ] ℝ) (E →L[ℝ] E →L[ℝ] ℝ))

/-- The entry of order zero. -/
noncomputable def pr₀ : SecondJet E →L[ℝ] ℝ :=
  ContinuousLinearMap.fst ℝ ℝ ((E →L[ℝ] ℝ) × (E →L[ℝ] E →L[ℝ] ℝ))

/-- The entry of order one. -/
noncomputable def pr₁ : SecondJet E →L[ℝ] E →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ (E →L[ℝ] ℝ) (E →L[ℝ] E →L[ℝ] ℝ)).comp
    (ContinuousLinearMap.snd ℝ ℝ ((E →L[ℝ] ℝ) × (E →L[ℝ] E →L[ℝ] ℝ)))

/-- The entry of order two. -/
noncomputable def pr₂ : SecondJet E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ (E →L[ℝ] ℝ) (E →L[ℝ] E →L[ℝ] ℝ)).comp
    (ContinuousLinearMap.snd ℝ ℝ ((E →L[ℝ] ℝ) × (E →L[ℝ] E →L[ℝ] ℝ)))

theorem inl₀_apply (r : ℝ) : (inl₀ r : SecondJet E) = (r, 0, 0) := rfl

theorem inl₁_apply (p : E →L[ℝ] ℝ) : inl₁ p = (0, p, 0) := rfl

theorem inl₂_apply (B : E →L[ℝ] E →L[ℝ] ℝ) : inl₂ B = (0, 0, B) := rfl

@[simp] theorem pr₀_mk (r : ℝ) (p : E →L[ℝ] ℝ) (B : E →L[ℝ] E →L[ℝ] ℝ) :
    pr₀ ((r, p, B) : SecondJet E) = r := rfl

@[simp] theorem pr₁_mk (r : ℝ) (p : E →L[ℝ] ℝ) (B : E →L[ℝ] E →L[ℝ] ℝ) :
    pr₁ ((r, p, B) : SecondJet E) = p := rfl

@[simp] theorem pr₂_mk (r : ℝ) (p : E →L[ℝ] ℝ) (B : E →L[ℝ] E →L[ℝ] ℝ) :
    pr₂ ((r, p, B) : SecondJet E) = B := rfl

@[simp] theorem pr₀_inl₀ (r : ℝ) : pr₀ (inl₀ r : SecondJet E) = r := rfl

@[simp] theorem pr₀_inl₁ (p : E →L[ℝ] ℝ) : pr₀ (inl₁ p) = 0 := rfl

@[simp] theorem pr₀_inl₂ (B : E →L[ℝ] E →L[ℝ] ℝ) : pr₀ (inl₂ B) = 0 := rfl

@[simp] theorem pr₁_inl₀ (r : ℝ) : pr₁ (inl₀ r : SecondJet E) = 0 := rfl

@[simp] theorem pr₁_inl₁ (p : E →L[ℝ] ℝ) : pr₁ (inl₁ p) = p := rfl

@[simp] theorem pr₁_inl₂ (B : E →L[ℝ] E →L[ℝ] ℝ) : pr₁ (inl₂ B) = 0 := rfl

@[simp] theorem pr₂_inl₀ (r : ℝ) : pr₂ (inl₀ r : SecondJet E) = 0 := rfl

@[simp] theorem pr₂_inl₁ (p : E →L[ℝ] ℝ) : pr₂ (inl₁ p) = 0 := rfl

@[simp] theorem pr₂_inl₂ (B : E →L[ℝ] E →L[ℝ] ℝ) : pr₂ (inl₂ B) = B := rfl

theorem eq_inl_add_inl_add_inl (J : SecondJet E) :
    J = inl₀ (pr₀ J) + (inl₁ (pr₁ J) + inl₂ (pr₂ J)) :=
  Prod.ext (show pr₀ J = pr₀ J + (0 + 0) by rw [add_zero, add_zero])
    (Prod.ext (show pr₁ J = 0 + (pr₁ J + 0) by rw [add_zero, zero_add])
      (show pr₂ J = 0 + (0 + pr₂ J) by abel))

theorem norm_inl₀ (r : ℝ) : ‖(inl₀ r : SecondJet E)‖ = ‖r‖ := by
  change max ‖r‖ (max ‖(0 : E →L[ℝ] ℝ)‖ ‖(0 : E →L[ℝ] E →L[ℝ] ℝ)‖) = _
  have h : ‖(0 : E →L[ℝ] E →L[ℝ] ℝ)‖ = 0 := ContinuousLinearMap.opNorm_zero
  rw [h, norm_zero, max_self, max_eq_left (norm_nonneg _)]

theorem norm_inl₁ (p : E →L[ℝ] ℝ) : ‖inl₁ p‖ = ‖p‖ := by
  change max ‖(0 : ℝ)‖ (max ‖p‖ ‖(0 : E →L[ℝ] E →L[ℝ] ℝ)‖) = _
  have h : ‖(0 : E →L[ℝ] E →L[ℝ] ℝ)‖ = 0 := ContinuousLinearMap.opNorm_zero
  rw [h, norm_zero, max_eq_left (norm_nonneg p), max_eq_right (norm_nonneg p)]

theorem norm_inl₂ (B : E →L[ℝ] E →L[ℝ] ℝ) : ‖inl₂ B‖ = ‖B‖ := by
  change max ‖(0 : ℝ)‖ (max ‖(0 : E →L[ℝ] ℝ)‖ ‖B‖) = _
  rw [norm_zero, norm_zero, max_eq_right (norm_nonneg B), max_eq_right (norm_nonneg B)]

end SecondJet

/-- The second jet `(u x, D u x, D² u x)` of `u` at `x`. -/
noncomputable def secondJet (u : E → ℝ) (x : E) : SecondJet E :=
  (u x, fderiv ℝ u x, fderiv ℝ (fderiv ℝ u) x)

/-- The point `(1 - t) J v + t J u` of the segment between the jets of `v` and `u` at `x`. -/
noncomputable def jetSegment (u v : E → ℝ) (x : E) (t : ℝ) : SecondJet E :=
  secondJet v x + t • (secondJet u x - secondJet v x)

theorem jetSegment_zero (u v : E → ℝ) (x : E) : jetSegment u v x 0 = secondJet v x := by
  simp [jetSegment]

theorem jetSegment_one (u v : E → ℝ) (x : E) : jetSegment u v x 1 = secondJet u x := by
  simp [jetSegment]

theorem hasDerivAt_jetSegment (u v : E → ℝ) (x : E) (t : ℝ) :
    HasDerivAt (jetSegment u v x) (secondJet u x - secondJet v x) t := by
  have h := ((hasDerivAt_id t).smul_const (secondJet u x - secondJet v x)).const_add (secondJet v x)
  rw [one_smul] at h
  exact h

theorem secondJet_sub {u v : E → ℝ} {x : E} (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x) :
    secondJet (fun y => u y - v y) x = secondJet u x - secondJet v x := by
  rw [secondJet, hu.fderiv_fderiv_sub hv, fderiv_fun_sub (hu.differentiableAt (by simp))
    (hv.differentiableAt (by simp))]
  rfl

variable [ProperSpace E] {Ω : Set E} {u v : E → ℝ}

/-- **Comparison with a strict inequality.** `F` is degenerate elliptic and does not increase in
`r`. If `F[v] < F[u]` where `v < u`, in a bounded open set `Ω`, and `u ≤ v` on the frontier, then
`u ≤ v`. -/
theorem comparison_of_strict {F : E → SecondJet E → ℝ} (hΩ : IsOpen Ω)
    (hbd : Bornology.IsBounded Ω)
    (hF : ∀ x ∈ Ω, ∀ (r : ℝ) (p : E →L[ℝ] ℝ) (B B' : E →L[ℝ] E →L[ℝ] ℝ),
      (∀ v w, B v w = B w v) → (∀ v w, B' v w = B' w v) → (∀ v, B v v ≤ B' v v) →
      F x (r, p, B) ≤ F x (r, p, B'))
    (hr : ∀ x ∈ Ω, ∀ (r s : ℝ) (p : E →L[ℝ] ℝ) (B : E →L[ℝ] E →L[ℝ] ℝ), r ≤ s →
      F x (s, p, B) ≤ F x (r, p, B))
    (hu : ContDiffOn ℝ 2 u Ω) (huc : ContinuousOn u (closure Ω)) (hv : ContDiffOn ℝ 2 v Ω)
    (hvc : ContinuousOn v (closure Ω)) (hf : ∀ x ∈ frontier Ω, u x ≤ v x)
    (hlt : ∀ x ∈ Ω, v x < u x → F x (secondJet v x) < F x (secondJet u x)) :
    ∀ x ∈ closure Ω, u x ≤ v x := by
  intro x hx
  by_contra! hxu
  obtain ⟨z, hz, hmax⟩ := hbd.isCompact_closure.exists_isMaxOn ⟨x, hx⟩ (huc.sub hvc)
  have hzpos : v z < u z := by
    have h1 : u x - v x ≤ u z - v z := hmax hx
    linarith
  have hzΩ : z ∈ Ω := by
    rw [closure_eq_self_union_frontier] at hz
    exact hz.resolve_right fun h => absurd (hf z h) (not_le.2 hzpos)
  have hloc : IsLocalMax (fun y => u y - v y) z :=
    (hmax.of_subset subset_closure).isLocalMax (hΩ.mem_nhds hzΩ)
  have hu2 := hu.contDiffAt (hΩ.mem_nhds hzΩ)
  have hv2 := hv.contDiffAt (hΩ.mem_nhds hzΩ)
  have h1 : fderiv ℝ u z = fderiv ℝ v z := by
    have := hloc.fderiv_eq_zero
    rw [fderiv_fun_sub (hu2.differentiableAt (by simp)) (hv2.differentiableAt (by simp))] at this
    exact sub_eq_zero.1 this
  have h2 : ∀ w, fderiv ℝ (fderiv ℝ u) z w w ≤ fderiv ℝ (fderiv ℝ v) z w w := fun w => by
    have := hloc.fderiv_fderiv_apply_nonpos (hu2.sub hv2).eventually_differentiableAt
      (hu2.sub hv2).differentiableAt_fderiv w
    rw [hu2.fderiv_fderiv_sub hv2] at this
    simpa using this
  have h3 := hF z hzΩ (u z) (fderiv ℝ v z) _ _
    (fderiv_fderiv_symm hu2.eventually_differentiableAt hu2.differentiableAt_fderiv)
    (fderiv_fderiv_symm hv2.eventually_differentiableAt hv2.differentiableAt_fderiv) h2
  have h4 := hr z hzΩ (v z) (u z) (fderiv ℝ v z) (fderiv ℝ (fderiv ℝ v) z) hzpos.le
  have h5 := hlt z hzΩ hzpos
  rw [secondJet, secondJet, h1] at h5
  exact absurd (h3.trans h4) (not_le.2 h5)

end Jets

/-! ### The linear operator for the difference of two values -/

section Linear

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The part of second order of a functional on jets. -/
noncomputable def jetA (D : SecondJet E →L[ℝ] ℝ) : (E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] ℝ :=
  D.comp SecondJet.inl₂

/-- The part of order zero of a functional on jets. -/
noncomputable def jetC (D : SecondJet E →L[ℝ] ℝ) : ℝ := D (SecondJet.inl₀ 1)

theorem jetA_apply (D : SecondJet E →L[ℝ] ℝ) (B : E →L[ℝ] E →L[ℝ] ℝ) :
    jetA D B = D (SecondJet.inl₂ B) := rfl

theorem abs_jetC_le (D : SecondJet E →L[ℝ] ℝ) : |jetC D| ≤ ‖D‖ := by
  simpa [jetC, SecondJet.norm_inl₀] using D.le_opNorm (SecondJet.inl₀ 1)

theorem abs_jetA_apply_le (D : SecondJet E →L[ℝ] ℝ) (B : E →L[ℝ] E →L[ℝ] ℝ) :
    |jetA D B| ≤ ‖D‖ * ‖B‖ := by
  simpa [jetA_apply, SecondJet.norm_inl₂] using D.le_opNorm (SecondJet.inl₂ B)

variable [CompleteSpace E]

/-- The part of first order of a functional on jets, as a vector (`E` is reflexive). -/
noncomputable def jetB (D : SecondJet E →L[ℝ] ℝ) : E :=
  (InnerProductSpace.toDual ℝ E).symm ((D.comp SecondJet.inl₁).comp (innerBilin E))

theorem apply_jetB (D : SecondJet E →L[ℝ] ℝ) (p : E →L[ℝ] ℝ) :
    p (jetB D) = D (SecondJet.inl₁ p) := by
  have hp : innerBilin E ((InnerProductSpace.toDual ℝ E).symm p) = p := by
    ext w
    exact InnerProductSpace.toDual_symm_apply
  have h : ⟪jetB D, (InnerProductSpace.toDual ℝ E).symm p⟫_ℝ =
      D (SecondJet.inl₁ (innerBilin E ((InnerProductSpace.toDual ℝ E).symm p))) :=
    InnerProductSpace.toDual_symm_apply
  rw [hp, real_inner_comm, InnerProductSpace.toDual_symm_apply] at h
  exact h

theorem norm_jetB_le (D : SecondJet E →L[ℝ] ℝ) : ‖jetB D‖ ≤ ‖D‖ := by
  rcases eq_or_ne (jetB D) 0 with h | h
  · rw [h, norm_zero]; exact norm_nonneg _
  · have h1 := apply_jetB D (innerBilin E (jetB D))
    rw [innerBilin_apply, real_inner_self_eq_norm_sq] at h1
    have h2 := (le_abs_self _).trans (D.le_opNorm (SecondJet.inl₁ (innerBilin E (jetB D))))
    have h3 : ‖SecondJet.inl₁ (innerBilin E (jetB D))‖ = ‖jetB D‖ :=
      (SecondJet.norm_inl₁ _).trans (innerSL_apply_norm ℝ _)
    rw [← h1, h3, sq] at h2
    exact le_of_mul_le_mul_right h2 (norm_pos_iff.2 h)

/-- The linear operator whose coefficients at `x` are the parts of a functional `D x` on jets. -/
noncomputable def ofJet (D : E → SecondJet E →L[ℝ] ℝ) : SecondOrderOp E :=
  ⟨fun x => jetA (D x), fun x => jetB (D x), fun x => jetC (D x)⟩

theorem ofJet_app (D : E → SecondJet E →L[ℝ] ℝ) (u : E → ℝ) (x : E) :
    (ofJet D).app u x = D x (secondJet u x) := by
  have h : secondJet u x = u x • SecondJet.inl₀ 1
      + (SecondJet.inl₁ (fderiv ℝ u x) + SecondJet.inl₂ (fderiv ℝ (fderiv ℝ u) x)) := by
    rw [← map_smul, smul_eq_mul, mul_one]
    exact SecondJet.eq_inl_add_inl_add_inl _
  rw [h, map_add, map_add, map_smul, smul_eq_mul, ← apply_jetB, mul_comm]
  change jetA (D x) _ + fderiv ℝ u x (jetB (D x)) + jetC (D x) * u x =
    jetC (D x) * u x + (_ + jetA (D x) _)
  ring

/-- **The difference of two values of a nonlinear operator is linear.** If `F x` is differentiable
on the segment between the jets, then `F[u] - F[v] = L (u - v)`, where the coefficients of `L` at
`x` are the partial derivatives of `F x` at one point of the segment. -/
theorem exists_app_sub_eq {Ω : Set E} (hΩ : IsOpen Ω) {F : E → SecondJet E → ℝ}
    {F' : E → SecondJet E → SecondJet E →L[ℝ] ℝ} {u v : E → ℝ} (hu : ContDiffOn ℝ 2 u Ω)
    (hv : ContDiffOn ℝ 2 v Ω)
    (hF : ∀ x ∈ Ω, ∀ t ∈ Icc (0 : ℝ) 1,
      HasFDerivAt (F x) (F' x (jetSegment u v x t)) (jetSegment u v x t)) :
    ∃ t : E → ℝ, (∀ x, t x ∈ Icc (0 : ℝ) 1) ∧ ∀ x ∈ Ω,
      (ofJet fun x => F' x (jetSegment u v x (t x))).app (fun y => u y - v y) x =
        F x (secondJet u x) - F x (secondJet v x) := by
  have key : ∀ x, ∃ t ∈ Icc (0 : ℝ) 1, x ∈ Ω →
      F' x (jetSegment u v x t) (secondJet u x - secondJet v x) =
        F x (secondJet u x) - F x (secondJet v x) := by
    intro x
    by_cases hx : x ∈ Ω
    · have h1 : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (fun t => F x (jetSegment u v x t))
          (F' x (jetSegment u v x t) (secondJet u x - secondJet v x)) t := fun t ht =>
        (hF x hx t ht).comp_hasDerivAt t (hasDerivAt_jetSegment u v x t)
      obtain ⟨t, ht, h2⟩ := exists_hasDerivAt_eq_slope (fun t => F x (jetSegment u v x t))
        (fun t => F' x (jetSegment u v x t) (secondJet u x - secondJet v x)) one_pos
        (fun t ht => (h1 t ht).continuousAt.continuousWithinAt)
        (fun t ht => h1 t (Ioo_subset_Icc_self ht))
      refine ⟨t, Ioo_subset_Icc_self ht, fun _ => ?_⟩
      rw [h2, jetSegment_one, jetSegment_zero, sub_zero, div_one]
    · exact ⟨0, by simp, fun h => absurd h hx⟩
  choose t ht h using key
  refine ⟨t, ht, fun x hx => ?_⟩
  rw [ofJet_app, secondJet_sub (hu.contDiffAt (hΩ.mem_nhds hx)) (hv.contDiffAt (hΩ.mem_nhds hx))]
  exact h x hx

/-- The mean of the derivatives of `F x` over the segment between the jets of `v` and `u`. -/
noncomputable def jetMean (F' : E → SecondJet E → SecondJet E →L[ℝ] ℝ) (u v : E → ℝ) (x : E) :
    SecondJet E →L[ℝ] ℝ :=
  ∫ t in (0 : ℝ)..1, F' x (jetSegment u v x t)

omit [CompleteSpace E] in
theorem jetMean_apply {F' : E → SecondJet E → SecondJet E →L[ℝ] ℝ} {u v : E → ℝ} {x : E}
    (hc : ContinuousOn (fun t => F' x (jetSegment u v x t)) (Icc 0 1)) (J : SecondJet E) :
    jetMean F' u v x J = ∫ t in (0 : ℝ)..1, F' x (jetSegment u v x t) J :=
  ContinuousLinearMap.intervalIntegral_apply
    (hc.intervalIntegrable_of_Icc zero_le_one) J

/-- `F[u] - F[v] = L (u - v)`, where the coefficients of `L` are the means of the partial
derivatives of `F x` over the segment between the jets. -/
theorem app_jetMean_sub {F : E → SecondJet E → ℝ} {F' : E → SecondJet E → SecondJet E →L[ℝ] ℝ}
    {u v : E → ℝ} {x : E} (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x)
    (hF : ∀ t ∈ Icc (0 : ℝ) 1,
      HasFDerivAt (F x) (F' x (jetSegment u v x t)) (jetSegment u v x t))
    (hc : ContinuousOn (fun t => F' x (jetSegment u v x t)) (Icc 0 1)) :
    (ofJet (jetMean F' u v)).app (fun y => u y - v y) x =
      F x (secondJet u x) - F x (secondJet v x) := by
  rw [ofJet_app, secondJet_sub hu hv, jetMean_apply hc]
  have h1 : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun t => F x (jetSegment u v x t))
      (F' x (jetSegment u v x t) (secondJet u x - secondJet v x)) t := fun t ht =>
    (hF t (by rwa [uIcc_of_le zero_le_one] at ht)).comp_hasDerivAt t (hasDerivAt_jetSegment u v x t)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h1, jetSegment_one, jetSegment_zero]
  exact (hc.clm_apply continuousOn_const).intervalIntegrable_of_Icc zero_le_one

omit [CompleteSpace E] in
/-- A mean of elliptic functionals is elliptic with the same constant. -/
theorem ellipticFunctional_jetMean {F' : E → SecondJet E → SecondJet E →L[ℝ] ℝ} {u v : E → ℝ}
    {x : E} {lam : ℝ} (hc : ContinuousOn (fun t => F' x (jetSegment u v x t)) (Icc 0 1))
    (ha : ∀ t ∈ Icc (0 : ℝ) 1, EllipticFunctional lam (jetA (F' x (jetSegment u v x t)))) :
    EllipticFunctional lam (jetA (jetMean F' u v x)) := fun B hs hB e he => by
  rw [jetA_apply, jetMean_apply hc]
  calc ∫ t in (0 : ℝ)..1, F' x (jetSegment u v x t) (SecondJet.inl₂ B)
      ≤ ∫ _ in (0 : ℝ)..1, lam * B e e :=
        intervalIntegral.integral_mono_on zero_le_one
          ((hc.clm_apply continuousOn_const).intervalIntegrable_of_Icc zero_le_one)
          intervalIntegrable_const fun t ht => ha t ht B hs hB e he
    _ = lam * B e e := by simp

end Linear

end SecondOrderOp

/-! ### Comparison, uniqueness, touching solutions, Hopf's lemma -/

section Principles

open SecondOrderOp

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Ω : Set E} {u v : E → ℝ} {F : E → SecondJet E → ℝ}
  {F' : E → SecondJet E → SecondJet E →L[ℝ] ℝ} {lam Lam : ℝ}

/-- **Comparison principle for nonlinear operators.** `F x` is differentiable on the segments
between the jets of `v` and `u`, elliptic with the constant `lam`, with derivatives in `p` bounded
by `Lam`, and does not increase in `r`. If `F[v] ≤ F[u]` in a bounded open set and `u ≤ v` on the
frontier, then `u ≤ v`. -/
theorem le_of_nonlinear_le [Nontrivial E] (hΩ : IsOpen Ω) (hbd : Bornology.IsBounded Ω)
    (hl : 0 < lam) (hu : ContDiffOn ℝ 2 u Ω) (huc : ContinuousOn u (closure Ω))
    (hv : ContDiffOn ℝ 2 v Ω) (hvc : ContinuousOn v (closure Ω))
    (hF : ∀ x ∈ Ω, ∀ t ∈ Icc (0 : ℝ) 1,
      HasFDerivAt (F x) (F' x (jetSegment u v x t)) (jetSegment u v x t))
    (ha : ∀ x ∈ Ω, ∀ t ∈ Icc (0 : ℝ) 1,
      EllipticFunctional lam (jetA (F' x (jetSegment u v x t))))
    (hb : ∀ x ∈ Ω, ∀ t ∈ Icc (0 : ℝ) 1, ‖jetB (F' x (jetSegment u v x t))‖ ≤ Lam)
    (hc : ∀ x ∈ Ω, ∀ t ∈ Icc (0 : ℝ) 1, jetC (F' x (jetSegment u v x t)) ≤ 0)
    (hf : ∀ x ∈ frontier Ω, u x ≤ v x)
    (huv : ∀ x ∈ Ω, F x (secondJet v x) ≤ F x (secondJet u x)) :
    ∀ x ∈ closure Ω, u x ≤ v x := by
  obtain ⟨t, ht, h⟩ := exists_app_sub_eq hΩ hu hv hF
  intro x hx
  refine sub_nonpos.1 ((ofJet fun x => F' x (jetSegment u v x (t x))).nonpos_of_frontier
    (u := fun x => u x - v x) hΩ hbd hl (fun x hx => ha x hx _ (ht x))
    (fun x hx => hb x hx _ (ht x)) (fun x hx => hc x hx _ (ht x)) (hu.sub hv) (huc.sub hvc)
    (fun y hy => sub_nonpos.2 (hf y hy))
    (fun y hy _ => ?_) x hx)
  rw [h y hy]
  exact sub_nonneg.2 (huv y hy)

/-- **Uniqueness** for the Dirichlet problem of a nonlinear elliptic operator. -/
theorem eqOn_of_nonlinear_eq [Nontrivial E] (hΩ : IsOpen Ω) (hbd : Bornology.IsBounded Ω)
    (hl : 0 < lam) (hu : ContDiffOn ℝ 2 u Ω) (huc : ContinuousOn u (closure Ω))
    (hv : ContDiffOn ℝ 2 v Ω) (hvc : ContinuousOn v (closure Ω))
    (hF : ∀ x ∈ Ω, ∀ t ∈ Icc (0 : ℝ) 1,
      HasFDerivAt (F x) (F' x (jetSegment u v x t)) (jetSegment u v x t))
    (ha : ∀ x ∈ Ω, ∀ t ∈ Icc (0 : ℝ) 1,
      EllipticFunctional lam (jetA (F' x (jetSegment u v x t))))
    (hb : ∀ x ∈ Ω, ∀ t ∈ Icc (0 : ℝ) 1, ‖jetB (F' x (jetSegment u v x t))‖ ≤ Lam)
    (hc : ∀ x ∈ Ω, ∀ t ∈ Icc (0 : ℝ) 1, jetC (F' x (jetSegment u v x t)) ≤ 0)
    (hf : EqOn u v (frontier Ω))
    (huv : ∀ x ∈ Ω, F x (secondJet u x) = F x (secondJet v x)) : EqOn u v (closure Ω) := by
  obtain ⟨t, ht, h⟩ := exists_app_sub_eq hΩ hu hv hF
  set L := ofJet fun x => F' x (jetSegment u v x (t x)) with hL
  refine L.eqOn_of_app_eq hΩ hbd hl (fun x hx => ha x hx _ (ht x)) (fun x hx => hb x hx _ (ht x))
    (fun x hx => hc x hx _ (ht x)) hu huc hv hvc hf fun x hx => ?_
  have h1 := h x hx
  rw [huv x hx, sub_self, L.app_sub (hu.contDiffAt (hΩ.mem_nhds hx))
    (hv.contDiffAt (hΩ.mem_nhds hx))] at h1
  exact sub_eq_zero.1 h1

omit [FiniteDimensional ℝ E] in
/-- The operator for the difference of two values is locally elliptic, if the derivatives of `F` on
the segments between the jets are. -/
private theorem isLocallyElliptic_ofJet [CompleteSpace E] {t : E → ℝ}
    (ht : ∀ x, t x ∈ Icc (0 : ℝ) 1)
    (hell : ∀ x ∈ Ω, ∃ lam > 0, ∃ Lam, ∀ᶠ y in 𝓝 x, ∀ t ∈ Icc (0 : ℝ) 1,
      EllipticFunctional lam (jetA (F' y (jetSegment u v y t))) ∧
        ‖F' y (jetSegment u v y t)‖ ≤ Lam) :
    (ofJet fun x => F' x (jetSegment u v x (t x))).IsLocallyElliptic Ω := by
  intro x hx
  obtain ⟨lam, hl, Lam, hev⟩ := hell x hx
  refine ⟨lam, hl, max Lam (Lam * ‖innerBilin E‖), hev.mono fun y hy => ?_⟩
  obtain ⟨h1, h2⟩ := hy (t y) (ht y)
  refine ⟨h1, ?_, ((norm_jetB_le _).trans h2).trans (le_max_left _ _),
    ((abs_jetC_le _).trans h2).trans (le_max_left _ _)⟩
  calc jetA (F' y (jetSegment u v y (t y))) (innerBilin E)
      ≤ ‖F' y (jetSegment u v y (t y))‖ * ‖innerBilin E‖ :=
        (le_abs_self _).trans (abs_jetA_apply_le _ _)
    _ ≤ Lam * ‖innerBilin E‖ := mul_le_mul_of_nonneg_right h2 (norm_nonneg (innerBilin E))
    _ ≤ _ := le_max_right _ _

/-- **Comparison principle for nonlinear operators, local constants.** As `le_of_nonlinear_le`, but
the constants of ellipticity and the bounds for the derivatives of `F` on the segments between the
jets of `v` and `u` may depend on the point: they are uniform only near each point of `Ω`. The
derivative in `r` has to be bounded in the same way. -/
theorem le_of_nonlinear_le_of_locally [Nontrivial E] (hΩ : IsOpen Ω) (hbd : Bornology.IsBounded Ω)
    (hu : ContDiffOn ℝ 2 u Ω) (huc : ContinuousOn u (closure Ω))
    (hv : ContDiffOn ℝ 2 v Ω) (hvc : ContinuousOn v (closure Ω))
    (hF : ∀ x ∈ Ω, ∀ t ∈ Icc (0 : ℝ) 1,
      HasFDerivAt (F x) (F' x (jetSegment u v x t)) (jetSegment u v x t))
    (hell : ∀ x ∈ Ω, ∃ lam > 0, ∃ Lam, ∀ᶠ y in 𝓝 x, ∀ t ∈ Icc (0 : ℝ) 1,
      EllipticFunctional lam (jetA (F' y (jetSegment u v y t))) ∧
        ‖F' y (jetSegment u v y t)‖ ≤ Lam)
    (hc : ∀ x ∈ Ω, ∀ t ∈ Icc (0 : ℝ) 1, jetC (F' x (jetSegment u v x t)) ≤ 0)
    (hf : ∀ x ∈ frontier Ω, u x ≤ v x)
    (huv : ∀ x ∈ Ω, F x (secondJet v x) ≤ F x (secondJet u x)) :
    ∀ x ∈ closure Ω, u x ≤ v x := by
  have hcomp := FiniteDimensional.completeSpace ℝ E
  obtain ⟨t, ht, h⟩ := exists_app_sub_eq hΩ hu hv hF
  refine (isLocallyElliptic_ofJet ht hell).le_of_app_le hΩ hbd (fun x hx => hc x hx _ (ht x)) hu
    huc hv hvc hf fun x hx => ?_
  have h1 := h x hx
  rw [app_sub _ (hu.contDiffAt (hΩ.mem_nhds hx)) (hv.contDiffAt (hΩ.mem_nhds hx))] at h1
  linarith [huv x hx]

/-- **Uniqueness** for the Dirichlet problem of a nonlinear operator that is locally uniformly
elliptic along the segments between the jets of the two solutions. -/
theorem eqOn_of_nonlinear_eq_of_locally [Nontrivial E] (hΩ : IsOpen Ω)
    (hbd : Bornology.IsBounded Ω) (hu : ContDiffOn ℝ 2 u Ω) (huc : ContinuousOn u (closure Ω))
    (hv : ContDiffOn ℝ 2 v Ω) (hvc : ContinuousOn v (closure Ω))
    (hF : ∀ x ∈ Ω, ∀ t ∈ Icc (0 : ℝ) 1,
      HasFDerivAt (F x) (F' x (jetSegment u v x t)) (jetSegment u v x t))
    (hell : ∀ x ∈ Ω, ∃ lam > 0, ∃ Lam, ∀ᶠ y in 𝓝 x, ∀ t ∈ Icc (0 : ℝ) 1,
      EllipticFunctional lam (jetA (F' y (jetSegment u v y t))) ∧
        ‖F' y (jetSegment u v y t)‖ ≤ Lam)
    (hc : ∀ x ∈ Ω, ∀ t ∈ Icc (0 : ℝ) 1, jetC (F' x (jetSegment u v x t)) ≤ 0)
    (hf : EqOn u v (frontier Ω))
    (huv : ∀ x ∈ Ω, F x (secondJet u x) = F x (secondJet v x)) : EqOn u v (closure Ω) := by
  have hcomp := FiniteDimensional.completeSpace ℝ E
  obtain ⟨t, ht, h⟩ := exists_app_sub_eq hΩ hu hv hF
  refine (isLocallyElliptic_ofJet ht hell).eqOn_of_app_eq hΩ hbd (fun x hx => hc x hx _ (ht x)) hu
    huc hv hvc hf fun x hx => ?_
  have h1 := h x hx
  rw [app_sub _ (hu.contDiffAt (hΩ.mem_nhds hx)) (hv.contDiffAt (hΩ.mem_nhds hx)), huv x hx,
    sub_self] at h1
  exact sub_eq_zero.1 h1

/-- **Strong comparison principle for nonlinear operators**: if `u ≤ v` and `F[v] ≤ F[u]` in a
connected open set, and `u = v` at one point, then `u = v`. No condition on the dependence on `r`.
-/
theorem eqOn_of_nonlinear_touch (hΩ : IsOpen Ω) (hconn : IsPreconnected Ω)
    (hu : ContDiffOn ℝ 2 u Ω) (hv : ContDiffOn ℝ 2 v Ω)
    (hF : ∀ x ∈ Ω, ∀ t ∈ Icc (0 : ℝ) 1,
      HasFDerivAt (F x) (F' x (jetSegment u v x t)) (jetSegment u v x t))
    (hell : ∀ x ∈ Ω, ∃ lam > 0, ∃ Lam, ∀ᶠ y in 𝓝 x, ∀ t ∈ Icc (0 : ℝ) 1,
      EllipticFunctional lam (jetA (F' y (jetSegment u v y t))) ∧
        ‖F' y (jetSegment u v y t)‖ ≤ Lam)
    (hle : ∀ x ∈ Ω, u x ≤ v x) (huv : ∀ x ∈ Ω, F x (secondJet v x) ≤ F x (secondJet u x))
    {x₀ : E} (hx₀ : x₀ ∈ Ω) (h0 : u x₀ = v x₀) : EqOn u v Ω := by
  obtain ⟨t, ht, h⟩ := exists_app_sub_eq hΩ hu hv hF
  set L := ofJet fun x => F' x (jetSegment u v x (t x)) with hL
  have hE : L.IsLocallyElliptic Ω := isLocallyElliptic_ofJet ht hell
  refine L.eqOn_of_le_of_touch hΩ hconn hE hu hv (fun x hx => ?_) hle hx₀ h0
  have h1 := h x hx
  rw [L.app_sub (hu.contDiffAt (hΩ.mem_nhds hx)) (hv.contDiffAt (hΩ.mem_nhds hx))] at h1
  linarith [huv x hx]

/-- **Hopf's lemma for nonlinear operators.** `F[v] ≤ F[u]` and `u < v` in a ball, and `u = v` at a
point `x₀` of the sphere; then the derivative of `u - v` at `x₀` in the outer normal direction is
positive. -/
theorem hopf_nonlinear {p x₀ : E} {ρ : ℝ} (hρ : 0 < ρ) (hl : 0 < lam)
    (hu : ContDiffOn ℝ 2 u (ball p ρ)) (huc : ContinuousOn u (closedBall p ρ))
    (hv : ContDiffOn ℝ 2 v (ball p ρ)) (hvc : ContinuousOn v (closedBall p ρ))
    (hF : ∀ x ∈ ball p ρ, ∀ t ∈ Icc (0 : ℝ) 1,
      HasFDerivAt (F x) (F' x (jetSegment u v x t)) (jetSegment u v x t))
    (hell : ∀ x ∈ ball p ρ, ∀ t ∈ Icc (0 : ℝ) 1,
      EllipticFunctional lam (jetA (F' x (jetSegment u v x t))) ∧
        ‖F' x (jetSegment u v x t)‖ ≤ Lam)
    (huv : ∀ x ∈ ball p ρ, F x (secondJet v x) ≤ F x (secondJet u x))
    (hlt : ∀ x ∈ ball p ρ, u x < v x) (hx₀ : ‖x₀ - p‖ = ρ) (hux₀ : u x₀ = v x₀)
    {ℓ : E →L[ℝ] ℝ} (hℓ : HasFDerivWithinAt (fun x => u x - v x) ℓ (closedBall p ρ) x₀) :
    0 < ℓ (x₀ - p) := by
  obtain ⟨t, ht, h⟩ := exists_app_sub_eq isOpen_ball hu hv hF
  refine (ofJet fun x => F' x (jetSegment u v x (t x))).hopf_fderiv (m := 0)
    (Lam := max Lam (Lam * ‖innerBilin E‖)) hρ hl
    (fun x hx _ => (hell x hx _ (ht x)).1) (fun x hx _ => ?_)
    (fun x hx _ => ((norm_jetB_le _).trans (hell x hx _ (ht x)).2).trans (le_max_left _ _))
    (fun x hx _ => ((abs_jetC_le _).trans (hell x hx _ (ht x)).2).trans (le_max_left _ _))
    (by simp) (hu.sub hv) (huc.sub hvc) (fun x hx _ => ?_) (fun x hx => sub_neg.2 (hlt x hx)) hx₀
    (sub_eq_zero.2 hux₀) hℓ
  · calc jetA (F' x (jetSegment u v x (t x))) (innerBilin E)
        ≤ ‖F' x (jetSegment u v x (t x))‖ * ‖innerBilin E‖ :=
          (le_abs_self _).trans (abs_jetA_apply_le _ _)
      _ ≤ Lam * ‖innerBilin E‖ :=
          mul_le_mul_of_nonneg_right (hell x hx _ (ht x)).2 (norm_nonneg (innerBilin E))
      _ ≤ _ := le_max_right _ _
  · rw [h x hx]
    exact sub_nonneg.2 (huv x hx)

/-! ### Equations that contain the norm of the gradient -/

/-- The difference of two norms is linear in the difference: `‖p‖ - ‖q‖ = (p - q) b` with
`‖b‖ ≤ 1`. -/
theorem exists_norm_sub_norm_eq (p q : E →L[ℝ] ℝ) :
    ∃ b : E, ‖b‖ ≤ 1 ∧ ‖p‖ - ‖q‖ = (p - q) b := by
  have hcomp := FiniteDimensional.completeSpace ℝ E
  set T := (InnerProductSpace.toDual ℝ E).symm
  have hT : ∀ (p : E →L[ℝ] ℝ) (w : E), p w = ⟪T p, w⟫_ℝ := fun p w =>
    InnerProductSpace.toDual_symm_apply.symm
  have hn : ∀ p : E →L[ℝ] ℝ, ‖T p‖ = ‖p‖ := fun p => LinearIsometryEquiv.norm_map _ p
  rcases eq_or_ne (‖p‖ + ‖q‖) 0 with h | h
  · refine ⟨0, by simp, ?_⟩
    have h1 : ‖p‖ = 0 := by linarith [norm_nonneg p, norm_nonneg q]
    have h2 : ‖q‖ = 0 := by linarith [norm_nonneg p, norm_nonneg q]
    simp [h1, h2]
  · have h0 : 0 < ‖p‖ + ‖q‖ := lt_of_le_of_ne (by positivity) (Ne.symm h)
    refine ⟨(‖p‖ + ‖q‖)⁻¹ • (T p + T q), ?_, ?_⟩
    · rw [norm_smul, norm_inv, Real.norm_of_nonneg h0.le, inv_mul_le_iff₀ h0, mul_one]
      exact (norm_add_le _ _).trans (by rw [hn, hn])
    · rw [map_smul, smul_eq_mul, sub_apply, map_add, map_add, hT p, hT p, hT q, hT q,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hn, hn, real_inner_comm (T p) (T q)]
      field_simp
      ring

/-- **Uniqueness for `Δ u = ‖D u‖`**, although the norm is not differentiable at `0`. -/
theorem eqOn_of_laplacian_eq_norm_fderiv [Nontrivial E] (hΩ : IsOpen Ω)
    (hbd : Bornology.IsBounded Ω) (hu : ContDiffOn ℝ 2 u Ω) (huc : ContinuousOn u (closure Ω))
    (hv : ContDiffOn ℝ 2 v Ω) (hvc : ContinuousOn v (closure Ω)) (hf : EqOn u v (frontier Ω))
    (h1 : ∀ x ∈ Ω, (laplacian E).app u x = ‖fderiv ℝ u x‖)
    (h2 : ∀ x ∈ Ω, (laplacian E).app v x = ‖fderiv ℝ v x‖) : EqOn u v (closure Ω) := by
  choose b hb hb' using fun x => exists_norm_sub_norm_eq (fderiv ℝ u x) (fderiv ℝ v x)
  set L : SecondOrderOp E := ⟨fun _ => EllipticFunctional.laplace E, fun x => -b x, fun _ => 0⟩
  refine L.eqOn_of_app_eq hΩ hbd one_pos (fun _ _ => EllipticFunctional.ellipticFunctional_laplace)
    (Lam := 1) (fun x _ => by simpa [L] using hb x) (fun _ _ => le_rfl) hu huc hv hvc hf
    fun x hx => ?_
  have h3 : ∀ w : E → ℝ, L.app w x = (laplacian E).app w x - fderiv ℝ w x (b x) := fun w => by
    simp [SecondOrderOp.app, L, laplacian, sub_eq_add_neg]
  have h4 := hb' x
  rw [sub_apply] at h4
  rw [h3, h3, h1 x hx, h2 x hx]
  linarith

/-- For a unit covector `ℓ` the only solution of `Δ u = ‖D u‖` in the unit ball with the boundary
values `exp ℓ` is `u = exp ℓ`; its value at the centre is `1`. -/
example [Nontrivial E] {ℓ : E →L[ℝ] ℝ} (hℓ : ‖ℓ‖ = 1) (hu : ContDiffOn ℝ 2 u (ball 0 1))
    (huc : ContinuousOn u (closedBall 0 1))
    (h1 : ∀ x ∈ ball (0 : E) 1, (laplacian E).app u x = ‖fderiv ℝ u x‖)
    (h2 : ∀ x ∈ sphere (0 : E) 1, u x = Real.exp (1 * ℓ x)) :
    (∀ x ∈ closedBall (0 : E) 1, u x = Real.exp (1 * ℓ x)) ∧ u 0 = 1 := by
  have hv : ContDiff ℝ 2 fun x => Real.exp (1 * ℓ x) :=
    Real.contDiff_exp.comp (contDiff_const.mul ℓ.contDiff)
  have h0 : closure (ball (0 : E) 1) = closedBall 0 1 := closure_ball 0 one_ne_zero
  have key := eqOn_of_laplacian_eq_norm_fderiv isOpen_ball isBounded_ball hu (h0 ▸ huc)
    hv.contDiffOn hv.continuous.continuousOn
    (fun x hx => h2 x (by rwa [frontier_ball 0 one_ne_zero] at hx)) h1 fun x _ => by
      have h3 : HasFDerivAt (fun x => Real.exp (1 * ℓ x)) (Real.exp (1 * ℓ x) • (1 : ℝ) • ℓ) x :=
        (Real.hasDerivAt_exp _).comp_hasFDerivAt x (ℓ.hasFDerivAt.const_mul 1)
      rw [app_exp_clm, h3.fderiv, norm_smul, norm_smul, hℓ, Real.norm_of_nonneg (Real.exp_pos _).le]
      simp [laplacian, EllipticFunctional.laplace_smulRight, hℓ]
  rw [h0] at key
  exact ⟨key, by simpa using key (mem_closedBall_self zero_le_one)⟩

/-- An operator to which `eqOn_of_nonlinear_eq` applies: `F x (r, p, B) = tr B - r ^ 3 - r`, that is
`Δ u - u ^ 3 - u`. The problem `Δ u = u ^ 3 + u` in `Ω` has at most one solution for given boundary
values. -/
example [Nontrivial E] (hΩ : IsOpen Ω) (hbd : Bornology.IsBounded Ω) (hu : ContDiffOn ℝ 2 u Ω)
    (huc : ContinuousOn u (closure Ω)) (hv : ContDiffOn ℝ 2 v Ω)
    (hvc : ContinuousOn v (closure Ω)) (hf : EqOn u v (frontier Ω))
    (h1 : ∀ x ∈ Ω, (laplacian E).app u x = u x ^ 3 + u x)
    (h2 : ∀ x ∈ Ω, (laplacian E).app v x = v x ^ 3 + v x) : EqOn u v (closure Ω) := by
  have hcomp := FiniteDimensional.completeSpace ℝ E
  set A : SecondJet E →L[ℝ] ℝ := (EllipticFunctional.laplace E).comp SecondJet.pr₂ with hAdef
  set C : SecondJet E →L[ℝ] ℝ := SecondJet.pr₀ with hCdef
  have hA : ∀ w x, A (secondJet w x) = (laplacian E).app w x := fun w x => by
    have : A (secondJet w x) = EllipticFunctional.laplace E (fderiv ℝ (fderiv ℝ w) x) := rfl
    simp [this, SecondOrderOp.app, laplacian]
  have hD : ∀ J : SecondJet E, HasFDerivAt (fun J : SecondJet E => A J - (C J ^ 3 + C J))
      (A - ((3 * C J ^ 2) • C + C)) J := fun J => by
    simpa using A.hasFDerivAt.fun_sub ((C.hasFDerivAt.pow 3).fun_add C.hasFDerivAt)
  have hB : ∀ J : SecondJet E, jetB (A - ((3 * C J ^ 2) • C + C)) = 0 := fun J => by
    refine ext_inner_left ℝ fun w => ?_
    have := apply_jetB (A - ((3 * C J ^ 2) • C + C)) (innerBilin E w)
    rw [innerBilin_apply] at this
    rw [this]
    simp [A, C]
  refine eqOn_of_nonlinear_eq (F := fun _ J => A J - (C J ^ 3 + C J))
    (F' := fun _ J => A - ((3 * C J ^ 2) • C + C)) (Lam := 0) hΩ hbd one_pos hu huc hv hvc
    (fun x _ t _ => hD _) (fun x _ t _ => ?_) (fun x _ t _ => ?_) (fun x _ t _ => ?_) hf
    fun x hx => ?_
  · have : jetA (A - ((3 * C (jetSegment u v x t) ^ 2) • C + C)) =
        EllipticFunctional.laplace E := by
      ext B
      simp [jetA_apply, A, C]
    rw [this]
    exact EllipticFunctional.ellipticFunctional_laplace
  · rw [hB, norm_zero]
  · have : jetC (A - ((3 * C (jetSegment u v x t) ^ 2) • C + C)) =
        -(3 * C (jetSegment u v x t) ^ 2 + 1) := by simp [jetC, A, C]
    rw [this]
    linarith [sq_nonneg (C (jetSegment u v x t))]
  · change A (secondJet u x) - (u x ^ 3 + u x) = A (secondJet v x) - (v x ^ 3 + v x)
    rw [hA, hA, h1 x hx, h2 x hx, sub_self, sub_self]

end Principles
