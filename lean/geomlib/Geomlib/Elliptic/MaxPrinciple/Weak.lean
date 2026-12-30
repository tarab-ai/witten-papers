/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Elliptic.Operator
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# The weak maximum principle

Let `L u = a (D² u) + D u (b) + c u` be an operator of second order (`SecondOrderOp`) with a
degenerate elliptic coefficient `a`, on an open set `Ω`.

The central statement, `SecondOrderOp.nonpos_of_supersolution`, compares a function `u` with
`L u ≥ 0` with a positive function `Φ` with `L Φ < 0`: if `u ≤ ε Φ` outside a compact subset of `Ω`,
for every `ε > 0`, then `u ≤ 0` in `Ω`. The set `Ω` may be unbounded, there is no condition on the
sign of `c`, and the coefficients are arbitrary functions. All other maximum principles follow with
a suitable `Φ`.

## Main results

* `SecondOrderOp.nonpos_of_supersolution`: the statement above.
* `SecondOrderOp.nonpos_of_frontier`: the weak maximum principle on bounded open sets, for `c ≤ 0`.
* `SecondOrderOp.le_of_app_le`, `SecondOrderOp.eqOn_of_app_eq`: comparison and uniqueness for the
  Dirichlet problem.
* `SecondOrderOp.abs_le_add_mul`: the bound `|u| ≤ m + C F` from `|u| ≤ m` on the frontier and
  `|L u| ≤ F` in `Ω`, with an explicit constant `C`. For a fixed quotient `sup |b| / lam` it is of
  the order `1 / lam`.
* `SecondOrderOp.exists_nonpos_of_narrow`: the maximum principle in narrow sets, without a sign
  of `c`.

## References

* [D. Gilbarg, N. Trudinger, *Elliptic Partial Differential Equations of Second Order*], Chapter 3.
-/

open Filter Set Metric
open EllipticFunctional (innerBilin)
open scoped Topology InnerProductSpace

namespace SecondOrderOp

section NormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (L : SecondOrderOp E)

/-- **Maximum principle with a positive supersolution.** `Ω` is open, not necessarily bounded, `a`
is degenerate elliptic in `Ω`, and `Φ > 0` in `Ω`. At the points with `u > 0` let
`L Φ ≤ 0 ≤ L u`, with one of the two inequalities strict. If for every `ε > 0` one has `u ≤ ε Φ`
outside a compact subset of `Ω`, then `u ≤ 0` in `Ω`.

There is no condition on the sign of `L.c`, nor on the regularity of the coefficients. -/
theorem nonpos_of_supersolution {Ω : Set E} (hΩ : IsOpen Ω)
    (ha : ∀ x ∈ Ω, EllipticFunctional 0 (L.a x)) {Φ u : E → ℝ} (hΦ : ContDiffOn ℝ 2 Φ Ω)
    (hu : ContDiffOn ℝ 2 u Ω) (hpos : ∀ x ∈ Ω, 0 < Φ x)
    (hLΦ : ∀ x ∈ Ω, 0 < u x → L.app Φ x ≤ 0) (hLu : ∀ x ∈ Ω, 0 < u x → 0 ≤ L.app u x)
    (hlt : ∀ x ∈ Ω, 0 < u x → L.app Φ x < L.app u x)
    (hK : ∀ ε > 0, ∃ K ⊆ Ω, IsCompact K ∧ ∀ x ∈ Ω \ K, u x ≤ ε * Φ x) :
    ∀ x ∈ Ω, u x ≤ 0 := by
  by_contra! hne
  obtain ⟨x₀, hx₀, hu₀⟩ := hne
  have hΦ₀ := hpos x₀ hx₀
  set ε := u x₀ / (2 * Φ x₀) with hε
  have hεpos : 0 < ε := by positivity
  obtain ⟨K, hKΩ, hKc, hKu⟩ := hK ε hεpos
  -- the quotient `u / Φ` has a maximum on the compact set `K ∪ {x₀}`
  have hsub : insert x₀ K ⊆ Ω := insert_subset hx₀ hKΩ
  obtain ⟨x₁, hx₁, hmax⟩ := (hKc.insert x₀).exists_isMaxOn (insert_nonempty _ _)
    ((hu.continuousOn.mono hsub).div (hΦ.continuousOn.mono hsub)
      fun x hx => (hpos x (hsub hx)).ne')
  have hx₁Ω := hsub hx₁
  have hΦ₁ := hpos x₁ hx₁Ω
  set t := u x₁ / Φ x₁ with ht
  have ht₀ : 2 * ε ≤ t := by
    have h1 : u x₀ / Φ x₀ ≤ t := hmax (mem_insert x₀ K)
    refine le_trans (le_of_eq ?_) h1
    rw [hε]; field_simp
  have htpos : 0 < t := by linarith
  have hu₁ : u x₁ = t * Φ x₁ := by rw [ht]; field_simp
  have hle : ∀ x ∈ Ω, u x ≤ t * Φ x := by
    intro x hx
    by_cases hxK : x ∈ insert x₀ K
    · exact (div_le_iff₀ (hpos x hx)).1 (hmax hxK)
    · refine (hKu x ⟨hx, fun h => hxK (mem_insert_of_mem _ h)⟩).trans ?_
      exact mul_le_mul_of_nonneg_right (by linarith) (hpos x hx).le
  -- the function `u - t Φ` has a local maximum at `x₁`, with the value `0`
  have hu2 := hu.contDiffAt (hΩ.mem_nhds hx₁Ω)
  have hΦ2 := hΦ.contDiffAt (hΩ.mem_nhds hx₁Ω)
  have hw : ContDiffAt ℝ 2 (fun x => u x - t * Φ x) x₁ := hu2.sub (contDiffAt_const.mul hΦ2)
  have hloc : IsLocalMax (fun x => u x - t * Φ x) x₁ := by
    filter_upwards [hΩ.mem_nhds hx₁Ω] with x hx
    have := hle x hx
    rw [hu₁]
    linarith
  have happ : L.app (fun x => u x - t * Φ x) x₁ ≤ 0 := by
    rw [app_def, hloc.fderiv_eq_zero, hu₁]
    simpa using (ha x₁ hx₁Ω).apply_fderiv_fderiv_nonpos hw hloc
  rw [L.app_sub hu2 (contDiffAt_const.mul hΦ2), L.app_const_mul hΦ2] at happ
  have hu₁pos : 0 < u x₁ := hu₁ ▸ mul_pos htpos hΦ₁
  have h1 := hLΦ x₁ hx₁Ω hu₁pos
  have h2 := hLu x₁ hx₁Ω hu₁pos
  have h3 := hlt x₁ hx₁Ω hu₁pos
  rcases h1.lt_or_eq with h | h
  · nlinarith [mul_neg_of_pos_of_neg htpos h]
  · rw [h, mul_zero, sub_zero] at happ
    linarith

omit [NormedSpace ℝ E] in
/-- The last hypothesis of `nonpos_of_supersolution` from the values of `u` on the frontier: if `u`
is continuous on `closure Ω`, `u ≤ 0` on the frontier, `Φ ≥ κ > 0`, and `u ≤ ε Φ` far away, then
`u ≤ ε Φ` outside a compact subset of `Ω`. -/
theorem exists_compact_of_frontier [ProperSpace E] {Ω : Set E} (hΩ : IsOpen Ω) {Φ u : E → ℝ}
    (hu : ContinuousOn u (closure Ω)) (hf : ∀ x ∈ frontier Ω, u x ≤ 0) {κ : ℝ} (hκ : 0 < κ)
    (hΦ : ∀ x ∈ Ω, κ ≤ Φ x) (hR : ∀ ε > 0, ∃ R, ∀ x ∈ Ω, R < ‖x‖ → u x ≤ ε * Φ x) :
    ∀ ε > 0, ∃ K ⊆ Ω, IsCompact K ∧ ∀ x ∈ Ω \ K, u x ≤ ε * Φ x := by
  intro ε hε
  obtain ⟨R, hR⟩ := hR ε hε
  have hS : IsCompact (closure Ω ∩ closedBall 0 R) :=
    (isCompact_closedBall 0 R).inter_left isClosed_closure
  have hSu : ContinuousOn u (closure Ω ∩ closedBall 0 R) := hu.mono inter_subset_left
  refine ⟨(closure Ω ∩ closedBall 0 R) ∩ u ⁻¹' Ici (ε * κ), ?_, ?_, ?_⟩
  · rintro x ⟨⟨hx, -⟩, hx'⟩
    by_contra hxΩ
    have : x ∈ frontier Ω := ⟨hx, by rwa [hΩ.interior_eq]⟩
    have h1 := hf x this
    have h2 : ε * κ ≤ u x := hx'
    nlinarith [mul_pos hε hκ]
  · exact hS.of_isClosed_subset (hSu.preimage_isClosed_of_isClosed hS.isClosed isClosed_Ici)
      inter_subset_left
  · rintro x ⟨hx, hxK⟩
    by_cases hxR : R < ‖x‖
    · exact hR x hx hxR
    · have h1 : x ∈ closure Ω ∩ closedBall 0 R :=
        ⟨subset_closure hx, by simpa using not_lt.1 hxR⟩
      have h2 : u x < ε * κ := by
        by_contra! h
        exact hxK ⟨h1, h⟩
      exact h2.le.trans (mul_le_mul_of_nonneg_left (hΦ x hx) hε.le)

end NormedSpace

section InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (L : SecondOrderOp E)
  {lam Lam d : ℝ} {ℓ : E →L[ℝ] ℝ}

/-! ### The supersolution in a slab -/

/-- The value of `L` at `exp (γ ℓ)`. -/
theorem app_exp_clm (γ : ℝ) (ℓ : E →L[ℝ] ℝ) (x : E) :
    L.app (fun y => Real.exp (γ * ℓ y)) x =
      Real.exp (γ * ℓ x) * (γ ^ 2 * L.a x (ℓ.smulRight ℓ) + γ * ℓ (L.b x) + L.c x) := by
  have hg : ∀ s : ℝ, HasDerivAt (fun s => Real.exp (γ * s)) (γ * Real.exp (γ * s)) s := fun s => by
    have := (Real.hasDerivAt_exp (γ * s)).comp s ((hasDerivAt_id s).const_mul γ)
    simpa [mul_comm, Function.comp_def] using this
  have h := L.app_comp (x := x) (φ := fun y => ℓ y) (φ' := fun _ => ℓ) (φ'' := 0)
    (g := fun s => Real.exp (γ * s)) (g' := fun s => γ * Real.exp (γ * s))
    (Eventually.of_forall fun y => ℓ.hasFDerivAt) (hasFDerivAt_const _ x)
    (Eventually.of_forall fun y => hg _) ((hg (ℓ x)).const_mul γ)
  rw [h, map_zero]
  ring

/-- The function `1 + exp (γ d) - exp (γ ℓ)`, a supersolution in the slab `|ℓ| ≤ d` for large
`γ`. -/
noncomputable def slabBarrier (γ d : ℝ) (ℓ : E →L[ℝ] ℝ) (x : E) : ℝ :=
  1 + Real.exp (γ * d) - Real.exp (γ * ℓ x)

theorem contDiff_slabBarrier (γ d : ℝ) (ℓ : E →L[ℝ] ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (slabBarrier γ d ℓ) :=
  contDiff_const.sub (Real.contDiff_exp.comp (contDiff_const.mul ℓ.contDiff))

theorem one_le_slabBarrier {γ : ℝ} (hγ : 0 ≤ γ) {x : E} (hx : |ℓ x| ≤ d) :
    1 ≤ slabBarrier γ d ℓ x := by
  have : Real.exp (γ * ℓ x) ≤ Real.exp (γ * d) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (abs_le.1 hx).2 hγ)
  unfold slabBarrier
  linarith

theorem slabBarrier_le (γ d : ℝ) (ℓ : E →L[ℝ] ℝ) (x : E) :
    slabBarrier γ d ℓ x ≤ 1 + Real.exp (γ * d) := by
  have := Real.exp_pos (γ * ℓ x)
  unfold slabBarrier
  linarith

theorem app_slabBarrier (γ d : ℝ) (ℓ : E →L[ℝ] ℝ) (x : E) :
    L.app (slabBarrier γ d ℓ) x = L.c x * slabBarrier γ d ℓ x -
      Real.exp (γ * ℓ x) * (γ ^ 2 * L.a x (ℓ.smulRight ℓ) + γ * ℓ (L.b x)) := by
  have h := L.app_sub (x := x) (u := fun _ => 1 + Real.exp (γ * d))
    (v := fun y => Real.exp (γ * ℓ y)) contDiffAt_const
    (Real.contDiff_exp.comp (contDiff_const.mul ℓ.contDiff)).contDiffAt
  rw [app_const, app_exp_clm] at h
  refine Eq.trans h ?_
  unfold slabBarrier
  ring

/-- The estimate behind the supersolutions in slabs: `k γ exp (-γ d)` is a lower bound for the terms
of second and first order of `exp (γ ℓ)`, if `k + Lam ≤ lam γ`. -/
theorem le_exp_mul_of_slab [CompleteSpace E] {k γ : ℝ} (hk : 0 ≤ k) (hγ : 0 < γ)
    (hkγ : k + Lam ≤ lam * γ) (hℓ : ‖ℓ‖ = 1) {x : E} (hx : |ℓ x| ≤ d)
    (ha : EllipticFunctional lam (L.a x)) (hb : ‖L.b x‖ ≤ Lam) :
    k * γ * Real.exp (-(γ * d)) ≤
      Real.exp (γ * ℓ x) * (γ ^ 2 * L.a x (ℓ.smulRight ℓ) + γ * ℓ (L.b x)) := by
  have h2 : lam ≤ L.a x (ℓ.smulRight ℓ) := by simpa [hℓ] using ha.mul_norm_sq_le_apply_smulRight ℓ
  have h3 : |ℓ (L.b x)| ≤ Lam := by
    have := ℓ.le_opNorm (L.b x)
    rw [hℓ, one_mul] at this
    exact this.trans hb
  have h4 : k ≤ γ * L.a x (ℓ.smulRight ℓ) + ℓ (L.b x) := by
    linarith [mul_le_mul_of_nonneg_left h2 hγ.le, (abs_le.1 h3).1]
  have h5 : Real.exp (-(γ * d)) ≤ Real.exp (γ * ℓ x) :=
    Real.exp_le_exp.2 (by linarith [mul_le_mul_of_nonneg_left (abs_le.1 hx).1 hγ.le])
  calc k * γ * Real.exp (-(γ * d)) = Real.exp (-(γ * d)) * (γ * k) := by ring
    _ ≤ Real.exp (γ * ℓ x) * (γ * (γ * L.a x (ℓ.smulRight ℓ) + ℓ (L.b x))) := by gcongr
    _ = _ := by ring

/-- **The supersolution in a slab.** With `γ = (Lam + lam) / lam` the function `slabBarrier γ d ℓ`
satisfies `L Φ ≤ -(Lam + lam) exp (-γ d)` at each point of the slab `|ℓ| ≤ d` where `a` is elliptic
with the constant `lam`, `‖b‖ ≤ Lam` and `c ≤ 0`. -/
theorem app_slabBarrier_le [CompleteSpace E] (hl : 0 < lam) (hℓ : ‖ℓ‖ = 1) {x : E}
    (hx : |ℓ x| ≤ d) (ha : EllipticFunctional lam (L.a x)) (hb : ‖L.b x‖ ≤ Lam)
    (hc : L.c x ≤ 0) :
    L.app (slabBarrier ((Lam + lam) / lam) d ℓ) x
      ≤ -((Lam + lam) * Real.exp (-((Lam + lam) / lam * d))) := by
  have hLam : 0 ≤ Lam := (norm_nonneg _).trans hb
  set γ := (Lam + lam) / lam with hγ
  have hγ0 : 0 < γ := by positivity
  have hγl : lam * γ = Lam + lam := by rw [hγ]; field_simp
  rw [app_slabBarrier]
  have h1 : L.c x * slabBarrier γ d ℓ x ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hc (zero_le_one.trans (one_le_slabBarrier hγ0.le hx))
  have h2 := L.le_exp_mul_of_slab hl.le hγ0 (by linarith) hℓ hx ha hb
  rw [hγl] at h2
  linarith

/-- The constant in `abs_le_add_mul`: with `γ = (Lam + lam) / lam` it is
`(1 + exp (γ d)) * exp (γ d) / (Lam + lam)`. It scales like the inverse of the operator
(`slabConst_mul_mul`), so for a fixed quotient `Lam / lam` it is of the order `1 / lam`. -/
noncomputable def slabConst (lam Lam d : ℝ) : ℝ :=
  (1 + Real.exp ((Lam + lam) / lam * d)) / ((Lam + lam) * Real.exp (-((Lam + lam) / lam * d)))

theorem slabConst_nonneg (hl : 0 < lam) (hL : 0 ≤ Lam) : 0 ≤ slabConst lam Lam d := by
  unfold slabConst
  positivity

/-- The constant for the operator `t L`. -/
theorem slabConst_mul_mul {t : ℝ} (ht : t ≠ 0) (lam Lam d : ℝ) :
    slabConst (t * lam) (t * Lam) d = t⁻¹ * slabConst lam Lam d := by
  unfold slabConst
  rw [← mul_add, mul_div_mul_left _ _ ht, mul_assoc, ← div_div, div_eq_mul_inv _ t]
  ring

/-! ### Bounded open sets -/

variable [FiniteDimensional ℝ E] {Ω : Set E} {u v : E → ℝ}

/-- One-sided bound: if `u ≤ m` on the frontier, `m ≥ 0`, and `L u ≥ -F` where `u > 0`, then
`u ≤ m + C F` with the constant `C = slabConst lam Lam d` for a set of width `2 d`. -/
theorem le_add_mul_of_frontier (hΩ : IsOpen Ω) (hbd : Bornology.IsBounded Ω) (hl : 0 < lam)
    (hℓ : ‖ℓ‖ = 1) (hd : ∀ x ∈ Ω, |ℓ x| ≤ d) (ha : ∀ x ∈ Ω, EllipticFunctional lam (L.a x))
    (hb : ∀ x ∈ Ω, ‖L.b x‖ ≤ Lam) (hc : ∀ x ∈ Ω, L.c x ≤ 0) (hu : ContDiffOn ℝ 2 u Ω)
    (huc : ContinuousOn u (closure Ω)) {m F : ℝ} (hm : 0 ≤ m) (hF : 0 ≤ F)
    (hf : ∀ x ∈ frontier Ω, u x ≤ m) (hLu : ∀ x ∈ Ω, 0 < u x → -F ≤ L.app u x) :
    ∀ x ∈ Ω, u x ≤ m + slabConst lam Lam d * F := by
  have hcomp := FiniteDimensional.completeSpace ℝ E
  have hprop := FiniteDimensional.proper_real E
  rcases Ω.eq_empty_or_nonempty with rfl | ⟨z, hz⟩
  · simp
  have hLam : 0 ≤ Lam := (norm_nonneg _).trans (hb z hz)
  set γ := (Lam + lam) / lam with hγ
  have hγ0 : 0 < γ := by positivity
  set κ := (Lam + lam) * Real.exp (-(γ * d)) with hκ
  have hκ0 : 0 < κ := by positivity
  set Φ := slabBarrier γ d ℓ with hΦ
  have hΦ1 : ∀ x ∈ Ω, 1 ≤ Φ x := fun x hx => one_le_slabBarrier hγ0.le (hd x hx)
  have hΦC : ContDiff ℝ 2 Φ := contDiff_slabBarrier γ d ℓ
  have hLΦ : ∀ x ∈ Ω, L.app Φ x ≤ -κ := fun x hx =>
    L.app_slabBarrier_le hl hℓ (hd x hx) (ha x hx) (hb x hx) (hc x hx)
  have hFκ : 0 ≤ F / κ := by positivity
  set w : E → ℝ := fun x => u x - (m + F / κ * Φ x) with hw
  have hwC : ContDiffOn ℝ 2 w Ω :=
    hu.sub (contDiffOn_const.add (contDiffOn_const.mul hΦC.contDiffOn))
  have hwc : ContinuousOn w (closure Ω) :=
    huc.sub (continuousOn_const.add (continuousOn_const.mul hΦC.continuous.continuousOn))
  have hclos : closure Ω ⊆ {x | |ℓ x| ≤ d} := closure_minimal hd
    (isClosed_le (continuous_abs.comp ℓ.continuous) continuous_const)
  have key : ∀ x ∈ Ω, w x ≤ 0 := by
    have hwpos : ∀ x ∈ Ω, 0 < w x → 0 < u x := fun x hx h => by
      have h1 := mul_nonneg hFκ (zero_le_one.trans (hΦ1 x hx))
      have h2 : 0 < u x - (m + F / κ * Φ x) := h
      linarith
    have hLw : ∀ x ∈ Ω, 0 < w x → 0 ≤ L.app w x := fun x hx h => by
      have hux := hu.contDiffAt (hΩ.mem_nhds hx)
      have h1 : L.app w x = L.app u x - (L.c x * m + F / κ * L.app Φ x) := by
        rw [L.app_sub hux (contDiffAt_const.add (contDiffAt_const.mul hΦC.contDiffAt)),
          L.app_add contDiffAt_const (contDiffAt_const.mul hΦC.contDiffAt), app_const,
          L.app_const_mul hΦC.contDiffAt]
      have h2 := hLu x hx (hwpos x hx h)
      have h3 : F / κ * L.app Φ x ≤ F / κ * -κ := mul_le_mul_of_nonneg_left (hLΦ x hx) hFκ
      have h4 : F / κ * -κ = -F := by field_simp
      have h5 := mul_nonpos_of_nonpos_of_nonneg (hc x hx) hm
      rw [h1]
      linarith
    refine L.nonpos_of_supersolution hΩ (fun x hx => (ha x hx).mono hl.le) hΦC.contDiffOn hwC
      (fun x hx => one_pos.trans_le (hΦ1 x hx)) (fun x hx _ => ?_) hLw (fun x hx h => ?_)
      (exists_compact_of_frontier hΩ hwc (fun x hx => ?_) one_pos hΦ1 fun ε _ => ?_)
    · have := hLΦ x hx
      linarith
    · have h1 := hLΦ x hx
      have h2 := hLw x hx h
      linarith
    · have h1 : 1 ≤ Φ x := one_le_slabBarrier hγ0.le (hclos (frontier_subset_closure hx))
      have h2 := mul_nonneg hFκ (zero_le_one.trans h1)
      have h3 := hf x hx
      change u x - (m + F / κ * Φ x) ≤ 0
      linarith
    · obtain ⟨R, hR⟩ := hbd.subset_closedBall 0
      refine ⟨R, fun x hx h => absurd (hR hx) ?_⟩
      simpa using h
  intro x hx
  have h1 : u x - (m + F / κ * Φ x) ≤ 0 := key x hx
  have h2 : F / κ * Φ x ≤ F / κ * (1 + Real.exp (γ * d)) :=
    mul_le_mul_of_nonneg_left (slabBarrier_le γ d ℓ x) hFκ
  have h3 : slabConst lam Lam d * F = F / κ * (1 + Real.exp (γ * d)) := by
    unfold slabConst
    rw [← hγ, ← hκ]
    ring
  linarith

omit [FiniteDimensional ℝ E] in
/-- In a nontrivial space there is a covector of norm one, and it is bounded on bounded sets. -/
theorem exists_slab [Nontrivial E] (hbd : Bornology.IsBounded Ω) :
    ∃ (ℓ : E →L[ℝ] ℝ) (d : ℝ), ‖ℓ‖ = 1 ∧ ∀ x ∈ Ω, |ℓ x| ≤ d := by
  obtain ⟨e, he⟩ := exists_norm_eq E zero_le_one
  obtain ⟨R, hR⟩ := hbd.subset_closedBall 0
  have h1 : ‖innerBilin E e‖ = 1 := (innerSL_apply_norm ℝ e).trans he
  refine ⟨innerBilin E e, R, h1, fun x hx => ?_⟩
  have h2 := (innerBilin E e).le_opNorm x
  rw [h1, one_mul] at h2
  exact h2.trans (by simpa using hR hx)

section Bounded

variable [Nontrivial E] (hΩ : IsOpen Ω) (hbd : Bornology.IsBounded Ω) (hl : 0 < lam)
  (ha : ∀ x ∈ Ω, EllipticFunctional lam (L.a x)) (hb : ∀ x ∈ Ω, ‖L.b x‖ ≤ Lam)
  (hc : ∀ x ∈ Ω, L.c x ≤ 0)

include hΩ hbd hl ha hb hc

/-- **Weak maximum principle.** `Ω` is bounded and open, `a` is elliptic with a constant
`lam > 0`, `b` is bounded and `c ≤ 0`. If `L u ≥ 0` where `u > 0`, and `u ≤ 0` on the frontier,
then `u ≤ 0`. -/
theorem nonpos_of_frontier (hu : ContDiffOn ℝ 2 u Ω) (huc : ContinuousOn u (closure Ω))
    (hf : ∀ x ∈ frontier Ω, u x ≤ 0) (hLu : ∀ x ∈ Ω, 0 < u x → 0 ≤ L.app u x) :
    ∀ x ∈ closure Ω, u x ≤ 0 := by
  obtain ⟨ℓ, d, hℓ, hd⟩ := exists_slab hbd
  intro x hx
  rw [closure_eq_self_union_frontier] at hx
  rcases hx with hx | hx
  · simpa using L.le_add_mul_of_frontier hΩ hbd hl hℓ hd ha hb hc hu huc le_rfl le_rfl hf
      (by simpa using hLu) x hx
  · exact hf x hx

/-- **Comparison principle**: `L v ≤ L u` in `Ω` and `u ≤ v` on the frontier imply `u ≤ v`. -/
theorem le_of_app_le (hu : ContDiffOn ℝ 2 u Ω) (huc : ContinuousOn u (closure Ω))
    (hv : ContDiffOn ℝ 2 v Ω) (hvc : ContinuousOn v (closure Ω))
    (hf : ∀ x ∈ frontier Ω, u x ≤ v x) (hLuv : ∀ x ∈ Ω, L.app v x ≤ L.app u x) :
    ∀ x ∈ closure Ω, u x ≤ v x := by
  intro x hx
  refine sub_nonpos.1 (L.nonpos_of_frontier (u := fun x => u x - v x) hΩ hbd hl ha hb hc
    (hu.sub hv) (huc.sub hvc) (fun y hy => sub_nonpos.2 (hf y hy)) (fun y hy _ => ?_) x hx)
  rw [L.app_sub (hu.contDiffAt (hΩ.mem_nhds hy)) (hv.contDiffAt (hΩ.mem_nhds hy))]
  exact sub_nonneg.2 (hLuv y hy)

/-- **Uniqueness for the Dirichlet problem.** -/
theorem eqOn_of_app_eq (hu : ContDiffOn ℝ 2 u Ω) (huc : ContinuousOn u (closure Ω))
    (hv : ContDiffOn ℝ 2 v Ω) (hvc : ContinuousOn v (closure Ω)) (hf : EqOn u v (frontier Ω))
    (hLuv : EqOn (L.app u) (L.app v) Ω) : EqOn u v (closure Ω) := fun x hx =>
  le_antisymm
    (L.le_of_app_le hΩ hbd hl ha hb hc hu huc hv hvc (fun _ hy => (hf hy).le)
      (fun _ hy => (hLuv hy).ge) x hx)
    (L.le_of_app_le hΩ hbd hl ha hb hc hv hvc hu huc (fun _ hy => (hf hy).ge)
      (fun _ hy => (hLuv hy).le) x hx)

omit [Nontrivial E] in
/-- **Bound for the Dirichlet problem.** If `|u| ≤ m` on the frontier and `|L u| ≤ F` in `Ω`, then
`|u| ≤ m + C F`, where `C = slabConst lam Lam d` depends only on `lam`, on the bound `Lam` of `b`
and on the width `2 d` of `Ω` in one direction. -/
theorem abs_le_add_mul (hℓ : ‖ℓ‖ = 1) (hd : ∀ x ∈ Ω, |ℓ x| ≤ d) (hu : ContDiffOn ℝ 2 u Ω)
    (huc : ContinuousOn u (closure Ω)) {m F : ℝ} (hm : 0 ≤ m) (hF : 0 ≤ F)
    (hf : ∀ x ∈ frontier Ω, |u x| ≤ m) (hLu : ∀ x ∈ Ω, |L.app u x| ≤ F) :
    ∀ x ∈ Ω, |u x| ≤ m + slabConst lam Lam d * F := by
  intro x hx
  refine abs_le.2 ⟨?_, ?_⟩
  · have := L.le_add_mul_of_frontier (u := fun y => -u y) hΩ hbd hl hℓ hd ha hb hc hu.neg huc.neg
      hm hF (fun y hy => by linarith [(abs_le.1 (hf y hy)).1])
      (fun y hy _ => by rw [app_neg]; linarith [(abs_le.1 (hLu y hy)).2]) x hx
    linarith
  · exact L.le_add_mul_of_frontier hΩ hbd hl hℓ hd ha hb hc hu huc hm hF
      (fun y hy => (abs_le.1 (hf y hy)).2) (fun y hy _ => (abs_le.1 (hLu y hy)).1) x hx

omit hc in
/-- For `c = 0` the maximum of a subsolution is attained on the frontier, whatever its sign. -/
theorem le_of_frontier_of_c_eq_zero (hc : ∀ x ∈ Ω, L.c x = 0) (hu : ContDiffOn ℝ 2 u Ω)
    (huc : ContinuousOn u (closure Ω)) {m : ℝ} (hf : ∀ x ∈ frontier Ω, u x ≤ m)
    (hLu : ∀ x ∈ Ω, 0 ≤ L.app u x) : ∀ x ∈ closure Ω, u x ≤ m := by
  refine L.le_of_app_le hΩ hbd hl ha hb (fun x hx => (hc x hx).le) hu huc contDiffOn_const
    continuousOn_const hf fun x hx => ?_
  rw [app_const, hc x hx, zero_mul]
  exact hLu x hx

end Bounded

/-! ### Narrow sets -/

/-- **Maximum principle in narrow sets.** For given bounds `‖b‖ ≤ Lam`, `c ≤ c₀` there is a width
`d₀ > 0` such that the maximum principle holds in every bounded open set `Ω` which lies in a slab
`|ℓ| ≤ d₀`, `‖ℓ‖ = 1`. The coefficient `c` may be positive. -/
theorem exists_nonpos_of_narrow (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (hl : 0 < lam) (hLam : 0 ≤ Lam) (c₀ : ℝ) :
    ∃ d₀ > 0, ∀ (L : SecondOrderOp E) (Ω : Set E) (ℓ : E →L[ℝ] ℝ) (u : E → ℝ), IsOpen Ω →
      Bornology.IsBounded Ω → ‖ℓ‖ = 1 → (∀ x ∈ Ω, |ℓ x| ≤ d₀) →
      (∀ x ∈ Ω, EllipticFunctional lam (L.a x)) → (∀ x ∈ Ω, ‖L.b x‖ ≤ Lam) →
      (∀ x ∈ Ω, L.c x ≤ c₀) → ContDiffOn ℝ 2 u Ω → ContinuousOn u (closure Ω) →
      (∀ x ∈ frontier Ω, u x ≤ 0) → (∀ x ∈ Ω, 0 < u x → 0 ≤ L.app u x) →
      ∀ x ∈ closure Ω, u x ≤ 0 := by
  have hcomp := FiniteDimensional.completeSpace ℝ E
  have hprop := FiniteDimensional.proper_real E
  set c₁ := max c₀ 0
  have hc₁ : 0 ≤ c₁ := le_max_right _ _
  set γ := (Lam + c₁ + 1) / lam + 1 with hγ
  have hγ1 : 1 ≤ γ := by rw [hγ]; linarith [show 0 ≤ (Lam + c₁ + 1) / lam by positivity]
  have hγ2 : Lam + c₁ + 1 ≤ lam * γ := by
    have : lam * γ = Lam + c₁ + 1 + lam := by rw [hγ]; field_simp
    linarith
  -- the bound for `L Φ` tends to `-1` for `d → 0`
  have hlim : Tendsto (fun d : ℝ => c₁ * (1 + Real.exp (γ * d) - Real.exp (-(γ * d)))
      - (c₁ + 1) * Real.exp (-(γ * d))) (𝓝 0) (𝓝 (-1)) := by
    have : Continuous fun d : ℝ => c₁ * (1 + Real.exp (γ * d) - Real.exp (-(γ * d)))
      - (c₁ + 1) * Real.exp (-(γ * d)) := by fun_prop
    simpa using this.tendsto 0
  obtain ⟨d₀, hd₀, hd₀'⟩ : ∃ d₀ > 0, c₁ * (1 + Real.exp (γ * d₀) - Real.exp (-(γ * d₀)))
      - (c₁ + 1) * Real.exp (-(γ * d₀)) < 0 := by
    have h1 := (hlim.eventually (gt_mem_nhds (show (-1 : ℝ) < 0 by norm_num)))
    obtain ⟨d, h2, h3⟩ := ((h1.filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] 0)).exists
    exact ⟨d, h3, h2⟩
  refine ⟨d₀, hd₀, ?_⟩
  intro L Ω ℓ u hΩ hbd hℓ hd ha hb hc hu huc hf hLu
  have hγ0 : 0 < γ := by linarith
  have hΦ1 : ∀ x ∈ Ω, 1 ≤ slabBarrier γ d₀ ℓ x := fun x hx => one_le_slabBarrier hγ0.le (hd x hx)
  have hLΦ : ∀ x ∈ Ω, L.app (slabBarrier γ d₀ ℓ) x < 0 := by
    intro x hx
    rw [app_slabBarrier]
    have h6 := L.le_exp_mul_of_slab (k := c₁ + 1) (by linarith) hγ0 (by linarith) hℓ (hd x hx)
      (ha x hx) (hb x hx)
    have h5 : Real.exp (-(γ * d₀)) ≤ Real.exp (γ * ℓ x) :=
      Real.exp_le_exp.2 (by linarith [mul_le_mul_of_nonneg_left (abs_le.1 (hd x hx)).1 hγ0.le])
    have h9 : (c₁ + 1) * Real.exp (-(γ * d₀)) ≤ (c₁ + 1) * γ * Real.exp (-(γ * d₀)) := by
      gcongr
      exact le_mul_of_one_le_right (by linarith) hγ1
    have h7 : L.c x * slabBarrier γ d₀ ℓ x ≤
        c₁ * (1 + Real.exp (γ * d₀) - Real.exp (-(γ * d₀))) := by
      have h8 : slabBarrier γ d₀ ℓ x ≤ 1 + Real.exp (γ * d₀) - Real.exp (-(γ * d₀)) := by
        unfold slabBarrier; linarith
      exact (mul_le_mul_of_nonneg_right ((hc x hx).trans (le_max_left _ _))
        (zero_le_one.trans (hΦ1 x hx))).trans (mul_le_mul_of_nonneg_left h8 hc₁)
    linarith
  intro x hx
  rw [closure_eq_self_union_frontier] at hx
  rcases hx with hx | hx
  · refine L.nonpos_of_supersolution hΩ (fun x hx => (ha x hx).mono hl.le)
      (contDiff_slabBarrier γ d₀ ℓ).contDiffOn hu (fun x hx => one_pos.trans_le (hΦ1 x hx))
      (fun x hx _ => (hLΦ x hx).le) hLu (fun x hx h => (hLΦ x hx).trans_le (hLu x hx h))
      (exists_compact_of_frontier hΩ huc hf one_pos hΦ1 fun ε _ => ?_) x hx
    obtain ⟨R, hR⟩ := hbd.subset_closedBall 0
    refine ⟨R, fun x hx h => absurd (hR hx) ?_⟩
    simpa using h
  · exact hf x hx

/-! ### Example: the torsion function of the unit ball -/

open EllipticFunctional

/-- The coefficients of the Laplace operator satisfy the hypotheses of the maximum principles. -/
example (x : E) : EllipticFunctional 1 ((laplacian E).a x) ∧
    ‖(laplacian E).b x‖ ≤ 0 ∧ (laplacian E).c x ≤ 0 :=
  ⟨ellipticFunctional_laplace, by simp [laplacian], le_rfl⟩

/-- The only solution of `Δ u = 1` in the unit ball with `u = 0` on the unit sphere is
`u x = (‖x‖ ^ 2 - 1) / (2 n)`, `n = dim E`; its value at the centre is `-1 / (2 n)`. -/
example [Nontrivial E] (hu : ContDiffOn ℝ 2 u (ball 0 1))
    (huc : ContinuousOn u (closedBall 0 1)) (h1 : ∀ x ∈ ball (0 : E) 1, (laplacian E).app u x = 1)
    (h2 : ∀ x ∈ sphere (0 : E) 1, u x = 0) :
    (∀ x ∈ closedBall (0 : E) 1, u x = (2 * (Module.finrank ℝ E : ℝ))⁻¹ * (‖x - 0‖ ^ 2 - 1)) ∧
      u 0 = -(2 * (Module.finrank ℝ E : ℝ))⁻¹ := by
  have hn : (Module.finrank ℝ E : ℝ) ≠ 0 := by
    exact_mod_cast (Module.finrank_pos (R := ℝ) (M := E)).ne'
  have hq : ContDiff ℝ 2 fun x : E => ‖x - 0‖ ^ 2 := (contDiff_id.sub contDiff_const).norm_sq ℝ
  have hv : ContDiff ℝ 2 fun x : E => (2 * (Module.finrank ℝ E : ℝ))⁻¹ * (‖x - 0‖ ^ 2 - 1) :=
    contDiff_const.mul (hq.sub contDiff_const)
  have h0 : closure (ball (0 : E) 1) = closedBall 0 1 := closure_ball 0 one_ne_zero
  have key : EqOn u (fun x : E => (2 * (Module.finrank ℝ E : ℝ))⁻¹ * (‖x - 0‖ ^ 2 - 1))
      (closure (ball 0 1)) := by
    refine (laplacian E).eqOn_of_app_eq isOpen_ball isBounded_ball one_pos
      (fun _ _ => ellipticFunctional_laplace) (Lam := 0) (fun _ _ => by simp [laplacian])
      (fun _ _ => le_rfl) hu (h0 ▸ huc) hv.contDiffOn hv.continuous.continuousOn ?_ ?_
    · intro x hx
      rw [frontier_ball 0 one_ne_zero] at hx
      have h3 : ‖x‖ = 1 := by simpa using hx
      simp [h2 x hx, h3]
    · intro x hx
      rw [h1 x hx, app_const_mul _ (hq.sub contDiff_const).contDiffAt,
        app_sub _ hq.contDiffAt contDiffAt_const, app_const, laplacian_app_norm_sub_sq]
      simp [laplacian]
      field_simp
  rw [h0] at key
  exact ⟨key, by simpa using key (mem_closedBall_self zero_le_one)⟩

end InnerProductSpace

end SecondOrderOp
