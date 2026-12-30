/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Elliptic.MaxPrinciple.Strong
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.Separation

/-!
# Barriers at the boundary

A bounded open set `Ω` satisfies the exterior ball condition if every point `y` of the frontier is
the only point of `closure Ω` in some closed ball. Balls and convex open sets satisfy it. Under this
condition solutions of elliptic equations with bounded right side are continuous at the frontier,
with a modulus of continuity that depends only on the bounds.

* `ExteriorBall`: the exterior ball condition; `Convex.exteriorBall`, `exteriorBall_ball`.
* `SecondOrderOp.exists_barrier`: a function which vanishes on a sphere and is a supersolution
  near it, with an arbitrarily negative right side.
* `SecondOrderOp.boundary_modulus`: the **modulus of continuity at the frontier**;
  `SecondOrderOp.exists_abs_le_add_of_infDist_lt`: the same, uniformly along the frontier.
* `SecondOrderOp.abs_le_of_c_le_neg`: a bounded solution is small where `c` is very negative.

## References

* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Section 6.3.
-/

open Filter Set Metric
open EllipticFunctional (innerBilin innerBilin_apply)
open scoped Topology InnerProductSpace

/-! ### The exterior ball condition -/

section ExteriorBall

variable {E : Type*} [NormedAddCommGroup E] {Ω : Set E} {p y : E} {ρ : ℝ}

/-- The **exterior ball condition**: every point `y` of the frontier is the only point of
`closure Ω` in some closed ball. The radius of the ball may depend on `y`. -/
def ExteriorBall (Ω : Set E) : Prop :=
  ∀ y ∈ frontier Ω, ∃ p, ∃ ρ > 0, closedBall p ρ ∩ closure Ω = {y}

/-- The point `y` is on the sphere. -/
theorem norm_sub_eq_of_closedBall_inter (hΩ : IsOpen Ω) (hy : y ∈ frontier Ω)
    (h : closedBall p ρ ∩ closure Ω = {y}) : ‖y - p‖ = ρ := by
  have h1 : y ∈ closedBall p ρ ∩ closure Ω := by rw [h]; rfl
  refine le_antisymm (mem_closedBall_iff_norm.1 h1.1) (not_lt.1 fun h2 => ?_)
  obtain ⟨z, hz, hzΩ⟩ := mem_closure_iff.1 h1.2 (ball p ρ) isOpen_ball (mem_ball_iff_norm.2 h2)
  have h3 : z ∈ closedBall p ρ ∩ closure Ω := ⟨ball_subset_closedBall hz, subset_closure hzΩ⟩
  rw [h, mem_singleton_iff] at h3
  rw [hΩ.frontier_eq] at hy
  exact hy.2 (h3 ▸ hzΩ)

/-- The points of `closure Ω` are not in the open ball. -/
theorem le_norm_sub_of_closedBall_inter (hΩ : IsOpen Ω) (hy : y ∈ frontier Ω)
    (h : closedBall p ρ ∩ closure Ω = {y}) {x : E} (hx : x ∈ closure Ω) : ρ ≤ ‖x - p‖ := by
  by_contra! hlt
  have h1 : x ∈ closedBall p ρ ∩ closure Ω := ⟨mem_closedBall_iff_norm.2 hlt.le, hx⟩
  rw [h, mem_singleton_iff] at h1
  exact hlt.ne (h1 ▸ norm_sub_eq_of_closedBall_inter hΩ hy h)

variable [InnerProductSpace ℝ E]

/-- If a ball with `y` on its sphere does not meet `Ω`, then the closed ball of half the radius
which touches the sphere at `y` meets `closure Ω` only in `y`. -/
theorem closedBall_inter_closure_eq_of_ball_inter (hy : y ∈ closure Ω) (hyp : ‖y - p‖ = ρ)
    (hρ : 0 < ρ) (h : ball p ρ ∩ Ω = ∅) :
    closedBall ((2 : ℝ)⁻¹ • (p + y)) (ρ / 2) ∩ closure Ω = {y} := by
  have h0 : ball p ρ ∩ closure Ω = ∅ :=
    disjoint_iff_inter_eq_empty.1 ((disjoint_iff_inter_eq_empty.2 h).closure_right isOpen_ball)
  set q : E := (2 : ℝ)⁻¹ • (p + y) with hq
  refine Subset.antisymm (fun z hz => ?_) (singleton_subset_iff.2 ⟨?_, hy⟩)
  · by_contra hzy
    have h1 := parallelogram_law_with_norm ℝ (z - q) (q - p)
    have h2 : z - q + (q - p) = z - p := by abel
    have h3 : z - q - (q - p) = z - y := by rw [hq]; module
    have h4 : ‖q - p‖ = ρ / 2 := by
      rw [show q - p = (2 : ℝ)⁻¹ • (y - p) by rw [hq]; module, norm_smul, hyp]
      norm_num
      ring
    have h5 := mem_closedBall_iff_norm.1 hz.1
    have h6 : 0 < ‖z - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hzy)
    rw [h2, h3, h4] at h1
    have h7 : ‖z - p‖ < ρ := by
      refine lt_of_pow_lt_pow_left₀ 2 hρ.le ?_
      nlinarith [norm_nonneg (z - q)]
    exact eq_empty_iff_forall_notMem.1 h0 z ⟨mem_ball_iff_norm.2 h7, hz.2⟩
  · rw [mem_closedBall_iff_norm, show y - q = (2 : ℝ)⁻¹ • (y - p) by rw [hq]; module, norm_smul,
      hyp]
    norm_num
    linarith

/-- Convex open sets satisfy the exterior ball condition. -/
theorem Convex.exteriorBall [CompleteSpace E] (hc : Convex ℝ Ω) (hΩ : IsOpen Ω) :
    ExteriorBall Ω := by
  intro y hy
  rw [hΩ.frontier_eq] at hy
  obtain ⟨f, hf⟩ := geometric_hahn_banach_open_point hc hΩ hy.2
  set w : E := (InnerProductSpace.toDual ℝ E).symm f with hw
  have hfw : ∀ x, f x = ⟪w, x⟫_ℝ := fun x => (InnerProductSpace.toDual_symm_apply).symm
  have hw0 : 0 < ‖w‖ := by
    refine norm_pos_iff.2 fun h0 => ?_
    obtain ⟨z, hz⟩ := closure_nonempty_iff.1 ⟨y, hy.1⟩
    have h1 := hf z hz
    rw [hfw, hfw, h0, inner_zero_left, inner_zero_left] at h1
    exact lt_irrefl _ h1
  have h1 : ‖y - (y + ‖w‖⁻¹ • w)‖ = 1 := by
    rw [sub_add_cancel_left, norm_neg, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ hw0.ne']
  refine ⟨_, 1 / 2, by norm_num, closedBall_inter_closure_eq_of_ball_inter hy.1 h1 one_pos ?_⟩
  refine eq_empty_iff_forall_notMem.2 fun z ⟨hz, hzΩ⟩ => ?_
  have h2 := hf z hzΩ
  have h3 := real_inner_le_norm w (y + ‖w‖⁻¹ • w - z)
  have h4 := mem_ball_iff_norm'.1 hz
  rw [hfw, hfw] at h2
  rw [inner_sub_right, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
    show ‖w‖⁻¹ * ‖w‖ ^ 2 = ‖w‖ by field_simp] at h3
  have h5 : ‖w‖ * ‖y + ‖w‖⁻¹ • w - z‖ < ‖w‖ * 1 := by gcongr
  linarith

theorem exteriorBall_ball [CompleteSpace E] (x : E) (r : ℝ) : ExteriorBall (ball x r) :=
  (convex_ball x r).exteriorBall isOpen_ball

end ExteriorBall

namespace SecondOrderOp

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {lam Lam : ℝ}

/-! ### The barrier -/

/-- **The barrier.** For given `A`, `F` there is a function `w` with `w = 0` on the sphere with the
radius `ρ` about `p`, `w ≥ 0` outside of it, `w ≥ A` for `‖x - p‖ ≥ 2 ρ`, which is not much smaller
than `0` slightly inside of the sphere, and such that `L (w + δ) ≤ -F` at each point of the shell
`ρ / 2 ≤ ‖x - p‖ ≤ 2 ρ` with `w + δ ≥ 0`, for all operators with the given bounds and `c ≤ 0`. -/
theorem exists_barrier [CompleteSpace E] (hl : 0 < lam) (hLam : 0 ≤ Lam) (p : E) {ρ : ℝ}
    (hρ : 0 < ρ) {A F : ℝ} (hA : 0 ≤ A) (hF : 0 ≤ F) :
    ∃ w : E → ℝ, ContDiff ℝ 2 w ∧ (∀ x, ‖x - p‖ = ρ → w x = 0) ∧ (∀ x, ρ ≤ ‖x - p‖ → 0 ≤ w x) ∧
      (∀ x, 2 * ρ ≤ ‖x - p‖ → A ≤ w x) ∧
      (∀ δ > 0, ∃ r, ρ / 2 ≤ r ∧ r < ρ ∧ ∀ x, r ≤ ‖x - p‖ → -δ ≤ w x) ∧
      ∀ (L : SecondOrderOp E) (x : E) (δ : ℝ), ρ / 2 ≤ ‖x - p‖ → ‖x - p‖ ≤ 2 * ρ →
        EllipticFunctional lam (L.a x) → L.a x (innerBilin E) ≤ Lam → ‖L.b x‖ ≤ Lam → L.c x ≤ 0 →
        0 ≤ w x + δ → L.app (fun y => w y + δ) x ≤ -F := by
  obtain ⟨γ, hγ, hγ'⟩ := exists_gaussian_subsolution E hl hLam (half_pos hρ) (2 * ρ)
  -- the value of the Gaussian function as a function of the radius
  set G : ℝ → ℝ := fun r => Real.exp (-γ * r ^ 2) with hG
  have hGx : ∀ x, gaussian γ p x = G ‖x - p‖ := fun x => rfl
  have hG0 : ∀ r, 0 < G r := fun r => Real.exp_pos _
  have hGanti : ∀ r s, 0 ≤ r → r ≤ s → G s ≤ G r := fun r s hr hrs => by
    refine Real.exp_le_exp.2 ?_
    have : r ^ 2 ≤ s ^ 2 := by gcongr
    nlinarith
  have hGlt : 0 < G ρ - G (2 * ρ) := by
    refine sub_pos.2 (Real.exp_lt_exp.2 ?_)
    nlinarith [mul_pos hγ (pow_pos hρ 2)]
  set A' : ℝ := A / (G ρ - G (2 * ρ)) + F / G (2 * ρ) with hA'
  have hA'0 : 0 ≤ A' := add_nonneg (div_nonneg hA hGlt.le) (div_nonneg hF (hG0 _).le)
  have hA'A : A ≤ A' * (G ρ - G (2 * ρ)) := by
    rw [hA', add_mul, div_mul_cancel₀ _ hGlt.ne']
    exact le_add_of_nonneg_right (mul_nonneg (div_nonneg hF (hG0 _).le) hGlt.le)
  have hA'F : F ≤ A' * G (2 * ρ) := by
    rw [hA', add_mul, div_mul_cancel₀ _ (hG0 _).ne']
    exact le_add_of_nonneg_left (mul_nonneg (div_nonneg hA hGlt.le) (hG0 _).le)
  have hgC : ContDiff ℝ 2 (gaussian γ p) := contDiff_gaussian γ p
  refine ⟨fun x => -A' * gaussian γ p x + A' * G ρ, (contDiff_const.mul hgC).add contDiff_const,
    fun x hx => ?_, fun x hx => ?_, fun x hx => ?_, fun δ hδ => ?_, ?_⟩
  · simp only [hGx, hx]
    ring
  · simp only [hGx]
    have := mul_le_mul_of_nonneg_left (hGanti _ _ hρ.le hx) hA'0
    linarith
  · simp only [hGx]
    have := mul_le_mul_of_nonneg_left (hGanti _ _ (by positivity) hx) hA'0
    linarith
  · have h1 : ContinuousAt (fun r => -A' * G r + A' * G ρ) ρ := by
      simp only [hG]
      fun_prop
    have h2 := h1.tendsto
    rw [show -A' * G ρ + A' * G ρ = 0 by ring] at h2
    have h3 : ∀ᶠ r in 𝓝[<] ρ, r ∈ Ioo (ρ / 2) ρ := Ioo_mem_nhdsLT (by linarith)
    obtain ⟨r, hr, hrδ⟩ := (h3.and ((h2.mono_left nhdsWithin_le_nhds).eventually
      (lt_mem_nhds (neg_lt_zero.2 hδ)))).exists
    refine ⟨r, hr.1.le, hr.2, fun x hx => hrδ.le.trans ?_⟩
    simp only [hGx]
    have := mul_le_mul_of_nonneg_left (hGanti _ _ (by linarith [hr.1]) hx) hA'0
    linarith
  · intro L x δ h1 h2 ha hL hb hc hw
    have h3 := hγ' γ le_rfl L p x h1 h2 ha hL hb
    have h4 : L.app (fun y => -A' * gaussian γ p y + A' * G ρ + δ) x =
        -A' * (L.app (gaussian γ p) x - L.c x * gaussian γ p x) +
          L.c x * (-A' * gaussian γ p x + A' * G ρ + δ) := by
      simp only [add_assoc]
      rw [app_add _ (contDiff_const.mul hgC).contDiffAt contDiffAt_const,
        app_const_mul _ hgC.contDiffAt, app_const]
      ring
    rw [h4]
    have h5 : G (2 * ρ) ≤ L.app (gaussian γ p) x - L.c x * gaussian γ p x := by
      refine le_trans ?_ h3
      have h6 := hGanti _ _ (norm_nonneg _) h2
      rw [← hGx] at h6
      nlinarith [gaussian_pos γ p x]
    have h7 := mul_le_mul_of_nonneg_left h5 hA'0
    have h8 := mul_nonpos_of_nonpos_of_nonneg hc hw
    linarith

variable [FiniteDimensional ℝ E] [Nontrivial E]

/-- **The modulus of continuity at the frontier.** Let `Ω` be bounded and open, and `y` a point of
the frontier with an exterior ball. There is a continuous function `W` with `W y = 0`, which depends
only on `Ω`, `y`, `lam`, `Lam` and `F`, with `|u| ≤ m + W` on `closure Ω` for every `u` with
`|u| ≤ m` on the frontier and `|L u| ≤ F` in `Ω`, where `L` is any operator with the constant of
ellipticity `lam`, coefficients bounded by `Lam`, and `c ≤ 0`; there is no bound for `c`, and no
condition of regularity of the coefficients. -/
theorem boundary_modulus {Ω : Set E} (hΩ : IsOpen Ω) (hbd : Bornology.IsBounded Ω) (hl : 0 < lam)
    (hLam : 0 ≤ Lam) {p y : E} {ρ : ℝ} (hρ : 0 < ρ) (hy : y ∈ frontier Ω)
    (hball : closedBall p ρ ∩ closure Ω = {y}) {F : ℝ} (hF : 0 ≤ F) :
    ∃ W : E → ℝ, Continuous W ∧ W y = 0 ∧ ∀ (L : SecondOrderOp E) (u : E → ℝ) (m : ℝ),
      (∀ x ∈ Ω, EllipticFunctional lam (L.a x)) → (∀ x ∈ Ω, L.a x (innerBilin E) ≤ Lam) →
      (∀ x ∈ Ω, ‖L.b x‖ ≤ Lam) → (∀ x ∈ Ω, L.c x ≤ 0) → ContDiffOn ℝ 2 u Ω →
      ContinuousOn u (closure Ω) → 0 ≤ m → (∀ x ∈ frontier Ω, |u x| ≤ m) →
      (∀ x ∈ Ω, |L.app u x| ≤ F) → ∀ x ∈ closure Ω, |u x| ≤ m + W x := by
  obtain ⟨ℓ, d, hℓ, hd⟩ := exists_slab hbd
  have hA : 0 ≤ slabConst lam Lam d * F := mul_nonneg (slabConst_nonneg hl hLam) hF
  obtain ⟨w, hwC, hw0, hwρ, hwA, -, hwL⟩ := exists_barrier hl hLam p hρ hA hF
  refine ⟨w, hwC.continuous, hw0 y (norm_sub_eq_of_closedBall_inter hΩ hy hball), ?_⟩
  -- the one-sided bound
  have key : ∀ (L : SecondOrderOp E) (u : E → ℝ) (m : ℝ),
      (∀ x ∈ Ω, EllipticFunctional lam (L.a x)) → (∀ x ∈ Ω, L.a x (innerBilin E) ≤ Lam) →
      (∀ x ∈ Ω, ‖L.b x‖ ≤ Lam) → (∀ x ∈ Ω, L.c x ≤ 0) → ContDiffOn ℝ 2 u Ω →
      ContinuousOn u (closure Ω) → 0 ≤ m → (∀ x ∈ frontier Ω, |u x| ≤ m) →
      (∀ x ∈ Ω, |L.app u x| ≤ F) → ∀ x ∈ closure Ω, u x ≤ w x + m := by
    intro L u m ha hL hb hc hu huc hm hf hLu x hx
    have hbound : ∀ x ∈ closure Ω, |u x| ≤ m + slabConst lam Lam d * F := fun x hx => by
      by_cases hxΩ : x ∈ Ω
      · exact L.abs_le_add_mul hΩ hbd hl ha hb hc hℓ hd hu huc hm hF hf hLu x hxΩ
      · exact (hf x (by rw [hΩ.frontier_eq]; exact ⟨hx, hxΩ⟩)).trans (le_add_of_nonneg_right hA)
    by_cases hx2 : 2 * ρ ≤ ‖x - p‖
    · linarith [(abs_le.1 (hbound x hx)).2, hwA x hx2]
    have hsub : Ω ∩ ball p (2 * ρ) ⊆ Ω := inter_subset_left
    have hcl : closure (Ω ∩ ball p (2 * ρ)) ⊆ closure Ω := closure_mono hsub
    have hv : ContDiff ℝ 2 fun x => w x + m := hwC.add contDiff_const
    refine L.le_of_app_le (Ω := Ω ∩ ball p (2 * ρ)) (hΩ.inter isOpen_ball) (hbd.subset hsub) hl
      (fun x hx => ha x hx.1) (fun x hx => hb x hx.1) (fun x hx => hc x hx.1) (hu.mono hsub)
      (huc.mono hcl) hv.contDiffOn hv.continuous.continuousOn (fun z hz => ?_) (fun z hz => ?_) x ?_
    · rcases frontier_inter_subset _ _ hz with h1 | h1
      · have h2 := hwρ z (le_norm_sub_of_closedBall_inter hΩ hy hball
          (frontier_subset_closure h1.1))
        linarith [(abs_le.1 (hf z h1.1)).2]
      · have h2 : ‖z - p‖ = 2 * ρ := by simpa [dist_eq_norm] using frontier_ball_subset_sphere h1.2
        linarith [(abs_le.1 (hbound z h1.1)).2, hwA z h2.ge]
    · have h1 := le_norm_sub_of_closedBall_inter hΩ hy hball (subset_closure hz.1)
      refine (hwL L z m (by linarith) (mem_ball_iff_norm.1 hz.2).le (ha z hz.1) (hL z hz.1)
        (hb z hz.1) (hc z hz.1) (add_nonneg (hwρ z h1) hm)).trans (abs_le.1 (hLu z hz.1)).1
    · rw [inter_comm]
      exact isOpen_ball.inter_closure ⟨mem_ball_iff_norm.2 (not_le.1 hx2), hx⟩
  intro L u m ha hL hb hc hu huc hm hf hLu x hx
  have h1 := key L u m ha hL hb hc hu huc hm hf hLu x hx
  have h2 := key L (fun x => -u x) m ha hL hb hc hu.neg huc.neg hm (by simpa using hf)
    (by simpa [app_neg] using hLu) x hx
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- **The modulus of continuity, uniformly along the frontier.** Let `Ω` be bounded and open with
the exterior ball condition, and `η > 0`. There is a distance `κ > 0`, which depends only on `Ω`,
`lam`, `Lam`, `F` and `η`, such that `|u| ≤ m + η` at each point of `closure Ω` whose distance from
the complement of `Ω` is less than `κ`, for all operators `L` and all functions `u` as in
`SecondOrderOp.boundary_modulus`. -/
theorem exists_abs_le_add_of_infDist_lt {Ω : Set E} (hΩ : IsOpen Ω) (hbd : Bornology.IsBounded Ω)
    (hext : ExteriorBall Ω) (hl : 0 < lam) (hLam : 0 ≤ Lam) {F : ℝ} (hF : 0 ≤ F) {η : ℝ}
    (hη : 0 < η) : ∃ κ > 0, ∀ (L : SecondOrderOp E) (u : E → ℝ) (m : ℝ),
      (∀ x ∈ Ω, EllipticFunctional lam (L.a x)) → (∀ x ∈ Ω, L.a x (innerBilin E) ≤ Lam) →
      (∀ x ∈ Ω, ‖L.b x‖ ≤ Lam) → (∀ x ∈ Ω, L.c x ≤ 0) → ContDiffOn ℝ 2 u Ω →
      ContinuousOn u (closure Ω) → 0 ≤ m → (∀ x ∈ frontier Ω, |u x| ≤ m) →
      (∀ x ∈ Ω, |L.app u x| ≤ F) → ∀ x ∈ closure Ω, infDist x Ωᶜ < κ → |u x| ≤ m + η := by
  have hprop := FiniteDimensional.proper_real E
  have hcne : Ωᶜ.Nonempty := by
    rw [nonempty_compl]
    rintro rfl
    exact NormedSpace.unbounded_univ ℝ E hbd
  choose! p ρ hρ hball using hext
  choose! W hWc hWy hW using fun y hy =>
    boundary_modulus hΩ hbd hl hLam (hρ y hy) hy (hball y hy) hF
  set V : Set E := ⋃ y ∈ frontier Ω, {x | W y x < η} with hV
  have hVo : IsOpen V := isOpen_biUnion fun y hy => isOpen_lt (hWc y hy) continuous_const
  have hKc : IsCompact (closure Ω \ V) := hbd.isCompact_closure.diff hVo
  obtain ⟨κ, hκ, hκ'⟩ := hKc.exists_forall_le' (f := fun x => infDist x Ωᶜ) (a := 0)
    (continuous_infDist_pt _).continuousOn fun x hx => by
      refine (hΩ.isClosed_compl.notMem_iff_infDist_pos hcne).1 fun hxΩ => hx.2 ?_
      have hxf : x ∈ frontier Ω := by rw [hΩ.frontier_eq]; exact ⟨hx.1, hxΩ⟩
      refine mem_iUnion₂.2 ⟨x, hxf, ?_⟩
      rw [mem_ofPred_eq, hWy x hxf]
      exact hη
  refine ⟨κ, hκ, fun L u m ha hL hb hc hu huc hm hf hLu x hx hxκ => ?_⟩
  by_cases hxV : x ∈ V
  · obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 hxV
    have hxy' : W y x < η := hxy
    linarith [hW y hy L u m ha hL hb hc hu huc hm hf hLu x hx]
  · exact absurd (hκ' x ⟨hx, hxV⟩) (not_le.2 hxκ)

/-- **Solutions are small where `c` is very negative.** If `|u| ≤ A`, `|L u| ≤ F` and `c ≤ -m < 0`
in the ball of radius `s` about `y`, then `|u y| ≤ (4 Lam A / s² + F) / m`. -/
theorem abs_le_of_c_le_neg {L : SecondOrderOp E} {y : E} {s A F m : ℝ} (hs : 0 < s) (hs1 : s ≤ 1)
    (hm : 0 < m) (hl : 0 < lam) (hLam : 0 ≤ Lam) (hF0 : 0 ≤ F) (hA0 : 0 ≤ A)
    (ha : ∀ x ∈ ball y s, EllipticFunctional lam (L.a x))
    (hL : ∀ x ∈ ball y s, L.a x (innerBilin E) ≤ Lam) (hb : ∀ x ∈ ball y s, ‖L.b x‖ ≤ Lam)
    (hc : ∀ x ∈ ball y s, L.c x ≤ -m) {u : E → ℝ} (hu : ContDiff ℝ 2 u) (hA : ∀ x, |u x| ≤ A)
    (hF : ∀ x ∈ ball y s, |L.app u x| ≤ F) : |u y| ≤ (4 * Lam * A / s ^ 2 + F) / m := by
  set B : ℝ := (4 * Lam * A / s ^ 2 + F) / m with hB
  have hB0 : 0 ≤ B := by positivity
  have hq : ContDiff ℝ 2 fun x : E => ‖x - y‖ ^ 2 := (contDiff_id.sub contDiff_const).norm_sq ℝ
  have hW : ContDiff ℝ 2 fun x => A / s ^ 2 * ‖x - y‖ ^ 2 + B :=
    (contDiff_const.mul hq).add contDiff_const
  have hWL : ∀ x ∈ ball y s, L.app (fun x => A / s ^ 2 * ‖x - y‖ ^ 2 + B) x ≤ -F := by
    intro x hx
    have h1 : L.app (fun x => ‖x - y‖ ^ 2) x =
        2 * L.a x (innerBilin E) + 2 * ⟪x - y, L.b x⟫_ℝ + L.c x * ‖x - y‖ ^ 2 := by
      rw [L.app_eq (Eventually.of_forall fun z => hasFDerivAt_norm_sub_sq y z)
        (hasFDerivAt_innerBilin_sub y x)]
      simp [innerBilin_apply, inner_sub_left]
    have h2 : ⟪x - y, L.b x⟫_ℝ ≤ 1 * Lam := (real_inner_le_norm _ _).trans
      (mul_le_mul ((mem_ball_iff_norm.1 hx).le.trans hs1) (hb x hx) (norm_nonneg _) zero_le_one)
    have h3 : 2 * L.a x (innerBilin E) + 2 * ⟪x - y, L.b x⟫_ℝ ≤ 4 * Lam := by
      linarith [hL x hx]
    have h4 : m * B = 4 * Lam * A / s ^ 2 + F := mul_div_cancel₀ _ hm.ne'
    have h5 : A / s ^ 2 * (2 * L.a x (innerBilin E) + 2 * ⟪x - y, L.b x⟫_ℝ) ≤
        A / s ^ 2 * (4 * Lam) := by gcongr
    have h6 : L.c x * (A / s ^ 2 * ‖x - y‖ ^ 2 + B) ≤ -m * B := by
      refine (mul_le_mul_of_nonneg_right (hc x hx) (by positivity)).trans ?_
      have : 0 ≤ m * (A / s ^ 2 * ‖x - y‖ ^ 2) := by positivity
      linarith
    rw [app_add _ (contDiff_const.mul hq).contDiffAt contDiffAt_const,
      app_const_mul _ hq.contDiffAt, app_const, h1]
    have h7 : A / s ^ 2 * (4 * Lam) = 4 * Lam * A / s ^ 2 := by ring
    linarith
  have hfr : ∀ x ∈ frontier (ball y s), A ≤ A / s ^ 2 * ‖x - y‖ ^ 2 + B := fun x hx => by
    have h1 : ‖x - y‖ = s := by simpa [dist_eq_norm] using frontier_ball_subset_sphere hx
    rw [h1, div_mul_cancel₀ _ (by positivity)]
    linarith
  have hc0 : ∀ x ∈ ball y s, L.c x ≤ 0 := fun x hx => (hc x hx).trans (by linarith)
  have hy : y ∈ closure (ball y s) := subset_closure (mem_ball_self hs)
  have h1 := L.le_of_app_le isOpen_ball isBounded_ball hl ha hb hc0 hu.contDiffOn
    hu.continuous.continuousOn hW.contDiffOn hW.continuous.continuousOn
    (fun x hx => (abs_le.1 (hA x)).2.trans (hfr x hx))
    (fun x hx => (hWL x hx).trans (abs_le.1 (hF x hx)).1) y hy
  have h2 := L.le_of_app_le (u := fun x => -u x) isOpen_ball isBounded_ball hl ha hb hc0
    hu.neg.contDiffOn hu.neg.continuous.continuousOn hW.contDiffOn hW.continuous.continuousOn
    (fun x hx => (by linarith [(abs_le.1 (hA x)).1] : -u x ≤ A).trans (hfr x hx))
    (fun x hx => by rw [app_neg]; linarith [hWL x hx, (abs_le.1 (hF x hx)).2]) y hy
  rw [sub_self, norm_zero] at h1 h2
  exact abs_le.2 ⟨by linarith, by linarith⟩

end SecondOrderOp

/-! ### Examples -/

/-- A set which is not convex: the shell `1 < ‖x‖ < 2` satisfies the exterior ball condition. At the
inner sphere the ball is in the hole. -/
example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    ExteriorBall (ball (0 : E) 2 ∩ (closedBall 0 1)ᶜ) := by
  intro y hy
  have hy' := frontier_subset_closure hy
  rcases frontier_inter_subset _ _ hy with h | h
  · have h1 : ‖y‖ = 2 := by simpa using frontier_ball_subset_sphere h.1
    refine ⟨_, _, half_pos two_pos, closedBall_inter_closure_eq_of_ball_inter (p := (2 : ℝ) • y) hy'
      (by rw [two_smul, sub_add_cancel_left, norm_neg, h1]) two_pos ?_⟩
    refine eq_empty_iff_forall_notMem.2 fun z ⟨hz, hz2, _⟩ => ?_
    have h2 := norm_sub_norm_le ((2 : ℝ) • y) z
    rw [norm_smul, h1, Real.norm_ofNat] at h2
    linarith [mem_ball_iff_norm'.1 hz, mem_ball_zero_iff.1 hz2]
  · have h1 : ‖y‖ = 1 := by
      rw [frontier_compl] at h
      simpa using frontier_closedBall_subset_sphere h.2
    refine ⟨_, _, half_pos one_pos, closedBall_inter_closure_eq_of_ball_inter (p := 0) hy'
      (by rw [sub_zero, h1]) one_pos ?_⟩
    exact eq_empty_iff_forall_notMem.2 fun z ⟨hz, _, hz1⟩ => hz1 (ball_subset_closedBall hz)

/-- All functions `u` in the unit ball with `|Δ u| ≤ 1` and boundary values `0` have a common
modulus of continuity at each point `y` of the sphere. -/
example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [Nontrivial E] {y : E} (hy : ‖y‖ = 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ u : E → ℝ, ContDiffOn ℝ 2 u (ball 0 1) → ContinuousOn u (closedBall 0 1) →
      (∀ x, ‖x‖ = 1 → u x = 0) → (∀ x ∈ ball (0 : E) 1, |(SecondOrderOp.laplacian E).app u x| ≤ 1) →
      ∀ x ∈ closedBall (0 : E) 1, ‖x - y‖ < δ → |u x| < ε := by
  have hfr : ∀ x ∈ frontier (ball (0 : E) 1), ‖x‖ = 1 := fun x hx => by
    simpa using frontier_ball_subset_sphere hx
  have hyf : y ∈ frontier (ball (0 : E) 1) := by
    rw [frontier_ball _ one_ne_zero]; simpa using hy
  obtain ⟨p, ρ, hρ, hball⟩ := exteriorBall_ball (0 : E) 1 y hyf
  obtain ⟨W, hWc, hWy, hW⟩ := SecondOrderOp.boundary_modulus (lam := 1)
    (Lam := Module.finrank ℝ E) isOpen_ball isBounded_ball one_pos (Nat.cast_nonneg _) hρ hyf hball
    zero_le_one
  obtain ⟨δ, hδ, hδW⟩ := Metric.isOpen_iff.1 (isOpen_lt hWc continuous_const) y
    (show W y < ε by rw [hWy]; exact hε)
  refine ⟨δ, hδ, fun u hu huc hu0 huL x hx hxy => ?_⟩
  rw [← closure_ball _ one_ne_zero] at huc hx
  have h1 := hW (SecondOrderOp.laplacian E) u 0
    (fun _ _ => EllipticFunctional.ellipticFunctional_laplace)
    (fun _ _ => (EllipticFunctional.laplace_innerBilin (E := E)).le)
    (fun _ _ => by simp [SecondOrderOp.laplacian]) (fun _ _ => by simp [SecondOrderOp.laplacian]) hu
    huc le_rfl (fun z hz => by rw [hu0 z (hfr z hz), abs_zero]) huL x hx
  rw [zero_add] at h1
  exact h1.trans_lt (hδW (mem_ball_iff_norm.2 hxy))
