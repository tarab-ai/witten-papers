/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Elliptic.Existence.Barrier
import Geomlib.Elliptic.Existence.WholeSpace
import Geomlib.Elliptic.Holder.Local
import Mathlib.Analysis.Calculus.BumpFunction.SmoothApprox
import Mathlib.Topology.TietzeExtension

/-!
# The Dirichlet problem

`Ω` is a bounded open set in a Euclidean space `E ≠ 0`, `L u = a (D² u) + D u b + c u` a uniformly
elliptic operator with bounded, locally Hölder continuous coefficients in `Ω` (exponent
`α ∈ (0, 1)`) and `c ≤ 0`, `f` a bounded and locally Hölder continuous function in `Ω`, and `φ` a
continuous function on the frontier. If `Ω` satisfies the exterior ball condition, then the problem
`L u = f` in `Ω`, `u = φ` on the frontier has exactly one solution. There is no other condition on
the frontier, the coefficients need not have limits there, and no Schauder estimate at the boundary
is used.

* `SecondOrderOp.IsDirichletSolution`: the class of the solutions.
* `SecondOrderOp.exists_isDirichletSolution`: **existence**.
* `SecondOrderOp.IsDirichletSolution.eqOn`: uniqueness.
* `SecondOrderOp.IsLocallyHolderElliptic`: the local condition on the coefficients;
  `SecondOrderOp.IsUniformlyElliptic.isLocallyHolderElliptic` derives it from the Hölder continuity
  of each coefficient.
* `SecondOrderOp.contDiffOn_of_tendsto_solutions`: locally uniform limits of solutions are
  solutions; `SecondOrderOp.contDiffOn_of_tendsto_operators`: the same for operators whose
  coefficients converge.

## The proof

First let the coefficients be Hölder continuous on the whole space. For the boundary values `0` the
equations `L v - (1 / k + k ζ) v = g` are solved on the whole space, where `ζ` is the distance from
`closure Ω`, cut off at `1`, and `g` is `f` cut off near the frontier.

1. The solutions are bounded independently of `k`: where `ζ ≥ 1 / 2` a solution is at most half of
   its supremum, because its coefficient of order zero is very negative; the rest is the estimate in
   a bounded set.
2. They tend to `0` on the frontier: this is a comparison with a barrier in a shell around the
   exterior ball, whose inner sphere is outside of `closure Ω`.
3. With the modulus of continuity at the frontier they are a uniform Cauchy sequence on `closure Ω`.
   The interior Schauder estimate shows that the limit is a solution.

Smooth boundary values are subtracted.

If the coefficients are given in `Ω` only, let `χ` be a cut-off function that is `1` where the
distance from the complement of `Ω` is at least `2 / m`, and `0` where it is at most `1 / m`. The
operators `χ L + (1 - χ) lam Δ` have Hölder continuous coefficients on the whole space and common
constants of ellipticity and boundedness. So the solutions for these operators have a common modulus
of continuity at the frontier. In a smaller set the operators are equal to `L` for large `m`, and
the maximum principle shows again that there is a uniform limit on `closure Ω`.

At the end continuous boundary values are approximated by smooth ones.

## References

* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Section 6.3 (the Dirichlet problem under the exterior sphere condition).
-/

open Set Filter Metric HolderSpace
open EllipticFunctional (innerBilin)
open scoped Topology NNReal Laplacian ContDiff

namespace SecondOrderOp

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {L : SecondOrderOp E} {lam : ℝ} {Lam α : ℝ≥0} {Ω : Set E}

/-! ### Limits of solutions -/

/-- The coefficients of `L` are locally Hölder continuous in `Ω`, and `L` is locally elliptic: each
point is the centre of a ball on which `L` satisfies the hypotheses of the Schauder estimates. -/
def IsLocallyHolderElliptic (L : SecondOrderOp E) (α : ℝ≥0) (Ω : Set E) : Prop :=
  ∀ x ∈ Ω, ∃ δ > 0, ∃ lam > 0, ∃ Lam : ℝ≥0, L.IsHolderElliptic lam Lam α (ball x δ)

omit [FiniteDimensional ℝ E] in
theorem IsHolderElliptic.isLocallyHolderElliptic (h : L.IsHolderElliptic lam Lam α Ω)
    (hl : 0 < lam) (hΩ : IsOpen Ω) : L.IsLocallyHolderElliptic α Ω := fun x hx => by
  obtain ⟨δ, hδ, hδΩ⟩ := Metric.isOpen_iff.1 hΩ x hx
  exact ⟨δ, hδ, lam, hl, Lam, h.mono hδΩ⟩

omit [FiniteDimensional ℝ E] in
/-- The hypothesis of the maximum principles for locally bounded coefficients. -/
theorem IsLocallyHolderElliptic.isLocallyElliptic (h : L.IsLocallyHolderElliptic α Ω) :
    L.IsLocallyElliptic Ω := fun x hx => by
  obtain ⟨δ, hδ, lam, hl, Lam, h⟩ := h x hx
  refine ⟨lam, hl, Lam, ?_⟩
  filter_upwards [ball_mem_nhds x hδ] with y hy
  exact ⟨h.elliptic y hy, h.trace_le hy, h.norm_b_le y hy, h.abs_c_le y hy⟩

omit [FiniteDimensional ℝ E] in
theorem IsLocallyHolderElliptic.locallyHolderOn (h : L.IsLocallyHolderElliptic α Ω) :
    LocallyHolderOn α L.a Ω ∧ LocallyHolderOn α L.b Ω ∧ LocallyHolderOn α L.c Ω := by
  refine ⟨fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩ <;>
    obtain ⟨δ, hδ, _, _, M, h⟩ := h x hx
  exacts [⟨δ, hδ, M, h.holder_a⟩, ⟨δ, hδ, M, h.holder_b⟩, ⟨δ, hδ, M, h.holder_c⟩]

omit [FiniteDimensional ℝ E] in
/-- A uniformly elliptic operator with bounded coefficients satisfies the local condition if its
coefficients are locally Hölder continuous. -/
theorem IsUniformlyElliptic.isLocallyHolderElliptic (h : L.IsUniformlyElliptic lam Lam Ω)
    (hl : 0 < lam) (hΩ : IsOpen Ω) (ha : LocallyHolderOn α L.a Ω) (hb : LocallyHolderOn α L.b Ω)
    (hc : LocallyHolderOn α L.c Ω) : L.IsLocallyHolderElliptic α Ω := fun x hx => by
  obtain ⟨δ₁, hδ₁, -, h₁, M₁, hM₁, -⟩ := ha.exists_ball hΩ hx
  obtain ⟨δ₂, hδ₂, M₂, hM₂⟩ := hb x hx
  obtain ⟨δ₃, hδ₃, M₃, hM₃⟩ := hc x hx
  have hs₁ : ball x (min δ₁ (min δ₂ δ₃)) ⊆ ball x δ₁ := ball_subset_ball (min_le_left _ _)
  have hs₂ : ball x (min δ₁ (min δ₂ δ₃)) ⊆ ball x δ₂ :=
    ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _))
  have hs₃ : ball x (min δ₁ (min δ₂ δ₃)) ⊆ ball x δ₃ :=
    ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _))
  have hle : (Lam : ℝ) ≤ (Lam + (M₁ + M₂ + M₃) : ℝ≥0) := by
    push_cast
    linarith [M₁.coe_nonneg, M₂.coe_nonneg, M₃.coe_nonneg]
  exact ⟨_, lt_min hδ₁ (lt_min hδ₂ hδ₃), lam, hl, Lam + (M₁ + M₂ + M₃),
    fun y hy => h.elliptic y (h₁ (hs₁ hy)), fun y hy => (h.norm_a_le y (h₁ (hs₁ hy))).trans hle,
    fun y hy => (h.norm_b_le y (h₁ (hs₁ hy))).trans hle,
    fun y hy => (h.abs_c_le y (h₁ (hs₁ hy))).trans hle,
    (hM₁.mono hs₁).mono_const (le_add_left (le_add_right (le_add_right le_rfl))),
    (hM₂.mono hs₂).mono_const (le_add_left (le_add_right (le_add_left le_rfl))),
    (hM₃.mono hs₃).mono_const (le_add_left (le_add_left le_rfl))⟩

/-- **Limits of solutions for varying operators.** Let `v m → u` locally uniformly in the open set
`Ω`, where `v m` are functions of class `C²` with locally Hölder continuous second derivatives and
`L m (v m) = g m`. If the operators `L m` have, near each point, common constants of ellipticity and
of Hölder continuity, and their coefficients converge to those of `L₀`, and if the right sides `g m`
have, near each point, a common bound and a common Hölder constant, and converge to `f`, then `u` is
of class `C²` with locally Hölder continuous second derivatives, and `L₀ u = f`. -/
theorem contDiffOn_of_tendsto_operators {ι : Type*} {l : Filter ι} [l.NeBot] (hΩ : IsOpen Ω)
    (hα : 0 < α) (hα' : α < 1) {L : ι → SecondOrderOp E} {L₀ : SecondOrderOp E}
    (hL : ∀ x ∈ Ω, ∃ δ > 0, ∃ lam > 0, ∃ Lam : ℝ≥0,
      ∀ᶠ m in l, (L m).IsHolderElliptic lam Lam α (ball x δ))
    (ha : ∀ x ∈ Ω, Tendsto (fun m => (L m).a x) l (𝓝 (L₀.a x)))
    (hb : ∀ x ∈ Ω, Tendsto (fun m => (L m).b x) l (𝓝 (L₀.b x)))
    (hc : ∀ x ∈ Ω, Tendsto (fun m => (L m).c x) l (𝓝 (L₀.c x))) {v g : ι → E → ℝ} {u f : E → ℝ}
    (hv : ∀ᶠ m in l, ContDiffOn ℝ 2 (v m) Ω)
    (hvH : ∀ᶠ m in l, LocallyHolderOn α (fderiv ℝ (fderiv ℝ (v m))) Ω)
    (hvg : ∀ᶠ m in l, ∀ x ∈ Ω, (L m).app (v m) x = g m x)
    (hg : ∀ x ∈ Ω, ∃ δ > 0, ∃ M : ℝ≥0, ∀ᶠ m in l, HolderOnWith M α (g m) (ball x δ) ∧
      ∀ y ∈ ball x δ, |g m y| ≤ M)
    (hgf : ∀ x ∈ Ω, Tendsto (fun m => g m x) l (𝓝 (f x)))
    (hvu : TendstoLocallyUniformlyOn v u l Ω) :
    ContDiffOn ℝ 2 u Ω ∧ LocallyHolderOn α (fderiv ℝ (fderiv ℝ u)) Ω ∧
      ∀ x ∈ Ω, L₀.app u x = f x := by
  have huc : ContinuousOn u Ω := hvu.continuousOn (hv.mono fun m hm => hm.continuousOn).frequently
  -- the uniform local estimate
  have hH : ∀ x ∈ Ω, ∃ δ > 0, ∃ M : ℝ≥0,
      ∀ᶠ m in l, HolderOnWith M α (fderiv ℝ (fderiv ℝ (v m))) (ball x δ) := by
    intro x hx
    obtain ⟨δ₁, hδ₁, lam, hl, Lam, h₁⟩ := hL x hx
    obtain ⟨δ₂, hδ₂, M, h₂⟩ := hg x hx
    obtain ⟨t, ht, h₃⟩ := Metric.tendstoLocallyUniformlyOn_iff.1 hvu 1 one_pos x hx
    rw [hΩ.nhdsWithin_eq hx] at ht
    have h₄ : ∀ᶠ y in 𝓝 x, ‖u y - u x‖ < 1 := by
      have := (huc.continuousAt (hΩ.mem_nhds hx)).eventually (ball_mem_nhds (u x) one_pos)
      simpa [dist_eq_norm] using this
    obtain ⟨ε, hε, hεs⟩ := Metric.mem_nhds_iff.1 (inter_mem (inter_mem (ball_mem_nhds x hδ₁)
      (ball_mem_nhds x hδ₂)) (inter_mem (hΩ.mem_nhds hx) (inter_mem ht h₄)))
    set δ : ℝ≥0 := min ⟨ε, hε.le⟩ 1 with hδ
    have hδ0 : 0 < δ := lt_min hε one_pos
    have hδs := (ball_subset_ball (x := x) (show (δ : ℝ) ≤ ε from min_le_left _ _)).trans hεs
    obtain ⟨C, hC⟩ := exists_estimate_of_ball_subset E hl Lam hα hα' (half_pos hδ0)
      ((half_le_self zero_le).trans (min_le_right _ _))
    refine ⟨(δ / 2 : ℝ≥0), by positivity, C * ((‖u x‖₊ + 2) + M), ?_⟩
    filter_upwards [hv, hvH, hvg, h₂, h₃, h₁] with m hm₁ hm₂ hm₃ hm₄ hm₅ hm₆
    have h₅ : (L m).IsHolderElliptic lam Lam α (ball x δ) := hm₆.mono fun y hy => (hδs hy).1.1
    have h₆ : ∀ y ∈ ball x δ, (L m).app (v m) y = g m y := fun y hy => hm₃ y (hδs hy).2.1
    refine (hC (ball x δ) (ball x (δ / 2 : ℝ≥0)) (fun y hy => ball_subset_ball' ?_) _ (‖u x‖₊ + 2) M
      (v m) h₅ (hm₁.mono fun y hy => (hδs hy).2.1) (fun y hy => hm₂ y (hδs hy).2.1)
      (fun y hy => ?_) (fun y hy => ?_) ?_).2.2
    · have := (mem_ball.1 hy).le
      push_cast at this ⊢
      linarith
    · have h₇ := hm₅ y (hδs hy).2.2.1
      have h₈ : ‖u y - u x‖ < 1 := (hδs hy).2.2.2
      rw [dist_comm, dist_eq_norm] at h₇
      have h₉ := norm_add₃_le (a := v m y - u y) (b := u y - u x) (c := u x)
      rw [show v m y - u y + (u y - u x) + u x = v m y by ring] at h₉
      push_cast
      rw [← Real.norm_eq_abs]
      linarith
    · rw [h₆ y hy]
      exact hm₄.2 y (hδs hy).1.2
    · refine holderOnWith_iff_norm_sub_le.2 fun y hy z hz => ?_
      rw [h₆ y hy, h₆ z hz]
      exact holderOnWith_iff_norm_sub_le.1 hm₄.1 y (hδs hy).1.2 z (hδs hz).1.2
  obtain ⟨h1, h2, h3⟩ := contDiffOn_two_of_tendstoLocallyUniformlyOn hΩ hα hv hvu hH
  refine ⟨h1, fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨δ, hδ, M, hM⟩ := hH x hx
    obtain ⟨ε, hε, hεΩ⟩ := Metric.isOpen_iff.1 hΩ x hx
    refine ⟨min δ ε, lt_min hδ hε, M, holderOnWith_of_tendsto
      (hM.mono fun m hm => hm.mono (ball_subset_ball (min_le_left _ _))) fun y hy =>
        h3.tendsto_at (hεΩ (ball_subset_ball (min_le_right _ _) hy))⟩
  · have h4 : Tendsto (fun m => (L m).app (v m) x) l (𝓝 (L₀.app u x)) := by
      have key : ∀ {V : Type _} [NormedAddCommGroup V] [NormedSpace ℝ V] {A : ι → V →L[ℝ] ℝ}
          {A₀ : V →L[ℝ] ℝ} {w : ι → V} {w₀ : V}, Tendsto A l (𝓝 A₀) → Tendsto w l (𝓝 w₀) →
          Tendsto (fun m => A m (w m)) l (𝓝 (A₀ w₀)) := fun hA hw =>
        (isBoundedBilinearMap_apply.continuous.tendsto (_, _)).comp (hA.prodMk_nhds hw)
      simp only [app_def]
      exact ((key (ha x hx) (h3.tendsto_at hx)).add (key (h2.tendsto_at hx) (hb x hx))).add
        ((hc x hx).mul (hvu.tendsto_at hx))
    exact tendsto_nhds_unique (h4.congr' (hvg.mono fun m hm => hm x hx)) (hgf x hx)

/-- **Limits of solutions.** Let `v m → u` locally uniformly in the open set `Ω`, where `v m` are
functions of class `C²` with locally Hölder continuous second derivatives and
`L (v m) - μ m • v m = g m`, `μ m → 0`. If the right sides `g m` have, near each point, a common
bound and a common Hölder constant, and converge to `f`, then `u` is of class `C²` with locally
Hölder continuous second derivatives, and `L u = f`. -/
theorem contDiffOn_of_tendsto_solutions {ι : Type*} {l : Filter ι} [l.NeBot] (hΩ : IsOpen Ω)
    (hα : 0 < α) (hα' : α < 1) (hL : L.IsLocallyHolderElliptic α Ω) {μ : ι → ℝ}
    (hμ : Tendsto μ l (𝓝 0)) {v g : ι → E → ℝ} {u f : E → ℝ}
    (hv : ∀ᶠ m in l, ContDiffOn ℝ 2 (v m) Ω)
    (hvH : ∀ᶠ m in l, LocallyHolderOn α (fderiv ℝ (fderiv ℝ (v m))) Ω)
    (hvg : ∀ᶠ m in l, ∀ x ∈ Ω, L.app (v m) x - μ m * v m x = g m x)
    (hg : ∀ x ∈ Ω, ∃ δ > 0, ∃ M : ℝ≥0, ∀ᶠ m in l, HolderOnWith M α (g m) (ball x δ) ∧
      ∀ y ∈ ball x δ, |g m y| ≤ M)
    (hgf : ∀ x ∈ Ω, Tendsto (fun m => g m x) l (𝓝 (f x)))
    (hvu : TendstoLocallyUniformlyOn v u l Ω) :
    ContDiffOn ℝ 2 u Ω ∧ LocallyHolderOn α (fderiv ℝ (fderiv ℝ u)) Ω ∧
      ∀ x ∈ Ω, L.app u x = f x := by
  refine contDiffOn_of_tendsto_operators (L := fun m => L.subZeroth fun _ => μ m) hΩ hα hα' ?_
    (fun _ _ => tendsto_const_nhds) (fun _ _ => tendsto_const_nhds) (fun x _ => ?_) hv hvH
    (hvg.mono fun m hm x hx => by rw [subZeroth_app, hm x hx]) hg hgf hvu
  · intro x hx
    obtain ⟨δ, hδ, lam, hl, Lam, h⟩ := hL x hx
    refine ⟨δ, hδ, lam, hl, Lam + 1, ?_⟩
    filter_upwards [hμ.eventually (ball_mem_nhds 0 one_pos)] with m hm
    exact h.subZeroth (fun _ _ => by simpa [Real.dist_eq] using le_of_lt hm)
      (holderOnWith_iff_norm_sub_le.2 fun y _ z _ => by
        simpa using Real.rpow_nonneg dist_nonneg _)
  · simpa [subZeroth] using hμ.const_sub (L.c x)

/-! ### Cutting off near the frontier -/

/-- A cut-off function: it is `1` where the distance from the complement of `Ω` is at least `2 / m`,
and `0` where it is at most `1 / m`. -/
private noncomputable def cutoff (Ω : Set E) (m : ℝ) (x : E) : ℝ :=
  min 1 (max 0 (m * infDist x Ωᶜ - 1))

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private theorem cutoff_nonneg (m : ℝ) (x : E) : 0 ≤ cutoff Ω m x :=
  le_min zero_le_one (le_max_left _ _)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private theorem cutoff_le_one (m : ℝ) (x : E) : cutoff Ω m x ≤ 1 := min_le_left _ _

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private theorem cutoff_eq_zero {m : ℝ} {x : E} (hx : m * infDist x Ωᶜ ≤ 1) : cutoff Ω m x = 0 := by
  rw [cutoff, max_eq_left (by linarith), min_eq_right zero_le_one]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private theorem cutoff_eq_zero_of_notMem (m : ℝ) {x : E} (hx : x ∉ Ω) : cutoff Ω m x = 0 :=
  cutoff_eq_zero (by rw [infDist_zero_of_mem (show x ∈ Ωᶜ from hx), mul_zero]; exact zero_le_one)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private theorem cutoff_eq_one {m : ℝ} {x : E} (hx : 2 ≤ m * infDist x Ωᶜ) : cutoff Ω m x = 1 := by
  rw [cutoff, max_eq_right (by linarith), min_eq_left (by linarith)]

/-- The product of the cut-off function with a function that is locally Hölder continuous in `Ω` is
Hölder continuous on the whole space. -/
private theorem exists_holderWith_cutoff_smul {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (hΩ : IsOpen Ω) (hbd : Bornology.IsBounded Ω) (hα : 0 < α) (hα' : α ≤ 1) {f : E → V}
    (hf : LocallyHolderOn α f Ω) {m : ℝ} (hm : 0 < m) :
    ∃ N : ℝ≥0, HolderWith N α fun x => cutoff Ω m x • f x := by
  have hχL : LocallyHolderOn α (cutoff Ω m) univ := by
    have h1 : HolderOnWith ⟨m, hm.le⟩ 1 (cutoff Ω m) univ :=
      holderOnWith_iff_norm_sub_le.2 fun x _ y _ => by
      have h2 := (abs_min_sub_min_le_max 1 (max 0 (m * infDist x Ωᶜ - 1)) 1
        (max 0 (m * infDist y Ωᶜ - 1))).trans
          (max_le (by rw [sub_self, abs_zero]; exact abs_nonneg _) le_rfl)
      have h3 := (abs_max_sub_max_le_max 0 (m * infDist x Ωᶜ - 1) 0 (m * infDist y Ωᶜ - 1)).trans
        (max_le (by rw [sub_self, abs_zero]; exact abs_nonneg _) le_rfl)
      rw [sub_sub_sub_cancel_right, ← mul_sub, abs_mul, abs_of_pos hm] at h3
      have h4 := (lipschitz_infDist_pt Ωᶜ).dist_le_mul x y
      rw [NNReal.coe_one, one_mul, Real.dist_eq] at h4
      rw [NNReal.coe_one, Real.rpow_one]
      exact (h2.trans h3).trans (mul_le_mul_of_nonneg_left h4 hm.le)
    exact (h1.locallyHolderOn isOpen_univ).of_exponent_le isOpen_univ hα'
  have hgL : LocallyHolderOn α (fun x => cutoff Ω m x • f x) univ := fun x _ => by
    by_cases hx : x ∈ Ω
    · exact (hχL.mono (subset_univ Ω)).bilinear (ContinuousLinearMap.lsmul ℝ ℝ) hf hΩ hα x hx
    · have h1 : IsOpen {y | m * infDist y Ωᶜ < 1} :=
        isOpen_lt (continuous_const.mul (continuous_infDist_pt _)) continuous_const
      obtain ⟨δ, hδ, hδs⟩ := Metric.isOpen_iff.1 h1 x (by
        rw [mem_ofPred_eq, infDist_zero_of_mem (show x ∈ Ωᶜ from hx), mul_zero]
        exact zero_lt_one)
      refine ⟨δ, hδ, 0, holderOnWith_iff_norm_sub_le.2 fun y hy z hz => ?_⟩
      rw [cutoff_eq_zero (le_of_lt (hδs hy)), cutoff_eq_zero (le_of_lt (hδs hz))]
      simp
  exact hgL.exists_holderWith hα (HasCompactSupport.intro hbd.isCompact_closure fun x hx => by
    rw [cutoff_eq_zero_of_notMem m fun h => hx (subset_closure h), zero_smul])

/-- A bounded, locally Hölder continuous function on a bounded open set agrees with a Hölder
continuous function on the whole space outside of a neighbourhood of the frontier, and this function
has the same bound. -/
theorem _root_.LocallyHolderOn.exists_holderWith_eq (hΩ : IsOpen Ω) (hbd : Bornology.IsBounded Ω)
    (hα : 0 < α) (hα' : α ≤ 1) {f : E → ℝ} (hf : LocallyHolderOn α f Ω) {F : ℝ}
    (hF : ∀ x ∈ Ω, |f x| ≤ F) (hF0 : 0 ≤ F) {m : ℝ} (hm : 0 < m) :
    ∃ g : E → ℝ, (∃ N : ℝ≥0, HolderWith N α g) ∧ (∀ x, |g x| ≤ F) ∧
      ∀ x, 2 ≤ m * infDist x Ωᶜ → g x = f x := by
  refine ⟨fun x => cutoff Ω m x • f x, exists_holderWith_cutoff_smul hΩ hbd hα hα' hf hm,
    fun x => ?_, fun x hx => ?_⟩
  · change |cutoff Ω m x • f x| ≤ F
    by_cases hx : x ∈ Ω
    · rw [smul_eq_mul, abs_mul, abs_of_nonneg (cutoff_nonneg m x)]
      exact (mul_le_of_le_one_left (abs_nonneg _) (cutoff_le_one m x)).trans (hF x hx)
    · rw [cutoff_eq_zero_of_notMem m hx, zero_smul, abs_zero]
      exact hF0
  · change cutoff Ω m x • f x = f x
    rw [cutoff_eq_one hx, one_smul]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- Near each point of `Ω` the cut-off functions for `m = 1, 2, …` are `1` from some index on. -/
private theorem exists_ball_eventually_two_le (hΩ : IsOpen Ω) (hcne : Ωᶜ.Nonempty) {x : E}
    (hx : x ∈ Ω) :
    ∃ δ > 0, ∀ᶠ m : ℕ in atTop, ∀ y ∈ ball x δ, 2 ≤ (m + 1 : ℝ) * infDist y Ωᶜ := by
  have h1 : 0 < infDist x Ωᶜ :=
    (hΩ.isClosed_compl.notMem_iff_infDist_pos hcne).1 fun h => h hx
  have htop : Tendsto (fun m : ℕ => (m + 1 : ℝ)) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  refine ⟨infDist x Ωᶜ / 2, half_pos h1, ?_⟩
  filter_upwards [htop.eventually_ge_atTop (4 / infDist x Ωᶜ)] with m hm y hy
  have h2 : infDist x Ωᶜ / 2 ≤ infDist y Ωᶜ := by
    have h3 := infDist_le_infDist_add_dist (s := Ωᶜ) (x := x) (y := y)
    have h4 := mem_ball'.1 hy
    linarith
  have h5 : 4 / infDist x Ωᶜ * (infDist x Ωᶜ / 2) ≤ (m + 1) * infDist y Ωᶜ := by gcongr
  rwa [show 4 / infDist x Ωᶜ * (infDist x Ωᶜ / 2) = 2 by field_simp; norm_num] at h5

/-! ### The penalized equations -/

section Penalized

variable [Nontrivial E] {ζ : E → ℝ} {F : ℝ}

/-- The uniform bound: let `ζ` be a function with the Lipschitz constant `1`, and `ζ < 1 / 2` only
in a bounded set. There is `A` such that for all large `k` all bounded functions `v` of class `C²`
with `|L v - μ v| ≤ F`, where `μ ≥ k ζ`, are bounded by `A`. -/
private theorem exists_penalized_bound (h : L.IsHolderElliptic lam Lam α univ) (hl : 0 < lam)
    (hc : ∀ x, L.c x ≤ 0) (hF : 0 ≤ F) (hζ0 : ∀ x, 0 ≤ ζ x) (hζ : ∀ x y, |ζ x - ζ y| ≤ dist x y)
    (hζb : Bornology.IsBounded {x | ζ x < 1 / 2}) :
    ∃ A, 0 ≤ A ∧ ∃ k₀ > 0, ∀ k ≥ k₀, ∀ μ : E → ℝ, (∀ x, k * ζ x ≤ μ x) → ∀ v : E → ℝ,
      ContDiff ℝ 2 v → (∃ B, ∀ x, |v x| ≤ B) → (∀ x, |L.app v x - μ x * v x| ≤ F) →
      ∀ x, |v x| ≤ A := by
  obtain ⟨ℓ, d, hℓ, hd⟩ := exists_slab hζb
  have hC : 0 ≤ slabConst lam Lam d * F :=
    mul_nonneg (slabConst_nonneg hl Lam.coe_nonneg) hF
  refine ⟨2 * (4 * F + slabConst lam Lam d * F), by positivity, max 1 (512 * Lam), by positivity,
    fun k hk μ hμ v hv ⟨B', hB'⟩ hLv => ?_⟩
  have hk1 : 1 ≤ k := (le_max_left _ _).trans hk
  have hk2 : 512 * Lam ≤ k := (le_max_right _ _).trans hk
  have hk0 : 0 < k := one_pos.trans_le hk1
  have hμ0 : ∀ x, 0 ≤ μ x := fun x => (mul_nonneg hk0.le (hζ0 x)).trans (hμ x)
  have hζc : Continuous ζ := (LipschitzWith.of_dist_le_mul (K := 1) fun x y => by
    rw [NNReal.coe_one, one_mul, Real.dist_eq]; exact hζ x y).continuous
  -- the least upper bound of `|v|`
  set B : ℝ := ⨆ x, |v x| with hBdef
  have hB : ∀ x, |v x| ≤ B := fun x => le_ciSup ⟨B', by rintro _ ⟨y, rfl⟩; exact hB' y⟩ x
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have hLv' : ∀ x, |(L.subZeroth μ).app v x| ≤ F := fun x => by rw [subZeroth_app]; exact hLv x
  -- the points with `ζ ≥ 1 / 2`
  have h1 : ∀ y, 1 / 2 ≤ ζ y → |v y| ≤ B / 2 + 4 * F := by
    intro y hy
    have h2 := abs_le_of_c_le_neg (L := L.subZeroth μ) (y := y) (s := 1 / 4) (A := B) (F := F)
      (m := k / 4) (lam := lam) (Lam := Lam) (by norm_num) (by norm_num) (by positivity) hl
      Lam.coe_nonneg hF hB0 (fun x _ => h.elliptic x trivial) (fun x _ => h.trace_le trivial)
      (fun x _ => h.norm_b_le x trivial) (fun x hx => ?_) hv hB (fun x _ => hLv' x)
    · refine h2.trans ?_
      rw [div_le_iff₀ (by positivity)]
      have h3 := mul_le_mul_of_nonneg_right hk2 hB0
      have h4 := mul_le_mul_of_nonneg_right hk1 hF
      have h5 : 4 * (Lam : ℝ) * B / (1 / 4) ^ 2 = 64 * (Lam * B) := by ring
      rw [h5]
      linarith
    · have h3 := (abs_le.1 (hζ x y)).1
      have h4 := mem_ball.1 hx
      have h5 : k * (1 / 4) ≤ k * ζ x := by gcongr; linarith
      change L.c x - μ x ≤ _
      linarith [hc x, hμ x]
  -- the points with `ζ < 1 / 2`
  have h2 : ∀ x, |v x| ≤ B / 2 + 4 * F + slabConst lam Lam d * F := by
    intro x
    by_cases hx : ζ x < 1 / 2
    · refine (L.subZeroth μ).abs_le_add_mul (Ω := {x | ζ x < 1 / 2})
        (isOpen_lt hζc continuous_const) hζb hl (fun x _ => h.elliptic x trivial)
        (fun x _ => h.norm_b_le x trivial) (fun x _ => sub_nonpos.2 ((hc x).trans (hμ0 x))) hℓ hd
        hv.contDiffOn hv.continuous.continuousOn (by positivity) hF (fun y hy => h1 y ?_)
        (fun x _ => hLv' x) x hx
      exact (frontier_lt_subset_eq hζc continuous_const hy).ge
    · linarith [h1 x (not_lt.1 hx)]
  have h3 : B ≤ B / 2 + 4 * F + slabConst lam Lam d * F := ciSup_le h2
  intro x
  linarith [hB x]

/-- The boundary values: let `ζ` be positive outside of `closure Ω`, and let `y` be a point of the
frontier with an exterior ball. For every `ε > 0` there is a neighbourhood of `y` in which the
functions `v` as above with `|v| ≤ A` are bounded by `ε`, for all large `k`. -/
private theorem exists_penalized_frontier (h : L.IsHolderElliptic lam Lam α univ) (hl : 0 < lam)
    (hc : ∀ x, L.c x ≤ 0) (hF : 0 ≤ F) (hζ0 : ∀ x, 0 ≤ ζ x) (hζ : ∀ x y, |ζ x - ζ y| ≤ dist x y)
    (hΩ : IsOpen Ω) (hζΩ : ∀ x ∉ closure Ω, 0 < ζ x) {p y : E} {ρ : ℝ} (hρ : 0 < ρ)
    (hy : y ∈ frontier Ω) (hball : closedBall p ρ ∩ closure Ω = {y}) {A : ℝ} (hA : 0 ≤ A) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ V ∈ 𝓝 y, ∃ k₀ > 0, ∀ k ≥ k₀, ∀ μ : E → ℝ, (∀ x, k * ζ x ≤ μ x) → ∀ v : E → ℝ,
      ContDiff ℝ 2 v → (∀ x, |v x| ≤ A) → (∀ x, |L.app v x - μ x * v x| ≤ F) →
      ∀ x ∈ V, |v x| ≤ ε := by
  have hζc : Continuous ζ := (LipschitzWith.of_dist_le_mul (K := 1) fun x y => by
    rw [NNReal.coe_one, one_mul, Real.dist_eq]; exact hζ x y).continuous
  obtain ⟨w, hwC, hw0, -, hwA, hwδ, hwL⟩ := exists_barrier hl Lam.coe_nonneg p hρ hA hF
  obtain ⟨r, hr, hrρ, hrw⟩ := hwδ (ε / 4) (by positivity)
  have hyp := norm_sub_eq_of_closedBall_inter hΩ hy hball
  have hr0 : 0 < r := by linarith
  -- `ζ` is positive on the sphere with the radius `r`
  obtain ⟨z₁, hz₁, hz⟩ := (isCompact_sphere p r).exists_forall_le' (f := ζ) (a := 0)
    hζc.continuousOn fun x hx => hζΩ x fun hxΩ => by
      have h1 := le_norm_sub_of_closedBall_inter hΩ hy hball hxΩ
      rw [mem_sphere_iff_norm.1 hx] at h1
      linarith
  set z : ℝ := min z₁ 1 with hzdef
  have hz0 : 0 < z := lt_min hz₁ one_pos
  have hz1 : z ≤ 1 := min_le_right _ _
  set D : ℝ := 4 * Lam * A / (z / 2) ^ 2 + F with hD
  have hD0 : 0 ≤ D := by positivity
  refine ⟨ball p (2 * ρ) ∩ (closedBall p r)ᶜ ∩ {x | w x < ε / 2}, ?_, 8 * D / (z * ε) + 1,
    by positivity, fun k hk μ hμ v hv hvA hLv => ?_⟩
  · refine ((isOpen_ball.inter isClosed_closedBall.isOpen_compl).inter
      (isOpen_lt hwC.continuous continuous_const)).mem_nhds ⟨⟨?_, ?_⟩, ?_⟩
    · rw [mem_ball_iff_norm, hyp]
      linarith
    · rw [mem_compl_iff, mem_closedBall_iff_norm, hyp]
      exact not_le.2 hrρ
    · rw [mem_ofPred_eq, hw0 y hyp]
      positivity
  have hk0 : 0 < k := lt_of_lt_of_le (by positivity) hk
  have hμ0 : ∀ x, 0 ≤ μ x := fun x => (mul_nonneg hk0.le (hζ0 x)).trans (hμ x)
  have hLv' : ∀ x, |(L.subZeroth μ).app v x| ≤ F := fun x => by rw [subZeroth_app]; exact hLv x
  have hc' : ∀ x, (L.subZeroth μ).c x ≤ 0 := fun x => sub_nonpos.2 ((hc x).trans (hμ0 x))
  -- on the sphere with the radius `r` the functions are small
  have h1 : ∀ y₀, ‖y₀ - p‖ = r → |v y₀| ≤ ε / 4 := by
    intro y₀ hy₀
    have h2 := abs_le_of_c_le_neg (L := L.subZeroth μ) (y := y₀) (s := z / 2) (A := A) (F := F)
      (m := k * (z / 2)) (lam := lam) (Lam := Lam) (by positivity) (by linarith) (by positivity) hl
      Lam.coe_nonneg hF hA (fun x _ => h.elliptic x trivial) (fun x _ => h.trace_le trivial)
      (fun x _ => h.norm_b_le x trivial) (fun x hx => ?_) hv hvA (fun x _ => hLv' x)
    · refine h2.trans ?_
      rw [← hD, div_le_iff₀ (by positivity)]
      have h3 : 8 * D / (z * ε) ≤ k := by linarith
      rw [div_le_iff₀ (by positivity)] at h3
      linarith
    · have h3 := (abs_le.1 (hζ x y₀)).1
      have h4 := mem_ball.1 hx
      have h5 := (min_le_left z₁ 1).trans (hz y₀ (mem_sphere_iff_norm.2 hy₀))
      have h6 : k * (z / 2) ≤ k * ζ x := by gcongr; linarith
      change L.c x - μ x ≤ _
      linarith [hc x, hμ x]
  -- comparison with the barrier in the shell
  have key : ∀ v : E → ℝ, ContDiff ℝ 2 v → (∀ x, |v x| ≤ A) →
      (∀ y₀, ‖y₀ - p‖ = r → |v y₀| ≤ ε / 4) → (∀ x, |(L.subZeroth μ).app v x| ≤ F) →
      ∀ x ∈ ball p (2 * ρ) ∩ (closedBall p r)ᶜ, v x ≤ w x + ε / 2 := by
    intro v hv hvA h1 hLv x hx
    have hW : ContDiff ℝ 2 fun x => w x + ε / 2 := hwC.add contDiff_const
    refine (L.subZeroth μ).le_of_app_le (Ω := ball p (2 * ρ) ∩ (closedBall p r)ᶜ)
      (isOpen_ball.inter isClosed_closedBall.isOpen_compl) (isBounded_ball.subset inter_subset_left)
      hl (fun x _ => h.elliptic x trivial) (fun x _ => h.norm_b_le x trivial) (fun x _ => hc' x)
      hv.contDiffOn hv.continuous.continuousOn hW.contDiffOn hW.continuous.continuousOn
      (fun q hq => ?_) (fun q hq => ?_) x (subset_closure hx)
    · rcases frontier_inter_subset _ _ hq with h2 | h2
      · have h3 : ‖q - p‖ = 2 * ρ := by simpa [dist_eq_norm] using frontier_ball_subset_sphere h2.1
        linarith [(abs_le.1 (hvA q)).2, hwA q h3.ge]
      · have h3 : ‖q - p‖ = r := by
          rw [frontier_compl] at h2
          simpa [dist_eq_norm] using frontier_closedBall_subset_sphere h2.2
        linarith [(abs_le.1 (h1 q h3)).2, hrw q h3.ge]
    · have h2 : r < ‖q - p‖ := by simpa [dist_eq_norm] using hq.2
      have h3 := hrw q h2.le
      exact (hwL (L.subZeroth μ) q (ε / 2) (by linarith) (mem_ball_iff_norm.1 hq.1).le
        (h.elliptic q trivial) (h.trace_le trivial) (h.norm_b_le q trivial) (hc' q)
        (by linarith)).trans (abs_le.1 (hLv q)).1
  intro x hx
  have h2 := key v hv hvA h1 hLv' x hx.1
  have h3 := key (fun x => -v x) hv.neg (by simpa using hvA) (by simpa using h1)
    (by simpa [app_neg] using hLv') x hx.1
  have h4 : w x < ε / 2 := hx.2
  exact abs_le.2 ⟨by linarith, by linarith⟩

end Penalized

/-! ### The theorem of existence -/

private theorem exists_tendstoUniformlyOn {X : Type*} {v : ℕ → X → ℝ} {s : Set X}
    (h : UniformCauchySeqOn v atTop s) : ∃ u, TendstoUniformlyOn v u atTop s := by
  have h1 : ∀ x, ∃ y, x ∈ s → Tendsto (fun m => v m x) atTop (𝓝 y) := fun x => by
    by_cases hx : x ∈ s
    · obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete (h.cauchySeq hx)
      exact ⟨y, fun _ => hy⟩
    · exact ⟨0, fun h => absurd h hx⟩
  choose u hu using h1
  exact ⟨u, h.tendstoUniformlyOn_of_tendsto hu⟩

variable [Nontrivial E]

/-- The Dirichlet problem with the boundary values `0`, for coefficients that are Hölder continuous
on the whole space. -/
private theorem exists_dirichlet_zero (hΩ : IsOpen Ω) (hbd : Bornology.IsBounded Ω)
    (hext : ExteriorBall Ω) (h : L.IsHolderElliptic lam Lam α univ) (hl : 0 < lam) (hα : 0 < α)
    (hα' : α < 1) (hc : ∀ x, L.c x ≤ 0) {f : E → ℝ} (hf : LocallyHolderOn α f Ω) {F : ℝ}
    (hF : ∀ x ∈ Ω, |f x| ≤ F) :
    ∃ u : E → ℝ, ContinuousOn u (closure Ω) ∧ ContDiffOn ℝ 2 u Ω ∧
      LocallyHolderOn α (fderiv ℝ (fderiv ℝ u)) Ω ∧ (∀ x ∈ Ω, L.app u x = f x) ∧
      ∀ x ∈ frontier Ω, u x = 0 := by
  rcases Ω.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, by simp, by simp, fun x hx => hx.elim, fun x hx => hx.elim, by simp⟩
  have hF0 : 0 ≤ F := (abs_nonneg _).trans (hF _ hne.some_mem)
  have hcne : Ωᶜ.Nonempty := by
    rw [nonempty_compl]
    rintro rfl
    exact NormedSpace.unbounded_univ ℝ E hbd
  -- the penalty
  set ζ : E → ℝ := fun x => min 1 (infDist x (closure Ω)) with hζdef
  have hζ0 : ∀ x, 0 ≤ ζ x := fun x => le_min zero_le_one infDist_nonneg
  have hζ1 : ∀ x, ζ x ≤ 1 := fun x => min_le_left _ _
  have hζ : ∀ x y, |ζ x - ζ y| ≤ dist x y := fun x y => by
    have h1 := (lipschitz_infDist_pt (closure Ω)).dist_le_mul x y
    rw [NNReal.coe_one, one_mul, Real.dist_eq] at h1
    exact ((abs_min_sub_min_le_max 1 _ 1 _).trans
      (max_le (by rw [sub_self, abs_zero]; exact abs_nonneg _) le_rfl)).trans h1
  have hζΩ : ∀ x ∈ closure Ω, ζ x = 0 := fun x hx => by
    simp only [hζdef, infDist_zero_of_mem hx, min_eq_right zero_le_one]
  have hζΩ' : ∀ x ∉ closure Ω, 0 < ζ x := fun x hx =>
    lt_min one_pos ((isClosed_closure.notMem_iff_infDist_pos hne.closure).1 hx)
  have hζb : Bornology.IsBounded {x | ζ x < 1 / 2} := by
    refine (hbd.closure.cthickening (δ := 1)).subset fun x hx => ?_
    rw [cthickening_eq_preimage_infEDist, mem_preimage, mem_Iic]
    rcases min_lt_iff.1 (show min 1 (infDist x (closure Ω)) < 1 / 2 from hx) with h1 | h1
    · norm_num at h1
    · rw [← ENNReal.ofReal_toReal (infEDist_ne_top hne.closure)]
      exact ENNReal.ofReal_le_ofReal (h1.le.trans (by norm_num))
  -- the solutions of the penalized equations
  have hm0 : ∀ m : ℕ, (0 : ℝ) < m + 1 := fun m => by positivity
  choose g hgH hgF hgf using fun m : ℕ =>
    hf.exists_holderWith_eq hΩ hbd hα hα'.le hF hF0 (hm0 m)
  set μ : ℕ → E → ℝ := fun m x => (m + 1 : ℝ)⁻¹ + (m + 1) * ζ x with hμ
  have hμpos : ∀ (m : ℕ) x, (m + 1 : ℝ) * ζ x ≤ μ m x := fun m x =>
    le_add_of_nonneg_left (inv_nonneg.2 (hm0 m).le)
  have hex : ∀ m : ℕ, ∃ v : E → ℝ, MemHolderSpace 2 α v univ ∧
      ∀ x, (L.subZeroth (μ m)).app v x = g m x := fun m => by
    obtain ⟨N, hN⟩ := hgH m
    have h1 : ∀ x, ‖μ m x‖ ≤ (m + 2 : ℝ≥0) := fun x => by
      have h2 : (m + 1 : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [m.cast_nonneg (α := ℝ)])
      have h3 : (m + 1 : ℝ) * ζ x ≤ (m + 1) * 1 := by gcongr; exact hζ1 x
      rw [Real.norm_of_nonneg ((mul_nonneg (hm0 m).le (hζ0 x)).trans (hμpos m x))]
      push_cast
      simp only [hμ]
      linarith
    have h2 : HolderOnWith (m + 1) 1 (μ m) univ := holderOnWith_iff_norm_sub_le.2 fun x _ y _ => by
      have h3 : μ m x - μ m y = (m + 1) * (ζ x - ζ y) := by simp only [hμ]; ring
      rw [h3, norm_mul, Real.norm_of_nonneg (hm0 m).le, NNReal.coe_one, Real.rpow_one]
      push_cast
      gcongr
      exact hζ x y
    have h3 := h2.of_exponent_le (fun x _ => h1 x) hα'.le
    have h4 := h.subZeroth (M := 2 * (m + 2) + (m + 1))
      (fun x _ => (h1 x).trans (by push_cast; linarith [m.cast_nonneg (α := ℝ)])) h3
    refine exists_wholeSpace h4 hl hα hα' (inv_pos.2 (hm0 m)) (fun x => ?_)
      ((memHolderSpace_zero_iff hα).2 ⟨⟨F, fun x _ => hgF m x⟩, N, hN.holderOnWith _⟩)
    change L.c x - μ m x ≤ _
    have h5 := mul_nonneg (hm0 m).le (hζ0 x)
    simp only [hμ]
    linarith [hc x]
  choose v hvm hv using hex
  have hvC : ∀ m, ContDiff ℝ 2 (v m) := fun m => contDiffOn_univ.1 (hvm m).contDiffOn
  have hvb : ∀ m, ∃ B, ∀ x, |v m x| ≤ B := fun m => ⟨_, fun x =>
    norm_apply_le (hvm m).ne_top (mem_univ x)⟩
  have hLv : ∀ m x, L.app (v m) x - μ m x * v m x = g m x := fun m x => by
    rw [← subZeroth_app, hv]
  have hLvF : ∀ m x, |L.app (v m) x - μ m x * v m x| ≤ F := fun m x => by
    rw [hLv]; exact hgF m x
  have hvH : ∀ m, LocallyHolderOn α (fderiv ℝ (fderiv ℝ (v m))) Ω := fun m => by
    obtain ⟨M, hM⟩ := exists_holderWith_fderiv_fderiv hα (HolderSpace.mk (v m) (hvm m))
    rw [coe_mk_univ] at hM
    exact ((hM.holderOnWith univ).locallyHolderOn isOpen_univ).mono (subset_univ _)
  have htop : Tendsto (fun m : ℕ => (m + 1 : ℝ)) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hinv : Tendsto (fun m : ℕ => (m + 1 : ℝ)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp htop
  -- the uniform bound
  obtain ⟨A, hA0, k₀, -, hk₀⟩ := exists_penalized_bound h hl hc hF0 hζ0 hζ hζb
  have hvA : ∀ᶠ m in atTop, ∀ x, |v m x| ≤ A := (htop.eventually_ge_atTop k₀).mono fun m hm =>
    hk₀ _ hm (μ m) (hμpos m) (v m) (hvC m) (hvb m) (hLvF m)
  -- the functions converge to zero uniformly on the frontier
  have hfr : ∀ ε > 0, ∀ᶠ m in atTop, ∀ x ∈ frontier Ω, |v m x| ≤ ε := by
    intro ε hε
    have hK : IsCompact (frontier Ω) := hbd.isCompact_closure.of_isClosed_subset isClosed_frontier
      frontier_subset_closure
    refine hK.induction_on (p := fun s => ∀ᶠ m in atTop, ∀ x ∈ s, |v m x| ≤ ε) (by simp)
      (fun s t hst ht => ht.mono fun m hm x hx => hm x (hst hx))
      (fun s t hs ht => (hs.and ht).mono fun m hm x hx => hx.elim (hm.1 x) (hm.2 x)) ?_
    intro y hy
    obtain ⟨p, ρ, hρ, hball⟩ := hext y hy
    obtain ⟨V, hV, k₁, -, hk₁⟩ := exists_penalized_frontier h hl hc hF0 hζ0 hζ hΩ hζΩ' hρ hy hball
      hA0 hε
    refine ⟨V, mem_nhdsWithin_of_mem_nhds hV, ?_⟩
    filter_upwards [htop.eventually_ge_atTop k₁, hvA] with m hm hmA
    exact hk₁ _ hm (μ m) (hμpos m) (v m) (hvC m) hmA (hLvF m)
  -- in `Ω` the penalty vanishes
  have hLvΩ : ∀ m, ∀ x ∈ Ω, L.app (v m) x - (m + 1 : ℝ)⁻¹ * v m x = g m x := fun m x hx => by
    rw [← hLv m x]
    simp only [hμ, hζΩ x (subset_closure hx), mul_zero, add_zero]
  have hinv1 : ∀ m : ℕ, (m + 1 : ℝ)⁻¹ ≤ 1 := fun m =>
    inv_le_one_of_one_le₀ (by linarith [m.cast_nonneg (α := ℝ)])
  have hLvΩ' : ∀ m, (∀ x, |v m x| ≤ A) → ∀ x ∈ Ω, |L.app (v m) x| ≤ F + A := fun m hm x hx => by
    have h1 : L.app (v m) x = g m x + (m + 1 : ℝ)⁻¹ * v m x := by linarith [hLvΩ m x hx]
    rw [h1]
    refine (abs_add_le _ _).trans (add_le_add (hgF m x) ?_)
    rw [abs_mul, abs_of_pos (inv_pos.2 (hm0 m))]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hinv1 m)).trans (hm x)
  -- the sequence is a uniform Cauchy sequence on `closure Ω`
  have hcau : UniformCauchySeqOn v atTop (closure Ω) := by
    refine Metric.uniformCauchySeqOn_iff.2 fun ε hε => ?_
    set η : ℝ := ε / 8 with hη
    have hη0 : 0 < η := by positivity
    -- the functions are small near the frontier, uniformly in `m`
    obtain ⟨κ, hκ0, hκ⟩ : ∃ κ > 0, ∀ᶠ m in atTop, ∀ x ∈ closure Ω, infDist x Ωᶜ < κ →
        |v m x| ≤ 2 * η := by
      obtain ⟨κ, hκ, H⟩ := exists_abs_le_add_of_infDist_lt hΩ hbd hext hl Lam.coe_nonneg
        (add_nonneg hF0 hA0) hη0
      refine ⟨κ, hκ, ?_⟩
      filter_upwards [hvA, hfr η hη0] with m hm₁ hm₂ x hx hxκ
      linarith [H L (v m) η (fun x _ => h.elliptic x trivial) (fun x _ => h.trace_le trivial)
        (fun x _ => h.norm_b_le x trivial) (fun x _ => hc x) (hvC m).contDiffOn
        (hvC m).continuous.continuousOn hη0.le hm₂ (hLvΩ' m hm₁) x hx hxκ]
    -- comparison in the set of the points with distance `> κ / 2` from the complement
    set Ω' : Set E := {x | κ / 2 < infDist x Ωᶜ} with hΩ'
    have hΩ'o : IsOpen Ω' := isOpen_lt continuous_const (continuous_infDist_pt _)
    have hΩ'Ω : Ω' ⊆ Ω := fun x hx => by
      by_contra hxΩ
      have h1 : κ / 2 < infDist x Ωᶜ := hx
      rw [infDist_zero_of_mem (show x ∈ Ωᶜ from hxΩ)] at h1
      linarith
    obtain ⟨ℓ, d, hℓ, hd⟩ := exists_slab hbd
    set C : ℝ := slabConst lam Lam d with hCdef
    have hC0 : 0 ≤ C := slabConst_nonneg hl Lam.coe_nonneg
    have hsmall : ∀ᶠ m : ℕ in atTop, C * (2 * A * (m + 1 : ℝ)⁻¹) < η := by
      have h1 := (hinv.const_mul (2 * A)).const_mul C
      rw [mul_zero, mul_zero] at h1
      exact h1.eventually (gt_mem_nhds hη0)
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hvA.and (hκ.and (hsmall.and
      (htop.eventually_ge_atTop (4 / κ)))))
    refine ⟨N, fun m hm n hn x hx => ?_⟩
    rw [Real.dist_eq]
    obtain ⟨hm₁, hm₂, -, hm₄⟩ := hN m hm
    obtain ⟨hn₁, hn₂, -, hn₄⟩ := hN n hn
    obtain ⟨-, -, hN₃, -⟩ := hN N le_rfl
    have hnear : ∀ x ∈ closure Ω, infDist x Ωᶜ < κ → |v m x - v n x| ≤ 4 * η := fun x hx hxκ =>
      (abs_sub _ _).trans (by linarith [hm₂ x hx hxκ, hn₂ x hx hxκ])
    by_cases hxΩ' : x ∈ Ω'
    · have hinvN : ∀ q ≥ N, (q + 1 : ℝ)⁻¹ ≤ (N + 1 : ℝ)⁻¹ := fun q hq => by
        have : (N : ℝ) ≤ q := by exact_mod_cast hq
        gcongr
      have hgeq : ∀ q : ℕ, 4 / κ ≤ q + 1 → ∀ z ∈ Ω', g q z = f z := fun q hq z hz => by
        refine hgf q z ?_
        have h1 : κ / 2 < infDist z Ωᶜ := hz
        have h2 : 4 / κ * (κ / 2) ≤ (q + 1) * infDist z Ωᶜ := by gcongr
        rwa [show 4 / κ * (κ / 2) = 2 by field_simp; norm_num] at h2
      have h1 := L.abs_le_add_mul (u := fun x => v m x - v n x) (m := 4 * η)
        (F := 2 * A * (N + 1 : ℝ)⁻¹) hΩ'o (hbd.subset hΩ'Ω) hl (fun x _ => h.elliptic x trivial)
        (fun x _ => h.norm_b_le x trivial) (fun x _ => hc x) hℓ (fun x hx => hd x (hΩ'Ω hx))
        ((hvC m).sub (hvC n)).contDiffOn ((hvC m).sub (hvC n)).continuous.continuousOn
        (by positivity) (by positivity) (fun z hz => ?_) (fun z hz => ?_) x hxΩ'
      · refine lt_of_le_of_lt h1 ?_
        have h2 : 4 * η + η < ε := by linarith
        linarith
      · refine hnear z (closure_mono hΩ'Ω (frontier_subset_closure hz)) ?_
        rw [← frontier_lt_subset_eq continuous_const (continuous_infDist_pt _) hz]
        linarith
      · have h2 := hLvΩ m z (hΩ'Ω hz)
        have h3 := hLvΩ n z (hΩ'Ω hz)
        rw [hgeq m hm₄ z hz] at h2
        rw [hgeq n hn₄ z hz] at h3
        rw [app_sub _ (hvC m).contDiffAt (hvC n).contDiffAt, show L.app (v m) z - L.app (v n) z =
          (m + 1 : ℝ)⁻¹ * v m z - (n + 1 : ℝ)⁻¹ * v n z by linarith]
        refine (abs_sub _ _).trans ?_
        rw [abs_mul, abs_mul, abs_of_pos (inv_pos.2 (hm0 m)), abs_of_pos (inv_pos.2 (hm0 n))]
        have h4 := mul_le_mul (hinvN m hm) (hm₁ z) (abs_nonneg _) (inv_nonneg.2 (hm0 N).le)
        have h5 := mul_le_mul (hinvN n hn) (hn₁ z) (abs_nonneg _) (inv_nonneg.2 (hm0 N).le)
        linarith
    · have h1 : infDist x Ωᶜ ≤ κ / 2 := not_lt.1 hxΩ'
      exact (hnear x hx (by linarith)).trans_lt (by linarith)
  -- near each point of `Ω` the right sides agree with `f` from some index on
  have hgev : ∀ x ∈ Ω, ∃ δ > 0, ∀ᶠ m in atTop, ∀ y ∈ ball x δ, g m y = f y := fun x hx => by
    obtain ⟨δ, hδ, h1⟩ := exists_ball_eventually_two_le hΩ hcne hx
    exact ⟨δ, hδ, h1.mono fun m hm y hy => hgf m y (hm y hy)⟩
  -- the limit
  obtain ⟨u, hu⟩ := exists_tendstoUniformlyOn hcau
  have hsol := contDiffOn_of_tendsto_solutions (L := L) (v := v) (g := g) (u := u) (f := f) hΩ hα
    hα' ((h.mono (subset_univ Ω)).isLocallyHolderElliptic hl hΩ) hinv
    (Eventually.of_forall fun m => (hvC m).contDiffOn) (Eventually.of_forall hvH)
    (Eventually.of_forall hLvΩ) (fun x hx => ?_) (fun x hx => ?_)
    (hu.mono subset_closure).tendstoLocallyUniformlyOn
  · refine ⟨u, hu.continuousOn (Eventually.of_forall fun m =>
      (hvC m).continuous.continuousOn).frequently, hsol.1, hsol.2.1, hsol.2.2, fun x hx => ?_⟩
    refine tendsto_nhds_unique (hu.tendsto_at (frontier_subset_closure hx))
      (Metric.tendsto_nhds.2 fun ε hε => (hfr (ε / 2) (half_pos hε)).mono fun m hm => ?_)
    rw [Real.dist_eq, sub_zero]
    exact (hm x hx).trans_lt (half_lt_self hε)
  · obtain ⟨δ, hδ, hδf⟩ := hgev x hx
    obtain ⟨δ', hδ', -, -, M, hM, hMb⟩ := hf.exists_ball hΩ hx
    refine ⟨min δ δ', lt_min hδ hδ', M, hδf.mono fun m hm => ⟨holderOnWith_iff_norm_sub_le.2
      fun y hy z hz => ?_, fun y hy => ?_⟩⟩
    · rw [hm y (ball_subset_ball (min_le_left _ _) hy),
        hm z (ball_subset_ball (min_le_left _ _) hz)]
      exact holderOnWith_iff_norm_sub_le.1 hM y (ball_subset_ball (min_le_right _ _) hy) z
        (ball_subset_ball (min_le_right _ _) hz)
    · rw [hm y (ball_subset_ball (min_le_left _ _) hy)]
      exact hMb y (ball_subset_ball (min_le_right _ _) hy)
  · obtain ⟨δ, hδ, hδf⟩ := hgev x hx
    exact tendsto_const_nhds.congr' (hδf.mono fun m hm => (hm x (mem_ball_self hδ)).symm)

/-- The solutions of the Dirichlet problem `L u = f` in `Ω`, `u = φ` on the frontier: `u` is
continuous on `closure Ω`, of class `C²` in `Ω`, and its second derivative is locally Hölder
continuous in `Ω` with the exponent `α`. The last condition follows from the others if `f` and the
coefficients of `L` are locally Hölder continuous: see
`SecondOrderOp.IsDirichletSolution.of_contDiffOn`. -/
structure IsDirichletSolution (L : SecondOrderOp E) (α : ℝ≥0) (Ω : Set E) (f φ u : E → ℝ) :
    Prop where
  continuousOn : ContinuousOn u (closure Ω)
  contDiffOn : ContDiffOn ℝ 2 u Ω
  locallyHolderOn : LocallyHolderOn α (fderiv ℝ (fderiv ℝ u)) Ω
  app_eq : ∀ x ∈ Ω, L.app u x = f x
  eqOn_frontier : EqOn u φ (frontier Ω)

omit [FiniteDimensional ℝ E] [Nontrivial E] in
theorem _root_.LocallyHolderOn.fderiv_fderiv_add (hΩ : IsOpen Ω) {u v : E → ℝ}
    (hu : ContDiffOn ℝ 2 u Ω) (hv : ContDiffOn ℝ 2 v Ω)
    (hu' : LocallyHolderOn α (fderiv ℝ (fderiv ℝ u)) Ω)
    (hv' : LocallyHolderOn α (fderiv ℝ (fderiv ℝ v)) Ω) :
    LocallyHolderOn α (fderiv ℝ (fderiv ℝ fun x => u x + v x)) Ω :=
  (hu'.add hv').congr hΩ fun _ hx => ContDiffAt.fderiv_fderiv_add
    (hu.contDiffAt (hΩ.mem_nhds hx)) (hv.contDiffAt (hΩ.mem_nhds hx))

/-- The Dirichlet problem with smooth boundary values, for coefficients that are Hölder continuous
on the whole space. -/
private theorem exists_dirichlet_smooth (hΩ : IsOpen Ω) (hbd : Bornology.IsBounded Ω)
    (hext : ExteriorBall Ω) (h : L.IsHolderElliptic lam Lam α univ) (hl : 0 < lam) (hα : 0 < α)
    (hα' : α < 1) (hc : ∀ x, L.c x ≤ 0) {f : E → ℝ} (hf : LocallyHolderOn α f Ω) {F : ℝ}
    (hF : ∀ x ∈ Ω, |f x| ≤ F) {φ : E → ℝ} (hφ : ContDiff ℝ 3 φ) (hφc : HasCompactSupport φ) :
    ∃ u, L.IsDirichletSolution α Ω f φ u := by
  have hφ2 : ContDiff ℝ 2 φ := hφ.of_le (by norm_num)
  have h1 : MemHolderSpace 2 α φ univ := hφc.memHolderSpace hφ hα'.le
  have h2 := (holderL h hα hα'.le (HolderSpace.mk φ h1)).memHolderSpace
  have h3 : ⇑(holderL h hα hα'.le (HolderSpace.mk φ h1)) = L.app φ := funext fun x => by
    rw [holderL_apply, coe_mk_univ]
  rw [h3] at h2
  obtain ⟨⟨A, hA⟩, N, hN⟩ := (memHolderSpace_zero_iff hα).1 h2
  have hN' : LocallyHolderOn α (L.app φ) Ω :=
    (hN.locallyHolderOn isOpen_univ).mono (subset_univ _)
  obtain ⟨v, hvc, hvC, hvH, hvL, hv0⟩ := exists_dirichlet_zero hΩ hbd hext h hl hα hα' hc
    (hf.sub hN') (F := F + A)
    (fun x hx => (abs_sub _ _).trans (add_le_add (hF x hx) (hA x trivial)))
  refine ⟨fun x => v x + φ x, hvc.add hφ.continuous.continuousOn, hvC.add hφ2.contDiffOn,
    LocallyHolderOn.fderiv_fderiv_add hΩ hvC hφ2.contDiffOn hvH fun x _ =>
      exists_holderOnWith_of_contDiff hφ hα'.le x, fun x hx => ?_, fun x hx => ?_⟩
  · rw [app_add _ (hvC.contDiffAt (hΩ.mem_nhds hx)) hφ2.contDiffAt, hvL x hx, sub_add_cancel]
  · simp only [hv0 x hx, zero_add]

omit [Nontrivial E] in
/-- A continuous function on a compact set is a uniform limit of smooth functions with compact
support. -/
private theorem exists_contDiff_approx {K : Set E} (hK : IsCompact K) {φ : E → ℝ}
    (hφ : ContinuousOn φ K) {ε : ℝ} (hε : 0 < ε) :
    ∃ ψ : E → ℝ, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧ ∀ x ∈ K, |ψ x - φ x| ≤ ε := by
  obtain ⟨g, hg⟩ := ContinuousMap.exists_restrict_eq hK.isClosed ⟨K.domRestrict φ, hφ.domRestrict⟩
  have hgφ : ∀ x ∈ K, g x = φ x := fun x hx => DFunLike.congr_fun hg ⟨x, hx⟩
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
  let χ : ContDiffBump (0 : E) := ⟨max R 1, max R 1 + 1, by positivity, by linarith⟩
  have hχ : ∀ x ∈ K, χ x = 1 := fun x hx =>
    χ.one_of_mem_closedBall (closedBall_subset_closedBall (le_max_left _ _) (hR hx))
  have h1 : UniformContinuous fun x => χ x * g x :=
    HasCompactSupport.uniformContinuous_of_continuous χ.hasCompactSupport.mul_right
      (χ.continuous.mul g.continuous)
  obtain ⟨ψ, hψ, hψg⟩ := h1.exists_contDiff_dist_le hε
  refine ⟨fun x => χ x * ψ x, χ.contDiff.mul hψ, χ.hasCompactSupport.mul_right, fun x hx => ?_⟩
  have h2 := hψg x
  rw [hχ x hx, one_mul, hgφ x hx, Real.dist_eq] at h2
  change |χ x * ψ x - φ x| ≤ ε
  rw [hχ x hx, one_mul]
  exact h2.le

/-- From smooth to continuous boundary values. -/
private theorem exists_isDirichletSolution_of_smooth (hΩ : IsOpen Ω) (hbd : Bornology.IsBounded Ω)
    (hU : L.IsUniformlyElliptic lam Lam Ω) (hL : L.IsLocallyHolderElliptic α Ω) (hl : 0 < lam)
    (hα : 0 < α) (hα' : α < 1) (hc : ∀ x ∈ Ω, L.c x ≤ 0) {f : E → ℝ} (hf : LocallyHolderOn α f Ω)
    (H : ∀ ψ : E → ℝ, ContDiff ℝ 3 ψ → HasCompactSupport ψ →
      ∃ u, L.IsDirichletSolution α Ω f ψ u) {φ : E → ℝ} (hφ : ContinuousOn φ (frontier Ω)) :
    ∃ u, L.IsDirichletSolution α Ω f φ u := by
  have hK : IsCompact (frontier Ω) := hbd.isCompact_closure.of_isClosed_subset isClosed_frontier
    frontier_subset_closure
  have hm0 : ∀ m : ℕ, (0 : ℝ) < (m + 1 : ℝ)⁻¹ := fun m => by positivity
  choose ψ hψ hψc hψφ using fun m : ℕ => exists_contDiff_approx hK hφ (hm0 m)
  choose v hv using fun m : ℕ => H (ψ m) ((hψ m).of_le (by simp)) (hψc m)
  have hinv : Tendsto (fun m : ℕ => (m + 1 : ℝ)⁻¹) atTop (𝓝 0) := by
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  obtain ⟨ℓ, d, hℓ, hd⟩ := exists_slab hbd
  -- the differences are bounded by their values on the frontier
  have hdiff : ∀ m n, ∀ x ∈ closure Ω, |v m x - v n x| ≤ (m + 1 : ℝ)⁻¹ + (n + 1 : ℝ)⁻¹ := by
    intro m n x hx
    have hfr : ∀ x ∈ frontier Ω, |v m x - v n x| ≤ (m + 1 : ℝ)⁻¹ + (n + 1 : ℝ)⁻¹ := fun x hx => by
      rw [(hv m).eqOn_frontier hx, (hv n).eqOn_frontier hx,
        show ψ m x - ψ n x = (ψ m x - φ x) - (ψ n x - φ x) by ring]
      exact (abs_sub _ _).trans (add_le_add (hψφ m x hx) (hψφ n x hx))
    by_cases hxΩ : x ∈ Ω
    · have h1 := L.abs_le_add_mul (u := fun x => v m x - v n x) (F := 0) hΩ hbd hl
        hU.elliptic hU.norm_b_le hc hℓ hd
        ((hv m).contDiffOn.sub (hv n).contDiffOn) ((hv m).continuousOn.sub (hv n).continuousOn)
        (add_pos (hm0 m) (hm0 n)).le le_rfl hfr (fun z hz => by
          rw [app_sub _ ((hv m).contDiffOn.contDiffAt (hΩ.mem_nhds hz))
            ((hv n).contDiffOn.contDiffAt (hΩ.mem_nhds hz)), (hv m).app_eq z hz, (hv n).app_eq z hz,
            sub_self, abs_zero]) x hxΩ
      rwa [mul_zero, add_zero] at h1
    · exact hfr x (by rw [hΩ.frontier_eq]; exact ⟨hx, hxΩ⟩)
  have hcau : UniformCauchySeqOn v atTop (closure Ω) := by
    refine Metric.uniformCauchySeqOn_iff.2 fun ε hε => ?_
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hinv.eventually (gt_mem_nhds (half_pos hε)))
    refine ⟨N, fun m hm n hn x hx => ?_⟩
    rw [Real.dist_eq]
    linarith [hdiff m n x hx, hN m hm, hN n hn]
  obtain ⟨u, hu⟩ := exists_tendstoUniformlyOn hcau
  obtain ⟨h1, h2, h3⟩ := contDiffOn_of_tendsto_solutions (L := L) (μ := fun _ => 0) (v := v)
    (g := fun _ => f) (u := u) (f := f) hΩ hα hα' hL tendsto_const_nhds
    (Eventually.of_forall fun m => (hv m).contDiffOn)
    (Eventually.of_forall fun m => (hv m).locallyHolderOn)
    (Eventually.of_forall fun m x hx => by rw [(hv m).app_eq x hx, zero_mul, sub_zero])
    (fun x hx => by
      obtain ⟨δ, hδ, -, -, M, hM, hMb⟩ := hf.exists_ball hΩ hx
      exact ⟨δ, hδ, M, Eventually.of_forall fun _ => ⟨hM, hMb⟩⟩)
    (fun x _ => tendsto_const_nhds) (hu.mono subset_closure).tendstoLocallyUniformlyOn
  refine ⟨u, hu.continuousOn (Eventually.of_forall fun m => (hv m).continuousOn).frequently, h1, h2,
    h3, fun x hx => ?_⟩
  refine tendsto_nhds_unique (hu.tendsto_at (frontier_subset_closure hx))
    (tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (fun m => ?_) hinv))
  rw [(hv m).eqOn_frontier hx]
  exact hψφ m x hx

/-! ### Coefficients that are given in the open set only -/

/-- The operator `χ L + (1 - χ) lam Δ`, where `χ` is the cut-off function `cutoff Ω m`. -/
private noncomputable def cutoffOp (L : SecondOrderOp E) (lam : ℝ) (Ω : Set E) (m : ℝ) :
    SecondOrderOp E :=
  ⟨fun x => lam • EllipticFunctional.laplace E +
      cutoff Ω m x • (L.a x - lam • EllipticFunctional.laplace E),
    fun x => cutoff Ω m x • L.b x, fun x => cutoff Ω m x • L.c x⟩

omit [Nontrivial E] in
/-- Where `χ = 1`, the coefficients are those of `L`. -/
private theorem cutoffOp_eq {m : ℝ} {x : E} (hx : 2 ≤ m * infDist x Ωᶜ) :
    (cutoffOp L lam Ω m).a x = L.a x ∧ (cutoffOp L lam Ω m).b x = L.b x ∧
      (cutoffOp L lam Ω m).c x = L.c x := by
  refine ⟨?_, ?_, ?_⟩ <;> simp only [cutoffOp, cutoff_eq_one hx, one_smul]
  exact add_sub_cancel _ _

omit [Nontrivial E] in
/-- The operators `χ L + (1 - χ) lam Δ` have common constants for all `m`. -/
private theorem isUniformlyElliptic_cutoffOp (hU : L.IsUniformlyElliptic lam Lam Ω) (hl : 0 < lam)
    (m : ℝ) : (cutoffOp L lam Ω m).IsUniformlyElliptic lam
      (Lam + 2 * ‖lam • EllipticFunctional.laplace E‖₊) univ := by
  set Δ₀ := lam • EllipticFunctional.laplace E with hΔ
  have h₀ : EllipticFunctional lam Δ₀ := by
    simpa using (EllipticFunctional.ellipticFunctional_laplace (E := E)).smul hl.le
  have hχ : ∀ x, 0 ≤ cutoff Ω m x := cutoff_nonneg m
  have hχ' : ∀ x, cutoff Ω m x ≤ 1 := cutoff_le_one m
  have hb : ∀ (x : E) {t B : ℝ}, 0 ≤ B → (x ∈ Ω → t ≤ B) → cutoff Ω m x * t ≤ B := by
    intro x t B hB ht
    by_cases hx : x ∈ Ω
    · exact (mul_le_mul_of_nonneg_left (ht hx) (hχ x)).trans (mul_le_of_le_one_left hB (hχ' x))
    · rwa [cutoff_eq_zero_of_notMem m hx, zero_mul]
  have hle : (Lam : ℝ) ≤ (Lam + 2 * ‖Δ₀‖₊ : ℝ≥0) := by
    push_cast
    linarith [norm_nonneg Δ₀]
  refine ⟨fun x _ => ?_, fun x _ => ?_, fun x _ => ?_, fun x _ => ?_⟩
  · change EllipticFunctional lam (Δ₀ + cutoff Ω m x • (L.a x - Δ₀))
    by_cases hx : x ∈ Ω
    · have h1 := (h₀.smul (sub_nonneg.2 (hχ' x))).add ((hU.elliptic x hx).smul (hχ x))
      convert h1 using 1
      · ring
      · module
    · rwa [cutoff_eq_zero_of_notMem m hx, zero_smul, add_zero]
  · change ‖Δ₀ + cutoff Ω m x • (L.a x - Δ₀)‖ ≤ _
    have h1 := hb x (t := ‖L.a x - Δ₀‖) (B := Lam + ‖Δ₀‖) (by positivity) fun hx =>
      (norm_sub_le _ _).trans (add_le_add_left (hU.norm_a_le x hx) _)
    rw [← Real.norm_of_nonneg (hχ x), ← norm_smul] at h1
    refine (norm_add_le _ _).trans ?_
    push_cast
    linarith
  · change ‖cutoff Ω m x • L.b x‖ ≤ _
    rw [norm_smul, Real.norm_of_nonneg (hχ x)]
    exact (hb x Lam.2 (hU.norm_b_le x)).trans hle
  · change |cutoff Ω m x * L.c x| ≤ _
    rw [abs_mul, abs_of_nonneg (hχ x)]
    exact (hb x Lam.2 (hU.abs_c_le x)).trans hle

omit [Nontrivial E] in
/-- The coefficients of `χ L + (1 - χ) lam Δ` are Hölder continuous on the whole space, with a
constant that depends on `m`. -/
private theorem exists_isHolderElliptic_cutoffOp (hΩ : IsOpen Ω) (hbd : Bornology.IsBounded Ω)
    (hα : 0 < α) (hα' : α ≤ 1) (hU : L.IsUniformlyElliptic lam Lam Ω) (hl : 0 < lam)
    (hL : L.IsLocallyHolderElliptic α Ω) {m : ℝ} (hm : 0 < m) :
    ∃ M : ℝ≥0, (cutoffOp L lam Ω m).IsHolderElliptic lam M α univ := by
  obtain ⟨ha, hb, hc⟩ := hL.locallyHolderOn
  obtain ⟨N₁, h₁⟩ := exists_holderWith_cutoff_smul hΩ hbd hα hα'
    (ha.sub (.const (lam • EllipticFunctional.laplace E))) hm
  obtain ⟨N₂, h₂⟩ := exists_holderWith_cutoff_smul hΩ hbd hα hα' hb hm
  obtain ⟨N₃, h₃⟩ := exists_holderWith_cutoff_smul hΩ hbd hα hα' hc hm
  have h := isUniformlyElliptic_cutoffOp hU hl m
  set M := Lam + 2 * ‖lam • EllipticFunctional.laplace E‖₊
  have hM : (M : ℝ) ≤ (M + (N₁ + N₂ + N₃) : ℝ≥0) := by
    push_cast
    linarith [N₁.coe_nonneg, N₂.coe_nonneg, N₃.coe_nonneg]
  refine ⟨M + (N₁ + N₂ + N₃), h.elliptic, fun x hx => (h.norm_a_le x hx).trans hM,
    fun x hx => (h.norm_b_le x hx).trans hM, fun x hx => (h.abs_c_le x hx).trans hM,
    HolderOnWith.mono_const (C₁ := N₁) (holderOnWith_iff_norm_sub_le.2 fun x _ y _ => ?_) ?_,
    (h₂.holderOnWith _).mono_const ?_, (h₃.holderOnWith _).mono_const ?_⟩
  · simp only [cutoffOp, add_sub_add_left_eq_sub]
    exact holderOnWith_iff_norm_sub_le.1 (h₁.holderOnWith univ) x trivial y trivial
  · exact le_add_left (le_add_right (le_add_right le_rfl))
  · exact le_add_left (le_add_right (le_add_left le_rfl))
  · exact le_add_left (le_add_left le_rfl)

/-- The Dirichlet problem with smooth boundary values, for coefficients that are given in `Ω`. -/
private theorem exists_dirichlet_smooth_of_locally (hΩ : IsOpen Ω) (hbd : Bornology.IsBounded Ω)
    (hext : ExteriorBall Ω) (hU : L.IsUniformlyElliptic lam Lam Ω)
    (hL : L.IsLocallyHolderElliptic α Ω) (hl : 0 < lam) (hα : 0 < α) (hα' : α < 1)
    (hc : ∀ x ∈ Ω, L.c x ≤ 0) {f : E → ℝ} (hf : LocallyHolderOn α f Ω) {F : ℝ}
    (hF : ∀ x ∈ Ω, |f x| ≤ F) {φ : E → ℝ} (hφ : ContDiff ℝ 3 φ) (hφc : HasCompactSupport φ) :
    ∃ u, L.IsDirichletSolution α Ω f φ u := by
  rcases Ω.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, by simp, by simp, fun x hx => hx.elim, fun x hx => hx.elim, by simp⟩
  have hF0 : 0 ≤ F := (abs_nonneg _).trans (hF _ hne.some_mem)
  have hcne : Ωᶜ.Nonempty := by
    rw [nonempty_compl]
    rintro rfl
    exact NormedSpace.unbounded_univ ℝ E hbd
  have hm0 : ∀ m : ℕ, (0 : ℝ) < m + 1 := fun m => by positivity
  have htop : Tendsto (fun m : ℕ => (m + 1 : ℝ)) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  -- the operators with coefficients on the whole space, and the solutions for them
  set A : ℕ → SecondOrderOp E := fun m => cutoffOp L lam Ω (m + 1) with hA
  obtain ⟨M, hAU⟩ : ∃ M : ℝ≥0, ∀ m, (A m).IsUniformlyElliptic lam M univ :=
    ⟨_, fun m => isUniformlyElliptic_cutoffOp hU hl _⟩
  have hAc : ∀ m x, (A m).c x ≤ 0 := fun m x => by
    change cutoff Ω (m + 1) x • L.c x ≤ 0
    by_cases hx : x ∈ Ω
    · exact mul_nonpos_of_nonneg_of_nonpos (cutoff_nonneg _ x) (hc x hx)
    · rw [cutoff_eq_zero_of_notMem _ hx, zero_smul]
  have hAeq : ∀ (m : ℕ) (x : E), 2 ≤ (m + 1 : ℝ) * infDist x Ωᶜ → ∀ u : E → ℝ,
      (A m).app u x = L.app u x := fun m x hx u => by
    obtain ⟨h1, h2, h3⟩ := cutoffOp_eq (L := L) (lam := lam) hx
    simp only [app_def, hA, h1, h2, h3]
  choose N hN using fun m : ℕ =>
    exists_isHolderElliptic_cutoffOp hΩ hbd hα hα'.le hU hl hL (hm0 m)
  choose v hv using fun m : ℕ =>
    exists_dirichlet_smooth hΩ hbd hext (hN m) hl hα hα' (hAc m) hf hF hφ hφc
  -- a common bound for the operators at the functions `v m - φ`, which are `0` on the frontier
  have hφ2 : ContDiff ℝ 2 φ := hφ.of_le (by norm_num)
  have hφ1 : ContDiff ℝ 1 (fderiv ℝ φ) := hφ2.fderiv_right (by norm_num)
  obtain ⟨B₀, hB₀⟩ := hφ.continuous.bounded_above_of_compact_support hφc
  obtain ⟨B₁, hB₁⟩ := hφ1.continuous.bounded_above_of_compact_support (hφc.fderiv ℝ)
  obtain ⟨B₂, hB₂⟩ := (hφ1.continuous_fderiv one_ne_zero).bounded_above_of_compact_support
    ((hφc.fderiv ℝ).fderiv ℝ)
  have hB0 : 0 ≤ M * B₂ + B₁ * M + M * B₀ := by
    have h0 := (norm_nonneg _).trans (hB₀ 0)
    have h1 := (norm_nonneg _).trans (hB₁ 0)
    have h2 := (norm_nonneg _).trans (hB₂ 0)
    positivity
  have hAφ : ∀ m x, |(A m).app φ x| ≤ M * B₂ + B₁ * M + M * B₀ := fun m x => by
    rw [app_def]
    refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
    · exact (((A m).a x).le_opNorm _).trans
        (mul_le_mul ((hAU m).norm_a_le x trivial) (hB₂ x) (norm_nonneg _) M.2)
    · exact ((fderiv ℝ φ x).le_opNorm _).trans (mul_le_mul (hB₁ x) ((hAU m).norm_b_le x trivial)
        (norm_nonneg _) ((norm_nonneg _).trans (hB₁ x)))
    · rw [abs_mul]
      exact mul_le_mul ((hAU m).abs_c_le x trivial) (hB₀ x) (abs_nonneg _) M.2
  have hAv : ∀ m, ∀ x ∈ Ω, |(A m).app (fun x => v m x - φ x) x| ≤
      F + (M * B₂ + B₁ * M + M * B₀) := fun m x hx => by
    rw [app_sub _ ((hv m).contDiffOn.contDiffAt (hΩ.mem_nhds hx)) hφ2.contDiffAt,
      (hv m).app_eq x hx]
    exact (abs_sub _ _).trans (add_le_add (hF x hx) (hAφ m x))
  -- the sequence is a uniform Cauchy sequence on `closure Ω`
  have hcau : UniformCauchySeqOn v atTop (closure Ω) := by
    refine Metric.uniformCauchySeqOn_iff.2 fun ε hε => ?_
    have hη : 0 < ε / 3 := by positivity
    obtain ⟨κ, hκ, H⟩ := exists_abs_le_add_of_infDist_lt hΩ hbd hext hl M.coe_nonneg
      (add_nonneg hF0 hB0) hη
    have hnear : ∀ m n, ∀ x ∈ closure Ω, infDist x Ωᶜ < κ → |v m x - v n x| ≤ 2 * (ε / 3) := by
      intro m n x hx hxκ
      have h1 : ∀ m, |v m x - φ x| ≤ 0 + ε / 3 := fun m =>
        H (A m) (fun x => v m x - φ x) 0 (fun x _ => (hAU m).elliptic x trivial)
          (fun x _ => (hAU m).trace_le trivial) (fun x _ => (hAU m).norm_b_le x trivial)
          (fun x _ => hAc m x) ((hv m).contDiffOn.sub hφ2.contDiffOn)
          ((hv m).continuousOn.sub hφ.continuous.continuousOn) le_rfl
          (fun z hz => by rw [(hv m).eqOn_frontier hz, sub_self, abs_zero]) (hAv m) x hx hxκ
      rw [show v m x - v n x = (v m x - φ x) - (v n x - φ x) by ring]
      linarith [abs_sub (v m x - φ x) (v n x - φ x), h1 m, h1 n]
    -- comparison in the set of the points with distance `> κ / 2` from the complement
    set Ω' : Set E := {x | κ / 2 < infDist x Ωᶜ} with hΩ'
    have hΩ'o : IsOpen Ω' := isOpen_lt continuous_const (continuous_infDist_pt _)
    have hΩ'Ω : Ω' ⊆ Ω := fun x hx => by
      by_contra hxΩ
      have h1 : κ / 2 < infDist x Ωᶜ := hx
      rw [infDist_zero_of_mem (show x ∈ Ωᶜ from hxΩ)] at h1
      linarith
    obtain ⟨ℓ, d, hℓ, hd⟩ := exists_slab hbd
    obtain ⟨N, hN⟩ := eventually_atTop.1 (htop.eventually_ge_atTop (4 / κ))
    have hv' : ∀ m ≥ N, ∀ z ∈ Ω', L.app (v m) z = f z := fun m hm z hz => by
      have h1 : κ / 2 < infDist z Ωᶜ := hz
      have h2 : 4 / κ * (κ / 2) ≤ (m + 1) * infDist z Ωᶜ :=
        mul_le_mul (hN m hm) h1.le (by positivity) (hm0 m).le
      rw [show 4 / κ * (κ / 2) = 2 by field_simp; norm_num] at h2
      rw [← hAeq m z h2, (hv m).app_eq z (hΩ'Ω hz)]
    refine ⟨N, fun m hm n hn x hx => ?_⟩
    rw [Real.dist_eq]
    by_cases hxΩ' : x ∈ Ω'
    · have h1 := L.abs_le_add_mul (u := fun x => v m x - v n x) (m := 2 * (ε / 3)) (F := 0) hΩ'o
        (hbd.subset hΩ'Ω) hl (fun x hx => hU.elliptic x (hΩ'Ω hx))
        (fun x hx => hU.norm_b_le x (hΩ'Ω hx)) (fun x hx => hc x (hΩ'Ω hx)) hℓ
        (fun x hx => hd x (hΩ'Ω hx)) (((hv m).contDiffOn.sub (hv n).contDiffOn).mono hΩ'Ω)
        (((hv m).continuousOn.sub (hv n).continuousOn).mono (closure_mono hΩ'Ω)) (by positivity)
        le_rfl (fun z hz => ?_) (fun z hz => ?_) x hxΩ'
      · linarith
      · refine hnear m n z (closure_mono hΩ'Ω (frontier_subset_closure hz)) ?_
        rw [← frontier_lt_subset_eq continuous_const (continuous_infDist_pt _) hz]
        linarith
      · rw [app_sub _ ((hv m).contDiffOn.contDiffAt (hΩ.mem_nhds (hΩ'Ω hz)))
          ((hv n).contDiffOn.contDiffAt (hΩ.mem_nhds (hΩ'Ω hz))), hv' m hm z hz, hv' n hn z hz,
          sub_self, abs_zero]
    · have h1 : infDist x Ωᶜ ≤ κ / 2 := not_lt.1 hxΩ'
      exact (hnear m n x hx (by linarith)).trans_lt (by linarith)
  -- the limit; near each point the operators agree with `L` from some index on
  obtain ⟨u, hu⟩ := exists_tendstoUniformlyOn hcau
  have hev : ∀ x ∈ Ω, ∀ᶠ m : ℕ in atTop, 2 ≤ (m + 1 : ℝ) * infDist x Ωᶜ := fun x hx => by
    obtain ⟨δ, hδ, h1⟩ := exists_ball_eventually_two_le hΩ hcne hx
    exact h1.mono fun m hm => hm x (mem_ball_self hδ)
  have hAL : ∀ x ∈ Ω, ∃ δ > 0, ∃ lam' > 0, ∃ Lam' : ℝ≥0,
      ∀ᶠ m in atTop, (A m).IsHolderElliptic lam' Lam' α (ball x δ) := fun x hx => by
    obtain ⟨δ₁, hδ₁, lam₁, hl₁, Lam₁, h₁⟩ := hL x hx
    obtain ⟨δ₂, hδ₂, h₂⟩ := exists_ball_eventually_two_le hΩ hcne hx
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, lam₁, hl₁, Lam₁, h₂.mono fun m hm => ?_⟩
    have h₃ : ∀ y ∈ ball x (min δ₁ δ₂), 2 ≤ (m + 1 : ℝ) * infDist y Ωᶜ := fun y hy =>
      hm y (ball_subset_ball (min_le_right _ _) hy)
    exact (h₁.mono (ball_subset_ball (min_le_left _ _))).congr
      (fun y hy => (cutoffOp_eq (h₃ y hy)).1) (fun y hy => (cutoffOp_eq (h₃ y hy)).2.1)
      fun y hy => (cutoffOp_eq (h₃ y hy)).2.2
  obtain ⟨h1, h2, h3⟩ := contDiffOn_of_tendsto_operators (L := A) (L₀ := L) (v := v)
    (g := fun _ => f) (u := u) (f := f) hΩ hα hα' hAL
    (fun x hx => tendsto_const_nhds.congr' ((hev x hx).mono fun m hm => (cutoffOp_eq hm).1.symm))
    (fun x hx => tendsto_const_nhds.congr' ((hev x hx).mono fun m hm => (cutoffOp_eq hm).2.1.symm))
    (fun x hx => tendsto_const_nhds.congr' ((hev x hx).mono fun m hm => (cutoffOp_eq hm).2.2.symm))
    (.of_forall fun m => (hv m).contDiffOn) (.of_forall fun m => (hv m).locallyHolderOn)
    (.of_forall fun m => (hv m).app_eq)
    (fun x hx => by
      obtain ⟨δ, hδ, -, -, M, hM, hMb⟩ := hf.exists_ball hΩ hx
      exact ⟨δ, hδ, M, .of_forall fun _ => ⟨hM, hMb⟩⟩)
    (fun x _ => tendsto_const_nhds) (hu.mono subset_closure).tendstoLocallyUniformlyOn
  exact ⟨u, hu.continuousOn (Eventually.of_forall fun m => (hv m).continuousOn).frequently, h1, h2,
    h3, fun x hx => tendsto_nhds_unique (hu.tendsto_at (frontier_subset_closure hx))
      (tendsto_const_nhds.congr fun m => ((hv m).eqOn_frontier hx).symm)⟩

/-! ### Existence and uniqueness -/

/-- **The Dirichlet problem.** Let `Ω` be a bounded open set with the exterior ball condition. In
`Ω` let `L` be uniformly elliptic with bounded, locally Hölder continuous coefficients and `c ≤ 0`,
and let `f` be bounded and locally Hölder continuous. The coefficients and `f` need not have limits
at the frontier. Let `φ` be a continuous function on the frontier. Then there is a solution `u` of
`L u = f` in `Ω`, `u = φ` on the frontier, which is continuous on `closure Ω`, of class `C²` in `Ω`,
with locally Hölder continuous second derivative.

The bounds of `b` and `c` cannot be omitted. In `(0, 1)` the equation `u'' - u / x ^ 2 = 0` has no
bounded solution with `u 0 = 1`, and the only bounded solutions of `u'' + (2 / x) u' = 0` are the
constants. -/
theorem exists_isDirichletSolution (hΩ : IsOpen Ω) (hbd : Bornology.IsBounded Ω)
    (hext : ExteriorBall Ω) (hU : L.IsUniformlyElliptic lam Lam Ω)
    (hL : L.IsLocallyHolderElliptic α Ω) (hl : 0 < lam) (hα : 0 < α) (hα' : α < 1)
    (hc : ∀ x ∈ Ω, L.c x ≤ 0) {f : E → ℝ} (hf : LocallyHolderOn α f Ω) {F : ℝ}
    (hF : ∀ x ∈ Ω, |f x| ≤ F) {φ : E → ℝ} (hφ : ContinuousOn φ (frontier Ω)) :
    ∃ u, L.IsDirichletSolution α Ω f φ u :=
  exists_isDirichletSolution_of_smooth hΩ hbd hU hL hl hα hα' hc hf
    (fun _ hψ hψc => exists_dirichlet_smooth_of_locally hΩ hbd hext hU hL hl hα hα' hc hf hF hψ
      hψc) hφ

/-- The Dirichlet problem for coefficients that are Hölder continuous in `Ω`, with one constant. It
is a special case of `SecondOrderOp.exists_isDirichletSolution`. -/
theorem IsHolderElliptic.exists_isDirichletSolution (h : L.IsHolderElliptic lam Lam α Ω)
    (hΩ : IsOpen Ω) (hbd : Bornology.IsBounded Ω) (hext : ExteriorBall Ω) (hl : 0 < lam)
    (hα : 0 < α) (hα' : α < 1) (hc : ∀ x ∈ Ω, L.c x ≤ 0) {f : E → ℝ} (hf : LocallyHolderOn α f Ω)
    {F : ℝ} (hF : ∀ x ∈ Ω, |f x| ≤ F) {φ : E → ℝ} (hφ : ContinuousOn φ (frontier Ω)) :
    ∃ u, L.IsDirichletSolution α Ω f φ u :=
  SecondOrderOp.exists_isDirichletSolution hΩ hbd hext h.isUniformlyElliptic
    (h.isLocallyHolderElliptic hl hΩ) hl hα hα' hc hf hF hφ

/-- The solution of the Dirichlet problem is unique. The hypotheses of
`SecondOrderOp.exists_isDirichletSolution` imply the one on `L`, by
`SecondOrderOp.IsLocallyHolderElliptic.isLocallyElliptic`. -/
theorem IsDirichletSolution.eqOn (hΩ : IsOpen Ω) (hbd : Bornology.IsBounded Ω)
    (hL : L.IsLocallyElliptic Ω) (hc : ∀ x ∈ Ω, L.c x ≤ 0) {f φ u v : E → ℝ}
    (hu : L.IsDirichletSolution α Ω f φ u) (hv : L.IsDirichletSolution α Ω f φ v) :
    EqOn u v (closure Ω) :=
  hL.eqOn_of_app_eq hΩ hbd hc hu.contDiffOn hu.continuousOn hv.contDiffOn hv.continuousOn
    (fun _ hx => (hu.eqOn_frontier hx).trans (hv.eqOn_frontier hx).symm)
    fun x hx => (hu.app_eq x hx).trans (hv.app_eq x hx).symm

end SecondOrderOp

/-! ### Examples -/

section Examples

open SecondOrderOp

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Nontrivial E]

omit [FiniteDimensional ℝ E] [Nontrivial E] in
private theorem contDiff_norm_sub_sq (p : E) : ContDiff ℝ 2 fun x : E => ‖x - p‖ ^ 2 :=
  (contDiff_id.sub contDiff_const).norm_sq ℝ

private theorem norm_eq_one_of_mem_frontier {G : Type*} [NormedAddCommGroup G] {x : G}
    (hx : x ∈ frontier (ball (0 : G) 1)) : ‖x‖ = 1 := by
  simpa using frontier_ball_subset_sphere hx

/-- The solution of `Δ u = 1` in the unit ball with the boundary values `0` is `(‖x‖² - 1) / (2 n)`;
its value at the centre is `-1 / (2 n)`. -/
example : ∃ u : E → ℝ, (laplacian E).IsDirichletSolution (1 / 2) (ball 0 1) (fun _ => 1)
    (fun _ => 0) u ∧ (∀ x ∈ closedBall (0 : E) 1, u x = (‖x‖ ^ 2 - 1) / (2 * Module.finrank ℝ E)) ∧
      u 0 = -1 / (2 * Module.finrank ℝ E) := by
  have hn : (0 : ℝ) < Module.finrank ℝ E := by exact_mod_cast Module.finrank_pos
  have h := isHolderElliptic_laplacian (E := E) univ (1 / 2)
  obtain ⟨u, hu⟩ := (h.mono (subset_univ (ball 0 1))).exists_isDirichletSolution isOpen_ball
    isBounded_ball (exteriorBall_ball 0 1) one_pos (by norm_num) (NNReal.half_lt_self one_ne_zero)
    (fun _ _ => by simp [laplacian]) (f := fun _ => 1) (LocallyHolderOn.const 1) (F := 1)
    (fun _ _ => by simp) (φ := fun _ => 0) continuousOn_const
  -- the explicit solution
  set w : E → ℝ := fun x => (2 * Module.finrank ℝ E : ℝ)⁻¹ * ‖x - 0‖ ^ 2 +
    -(2 * Module.finrank ℝ E : ℝ)⁻¹ with hw
  have hwC : ContDiff ℝ 2 w := (contDiff_const.mul (contDiff_norm_sub_sq 0)).add contDiff_const
  have h1 := (laplacian E).eqOn_of_app_eq isOpen_ball isBounded_ball one_pos
    (fun x _ => h.elliptic x trivial) (fun x _ => h.norm_b_le x trivial)
    (fun _ _ => by simp [laplacian]) hu.contDiffOn hu.continuousOn hwC.contDiffOn
    hwC.continuous.continuousOn
    (fun x hx => by
      rw [hu.eqOn_frontier hx]
      simp [hw, norm_eq_one_of_mem_frontier hx])
    (fun x hx => by
      rw [hu.app_eq x hx, hw, app_add _ (contDiff_const.mul (contDiff_norm_sub_sq 0)).contDiffAt
        contDiffAt_const, app_const_mul _ (contDiff_norm_sub_sq 0).contDiffAt,
        laplacian_app_norm_sub_sq, app_const]
      simp only [laplacian, zero_mul, add_zero]
      rw [inv_mul_cancel₀ (by positivity)])
  rw [closure_ball _ one_ne_zero] at h1
  have h2 : ∀ x ∈ closedBall (0 : E) 1, u x = (‖x‖ ^ 2 - 1) / (2 * Module.finrank ℝ E) :=
    fun x hx => by
      rw [h1 hx]
      simp only [hw, sub_zero]
      ring
  refine ⟨u, hu, h2, ?_⟩
  rw [h2 0 (by simp)]
  simp

omit [Nontrivial E] in
private theorem laplacian_app_sq (ℓ : E →L[ℝ] ℝ) (x : E) :
    (laplacian E).app (fun y => ℓ y ^ 2) x = 2 * ‖ℓ‖ ^ 2 := by
  have h := (laplacian E).app_comp (x := x) (g := fun s => s ^ 2) (g' := fun s => 2 * s) (g'' := 2)
    (φ := ℓ) (φ' := fun _ => ℓ) (φ'' := 0) (Eventually.of_forall fun y => ℓ.hasFDerivAt)
    (hasFDerivAt_const ℓ x) (Eventually.of_forall fun y => by simpa using hasDerivAt_pow 2 (ℓ y))
    (by simpa using (hasDerivAt_id (ℓ x)).const_mul (2 : ℝ))
  rw [h]
  simp [laplacian, EllipticFunctional.laplace_smulRight]

/-- Boundary values which are not differentiable: let `u` be the harmonic function in the unit ball
with the boundary values `|ℓ x|`, `‖ℓ‖ = 1`. Then `1 / n ≤ u 0 ≤ (1 + 1 / n) / 2`; both bounds are
`1` for `n = 1`. -/
example (ℓ : E →L[ℝ] ℝ) (hℓ : ‖ℓ‖ = 1) : ∃ u : E → ℝ,
    (laplacian E).IsDirichletSolution (1 / 2) (ball 0 1) (fun _ => 0) (fun x => |ℓ x|) u ∧
      1 / Module.finrank ℝ E ≤ u 0 ∧ u 0 ≤ (1 + 1 / Module.finrank ℝ E) / 2 := by
  have hn : (0 : ℝ) < Module.finrank ℝ E := by exact_mod_cast Module.finrank_pos
  have h := isHolderElliptic_laplacian (E := E) univ (1 / 2)
  obtain ⟨u, hu⟩ := (h.mono (subset_univ (ball 0 1))).exists_isDirichletSolution isOpen_ball
    isBounded_ball (exteriorBall_ball 0 1) one_pos (by norm_num) (NNReal.half_lt_self one_ne_zero)
    (fun _ _ => by simp [laplacian]) (f := fun _ => 0) (LocallyHolderOn.const 0) (F := 0)
    (fun _ _ => by simp) (φ := fun x => |ℓ x|) (by fun_prop)
  -- the harmonic function `(ℓ x)² - (‖x‖² - 1) / n`
  set q : E → ℝ := fun x => ℓ x ^ 2 + (-(Module.finrank ℝ E : ℝ)⁻¹) * ‖x - 0‖ ^ 2 with hq
  have hℓC : ContDiff ℝ 2 fun x => ℓ x ^ 2 := ℓ.contDiff.pow 2
  have hqC : ContDiff ℝ 2 q := hℓC.add (contDiff_const.mul (contDiff_norm_sub_sq 0))
  have hq0 : ∀ x, (laplacian E).app q x = 0 := fun x => by
    rw [hq, app_add _ hℓC.contDiffAt (contDiff_const.mul (contDiff_norm_sub_sq 0)).contDiffAt,
      app_const_mul _ (contDiff_norm_sub_sq 0).contDiffAt, laplacian_app_norm_sub_sq,
      laplacian_app_sq, hℓ]
    field_simp
    ring
  have hqa : ∀ a b x, (laplacian E).app (fun x => a * q x + b) x = 0 := fun a b x => by
    rw [app_add _ (contDiff_const.mul hqC).contDiffAt contDiffAt_const,
      app_const_mul _ hqC.contDiffAt, hq0, app_const]
    simp [laplacian]
  have hqaC : ∀ a b, ContDiff ℝ 2 fun x => a * q x + b := fun a b =>
    (contDiff_const.mul hqC).add contDiff_const
  have hq1 : ∀ x ∈ frontier (ball (0 : E) 1), q x = ℓ x ^ 2 - (Module.finrank ℝ E : ℝ)⁻¹ :=
    fun x hx => by
      simp only [hq, sub_zero, norm_eq_one_of_mem_frontier hx]
      ring
  have hℓ1 : ∀ x ∈ frontier (ball (0 : E) 1), |ℓ x| ≤ 1 := fun x hx => by
    simpa [hℓ, norm_eq_one_of_mem_frontier hx] using ℓ.le_opNorm x
  have hle := fun (a b : E → ℝ) => (laplacian E).le_of_app_le (Ω := ball (0 : E) 1) (u := a)
    (v := b) isOpen_ball isBounded_ball one_pos (fun x _ => h.elliptic x trivial)
    (fun x _ => h.norm_b_le x trivial) (fun _ _ => by simp [laplacian])
  have h0 : (0 : E) ∈ closure (ball 0 1) := subset_closure (mem_ball_self one_pos)
  have hq00 : q 0 = 0 := by simp [hq]
  refine ⟨u, hu, ?_, ?_⟩
  · have h1 := hle (fun x => 1 * q x + (Module.finrank ℝ E : ℝ)⁻¹) u (hqaC _ _).contDiffOn
      (hqaC _ _).continuous.continuousOn hu.contDiffOn hu.continuousOn (fun x hx => ?_)
      (fun x hx => by rw [hqa, hu.app_eq x hx]) 0 h0
    · rw [hq00] at h1
      simpa using h1
    · rw [hq1 x hx, hu.eqOn_frontier hx, ← sq_abs]
      nlinarith [hℓ1 x hx, abs_nonneg (ℓ x)]
  · have h1 := hle u (fun x => 1 / 2 * q x + (1 + (Module.finrank ℝ E : ℝ)⁻¹) / 2) hu.contDiffOn
      hu.continuousOn (hqaC _ _).contDiffOn (hqaC _ _).continuous.continuousOn (fun x hx => ?_)
      (fun x hx => by rw [hqa, hu.app_eq x hx]) 0 h0
    · rw [hq00] at h1
      simpa using h1
    · rw [hq1 x hx, hu.eqOn_frontier hx, ← sq_abs]
      nlinarith [sq_nonneg (|ℓ x| - 1)]

/-- The exterior ball condition cannot be omitted: in the punctured ball in dimension `n ≥ 2` there
is no harmonic function with the boundary value `1` at the centre and `0` on the sphere. -/
example (hn : 2 ≤ Module.finrank ℝ E) : ¬ ∃ u : E → ℝ, ∃ φ : E → ℝ, φ 0 = 1 ∧
    (∀ x, ‖x‖ = 1 → φ x = 0) ∧
      (laplacian E).IsDirichletSolution (1 / 2) (ball 0 1 \ {0}) (fun _ => 0) φ u := by
  rintro ⟨u, φ, hφ0, hφ1, hu⟩
  have hn' : (2 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast hn
  have h := isHolderElliptic_laplacian (E := E) univ (1 / 2)
  set Ω : Set E := ball 0 1 \ {0} with hΩdef
  have hΩ : IsOpen Ω := isOpen_ball.sdiff isClosed_singleton
  have h0 : (0 : E) ∈ closure Ω := (dense_compl_singleton (0 : E)).open_subset_closure_inter
    isOpen_ball (mem_ball_self one_pos)
  have h0f : (0 : E) ∈ frontier Ω := by rw [hΩ.frontier_eq]; exact ⟨h0, fun h => h.2 rfl⟩
  obtain ⟨M, hM⟩ := (isBounded_ball.subset (sdiff_subset : Ω ⊆ ball 0 1)).isCompact_closure
    |>.exists_bound_of_continuousOn hu.continuousOn
  -- the superharmonic function `-log ‖x‖²`
  set Φ : E → ℝ := fun x => -Real.log (‖x - 0‖ ^ 2) with hΦ
  have hΦC : ∀ x ≠ 0, ContDiffAt ℝ 2 Φ x := fun x hx =>
    ((contDiff_norm_sub_sq 0).contDiffAt.log (by simpa using hx)).neg
  have hΦL : ∀ x ≠ 0, (laplacian E).app Φ x ≤ 0 := fun x hx => by
    have hx0 : 0 < ‖x - 0‖ ^ 2 := by simpa using pow_pos (norm_pos_iff.2 hx) 2
    have h1 := (laplacian E).app_comp (x := x) (g := fun s => -Real.log s) (g' := fun s => -s⁻¹)
      (g'' := ((‖x - 0‖ ^ 2) ^ 2)⁻¹) (φ := fun y => ‖y - 0‖ ^ 2)
      (φ' := fun y => (2 : ℝ) • innerBilin E (y - 0)) (φ'' := (2 : ℝ) • innerBilin E)
      (Eventually.of_forall fun y => hasFDerivAt_norm_sub_sq 0 y) (hasFDerivAt_innerBilin_sub 0 x)
      (((contDiff_norm_sub_sq (0 : E)).continuous.continuousAt.eventually_ne hx0.ne').mono
        fun y hy => (Real.hasDerivAt_log hy).neg)
      (by simpa using (hasDerivAt_inv hx0.ne').fun_neg)
    have h2 : ‖innerBilin E (x - 0)‖ = ‖x - 0‖ := innerSL_apply_norm ℝ (x - 0)
    rw [hΦ, h1]
    simp only [laplacian, EllipticFunctional.laplace_smulRight, norm_smul, h2, map_smul,
      EllipticFunctional.laplace_innerBilin, map_zero, add_zero, zero_mul, smul_eq_mul,
      Real.norm_ofNat]
    rw [show ((‖x - 0‖ ^ 2) ^ 2)⁻¹ * (2 * ‖x - 0‖) ^ 2 + -(‖x - 0‖ ^ 2)⁻¹ *
      (2 * Module.finrank ℝ E) = (‖x - 0‖ ^ 2)⁻¹ * (4 - 2 * Module.finrank ℝ E) by
        field_simp; ring]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 hx0.le) (by linarith)
  -- `u ≤ ε Φ` for every `ε > 0`
  have key : ∀ x ∈ Ω, ∀ ε > 0, u x ≤ ε * Φ x := by
    intro x hx ε hε
    have hx0 : 0 < ‖x‖ := norm_pos_iff.2 hx.2
    set r : ℝ := min (‖x‖ / 2) (Real.exp (-M / (2 * ε))) with hr
    have hr0 : 0 < r := lt_min (half_pos hx0) (Real.exp_pos _)
    have hrx : r < ‖x‖ := (min_le_left _ _).trans_lt (half_lt_self hx0)
    set D : Set E := ball 0 1 ∩ (closedBall 0 r)ᶜ with hD
    have hDr : ∀ y ∈ closure D, r ≤ ‖y‖ := fun y hy => by
      refine closure_minimal (t := {y | r ≤ ‖y‖}) (fun z hz => ?_)
        (isClosed_le continuous_const continuous_norm) hy
      simpa using (not_le.1 fun h => hz.2 (mem_closedBall_zero_iff.2 h)).le
    have hDne : ∀ y ∈ closure D, y ≠ 0 := fun y hy => norm_pos_iff.1 (hr0.trans_le (hDr y hy))
    have hDΩ : D ⊆ Ω := fun y hy => ⟨hy.1, hDne y (subset_closure hy)⟩
    have hεΦ : ∀ y ≠ 0, ContDiffAt ℝ 2 (fun y => ε * Φ y) y := fun y hy =>
      contDiffAt_const.mul (hΦC y hy)
    refine (laplacian E).le_of_app_le (Ω := D) (v := fun y => ε * Φ y)
      (isOpen_ball.inter isClosed_closedBall.isOpen_compl) (isBounded_ball.subset inter_subset_left)
      one_pos (fun x _ => h.elliptic x trivial) (fun x _ => h.norm_b_le x trivial)
      (fun _ _ => by simp [laplacian]) (hu.contDiffOn.mono hDΩ)
      (hu.continuousOn.mono (closure_mono hDΩ))
      (fun y hy => (hεΦ y (hDne y (subset_closure hy))).contDiffWithinAt)
      (fun y hy => (hεΦ y (hDne y hy)).continuousAt.continuousWithinAt) (fun y hy => ?_)
      (fun y hy => ?_) x (subset_closure ⟨hx.1, by simpa using hrx⟩)
    · have hyD := frontier_subset_closure hy
      have hyΩ := closure_mono hDΩ hyD
      rcases frontier_inter_subset _ _ hy with h1 | h1
      · have h2 := norm_eq_one_of_mem_frontier h1.1
        have h3 : y ∈ frontier Ω := by
          rw [hΩ.frontier_eq]
          exact ⟨hyΩ, fun h4 => by have := mem_ball_zero_iff.1 h4.1; linarith⟩
        rw [hu.eqOn_frontier h3, hφ1 y h2]
        simp [hΦ, h2]
      · have h2 : ‖y‖ = r := by
          rw [frontier_compl] at h1
          simpa using frontier_closedBall_subset_sphere h1.2
        have h3 : Real.log r ≤ -M / (2 * ε) := by
          rw [← Real.log_exp (-M / (2 * ε))]
          exact Real.log_le_log hr0 (min_le_right _ _)
        rw [le_div_iff₀ (by positivity)] at h3
        have h4 : ε * Φ y = -(Real.log r * (2 * ε)) := by
          simp only [hΦ, sub_zero, h2, Real.log_pow]
          push_cast
          ring
        rw [h4]
        linarith [(le_abs_self _).trans (hM y hyΩ)]
    · have hy0 := hDne y (subset_closure hy)
      rw [app_const_mul _ (hΦC y hy0), hu.app_eq y (hDΩ hy)]
      exact mul_nonpos_of_nonneg_of_nonpos hε.le (hΦL y hy0)
  have hneg : ∀ x ∈ Ω, u x ≤ 0 := fun x hx => by
    have h1 : Tendsto (fun ε : ℝ => ε * Φ x) (𝓝[>] 0) (𝓝 (0 * Φ x)) :=
      (tendsto_id.mul_const _).mono_left nhdsWithin_le_nhds
    rw [zero_mul] at h1
    exact ge_of_tendsto h1 (eventually_mem_nhdsWithin.mono fun ε hε => key x hx ε hε)
  have h2 : u 0 ≤ 0 := ContinuousWithinAt.closure_le h0 ((hu.continuousOn 0 h0).mono subset_closure)
    continuousWithinAt_const hneg
  rw [hu.eqOn_frontier h0f, hφ0] at h2
  linarith

/-- The coefficients need not have limits at the frontier. Here `b x = sin (1 / x)` in the interval
`(0, 1)`. -/
example : ∃ u : ℝ → ℝ,
    (⟨fun _ => EllipticFunctional.laplace ℝ, fun x => Real.sin x⁻¹, fun _ => 0⟩ :
      SecondOrderOp ℝ).IsDirichletSolution (1 / 2) (Ioo 0 1) (fun _ => 1) (fun _ => 0) u := by
  have hb : ContDiffOn ℝ 1 (fun x : ℝ => Real.sin x⁻¹) (Ioo 0 1) :=
    Real.contDiff_sin.comp_contDiffOn (contDiffOn_id.inv fun x hx => hx.1.ne')
  have h2 : (1 / 2 : ℝ≥0) < 1 := NNReal.half_lt_self one_ne_zero
  have hU : (⟨fun _ => EllipticFunctional.laplace ℝ, fun x => Real.sin x⁻¹, fun _ => 0⟩ :
      SecondOrderOp ℝ).IsUniformlyElliptic 1 (‖EllipticFunctional.laplace ℝ‖₊ + 1) (Ioo 0 1) :=
    ⟨fun _ _ => EllipticFunctional.ellipticFunctional_laplace, fun _ _ => by simp,
      fun x _ => (Real.abs_sin_le_one _).trans (by simp), fun _ _ => by simp; positivity⟩
  exact exists_isDirichletSolution isOpen_Ioo (isBounded_Ioo 0 1)
    ((convex_Ioo 0 1).exteriorBall isOpen_Ioo) hU
    (hU.isLocallyHolderElliptic one_pos isOpen_Ioo (.const _) (hb.locallyHolderOn isOpen_Ioo h2.le)
      (.const _)) one_pos (by positivity) h2 (fun _ _ => le_rfl) (.const 1) (F := 1)
    (fun _ _ => by simp) continuousOn_const

end Examples
