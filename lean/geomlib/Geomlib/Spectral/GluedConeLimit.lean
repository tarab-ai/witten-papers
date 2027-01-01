/-
Copyright (c) 2027 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Analysis.SeminormBallRetraction
import Geomlib.Manifold.Riemannian.LocalLipschitz
import Geomlib.Manifold.Riemannian.NormSphere
import Geomlib.Metric.DoubleCone
import Geomlib.Spectral.LimitSpaces

/-!
# The glued cone is a limit of closed surfaces of curvature `≥ 0`

`GluedCone m R`, for `m ≥ 2`, is the surface of a double cone in `ℂ × ℝ` modulo `q ↦ -q`. The double
cone is the unit ball of the norm `coneNorm m R`. The unit spheres of smooth norms near this norm,
modulo `q ↦ -q`, are closed surfaces of curvature `≥ 0`, and they converge to `GluedCone m R` in the
sense of Gromov and Hausdorff, with a positive lower bound of the volumes.

The maps between the surfaces are the nearest-point maps of the two convex bodies; they do not
increase the lengths of curves.

## Main statements

* `GluedCone.exists_isApproxIsometry`: for a smooth norm `N` with `coneNorm ≤ N ≤ Λ coneNorm` and
  `Λ` near `1` there is an approximation from `{N = 1} / ±1` to the glued cone.
* `GluedCone.isNoncollapsedLimit`: **the glued cone is a non-collapsed limit of closed surfaces of
  curvature `≥ 0`.**
-/

open Set Metric Filter Module MeasureTheory MetricMeasure
open scoped Topology NNReal ENNReal Manifold ContDiff

noncomputable section

namespace GluedCone

local notation "𝕍" => WithLp 2 (ℂ × ℝ)

scoped instance : Fact (finrank ℝ 𝕍 = 2 + 1) :=
  ⟨by rw [(WithLp.linearEquiv 2 ℝ (ℂ × ℝ)).finrank_eq]; simp⟩

/-! ### Smooth norms near the norm of the double cone -/

/-- The map `(x, t) ↦ (α x, β t)`. -/
private def diag (α β : ℝ) : 𝕍 →L[ℝ] 𝕍 :=
  ((WithLp.prodContinuousLinearEquiv 2 ℝ ℂ ℝ).symm : ℂ × ℝ →L[ℝ] 𝕍).comp
    ((α • WithLp.fstL 2 ℝ ℂ ℝ).prod (β • WithLp.sndL 2 ℝ ℂ ℝ))

private theorem diag_fst (α β : ℝ) (q : 𝕍) : (diag α β q).fst = α • q.fst := rfl

private theorem diag_snd (α β : ℝ) (q : 𝕍) : (diag α β q).snd = β * q.snd := rfl

private theorem injective_diag {α β : ℝ} (hα : α ≠ 0) (hβ : β ≠ 0) :
    Function.Injective (diag α β) := by
  refine (injective_iff_map_eq_zero _).2 fun q hq => ?_
  have h1 : α • q.fst = 0 := congrArg (fun q : 𝕍 => q.fst) hq
  have h2 : β * q.snd = 0 := congrArg (fun q : 𝕍 => q.snd) hq
  refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)
  · exact (smul_eq_zero.1 h1).resolve_left hα
  · exact (mul_eq_zero.1 h2).resolve_left hβ

private theorem norm_fst_le (q : 𝕍) : ‖q.fst‖ ≤ ‖q‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [WithLp.prod_norm_sq_eq_of_L2 q]
  exact le_add_of_nonneg_right (sq_nonneg _)

private theorem abs_snd_le (q : 𝕍) : |q.snd| ≤ ‖q‖ := by
  refine (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).1 ?_
  rw [WithLp.prod_norm_sq_eq_of_L2 q, Real.norm_eq_abs]
  exact le_add_of_nonneg_left (sq_nonneg _)

private theorem norm_le_add (q : 𝕍) : ‖q‖ ≤ ‖q.fst‖ + |q.snd| := by
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
  rw [WithLp.prod_norm_sq_eq_of_L2 q, Real.norm_eq_abs]
  nlinarith [mul_nonneg (norm_nonneg q.fst) (abs_nonneg q.snd)]

private theorem norm_diag_le {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (q : 𝕍) :
    ‖diag α β q‖ ≤ α * ‖q.fst‖ + β * |q.snd| := by
  refine (norm_le_add _).trans_eq ?_
  rw [diag_fst, diag_snd, norm_smul, abs_mul, abs_of_nonneg hβ, Real.norm_of_nonneg hα]

private theorem le_norm_diag {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (q : 𝕍) :
    α * ‖q.fst‖ ≤ ‖diag α β q‖ ∧ β * |q.snd| ≤ ‖diag α β q‖ := by
  constructor
  · refine le_trans (le_of_eq ?_) (norm_fst_le _)
    rw [diag_fst, norm_smul, Real.norm_of_nonneg hα]
  · refine le_trans (le_of_eq ?_) (abs_snd_le _)
    rw [diag_snd, abs_mul, abs_of_nonneg hβ]

variable {m : ℕ} {R : ℝ}

/-- There are smooth norms as near to the norm of the double cone as one likes. -/
theorem exists_smoothNorm (hm : 2 ≤ m) (hR : 0 < R) {Λ : ℝ} (hΛ : 1 < Λ) :
    ∃ N : SmoothNorm 𝕍, ∀ q, coneNorm m R q ≤ N q ∧ N q ≤ Λ * coneNorm m R q := by
  have h1 := slope_pos hm
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  set a : ℝ := m / R with ha
  set b : ℝ := (slope m * R)⁻¹ with hb
  have ha0 : 0 < a := by positivity
  have hb0 : 0 < b := by positivity
  set ε : ℝ := (Λ - 1) / (a / b + b / a) with hε
  have hε0 : 0 < ε := div_pos (by linarith) (by positivity)
  refine ⟨(SmoothNorm.ofInjective (diag a (a * ε)) (injective_diag (by positivity)
    (by positivity))).add (SmoothNorm.ofInjective (diag (b * ε) b) (injective_diag (by positivity)
      (by positivity))), fun q => ?_⟩
  rw [SmoothNorm.add_apply, SmoothNorm.ofInjective_apply, SmoothNorm.ofInjective_apply,
    coneNorm_apply hR]
  constructor
  · exact add_le_add (le_norm_diag ha0.le (by positivity) q).1
      (le_norm_diag (by positivity) hb0.le q).2
  · have h2 := norm_diag_le ha0.le (by positivity : 0 ≤ a * ε) q
    have h3 := norm_diag_le (by positivity : 0 ≤ b * ε) hb0.le q
    have h4 : ε * (a / b + b / a) = Λ - 1 := div_mul_cancel₀ _ (by positivity)
    have h5 : a * ε * |q.snd| + b * ε * ‖q.fst‖ ≤
        ε * (a / b + b / a) * (a * ‖q.fst‖ + b * |q.snd|) := by
      have h6 : ε * (a / b + b / a) * (a * ‖q.fst‖ + b * |q.snd|) =
          (a * ε * |q.snd| + b * ε * ‖q.fst‖) +
            (ε * (a * (a / b)) * ‖q.fst‖ + ε * (b * (b / a)) * |q.snd|) := by
        field_simp
        ring
      rw [h6]
      exact le_add_of_nonneg_right (by positivity)
    rw [h4] at h5
    linarith

/-- The unit ball of the norm of the double cone is bounded. -/
theorem norm_le_of_coneNorm_le [NeZero m] (hR : 0 < R) {q : 𝕍} (hm : 2 ≤ m)
    (hq : coneNorm m R q ≤ 1) : ‖q‖ ≤ 2 * R := by
  have h1 := slope_pos hm
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast NeZero.one_le
  have h2 : slope m ≤ 1 := by
    have h3 := slope_sq m
    have h4 : 0 ≤ 1 / (m : ℝ) ^ 2 := by positivity
    nlinarith
  rw [coneNorm_apply hR] at hq
  have h3 : 0 ≤ m / R * ‖q.fst‖ := by positivity
  have h4 : 0 ≤ (slope m * R)⁻¹ * |q.snd| := by positivity
  have h5 : ‖q.fst‖ ≤ R := by
    have h6 : m / R * ‖q.fst‖ ≤ 1 := by linarith
    rw [div_mul_eq_mul_div, div_le_one hR] at h6
    nlinarith [norm_nonneg q.fst]
  have h6 : |q.snd| ≤ R := by
    have h7 : (slope m * R)⁻¹ * |q.snd| ≤ 1 := by linarith
    rw [inv_mul_le_iff₀ (by positivity), mul_one] at h7
    nlinarith
  linarith [norm_le_add q]

theorem continuous_coneNorm : Continuous (coneNorm m R) := by
  have h : ConvexOn ℝ univ (coneNorm m R) := (coneNorm m R).convexOn
  exact continuousOn_univ.1 (ConvexOn.continuousOn isOpen_univ h)

/-- A map that is Lipschitz with every constant `K L`, `K > 1`, is Lipschitz with the constant
`L`. -/
theorem lipschitzWith_of_forall_one_lt {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {f : X → Y} {L : ℝ≥0} (h : ∀ K : ℝ≥0, 1 < K → LipschitzWith (K * L) f) : LipschitzWith L f := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  have h1 : Tendsto (fun K : ℝ≥0 => ((K * L : ℝ≥0) : ℝ) * dist x y) (𝓝[>] 1)
      (𝓝 (((1 * L : ℝ≥0) : ℝ) * dist x y)) := by
    have h2 : Continuous fun K : ℝ≥0 => ((K * L : ℝ≥0) : ℝ) * dist x y := by fun_prop
    exact (h2.tendsto 1).mono_left nhdsWithin_le_nhds
  rw [one_mul] at h1
  refine ge_of_tendsto h1 ?_
  filter_upwards [self_mem_nhdsWithin] with K hK using (h K hK).dist_le_mul x y

/-! ### The approximation -/

section approximation

variable [NeZero m] [Fact (0 < R)] {N : SmoothNorm 𝕍} {Λ : ℝ}

/-- The map from the disc to the convex surface: roll the disc up to the cone and take the nearest
point of the smaller convex body. It respects the distance of the glued cone. -/
theorem exists_from_disc (hm : 2 ≤ m) (hN : ∀ q, coneNorm m R q ≤ N q) {P : 𝕍 → 𝕍}
    (hP1 : LipschitzWith 1 P) (hP2 : ∀ x, P (-x) = -P x) (hP3 : ∀ x, 1 ≤ N x → N (P x) = 1) :
    ∃ H : ℂ → NormSphere 2 N, (∀ z, (H z).toFun = P (rollUp m R z)) ∧
      ∀ z w, dist (MetricQuotient.mk ℤˣ (H z)) (MetricQuotient.mk ℤˣ (H w)) ≤
        pseudoDist m R z w := by
  have hR : 0 < R := Fact.out
  have hE : ∀ z, N (P (rollUp m R z)) = 1 := fun z =>
    hP3 _ ((one_le_coneNorm_rollUp hm hR z).trans (hN _))
  obtain ⟨p₀⟩ : Nonempty (NormSphere 2 N) := inferInstance
  choose H hH using fun z => NormSphere.exists_toFun_eq p₀ (hE z)
  have hc : Continuous H := (NormSphere.isInducing_toFun (n := 2) (N := N)).continuous_iff.2 (by
    have : (NormSphere.toFun ∘ H) = fun z => P (rollUp m R z) := funext hH
    rw [this]
    exact hP1.continuous.comp lipschitzWith_rollUp.continuous)
  have hL : LipschitzWith 1 H := lipschitzWith_of_forall_one_lt fun K hK => by
    rw [mul_one]
    refine lipschitzWith_of_forall_eventually_edist_le (I := 𝓘(ℝ, ℂ))
      (zero_lt_one.trans hK).ne' fun z => ?_
    filter_upwards [(hc.tendsto z).eventually (NormSphere.eventually_edist_le (H z) hK)] with w hw
    rw [edist_comm]
    refine hw.trans ?_
    gcongr
    rw [hH, hH, edist_comm w]
    exact (hP1 _ _).trans (by simpa using lipschitzWith_rollUp z w)
  have hneg : ∀ z w, rollUp m R z = -rollUp m R w → H z = (-1 : ℤˣ) • H w := fun z w h =>
    NormSphere.injective_toFun (by rw [hH, h, hP2, NormSphere.toFun_smul, hH]; simp)
  have heq : ∀ z w, rollUp m R z = rollUp m R w → H z = H w := fun z w h =>
    NormSphere.injective_toFun (by rw [hH, h, hH])
  refine ⟨H, hH, fun z w => le_pseudoDist hR.le (D := fun z w =>
    dist (MetricQuotient.mk ℤˣ (H z)) (MetricQuotient.mk ℤˣ (H w)))
      (fun x y z => dist_triangle _ _ _) (fun z w => ?_) (fun g hg w => ?_)
        (fun h hh w hw => ?_) z w⟩
  · have h1 := (MetricQuotient.lipschitzWith_mk ℤˣ (NormSphere 2 N)).comp hL
    simpa [dist_eq_norm] using h1.dist_le_mul z w
  · rw [heq _ _ (rollUp_mul hg w), dist_self]
  · rcases rollUp_mul_of_norm_eq (m := m) hw hh with ⟨-, h⟩ | ⟨-, h⟩
    · rw [heq _ _ h, dist_self]
    · rw [hneg _ _ h, MetricQuotient.mk_smul, dist_self]

/-- The map from the convex surface to the glued cone: enlarge the surface by the factor `Λ`, take
the nearest point of the double cone, and fold. -/
theorem exists_to_gluedCone (hm : 2 ≤ m) (hΛ : 1 ≤ Λ) (hN : ∀ q, N q ≤ Λ * coneNorm m R q)
    {P : 𝕍 → 𝕍} (hP1 : LipschitzWith 1 P) (hP2 : ∀ x, P (-x) = -P x)
    (hP3 : ∀ x, 1 ≤ coneNorm m R x → coneNorm m R (P x) = 1) :
    ∃ G : MetricQuotient ℤˣ (NormSphere 2 N) → GluedCone m R,
      (∀ p, G (.mk ℤˣ p) = fold m R (P (Λ • p.toFun))) ∧
        ∀ a b, dist (G a) (G b) ≤ Λ * dist a b := by
  have hΛ0 : 0 < Λ := by linarith
  have h1 : ∀ p : NormSphere 2 N, coneNorm m R (P (Λ • p.toFun)) = 1 := fun p => hP3 _ (by
    rw [map_smul_eq_mul, Real.norm_of_nonneg hΛ0.le]
    have := hN p.toFun
    rwa [NormSphere.map_toFun] at this)
  have hinv : ∀ (g : ℤˣ) (p : NormSphere 2 N),
      fold m R (P (Λ • (g • p).toFun)) = fold m R (P (Λ • p.toFun)) := by
    intro g p
    rcases Int.units_eq_one_or g with rfl | rfl
    · rw [one_smul]
    · rw [NormSphere.toFun_smul, Units.val_neg, Units.val_one, neg_smul, one_smul, smul_neg, hP2,
        fold_neg hm (h1 p)]
  let L : ℝ≥0 := ⟨Λ, hΛ0.le⟩
  have hd : ∀ p q : NormSphere 2 N, ‖P (Λ • p.toFun) - P (Λ • q.toFun)‖ ≤ Λ * dist p q := by
    intro p q
    rw [← dist_eq_norm]
    refine (by simpa using hP1.dist_le_mul (Λ • p.toFun) (Λ • q.toFun) :
      dist (P (Λ • p.toFun)) (P (Λ • q.toFun)) ≤ _).trans ?_
    rw [dist_smul₀, Real.norm_of_nonneg hΛ0.le]
    gcongr
    simpa using NormSphere.lipschitzWith_toFun.dist_le_mul p q
  have hL : LipschitzWith L fun p : NormSphere 2 N => fold m R (P (Λ • p.toFun)) := by
    refine lipschitzWith_of_forall_one_lt fun K hK => ?_
    refine lipschitzWith_of_forall_eventually_edist_le (I := 𝓡 2)
      (mul_pos (zero_lt_one.trans hK) hΛ0).ne' fun p => ?_
    obtain ⟨δ, hδ, h⟩ := exists_dist_fold_le hm (h1 p) (K := K) (by exact_mod_cast hK)
    filter_upwards [ball_mem_nhds p (div_pos hδ hΛ0)] with q hq
    rw [mem_ball, lt_div_iff₀ hΛ0, mul_comm, dist_comm] at hq
    have h2 := (h _ (h1 q) ((hd p q).trans_lt hq)).trans
      (mul_le_mul_of_nonneg_left (hd p q) K.coe_nonneg)
    rw [edist_dist, edist_dist, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by positivity),
      dist_comm, dist_comm q]
    refine ENNReal.ofReal_le_ofReal (h2.trans_eq ?_)
    rw [NNReal.coe_mul, mul_assoc]
    rfl
  let G : MetricQuotient ℤˣ (NormSphere 2 N) → GluedCone m R :=
    Quotient.lift (fun p : NormSphere 2 N => fold m R (P (Λ • p.toFun))) fun a b h => by
      obtain ⟨g, rfl⟩ := MulAction.orbitRel_apply.1 h
      exact hinv g b
  exact ⟨G, fun p => rfl, fun a b =>
    (MetricQuotient.lipschitzWith_lift hL (f' := G) fun p => rfl).dist_le_mul a b⟩

/-- Every point of the convex surface, up to the sign, is the nearest point of a point of the
cone. -/
theorem exists_nearest_rollUp_eq (hm : 2 ≤ m) (hN : ∀ q, coneNorm m R q ≤ N q)
    (hN' : ∀ q, N q ≤ Λ * coneNorm m R q) {P : 𝕍 → 𝕍} (hP1 : ∀ x, P (-x) = -P x)
    (hP2 : ∀ x k, N k ≤ 1 → (∀ w, N w ≤ 1 → (inner ℝ (x - k) (w - k) : ℝ) ≤ 0) → P x = k)
    (p : NormSphere 2 N) : ∃ z : ℂ, ‖z‖ ≤ R ∧
      (P (rollUp m R z) = p.toFun ∨ P (rollUp m R z) = -p.toFun) := by
  have hR : 0 < R := Fact.out
  set a := p.toFun with ha
  have ha1 : N a = 1 := p.map_toFun
  have hd := ((N.contDiffAt a p.toFun_ne_zero).differentiableAt (by simp)).hasFDerivAt
  -- the outer normal
  let n : 𝕍 := (InnerProductSpace.toDual ℝ 𝕍).symm (fderiv ℝ N a)
  have hn : ∀ v, (inner ℝ n v : ℝ) = fderiv ℝ N a v := fun v =>
    InnerProductSpace.toDual_symm_apply
  have hn0 : n ≠ 0 := fun h => by
    have h1 := hn a
    rw [h, inner_zero_left, N.fderiv_apply_self p.toFun_ne_zero, ha1] at h1
    exact zero_ne_one h1
  have hn1 : 0 < coneNorm m R n := by
    have h1 := (N.pos n hn0).trans_le (hN' n)
    have h2 : 0 ≤ coneNorm m R n := apply_nonneg _ n
    rcases h2.eq_or_lt with h3 | h3
    · rw [← h3, mul_zero] at h1
      exact absurd h1 (lt_irrefl _)
    · exact h3
  obtain ⟨s, hs, hs1⟩ : ∃ s ∈ Icc (0 : ℝ) (2 / coneNorm m R n),
      coneNorm m R (a + s • n) = 1 := by
    have hc : ContinuousOn (fun s : ℝ => coneNorm m R (a + s • n))
        (Icc 0 (2 / coneNorm m R n)) :=
      (continuous_coneNorm.comp (by fun_prop)).continuousOn
    have h1 := intermediate_value_Icc (by positivity) hc
    refine h1 ⟨?_, ?_⟩
    · rw [zero_smul, add_zero]
      exact (hN a).trans_eq ha1
    · have h2 : coneNorm m R ((2 / coneNorm m R n) • n) = 2 := by
        rw [map_smul_eq_mul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hn1.ne']
      have h3 := map_sub_le_add (coneNorm m R) (a + (2 / coneNorm m R n) • n) a
      rw [add_sub_cancel_left, h2] at h3
      have h4 := (hN a).trans_eq ha1
      change 1 ≤ coneNorm m R (a + (2 / coneNorm m R n) • n)
      linarith
  have h1 : P (a + s • n) = a := by
    refine hP2 _ _ ha1.le fun w hw => ?_
    rw [add_sub_cancel_left, inner_smul_left, hn, conj_trivial]
    have h2 := N.convexOn.add_apply_le_of_hasFDerivAt hd w
    exact mul_nonpos_of_nonneg_of_nonpos hs.1 (by linarith)
  obtain ⟨z, hz, h2⟩ := exists_rollUp_eq hm hR hs1
  refine ⟨z, hz, h2.imp (fun h2 => by rw [h2, h1]) fun h2 => by rw [h2, hP1, h1]⟩

/-- **The approximation**: for a smooth norm `N` with `coneNorm ≤ N ≤ Λ coneNorm`, and `Λ` near `1`,
the quotient of the surface `{N = 1}` by `q ↦ -q` is near the glued cone. -/
theorem exists_isApproxIsometry (hm : 2 ≤ m) {η : ℝ} (hη : 0 < η) :
    ∃ Λ : ℝ, 1 < Λ ∧ ∀ N : SmoothNorm 𝕍, (∀ q, coneNorm m R q ≤ N q) →
      (∀ q, N q ≤ Λ * coneNorm m R q) →
        ∃ G : MetricQuotient ℤˣ (NormSphere 2 N) → GluedCone m R, IsApproxIsometry η G := by
  have hR : 0 < R := Fact.out
  -- `fold` is uniformly continuous on the double cone
  set S : Set 𝕍 := {q | coneNorm m R q = 1} with hS
  have hSc : IsCompact S := by
    refine isCompact_of_isClosed_isBounded (isClosed_eq continuous_coneNorm continuous_const)
      (isBounded_closedBall (x := (0 : 𝕍)) (r := 2 * R) |>.subset fun q hq => ?_)
    rw [mem_closedBall_zero_iff]
    exact norm_le_of_coneNorm_le hR hm (le_of_eq hq)
  have hfc : ContinuousOn (fold m R) S := by
    intro p hp
    refine Metric.continuousWithinAt_iff.2 fun e he => ?_
    obtain ⟨δ, hδ, h⟩ := exists_dist_fold_le hm hp (one_lt_two)
    refine ⟨min δ (e / 2), by positivity, fun q hq hd => ?_⟩
    rw [dist_comm, dist_eq_norm] at hd
    rw [dist_comm]
    have h1 := h q hq (hd.trans_le (min_le_left _ _))
    have h2 := hd.trans_le (min_le_right _ _)
    linarith
  obtain ⟨δ, hδ, hunif⟩ := Metric.uniformContinuousOn_iff.1
    (hSc.uniformContinuousOn_of_continuous hfc) (η / 4) (by positivity)
  refine ⟨1 + min (η / (4 * R)) (δ / (8 * R)), lt_add_of_pos_right _ (by positivity),
    fun N hN hN' => ?_⟩
  set Λ : ℝ := 1 + min (η / (4 * R)) (δ / (8 * R)) with hΛ
  have hΛ1 : 1 < Λ := lt_add_of_pos_right _ (by positivity)
  have hΛ0 : 0 < Λ := by linarith
  have hΛ2 : (Λ - 1) * (2 * R) ≤ η / 2 := by
    have h1 : Λ - 1 ≤ η / (4 * R) := by rw [hΛ, add_sub_cancel_left]; exact min_le_left _ _
    calc (Λ - 1) * (2 * R) ≤ η / (4 * R) * (2 * R) := by gcongr
      _ = η / 2 := by field_simp; norm_num
  have hΛ3 : (Λ - 1) * (4 * R) < δ := by
    have h1 : Λ - 1 ≤ δ / (8 * R) := by rw [hΛ, add_sub_cancel_left]; exact min_le_right _ _
    calc (Λ - 1) * (4 * R) ≤ δ / (8 * R) * (4 * R) := by gcongr
      _ = δ / 2 := by field_simp; norm_num
      _ < δ := by linarith
  obtain ⟨P, hP1, hP2, -, hP4, hP5, hP6, hP7⟩ := N.toSeminorm.exists_retraction N.continuous
  obtain ⟨P₀, hQ1, -, hQ3, -, -, hQ6, hQ7⟩ :=
    (coneNorm m R).exists_retraction continuous_coneNorm
  obtain ⟨H, hH, hHd⟩ := exists_from_disc hm hN hP1 hP6 hP7
  obtain ⟨G, hG, hGd⟩ := exists_to_gluedCone hm hΛ1.le hN' hQ1 hQ6 hQ7
  -- the composition is near the projection
  have hnear : ∀ z : ℂ, ‖z‖ ≤ R → dist (G (.mk ℤˣ (H z))) (mk m R z) ≤ η / 4 := by
    intro z hz
    have hz1 := coneNorm_rollUp_eq_one hm hR hz
    rw [hG, ← fold_rollUp hm hz, hH]
    have h1 : 1 ≤ coneNorm m R (Λ • P (rollUp m R z)) := by
      rw [map_smul_eq_mul, Real.norm_of_nonneg hΛ0.le]
      refine le_trans (hP7 _ ?_).ge (hN' _)
      exact hz1.ge.trans (hN _)
    refine (hunif _ (hQ7 _ h1) _ hz1 ?_).le
    nth_rewrite 2 [← hQ3 _ hz1.le]
    have h2 : dist (P₀ (Λ • P (rollUp m R z))) (P₀ (rollUp m R z)) ≤
        dist (Λ • P (rollUp m R z)) (rollUp m R z) := by
      simpa using hQ1.dist_le_mul (Λ • P (rollUp m R z)) (rollUp m R z)
    refine h2.trans_lt (lt_of_le_of_lt ?_ hΛ3)
    have h3 : ‖P (rollUp m R z)‖ ≤ 2 * R :=
      norm_le_of_coneNorm_le hR hm ((hN _).trans (hP2 _))
    have h4 : ‖rollUp m R z‖ ≤ 2 * R := norm_le_of_coneNorm_le hR hm hz1.le
    have h5 : ‖rollUp m R z - P (rollUp m R z)‖ ≤ (Λ - 1) * (2 * R) := by
      refine (hP4 _ (Λ⁻¹ • rollUp m R z) ?_).trans ?_
      · have h6 := hN' (rollUp m R z)
        rw [hz1, mul_one] at h6
        change N _ ≤ 1
        rw [N.map_smul, abs_of_pos (by positivity), inv_mul_le_iff₀ hΛ0, mul_one]
        exact h6
      · have h7 : rollUp m R z - Λ⁻¹ • rollUp m R z = (1 - Λ⁻¹) • rollUp m R z := by
          rw [sub_smul, one_smul]
        have h8 : 1 - Λ⁻¹ ≤ Λ - 1 := by
          have h9 : Λ * Λ⁻¹ = 1 := mul_inv_cancel₀ hΛ0.ne'
          nlinarith [inv_pos.2 hΛ0, sq_nonneg (Λ - 1)]
        have h9 : 0 ≤ 1 - Λ⁻¹ := sub_nonneg.2 (inv_le_one_of_one_le₀ hΛ1.le)
        rw [h7, norm_smul, Real.norm_of_nonneg h9]
        gcongr
    rw [dist_eq_norm, show Λ • P (rollUp m R z) - rollUp m R z =
      (Λ - 1) • P (rollUp m R z) - (rollUp m R z - P (rollUp m R z)) by
        rw [sub_smul, one_smul]; abel]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, Real.norm_of_nonneg (by linarith : 0 ≤ Λ - 1)]
    have h6 : (Λ - 1) * ‖P (rollUp m R z)‖ ≤ (Λ - 1) * (2 * R) :=
      mul_le_mul_of_nonneg_left h3 (by linarith)
    linarith
  -- every point comes from the disc
  have hsurj : ∀ a : MetricQuotient ℤˣ (NormSphere 2 N), ∃ z : ℂ, ‖z‖ ≤ R ∧ .mk ℤˣ (H z) = a := by
    intro a
    obtain ⟨p, rfl⟩ := MetricQuotient.mk_surjective a
    obtain ⟨z, hz, h⟩ := exists_nearest_rollUp_eq hm hN hN' hP6 hP5 p
    refine ⟨z, hz, ?_⟩
    rcases h with h | h
    · rw [NormSphere.injective_toFun ((hH z).trans h)]
    · have h1 : H z = (-1 : ℤˣ) • p := NormSphere.injective_toFun (by
        rw [hH, h, NormSphere.toFun_smul]; simp)
      rw [h1, MetricQuotient.mk_smul]
  have hdiam : ∀ z w : ℂ, ‖z‖ ≤ R → ‖w‖ ≤ R → dist (mk m R z) (mk m R w) ≤ 2 * R := by
    intro z w hz hw
    have h1 := dist_triangle_right (mk m R z) (mk m R w) (vertex m R)
    rw [dist_vertex hz, dist_vertex hw] at h1
    linarith
  refine ⟨G, fun a b => ?_, fun x => ?_⟩
  · obtain ⟨z, hz, rfl⟩ := hsurj a
    obtain ⟨w, hw, rfl⟩ := hsurj b
    have h1 := hHd z w
    rw [← dist_mk_mk hz hw] at h1
    have h2 := hGd (.mk ℤˣ (H z)) (.mk ℤˣ (H w))
    have h3 := hnear z hz
    have h4 := hnear w hw
    have h5 := dist_triangle4 (mk m R z) (G (.mk ℤˣ (H z))) (G (.mk ℤˣ (H w))) (mk m R w)
    rw [dist_comm (mk m R z) (G _)] at h5
    have h6 := hdiam z w hz hw
    set d := dist (MetricQuotient.mk ℤˣ (H z)) (MetricQuotient.mk ℤˣ (H w))
    have h7 : (Λ - 1) * d ≤ (Λ - 1) * (2 * R) := by
      refine mul_le_mul_of_nonneg_left (h1.trans h6) (by linarith)
    rw [abs_le]
    constructor <;> linarith
  · obtain ⟨z, hz, rfl⟩ := exists_mk_eq x
    exact ⟨_, (hnear z hz).trans (by linarith)⟩

/-! ### The volume -/

/-- **A lower bound of the volume**: the map `± (x, t) ↦ (|Re x|, |Im x|)` does not increase
distances, and its image contains a disc that depends only on `m` and `R`. -/
theorem volume_ball_le_vol (hm : 2 ≤ m) (hN : ∀ q, coneNorm m R q ≤ N q)
    (hN' : ∀ q, N q ≤ 2 * coneNorm m R q) :
    volume (ball (WithLp.toLp 2 ![R / (8 * m), R / (8 * m)] : EuclideanSpace ℝ (Fin 2))
      (R / (8 * m))) ≤ vol 2 (MetricQuotient ℤˣ (NormSphere 2 N)) univ := by
  have hR : 0 < R := Fact.out
  have h1 := slope_pos hm
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.2 (Nat.pos_of_neZero m)
  set r := R / (8 * m) with hr
  have hr0 : 0 < r := by positivity
  let φ : ℂ → EuclideanSpace ℝ (Fin 2) := fun x => WithLp.toLp 2 ![|x.re|, |x.im|]
  have hφ : LipschitzWith 1 φ := LipschitzWith.of_dist_le_mul fun x y => by
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply]
    have e1 : ∀ a b : ℝ, ‖|a| - |b|‖ ^ 2 ≤ (a - b) * (a - b) := fun a b => by
      rw [Real.norm_eq_abs, ← abs_mul_abs_self (a - b), ← sq]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_abs_sub_abs_le_abs_sub a b) 2
    exact add_le_add (e1 x.re y.re) (e1 x.im y.im)
  have hL : LipschitzWith 1 fun p : NormSphere 2 N => φ p.toFun.fst :=
    LipschitzWith.of_dist_le_mul fun p q => by
      refine (hφ.dist_le_mul _ _).trans ?_
      rw [NNReal.coe_one, one_mul, one_mul, dist_eq_norm]
      refine (norm_fst_le (p.toFun - q.toFun)).trans ?_
      simpa [dist_eq_norm] using NormSphere.lipschitzWith_toFun.dist_le_mul p q
  let Φ : MetricQuotient ℤˣ (NormSphere 2 N) → EuclideanSpace ℝ (Fin 2) :=
    Quotient.lift (fun p : NormSphere 2 N => φ p.toFun.fst) fun a b h => by
      obtain ⟨g, rfl⟩ := MulAction.orbitRel_apply.1 h
      change φ (g • b).toFun.fst = φ b.toFun.fst
      rw [NormSphere.toFun_smul]
      rcases Int.units_eq_one_or g with rfl | rfl <;> simp [φ]
  have hΦ : LipschitzWith 1 Φ := MetricQuotient.lipschitzWith_lift hL fun p => rfl
  obtain ⟨p₀⟩ : Nonempty (NormSphere 2 N) := inferInstance
  -- the image contains the disc
  have himg : ball (WithLp.toLp 2 ![r, r] : EuclideanSpace ℝ (Fin 2)) r ⊆ Φ '' univ := by
    intro y hy
    rw [mem_ball, dist_eq_norm] at hy
    have h2 : ∀ i, |y i - r| < r := fun i => by
      refine lt_of_le_of_lt ?_ hy
      have := PiLp.norm_apply_le (y - (WithLp.toLp 2 ![r, r] : EuclideanSpace ℝ (Fin 2))) i
      refine le_trans (le_of_eq ?_) this
      fin_cases i <;> simp
    have h3 := fun i => abs_lt.1 (h2 i)
    have h4 : ∀ i, 0 ≤ y i := fun i => by linarith [(h3 i).1]
    let x : ℂ := ⟨y 0, y 1⟩
    have hx : ‖x‖ ≤ 4 * r := by
      refine (Complex.norm_le_abs_re_add_abs_im x).trans ?_
      change |y 0| + |y 1| ≤ _
      rw [abs_of_nonneg (h4 0), abs_of_nonneg (h4 1)]
      linarith [(h3 0).2, (h3 1).2]
    have hcx : coneNorm m R (WithLp.toLp 2 (x, (0 : ℝ))) ≤ 1 / 2 := by
      rw [coneNorm_apply hR]
      have e1 : (m / R : ℝ) * (4 * r) = 1 / 2 := by rw [hr]; field_simp; norm_num
      have e2 : (m / R : ℝ) * ‖x‖ ≤ (m / R : ℝ) * (4 * r) := by gcongr
      simpa using e2.trans_eq e1
    obtain ⟨t, -, ht⟩ : ∃ t ∈ Icc (0 : ℝ) (slope m * R), N (WithLp.toLp 2 (x, t)) = 1 := by
      have hc : Continuous fun t : ℝ => N (WithLp.toLp 2 (x, t)) :=
        N.continuous.comp ((WithLp.prodContinuousLinearEquiv 2 ℝ ℂ ℝ).symm.continuous.comp
          (by fun_prop : Continuous fun t : ℝ => (x, t)))
      refine intermediate_value_Icc (by positivity) hc.continuousOn ⟨?_, ?_⟩
      · change N (WithLp.toLp 2 (x, (0 : ℝ))) ≤ 1
        linarith [hN' (WithLp.toLp 2 (x, (0 : ℝ)))]
      · refine le_trans ?_ (hN _)
        rw [coneNorm_apply hR]
        have e1 : 0 ≤ (m / R : ℝ) * ‖x‖ := by positivity
        have e2 : (slope m * R)⁻¹ * |slope m * R| = 1 := by
          rw [abs_of_pos (by positivity), inv_mul_cancel₀ (by positivity)]
        change 1 ≤ (m / R : ℝ) * ‖x‖ + (slope m * R)⁻¹ * |slope m * R|
        linarith
    obtain ⟨p, hp⟩ := NormSphere.exists_toFun_eq p₀ ht
    refine ⟨.mk ℤˣ p, mem_univ _, ?_⟩
    change φ p.toFun.fst = y
    rw [hp]
    ext i
    fin_cases i
    · exact abs_of_nonneg (h4 0)
    · exact abs_of_nonneg (h4 1)
  refine (measure_mono himg).trans ?_
  have h5 := (hΦ.lipschitzOnWith (s := univ)).euclideanHausdorffMeasure_image_le 2
  rw [ENNReal.coe_one, one_pow, one_mul, EuclideanSpace.euclideanHausdorffMeasure_eq_volume] at h5
  exact h5

end approximation

/-- **The glued cone is a non-collapsed limit of closed surfaces of curvature `≥ 0`.** -/
theorem exists_closed_surfaces [NeZero m] [Fact (0 < R)] (hm : 2 ≤ m) :
    ∃ (M : ℕ → Type) (_ : ∀ i, MetricSpace (M i)) (_ : ∀ i, MeasurableSpace (M i))
      (_ : ∀ i, BorelSpace (M i)) (f : ∀ i, M i → GluedCone m R) (ε : ℕ → ℝ) (v : ℝ≥0∞),
      (∀ i, IsClosedSectionalNonneg 2 (M i)) ∧ Tendsto ε atTop (𝓝 0) ∧
        (∀ i, IsApproxIsometry (ε i) (f i)) ∧ 0 < v ∧ ∀ i, v ≤ vol 2 (M i) univ := by
  have hR : 0 < R := Fact.out
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.2 (Nat.pos_of_neZero m)
  have key : ∀ i : ℕ, ∃ N : SmoothNorm 𝕍, (∀ q, coneNorm m R q ≤ N q) ∧
      (∀ q, N q ≤ 2 * coneNorm m R q) ∧
        ∃ G : MetricQuotient ℤˣ (NormSphere 2 N) → GluedCone m R,
          IsApproxIsometry (1 / ((i : ℝ) + 1)) G := fun i => by
    obtain ⟨Λ, hΛ, h⟩ := exists_isApproxIsometry (R := R) hm
      (by positivity : (0 : ℝ) < 1 / ((i : ℝ) + 1))
    obtain ⟨N, hN⟩ := exists_smoothNorm hm hR (lt_min hΛ one_lt_two)
    have h0 : ∀ q, 0 ≤ coneNorm m R q := fun q => apply_nonneg _ q
    exact ⟨N, fun q => (hN q).1, fun q => (hN q).2.trans
      (mul_le_mul_of_nonneg_right (min_le_right _ _) (h0 q)), h N (fun q => (hN q).1)
        fun q => (hN q).2.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (h0 q))⟩
  choose N hN hN' G hG using key
  exact ⟨fun i => MetricQuotient ℤˣ (NormSphere 2 (N i)), fun i => inferInstance,
    fun i => borel _, fun i => ⟨rfl⟩, G, fun i => 1 / ((i : ℝ) + 1), _,
    fun i => NormSphere.isClosedSectionalNonneg_quotient,
    tendsto_one_div_add_atTop_nhds_zero_nat, hG,
    measure_ball_pos volume _ (by positivity : 0 < R / (8 * m)),
    fun i => volume_ball_le_vol hm (hN i) (hN' i)⟩

/-- **The glued cone is a space of type (a)**: a non-collapsed limit of closed surfaces with
`Ric ≥ 0`. -/
theorem isNoncollapsedLimit [NeZero m] [Fact (0 < R)] (hm : 2 ≤ m) :
    IsNoncollapsedLimit.{0, 0} 2 (GluedCone m R) := by
  obtain ⟨M, i1, i2, i3, f, ε, v, h1, h2⟩ := exists_closed_surfaces (R := R) hm
  exact ⟨inferInstance, ⟨vertex m R⟩, M, i1, i2, i3, f, ε, v,
    fun i => (h1 i).isClosedRicciNonneg, h2⟩

end GluedCone

end
