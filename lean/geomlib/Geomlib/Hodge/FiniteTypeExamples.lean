/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Hodge.FiniteType
import Geomlib.Hodge.PoincareDualityExamples
import Mathlib.Topology.MetricSpace.Infsep

/-!
# Examples for finite type and closed range

* **The complement of finitely many points** in a vector space `V` can be deformed into a compact
  subset (`HodgeExamples.exists_smoothHomotopicOn_compl_finset`), so its cohomology has finite
  dimension in all degrees (`HodgeExamples.finiteDimensional_deRham_compl_finset`). In degree
  `dim V - 1 ≥ 1` the dimension is the number of points times `dim F`
  (`HodgeExamples.finrank_deRham_compl_finset`). So `H¹` of the plane without `m` points has
  dimension `m`.
* **The complement of an infinite closed discrete set** has infinite-dimensional cohomology in
  degree `dim V - 1 ≥ 1` (`HodgeExamples.not_finiteDimensional_deRham_compl`), for example `H¹` of
  the plane without the integers. So the plane without the integers cannot be deformed into a
  compact subset (`HodgeExamples.not_exists_smoothHomotopicOn_plane_compl_int`).
* **Closed range**: `HodgeExamples.isClosed_range_extDeriv_shell`, for a spherical shell.
* **Poincaré's inequality** `‖f - c‖ ≤ C ‖df‖` in `L²` of a ball:
  `HodgeExamples.exists_eLpNorm_sub_const_le_ball`. On a ball every closed form of positive degree
  in `L²` has a primitive in `L²`, with a bound: `HodgeExamples.exists_primitive_eLpNorm_le_ball`.

The dimensions are computed with Poincaré duality. The cohomology with compact supports in degree 1
of the complement of any set `S` is the space of the restrictions to `S` of the smooth functions
with compact support that are constant near each point of `S`: `HodgeExamples.compactComplEquiv`.
For one point this is the computation in `Geomlib.Hodge.PoincareDualityExamples`. The case that is
meant is that `S` is closed. For another set the statement is true, but the complement is not open.
-/

open Set Filter Module Metric MeasureTheory Bundle
open scoped Manifold Topology NNReal

local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace HodgeExamples

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {F : Type*} [NormedAddCommGroup F]

/-! ### The complement of a closed discrete set -/

section compl

variable [InnerProductSpace ℝ F] {𝕜 : Type*} [RCLike 𝕜] [InnerProductSpace 𝕜 F]
  [IsScalarTower ℝ 𝕜 F] {S : Set V}

variable (F 𝕜) in
/-- The smooth functions on `V` with compact support that are constant near each point of `S`, as
forms of degree 0. -/
def nearlyConstant (S : Set V) :
    Submodule 𝕜 (∀ x : V, TangentSpace 𝓘(ℝ, V) x [⋀^Fin 0]→L[ℝ] F) where
  carrier := {α | IsTestForm 𝓘(ℝ, V) univ α ∧ ∀ x ∈ S, ∀ᶠ y in 𝓝 x, α y 0 = α x 0}
  zero_mem' := ⟨.zero, fun _ _ => .of_forall fun _ => rfl⟩
  add_mem' h h' := ⟨h.1.add h'.1, fun x hx => by
    filter_upwards [h.2 x hx, h'.2 x hx] with y hy hy'
    exact congrArg₂ (· + ·) hy hy'⟩
  smul_mem' c _ h := ⟨h.1.const_smul c, fun x hx => (h.2 x hx).mono fun _ hy => congrArg (c • ·) hy⟩

/-- There are functions of this kind with arbitrary values on a finite subset of `S`, if `S` is
closed and discrete. -/
theorem exists_mem_nearlyConstant [FiniteDimensional ℝ V] (hS : IsClosed S) (hd : IsDiscrete S)
    (c : V → F) (T : Finset V) :
    (T : Set V) ⊆ S → ∃ α ∈ nearlyConstant F 𝕜 S, ∀ p ∈ T, α p 0 = c p := by
  classical
  refine Finset.induction_on T (fun _ => ⟨0, zero_mem _, by simp⟩) fun p T hp ih hT => ?_
  rw [Finset.coe_insert, insert_subset_iff] at hT
  obtain ⟨α, hα, h1⟩ := ih hT.2
  -- a function `χ` with small support, equal to `1` near `p`
  obtain ⟨r, hr, h2⟩ := mem_nhdsWithin_iff.1
    (disjoint_principal_right.1 (isClosed_and_discrete_iff.1 ⟨hS, hd⟩ p))
  let χ : ContDiffBump p := ⟨r / 4, r / 2, by positivity, by linarith⟩
  have h3 (q : V) (hq : q ∈ S) (hqp : q ≠ p) : r / 2 < dist q p :=
    (half_lt_self hr).trans_le (not_lt.1 fun h => h2 ⟨h, hqp⟩ hq)
  have h4 (v : F) : mzeroForm 𝓘(ℝ, V) (fun x => χ x • v) ∈ nearlyConstant F 𝕜 S := by
    refine ⟨((contMDiffFormOn_mzeroForm_iff isOpen_univ le_rfl).2 ((χ.contDiff.smul
      contDiff_const).contMDiff.contMDiffOn)).isTestForm isOpen_univ
        (isCompact_closedBall p (r / 2)) (subset_univ _) fun x hx => ?_, fun q hq => ?_⟩
    · ext a
      change χ x • v = 0
      rw [χ.zero_of_le_dist (not_le.1 hx).le, zero_smul]
    · by_cases hqp : q = p
      · subst hqp
        filter_upwards [ball_mem_nhds q (by positivity : 0 < r / 4)] with y hy
        change χ y • v = χ q • v
        rw [χ.one_of_mem_closedBall (ball_subset_closedBall hy),
          χ.one_of_mem_closedBall (mem_closedBall_self (by positivity))]
      · filter_upwards [(isOpen_lt continuous_const (continuous_id.dist continuous_const)).mem_nhds
          (h3 q hq hqp)] with y hy
        change χ y • v = χ q • v
        have hy' : r / 2 < dist y p := hy
        rw [χ.zero_of_le_dist hy'.le, χ.zero_of_le_dist (h3 q hq hqp).le]
  refine ⟨_, add_mem hα (h4 (c p - α p 0)), fun q hq => ?_⟩
  change α q 0 + χ q • (c p - α p 0) = c q
  obtain rfl | hqT := Finset.mem_insert.1 hq
  · rw [χ.one_of_mem_closedBall (mem_closedBall_self (by positivity)), one_smul, add_sub_cancel]
  · rw [χ.zero_of_le_dist (h3 q (hT.2 hqT) fun h => hp (h ▸ hqT)).le, zero_smul, add_zero, h1 q hqT]

/-- If `α` is constant near the points of `S`, then `dα` has compact support in the complement of
`S`. -/
theorem isTestForm_mextDeriv_of_mem_nearlyConstant
    {α : ∀ x : V, TangentSpace 𝓘(ℝ, V) x [⋀^Fin 0]→L[ℝ] F} (hα : α ∈ nearlyConstant F 𝕜 S) :
    IsTestForm 𝓘(ℝ, V) Sᶜ (mextDeriv 𝓘(ℝ, V) α) := by
  refine ⟨hα.1.mextDeriv.contMDiffFormOn, hα.1.mextDeriv.hasCompactFormSupport, fun x hx hxS => ?_⟩
  refine notMem_formSupport_iff.2 ?_ hx
  filter_upwards [eventually_eventually_nhds.2 (hα.2 x hxS)] with y hy
  have h1 : ∀ᶠ z in 𝓝 y, α z = mzeroForm 𝓘(ℝ, V) (fun _ => α x 0) z := hy.mono fun z hz =>
    ContinuousAlternatingMap.ext fun a => (congrArg (α z) (Subsingleton.elim a 0)).trans hz
  rw [mextDeriv_congr h1, mextDeriv_mzeroForm]
  ext v
  exact DFunLike.congr_fun (mfderiv_const (I := 𝓘(ℝ, V)) (I' := 𝓘(ℝ, F)) (c := α x 0) (x := y))
    (v 0)

/-- If `α` has compact support, and `dα` has compact support in the complement of `S`, then `α` is
constant near the points of `S`. -/
theorem mem_nearlyConstant
    {α : ∀ x : V, TangentSpace 𝓘(ℝ, V) x [⋀^Fin 0]→L[ℝ] F} (hα : IsTestForm 𝓘(ℝ, V) univ α)
    (h : IsTestForm 𝓘(ℝ, V) Sᶜ (mextDeriv 𝓘(ℝ, V) α)) : α ∈ nearlyConstant F 𝕜 S :=
  ⟨hα, fun _ hx => eventually_eq_of_mem_closedForms (𝕜 := ℝ)
    (hO := (isClosed_formSupport (mextDeriv 𝓘(ℝ, V) α)).isOpen_compl)
      ⟨hα.contMDiffFormOn.mono (subset_univ _), fun _ hy => eq_zero_of_notMem_formSupport hy⟩
        fun h1 => h.formSupport_subset h1 hx⟩

/-- A function that is constant near the points of `S` and zero on `S` has compact support in the
complement of `S`. -/
theorem isTestForm_of_mem_nearlyConstant
    {α : ∀ x : V, TangentSpace 𝓘(ℝ, V) x [⋀^Fin 0]→L[ℝ] F} (hα : α ∈ nearlyConstant F 𝕜 S)
    (h : ∀ x ∈ S, α x 0 = 0) : IsTestForm 𝓘(ℝ, V) Sᶜ α := by
  refine ⟨hα.1.contMDiffFormOn, hα.1.hasCompactFormSupport, fun x hx hxS => ?_⟩
  refine notMem_formSupport_iff.2 ?_ hx
  filter_upwards [hα.2 x hxS] with y hy
  exact ContinuousAlternatingMap.ext fun a =>
    (congrArg (α y) (Subsingleton.elim a 0)).trans (hy.trans (h x hxS))

variable (F 𝕜) in
/-- The values of the functions at the points of `S`. -/
noncomputable def valuesOn (S : Set V) : nearlyConstant F 𝕜 S →ₗ[𝕜] S → F where
  toFun α p := α.1 p.1 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable (F 𝕜) in
/-- The class of `dα`. -/
noncomputable def derivClass (S : Set V) :
    nearlyConstant F 𝕜 S →ₗ[𝕜] DeRhamCohomologyCompact 𝓘(ℝ, V) F 1 𝕜 Sᶜ :=
  DeRhamCohomologyCompact.mk ∘ₗ
    { toFun := fun α => ⟨mextDeriv 𝓘(ℝ, V) α.1, isTestForm_mextDeriv_of_mem_nearlyConstant α.2,
        funext fun _ => mextDeriv_mextDeriv α.2.1.contMDiffFormOn isOpen_univ (by simp) trivial⟩
      map_add' := fun α β => Subtype.ext <| funext fun x => mextDeriv_add
        (α.2.1.contMDiffFormOn.mdifferentiableFormAt isOpen_univ (by simp) trivial)
        (β.2.1.contMDiffFormOn.mdifferentiableFormAt isOpen_univ (by simp) trivial)
      map_smul' := fun a α => Subtype.ext <| funext fun x => mextDeriv_const_smul a }

variable [FiniteDimensional ℝ V] [FiniteDimensional 𝕜 F]

/-- In dimension at least 2 every closed form of degree 1 with compact support in the complement of
`S` is `dα` with a function `α` that is constant near the points of `S`. -/
theorem surjective_derivClass (hV : 2 ≤ finrank ℝ V) :
    Function.Surjective (derivClass F 𝕜 S) := by
  intro a
  obtain ⟨ψ, rfl⟩ := DeRhamCohomologyCompact.mk_surjective a
  have h3 := subsingleton_deRhamCompact V F 𝕜 (l := 1) (by omega)
  obtain ⟨α, h1, h2⟩ := DeRhamCohomologyCompact.mk_succ_eq_zero_iff.1 (Subsingleton.elim
    (DeRhamCohomologyCompact.mk (𝕜 := 𝕜) (⟨ψ.1, ψ.2.1.mono (subset_univ _), ψ.2.2⟩ :
      compactClosedForms 𝓘(ℝ, V) F 1 𝕜 univ)) 0)
  have h4 : mextDeriv 𝓘(ℝ, V) α = ψ.1 := h2
  exact ⟨⟨α, mem_nearlyConstant h1 (h4 ▸ ψ.2.1)⟩,
    congrArg DeRhamCohomologyCompact.mk (Subtype.ext h4)⟩

/-- The class of `dα` is zero if and only if `α` is zero on `S`. -/
theorem ker_derivClass (hV : 2 ≤ finrank ℝ V) :
    (derivClass F 𝕜 S).ker = (valuesOn F 𝕜 S).ker := by
  ext α
  rw [LinearMap.mem_ker, LinearMap.mem_ker]
  constructor
  · intro h
    obtain ⟨β, h1, h2⟩ := DeRhamCohomologyCompact.mk_succ_eq_zero_iff.1 h
    -- `α - β` is closed with compact support, so it is zero
    have h3 := subsingleton_deRhamCompact V F 𝕜 (l := 0) (by omega)
    have h4 := α.2.1.sub (h1.mono (subset_univ _))
    have h5 : mextDeriv 𝓘(ℝ, V) (fun x => α.1 x - β x) = 0 := funext fun x => by
      have hd {η : ∀ x : V, TangentSpace 𝓘(ℝ, V) x [⋀^Fin 0]→L[ℝ] F}
          (h : IsTestForm 𝓘(ℝ, V) univ η) : MDifferentiableFormAt 𝓘(ℝ, V) η x :=
        h.contMDiffFormOn.mdifferentiableFormAt isOpen_univ (by simp) trivial
      have h5 := mextDeriv_add (hd h4) (hd (h1.mono (subset_univ _)))
      simp only [sub_add_cancel] at h5
      exact add_eq_right.1 (h5.symm.trans (congrFun h2 x).symm)
    have h6 := DeRhamCohomologyCompact.mk_zero_eq_zero_iff.1 (Subsingleton.elim
      (DeRhamCohomologyCompact.mk (𝕜 := 𝕜) (⟨_, h4, h5⟩ : compactClosedForms 𝓘(ℝ, V) F 0 𝕜 univ)) 0)
    funext p
    have h7 : α.1 p.1 - β p.1 = 0 := congrFun (congrArg Subtype.val h6) p.1
    rw [eq_zero_of_notMem_formSupport fun h => h1.formSupport_subset h p.2, sub_zero] at h7
    exact DFunLike.congr_fun h7 0
  · intro h
    exact DeRhamCohomologyCompact.mk_succ_eq_zero_iff.2 ⟨α.1,
      isTestForm_of_mem_nearlyConstant α.2 fun x hx => congrFun h ⟨x, hx⟩, rfl⟩

variable (F 𝕜) in
/-- **The cohomology with compact supports in degree 1 of the complement of a set `S`** in a vector
space of dimension at least 2: the class of `dα` is mapped to the restriction of `α` to `S`. Here
`α` is a smooth function with compact support that is constant near each point of `S`. The case that
is meant is that `S` is closed; the statement does not need this. -/
noncomputable def compactComplEquiv (hV : 2 ≤ finrank ℝ V) (S : Set V) :
    DeRhamCohomologyCompact 𝓘(ℝ, V) F 1 𝕜 Sᶜ ≃ₗ[𝕜] (valuesOn F 𝕜 S).range :=
  ((derivClass F 𝕜 S).quotKerEquivOfSurjective (surjective_derivClass hV)).symm.trans
    ((Submodule.quotEquivOfEq _ _ (ker_derivClass hV)).trans (valuesOn F 𝕜 S).quotKerEquivRange)

/-- **The complement of finitely many points**: in a vector space of dimension `d ≥ 2` the
cohomology in degree `d - 1` of the complement of `m` points has dimension `m · dim F`. -/
theorem finrank_deRham_compl_finset {k : ℕ} (hV : 2 ≤ finrank ℝ V) (hk : k + 1 = finrank ℝ V)
    (S : Finset V) : finrank 𝕜 (DeRhamCohomologyOn 𝓘(ℝ, V) F k 𝕜 S.isClosed.isOpen_compl) =
      S.card * finrank 𝕜 F := by
  borelize V
  have := FiniteDimensional.completeSpace 𝕜 F
  have h1 : (valuesOn F 𝕜 (S : Set V)).range = ⊤ := LinearMap.range_eq_top.2 fun c => by
    classical
    obtain ⟨α, hα, h2⟩ := exists_mem_nearlyConstant (𝕜 := 𝕜) S.isClosed S.finite_toSet.isDiscrete
      (fun x => if h : x ∈ (S : Set V) then c ⟨x, h⟩ else 0) S subset_rfl
    exact ⟨⟨α, hα⟩, funext fun p => (h2 p.1 p.2).trans (dite_eq_left p.2)⟩
  rw [DeRhamCohomologyOn.finrank_eq_finrank_compact ((vectorSpaceOrientation V).isOrientationOn.mono
    (subset_univ _) S.isClosed.isOpen_compl) hk, (compactComplEquiv F 𝕜 hV _).finrank_eq, h1,
    finrank_top]
  exact (Module.finrank_pi_fintype 𝕜).trans (by simp)

/-- **The complement of an infinite closed discrete set** `S` in a vector space of dimension `d ≥ 2`
has infinite-dimensional cohomology in degree `d - 1`. -/
theorem not_finiteDimensional_deRham_compl [Nontrivial F] {k : ℕ} (hV : 2 ≤ finrank ℝ V)
    (hk : k + 1 = finrank ℝ V) (hS : IsClosed S) (hd : IsDiscrete S) (hi : S.Infinite) :
    ¬FiniteDimensional 𝕜 (DeRhamCohomologyOn 𝓘(ℝ, V) F k 𝕜 hS.isOpen_compl) := by
  borelize V
  have := FiniteDimensional.completeSpace 𝕜 F
  intro h
  have h1 := (DeRhamCohomologyOn.finiteDimensional_iff_compact
    ((vectorSpaceOrientation V).isOrientationOn.mono (subset_univ _) hS.isOpen_compl) hk).1 h
  have h2 := (compactComplEquiv F 𝕜 hV S).finiteDimensional
  -- the values on `m + 1` points of `S` are arbitrary
  obtain ⟨T, hT, hTc⟩ := hi.exists_subset_card_eq (finrank 𝕜 (valuesOn F 𝕜 S).range + 1)
  let ρ : (valuesOn F 𝕜 S).range →ₗ[𝕜] T → F :=
    (LinearMap.funLeft 𝕜 F fun p : T => (⟨p.1, hT p.2⟩ : S)) ∘ₗ (valuesOn F 𝕜 S).range.subtype
  have hρ : Function.Surjective ρ := fun c => by
    classical
    obtain ⟨α, hα, h3⟩ := exists_mem_nearlyConstant (𝕜 := 𝕜) hS hd
      (fun x => if h : x ∈ T then c ⟨x, h⟩ else 0) T hT
    exact ⟨⟨_, ⟨α, hα⟩, rfl⟩, funext fun p => (h3 p.1 p.2).trans (dite_eq_left p.2)⟩
  have h3 := LinearMap.finrank_le_finrank_of_surjective hρ
  have h4 : finrank 𝕜 (T → F) = T.card * finrank 𝕜 F :=
    (Module.finrank_pi_fintype 𝕜).trans (by simp)
  have h5 : 0 < finrank 𝕜 F := finrank_pos
  rw [h4, hTc] at h3
  nlinarith

end compl

/-! ### A deformation of the complement of finitely many points -/

section push

/-- The vector that must be added to `x` to reach the sphere of radius `r` around `p`, on the ray
from `p` through `x`. -/
private noncomputable def push (p : V) (r : ℝ) (x : V) : V := (r / ‖x - p‖ - 1) • (x - p)

private theorem norm_add_smul_push {p x : V} (hx : x ≠ p) {r s : ℝ} (hr : 0 ≤ r)
    (hs : s ∈ Icc (0 : ℝ) 1) : ‖x + s • push p r x - p‖ = (1 - s) * ‖x - p‖ + s * r := by
  have h1 : 0 < ‖x - p‖ := norm_pos_iff.2 (sub_ne_zero.2 hx)
  have h2 : x + s • push p r x - p = (1 - s + s * (r / ‖x - p‖)) • (x - p) := by
    simp only [push]
    module
  rw [h2, norm_smul, Real.norm_of_nonneg (add_nonneg (sub_nonneg.2 hs.2)
    (mul_nonneg hs.1 (div_nonneg hr h1.le)))]
  field_simp

private theorem contDiffAt_push {p x : V} (hx : x ≠ p) (r : ℝ) : ContDiffAt ℝ ∞ (push p r) x := by
  have h1 : ContDiffAt ℝ ∞ (fun y : V => y - p) x := contDiffAt_id.sub contDiffAt_const
  have h2 : ‖x - p‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 hx)
  exact ((contDiffAt_const.div (h1.norm ℝ (sub_ne_zero.2 hx)) h2).sub contDiffAt_const).smul h1

variable [FiniteDimensional ℝ V]

/-- The complement of finitely many points can be deformed into a compact subset: near each of the
points `p` push outwards to a sphere around `p`, and near infinity push inwards to a large
sphere. -/
theorem exists_smoothHomotopicOn_compl_finset (S : Finset V) : ∃ (f : V → V) (K : Set V),
    SmoothHomotopicOn 𝓘(ℝ, V) 𝓘(ℝ, V) id f (S : Set V)ᶜ (S : Set V)ᶜ ∧ IsCompact K ∧
      K ⊆ (S : Set V)ᶜ ∧ MapsTo f (S : Set V)ᶜ K := by
  classical
  -- a radius `r` such that the balls are disjoint, and a radius `R` of a ball containing all
  obtain ⟨r, hr, hrS⟩ : ∃ r : ℝ, 0 < r ∧ ∀ p ∈ S, ∀ q ∈ S, p ≠ q → 2 * r ≤ dist p q := by
    obtain ⟨C, hC, h⟩ := Set.einfsep_pos.1 S.finite_toSet.einfsep_pos
    have hC' : min C 1 ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right C 1)
    refine ⟨(min C 1).toReal / 2, half_pos (ENNReal.toReal_pos (lt_min hC one_pos).ne' hC'),
      fun p hp q hq hpq => ?_⟩
    rw [mul_div_cancel₀ _ two_ne_zero, dist_edist]
    exact ENNReal.toReal_mono (edist_ne_top p q) ((min_le_left C 1).trans (h p hp q hq hpq))
  obtain ⟨R, hR, hRS⟩ : ∃ R : ℝ, 0 < R ∧ ∀ p ∈ S, ‖p‖ + r ≤ R := by
    refine ⟨∑ p ∈ S, ‖p‖ + r, by positivity, fun p hp => ?_⟩
    gcongr
    exact Finset.single_le_sum (f := fun p => ‖p‖) (fun q _ => norm_nonneg q) hp
  let χ (p : V) : ContDiffBump p := ⟨r / 2, r, by positivity, by linarith⟩
  let χ₀ : ContDiffBump (0 : V) := ⟨R, 2 * R, hR, by linarith⟩
  let g (x : V) : V := ∑ p ∈ S, χ p x • push p r x + (1 - χ₀ x) • push 0 R x
  let K : Set V := closedBall 0 (2 * R) ∩ ⋂ p ∈ S, {x | r / 2 ≤ dist x p}
  have hK : IsCompact K := (isCompact_closedBall _ _).inter_right (isClosed_biInter fun p _ =>
    isClosed_le continuous_const (continuous_id.dist continuous_const))
  have hKS : K ⊆ (S : Set V)ᶜ := fun x hx hxS => by
    have h1 := mem_iInter₂.1 hx.2 x hxS
    rw [mem_ofPred_eq, dist_self] at h1
    linarith
  have hg : ContDiffOn ℝ ∞ g (S : Set V)ᶜ := by
    have h1 (p : V) (hp : p ∈ S) : ContDiffOn ℝ ∞ (fun x => χ p x • push p r x) (S : Set V)ᶜ :=
      fun x hx => ((χ p).contDiffAt.smul (contDiffAt_push
        (ne_of_mem_of_not_mem hp hx).symm r)).contDiffWithinAt
    refine (ContDiffOn.sum h1).add fun x _ => ContDiffAt.contDiffWithinAt ?_
    by_cases hx : ‖x‖ < R
    · refine (contDiffAt_const (c := (0 : V))).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hx] with y hy
      have hy' : ‖y‖ < R := hy
      rw [χ₀.one_of_mem_closedBall (mem_closedBall_zero_iff.2 hy'.le), sub_self, zero_smul]
    · exact (contDiffAt_const.sub χ₀.contDiffAt).smul
        (contDiffAt_push (fun h => hx (by rwa [h, norm_zero])) R)
  have h1 (x : V) (hx : x ∉ S) : (∀ t ∈ Icc (0 : ℝ) 1, x + t • g x ∉ S) ∧ x + g x ∈ K := by
    by_cases h2 : ∃ p ∈ S, dist x p < r
    · -- near the point `p`
      obtain ⟨p, hp, hxp⟩ := h2
      have hxp0 : x ≠ p := fun h => hx (h ▸ hp)
      have h3 : 0 < dist x p := dist_pos.2 hxp0
      have h4 : g x = χ p x • push p r x := by
        have h5 : ‖x‖ ≤ R := by
          have := norm_le_norm_add_norm_sub' x p
          rw [← dist_eq_norm] at this
          linarith [hRS p hp]
        simp only [g]
        rw [χ₀.one_of_mem_closedBall (mem_closedBall_zero_iff.2 h5), sub_self, zero_smul, add_zero]
        refine Finset.sum_eq_single p (fun q hq hqp => ?_) fun h => absurd hp h
        rw [(χ q).zero_of_le_dist, zero_smul]
        change r ≤ dist x q
        linarith [hrS q hq p hp hqp, dist_triangle_left q p x]
      have h5 {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : dist x p ≤ dist (x + t • g x) p ∧
          dist (x + t • g x) p ≤ r ∧ dist (x + t • g x) p =
            (1 - t * χ p x) * dist x p + t * χ p x * r := by
        have h6 : t * χ p x ∈ Icc (0 : ℝ) 1 := ⟨mul_nonneg ht.1 (χ p).nonneg,
          (mul_le_of_le_one_right ht.1 (χ p).le_one).trans ht.2⟩
        have h7 : dist (x + t • g x) p = (1 - t * χ p x) * dist x p + t * χ p x * r := by
          rw [h4, smul_smul, dist_eq_norm, dist_eq_norm]
          exact norm_add_smul_push hxp0 hr.le h6
        refine ⟨?_, ?_, h7⟩ <;> rw [h7] <;> nlinarith [h6.1, h6.2]
      refine ⟨fun t ht h => ?_, ?_⟩
      · obtain ⟨h6, h7, -⟩ := h5 ht
        by_cases h8 : x + t • g x = p
        · rw [h8, dist_self] at h6
          linarith
        · linarith [hrS _ h p hp h8]
      · obtain ⟨h6, h7, h8⟩ := h5 (right_mem_Icc.2 zero_le_one)
        rw [one_smul] at h6 h7 h8
        refine ⟨mem_closedBall_zero_iff.2 ?_, mem_iInter₂.2 fun q hq => ?_⟩
        · have := norm_le_norm_add_norm_sub' (x + g x) p
          rw [← dist_eq_norm] at this
          linarith [hRS p hp]
        · change r / 2 ≤ dist (x + g x) q
          obtain rfl | hqp := eq_or_ne q p
          · obtain h9 | h9 := le_or_gt (dist x q) (r / 2)
            · rw [h8, (χ q).one_of_mem_closedBall h9]
              linarith
            · linarith
          · linarith [hrS q hq p hp hqp, dist_triangle_left q p (x + g x)]
    · -- far from the points
      push Not at h2
      have h3 : g x = (1 - χ₀ x) • push 0 R x := by
        simp only [g]
        rw [Finset.sum_eq_zero fun q hq => ?_, zero_add]
        rw [(χ q).zero_of_le_dist (h2 q hq), zero_smul]
      obtain h4 | h4 := le_or_gt ‖x‖ R
      · have h5 : g x = 0 := by
          rw [h3, χ₀.one_of_mem_closedBall (mem_closedBall_zero_iff.2 h4), sub_self, zero_smul]
        simp only [h5, smul_zero, add_zero]
        exact ⟨fun _ _ => hx, mem_closedBall_zero_iff.2 (by linarith),
          mem_iInter₂.2 fun q hq => (half_le_self hr.le).trans (h2 q hq)⟩
      · have hx0 : x ≠ 0 := norm_pos_iff.1 (hR.trans h4)
        have h5 {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : R ≤ ‖x + t • g x‖ ∧ ‖x + t • g x‖ =
            (1 - t * (1 - χ₀ x)) * ‖x‖ + t * (1 - χ₀ x) * R := by
          have h6 : t * (1 - χ₀ x) ∈ Icc (0 : ℝ) 1 := ⟨mul_nonneg ht.1 (sub_nonneg.2 χ₀.le_one),
            (mul_le_of_le_one_right ht.1 (sub_le_self 1 χ₀.nonneg)).trans ht.2⟩
          have h7 := norm_add_smul_push hx0 hR.le h6
          rw [sub_zero, sub_zero, ← smul_smul, ← h3] at h7
          refine ⟨?_, h7⟩
          rw [h7]
          nlinarith [h6.1, h6.2]
        refine ⟨fun t ht h => by linarith [(h5 ht).1, hRS _ h], ?_⟩
        obtain ⟨h6, h7⟩ := h5 (right_mem_Icc.2 zero_le_one)
        rw [one_smul] at h6 h7
        refine ⟨mem_closedBall_zero_iff.2 ?_, mem_iInter₂.2 fun q hq => ?_⟩
        · obtain h8 | h8 := le_or_gt (2 * R) ‖x‖
          · rw [h7, χ₀.zero_of_le_dist (by rwa [dist_zero_right])]
            linarith
          · rw [h7]
            nlinarith [χ₀.nonneg (x := x), χ₀.le_one (x := x)]
        · change r / 2 ≤ dist (x + g x) q
          have := norm_le_norm_add_norm_sub' (x + g x) q
          rw [← dist_eq_norm] at this
          linarith [hRS q hq]
  let Φ (p : ℝ × V) : V := p.2 + p.1 • g p.2
  have hΦ : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, V)) 𝓘(ℝ, V) ∞ Φ (univ ×ˢ (S : Set V)ᶜ) :=
    contMDiffOn_snd.add (contMDiffOn_fst.smul (hg.contMDiffOn.comp contMDiffOn_snd
      fun _ hp => hp.2))
  refine ⟨fun x => x + g x, K, (SmoothHomotopicOn.of_contMDiffOn S.isClosed.isOpen_compl hΦ
    fun p hp => (h1 p.2 hp.2).1 p.1 hp.1).congr (fun x _ => ?_) fun x _ => ?_, hK, hKS,
      fun x hx => (h1 x hx).2⟩
  · simp [Φ]
  · simp [Φ]

/-- **The cohomology of the complement of finitely many points** in a vector space has finite
dimension, in all degrees. This complement is not compact. -/
theorem finiteDimensional_deRham_compl_finset [NormedSpace ℝ F] {𝕜 : Type*} [RCLike 𝕜]
    [NormedSpace 𝕜 F] [IsScalarTower ℝ 𝕜 F] [FiniteDimensional 𝕜 F] (S : Finset V) (n : ℕ) :
    FiniteDimensional 𝕜 (DeRhamCohomologyOn 𝓘(ℝ, V) F n 𝕜 S.isClosed.isOpen_compl) :=
  let ⟨_, _, h, hK, hKS, hf⟩ := exists_smoothHomotopicOn_compl_finset S
  DeRhamCohomologyOn.finiteDimensional_of_smoothHomotopicOn h _ hK hKS hf

/-- The same for compact supports. -/
example [InnerProductSpace ℝ F] {𝕜 : Type*} [RCLike 𝕜] [InnerProductSpace 𝕜 F] [IsScalarTower ℝ 𝕜 F]
    [FiniteDimensional 𝕜 F] (S : Finset V) (n : ℕ) :
    FiniteDimensional 𝕜 (DeRhamCohomologyCompact 𝓘(ℝ, V) F n 𝕜 (S : Set V)ᶜ) :=
  let ⟨_, _, h, hK, hKS, hf⟩ := exists_smoothHomotopicOn_compl_finset S
  DeRhamCohomologyCompact.finiteDimensional_of_smoothHomotopicOn
    ((vectorSpaceOrientation V).isOrientationOn.mono (subset_univ _) S.isClosed.isOpen_compl)
    h hK hKS hf

/-- The product of a vector space `V` with a compact manifold `N` has finite-dimensional cohomology:
the homotopy is `(v, x) ↦ ((1 - t) v, x)`. -/
example {E H N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [TopologicalSpace N] [ChartedSpace H N]
    [IsManifold I ∞ N] [BoundarylessManifold I N] [T2Space N] [CompactSpace N] (n : ℕ) :
    FiniteDimensional ℝ (DeRhamCohomology (𝓘(ℝ, V).prod I) (V × N) ℝ n ℝ) :=
  DeRhamCohomology.finiteDimensional_of_homotopy ℝ n ℝ
    (Φ := fun p : ℝ × V × N => ((1 - p.1) • p.2.1, p.2.2))
    (((contMDiff_const.sub contMDiff_fst).smul (contMDiff_fst.comp contMDiff_snd)).prodMk
      (contMDiff_snd.comp contMDiff_snd)) (fun x => by simp)
    ((isCompact_singleton (x := (0 : V))).prod isCompact_univ) fun x => by simp

/-! ### Closed range on a spherical shell -/

/-- The homotopy that contracts the shell `a < ‖x‖ < b` to the shell around the sphere of radius
`m = (a + b) / 2` with half the thickness. -/
private theorem isLocalDiffeoHomotopyOn_shell {m : ℝ} (hm : 0 < m) : IsLocalDiffeoHomotopyOn 𝓘(ℝ, V)
    𝓘(ℝ, V) (fun p : ℝ × V => p.2 + (p.1 / 2) • push 0 m p.2) {0}ᶜ univ where
  isOpen_source := isOpen_compl_singleton
  isOpen_target := isOpen_univ
  exists_contMDiffOn := by
    have h : ContDiffOn ℝ 2 (push (0 : V) m) {0}ᶜ := fun x hx =>
      ((contDiffAt_push hx m).of_le (by simp)).contDiffWithinAt
    exact ⟨univ ×ˢ {0}ᶜ, isOpen_univ.prod isOpen_compl_singleton, prod_mono_left (subset_univ _),
      contMDiffOn_snd.add
        (((contDiff_id.div_const 2).contMDiff.comp_contMDiffOn contMDiffOn_fst).smul
          (h.contMDiffOn.comp contMDiffOn_snd fun _ hp => hp.2))⟩
  mapsTo := mapsTo_univ _ _
  bijective t ht x hx := by
    have hx0 : x ≠ 0 := hx
    dsimp only
    generalize hst : t / 2 = s
    have hs : s ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hs1 : 0 < 1 - s := by linarith [ht.2]
    have h1 (y : V) (hy : y ≠ 0) : ‖y + s • push 0 m y‖ = (1 - s) * ‖y‖ + s * m := by
      have h := norm_add_smul_push hy hm.le hs
      rwa [sub_zero, sub_zero] at h
    have h2 (y : V) (hy : y ≠ 0) : 0 < (1 - s) * ‖y‖ + s * m :=
      add_pos_of_pos_of_nonneg (mul_pos hs1 (norm_pos_iff.2 hy)) (mul_nonneg hs.1 hm.le)
    -- the inverse map
    let G (y : V) : V := ((1 - s * m * ‖y‖⁻¹) / (1 - s)) • y
    have h3 (y : V) (hy : y ≠ 0) : G (y + s • push 0 m y) = y := by
      have h4 : y + s • push 0 m y = (((1 - s) * ‖y‖ + s * m) / ‖y‖) • y := by
        have h5 : ((1 - s) * ‖y‖ + s * m) / ‖y‖ = 1 + s * (m / ‖y‖ - 1) := by
          have := norm_ne_zero_iff.2 hy
          field_simp
          ring
        rw [h5, push, sub_zero, add_smul, one_smul, smul_smul]
      have h6 := norm_ne_zero_iff.2 hy
      have h7 := (h2 y hy).ne'
      simp only [G]
      rw [h1 y hy, h4, smul_smul]
      convert one_smul ℝ y using 2
      field_simp
      ring
    have h4 : HasFDerivAt (fun y => y + s • push 0 m y) _ x := (differentiableAt_id.add
      (((contDiffAt_push hx0 m).differentiableAt (by simp)).const_smul s)).hasFDerivAt
    have h5 : x + s • push 0 m x ≠ 0 := norm_pos_iff.1 ((h1 x hx0).symm ▸ h2 x hx0)
    have h6 : DifferentiableAt ℝ G (x + s • push 0 m x) := by
      have h7 : DifferentiableAt ℝ (fun y : V => ‖y‖⁻¹) (x + s • push 0 m x) :=
        (differentiableAt_id.norm ℝ h5).inv (norm_ne_zero_iff.2 h5)
      exact DifferentiableAt.smul (by fun_prop) differentiableAt_id
    have h9 : (G ∘ fun y => y + s • push 0 m y) =ᶠ[𝓝 x] id :=
      (isOpen_compl_singleton.eventually_mem hx0).mono h3
    have h7 := (h6.hasFDerivAt.comp x h4).unique ((hasFDerivAt_id x).congr_of_eventuallyEq h9)
    rw [h4.hasMFDerivAt.mfderiv]
    have h8 : Function.Injective (fderiv ℝ (fun y => y + s • push 0 m y) x) :=
      Function.LeftInverse.injective (g := fderiv ℝ G (x + s • push 0 m x)) fun v =>
        DFunLike.congr_fun h7 v
    exact ⟨h8, LinearMap.surjective_of_injective (f := (fderiv ℝ _ x).toLinearMap) h8⟩

/-- **Closed range on a spherical shell**: on `L²` of the open set `a < ‖x‖ < b` in a Euclidean
space, with `0 < a < b`, the exterior derivative has closed range in all degrees. There is no
condition at the boundary, and the shell is not convex. -/
theorem isClosed_range_extDeriv_shell [MeasurableSpace V] [BorelSpace V] [InnerProductSpace ℝ F]
    (𝕜 : Type*) [RCLike 𝕜] [InnerProductSpace 𝕜 F] [IsScalarTower ℝ 𝕜 F] [FiniteDimensional 𝕜 F]
    {a b : ℝ} (ha : 0 < a) (hab : a < b) (n : ℕ) : _root_.IsClosed (Set.range
      (LpForm.extDeriv 𝓘(ℝ, V) F n 2 (volume.restrict {x : V | ‖x‖ ∈ Ioo a b})
        {x : V | ‖x‖ ∈ Ioo a b} 𝕜)) := by
  have := FiniteDimensional.completeSpace 𝕜 F
  have hO : IsOpen {x : V | ‖x‖ ∈ Ioo a b} := isOpen_Ioo.preimage continuous_norm
  have hOc : closure {x : V | ‖x‖ ∈ Ioo a b} ⊆ {x : V | ‖x‖ ∈ Icc a b} :=
    closure_minimal (fun x hx => Ioo_subset_Icc_self hx) (isClosed_Icc.preimage continuous_norm)
  have hm : 0 < (a + b) / 2 := by linarith
  have h1 {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {x : V} (hx : ‖x‖ ∈ Icc a b) :
      ‖x + (t / 2) • push 0 ((a + b) / 2) x‖ = (1 - t / 2) * ‖x‖ + t / 2 * ((a + b) / 2) := by
    have h := norm_add_smul_push (norm_pos_iff.1 (ha.trans_le hx.1)) hm.le
      (s := t / 2) ⟨by linarith [ht.1], by linarith [ht.2]⟩
    rwa [sub_zero, sub_zero] at h
  refine (isLocalDiffeoHomotopyOn_shell (V := V) hm).isClosed_range_extDeriv
    (isLocallyHaarOn_univ_of_isAddHaar volume) hO ((isCompact_closedBall 0 b).of_isClosed_subset
      isClosed_closure fun x hx => mem_closedBall_zero_iff.2 (hOc hx).2)
    (fun x hx => norm_pos_iff.1 (ha.trans_le (hOc hx).1)) (fun x _ => by simp) (fun p hp => ?_)
    (fun x hx => ?_) n
  · have h2 : ‖p.2‖ ∈ Ioo a b := hp.2
    change ‖p.2 + (p.1 / 2) • push 0 ((a + b) / 2) p.2‖ ∈ Ioo a b
    rw [h1 hp.1 (Ioo_subset_Icc_self h2)]
    exact ⟨by nlinarith [hp.1.1, hp.1.2, h2.1], by nlinarith [hp.1.1, hp.1.2, h2.2]⟩
  · change ‖x + ((1 : ℝ) / 2) • push 0 ((a + b) / 2) x‖ ∈ Ioo a b
    rw [h1 (right_mem_Icc.2 zero_le_one) (hOc hx)]
    exact ⟨by linarith [(hOc hx).1], by linarith [(hOc hx).2]⟩

end push

/-! ### Poincaré's inequality on a ball -/

section poincare

variable [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- The contraction `Φ_t(x) = (1 - t / 2) x`. -/
private theorem isLocalDiffeoHomotopyOn_ball : IsLocalDiffeoHomotopyOn 𝓘(ℝ, V) 𝓘(ℝ, V)
    (fun p : ℝ × V => (1 - p.1 / 2) • p.2) univ univ where
  isOpen_source := isOpen_univ
  isOpen_target := isOpen_univ
  exists_contMDiffOn := ⟨univ, isOpen_univ, subset_univ _, by
    have h : ContDiff ℝ 2 fun p : ℝ × V => (1 - p.1 / 2) • p.2 := by fun_prop
    exact (h.contMDiff.comp (contMDiff_fst.prodMk_space contMDiff_snd)).contMDiffOn⟩
  mapsTo := mapsTo_univ _ _
  bijective t ht x _ := by
    have h : HasFDerivAt (fun x : V => (1 - t / 2) • x)
        ((1 - t / 2) • ContinuousLinearMap.id ℝ V) x :=
      ((1 - t / 2) • ContinuousLinearMap.id ℝ V).hasFDerivAt
    rw [h.hasMFDerivAt.mfderiv]
    exact (LinearEquiv.smulOfNeZero ℝ V (1 - t / 2) (by linarith [ht.2])).bijective

/-- It maps a ball to itself, and at the time 1 the closed ball to the open ball. -/
private theorem smul_mem_ball {r t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {x : V}
    (hx : ‖x‖ < r ∨ (0 < r ∧ 0 < t ∧ ‖x‖ ≤ r)) : (1 - t / 2) • x ∈ ball (0 : V) r := by
  rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (by linarith [ht.2])]
  rcases hx with hx | ⟨hr, h0, hx⟩
  · nlinarith [norm_nonneg x, ht.1]
  · nlinarith [norm_nonneg x, ht.2]

variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

variable (V F) in
/-- **Poincaré's inequality on a ball** in a Euclidean space. -/
theorem exists_eLpNorm_sub_const_le_ball {r : ℝ} (hr : 0 < r) :
    ∃ C : ℝ≥0, ∀ (f : ∀ x : V, TangentSpace 𝓘(ℝ, V) x [⋀^Fin 0]→L[ℝ] F)
        (η : ∀ x : V, TangentSpace 𝓘(ℝ, V) x [⋀^Fin 1]→L[ℝ] F),
        LocMemLpFormOn 𝓘(ℝ, V) f 2 volume (ball 0 r) → MHasWeakExtDeriv 𝓘(ℝ, V) (ball 0 r) f η →
        MemLpForm 𝓘(ℝ, V) η 2 (volume.restrict (ball 0 r)) →
        ∃ c : F, eLpNorm (fun x => formNorm (f x - mzeroForm 𝓘(ℝ, V) (fun _ => c) x)) 2
            (volume.restrict (ball 0 r)) ≤
          C * eLpNorm (fun x => formNorm (η x)) 2 (volume.restrict (ball 0 r)) := by
  have hcl : closure (ball (0 : V) r) = closedBall 0 r := closure_ball 0 hr.ne'
  exact isLocalDiffeoHomotopyOn_ball.exists_eLpNorm_sub_const_le
    (isLocallyHaarOn_univ_of_isAddHaar volume) isOpen_ball (convex_ball 0 r).isPreconnected
    (hcl ▸ isCompact_closedBall 0 r) (subset_univ _) (fun x _ => by simp)
    (fun p hp => smul_mem_ball hp.1 (.inl (mem_ball_zero_iff.1 hp.2))) fun x hx =>
      smul_mem_ball (right_mem_Icc.2 zero_le_one)
        (.inr ⟨hr, one_pos, mem_closedBall_zero_iff.1 (hcl ▸ hx)⟩)

variable (V F) in
/-- **The cohomology of a ball in `L²`**: every closed form of positive degree in `L²` of a ball has
a primitive in `L²`, with a bound. There is no condition at the boundary. -/
theorem exists_primitive_eLpNorm_le_ball {r : ℝ} (hr : 0 < r) (n : ℕ) :
    ∃ C : ℝ≥0, ∀ u : ∀ x : V, TangentSpace 𝓘(ℝ, V) x [⋀^Fin (n + 1)]→L[ℝ] F,
      MemLpForm 𝓘(ℝ, V) u 2 (volume.restrict (ball 0 r)) →
      MHasWeakExtDeriv 𝓘(ℝ, V) (ball 0 r) u (fun _ => 0) →
      ∃ v : ∀ x : V, TangentSpace 𝓘(ℝ, V) x [⋀^Fin n]→L[ℝ] F,
        MemLpForm 𝓘(ℝ, V) v 2 (volume.restrict (ball 0 r)) ∧
        MHasWeakExtDeriv 𝓘(ℝ, V) (ball 0 r) v u ∧
        eLpNorm (fun x => formNorm (v x)) 2 (volume.restrict (ball 0 r)) ≤
          C * eLpNorm (fun x => formNorm (u x)) 2 (volume.restrict (ball 0 r)) := by
  have hcl : closure (ball (0 : V) r) = closedBall 0 r := closure_ball 0 hr.ne'
  have hμ := isLocallyHaarOn_univ_of_isAddHaar (volume : Measure V)
  have := FiniteDimensional.completeSpace ℝ F
  obtain ⟨C, hC⟩ := (isLocalDiffeoHomotopyOn_ball (V := V)).exists_primitive_eLpNorm_le (F := F)
    (𝕜 := ℝ) hμ (isOpen_ball (x := (0 : V)) (ε := r)) (hcl ▸ isCompact_closedBall 0 r)
    (subset_univ _) (fun x _ => by simp)
    (fun p hp => smul_mem_ball hp.1 (.inl (mem_ball_zero_iff.1 hp.2))) (fun x hx =>
      smul_mem_ball (right_mem_Icc.2 zero_le_one)
        (.inr ⟨hr, one_pos, mem_closedBall_zero_iff.1 (hcl ▸ hx)⟩)) n
  refine ⟨C, fun u hu hdu => hC u ?_ hu⟩
  -- the ball is convex, so `u` has a primitive locally in `L²`
  refine ⟨fun K hK _ => hu.mono_measure (Measure.restrict_mono_set _ hK), ?_⟩
  have h1 : (OpenPartialHomeomorph.refl V).source ∩ OpenPartialHomeomorph.refl V ⁻¹' ball 0 r =
    ball 0 r := univ_inter _
  have h2 := LpForm.exists_mhasWeakExtDeriv_of_convex (u := u) ℝ hμ IsSmoothChart.refl
    (isOpen_ball (x := (0 : V)) (ε := r)) (convex_ball 0 r) (subset_univ _)
  rw [h1] at h2
  exact h2 (fun K hK _ => hu.mono_measure (Measure.restrict_mono_set _ hK)) hdu

end poincare

/-! ### The plane -/

/-- **The plane without `m` points**: `H¹` has dimension `m`. -/
theorem finrank_deRham_plane_compl_finset (S : Finset ℂ) :
    finrank ℝ (DeRhamCohomologyOn 𝓘(ℝ, ℂ) ℝ 1 ℝ S.isClosed.isOpen_compl) = S.card := by
  have h : finrank ℝ ℂ = 2 := Complex.finrank_real_complex
  rw [finrank_deRham_compl_finset h.ge h.symm, finrank_self, mul_one]

/-- **The plane without the integers**: `H¹` has infinite dimension. -/
theorem not_finiteDimensional_deRham_plane_compl_int : ¬FiniteDimensional ℝ
    (DeRhamCohomologyOn 𝓘(ℝ, ℂ) ℝ 1 ℝ Complex.isClosed_range_intCast.isOpen_compl) := by
  have h : finrank ℝ ℂ = 2 := Complex.finrank_real_complex
  exact not_finiteDimensional_deRham_compl h.ge h.symm Complex.isClosed_range_intCast
    Complex.isClosedEmbedding_intCast.isEmbedding.isDiscrete_range
      (infinite_range_of_injective Int.cast_injective)

/-- So the hypothesis of the theorem on finite type cannot be omitted, and it is not satisfied for
the plane without the integers: the identity is not homotopic to a map with values in a compact
subset. -/
theorem not_exists_smoothHomotopicOn_plane_compl_int :
    ¬∃ (f : ℂ → ℂ) (K : Set ℂ), SmoothHomotopicOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) id f
      (range ((↑) : ℤ → ℂ))ᶜ (range ((↑) : ℤ → ℂ))ᶜ ∧ IsCompact K ∧
        K ⊆ (range ((↑) : ℤ → ℂ))ᶜ ∧ MapsTo f (range ((↑) : ℤ → ℂ))ᶜ K :=
  fun ⟨_, _, h, hK, hKS, hf⟩ => not_finiteDimensional_deRham_plane_compl_int
    (DeRhamCohomologyOn.finiteDimensional_of_smoothHomotopicOn h _ hK hKS hf)

end HodgeExamples
