/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Hodge.DeRhamExamples
import Geomlib.Hodge.PoincareDuality
import Geomlib.Manifold.Star.Sphere
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Examples for Poincaré duality

* `HodgeExamples.subsingleton_deRhamCompact`, `HodgeExamples.finrank_deRhamCompact`: the cohomology
  with compact supports of a vector space.
* `HodgeExamples.finrank_deRham_compl_zero`: the cohomology in degree `d - 1` of the complement of a
  point in a vector space of dimension `d ≥ 2` has the dimension of `F`. The proof uses the duality:
  the cohomology with compact supports in degree 1 is given by the forms `d(χ c)`, where `χ` is `1`
  near the point (`HodgeExamples.bijective_bumpClass`).
* `HodgeExamples.exists_closed_not_exact_compl_zero`: on this complement there is a closed form that
  is not exact, found by its pairing with `d(χ)`.
* `HodgeExamples.finrank_deRham_punctured_plane`: all dimensions for the punctured plane, and
  `HodgeExamples.exists_eq_smul_angularForm_add`: a closed form on the punctured plane is a multiple
  of the angular form plus an exact form.
* `HodgeExamples.oneWedge_apply_eq_formInner_hodgeStar`: **the sign** in `⟨ω, *ψ⟩ vol = ± ω ∧ ψ` for
  `ω` of degree 1, and `HodgeExamples.formInner_hodgeStar_eq_neg_oneWedge`: it is `-1` on a surface.
* `HodgeExamples.finrank_deRham_torus_two`: `H²` of the torus has dimension 1.
* `HodgeExamples.finrank_deRham_sphere`: **the cohomology of the sphere of dimension `n ≥ 1`** has
  dimension 1 in the degrees 0 and `n` and is zero in the others. In the other degrees every closed
  form is exact: `HodgeExamples.exists_mextDeriv_eq_sphere`. The argument is in
  `HodgeExamples.subsingleton_deRham_of_compl_singleton`: near a point `p` a closed form is `dβ`,
  and the difference with `d(χ β)` has compact support in the complement of `p`, a vector space.
* `HodgeExamples.poincareDuality_self_eq_zero`: with real coefficients the self-intersection in an
  odd middle degree is zero.
-/

open Set Filter Module Bundle MeasureTheory
open scoped Manifold Topology ManifoldOrientation
open MetricExamples

local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)
local notation "𝓣" => ModelWithCorners.prod (𝓡 1) (𝓡 1)

namespace HodgeExamples

/-! ### The sign of the pairing -/

section sign

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {k : ℕ}

/-- **The sign of the pairing** for a form `ℓ` of degree 1 and a form `ψ` of degree `k` on an
oriented Euclidean space of dimension `k + 1`: `ℓ ∧ ψ = (-1)^k ⟨ℓ, *ψ⟩ vol`. The form `ℓ` is written
as `ℓ ∧ 1` here. -/
theorem oneWedge_apply_eq_formInner_hodgeStar [Fact (finrank ℝ V = k + 1)]
    (o : Orientation ℝ V (Fin (k + 1))) (h : 0 + 1 + k = k + 1) (ℓ : V →L[ℝ] ℝ)
    (ψ : V [⋀^Fin k]→L[ℝ] ℝ) (w : Fin (k + 1) → V) :
    ContinuousAlternatingMap.oneWedge ℓ ψ w = (-1) ^ k * formInner ℝ
      (ContinuousAlternatingMap.oneWedge ℓ (.constOfIsEmpty ℝ V (Fin 0) 1)) (hodgeStar o h ψ) *
        volForm o w := by
  rw [formInner_oneWedge_hodgeStar o h (zero_add _), formInner_of_isEmpty, ← mul_assoc,
    ← mul_pow, eq_volForm_smul o (zero_add _) (ContinuousAlternatingMap.oneWedge ℓ ψ) w]
  simp [mul_comm]

/-- **On an oriented surface the pairing of `Geomlib.Hodge.PoincareDuality` in degree 1 is minus the
wedge product**: `⟨ℓ, *ψ⟩ = -(ℓ ∧ ψ)(b₀, b₁)` for every positive orthonormal basis `b`. -/
theorem formInner_hodgeStar_eq_neg_oneWedge [Fact (finrank ℝ V = 1 + 1)]
    {o : Orientation ℝ V (Fin (1 + 1))} (b : OrthonormalBasis (Fin (1 + 1)) ℝ V)
    (hb : b.toBasis.orientation = o) (ℓ : V →L[ℝ] ℝ) (ψ : V [⋀^Fin 1]→L[ℝ] ℝ) :
    formInner ℝ (ContinuousAlternatingMap.oneWedge ℓ (.constOfIsEmpty ℝ V (Fin 0) 1))
      (hodgeStar o rfl ψ) = -ContinuousAlternatingMap.oneWedge ℓ ψ b := by
  rw [oneWedge_apply_eq_formInner_hodgeStar o rfl, volForm_apply_of_orientation_eq b hb]
  simp

end sign

section vectorSpace

variable (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℝ F] (𝕜 : Type*) [RCLike 𝕜]
  [InnerProductSpace 𝕜 F] [IsScalarTower ℝ 𝕜 F] [FiniteDimensional 𝕜 F]

/-- An orientation of the vector space `V`. -/
noncomputable def vectorSpaceOrientation : ManifoldOrientation 𝓘(ℝ, V) V :=
  .const (finBasis ℝ V).orientation

/-! ### Vector spaces -/

/-- **The cohomology with compact supports of a vector space** is zero in the degrees below the
dimension: a closed form with compact support is `dα` for a form `α` with compact support. -/
theorem subsingleton_deRhamCompact {l : ℕ} (h : l < finrank ℝ V) :
    Subsingleton (DeRhamCohomologyCompact 𝓘(ℝ, V) F l 𝕜 (univ : Set V)) := by
  borelize V
  have := FiniteDimensional.completeSpace 𝕜 F
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt h
  exact (DeRhamCohomologyOn.subsingleton_iff_compact (k := k + 1)
    (vectorSpaceOrientation V).isOrientationOn (by omega)).1
      (DeRhamCohomology.subsingleton_vectorSpace V F k 𝕜)

/-- In the degree of the dimension it has the dimension of `F`. -/
theorem finrank_deRhamCompact :
    finrank 𝕜 (DeRhamCohomologyCompact 𝓘(ℝ, V) F (finrank ℝ V) 𝕜 (univ : Set V)) = finrank 𝕜 F := by
  borelize V
  have := FiniteDimensional.completeSpace 𝕜 F
  exact DeRhamCohomologyCompact.finrank_top (vectorSpaceOrientation V).isOrientationOn
    isPreconnected_univ univ_nonempty

/-! ### The complement of a point -/

variable {V F 𝕜}

omit [FiniteDimensional ℝ V] in
/-- A function `α` with compact support is zero near the point `0` if it is zero at this point and
if `dα` is zero near it. -/
theorem isTestForm_compl_zero
    {α : ∀ x : V, TangentSpace 𝓘(ℝ, V) x [⋀^Fin 0]→L[ℝ] F}
    (hα : IsTestForm 𝓘(ℝ, V) univ α) (h : IsTestForm 𝓘(ℝ, V) {0}ᶜ (mextDeriv 𝓘(ℝ, V) α))
    (h0 : α 0 0 = 0) : IsTestForm 𝓘(ℝ, V) {0}ᶜ α := by
  refine ⟨hα.contMDiffFormOn, hα.hasCompactFormSupport, fun x hx hx0 => ?_⟩
  obtain rfl : x = 0 := hx0
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1 (isClosed_formSupport
    (mextDeriv 𝓘(ℝ, V) α)).isOpen_compl 0 fun h1 => h.formSupport_subset h1 rfl
  obtain ⟨c, hc⟩ := DeRhamCohomologyOn.exists_eq_const (𝕜 := ℝ) (hO := Metric.isOpen_ball)
    (convex_ball (0 : V) r).isPreconnected (ω := α) ⟨hα.contMDiffFormOn.mono (subset_univ _),
      fun y hy => eq_zero_of_notMem_formSupport (hb hy)⟩
  have h1 : c = 0 := (DFunLike.congr_fun (hc 0 (Metric.mem_ball_self hr)) 0).symm.trans h0
  refine (formSupport_subset_iff Metric.isOpen_ball.isClosed_compl).2 (fun y hy => ?_) hx
    (Metric.mem_ball_self hr)
  rw [hc y (not_not.1 hy), h1]
  rfl

/-- A smooth function with compact support that is `1` near the point `0`. -/
noncomputable def bumpZero : ContDiffBump (0 : V) := ⟨1, 2, by norm_num, by norm_num⟩

/-- The function `χ c`, where `χ` is `1` near the point `0`. -/
noncomputable def bumpForm (c : F) : ∀ x : V, TangentSpace 𝓘(ℝ, V) x [⋀^Fin 0]→L[ℝ] F :=
  mzeroForm 𝓘(ℝ, V) fun x => (bumpZero : ContDiffBump (0 : V)) x • c

theorem bumpForm_zero_apply (c : F) : bumpForm (V := V) c 0 0 = c := by
  change (bumpZero : ContDiffBump (0 : V)) 0 • c = c
  rw [bumpZero.one_of_mem_closedBall (Metric.mem_closedBall_self zero_le_one), one_smul]

theorem isTestForm_bumpForm (c : F) : IsTestForm 𝓘(ℝ, V) univ (bumpForm (V := V) c) := by
  have h1 : ContMDiffFormOn 𝓘(ℝ, V) ∞ (bumpForm (V := V) c) univ :=
    (contMDiffFormOn_mzeroForm_iff isOpen_univ le_rfl).2
      ((bumpZero.contDiff.smul contDiff_const).contMDiff.contMDiffOn)
  refine h1.isTestForm isOpen_univ (isCompact_closedBall (0 : V) 2) (subset_univ _) fun x hx => ?_
  have h2 : (bumpZero : ContDiffBump (0 : V)) x = 0 := bumpZero.zero_of_le_dist (by
    rw [Metric.mem_closedBall, not_le] at hx
    exact hx.le)
  ext v
  change (bumpZero : ContDiffBump (0 : V)) x • c = 0
  rw [h2, zero_smul]

/-- The derivative of `χ c` has compact support in the complement of the point `0`. -/
theorem isTestForm_mextDeriv_bumpForm (c : F) :
    IsTestForm 𝓘(ℝ, V) {0}ᶜ (mextDeriv 𝓘(ℝ, V) (bumpForm (V := V) c)) := by
  refine ⟨(isTestForm_bumpForm c).mextDeriv.contMDiffFormOn,
    (isTestForm_bumpForm c).mextDeriv.hasCompactFormSupport, fun x hx hx0 => ?_⟩
  obtain rfl : x = 0 := hx0
  refine (formSupport_subset_iff Metric.isOpen_ball.isClosed_compl).2 (fun y hy => ?_) hx
    (Metric.mem_ball_self one_pos)
  have h1 : ∀ᶠ z in 𝓝 y, bumpForm (V := V) c z = mzeroForm 𝓘(ℝ, V) (fun _ => c) z := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (not_not.1 hy)] with z hz
    ext v
    change (bumpZero : ContDiffBump (0 : V)) z • c = c
    rw [bumpZero.one_of_mem_closedBall (Metric.ball_subset_closedBall hz), one_smul]
  rw [mextDeriv_congr h1, mextDeriv_mzeroForm]
  ext v
  exact DFunLike.congr_fun (mfderiv_const (I := 𝓘(ℝ, V)) (I' := 𝓘(ℝ, F)) (c := c) (x := y)) (v 0)

theorem bumpForm_add (c c' : F) :
    bumpForm (V := V) (c + c') = fun x => bumpForm c x + bumpForm c' x :=
  funext fun x => ContinuousAlternatingMap.ext fun _ =>
    smul_add ((bumpZero : ContDiffBump (0 : V)) x) c c'

omit [FiniteDimensional 𝕜 F] in
theorem bumpForm_smul (a : 𝕜) (c : F) : bumpForm (V := V) (a • c) = fun x => a • bumpForm c x :=
  funext fun x => ContinuousAlternatingMap.ext fun _ =>
    smul_comm ((bumpZero : ContDiffBump (0 : V)) x) a c

variable (V F 𝕜) in
/-- The class of `d(χ c)` in the cohomology with compact supports of the complement of the point
`0`. -/
noncomputable def bumpClass : F →ₗ[𝕜] DeRhamCohomologyCompact 𝓘(ℝ, V) F 1 𝕜 ({0}ᶜ : Set V) :=
  DeRhamCohomologyCompact.mk ∘ₗ
    { toFun := fun c => ⟨mextDeriv 𝓘(ℝ, V) (bumpForm c), isTestForm_mextDeriv_bumpForm c,
        funext fun _ => mextDeriv_mextDeriv (isTestForm_bumpForm c).contMDiffFormOn isOpen_univ
          (by simp) trivial⟩
      map_add' := fun c c' => Subtype.ext <| funext fun x => by
        have h (c : F) := (isTestForm_bumpForm (V := V) c).contMDiffFormOn.mdifferentiableFormAt
          isOpen_univ (by simp) (mem_univ x)
        dsimp only
        rw [bumpForm_add]
        exact mextDeriv_add (h c) (h c')
      map_smul' := fun a c => Subtype.ext <| funext fun x => by
        dsimp only
        rw [bumpForm_smul]
        exact mextDeriv_const_smul a }

omit [FiniteDimensional ℝ V] in
private theorem mextDeriv_sub_of_isTestForm {n : ℕ}
    {α β : ∀ x : V, TangentSpace 𝓘(ℝ, V) x [⋀^Fin n]→L[ℝ] F} (hα : IsTestForm 𝓘(ℝ, V) univ α)
    (hβ : IsTestForm 𝓘(ℝ, V) univ β) (x : V) : mextDeriv 𝓘(ℝ, V) (fun x => α x - β x) x =
      mextDeriv 𝓘(ℝ, V) α x - mextDeriv 𝓘(ℝ, V) β x := by
  have h := mextDeriv_add ((hα.sub hβ).contMDiffFormOn.mdifferentiableFormAt isOpen_univ (by simp)
    (mem_univ x)) (hβ.contMDiffFormOn.mdifferentiableFormAt isOpen_univ (by simp) (mem_univ x))
  simp only [sub_add_cancel] at h
  exact eq_sub_of_add_eq h.symm

/-- For `dim V ≥ 2` every closed form of degree 1 with compact support in the complement of a point
is `d(χ c)`, up to the derivative of a function with compact support in this complement; and the
vector `c` is unique. -/
theorem bijective_bumpClass (hd : 2 ≤ finrank ℝ V) : Function.Bijective (bumpClass V F 𝕜) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro c hc
    obtain ⟨β, h1, h2⟩ := DeRhamCohomologyCompact.mk_succ_eq_zero_iff.1 hc
    -- `χ c - β` is closed with compact support, so it is zero
    have h3 := subsingleton_deRhamCompact V F 𝕜 (l := 0) (by omega)
    have h4 := (isTestForm_bumpForm (V := V) c).sub (h1.mono (subset_univ _))
    have h5 : mextDeriv 𝓘(ℝ, V) (fun x => bumpForm c x - β x) = 0 := funext fun x => by
      rw [mextDeriv_sub_of_isTestForm (isTestForm_bumpForm c) (h1.mono (subset_univ _)), h2]
      exact sub_self _
    have h6 := DeRhamCohomologyCompact.mk_zero_eq_zero_iff.1 (Subsingleton.elim
      (DeRhamCohomologyCompact.mk (𝕜 := 𝕜) (⟨_, h4, h5⟩ : compactClosedForms 𝓘(ℝ, V) F 0 𝕜 univ)) 0)
    have h7 : bumpForm (V := V) c 0 0 - β 0 0 = 0 :=
      DFunLike.congr_fun (congrFun (congrArg Subtype.val h6) 0) 0
    have h8 : β 0 = 0 := eq_zero_of_notMem_formSupport fun h => h1.formSupport_subset h rfl
    rw [bumpForm_zero_apply, h8] at h7
    simpa using h7
  · intro a
    obtain ⟨ψ, rfl⟩ := DeRhamCohomologyCompact.mk_surjective a
    -- `ψ = dα` on the vector space
    have h3 := subsingleton_deRhamCompact V F 𝕜 (l := 1) (by omega)
    obtain ⟨α, h1, h2⟩ := DeRhamCohomologyCompact.mk_succ_eq_zero_iff.1 (Subsingleton.elim
      (DeRhamCohomologyCompact.mk (𝕜 := 𝕜) (⟨ψ.1, ψ.2.1.mono (subset_univ _), ψ.2.2⟩ :
        compactClosedForms 𝓘(ℝ, V) F 1 𝕜 univ)) 0)
    refine ⟨α 0 0, (Submodule.Quotient.eq _).2 ?_⟩
    have h4 := (isTestForm_bumpForm (V := V) (α 0 0)).sub h1
    have h5 : mextDeriv 𝓘(ℝ, V) (fun x => bumpForm (α 0 0) x - α x) =
        fun x => mextDeriv 𝓘(ℝ, V) (bumpForm (α 0 0)) x - ψ.1 x := funext fun x => by
      rw [mextDeriv_sub_of_isTestForm (isTestForm_bumpForm _) h1, h2]
    refine ⟨_, isTestForm_compl_zero h4 ?_ ?_, h5⟩
    · rw [h5]
      exact (isTestForm_mextDeriv_bumpForm _).sub ψ.2.1
    · change bumpForm (V := V) (α 0 0) 0 0 - α 0 0 = 0
      rw [bumpForm_zero_apply, sub_self]

variable (V F 𝕜) in
/-- **The cohomology of the complement of a point** in a vector space of dimension `d ≥ 2` has the
dimension of `F` in degree `d - 1`. For example, `H¹` of the punctured plane has dimension 1. -/
theorem finrank_deRham_compl_zero {k : ℕ} (hd : 2 ≤ finrank ℝ V) (hk : k + 1 = finrank ℝ V) :
    finrank 𝕜 (DeRhamCohomologyOn 𝓘(ℝ, V) F k 𝕜 (isOpen_compl_singleton (x := (0 : V)))) =
      finrank 𝕜 F := by
  borelize V
  have := FiniteDimensional.completeSpace 𝕜 F
  rw [DeRhamCohomologyOn.finrank_eq_finrank_compact ((vectorSpaceOrientation V).isOrientationOn.mono
    (subset_univ _) isOpen_compl_singleton) hk]
  exact (LinearEquiv.ofBijective _ (bijective_bumpClass hd)).finrank_eq.symm

variable [MeasurableSpace V] [BorelSpace V]

/-- Let `χ` be a function with compact support that is `1` near `0`. The form `d(χ)` is closed with
compact support in the complement of `0`, and it is not the derivative of a function with this
property. So its pairing with some closed form `ω` on the complement of `0` is not zero. -/
theorem exists_integral_formInner_mextDeriv_bumpForm_ne_zero {k : ℕ} (hd : 2 ≤ finrank ℝ V)
    (hk : k + 1 = finrank ℝ V) : ∃ ω : ∀ x : V, TangentSpace 𝓘(ℝ, V) x [⋀^Fin k]→L[ℝ] ℝ,
      ContMDiffFormOn 𝓘(ℝ, V) ∞ ω {0}ᶜ ∧ (∀ x ∈ ({0}ᶜ : Set V), mextDeriv 𝓘(ℝ, V) ω x = 0) ∧
        ∫ x, formInner ℝ (ω x) (formStar (vectorSpaceOrientation V).toFun hk
          (mextDeriv 𝓘(ℝ, V) (bumpForm (1 : ℝ))) x) ∂riemannianVolume 𝓘(ℝ, V) V ≠ 0 := by
  by_contra! h
  have ho := (vectorSpaceOrientation V).isOrientationOn.mono (subset_univ {0}ᶜ)
    isOpen_compl_singleton
  have h1 := ((isTestForm_mextDeriv_bumpForm (V := V) (1 : ℝ)).exists_mextDeriv_eq_iff ℝ ho hk
    (funext fun _ => mextDeriv_mextDeriv (isTestForm_bumpForm 1).contMDiffFormOn isOpen_univ
      (by simp) trivial)).2 h
  have h2 : bumpClass V ℝ ℝ 1 = 0 := DeRhamCohomologyCompact.mk_succ_eq_zero_iff.2 h1
  exact one_ne_zero ((map_eq_zero_iff _ (bijective_bumpClass hd).1).1 h2)

/-- **On the complement of a point in a vector space of dimension `d ≥ 2` there is a closed form of
degree `d - 1` that is not exact**: the form `ω` of the theorem before this one, since its pairing
with a closed form with compact support is not zero. -/
theorem exists_closed_not_exact_compl_zero {k : ℕ} (hk : k + 1 + 1 = finrank ℝ V) :
    ∃ ω : ∀ x : V, TangentSpace 𝓘(ℝ, V) x [⋀^Fin (k + 1)]→L[ℝ] ℝ,
      ContMDiffFormOn 𝓘(ℝ, V) ∞ ω {0}ᶜ ∧ (∀ x ∈ ({0}ᶜ : Set V), mextDeriv 𝓘(ℝ, V) ω x = 0) ∧
        ¬ ∃ α : ∀ x : V, TangentSpace 𝓘(ℝ, V) x [⋀^Fin k]→L[ℝ] ℝ,
          ContMDiffFormOn 𝓘(ℝ, V) ∞ α {0}ᶜ ∧
            ∀ x ∈ ({0}ᶜ : Set V), mextDeriv 𝓘(ℝ, V) α x = ω x := by
  obtain ⟨ω, h1, h2, h3⟩ := exists_integral_formInner_mextDeriv_bumpForm_ne_zero
    (by omega) hk
  have ho := (vectorSpaceOrientation V).isOrientationOn.mono (subset_univ {0}ᶜ)
    isOpen_compl_singleton
  exact ⟨ω, h1, h2, fun h => h3 ((h1.exists_mextDeriv_eq_iff ℝ ho hk h2).1 h _
    (isTestForm_mextDeriv_bumpForm 1) (funext fun _ => mextDeriv_mextDeriv
      (isTestForm_bumpForm 1).contMDiffFormOn isOpen_univ (by simp) trivial))⟩

/-- **Restriction and extension by zero.** The class of `d(χ)` in the complement `U` of `0` is not
zero, but its extension by zero to `V` is, so its pairing with the restriction to `U` of a class on
`V` is zero. Hence the form `ω` of `exists_integral_formInner_mextDeriv_bumpForm_ne_zero` has no
closed extension to `V`, up to exact forms on `U`. -/
example {k : ℕ} (hd : 2 ≤ finrank ℝ V) (hk : k + 1 = finrank ℝ V)
    (ho : IsOrientationOn 𝓘(ℝ, V) (vectorSpaceOrientation V).toFun ({0}ᶜ : Set V))
    (c : DeRhamCohomologyOn 𝓘(ℝ, V) ℝ k ℝ (isOpen_univ (X := V))) :
    DeRhamCohomologyOn.poincareDuality ho hk (.restrict (subset_univ _) c) (bumpClass V ℝ ℝ 1) =
      0 := by
  have := subsingleton_deRhamCompact V ℝ ℝ (l := 1) (by omega)
  rw [DeRhamCohomologyOn.poincareDuality_restrict ho (vectorSpaceOrientation V).isOrientationOn,
    Subsingleton.elim ((bumpClass V ℝ ℝ 1).extend _) 0, map_zero]

/-- **Linear maps with positive determinant** respect the orientation of the vector space, so the
duality for the open set `A⁻¹(O)` is the one for `O`. -/
example {k l : ℕ} (A : V ≃L[ℝ] V) (hA : 0 < LinearMap.det (A : V →ₗ[ℝ] V)) {O : Set V}
    (ho : IsOrientationOn 𝓘(ℝ, V) (vectorSpaceOrientation V).toFun (A.toDiffeomorph ⁻¹' O))
    (ho' : IsOrientationOn 𝓘(ℝ, V) (vectorSpaceOrientation V).toFun O) (h : k + l = finrank ℝ V)
    (c : DeRhamCohomologyOn 𝓘(ℝ, V) ℝ k ℝ ho'.isOpen) (ψ : compactClosedForms 𝓘(ℝ, V) ℝ l ℝ O) :
    DeRhamCohomologyOn.poincareDuality ho h
        (.map A.toDiffeomorph.contMDiff.contMDiffOn (mapsTo_preimage _ O) c)
        (.mk ⟨mpullbackForm 𝓘(ℝ, V) 𝓘(ℝ, V) A.toDiffeomorph ψ.1, ψ.2.1.mpullbackForm _,
          mextDeriv_mpullbackForm_eq_zero A.toDiffeomorph.contMDiff ψ.2.1.contMDiffFormOn
            ψ.2.2⟩) =
      DeRhamCohomologyOn.poincareDuality ho' h c (.mk ψ) := by
  refine DeRhamCohomologyOn.poincareDuality_map _ ho ho' (fun x _ => ?_) h c ψ
  have h1 : (A.toDiffeomorph.mfderivToContinuousLinearEquiv (by simp) x).toLinearEquiv =
      A.toLinearEquiv := LinearEquiv.ext fun v => by
    change mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) A x v = A v
    rw [mfderiv_eq_fderiv, A.fderiv]
    rfl
  refine (congrArg (fun B => Orientation.map (Fin (finrank ℝ V)) B
    ((vectorSpaceOrientation V).toFun x)) h1).trans ?_
  exact (Orientation.map_eq_iff_det_pos _ _ (Fintype.card_fin _)).2 hA

end vectorSpace

/-! ### The punctured plane -/

local notation "ℂ₀" => ({0}ᶜ : Set ℂ)

theorem isPreconnected_compl_zero : IsPreconnected ℂ₀ :=
  (isConnected_compl_singleton_of_one_lt_rank (by simp) 0).isPreconnected

theorem not_isCompact_compl_zero : ¬ IsCompact ℂ₀ := fun h => by
  have h1 := h.isClosed.isOpen_compl
  rw [compl_compl] at h1
  exact not_isOpen_singleton (0 : ℂ) h1

/-- **The punctured plane**: the cohomology in the degrees 0, 1, 2 has the dimensions 1, 1, 0, and
the cohomology with compact supports has the dimensions 0, 1, 1. -/
theorem finrank_deRham_punctured_plane :
    (finrank ℝ (DeRhamCohomologyOn 𝓘(ℝ, ℂ) ℝ 0 ℝ (isOpen_compl_singleton (x := (0 : ℂ)))) = 1 ∧
      finrank ℝ (DeRhamCohomologyOn 𝓘(ℝ, ℂ) ℝ 1 ℝ (isOpen_compl_singleton (x := (0 : ℂ)))) = 1 ∧
      finrank ℝ (DeRhamCohomologyOn 𝓘(ℝ, ℂ) ℝ 2 ℝ (isOpen_compl_singleton (x := (0 : ℂ)))) = 0) ∧
    finrank ℝ (DeRhamCohomologyCompact 𝓘(ℝ, ℂ) ℝ 0 ℝ ℂ₀) = 0 ∧
      finrank ℝ (DeRhamCohomologyCompact 𝓘(ℝ, ℂ) ℝ 1 ℝ ℂ₀) = 1 ∧
      finrank ℝ (DeRhamCohomologyCompact 𝓘(ℝ, ℂ) ℝ 2 ℝ ℂ₀) = 1 := by
  have h2 : finrank ℝ ℂ = 2 := Complex.finrank_real_complex
  have ho := (vectorSpaceOrientation ℂ).isOrientationOn.mono (subset_univ ℂ₀) isOpen_compl_singleton
  have h0 : finrank ℝ (DeRhamCohomologyOn 𝓘(ℝ, ℂ) ℝ 0 ℝ ho.isOpen) = 1 := by
    rw [DeRhamCohomologyOn.finrank_zero _ isPreconnected_compl_zero ⟨1, by simp⟩, finrank_self]
  have h1 : finrank ℝ (DeRhamCohomologyOn 𝓘(ℝ, ℂ) ℝ 1 ℝ ho.isOpen) = 1 := by
    rw [finrank_deRham_compl_zero ℂ ℝ ℝ h2.ge h2.symm, finrank_self]
  have h3 : finrank ℝ (DeRhamCohomologyCompact 𝓘(ℝ, ℂ) ℝ 0 ℝ ℂ₀) = 0 := by
    have := DeRhamCohomologyCompact.subsingleton_zero (I := 𝓘(ℝ, ℂ)) (F := ℝ) (𝕜 := ℝ) ho.isOpen
      isPreconnected_compl_zero not_isCompact_compl_zero
    exact finrank_zero_of_subsingleton
  refine ⟨⟨h0, h1, ?_⟩, h3, ?_, ?_⟩
  · rw [DeRhamCohomologyOn.finrank_eq_finrank_compact ho (show 2 + 0 = _ from h2.symm), h3]
  · rw [← DeRhamCohomologyOn.finrank_eq_finrank_compact ho (h2.symm : 1 + 1 = _), h1]
  · rw [← DeRhamCohomologyOn.finrank_eq_finrank_compact ho (h2.symm : 0 + 2 = _), h0]

/-- **Every closed form of degree 1 on the punctured plane is a multiple of the angular form plus an
exact form.** -/
theorem exists_eq_smul_angularForm_add {ω : ℂ → ℂ [⋀^Fin 1]→L[ℝ] ℝ} (hω : ContDiffOn ℝ ∞ ω ℂ₀)
    (h : ∀ x ∈ ℂ₀, extDeriv ω x = 0) : ∃ (t : ℝ) (α : ℂ → ℂ [⋀^Fin 0]→L[ℝ] ℝ),
      ContDiffOn ℝ ∞ α ℂ₀ ∧ ∀ x ∈ ℂ₀, ω x = t • angularForm x + extDeriv α x := by
  let c : closedForms 𝓘(ℝ, ℂ) ℝ 1 ℝ (isOpen_compl_singleton (x := (0 : ℂ))) :=
    ⟨ω, (contMDiffFormOn_iff_contDiffOn isOpen_compl_singleton (by simp)).2 hω,
      fun x hx => (congrFun (mextDeriv_eq_extDeriv ω) x).trans (h x hx)⟩
  obtain ⟨t, ht⟩ := (finrank_eq_one_iff_of_ne_zero' _ mk_angularForm_ne_zero).1
    finrank_deRham_punctured_plane.1.2.1 (DeRhamCohomologyOn.mk c)
  rw [← map_smul, eq_comm, ← sub_eq_zero, ← map_sub] at ht
  obtain ⟨α, h1, h2⟩ := DeRhamCohomologyOn.mk_succ_eq_zero_iff.1 ht
  refine ⟨t, α, (contMDiffFormOn_iff_contDiffOn isOpen_compl_singleton (by simp)).1 h1,
    fun x hx => ?_⟩
  rw [← mextDeriv_eq_extDeriv α]
  exact ((congrArg (t • angularForm x + ·) (h2 x hx)).trans
    (add_sub_cancel (t • angularForm x) (ω x))).symm

/-- Two consequences for the punctured plane: the cohomology with compact supports in degree 1 has
finite dimension, and the cohomology in degree 2 is zero. -/
example : FiniteDimensional ℝ (DeRhamCohomologyCompact 𝓘(ℝ, ℂ) ℝ 1 ℝ ℂ₀) ∧ Subsingleton
    (DeRhamCohomologyOn 𝓘(ℝ, ℂ) ℝ 2 ℝ (isOpen_compl_singleton (x := (0 : ℂ)))) := by
  have ho := (vectorSpaceOrientation ℂ).isOrientationOn.mono (subset_univ ℂ₀) isOpen_compl_singleton
  refine ⟨(DeRhamCohomologyOn.finiteDimensional_iff_compact ho
    Complex.finrank_real_complex.symm).1 (Module.finite_of_finrank_pos ?_), ?_⟩
  · rw [finrank_deRham_punctured_plane.1.2.1]
    exact one_pos
  · have h := DeRhamCohomologyOn.subsingleton_of_not_isCompact (F := ℝ) (𝕜 := ℝ) ho
      isPreconnected_compl_zero not_isCompact_compl_zero
    rwa [Complex.finrank_real_complex] at h

/-- The Euler characteristics of the punctured plane are zero, here for compact supports. -/
example : ∑ l ∈ Finset.range (finrank ℝ ℂ + 1),
    (-1 : ℤ) ^ l * finrank ℝ (DeRhamCohomologyCompact 𝓘(ℝ, ℂ) ℝ l ℝ ℂ₀) = 0 := by
  obtain ⟨⟨h0, h1, h2⟩, -⟩ := finrank_deRham_punctured_plane
  rw [DeRhamCohomologyOn.sum_neg_one_pow_finrank_compact ℝ
    ((vectorSpaceOrientation ℂ).isOrientationOn.mono (subset_univ ℂ₀) isOpen_compl_singleton),
    Complex.finrank_real_complex]
  simp [Finset.sum_range_succ, h0, h1, h2]

/-! ### The line -/

/-- **A smooth function `f` on the line with compact support is the derivative of a function with
compact support if and only if its integral is zero**, as a case of the theorem. -/
example {ψ : ∀ x : ℝ, TangentSpace 𝓘(ℝ, ℝ) x [⋀^Fin 1]→L[ℝ] ℝ}
    (hψ : IsTestForm 𝓘(ℝ, ℝ) univ ψ) :
    (∃ α : ∀ x : ℝ, TangentSpace 𝓘(ℝ, ℝ) x [⋀^Fin 0]→L[ℝ] ℝ, IsTestForm 𝓘(ℝ, ℝ) univ α ∧
      mextDeriv 𝓘(ℝ, ℝ) α = ψ) ↔
        ∫ x, formStar (vectorSpaceOrientation ℝ).toFun (finrank_self ℝ).symm ψ x 0
          ∂riemannianVolume 𝓘(ℝ, ℝ) ℝ = 0 :=
  hψ.exists_mextDeriv_eq_iff_integral_eq_zero ℝ (vectorSpaceOrientation ℝ).isOrientationOn
    isPreconnected_univ _

/-! ### Compact manifolds -/

/-- **`H²` of the torus has dimension 1**, since `H⁰` has. -/
theorem finrank_deRham_torus_two :
    finrank ℝ (DeRhamCohomology 𝓣 (Circle × Circle) ℝ 2 ℝ) = 1 := by
  rw [← DeRhamCohomology.finrank_eq_finrank ℝ ℝ torusOrientation
    (show 0 + 2 = _ from finrank_torus.symm), DeRhamCohomology.finrank_zero, finrank_self]

/-- The Euler characteristic of the circle is zero, since its dimension is odd. -/
example : ∑ k ∈ Finset.range (finrank ℝ (EuclideanSpace ℝ (Fin 1)) + 1),
    (-1 : ℤ) ^ k * finrank ℝ (DeRhamCohomology (𝓡 1) Circle ℝ k ℝ) = 0 :=
  DeRhamCohomology.sum_neg_one_pow_finrank_eq_zero ℝ ℝ circleOrientation (by simp)

/-! ### Self-intersections -/

/-- **The self-intersection of a class with real coefficients in an odd middle degree is zero**, for
example of a class of degree 1 on an oriented surface. With complex coefficients this is false,
since the pairing is conjugate linear in the first variable: `poincareDuality_torusDz`. -/
theorem poincareDuality_self_eq_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [MeasurableSpace M] [BorelSpace M] [RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsManifold I ∞ M] [BoundarylessManifold I M] [SecondCountableTopology M]
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)] [T2Space M] {O : Set M}
    {o : ∀ x : M, Orientation ℝ (TangentSpace I x) (Fin (finrank ℝ E))}
    (ho : IsOrientationOn I o O) {k : ℕ} (hk : Odd k) (h : k + k = finrank ℝ E)
    (a : DeRhamCohomologyCompact I ℝ k ℝ O) :
    DeRhamCohomologyOn.poincareDuality ho h (a.toDeRhamCohomologyOn ho.isOpen) a = 0 := by
  have h1 := DeRhamCohomologyOn.poincareDuality_toDeRhamCohomologyOn ho h h a a
  rw [(hk.mul hk).neg_one_pow, conj_trivial, neg_one_mul] at h1
  exact self_eq_neg.1 h1

/-- This holds for all classes of degree 1 on the torus. -/
example (h : 1 + 1 = finrank ℝ (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)))
    (c : DeRhamCohomology 𝓣 (Circle × Circle) ℝ 1 ℝ) :
    DeRhamCohomologyOn.poincareDuality torusOrientation.isOrientationOn h c
      ((DeRhamCohomologyCompact.equivOfCompactSpace 𝓣 (Circle × Circle) ℝ 1 ℝ).symm c) = 0 := by
  obtain ⟨a, rfl⟩ := (DeRhamCohomologyCompact.equivOfCompactSpace 𝓣 (Circle × Circle) ℝ 1
    ℝ).surjective c
  rw [LinearEquiv.symm_apply_apply]
  exact poincareDuality_self_eq_zero _ odd_one h a

/-! ### Spheres -/

section onePoint

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)] [IsManifold I ∞ M] [BoundarylessManifold I M]
  [SecondCountableTopology M] [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
  [T2Space M] {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {𝕜 : Type*} [RCLike 𝕜] [InnerProductSpace 𝕜 F] [IsScalarTower ℝ 𝕜 F] [FiniteDimensional 𝕜 F]

/-- **A compact manifold that is a vector space and one more point** has no cohomology in the
degrees `0 < k < dim M`: let `e` be a chart that is defined outside the point `p`, with values in
the whole vector space. -/
theorem subsingleton_deRham_of_compl_singleton [CompactSpace M] {p : M}
    {e : OpenPartialHomeomorph M E} (he : IsSmoothChart I e) (hs : e.source = {p}ᶜ)
    (ht : e.target = univ) {k : ℕ} (hk : k + 1 < finrank ℝ E) :
    Subsingleton (DeRhamCohomology I M F (k + 1) 𝕜) := by
  have := FiniteDimensional.completeSpace 𝕜 F
  -- in degree `k + 1` the cohomology with compact supports of the complement of `p` is zero
  have h1 : Subsingleton (DeRhamCohomologyCompact I F (k + 1) 𝕜 ({p}ᶜ : Set M)) := by
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_lt hk
    -- the chart `e` gives an orientation
    have ho := hs ▸ isOrientationOn_chartOrientation he (finBasis ℝ E).orientation
    refine (DeRhamCohomologyOn.subsingleton_iff_compact (k := m + 1) ho (by omega)).1 ?_
    have h2 := DeRhamCohomologyOn.subsingleton_of_convex (F := F) (𝕜 := 𝕜) (n := m) he isOpen_univ
      convex_univ (ht ▸ subset_rfl) (by rw [preimage_univ, inter_univ]; exact e.open_source)
    have h3 : e.source ∩ e ⁻¹' univ = {p}ᶜ := by rw [preimage_univ, inter_univ, hs]
    simpa only [h3] using h2
  refine DeRhamCohomologyOn.subsingleton_succ_iff.2 fun ω hω hd => ?_
  -- `ω = dβ` near `p`
  obtain ⟨U, hU, hpU, -, -, h2⟩ := exists_isOpen_forall_closedForms (I := I) (F := F) (𝕜 := 𝕜)
    isOpen_univ (mem_univ p)
  obtain ⟨β, hβ, hβd⟩ := mem_exactForms_succ_iff.1 ((h2 k).le (x := ω)
    ⟨hω.mono (subset_univ U), fun x _ => hd x trivial⟩)
  obtain ⟨χ, hχ, hχc, hχU, hχ1, -⟩ :=
    (isCompact_singleton (x := p)).exists_cutoff I hU (singleton_subset_iff.2 hpU)
  rw [nhdsSet_singleton] at hχ1
  -- the form `γ = χ β` on `M`
  have h3 : IsTestForm I univ fun x => χ x • β x :=
    ((hβ.smul hχ.contMDiffOn le_rfl).isTestForm hU hχc.isCompact hχU fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport hx, zero_smul]).mono (subset_univ U)
  -- the form `ω - dγ` has compact support outside `p`
  have h4 : IsTestForm I univ fun x => ω x - mextDeriv I (fun x => χ x • β x) x :=
    IsTestForm.sub ⟨hω, isClosed_closure.isCompact, subset_univ _⟩ h3.mextDeriv
  have h5 : p ∉ formSupport fun x => ω x - mextDeriv I (fun x => χ x • β x) x := by
    obtain ⟨V, hV, hVo, hpV⟩ := eventually_nhds_iff.1 (hχ1.and (hU.mem_nhds hpU))
    refine fun h => (formSupport_subset_iff hVo.isClosed_compl).2 (fun x hx => ?_) h hpV
    have h6 := hV x (not_not.1 hx)
    rw [mextDeriv_congr (ω' := β) (eventually_of_mem (hVo.mem_nhds (not_not.1 hx)) fun y hy => by
      rw [(hV y hy).1, one_smul]), hβd x h6.2, sub_self]
  have h6 (x : M) : mextDeriv I (fun x => ω x - mextDeriv I (fun x => χ x • β x) x) x = 0 :=
    ((closedForms I F (k + 1) 𝕜 isOpen_univ).sub_mem ⟨hω, hd⟩ ⟨h3.mextDeriv.contMDiffFormOn,
      fun _ => mextDeriv_mextDeriv h3.contMDiffFormOn isOpen_univ (by simp)⟩).2 x trivial
  obtain ⟨α, hα, hαd⟩ := DeRhamCohomologyCompact.mk_succ_eq_zero_iff.1 (Subsingleton.elim
    (DeRhamCohomologyCompact.mk (𝕜 := 𝕜) (⟨_, ⟨h4.contMDiffFormOn, h4.hasCompactFormSupport,
      fun x hx hxp => h5 (hxp ▸ hx)⟩, funext h6⟩ : compactClosedForms I F (k + 1) 𝕜 {p}ᶜ)) 0)
  refine ⟨_, (hα.mono (subset_univ _)).contMDiffFormOn.add h3.contMDiffFormOn, fun x _ => ?_⟩
  rw [mextDeriv_add (hα.contMDiffFormOn.mdifferentiableFormAt isOpen_univ (by simp) trivial)
    (h3.contMDiffFormOn.mdifferentiableFormAt isOpen_univ (by simp) trivial), hαd]
  exact sub_add_cancel _ _

end onePoint

section sphere
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {n : ℕ}
  [Fact (finrank ℝ V = n + 1)]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {𝕜 : Type*} [RCLike 𝕜] [InnerProductSpace 𝕜 F] [IsScalarTower ℝ 𝕜 F] [FiniteDimensional 𝕜 F]

variable (V F 𝕜) in
/-- **The cohomology of the sphere of dimension `n` is zero in the degrees `0 < k < n`.** -/
theorem subsingleton_deRham_sphere {k : ℕ} (hk : k + 1 < n) :
    Subsingleton (DeRhamCohomology (𝓡 n) (Metric.sphere (0 : V) 1) F (k + 1) 𝕜) := by
  borelize ↥(Metric.sphere (0 : V) 1)
  have hV : finrank ℝ V = n + 1 := Fact.out
  have : Nontrivial V := nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨p, hp⟩ := NormedSpace.sphere_nonempty (E := V) (x := 0) (r := 1) |>.2 zero_le_one
  let q : Metric.sphere (0 : V) 1 := ⟨p, hp⟩
  exact subsingleton_deRham_of_compl_singleton (p := -q) (e := chartAt (EuclideanSpace ℝ (Fin n)) q)
    (isSmoothChart_iff_mem_maximalAtlas.2 (IsManifold.chart_mem_maximalAtlas q))
    (stereographic'_source (-q)) (stereographic'_target (-q)) (by simpa)

/-- **On the sphere of dimension `n` every closed form of degree `0 < k < n` is exact.** -/
theorem exists_mextDeriv_eq_sphere [FiniteDimensional ℝ F] {k : ℕ}
    (hk : k + 1 < n)
    {ω : ∀ x : Metric.sphere (0 : V) 1, TangentSpace (𝓡 n) x [⋀^Fin (k + 1)]→L[ℝ] F}
    (hω : ContMDiffFormOn (𝓡 n) ∞ ω univ) (hd : mextDeriv (𝓡 n) ω = 0) :
    ∃ α : ∀ x : Metric.sphere (0 : V) 1, TangentSpace (𝓡 n) x [⋀^Fin k]→L[ℝ] F,
      ContMDiffFormOn (𝓡 n) ∞ α univ ∧ mextDeriv (𝓡 n) α = ω :=
  have := subsingleton_deRham_sphere V F ℝ hk
  (DeRhamCohomology.of_eq_zero_iff (𝕜 := ℝ) (hω := hω) (h := hd)).1 (Subsingleton.elim _ _)

variable (V) in
/-- **The dimensions of the cohomology of the sphere** of dimension `n ≥ 1`. -/
theorem finrank_deRham_sphere (hn : n ≠ 0) (k : ℕ) :
    finrank ℝ (DeRhamCohomology (𝓡 n) (Metric.sphere (0 : V) 1) ℝ k ℝ) =
      if k = 0 ∨ k = n then 1 else 0 := by
  borelize ↥(Metric.sphere (0 : V) 1)
  have hV : finrank ℝ V = n + 1 := Fact.out
  have h1 : 1 < Module.rank ℝ V := by
    rw [← finrank_eq_rank, hV]
    exact_mod_cast (by omega : 1 < n + 1)
  have : ConnectedSpace (Metric.sphere (0 : V) 1) :=
    isConnected_iff_connectedSpace.1 (isConnected_sphere h1 0 zero_le_one)
  let o : Orientation ℝ V (Fin (n + 1)) := (finBasisOfFinrankEq ℝ V hV).orientation
  have h0 : finrank ℝ (DeRhamCohomology (𝓡 n) (Metric.sphere (0 : V) 1) ℝ 0 ℝ) = 1 := by
    rw [DeRhamCohomology.finrank_zero, finrank_self]
  obtain rfl | hk0 := eq_or_ne k 0
  · simpa using h0
  obtain rfl | hkn := eq_or_ne k n
  · rw [← DeRhamCohomology.finrank_eq_finrank ℝ ℝ (sphereOrientation o)
      (show 0 + k = finrank ℝ (EuclideanSpace ℝ (Fin k)) by simp), h0]
    simp
  rw [ite_eq_right (by simp [hk0, hkn])]
  refine @finrank_zero_of_subsingleton _ _ _ _ _ _ ?_
  obtain h | h := lt_or_gt_of_ne hkn
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
    exact subsingleton_deRham_sphere V ℝ ℝ h
  · exact DeRhamCohomologyOn.subsingleton_of_finrank_lt (by simpa) isOpen_univ

end sphere
end HodgeExamples
