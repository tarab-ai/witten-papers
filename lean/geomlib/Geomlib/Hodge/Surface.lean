/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Hodge.MiddleDegree

/-!
# Surfaces: the operator `∂̄` on `L²`

Let `M` be an oriented Riemannian manifold of dimension 2, and let `F` be a complex Hilbert space.
On 1-forms the star operator satisfies `** = -1`.

* `LpForm.zeroOne`, `LpForm.oneZero`: **the forms of type `(0,1)` and `(1,0)`** in `L²`, that is
  `*α = i α` and `*α = -i α`. They are orthogonal complements of each other, and the projections are
  `(1 - i *) / 2` and `(1 + i *) / 2` (`LpForm.starProjection_zeroOne`).
* `LpForm.dbar`: `∂̄u` is the part of type `(0,1)` of `du`.
* `LpForm.norm_extDeriv_sq`: **`‖du‖² = 2 ‖∂̄u‖²`** if `M` has small cut-offs, for example if `M` is
  complete. So `∂̄` is a closed operator (`LpForm.isClosed_dbar`), and its kernel is that of `d`
  (`LpForm.ker_dbar`).
* `LpForm.mem_orthogonal_range_dbar_iff`: a form of type `(0,1)` is orthogonal to the range of `∂̄`
  if and only if it is harmonic. `LpForm.harmonic_one_eq_sup`: the harmonic 1-forms are the sum of
  those of type `(1,0)` and those of type `(0,1)`.
* On a compact surface the range of `∂̄` is closed (`LpForm.isClosed_range_dbar`), and every form of
  type `(0,1)` is `∂̄u + β` with a harmonic form `β` (`LpForm.exists_dbar_add_harmonic`).

For complex manifolds and smooth forms see `Geomlib.Hodge.RiemannSurface`.
-/

open MeasureTheory Set Filter Module Bundle
open scoped Manifold Topology ManifoldOrientation LinearPMap

/-- smooth, i.e. `C^∞` -/
local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [MeasurableSpace M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [BorelSpace M] [IsManifold I ∞ M] [BoundarylessManifold I M] [SecondCountableTopology M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [InnerProductSpace ℂ F] [IsScalarTower ℝ ℂ F]
  {o : ∀ x : M, Orientation ℝ (TangentSpace I x) (Fin (finrank ℝ E))}

local notation "⟪" x ", " y "⟫" => inner ℂ x y

namespace LpForm

/-! ### The types of 1-forms -/

omit [T2Space M]

variable (F) in
/-- **The forms of type `(0,1)`** in `L²` on an oriented surface: the 1-forms with `*α = i α`. In a
chart with values in `ℂ` in which the metric is a multiple of the standard one they are the forms
`g dz̄`. -/
noncomputable def zeroOne (ho : IsOrientationOn I o univ) (h : 1 + 1 = finrank ℝ E) :
    Submodule ℂ (LpForm I F 1 2 (riemannianVolume I M)) where
  carrier := {α | hodgeStar ℂ ho (by simp) h α = Complex.I • α}
  add_mem' {α β} hα hβ := by
    rw [mem_ofPred_eq] at hα hβ ⊢
    rw [map_add, hα, hβ, smul_add]
  zero_mem' := by simp
  smul_mem' c α hα := by
    rw [mem_ofPred_eq] at hα ⊢
    rw [map_smul, hα, smul_comm]

variable (F) in
/-- **The forms of type `(1,0)`** in `L²` on an oriented surface: the 1-forms with `*α = -i α`. In a
chart with values in `ℂ` in which the metric is a multiple of the standard one they are the forms
`g dz`. -/
noncomputable def oneZero (ho : IsOrientationOn I o univ) (h : 1 + 1 = finrank ℝ E) :
    Submodule ℂ (LpForm I F 1 2 (riemannianVolume I M)) where
  carrier := {α | hodgeStar ℂ ho (by simp) h α = -Complex.I • α}
  add_mem' {α β} hα hβ := by
    rw [mem_ofPred_eq] at hα hβ ⊢
    rw [map_add, hα, hβ, smul_add]
  zero_mem' := by simp
  smul_mem' c α hα := by
    rw [mem_ofPred_eq] at hα ⊢
    rw [map_smul, hα, smul_comm]

variable {ho : IsOrientationOn I o univ} {h : 1 + 1 = finrank ℝ E}
  {α β : LpForm I F 1 2 (riemannianVolume I M)}

theorem mem_zeroOne : α ∈ zeroOne F ho h ↔ hodgeStar ℂ ho (by simp) h α = Complex.I • α := Iff.rfl

theorem mem_oneZero : α ∈ oneZero F ho h ↔ hodgeStar ℂ ho (by simp) h α = -Complex.I • α := Iff.rfl

theorem isClosed_zeroOne :
    IsClosed (zeroOne F ho h : Set (LpForm I F 1 2 (riemannianVolume I M))) :=
  isClosed_eq (hodgeStar ℂ ho (by simp) h).continuous (continuous_const_smul _)

/-- `**α = -α` for 1-forms on a surface. -/
theorem hodgeStar_hodgeStar_one (α : LpForm I F 1 2 (riemannianVolume I M)) :
    hodgeStar ℂ ho (by simp) h (hodgeStar ℂ ho (by simp) h α) = -α := by
  rw [hodgeStar_hodgeStar]
  simp

/-- `(α - i *α) / 2` is of type `(0,1)`. -/
private theorem sub_mem_zeroOne (α : LpForm I F 1 2 (riemannianVolume I M)) :
    (2⁻¹ : ℂ) • (α - Complex.I • hodgeStar ℂ ho (by simp) h α) ∈ zeroOne F ho h := by
  rw [mem_zeroOne, map_smul, map_sub, map_smul, hodgeStar_hodgeStar_one, smul_comm Complex.I]
  congr 1
  rw [smul_sub, smul_smul, Complex.I_mul_I]
  module

/-- `(α + i *α) / 2` is of type `(1,0)`. -/
private theorem add_mem_oneZero (α : LpForm I F 1 2 (riemannianVolume I M)) :
    (2⁻¹ : ℂ) • (α + Complex.I • hodgeStar ℂ ho (by simp) h α) ∈ oneZero F ho h := by
  rw [mem_oneZero, map_smul, map_add, map_smul, hodgeStar_hodgeStar_one,
    smul_comm (-Complex.I)]
  congr 1
  rw [smul_add, smul_smul, neg_mul, Complex.I_mul_I]
  module

/-- The two types are orthogonal to each other. -/
theorem inner_oneZero_zeroOne (hα : α ∈ oneZero F ho h) (hβ : β ∈ zeroOne F ho h) :
    ⟪α, β⟫ = 0 := by
  have h1 := (hodgeStar ℂ ho (by simp) h).inner_map_map α β
  rw [mem_oneZero.1 hα, mem_zeroOne.1 hβ, inner_smul_left, inner_smul_right, map_neg,
    Complex.conj_I, neg_neg, ← mul_assoc, Complex.I_mul_I] at h1
  linear_combination (-1 / 2 : ℂ) * h1

/-- **The two types are orthogonal complements of each other.** -/
theorem orthogonal_oneZero : (oneZero F ho h)ᗮ = zeroOne F ho h := by
  refine le_antisymm (fun α hα => ?_) fun β hβ => (Submodule.mem_orthogonal _ _).2 fun α hα =>
    inner_oneZero_zeroOne hα hβ
  have h1 := add_mem_oneZero (ho := ho) (h := h) α
  have h2 := sub_mem_zeroOne (ho := ho) (h := h) α
  set a := (2⁻¹ : ℂ) • (α + Complex.I • hodgeStar ℂ ho (by simp) h α)
  set b := (2⁻¹ : ℂ) • (α - Complex.I • hodgeStar ℂ ho (by simp) h α)
  have h3 : α = a + b := by module
  have h4 : ⟪a, a⟫ = 0 := by
    have h5 := (Submodule.mem_orthogonal _ _).1 hα a h1
    rwa [h3, inner_add_right, inner_oneZero_zeroOne h1 h2, add_zero] at h5
  rw [h3, inner_self_eq_zero.1 h4, zero_add]
  exact h2

/-- **The two types are orthogonal complements of each other.** -/
theorem orthogonal_zeroOne : (zeroOne F ho h)ᗮ = oneZero F ho h := by
  refine le_antisymm (fun α hα => ?_) fun α hα => (Submodule.mem_orthogonal' _ _).2 fun β hβ =>
    inner_oneZero_zeroOne hα hβ
  have h1 := add_mem_oneZero (ho := ho) (h := h) α
  have h2 := sub_mem_zeroOne (ho := ho) (h := h) α
  set a := (2⁻¹ : ℂ) • (α + Complex.I • hodgeStar ℂ ho (by simp) h α)
  set b := (2⁻¹ : ℂ) • (α - Complex.I • hodgeStar ℂ ho (by simp) h α)
  have h3 : α = a + b := by module
  have h4 : ⟪b, b⟫ = 0 := by
    have h5 := (Submodule.mem_orthogonal' _ _).1 hα b h2
    rwa [h3, inner_add_left, inner_oneZero_zeroOne h1 h2, zero_add] at h5
  rw [h3, inner_self_eq_zero.1 h4, add_zero]
  exact h1

variable [CompleteSpace F]

instance : (zeroOne F ho h).HasOrthogonalProjection :=
  have : CompleteSpace (zeroOne F ho h) := isClosed_zeroOne.completeSpace_coe
  inferInstance

/-- **The projection to the forms of type `(0,1)`** is `(1 - i *) / 2`. -/
theorem starProjection_zeroOne (α : LpForm I F 1 2 (riemannianVolume I M)) :
    (zeroOne F ho h).starProjection α =
      (2⁻¹ : ℂ) • (α - Complex.I • hodgeStar ℂ ho (by simp) h α) := by
  refine Submodule.eq_starProjection_of_mem_orthogonal' (sub_mem_zeroOne α)
    (z := (2⁻¹ : ℂ) • (α + Complex.I • hodgeStar ℂ ho (by simp) h α)) ?_ (by module)
  rw [orthogonal_zeroOne]
  exact add_mem_oneZero α

/-- If `⟪α, *α⟫ = 0`, then the two parts of `α` have the same norm. -/
theorem norm_sq_eq_two_mul_of_inner_hodgeStar_eq_zero
    (h0 : ⟪α, hodgeStar ℂ ho (by simp) h α⟫ = 0) :
    ‖α‖ ^ 2 = 2 * ‖(zeroOne F ho h).starProjection α‖ ^ 2 := by
  have h1 : ⟪α, Complex.I • hodgeStar ℂ ho (by simp) h α⟫ = 0 := by
    rw [inner_smul_right, h0, mul_zero]
  have h2 := norm_sub_sq (𝕜 := ℂ) α (Complex.I • hodgeStar ℂ ho (by simp) h α)
  rw [h1, map_zero, mul_zero, sub_zero, norm_smul, Complex.norm_I, one_mul,
    LinearIsometryEquiv.norm_map] at h2
  rw [starProjection_zeroOne, norm_smul, mul_pow, h2]
  norm_num
  ring

/-! ### The star operator and the exterior derivative -/

section star

variable [T2Space M]

/-- `*α` is coclosed if and only if `α` is closed. -/
theorem hodgeStar_mem_ker_codiff_iff (hM : HasSmallCutoffs I M) :
    hodgeStar ℂ ho (by simp) h α ∈ (codiff I F 0 (riemannianVolume I M) univ ℂ).ker ↔
      α ∈ (extDeriv I F 1 2 (riemannianVolume I M) univ ℂ).ker := by
  have h1 := hodgeStar_mem_graph_codiff_iff_of_hasSmallCutoffs (𝕜 := ℂ) (k := 1) (l := 0) hM ho h
    (v := α) (η := 0)
  rw [map_zero, smul_zero] at h1
  exact LinearPMap.mem_ker_iff_mem_graph.trans (h1.trans LinearPMap.mem_ker_iff_mem_graph.symm)

/-- `⟪du, *α⟫ = 0` for a closed 1-form `α`. -/
theorem inner_extDeriv_hodgeStar (hM : HasSmallCutoffs I M)
    (u : (extDeriv I F 0 2 (riemannianVolume I M) univ ℂ).domain)
    (hα : α ∈ (extDeriv I F 1 2 (riemannianVolume I M) univ ℂ).ker) :
    ⟪extDeriv I F 0 2 (riemannianVolume I M) univ ℂ u, hodgeStar ℂ ho (by simp) h α⟫ = 0 :=
  inner_eq_zero_symm.1 ((LinearPMap.mem_ker_adjoint_iff
    (T := extDeriv I F 0 2 (riemannianVolume I M) univ ℂ)
    (dense_domain_extDeriv isLocallyHaarOn_riemannianVolume ENNReal.ofNat_ne_top)).1
      ((hodgeStar_mem_ker_codiff_iff hM).2 hα) u)

end star

/-! ### The operator `∂̄` -/

variable (F) in
/-- **The operator `∂̄` on functions in `L²`**: `∂̄u` is the part of type `(0,1)` of `du`. The
domain is that of the exterior derivative. -/
noncomputable def dbar (ho : IsOrientationOn I o univ) (h : 1 + 1 = finrank ℝ E) :
    LpForm I F 0 2 (riemannianVolume I M) →ₗ.[ℂ] LpForm I F 1 2 (riemannianVolume I M) :=
  ((zeroOne F ho h).starProjection :
    LpForm I F 1 2 (riemannianVolume I M) →ₗ[ℂ] LpForm I F 1 2 (riemannianVolume I M)).compPMap
      (extDeriv I F 0 2 (riemannianVolume I M) univ ℂ)

theorem dbar_apply (u : (extDeriv I F 0 2 (riemannianVolume I M) univ ℂ).domain) :
    dbar F ho h u = (zeroOne F ho h).starProjection
      (extDeriv I F 0 2 (riemannianVolume I M) univ ℂ u) := rfl

theorem dbar_mem_zeroOne (u : (dbar F ho h).domain) : dbar F ho h u ∈ zeroOne F ho h :=
  Submodule.starProjection_apply_mem _ _

variable [T2Space M]

/-- **`‖du‖² = 2 ‖∂̄u‖²`** for a function `u` in `L²` with `du` in `L²`, on a surface with small
cut-offs, for example a complete one. -/
theorem norm_extDeriv_sq (hM : HasSmallCutoffs I M)
    (u : (extDeriv I F 0 2 (riemannianVolume I M) univ ℂ).domain) :
    ‖extDeriv I F 0 2 (riemannianVolume I M) univ ℂ u‖ ^ 2 = 2 * ‖dbar F ho h u‖ ^ 2 :=
  norm_sq_eq_two_mul_of_inner_hodgeStar_eq_zero (inner_extDeriv_hodgeStar hM u
    (extDeriv_mem_ker_extDeriv isLocallyHaarOn_riemannianVolume u))

/-- **The kernel of `∂̄` is that of `d`**: a holomorphic function in `L²` with derivative in `L²` is
locally constant, on a surface with small cut-offs. -/
theorem ker_dbar (hM : HasSmallCutoffs I M) :
    (dbar F ho h).ker = (extDeriv I F 0 2 (riemannianVolume I M) univ ℂ).ker := by
  ext u
  rw [LinearPMap.mem_ker_iff, LinearPMap.mem_ker_iff]
  refine exists_congr fun v => and_congr_right fun _ => ?_
  have h1 := norm_extDeriv_sq (ho := ho) (h := h) hM v
  rw [← norm_eq_zero, ← norm_eq_zero (a := extDeriv I F 0 2 (riemannianVolume I M) univ ℂ v)]
  constructor
  · intro h2
    rw [h2] at h1
    simpa using h1
  · intro h2
    rw [h2] at h1
    simpa using h1.symm

/-- A bounded operator that is bounded below on a closed subspace has a closed image there. -/
private theorem isClosed_image_of_bound {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [CompleteSpace X] [NormedAddCommGroup Y] [NormedSpace ℂ Y] {G : Submodule ℂ X}
    (hG : IsClosed (G : Set X)) (L : X →L[ℂ] Y) (hL : ∀ x ∈ G, ‖x‖ ≤ 2 * ‖L x‖) :
    IsClosed (L '' G) := by
  have : CompleteSpace G := hG.completeSpace_coe
  have h1 : AntilipschitzWith 2 (L ∘L G.subtypeL) :=
    ContinuousLinearMap.antilipschitz_of_bound _ fun x => hL x x.2
  convert h1.isClosed_range (L ∘L G.subtypeL).uniformContinuous
  ext y
  simp

private theorem norm_le_of_sq_eq {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 2 = 2 * b ^ 2) :
    a ≤ 2 * b := by
  refine le_of_sq_le_sq ?_ (by positivity)
  nlinarith [sq_nonneg b]

/-- **`∂̄` is a closed operator**, on a surface with small cut-offs. -/
theorem isClosed_dbar (hM : HasSmallCutoffs I M) : (dbar F ho h).IsClosed := by
  let T := extDeriv I F 0 2 (riemannianVolume I M) univ ℂ
  have h1 : IsClosed (T.graph : Set (LpForm I F 0 2 (riemannianVolume I M) ×
      LpForm I F 1 2 (riemannianVolume I M))) := isClosed_extDeriv isLocallyHaarOn_riemannianVolume
  have h2 := isClosed_image_of_bound h1 ((ContinuousLinearMap.id ℂ _).prodMap
    (zeroOne F ho h).starProjection) (by
      rintro ⟨u, a⟩ hu
      obtain ⟨v, rfl, rfl⟩ := (LinearPMap.mem_graph_iff _).1 hu
      have h3 := norm_le_of_sq_eq (norm_nonneg _)
        (norm_extDeriv_sq (ho := ho) (h := h) hM v)
      refine norm_prod_le_iff.2 ⟨?_, h3.trans ?_⟩
      · have h4 := norm_fst_le (((ContinuousLinearMap.id ℂ _).prodMap
          (zeroOne F ho h).starProjection) ((v : LpForm I F 0 2 (riemannianVolume I M)), T v))
        have h5 := norm_nonneg (v : LpForm I F 0 2 (riemannianVolume I M))
        refine le_trans ?_ (mul_le_mul_of_nonneg_left h4 zero_le_two)
        change _ ≤ 2 * ‖(v : LpForm I F 0 2 (riemannianVolume I M))‖
        linarith
      · exact mul_le_mul_of_nonneg_left (norm_snd_le (((ContinuousLinearMap.id ℂ _).prodMap
          (zeroOne F ho h).starProjection) ((v : LpForm I F 0 2 (riemannianVolume I M)), T v)))
            zero_le_two)
  change IsClosed ((dbar F ho h).graph : Set (LpForm I F 0 2 (riemannianVolume I M) ×
    LpForm I F 1 2 (riemannianVolume I M)))
  convert h2
  ext ⟨u, b⟩
  constructor
  · intro hu
    obtain ⟨v, rfl, rfl⟩ := (LinearPMap.mem_graph_iff _).1 hu
    exact ⟨(v, T v), T.mem_graph v, rfl⟩
  · rintro ⟨⟨u', a⟩, hu, h3⟩
    obtain ⟨v, rfl, rfl⟩ := (LinearPMap.mem_graph_iff _).1 hu
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h3
    exact (dbar F ho h).mem_graph v

/-- **The orthogonal complement of the range of `∂̄`** among the forms of type `(0,1)` consists of
the harmonic forms of type `(0,1)`. -/
theorem mem_orthogonal_range_dbar_iff (hM : HasSmallCutoffs I M) (hα : α ∈ zeroOne F ho h) :
    α ∈ (dbar F ho h).toFun.rangeᗮ ↔ α ∈ harmonic I F (riemannianVolume I M) univ ℂ 1 := by
  have h1 : α ∈ (dbar F ho h).toFun.rangeᗮ ↔
      α ∈ (codiff I F 0 (riemannianVolume I M) univ ℂ).ker := by
    refine Iff.trans ?_ (LinearPMap.mem_ker_adjoint_iff
      (T := extDeriv I F 0 2 (riemannianVolume I M) univ ℂ)
      (dense_domain_extDeriv isLocallyHaarOn_riemannianVolume ENNReal.ofNat_ne_top)).symm
    rw [Submodule.mem_orthogonal']
    have h2 (u : (extDeriv I F 0 2 (riemannianVolume I M) univ ℂ).domain) :
        ⟪α, dbar F ho h u⟫ = ⟪α, extDeriv I F 0 2 (riemannianVolume I M) univ ℂ u⟫ := by
      rw [dbar_apply, ← Submodule.inner_starProjection_left_eq_right,
        Submodule.starProjection_eq_self_iff.2 hα]
    exact ⟨fun h3 u => (h2 u).symm.trans (h3 _ ⟨u, rfl⟩), fun h3 => by
      rintro _ ⟨u, rfl⟩
      exact (h2 u).trans (h3 u)⟩
  refine h1.trans ⟨fun h2 => Submodule.mem_inf.2 ⟨?_, h2⟩, fun h2 => (Submodule.mem_inf.1 h2).2⟩
  refine (hodgeStar_mem_ker_codiff_iff (ho := ho) (h := h) hM).1 ?_
  rw [mem_zeroOne.1 hα]
  exact Submodule.smul_mem _ _ h2

/-- **The harmonic 1-forms are the sum of those of type `(1,0)` and those of type `(0,1)`.** By
`orthogonal_oneZero` the sum is orthogonal. -/
theorem harmonic_one_eq_sup (hM : HasSmallCutoffs I M) (ho : IsOrientationOn I o univ)
    (h : 1 + 1 = finrank ℝ E) : harmonic I F (riemannianVolume I M) univ ℂ 1 =
      harmonic I F (riemannianVolume I M) univ ℂ 1 ⊓ oneZero F ho h ⊔
        harmonic I F (riemannianVolume I M) univ ℂ 1 ⊓ zeroOne F ho h := by
  refine le_antisymm (fun α hα => ?_) (sup_le inf_le_left inf_le_left)
  have h1 : hodgeStar ℂ ho (by simp) h α ∈ harmonic I F (riemannianVolume I M) univ ℂ 1 :=
    (hodgeStar_mem_harmonic_iff_of_hasSmallCutoffs hM ho h).2 hα
  have h2 : α = (2⁻¹ : ℂ) • (α + Complex.I • hodgeStar ℂ ho (by simp) h α) +
    (2⁻¹ : ℂ) • (α - Complex.I • hodgeStar ℂ ho (by simp) h α) := by module
  rw [h2]
  exact Submodule.add_mem_sup
    ⟨Submodule.smul_mem _ _ (add_mem hα (Submodule.smul_mem _ _ h1)), add_mem_oneZero α⟩
    ⟨Submodule.smul_mem _ _ (sub_mem hα (Submodule.smul_mem _ _ h1)), sub_mem_zeroOne α⟩

/-! ### Compact surfaces -/

section compact

variable [CompactSpace M]

/-- **On a compact surface the range of `∂̄` is closed.** -/
theorem isClosed_range_dbar [FiniteDimensional ℂ F] :
    IsClosed ((dbar F ho h).toFun.range : Set (LpForm I F 1 2 (riemannianVolume I M))) := by
  let T := extDeriv I F 0 2 (riemannianVolume I M) univ ℂ
  have h1 : IsClosed (T.toFun.range : Set (LpForm I F 1 2 (riemannianVolume I M))) :=
    isClosed_range_extDeriv isLocallyHaarOn_riemannianVolume 0
  have h2 := isClosed_image_of_bound h1 (zeroOne F ho h).starProjection (by
    rintro _ ⟨u, rfl⟩
    exact norm_le_of_sq_eq (norm_nonneg _)
      (norm_extDeriv_sq (ho := ho) (h := h) hasSmallCutoffs_of_compactSpace u))
  convert h2
  ext b
  constructor
  · rintro ⟨u, rfl⟩
    exact ⟨T u, ⟨u, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨u, rfl⟩, rfl⟩
    exact ⟨u, rfl⟩

/-- **On a compact surface every form `α` of type `(0,1)` in `L²` is `∂̄u + β`** with a harmonic
form `β` of type `(0,1)`. The form `β` is the projection of `α` to the harmonic forms, see
`mem_orthogonal_range_dbar_iff`. -/
theorem exists_dbar_add_harmonic [FiniteDimensional ℂ F] (hα : α ∈ zeroOne F ho h) :
    ∃ (u : (dbar F ho h).domain) (β : LpForm I F 1 2 (riemannianVolume I M)),
      β ∈ harmonic I F (riemannianVolume I M) univ ℂ 1 ⊓ zeroOne F ho h ∧
        α = dbar F ho h u + β := by
  have : CompleteSpace (dbar F ho h).toFun.range := isClosed_range_dbar.completeSpace_coe
  obtain ⟨_, ⟨u, rfl⟩, β, hβ, h1⟩ := Submodule.exists_add_mem_mem_orthogonal
    (K := (dbar F ho h).toFun.range) α
  have h2 : β ∈ zeroOne F ho h := by
    have h3 := sub_mem hα (dbar_mem_zeroOne u)
    rwa [h1, LinearPMap.toFun_eq_coe, add_sub_cancel_left] at h3
  exact ⟨u, β, ⟨(mem_orthogonal_range_dbar_iff hasSmallCutoffs_of_compactSpace h2).1 hβ, h2⟩, h1⟩

/-- **On a compact connected surface the kernel of `∂̄` consists of the constants**; here in terms
of the dimension. -/
theorem finrank_ker_dbar [FiniteDimensional ℂ F] [ConnectedSpace M] :
    finrank ℂ (dbar F ho h).ker = finrank ℂ F := by
  rw [ker_dbar hasSmallCutoffs_of_compactSpace]
  exact finrank_harmonic_zero isLocallyHaarOn_riemannianVolume

end compact

end LpForm
