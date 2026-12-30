/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Hodge.DeRhamHodge
import Geomlib.Hodge.Examples
import Geomlib.Manifold.Star.Torus

/-!
# De Rham cohomology of the circle, the torus, the punctured plane and the line

* The circle: `H⁰` and `H¹` have dimension 1, the class of `dθ` is not zero, and the circle is not
  diffeomorphic to the line.
* `HodgeExamples.linearIndependent_torus`: the classes of `dθ₁` and `dθ₂` in `H¹` of the torus are
  linearly independent, since both forms are harmonic and orthogonal to each other.
* Every point of the circle has a neighbourhood on which closed forms are exact, and a smooth form
  on `U ∩ V` is the difference of smooth forms on `V` and on `U`: the two inputs for a comparison
  with the cohomology of sheaves.
* The punctured plane: the class of the angular form is not zero.
* The line: `χ' dx` has a class in the cohomology with compact supports that is not zero. The same
  is true in every open set that contains `[0, 1]`.
* Coefficients: `H¹` of the circle with values in `ℂ` has complex dimension 1, and it has finite
  dimension for the values in a normed space that is not Euclidean.
-/

open Set Filter MeasureTheory Module Bundle
open scoped Manifold Topology ManifoldOrientation
open FormExamples MetricExamples

local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)
local notation "𝓣" => ModelWithCorners.prod (𝓡 1) (𝓡 1)
local notation "μ𝓣" => riemannianVolume 𝓣 (Circle × Circle)

namespace HodgeExamples

/-! ### The circle -/

/-- **`H⁰` of the circle has dimension 1.** -/
theorem finrank_deRham_circle_zero : finrank ℝ (DeRhamCohomology (𝓡 1) Circle ℝ 0 ℝ) = 1 := by
  rw [DeRhamCohomology.finrank_zero, finrank_self]

/-- **`H¹` of the circle has dimension 1.** -/
theorem finrank_deRham_circle_one : finrank ℝ (DeRhamCohomology (𝓡 1) Circle ℝ 1 ℝ) = 1 := by
  rw [← DeRhamCohomology.finrank_harmonic (I := 𝓡 1) (M := Circle)
    isLocallyHaarOn_riemannianVolume, finrank_harmonic_circle_one]

/-- `H²` of the circle is zero. -/
example : Subsingleton (DeRhamCohomology (𝓡 1) Circle ℝ 2 ℝ) :=
  DeRhamCohomologyOn.subsingleton_of_finrank_lt (by simp) isOpen_univ

/-- The circle is not diffeomorphic to the line, since `H¹` of the line is zero. -/
example : IsEmpty (Circle ≃ₘ^∞⟮𝓡 1, 𝓘(ℝ, ℝ)⟯ ℝ) := by
  refine ⟨fun Φ => ?_⟩
  have h1 := (DeRhamCohomology.congr ℝ 1 ℝ Φ).finrank_eq
  have := DeRhamCohomology.subsingleton_vectorSpace (E := ℝ) (F := ℝ) (n := 0) (𝕜 := ℝ)
  rw [finrank_deRham_circle_one, finrank_zero_of_subsingleton] at h1
  exact zero_ne_one h1

/-- `H¹` of the circle with compact supports has dimension 1. -/
example : finrank ℝ (DeRhamCohomologyCompact (𝓡 1) ℝ 1 ℝ (univ : Set Circle)) = 1 := by
  rw [(DeRhamCohomologyCompact.equivOfCompactSpace (𝓡 1) Circle ℝ 1 ℝ).finrank_eq,
    finrank_deRham_circle_one]

/-- `H¹` of the circle with complex coefficients has complex dimension 1. -/
theorem finrank_deRham_circle_one_complex :
    finrank ℂ (DeRhamCohomology (𝓡 1) Circle ℂ 1 ℂ) = 1 := by
  rw [DeRhamCohomologyOn.finrank_complex, finrank_deRham_circle_one]

/-- The norm of the coefficients need not come from an inner product. -/
example : FiniteDimensional ℝ (DeRhamCohomology (𝓡 1) Circle (Fin 2 → ℝ) 1 ℝ) :=
  DeRhamCohomology.finiteDimensional (𝓡 1) Circle (Fin 2 → ℝ) 1 ℝ

/-- Let `f` be a smooth map of the circle to `M` and `ℓ` a linear form on `F`. For a closed form `ω`
with values in `F` the classes of `f^* (ℓ ω)` and of `ℓ (f^* ω)` on the circle are equal. -/
example {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [BoundarylessManifold I M] {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : Circle → M} (hf : ContMDiff (𝓡 1) I ∞ f) (ℓ : F →L[ℝ] ℝ)
    (c : DeRhamCohomology I M F 1 ℝ) : DeRhamCohomology.map hf (DeRhamCohomologyOn.mapCoeff ℓ c) =
      DeRhamCohomologyOn.mapCoeff ℓ (DeRhamCohomology.map hf c) :=
  DeRhamCohomologyOn.map_mapCoeff _ _ ℓ c

/-! ### The torus -/

theorem mextDeriv_angleForm_eq_zero {p : Circle × Circle → Circle}
    (hp : ContMDiff 𝓣 (𝓡 1) ∞ p) : mextDeriv 𝓣 (angleForm p) = 0 :=
  funext (mextDeriv_angleForm hp)

theorem mextDeriv_circleForm_eq_zero : mextDeriv (𝓡 1) circleForm = 0 :=
  funext fun _ => ContinuousAlternatingMap.eq_zero_of_finrank_lt (V := EuclideanSpace ℝ (Fin 1))
    (by simp) _

/-- The class of `dθ₁` is the pullback of the class of `dθ` under the first projection. -/
example : DeRhamCohomology.map contMDiff_fst
    (.of ℝ contMDiffFormOn_circleForm mextDeriv_circleForm_eq_zero) =
      DeRhamCohomology.of ℝ (contMDiffFormOn_angleForm contMDiff_fst)
        (mextDeriv_angleForm_eq_zero contMDiff_fst) := by
  rw [DeRhamCohomology.map_of]
  rfl

/-- The forms `dθ₁` and `dθ₂` are orthogonal to each other in `L²`: `dθ₂ = *dθ₁` and
`*dθ₂ = -dθ₁`. -/
theorem inner_angleForm : inner ℝ (memLpForm_angleForm contMDiff_fst).toLp
    (memLpForm_angleForm contMDiff_snd).toLp = 0 := by
  set u := (memLpForm_angleForm contMDiff_fst).toLp
  let S := LpForm.hodgeStar (F := ℝ) (p := 2) ℝ torusOrientation.isOrientationOn
    (show μ𝓣 univᶜ = 0 by simp) finrank_torus_eq
  have h1 : S u = (memLpForm_angleForm contMDiff_snd).toLp := hodgeStar_toLp_angleForm_fst
  have h2 : S (S u) = -u := (LpForm.hodgeStar_hodgeStar torusOrientation.isOrientationOn _
    finrank_torus_eq finrank_torus_eq u).trans (by simp)
  rw [← h1]
  have h3 : inner ℝ (S u) (S (S u)) = inner ℝ u (S u) := S.inner_map_map u (S u)
  rw [h2, inner_neg_right, real_inner_comm] at h3
  linarith

/-- **The classes of `dθ₁` and `dθ₂` in `H¹` of the torus are linearly independent.** -/
theorem linearIndependent_torus : LinearIndependent ℝ
    ![DeRhamCohomology.of ℝ (contMDiffFormOn_angleForm contMDiff_fst)
        (mextDeriv_angleForm_eq_zero contMDiff_fst),
      DeRhamCohomology.of ℝ (contMDiffFormOn_angleForm contMDiff_snd)
        (mextDeriv_angleForm_eq_zero contMDiff_snd)] := by
  have hμ : IsLocallyHaarOn 𝓣 univ μ𝓣 := isLocallyHaarOn_riemannianVolume
  obtain ⟨h1, h2⟩ := angleForm_mem_ker_hodgeLaplacian
  rw [LpForm.ker_hodgeLaplacian hμ] at h1 h2
  let L := (LpForm.harmonic 𝓣 ℝ μ𝓣 univ ℝ 1).subtype ∘ₗ
    (DeRhamCohomology.equivHarmonic ℝ 1 ℝ hμ).toLinearMap
  have h3 {p : Circle × Circle → Circle} (hp : ContMDiff 𝓣 (𝓡 1) ∞ p)
      (h : (memLpForm_angleForm hp).toLp ∈ LpForm.harmonic 𝓣 ℝ μ𝓣 univ ℝ 1) :
      L (.of ℝ (contMDiffFormOn_angleForm hp) (mextDeriv_angleForm_eq_zero hp)) =
        (memLpForm_angleForm hp).toLp :=
    congrArg Subtype.val (DeRhamCohomology.equivHarmonic_of hμ _ _ (memLpForm_angleForm hp) h)
  have h4 : (memLpForm_angleForm contMDiff_snd).toLp ≠ 0 := by
    rw [← hodgeStar_toLp_angleForm_fst, map_ne_zero_iff _ (LinearIsometryEquiv.injective _)]
    exact toLp_angleForm_fst_ne_zero
  refine LinearIndependent.of_comp L (linearIndependent_of_ne_zero_of_inner_eq_zero ?_ ?_)
  · intro i
    fin_cases i
    · exact (h3 contMDiff_fst h1).trans_ne toLp_angleForm_fst_ne_zero
    · exact (h3 contMDiff_snd h2).trans_ne h4
  · intro i j hij
    have h5 := inner_angleForm
    rw [← h3 contMDiff_fst h1, ← h3 contMDiff_snd h2] at h5
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact h5
    · exact (real_inner_comm _ _).trans h5
    · exact absurd rfl hij

/-- `H¹` of the torus has at least dimension 2. -/
theorem two_le_finrank_deRham_torus :
    2 ≤ finrank ℝ (DeRhamCohomology 𝓣 (Circle × Circle) ℝ 1 ℝ) := by
  have := DeRhamCohomology.finiteDimensional 𝓣 (Circle × Circle) ℝ 1 ℝ
  simpa using linearIndependent_torus.fintype_card_le_finrank

/-! ### Local exactness and a cover by two sets -/

/-- On the circle there are closed forms of degree 1 that are not exact. But every point has a
connected open neighbourhood on which the closed forms of degree 1 are exact. -/
example : closedForms (𝓡 1) ℝ 1 ℝ (isOpen_univ (X := Circle)) ≠ exactForms (𝓡 1) ℝ ℝ isOpen_univ 1 ∧
    ∀ z : Circle, ∃ (U : Set Circle) (hU : IsOpen U), z ∈ U ∧ IsPreconnected U ∧
      closedForms (𝓡 1) ℝ 1 ℝ hU = exactForms (𝓡 1) ℝ ℝ hU 1 := by
  refine ⟨fun h => ?_, fun z => ?_⟩
  · have h1 : Subsingleton (DeRhamCohomology (𝓡 1) Circle ℝ 1 ℝ) := by
      refine subsingleton_of_forall_eq 0 fun c => ?_
      obtain ⟨ω, rfl⟩ := DeRhamCohomologyOn.mk_surjective c
      exact DeRhamCohomologyOn.mk_eq_zero_iff.2 (h ▸ ω.2)
    exact zero_ne_one ((finrank_zero_of_subsingleton (R := ℝ)).symm.trans finrank_deRham_circle_one)
  · obtain ⟨U, hU, hz, -, hc, h⟩ :=
      exists_isOpen_forall_closedForms (I := 𝓡 1) (F := ℝ) (𝕜 := ℝ) isOpen_univ (mem_univ z)
    exact ⟨U, hU, hz, hc, h 0⟩

/-- Let `M` be the union of the open sets `U` and `V`. A smooth form on `U ∩ V` is the difference of
a smooth form on `V` and a smooth form on `U`. -/
example {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M] [T2Space M]
    [SigmaCompactSpace M] {n : ℕ} {U V : Set M} (hU : IsOpen U) (hV : IsOpen V)
    (hUV : U ∪ V = univ) {β : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] ℝ}
    (hβ : ContMDiffFormOn I ∞ β (U ∩ V)) :
    ∃ α α' : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] ℝ, ContMDiffFormOn I ∞ α U ∧
      ContMDiffFormOn I ∞ α' V ∧ ∀ x ∈ U ∩ V, β x = α' x - α x := by
  let Q (i : Bool) : Set M := bif i then V else U
  let ω (i j : Bool) (x : M) : TangentSpace I x [⋀^Fin n]→L[ℝ] ℝ :=
    if i = j then 0 else bif j then β x else -β x
  obtain ⟨α, h1, h2⟩ := exists_contMDiffFormOn_sub_eq_of_cocycle (I := I) (Q := Q) (ω := ω)
    (by rintro (_ | _); exacts [hU, hV]) (by rw [← hUV, union_comm, union_eq_iUnion])
    (by
      rintro (_ | _) (_ | _)
      exacts [.zero, hβ, (hβ.mono (inter_comm V U).le).neg, .zero])
    (by rintro (_ | _) (_ | _) (_ | _) x - <;> simp [ω])
  exact ⟨α false, α true, h1 false, h1 true, fun x hx => h2 false true x hx⟩

/-! ### The punctured plane -/

theorem angularForm_mem_closedForms :
    angularForm ∈ closedForms 𝓘(ℝ, ℂ) ℝ 1 ℝ (isOpen_compl_singleton (x := (0 : ℂ))) := by
  have hμ := isLocallyHaarOn_univ_of_isAddHaar (volume : Measure ℂ)
  have h1 : ContMDiffFormOn 𝓘(ℝ, ℂ) ∞ angularForm {0}ᶜ :=
    (contMDiffFormOn_iff_contDiffOn isOpen_compl_singleton (by simp)).2 contDiffOn_angularForm
  exact ⟨h1, weak_angularForm.mextDeriv_eqOn hμ (subset_univ _) (h1.of_le (by simp)) .zero⟩

/-- **The class of the angular form in `H¹` of the punctured plane is not zero.** -/
theorem mk_angularForm_ne_zero :
    DeRhamCohomologyOn.mk ⟨angularForm, angularForm_mem_closedForms⟩ ≠ 0 := fun h => by
  have hμ := isLocallyHaarOn_univ_of_isAddHaar (volume : Measure ℂ)
  obtain ⟨-, h1⟩ := (mem_locExact_iff_mem_exactForms hμ (subset_univ _) _
    angularForm_mem_closedForms).2 (DeRhamCohomologyOn.mk_eq_zero_iff.1 h)
  exact not_exact_angularForm h1

/-! ### The line, compact supports -/

/-- The form `χ' dx` has compact support in every open set that contains `[0, 1]`. -/
theorem smoothTransition_mem_compactClosedForms {O : Set ℝ} (hO : IsOpen O) (h01 : Icc 0 1 ⊆ O) :
    (fun x => deriv Real.smoothTransition x • dt) ∈ compactClosedForms 𝓘(ℝ, ℝ) ℝ 1 ℝ O := by
  have h1 : ContDiff ℝ ∞ (deriv Real.smoothTransition) :=
    ((contDiff_infty_iff_deriv.1 Real.smoothTransition.contDiff).2 : _)
  have h2 : ContMDiffFormOn 𝓘(ℝ, ℝ) ∞ (fun x => deriv Real.smoothTransition x • dt) univ :=
    (contMDiffFormOn_iff_contDiffOn isOpen_univ (by simp)).2 (h1.smul contDiff_const).contDiffOn
  refine ⟨(h2.mono (subset_univ O)).isTestForm hO isCompact_Icc h01 fun x hx => ?_, funext fun x =>
      ContinuousAlternatingMap.eq_zero_of_finrank_lt (V := ℝ) (by simp) _⟩
  have h3 : deriv Real.smoothTransition x = 0 := by
    rw [mem_Icc, not_and_or, not_le, not_le] at hx
    obtain hx | hx := hx
    · have h4 : Real.smoothTransition =ᶠ[𝓝 x] fun _ => 0 :=
        (eventually_lt_nhds hx).mono fun y hy => Real.smoothTransition.zero_of_nonpos hy.le
      exact h4.deriv_eq.trans (deriv_const x 0)
    · have h4 : Real.smoothTransition =ᶠ[𝓝 x] fun _ => 1 :=
        (eventually_gt_nhds hx).mono fun y hy => Real.smoothTransition.one_of_one_le hy.le
      exact h4.deriv_eq.trans (deriv_const x 1)
  exact (congrArg (· • dt) h3).trans (zero_smul ℝ dt)

/-- **The class of `χ' dx` in the cohomology with compact supports of the line is not zero.** -/
theorem mk_smoothTransition_ne_zero : DeRhamCohomologyCompact.mk
    ⟨_, smoothTransition_mem_compactClosedForms isOpen_univ (subset_univ _)⟩ ≠ 0 := fun h => by
  obtain ⟨α, h1, h2⟩ := DeRhamCohomologyCompact.mk_succ_eq_zero_iff.1 h
  -- `χ - α` is constant
  have h3 : ContMDiffFormOn 𝓘(ℝ, ℝ) ∞ (mzeroForm 𝓘(ℝ, ℝ) Real.smoothTransition) univ :=
    (contMDiffFormOn_mzeroForm_iff isOpen_univ le_rfl).2
      Real.smoothTransition.contDiff.contMDiff.contMDiffOn
  have h4 : (fun x => mzeroForm 𝓘(ℝ, ℝ) Real.smoothTransition x - α x) ∈
      closedForms 𝓘(ℝ, ℝ) ℝ 0 ℝ isOpen_univ := by
    have hμ := isLocallyHaarOn_univ_of_isAddHaar (volume : Measure ℝ)
    have h5 := h3.sub h1.contMDiffFormOn
    refine ⟨h5, MHasWeakExtDeriv.mextDeriv_eqOn ?_ hμ subset_rfl (h5.of_le (by simp)) .zero⟩
    refine (weak_smoothTransition.sub (MHasWeakExtDeriv.of_contMDiffFormOn isOpen_univ
      (h1.contMDiffFormOn.of_le (by simp)))).congr (fun _ _ => rfl) fun x _ => ?_
    exact sub_eq_zero.2 (congrFun h2 x).symm
  obtain ⟨c, hc⟩ := DeRhamCohomologyOn.exists_eq_const isPreconnected_univ h4
  obtain ⟨R, hR⟩ := h1.hasCompactFormSupport.isBounded.subset_closedBall 0
  have h5 (x : ℝ) (hx : |R| < |x|) : Real.smoothTransition x = c := by
    have h6 : α x = 0 := by
      by_contra h7
      have h8 := hR (subset_closure h7)
      rw [mem_closedBall_zero_iff, Real.norm_eq_abs] at h8
      linarith [le_abs_self R]
    have h7 := DFunLike.congr_fun (hc x trivial) 0
    simpa [h6] using h7
  have h6 := h5 (|R| + 1) (by rw [abs_of_pos (a := |R| + 1) (by positivity)]; linarith)
  have h7 := h5 (-(|R| + 1)) (by
    rw [abs_neg, abs_of_pos (a := |R| + 1) (by positivity)]
    linarith)
  rw [Real.smoothTransition.one_of_one_le (by linarith [abs_nonneg R])] at h6
  rw [Real.smoothTransition.zero_of_nonpos (by linarith [abs_nonneg R])] at h7
  exact one_ne_zero (h6.trans h7.symm)

/-- **The class of `χ' dx` with compact supports in an open set** `O` that contains `[0, 1]` is not
zero, since its extension by zero to the line is not zero. -/
theorem mk_smoothTransition_ne_zero_of_isOpen {O : Set ℝ} (hO : IsOpen O) (h01 : Icc 0 1 ⊆ O) :
    DeRhamCohomologyCompact.mk ⟨_, smoothTransition_mem_compactClosedForms hO h01⟩ ≠ 0 := fun h =>
  mk_smoothTransition_ne_zero
    ((congrArg (DeRhamCohomologyCompact.extend (subset_univ O)) h).trans (map_zero _))

/-- So `χ' dx` has no primitive with compact support in `(-1, 2)` that is locally in `L²`, either:
from such a primitive one would get a smooth one. The measure is the Lebesgue measure of the line.
-/
example : ¬ ∃ v : ℝ → ℝ [⋀^Fin 0]→L[ℝ] ℝ,
    MHasWeakExtDeriv 𝓘(ℝ, ℝ) (Ioo (-1) 2) v (fun x => deriv Real.smoothTransition x • dt) ∧
      LocMemLpFormOn 𝓘(ℝ, ℝ) v 2 volume (Ioo (-1) 2) ∧
        ∃ K : Set ℝ, IsCompact K ∧ K ⊆ Ioo (-1) 2 ∧ ∀ᵐ x, x ∈ Ioo (-1) 2 \ K → v x = 0 := fun h =>
  mk_smoothTransition_ne_zero_of_isOpen isOpen_Ioo (Icc_subset_Ioo (by norm_num) (by norm_num))
    ((DeRhamCohomologyCompact.mk_eq_zero_iff_exists_weak
      (isLocallyHaarOn_univ_of_isAddHaar volume) (subset_univ _) isOpen_Ioo).2 h)

/-- The form `1_{[0, 1]} dx` has the class of a smooth form with compact support in `(-1, 2)`. -/
example : ∃ (s : ℝ → ℝ [⋀^Fin 1]→L[ℝ] ℝ) (g : ℝ → ℝ [⋀^Fin 0]→L[ℝ] ℝ),
    s ∈ compactClosedForms 𝓘(ℝ, ℝ) ℝ 1 ℝ (Ioo (-1 : ℝ) 2) ∧ MemLpForm 𝓘(ℝ, ℝ) g 2 volume ∧
      (∃ K, IsCompact K ∧ K ⊆ Ioo (-1) 2 ∧ ∀ x ∉ K, g x = 0) ∧
        MHasWeakExtDeriv 𝓘(ℝ, ℝ) univ g fun x => (Icc 0 1).indicator (fun _ => dt) x - s x := by
  have h1 : Icc (0 : ℝ) 1 ⊆ Ioo (-1) 2 := Icc_subset_Ioo (by norm_num) (by norm_num)
  obtain ⟨ω, g, h⟩ := DeRhamCohomologyCompact.exists_mhasWeakExtDeriv_sub ℝ
    (isLocallyHaarOn_univ_of_isAddHaar volume) (subset_univ _)
    ((memLpForm_indicator_dt 2).locMemLpFormOn _) (weak_indicator_dt isOpen_Ioo) isCompact_Icc h1
    (Eventually.of_forall fun x hx => indicator_of_notMem hx.2 _)
  exact ⟨ω.1, g, ω.2, h⟩

end HodgeExamples
