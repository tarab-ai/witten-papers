/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Hodge.LocClosed
import Geomlib.Hodge.MayerVietoris

/-!
# Duality between closed forms and coclosed forms with compact support

Let `O` be an open subset of a Riemannian manifold. The pairing `⟨u, φ⟩ = ∫ ⟨u, φ⟩ dμ` of a form `u`
that is locally in `L²` on `O` with a form `φ` in `L²` with compact support in `O` identifies the
closed forms modulo the exact forms with the full algebraic dual space of the coclosed forms modulo
the coexact forms. There is no condition on `O` and none of finite dimension. No orientation is
needed; with an orientation the star operator makes the second space the cohomology with compact
support in the complementary degree, and one gets Poincaré duality for the de Rham cohomology:
`DeRhamCohomologyOn.poincareDuality` in `Geomlib.Hodge.PoincareDuality`.

The proof uses that the coexact forms in a fixed compact set are a closed subspace, which follows
from the countable dimension of the cohomology (`Geomlib.Hodge.MayerVietoris`) by Baire's theorem.

## Main statements

* `LpForm.isClosed_compactCoexact_inf`, `LpForm.exists_codiff_primitive_bound`: closed range and a
  primitive with a bound, for forms with support in a fixed compact set.
* `LpForm.exists_mhasWeakExtDeriv_iff`: `u` is exact if and only if `⟨u, φ⟩ = 0` for all coclosed
  forms `φ` with compact support.
* `LpForm.exists_closed_eq`: every linear functional on the coclosed forms that vanishes on the
  coexact forms is given by a closed form.
* `LpForm.mem_compactCoexact_iff_forall_closed`: a coclosed form is coexact if and only if it is
  orthogonal to all closed forms.
* `LpForm.dualityEquiv`: the isomorphism, which is conjugate linear.
* `LpForm.finrank_locClosed_quotient_eq`: the dimensions are equal.
* `MHasWeakExtDeriv.exists_ae_eq_const`: a function with derivative 0 on a connected open set is
  constant; `LpForm.finrank_locClosed_zero_quotient` and
  `LpForm.finrank_compactCoclosed_zero_quotient`: the dimensions in degree 0.
* `LpForm.exists_mhasWeakExtDeriv_of_convex`: on a set that is convex in a chart every closed form
  of positive degree is exact.
-/

open Set Filter MeasureTheory Module Bundle Metric
open scoped Manifold Topology ENNReal NNReal

local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [MeasurableSpace M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [BorelSpace M] [IsManifold I ∞ M] [BoundarylessManifold I M] [SecondCountableTopology M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F] {n : ℕ}
  {μ : Measure M} {O : Set M} {L : Set M}
  {𝕜 : Type*} [RCLike 𝕜] [InnerProductSpace 𝕜 F] [IsScalarTower ℝ 𝕜 F] [FiniteDimensional 𝕜 F]

namespace LpForm

/-! ### Closed ranges for forms with compact support -/

/-- The coclosed forms which vanish outside a compact subset of `O` are a closed subspace, contained
in the coexact forms up to a space of countable dimension. -/
private theorem hypotheses (hμ : IsLocallyHaarOn I univ μ) (hO : IsOpen O) {K : ℕ →o Set M}
    (hK : ∀ j, IsCompact (K j)) (hKO : ∀ j, K j ⊆ O) (h : ∀ L, IsCompact L → L ⊆ O → ∃ j, L ⊆ K j)
    (L : Set M) (n : ℕ) :
    (codiff I F n μ univ 𝕜).IsClosed ∧
    (∀ j, IsClosed (supportedInHom I F (n + 1) 2 μ 𝕜 K j : Set (LpForm I F (n + 1) 2 μ))) ∧
    (compactCoclosed I F μ O 𝕜 n ⊓ supportedIn I F n 2 μ L 𝕜).CountableMod
      ((codiff I F n μ univ 𝕜).rangeOn (supportedInHom I F (n + 1) 2 μ 𝕜 K)) := by
  refine ⟨isClosed_codiff hμ, fun j => isClosed_supportedIn (hK j).measurableSet, ?_⟩
  rw [← compactCoexact_eq_rangeOn hK hKO h]
  exact (countableCohomology hμ hO n).mono inf_le_left le_rfl

/-- **The coexact forms with support in a compact set are a closed subspace.** -/
theorem isClosed_compactCoexact_inf (hμ : IsLocallyHaarOn I univ μ) (hO : IsOpen O)
    (hL : IsCompact L) (hLO : L ⊆ O) (n : ℕ) :
    IsClosed ((compactCoexact I F n μ O 𝕜 ⊓ supportedIn I F n 2 μ L 𝕜 :
      Submodule 𝕜 (LpForm I F n 2 μ)) : Set (LpForm I F n 2 μ)) := by
  have := Manifold.locallyCompact_of_finiteDimensional (M := M) I
  obtain ⟨K, hK, -, hKO, hKe⟩ := hO.exists_exhaustion
  obtain ⟨h1, h2, h3⟩ := hypotheses (F := F) (𝕜 := 𝕜) hμ hO hK hKO hKe L n
  have h4 := isClosed_compactCoclosed_inf (F := F) (𝕜 := 𝕜) hμ hL hLO n
  have h5 := LinearPMap.isClosed_rangeOn_inf h1 h2 h4 h3
  rwa [← compactCoexact_eq_rangeOn hK hKO hKe, ← inf_assoc,
    inf_eq_left.2 (compactCoexact_le hμ n)] at h5

/-- **The cohomology with supports in a compact set has finite dimension**: the coexact forms with
compact support in `O` have finite codimension in the coclosed forms that vanish outside `L`. -/
theorem finiteDimensional_compactCoclosed_quotient (hμ : IsLocallyHaarOn I univ μ) (hO : IsOpen O)
    (hL : IsCompact L) (hLO : L ⊆ O) (n : ℕ) :
    FiniteDimensional 𝕜 (↥(compactCoclosed I F μ O 𝕜 n ⊓ supportedIn I F n 2 μ L 𝕜) ⧸
      (compactCoexact I F n μ O 𝕜).comap (Submodule.subtype _)) := by
  have := Manifold.locallyCompact_of_finiteDimensional (M := M) I
  obtain ⟨K, hK, -, hKO, hKe⟩ := hO.exists_exhaustion
  obtain ⟨h1, h2, h3⟩ := hypotheses (F := F) (𝕜 := 𝕜) hμ hO hK hKO hKe L n
  have h4 := isClosed_compactCoclosed_inf (F := F) (𝕜 := 𝕜) hμ hL hLO n
  have h5 := LinearPMap.finiteDimensional_quotient_rangeOn h1 h2 h4 h3
  rwa [← compactCoexact_eq_rangeOn hK hKO hKe] at h5

/-- **Primitives with bounds and with controlled supports.** For every compact subset `L` of `O`
there are a compact subset `L'` of `O` and a constant `C` such that every coexact form `φ` with
support in `L` is `δψ` with a form `ψ` with support in `L'` and `‖ψ‖ ≤ C ‖φ‖`. -/
theorem exists_codiff_primitive_bound (hμ : IsLocallyHaarOn I univ μ) (hO : IsOpen O)
    (hL : IsCompact L) (hLO : L ⊆ O) (n : ℕ) :
    ∃ (L' : Set M) (C : ℝ), IsCompact L' ∧ L ⊆ L' ∧ L' ⊆ O ∧
      ∀ φ ∈ compactCoexact I F n μ O 𝕜 ⊓ supportedIn I F n 2 μ L 𝕜,
        ∃ ψ ∈ supportedIn I F (n + 1) 2 μ L' 𝕜, (ψ, φ) ∈ (codiff I F n μ univ 𝕜).graph ∧
          ‖ψ‖ ≤ C * ‖φ‖ := by
  have := Manifold.locallyCompact_of_finiteDimensional (M := M) I
  obtain ⟨K, hK, -, hKO, hKe⟩ := hO.exists_exhaustion
  obtain ⟨h1, h2, h3⟩ := hypotheses (F := F) (𝕜 := 𝕜) hμ hO hK hKO hKe L n
  have h4 := isClosed_compactCoclosed_inf (F := F) (𝕜 := 𝕜) hμ hL hLO n
  obtain ⟨j, C, h5⟩ := LinearPMap.exists_bound_of_mem_rangeOn h1 h2 h4 h3
  obtain ⟨i, hi⟩ := hKe L hL hLO
  refine ⟨K j ∪ L, C, (hK j).union hL, subset_union_right, union_subset (hKO j) hLO,
    fun φ hφ => ?_⟩
  have h6 := hφ.1
  rw [compactCoexact_eq_rangeOn hK hKO hKe] at h6
  obtain ⟨x, hx, hxφ, hxC⟩ := h5 φ ⟨h6, compactCoexact_le hμ n hφ.1, hφ.2⟩
  refine ⟨x, supportedIn_mono subset_union_left hx, ?_, hxC⟩
  rw [← hxφ]
  exact LinearPMap.mem_graph _ x

/-! ### Functionals on forms with compact support -/

omit [CompleteSpace F] [T2Space M] [FiniteDimensional 𝕜 F] [MeasurableSpace E] [BorelSpace E] in
variable (𝕜) in
/-- The pairing `φ ↦ ∫ ⟨u, φ⟩ dμ` of a form `u` that is locally in `L²` on `O` with the forms in
`L²` with compact support in `O`. -/
noncomputable def pairing {u : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F}
    (hu : LocMemLpFormOn I u 2 μ O) : compactlySupportedIn I F n 2 μ O 𝕜 →ₗ[𝕜] 𝕜 where
  toFun φ := ∫ x, formInner 𝕜 (u x) ((φ : LpForm I F n 2 μ) x) ∂μ
  map_add' φ ψ := by
    rw [← integral_add (integrable_formInner_of_mem hu φ.2) (integrable_formInner_of_mem hu ψ.2)]
    refine integral_congr_ae ((coeFn_add (φ : LpForm I F n 2 μ) ψ).mono fun x hx => ?_)
    dsimp only
    rw [← formInner_add_right, ← hx]
    rfl
  map_smul' c φ := by
    rw [RingHom.id_apply, ← integral_smul]
    refine integral_congr_ae ((coeFn_smul c (φ : LpForm I F n 2 μ)).mono fun x hx => ?_)
    dsimp only
    rw [smul_eq_mul, ← formInner_smul_right, ← hx]
    rfl

omit [CompleteSpace F] [T2Space M] [FiniteDimensional 𝕜 F] [MeasurableSpace E] [BorelSpace E] in
theorem pairing_apply {u : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F}
    (hu : LocMemLpFormOn I u 2 μ O) (φ : compactlySupportedIn I F n 2 μ O 𝕜) :
    pairing 𝕜 hu φ = ∫ x, formInner 𝕜 (u x) ((φ : LpForm I F n 2 μ) x) ∂μ := rfl

omit [CompleteSpace F] [FiniteDimensional 𝕜 F] [MeasurableSpace E] [BorelSpace E] in
variable (𝕜) in
/-- The restriction to a compact subset of `O` of a form which is locally in `L²` on `O`. -/
theorem exists_mem_supportedIn_eq {u : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F}
    (hu : LocMemLpFormOn I u 2 μ O) (hL : IsCompact L) (hLO : L ⊆ O) :
    ∃ φ ∈ supportedIn I F n 2 μ L 𝕜, ∀ᵐ x ∂μ, x ∈ L → φ x = u x := by
  classical
  have h1 : MemLpForm I (fun x => if x ∈ L then u x else 0) 2 μ := by
    refine LocMemLpFormOn.memLpForm (O := L) (fun K hKL hK => ?_) hL subset_rfl
      (Eventually.of_forall fun x hx => ite_eq_right hx)
    refine (hu K (hKL.trans hLO) hK).congr_ae ?_
    filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
    exact (ite_eq_left (hKL hx)).symm
  exact ⟨h1.toLp, (toLp_mem_supportedIn_iff h1).2
    (Eventually.of_forall fun x hx => ite_eq_right hx),
      (coeFn_toLp h1).mono fun x hx hxL => hx.trans (ite_eq_left hxL)⟩

omit [CompleteSpace F] [FiniteDimensional 𝕜 F] [MeasurableSpace E] [BorelSpace E] in
/-- The pairing is bounded on the forms with support in a compact subset of `O`. -/
theorem exists_norm_integral_formInner_le {u : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F}
    (hu : LocMemLpFormOn I u 2 μ O) (hL : IsCompact L) (hLO : L ⊆ O) :
    ∃ C : ℝ, ∀ φ ∈ supportedIn I F n 2 μ L 𝕜, ‖∫ x, formInner 𝕜 (u x) (φ x) ∂μ‖ ≤ C * ‖φ‖ := by
  obtain ⟨ψ, -, hψ⟩ := exists_mem_supportedIn_eq 𝕜 hu hL hLO
  refine ⟨‖ψ‖, fun φ hφ => ?_⟩
  rw [← integral_formInner_congr_left hφ hψ, ← inner_def]
  exact norm_inner_le_norm _ _

omit [CompleteSpace F] [FiniteDimensional 𝕜 F] [MeasurableSpace E] [BorelSpace E] in
/-- A form that is locally in `L²` on `O` and orthogonal to all forms in `L²` with compact support
in `O` is zero almost everywhere on `O`. -/
theorem ae_eq_zero_of_forall_integral_eq_zero (hO : IsOpen O)
    {u : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F} (hu : LocMemLpFormOn I u 2 μ O)
    (h : ∀ φ ∈ compactlySupportedIn I F n 2 μ O 𝕜, ∫ x, formInner 𝕜 (u x) (φ x) ∂μ = 0) :
    ∀ᵐ x ∂μ, x ∈ O → u x = 0 := by
  have := Manifold.locallyCompact_of_finiteDimensional (M := M) I
  obtain ⟨K, hK, -, hKO, hKe⟩ := hO.exists_exhaustion
  have h1 (j : ℕ) : ∀ᵐ x ∂μ, x ∈ K j → u x = 0 := by
    obtain ⟨ψ, hψ, hψu⟩ := exists_mem_supportedIn_eq 𝕜 hu (hK j) (hKO j)
    have h2 := h ψ ⟨K j, hK j, hKO j, hψ⟩
    rw [← integral_formInner_congr_left hψ hψu, ← inner_def, inner_self_eq_zero] at h2
    filter_upwards [hψu, h2 ▸ coeFn_zero (I := I) (F := F) (n := n) (p := 2) (μ := μ)]
      with x h3 h4 hx
    rw [← h3 hx, h4]
  filter_upwards [ae_all_iff.2 h1] with x hx hxO
  obtain ⟨j, hj⟩ := hKe {x} isCompact_singleton (singleton_subset_iff.2 hxO)
  exact hx j (hj rfl)

omit [CompleteSpace F] [FiniteDimensional 𝕜 F] [MeasurableSpace E] [BorelSpace E] in
/-- **Riesz' theorem for forms with compact support.** Let `S` be a space of forms in `L²` with
compact support in `O` such that the elements with support in `L` are a closed set, for every
compact subset `L` of `O`. Every linear functional on `S` which is bounded on these closed subspaces
is `φ ↦ ∫ ⟨w, φ⟩ dμ` with a form `w` that is locally in `L²` on `O`. -/
theorem exists_locMemLpFormOn_eq [CompleteSpace F] (hO : IsOpen O)
    {S : Submodule 𝕜 (LpForm I F n 2 μ)} (hSO : S ≤ compactlySupportedIn I F n 2 μ O 𝕜)
    (hS : ∀ L, IsCompact L → L ⊆ O → IsClosed ((S ⊓ supportedIn I F n 2 μ L 𝕜 :
      Submodule 𝕜 (LpForm I F n 2 μ)) : Set (LpForm I F n 2 μ)))
    (ℓ : S →ₗ[𝕜] 𝕜) (hℓ : ∀ L, IsCompact L → L ⊆ O → ∃ C : ℝ, ∀ φ : S,
      (φ : LpForm I F n 2 μ) ∈ supportedIn I F n 2 μ L 𝕜 → ‖ℓ φ‖ ≤ C * ‖(φ : LpForm I F n 2 μ)‖) :
    ∃ w : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F, LocMemLpFormOn I w 2 μ O ∧
      ∀ φ : S, ∫ x, formInner 𝕜 (w x) ((φ : LpForm I F n 2 μ) x) ∂μ = ℓ φ := by
  have := Manifold.locallyCompact_of_finiteDimensional (M := M) I
  obtain ⟨K, hK, -, hKO, hKe⟩ := hO.exists_exhaustion
  have h1 (j : ℕ) : IsClosed (supportedInHom I F n 2 μ 𝕜 K j : Set (LpForm I F n 2 μ)) :=
    isClosed_supportedIn (hK j).measurableSet
  have h2 (j : ℕ) := hS (K j) (hK j) (hKO j)
  have h3 (j : ℕ) := hℓ (K j) (hK j) (hKO j)
  obtain ⟨v, hv, hc, hvℓ⟩ := Submodule.exists_compatible_representatives h1 h2 ℓ h3
  have h4 (j : ℕ) : ∀ᵐ x ∂μ, x ∈ K j → v (j + 1) x = v j x := by
    have h5 : v (j + 1) - v j ∈ (supportedIn I F n 2 μ (K j) 𝕜)ᗮ := by
      refine (Submodule.mem_orthogonal' _ _).2 fun φ hφ => ?_
      rw [inner_sub_left, hc j φ hφ, sub_self]
    rw [orthogonal_supportedIn (hK j).measurableSet, mem_supportedIn_iff] at h5
    filter_upwards [h5, coeFn_sub (v (j + 1)) (v j)] with x hx hx' hxK
    rw [← sub_eq_zero, ← hx']
    exact hx (notMem_compl_iff.2 hxK)
  obtain ⟨w, hw, hwv⟩ := exists_locMemLpFormOn_of_compatible hKe h4
  refine ⟨w, hw, fun φ => ?_⟩
  obtain ⟨j, hj⟩ := (mem_compactlySupportedIn_iff_exists_nat hK hKO hKe).1 (hSO φ.2)
  rw [← hvℓ j φ hj, inner_def]
  exact integral_formInner_congr_left hj (hwv j)

/-- A linear functional that is zero on a closed subspace of finite codimension is bounded. -/
private theorem exists_bound_of_quotient {Y : Type*} [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    {N : Submodule 𝕜 Y} (hN : IsClosed (N : Set Y)) [FiniteDimensional 𝕜 (Y ⧸ N)] (ℓ : Y →ₗ[𝕜] 𝕜)
    (hℓ : N ≤ LinearMap.ker ℓ) : ∃ C : ℝ, ∀ y, ‖ℓ y‖ ≤ C * ‖y‖ := by
  have : IsClosed (N : Set Y) := hN
  have h1 : Continuous (N.liftQ ℓ hℓ) := LinearMap.continuous_of_finiteDimensional _
  have h2 : Continuous ℓ := h1.comp N.mkQL.continuous
  exact ⟨‖(⟨ℓ, h2⟩ : Y →L[𝕜] 𝕜)‖, (⟨ℓ, h2⟩ : Y →L[𝕜] 𝕜).le_opNorm⟩

/-! ### The duality theorems -/

variable {u : ∀ x : M, TangentSpace I x [⋀^Fin (n + 1)]→L[ℝ] F}

/-- **Duality, first part.** A form `u` that is locally in `L²` on `O`, of positive degree, is the
weak exterior derivative of a form that is locally in `L²` on `O` if and only if it is orthogonal to
all coclosed forms with compact support in `O`. -/
theorem exists_mhasWeakExtDeriv_iff (hμ : IsLocallyHaarOn I univ μ) (hO : IsOpen O)
    (hu : LocMemLpFormOn I u 2 μ O) :
    (∃ v, LocMemLpFormOn I v 2 μ O ∧ MHasWeakExtDeriv I O v u) ↔
      ∀ φ ∈ compactCoclosed I F μ O 𝕜 (n + 1), ∫ x, formInner 𝕜 (u x) (φ x) ∂μ = 0 := by
  constructor
  · rintro ⟨v, hv, h⟩ φ hφ
    obtain ⟨h1, h2⟩ := mem_compactCoclosed_succ_iff.1 hφ
    rw [← h.integral_formInner_codiff hμ hv hu h1 h2]
    exact integral_eq_zero_of_ae (coeFn_zero.mono fun x hx => by
      dsimp only
      rw [hx, formInner_zero_right, Pi.zero_apply])
  · intro h
    -- the functional `δψ ↦ ⟨u, ψ⟩`
    have h0 (φ : compactCoexact I F n μ O 𝕜) := mem_compactCoexact_iff.1 φ.2
    choose ψ hψ hg using h0
    have h1 (φ : compactCoexact I F n μ O 𝕜) {ψ' : LpForm I F (n + 1) 2 μ}
        (hψ' : ψ' ∈ compactlySupportedIn I F (n + 1) 2 μ O 𝕜)
        (hg' : (ψ', (φ : LpForm I F n 2 μ)) ∈ (codiff I F n μ univ 𝕜).graph) :
        pairing 𝕜 hu ⟨ψ', hψ'⟩ = pairing 𝕜 hu ⟨ψ φ, hψ φ⟩ := by
      rw [← sub_eq_zero, ← map_sub]
      refine h _ (mem_compactCoclosed_succ_iff.2 ⟨Submodule.sub_mem _ hψ' (hψ φ), ?_⟩)
      simpa using Submodule.sub_mem _ hg' (hg φ)
    let ℓ : compactCoexact I F n μ O 𝕜 →ₗ[𝕜] 𝕜 :=
      { toFun := fun φ => pairing 𝕜 hu ⟨ψ φ, hψ φ⟩
        map_add' := fun φ φ' => by
          rw [← map_add]
          exact (h1 (φ + φ') (Submodule.add_mem _ (hψ φ) (hψ φ'))
            (Submodule.add_mem _ (hg φ) (hg φ'))).symm
        map_smul' := fun c φ => by
          rw [RingHom.id_apply, ← map_smul]
          exact (h1 (c • φ) (Submodule.smul_mem _ c (hψ φ))
            (Submodule.smul_mem _ c (hg φ))).symm }
    obtain ⟨v, hv, hvℓ⟩ := exists_locMemLpFormOn_eq hO
      ((compactCoexact_le hμ n).trans (compactCoclosed_le n))
      (fun L hL hLO => isClosed_compactCoexact_inf hμ hO hL hLO n) ℓ fun L hL hLO => by
        obtain ⟨L', C, hL', -, hLO', h2⟩ := exists_codiff_primitive_bound (F := F) (𝕜 := 𝕜) hμ hO
          hL hLO n
        obtain ⟨C', hC'⟩ := exists_norm_integral_formInner_le (𝕜 := 𝕜) hu hL' hLO'
        refine ⟨|C'| * C, fun φ hφ => ?_⟩
        obtain ⟨ψ', h3, h4, h5⟩ := h2 φ ⟨φ.2, hφ⟩
        have h6 : ℓ φ = pairing 𝕜 hu ⟨ψ', _, hL', hLO', h3⟩ := (h1 φ _ h4).symm
        rw [h6, pairing_apply]
        calc _ ≤ C' * ‖ψ'‖ := hC' ψ' h3
          _ ≤ |C'| * (C * ‖(φ : LpForm I F n 2 μ)‖) :=
            mul_le_mul (le_abs_self C') h5 (norm_nonneg _) (abs_nonneg C')
          _ = _ := by ring
    refine ⟨v, hv, (mhasWeakExtDeriv_iff_forall_codiff 𝕜 hμ hO hv hu).2 fun ψ' hψ' ζ hζ => ?_⟩
    exact (hvℓ ⟨ζ, ψ', hψ', hζ⟩).trans (h1 ⟨ζ, ψ', hψ', hζ⟩ hψ' hζ).symm

/-- **The Poincaré lemma for forms that are locally in `L²`.** On an open set that is convex in a
chart every closed form of positive degree is exact. -/
theorem exists_mhasWeakExtDeriv_of_convex (𝕜 : Type*) [RCLike 𝕜] [InnerProductSpace 𝕜 F]
    [IsScalarTower ℝ 𝕜 F] [FiniteDimensional 𝕜 F] (hμ : IsLocallyHaarOn I univ μ)
    {e : OpenPartialHomeomorph M E} (he : IsSmoothChart I e) {D : Set E} (hDo : IsOpen D)
    (hc : Convex ℝ D) (hD : D ⊆ e.target) (hu : LocMemLpFormOn I u 2 μ (e.source ∩ e ⁻¹' D))
    (h : MHasWeakExtDeriv I (e.source ∩ e ⁻¹' D) u fun _ => 0) :
    ∃ v, LocMemLpFormOn I v 2 μ (e.source ∩ e ⁻¹' D) ∧
      MHasWeakExtDeriv I (e.source ∩ e ⁻¹' D) v u := by
  refine (exists_mhasWeakExtDeriv_iff (𝕜 := 𝕜) hμ (e.isOpen_inter_preimage hDo) hu).2 fun φ hφ => ?_
  rw [compactCoclosed_eq_compactCoexact_of_convex hμ he hDo hc hD n] at hφ
  obtain ⟨ψ, hψ, hg⟩ := hφ
  rw [h.integral_formInner_codiff hμ hu .zero hψ hg]
  simp

/-- **Duality, second part.** Every linear functional on the coclosed forms with compact support in
`O` that is zero on the coexact ones is the pairing with a closed form that is locally in `L²` on
`O`. No continuity is assumed. -/
theorem exists_closed_eq (hμ : IsLocallyHaarOn I univ μ) (hO : IsOpen O)
    (ℓ : compactCoclosed I F μ O 𝕜 n →ₗ[𝕜] 𝕜)
    (hℓ : ∀ φ : compactCoclosed I F μ O 𝕜 n, (φ : LpForm I F n 2 μ) ∈ compactCoexact I F n μ O 𝕜 →
      ℓ φ = 0) :
    ∃ w : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F, LocMemLpFormOn I w 2 μ O ∧
      MHasWeakExtDeriv I O w (fun _ => 0) ∧ ∀ φ : compactCoclosed I F μ O 𝕜 n,
        ∫ x, formInner 𝕜 (w x) ((φ : LpForm I F n 2 μ) x) ∂μ = ℓ φ := by
  obtain ⟨w, hw, hwℓ⟩ := exists_locMemLpFormOn_eq hO (compactCoclosed_le n)
    (fun L hL hLO => isClosed_compactCoclosed_inf hμ hL hLO n) ℓ fun L hL hLO => by
      have h1 := finiteDimensional_compactCoclosed_quotient (F := F) (𝕜 := 𝕜) hμ hO hL hLO n
      have h2 := (isClosed_compactCoexact_inf (F := F) (𝕜 := 𝕜) hμ hO hL hLO n).preimage
        (continuous_subtypeVal (p := (· ∈ compactCoclosed I F μ O 𝕜 n ⊓ supportedIn I F n 2 μ L 𝕜)))
      have h3 : IsClosed ((compactCoexact I F n μ O 𝕜).comap (compactCoclosed I F μ O 𝕜 n ⊓
          supportedIn I F n 2 μ L 𝕜).subtype).carrier := by
        convert h2 using 1
        ext φ
        exact ⟨fun h => ⟨h, φ.2.2⟩, fun h => h.1⟩
      obtain ⟨C, hC⟩ := exists_bound_of_quotient h3 (ℓ.comp (Submodule.inclusion inf_le_left))
        fun φ hφ => hℓ _ hφ
      exact ⟨C, fun φ hφ => hC ⟨φ, φ.2, hφ⟩⟩
  refine ⟨w, hw, (mhasWeakExtDeriv_iff_forall_codiff 𝕜 hμ hO hw .zero).2 fun ψ hψ ζ hζ => ?_, hwℓ⟩
  have h1 : ζ ∈ compactCoexact I F n μ O 𝕜 := ⟨ψ, hψ, hζ⟩
  rw [hwℓ ⟨ζ, compactCoexact_le hμ n h1⟩, hℓ _ h1]
  simp

/-- **Duality, third part.** A coclosed form with compact support in `O` which is orthogonal to all
closed forms that are locally in `L²` on `O` is `δψ`, where `ψ` has compact support in `O`. -/
theorem mem_compactCoexact_iff_forall_closed (hμ : IsLocallyHaarOn I univ μ) (hO : IsOpen O)
    {φ : LpForm I F n 2 μ} (hφ : φ ∈ compactCoclosed I F μ O 𝕜 n) :
    φ ∈ compactCoexact I F n μ O 𝕜 ↔ ∀ w : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F,
      LocMemLpFormOn I w 2 μ O → MHasWeakExtDeriv I O w (fun _ => 0) →
        ∫ x, formInner 𝕜 (w x) (φ x) ∂μ = 0 := by
  constructor
  · rintro ⟨ψ, hψ, hg⟩ w hw h
    rw [h.integral_formInner_codiff hμ hw .zero hψ hg]
    simp
  · intro h
    by_contra h1
    let N := (compactCoexact I F n μ O 𝕜).comap (compactCoclosed I F μ O 𝕜 n).subtype
    have h2 : (⟨φ, hφ⟩ : compactCoclosed I F μ O 𝕜 n) ∉ N := h1
    obtain ⟨ℓ, h3, h4⟩ := Submodule.exists_le_ker_of_notMem h2
    obtain ⟨w, hw, hwd, h5⟩ := exists_closed_eq hμ hO ℓ fun ψ hψ => h4 hψ
    exact h3 ((h5 ⟨φ, hφ⟩).symm.trans (h w hw hwd))

/-! ### The duality isomorphism -/

/-- **A closed form is exact if and only if it is orthogonal to all coclosed forms with compact
support**, in every degree. -/
theorem mem_locExact_iff (hμ : IsLocallyHaarOn I univ μ) (hO : IsOpen O) : ∀ {n : ℕ}
    {u : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F}, LocMemLpFormOn I u 2 μ O →
    (u ∈ locExact I F μ 𝕜 hO n ↔
      ∀ φ ∈ compactCoclosed I F μ O 𝕜 n, ∫ x, formInner 𝕜 (u x) (φ x) ∂μ = 0)
  | n + 1, u, hu => (and_iff_right hu).trans (exists_mhasWeakExtDeriv_iff hμ hO hu)
  | 0, u, hu => by
    rw [mem_locExact_zero_iff]
    constructor
    · rintro h φ ⟨K, hK, hKO, hφK⟩
      rw [integral_formInner_congr_left (ω' := fun _ => 0) hφK
        (h.mono fun x hx hxK => hx (hKO hxK))]
      simp
    · exact ae_eq_zero_of_forall_integral_eq_zero hO hu

variable (I F n μ 𝕜) in
/-- The pairing of closed forms with coclosed forms with compact support, modulo coexact forms. It
is conjugate linear in the closed form. -/
noncomputable def closedPairing (hμ : IsLocallyHaarOn I univ μ) (hO : IsOpen O) :
    locClosed I F n μ 𝕜 hO →ₛₗ[starRingEnd 𝕜] Module.Dual 𝕜 (compactCoclosed I F μ O 𝕜 n ⧸
      (compactCoexact I F n μ O 𝕜).comap (compactCoclosed I F μ O 𝕜 n).subtype) where
  toFun u := Submodule.liftQ _
    ((pairing 𝕜 u.2.1).comp (Submodule.inclusion (compactCoclosed_le n))) fun φ hφ =>
      (mem_compactCoexact_iff_forall_closed hμ hO φ.2).1 hφ u u.2.1 u.2.2
  map_add' u v := by
    refine Submodule.linearMap_qext _ (LinearMap.ext fun φ => ?_)
    have h := compactCoclosed_le n φ.2
    change ∫ x, formInner 𝕜 ((u + v : locClosed I F n μ 𝕜 hO).1 x) (φ.1 x) ∂μ =
      ∫ x, formInner 𝕜 (u.1 x) (φ.1 x) ∂μ + ∫ x, formInner 𝕜 (v.1 x) (φ.1 x) ∂μ
    rw [← integral_add (integrable_formInner_of_mem u.2.1 h) (integrable_formInner_of_mem v.2.1 h)]
    exact integral_congr_ae (Eventually.of_forall fun x => formInner_add_left _ _ _)
  map_smul' c u := by
    refine Submodule.linearMap_qext _ (LinearMap.ext fun φ => ?_)
    change ∫ x, formInner 𝕜 ((c • u : locClosed I F n μ 𝕜 hO).1 x) (φ.1 x) ∂μ =
      starRingEnd 𝕜 c • ∫ x, formInner 𝕜 (u.1 x) (φ.1 x) ∂μ
    rw [← integral_smul]
    exact integral_congr_ae (Eventually.of_forall fun x => formInner_smul_left _ _ _)

variable (I F n μ 𝕜) in
/-- **The duality isomorphism.** The closed forms modulo the exact forms, locally in `L²` on `O`,
are the full algebraic dual space of the coclosed forms modulo the coexact forms, with compact
supports in `O`. The isomorphism is conjugate linear and is given by `u ↦ (φ ↦ ∫ ⟨u, φ⟩ dμ)`. -/
noncomputable def dualityEquiv (hμ : IsLocallyHaarOn I univ μ) (hO : IsOpen O) :
    (locClosed I F n μ 𝕜 hO ⧸ (locExact I F μ 𝕜 hO n).comap (locClosed I F n μ 𝕜 hO).subtype)
      ≃ₛₗ[starRingEnd 𝕜] Module.Dual 𝕜 (compactCoclosed I F μ O 𝕜 n ⧸
        (compactCoexact I F n μ O 𝕜).comap (compactCoclosed I F μ O 𝕜 n).subtype) :=
  have h1 : (locExact I F μ 𝕜 hO n).comap (locClosed I F n μ 𝕜 hO).subtype =
      LinearMap.ker (closedPairing I F n μ 𝕜 hμ hO) := by
    ext u
    refine (mem_locExact_iff hμ hO u.2.1).trans ⟨fun h => ?_, fun h φ hφ => ?_⟩
    · exact Submodule.linearMap_qext _ (LinearMap.ext fun φ => h φ φ.2)
    · exact congrArg (fun ℓ => ℓ (Submodule.Quotient.mk ⟨φ, hφ⟩)) h
  LinearEquiv.ofBijective (Submodule.liftQ _ (closedPairing I F n μ 𝕜 hμ hO) h1.le)
    ⟨LinearMap.ker_eq_bot.1 (Submodule.ker_liftQ_eq_bot _ _ _ h1.ge), fun ℓ => by
      obtain ⟨w, hw, hwd, h⟩ := exists_closed_eq hμ hO (ℓ.comp (Submodule.mkQ _)) fun φ hφ => by
        have h2 : (Submodule.Quotient.mk φ : _ ⧸ (compactCoexact I F n μ O 𝕜).comap
          (compactCoclosed I F μ O 𝕜 n).subtype) = 0 := (Submodule.Quotient.mk_eq_zero _).2 hφ
        rw [LinearMap.comp_apply, Submodule.mkQ_apply, h2, map_zero]
      exact ⟨Submodule.Quotient.mk ⟨w, hw, hwd⟩, Submodule.linearMap_qext _ (LinearMap.ext h)⟩⟩

theorem dualityEquiv_apply (hμ : IsLocallyHaarOn I univ μ) (hO : IsOpen O)
    (u : locClosed I F n μ 𝕜 hO) (φ : compactCoclosed I F μ O 𝕜 n) :
    dualityEquiv I F n μ 𝕜 hμ hO (Submodule.Quotient.mk u) (Submodule.Quotient.mk φ) =
      ∫ x, formInner 𝕜 (u.1 x) (φ.1 x) ∂μ := rfl

/-! ### Finite type and the connected case -/

/-- The cohomology with compact support is finite-dimensional if and only if the cohomology is. -/
theorem finiteDimensional_locClosed_quotient_iff (hμ : IsLocallyHaarOn I univ μ) (hO : IsOpen O) :
    FiniteDimensional 𝕜 (locClosed I F n μ 𝕜 hO ⧸
        (locExact I F μ 𝕜 hO n).comap (locClosed I F n μ 𝕜 hO).subtype) ↔
      FiniteDimensional 𝕜 (compactCoclosed I F μ O 𝕜 n ⧸
        (compactCoexact I F n μ O 𝕜).comap (compactCoclosed I F μ O 𝕜 n).subtype) :=
  (LinearMap.finite_iff_of_bijective _ (dualityEquiv I F n μ 𝕜 hμ hO).bijective).trans
    (Module.finite_dual_iff 𝕜)

/-- **The cohomology and the cohomology with compact support have the same dimension**, if one of
the two is finite-dimensional. (`finrank` is 0 in the case of infinite dimension.) -/
theorem finrank_locClosed_quotient_eq (hμ : IsLocallyHaarOn I univ μ) (hO : IsOpen O) :
    finrank 𝕜 (locClosed I F n μ 𝕜 hO ⧸
        (locExact I F μ 𝕜 hO n).comap (locClosed I F n μ 𝕜 hO).subtype) =
      finrank 𝕜 (compactCoclosed I F μ O 𝕜 n ⧸
        (compactCoexact I F n μ O 𝕜).comap (compactCoclosed I F μ O 𝕜 n).subtype) := by
  refine Eq.trans ?_ Subspace.dual_finrank_eq
  have h := lift_rank_eq_of_equiv_equiv (starRingEnd 𝕜)
    (dualityEquiv I F n μ 𝕜 hμ hO).toAddEquiv (starRingAut (R := 𝕜)).bijective
    fun c x => (dualityEquiv I F n μ 𝕜 hμ hO).map_smulₛₗ c x
  simpa [Module.finrank] using congrArg Cardinal.toNat h

omit [RiemannianBundle fun x : M => TangentSpace I x] [T2Space M]
  [IsContinuousRiemannianBundle E fun x : M => TangentSpace I x] in
/-- On a connected open set a closed form of degree 0 is constant almost everywhere. -/
theorem _root_.MHasWeakExtDeriv.exists_ae_eq_const {U : Set M} (hμ : IsLocallyHaarOn I U μ)
    (hOU : O ⊆ U) (hOc : IsPreconnected O) {w : ∀ x : M, TangentSpace I x [⋀^Fin 0]→L[ℝ] F}
    (h : MHasWeakExtDeriv I O w fun _ => 0) :
    ∃ c : F, ∀ᵐ x ∂μ, x ∈ O → w x = mzeroForm I (fun _ => c) x := by
  obtain ⟨u, rfl⟩ := mzeroForm_surjective (I := I) w
  have h1 : MHasWeakFDeriv I O u fun _ => 0 := by
    refine MHasWeakExtDeriv.congr h (fun _ _ => rfl) fun x _ => ?_
    ext v
    simp
  obtain ⟨c, hc⟩ := h1.exists_ae_eq_const hμ hOU (.of_forall fun _ _ => rfl) hOc
  refine ⟨c, hc.mono fun x hx hxO => ?_⟩
  ext v
  exact hx hxO

/-- **On a connected open set a function with compact support is a codifferential of a form with
compact support if and only if its integral is zero.** -/
theorem mem_compactCoexact_zero_iff_of_isPreconnected (hμ : IsLocallyHaarOn I univ μ)
    (hO : IsOpen O) (hOc : IsPreconnected O) {φ : LpForm I F 0 2 μ}
    (hφ : φ ∈ compactlySupportedIn I F 0 2 μ O 𝕜) :
    φ ∈ compactCoexact I F 0 μ O 𝕜 ↔ ∫ x, φ x 0 ∂μ = 0 := by
  refine ⟨integral_eq_zero_of_mem_compactCoexact hμ, fun h => ?_⟩
  refine (mem_compactCoexact_iff_forall_closed hμ hO hφ).2 fun w hw hwd => ?_
  obtain ⟨c, hc⟩ := hwd.exists_ae_eq_const hμ (subset_univ _) hOc
  obtain ⟨K, hK, hKO, hφK⟩ := id hφ
  rw [integral_formInner_congr_left hφK (hc.mono fun x hx hxK => hx (hKO hxK)),
    integral_formInner_const hμ hφ, h, inner_zero_right]

omit [FiniteDimensional 𝕜 F] in
/-- On a nonempty open set every vector is the integral of a function with compact support. -/
theorem integralDegreeZero_surjective (hμ : IsLocallyHaarOn I univ μ) (hO : IsOpen O)
    (hne : O.Nonempty) : Function.Surjective (integralDegreeZero I F O 𝕜 hμ) := by
  intro c
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨χ, hχ, hχc, hχO, h1, h01⟩ := (isCompact_singleton (x := x₀)).exists_cutoff (I := I) hO
    (singleton_subset_iff.2 hx₀)
  have := hμ.isLocallyFiniteMeasure
  have hint : Integrable χ μ := hχ.continuous.integrable_of_hasCompactSupport hχc
  -- the integral of `χ` is positive
  have hpos : 0 < ∫ x, χ x ∂μ := by
    obtain ⟨W, hW, hxW, hW1⟩ := eventually_nhdsSet_iff_exists.1 h1
    have h2 : 0 < μ W := hμ.measure_pos hW ⟨x₀, hxW rfl, mem_univ _⟩
    refine (integral_pos_iff_support_of_nonneg (fun x => (h01 x).1) hint).2 (h2.trans_le ?_)
    refine measure_mono fun x hx => ?_
    rw [Function.mem_support, hW1 x hx]
    exact one_ne_zero
  set c' : F := (∫ x, χ x ∂μ)⁻¹ • c
  have h2 : MemLpForm I (fun x => χ x • mzeroForm I (fun _ => c') x) 2 μ :=
    ((LocMemLpFormOn.const hμ c' 2).mono (subset_univ O)).cutoff_smul hχ hχc hχO
  have h3 : h2.toLp ∈ compactlySupportedIn I F 0 2 μ O 𝕜 :=
    ⟨tsupport χ, hχc, hχO, (toLp_mem_supportedIn_iff h2).2 (.of_forall fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport hx, zero_smul])⟩
  refine ⟨⟨h2.toLp, h3⟩, ?_⟩
  rw [integralDegreeZero_apply]
  calc ∫ x, h2.toLp x 0 ∂μ = ∫ x, χ x • c' ∂μ :=
        integral_congr_ae ((coeFn_toLp h2).mono fun x hx =>
          congrArg (fun α : TangentSpace I x [⋀^Fin 0]→L[ℝ] F => α 0) hx)
    _ = c := by rw [integral_smul_const, smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]

/-- **On a nonempty connected open set the cohomology with compact support of the complex of
coclosed forms has the dimension of `F` in degree 0**: the class of a function is given by its
integral. -/
theorem finrank_compactCoclosed_zero_quotient (hμ : IsLocallyHaarOn I univ μ) (hO : IsOpen O)
    (hOc : IsPreconnected O) (hne : O.Nonempty) :
    finrank 𝕜 (compactCoclosed I F μ O 𝕜 0 ⧸
      (compactCoexact I F 0 μ O 𝕜).comap (compactCoclosed I F μ O 𝕜 0).subtype) = finrank 𝕜 F := by
  have h : (compactCoexact I F 0 μ O 𝕜).comap (compactCoclosed I F μ O 𝕜 0).subtype =
      LinearMap.ker (integralDegreeZero I F O 𝕜 hμ) := by
    ext φ
    exact mem_compactCoexact_zero_iff_of_isPreconnected hμ hO hOc φ.2
  rw [h]
  exact ((integralDegreeZero I F O 𝕜 hμ).quotKerEquivOfSurjective
    (integralDegreeZero_surjective hμ hO hne)).finrank_eq

/-- **On a nonempty connected open set the cohomology in degree 0 has the dimension of `F`.** -/
theorem finrank_locClosed_zero_quotient (hμ : IsLocallyHaarOn I univ μ) (hO : IsOpen O)
    (hOc : IsPreconnected O) (hne : O.Nonempty) :
    finrank 𝕜 (locClosed I F 0 μ 𝕜 hO ⧸
      (locExact I F μ 𝕜 hO 0).comap (locClosed I F 0 μ 𝕜 hO).subtype) = finrank 𝕜 F := by
  rw [finrank_locClosed_quotient_eq hμ hO, finrank_compactCoclosed_zero_quotient hμ hO hOc hne]

end LpForm
