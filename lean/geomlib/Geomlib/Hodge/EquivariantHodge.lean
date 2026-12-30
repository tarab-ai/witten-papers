/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Hodge.DeRhamHodge
import Geomlib.Hodge.EquivariantLp
import Geomlib.Hodge.LossOfDomain

/-!
# Equivariant forms in `L²`: exactness, duality and harmonic forms

The group `Γ` acts on the Riemannian manifold `M` by isometries that preserve the measure, and on
the space `F` by isometries: `h : IsIsometricAction I μ τ`. The space of the equivariant forms in
`L^p` is `h.invariants p n`. For a finite group the mean `h.mean p n` is a projection to this space,
of norm at most 1; in `L²` it is the orthogonal projection
(`IsIsometricAction.mean_eq_starProjection`).

* The action commutes with the exterior derivative and with the codifferential, and it maps harmonic
  forms to harmonic forms (`IsIsometricAction.lp_mem_harmonic`), for every group.
* **Exactness** (`IsIsometricAction.exists_equivariant_primitive_iff`): for a finite group it is
  enough to test an equivariant form with *equivariant* coclosed forms with compact support.
  `IsIsometricAction.exists_equivariant_closed_eq` is the duality for equivariant forms.
* **Primitives with bounds** (`IsIsometricAction.exists_equivariant_primitive_norm_le`).
* **The theorem of Hodge** on a compact manifold: the isomorphism of the cohomology with the
  harmonic forms commutes with the group (`IsIsometricAction.equivHarmonic_twistedMap`), so the
  equivariant part of the cohomology is the space of the equivariant harmonic forms
  (`IsIsometricAction.equivariantPartEquivHarmonic`); the Hodge decomposition of equivariant forms
  is `IsIsometricAction.exists_harmonic_add_extDeriv_add_codiff`. All this holds for every group.
-/

open Set Filter MeasureTheory Module Bundle
open scoped Manifold Topology ENNReal LinearPMap

local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [MeasurableSpace M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [BorelSpace M] [IsManifold I ∞ M] [BoundarylessManifold I M] [SecondCountableTopology M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {n : ℕ} {μ : Measure M} {O K : Set M}
  {𝕜 : Type*} [RCLike 𝕜] [InnerProductSpace 𝕜 F] [IsScalarTower ℝ 𝕜 F]
  {Γ : Type*} [Group Γ] [MulAction Γ M] [ContMDiffConstSMul I ∞ Γ M] {τ : Γ →* (F →L[𝕜] F)}

namespace IsIsometricAction

/-! ### Equivariant forms in `L^p` and the mean -/

section mean

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] (h : IsIsometricAction I μ τ)

/-- **The equivariant forms in `L^p`**: the forms `u` with `γ^* u = τ(γ) u` for all `γ`. -/
noncomputable def invariants (p : ℝ≥0∞) [Fact (1 ≤ p)] (n : ℕ) : Submodule 𝕜 (LpForm I F n p μ) :=
  ⨅ γ : Γ, LinearMap.eqLocus (h.lp p n γ).toLinearMap LinearMap.id

theorem mem_invariants_iff {u : LpForm I F n p μ} :
    u ∈ h.invariants p n ↔ ∀ γ : Γ, h.lp p n γ u = u := by
  simp only [invariants, Submodule.mem_iInf, LinearMap.mem_eqLocus, LinearMap.id_apply]
  rfl

theorem mem_invariants_iff_ae {u : LpForm I F n p μ} :
    u ∈ h.invariants p n ↔ ∀ γ : Γ, ∀ᵐ x ∂μ, twistedPullback I τ γ u x = u x := by
  rw [mem_invariants_iff]
  exact forall_congr' fun γ => LpForm.toLp_eq_iff _

variable [Fintype Γ]

/-- **The mean of the action of a finite group** on the forms in `L^p`. -/
noncomputable def mean (p : ℝ≥0∞) [Fact (1 ≤ p)] (n : ℕ) :
    LpForm I F n p μ →L[𝕜] LpForm I F n p μ :=
  (Fintype.card Γ : 𝕜)⁻¹ • ∑ γ : Γ, (h.lp p n γ).toContinuousLinearMap

theorem mean_apply (u : LpForm I F n p μ) :
    h.mean p n u = (Fintype.card Γ : 𝕜)⁻¹ • ∑ γ : Γ, h.lp p n γ u := by
  simp [mean]

theorem coeFn_mean (u : LpForm I F n p μ) :
    ∀ᵐ x ∂μ, h.mean p n u x = equivariantMean I τ u x := by
  rw [mean_apply]
  filter_upwards [LpForm.coeFn_smul (Fintype.card Γ : 𝕜)⁻¹ (∑ γ : Γ, h.lp p n γ u),
    LpForm.coeFn_sum Finset.univ fun γ => h.lp p n γ u, ae_all_iff.2 fun γ => h.coeFn_lp γ u]
    with x h1 h2 h3
  rw [h1, h2, equivariantMean, Finset.sum_congr rfl fun γ _ => h3 γ]

/-- A space of forms that is mapped to itself by the group is mapped to itself by the mean. -/
theorem mean_mem_of_forall {S : Submodule 𝕜 (LpForm I F n p μ)} {u : LpForm I F n p μ}
    (hu : ∀ γ : Γ, h.lp p n γ u ∈ S) : h.mean p n u ∈ S := by
  rw [mean_apply]
  exact S.smul_mem _ (S.sum_mem fun γ _ => hu γ)

private theorem mean_mem_of_forall₂ {m : ℕ} {S : Submodule 𝕜 (LpForm I F n p μ × LpForm I F m p μ)}
    {u : LpForm I F n p μ} {v : LpForm I F m p μ} (hS : ∀ γ : Γ, (h.lp p n γ u, h.lp p m γ v) ∈ S) :
    (h.mean p n u, h.mean p m v) ∈ S := by
  have h1 := S.smul_mem (Fintype.card Γ : 𝕜)⁻¹ (S.sum_mem fun γ (_ : γ ∈ Finset.univ) => hS γ)
  have h2 : (h.mean p n u, h.mean p m v) =
      (Fintype.card Γ : 𝕜)⁻¹ • ∑ γ : Γ, (h.lp p n γ u, h.lp p m γ v) := by
    refine Prod.ext ?_ ?_
    · rw [Prod.smul_fst, Prod.fst_sum]
      exact h.mean_apply u
    · rw [Prod.smul_snd, Prod.snd_sum]
      exact h.mean_apply v
  exact h2 ▸ h1

theorem mean_mem_invariants (u : LpForm I F n p μ) : h.mean p n u ∈ h.invariants p n := by
  refine h.mem_invariants_iff.2 fun δ => ?_
  rw [mean_apply, map_smul, map_sum]
  simp only [← lp_mul]
  rw [Fintype.sum_equiv (Equiv.mulRight δ) (fun γ => h.lp p n (γ * δ) u)
    (fun γ => h.lp p n γ u) fun _ => rfl]

theorem mean_eq_self {u : LpForm I F n p μ} (hu : u ∈ h.invariants p n) : h.mean p n u = u := by
  rw [mean_apply, Finset.sum_congr rfl fun γ _ => h.mem_invariants_iff.1 hu γ, Finset.sum_const,
    Finset.card_univ, ← Nat.cast_smul_eq_nsmul 𝕜, smul_smul, inv_mul_cancel₀ (by simp), one_smul]

theorem norm_mean_le (u : LpForm I F n p μ) : ‖h.mean p n u‖ ≤ ‖u‖ := by
  have h1 : (0 : ℝ) < Fintype.card Γ := by exact_mod_cast Fintype.card_pos
  rw [mean_apply, norm_smul, norm_inv, RCLike.norm_natCast, inv_mul_le_iff₀ h1]
  refine (norm_sum_le _ _).trans_eq ?_
  simp

theorem inner_mean_left (u v : LpForm I F n 2 μ) :
    inner 𝕜 (h.mean 2 n u) v = inner 𝕜 u (h.mean 2 n v) := by
  rw [mean_apply, mean_apply, inner_smul_left, inner_smul_right, sum_inner, inner_sum, map_inv₀,
    map_natCast]
  simp only [inner_lp_left]
  rw [Fintype.sum_equiv (Equiv.inv Γ) (fun γ => inner 𝕜 u (h.lp 2 n γ⁻¹ v))
    (fun γ => inner 𝕜 u (h.lp 2 n γ v)) fun _ => rfl]

/-- The mean is the orthogonal projection of `L²` to the equivariant forms. -/
theorem mean_eq_starProjection [(h.invariants 2 n).HasOrthogonalProjection] (u : LpForm I F n 2 μ) :
    h.mean 2 n u = (h.invariants 2 n).starProjection u := by
  refine (Submodule.eq_starProjection_of_mem_of_inner_eq_zero (h.mean_mem_invariants u)
    fun v hv => ?_).symm
  rw [inner_sub_left, h.inner_mean_left, h.mean_eq_self hv, sub_self]

end mean

/-! ### The derivatives, supports and harmonic forms -/

section operators

variable [MeasurableSpace E] [BorelSpace E] (h : IsIsometricAction I μ τ)

/-- The action of the group commutes with the exterior derivative on `L^p`. -/
theorem lp_mem_graph_extDeriv [CompleteSpace F] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hμ : IsLocallyHaarOn I O μ) {γ : Γ} (hγ : MapsTo (fun x => γ • x) O O)
    {u : LpForm I F n p μ} {v : LpForm I F (n + 1) p μ}
    (huv : (u, v) ∈ (LpForm.extDeriv I F n p μ O 𝕜).graph) :
    (h.lp p n γ u, h.lp p (n + 1) γ v) ∈ (LpForm.extDeriv I F n p μ O 𝕜).graph := by
  rw [LpForm.mem_graph_extDeriv_iff hμ] at huv ⊢
  exact (huv.twistedPullback hγ).congr_ae hμ subset_rfl
    ((h.coeFn_lp γ u).mono fun x hx _ => hx.symm) ((h.coeFn_lp γ v).mono fun x hx _ => hx.symm)

variable [T2Space M] [CompleteSpace F]

/-- The action of the group commutes with the codifferential on `L²`. -/
theorem lp_mem_graph_codiff (hμ : IsLocallyHaarOn I O μ)
    (hΓ : ∀ γ : Γ, MapsTo (fun x => γ • x) O O) (γ : Γ) {φ : LpForm I F (n + 1) 2 μ}
    {ζ : LpForm I F n 2 μ} (hφ : (φ, ζ) ∈ (LpForm.codiff I F n μ O 𝕜).graph) :
    (h.lp 2 (n + 1) γ φ, h.lp 2 n γ ζ) ∈ (LpForm.codiff I F n μ O 𝕜).graph := by
  rw [LpForm.mem_graph_codiff_iff_inner hμ] at hφ ⊢
  intro α β hαβ
  have h1 := h.inner_lp_left γ⁻¹ β φ
  have h2 := h.inner_lp_left γ⁻¹ α ζ
  rw [inv_inv] at h1 h2
  rw [← h1, ← h2]
  exact hφ _ _ ((LpForm.mem_graph_extDeriv_iff hμ).1 (h.lp_mem_graph_extDeriv hμ (hΓ γ⁻¹)
    ((LpForm.mem_graph_extDeriv_iff (𝕜 := 𝕜) hμ).2 hαβ)))

omit [T2Space M] in
theorem lp_mem_ker_extDeriv (hμ : IsLocallyHaarOn I O μ) {γ : Γ}
    (hγ : MapsTo (fun x => γ • x) O O) {u : LpForm I F n 2 μ}
    (hu : u ∈ (LpForm.extDeriv I F n 2 μ O 𝕜).ker) :
    h.lp 2 n γ u ∈ (LpForm.extDeriv I F n 2 μ O 𝕜).ker := by
  have h1 : (u, (0 : LpForm I F (n + 1) 2 μ)) ∈ (LpForm.extDeriv I F n 2 μ O 𝕜).graph :=
    LinearPMap.mem_ker_iff_mem_graph.1 hu
  have h2 := h.lp_mem_graph_extDeriv hμ hγ h1
  rw [map_zero] at h2
  exact LinearPMap.mem_ker_iff_mem_graph.2 h2

theorem lp_mem_ker_codiff (hμ : IsLocallyHaarOn I O μ) (hΓ : ∀ γ : Γ, MapsTo (fun x => γ • x) O O)
    (γ : Γ) {u : LpForm I F (n + 1) 2 μ} (hu : u ∈ (LpForm.codiff I F n μ O 𝕜).ker) :
    h.lp 2 (n + 1) γ u ∈ (LpForm.codiff I F n μ O 𝕜).ker := by
  have h1 : (u, (0 : LpForm I F n 2 μ)) ∈ (LpForm.codiff I F n μ O 𝕜).graph :=
    LinearPMap.mem_ker_iff_mem_graph.1 hu
  have h2 := h.lp_mem_graph_codiff hμ hΓ γ h1
  rw [map_zero] at h2
  exact LinearPMap.mem_ker_iff_mem_graph.2 h2

/-- The action of the group maps harmonic forms on `O` to harmonic forms. -/
theorem lp_mem_harmonic (hμ : IsLocallyHaarOn I O μ) (hΓ : ∀ γ : Γ, MapsTo (fun x => γ • x) O O)
    (γ : Γ) : ∀ {n : ℕ} {u : LpForm I F n 2 μ}, u ∈ LpForm.harmonic I F μ O 𝕜 n →
      h.lp 2 n γ u ∈ LpForm.harmonic I F μ O 𝕜 n
  | 0, _, hu => h.lp_mem_ker_extDeriv hμ (hΓ γ) hu
  | _ + 1, _, hu => ⟨h.lp_mem_ker_extDeriv hμ (hΓ γ) hu.1, h.lp_mem_ker_codiff hμ hΓ γ hu.2⟩

/-- **The harmonic part of an equivariant form is equivariant.** More precisely the orthogonal
projection to the space of harmonic forms commutes with the action. The group may be infinite, and
the manifold need not be compact. -/
theorem starProjection_harmonic_lp (hμ : IsLocallyHaarOn I O μ)
    (hΓ : ∀ γ : Γ, MapsTo (fun x => γ • x) O O) (γ : Γ) (u : LpForm I F n 2 μ)
    [(LpForm.harmonic I F μ O 𝕜 n).HasOrthogonalProjection] :
    (LpForm.harmonic I F μ O 𝕜 n).starProjection (h.lp 2 n γ u) =
      h.lp 2 n γ ((LpForm.harmonic I F μ O 𝕜 n).starProjection u) := by
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (h.lp_mem_harmonic hμ hΓ γ (Submodule.starProjection_apply_mem _ u)) fun w hw => ?_
  rw [← map_sub, inner_lp_left]
  exact Submodule.starProjection_inner_eq_zero u _ (h.lp_mem_harmonic hμ hΓ γ⁻¹ hw)

omit [T2Space M] in
/-- The mean commutes with the exterior derivative on `L²`. -/
theorem mean_mem_graph_extDeriv [Fintype Γ] (hμ : IsLocallyHaarOn I O μ)
    (hΓ : ∀ γ : Γ, MapsTo (fun x => γ • x) O O) {u : LpForm I F n 2 μ} {v : LpForm I F (n + 1) 2 μ}
    (huv : (u, v) ∈ (LpForm.extDeriv I F n 2 μ O 𝕜).graph) :
    (h.mean 2 n u, h.mean 2 (n + 1) v) ∈ (LpForm.extDeriv I F n 2 μ O 𝕜).graph :=
  h.mean_mem_of_forall₂ fun γ => h.lp_mem_graph_extDeriv hμ (hΓ γ) huv

/-- The mean commutes with the codifferential on `L²`. -/
theorem mean_mem_graph_codiff [Fintype Γ] (hμ : IsLocallyHaarOn I O μ)
    (hΓ : ∀ γ : Γ, MapsTo (fun x => γ • x) O O) {φ : LpForm I F (n + 1) 2 μ} {ζ : LpForm I F n 2 μ}
    (hφ : (φ, ζ) ∈ (LpForm.codiff I F n μ O 𝕜).graph) :
    (h.mean 2 (n + 1) φ, h.mean 2 n ζ) ∈ (LpForm.codiff I F n μ O 𝕜).graph :=
  h.mean_mem_of_forall₂ fun γ => h.lp_mem_graph_codiff hμ hΓ γ hφ

omit [T2Space M] in
include h in
/-- The action maps exact forms locally in `L²` to such forms. In degree 0 these are the functions
that vanish almost everywhere on `O`. -/
theorem twistedPullback_mem_locExact {U : Set M} (hμ : IsLocallyHaarOn I U μ) (hOU : O ⊆ U)
    (hO : IsOpen O) {γ : Γ} (hγ : MapsTo (fun x => γ • x) O O) : ∀ {n : ℕ}
      {u : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F}, u ∈ LpForm.locExact I F μ 𝕜 hO n →
        twistedPullback I τ γ u ∈ LpForm.locExact I F μ 𝕜 hO n
  | 0, _, hu => ((h.measurePreserving γ).quasiMeasurePreserving.ae hu).mono fun x hx hxO =>
      (twistedPullback_congr (v := 0) (hx (hγ hxO))).trans
        (congrFun (map_zero (twistedPullbackₗ I 0 τ γ)) x)
  | _ + 1, _, ⟨hu, _, hv, hvu⟩ => ⟨hu.twistedPullback hμ hOU hO hγ one_le_two, _,
      hv.twistedPullback hμ hOU hO hγ one_le_two, hvu.twistedPullback hγ⟩

/-! ### Supports -/

omit [MeasurableSpace E] [BorelSpace E] [T2Space M] [CompleteSpace F] in
theorem lp_mem_supportedIn {p : ℝ≥0∞} [Fact (1 ≤ p)] {γ : Γ} {K' : Set M}
    (hγ : MapsTo (fun x => γ⁻¹ • x) K K') {u : LpForm I F n p μ}
    (hu : u ∈ LpForm.supportedIn I F n p μ K 𝕜) :
    h.lp p n γ u ∈ LpForm.supportedIn I F n p μ K' 𝕜 := by
  rw [LpForm.mem_supportedIn_iff] at hu ⊢
  filter_upwards [h.coeFn_lp γ u, (h.measurePreserving γ).quasiMeasurePreserving.ae hu]
    with x h1 h2 hx
  rw [h1]
  refine (twistedPullback_congr (v := 0) (h2 fun h3 => hx ?_)).trans ?_
  · simpa using hγ h3
  · exact congrFun (map_zero (twistedPullbackₗ I n τ γ)) x

omit [MeasurableSpace E] [BorelSpace E] [T2Space M] [CompleteSpace F] in
theorem lp_mem_compactlySupportedIn {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hΓ : ∀ γ : Γ, MapsTo (fun x => γ • x) O O) (γ : Γ) {u : LpForm I F n p μ}
    (hu : u ∈ LpForm.compactlySupportedIn I F n p μ O 𝕜) :
    h.lp p n γ u ∈ LpForm.compactlySupportedIn I F n p μ O 𝕜 := by
  obtain ⟨K, hK, hKO, hu⟩ := hu
  exact ⟨(fun x => γ⁻¹ • x) '' K,
    hK.image (Diffeomorph.constSMul I γ⁻¹ : M ≃ₘ^∞⟮I, I⟯ M).continuous,
    ((hΓ γ⁻¹).mono_left hKO).image_subset, h.lp_mem_supportedIn (mapsTo_image _ _) hu⟩

theorem lp_mem_compactCoclosed (hμ : IsLocallyHaarOn I univ μ)
    (hΓ : ∀ γ : Γ, MapsTo (fun x => γ • x) O O) (γ : Γ) : ∀ {n : ℕ} {u : LpForm I F n 2 μ},
      u ∈ LpForm.compactCoclosed I F μ O 𝕜 n → h.lp 2 n γ u ∈ LpForm.compactCoclosed I F μ O 𝕜 n
  | 0, _, hu => h.lp_mem_compactlySupportedIn hΓ γ hu
  | _ + 1, _, hu => ⟨h.lp_mem_compactlySupportedIn hΓ γ hu.1,
      h.lp_mem_ker_codiff hμ (fun _ => mapsTo_univ _ _) γ hu.2⟩

theorem lp_mem_compactCoexact (hμ : IsLocallyHaarOn I univ μ)
    (hΓ : ∀ γ : Γ, MapsTo (fun x => γ • x) O O) (γ : Γ) {u : LpForm I F n 2 μ}
    (hu : u ∈ LpForm.compactCoexact I F n μ O 𝕜) :
    h.lp 2 n γ u ∈ LpForm.compactCoexact I F n μ O 𝕜 := by
  obtain ⟨ψ, h1, h2⟩ := hu
  exact ⟨h.lp 2 (n + 1) γ ψ, h.lp_mem_compactlySupportedIn hΓ γ h1,
    h.lp_mem_graph_codiff hμ (fun _ => mapsTo_univ _ _) γ h2⟩

/-! ### The pairing -/

omit [MeasurableSpace E] [BorelSpace E] [T2Space M] [CompleteSpace F]
  [SecondCountableTopology M] [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
  [IsManifold I ∞ M] [BoundarylessManifold I M] in
include h in
/-- `∫ ⟨τ(γ)⁻¹ γ^* u, v⟩ = ∫ ⟨u, τ(γ) (γ⁻¹)^* v⟩`. -/
theorem integral_formInner_twistedPullback (γ : Γ)
    (u v : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F) :
    ∫ x, formInner 𝕜 (twistedPullback I τ γ u x) (v x) ∂μ =
      ∫ x, formInner 𝕜 (u x) (twistedPullback I τ γ⁻¹ v x) ∂μ := by
  have h1 := (h.measurePreserving γ).integral_comp
    (Diffeomorph.constSMul I γ : M ≃ₘ^∞⟮I, I⟯ M).toHomeomorph.measurableEmbedding
    fun x => formInner 𝕜 (u x) (twistedPullback I τ γ⁻¹ v x)
  rw [← h1]
  refine integral_congr_ae (.of_forall fun x => ?_)
  have h2 : twistedPullback I τ γ (twistedPullback I τ γ⁻¹ v) = v := by
    rw [← twistedPullback_mul, inv_mul_cancel, twistedPullback_one]
  exact (congrArg _ (congrFun h2 x).symm).trans (h.formInner_twistedPullback γ x)

omit [CompleteSpace F] in
private theorem formInner_sum_left {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {ι : Type*} (s : Finset ι) (α : ι → V [⋀^Fin n]→L[ℝ] F)
    (β : V [⋀^Fin n]→L[ℝ] F) :
    formInner 𝕜 (∑ i ∈ s, α i) β = ∑ i ∈ s, formInner 𝕜 (α i) β := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, formInner_zero_left]
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, formInner_add_left, ih]

omit [CompleteSpace F] [T2Space M] in
/-- The pairing of a form with an equivariant form with compact support is the pairing of its mean
with this form. -/
theorem integral_formInner_equivariantMean [Fintype Γ] {U : Set M} (hμ : IsLocallyHaarOn I U μ)
    (hOU : O ⊆ U) (hO : IsOpen O) (hΓ : ∀ γ : Γ, MapsTo (fun x => γ • x) O O)
    {u : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F} (hu : LocMemLpFormOn I u 2 μ O)
    {φ : LpForm I F n 2 μ} (hφ : φ ∈ LpForm.compactlySupportedIn I F n 2 μ O 𝕜)
    (hφ' : φ ∈ h.invariants 2 n) :
    ∫ x, formInner 𝕜 (equivariantMean I τ u x) (φ x) ∂μ = ∫ x, formInner 𝕜 (u x) (φ x) ∂μ := by
  have h1 (γ : Γ) : ∫ x, formInner 𝕜 (twistedPullback I τ γ u x) (φ x) ∂μ =
      ∫ x, formInner 𝕜 (u x) (φ x) ∂μ := by
    rw [h.integral_formInner_twistedPullback]
    exact integral_congr_ae ((h.mem_invariants_iff_ae.1 hφ' γ⁻¹).mono fun x hx => congrArg _ hx)
  have h2 (x : M) : formInner 𝕜 (equivariantMean I τ u x) (φ x) =
      (Fintype.card Γ : 𝕜)⁻¹ * ∑ γ : Γ, formInner 𝕜 (twistedPullback I τ γ u x) (φ x) :=
    (formInner_smul_left _ _ _).trans <| by
      rw [map_inv₀, map_natCast]
      exact congrArg _ (formInner_sum_left _ _ _)
  simp only [h2]
  rw [integral_const_mul, integral_finsetSum _ fun γ _ => LpForm.integrable_formInner_of_mem
    (hu.twistedPullback hμ hOU hO (hΓ γ) one_le_two) hφ, Finset.sum_congr rfl fun γ _ => h1 γ,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, inv_mul_cancel_left₀ (by simp)]

omit [MeasurableSpace E] [BorelSpace E] [CompleteSpace F] [T2Space M] in
/-- The pairing of an equivariant form with a form with compact support is the pairing with the mean
of this form. -/
theorem integral_formInner_mean [Fintype Γ] (hΓ : ∀ γ : Γ, MapsTo (fun x => γ • x) O O)
    {u : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F} (hu : LocMemLpFormOn I u 2 μ O)
    (hu' : ∀ γ : Γ, ∀ᵐ x ∂μ, x ∈ O → twistedPullback I τ γ u x = u x) {φ : LpForm I F n 2 μ}
    (hφ : φ ∈ LpForm.compactlySupportedIn I F n 2 μ O 𝕜) :
    ∫ x, formInner 𝕜 (u x) (h.mean 2 n φ x) ∂μ = ∫ x, formInner 𝕜 (u x) (φ x) ∂μ := by
  have h1 (γ : Γ) : ∫ x, formInner 𝕜 (u x) (h.lp 2 n γ φ x) ∂μ =
      ∫ x, formInner 𝕜 (u x) (φ x) ∂μ := by
    obtain ⟨K, hK, hKO, hφK⟩ := hφ
    have h2 : ∫ x, formInner 𝕜 (u x) (h.lp 2 n γ φ x) ∂μ =
        ∫ x, formInner 𝕜 (u x) (twistedPullback I τ γ φ x) ∂μ :=
      integral_congr_ae ((h.coeFn_lp γ φ).mono fun x hx => congrArg _ hx)
    have h3 := h.integral_formInner_twistedPullback γ⁻¹ u φ
    rw [inv_inv] at h3
    rw [h2, ← h3]
    exact LpForm.integral_formInner_congr_left hφK
      ((hu' γ⁻¹).mono fun x hx hxK => hx (hKO hxK))
  let S := LpForm.compactlySupportedIn I F n 2 μ O 𝕜
  have h4 : ∀ ψ : S, LpForm.pairing 𝕜 hu ψ = ∫ x, formInner 𝕜 (u x) (ψ.1 x) ∂μ :=
    LpForm.pairing_apply hu
  let ψ (γ : Γ) : S := ⟨h.lp 2 n γ φ, h.lp_mem_compactlySupportedIn hΓ γ hφ⟩
  have h5 : h.mean 2 n φ = ((Fintype.card Γ : 𝕜)⁻¹ • ∑ γ : Γ, ψ γ : S) := by
    rw [mean_apply, Submodule.coe_smul, Submodule.coe_sum]
  rw [h5, ← h4, map_smul, map_sum, Finset.sum_congr rfl fun γ _ => (h4 (ψ γ)).trans (h1 γ),
    Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul 𝕜, smul_smul,
    inv_mul_cancel₀ (by simp), one_smul]

end operators

end IsIsometricAction

/-! ### Exactness, duality and primitives with a bound -/

section exact

variable [MeasurableSpace E] [BorelSpace E] [T2Space M] [CompleteSpace F] [FiniteDimensional 𝕜 F]
  [Fintype Γ]

/-- **When is an equivariant form exact?** For an isometric action of a finite group an equivariant
form `u` which is locally in `L²` on `O` has an equivariant primitive which is locally in `L²` if
and only if `∫ ⟨u, φ⟩ = 0` for the *equivariant* coclosed forms `φ` in `L²` with compact support in
`O`. -/
theorem IsIsometricAction.exists_equivariant_primitive_iff (h : IsIsometricAction I μ τ)
    (hμ : IsLocallyHaarOn I univ μ) (hO : IsOpen O) (hΓ : ∀ γ : Γ, MapsTo (fun x => γ • x) O O)
    {u : ∀ x : M, TangentSpace I x [⋀^Fin (n + 1)]→L[ℝ] F} (hu : LocMemLpFormOn I u 2 μ O)
    (hu' : ∀ γ : Γ, ∀ᵐ x ∂μ, x ∈ O → twistedPullback I τ γ u x = u x) :
    (∃ v, LocMemLpFormOn I v 2 μ O ∧ MHasWeakExtDeriv I O v u ∧ IsEquivariantFormOn I τ v univ) ↔
      ∀ φ ∈ LpForm.compactCoclosed I F μ O 𝕜 (n + 1), φ ∈ h.invariants 2 (n + 1) →
        ∫ x, formInner 𝕜 (u x) (φ x) ∂μ = 0 := by
  constructor
  · rintro ⟨v, h1, h2, -⟩ φ hφ -
    exact (LpForm.exists_mhasWeakExtDeriv_iff hμ hO hu).1 ⟨v, h1, h2⟩ φ hφ
  · intro h1
    obtain ⟨v, h2, h3⟩ := (LpForm.exists_mhasWeakExtDeriv_iff (𝕜 := 𝕜) hμ hO hu).2 fun φ hφ => by
      rw [← h.integral_formInner_mean hΓ hu hu' (LpForm.compactCoclosed_le _ hφ)]
      exact h1 _ (h.mean_mem_of_forall fun γ => h.lp_mem_compactCoclosed hμ hΓ γ hφ)
        (h.mean_mem_invariants φ)
    obtain ⟨w, h4, h5, h6⟩ := h3.exists_equivariant hμ (subset_univ O) h2 one_le_two hΓ hu'
    exact ⟨w, h5, h4, h6⟩

/-- **Duality for equivariant forms.** Every linear functional on the equivariant coclosed forms in
`L²` with compact support in `O` that vanishes on the coexact ones is `φ ↦ ∫ ⟨w, φ⟩`, with an
equivariant closed form `w` which is locally in `L²` on `O`. -/
theorem IsIsometricAction.exists_equivariant_closed_eq (h : IsIsometricAction I μ τ)
    (hμ : IsLocallyHaarOn I univ μ) (hO : IsOpen O) (hΓ : ∀ γ : Γ, MapsTo (fun x => γ • x) O O)
    (ℓ : ↥(LpForm.compactCoclosed I F μ O 𝕜 n ⊓ h.invariants 2 n) →ₗ[𝕜] 𝕜)
    (hℓ : ∀ φ : ↥(LpForm.compactCoclosed I F μ O 𝕜 n ⊓ h.invariants 2 n),
      (φ : LpForm I F n 2 μ) ∈ LpForm.compactCoexact I F n μ O 𝕜 → ℓ φ = 0) :
    ∃ w : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F, LocMemLpFormOn I w 2 μ O ∧
      MHasWeakExtDeriv I O w (fun _ => 0) ∧ IsEquivariantFormOn I τ w univ ∧
        ∀ φ : ↥(LpForm.compactCoclosed I F μ O 𝕜 n ⊓ h.invariants 2 n),
          ∫ x, formInner 𝕜 (w x) ((φ : LpForm I F n 2 μ) x) ∂μ = ℓ φ := by
  let P : LpForm.compactCoclosed I F μ O 𝕜 n →ₗ[𝕜]
      ↥(LpForm.compactCoclosed I F μ O 𝕜 n ⊓ h.invariants 2 n) :=
    ((h.mean 2 n).toLinearMap ∘ₗ Submodule.subtype _).codRestrict _ fun φ =>
      ⟨h.mean_mem_of_forall fun γ => h.lp_mem_compactCoclosed hμ hΓ γ φ.2,
        h.mean_mem_invariants φ.1⟩
  obtain ⟨w, h1, h2, h3⟩ := LpForm.exists_closed_eq hμ hO (ℓ ∘ₗ P) fun φ hφ =>
    hℓ _ (h.mean_mem_of_forall fun γ => h.lp_mem_compactCoexact hμ hΓ γ hφ)
  refine ⟨_, h1.equivariantMean hμ (subset_univ O) hO hΓ one_le_two,
    (h2.equivariantMean (τ := τ) hΓ).congr (fun _ _ => rfl) fun x _ =>
      congrFun (equivariantMeanₗ_apply.symm.trans (map_zero (equivariantMeanₗ I (n + 1) τ))) x,
    isEquivariantFormOn_equivariantMean τ w univ, fun φ => ?_⟩
  rw [h.integral_formInner_equivariantMean hμ (subset_univ O) hO hΓ h1
    (LpForm.compactCoclosed_le _ φ.2.1) φ.2.2]
  refine (h3 ⟨φ, φ.2.1⟩).trans (congrArg ℓ (Subtype.ext ?_))
  exact h.mean_eq_self φ.2.2

/-- **Equivariant primitives with a bound.** Let `K` be a compact subset of `O` that is mapped to
itself by the group. There are a compact set `K' ⊆ O` and a constant `C` such that every equivariant
form `u` which is exact on `O` is `dv` on the interior of `K`, with an equivariant form `v` in `L²`
that vanishes outside `K` and with `‖v‖ ≤ C ‖u‖_{L²(K')}`. -/
theorem IsIsometricAction.exists_equivariant_primitive_norm_le (h : IsIsometricAction I μ τ)
    (hμ : IsLocallyHaarOn I univ μ) (hO : IsOpen O) (hK : IsCompact K) (hKO : K ⊆ O)
    (hΓ : ∀ γ : Γ, MapsTo (fun x => γ • x) K K) (n : ℕ) :
    ∃ (K' : Set M) (C : ℝ), IsCompact K' ∧ K ⊆ K' ∧ K' ⊆ O ∧
      ∀ u ∈ LpForm.locExact I F μ 𝕜 hO (n + 1),
        (∀ γ : Γ, ∀ᵐ x ∂μ, x ∈ K → twistedPullback I τ γ u x = u x) →
        ∃ v ∈ LpForm.supportedIn I F n 2 μ K 𝕜, v ∈ h.invariants 2 n ∧
          MHasWeakExtDeriv I (interior K) v u ∧
            ‖v‖ ≤ C * (eLpNorm (fun x => formNorm (u x)) 2 (μ.restrict K')).toReal := by
  obtain ⟨K', C, h1, h2, h3, h4⟩ := LpForm.exists_primitive_norm_le (F := F) (𝕜 := 𝕜) hμ hO hK hKO n
  refine ⟨K', C, h1, h2, h3, fun u hu hu' => ?_⟩
  obtain ⟨v, h5, h6, h7⟩ := h4 u hu
  have h8 (γ : Γ) : MapsTo (fun x => γ • x) (interior K) (interior K) :=
    mapsTo_iff_image_subset.2 <| interior_maximal ((image_mono interior_subset).trans
      (hΓ γ).image_subset) ((Diffeomorph.constSMul I γ : M ≃ₘ^∞⟮I, I⟯ M).toHomeomorph.isOpenMap _
        isOpen_interior)
  refine ⟨h.mean 2 n v, h.mean_mem_of_forall fun γ => h.lp_mem_supportedIn (hΓ γ⁻¹) h5,
    h.mean_mem_invariants v, ?_, (h.norm_mean_le v).trans h7⟩
  exact (h6.equivariantMean h8).congr_ae hμ (subset_univ _)
    ((h.coeFn_mean v).mono fun x hx _ => hx.symm) ((ae_all_iff.2 hu').mono fun x hx hxK =>
      equivariantMean_eq fun γ => hx γ (interior_subset hxK))

end exact

/-! ### The theorem of Hodge -/

section compact

variable [MeasurableSpace E] [BorelSpace E] [T2Space M] [CompleteSpace F] [FiniteDimensional 𝕜 F]
  [CompactSpace M]

namespace IsIsometricAction

/-- **The isomorphism of the cohomology of a compact manifold with the harmonic forms commutes with
the action of a group of isometries**, which may be infinite. -/
theorem equivHarmonic_twistedMap (h : IsIsometricAction I μ τ) (hμ : IsLocallyHaarOn I univ μ)
    (γ : Γ) (c : DeRhamCohomology I M F n 𝕜) :
    (DeRhamCohomology.equivHarmonic F n 𝕜 hμ (DeRhamCohomologyOn.twistedMap τ (γ := γ)
      (mapsTo_univ _ _) c) : LpForm I F n 2 μ) =
      h.lp 2 n γ (DeRhamCohomology.equivHarmonic F n 𝕜 hμ c) := by
  obtain ⟨ω, hω, h0, rfl⟩ := DeRhamCohomology.exists_of_eq c
  have h1 := (DeRhamCohomology.equivHarmonic_of_eq_iff (𝕜 := 𝕜) hμ hω h0).1 rfl
  set a := DeRhamCohomology.equivHarmonic F n 𝕜 hμ (.of 𝕜 hω h0)
  have h2 := h.twistedPullback_mem_locExact (γ := γ) hμ subset_rfl isOpen_univ (mapsTo_univ _ _) h1
  have hω' : ContMDiffFormOn I ∞ (twistedPullback I τ γ ω) univ :=
    hω.twistedPullback isOpen_univ (mapsTo_univ _ _)
  have h0' : mextDeriv I (twistedPullback I τ γ ω) = 0 := funext fun x =>
    (twistedPullback_mem_closedForms (𝕜 := 𝕜) (hO := isOpen_univ) (mapsTo_univ _ _)
      ⟨hω, fun x _ => congrFun h0 x⟩).2 x trivial
  have h3 : DeRhamCohomology.equivHarmonic F n 𝕜 hμ (.of 𝕜 hω' h0') =
      ⟨h.lp 2 n γ a, h.lp_mem_harmonic hμ (fun _ => mapsTo_univ _ _) γ a.2⟩ := by
    refine (DeRhamCohomology.equivHarmonic_of_eq_iff hμ hω' h0').2
      (LpForm.mem_locExact_congr_ae hμ subset_rfl h2 ?_)
    refine (h.coeFn_lp γ a.1).mono fun x hx _ => ?_
    rw [Pi.sub_apply, hx, ← twistedPullbackₗ_apply, map_sub]
    rfl
  exact congrArg Subtype.val h3

/-- On a compact manifold a class is in the equivariant part of the cohomology if and only if its
harmonic form is equivariant. -/
theorem equivHarmonic_mem_invariants_iff (h : IsIsometricAction I μ τ)
    (hμ : IsLocallyHaarOn I univ μ) {c : DeRhamCohomology I M F n 𝕜} :
    (DeRhamCohomology.equivHarmonic F n 𝕜 hμ c : LpForm I F n 2 μ) ∈ h.invariants 2 n ↔
      c ∈ DeRhamCohomologyOn.equivariantPart I n isOpen_univ τ fun _ => mapsTo_univ _ _ := by
  rw [mem_invariants_iff, DeRhamCohomologyOn.mem_equivariantPart_iff]
  refine forall_congr' fun γ => ?_
  rw [← h.equivHarmonic_twistedMap hμ, Subtype.coe_inj, EmbeddingLike.apply_eq_iff_eq]

/-- **The equivariant part of the cohomology of a compact manifold is isomorphic to the space of the
equivariant harmonic forms.** -/
noncomputable def equivariantPartEquivHarmonic (h : IsIsometricAction I μ τ)
    (hμ : IsLocallyHaarOn I univ μ) (n : ℕ) :
    DeRhamCohomologyOn.equivariantPart I n (isOpen_univ (X := M)) τ (fun _ => mapsTo_univ _ _) ≃ₗ[𝕜]
      ↥(LpForm.harmonic I F μ univ 𝕜 n ⊓ h.invariants 2 n) :=
  ((LinearEquiv.ofEq _ _ (Submodule.ext fun c => (h.equivHarmonic_mem_invariants_iff hμ).symm.trans
    (and_iff_right (DeRhamCohomology.equivHarmonic F n 𝕜 hμ c).2).symm)).trans
      ((DeRhamCohomology.equivHarmonic F n 𝕜 hμ).ofSubmodule' ((LpForm.harmonic I F μ univ 𝕜 n ⊓
        h.invariants 2 n).comap (Submodule.subtype _)))).trans
          (Submodule.comapSubtypeEquivOfLe inf_le_left)

theorem coe_equivariantPartEquivHarmonic_apply (h : IsIsometricAction I μ τ)
    (hμ : IsLocallyHaarOn I univ μ) (c : DeRhamCohomologyOn.equivariantPart I n
      (isOpen_univ (X := M)) τ (fun _ => mapsTo_univ _ _)) :
    (h.equivariantPartEquivHarmonic hμ n c : LpForm I F n 2 μ) =
      DeRhamCohomology.equivHarmonic F n 𝕜 hμ c := rfl

/-- If the sum of three orthogonal vectors is zero, they are zero. -/
private theorem eq_zero_of_add_add_eq_zero {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace 𝕜 V] {a b c : V} (h : a + b + c = 0) (hab : inner 𝕜 b a = 0)
    (hac : inner 𝕜 c a = 0) (hbc : inner 𝕜 c b = 0) : a = 0 ∧ b = 0 ∧ c = 0 := by
  have h1 : inner 𝕜 (a + b + c) a = 0 := by rw [h, inner_zero_left]
  have h2 : inner 𝕜 (a + b + c) b = 0 := by rw [h, inner_zero_left]
  rw [inner_add_left, inner_add_left, hab, hac, add_zero, add_zero, inner_self_eq_zero] at h1
  rw [inner_add_left, inner_add_left, hbc, inner_eq_zero_symm.1 hab, zero_add, add_zero,
    inner_self_eq_zero] at h2
  exact ⟨h1, h2, by simpa [h1, h2] using h⟩

omit [MeasurableSpace E] [BorelSpace E] [T2Space M] [FiniteDimensional 𝕜 F] [CompactSpace M] in
/-- Let `T` be a closed operator between spaces of forms that commutes with the action. An
equivariant form in the range of `T` is the image of an equivariant form: the preimage that is
orthogonal to the kernel is unique. The group may be infinite. -/
private theorem exists_mem_invariants_mem_graph {m : ℕ} (h : IsIsometricAction I μ τ)
    {T : LpForm I F n 2 μ →ₗ.[𝕜] LpForm I F m 2 μ} (hT : T.IsClosed)
    (hΓ : ∀ (γ : Γ) (x : LpForm I F n 2 μ) (v : LpForm I F m 2 μ), (x, v) ∈ T.graph →
      (h.lp 2 n γ x, h.lp 2 m γ v) ∈ T.graph) {x : LpForm I F n 2 μ} {v : LpForm I F m 2 μ}
    (hx : (x, v) ∈ T.graph) (hv : v ∈ h.invariants 2 m) :
    ∃ x' ∈ h.invariants 2 n, (x', v) ∈ T.graph := by
  have := hT.hasOrthogonalProjection_ker
  have h1 : (x - T.ker.starProjection x, v) ∈ T.graph := by
    simpa using T.graph.sub_mem hx
      (LinearPMap.mem_ker_iff_mem_graph.1 (T.ker.starProjection_apply_mem x))
  have h2 := T.ker.sub_starProjection_mem_orthogonal x
  refine ⟨_, h.mem_invariants_iff.2 fun γ => ?_, h1⟩
  have h3 := hΓ γ _ _ h1
  rw [h.mem_invariants_iff.1 hv] at h3
  refine LinearPMap.eq_of_mem_graph_of_mem_orthogonal_ker h3 h1
    ((Submodule.mem_orthogonal' _ _).2 fun k hk => ?_) h2
  rw [inner_lp_left]
  refine (Submodule.mem_orthogonal' _ _).1 h2 _ (LinearPMap.mem_ker_iff_mem_graph.2 ?_)
  have h4 := hΓ γ⁻¹ _ _ (LinearPMap.mem_ker_iff_mem_graph.1 hk)
  rwa [map_zero] at h4

/-- **The Hodge decomposition of equivariant forms** on a compact manifold: all three parts are
equivariant. The group of isometries may be infinite. -/
theorem exists_harmonic_add_extDeriv_add_codiff (h : IsIsometricAction I μ τ)
    (hμ : IsLocallyHaarOn I univ μ) {u : LpForm I F (n + 1) 2 μ} (hu : u ∈ h.invariants 2 (n + 1)) :
    ∃ a ∈ LpForm.harmonic I F μ univ 𝕜 (n + 1), a ∈ h.invariants 2 (n + 1) ∧
      ∃ x ∈ h.invariants 2 n, ∃ y ∈ h.invariants 2 (n + 2), ∃ v w : LpForm I F (n + 1) 2 μ,
        (x, v) ∈ (LpForm.extDeriv I F n 2 μ univ 𝕜).graph ∧
          (y, w) ∈ (LpForm.codiff I F (n + 1) μ univ 𝕜).graph ∧ u = a + v + w := by
  obtain ⟨a, ha, x, y, h1⟩ :=
    LpForm.exists_harmonic_add_extDeriv_add_codiff_of_compactSpace (𝕜 := 𝕜) hμ u
  have hΓ (γ : Γ) : MapsTo (fun x : M => γ • x) univ univ := mapsTo_univ _ _
  have hx := LinearPMap.mem_graph (LpForm.extDeriv I F n 2 μ univ 𝕜) x
  have hy := LinearPMap.mem_graph (LpForm.codiff I F (n + 1) μ univ 𝕜) y
  set v := LpForm.extDeriv I F n 2 μ univ 𝕜 x
  set w := LpForm.codiff I F (n + 1) μ univ 𝕜 y
  -- the three parts are unique, so they are equivariant
  have key (γ : Γ) : h.lp 2 (n + 1) γ a = a ∧ h.lp 2 (n + 1) γ v = v ∧
      h.lp 2 (n + 1) γ w = w := by
    have hr {m k : ℕ} {T : LpForm I F m 2 μ →ₗ.[𝕜] LpForm I F k 2 μ} {x x' : LpForm I F m 2 μ}
        {v v' : LpForm I F k 2 μ} (h1 : (x, v) ∈ T.graph) (h2 : (x', v') ∈ T.graph) :
        v' - v ∈ T.toFun.range.topologicalClosure := by
      obtain ⟨z, -, hz⟩ := (LinearPMap.mem_graph_iff _).1 (T.graph.sub_mem h2 h1)
      exact Submodule.le_topologicalClosure _ ⟨z, hz⟩
    have h2 := (LpForm.harmonic I F μ univ 𝕜 (n + 1)).sub_mem (h.lp_mem_harmonic hμ hΓ γ ha) ha
    have h3 := hr hx (h.lp_mem_graph_extDeriv hμ (hΓ γ) hx)
    have h4 := hr hy (h.lp_mem_graph_codiff hμ hΓ γ hy)
    have h5 := h.mem_invariants_iff.1 hu γ
    rw [h1, map_add, map_add] at h5
    obtain ⟨h6, h7, h8⟩ := eq_zero_of_add_add_eq_zero (𝕜 := 𝕜)
      (a := h.lp 2 (n + 1) γ a - a) (b := h.lp 2 (n + 1) γ v - v) (c := h.lp 2 (n + 1) γ w - w)
      (by rw [← sub_eq_zero.2 h5]; abel)
      (LpForm.isOrtho_harmonic_range_extDeriv hμ h2 _ h3)
      (LpForm.isOrtho_ker_extDeriv_range_codiff hμ h2.1 _ h4)
      (LpForm.isOrtho_range_extDeriv_range_codiff hμ h3 _ h4)
    exact ⟨sub_eq_zero.1 h6, sub_eq_zero.1 h7, sub_eq_zero.1 h8⟩
  obtain ⟨x', hx', h2⟩ := h.exists_mem_invariants_mem_graph (LpForm.isClosed_extDeriv hμ)
    (fun γ _ _ => h.lp_mem_graph_extDeriv hμ (hΓ γ)) hx
      (h.mem_invariants_iff.2 fun γ => (key γ).2.1)
  obtain ⟨y', hy', h3⟩ := h.exists_mem_invariants_mem_graph (LpForm.isClosed_codiff hμ)
    (fun γ _ _ => h.lp_mem_graph_codiff hμ hΓ γ) hy
      (h.mem_invariants_iff.2 fun γ => (key γ).2.2)
  exact ⟨a, ha, h.mem_invariants_iff.2 fun γ => (key γ).1, x', hx', y', hy', v, w, h2, h3, h1⟩

end IsIsometricAction

end compact
