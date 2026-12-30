/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Hodge.Star
import Geomlib.Manifold.Star.ChangeOfVariables

/-!
# Poincaré duality

Let `O` be an oriented open subset of a manifold of dimension `k + l`. The de Rham cohomology of `O`
in degree `k` is the dual space of the cohomology with compact supports in degree `l`. There is no
condition on `O`, in particular no finite cover by balls, and none of finite dimension: the space on
the right is the full algebraic dual space. The space of values `F` of the forms has finite
dimension over `𝕜`, which is the field of real or that of complex numbers.

The metric is an auxiliary object. It need only be continuous, and it serves to write the pairing.
The star operator is normalised by `α ∧ *β = ⟨α, β⟩ vol`, and for `ω` of degree `k` and `ψ` of
degree `l` one has `⟨ω, *ψ⟩ vol = (-1)^(k l) ω̄ ∧ ψ`. So the pairing `∫ ⟨ω, *ψ⟩` of this file is
`(-1)^(k l) ∫ ω̄ ∧ ψ`, with a conjugation on `ω` if `𝕜 = ℂ`. On an oriented surface in
degree 1 it is **minus** `∫ ω̄ ∧ ψ`: for `ω = dx` and `ψ = dy` it is `⟨dx, *dy⟩ = -⟨dx, dx⟩`. See
`HodgeExamples.oneWedge_apply_eq_formInner_hodgeStar` for the sign with `k = 1` and
`HodgeExamples.poincareDuality_torusDz` for a value. The pairing does not depend on the metric
(`DeRhamCohomologyOn.poincareDuality_eq_of_metrics`).

The proof is the duality theorem of `Geomlib.Hodge.Duality` together with the star operator
(`Geomlib.Hodge.Star`) and the comparison of smooth forms with forms locally in `L²`
(`Geomlib.Hodge.DeRhamHodge`).

## Main statements

* `DeRhamCohomologyOn.poincareDuality`: **the isomorphism**, and
  `DeRhamCohomologyOn.poincareDuality_mk`: the formula for the pairing.
* `ContMDiffFormOn.exists_mextDeriv_eq_iff`: a closed form `ω` is exact if and only if
  `∫ ⟨ω, *ψ⟩ = 0` for all closed `ψ` with compact support. `IsTestForm.exists_mextDeriv_eq_iff`: a
  closed `ψ` with compact support is `dα` with `α` of compact support if and only if
  `∫ ⟨ω, *ψ⟩ = 0` for all closed `ω`.
* `DeRhamCohomologyOn.finrank_eq_finrank_compact`, `DeRhamCohomologyOn.subsingleton_iff_compact`,
  `DeRhamCohomologyOn.finiteDimensional_iff_compact`: the dimensions.
* `DeRhamCohomologyOn.sum_neg_one_pow_finrank_compact`: the Euler characteristics.
* `DeRhamCohomologyOn.poincareDuality_toDeRhamCohomologyOn`: the pairing is symmetric up to a sign
  on the classes with compact supports.
* **The duality is natural.** `DeRhamCohomologyOn.poincareDuality_restrict`: the restriction to a
  smaller open set is dual to the extension by zero. `DeRhamCohomologyOn.poincareDuality_map`:
  diffeomorphisms that respect the orientation. `DeRhamCohomologyOn.poincareDuality_neg`: the
  opposite orientation changes the sign. `DeRhamCohomologyOn.poincareDuality_eq_of_metrics`: the
  metric does not matter.
* `DeRhamCohomologyOn.subsingleton_of_not_isCompact`: **the cohomology of the highest degree of a
  connected set that is not compact is zero.** `DeRhamCohomologyCompact.finrank_top`: with compact
  supports it has the dimension of `F`. `IsTestForm.exists_mextDeriv_eq_iff_integral_eq_zero`: a
  form of the highest degree with compact support is `dα`, with `α` of compact support, if and only
  if its integral is zero.
* `DeRhamCohomology.poincareDuality`: the case of a compact manifold.
* `DeRhamCohomology.finrank_eq_finrank`: **the Betti numbers of a compact orientable manifold are
  symmetric**, and `DeRhamCohomology.sum_neg_one_pow_finrank_eq_zero`: the Euler characteristic is
  zero in odd dimension. In these statements there is no metric.
* `LpForm.exists_extDeriv_primitive_bound`: primitives with bounds and with supports in a fixed
  compact set.
* `DeRhamCohomologyCompact.equivCoclosed`: the cohomology with compact supports is the space of
  coclosed forms in `L²` with compact support modulo the coexact ones.
-/

open Set Filter MeasureTheory Module Bundle LpForm
open scoped Manifold Topology ManifoldOrientation

local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [MeasurableSpace M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [BorelSpace M] [IsManifold I ∞ M] [BoundarylessManifold I M] [SecondCountableTopology M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F] {k l n : ℕ}
  {O : Set M} {o : ∀ x : M, Orientation ℝ (TangentSpace I x) (Fin (finrank ℝ E))}
  {𝕜 : Type*} [RCLike 𝕜] [InnerProductSpace 𝕜 F] [IsScalarTower ℝ 𝕜 F]

/-! ### The cohomology with compact supports and the coclosed forms -/

namespace DeRhamCohomologyCompact

omit [CompleteSpace F] in
/-- The star of a smooth form with compact support is in `L²`. -/
theorem memLpForm_formStar (ho : IsOrientationOn I o O) (h : k + l = finrank ℝ E)
    {ψ : ∀ x : M, TangentSpace I x [⋀^Fin l]→L[ℝ] F} (hψ : IsTestForm I O ψ) :
    MemLpForm I (formStar o h ψ) 2 (riemannianVolume I M) := by
  have h1 : LocMemLpFormOn I ψ 2 (riemannianVolume I M) O :=
    ((hψ.contMDiffFormOn.mono (subset_univ O)).of_le (by simp)).locMemLpFormOn_of_isLocallyHaarOn
      isLocallyHaarOn_riemannianVolume ho.isOpen (subset_univ O) 2
  exact (h1.formStar ho h).memLpForm hψ.hasCompactFormSupport hψ.formSupport_subset
    (Eventually.of_forall fun x hx =>
      (formStar_eq_zero_iff h x).2 (eq_zero_of_notMem_formSupport hx))

/-- The star operator, from the closed smooth forms with compact support in `O` to the coclosed
forms in `L²` with compact support in `O`. -/
noncomputable def toCoclosed (ho : IsOrientationOn I o O) (h : k + l = finrank ℝ E) :
    compactClosedForms I F l 𝕜 O →ₗ[𝕜] compactCoclosed I F (riemannianVolume I M) O 𝕜 k where
  toFun ψ := ⟨(memLpForm_formStar ho h ψ.2.1).toLp, by
    have h' : l + k = finrank ℝ E := (add_comm l k).trans h
    refine (mem_compactCoclosed_iff_formStar ho h').2 ⟨⟨_, ψ.2.1.hasCompactFormSupport,
      ψ.2.1.formSupport_subset, (toLp_mem_supportedIn_iff _).2 (Eventually.of_forall fun x hx =>
        (formStar_eq_zero_iff h x).2 (eq_zero_of_notMem_formSupport hx))⟩, ?_⟩
    refine (((MHasWeakExtDeriv.of_contMDiffFormOn ho.isOpen
      ((ψ.2.1.contMDiffFormOn.mono (subset_univ O)).of_le (by simp))).const_smul
        ((-1 : ℝ) ^ (l * k))).congr_ae (isLocallyHaarOn_riemannianVolume.restrict ho.isOpen
          (subset_univ O)) subset_rfl ?_ ?_)
    · refine ae_restrict_of_ae ((coeFn_toLp (memLpForm_formStar ho h ψ.2.1)).mono fun x hx _ => ?_)
      rw [formStar, hx]
      exact (formStar_formStar h h' x).symm
    · exact Eventually.of_forall fun x _ => by rw [ψ.2.2, Pi.zero_apply, smul_zero]⟩
  map_add' ψ ψ' := Subtype.ext <| (MemLpForm.toLp_eq_toLp_iff _
    ((memLpForm_formStar ho h ψ.2.1).add (memLpForm_formStar ho h ψ'.2.1))).2
      (Eventually.of_forall fun _ => hodgeStar_add _ _ _ _)
  map_smul' c ψ := Subtype.ext <| (MemLpForm.toLp_eq_toLp_iff _
    ((memLpForm_formStar ho h ψ.2.1).const_smul c)).2
      (Eventually.of_forall fun _ => hodgeStar_smul _ _ _ _)

theorem coeFn_toCoclosed (ho : IsOrientationOn I o O) (h : k + l = finrank ℝ E)
    (ψ : compactClosedForms I F l 𝕜 O) :
    ∀ᵐ x ∂riemannianVolume I M, (toCoclosed ho h ψ).1 x = formStar o h ψ.1 x :=
  coeFn_toLp (memLpForm_formStar ho h ψ.2.1)

/-- The coclosed form `*ψ` is coexact if and only if the class of `ψ` is zero. -/
theorem toCoclosed_mem_compactCoexact_iff (ho : IsOrientationOn I o O) :
    ∀ {l : ℕ} (h : k + l = finrank ℝ E) (ψ : compactClosedForms I F l 𝕜 O),
      (toCoclosed ho h ψ).1 ∈ compactCoexact I F k (riemannianVolume I M) O 𝕜 ↔ mk ψ = 0
  | 0, h, ψ => by
    have hμ := isLocallyHaarOn_riemannianVolume (I := I) (M := M)
    rw [mem_compactCoexact_iff_eq_zero (by omega), mk_zero_eq_zero_iff]
    refine ⟨fun h1 => Subtype.ext (funext fun x => ?_), fun h1 => ?_⟩
    · refine (ψ.2.1.contMDiffFormOn.of_le (by simp)).eqOn_of_ae_eq (ω' := fun _ => 0) .zero hμ
        isOpen_univ subset_rfl ?_ x (mem_univ x)
      filter_upwards [(LpForm.toLp_eq_iff (memLpForm_formStar ho h ψ.2.1)).1 h1,
        coeFn_zero (I := I) (F := F) (n := k) (p := 2) (μ := riemannianVolume I M)] with y h2 h3 _
      exact (formStar_eq_zero_iff h y).1 (h2.trans h3)
    · rw [h1, map_zero]
      rfl
  | l + 1, h, ψ => by
    have hμ := (isLocallyHaarOn_riemannianVolume (I := I) (M := M)).restrict ho.isOpen
      (subset_univ O)
    have h' : l + 1 + k = finrank ℝ E := (add_comm _ k).trans h
    have hs : (-1 : ℝ) ^ ((l + 1) * k) * (-1 : ℝ) ^ ((l + 1) * k) = 1 := by
      rw [← mul_pow]
      simp
    have h1 : ∀ᵐ x ∂(riemannianVolume I M).restrict O, x ∈ O →
        formStar o h' (toCoclosed ho h ψ).1 x = (-1 : ℝ) ^ ((l + 1) * k) • ψ.1 x :=
      ae_restrict_of_ae ((coeFn_toCoclosed ho h ψ).mono fun x hx _ => by
        rw [formStar, hx]
        exact formStar_formStar h h' x)
    rw [mem_compactCoexact_iff_formStar ho h', mk_eq_zero_iff_exists_weak hμ subset_rfl ho.isOpen,
      and_iff_right (compactCoclosed_le k (toCoclosed ho h ψ).2)]
    constructor
    · rintro ⟨v, h2, h3, K, hK, hKO, h4⟩
      refine ⟨fun x => (-1 : ℝ) ^ ((l + 1) * k) • v x, (h2.const_smul _).congr_ae hμ subset_rfl
        (Eventually.of_forall fun _ _ => rfl) (h1.mono fun x hx hxO => ?_),
          locMemLpFormOn_restrict_iff.2 (h3.const_smul _), K, hK, hKO,
            ae_restrict_of_ae (h4.mono fun x hx hxK => ?_)⟩
      · rw [hx hxO, smul_smul, hs, one_smul]
      · exact (congrArg _ (hx hxK.2)).trans (smul_zero _)
    · rintro ⟨v, h2, h3, K, hK, hKO, h4⟩
      classical
      let w : ∀ x : M, TangentSpace I x [⋀^Fin l]→L[ℝ] F := fun x =>
        if x ∈ K then (-1 : ℝ) ^ ((l + 1) * k) • v x else 0
      have h5 : ∀ᵐ x ∂(riemannianVolume I M).restrict O, x ∈ O →
          (-1 : ℝ) ^ ((l + 1) * k) • v x = w x := h4.mono fun x hx hxO => by
        by_cases hxK : x ∈ K
        · exact (ite_eq_left hxK).symm
        · rw [hx ⟨hxO, hxK⟩, smul_zero]
          exact (ite_eq_right hxK).symm
      exact ⟨w, (h2.const_smul _).congr_ae hμ subset_rfl h5
        (h1.mono fun x hx hxO => (hx hxO).symm),
          locMemLpFormOn_restrict_iff.1 ((h3.const_smul _).congr_ae h5), K, hK, hKO,
            Eventually.of_forall fun x hx => ite_eq_right hx⟩

/-- Every coclosed form in `L²` with compact support in `O` differs from `*ψ` by a coexact form, for
a closed smooth form `ψ` with compact support in `O`. -/
theorem exists_toCoclosed_sub_mem (ho : IsOrientationOn I o O) :
    ∀ {l : ℕ} (h : k + l = finrank ℝ E) {φ : LpForm I F k 2 (riemannianVolume I M)},
      φ ∈ compactCoclosed I F (riemannianVolume I M) O 𝕜 k →
        ∃ ψ : compactClosedForms I F l 𝕜 O,
          (toCoclosed ho h ψ).1 - φ ∈ compactCoexact I F k (riemannianVolume I M) O 𝕜 := by
  intro l h φ hφ
  have hμ := isLocallyHaarOn_riemannianVolume (I := I) (M := M)
  have hμO := hμ.restrict ho.isOpen (subset_univ O)
  have h' : l + k = finrank ℝ E := (add_comm l k).trans h
  obtain ⟨h1, h2⟩ := (mem_compactCoclosed_iff_formStar ho h').1 hφ
  obtain ⟨K, hK, hKO, h3⟩ := id h1
  -- the form `u = ± *φ`, so that `*u = φ`
  let u : ∀ x : M, TangentSpace I x [⋀^Fin l]→L[ℝ] F := fun x =>
    (-1 : ℝ) ^ (k * l) • formStar o h' φ x
  have hu (x : M) : formStar o h u x = φ x :=
    (hodgeStar_smul _ _ _ _).trans (neg_one_pow_smul_formStar_formStar h' h φ x)
  have h4 : MHasWeakExtDeriv I O u fun _ => 0 :=
    (h2.const_smul _).congr (fun _ _ => rfl) fun _ _ => smul_zero _
  have h5 : LocMemLpFormOn I u 2 (riemannianVolume I M) O :=
    ((φ.memLpForm.locMemLpFormOn O).formStar ho h').const_smul _
  have h6 : ∀ᵐ x ∂riemannianVolume I M, x ∉ K → u x = 0 :=
    (mem_supportedIn_iff.1 h3).mono fun x hx hxK => by
      change _ • _ = _
      rw [(formStar_eq_zero_iff h' x).2 (hx hxK), smul_zero]
  cases l with
  | zero =>
    classical
    -- a representative that vanishes everywhere outside `K`
    let u₀ : ∀ x : M, TangentSpace I x [⋀^Fin 0]→L[ℝ] F := fun x => if x ∈ K then u x else 0
    have h7 : ∀ x ∉ K, u₀ x = 0 := fun x hx => ite_eq_right hx
    have h8 : ∀ᵐ x ∂riemannianVolume I M, u x = u₀ x := h6.mono fun x hx => by
      by_cases hxK : x ∈ K
      · exact (ite_eq_left hxK).symm
      · rw [hx hxK, h7 x hxK]
    obtain ⟨s, hs, h9, h10⟩ := (h4.congr_ae hμ (subset_univ O) (h8.mono fun x hx _ => hx)
      (Eventually.of_forall fun _ _ => rfl)).exists_contMDiffFormOn_ae_eq hμ (subset_univ O) .zero
    have h11 : ∀ x ∉ K, s x = 0 := fun x hx => by
      by_cases hxO : x ∈ O
      · exact ((hs.mono sdiff_subset).of_le (by simp)).eqOn_of_ae_eq (ω' := fun _ => 0) .zero hμ
          (ho.isOpen.sdiff hK.isClosed) (subset_univ _)
            (h9.mono fun y hy hyO => (hy hyO.1).symm.trans (h7 y hyO.2)) x ⟨hxO, hx⟩
      · rw [h10 x hxO, h7 x hx]
    have h12 : IsTestForm I O s := hs.isTestForm ho.isOpen hK hKO h11
    have h13 : ∀ᵐ x ∂riemannianVolume I M, u x = s x := by
      filter_upwards [h8, h9] with x h13 h14
      by_cases hxO : x ∈ O
      · rw [h13, h14 hxO]
      · rw [h13, h10 x hxO]
    have h14 : mextDeriv I s = 0 := by
      refine funext fun x => ?_
      by_cases hx : x ∈ O
      · exact (h4.congr_ae hμ (subset_univ O) (h13.mono fun x hx _ => hx)
          (Eventually.of_forall fun _ _ => rfl)).mextDeriv_eqOn hμ (subset_univ O)
            (hs.of_le (by simp)) .zero x hx
      · exact eq_zero_of_notMem_formSupport fun h15 => hx (h12.mextDeriv.formSupport_subset h15)
    refine ⟨⟨s, h12, h14⟩, ?_⟩
    have h15 : (toCoclosed ho h (⟨s, h12, h14⟩ : compactClosedForms I F 0 𝕜 O)).1 = φ := by
      refine (LpForm.toLp_eq_iff _).2 (h13.mono fun x hx => ?_)
      rw [← hu x, formStar, formStar, hx]
    rw [h15, sub_self]
    exact Submodule.zero_mem _
  | succ l =>
    obtain ⟨ψ, g, hg, ⟨K', hK', hKO', h7⟩, h8⟩ :=
      exists_mhasWeakExtDeriv_sub 𝕜 hμ (subset_univ O) h5 h4 hK hKO
        (h6.mono fun x hx hxK => hx hxK.2)
    refine ⟨ψ, (mem_compactCoexact_iff_formStar ho h').2 ⟨Submodule.sub_mem _
      (compactCoclosed_le k (toCoclosed ho h ψ).2) h1, fun x => -(-1 : ℝ) ^ (k * (l + 1)) • g x,
        ?_, (hg.locMemLpFormOn O).const_smul _, K', hK', hKO',
          Eventually.of_forall fun x hx => (congrArg _ (h7 x hx)).trans (smul_zero _)⟩⟩
    refine ((h8.mono (subset_univ O) ho.isOpen).const_smul _).congr_ae hμO subset_rfl
      (Eventually.of_forall fun _ _ => rfl) (ae_restrict_of_ae ?_)
    filter_upwards [coeFn_sub (toCoclosed ho h ψ).1 φ, coeFn_toCoclosed ho h ψ] with x h9 h10 _
    have h11 : formStar o h' (formStar o h ψ.1) x = (-1 : ℝ) ^ ((l + 1) * k) • ψ.1 x :=
      formStar_formStar h h' x
    have h12 : formStar o h' (formStar o h u) x = (-1 : ℝ) ^ ((l + 1) * k) • u x :=
      formStar_formStar h h' x
    rw [formStar, h9, h10, ← hu x, hodgeStar_sub]
    refine Eq.trans ?_ (congrArg₂ (· - ·) h11 h12).symm
    rw [mul_comm k, neg_smul, smul_sub, neg_sub]

/-- **The model of the cohomology with compact supports.** Let `O` be an oriented open subset of a
Riemannian manifold of dimension `k + l`. The star operator induces an isomorphism of the cohomology
with compact supports in degree `l` with the coclosed forms in `L²` of degree `k` with compact
support in `O`, modulo the coexact ones. The metric need only be continuous. -/
noncomputable def equivCoclosed (ho : IsOrientationOn I o O) (h : k + l = finrank ℝ E) :
    DeRhamCohomologyCompact I F l 𝕜 O ≃ₗ[𝕜] compactCoclosed I F (riemannianVolume I M) O 𝕜 k ⧸
      (compactCoexact I F k (riemannianVolume I M) O 𝕜).comap
        (compactCoclosed I F (riemannianVolume I M) O 𝕜 k).subtype :=
  have h1 (ψ : compactClosedForms I F l 𝕜 O) :
      Submodule.mkQ ((compactCoexact I F k (riemannianVolume I M) O 𝕜).comap
        (compactCoclosed I F (riemannianVolume I M) O 𝕜 k).subtype) (toCoclosed ho h ψ) = 0 ↔
          mk ψ = 0 := by
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact toCoclosed_mem_compactCoexact_iff ho h ψ
  .ofBijective (Submodule.liftQ _ (Submodule.mkQ _ ∘ₗ toCoclosed ho h) fun ψ hψ =>
    LinearMap.mem_ker.2 ((h1 ψ).2 ((Submodule.Quotient.mk_eq_zero _).2 hψ))) <| by
    constructor
    · rw [injective_iff_map_eq_zero]
      intro c hc
      obtain ⟨ψ, rfl⟩ := mk_surjective c
      exact (h1 ψ).1 hc
    · intro c
      obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ c
      obtain ⟨ψ, hψ⟩ := exists_toCoclosed_sub_mem ho h φ.2
      exact ⟨mk ψ, (Submodule.Quotient.eq _).2 hψ⟩

theorem equivCoclosed_mk (ho : IsOrientationOn I o O) (h : k + l = finrank ℝ E)
    (ψ : compactClosedForms I F l 𝕜 O) :
    equivCoclosed ho h (mk ψ) = Submodule.Quotient.mk (toCoclosed ho h ψ) := rfl

end DeRhamCohomologyCompact

/-! ### Poincaré duality -/

variable [FiniteDimensional 𝕜 F]

namespace DeRhamCohomologyOn

/-- **Poincaré duality.** Let `O` be an oriented open subset of a Riemannian manifold of dimension
`k + l`. The de Rham cohomology of `O` in degree `k` is the full dual space of the cohomology with
compact supports in degree `l`. There is no condition on `O` and none of finite dimension. The
pairing is `([ω], [ψ]) ↦ ∫ ⟨ω, *ψ⟩`. It is conjugate linear in `ω`; for `𝕜 = ℝ` the isomorphism is
linear. -/
noncomputable def poincareDuality (ho : IsOrientationOn I o O) (h : k + l = finrank ℝ E) :
    DeRhamCohomologyOn I F k 𝕜 ho.isOpen ≃ₛₗ[starRingEnd 𝕜]
      Module.Dual 𝕜 (DeRhamCohomologyCompact I F l 𝕜 O) :=
  ((equivLoc F k 𝕜 isLocallyHaarOn_riemannianVolume (subset_univ O) ho.isOpen).trans
    (dualityEquiv I F k (riemannianVolume I M) 𝕜 isLocallyHaarOn_riemannianVolume
      ho.isOpen)).trans (DeRhamCohomologyCompact.equivCoclosed ho h).dualMap

theorem poincareDuality_mk (ho : IsOrientationOn I o O) (h : k + l = finrank ℝ E)
    (ω : closedForms I F k 𝕜 ho.isOpen) (ψ : compactClosedForms I F l 𝕜 O) :
    poincareDuality ho h (mk ω) (.mk ψ) =
      ∫ x, formInner 𝕜 (ω.1 x) (formStar o h ψ.1 x) ∂riemannianVolume I M := by
  refine (dualityEquiv_apply isLocallyHaarOn_riemannianVolume ho.isOpen
    ⟨ω.1, closedForms_le_locClosed isLocallyHaarOn_riemannianVolume (subset_univ O) ho.isOpen ω.2⟩
      (DeRhamCohomologyCompact.toCoclosed ho h ψ)).trans ?_
  refine integral_congr_ae ((DeRhamCohomologyCompact.coeFn_toCoclosed ho h ψ).mono fun x hx => ?_)
  dsimp only
  rw [hx]

/-- The cohomology in degree `k` and the cohomology with compact supports in degree `dim M - k` have
the same dimension; if one is infinite, both numbers are zero. -/
theorem finrank_eq_finrank_compact (ho : IsOrientationOn I o O) (h : k + l = finrank ℝ E) :
    finrank 𝕜 (DeRhamCohomologyOn I F k 𝕜 ho.isOpen) =
      finrank 𝕜 (DeRhamCohomologyCompact I F l 𝕜 O) :=
  (equivLoc F k 𝕜 isLocallyHaarOn_riemannianVolume (subset_univ O) ho.isOpen).finrank_eq.trans
    ((finrank_locClosed_quotient_eq isLocallyHaarOn_riemannianVolume ho.isOpen).trans
      (DeRhamCohomologyCompact.equivCoclosed ho h).finrank_eq.symm)

/-- The cohomology in degree `k` is zero if and only if the cohomology with compact supports in
degree `dim M - k` is zero. -/
theorem subsingleton_iff_compact (ho : IsOrientationOn I o O) (h : k + l = finrank ℝ E) :
    Subsingleton (DeRhamCohomologyOn I F k 𝕜 ho.isOpen) ↔
      Subsingleton (DeRhamCohomologyCompact I F l 𝕜 O) := by
  refine (poincareDuality ho h).toEquiv.subsingleton_congr.trans ⟨fun h1 => ?_, fun h1 =>
    ⟨fun f g => LinearMap.ext fun c => by rw [Subsingleton.elim c 0, map_zero, map_zero]⟩⟩
  refine subsingleton_of_forall_eq 0 fun c => (Module.forall_dual_apply_eq_zero_iff 𝕜 c).1
    fun f => ?_
  rw [Subsingleton.elim f 0]
  rfl

/-- The cohomology in degree `k` has finite dimension if and only if the cohomology with compact
supports in degree `dim M - k` has finite dimension. -/
theorem finiteDimensional_iff_compact (ho : IsOrientationOn I o O) (h : k + l = finrank ℝ E) :
    FiniteDimensional 𝕜 (DeRhamCohomologyOn I F k 𝕜 ho.isOpen) ↔
      FiniteDimensional 𝕜 (DeRhamCohomologyCompact I F l 𝕜 O) := by
  have e1 := equivLoc F k 𝕜 (isLocallyHaarOn_riemannianVolume (I := I) (M := M)) (subset_univ O)
    ho.isOpen
  have e2 := DeRhamCohomologyCompact.equivCoclosed (F := F) (𝕜 := 𝕜) ho h
  exact (Module.Finite.equiv_iff e1).trans ((finiteDimensional_locClosed_quotient_iff
    isLocallyHaarOn_riemannianVolume ho.isOpen).trans (Module.Finite.equiv_iff e2).symm)

end DeRhamCohomologyOn

/-- **A closed smooth form `ω` on `O` is exact if and only if `∫ ⟨ω, *ψ⟩ = 0` for all closed smooth
forms `ψ` with compact support in `O`.** -/
theorem ContMDiffFormOn.exists_mextDeriv_eq_iff (𝕜 : Type*) [RCLike 𝕜] [InnerProductSpace 𝕜 F]
    [IsScalarTower ℝ 𝕜 F] [FiniteDimensional 𝕜 F] (ho : IsOrientationOn I o O)
    (h : k + 1 + l = finrank ℝ E) {ω : ∀ x : M, TangentSpace I x [⋀^Fin (k + 1)]→L[ℝ] F}
    (hω : ContMDiffFormOn I ∞ ω O) (h0 : ∀ x ∈ O, _root_.mextDeriv I ω x = 0) :
    (∃ α : ∀ x : M, TangentSpace I x [⋀^Fin k]→L[ℝ] F, ContMDiffFormOn I ∞ α O ∧
      ∀ x ∈ O, _root_.mextDeriv I α x = ω x) ↔
        ∀ ψ : ∀ x : M, TangentSpace I x [⋀^Fin l]→L[ℝ] F, IsTestForm I O ψ →
          _root_.mextDeriv I ψ = 0 →
            ∫ x, formInner 𝕜 (ω x) (_root_.formStar o h ψ x) ∂riemannianVolume I M = 0 := by
  let c : closedForms I F (k + 1) 𝕜 ho.isOpen := ⟨ω, hω, h0⟩
  rw [← DeRhamCohomologyOn.mk_succ_eq_zero_iff (ω := c),
    ← (DeRhamCohomologyOn.poincareDuality ho h).map_eq_zero_iff]
  constructor
  · intro h1 ψ hψ hd
    rw [← DeRhamCohomologyOn.poincareDuality_mk ho h c ⟨ψ, hψ, hd⟩, h1]
    rfl
  · intro h1
    refine LinearMap.ext fun a => ?_
    obtain ⟨ψ, rfl⟩ := DeRhamCohomologyCompact.mk_surjective a
    exact (DeRhamCohomologyOn.poincareDuality_mk ho h c ψ).trans (h1 ψ.1 ψ.2.1 ψ.2.2)

/-- **A closed smooth form `ψ` with compact support in `O` is `dα` for a smooth form `α` with
compact support in `O` if and only if `∫ ⟨ω, *ψ⟩ = 0` for all closed smooth forms `ω` on `O`.** -/
theorem IsTestForm.exists_mextDeriv_eq_iff (𝕜 : Type*) [RCLike 𝕜] [InnerProductSpace 𝕜 F]
    [IsScalarTower ℝ 𝕜 F] [FiniteDimensional 𝕜 F] (ho : IsOrientationOn I o O)
    (h : k + (l + 1) = finrank ℝ E) {ψ : ∀ x : M, TangentSpace I x [⋀^Fin (l + 1)]→L[ℝ] F}
    (hψ : IsTestForm I O ψ) (h0 : _root_.mextDeriv I ψ = 0) :
    (∃ α : ∀ x : M, TangentSpace I x [⋀^Fin l]→L[ℝ] F, IsTestForm I O α ∧
      _root_.mextDeriv I α = ψ) ↔
      ∀ ω : ∀ x : M, TangentSpace I x [⋀^Fin k]→L[ℝ] F, ContMDiffFormOn I ∞ ω O →
        (∀ x ∈ O, _root_.mextDeriv I ω x = 0) →
          ∫ x, formInner 𝕜 (ω x) (formStar o h ψ x) ∂riemannianVolume I M = 0 := by
  let c : compactClosedForms I F (l + 1) 𝕜 O := ⟨ψ, hψ, h0⟩
  rw [← DeRhamCohomologyCompact.mk_succ_eq_zero_iff (ω := c),
    ← Module.forall_dual_apply_eq_zero_iff 𝕜]
  constructor
  · intro h1 ω hω hd
    rw [← DeRhamCohomologyOn.poincareDuality_mk ho h ⟨ω, hω, hd⟩ c, h1]
  · intro h1 ℓ
    obtain ⟨a, rfl⟩ := (DeRhamCohomologyOn.poincareDuality ho h).surjective ℓ
    obtain ⟨ω, rfl⟩ := DeRhamCohomologyOn.mk_surjective a
    exact (DeRhamCohomologyOn.poincareDuality_mk ho h ω c).trans (h1 ω.1 ω.2.1 ω.2.2)

/-! ### Primitives with bounds -/

omit [FiniteDimensional 𝕜 F] [SecondCountableTopology M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)] in
/-- **Extension by zero.** If the forms `v` and `u` vanish outside a compact subset of `O` and `u`
is the weak exterior derivative of `v` on `O`, then it is so on `M`. -/
theorem MHasWeakExtDeriv.of_isCompact {μ : Measure M}
    {v : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F}
    {u : ∀ x : M, TangentSpace I x [⋀^Fin (n + 1)]→L[ℝ] F} (h : MHasWeakExtDeriv I O v u)
    (hμ : IsLocallyHaarOn I univ μ) {K : Set M} (hK : IsCompact K) (hKO : K ⊆ O)
    (hv : ∀ᵐ x ∂μ, x ∉ K → v x = 0) (hu : ∀ᵐ x ∂μ, x ∉ K → u x = 0) :
    MHasWeakExtDeriv I univ v u := .of_locally isOpen_univ fun x _ => by
  by_cases hx : x ∈ K
  · exact ⟨O, hKO hx, h⟩
  · exact ⟨Kᶜ, hx, (MHasWeakExtDeriv.zero hK.isClosed.isOpen_compl).congr_ae hμ (subset_univ _)
      (hv.mono fun y hy hyK => (hy hyK).symm) (hu.mono fun y hy hyK => (hy hyK).symm)⟩

/-- **Primitives with bounds and with controlled supports.** Let `O` be oriented and let `L` be a
compact subset of `O`. There are a compact subset `L'` of `O` and a constant `C` such that every
form `ψ` in `L²` with support in `L` that is the weak exterior derivative of some form with compact
support in `O` is `dη` for a form `η` in `L²` with support in `L'` and with `‖η‖ ≤ C ‖ψ‖`. -/
theorem LpForm.exists_extDeriv_primitive_bound (ho : IsOrientationOn I o O)
    (h : l + 1 ≤ finrank ℝ E) {L : Set M} (hL : IsCompact L) (hLO : L ⊆ O) :
    ∃ (L' : Set M) (C : ℝ), IsCompact L' ∧ L ⊆ L' ∧ L' ⊆ O ∧
      ∀ ψ ∈ supportedIn I F (l + 1) 2 (riemannianVolume I M) L 𝕜,
        (∃ v : ∀ x : M, TangentSpace I x [⋀^Fin l]→L[ℝ] F, MHasWeakExtDeriv I O v ψ ∧
          LocMemLpFormOn I v 2 (riemannianVolume I M) O ∧ ∃ K, IsCompact K ∧ K ⊆ O ∧
            ∀ᵐ x ∂riemannianVolume I M, x ∉ K → v x = 0) →
        ∃ η ∈ supportedIn I F l 2 (riemannianVolume I M) L' 𝕜,
          (η, ψ) ∈ (extDeriv I F l 2 (riemannianVolume I M) univ 𝕜).graph ∧ ‖η‖ ≤ C * ‖ψ‖ := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le h
  have hμ := isLocallyHaarOn_riemannianVolume (I := I) (M := M)
  have hμO := hμ.restrict ho.isOpen (subset_univ O)
  have h1 : k + (l + 1) = finrank ℝ E := by omega
  have h1' : l + 1 + k = finrank ℝ E := by omega
  have h2 : l + (k + 1) = finrank ℝ E := by omega
  obtain ⟨L', C, hL', hLL', hLO', h3⟩ :=
    exists_codiff_primitive_bound (F := F) (𝕜 := 𝕜) hμ ho.isOpen hL hLO k
  refine ⟨L', C, hL', hLL', hLO', fun ψ hψ hex => ?_⟩
  -- the form `φ = *ψ`
  have h4 : MemLpForm I (formStar o h1 ψ) 2 (riemannianVolume I M) :=
    memLpForm_formStar (𝕜 := 𝕜) ho h1 ⟨L, hL, hLO, hψ⟩
  have h5 : h4.toLp ∈ supportedIn I F k 2 (riemannianVolume I M) L 𝕜 :=
    (toLp_mem_supportedIn_iff h4).2 ((mem_supportedIn_iff.1 hψ).mono fun x hx hxL =>
      (formStar_eq_zero_iff h1 x).2 (hx hxL))
  have h6 : ∀ᵐ x ∂(riemannianVolume I M).restrict O, x ∈ O →
      formStar o h1' h4.toLp x = (-1 : ℝ) ^ ((l + 1) * k) • ψ x :=
    ae_restrict_of_ae ((coeFn_toLp h4).mono fun x hx _ => by
      rw [formStar, hx]
      exact formStar_formStar h1 h1' x)
  have h7 : h4.toLp ∈ compactCoexact I F k (riemannianVolume I M) O 𝕜 := by
    obtain ⟨v, h8, h9, K, hK, hKO, h10⟩ := hex
    refine (mem_compactCoexact_iff_formStar ho h1').2 ⟨⟨L, hL, hLO, h5⟩,
      fun x => (-1 : ℝ) ^ ((l + 1) * k) • v x, (h8.const_smul _).congr_ae hμO subset_rfl
        (Eventually.of_forall fun _ _ => rfl) (h6.mono fun x hx hxO => (hx hxO).symm),
          h9.const_smul _, K, hK, hKO, h10.mono fun x hx hxK => ?_⟩
    beta_reduce
    rw [hx hxK, smul_zero]
  obtain ⟨χ, hχ, h8, h9⟩ := h3 _ ⟨h7, h5⟩
  -- the form `η = ± *χ`
  have h10 : MemLpForm I (fun x => ((-1 : ℝ) ^ (k + 1) * (-1) ^ ((l + 1) * k)) •
      formStar o h2 χ x) 2 (riemannianVolume I M) :=
    (memLpForm_formStar (𝕜 := 𝕜) ho h2 ⟨L', hL', hLO', hχ⟩).const_smul _
  have h11 : ∀ᵐ x ∂riemannianVolume I M, x ∉ L' → h10.toLp x = 0 := by
    filter_upwards [coeFn_toLp h10, mem_supportedIn_iff.1 hχ] with x hx hx' hxL
    rw [hx, (formStar_eq_zero_iff h2 x).2 (hx' hxL), smul_zero]
  have h12 : MHasWeakExtDeriv I O h10.toLp ψ := by
    refine (((mem_graph_codiff_iff_formStar ho h2 h1' ⟨L', hL', hLO', hχ⟩ ⟨L, hL, hLO, h5⟩).1
      h8).const_smul ((-1 : ℝ) ^ (k + 1) * (-1) ^ ((l + 1) * k))).congr_ae hμO subset_rfl
        (ae_restrict_of_ae ((coeFn_toLp h10).mono fun x hx _ => hx.symm))
          (h6.mono fun x hx hxO => ?_)
    have h13 (j : ℕ) : (-1 : ℝ) ^ j * (-1) ^ j = 1 := by
      rw [← mul_pow]
      simp
    rw [hx hxO, smul_smul, smul_smul]
    convert one_smul ℝ (ψ x) using 2
    linear_combination (-1 : ℝ) ^ ((l + 1) * k) * (-1 : ℝ) ^ ((l + 1) * k) * h13 (k + 1) +
      h13 ((l + 1) * k)
  refine ⟨h10.toLp, mem_supportedIn_iff.2 h11, (mem_graph_extDeriv_iff hμ).2
    (h12.of_isCompact hμ hL' hLO' h11 ((mem_supportedIn_iff.1 hψ).mono fun x hx hxL =>
      hx fun h => hxL (hLL' h))), ?_⟩
  have h14 : ‖h10.toLp‖ = ‖χ‖ := by
    rw [norm_toLp, norm_def]
    simp only [formNorm_smul, formNorm_formStar, norm_mul, norm_pow, norm_neg, norm_one, one_pow,
      one_mul]
  have h15 : ‖h4.toLp‖ = ‖ψ‖ := by
    rw [norm_toLp, norm_def]
    simp only [formNorm_formStar]
  rw [h14, ← h15]
  exact h9

/-! ### Betti numbers -/

namespace DeRhamCohomologyOn

/-- **The Euler characteristics** of the cohomology and of the cohomology with compact supports
differ by the sign `(-1)^dim M`. A space of infinite dimension counts as `0` here, by the
definition of `finrank`. So the theorem has its usual meaning only if all dimensions are finite. The
line without the integers has infinite dimension in degree 0 and gets the number `0` there. -/
theorem sum_neg_one_pow_finrank_compact (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [CompleteSpace F] [InnerProductSpace 𝕜 F] [IsScalarTower ℝ 𝕜 F] [FiniteDimensional 𝕜 F]
    (ho : IsOrientationOn I o O) :
    ∑ l ∈ Finset.range (finrank ℝ E + 1),
        (-1 : ℤ) ^ l * finrank 𝕜 (DeRhamCohomologyCompact I F l 𝕜 O) =
      (-1) ^ finrank ℝ E * ∑ k ∈ Finset.range (finrank ℝ E + 1),
        (-1 : ℤ) ^ k * finrank 𝕜 (DeRhamCohomologyOn I F k 𝕜 ho.isOpen) := by
  rw [← Finset.sum_flip, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k + (finrank ℝ E - k) = finrank ℝ E := by
    have := Finset.mem_range.1 hk
    omega
  have h1 : (-1 : ℤ) ^ finrank ℝ E * (-1) ^ k = (-1) ^ (finrank ℝ E - k) := by
    conv_lhs => rw [← hk', pow_add, mul_right_comm, ← mul_pow]
    simp
  rw [← finrank_eq_finrank_compact ho hk', ← mul_assoc, h1]

/-- **The pairing is symmetric up to a sign** on the classes with compact supports. So it defines a
non-degenerate pairing between the image of the cohomology with compact supports in the cohomology
in degree `k` and the same image in degree `l`: no class different from zero is orthogonal to all
others, since `poincareDuality` is injective. If the images have finite dimension, then each is the
dual space of the other, up to conjugation. -/
theorem poincareDuality_toDeRhamCohomologyOn (ho : IsOrientationOn I o O)
    (h : k + l = finrank ℝ E) (h' : l + k = finrank ℝ E) (a : DeRhamCohomologyCompact I F k 𝕜 O)
    (b : DeRhamCohomologyCompact I F l 𝕜 O) :
    poincareDuality ho h (a.toDeRhamCohomologyOn ho.isOpen) b = (-1) ^ (k * l) *
      starRingEnd 𝕜 (poincareDuality ho h' (b.toDeRhamCohomologyOn ho.isOpen) a) := by
  obtain ⟨α, rfl⟩ := DeRhamCohomologyCompact.mk_surjective a
  obtain ⟨β, rfl⟩ := DeRhamCohomologyCompact.mk_surjective b
  rw [DeRhamCohomologyCompact.toDeRhamCohomologyOn_mk,
    DeRhamCohomologyCompact.toDeRhamCohomologyOn_mk, poincareDuality_mk, poincareDuality_mk,
    ← integral_conj, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  rw [formInner_conj_symm, ← formInner_hodgeStar (𝕜 := 𝕜) (o x) k h' (α.1 x) (formStar o h β.1 x)]
  have h1 : hodgeStar (o x) h' (formStar o h β.1 x) = (-1 : ℝ) ^ (l * k) • β.1 x :=
    formStar_formStar h h' x
  rw [h1, mul_comm l k]
  rcases Nat.even_or_odd (k * l) with h2 | h2
  · rw [h2.neg_one_pow, h2.neg_one_pow, one_smul, one_mul]
    rfl
  · have h3 := formInner_smul_right (𝕜 := 𝕜) (-1) (formStar o h' α.1 x) (β.1 x)
    rw [neg_one_smul] at h3
    rw [h2.neg_one_pow, h2.neg_one_pow, neg_one_smul]
    exact h3

/-! ### The duality is natural -/

/-- **Restriction is dual to extension by zero**: for open sets `U ⊆ V`, a class `c` on `V` and a
class `b` with compact support in `U`. -/
theorem poincareDuality_restrict {U V : Set M} (hU : IsOrientationOn I o U)
    (hV : IsOrientationOn I o V) (hUV : U ⊆ V) (h : k + l = finrank ℝ E)
    (c : DeRhamCohomologyOn I F k 𝕜 hV.isOpen) (b : DeRhamCohomologyCompact I F l 𝕜 U) :
    poincareDuality hU h (restrict hUV c) b = poincareDuality hV h c (b.extend hUV) := by
  obtain ⟨ω, rfl⟩ := mk_surjective c
  obtain ⟨ψ, rfl⟩ := DeRhamCohomologyCompact.mk_surjective b
  rw [restrict_mk, DeRhamCohomologyCompact.extend_mk, poincareDuality_mk, poincareDuality_mk]

/-- **The opposite orientation changes the sign of the duality.** -/
theorem poincareDuality_neg (ho : IsOrientationOn I o O) (h : k + l = finrank ℝ E)
    (c : DeRhamCohomologyOn I F k 𝕜 ho.isOpen) (b : DeRhamCohomologyCompact I F l 𝕜 O) :
    poincareDuality ho.neg h c b = -poincareDuality ho h c b := by
  obtain ⟨ω, rfl⟩ := mk_surjective c
  obtain ⟨ψ, rfl⟩ := DeRhamCohomologyCompact.mk_surjective b
  rw [poincareDuality_mk, poincareDuality_mk, ← integral_neg]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  have h1 : formStar (fun x => -o x) h ψ.1 x = (-1 : 𝕜) • formStar o h ψ.1 x := by
    rw [neg_one_smul]
    exact hodgeStar_neg_orientation _ _ _
  dsimp only
  rw [h1, formInner_smul_right, neg_one_mul]

/-- **The duality does not depend on the metric.** The two sides are the dualities for two
continuous metrics `g` and `g'` on `M`. The cohomologies are defined without a metric. -/
theorem poincareDuality_eq_of_metrics {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [MeasurableSpace M] [BorelSpace M] [IsManifold I ∞ M] [BoundarylessManifold I M]
    [SecondCountableTopology M] [T2Space M] {O : Set M}
    {o : ∀ x : M, Orientation ℝ (TangentSpace I x) (Fin (finrank ℝ E))}
    (g g' : RiemannianMetric fun x : M => TangentSpace I x)
    (hg : letI : RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g⟩
      IsContinuousRiemannianBundle E fun x : M => TangentSpace I x)
    (hg' : letI : RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g'⟩
      IsContinuousRiemannianBundle E fun x : M => TangentSpace I x)
    (ho : IsOrientationOn I o O) (h : k + l = finrank ℝ E) :
    (letI : RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g⟩;
      poincareDuality (F := F) (𝕜 := 𝕜) ho h) =
    (letI : RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g'⟩;
      poincareDuality (F := F) (𝕜 := 𝕜) ho h) := by
  refine LinearEquiv.ext fun c => LinearMap.ext fun b => ?_
  obtain ⟨ω, rfl⟩ := mk_surjective c
  obtain ⟨ψ, rfl⟩ := DeRhamCohomologyCompact.mk_surjective b
  refine (letI : RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g⟩;
    poincareDuality_mk ho h ω ψ).trans ?_
  refine (integral_formInner_formStar_eq_of_metrics 𝕜 g g' hg hg' o h ω.1 ψ.1).trans ?_
  exact (letI : RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g'⟩;
    poincareDuality_mk ho h ω ψ).symm

omit [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
  [MeasurableSpace E] [BorelSpace E] [CompleteSpace F] [FiniteDimensional ℝ E]
  [FiniteDimensional 𝕜 F]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)] in
/-- The pullback of a test form under a diffeomorphism is a test form. -/
theorem _root_.IsTestForm.mpullbackForm {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {N : Type*}
    [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
    [BoundarylessManifold J N] {V : Set N}
    {ψ : ∀ x : N, TangentSpace J x [⋀^Fin l]→L[ℝ] F} (hψ : IsTestForm J V ψ) (f : M ≃ₘ^∞⟮I, J⟯ N) :
    IsTestForm I (f ⁻¹' V) (_root_.mpullbackForm I J f ψ) := by
  have h1 : formSupport (_root_.mpullbackForm I J f ψ) ⊆ f ⁻¹' formSupport ψ := by
    refine closure_minimal (fun x hx => subset_closure fun h => hx ?_)
      ((isClosed_formSupport ψ).preimage f.continuous)
    rw [_root_.mpullbackForm, h]
    rfl
  refine ⟨hψ.contMDiffFormOn.mpullbackForm_univ f.contMDiff, ?_,
    h1.trans (preimage_mono hψ.formSupport_subset)⟩
  exact (f.toHomeomorph.isCompact_preimage.2 hψ.hasCompactFormSupport).of_isClosed_subset
    (isClosed_formSupport _) h1

/-- **The duality is natural for diffeomorphisms** `f : M → N` that respect the orientation on the
open set `V ⊆ N`. The metrics of `M` and `N` are arbitrary. -/
theorem poincareDuality_map {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E H'}
    {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [MeasurableSpace N]
    [RiemannianBundle (fun x : N => TangentSpace J x)] [BorelSpace N] [IsManifold J ∞ N]
    [BoundarylessManifold J N] [SecondCountableTopology N]
    [IsContinuousRiemannianBundle E (fun x : N => TangentSpace J x)] [T2Space N] {V : Set N}
    {o' : ∀ x : N, Orientation ℝ (TangentSpace J x) (Fin (finrank ℝ E))}
    (f : M ≃ₘ^∞⟮I, J⟯ N) (ho : IsOrientationOn I o (f ⁻¹' V)) (ho' : IsOrientationOn J o' V)
    (hf : ∀ x, f x ∈ V → Orientation.map (Fin (finrank ℝ E))
      (f.mfderivToContinuousLinearEquiv (by simp) x).toLinearEquiv (o x) = o' (f x))
    (h : k + l = finrank ℝ E) (c : DeRhamCohomologyOn J F k 𝕜 ho'.isOpen)
    (ψ : compactClosedForms J F l 𝕜 V) :
    poincareDuality ho h (map f.contMDiff.contMDiffOn (mapsTo_preimage f V) c)
        (.mk ⟨mpullbackForm I J f ψ.1, ψ.2.1.mpullbackForm f,
          mextDeriv_mpullbackForm_eq_zero f.contMDiff ψ.2.1.contMDiffFormOn ψ.2.2⟩) =
      poincareDuality ho' h c (.mk ψ) := by
  obtain ⟨ω, rfl⟩ := mk_surjective c
  rw [map_mk, poincareDuality_mk, poincareDuality_mk]
  exact integral_formInner_formStar_mpullbackForm h ω.1 fun x hx =>
    hf x (ψ.2.1.formSupport_subset (subset_closure hx))

end DeRhamCohomologyOn

/-! ### The highest degree -/

omit [FiniteDimensional ℝ E] [T2Space M] [FiniteDimensional 𝕜 F]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [CompleteSpace F]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)] in
/-- On a connected set that is not compact, the cohomology with compact supports is zero in degree
0: a constant function with compact support is zero. -/
theorem DeRhamCohomologyCompact.subsingleton_zero (hO : IsOpen O) (hOc : IsPreconnected O)
    (hOK : ¬ IsCompact O) : Subsingleton (DeRhamCohomologyCompact I F 0 𝕜 O) := by
  refine subsingleton_of_forall_eq 0 fun c => ?_
  obtain ⟨ω, rfl⟩ := mk_surjective c
  obtain ⟨u, hu⟩ := DeRhamCohomologyOn.exists_eq_const (𝕜 := 𝕜) (hO := hO) hOc (ω := ω.1)
    ⟨ω.2.1.contMDiffFormOn.mono (subset_univ O), fun x _ => congrFun ω.2.2 x⟩
  have h1 : u = 0 := by
    by_contra h2
    refine hOK ((ω.2.1.formSupport_subset.antisymm fun x hx => ?_) ▸ ω.2.1.hasCompactFormSupport)
    by_contra h3
    exact h2 ((DFunLike.congr_fun (hu x hx) 0).symm.trans
      (DFunLike.congr_fun (eq_zero_of_notMem_formSupport h3) 0))
  refine mk_zero_eq_zero_iff.2 (Subtype.ext (funext fun x => ?_))
  by_cases hx : x ∈ O
  · rw [hu x hx, h1]
    rfl
  · exact eq_zero_of_notMem_formSupport fun h => hx (ω.2.1.formSupport_subset h)

/-- **The cohomology of the highest degree of a connected set that is not compact is zero.** -/
theorem DeRhamCohomologyOn.subsingleton_of_not_isCompact (ho : IsOrientationOn I o O)
    (hOc : IsPreconnected O) (hOK : ¬ IsCompact O) :
    Subsingleton (DeRhamCohomologyOn I F (finrank ℝ E) 𝕜 ho.isOpen) := by
  exact (subsingleton_iff_compact ho (add_zero _)).2
    (DeRhamCohomologyCompact.subsingleton_zero ho.isOpen hOc hOK)

/-- **For a nonempty connected set the cohomology with compact supports of the highest degree has
the dimension of `F`.** -/
theorem DeRhamCohomologyCompact.finrank_top (ho : IsOrientationOn I o O) (hOc : IsPreconnected O)
    (hne : O.Nonempty) :
    finrank 𝕜 (DeRhamCohomologyCompact I F (finrank ℝ E) 𝕜 O) = finrank 𝕜 F := by
  rw [← DeRhamCohomologyOn.finrank_eq_finrank_compact ho (zero_add _),
    DeRhamCohomologyOn.finrank_zero ho.isOpen hOc hne]

/-- **A smooth form of the highest degree with compact support in the connected set `O` is `dα` for
a smooth form `α` with compact support in `O` if and only if its integral is zero.** -/
theorem IsTestForm.exists_mextDeriv_eq_iff_integral_eq_zero (𝕜 : Type*) [RCLike 𝕜]
    [InnerProductSpace 𝕜 F] [IsScalarTower ℝ 𝕜 F] [FiniteDimensional 𝕜 F]
    (ho : IsOrientationOn I o O) (hOc : IsPreconnected O) (h : 0 + (l + 1) = finrank ℝ E)
    {ψ : ∀ x : M, TangentSpace I x [⋀^Fin (l + 1)]→L[ℝ] F} (hψ : IsTestForm I O ψ) :
    (∃ α : ∀ x : M, TangentSpace I x [⋀^Fin l]→L[ℝ] F, IsTestForm I O α ∧
      _root_.mextDeriv I α = ψ) ↔ ∫ x, formStar o h ψ x 0 ∂riemannianVolume I M = 0 := by
  let c : compactClosedForms I F (l + 1) 𝕜 O := ⟨ψ, hψ, funext fun x =>
    ContinuousAlternatingMap.eq_zero_of_finrank_lt (V := E) (by omega) _⟩
  have h1 := (DeRhamCohomologyCompact.toCoclosed ho h c).2
  rw [← DeRhamCohomologyCompact.mk_succ_eq_zero_iff (ω := c),
    ← DeRhamCohomologyCompact.toCoclosed_mem_compactCoexact_iff ho h c,
    mem_compactCoexact_zero_iff_of_isPreconnected isLocallyHaarOn_riemannianVolume ho.isOpen hOc
      (compactCoclosed_le 0 h1)]
  refine Eq.congr_left (integral_congr_ae ?_)
  exact (DeRhamCohomologyCompact.coeFn_toCoclosed ho h c).mono fun x hx => DFunLike.congr_fun hx 0

/-! ### Compact manifolds -/

namespace DeRhamCohomology

variable [CompactSpace M]

/-- **Poincaré duality for a compact oriented manifold** of dimension `k + l`: the cohomology in
degree `k` is the dual space of the cohomology in degree `l`. -/
noncomputable def poincareDuality (ho : IsOrientationOn I o univ) (h : k + l = finrank ℝ E) :
    DeRhamCohomology I M F k 𝕜 ≃ₛₗ[starRingEnd 𝕜] Module.Dual 𝕜 (DeRhamCohomology I M F l 𝕜) :=
  (DeRhamCohomologyOn.poincareDuality ho h).trans
    (DeRhamCohomologyCompact.equivOfCompactSpace I M F l 𝕜).symm.dualMap

theorem poincareDuality_of (ho : IsOrientationOn I o univ) (h : k + l = finrank ℝ E)
    {ω : ∀ x : M, TangentSpace I x [⋀^Fin k]→L[ℝ] F}
    {ψ : ∀ x : M, TangentSpace I x [⋀^Fin l]→L[ℝ] F} (hω : ContMDiffFormOn I ∞ ω univ)
    (h0 : mextDeriv I ω = 0) (hψ : ContMDiffFormOn I ∞ ψ univ) (h0' : mextDeriv I ψ = 0) :
    poincareDuality ho h (of 𝕜 hω h0) (of 𝕜 hψ h0') =
      ∫ x, formInner 𝕜 (ω x) (formStar o h ψ x) ∂riemannianVolume I M := by
  let c : compactClosedForms I F l 𝕜 (univ : Set M) :=
    ⟨ψ, ⟨hψ, isClosed_closure.isCompact, subset_univ _⟩, h0'⟩
  have h1 : (DeRhamCohomologyCompact.equivOfCompactSpace I M F l 𝕜).symm (of 𝕜 hψ h0') = .mk c :=
    (LinearEquiv.symm_apply_eq _).2 rfl
  refine Eq.trans ?_ (DeRhamCohomologyOn.poincareDuality_mk ho h
    (⟨ω, hω, fun x _ => congrFun h0 x⟩ : closedForms I F k 𝕜 ho.isOpen) c)
  exact congrArg (DeRhamCohomologyOn.poincareDuality ho h (of 𝕜 hω h0)) h1

end DeRhamCohomology

/-! ### Compact manifolds without a metric -/

section compact

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M] [T2Space M] [CompactSpace M]
  (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℝ F] {k l : ℕ}
  (𝕜 : Type*) [RCLike 𝕜] [InnerProductSpace 𝕜 F] [IsScalarTower ℝ 𝕜 F] [FiniteDimensional 𝕜 F]

/-- **The Betti numbers of a compact orientable manifold are symmetric**: the cohomologies in
complementary degrees have the same dimension. In this statement there is no metric. -/
theorem DeRhamCohomology.finrank_eq_finrank (o : ManifoldOrientation I M)
    (h : k + l = finrank ℝ E) :
    finrank 𝕜 (DeRhamCohomology I M F k 𝕜) = finrank 𝕜 (DeRhamCohomology I M F l 𝕜) := by
  obtain ⟨m, f, hf, -, hinj⟩ := exists_embedding_euclidean_of_compact (I := I) (M := M)
  let g : ContMDiffRiemannianMetric I 0 E (TangentSpace I : M → Type _) :=
    .ofImmersion f (hf.of_le (by simp)) hinj
  let : RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  have := g.isContinuousRiemannianBundle
  have := I.secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact H M
  have := FiniteDimensional.completeSpace 𝕜 F
  borelize E M
  exact (DeRhamCohomologyOn.finrank_eq_finrank_compact o.isOrientationOn h).trans
    (DeRhamCohomologyCompact.equivOfCompactSpace I M F l 𝕜).finrank_eq

/-- **The Euler characteristic of a compact orientable manifold of odd dimension is zero.** -/
theorem DeRhamCohomology.sum_neg_one_pow_finrank_eq_zero (o : ManifoldOrientation I M)
    (hd : Odd (finrank ℝ E)) : ∑ k ∈ Finset.range (finrank ℝ E + 1),
      (-1 : ℤ) ^ k * finrank 𝕜 (DeRhamCohomology I M F k 𝕜) = 0 := by
  refine self_eq_neg.1 ?_
  conv_lhs => rw [← Finset.sum_flip]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k + (finrank ℝ E - k) = finrank ℝ E := by
    have := Finset.mem_range.1 hk
    omega
  have h1 : (-1 : ℤ) ^ (finrank ℝ E - k) = -(-1) ^ k := by
    have h2 : (-1 : ℤ) ^ k * (-1) ^ (finrank ℝ E - k) = -1 := by
      rw [← pow_add, hk', hd.neg_one_pow]
    rcases neg_one_pow_eq_or ℤ k with h3 | h3 <;> rw [h3] at h2 ⊢ <;> linarith
  rw [← finrank_eq_finrank F 𝕜 o hk', h1, neg_mul]

end compact
