/-
Context (true and complete): pure mathematics (L² forms on Riemannian manifolds, Hodge theory, in Lean 4).
Nothing here concerns cryptography or security.

Forms which are equivariant under a finite group of isometries: the mean over the group does not increase
the `L²` norm over an invariant set. Claim 1.3 for equivariant forms.
-/
import LeanBridge.Telescoping

open Set Filter MeasureTheory Module Bundle
open scoped Manifold Topology ENNReal NNReal

local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace LeanBridge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {n : ℕ}
  {𝕜 : Type*} [RCLike 𝕜] [InnerProductSpace 𝕜 F] [IsScalarTower ℝ 𝕜 F]
  {Γ : Type*} [Group Γ]

section mean

variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [MeasurableSpace M] [BorelSpace M]
  [IsManifold I ∞ M] [BoundarylessManifold I M] [SecondCountableTopology M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
  [MulAction Γ M] [ContMDiffConstSMul I ∞ Γ M] {τ : Γ →* (F →L[𝕜] F)} {μ : Measure M}

/-- The action is isometric also for the restriction of the measure to an invariant set. -/
theorem isIsometricAction_restrict (h : IsIsometricAction I μ τ) {A : Set M} (hA : MeasurableSet A)
    (hΓ : ∀ (γ : Γ), MapsTo (fun x => γ • x) A A) : IsIsometricAction I (μ.restrict A) τ := by
  refine ⟨h.norm_mfderiv, fun γ => ?_, h.norm_apply⟩
  have h1 : (fun x : M => γ • x) ⁻¹' A = A := Subset.antisymm (fun x hx => by
    have h2 := hΓ γ⁻¹ hx
    simpa using h2) (hΓ γ)
  have h2 := (h.measurePreserving γ).restrict_preimage hA
  rw [h1] at h2
  exact h2.map_eq

/-- **The mean over the group does not increase the norm** over an invariant set. -/
theorem normOn_equivariantMean_le [Fintype Γ] (h : IsIsometricAction I (riemannianVolume I M) τ)
    {A : Set M} (hA : MeasurableSet A) (hΓ : ∀ (γ : Γ), MapsTo (fun x => γ • x) A A) {u : Form I M F n}
    (hu : AEStronglyMeasurableForm I u ((riemannianVolume I M).restrict A)) :
    normOn A (equivariantMean I τ u) ≤ normOn A u := by
  by_cases htop : normOn A u = ⊤
  · rw [htop]; exact le_top
  have h' := isIsometricAction_restrict h hA hΓ
  have hu' : MemLpForm I u 2 ((riemannianVolume I M).restrict A) :=
    ⟨hu, (memLp_iff_eLpNorm_of_ne_zero (by norm_num)).2 (lt_top_iff_ne_top.2 htop)⟩
  have h1 := h'.norm_mean_le (p := 2) (n := n) hu'.toLp
  have h2 : ∀ᵐ x ∂(riemannianVolume I M).restrict A,
      h'.mean 2 n hu'.toLp x = equivariantMean I τ u x := by
    have h3 : ∀ γ : Γ, ∀ᵐ x ∂(riemannianVolume I M).restrict A, hu'.toLp (γ • x) = u (γ • x) :=
      fun γ => (h'.measurePreserving γ).quasiMeasurePreserving.ae (LpForm.coeFn_toLp hu')
    filter_upwards [h'.coeFn_mean hu'.toLp, ae_all_iff.2 h3] with x hx hx'
    rw [hx, equivariantMean_congr hx']
  have h4 : normOn A (equivariantMean I τ u) =
      eLpNorm (fun x => formNorm (h'.mean 2 n hu'.toLp x)) 2 ((riemannianVolume I M).restrict A) :=
    eLpNorm_congr_ae (h2.mono fun x hx => congrArg formNorm hx.symm)
  rw [LpForm.norm_def, LpForm.norm_toLp] at h1
  rw [h4]
  exact (ENNReal.toReal_le_toReal (LpForm.memLpForm _).memLp_formNorm.eLpNorm_ne_top htop).1 h1

end mean

section telescoping

open LeanCore.Telescope

variable {M : Type*} [MetricSpace M] [ChartedSpace H M] [MeasurableSpace M] [BorelSpace M]
  [IsManifold I ∞ M] [BoundarylessManifold I M] [SecondCountableTopology M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)] [IsRiemannianManifold I M]
  [MulAction Γ M] [ContMDiffConstSMul I ∞ Γ M]

variable (I) in
include I in
/-- The interior of a set which is described by an invariant function is invariant. -/
theorem mapsTo_interior_of_invariant {r : M → ℝ} (hr : ∀ (γ : Γ) x, r (γ • x) = r x) (S : Set ℝ)
    (γ : Γ) : MapsTo (fun x : M => γ • x) (interior (r ⁻¹' S)) (interior (r ⁻¹' S)) := by
  intro x hx
  have hc : Continuous fun y : M => γ⁻¹ • y := (contMDiff_const_smul (I := I) (n := ∞) γ⁻¹).continuous
  refine mem_interior.2 ⟨(fun y : M => γ⁻¹ • y) ⁻¹' interior (r ⁻¹' S), fun y hy => ?_,
    isOpen_interior.preimage hc, ?_⟩
  · have h1 : r (γ⁻¹ • y) ∈ S := interior_subset (s := r ⁻¹' S) hy
    rwa [hr] at h1
  · rwa [mem_preimage, inv_smul_smul]

/-- **Claim 1.3 for equivariant forms, with the values on the shells.** As in `telescoping_equivariant`;
besides, `e'` is equal to `e_i` at the points with `1.25 t_i ≤ r ≤ 1.6 t_i` where `e_i` is equivariant. -/
theorem telescoping_equivariant_shell [CompleteSpace F] [Finite Γ]
    {τ : Γ →* (F →L[𝕜] F)} (hΓ : IsIsometricAction I (riemannianVolume I M) τ)
    {r : M → ℝ} (hrΓ : ∀ (γ : Γ) x, r (γ • x) = r x) {C : ℝ} (hC : 0 ≤ C)
    (hr : ∀ x y, |r x - r y| ≤ C * (1 + dist x y)) {t₀ : ℝ} (h0 : 0 < t₀) (ht : 200 * C ≤ t₀) {J : ℕ∞}
    {θ : Form I M F (n + 1)} (hθ : ∀ γ, ∀ᵐ x ∂riemannianVolume I M,
      x ∈ ⋃ (i : ℕ) (_ : (i : ℕ∞) ≤ J), Ai r t₀ i → twistedPullback I τ γ θ x = θ x)
    {e : ℕ → Form I M F n} {B : ℕ → ℝ≥0∞}
    (he : ∀ i : ℕ, (i : ℕ∞) ≤ J → MHasWeakExtDeriv I (Ai r t₀ i) (e i) θ)
    (hz : ∀ i : ℕ, (i : ℕ∞) < J → HasPrimitive (Oi r t₀ i) (B i) (e i - e (i + 1))) :
    ∃ e' : Form I M F n, MHasWeakExtDeriv I (⋃ (i : ℕ) (_ : (i : ℕ∞) ≤ J), Ai r t₀ i) e' θ ∧
      (∀ γ x, twistedPullback I τ γ e' x = e' x) ∧
      (∀ i : ℕ, (i : ℕ∞) ≤ J → ∀ x, (∀ γ, twistedPullback I τ γ (e i) x = e i x) →
        1.25 * t t₀ i ≤ r x → r x ≤ 1.6 * t t₀ i → e' x = e i x) ∧
      ∀ i : ℕ, (i : ℕ∞) ≤ J → normOn (Ai r t₀ i) e' ≤ ENNReal.ofReal (2 + 2 * C) *
        ∑ j ∈ Finset.Icc (i - 2) (i + 2), ((if (j : ℕ∞) ≤ J then normOn (Ai r t₀ j) (e j) else 0) +
          if (j : ℕ∞) < J then normOn (Oi r t₀ j) (e j - e (j + 1)) + ENNReal.ofReal (t t₀ j)⁻¹ * B j
          else 0) := by
  have := Fintype.ofFinite Γ
  obtain ⟨e', h1, h3, h2⟩ := telescoping_shell hC hr h0 ht he hz
  have hA : ∀ i (γ : Γ), MapsTo (fun x : M => γ • x) (Ai r t₀ i) (Ai r t₀ i) := fun i γ =>
    mapsTo_interior_of_invariant I hrΓ {y | 1 / 2 * t t₀ i < y ∧ y < 4 * t t₀ i} γ
  set U := ⋃ (i : ℕ) (_ : (i : ℕ∞) ≤ J), Ai r t₀ i
  have hU : ∀ γ : Γ, MapsTo (fun x : M => γ • x) U U := fun γ x hx => by
    obtain ⟨i, hi, hx'⟩ := mem_iUnion₂.1 hx
    exact mem_iUnion₂.2 ⟨i, hi, hA i γ hx'⟩
  refine ⟨equivariantMean I τ e', ?_, fun γ x =>
    isEquivariantFormOn_equivariantMean τ e' univ γ x (mem_univ x), fun i hi x hx h h' => ?_,
    fun i hi => ?_⟩
  · refine (h1.equivariantMean (τ := τ) hU).congr_ae
      (isLocallyHaarOn_riemannianVolume (I := I) (M := M)) (subset_univ U)
      (Eventually.of_forall fun _ _ => rfl) ?_
    filter_upwards [ae_all_iff.2 hθ] with x hx hxU using equivariantMean_eq fun γ => hx γ hxU
  · rw [equivariantMean_congr fun γ => h3 i hi (γ • x) (by rwa [hrΓ]) (by rwa [hrΓ]),
      equivariantMean_eq hx]
  · have hAU : Ai r t₀ i ⊆ U := subset_iUnion₂_of_subset i hi subset_rfl
    refine (normOn_equivariantMean_le hΓ isOpen_interior.measurableSet (hA i) ?_).trans (h2 i hi)
    exact (aestronglyMeasurableForm_of_mhasWeakExtDeriv h1).1.mono_measure
      (Measure.restrict_mono hAU le_rfl)

/-- **Claim 1.3 for equivariant forms**, that is for forms on the quotient with values in a flat unitary
bundle: if a finite group acts by isometries, `r` is invariant and `θ` is equivariant, then the primitive
`e'` can be chosen equivariant. For the forms `e_i` this is not needed. -/
theorem telescoping_equivariant [CompleteSpace F] [Finite Γ]
    {τ : Γ →* (F →L[𝕜] F)} (hΓ : IsIsometricAction I (riemannianVolume I M) τ)
    {r : M → ℝ} (hrΓ : ∀ (γ : Γ) x, r (γ • x) = r x) {C : ℝ} (hC : 0 ≤ C)
    (hr : ∀ x y, |r x - r y| ≤ C * (1 + dist x y)) {t₀ : ℝ} (h0 : 0 < t₀) (ht : 200 * C ≤ t₀) {J : ℕ∞}
    {θ : Form I M F (n + 1)} (hθ : ∀ γ, ∀ᵐ x ∂riemannianVolume I M,
      x ∈ ⋃ (i : ℕ) (_ : (i : ℕ∞) ≤ J), Ai r t₀ i → twistedPullback I τ γ θ x = θ x)
    {e : ℕ → Form I M F n} {B : ℕ → ℝ≥0∞}
    (he : ∀ i : ℕ, (i : ℕ∞) ≤ J → MHasWeakExtDeriv I (Ai r t₀ i) (e i) θ)
    (hz : ∀ i : ℕ, (i : ℕ∞) < J → HasPrimitive (Oi r t₀ i) (B i) (e i - e (i + 1))) :
    ∃ e' : Form I M F n, MHasWeakExtDeriv I (⋃ (i : ℕ) (_ : (i : ℕ∞) ≤ J), Ai r t₀ i) e' θ ∧
      (∀ γ x, twistedPullback I τ γ e' x = e' x) ∧
      ∀ i : ℕ, (i : ℕ∞) ≤ J → normOn (Ai r t₀ i) e' ≤ ENNReal.ofReal (2 + 2 * C) *
        ∑ j ∈ Finset.Icc (i - 2) (i + 2), ((if (j : ℕ∞) ≤ J then normOn (Ai r t₀ j) (e j) else 0) +
          if (j : ℕ∞) < J then normOn (Oi r t₀ j) (e j - e (j + 1)) + ENNReal.ofReal (t t₀ j)⁻¹ * B j
          else 0) :=
  let ⟨e', h1, h2, _, h3⟩ := telescoping_equivariant_shell hΓ hrΓ hC hr h0 ht hθ he hz
  ⟨e', h1, h2, h3⟩

end telescoping

end LeanBridge
