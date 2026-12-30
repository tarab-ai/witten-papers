/-
Context (true and complete): pure mathematics (L² forms on Riemannian manifolds, Hodge theory, in Lean 4).
Nothing here concerns cryptography or security.

Equivariant forms on a manifold with a finite group of isometries: the decomposition of closed forms,
Poincaré duality, invariant cut-off functions. These are the fields of the structure `Sen.Setting` of
`lean-core`.
-/
import LeanBridge.Invariant
import LeanCore.SenMain
import Geomlib.Manifold.Complete.LipschitzMap

open Set Filter MeasureTheory Module Bundle
open scoped Manifold Topology ENNReal NNReal

local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace LeanBridge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {n : ℕ}
  {𝕜 : Type*} [RCLike 𝕜] [InnerProductSpace 𝕜 F] [IsScalarTower ℝ 𝕜 F]
  {Γ : Type*} [Group Γ] [Fintype Γ]

section forms

variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [MeasurableSpace M] [BorelSpace M]
  [IsManifold I ∞ M] [BoundarylessManifold I M] [SecondCountableTopology M] [T2Space M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
  [MulAction Γ M] [ContMDiffConstSMul I ∞ Γ M] {τ : Γ →* (F →L[𝕜] F)}
  {L : MeasurableFrame I M} {u v θ : M → MixedFibre (finrank ℝ E) F} {U : Set M}

variable (I Γ M) in
include I in
omit [Fintype Γ] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] [IsManifold I ∞ M] [BoundarylessManifold I M] [SecondCountableTopology M] [T2Space M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)] in
theorem continuousConstSMul : ContinuousConstSMul Γ M :=
  ⟨fun γ => (contMDiff_const_smul (I := I) (n := ∞) γ).continuous⟩

/-! ### The mean of a function with compact support, and of a form of one degree -/

theorem mixedMean_single (ω : Form I M F n) :
    mixedMean τ L (single L ω) = single L (equivariantMean I τ ω) := by
  refine funext fun x => ext_part L fun m => ?_
  rw [part_mixedMean]
  by_cases hm : m = n
  · subst hm; rw [part_single, part_single]
  · rw [part_single_of_ne L _ hm, part_single_of_ne L _ hm, equivariantMean_zero]

theorem hasCompactSupport_mixedMean (h : HasCompactSupport u) :
    HasOrbSupport Γ (mixedMean τ L u) := by
  have := continuousConstSMul I Γ M
  refine hasCompactSupport_orb (Γ := Γ) (isCompact_iUnion_smul (Γ := Γ) h) fun x hx => ?_
  refine mixedMean_eq_zero fun γ => image_eq_zero_of_notMem_tsupport fun h1 => hx ?_
  exact mem_iUnion.2 ⟨γ⁻¹, γ • x, h1, inv_smul_smul γ x⟩

variable [CompleteSpace F] (hΓ : IsIsometricAction I (riemannianVolume I M) τ)

/-! ### Coclosed forms -/

variable (L) in
/-- Coclosed for the calculus of equivariant forms. -/
abbrev InvCoclosed (u : M → MixedFibre (finrank ℝ E) F) : Prop :=
  LeanCore.Coclosed (invCalculus 𝕜 L hΓ) u

theorem coclosed_inv (h : LeanCore.Coclosed (mixedCalculus 𝕜 L) u) : InvCoclosed L hΓ u := fun β θ h1 h2 h3 h4 => by
  have := continuousConstSMul I Γ M
  have := Manifold.locallyCompact_of_finiteDimensional (M := M) I
  exact h β θ (hasCompactSupport_of_orb (Γ := Γ) h1) h2 h3 h4.deriv

theorem coclosed_of_inv (hu : MemLp u 2 (riemannianVolume I M)) (hu' : EqvOn τ L univ u)
    (h : InvCoclosed L hΓ u) : LeanCore.Coclosed (mixedCalculus 𝕜 L) u := by
  intro β θ h1 h2 h3 h4
  have m1 : HasOrbSupport Γ (mixedMean τ L β) := hasCompactSupport_mixedMean h1
  have m2 : MemLp (mixedMean τ L β) 2 (riemannianVolume I M) := memLp_mixedMean hΓ h2
  have m3 : MemLp (mixedMean τ L θ) 2 (riemannianVolume I M) := memLp_mixedMean hΓ h3
  have m4 : InvWeakExtDeriv τ L univ (mixedMean τ L β) (mixedMean τ L θ) :=
    MixedWeakExtDeriv.mixedMean hΓ h4 fun _ => mapsTo_univ _ _
  have h5 : ∫ x, inner 𝕜 (u x) (mixedMean τ L θ x) ∂riemannianVolume I M = 0 := h _ _ m1 m2 m3 m4
  have h6 := integral_inner_mixedMean hΓ h3 hu hu'
  have h7 : ∀ w : M → MixedFibre (finrank ℝ E) F, ∫ x, inner 𝕜 (u x) (w x) ∂riemannianVolume I M =
      starRingEnd 𝕜 (∫ x, inner 𝕜 (w x) (u x) ∂riemannianVolume I M) := fun w => by
    rw [← integral_conj]
    simp only [inner_conj_symm]
  rw [h7, ← h6, ← h7]
  exact h5

variable (L) in
/-- Closed and coclosed for the calculus of equivariant forms. -/
def InvHarmonic (u : M → MixedFibre (finrank ℝ E) F) : Prop :=
  InvWeakExtDeriv τ L univ u 0 ∧ InvCoclosed L hΓ u

theorem InvHarmonic.congr_ae (h : InvHarmonic L hΓ u) (huv : ∀ᵐ x ∂riemannianVolume I M, u x = v x) :
    InvHarmonic L hΓ v := by
  refine ⟨(invCalculus 𝕜 L hΓ).congr h.1 (huv.mono fun _ hx _ => hx) (Eventually.of_forall fun _ _ => rfl),
    fun β θ h1 h2 h3 h4 => ?_⟩
  rw [← h.2 β θ h1 h2 h3 h4]
  exact integral_congr_ae (huv.mono fun x hx => congrArg (inner 𝕜 · (θ x)) hx.symm)

variable (L) in
/-- The space of the classes in `L²` of equivariant closed and coclosed forms of degree `q`. -/
noncomputable abbrev invHarmSpace (q : ℕ) :
    Submodule 𝕜 (Lp (MixedFibre (finrank ℝ E) F) 2 (orbMeasure Γ (riemannianVolume I M))) :=
  LeanCore.Sen.harmSpace (invCalculus 𝕜 L hΓ) (degreePart (finrank ℝ E) F 𝕜) q

variable (L) in
/-- The structure `Sen.Setting` for the calculus of equivariant forms. -/
abbrev InvSetting (r : M → ℝ) : Prop :=
  LeanCore.Sen.Setting (invCalculus 𝕜 L hΓ) (degreePart (finrank ℝ E) F 𝕜) r (InvHarmonic (M := M) L hΓ)

variable (L) in
/-- The structure `Sen.Thm52` for the calculus of equivariant forms. -/
abbrev InvThm52 (r : M → ℝ) (k : ℕ) (l : ℤ) (K : M → MixedFibre (finrank ℝ E) F) (C s₀ : ℝ) : Prop :=
  LeanCore.Sen.Thm52 (invCalculus 𝕜 L hΓ) (degreePart (finrank ℝ E) F 𝕜) r k l K C s₀

/-! ### The decomposition -/

theorem inv_decomposition {q : ℕ} {z : M → MixedFibre (finrank ℝ E) F}
    (h1 : LeanCore.HasDeg (riemannianVolume I M) (degreePart (finrank ℝ E) F 𝕜) q z)
    (h2 : MemLp z 2 (riemannianVolume I M)) (h3 : InvWeakExtDeriv τ L univ z 0) :
    ∃ h : M → MixedFibre (finrank ℝ E) F,
      LeanCore.HasDeg (riemannianVolume I M) (degreePart (finrank ℝ E) F 𝕜) q h ∧
      MemLp h 2 (riemannianVolume I M) ∧
      InvHarmonic L hΓ h ∧
      ∃ u du : ℕ → M → MixedFibre (finrank ℝ E) F,
        (∀ k, HasOrbSupport Γ (u k) ∧ MemLp (u k) 2 (riemannianVolume I M) ∧
          MemLp (du k) 2 (riemannianVolume I M) ∧ InvWeakExtDeriv τ L univ (u k) (du k)) ∧
        Tendsto (fun k => LeanCore.N2 (riemannianVolume I M) univ (z - h - du k)) atTop (𝓝 0) := by
  have hd := h3.deriv.deriv q
  rw [part_zero] at hd
  have hz := memLpForm_part L h2 q
  obtain ⟨h, a1, a2, u, du, a3, a4⟩ := exists_decomposition 𝕜 L hz hd
  obtain ⟨b1, b2⟩ := (closed_and_coclosed_single_iff 𝕜 L a2).1 a1
  have b3 := MixedWeakExtDeriv.mixedMean hΓ b1 fun _ => mapsTo_univ _ _
  rw [mixedMean_zero] at b3
  have b4 := memLp_mixedMean (L := L) hΓ (memLp_single L a2)
  refine ⟨mixedMean τ L (single L h), ?_, b4, ⟨b3, ?_⟩, fun k => mixedMean τ L (u k),
    fun k => mixedMean τ L (du k), fun k => ⟨hasCompactSupport_mixedMean (a3 k).1,
      memLp_mixedMean hΓ (a3 k).2.1, memLp_mixedMean hΓ (a3 k).2.2.1,
      MixedWeakExtDeriv.mixedMean hΓ (a3 k).2.2.2 fun _ => mapsTo_univ _ _⟩, ?_⟩
  · rw [mixedMean_single]; exact hasDeg_single 𝕜 L _
  · intro (β : M → MixedFibre (finrank ℝ E) F) (θ : M → MixedFibre (finrank ℝ E) F) c1 c2 c3
      (c4 : InvWeakExtDeriv τ L univ β θ)
    have c5 : EqvOn τ L univ θ := c4.eqv.deriv hΓ (fun _ => mapsTo_univ _ _) c4.deriv
    have c6 := integral_inner_mixedMean (L := L) hΓ (memLp_single L a2) c3 c5
    exact c6.trans (coclosed_inv hΓ b2 β θ c1 c2 c3 c4)
  · have e1 : ∀ᵐ x ∂riemannianVolume I M, z x = mixedMean τ L (single L (part L z q)) x := by
      filter_upwards [h3.eqv.mixedMean_eq, ae_all_iff.2 fun γ : Γ =>
        (hΓ.measurePreserving γ).quasiMeasurePreserving.ae ((hasDeg_iff 𝕜 L).1 h1)] with x d1 d2
      rw [← d1 (mem_univ x)]
      exact mixedMean_congr d2
    have e2 : ∀ k, LeanCore.N2 (riemannianVolume I M) univ
        (z - mixedMean τ L (single L h) - mixedMean τ L (du k)) ≤ (finrank ℝ E + 1 : ℕ) *
          LeanCore.N2 (riemannianVolume I M) univ (single L (part L z q) - single L h - du k) := fun k => by
      refine (LeanCore.N2_congr ?_).trans_le (N2_mixedMean_le (L := L) hΓ
        (((memLp_single L hz).sub (memLp_single L a2)).sub (a3 k).2.2.1))
      rw [Measure.restrict_univ]
      filter_upwards [e1] with x hx
      rw [mixedMean_sub, mixedMean_sub]
      simp only [Pi.sub_apply, hx]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun _ => zero_le) e2
    have e3 := ENNReal.Tendsto.const_mul (a := ((finrank ℝ E + 1 : ℕ) : ℝ≥0∞)) a4
      (.inr (ENNReal.natCast_ne_top _))
    rwa [mul_zero] at e3

/-! ### Exact forms -/

variable (L) in
/-- Exact for the calculus of equivariant forms. -/
abbrev InvExactOn (U : Set M) (u : M → MixedFibre (finrank ℝ E) F) : Prop :=
  LeanCore.ExactOn (invCalculus 𝕜 L hΓ) U u

variable (Γ) in
/-- `L²` over the compact sets of the topology of the invariant open sets. -/
abbrev LocL2OrbOn (U : Set M) (u : M → MixedFibre (finrank ℝ E) F) : Prop :=
  LeanCore.LocL2On (X := Orb Γ M) (riemannianVolume I M) U u

theorem LocL2OrbOn.locL2On (h : LocL2OrbOn (I := I) Γ U u) :
    LeanCore.LocL2On (riemannianVolume I M) U u := fun K hK hKU => h K (isCompact_orb hK) hKU

omit [CompleteSpace F] in
theorem locL2OrbOn_univ (h : LeanCore.LocL2On (riemannianVolume I M) univ u) :
    LocL2OrbOn (I := I) Γ univ u := fun K hK _ => by
  have := continuousConstSMul I Γ M
  have := Manifold.locallyCompact_of_finiteDimensional (M := M) I
  obtain ⟨T, hT, hKT⟩ := @exists_isCompact_of_orb Γ _ M _ _ _ _ _ K hK
  exact (LeanCore.N2_mono hKT u).trans_lt (h T hT (subset_univ T))

omit [CompleteSpace F] in
theorem locL2On_mixedMean (h : LeanCore.LocL2On (riemannianVolume I M) univ u) :
    LeanCore.LocL2On (riemannianVolume I M) univ (mixedMean τ L u) :=
  (locL2On_iff L).2 fun n => by
    rw [part_mixedMean]
    exact ((locL2On_iff L).1 h n).equivariantMean (isLocallyHaarOn_riemannianVolume (I := I) (M := M))
      (subset_univ _) isOpen_univ (fun _ => mapsTo_univ _ _) one_le_two

/-- An equivariant function which is exact is exact for the calculus of equivariant forms. -/
theorem invExactOn_of_exactOn (hu : EqvOn τ L univ u)
    (h : LeanCore.ExactOn (mixedCalculus 𝕜 L) univ u) : InvExactOn L hΓ univ u := by
  obtain ⟨ζ, h1, h2⟩ := h
  have h3 := MixedWeakExtDeriv.mixedMean hΓ h2 fun _ => mapsTo_univ _ _
  have h4 : LocL2OrbOn (I := I) Γ univ (mixedMean τ L ζ) := locL2OrbOn_univ (locL2On_mixedMean h1)
  exact ⟨_, h4, (invCalculus 𝕜 L hΓ).congr h3
    (Eventually.of_forall fun _ _ => rfl) hu.mixedMean_eq⟩

/-! ### Poincaré duality -/

theorem inv_duality [FiniteDimensional 𝕜 F] {q : ℕ} (h1 : LeanCore.HasDeg (riemannianVolume I M) (degreePart (finrank ℝ E) F 𝕜) q θ)
    (h2 : LeanCore.LocL2On (riemannianVolume I M) univ θ) (h3 : InvWeakExtDeriv τ L univ θ 0)
    (h4 : ¬ InvExactOn L hΓ univ θ) : ∃ κ : M → MixedFibre (finrank ℝ E) F,
      MemLp κ 2 (riemannianVolume I M) ∧ HasOrbSupport Γ κ ∧ InvCoclosed L hΓ κ ∧
        ∫ x, inner 𝕜 (κ x) (θ x) ∂riemannianVolume I M ≠ 0 := by
  have hμ := isLocallyHaarOn_riemannianVolume (I := I) (M := M)
  have := continuousConstSMul I Γ M
  have a1 := (locL2On_iff L).1 h2 q
  obtain ⟨φ, hφ, a2⟩ : ∃ φ ∈ LpForm.compactCoclosed I F (riemannianVolume I M) univ 𝕜 q,
      ∫ x, formInner 𝕜 (part L θ q x) (φ x) ∂riemannianVolume I M ≠ 0 := by
    by_contra hc
    push Not at hc
    exact h4 (invExactOn_of_exactOn hΓ h3.eqv (exactOn_of_hasDeg 𝕜 L h1 h2
      (isExactOn_of_mem_locExact 𝕜 ((LpForm.mem_locExact_iff hμ isOpen_univ a1).2 hc))))
  let ψ := hΓ.mean 2 q φ
  have hψ : ψ ∈ LpForm.compactCoclosed I F (riemannianVolume I M) univ 𝕜 q :=
    hΓ.mean_mem_of_forall fun γ => hΓ.lp_mem_compactCoclosed hμ (fun _ => mapsTo_univ _ _) γ hφ
  have a3 := hΓ.integral_formInner_mean (fun _ => mapsTo_univ _ _) a1 (fun γ => h3.eqv γ q)
    (LpForm.compactCoclosed_le _ hφ)
  obtain ⟨K, hK, -, hψK⟩ : ψ ∈ LpForm.compactlySupportedIn I F q 2 (riemannianVolume I M) univ 𝕜 :=
    LpForm.compactCoclosed_le _ hψ
  have hae : ∀ᵐ x ∂riemannianVolume I M, single L ψ x = K.indicator (single L ψ) x := by
    filter_upwards [hψK] with x hx
    by_cases hxK : x ∈ K
    · exact (indicator_of_mem hxK _).symm
    · refine Eq.trans ?_ (indicator_of_notMem hxK _).symm
      rw [single_congr L (η := 0) (hx hxK), single_zero]
      rfl
  have b1 := memLp_single L ψ.memLpForm
  refine ⟨K.indicator (single L ψ), (memLp_congr_ae hae).1 b1,
    hasCompactSupport_orb hK fun x hx => indicator_of_notMem hx _,
    coclosed_inv hΓ (coclosed_congr 𝕜 L (coclosed_of_forall_part 𝕜 L b1 fun m => ?_) hae), ?_⟩
  · by_cases hm : m + 1 = q
    · subst hm
      rw [part_single]
      exact (LpForm.mhasWeakCodiff_of_mem_graph hμ (LinearPMap.mem_ker_iff_mem_graph.1 hψ.2)).congr_ae
        (Eventually.of_forall fun _ _ => rfl) (LpForm.coeFn_zero.mono fun x hx _ => hx)
    · rw [part_single_of_ne L _ hm]
      exact .zero isOpen_univ
  · rw [integral_congr_ae (g := fun x => starRingEnd 𝕜 (formInner 𝕜 (part L θ q x) (ψ x)))
      (hae.mono fun x hx => ?_), integral_conj, a3]
    · exact fun h => a2 ((map_eq_zero _).1 h)
    · simp only [← hx, inner_single, formInner_conj_symm]

/-! ### Primitives -/

include hΓ in
/-- An equivariant form with a primitive on an invariant open set has an equivariant one, with the same
bound. -/
theorem HasPrimitive.exists_inv (hU : IsOpen U) (hU' : ∀ γ : Γ, MapsTo (fun x : M => γ • x) U U)
    {B : ℝ≥0∞} {ω : Form I M F n} (h : HasPrimitive U B ω)
    (hω : ∀ γ : Γ, ∀ᵐ x ∂riemannianVolume I M, x ∈ U → twistedPullback I τ γ ω x = ω x) :
    ∃ z, InvWeakExtDeriv τ L U z (single L ω) ∧ LeanCore.N2 (riemannianVolume I M) U z ≤ B := by
  rcases n with _ | n
  · refine ⟨0, ⟨(MixedWeakExtDeriv.zero hU).congr (Eventually.of_forall fun _ _ => rfl)
      (h.mono fun x hx hxU => ?_), hU', eqvOn_zero⟩, (LeanCore.N2_zero U).trans_le zero_le⟩
    rw [single_congr L (η := 0) (hx hxU), single_zero]
  · obtain ⟨e, h1, h2⟩ := h
    have h3 := aestronglyMeasurableForm_of_mhasWeakExtDeriv h1
    have h4 := (h1.equivariantMean (τ := τ) hU').congr_ae
      (isLocallyHaarOn_riemannianVolume (I := I) (M := M)) (subset_univ U)
      (Eventually.of_forall fun _ _ => rfl)
      ((ae_all_iff.2 hω).mono fun x hx hxU => equivariantMean_eq fun γ => hx γ hxU)
    refine ⟨single L (equivariantMean I τ e), ⟨.of_single L h4, hU', .single fun γ =>
      Eventually.of_forall fun x hx => isEquivariantFormOn_equivariantMean τ e U γ x hx⟩, ?_⟩
    refine (eLpNorm_single L (aestronglyMeasurableForm_of_mhasWeakExtDeriv h4).1 2).trans_le ?_
    exact (normOn_equivariantMean_le hΓ hU.measurableSet hU' h3.1).trans h2

end forms

/-! ### Invariant cut-off functions -/

section cutoff

variable {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)] [IsRiemannianManifold I M]
  [MulAction Γ M] [ContMDiffConstSMul I ∞ Γ M]

/-- The cut-off functions of Lemma 5.12, for an invariant function `r`, can be chosen invariant. -/
theorem exists_invariant_cutoff
    (hΓ : ∀ (γ : Γ) (x : M) (v : TangentSpace I x), ‖mfderiv I I (fun x : M => γ • x) x v‖ = ‖v‖)
    {r : M → ℝ} (hrΓ : ∀ (γ : Γ) x, r (γ • x) = r x) {C : ℝ} (hC : 0 ≤ C)
    (hr : ∀ x y, |r x - r y| ≤ C * (1 + dist x y)) {a b : ℝ} (hab : a + C < b) :
    ∃ χ ∈ invLip I M Γ, (∀ x, χ x ∈ Icc (0 : ℝ) 1) ∧ (∀ x, r x ≤ a → χ x = 0) ∧
      (∀ x, b ≤ r x → χ x = 1) ∧ ∀ x, ‖mvfderiv I χ x‖ ≤ C / (b - C - a) := by
  lift C to ℝ≥0 using hC
  obtain ⟨g, hg, hgr⟩ := exists_lipschitzWith_of_abs_sub_le hr
  have hd : ∀ (γ : Γ) (x y : M), dist (γ • x) (γ • y) ≤ dist x y := fun γ x y => by
    have h1 := (lipschitzWith_one_of_norm_mfderiv_eq (I := I) (J := I)
      ((contMDiff_const_smul (I := I) (n := ∞) γ).of_le (by simp)) (hΓ γ)).dist_le_mul x y
    rwa [NNReal.coe_one, one_mul] at h1
  have hc : (0 : ℝ) < Fintype.card Γ := Nat.cast_pos.2 Fintype.card_pos
  -- the mean of `g`
  let g' : M → ℝ := fun x => (Fintype.card Γ : ℝ)⁻¹ * ∑ γ : Γ, g (γ • x)
  have avg : ∀ c : ℝ, (Fintype.card Γ : ℝ)⁻¹ * ∑ _γ : Γ, c = c := fun c => by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, inv_mul_cancel_left₀ hc.ne']
  have h1 : LipschitzWith C g' := LipschitzWith.of_dist_le_mul fun x y => by
    rw [Real.dist_eq, ← avg (C * dist x y), ← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
      abs_of_pos (inv_pos.2 hc)]
    refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun γ _ => ?_)) (inv_pos.2 hc).le
    exact (hg.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left (hd γ x y) C.coe_nonneg)
  have h2 : ∀ x, r x - C ≤ g' x ∧ g' x ≤ r x := fun x => by
    constructor
    · rw [← avg (r x - C)]
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun γ _ => by
        rw [← hrΓ γ x]; exact (hgr _).1) (inv_pos.2 hc).le
    · rw [← avg (r x)]
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun γ _ => by
        rw [← hrΓ γ x]; exact (hgr _).2) (inv_pos.2 hc).le
  obtain ⟨χ, c1, c2, c3, c4, c5, c6⟩ := exists_cutoff_of_lipschitz (I := I) h1 h2 hab
  refine ⟨χ, ⟨c1, fun γ x => c6 _ _ ?_⟩, c2, c3, c4, c5⟩
  refine congrArg ((Fintype.card Γ : ℝ)⁻¹ * ·) (Fintype.sum_equiv (Equiv.mulRight γ) _ _ fun δ => ?_)
  rw [Equiv.coe_mulRight, mul_smul]

end cutoff

end LeanBridge
