/-
Context (true and complete): pure mathematics (L² forms on Riemannian manifolds, Hodge theory, in Lean 4).
Nothing here concerns cryptography or security.

The rules of the calculus for the forms which are equivariant under a finite group of isometries: the second
instance of `FormCalculus` of `lean-core`. The topology is that of the invariant open sets (`Orb`), `IsD U u θ`
asks in addition that `u` is equivariant almost everywhere on `U`; then `θ` is also equivariant. The mean over
the group is a projection to these forms.
-/
import LeanBridge.Degrees
import LeanBridge.Equivariant
import LeanBridge.Orbit

open Set Filter MeasureTheory Module Bundle
open scoped Manifold Topology ENNReal

local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace LeanBridge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [MeasurableSpace M] [BorelSpace M]
  [IsManifold I ∞ M] [BoundarylessManifold I M] [SecondCountableTopology M] [T2Space M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {n : ℕ}
  {𝕜 : Type*} [RCLike 𝕜] [InnerProductSpace 𝕜 F] [IsScalarTower ℝ 𝕜 F]
  {Γ : Type*} [Group Γ] [MulAction Γ M] [ContMDiffConstSMul I ∞ Γ M] {τ : Γ →* (F →L[𝕜] F)}
  (L : MeasurableFrame I M) {U V : Set M}

/-! ### Equivariance almost everywhere -/

variable (τ) in
/-- The function `u` is equivariant almost everywhere on `U`. -/
def EqvOn (U : Set M) (u : M → MixedFibre (finrank ℝ E) F) : Prop :=
  ∀ (γ : Γ) (n : ℕ), ∀ᵐ x ∂riemannianVolume I M, x ∈ U → twistedPullback I τ γ (part L u n) x = part L u n x

variable {L} {u v θ : M → MixedFibre (finrank ℝ E) F}

theorem EqvOn.mono (h : EqvOn τ L U u) (hV : V ⊆ U) : EqvOn τ L V u := fun γ n =>
  (h γ n).mono fun _ hx hxV => hx (hV hxV)

theorem EqvOn.congr (hΓ : IsIsometricAction I (riemannianVolume I M) τ) (h : EqvOn τ L U u)
    (hU : ∀ γ : Γ, MapsTo (fun x : M => γ • x) U U)
    (huv : ∀ᵐ x ∂riemannianVolume I M, x ∈ U → u x = v x) : EqvOn τ L U v := fun γ n => by
  filter_upwards [h γ n, huv, (hΓ.measurePreserving γ).quasiMeasurePreserving.ae huv] with x h1 h2 h3 hx
  rw [← part_congr L (h2 hx), ← h1 hx]
  exact twistedPullback_congr (part_congr L (h3 (hU γ hx))).symm

theorem eqvOn_zero : EqvOn τ L U (0 : M → MixedFibre (finrank ℝ E) F) := fun γ n =>
  Eventually.of_forall fun x _ => by
    rw [part_zero]; exact congrFun (map_zero (twistedPullbackₗ I n τ γ)) x

theorem EqvOn.add (h : EqvOn τ L U u) (h' : EqvOn τ L U v) : EqvOn τ L U (u + v) := fun γ n => by
  filter_upwards [h γ n, h' γ n] with x h1 h2 hx
  rw [part_add, twistedPullback_add, Pi.add_apply, Pi.add_apply, h1 hx, h2 hx]

/-- The product with an invariant function. -/
theorem EqvOn.smul (h : EqvOn τ L U u) {c : M → 𝕜} (hc : ∀ (γ : Γ) x, c (γ • x) = c x) :
    EqvOn τ L U fun x => c x • u x := fun γ n => by
  filter_upwards [h γ n] with x h1 hx
  rw [part_smul]
  have h2 : twistedPullback I τ γ (fun x => c x • part L u n x) x =
      twistedPullback I τ γ (c x • part L u n) x :=
    twistedPullback_congr (by simp only [hc, Pi.smul_apply])
  rw [h2, twistedPullback_smul, Pi.smul_apply, h1 hx]

/-- The weak derivative of an equivariant function is equivariant. -/
theorem EqvOn.deriv [CompleteSpace F] (hΓ : IsIsometricAction I (riemannianVolume I M) τ)
    (h : EqvOn τ L U u) (hU : ∀ γ : Γ, MapsTo (fun x : M => γ • x) U U) (hd : MixedWeakExtDeriv L U u θ) :
    EqvOn τ L U θ := by
  have hμ := isLocallyHaarOn_riemannianVolume (I := I) (M := M)
  rintro γ (_ | n)
  · filter_upwards [hd.zero_part, (hΓ.measurePreserving γ).quasiMeasurePreserving.ae hd.zero_part]
      with x h1 h2 hx
    rw [h1 hx, twistedPullback_congr (v := 0) (h2 (hU γ hx))]
    exact congrFun (map_zero (twistedPullbackₗ I 0 τ γ)) x
  · have h1 := ((hd.deriv n).twistedPullback (τ := τ) (hU γ)).congr_ae hμ (subset_univ U) (h γ n)
      (Eventually.of_forall fun _ _ => rfl)
    exact h1.unique_ae (hd.deriv n) hμ

theorem EqvOn.single {ω : Form I M F n}
    (h : ∀ γ : Γ, ∀ᵐ x ∂riemannianVolume I M, x ∈ U → twistedPullback I τ γ ω x = ω x) :
    EqvOn τ L U (single L ω) := fun γ m => by
  by_cases hm : m = n
  · subst hm; rw [part_single]; exact h γ
  · rw [part_single_of_ne L _ hm]
    exact Eventually.of_forall fun x _ => congrFun (map_zero (twistedPullbackₗ I m τ γ)) x

/-! ### The calculus -/

variable (τ L) in
/-- `θ = du` weakly on the invariant open set `U`, and `u` is equivariant. -/
structure InvWeakExtDeriv (U : Set M) (u θ : M → MixedFibre (finrank ℝ E) F) : Prop where
  deriv : MixedWeakExtDeriv L U u θ
  mapsTo : ∀ γ : Γ, MapsTo (fun x : M => γ • x) U U
  eqv : EqvOn τ L U u

variable (I M Γ) in
/-- The invariant functions which are locally Lipschitz. -/
def invLip : Set (M → ℝ) := {χ | MLocallyLipschitzOn I univ χ ∧ ∀ (γ : Γ) (x : M), χ (γ • x) = χ x}

variable (𝕜 L) in
/-- **The rules of the calculus for equivariant forms.** -/
noncomputable def invCalculus [CompleteSpace F] (hΓ : IsIsometricAction I (riemannianVolume I M) τ) :
    LeanCore.FormCalculus (X := Orb Γ M) 𝕜 (orbMeasure Γ (riemannianVolume I M)) (MixedFibre (finrank ℝ E) F) where
  IsD := InvWeakExtDeriv (M := M) τ L
  lip := invLip I M Γ
  wdg := mixedWedge (M := M) 𝕜 L
  slope := fun (χ : M → ℝ) (x : M) => ‖mvfderiv I χ x‖
  mono h hV hVU := ⟨h.deriv.mono hV.1 hVU, hV.2, h.eqv.mono hVU⟩
  congr h h1 h2 := ⟨h.deriv.congr h1 h2, h.mapsTo, h.eqv.congr hΓ h.mapsTo h1⟩
  glue hU h := ⟨.glue hU.1 fun x hx => by
      obtain ⟨V, hV, hxV, h1⟩ := h x hx
      exact ⟨V, hV.1, hxV, h1.deriv⟩, hU.2, fun γ n => ae_of_locally (X := M) fun x hx => by
      obtain ⟨V, hV, hxV, h1⟩ := h x hx
      exact ⟨V, hV.1, hxV, h1.eqv γ n⟩⟩
  zero hU := ⟨.zero hU.1, hU.2, eqvOn_zero⟩
  add h h' := ⟨h.deriv.add h'.deriv, h.mapsTo, h.eqv.add h'.eqv⟩
  smul c h := ⟨h.deriv.smul c, h.mapsTo, h.eqv.smul (c := fun _ => c) fun _ _ => rfl⟩
  dd h := ⟨h.deriv.dd, h.mapsTo, h.eqv.deriv hΓ h.mapsTo h.deriv⟩
  leibniz hχ h := ⟨h.deriv.leibniz hχ.1, h.mapsTo, h.eqv.smul fun γ x => congrArg _ (hχ.2 γ x)⟩
  wdg_le {χ} _ (x : M) v := norm_mixedWedge_le (M := M) 𝕜 L χ x v
  wdg_extr {χ} _ (x : M) h := mixedWedge_eq_zero (M := M) 𝕜 L (IsLocalExtr.mvfderiv_eq_zero (M := M)
    (h.imp (fun h => h.filter_mono (nhds_le_orb x)) fun h => h.filter_mono (nhds_le_orb x)))
  wdg_meas {χ} _ _ _ hf := aestronglyMeasurable_mixedWedge (M := M) 𝕜 L χ hf
  lip_cont {χ} h := ⟨fun O hO => ⟨hO.preimage (continuousOn_univ.1 h.1.continuousOn),
    fun γ (x : M) (hx : χ x ∈ O) => show χ (γ • x) ∈ O from (h.2 γ x).symm ▸ hx⟩⟩
  lip_compl h := ⟨(MLocallyLipschitzOn.const 1).sub h.1, fun γ x => congrArg (1 - ·) (h.2 γ x)⟩
  slope_compl {χ} _ (x : M) := (congrArg norm (mvfderiv_const_sub (M := M) 1 χ x)).trans (norm_neg _)

/-! ### The mean over the group -/

variable (L) in
/-- The function with given parts. -/
noncomputable def combine (ω : ∀ n, Form I M F n) : M → MixedFibre (finrank ℝ E) F := fun x =>
  WithLp.toLp 2 fun j => L.inFrame (ω j) x

theorem part_combine (ω : ∀ n, Form I M F n) (n : ℕ) : part L (combine L ω) n = ω n := by
  by_cases h : n < finrank ℝ E + 1
  · rw [part_of_lt L _ h]
    exact L.ofFrame_inFrame (ω n)
  · rw [part_of_not_lt L _ h, form_eq_zero (by omega) (ω n)]

variable [Fintype Γ]

theorem equivariantMean_sub (ω η : Form I M F n) :
    equivariantMean I τ (ω - η) = equivariantMean I τ ω - equivariantMean I τ η := by
  rw [← equivariantMeanₗ_apply, map_sub, equivariantMeanₗ_apply, equivariantMeanₗ_apply]

theorem equivariantMean_zero : equivariantMean I τ (0 : Form I M F n) = 0 := by
  rw [← equivariantMeanₗ_apply, map_zero]

variable (τ L) in
/-- **The mean over the group**, in each degree. -/
noncomputable def mixedMean (u : M → MixedFibre (finrank ℝ E) F) : M → MixedFibre (finrank ℝ E) F :=
  combine L fun n => equivariantMean I τ (part L u n)

theorem part_mixedMean (n : ℕ) : part L (mixedMean τ L u) n = equivariantMean I τ (part L u n) :=
  part_combine _ n

theorem eqvOn_mixedMean : EqvOn τ L U (mixedMean τ L u) := fun γ n => by
  rw [part_mixedMean]
  exact Eventually.of_forall fun x hx => isEquivariantFormOn_equivariantMean τ _ U γ x hx

theorem EqvOn.mixedMean_eq (h : EqvOn τ L U u) :
    ∀ᵐ x ∂riemannianVolume I M, x ∈ U → mixedMean τ L u x = u x := by
  filter_upwards [ae_all_iff.2 fun n => ae_all_iff.2 fun γ => h γ n] with x hx hxU
  refine ext_part L fun n => ?_
  rw [part_mixedMean]
  exact equivariantMean_eq fun γ => hx n γ hxU

theorem mixedMean_congr {x : M} (h : ∀ γ : Γ, u (γ • x) = v (γ • x)) :
    mixedMean τ L u x = mixedMean τ L v x := by
  refine ext_part L fun n => ?_
  rw [part_mixedMean, part_mixedMean]
  exact equivariantMean_congr fun γ => part_congr L (h γ)

theorem mixedMean_sub : mixedMean τ L (u - v) = mixedMean τ L u - mixedMean τ L v := by
  refine funext fun x => ext_part L fun n => ?_
  rw [part_sub, part_mixedMean, part_mixedMean, part_mixedMean, part_sub, equivariantMean_sub]

theorem mixedMean_zero : mixedMean τ L (0 : M → MixedFibre (finrank ℝ E) F) = 0 := by
  refine funext fun x => ext_part L fun n => ?_
  rw [part_mixedMean, part_zero, equivariantMean_zero]

theorem mixedMean_eq_zero {x : M} (h : ∀ γ : Γ, u (γ • x) = 0) : mixedMean τ L u x = 0 :=
  (mixedMean_congr (v := 0) h).trans (congrFun mixedMean_zero x)

/-- The mean of a pair `θ = du` on an invariant open set. -/
theorem MixedWeakExtDeriv.mixedMean [CompleteSpace F]
    (hΓ : IsIsometricAction I (riemannianVolume I M) τ) (h : MixedWeakExtDeriv L U u θ)
    (hU : ∀ γ : Γ, MapsTo (fun x : M => γ • x) U U) :
    InvWeakExtDeriv τ L U (mixedMean τ L u) (mixedMean τ L θ) := by
  refine ⟨⟨h.isOpen, fun n => ?_, ?_⟩, hU, eqvOn_mixedMean⟩
  · rw [part_mixedMean, part_mixedMean]
    exact (h.deriv n).equivariantMean hU
  · rw [part_mixedMean]
    filter_upwards [ae_all_iff.2 fun γ : Γ =>
      (hΓ.measurePreserving γ).quasiMeasurePreserving.ae h.zero_part] with x hx hxU
    rw [equivariantMean_congr (v := 0) fun γ => hx γ (hU γ hxU)]
    exact congrFun equivariantMean_zero x

theorem memLpForm_equivariantMean (hΓ : IsIsometricAction I (riemannianVolume I M) τ) {ω : Form I M F n}
    (h : MemLpForm I ω 2 (riemannianVolume I M)) :
    MemLpForm I (equivariantMean I τ ω) 2 (riemannianVolume I M) := by
  refine (LpForm.memLpForm (hΓ.mean 2 n h.toLp)).congr_ae ?_
  filter_upwards [hΓ.coeFn_mean h.toLp, ae_all_iff.2 fun γ : Γ =>
    (hΓ.measurePreserving γ).quasiMeasurePreserving.ae (LpForm.coeFn_toLp h)] with x h1 h2
  rw [h1, equivariantMean_congr h2]

theorem memLp_of_forall_part {μ : Measure M} (h : ∀ n, MemLpForm I (part L u n) 2 μ) : MemLp u 2 μ := by
  rw [← sum_single_part L u]
  exact memLp_finsetSum' _ fun k _ => memLp_single L (h k)

theorem memLp_mixedMean (hΓ : IsIsometricAction I (riemannianVolume I M) τ)
    (h : MemLp u 2 (riemannianVolume I M)) : MemLp (mixedMean τ L u) 2 (riemannianVolume I M) :=
  memLp_of_forall_part (L := L) fun n => by
    rw [part_mixedMean]; exact memLpForm_equivariantMean hΓ (memLpForm_part L h n)

theorem N2_mixedMean_le (hΓ : IsIsometricAction I (riemannianVolume I M) τ)
    (h : MemLp u 2 (riemannianVolume I M)) : LeanCore.N2 (riemannianVolume I M) univ (mixedMean τ L u) ≤
      (finrank ℝ E + 1 : ℕ) * LeanCore.N2 (riemannianVolume I M) univ u := by
  have h1 : ∀ k ∈ Finset.range (finrank ℝ E + 1),
      eLpNorm (single L (part L (mixedMean τ L u) k)) 2 ((riemannianVolume I M).restrict univ) ≤
        LeanCore.N2 (riemannianVolume I M) univ u := fun k _ => by
    have h2 := (memLpForm_part L (memLp_mixedMean (L := L) hΓ h) k).aestronglyMeasurable
    rw [eLpNorm_single L (by rwa [Measure.restrict_univ]), part_mixedMean]
    refine (normOn_equivariantMean_le hΓ MeasurableSet.univ (fun _ => mapsTo_univ _ _) ?_).trans
      (eLpNorm_part_le L ?_ 2 k)
    · rw [Measure.restrict_univ]; exact (memLpForm_part L h k).aestronglyMeasurable
    · rw [Measure.restrict_univ]; exact h.aestronglyMeasurable
  rw [← sum_single_part L (mixedMean τ L u)]
  refine (eLpNorm_sum_le (by norm_num)).trans ((Finset.sum_le_card_nsmul _ _ _ h1).trans_eq ?_)
  rw [Finset.card_range, nsmul_eq_mul]

/-- `∫ ⟨P u, v⟩ = ∫ ⟨u, v⟩` for the mean `P u`, if `v` is equivariant. -/
theorem integral_inner_mixedMean (hΓ : IsIsometricAction I (riemannianVolume I M) τ)
    (hu : MemLp u 2 (riemannianVolume I M)) (hv : MemLp v 2 (riemannianVolume I M))
    (h : EqvOn τ L univ v) : ∫ x, inner 𝕜 (mixedMean τ L u x) (v x) ∂riemannianVolume I M =
      ∫ x, inner 𝕜 (u x) (v x) ∂riemannianVolume I M := by
  simp only [inner_eq_sum 𝕜 L]
  have h1 := memLp_mixedMean (L := L) hΓ hu
  have int : ∀ {w : M → MixedFibre (finrank ℝ E) F}, MemLp w 2 (riemannianVolume I M) →
      ∀ k ∈ (Finset.univ : Finset (Fin (finrank ℝ E + 1))), Integrable (fun x => formInner 𝕜
        (part L w k x) (part L v k x)) (riemannianVolume I M) := fun hw k _ =>
    (memLpForm_part L hw k).integrable_formInner 𝕜 (memLpForm_part L hv k)
  rw [integral_finsetSum _ (int h1), integral_finsetSum _ (int hu)]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hu' := memLpForm_part L hu k
  have hv' := memLpForm_part L hv k
  have h2 : hv'.toLp ∈ hΓ.invariants 2 (k : ℕ) := hΓ.mem_invariants_iff_ae.2 fun γ => by
    filter_upwards [h γ k, LpForm.coeFn_toLp hv',
      (hΓ.measurePreserving γ).quasiMeasurePreserving.ae (LpForm.coeFn_toLp hv')] with x h3 h4 h5
    rw [h4, ← h3 (mem_univ x)]
    exact twistedPullback_congr h5
  have h3 := hΓ.inner_mean_left hu'.toLp hv'.toLp
  rw [hΓ.mean_eq_self h2, LpForm.inner_def, LpForm.inner_def] at h3
  refine Eq.trans (integral_congr_ae ?_) (h3.trans (integral_congr_ae ?_))
  · filter_upwards [hΓ.coeFn_mean hu'.toLp, LpForm.coeFn_toLp hv', ae_all_iff.2 fun γ : Γ =>
      (hΓ.measurePreserving γ).quasiMeasurePreserving.ae (LpForm.coeFn_toLp hu')] with x h4 h5 h6
    rw [h4, h5, part_mixedMean, equivariantMean_congr h6]
  · filter_upwards [LpForm.coeFn_toLp hu', LpForm.coeFn_toLp hv'] with x h4 h5
    rw [h4, h5]

end LeanBridge
