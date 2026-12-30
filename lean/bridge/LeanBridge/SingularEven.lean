/-
Context (true and complete): pure mathematics (L² forms on Riemannian manifolds, Hodge theory, in Lean 4).
Nothing here concerns cryptography or security.

Claim 5.3: Hausel's conjecture in even degree (Theorem 1.1 of the paper) from Propositions 3.3 (a), 5.6 and
9.3, the decomposition theorem and the constancy along the rays, for the differential forms of the regular
part of a singular space. The fields of `HauselEven.Setting` of `lean-core` are proved for the calculus of
`SingularCalculus.lean`.
-/
import LeanBridge.SingularCalculus

open Set Filter MeasureTheory Module Bundle TopologicalSpace
open scoped Manifold Topology ENNReal ManifoldOrientation

local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace LeanBridge

namespace Singular

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [MeasurableSpace M] [BorelSpace M]
  [IsManifold I ∞ M] [BoundarylessManifold I M] [SecondCountableTopology M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]

/-! ### Linear maps between forms of one degree and functions -/

section linear

variable (L : MeasurableFrame I M)

/-- The part of degree `n`, as a linear map. -/
noncomputable def partₗ (n : ℕ) : (M → MixedFibre (finrank ℝ E) ℂ) →ₗ[ℂ] Form I M ℂ n where
  toFun u := part L u n
  map_add' := part_add L
  map_smul' c u := part_smul L (fun _ => c) u

/-- The function of a form of degree `n`, as a linear map. -/
noncomputable def singleₗ (n : ℕ) : Form I M ℂ n →ₗ[ℂ] (M → MixedFibre (finrank ℝ E) ℂ) where
  toFun u := single L u
  map_add' := single_add L
  map_smul' c u := funext (single_const_smul L c u)

/-- The extension by zero, as a linear map. -/
noncomputable def extₗ {X V : Type*} (j : M → X) [AddCommGroup V] [Module ℂ V] :
    (M → V) →ₗ[ℂ] (X → V) where
  toFun u := ext j u
  map_add' u v := by
    classical
    funext p
    by_cases hp : ∃ x, j x = p
    · simp only [ext, Function.extend_def, hp, dite_true, Pi.add_apply]
    · simp only [ext, Function.extend_def, hp, dite_false, Pi.add_apply, Pi.zero_apply, add_zero]
  map_smul' c u := by
    classical
    funext p
    by_cases hp : ∃ x, j x = p
    · simp only [ext, Function.extend_def, hp, dite_true, Pi.smul_apply, RingHom.id_apply]
    · simp only [ext, Function.extend_def, hp, dite_false, Pi.smul_apply, Pi.zero_apply, smul_zero]

/-- The maps `k` of a contraction, on the forms of all degrees. -/
noncomputable def allDegrees (k : ∀ l, Form I M ℂ (l + 1) →ₗ[ℂ] Form I M ℂ l) :
    (M → MixedFibre (finrank ℝ E) ℂ) →ₗ[ℂ] (M → MixedFibre (finrank ℝ E) ℂ) :=
  ∑ m ∈ Finset.range (finrank ℝ E), singleₗ L m ∘ₗ k m ∘ₗ partₗ L (m + 1)

theorem allDegrees_apply (k : ∀ l, Form I M ℂ (l + 1) →ₗ[ℂ] Form I M ℂ l)
    (u : M → MixedFibre (finrank ℝ E) ℂ) (x : M) : allDegrees L k u x =
      ∑ m ∈ Finset.range (finrank ℝ E), single L (k m (part L u (m + 1))) x := by
  rw [allDegrees, LinearMap.sum_apply, Finset.sum_apply]
  rfl

/-- If `u` has degree `l`, its weak differential has degree `l + 1`. -/
theorem _root_.LeanBridge.MixedWeakExtDeriv.deg_succ {L : MeasurableFrame I M} {U : Set M}
    {u θ : M → MixedFibre (finrank ℝ E) ℂ} (h : MixedWeakExtDeriv L U u θ) {l : ℕ}
    (hu : ∀ᵐ x ∂riemannianVolume I M, x ∈ U → u x = single L (part L u l) x) :
    ∀ᵐ x ∂riemannianVolume I M, x ∈ U → θ x = single L (part L θ (l + 1)) x := by
  have hμ := isLocallyHaarOn_riemannianVolume (I := I) (M := M)
  have key : ∀ n, n ≠ l + 1 → ∀ᵐ x ∂riemannianVolume I M, x ∈ U → part L θ n x = 0 := by
    rintro (_ | m) hm
    · exact h.zero_part
    · have h1 : ∀ᵐ x ∂riemannianVolume I M, x ∈ U → part L u m x = (0 : Form I M ℂ m) x := by
        filter_upwards [hu] with x hx hxU
        rw [part_congr L (hx hxU), part_single_of_ne L _ (by omega)]
      exact ((h.deriv m).congr_ae hμ (subset_univ U) h1 (Eventually.of_forall fun _ _ => rfl)).unique_ae
        (.zero h.isOpen) hμ
  filter_upwards [ae_all_iff.2 fun n => (Filter.eventually_imp_distrib_left (p := n ≠ l + 1)).2 (key n)]
    with x hx hxU
  refine ext_part L fun n => ?_
  by_cases hn : n = l + 1
  · subst hn; rw [part_single]
  · rw [hx n hn hxU, part_single_of_ne L _ hn]; rfl

end linear

variable {X : Type*} [TopologicalSpace X]

section classes

/-- The class of a form, and zero if the form is not closed. -/
noncomputable def classOf (j : C(M, X)) (O : Opens X) (n : ℕ) (u : Form I M ℂ n) : Coh I j O n := by
  classical exact if h : u ∈ closed I j O n then Submodule.Quotient.mk ⟨u, h⟩ else 0

theorem classOf_eq {j : C(M, X)} {O : Opens X} {n : ℕ} {u : Form I M ℂ n} (h : u ∈ closed I j O n) :
    classOf j O n u = Submodule.Quotient.mk ⟨u, h⟩ := dite_eq_left h

theorem res_classOf {j : C(M, X)} {O O' : Opens X} (hO : O' ≤ O) {n : ℕ} {u : Form I M ℂ n}
    (h : u ∈ closed I j O n) : res j hO n (classOf j O n u) = classOf j O' n u := by
  rw [classOf_eq h, classOf_eq (closed_le j hO n h)]
  rfl

end classes

/-! ### The data of `lean-core` -/

variable {ϱ : X → ℝ} {IHs : ℕ → Type*} [∀ l, AddCommGroup (IHs l)] [∀ l, Module ℂ (IHs l)]
  {G : ℕ → ℕ → Type*} [∀ l i, NormedAddCommGroup (G l i)] [∀ l i, NormedSpace ℂ (G l i)] {j : C(M, X)}

/-- A left inverse of the restriction from `Y_s^+` to `Y_s^-`. -/
theorem Shells.exists_leftInverse (S : Shells (I := I) j ϱ IHs) :
    ∃ r : ∀ s l, Coh I j (S.Ym s) l →ₗ[ℂ] Coh I j (S.Yp s) l,
      ∀ s ≥ S.s₀, ∀ l c, r s l (res j (S.Ym_le s) l c) = c := by
  classical
  have h : ∀ s l, ∃ r : Coh I j (S.Ym s) l →ₗ[ℂ] Coh I j (S.Yp s) l,
      s ≥ S.s₀ → ∀ c, r (res j (S.Ym_le s) l c) = c := fun s l => by
    by_cases hs : s ≥ S.s₀
    · obtain ⟨r, hr⟩ := LinearMap.exists_leftInverse_of_injective (res j (S.Ym_le s) l)
        (LinearMap.ker_eq_bot.2 (S.res_injective s hs l))
      exact ⟨r, fun _ c => LinearMap.congr_fun hr c⟩
    · exact ⟨0, fun h => absurd h hs⟩
  choose r hr using h
  exact ⟨r, fun s hs l c => hr s l hs c⟩

/-- The data of `lean-core`: the classes are those of the complex `𝒜_loc`. By Proposition 5.6 the map
`IH_c → IH` is zero, so nothing is lost if `IH_c` is replaced by `0`. -/
noncomputable def evenData (S : Shells (I := I) j ϱ IHs) (L : MeasurableFrame I M) {N : ℕ}
    (q : ∀ l i, IHs l →ₗ[ℂ] G l i) (D : Splitting S N q)
    (r : ∀ s l, Coh I j (S.Ym s) l →ₗ[ℂ] Coh I j (S.Yp s) l) :
    LeanCore.HauselEven.Data ℂ X (MixedFibre (finrank ℝ E) ℂ) (Coh I j (⊤ : Opens X))
      (fun _ => PUnit.{1}) IHs G where
  Yp s := S.Yp s
  Ym s := S.Ym s
  incl _ := 0
  res l := S.lam S.s₀ l ∘ₗ res j le_top l
  cl l f := classOf j ⊤ l (part L (f ∘ j) l)
  clp l s f := S.lam s l (classOf j (S.Yp s) l (part L (f ∘ j) l))
  clm l s f := S.lam s l (r s l (classOf j (S.Ym s) l (part L (f ∘ j) l)))
  q := q
  pM := D.pM
  pS := D.pS

variable [MeasurableSpace X] [BorelSpace X] {L : MeasurableFrame I M}

/-! ### Forms of one degree in the calculus on `X` -/

theorem XWeakExtDeriv.part {U : Set X} {u θ : X → MixedFibre (finrank ℝ E) ℂ} (h : XWeakExtDeriv j L U u θ)
    (n : ℕ) : InALoc j U (part L (u ∘ j) n) (part L (θ ∘ j) (n + 1)) := by
  refine ⟨h.deriv.deriv n, fun p hp => ?_, fun p hp => ?_⟩
  · obtain ⟨W, hW, hpW, h1⟩ := h.left p hp
    exact ⟨W, hW.mem_nhds hpW, memLpForm_part L h1 n⟩
  · obtain ⟨W, hW, hpW, h1⟩ := h.right p hp
    exact ⟨W, hW.mem_nhds hpW, memLpForm_part L h1 (n + 1)⟩

theorem XWeakExtDeriv.mem_closed {O : Opens X} {u : X → MixedFibre (finrank ℝ E) ℂ}
    (h : XWeakExtDeriv j L O u 0) (n : ℕ) : LeanBridge.part L (u ∘ j) n ∈ closed I j O n := by
  have h1 := h.part n
  have h2 : LeanBridge.part L ((0 : X → MixedFibre (finrank ℝ E) ℂ) ∘ j) (n + 1) = 0 := part_zero L
  rwa [h2] at h1

theorem L2Near.near {U : Set X} {n : ℕ} {u : Form I M ℂ n} (h : L2Near j U u) : Near I j U (single L u) :=
  fun p hp => by
    obtain ⟨V, hV, h1⟩ := h p hp
    obtain ⟨W, hWV, hW, hpW⟩ := mem_nhds_iff.1 hV
    exact ⟨W, hW, hpW, memLp_single L (h1.mono_measure (Measure.restrict_mono (preimage_mono hWV) le_rfl))⟩

theorem XWeakExtDeriv.of_inALoc (hj : Topology.IsOpenEmbedding j) {U : Set X} (hU : IsOpen U) {n : ℕ}
    {u : Form I M ℂ n} {θ : Form I M ℂ (n + 1)} (h : InALoc j U u θ) :
    XWeakExtDeriv j L U (ext j (single L u)) (ext j (single L θ)) := by
  refine ⟨hU, ?_, ?_, ?_⟩
  · rw [ext_comp hj.injective, ext_comp hj.injective]
    exact .of_single L h.weak
  · rw [ext_comp hj.injective]; exact h.left.near
  · rw [ext_comp hj.injective]; exact h.right.near

/-- `u` has degree `l` on `U`. -/
theorem hasDeg_volX_iff (hj : Topology.IsOpenEmbedding j) {l : ℕ} {U : Set X} (hU : IsOpen U)
    {u : X → MixedFibre (finrank ℝ E) ℂ} :
    (∀ᵐ x ∂(volX I j).restrict U, u x ∈ degreePart (finrank ℝ E) ℂ ℂ l) ↔
      ∀ᵐ x ∂riemannianVolume I M, x ∈ j ⁻¹' U → (u ∘ j) x = single L (part L (u ∘ j) l) x := by
  rw [ae_volX_restrict_iff hj, ← ae_restrict_iff' (hU.preimage j.continuous).measurableSet]
  exact hasDeg_iff ℂ L (u := u ∘ j)

/-! ### The contraction in the calculus on `X` -/

section contraction

variable {S : Shells (I := I) j ϱ IHs} {N : ℕ} {q : ∀ l i, IHs l →ₗ[ℂ] G l i} {Λ s : ℝ}
  {p : ∀ l, Form I M ℂ l →ₗ[ℂ] IHs l} {y : ∀ l, IHs l →ₗ[ℂ] Form I M ℂ l}
  {k : ∀ l, Form I M ℂ (l + 1) →ₗ[ℂ] Form I M ℂ l}

omit [MeasurableSpace X] [BorelSpace X] in
/-- `k u` depends only on the values of `u` almost everywhere on `Y_s^+`. -/
theorem Contraction.k_zero (K : Contraction S N q Λ s p y k) {l : ℕ} {u : Form I M ℂ (l + 1)}
    (hu : ∀ᵐ x ∂riemannianVolume I M, x ∈ j ⁻¹' S.Yp s → u x = 0) :
    ∀ᵐ x ∂riemannianVolume I M, x ∈ j ⁻¹' S.Ym s → k l u x = 0 := by
  have hμ := isLocallyHaarOn_riemannianVolume (I := I) (M := M)
  have hYp : IsOpen (j ⁻¹' S.Yp s) := (S.Yp s).2.preimage j.continuous
  have hYm : IsOpen (j ⁻¹' S.Ym s) := (S.Ym s).2.preimage j.continuous
  have h1 := (ae_restrict_iff' hYp.measurableSet).2 hu
  have h2 : InL2 (j ⁻¹' S.Yp s) u := MemLpForm.congr_ae .zero (h1.mono fun x hx => hx.symm)
  have h3 := K.k_le l u 0 h2 .zero ((MHasWeakExtDeriv.zero hYp).congr_ae hμ (subset_univ _)
    (hu.mono fun x hx hxU => (hx hxU).symm) (Eventually.of_forall fun _ _ => rfl))
  have h4 : normOn (j ⁻¹' S.Yp s) u = 0 := by
    rw [← normOn_zero (I := I) (n := l + 1) (j ⁻¹' S.Yp s)]
    exact eLpNorm_congr_ae (h1.mono fun x hx => congrArg formNorm hx)
  rw [h4, normOn_zero, mul_zero, add_zero, mul_zero] at h3
  have h5 : LeanCore.N2 (riemannianVolume I M) (j ⁻¹' S.Ym s) (fun x => formNorm (k l u x)) = 0 :=
    le_antisymm h3 zero_le
  have h6 := (eLpNorm_eq_zero_iff two_ne_zero).1 h5
  exact (ae_restrict_iff' hYm.measurableSet).1 (h6.mono fun x hx => formNorm_eq_zero_iff.1 hx)

omit [MeasurableSpace X] [BorelSpace X] in
theorem Contraction.allDegrees_succ (K : Contraction S N q Λ s p y k) {l : ℕ}
    {u : M → MixedFibre (finrank ℝ E) ℂ} (hu : ∀ᵐ x ∂riemannianVolume I M, x ∈ j ⁻¹' S.Yp s →
      u x = single L (LeanBridge.part L u (l + 1)) x) : ∀ᵐ x ∂riemannianVolume I M, x ∈ j ⁻¹' S.Ym s →
        allDegrees L k u x = single L (k l (LeanBridge.part L u (l + 1))) x := by
  have h1 : ∀ m, ∀ᵐ x ∂riemannianVolume I M, m ≠ l → x ∈ j ⁻¹' S.Ym s →
      k m (LeanBridge.part L u (m + 1)) x = 0 := fun m => by
    refine (Filter.eventually_imp_distrib_left).2 fun hm => K.k_zero ?_
    filter_upwards [hu] with x hx hxU
    rw [part_congr L (hx hxU), part_single_of_ne L _ (by omega)]; rfl
  filter_upwards [ae_all_iff.2 h1] with x hx hxU
  rw [allDegrees_apply]
  by_cases hl : l ∈ Finset.range (finrank ℝ E)
  · refine Finset.sum_eq_single_of_mem l hl fun m _ hm => ?_
    rw [single_congr L (η := 0) (hx m hm hxU), single_zero]; rfl
  · rw [form_eq_zero (by simpa using hl) (LeanBridge.part L u (l + 1)), map_zero, single_zero]
    refine Finset.sum_eq_zero fun m hm => ?_
    rw [single_congr L (η := 0) (hx m (fun h => hl (h ▸ hm)) hxU), single_zero]; rfl

omit [MeasurableSpace X] [BorelSpace X] in
theorem Contraction.allDegrees_zero (K : Contraction S N q Λ s p y k)
    {u : M → MixedFibre (finrank ℝ E) ℂ} (hu : ∀ᵐ x ∂riemannianVolume I M, x ∈ j ⁻¹' S.Yp s →
      u x = single L (LeanBridge.part L u 0) x) : ∀ᵐ x ∂riemannianVolume I M, x ∈ j ⁻¹' S.Ym s →
        allDegrees L k u x = 0 := by
  have h1 : ∀ m, ∀ᵐ x ∂riemannianVolume I M, x ∈ j ⁻¹' S.Ym s →
      k m (LeanBridge.part L u (m + 1)) x = 0 := fun m => by
    refine K.k_zero ?_
    filter_upwards [hu] with x hx hxU
    rw [part_congr L (hx hxU), part_single_of_ne L _ (by omega)]; rfl
  filter_upwards [ae_all_iff.2 h1] with x hx hxU
  rw [allDegrees_apply]
  refine Finset.sum_eq_zero fun m _ => ?_
  rw [single_congr L (η := 0) (hx m hxU), single_zero]; rfl

omit [MeasurableSpace X] [BorelSpace X] in
theorem Contraction.k_inL2 (K : Contraction S N q Λ s p y k) {l : ℕ} {u : Form I M ℂ (l + 1)}
    {θ : Form I M ℂ (l + 2)} (hu : InL2 (j ⁻¹' S.Yp s) u) (hθ : InL2 (j ⁻¹' S.Yp s) θ)
    (h : MHasWeakExtDeriv I (j ⁻¹' S.Yp s) u θ) : InL2 (j ⁻¹' S.Ym s) (k l u) := by
  refine inL2_of_normOn_lt_top (K.homotopy l u θ hu hθ h) ((K.k_le l u θ hu hθ h).trans_lt ?_)
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.add_lt_top.2
    ⟨LeanCore.memLp_iff_N2.1 hu.memLp_formNorm, ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (LeanCore.memLp_iff_N2.1 hθ.memLp_formNorm)⟩)

/-- **All fields of the contraction of `lean-core`.** -/
theorem Contraction.toLeanCore (hj : Topology.IsOpenEmbedding j) (K : Contraction S N q Λ s p y k)
    (hs0 : 0 ≤ s) {Λ' : ℝ} (hΛ : Λ ≤ Λ') (D : Splitting S N q)
    {r : ∀ s l, Coh I j (S.Ym s) l →ₗ[ℂ] Coh I j (S.Yp s) l}
    (hr : ∀ l c, r s l (res j (S.Ym_le s) l c) = c) :
    LeanCore.HauselEven.Contraction (calculusX hj L) (degreePart (finrank ℝ E) ℂ ℂ)
      (evenData S L q D r) N Λ' s (fun l => p l ∘ₗ partₗ L l ∘ₗ LinearMap.funLeft ℂ _ j)
      (fun l => extₗ j ∘ₗ singleₗ L l ∘ₗ y l)
      (extₗ j ∘ₗ allDegrees L k ∘ₗ LinearMap.funLeft ℂ _ j) := by
  have hYm : IsOpen (j ⁻¹' S.Ym s) := (S.Ym s).2.preimage j.continuous
  have hsub : (j ⁻¹' S.Ym s : Set M) ⊆ j ⁻¹' S.Yp s := preimage_mono (S.Ym_le s)
  -- the values of the maps at the points of `M`
  have ey : ∀ l x m, (extₗ j ∘ₗ singleₗ L l ∘ₗ y l) x (j m) = single L (y l x) m := fun l x m =>
    ext_apply hj.injective (single L (y l x)) m
  have ek : ∀ u m, (extₗ j ∘ₗ allDegrees L k ∘ₗ LinearMap.funLeft ℂ _ j) u (j m) =
      allDegrees L k (u ∘ j) m := fun u m => ext_apply hj.injective (allDegrees L k (u ∘ j)) m
  have hk0 : ∀ l u θ, LeanCore.HauselEven.InA (calculusX hj L) (degreePart (finrank ℝ E) ℂ ℂ) l
      (S.Yp s) u θ → (∀ᵐ x ∂riemannianVolume I M, x ∈ j ⁻¹' S.Yp s →
        (u ∘ j) x = single L (LeanBridge.part L (u ∘ j) l) x) ∧
      (∀ᵐ x ∂riemannianVolume I M, x ∈ j ⁻¹' S.Yp s →
        (θ ∘ j) x = single L (LeanBridge.part L (θ ∘ j) (l + 1)) x) ∧
      InL2 (j ⁻¹' S.Yp s) (LeanBridge.part L (u ∘ j) l) ∧
      InL2 (j ⁻¹' S.Yp s) (LeanBridge.part L (θ ∘ j) (l + 1)) ∧
      MHasWeakExtDeriv I (j ⁻¹' S.Yp s) (LeanBridge.part L (u ∘ j) l) (LeanBridge.part L (θ ∘ j) (l + 1)) ∧
      normOn (j ⁻¹' S.Yp s) (LeanBridge.part L (u ∘ j) l) ≤ LeanCore.N2 (volX I j) (S.Yp s) u ∧
      normOn (j ⁻¹' S.Yp s) (LeanBridge.part L (θ ∘ j) (l + 1)) ≤ LeanCore.N2 (volX I j) (S.Yp s) θ := by
    rintro l u θ ⟨a1, a2, a3, a4⟩
    have b1 := (hasDeg_volX_iff (L := L) hj (S.Yp s).2).1 a1
    have b2 := (memLp_volX_restrict_iff hj).1 a2
    have b3 := (memLp_volX_restrict_iff hj).1 a3
    have b4 : XWeakExtDeriv j L (S.Yp s) u θ := a4
    refine ⟨b1, b4.deriv.deg_succ b1, memLpForm_part L b2 l, memLpForm_part L b3 _, (b4.part l).weak, ?_, ?_⟩
    · rw [N2_volX hj]; exact eLpNorm_part_le L b2.aestronglyMeasurable 2 l
    · rw [N2_volX hj]; exact eLpNorm_part_le L b3.aestronglyMeasurable 2 (l + 1)
  refine ⟨fun l x => ?_, fun l x => ?_, fun l u θ h => ?_, fun l u θ h => ?_, fun l x => ?_,
    fun l u θ h => ?_⟩
  · -- `y x` is closed
    obtain ⟨y1, y2⟩ := K.y_mem l x
    have h1 := XWeakExtDeriv.of_inALoc (L := L) hj (S.Ym s).2 (InALoc.of_inL2 y2 y1 .zero)
    refine ⟨(hasDeg_volX_iff (L := L) hj (S.Ym s).2).2 (Eventually.of_forall fun m _ => ?_),
      (memLp_volX_restrict_iff hj).2 ?_, MemLp.zero, ?_⟩
    · have h2 : ((extₗ j ∘ₗ singleₗ L l ∘ₗ y l) x) ∘ j = single L (y l x) := funext (ey l x)
      rw [h2, part_single]
    · have h2 : ((extₗ j ∘ₗ singleₗ L l ∘ₗ y l) x) ∘ j = single L (y l x) := funext (ey l x)
      rw [h2]
      exact memLp_single L y1
    · refine (calculusX hj L).congr h1 (Eventually.of_forall fun _ _ => rfl)
        ((ae_volX_iff hj).2 (Eventually.of_forall fun m _ => ?_))
      rw [ext_apply hj.injective, single_zero]; rfl
  · -- the class of `y x`
    obtain ⟨y1, y2⟩ := K.y_mem l x
    have hy : y l x ∈ closed I j (S.Ym s) l := InALoc.of_inL2 y2 y1 .zero
    obtain ⟨c, c1, c2⟩ := K.y_class l x hy
    have h2 : ((extₗ j ∘ₗ singleₗ L l ∘ₗ y l) x) ∘ j = single L (y l x) := funext (ey l x)
    change S.lam s l (r s l (classOf j (S.Ym s) l
      (LeanBridge.part L (((extₗ j ∘ₗ singleₗ L l ∘ₗ y l) x) ∘ j) l))) = x
    rw [h2, part_single, classOf_eq hy, ← c2, hr, c1]
  · -- the homotopy
    obtain ⟨b1, b2, b3, b4, b5, -, -⟩ := hk0 l u θ h
    have hθk := K.allDegrees_succ (L := L) b2
    have b6 := K.k_inL2 b4 .zero b5.weak_dd
    obtain ⟨y1, y2⟩ := K.y_mem l (p l (LeanBridge.part L (u ∘ j) l))
    rcases l with _ | l
    · refine (calculusX hj L).congr ((calculusX hj L).zero (S.Ym s).2)
        ((ae_volX_iff hj).2 ?_) ((ae_volX_iff hj).2 ?_)
      · filter_upwards [K.allDegrees_zero (L := L) b1] with x hx hxU
        exact ((ek u x).trans (hx hxU)).symm
      · filter_upwards [K.homotopy_zero _ _ b3 b4 b5, b1, hθk] with x h1 h2 h3 hxU
        have h4 : single L (LeanBridge.part L (u ∘ j) 0 - y 0 (p 0 (LeanBridge.part L (u ∘ j) 0)) -
            k 0 (LeanBridge.part L (θ ∘ j) (0 + 1))) x = 0 := by
          rw [single_congr L (η := 0) (h1 hxU), single_zero]; rfl
        rw [single_sub, single_sub, Pi.sub_apply, Pi.sub_apply, ← h2 (hsub hxU), ← h3 hxU] at h4
        rw [Pi.sub_apply, Pi.sub_apply, ey, ek]
        exact h4.symm
    · have h1 := K.homotopy l _ _ b3 b4 b5
      have h2 := XWeakExtDeriv.of_inALoc (L := L) hj (S.Ym s).2 (InALoc.of_inL2 h1 (K.k_inL2 b3 b4 b5)
        (((b3.mono_measure (Measure.restrict_mono hsub le_rfl)).sub y1).sub b6))
      refine (calculusX hj L).congr h2 ((ae_volX_iff hj).2 ?_) ((ae_volX_iff hj).2 ?_)
      · filter_upwards [K.allDegrees_succ (L := L) b1] with x hx hxU
        rw [ext_apply hj.injective, ek, hx hxU]
      · filter_upwards [b1, hθk] with x h2 h3 hxU
        rw [ext_apply hj.injective, single_sub, single_sub, Pi.sub_apply, Pi.sub_apply, Pi.sub_apply,
          Pi.sub_apply, ey, ek, h3 hxU, ← h2 (hsub hxU)]
        rfl
  · -- the bound of `p`
    obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := hk0 l u θ h
    exact (K.p_le l _ _ b3 b4 b5).trans (mul_le_mul' (ENNReal.ofReal_le_ofReal hΛ)
      (add_le_add b6 (mul_le_mul' le_rfl b7)))
  · -- the bound of `y`
    have h2 : ((extₗ j ∘ₗ singleₗ L l ∘ₗ y l) x) ∘ j = single L (y l x) := funext (ey l x)
    change LeanCore.N2 (volX I j) (S.Ym s) _ ≤ ENNReal.ofReal Λ' * ENNReal.ofReal (shellNorm q N l s x)
    rw [N2_volX hj, h2, LeanCore.N2, eLpNorm_single L (K.y_mem l x).1.aestronglyMeasurable]
    exact (K.y_le l x).trans (mul_le_mul' (ENNReal.ofReal_le_ofReal hΛ) le_rfl)
  · -- the bound of `k`
    obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := hk0 l u θ h
    have h2 : ((extₗ j ∘ₗ allDegrees L k ∘ₗ LinearMap.funLeft ℂ _ j) u) ∘ j = allDegrees L k (u ∘ j) :=
      funext (ek u)
    change LeanCore.N2 (volX I j) (S.Ym s) _ ≤ ENNReal.ofReal (Λ' * s) *
      (LeanCore.N2 (volX I j) (S.Yp s) u + ENNReal.ofReal s * LeanCore.N2 (volX I j) (S.Yp s) θ)
    rw [N2_volX hj (S.Ym s), h2]
    rcases l with _ | l
    · rw [LeanCore.N2_congr (g := 0) ((ae_restrict_iff' hYm.measurableSet).2
        (K.allDegrees_zero (L := L) b1)), LeanCore.N2_zero]
      exact zero_le
    · rw [LeanCore.N2_congr ((ae_restrict_iff' hYm.measurableSet).2 (K.allDegrees_succ (L := L) b1)),
        LeanCore.N2, eLpNorm_single L (K.k_inL2 b3 b4 b5).aestronglyMeasurable]
      exact (K.k_le l _ _ b3 b4 b5).trans (mul_le_mul' (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right hΛ hs0)) (add_le_add b6 (mul_le_mul' le_rfl b7)))

end contraction

/-! ### Exactness -/

theorem XWeakExtDeriv.mem_exact {O : Opens X} {ζ u : X → MixedFibre (finrank ℝ E) ℂ}
    (h : XWeakExtDeriv j L O ζ u) : ∀ n, LeanBridge.part L (u ∘ j) n ∈ exact I j O n
  | 0 => h.deriv.zero_part
  | n + 1 => ⟨_, h.part n⟩

theorem exactOn_of_mem_exact (hj : Topology.IsOpenEmbedding j) {u : X → MixedFibre (finrank ℝ E) ℂ} {l : ℕ}
    (hu : LeanCore.HasDeg (volX I j) (degreePart (finrank ℝ E) ℂ ℂ) l u)
    (h : LeanBridge.part L (u ∘ j) l ∈ exact I j (⊤ : Opens X) l) :
    LeanCore.ExactOn (calculusX hj L) univ u := by
  have hu' : ∀ᵐ x ∂riemannianVolume I M, (u ∘ j) x = single L (LeanBridge.part L (u ∘ j) l) x :=
    (hasDeg_iff ℂ L).1 ((ae_volX_iff hj).1 hu)
  rcases l with _ | l
  · refine ⟨0, fun K _ _ => by rw [LeanCore.N2_zero]; exact ENNReal.zero_lt_top,
      (calculusX hj L).congr ((calculusX hj L).zero isOpen_univ) (Eventually.of_forall fun _ _ => rfl)
        ((ae_volX_iff hj).2 ?_)⟩
    have h1 : ∀ᵐ x ∂riemannianVolume I M, j x ∈ (⊤ : Opens X) → LeanBridge.part L (u ∘ j) 0 x = 0 := h
    filter_upwards [hu', h1] with x h2 h3 _
    refine Eq.trans ?_ h2.symm
    rw [single_congr L (η := 0) (h3 trivial), single_zero]; rfl
  · obtain ⟨v, hv⟩ := h
    have h1 := XWeakExtDeriv.of_inALoc (L := L) hj (U := univ) isOpen_univ hv
    refine ⟨ext j (single L v), h1.left.locL2On hj, (calculusX hj L).congr h1
      (Eventually.of_forall fun _ _ => rfl) ((ae_volX_iff hj).2 ?_)⟩
    filter_upwards [hu'] with x h2 _
    rw [ext_apply hj.injective]
    exact h2.symm

/-! ### The setting of `lean-core` -/

/-- **All fields of `HauselEven.Setting`.** -/
theorem even_setting (hj : Topology.IsOpenEmbedding j) (hϱ : Continuous ϱ)
    (hϱc : ∀ R, IsCompact {x | ϱ x ≤ R}) (hϱl : MLocallyLipschitzOn I univ (ϱ ∘ j))
    (hϱ1 : ∀ x, ‖mvfderiv I (ϱ ∘ j) x‖ ≤ 1)
    (vanishing : ∀ l, ∀ v : closed I j (⊤ : Opens X) l, HasCompactSupportIn j v.1 →
      (Submodule.Quotient.mk v : Coh I j (⊤ : Opens X) l) = 0)
    (S : Shells (I := I) j ϱ IHs)
    (kernel : ∀ s ≥ S.s₀, ∀ l (u : closed I j (⊤ : Opens X) l),
      res j (O' := S.Yp s) le_top l (Submodule.Quotient.mk u) = 0 → ∃ v : closed I j (⊤ : Opens X) l,
        HasCompactSupportIn j v.1 ∧
          (Submodule.Quotient.mk u : Coh I j (⊤ : Opens X) l) = Submodule.Quotient.mk v)
    {N : ℕ} {q : ∀ l i, IHs l →ₗ[ℂ] G l i} (D : Splitting S N q)
    (hcontr : ∃ L s₀ : ℝ, ∀ s ≥ s₀, ∃ p y k, Contraction S N q L s p y k)
    {r : ∀ s l, Coh I j (S.Ym s) l →ₗ[ℂ] Coh I j (S.Yp s) l}
    (hr : ∀ s ≥ S.s₀, ∀ l c, r s l (res j (S.Ym_le s) l c) = c) :
    LeanCore.HauselEven.Setting (calculusX hj L) (degreePart (finrank ℝ E) ℂ ℂ) N ϱ
      (evenData S L q D r) where
  exhaustion := exhaustionX hj hϱ hϱc hϱl hϱ1
  shells := ⟨S.s₀, fun s hs => ⟨(S.Yp s).2, (S.Ym s).2, S.Ym_le s, S.subset_Ym s hs, S.Yp_subset s hs⟩⟩
  cl_exact l α h1 _ h3 h4 := by
    have h5 : LeanBridge.part L (α ∘ j) l ∈ closed I j (⊤ : Opens X) l :=
      XWeakExtDeriv.mem_closed (O := ⊤) h3 l
    have h6 : classOf j (⊤ : Opens X) l (LeanBridge.part L (α ∘ j) l) = 0 := h4
    rw [classOf_eq h5, Submodule.Quotient.mk_eq_zero] at h6
    exact exactOn_of_mem_exact hj h1 h6
  clp_res := by
    refine ⟨S.s₀, fun s hs l α _ _ h3 => ?_⟩
    have h5 : LeanBridge.part L (α ∘ j) l ∈ closed I j (⊤ : Opens X) l :=
      XWeakExtDeriv.mem_closed (O := ⊤) h3 l
    change S.lam s l (classOf j (S.Yp s) l _) = S.lam S.s₀ l (res j le_top l (classOf j ⊤ l _))
    rw [← res_classOf le_top h5]
    exact S.lam_res s hs S.s₀ le_rfl l _
  clm_clp := by
    refine ⟨S.s₀, fun s hs l u hu => ?_⟩
    have h5 : LeanBridge.part L (u ∘ j) l ∈ closed I j (S.Yp s) l := XWeakExtDeriv.mem_closed hu.2.2.2 l
    change S.lam s l (r s l (classOf j (S.Ym s) l _)) = S.lam s l (classOf j (S.Yp s) l _)
    rw [← res_classOf (S.Ym_le s) h5, hr s hs]
  clm_sub := by
    refine ⟨S.s₀, fun s hs l u v hu hv => ?_⟩
    have h1 : LeanBridge.part L (u ∘ j) l ∈ closed I j (S.Ym s) l := XWeakExtDeriv.mem_closed hu.2.2.2 l
    have h2 : LeanBridge.part L (v ∘ j) l ∈ closed I j (S.Ym s) l := XWeakExtDeriv.mem_closed hv.2.2.2 l
    have h3 : LeanBridge.part L ((u - v) ∘ j) l =
        LeanBridge.part L (u ∘ j) l - LeanBridge.part L (v ∘ j) l := part_sub L _ _
    change S.lam s l (r s l (classOf j (S.Ym s) l (LeanBridge.part L ((u - v) ∘ j) l))) =
      S.lam s l (r s l (classOf j (S.Ym s) l _)) - S.lam s l (r s l (classOf j (S.Ym s) l _))
    rw [h3, classOf_eq h1, classOf_eq h2, classOf_eq (Submodule.sub_mem _ h1 h2), ← map_sub, ← map_sub]
    rfl
  clm_exact := by
    refine ⟨S.s₀, fun s hs l u hu ⟨ζ, _, hζ⟩ => ?_⟩
    have h1 : LeanBridge.part L (u ∘ j) l ∈ closed I j (S.Ym s) l := XWeakExtDeriv.mem_closed hu.2.2.2 l
    change S.lam s l (r s l (classOf j (S.Ym s) l (LeanBridge.part L (u ∘ j) l))) = 0
    have h2 : (Submodule.Quotient.mk ⟨_, h1⟩ : Coh I j (S.Ym s) l) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).2 (XWeakExtDeriv.mem_exact hζ l)
    rw [classOf_eq h1, h2, map_zero, map_zero]
  contraction := by
    obtain ⟨Λ, s₁, h⟩ := hcontr
    refine ⟨max Λ 1, max (max s₁ 0) S.s₀, le_max_right _ _, fun s hs => ?_⟩
    obtain ⟨p, y, k, K⟩ := h s ((le_max_left _ _).trans ((le_max_left _ _).trans hs))
    exact ⟨_, _, _, K.toLeanCore hj ((le_max_right _ _).trans ((le_max_left _ _).trans hs))
      (le_max_left _ _) D (hr s ((le_max_right _ _).trans hs))⟩
  vanishing _ := rfl
  kernel l := by
    change LinearMap.ker (S.lam S.s₀ l ∘ₗ res j le_top l) = LinearMap.range (0 : PUnit →ₗ[ℂ] _)
    rw [LinearMap.range_zero, LinearMap.ker_eq_bot']
    intro c hc
    obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ c
    obtain ⟨v, hv, h1⟩ := kernel S.s₀ le_rfl l u (S.lam_injective S.s₀ le_rfl l (hc.trans (map_zero _).symm))
    rw [h1, vanishing l v hv]
  sum_M := D.sum_pM
  res_split l i x := D.lam_pM S.s₀ le_rfl l i x
  filt := D.filtration
  stalk := D.stalk

/-! ### The star operator on `X` -/

/-- All fields of `HodgeStar`; `closed` is Proposition 3.3 (a), which is assumed. -/
noncomputable def starX (hj : Topology.IsOpenEmbedding j) {m : ℕ} (hm : finrank ℝ E = m)
    {o : ∀ x : M, Orientation ℝ (TangentSpace I x) (Fin (finrank ℝ E))}
    {o₀ : Orientation ℝ (EuclideanSpace ℝ (Fin (finrank ℝ E))) (Fin (finrank ℝ E))}
    (hL : ∀ x, Orientation.map _ (L.iso x).toLinearEquiv o₀ = o x)
    (stokes : ∀ (m l : ℕ) (h : m + 1 + l = finrank ℝ E) (β : Form I M ℂ m) (θ : Form I M ℂ (m + 1))
      (v : Form I M ℂ l), MemLpForm I β 2 (riemannianVolume I M) → MemLpForm I θ 2 (riemannianVolume I M) →
      HasCompactSupportIn j β → MHasWeakExtDeriv I univ β θ → MemLpForm I v 2 (riemannianVolume I M) →
      MHasWeakExtDeriv I univ v (0 : Form I M ℂ (l + 1)) →
      ∫ x, formInner ℂ (formStar o h v x) (θ x) ∂riemannianVolume I M = 0) :
    LeanCore.HodgeStar (calculusX hj L) (degreePart (finrank ℝ E) ℂ ℂ) m where
  st := starFibre ℂ ℂ o₀
  st_deg _ hp _ hv := by subst hm; exact starFibre_mem ℂ o₀ hp hv
  st_st _ _ _ hv := by subst hm; exact starFibre_starFibre ℂ o₀ hv
  closed v hv hd β θ hβc hβ hθ hd' := by
    have c1 := (memLp_volX_iff hj).1 hv
    have c2 := (memLp_volX_iff hj).1 hβ
    have c3 := (memLp_volX_iff hj).1 hθ
    have c4 : XWeakExtDeriv j L univ v 0 := hd
    have c5 : XWeakExtDeriv j L univ β θ := hd'
    have c6 : MemLp (fun x => starFibre ℂ ℂ o₀ ((v ∘ j) x)) 2 (riemannianVolume I M) :=
      c1.of_le ((starFibre ℂ ℂ o₀).continuous.comp_aestronglyMeasurable c1.aestronglyMeasurable)
        (Eventually.of_forall fun x => ((starFibre ℂ ℂ o₀).norm_map _).le)
    rw [hj.measurableEmbedding.integral_map]
    refine (integral_congr_ae (Eventually.of_forall fun x => inner_eq_sum ℂ L
      (fun x => starFibre ℂ ℂ o₀ ((v ∘ j) x)) (θ ∘ j) x)).trans ?_
    have hint : ∀ n : Fin (finrank ℝ E + 1), Integrable (fun x => formInner ℂ
        (LeanBridge.part L (fun x => starFibre ℂ ℂ o₀ ((v ∘ j) x)) n x) (LeanBridge.part L (θ ∘ j) n x))
          (riemannianVolume I M) :=
      fun n => (memLpForm_part L c6 n).integrable_formInner ℂ (memLpForm_part L c3 n)
    rw [integral_finsetSum _ fun n _ => hint n]
    refine Finset.sum_eq_zero fun ⟨n, hn⟩ _ => ?_
    change ∫ x, formInner ℂ (LeanBridge.part L (fun x => starFibre ℂ ℂ o₀ ((v ∘ j) x)) n x)
      (LeanBridge.part L (θ ∘ j) n x) ∂riemannianVolume I M = 0
    rcases n with _ | n
    · refine (integral_congr_ae (g := fun _ => (0 : ℂ)) ?_).trans (integral_zero _ _)
      filter_upwards [c5.deriv.zero_part] with x hx
      rw [hx (mem_univ _)]
      exact formInner_zero_right _
    · obtain ⟨l, hl⟩ : ∃ l, n + 1 + l = finrank ℝ E := ⟨finrank ℝ E - (n + 1), by omega⟩
      rw [part_starFibre ℂ L hL (v ∘ j) hl]
      refine stokes n l hl (LeanBridge.part L (β ∘ j) n) _ _ (memLpForm_part L c2 n) (memLpForm_part L c3 _)
        ⟨tsupport β, hβc, Eventually.of_forall fun x hx => ?_⟩ (c5.part n).weak (memLpForm_part L c1 l)
        (c4.mem_closed (O := ⊤) l).weak
      have h1 : (β ∘ j) x = (0 : M → MixedFibre (finrank ℝ E) ℂ) x :=
        image_eq_zero_of_notMem_tsupport (f := β) hx
      rw [part_congr L h1, part_zero]; rfl

/-! ### The claim -/

omit [MeasurableSpace X] [BorelSpace X] in
/-- **Claim 5.3, Hausel's conjecture in even degree** (Theorem 1.1), from Propositions 3.3 (a), 5.6 and 9.3,
the decomposition theorem and the constancy along the rays. The regular part `M` of `X` is an oriented
Riemannian manifold of dimension `4N`, which need not be complete; `ϱ` is continuous and proper on `X`,
and on `M` it is locally Lipschitz with `|dϱ| ≤ 1`. Then every form in `L²` on `M` which is weakly closed and coclosed is zero. -/
theorem hausel_even (hj : Topology.IsOpenEmbedding j) {N : ℕ} (hN : finrank ℝ E = 4 * N)
    {o : ∀ x : M, Orientation ℝ (TangentSpace I x) (Fin (finrank ℝ E))} (ho : IsOrientationOn I o univ)
    (hϱ : Continuous ϱ) (hϱc : ∀ R, IsCompact {x | ϱ x ≤ R}) (hϱl : MLocallyLipschitzOn I univ (ϱ ∘ j))
    (hϱ1 : ∀ x, ‖mvfderiv I (ϱ ∘ j) x‖ ≤ 1)
    -- Proposition 3.3 (a), Stokes' theorem `∫ dβ ∧ v̄ = 0` for closed `v` in `L²` and for `β` with compact
    -- support in `X`
    (stokes : ∀ (m l : ℕ) (h : m + 1 + l = finrank ℝ E) (β : Form I M ℂ m) (θ : Form I M ℂ (m + 1))
      (v : Form I M ℂ l), MemLpForm I β 2 (riemannianVolume I M) → MemLpForm I θ 2 (riemannianVolume I M) →
      HasCompactSupportIn j β → MHasWeakExtDeriv I univ β θ → MemLpForm I v 2 (riemannianVolume I M) →
      MHasWeakExtDeriv I univ v (0 : Form I M ℂ (l + 1)) →
      ∫ x, formInner ℂ (formStar o h v x) (θ x) ∂riemannianVolume I M = 0)
    -- Proposition 5.6: `IH_c(X) → IH(X)` is zero
    (vanishing : ∀ l, ∀ v : closed I j (⊤ : Opens X) l, HasCompactSupportIn j v.1 →
      (Submodule.Quotient.mk v : Coh I j (⊤ : Opens X) l) = 0)
    -- the constancy along the rays, the decomposition theorem, Proposition 9.3
    (S : Shells (I := I) j ϱ IHs)
    (kernel : ∀ s ≥ S.s₀, ∀ l (u : closed I j (⊤ : Opens X) l),
      res j (O' := S.Yp s) le_top l (Submodule.Quotient.mk u) = 0 → ∃ v : closed I j (⊤ : Opens X) l,
        HasCompactSupportIn j v.1 ∧
          (Submodule.Quotient.mk u : Coh I j (⊤ : Opens X) l) = Submodule.Quotient.mk v)
    {q : ∀ l i, IHs l →ₗ[ℂ] G l i} (D : Splitting S N q)
    (hcontr : ∃ L s₀ : ℝ, ∀ s ≥ s₀, ∃ p y k, Contraction S N q L s p y k)
    {l : ℕ} {u : Form I M ℂ l} (hu : MemLpForm I u 2 (riemannianVolume I M)) (hu' : IsClosedCoclosed u) :
    ∀ᵐ x ∂riemannianVolume I M, u x = 0 := by
  have hd : MHasWeakExtDeriv I univ u (0 : Form I M ℂ (l + 1)) := by
    rcases l with _ | l
    · exact hu'
    · exact hu'.1
  -- the class of `u` is zero
  obtain ⟨hmem, h1⟩ := class_shell_eq_zero hϱ S D hcontr hu hd
  obtain ⟨v, hv, h2⟩ := kernel S.s₀ le_rfl l ⟨u, hmem⟩ (h1 S.s₀ le_rfl)
  rw [vanishing l v hv, Submodule.Quotient.mk_eq_zero] at h2
  rcases l with _ | l
  · -- in degree 0 this is the claim
    have h3 : ∀ᵐ x ∂riemannianVolume I M, j x ∈ (⊤ : Opens X) → u x = 0 := h2
    exact h3.mono fun x hx => hx trivial
  by_cases hl : l + 1 ≤ finrank ℝ E
  swap
  · exact Eventually.of_forall fun x => congrFun (form_eq_zero (by omega) u) x
  let _ : MeasurableSpace X := borel X
  have : BorelSpace X := ⟨rfl⟩
  have hμ := isLocallyHaarOn_riemannianVolume (I := I) (M := M)
  -- an oriented frame
  let o₀ : Orientation ℝ (EuclideanSpace ℝ (Fin (finrank ℝ E))) (Fin (finrank ℝ E)) :=
    (EuclideanSpace.basisFun (Fin (finrank ℝ E)) ℝ).toBasis.orientation
  obtain ⟨L, hL⟩ := ho.exists_measurableFrame (by omega) o₀
  obtain ⟨r, hr⟩ := S.exists_leftInverse
  have hset := even_setting (L := L) hj hϱ hϱc hϱl hϱ1 vanishing S kernel D hcontr hr
  let St := starX (L := L) hj hN hL stokes
  -- the star of `u` is closed
  obtain ⟨n, hn⟩ : ∃ n, n + (l + 1) = finrank ℝ E := ⟨finrank ℝ E - (l + 1), by omega⟩
  have hs : MHasWeakExtDeriv I univ (formStar o hn u) (0 : Form I M ℂ (n + 1)) :=
    ((mhasWeakCodiff_iff ho ((hu.locMemLpFormOn univ).mono_exponent hμ one_le_two) .zero hn).1 hu'.2).congr
      (fun _ _ => rfl) fun x _ => (congrArg _ (hodgeStar_zero (o x) _)).trans (smul_zero _)
  have hs2 := hu.formStar ho (by simp) hn
  have key := LeanCore.HauselEven.hausel_even St hset (l := l + 1) (by omega) (α := ext j (single L u))
    ?_ ?_ ?_ ?_
  · filter_upwards [(ae_volX_iff hj).1 key] with x hx
    rw [ext_apply hj.injective] at hx
    have h3 := part_congr L (u := single L u) (v := 0) (n := l + 1) (x := x) hx
    rwa [part_single, part_zero] at h3
  · refine (ae_volX_iff hj).2 ?_
    simp only [ext_apply hj.injective]
    exact hasDeg_single ℂ L u
  · rw [memLp_volX_iff hj, ext_comp hj.injective]
    exact memLp_single L hu
  · refine (calculusX hj L).congr (XWeakExtDeriv.of_inALoc hj isOpen_univ hmem)
      (Eventually.of_forall fun _ _ => rfl) ((ae_volX_iff hj).2 (Eventually.of_forall fun x _ => ?_))
    rw [ext_apply hj.injective, single_zero]; rfl
  · refine (calculusX hj L).congr (XWeakExtDeriv.of_inALoc hj isOpen_univ
      (InALoc.of_inL2 (O := ⊤) hs (hs2.restrict _) .zero))
      ((ae_volX_iff hj).2 (Eventually.of_forall fun x _ => ?_))
      ((ae_volX_iff hj).2 (Eventually.of_forall fun x _ => ?_))
    · rw [ext_apply hj.injective, ext_apply hj.injective]
      exact (starFibre_single ℂ L hL hn u x).symm
    · rw [ext_apply hj.injective, single_zero]; rfl

end Singular

end LeanBridge
