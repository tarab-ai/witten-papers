/-
Context (true and complete): pure mathematics (L² forms on Riemannian manifolds, Hodge theory, in
Lean 4). Nothing here concerns cryptography or security.

Square-integrable harmonic forms of the middle degree and the image of the cohomology with compact
support in the cohomology, on a complete manifold (`exists_harmonic_equiv_range`). Used for
claim 3.2.
-/
import LeanBridge.HauselOdd
import LeanBridge.Sen
import LeanBridge.SchemeCochains
import Geomlib.Hodge.MiddleDegree

open Set Filter MeasureTheory Module Bundle TopologicalSpace
open scoped Manifold Topology ENNReal NNReal ManifoldOrientation

local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace LeanBridge

open Collation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [MeasurableSpace M]
  [BorelSpace M] [IsManifold I ∞ M] [BoundarylessManifold I M] [SecondCountableTopology M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]

open Scheme

/-! ### Harmonic forms and the image of the cohomology with compact support -/

variable (I M) in
/-- The space of the square-integrable harmonic forms of degree `n`. -/
noncomputable def l2Harmonic (hg : IsContDiffMetric I M ∞) (n : ℕ) :
    Submodule ℂ (Form I M ℂ n) where
  carrier := {ω | IsL2Harmonic ω}
  add_mem' h h' := h.add hg h'
  zero_mem' := isL2Harmonic_zero
  smul_mem' c _ h := h.const_smul c

/-- The harmonic elements of the space `L²` are the weakly closed and coclosed forms. -/
theorem mem_harmonic_iff (hM : HasSmallCutoffs I M) : ∀ {n : ℕ}
    {u : LpForm I ℂ n 2 (riemannianVolume I M)},
    u ∈ LpForm.harmonic I ℂ (riemannianVolume I M) univ ℂ n ↔ IsClosedCoclosed (u : Form I M ℂ n)
  | 0, _ => LpForm.mem_ker_extDeriv_iff isLocallyHaarOn_riemannianVolume
  | _ + 1, _ => LpForm.mem_harmonic_succ_iff_of_hasSmallCutoffs hM isLocallyHaarOn_riemannianVolume

theorem IsClosedCoclosed.congr_ae : ∀ {n : ℕ} {u v : Form I M ℂ n}, IsClosedCoclosed u →
    (∀ᵐ x ∂riemannianVolume I M, u x = v x) → IsClosedCoclosed v
  | 0, _, _, h, h' => MHasWeakExtDeriv.congr_ae h isLocallyHaarOn_riemannianVolume subset_rfl
      (h'.mono fun _ hx _ => hx) (.of_forall fun _ _ => rfl)
  | _ + 1, _, _, h, h' => ⟨h.1.congr_ae isLocallyHaarOn_riemannianVolume subset_rfl
      (h'.mono fun _ hx _ => hx) (.of_forall fun _ _ => rfl), h.2.congr_ae
        (h'.mono fun _ hx _ => hx) (.of_forall fun _ _ => rfl)⟩

theorem IsL2Harmonic.toLp_mem_harmonic (hM : HasSmallCutoffs I M) (hg : IsContDiffMetric I M ∞)
    {n : ℕ} {ω : Form I M ℂ n} (hω : IsL2Harmonic ω) :
    hω.memLp.toLp ∈ LpForm.harmonic I ℂ (riemannianVolume I M) univ ℂ n :=
  (mem_harmonic_iff hM).2 ((hω.isClosedCoclosed hM hg).congr_ae
    ((LpForm.coeFn_toLp hω.memLp).mono fun _ hx => hx.symm))

/-- Every harmonic element of `L²` is the class of a smooth harmonic form. -/
theorem exists_isL2Harmonic_of_mem (hM : HasSmallCutoffs I M) (hg : IsContDiffMetric I M ∞) {n : ℕ}
    {u : LpForm I ℂ n 2 (riemannianVolume I M)}
    (hu : u ∈ LpForm.harmonic I ℂ (riemannianVolume I M) univ ℂ n) :
    ∃ ω : Form I M ℂ n, IsL2Harmonic ω ∧ ∀ᵐ x ∂riemannianVolume I M, u x = ω x :=
  ((mem_harmonic_iff hM).1 hu).exists_isL2Harmonic hg u.memLpForm

theorem IsL2Harmonic.mem_closedForms (hM : HasSmallCutoffs I M) (hg : IsContDiffMetric I M ∞)
    {n : ℕ} {ω : Form I M ℂ n} (hω : IsL2Harmonic ω) :
    ω ∈ closedForms I ℂ n ℂ (isOpen_univ (X := M)) := by
  refine ⟨hω.smooth, ?_⟩
  have h1 : MHasWeakExtDeriv I univ ω (0 : Form I M ℂ (n + 1)) := by
    have h2 := hω.isClosedCoclosed hM hg
    cases n with
    | zero => exact h2
    | succ n => exact h2.1
  exact h1.mextDeriv_eqOn isLocallyHaarOn_riemannianVolume subset_rfl
    (hω.smooth.of_le (by simp)) .zero

/-- A closed form of `L²` is a closed form with coefficients in `L²_loc`. -/
theorem mem_clForms_top {n : ℕ} {u : LpForm I ℂ n 2 (riemannianVolume I M)}
    (hu : u ∈ (LpForm.extDeriv I ℂ n 2 (riemannianVolume I M) univ ℂ).ker) :
    (u : Form I M ℂ n) ∈ clForms I (⊤ : Opens M) n :=
  ⟨u.memLpForm.locMemLpFormOn univ,
    (LpForm.mem_ker_extDeriv_iff isLocallyHaarOn_riemannianVolume).1 hu⟩

/-- The class of a closed form in `L²` with compact support comes from the cohomology with compact
support. -/
theorem cls_mem_range {n : ℕ} (hn : n + n = finrank ℝ E)
    {z : LpForm I ℂ n 2 (riemannianVolume I M)}
    (hz : z ∈ LpForm.compactlySupportedIn I ℂ n 2 (riemannianVolume I M) univ ℂ ⊓
      (LpForm.extDeriv I ℂ n 2 (riemannianVolume I M) univ ℂ).ker) :
    cls (⊤ : Opens M) (z : Form I M ℂ n) (mem_clForms_top hz.2) ∈
      LinearMap.range (DeRhamCohomologyCompact.toDeRhamCohomologyOn (I := I) (M := M) (F := ℂ)
        (n := n) (𝕜 := ℂ) isOpen_univ) := by
  classical
  have hμ := isLocallyHaarOn_riemannianVolume (I := I) (M := M)
  obtain ⟨⟨K, hK, -, hzK⟩, hz2⟩ := hz
  suffices h : ∃ ω : compactClosedForms I ℂ n ℂ (univ : Set M),
      (z : Form I M ℂ n) - ω.1 ∈ exForms I (⊤ : Opens M) n by
    obtain ⟨ω, hω⟩ := h
    refine ⟨.mk ω, ?_⟩
    rw [DeRhamCohomologyCompact.toDeRhamCohomologyOn_mk]
    refine (mk_eq_cls (O := (⊤ : Opens M)) ⟨ω.1, _⟩).trans (Eq.symm ?_)
    exact cls_eq_of_sub_mem _ _ hω
  cases n with
  | zero =>
    let η : Form I M ℂ 0 := fun x => if x ∈ K then z x else 0
    have h1 : η ∈ compactClosedForms I ℂ 0 ℂ (univ : Set M) := by
      refine ⟨⟨contMDiffFormOn_of_finrank_eq_zero hn.symm η univ, ?_, subset_univ _⟩,
        form_eq_zero (by omega) _⟩
      refine hK.of_isClosed_subset (isClosed_formSupport η) (closure_minimal (fun y hy => ?_)
        hK.isClosed)
      by_contra h2
      exact hy (ite_eq_right h2)
    refine ⟨⟨η, h1⟩, nullForms_le_exForms (mem_nullForms.2 ?_)⟩
    refine (LpForm.mem_supportedIn_iff.1 hzK).mono fun x hx _ => sub_eq_zero.2 ?_
    by_cases h : x ∈ K
    · exact (ite_eq_left h).symm
    · exact (hx h).trans (ite_eq_right h).symm
  | succ n =>
    obtain ⟨ω, g, hg, -, h1⟩ := DeRhamCohomologyCompact.exists_mhasWeakExtDeriv_sub ℂ hμ subset_rfl
      (z.memLpForm.locMemLpFormOn univ) (mem_clForms_top hz2).2 hK (subset_univ K)
        ((LpForm.mem_supportedIn_iff.1 hzK).mono fun x hx h => hx h.2)
    refine ⟨ω, ?_, g, hg.locMemLpFormOn univ, h1⟩
    exact (z.memLpForm.locMemLpFormOn univ).sub ((ω.2.1.contMDiffFormOn.of_le
      (by simp)).locMemLpFormOn isOpen_univ 2)

/-- `*h = c h` for all smooth harmonic forms in `L²` implies the same for the harmonic elements
of the space `L²`. -/
theorem hodgeStar_of_mem_harmonic (hM : HasSmallCutoffs I M) (hg : IsContDiffMetric I M ∞) {n : ℕ}
    (hn : n + n = finrank ℝ E) {o : ∀ x : M, Orientation ℝ (TangentSpace I x) (Fin (finrank ℝ E))}
    (ho : IsOrientationOn I o univ) {c : ℂ}
    (hc : ∀ ω : Form I M ℂ n, IsL2Harmonic ω → formStar o hn ω = c • ω)
    {u : LpForm I ℂ n 2 (riemannianVolume I M)}
    (hu : u ∈ LpForm.harmonic I ℂ (riemannianVolume I M) univ ℂ n) :
    LpForm.hodgeStar ℂ ho (by simp) hn u = c • u := by
  obtain ⟨ω, h1, h2⟩ := exists_isL2Harmonic_of_mem hM hg hu
  refine LpForm.ext ?_
  filter_upwards [h2, LpForm.coeFn_hodgeStar (𝕜 := ℂ) ho (by simp) hn u, LpForm.coeFn_smul c u]
    with x k1 k2 k3
  rw [k2, k3, formStar, k1]
  exact congrFun (hc ω h1) x

variable (I M) in
/-- The closed forms in `L²` with compact support. -/
noncomputable abbrev compactClosedL2 (n : ℕ) :
    Submodule ℂ (LpForm I ℂ n 2 (riemannianVolume I M)) :=
  LpForm.compactlySupportedIn I ℂ n 2 (riemannianVolume I M) univ ℂ ⊓
    (LpForm.extDeriv I ℂ n 2 (riemannianVolume I M) univ ℂ).ker

variable (I M) in
/-- The class of a closed form in `L²` with compact support. -/
noncomputable def clsCompact (n : ℕ) :
    compactClosedL2 I M n →ₗ[ℂ] DeRhamCohomologyOn I ℂ n ℂ (⊤ : Opens M).isOpen where
  toFun z := cls (⊤ : Opens M) (z : Form I M ℂ n) (mem_clForms_top z.2.2)
  map_add' z z' := (cls_congr (ae_restrict_of_ae (LpForm.coeFn_add z.1 z'.1))).trans
    (cls_add (mem_clForms_top z.2.2) (mem_clForms_top z'.2.2))
  map_smul' a z := (cls_congr (ae_restrict_of_ae (LpForm.coeFn_smul a z.1))).trans
    (cls_smul (mem_clForms_top z.2.2) a)

/-- The harmonic projection of a closed form with compact support is in the same class. -/
theorem sub_starProjection_mem_exForms {n : ℕ}
    [(LpForm.harmonic I ℂ (riemannianVolume I M) univ ℂ n).HasOrthogonalProjection]
    (z : compactClosedL2 I M n) : (z.1 : Form I M ℂ n) -
      ((LpForm.harmonic I ℂ (riemannianVolume I M) univ ℂ n).starProjection z.1 : Form I M ℂ n) ∈
        exForms I (⊤ : Opens M) n := by
  have h1 := LpForm.sub_starProjection_harmonic_mem_locExact (𝕜 := ℂ)
    isLocallyHaarOn_riemannianVolume z.2.2
  have h2 := nullForms_le_exForms (I := I) (O := (⊤ : Opens M)) (mem_nullForms.2
    ((LpForm.coeFn_sub z.1 ((LpForm.harmonic I ℂ (riemannianVolume I M) univ ℂ n).starProjection
      z.1)).mono fun x hx _ => sub_eq_zero.2 hx))
  exact (sub_sub_cancel (G := Form I M ℂ n) _ _).subst (motive := (· ∈ exForms I (⊤ : Opens M) n))
    (sub_mem h1 h2)

/-- If no harmonic form is exact except 0, and `H_c^n(M)` has finite dimension, then the harmonic
projections of the closed forms with compact support are a space of finite dimension. -/
theorem finiteDimensional_projections {n : ℕ} (hn : n + n = finrank ℝ E)
    [(LpForm.harmonic I ℂ (riemannianVolume I M) univ ℂ n).HasOrthogonalProjection]
    (hex : ∀ u ∈ LpForm.harmonic I ℂ (riemannianVolume I M) univ ℂ n,
      (u : Form I M ℂ n) ∈ exForms I (⊤ : Opens M) n → u = 0)
    [FiniteDimensional ℂ (DeRhamCohomologyCompact I ℂ n ℂ (univ : Set M))] :
    FiniteDimensional ℂ (LinearMap.range
      ((LpForm.harmonic I ℂ (riemannianVolume I M) univ ℂ n).starProjection.toLinearMap ∘ₗ
        (compactClosedL2 I M n).subtype)) := by
  set P := (LpForm.harmonic I ℂ (riemannianVolume I M) univ ℂ n).starProjection.toLinearMap ∘ₗ
    (compactClosedL2 I M n).subtype with hP
  let Q := clsCompact I M n
  have hker : LinearMap.ker Q ≤ LinearMap.ker P := fun z hz => by
    refine hex _ (Submodule.starProjection_apply_mem _ _) ?_
    have h1 : (z.1 : Form I M ℂ n) ∈ exForms I (⊤ : Opens M) n :=
      (cls_eq_zero_iff _).1 (LinearMap.mem_ker.1 hz)
    have h2 := sub_mem h1 (sub_starProjection_mem_exForms z)
    rwa [sub_sub_cancel] at h2
  have hQ : LinearMap.range Q ≤ LinearMap.range (DeRhamCohomologyCompact.toDeRhamCohomologyOn
      (I := I) (M := M) (F := ℂ) (n := n) (𝕜 := ℂ) isOpen_univ) := by
    rintro _ ⟨z, rfl⟩
    exact cls_mem_range hn z.2
  have h1 : FiniteDimensional ℂ (LinearMap.range Q) := Submodule.finiteDimensional_of_le hQ
  have h2 : FiniteDimensional ℂ (compactClosedL2 I M n ⧸ LinearMap.ker Q) :=
    Q.quotKerEquivRange.symm.finiteDimensional
  have h3 : FiniteDimensional ℂ (compactClosedL2 I M n ⧸ LinearMap.ker P) :=
    Module.Finite.of_surjective (Submodule.factor hker) (Submodule.factor_surjective hker)
  exact P.quotKerEquivRange.finiteDimensional

/-- Then every harmonic form is the projection of a closed form with compact support. -/
theorem exists_starProjection_eq (hM : HasSmallCutoffs I M) (hg : IsContDiffMetric I M ∞) {n : ℕ}
    (hn : n + n = finrank ℝ E) {o : ∀ x : M, Orientation ℝ (TangentSpace I x) (Fin (finrank ℝ E))}
    (ho : IsOrientationOn I o univ) {c : ℂ}
    (hc : ∀ ω : Form I M ℂ n, IsL2Harmonic ω → formStar o hn ω = c • ω)
    [(LpForm.harmonic I ℂ (riemannianVolume I M) univ ℂ n).HasOrthogonalProjection]
    (hex : ∀ u ∈ LpForm.harmonic I ℂ (riemannianVolume I M) univ ℂ n,
      (u : Form I M ℂ n) ∈ exForms I (⊤ : Opens M) n → u = 0)
    [FiniteDimensional ℂ (DeRhamCohomologyCompact I ℂ n ℂ (univ : Set M))]
    {u : LpForm I ℂ n 2 (riemannianVolume I M)}
    (hu : u ∈ LpForm.harmonic I ℂ (riemannianVolume I M) univ ℂ n) :
    ∃ z : compactClosedL2 I M n,
      (LpForm.harmonic I ℂ (riemannianVolume I M) univ ℂ n).starProjection z.1 = u := by
  have h0 := finiteDimensional_projections hn hex
  set P := (LpForm.harmonic I ℂ (riemannianVolume I M) univ ℂ n).starProjection.toLinearMap ∘ₗ
    (compactClosedL2 I M n).subtype with hP
  have h1 : (LinearMap.range P).starProjection u ∈ LinearMap.range P :=
    Submodule.starProjection_apply_mem _ _
  have h2 : u - (LinearMap.range P).starProjection u ∈
      LpForm.harmonic I ℂ (riemannianVolume I M) univ ℂ n := by
    refine sub_mem hu ?_
    obtain ⟨z, hz⟩ := h1
    rw [← hz]
    exact Submodule.starProjection_apply_mem _ _
  have h3 := hex _ h2 ((LpForm.mem_locExact_iff_forall_starProjection ho hn
    (hodgeStar_of_mem_harmonic hM hg hn ho hc h2) h2).2 fun z hz =>
      (Submodule.mem_orthogonal' _ _).1 (Submodule.sub_starProjection_mem_orthogonal u) _
        ⟨⟨z, hz⟩, rfl⟩)
  rw [← sub_eq_zero.1 h3] at h1
  exact h1

theorem IsL2Harmonic.eq_zero_of_exact (hM : HasSmallCutoffs I M) (hg : IsContDiffMetric I M ∞)
    {n : ℕ} (hex : ∀ u ∈ LpForm.harmonic I ℂ (riemannianVolume I M) univ ℂ n,
      (u : Form I M ℂ n) ∈ exForms I (⊤ : Opens M) n → u = 0)
    {ω : Form I M ℂ n} (hω : IsL2Harmonic ω) (h : ω ∈ exForms I (⊤ : Opens M) n) : ω = 0 := by
  have h1 := LpForm.coeFn_toLp hω.memLp
  have h2 : (hω.memLp.toLp : Form I M ℂ n) - ω ∈ exForms I (⊤ : Opens M) n :=
    nullForms_le_exForms (mem_nullForms.2 (h1.mono fun x hx _ => sub_eq_zero.2 hx))
  have h3 := add_mem h2 h
  rw [sub_add_cancel] at h3
  have h4 := hex _ (hω.toLp_mem_harmonic hM hg) h3
  have h5 : ∀ᵐ x ∂riemannianVolume I M, x ∈ univ → ω x = (0 : Form I M ℂ n) x := by
    rw [h4] at h1
    filter_upwards [h1, LpForm.coeFn_zero (I := I) (F := ℂ) (n := n) (p := 2)
      (μ := riemannianVolume I M)] with x k1 k2 _
    exact k1.symm.trans k2
  exact funext fun x => (hω.smooth.of_le (by simp)).eqOn_of_ae_eq .zero
    (isLocallyHaarOn_riemannianVolume (I := I) (M := M)) isOpen_univ subset_rfl h5 x (mem_univ x)

variable (I M) in
/-- The class of a harmonic form. -/
noncomputable def harmonicClass (hM : HasSmallCutoffs I M) (hg : IsContDiffMetric I M ∞) (n : ℕ) :
    l2Harmonic I M hg n →ₗ[ℂ] DeRhamCohomologyOn I ℂ n ℂ (isOpen_univ (X := M)) :=
  DeRhamCohomologyOn.mk ∘ₗ Submodule.inclusion fun _ hω => IsL2Harmonic.mem_closedForms hM hg hω

/-- A closed form with compact support and a harmonic form which is its projection have the same
class. -/
theorem harmonicClass_eq (hM : HasSmallCutoffs I M) (hg : IsContDiffMetric I M ∞) {n : ℕ}
    [(LpForm.harmonic I ℂ (riemannianVolume I M) univ ℂ n).HasOrthogonalProjection]
    (ω : l2Harmonic I M hg n) (z : compactClosedL2 I M n)
    (hz : ∀ᵐ x ∂riemannianVolume I M,
      (LpForm.harmonic I ℂ (riemannianVolume I M) univ ℂ n).starProjection z.1 x = ω.1 x) :
    harmonicClass I M hM hg n ω =
      cls (⊤ : Opens M) (z.1 : Form I M ℂ n) (mem_clForms_top z.2.2) := by
  refine (mk_eq_cls (O := (⊤ : Opens M)) ⟨ω.1, _⟩).trans (Eq.symm ?_)
  refine cls_eq_of_sub_mem _ _ ?_
  have h1 : ((LpForm.harmonic I ℂ (riemannianVolume I M) univ ℂ n).starProjection z.1 :
      Form I M ℂ n) - ω.1 ∈ exForms I (⊤ : Opens M) n :=
    nullForms_le_exForms (mem_nullForms.2 (hz.mono fun x hx _ => sub_eq_zero.2 hx))
  have h2 := add_mem (sub_starProjection_mem_exForms z) h1
  rwa [sub_add_sub_cancel] at h2

/-- **Harmonic forms and the image of `H_c^n(M) → H^n(M)`**, `n` the middle degree. If `*ω = c ω`
for all square-integrable harmonic forms of degree `n`, and none of them is exact except 0, and
if `H_c^n(M)` has finite dimension, then these forms represent exactly the classes in the image. -/
theorem exists_harmonic_equiv_range (hM : HasSmallCutoffs I M) (hg : IsContDiffMetric I M ∞) {n : ℕ}
    (hn : n + n = finrank ℝ E) {o : ∀ x : M, Orientation ℝ (TangentSpace I x) (Fin (finrank ℝ E))}
    (ho : IsOrientationOn I o univ) {c : ℂ}
    (hc : ∀ ω : Form I M ℂ n, IsL2Harmonic ω → formStar o hn ω = c • ω)
    (hex : ∀ u ∈ LpForm.harmonic I ℂ (riemannianVolume I M) univ ℂ n,
      (u : Form I M ℂ n) ∈ exForms I (⊤ : Opens M) n → u = 0)
    [FiniteDimensional ℂ (DeRhamCohomologyCompact I ℂ n ℂ (univ : Set M))] :
    ∃ e : l2Harmonic I M hg n ≃ₗ[ℂ]
        LinearMap.range (DeRhamCohomologyCompact.toDeRhamCohomologyOn (I := I) (M := M) (F := ℂ)
          (n := n) (𝕜 := ℂ) isOpen_univ),
      ∀ ω, ∃ hc, (e ω).1 = DeRhamCohomologyOn.mk ⟨ω.1, hc⟩ := by
  have hμ := isLocallyHaarOn_riemannianVolume (I := I) (M := M)
  have hH : CompleteSpace (LpForm.harmonic I ℂ (riemannianVolume I M) univ ℂ n) :=
    (LpForm.isClosed_harmonic (𝕜 := ℂ) hμ n).completeSpace_coe
  have hinj : Function.Injective (harmonicClass I M hM hg n) := by
    refine (injective_iff_map_eq_zero _).2 fun ω hω => Subtype.ext ?_
    exact IsL2Harmonic.eq_zero_of_exact hM hg hex ω.2
      ((cls_eq_zero_iff _).1 ((mk_eq_cls (O := (⊤ : Opens M)) ⟨ω.1, _⟩).symm.trans hω))
  have hr : LinearMap.range (harmonicClass I M hM hg n) = LinearMap.range
      (DeRhamCohomologyCompact.toDeRhamCohomologyOn (I := I) (M := M) (F := ℂ) (n := n) (𝕜 := ℂ)
        isOpen_univ) := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨ω, rfl⟩
      obtain ⟨z, hz⟩ := exists_starProjection_eq hM hg hn ho hc hex
        (IsL2Harmonic.toLp_mem_harmonic hM hg ω.2)
      rw [harmonicClass_eq hM hg ω z (by rw [hz]; exact LpForm.coeFn_toLp _)]
      exact cls_mem_range hn z.2
    · rintro _ ⟨c, rfl⟩
      obtain ⟨ζ, rfl⟩ := DeRhamCohomologyCompact.mk_surjective c
      have h1 : MemLpForm I ζ.1 2 (riemannianVolume I M) := ζ.2.1.memLpForm hμ 2
      have h2 : h1.toLp ∈ compactClosedL2 I M n := by
        refine ⟨⟨_, ζ.2.1.hasCompactFormSupport, subset_univ _,
          (LpForm.toLp_mem_supportedIn_iff _).2 (.of_forall fun x hx => ?_)⟩, ?_⟩
        · exact eq_zero_of_notMem_formSupport hx
        · refine (LpForm.mem_ker_extDeriv_iff hμ).2 ?_
          have h3 := MHasWeakExtDeriv.of_contMDiffFormOn isOpen_univ
            (ζ.2.1.contMDiffFormOn.of_le (by simp))
          exact h3.congr_ae hμ subset_rfl ((LpForm.coeFn_toLp h1).mono fun x hx _ => hx.symm)
            (.of_forall fun x _ => congrFun ζ.2.2 x)
      obtain ⟨ω, h3, h4⟩ := exists_isL2Harmonic_of_mem hM hg (Submodule.starProjection_apply_mem
        (LpForm.harmonic I ℂ (riemannianVolume I M) univ ℂ n) h1.toLp)
      refine ⟨⟨ω, h3⟩, (harmonicClass_eq hM hg ⟨ω, h3⟩ ⟨_, h2⟩ h4).trans ?_⟩
      rw [DeRhamCohomologyCompact.toDeRhamCohomologyOn_mk]
      refine Eq.trans ?_ (mk_eq_cls (O := (⊤ : Opens M)) ⟨ζ.1, _⟩).symm
      exact cls_congr (ae_restrict_of_ae (LpForm.coeFn_toLp h1))
  exact ⟨(LinearEquiv.ofInjective _ hinj).trans (LinearEquiv.ofEq _ _ hr), fun ω => ⟨_, rfl⟩⟩

end LeanBridge
