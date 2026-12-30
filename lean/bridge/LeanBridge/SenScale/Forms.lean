/-
Context (true and complete): pure mathematics (L² forms on Riemannian manifolds, Hodge theory, in
Lean 4). Nothing here concerns cryptography or security.

Claim 1.6, part 1 (Theorem 5.2 of the paper on Sen's conjecture): simple rules for the `L²` norm of
a form over a set, for primitives with a bound, for closed equivariant forms on an open set (`Cl`),
and for the pairing `∫ ⟨φ, θ⟩` with a form `φ` with compact support.
-/
import LeanBridge.Equivariant

open Set Filter MeasureTheory Module Bundle
open scoped Manifold Topology ENNReal NNReal

local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace LeanBridge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [MeasurableSpace M] [BorelSpace M]
  [IsManifold I ∞ M] [BoundarylessManifold I M] [SecondCountableTopology M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)] {q n : ℕ}

namespace Sen5

/-- The pairing `∫ ⟨φ, θ⟩`; it is linear in `θ`. -/
noncomputable def pair (φ θ : Form I M ℂ q) : ℂ :=
  ∫ x, formInner ℂ (φ x) (θ x) ∂riemannianVolume I M

/-! ### The norm over a set -/

section norm

variable {U V : Set M} {u v : Form I M ℂ n}

theorem normOn_mono (h : V ⊆ U) (u : Form I M ℂ n) : normOn V u ≤ normOn U u :=
  LeanCore.N2_mono (μ := riemannianVolume I M) h fun x => formNorm (u x)

theorem normOn_congr (hU : MeasurableSet U)
    (h : ∀ᵐ x ∂riemannianVolume I M, x ∈ U → u x = v x) : normOn U u = normOn U v :=
  eLpNorm_congr_ae (((ae_restrict_iff' hU).2 h).mono fun _ hx => congrArg formNorm hx)

theorem normOn_zero (U : Set M) : normOn U (0 : Form I M ℂ n) = 0 := by
  have h : (fun x : M => formNorm ((0 : Form I M ℂ n) x)) = 0 := funext fun x => formNorm_zero
  rw [normOn, h, eLpNorm_zero]

theorem normOn_smul (U : Set M) (c : ℂ) (u : Form I M ℂ n) :
    normOn U (c • u) = ‖c‖ₑ * normOn U u := by
  have h : (fun x : M => formNorm ((c • u) x)) = ‖c‖ • fun x => formNorm (u x) :=
    funext fun x => formNorm_smul c (u x)
  rw [normOn, h, eLpNorm_const_smul, eNorm_norm]
  rfl

theorem normOn_union_le (U V : Set M) (u : Form I M ℂ n) :
    normOn (U ∪ V) u ≤ normOn U u + normOn V u :=
  LeanCore.N2_union_le (μ := riemannianVolume I M) U V fun x => formNorm (u x)

theorem normOn_biUnion_le {κ : Type*} (s : Finset κ) (U : κ → Set M) (u : Form I M ℂ n) :
    normOn (⋃ i ∈ s, U i) u ≤ ∑ i ∈ s, normOn (U i) u :=
  LeanCore.N2_biUnion_le (μ := riemannianVolume I M) s U fun x => formNorm (u x)

theorem _root_.LeanBridge.InL2.normOn_lt_top (h : InL2 U u) : normOn U u < ⊤ :=
  h.memLp_formNorm.eLpNorm_lt_top

theorem _root_.LeanBridge.InL2.mono (h : InL2 U u) (hV : V ⊆ U) : InL2 V u :=
  h.mono_measure (Measure.restrict_mono hV le_rfl)

theorem _root_.LeanBridge.InL2.locMemLpFormOn (h : InL2 U u) :
    LocMemLpFormOn I u 2 (riemannianVolume I M) U := fun _ hK _ => h.mono hK

theorem normOn_add_le (hu : AEStronglyMeasurableForm I u ((riemannianVolume I M).restrict U))
    (hv : AEStronglyMeasurableForm I v ((riemannianVolume I M).restrict U)) :
    normOn U (u + v) ≤ normOn U u + normOn U v := by
  refine le_trans ?_ (eLpNorm_add_le (p := 2) (by norm_num))
  refine eLpNorm_mono_real ((hu.add hv).formNorm ℝ) fun x => ?_
  rw [Real.norm_of_nonneg (formNorm_nonneg _)]
  exact formNorm_add_le _ _

theorem normOn_sub_le (hu : AEStronglyMeasurableForm I u ((riemannianVolume I M).restrict U))
    (hv : AEStronglyMeasurableForm I v ((riemannianVolume I M).restrict U)) :
    normOn U (u - v) ≤ normOn U u + normOn U v := by
  have h : normOn U (-v) = normOn U v := by
    rw [← neg_one_smul ℂ v, normOn_smul]
    simp
  rw [sub_eq_add_neg, ← h]
  exact normOn_add_le hu hv.neg

/-- A form with a weak derivative and a finite norm is in `L²`. -/
theorem inL2_of_lt_top {θ : Form I M ℂ (n + 1)} (h : MHasWeakExtDeriv I U u θ)
    (h' : normOn U u < ⊤) : InL2 U u :=
  ⟨(aestronglyMeasurableForm_of_mhasWeakExtDeriv h).1,
    (memLp_iff_eLpNorm_of_ne_zero (by norm_num)).2 h'⟩

/-- A form in `L²(U)`, continued by zero, as an element of the space `L²`. -/
theorem _root_.LeanBridge.InL2.exists_lp (hU : MeasurableSet U) (h : InL2 U u) :
    ∃ w : LpForm I ℂ n 2 (riemannianVolume I M),
      (∀ᵐ x ∂riemannianVolume I M, x ∈ U → w x = u x) ∧
      (∀ᵐ x ∂riemannianVolume I M, x ∉ U → w x = 0) ∧ ENNReal.ofReal ‖w‖ = normOn U u := by
  classical
  let u' : Form I M ℂ n := fun x => if x ∈ U then u x else 0
  have h1 : MemLpForm I u' 2 (riemannianVolume I M) := by
    rw [← Measure.restrict_add_restrict_compl (μ := riemannianVolume I M) hU]
    refine (h.congr_ae ?_).add_measure (MemLpForm.zero.congr_ae ?_)
    · exact (ae_restrict_mem hU).mono fun x hx => (ite_eq_left hx).symm
    · exact (ae_restrict_mem hU.compl).mono fun x hx => (ite_eq_right hx).symm
  have h2 := LpForm.coeFn_toLp h1
  refine ⟨h1.toLp, h2.mono fun x hx hxU => hx.trans (ite_eq_left hxU),
    h2.mono fun x hx hxU => hx.trans (ite_eq_right hxU), ?_⟩
  rw [LpForm.norm_toLp, ENNReal.ofReal_toReal h1.memLp_formNorm.eLpNorm_lt_top.ne]
  have h3 : (fun x => formNorm (u' x)) = U.indicator fun x => formNorm (u x) := funext fun x => by
    by_cases hx : x ∈ U
    · rw [indicator_of_mem hx]; exact congrArg formNorm (ite_eq_left hx)
    · rw [indicator_of_notMem hx]; exact (congrArg formNorm (ite_eq_right hx)).trans formNorm_zero
  rw [h3, eLpNorm_indicator_eq_eLpNorm_restrict hU.nullMeasurableSet]
  rfl

end norm

/-! ### Closed equivariant forms on an open set -/

section closed

variable {Γ : Type*} [Group Γ] [MulAction Γ M] {τ : Γ →* (ℂ →L[ℂ] ℂ)} {U V : Set M}
  {θ θ' : Form I M ℂ q}

variable (I) in
/-- `θ` is an equivariant closed form in `L²(U)`. For the group of the `k`-th roots of unity and the
character `ζ ↦ ζ^l` this is `ClosedOn I k l U θ`. -/
def Cl (τ : Γ →* (ℂ →L[ℂ] ℂ)) (U : Set M) (θ : Form I M ℂ q) : Prop :=
  IsEquivariantFormOn I τ θ U ∧ InL2 U θ ∧ MHasWeakExtDeriv I U θ (0 : Form I M ℂ (q + 1))

namespace Cl

theorem isOpen (h : Cl I τ U θ) : IsOpen U := h.2.2.isOpen

theorem aesm (h : Cl I τ U θ) : AEStronglyMeasurableForm I θ ((riemannianVolume I M).restrict U) :=
  h.2.1.aestronglyMeasurable

theorem mono (h : Cl I τ U θ) (hV : IsOpen V) (hVU : V ⊆ U) : Cl I τ V θ :=
  ⟨fun γ x hx => h.1 γ x (hVU hx), h.2.1.mono hVU, h.2.2.mono hVU hV⟩

protected theorem zero (hU : IsOpen U) : Cl I τ U (0 : Form I M ℂ q) :=
  ⟨fun γ x _ => congrFun (map_zero (twistedPullbackₗ I q τ γ)) x, MemLpForm.zero, .zero hU⟩

theorem add (h : Cl I τ U θ) (h' : Cl I τ U θ') : Cl I τ U (θ + θ') :=
  ⟨fun γ x hx => by
    rw [twistedPullback_add, Pi.add_apply, Pi.add_apply, h.1 γ x hx, h'.1 γ x hx],
    h.2.1.add h'.2.1, (h.2.2.add h'.2.2).congr (fun _ _ => rfl) fun _ _ => add_zero _⟩

theorem smul (c : ℂ) (h : Cl I τ U θ) : Cl I τ U (c • θ) :=
  ⟨fun γ x hx => by rw [twistedPullback_smul, Pi.smul_apply, Pi.smul_apply, h.1 γ x hx],
    h.2.1.const_smul c, (h.2.2.const_smul c).congr (fun _ _ => rfl) fun _ _ => smul_zero _⟩

theorem sub (h : Cl I τ U θ) (h' : Cl I τ U θ') : Cl I τ U (θ - θ') := by
  have h1 := h.add (h'.smul (-1))
  rwa [neg_one_smul, ← sub_eq_add_neg] at h1

theorem locMem (h : Cl I τ U θ) : LocMemLpFormOn I θ 2 (riemannianVolume I M) U :=
  h.2.1.locMemLpFormOn

theorem ne_top (h : Cl I τ U θ) : normOn U θ ≠ ⊤ := h.2.1.normOn_lt_top.ne

end Cl

end closed

/-! ### Primitives with a bound -/

section primitive

variable {U V : Set M} {B B' : ℝ≥0∞}

theorem _root_.LeanBridge.HasPrimitive.mono : ∀ {q : ℕ} {θ : Form I M ℂ q}, HasPrimitive U B θ →
    IsOpen V → V ⊆ U → B ≤ B' → HasPrimitive V B' θ
  | 0, _, h, _, hVU, _ => Eventually.mono h fun _ hx hxV => hx (hVU hxV)
  | _ + 1, _, ⟨e, h1, h2⟩, hV, hVU, hB =>
    ⟨e, h1.mono hVU hV, (normOn_mono hVU e).trans (h2.trans hB)⟩

theorem _root_.LeanBridge.HasPrimitive.smul (c : ℂ) : ∀ {q : ℕ} {θ : Form I M ℂ q},
    HasPrimitive U B θ → HasPrimitive U (‖c‖ₑ * B) (c • θ)
  | 0, _, h => Eventually.mono h fun _ hx hxU => (congrArg _ (hx hxU)).trans (smul_zero c)
  | _ + 1, _, ⟨e, h1, h2⟩ => ⟨c • e, h1.const_smul c, by rw [normOn_smul]; gcongr⟩

theorem _root_.LeanBridge.HasPrimitive.add : ∀ {q : ℕ} {θ θ' : Form I M ℂ q},
    HasPrimitive U B θ → HasPrimitive U B' θ' → HasPrimitive U (B + B') (θ + θ')
  | 0, _, _, h, h' => by
    filter_upwards [h, h'] with x h1 h2 hx
    rw [Pi.add_apply, h1 hx, h2 hx, add_zero]
  | _ + 1, _, _, ⟨e, h1, h2⟩, ⟨e', h1', h2'⟩ => ⟨e + e', h1.add h1',
      (normOn_add_le (aestronglyMeasurableForm_of_mhasWeakExtDeriv h1).1
        (aestronglyMeasurableForm_of_mhasWeakExtDeriv h1').1).trans (add_le_add h2 h2')⟩

theorem _root_.LeanBridge.HasPrimitive.sub {θ θ' : Form I M ℂ q}
    (h : HasPrimitive U B θ) (h' : HasPrimitive U B' θ') : HasPrimitive U (B + B') (θ - θ') := by
  have h1 := h.add (h'.smul (-1))
  rwa [neg_one_smul, ← sub_eq_add_neg, eNorm_neg, eNorm_one, one_mul] at h1

theorem _root_.LeanBridge.HasPrimitive.congr : ∀ {q : ℕ} {θ θ' : Form I M ℂ q},
    HasPrimitive U B θ → (∀ᵐ x ∂riemannianVolume I M, x ∈ U → θ x = θ' x) → HasPrimitive U B θ'
  | 0, _, _, h, h' => by
    filter_upwards [h, h'] with x h1 h2 hx using (h2 hx).symm.trans (h1 hx)
  | _ + 1, _, _, ⟨e, h1, h2⟩, h' => ⟨e, h1.congr_ae
      (isLocallyHaarOn_riemannianVolume (I := I) (M := M)) (subset_univ U)
        (Eventually.of_forall fun _ _ => rfl) h', h2⟩

theorem hasPrimitive_zero (hU : IsOpen U) (B : ℝ≥0∞) :
    ∀ {q : ℕ}, HasPrimitive U B (0 : Form I M ℂ q)
  | 0 => Eventually.of_forall fun _ _ => rfl
  | _ + 1 => ⟨0, .zero hU, (normOn_zero U).trans_le zero_le⟩

theorem ae_eq_zero_of_normOn_eq_zero (hU : MeasurableSet U) {θ : Form I M ℂ q}
    (h0 : normOn U θ = 0) : ∀ᵐ x ∂riemannianVolume I M, x ∈ U → θ x = 0 := by
  have h1 := (eLpNorm_eq_zero_iff (by norm_num)).1 h0
  filter_upwards [(ae_restrict_iff' hU).1 h1] with x hx hxU using formNorm_eq_zero_iff.1 (hx hxU)

theorem hasPrimitive_of_normOn_eq_zero (hU : IsOpen U) {θ : Form I M ℂ q}
    (h0 : normOn U θ = 0) (B : ℝ≥0∞) : HasPrimitive U B θ :=
  (hasPrimitive_zero hU B).congr ((ae_eq_zero_of_normOn_eq_zero hU.measurableSet h0).mono
    fun _ hx hxU => (hx hxU).symm)

/-- A form with a primitive of finite norm is orthogonal to the coclosed forms with compact
support. -/
theorem _root_.LeanBridge.HasPrimitive.mem_locExact (hU : IsOpen U) (hB : B < ⊤) :
    ∀ {q : ℕ} {θ : Form I M ℂ q}, LocMemLpFormOn I θ 2 (riemannianVolume I M) U →
      HasPrimitive U B θ → θ ∈ LpForm.locExact I ℂ (riemannianVolume I M) ℂ hU q
  | 0, _, _, h => h
  | _ + 1, _, h, ⟨e, h1, h2⟩ => ⟨h, e, (inL2_of_lt_top h1 (h2.trans_lt hB)).locMemLpFormOn, h1⟩

variable {Γ : Type*} [Group Γ] [MulAction Γ M] {τ : Γ →* (ℂ →L[ℂ] ℂ)}

/-- **Equivariant primitives** with the same bound. -/
theorem _root_.LeanBridge.HasPrimitive.exists_equivariant [Finite Γ] [ContMDiffConstSMul I ∞ Γ M]
    (hΓ : IsIsometricAction I (riemannianVolume I M) τ)
    (hU : ∀ γ : Γ, MapsTo (fun x : M => γ • x) U U) {θ : Form I M ℂ (n + 1)}
    (h : HasPrimitive U B θ) (hθ : IsEquivariantFormOn I τ θ U) :
    ∃ e : Form I M ℂ n, MHasWeakExtDeriv I U e θ ∧ IsEquivariantFormOn I τ e univ ∧
      normOn U e ≤ B := by
  have := Fintype.ofFinite Γ
  obtain ⟨e, h1, h2⟩ := h
  exact ⟨equivariantMean I τ e, (h1.equivariantMean (τ := τ) hU).congr (fun _ _ => rfl)
    fun x hx => equivariantMean_eq fun γ => hθ γ x hx, isEquivariantFormOn_equivariantMean τ e univ,
      (normOn_equivariantMean_le hΓ h1.isOpen.measurableSet hU
        (aestronglyMeasurableForm_of_mhasWeakExtDeriv h1).1).trans h2⟩

end primitive

/-! ### The pairing with forms with compact support -/

section pair

variable {U : Set M} {φ φ' : LpForm I ℂ n 2 (riemannianVolume I M)} {θ θ' : Form I M ℂ n}

theorem pair_eq_conj (φ θ : Form I M ℂ n) :
    pair φ θ = starRingEnd ℂ (∫ x, formInner ℂ (θ x) (φ x) ∂riemannianVolume I M) := by
  rw [pair, ← integral_conj]
  simp only [formInner_conj_symm]

theorem pair_smul (φ θ : Form I M ℂ n) (c : ℂ) : pair φ (c • θ) = c * pair φ θ := by
  simp only [pair, Pi.smul_apply, formInner_smul_right, integral_const_mul]

theorem integrable_pair (hφ : φ ∈ LpForm.compactlySupportedIn I ℂ n 2 (riemannianVolume I M) U ℂ)
    (hθ : LocMemLpFormOn I θ 2 (riemannianVolume I M) U) :
    Integrable (fun x => formInner ℂ (φ x) (θ x)) (riemannianVolume I M) := by
  have h := (RCLike.conjCLE (K := ℂ)).integrable_comp_iff.2
    (LpForm.integrable_formInner_of_mem (𝕜 := ℂ) hθ hφ)
  exact h.congr (Eventually.of_forall fun x => formInner_conj_symm (𝕜 := ℂ) (φ x) (θ x))

theorem pair_sub (hφ : φ ∈ LpForm.compactlySupportedIn I ℂ n 2 (riemannianVolume I M) U ℂ)
    (hθ : LocMemLpFormOn I θ 2 (riemannianVolume I M) U)
    (hθ' : LocMemLpFormOn I θ' 2 (riemannianVolume I M) U) :
    pair (φ : Form I M ℂ n) (θ - θ') = pair (φ : Form I M ℂ n) θ - pair (φ : Form I M ℂ n) θ' := by
  simp only [pair, Pi.sub_apply, formInner_sub_right]
  exact integral_sub (integrable_pair hφ hθ) (integrable_pair hφ hθ')

theorem pair_congr (hφ : φ ∈ LpForm.compactlySupportedIn I ℂ n 2 (riemannianVolume I M) U ℂ)
    (h : ∀ᵐ x ∂riemannianVolume I M, x ∈ U → θ x = θ' x) :
    pair (φ : Form I M ℂ n) θ = pair (φ : Form I M ℂ n) θ' := by
  obtain ⟨K, -, hKU, hK⟩ := hφ
  rw [pair_eq_conj, pair_eq_conj, LpForm.integral_formInner_congr_left hK
    (h.mono fun x hx hxK => hx (hKU hxK))]

/-- **The inequality of Cauchy and Schwarz** for the pairing. -/
theorem enorm_pair_le (hU : IsOpen U)
    (hφ : φ ∈ LpForm.compactlySupportedIn I ℂ n 2 (riemannianVolume I M) U ℂ) (hθ : InL2 U θ) :
    ‖pair (φ : Form I M ℂ n) θ‖ₑ ≤ ENNReal.ofReal ‖φ‖ * normOn U θ := by
  obtain ⟨w, h1, -, h3⟩ := hθ.exists_lp hU.measurableSet
  rw [pair_congr hφ (h1.mono fun x hx hxU => (hx hxU).symm), ← h3,
    ← ENNReal.ofReal_mul (norm_nonneg _), pair, ← LpForm.inner_def, ← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (norm_inner_le_norm _ _)

/-- Exact forms are orthogonal to the coclosed forms with compact support. -/
theorem pair_eq_zero_of_mem_locExact {hU : IsOpen U}
    (hφ : φ ∈ LpForm.compactCoclosed I ℂ (riemannianVolume I M) U ℂ n)
    (hθ : LocMemLpFormOn I θ 2 (riemannianVolume I M) U)
    (h : θ ∈ LpForm.locExact I ℂ (riemannianVolume I M) ℂ hU n) :
    pair (φ : Form I M ℂ n) θ = 0 := by
  rw [pair_eq_conj, (LpForm.mem_locExact_iff (isLocallyHaarOn_riemannianVolume (I := I) (M := M))
    hU hθ).1 h φ hφ, map_zero]

theorem pair_eq_zero (hU : IsOpen U)
    (hφ : φ ∈ LpForm.compactCoclosed I ℂ (riemannianVolume I M) U ℂ n)
    (hθ : LocMemLpFormOn I θ 2 (riemannianVolume I M) U) {B : ℝ≥0∞} (hB : B < ⊤)
    (h : HasPrimitive U B θ) : pair (φ : Form I M ℂ n) θ = 0 :=
  pair_eq_zero_of_mem_locExact hφ hθ (h.mem_locExact hU hB hθ)

end pair

end Sen5

end LeanBridge
