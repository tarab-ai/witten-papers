/-
Context (true and complete): pure mathematics (L² forms on Riemannian manifolds, Hodge theory, in Lean 4).
Nothing here concerns cryptography or security.

From forms of one degree to forms of all degrees: exactness, closed and coclosed forms, primitives with a
bound, and the decomposition of a closed form in `L²` (de Rham, Kodaira), in the terms of `lean-core`.
-/
import LeanBridge.Star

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
  (𝕜 : Type*) [RCLike 𝕜] [InnerProductSpace 𝕜 F] [IsScalarTower ℝ 𝕜 F] (L : MeasurableFrame I M)

/-! ### The parts of a function -/

theorem single_congr {ω η : Form I M F n} {x : M} (h : ω x = η x) : single L ω x = single L η x := by
  refine ext_part L fun m => ?_
  by_cases hm : m = n
  · subst hm; rw [part_single, part_single, h]
  · rw [part_single_of_ne L _ hm, part_single_of_ne L _ hm]

theorem single_add (ω η : Form I M F n) : single L (ω + η) = single L ω + single L η := by
  refine funext fun x => ext_part L fun m => ?_
  rw [part_add]
  by_cases h : m = n
  · subst h; rw [part_single, part_single, part_single]
  · rw [part_single_of_ne L _ h, part_single_of_ne L _ h, part_single_of_ne L _ h, add_zero]

theorem single_const_smul {𝕜 : Type*} [RCLike 𝕜] [InnerProductSpace 𝕜 F] [IsScalarTower ℝ 𝕜 F] (c : 𝕜)
    (ω : Form I M F n) (x : M) : single L (c • ω) x = c • single L ω x := by
  refine ext_part L (v := fun x => c • single L ω x) fun m => ?_
  rw [part_smul L (fun _ => c)]
  by_cases hm : m = n
  · subst hm; rw [part_single, part_single]; rfl
  · rw [part_single_of_ne L _ hm, part_single_of_ne L _ hm]; exact (smul_zero c).symm

theorem hasCompactSupport_single {ω : Form I M F n} (h : HasCompactFormSupport ω) :
    HasCompactSupport (single L ω) := by
  refine HasCompactSupport.of_support_subset_isCompact h fun x hx => ?_
  by_contra h1
  refine hx (norm_eq_zero.1 ?_)
  rw [norm_single, eq_zero_of_notMem_formSupport h1, formNorm_zero]

/-- A function is the sum of its parts. -/
theorem sum_single_part (u : M → MixedFibre (finrank ℝ E) F) :
    ∑ k ∈ Finset.range (finrank ℝ E + 1), single L (part L u k) = u := by
  refine funext fun x => ?_
  rw [Finset.sum_apply]
  refine PiLp.ext fun j => ?_
  rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single (j : ℕ)]
  · rw [← inFrame_part L (single L (part L u j)) j.2, part_single, inFrame_part L u j.2]
  · intro k _ hk
    rw [← inFrame_part L (single L (part L u k)) j.2, part_single_of_ne L _ (Ne.symm hk)]
    rfl
  · exact fun h => absurd (Finset.mem_range.2 j.2) h

theorem hasDeg_iff {μ : Measure M} {q : ℕ} {u : M → MixedFibre (finrank ℝ E) F} :
    LeanCore.HasDeg μ (degreePart (finrank ℝ E) F 𝕜) q u ↔
      ∀ᵐ x ∂μ, u x = single L (part L u q) x := by
  refine eventually_congr (Eventually.of_forall fun x => ?_)
  constructor
  · intro h
    refine ext_part L fun m => ?_
    by_cases hm : m = q
    · subst hm; rw [part_single]
    · rw [part_single_of_ne L _ hm]
      by_cases hm' : m < finrank ℝ E + 1
      · rw [part_of_lt L u hm']
        change ContinuousAlternatingMap.compContinuousLinearMap (u x ⟨m, hm'⟩) _ = 0
        rw [h ⟨m, hm'⟩ hm]
        rfl
      · rw [part_of_not_lt L u hm']
  · intro h k hk
    rw [h, ← inFrame_part L (single L (part L u q)) k.2, part_single_of_ne L _ hk]
    rfl

theorem hasDeg_congr {𝕜 X F' : Type*} [RCLike 𝕜] [MeasurableSpace X] [NormedAddCommGroup F']
    [InnerProductSpace 𝕜 F'] {μ : Measure X} {D : ℕ → Submodule 𝕜 F'} {q : ℕ} {u v : X → F'}
    (h : LeanCore.HasDeg μ D q u) (huv : ∀ᵐ x ∂μ, v x = u x) : LeanCore.HasDeg μ D q v := by
  filter_upwards [h, huv] with x h1 h2
  rwa [h2]

theorem hasDeg_single {μ : Measure M} (ω : Form I M F n) :
    LeanCore.HasDeg μ (degreePart (finrank ℝ E) F 𝕜) n (single L ω) :=
  (hasDeg_iff 𝕜 L).2 (Eventually.of_forall fun x => by rw [part_single])

/-! ### Closed and coclosed forms -/

variable [CompleteSpace F]

theorem coclosed_congr {u v : M → MixedFibre (finrank ℝ E) F}
    (h : LeanCore.Coclosed (mixedCalculus 𝕜 L) u) (huv : ∀ᵐ x ∂riemannianVolume I M, u x = v x) :
    LeanCore.Coclosed (mixedCalculus 𝕜 L) v := fun β θ h1 h2 h3 h4 => by
  rw [← h β θ h1 h2 h3 h4]
  exact integral_congr_ae (huv.mono fun x hx => by simp only [hx])

/-- Closed and coclosed forms in the terms of `lean-core`. -/
theorem closed_and_coclosed_single_iff {ω : Form I M F n} (hω : MemLpForm I ω 2 (riemannianVolume I M)) :
    IsClosedCoclosed ω ↔ (mixedCalculus 𝕜 L).IsD univ (single L ω) 0 ∧
      LeanCore.Coclosed (mixedCalculus 𝕜 L) (single L ω) := by
  have hsub : ∀ {m : ℕ} {η : Form I M F m}, (mixedCalculus 𝕜 L).IsD univ (single L η) 0 →
      MHasWeakExtDeriv I univ η (0 : Form I M F (m + 1)) := fun {m} _ h => by
    have h1 := h.deriv m
    rwa [part_single, part_zero] at h1
  have hsup : ∀ {m : ℕ} {η : Form I M F m}, MHasWeakExtDeriv I univ η (0 : Form I M F (m + 1)) →
      (mixedCalculus 𝕜 L).IsD univ (single L η) 0 := fun h => by
    rw [← single_zero L (n := _ + 1)]
    exact MixedWeakExtDeriv.of_single L h
  rcases n with _ | n
  · refine ⟨fun h => ⟨hsup h, coclosed_of_forall_part 𝕜 L (memLp_single L hω) fun m => ?_⟩,
      fun h => hsub h.1⟩
    rw [part_single_of_ne L _ (Nat.succ_ne_zero m)]
    exact .zero isOpen_univ
  · have hμ := isLocallyHaarOn_riemannianVolume (I := I) (M := M)
    refine ⟨fun h => ⟨hsup h.1, coclosed_of_forall_part 𝕜 L (memLp_single L hω) fun m => ?_⟩, fun h =>
      ⟨hsub h.1, isOpen_univ, (hω.locMemLpFormOn univ).mono_exponent hμ one_le_two, .zero,
        fun α hα => ?_⟩⟩
    · by_cases hm : m = n
      · subst hm; rw [part_single]; exact h.2
      · rw [part_single_of_ne L _ (by omega)]
        exact .zero isOpen_univ
    have h1 := h.2 (single L α) (single L (mextDeriv I α)) ?_ (memLp_single L (hα.memLpForm hμ 2))
      (memLp_single L (hα.mextDeriv.memLpForm hμ 2)) (MixedWeakExtDeriv.of_single L
        (.of_contMDiffFormOn isOpen_univ (hα.contMDiffFormOn.of_le (by simp))))
    · simp only [inner_single, part_single] at h1
      have h2 : ∫ x, formInner ℝ (ω x) (mextDeriv I α x) ∂riemannianVolume I M = 0 := by
        simp only [formInner_real_eq_re (𝕜 := 𝕜)]
        rw [integral_re (hω.integrable_formInner 𝕜 (hα.mextDeriv.memLpForm hμ 2)), h1, map_zero]
      have h3 : ∀ x, formInner ℝ (mextDeriv I α x) (ω x) = formInner ℝ (ω x) (mextDeriv I α x) :=
        fun x => (formInner_conj_symm (𝕜 := ℝ) _ _).symm.trans (conj_trivial _)
      simp only [h3, h2, Pi.zero_apply, formInner_zero_right, integral_zero]
    · exact hasCompactSupport_single L hα.hasCompactFormSupport

/-! ### Exact forms -/

omit [CompleteSpace F] in
theorem locL2On_single_iff {U : Set M} {ω : Form I M F n} :
    LeanCore.LocL2On (riemannianVolume I M) U (single L ω) ↔
      LocMemLpFormOn I ω 2 (riemannianVolume I M) U := by
  constructor
  · intro h K hKU hK
    have h1 := memLpForm_part L (LeanCore.memLp_iff_N2.2 (h K hK hKU)) n
    rwa [part_single] at h1
  · intro h K hK hKU
    exact LeanCore.memLp_iff_N2.1 (memLp_single L (h K hKU hK))

omit [CompleteSpace F] in
theorem locL2On_iff {U : Set M} {u : M → MixedFibre (finrank ℝ E) F} :
    LeanCore.LocL2On (riemannianVolume I M) U u ↔
      ∀ n, LocMemLpFormOn I (part L u n) 2 (riemannianVolume I M) U := by
  constructor
  · exact fun h n K hKU hK => memLpForm_part L (LeanCore.memLp_iff_N2.2 (h K hK hKU)) n
  · intro h K hK hKU
    rw [← sum_single_part L u]
    exact LeanCore.memLp_iff_N2.1 (memLp_finsetSum' _ fun k _ => memLp_single L (h k K hKU hK))

theorem isD_sum {ι : Type*} (s : Finset ι) {U : Set M} (hU : IsOpen U)
    {u θ : ι → M → MixedFibre (finrank ℝ E) F}
    (h : ∀ i ∈ s, (mixedCalculus 𝕜 L).IsD U (u i) (θ i)) :
    (mixedCalculus 𝕜 L).IsD U (∑ i ∈ s, u i) (∑ i ∈ s, θ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (mixedCalculus 𝕜 L).zero hU
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (mixedCalculus 𝕜 L).add (h i (Finset.mem_insert_self i s))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

omit [T2Space M] [CompleteSpace F] in
/-- Exactness does not depend on the field of scalars. -/
theorem isExactOn_of_mem_locExact {U : Set M} {hU : IsOpen U} : ∀ {n : ℕ} {ω : Form I M F n},
    ω ∈ LpForm.locExact I F (riemannianVolume I M) 𝕜 hU n → IsExactOn U ω
  | 0, _, h => ⟨hU, h⟩
  | _ + 1, _, h => ⟨hU, h⟩

omit [CompleteSpace F] in
/-- A change on a null set does not matter for exactness. -/
theorem IsExactOn.congr_ae {U : Set M} : ∀ {n : ℕ} {ω η : Form I M F n}, IsExactOn U ω →
    (∀ᵐ x ∂riemannianVolume I M, x ∈ U → ω x = η x) → IsExactOn U η
  | 0, _, _, ⟨hU, h⟩, h' => ⟨hU, by
      filter_upwards [h, h'] with x h1 h2 hx
      rw [← h2 hx, h1 hx]⟩
  | _ + 1, _, _, ⟨hU, h1, v, h2, h3⟩, h' => ⟨hU, h1.congr_ae h', v, h2,
      h3.congr_ae (isLocallyHaarOn_riemannianVolume (I := I) (M := M)) (subset_univ U)
        (Eventually.of_forall fun _ _ => rfl) h'⟩

/-- **Exactness**, degree by degree. -/
theorem exactOn_iff {U : Set M} (hU : IsOpen U) {u : M → MixedFibre (finrank ℝ E) F}
    (hu : LeanCore.LocL2On (riemannianVolume I M) U u) :
    LeanCore.ExactOn (mixedCalculus 𝕜 L) U u ↔ ∀ n, IsExactOn U (part L u n) := by
  have hu' := (locL2On_iff L).1 hu
  constructor
  · rintro ⟨ζ, h1, h2⟩ (_ | n)
    · exact ⟨hU, h2.zero_part⟩
    · exact ⟨hU, hu' (n + 1), part L ζ n, (locL2On_iff L).1 h1 n, h2.deriv n⟩
  · intro h
    have key : ∀ k : ℕ, ∃ z, LeanCore.LocL2On (riemannianVolume I M) U z ∧
        (mixedCalculus 𝕜 L).IsD U z (single L (part L u k)) := by
      rintro (_ | k)
      · obtain ⟨_, h1⟩ := h 0
        obtain ⟨z, h2, h3⟩ := HasPrimitive.exists_mixed L hU (B := 0) (θ := part L u 0) h1
        exact ⟨z, fun K _ hKU => (LeanCore.N2_mono hKU z).trans_lt
          (h3.trans_lt ENNReal.zero_lt_top), h2⟩
      · obtain ⟨_, _, v, h1, h2⟩ := h (k + 1)
        exact ⟨single L v, (locL2On_single_iff L).2 h1, .of_single L h2⟩
    choose z h1 h2 using key
    refine ⟨∑ k ∈ Finset.range (finrank ℝ E + 1), z k, fun K hK hKU => ?_, ?_⟩
    · exact LeanCore.memLp_iff_N2.1 (memLp_finsetSum' _ fun k _ =>
        LeanCore.memLp_iff_N2.2 (h1 k K hK hKU))
    · have h3 := isD_sum 𝕜 L (Finset.range (finrank ℝ E + 1)) hU fun k _ => h2 k
      rwa [sum_single_part] at h3

/-- A function of degree `q` is exact if its part of degree `q` is exact. -/
theorem exactOn_of_hasDeg {U : Set M} {q : ℕ} {u : M → MixedFibre (finrank ℝ E) F}
    (hq : LeanCore.HasDeg (riemannianVolume I M) (degreePart (finrank ℝ E) F 𝕜) q u)
    (hu : LeanCore.LocL2On (riemannianVolume I M) U u) (h : IsExactOn U (part L u q)) :
    LeanCore.ExactOn (mixedCalculus 𝕜 L) U u := by
  obtain ⟨hU, h1⟩ := h
  refine (exactOn_iff 𝕜 L hU hu).2 fun n => ?_
  by_cases hn : n = q
  · subst hn; exact ⟨hU, h1⟩
  refine ⟨hU, LpForm.mem_locExact_of_ae_eq_zero (isLocallyHaarOn_riemannianVolume (I := I) (M := M))
    (subset_univ U) ?_⟩
  filter_upwards [(hasDeg_iff 𝕜 L).1 hq] with x hx _
  rw [part_congr L hx, part_single_of_ne L _ hn]
  rfl

/-- **Primitives with a bound**, degree by degree. -/
theorem exists_primitive_of_forall {U : Set M} (hU : IsOpen U) {u : M → MixedFibre (finrank ℝ E) F}
    {B : ℕ → ℝ≥0∞} (h : ∀ n, HasPrimitive U (B n) (part L u n)) :
    ∃ z, (mixedCalculus 𝕜 L).IsD U z u ∧ LeanCore.N2 (riemannianVolume I M) U z ≤
      ∑ k ∈ Finset.range (finrank ℝ E + 1), B k := by
  choose z h1 h2 using fun k => (h k).exists_mixed L hU
  refine ⟨∑ k ∈ Finset.range (finrank ℝ E + 1), z k, ?_, ?_⟩
  · have h3 := isD_sum 𝕜 L (Finset.range (finrank ℝ E + 1)) hU fun k _ => h1 k
    rwa [sum_single_part] at h3
  · exact (eLpNorm_sum_le (by norm_num)).trans (Finset.sum_le_sum fun k _ => h2 k)

/-! ### The decomposition of a closed form -/

/-- **de Rham, Kodaira**: a closed form in `L²` is the sum of a closed and coclosed form in `L²` and of a
limit of forms `du_k`, where the `u_k` have compact support. -/
theorem exists_decomposition {ζ : Form I M F n} (hζ : MemLpForm I ζ 2 (riemannianVolume I M))
    (hd : MHasWeakExtDeriv I univ ζ (0 : Form I M F (n + 1))) :
    ∃ h : Form I M F n, IsClosedCoclosed h ∧ MemLpForm I h 2 (riemannianVolume I M) ∧
      ∃ u du : ℕ → M → MixedFibre (finrank ℝ E) F,
        (∀ k, HasCompactSupport (u k) ∧ MemLp (u k) 2 (riemannianVolume I M) ∧
          MemLp (du k) 2 (riemannianVolume I M) ∧ (mixedCalculus 𝕜 L).IsD univ (u k) (du k)) ∧
        Tendsto (fun k => LeanCore.N2 (riemannianVolume I M) univ (single L ζ - single L h - du k)) atTop
          (𝓝 0) := by
  have hμ := isLocallyHaarOn_riemannianVolume (I := I) (M := M)
  rcases n with _ | n
  · refine ⟨ζ, hd, hζ, fun _ => 0, fun _ => 0, fun k => ⟨HasCompactSupport.zero, MemLp.zero, MemLp.zero,
      (mixedCalculus 𝕜 L).zero isOpen_univ⟩, ?_⟩
    simp only [sub_self, LeanCore.N2_zero]
    exact tendsto_const_nhds
  · obtain ⟨h, h1, α, hα, hlim⟩ := LpForm.exists_mem_closedCoclosed_isTestForm_seq (𝕜 := ℝ) hμ
      (z := hζ.toLp) ((LpForm.mem_ker_extDeriv_iff hμ).2 (hd.congr_ae hμ subset_rfl
        ((LpForm.coeFn_toLp hζ).mono fun x hx _ => hx.symm) (Eventually.of_forall fun _ _ => rfl)))
    refine ⟨h, (LpForm.mem_closedCoclosed_iff hμ).1 h1, h.memLpForm, fun k => single L (α k),
      fun k => single L (mextDeriv I (α k)), fun k => ⟨?_, memLp_single L ((hα k).memLpForm hμ 2),
        memLp_single L ((hα k).mextDeriv.memLpForm hμ 2), MixedWeakExtDeriv.of_single L
          (.of_contMDiffFormOn isOpen_univ ((hα k).contMDiffFormOn.of_le (by simp)))⟩, ?_⟩
    · exact hasCompactSupport_single L (hα k).hasCompactFormSupport
    · refine hlim.congr fun k => ?_
      have h2 : MemLpForm I (fun x => mextDeriv I (α k) x - (hζ.toLp - h) x) 2 (riemannianVolume I M) :=
        ((hα k).mextDeriv.memLpForm hμ 2).sub (LpForm.memLpForm _)
      rw [← eLpNorm_single L h2.aestronglyMeasurable, LeanCore.N2, Measure.restrict_univ,
        ← eLpNorm_neg]
      refine eLpNorm_congr_ae ?_
      filter_upwards [LpForm.coeFn_sub hζ.toLp h, LpForm.coeFn_toLp hζ] with x h3 h4
      have h5 : single L (ζ - (h : Form I M F (n + 1)) - mextDeriv I (α k)) x =
          single L ((0 : Form I M F (n + 1)) - fun x => mextDeriv I (α k) x - (hζ.toLp - h) x) x :=
        single_congr L (by simp only [Pi.sub_apply, Pi.zero_apply, h3, h4]; abel)
      rw [Pi.neg_apply, ← single_sub, ← single_sub, h5, single_sub, single_zero, Pi.sub_apply,
        Pi.zero_apply, zero_sub]

end LeanBridge
