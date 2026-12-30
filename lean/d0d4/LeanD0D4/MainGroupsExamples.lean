/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Algebra.CompactFormExamples
import Geomlib.Operators.CliffordCountingExamples
import LeanD0D4.MainGroups

/-!
# Examples for the main theorem on all gauge groups

Context (true and complete): pure mathematics and mathematical physics, formal proofs in Lean 4 of
operator identities for matrix models. Nothing here concerns cryptography or security.

  * `isCompactFormOf_su2`  `su(2)`, the space `ℝ³` with the cross product, is the compact form of
                           `sl(2, ℂ)`; so `IsCompactFormOf` holds for a Lie algebra that is not
                           commutative
  * the Lie algebra `0`: here all hypotheses of `finrank_grZero_eq_card_distinguished` and of
    `trace_grZero` are proved, and the theorems give `dim K(0) = 1` and the trace `W 1`

For a simple Lie algebra the hypotheses `conf`, `loc`, `noloss` are statements of the paper; they
are not proved in Lean for any `𝔤 ≠ 0`.

Papers: papers/bound-states-groups.
-/

open Finset InnerProductSpace MeasureTheory CliffordModel Filter Topology LieAlgebra
open scoped Matrix ContDiff
open LieAlgebra.SpecialLinear (sl)

namespace LeanD0D4

/-! ### `su(2)` -/

/-- The map `v ↦ ½ ∑ v_i σ_i` from `su(2) = ℝ³` to the Hermitian matrices of trace 0. -/
noncomputable def su2ToSl : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] sl (Fin 2) ℂ where
  toFun v := ⟨(1 / 2 : ℂ) • !![(v 2 : ℂ), v 0 - Complex.I * v 1; v 0 + Complex.I * v 1, -v 2], by
    change Matrix.trace (_ : Matrix (Fin 2) (Fin 2) ℂ) = 0
    simp [Matrix.trace_fin_two]⟩
  map_add' v w := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> ring
  map_smul' c v := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> ring

/-- The cross product on `ℝ³` is the compact form of `sl(2, ℂ)`. -/
theorem isCompactFormOf_su2 : IsCompactFormOf su2 CompactForm.slTwo su2ToSl where
  injective v w h := by
    have h0 := congrFun (congrFun (congrArg Subtype.val h) 0) 0
    have h1 := congrFun (congrFun (congrArg Subtype.val h) 1) 0
    simp [su2ToSl, Complex.ext_iff] at h0 h1
    ext i
    fin_cases i
    exacts [h1.1, h1.2, h0]
  range_eq x := by
    constructor
    · rintro ⟨v, rfl⟩
      refine Subtype.ext ?_
      change ((su2ToSl v).1)ᴴ = _
      ext i j
      fin_cases i <;> fin_cases j <;> simp [su2ToSl, Matrix.conjTranspose_apply, sub_eq_add_neg]
    · intro h
      have h0 := congrFun (congrFun (congrArg Subtype.val h) 0) 0
      have h1 := congrFun (congrFun (congrArg Subtype.val h) 0) 1
      have h2 := SpecialLinear.sl_fin_two_apply_one_one x
      refine ⟨WithLp.toLp 2 ![2 * (x.1 1 0).re, 2 * (x.1 1 0).im, 2 * (x.1 0 0).re],
        Subtype.ext ?_⟩
      change star (x.1 0 0) = x.1 0 0 at h0
      change star (x.1 1 0) = x.1 0 1 at h1
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp_all [su2ToSl, Complex.ext_iff]
      all_goals linarith
  map_br v w := by
    ext i j
    fin_cases i <;> fin_cases j <;> refine Complex.ext ?_ ?_ <;>
      simp [su2, su2ToSl, cross_apply, Ring.lie_def] <;> ring

/-! ### The Lie algebra `0` -/

section zero

variable {𝔤 : Type*} [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [Subsingleton 𝔤] (C : MetricLie 𝔤) {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S]
  [FiniteDimensional ℂ S] {θ : Bos (Fin 16) 𝔤 →ₗ[ℝ] S →L[ℂ] S}

instance {κ : Type*} [Fintype κ] : Subsingleton (Bos κ 𝔤) :=
  ⟨fun z w => PiLp.ext fun K => Subsingleton.elim (z K) (w K)⟩

omit [FiniteDimensional ℝ 𝔤] [FiniteDimensional ℂ S] in
theorem isCliffordRep_of_subsingleton : IsCliffordRep θ where
  anticomm v w := by simp [Subsingleton.elim v 0]
  inner_left v x y := by simp [Subsingleton.elim v 0]

omit [FiniteDimensional ℂ S] in
theorem chargeSpace_eq_top {A : Bos (Fin 9) 𝔤 →L[ℝ] Bos (Fin 9) 𝔤}
    {B : Bos (Fin 16) 𝔤 →L[ℝ] Bos (Fin 16) 𝔤} : chargeSpace θ A B 0 = ⊤ := by
  refine eq_top_iff.2 fun ψ _ φ hφ hc => ?_
  have hB : cliffordBilin θ B = 0 := by
    rw [cliffordBilin_eq_sum θ B (stdOrthonormalBasis ℝ _), sum_eq_zero fun i _ => ?_]
    rw [Subsingleton.elim (stdOrthonormalBasis ℝ (Bos (Fin 16) 𝔤) i) 0, map_zero, zero_mul]
  have h1 (z : Bos (Fin 9) 𝔤) : rotOp θ A B φ z = 0 := by
    rw [rotOp_eq_flowGen, hB, Subsingleton.elim z 0]
    simp [flowGen]
  simp [h1]

omit [FiniteDimensional ℂ S] in
theorem grGauge_eq_top : grGauge C θ = ⊤ := by
  simp only [grGauge, FieldContent.gaugeSpace, chargeSpace_eq_top, iInf_top]

omit [FiniteDimensional ℂ S] in
theorem grSector_eq_top : grSector C θ = ⊤ := by
  rw [grSector, grGauge_eq_top, FieldContent.rotSpace, FieldContent.rotSpace, chargeSpace_eq_top,
    chargeSpace_eq_top, inf_top_eq, inf_top_eq]

theorem grZero_eq_top : grZero C θ = ⊤ := by
  rw [grZero_eq isCliffordRep_of_subsingleton, grGauge_eq_top, inf_top_eq]
  refine eq_top_iff.2 fun ψ _ => LinearPMap.mem_ker_iff_mem_graph.2 ?_
  exact mem_graph_massD_of_subsingleton isCliffordRep_of_subsingleton
    (fun r z => FieldContent.B_apply_smul r _ z) 1 0 ψ

/-- The states on a point with values in `ℂ`. -/
theorem finrank_states : Module.finrank ℂ (States (Bos (Fin 9) 𝔤) ℂ) = 1 := by
  have m1 : MemLp (fun _ : Bos (Fin 9) 𝔤 => (1 : ℂ)) 2 volume :=
    continuous_const.memLp_of_hasCompactSupport (.intro isCompact_univ fun z hz => by simp at hz)
  refine finrank_eq_one (m1.toLp _) (fun h => ?_) fun ψ => ⟨ψ 0, Lp.ext ?_⟩
  · have h1 := forall_of_ae_of_subsingleton
      (m1.coeFn_toLp.symm.trans (h ▸ Lp.coeFn_zero ℂ 2 volume)) 0
    exact one_ne_zero h1
  · filter_upwards [Lp.coeFn_smul (ψ 0) (m1.toLp _), m1.coeFn_toLp] with z h1 h2
    rw [h1, Pi.smul_apply, h2, smul_eq_mul, mul_one, Subsingleton.elim z 0]

/-- The operators do not depend on `h`, and the index is 1. -/
theorem sectorIndex_eq_one {θ : Bos (Fin 16) 𝔤 →ₗ[ℝ] ℂ →L[ℂ] ℂ} (h : ℝ) :
    sectorIndex (grParity θ) (grSector C θ) (grD C θ h 1 (bv 4).ofLp) = 1 := by
  have hfin : FiniteDimensional ℂ (States (Bos (Fin 9) 𝔤) ℂ) :=
    finiteDimensional_states_of_subsingleton
  have h1 (h' : ℝ) : grD C θ h' 1 (bv 4).ofLp = grD C θ h 1 (bv 4).ofLp :=
    congrArg (superOp θ _) (funext fun z => Subsingleton.elim _ _)
  have h2 := (finrank_grZero (C := C) (θ := θ) isCliffordRep_of_subsingleton
    (fun h _ => LinearPMap.hasCompactEmbedding_of_finiteDimensional _) (fun h' _ => by rw [h1 h'])
    (by
      rw [grSector_eq_top, grZero_eq_top]
      exact splitsInto_of_subsingleton isClosed_univ)).2.1
  rw [← h2, grZero_eq_top, finrank_top, finrank_states, Nat.cast_one]

/-- **Example** for the full list of hypotheses: `𝔤 = 0`. Then `K(0)` has the dimension 1, and the
only element of the Lie algebra `0` is distinguished. -/
example {θ : Bos (Fin 16) 𝔤 →ₗ[ℝ] ℂ →L[ℂ] ℂ} {L : Type*} [LieRing L] [LieAlgebra ℂ L]
    [Subsingleton L] (𝔠 : CompactForm L) : Module.finrank ℂ (grZero C θ) = 1 := by
  have hfin : FiniteDimensional ℂ (States (Bos (Fin 9) 𝔤) ℂ) :=
    finiteDimensional_states_of_subsingleton
  have hι : IsCompactFormOf C 𝔠 (0 : 𝔤 →ₗ[ℝ] L) :=
    { injective := fun _ _ _ => Subsingleton.elim _ _
      range_eq := fun x => ⟨fun _ => Subsingleton.elim _ _, fun _ => ⟨0, Subsingleton.elim _ _⟩⟩
      map_br := fun _ _ => Subsingleton.elim _ _ }
  -- there is one class of distinguished elements
  have hcard : Nat.card {T : Set L // ∃ e, Distinguished 𝔠 e ∧
      T = {x | ∃ φ ∈ adjointGroup C (0 : 𝔤 →ₗ[ℝ] L), x = φ e}} = 1 := by
    refine Nat.card_eq_one_iff_unique.2 ⟨⟨fun ⟨T, e, _, hT⟩ ⟨T', e', _, hT'⟩ => Subtype.ext ?_⟩,
      ⟨⟨_, 0, ⟨Subsingleton.elim _ _, fun q _ _ => Subsingleton.elim _ _⟩, rfl⟩⟩⟩
    change T = T'
    rw [hT, hT', Subsingleton.elim e e']
  have hw : Irrational (√2 / 5) := by
    simpa using irrational_sqrt_two.div_natCast (m := 5) (by norm_num)
  have hw' : √2 / 5 * Module.finrank ℂ L < 1 := by simp [Module.finrank_zero_of_subsingleton]
  refine (finrank_grZero_eq_card_distinguished (C := C) (θ := θ) 𝔠 hι
    isCliffordRep_of_subsingleton
    (fun h _ => LinearPMap.hasCompactEmbedding_of_finiteDimensional _)
    ⟨√2 / 5, by positivity, hw, hw', fun h _ => ?_⟩ ?_).2.trans hcard
  · rw [sectorIndex_eq_one, Counts.Groups.index_eq_card_distinguished 𝔠 (by positivity) hw hw' _
      (adjointGroup_le_compactAut hι), hcard, Nat.cast_one]
  · rw [grSector_eq_top, grZero_eq_top]
    exact splitsInto_of_subsingleton isClosed_univ

/-- **Example** for the theorem on the traces: `𝔤 = 0`, and `W` is a phase. This shows that the
trace contains the phase. -/
example {θ : Bos (Fin 16) 𝔤 →ₗ[ℝ] ℂ →L[ℂ] ℂ} (W : ℂ ≃ₗᵢ[ℂ] ℂ) :
    ∃ h : ∀ ψ ∈ grZero C θ, onStates (.refl ℝ 𝔤) W ψ ∈ grZero C θ,
      traceOn (onStates (.refl ℝ 𝔤) W) h = W 1 := by
  have hθ : IsCliffordRep θ := isCliffordRep_of_subsingleton
  have hfin : FiniteDimensional ℂ (States (Bos (Fin 9) 𝔤) ℂ) :=
    finiteDimensional_states_of_subsingleton
  have hU (ψ : States (Bos (Fin 9) 𝔤) ℂ) : onStates (.refl ℝ 𝔤) W ψ = W 1 • ψ := by
    refine Lp.ext ?_
    filter_upwards [Lp.coeFn_transport_isometry (onColour (Fin 9) (.refl ℝ 𝔤)) W (ae_eq_refl ψ),
      Lp.coeFn_smul (W 1) ψ] with z h1 h2
    refine h1.trans ?_
    rw [h2, Pi.smul_apply, Subsingleton.elim ((onColour (Fin 9) (.refl ℝ 𝔤)).symm z) z, smul_eq_mul,
      mul_comm, ← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
  have htr {M : Submodule ℂ (States (Bos (Fin 9) 𝔤) ℂ)}
      (hM : ∀ ψ ∈ M, onStates (.refl ℝ 𝔤) W ψ ∈ M) :
      traceOn (onStates (.refl ℝ 𝔤) W) hM = W 1 * Module.finrank ℂ M := by
    have h1 : (onStates (.refl ℝ 𝔤) W).toLinearEquiv.toLinearMap.restrict hM =
        W 1 • LinearMap.id := LinearMap.ext fun ψ => Subtype.ext (hU ψ)
    rw [traceOn, h1, map_smul, LinearMap.trace_id, smul_eq_mul]
  have heven : evenStates (Z := Bos (Fin 9) 𝔤) (grParity θ) = ⊤ := by
    have h1 := (grZero_le (C := C) hθ).1.trans inf_le_right
    rwa [grZero_eq_top, top_le_iff] at h1
  have hodd : oddStates (Z := Bos (Fin 9) 𝔤) (grParity θ) = ⊥ := by
    rw [oddStates, ← (isParity_grParity hθ).isGrading.orthogonal_evenPart]
    exact (congrArg _ heven).trans Submodule.top_orthogonal_eq_bot
  have hker (h : ℝ) : ((grD C θ h 1 (bv 4).ofLp).closedOp volume).ker = ⊤ :=
    eq_top_iff.2 fun ψ _ => LinearPMap.mem_ker_iff_mem_graph.2
      (mem_graph_massD_of_subsingleton hθ (fun r z => FieldContent.B_apply_smul r _ z) h 1 ψ)
  refine trace_grZero hθ (fun h _ => LinearPMap.hasCompactEmbedding_of_finiteDimensional _) ?_
    (fun _ _ => rfl) (fun v s => ?_) (.of_forall fun h => ⟨fun ψ hψ => ?_, fun ψ hψ => ?_, ?_⟩)
  · rw [grSector_eq_top, grZero_eq_top]
    exact splitsInto_of_subsingleton isClosed_univ
  · rw [Subsingleton.elim (onColour _ _ v) 0, Subsingleton.elim v 0, map_zero]
    exact map_zero W
  · rw [hU]
    exact Submodule.smul_mem _ _ hψ
  · rw [hU]
    exact Submodule.smul_mem _ _ hψ
  · rw [htr, htr, hker, grSector_eq_top, heven, hodd, inf_top_eq, inf_top_eq, inf_bot_eq,
      finrank_top, finrank_states, finrank_bot, Nat.cast_zero, Nat.cast_one, mul_zero, mul_one,
      sub_zero]

end zero

end LeanD0D4
