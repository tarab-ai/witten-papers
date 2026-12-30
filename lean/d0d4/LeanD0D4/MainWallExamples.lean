/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Operators.CliffordCountingExamples
import LeanD0D4.MainWall

/-!
# The model at the end of the world for one D0-brane and `N_f = 1`

Context (true and complete): pure mathematics and mathematical physics, formal proofs in Lean 4 of
operator identities for matrix models. Nothing here concerns cryptography or security.

For `k = 1` there are no colours, the space of the bosons is a point, and there are only the two
fermions `χ`. The representation is `ℂ²` with `χ = σ₁/√2, σ₂/√2`, and the lift of the reflection is
`W = σ₃`. Here everything can be computed.

  * `isCliffordRep_exΘ`, `isLift_exW`  the hypotheses `hΘ` and `hW` of Theorem 1.1
  * `flavOp_exΘ`                       the generator of `so(2)` is `-σ₃/2`
  * `mem_wallZero_iff`                 `K(1, 1)` is the space of the states with the values
                                       `(s, 0)`
  * `isFlavourIrrep_ex`                `K(1, 1)` is a half-spinor of `so(2)`: one state, of charge
                                       `-½`, as Theorem 1.1 says. (With the lift `-W` it is
                                       the state of charge `½`; this is not proved here.)

  * `conf_ex`, `seq_ex`, `index_ex`    the hypotheses `conf`, `seq` and `index` of Theorem 1.1 for
                                       this model: `D_u = 0`, and the index is `dim K`

This tests the definitions `IsLift`, `wallZero`, `highest` and `IsFlavourIrrep`, the signs in them,
and the form of the three hypotheses for `k = 1`. In Theorem 1.1 they are statements for all `k`;
for `k ≥ 2` they are not proved here. The hypotheses `index'`, `grav` and `pairs` are for `N_f = 8`
only.

Paper: papers/e8-wall, Theorem 1.1 (b).
-/

open Finset InnerProductSpace MeasureTheory CliffordModel Filter Topology PauliString
open scoped Matrix ContDiff Kronecker
open ContinuousLinearMap (adjoint)

namespace LeanD0D4

/-- For `k = 1` there are no colours: antisymmetric and traceless symmetric `1 × 1` matrices
vanish. -/
instance subsingleton_wallU : Subsingleton (wallU 1) := by
  refine subsingleton_of_forall_eq 0 fun u => WithLp.ofLp_injective 2 (Prod.ext (SoAlg.ext ?_)
    (SymMat.ext ?_))
  · ext i j
    have h := congrFun (congrFun u.fst.transpose_mat 0) 0
    rw [Matrix.transpose_apply, Matrix.neg_apply] at h
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
    change u.fst.mat 0 0 = (0 : SoAlg 1).mat 0 0
    rw [map_zero, Matrix.zero_apply]
    linarith
  · ext i j
    have h : u.snd.mat.trace = 0 := u.snd.2.2
    rw [Matrix.trace_fin_one] at h
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
    refine h.trans ?_
    change _ = (0 : SymMat 1).mat 0 0
    rw [map_zero, Matrix.zero_apply]

instance (κ : Type*) [Fintype κ] : Subsingleton (Bos κ (wallU 1)) :=
  (WithLp.ofLp_injective 2).subsingleton

instance : Subsingleton (wallBos 1) := (wallF 1).bos.injective.subsingleton
instance : Subsingleton (wallFer 1) := (wallF 1).fer.injective.subsingleton

/-- The values of the states. -/
abbrev ExS := EuclideanSpace ℂ (Fin 2)

/-- The two fermions `χ` are `σ₁/√2` and `σ₂/√2`. -/
noncomputable def exΘ : WithLp 2 (wallFer 1 × Chi 1 1) →ₗ[ℝ] ExS →L[ℂ] ExS where
  toFun v := (v.snd (0, 0) / √2 : ℝ) • Matrix.toEuclideanCLM (𝕜 := ℂ) !![0, 1; 1, 0] +
    (v.snd (1, 0) / √2 : ℝ) • Matrix.toEuclideanCLM (𝕜 := ℂ) !![0, -Complex.I; Complex.I, 0]
  map_add' v w := by
    simp only [WithLp.add_snd, PiLp.add_apply, add_div, add_smul]
    abel
  map_smul' c v := by
    simp only [WithLp.smul_snd, PiLp.smul_apply, smul_eq_mul, mul_div_assoc, mul_smul, smul_add,
      RingHom.id_apply]

theorem exΘ_apply (v : WithLp 2 (wallFer 1 × Chi 1 1)) (s : ExS) : exΘ v s = WithLp.toLp 2
    ![((v.snd (0, 0) / √2 : ℝ) - (v.snd (1, 0) / √2 : ℝ) * Complex.I) * s 1,
      ((v.snd (0, 0) / √2 : ℝ) + (v.snd (1, 0) / √2 : ℝ) * Complex.I) * s 0] := by
  ext i
  fin_cases i <;> simp [exΘ, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring

theorem sqrt_two_inv : (√2 : ℂ)⁻¹ * (√2 : ℂ)⁻¹ = 1 / 2 := by
  rw [← mul_inv, one_div]
  exact congrArg _ (by exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2))

theorem isCliffordRep_exΘ : IsCliffordRep exΘ where
  anticomm v w := by
    have h2 := sqrt_two_inv
    have h3 : ⟪v, w⟫_ℝ = v.snd (0, 0) * w.snd (0, 0) + v.snd (1, 0) * w.snd (1, 0) := by
      have h4 : ⟪v.fst, w.fst⟫_ℝ = 0 := by rw [Subsingleton.elim v.fst 0, inner_zero_left]
      rw [WithLp.prod_inner_apply]
      change ⟪v.fst, w.fst⟫_ℝ + ⟪v.snd, w.snd⟫_ℝ = _
      rw [h4, zero_add, PiLp.inner_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
      simp [mul_comm]
    ext s i
    rw [h3]
    change exΘ v (exΘ w s) i + exΘ w (exΘ v s) i = _
    fin_cases i <;> simp [exΘ_apply, div_eq_mul_inv]
    · linear_combination (2 * s 0 * (v.snd (0, 0) * w.snd (0, 0) - v.snd (1, 0) * w.snd (1, 0) *
        Complex.I ^ 2)) * h2 - s 0 * v.snd (1, 0) * w.snd (1, 0) * Complex.I_sq
    · linear_combination (2 * s 1 * (v.snd (0, 0) * w.snd (0, 0) - v.snd (1, 0) * w.snd (1, 0) *
        Complex.I ^ 2)) * h2 - s 1 * v.snd (1, 0) * w.snd (1, 0) * Complex.I_sq
  inner_left v s t := by
    simp [exΘ_apply, PiLp.inner_apply, Fin.sum_univ_two]
    ring

/-- The lift of the reflection: `σ₃`. -/
noncomputable def exW : ExS ≃ₗᵢ[ℂ] ExS :=
  involution (Matrix.toEuclideanCLM (𝕜 := ℂ) !![1, 0; 0, -1])
    (fun s t => by simp [PiLp.inner_apply, Fin.sum_univ_two, Matrix.mulVec, dotProduct])
    fun s => by ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct]

theorem exW_apply (s : ExS) : exW s = WithLp.toLp 2 ![s 0, -s 1] := by
  change Matrix.toEuclideanCLM (𝕜 := ℂ) !![1, 0; 0, -1] s = _
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct]

theorem isLift_exW : IsLift exΘ exW where
  sq s := by ext i; fin_cases i <;> simp [exW_apply]
  lift_θ ψ s := by
    rw [Subsingleton.elim ψ 0, map_zero, map_zero]
    simp
  lift_χ c s := by
    have h (i : Fin (2 * 1)) : reflChi 1 1 c (i, 0) = -c (i, 0) := by
      change (Matrix.toEuclideanCLM (𝕜 := ℝ) ((1 : Matrix (Fin (2 * 1)) (Fin (2 * 1)) ℝ) ⊗ₖ
        reflMat 1) c) (i, 0) = _
      simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, reflMat,
        Matrix.one_apply]
    change exW (exΘ (WithLp.toLp 2 (0, c)) s) = exΘ (WithLp.toLp 2 (0, reflChi 1 1 c)) (exW s)
    rw [exΘ_apply, exΘ_apply, exW_apply, exW_apply]
    ext i
    fin_cases i <;> simp [h] <;> ring

theorem flavOp_exΘ (s : ExS) (l : Fin 1) :
    flavOp exΘ (flavE (flavIx l 0) (flavIx l 1)) s = (-1 / 2 : ℂ) • exW s := by
  have h2 := sqrt_two_inv
  rw [Subsingleton.elim l 0, flavOp_eq, _root_.smul_apply,
    cliffordBilin_apply _ _ (EuclideanSpace.basisFun _ ℝ), Fintype.sum_prod_type, Fin.sum_univ_two,
    Fin.sum_univ_one, Fin.sum_univ_one, EuclideanSpace.basisFun_apply,
    EuclideanSpace.basisFun_apply, exW_apply]
  have h (p q : Fin (2 * 1)) : flavMap 1 (flavE (flavIx (0 : Fin 1) 0) (flavIx 0 1))
      (EuclideanSpace.single (p, 0) 1) (q, 0) = flavE (flavIx (0 : Fin 1) 0) (flavIx 0 1) q p := by
    simp [flavMap, Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply]
  have h3 (c : Chi 1 1) (s : ExS) : wχ exΘ c s = WithLp.toLp 2
      ![((c (0, 0) / √2 : ℝ) - (c (1, 0) / √2 : ℝ) * Complex.I) * s 1,
        ((c (0, 0) / √2 : ℝ) + (c (1, 0) / √2 : ℝ) * Complex.I) * s 0] := exΘ_apply _ s
  have h4 : (flavIx (0 : Fin 1) 0 : Fin (2 * 1)) = 0 ∧
      (flavIx (0 : Fin 1) 1 : Fin (2 * 1)) = 1 := by decide
  rw [h4.1, h4.2] at h ⊢
  simp only [h3, h]
  ext i
  fin_cases i <;> simp [flavE, div_eq_mul_inv]
  · linear_combination (s 0 * Complex.I ^ 2) * h2 + s 0 / 2 * Complex.I_sq
  · linear_combination -(s 1 * Complex.I ^ 2) * h2 - s 1 / 2 * Complex.I_sq

/-- The supercharges of this model are zero. -/
theorem mem_ker_ex {h m : ℝ} {a : Fin 16 → ℝ} (ψ : States (wallBos 1) ExS) :
    ψ ∈ ((wD exΘ h m a).closedOp volume).ker :=
  LinearPMap.mem_ker_iff_mem_graph.2 (mem_graph_massD_of_subsingleton
    (isCliffordRep_wθ isCliffordRep_exΘ) (fun r z => FieldContent.B_apply_smul r _ z) _ _ ψ)

/-- The states in `K(1, 1)` have the values `(s, 0)`. -/
theorem mem_wallZero_iff {ψ : States (wallBos 1) ExS} :
    ψ ∈ wallZero exΘ exW ↔ ∀ z, ψ z 1 = 0 := by
  have h0 := Lp.coeFn_transport_isometry (reflBos 1) exW (ae_eq_refl ψ)
  constructor
  · rintro ⟨-, -, h⟩ z
    have h1 : Lp.transport volume (reflBos 1).toContinuousLinearEquiv exW ψ = ψ := h
    rw [h1] at h0
    have h2 : ψ z = exW (ψ ((reflBos 1).symm z)) := forall_of_ae_of_subsingleton h0 z
    rw [Subsingleton.elim ((reflBos 1).symm z) z, exW_apply] at h2
    have h3 : ψ z 1 = -ψ z 1 := by
      conv_lhs => rw [h2]
      simp
    linear_combination h3 / 2
  · intro h
    refine ⟨(Submodule.mem_iInf _).2 fun _ => mem_ker_ex ψ,
      (Submodule.mem_iInf _).2 fun T φ _ _ => ?_, ?_⟩
    · have hT : T = 0 := by
        have h1 := congrArg WithLp.fst (Subsingleton.elim (WithLp.toLp 2 (T, 0) : wallU 1) 0)
        exact h1
      have hB : sumMap ((wallF 1).onFer ((wallColour 1).tot.adAll (WithLp.toLp 2 (T, 0))))
          (chiMap 1 T) = 0 := by
        ext v : 1
        rw [sumMap_apply, hT]
        refine WithLp.ofLp_injective 2 (Prod.ext (Subsingleton.elim _ _) ?_)
        ext ⟨α, i⟩
        change chiMap 1 0 v.snd (α, i) = 0
        rw [chiMap_apply]
        simp
      have h1 (z : wallBos 1) : rotOp exΘ
          ((wallF 1).onBos ((wallColour 1).tot.adAll (WithLp.toLp 2 (T, 0))))
          (sumMap ((wallF 1).onFer ((wallColour 1).tot.adAll (WithLp.toLp 2 (T, 0))))
            (chiMap 1 T)) φ z = 0 := by
        rw [rotOp, hB, Subsingleton.elim ((wallF 1).onBos _ z) 0]
        simp
      simp only [h1, inner_zero_left, integral_zero, Complex.ofReal_zero, zero_mul]
    · change Lp.transport volume (reflBos 1).toContinuousLinearEquiv exW ψ = ψ
      refine Lp.ext (h0.trans (.of_forall fun z => ?_))
      change exW (ψ ((reflBos 1).symm z)) = ψ z
      rw [Subsingleton.elim ((reflBos 1).symm z) z, exW_apply]
      ext i
      fin_cases i
      · rfl
      · simp [h z]

theorem ex_valOp (ψ : States (wallBos 1) ExS) (z : wallBos 1) :
    valOp (wallBos 1) ExS (flavOp exΘ (flavE (flavIx (0 : Fin 1) 0) (flavIx 0 1))) ψ z =
      flavOp exΘ (flavE (flavIx (0 : Fin 1) 0) (flavIx 0 1)) (ψ z) :=
  forall_of_ae_of_subsingleton (coeFn_valOp _ ψ) z

theorem mem_highest_ex {ψ : States (wallBos 1) ExS} (h : ∀ z, ψ z 1 = 0) (l : Fin 1 → ℝ) :
    ψ ∈ highest exΘ l ↔ ∀ z, (-1 / 2 - l 0 : ℂ) * ψ z 0 = 0 := by
  rw [mem_highest_iff]
  constructor
  · rintro ⟨h1, -⟩ z
    have h2 := ex_valOp ψ z
    have h3 : ((l 0 : ℂ) • ψ : States (wallBos 1) ExS) z = (l 0 : ℂ) • ψ z :=
      forall_of_ae_of_subsingleton (Lp.coeFn_smul (l 0 : ℂ) ψ) z
    rw [h1 0, h3, flavOp_exΘ, exW_apply] at h2
    have h4 := congrArg (fun s : ExS => s 0) h2
    simp at h4
    rcases h4 with h4 | h4 <;> rw [h4] <;> ring
  · refine fun h1 => ⟨fun i => Lp.ext (.of_forall fun z => ?_), fun i j σ hij => ?_⟩
    · have h3 : ((l 0 : ℂ) • ψ : States (wallBos 1) ExS) z = (l 0 : ℂ) • ψ z :=
        forall_of_ae_of_subsingleton (Lp.coeFn_smul (l 0 : ℂ) ψ) z
      rw [Subsingleton.elim i 0, ex_valOp ψ z, h3, flavOp_exΘ, exW_apply]
      ext j
      fin_cases j
      · simp
        exact (mul_eq_zero.1 (h1 z)).imp (fun h4 => by linear_combination h4) id
      · simp [h z]
    · exact absurd hij (by simp [Subsingleton.elim i j])

/-- `K(1, 1)` is one state of charge `-1/2`. -/
theorem isFlavourIrrep_ex : IsFlavourIrrep exΘ (wallZero exΘ exW) (spinWt (-1)) := by
  have hm : MemLp (fun _ : wallBos 1 => (EuclideanSpace.single 0 1 : ExS)) 2 volume :=
    continuous_const.memLp_of_hasCompactSupport (.intro isCompact_univ fun z hz => by simp at hz)
  set ψ₀ : States (wallBos 1) ExS := hm.toLp _
  have h0 (z : wallBos 1) : ψ₀ z = EuclideanSpace.single 0 1 :=
    forall_of_ae_of_subsingleton hm.coeFn_toLp z
  have h1 : ∀ z, ψ₀ z 1 = 0 := fun z => by simp [h0]
  have hw : (spinWt (-1) : Fin 1 → ℝ) 0 = -1 / 2 := by simp [spinWt]
  refine isFlavourIrrep_wallZero isCliffordRep_exΘ isLift_exW ?_ fun l hl => ?_
  · refine finrank_eq_one_iff'.2 ⟨⟨ψ₀, mem_wallZero_iff.2 h1, (mem_highest_ex h1 _).2 fun z => ?_⟩,
      fun h => ?_, fun ψ => ⟨ψ.1 0 0, Subtype.ext (Lp.ext (.of_forall fun z => ?_))⟩⟩
    · rw [hw]
      push_cast
      ring
    · have h2 := forall_of_ae_of_subsingleton (Lp.coeFn_zero ExS 2 (volume : Measure (wallBos 1))) 0
      rw [← show ψ₀ = 0 from congrArg Subtype.val h, h0] at h2
      simpa using congrArg (fun s : ExS => s 0) h2
    · have h2 := forall_of_ae_of_subsingleton (Lp.coeFn_smul (ψ.1 0 0) ψ₀) z
      refine h2.trans ?_
      rw [Pi.smul_apply, h0, Subsingleton.elim z 0]
      ext i
      fin_cases i
      · simp
      · simp [mem_wallZero_iff.1 ψ.2.1 0]
  · refine (Submodule.eq_bot_iff _).2 fun ψ hψ => Lp.ext (.of_forall fun z => ?_)
    have h2 := mem_wallZero_iff.1 hψ.1
    have h3 := (mem_highest_ex h2 l).1 hψ.2 z
    have h4 : (-1 / 2 - l 0 : ℂ) ≠ 0 := fun h4 => hl (funext fun i => by
      rw [Subsingleton.elim i 0, hw]
      have h5 : ((-1 / 2 - l 0 : ℝ) : ℂ) = 0 := by push_cast; exact h4
      linarith [Complex.ofReal_eq_zero.1 h5])
    rw [forall_of_ae_of_subsingleton (Lp.coeFn_zero ExS 2 (volume : Measure (wallBos 1))) z]
    ext i
    fin_cases i
    · exact (mul_eq_zero.1 h3).resolve_left h4
    · exact h2 z

/-! ### The analytic hypotheses for this model -/

/-- All states in the sector `𝒫` have zero energy. -/
theorem wallSector_ex : wallSector exΘ exW 0 0 = wallZero exΘ exW :=
  le_antisymm (fun ψ hψ => ⟨(Submodule.mem_iInf _).2 fun _ => mem_ker_ex ψ, hψ.1.1⟩)
    ((wallZero_le isCliffordRep_exΘ).1.trans inf_le_left)

/-- The hypothesis `conf` of Theorem 1.1 for this model. -/
theorem conf_ex (q t h : ℝ) (_ : 0 < h) :
    CompactOn (wallSector exΘ exW q t) (wD exΘ h 1 (bv 4).ofLp) := by
  have : FiniteDimensional ℂ (States (wallBos 1) ExS) := finiteDimensional_states_of_subsingleton
  exact LinearPMap.hasCompactEmbedding_of_finiteDimensional _

/-- The hypothesis `seq` of Theorem 1.1 for this model. -/
theorem seq_ex (l : Fin 1 → ℝ) :
    SplitsInto (V := EuclideanSpace ℂ (Fin 0)) (fun h => wD exΘ h 1 (bv 4).ofLp)
      (wallSector exΘ exW 0 0 ⊓ highest exΘ l) (wallZero exΘ exW ⊓ highest exΘ l) 0 := by
  rw [← wallSector_ex]
  exact splitsInto_of_subsingleton ((isSector_wallSector isCliffordRep_exΘ isLift_exW 0 0).inf
    (isSector_highest isCliffordRep_exΘ l)).isClosed

/-- The hypothesis `index` of Theorem 1.1 for this model, with the signs `s = 1` and `e = -1`. -/
theorem index_ex : ∃ s e : ℤ, (s = 1 ∨ s = -1) ∧ (e = 1 ∨ e = -1) ∧
    ∀ (l : Fin 1 → ℝ) (h : ℝ), 0 < h →
      sectorIndex (wallParity exΘ) (wallSector exΘ exW 0 0 ⊓ highest exΘ l)
        (wD exΘ h 1 (bv 4).ofLp) =
          s * (table 1 e l - if 1 = 8 ∧ Even 1 ∧ l = 0 then ((1 : ℕ) : ℤ) / 2 - 1 else 0) := by
  refine ⟨1, -1, .inl rfl, .inr rfl, fun l h _ => ?_⟩
  -- the supercharge does not depend on `h`
  have h1 (h' : ℝ) : wD exΘ h' 1 (bv 4).ofLp = wD exΘ h 1 (bv 4).ofLp :=
    congrArg (superOp (wθ exΘ) _) (funext fun z => Subsingleton.elim _ _)
  have h2 := (finrank_of_split isCliffordRep_exΘ isLift_exW conf_ex
    (fun h' _ => congrArg _ (h1 h')) (seq_ex l)).2
  rw [← h2]
  by_cases hl : l = spinWt (-1)
  · have h3 := isFlavourIrrep_ex.finrank_highest
    rw [← hl] at h3
    simp [h3, table, hl]
  · rw [isFlavourIrrep_ex.highest_eq_bot l hl]
    simp [table, hl]

end LeanD0D4
