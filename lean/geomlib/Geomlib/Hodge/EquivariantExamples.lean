/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Hodge.CompleteExamples
import Geomlib.Hodge.EquivariantHodge
import Geomlib.Hodge.FiniteTypeExamples
import Geomlib.Hodge.MiddleDegree
import Geomlib.Hodge.RiemannSurfaceExamples

/-!
# Equivariant forms: examples

* **The torus with the exchange of the two factors**, an action of the group `{1, -1}`. In `H¹` the
  invariant part and the part of the sign character have both dimension 1
  (`HodgeExamples.finrank_equivariantPart_torus`): `dθ₁ + dθ₂` is in the first and `dθ₁ - dθ₂` in
  the second (`HodgeExamples.classFst_add_sub_classSnd`). The same for the harmonic forms:
  `HodgeExamples.finrank_harmonic_invariants_torus`. The harmonic part of a form `u` in `L²` with
  `swap^* u = -u` is a multiple of `dθ₁ - dθ₂`
  (`HodgeExamples.exists_starProjection_eq_smul_torus`).
* **The circle with a group of rotations** and a character `χ`. The equivariant part of the
  cohomology is everything for `χ = 1` and zero for `χ ≠ 1`, in every degree
  (`HodgeExamples.equivariantPart_circle_eq_top`, `HodgeExamples.equivariantPart_circle_eq_bot`). So
  for `χ ≠ 1` every equivariant form of degree 1 is `dg` with an equivariant function `g`
  (`HodgeExamples.exists_equivariant_primitive_circle`). In `L²` this holds also for an infinite
  group (`HodgeExamples.exists_mem_invariants_extDeriv_circle`, with
  `HodgeExamples.exists_mem_invariants_ne_zero_circle`), and for a finite group there is a bound for
  `g` (`HodgeExamples.exists_mem_invariants_norm_le_circle`).
* **Euclidean spaces with `x ↦ -x`.** Poincaré's inequality on a ball holds for odd functions, and
  no constant has to be subtracted (`HodgeExamples.exists_eLpNorm_le_of_odd`). The angular form on
  the punctured plane is invariant and is detected by an invariant form with compact support
  (`HodgeExamples.exists_invariant_integral_angularField_ne_zero`).
* **The rotations of the plane**: `dz` belongs to the character `γ ↦ γ`, and `dz̄` does not, it
  belongs to `γ ↦ γ⁻¹` (`HodgeExamples.isEquivariantFormOn_dz`,
  `HodgeExamples.not_isEquivariantFormOn_dzbar`). This shows the direction of the action.
-/

open Set Filter MeasureTheory Module Bundle Metric
open scoped Manifold Topology ManifoldOrientation NNReal
open FormExamples MetricExamples DeRhamCohomologyOn RiemannSurface

local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)
local notation "𝓣" => ModelWithCorners.prod (𝓡 1) (𝓡 1)
local notation "μ𝓣" => riemannianVolume 𝓣 (Circle × Circle)

namespace HodgeExamples

/-- The character `ε ↦ ε` of the group `{1, -1}`. -/
def signCharacter : ℤˣ →* ℝ := (Int.castRingHom ℝ).toMonoidHom.comp (Units.coeHom ℤ)

@[simp]
theorem signCharacter_neg_one : signCharacter (-1) = -1 := by simp [signCharacter]

/-! ### The torus with the exchange of the factors -/

section torus

/-- **The exchange of the two factors of the torus** `S¹ × S¹`, as an action of the group
`{1, -1}`. -/
@[instance_reducible]
def exchangeAction : MulAction ℤˣ (Circle × Circle) where
  smul ε z := if ε = 1 then z else z.swap
  one_smul _ := ite_eq_left rfl
  mul_smul ε ε' z := by
    change (if ε * ε' = 1 then z else z.swap) =
      if ε = 1 then (if ε' = 1 then z else z.swap) else (if ε' = 1 then z else z.swap).swap
    rcases Int.units_eq_one_or ε with rfl | rfl <;> rcases Int.units_eq_one_or ε' with rfl | rfl <;>
      simp

attribute [local instance] exchangeAction

theorem neg_one_smul_torus (z : Circle × Circle) : (-1 : ℤˣ) • z = z.swap :=
  ite_eq_right (by decide)

theorem contMDiff_swap_torus : ContMDiff 𝓣 𝓣 ∞ (Prod.swap : Circle × Circle → Circle × Circle) :=
  contMDiff_snd.prodMk contMDiff_fst

local instance : ContMDiffConstSMul 𝓣 ∞ ℤˣ (Circle × Circle) where
  contMDiff_const_smul ε := by
    rcases Int.units_eq_one_or ε with rfl | rfl
    · exact contMDiff_id.congr fun z => one_smul ℤˣ z
    · exact contMDiff_swap_torus.congr neg_one_smul_torus

/-- The derivative of the inclusion of the torus in `ℂ × ℂ`. -/
private noncomputable def torusDeriv (z : Circle × Circle) :
    TangentSpace 𝓣 z →L[ℝ] WithLp 2 (ℂ × ℂ) := mfderiv 𝓣 𝓘(ℝ, WithLp 2 (ℂ × ℂ)) torusMap z

/-- The exchange of the factors is an isometry of the flat torus. -/
theorem norm_mfderiv_swap_torus (z : Circle × Circle) (v : TangentSpace 𝓣 z) :
    ‖mfderiv 𝓣 𝓣 Prod.swap z v‖ = ‖v‖ := by
  have h0 (z : Circle × Circle) (v : TangentSpace 𝓣 z) : ‖torusDeriv z v‖ = ‖v‖ := by
    rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner]
    rfl
  have h1 (z : Circle × Circle) : HasMFDerivAt 𝓣 𝓘(ℝ, WithLp 2 (ℂ × ℂ)) torusMap z (torusDeriv z) :=
    ((contMDiff_torusMap z).mdifferentiableAt (n := ∞) (by simp)).hasMFDerivAt
  let L : WithLp 2 (ℂ × ℂ) →L[ℝ] WithLp 2 (ℂ × ℂ) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℂ ℂ).symm.toContinuousLinearMap ∘L
      (ContinuousLinearMap.snd ℝ ℂ ℂ).prod (ContinuousLinearMap.fst ℝ ℂ ℂ) ∘L
        (WithLp.prodContinuousLinearEquiv 2 ℝ ℂ ℂ).toContinuousLinearMap
  have hL (w : WithLp 2 (ℂ × ℂ)) : ‖L w‖ = ‖w‖ := by
    rw [WithLp.prod_norm_eq_of_L2, WithLp.prod_norm_eq_of_L2, add_comm]
    rfl
  have h2 := (h1 z.swap).comp z ((contMDiff_swap_torus z).mdifferentiableAt (n := ∞)
    (by simp)).hasMFDerivAt
  have h3 : HasMFDerivAt 𝓣 𝓘(ℝ, WithLp 2 (ℂ × ℂ)) (torusMap ∘ Prod.swap) z _ :=
    L.hasMFDerivAt.comp z (h1 z)
  have h4 : torusDeriv z.swap (mfderiv 𝓣 𝓣 Prod.swap z v) = L (torusDeriv z v) :=
    DFunLike.congr_fun (hasMFDerivAt_unique h2 h3) v
  exact (h0 _ _).symm.trans ((congrArg norm h4).trans ((hL _).trans (h0 z v)))

theorem isIsometricAction_exchange {χ : ℤˣ →* ℝ} (hχ : ∀ ε, ‖χ ε‖ = 1) :
    IsIsometricAction 𝓣 μ𝓣 (scalarRepresentation ℝ χ) := by
  refine .of_riemannianVolume (fun ε z v => ?_) fun ε a => ?_
  · rcases Int.units_eq_one_or ε with rfl | rfl
    · have h1 : (fun z : Circle × Circle => (1 : ℤˣ) • z) = id := funext fun z => one_smul ℤˣ z
      rw [h1]
      exact congrArg norm (DFunLike.congr_fun (mfderiv_id (I := 𝓣) (x := z)) v)
    · have h1 : (fun z : Circle × Circle => (-1 : ℤˣ) • z) = Prod.swap :=
        funext neg_one_smul_torus
      rw [h1]
      exact norm_mfderiv_swap_torus z v
  · rw [scalarRepresentation_apply, norm_smul, hχ, one_mul]

/-- The class of `dθ₁` in the cohomology of the torus. -/
noncomputable def classFst : DeRhamCohomology 𝓣 (Circle × Circle) ℝ 1 ℝ :=
  .of ℝ (contMDiffFormOn_angleForm contMDiff_fst) (mextDeriv_angleForm_eq_zero contMDiff_fst)

/-- The class of `dθ₂` in the cohomology of the torus. -/
noncomputable def classSnd : DeRhamCohomology 𝓣 (Circle × Circle) ℝ 1 ℝ :=
  .of ℝ (contMDiffFormOn_angleForm contMDiff_snd) (mextDeriv_angleForm_eq_zero contMDiff_snd)

/-- The exchange of the factors maps the class of `dθ₁` to the class of `dθ₂`, and the class of
`dθ₂` to the class of `dθ₁`. -/
theorem map_swap_torus : DeRhamCohomology.map contMDiff_swap_torus classFst = classSnd ∧
    DeRhamCohomology.map contMDiff_swap_torus classSnd = classFst := by
  have h1 : classFst = DeRhamCohomology.map contMDiff_fst
      (.of ℝ contMDiffFormOn_circleForm mextDeriv_circleForm_eq_zero) := by
    rw [DeRhamCohomology.map_of]
    rfl
  have h2 : classSnd = DeRhamCohomology.map contMDiff_snd
      (.of ℝ contMDiffFormOn_circleForm mextDeriv_circleForm_eq_zero) := by
    rw [DeRhamCohomology.map_of]
    rfl
  rw [h1, h2, ← DeRhamCohomology.map_comp, ← DeRhamCohomology.map_comp]
  exact ⟨rfl, rfl⟩

theorem twistedMap_torus (χ : ℤˣ →* ℝ) (c : DeRhamCohomology 𝓣 (Circle × Circle) ℝ 1 ℝ) :
    twistedMap (scalarRepresentation ℝ χ) (γ := 1) (mapsTo_univ _ univ) c = c ∧
    twistedMap (scalarRepresentation ℝ χ) (γ := -1) (mapsTo_univ _ univ) c =
      χ (-1) • DeRhamCohomology.map contMDiff_swap_torus c := by
  constructor
  · obtain ⟨ω, rfl⟩ := mk_surjective c
    exact congrArg DeRhamCohomologyOn.mk (Subtype.ext twistedPullback_one)
  · rw [twistedMap_scalarRepresentation, inv_neg_one]
    congr 1

/-- The classes of `dθ₁` and `dθ₂` are a basis of `H¹` of the torus. -/
noncomputable def basisTorus : Basis (Fin 2) ℝ (DeRhamCohomology 𝓣 (Circle × Circle) ℝ 1 ℝ) :=
  basisOfLinearIndependentOfCardEqFinrank linearIndependent_torus
    (by rw [finrank_deRham_torus_one, Fintype.card_fin])

theorem basisTorus_zero : basisTorus 0 = classFst := by
  rw [basisTorus, coe_basisOfLinearIndependentOfCardEqFinrank]
  rfl

theorem basisTorus_one : basisTorus 1 = classSnd := by
  rw [basisTorus, coe_basisOfLinearIndependentOfCardEqFinrank]
  rfl

/-- **The invariant part and the sign part of `H¹` of the torus.** The group `{1, -1}` acts by the
exchange of the factors. For the trivial character and for the sign character the equivariant part
of `H¹` has dimension 1: the trace of `1` is 2, and the trace of the exchange is 0. -/
theorem finrank_equivariantPart_torus (χ : ℤˣ →* ℝ) :
    finrank ℝ (equivariantPart 𝓣 1 isOpen_univ (scalarRepresentation ℝ χ)
      fun ε : ℤˣ => mapsTo_univ (fun z : Circle × Circle => ε • z) univ) = 1 := by
  have := DeRhamCohomology.finiteDimensional 𝓣 (Circle × Circle) ℝ 1 ℝ
  have h1 : LinearMap.trace ℝ (DeRhamCohomology 𝓣 (Circle × Circle) ℝ 1 ℝ)
      (twistedMap (scalarRepresentation ℝ χ) (γ := 1) (mapsTo_univ _ univ)) = 2 := by
    rw [show twistedMap (scalarRepresentation ℝ χ) (γ := 1) (mapsTo_univ _ univ) = LinearMap.id from
      LinearMap.ext fun c => (twistedMap_torus χ c).1, LinearMap.trace_id, finrank_deRham_torus_one]
    norm_num
  have h2 : LinearMap.trace ℝ (DeRhamCohomology 𝓣 (Circle × Circle) ℝ 1 ℝ)
      (twistedMap (scalarRepresentation ℝ χ) (γ := -1) (mapsTo_univ _ univ)) = 0 := by
    rw [LinearMap.trace_eq_matrix_trace ℝ basisTorus, Matrix.trace_fin_two,
      LinearMap.toMatrix_apply, LinearMap.toMatrix_apply, (twistedMap_torus χ _).2,
      (twistedMap_torus χ _).2, basisTorus_zero, basisTorus_one, map_swap_torus.1,
      map_swap_torus.2, ← basisTorus_zero, ← basisTorus_one]
    simp
  have h3 := finrank_equivariantPart (I := 𝓣) (n := 1) (hO := isOpen_univ)
    (τ := scalarRepresentation ℝ χ)
    (hΓ := fun ε : ℤˣ => mapsTo_univ (fun z : Circle × Circle => ε • z) univ)
  rw [show (Finset.univ : Finset ℤˣ) = {1, -1} from rfl, Finset.sum_pair (by decide), h1, h2] at h3
  norm_num at h3
  exact_mod_cast h3

/-- **The class of `dθ₁ + dθ₂` is invariant, and the class of `dθ₁ - dθ₂` is in the sign part.**
Both are not zero. -/
theorem classFst_add_sub_classSnd :
    (classFst + classSnd ∈ equivariantPart 𝓣 1 isOpen_univ (scalarRepresentation ℝ (1 : ℤˣ →* ℝ))
      (fun ε : ℤˣ => mapsTo_univ (fun z : Circle × Circle => ε • z) univ) ∧
        classFst + classSnd ≠ 0) ∧
    classFst - classSnd ∈ equivariantPart 𝓣 1 isOpen_univ (scalarRepresentation ℝ signCharacter)
      (fun ε : ℤˣ => mapsTo_univ (fun z : Circle × Circle => ε • z) univ) ∧
        classFst - classSnd ≠ 0 := by
  have h1 (a : ℝ) (h : classFst + a • classSnd = 0) : False := by
    have h2 := (LinearIndependent.pair_iff.1 linearIndependent_torus) 1 a (by
      rw [one_smul]
      exact h)
    exact one_ne_zero h2.1
  refine ⟨⟨mem_equivariantPart_iff.2 fun ε => ?_, fun h => h1 1 (by rw [one_smul, h])⟩,
    mem_equivariantPart_iff.2 fun ε => ?_, fun h => h1 (-1) (by
      rw [neg_one_smul, ← sub_eq_add_neg, h])⟩
  · rcases Int.units_eq_one_or ε with rfl | rfl
    · exact (twistedMap_torus 1 _).1
    · rw [(twistedMap_torus 1 _).2, map_add, map_swap_torus.1, map_swap_torus.2,
        MonoidHom.one_apply, one_smul, add_comm]
  · rcases Int.units_eq_one_or ε with rfl | rfl
    · exact (twistedMap_torus _ _).1
    · rw [(twistedMap_torus _ _).2, map_sub, map_swap_torus.1, map_swap_torus.2,
        signCharacter_neg_one, neg_one_smul, neg_sub]

/-- The cohomology of the forms `ω` on the torus with `swap^* ω = -ω` has dimension 1 in degree 1:
closed forms of this kind modulo the forms `dβ`. -/
example : finrank ℝ (↥(closedForms 𝓣 ℝ 1 ℝ isOpen_univ ⊓
    equivariantForms 𝓣 1 univ (scalarRepresentation ℝ signCharacter)) ⧸
      (exactForms 𝓣 ℝ ℝ (isOpen_univ (X := Circle × Circle)) 1).comap (Submodule.subtype _)) = 1 :=
  (equivariantFormsEquiv 𝓣 1 isOpen_univ _ fun _ => mapsTo_univ _ _).finrank_eq.trans
    (finrank_equivariantPart_torus signCharacter)

theorem norm_signCharacter (ε : ℤˣ) : ‖signCharacter ε‖ = 1 := by
  rcases Int.units_eq_one_or ε with rfl | rfl <;> simp

/-- **The harmonic 1-forms `h` on the torus with `swap^* h = -h` have dimension 1**, and so do those
with `swap^* h = h`. -/
theorem finrank_harmonic_invariants_torus {χ : ℤˣ →* ℝ} (hχ : ∀ ε, ‖χ ε‖ = 1) :
    finrank ℝ ↥(LpForm.harmonic 𝓣 ℝ μ𝓣 univ ℝ 1 ⊓ (isIsometricAction_exchange hχ).invariants 2 1) =
      1 :=
  ((isIsometricAction_exchange hχ).equivariantPartEquivHarmonic isLocallyHaarOn_riemannianVolume
    1).finrank_eq.symm.trans (finrank_equivariantPart_torus χ)

/-- The harmonic form `dθ₁ - dθ₂` spans the space of the harmonic 1-forms `h` with `swap^* h = -h`.
So the harmonic part of a form `u` in `L²` with `swap^* u = -u` is a multiple of it. -/
theorem exists_starProjection_eq_smul_torus {u : LpForm 𝓣 ℝ 1 2 μ𝓣}
    (hu : u ∈ (isIsometricAction_exchange norm_signCharacter).invariants 2 1) :
    ∃ a : ℝ, (LpForm.harmonic 𝓣 ℝ μ𝓣 univ ℝ 1).starProjection u =
      a • ((memLpForm_angleForm contMDiff_fst).toLp -
        (memLpForm_angleForm contMDiff_snd).toLp) := by
  have hμ : IsLocallyHaarOn 𝓣 univ μ𝓣 := isLocallyHaarOn_riemannianVolume
  set h := isIsometricAction_exchange norm_signCharacter
  -- `dθ₁ - dθ₂` is the harmonic form of a class in the sign part
  obtain ⟨-, h1, h2⟩ := classFst_add_sub_classSnd
  let w := h.equivariantPartEquivHarmonic hμ 1 ⟨_, h1⟩
  have hw : (w : LpForm 𝓣 ℝ 1 2 μ𝓣) =
      (memLpForm_angleForm contMDiff_fst).toLp - (memLpForm_angleForm contMDiff_snd).toLp := by
    obtain ⟨h3, h4⟩ := angleForm_mem_ker_hodgeLaplacian
    rw [LpForm.ker_hodgeLaplacian hμ] at h3 h4
    refine (h.coe_equivariantPartEquivHarmonic_apply hμ _).trans ((congrArg Subtype.val
      ((DeRhamCohomology.equivHarmonic ℝ 1 ℝ hμ).toLinearMap.map_sub classFst classSnd)).trans ?_)
    exact congrArg₂ (· - ·)
      (congrArg Subtype.val (DeRhamCohomology.equivHarmonic_of hμ _ _
        (memLpForm_angleForm contMDiff_fst) h3))
      (congrArg Subtype.val (DeRhamCohomology.equivHarmonic_of hμ _ _
        (memLpForm_angleForm contMDiff_snd) h4))
  have hw0 : w ≠ 0 := fun h0 => h2 (congrArg Subtype.val
    ((LinearEquiv.map_eq_zero_iff _).1 h0))
  -- the harmonic part of `u`
  have h5 : (LpForm.harmonic 𝓣 ℝ μ𝓣 univ ℝ 1).starProjection u ∈
      LpForm.harmonic 𝓣 ℝ μ𝓣 univ ℝ 1 ⊓ h.invariants 2 1 := by
    refine ⟨Submodule.starProjection_apply_mem _ u, h.mem_invariants_iff.2 fun ε => ?_⟩
    rw [← h.starProjection_harmonic_lp hμ (fun _ => mapsTo_univ _ _), h.mem_invariants_iff.1 hu]
  obtain ⟨a, ha⟩ := (finrank_eq_one_iff_of_ne_zero' w hw0).1
    (finrank_harmonic_invariants_torus norm_signCharacter) ⟨_, h5⟩
  exact ⟨a, by rw [← hw]; exact (congrArg Subtype.val ha).symm⟩

/-- Every form `u` in `L²` on the torus with `swap^* u = -u` is `a + dx + δy`, where the forms `a`,
`x` and `y` have the same property and `a` is in the space of dimension 1 of the harmonic forms with
this property. -/
example {u : LpForm 𝓣 ℝ 1 2 μ𝓣}
    (hu : u ∈ (isIsometricAction_exchange norm_signCharacter).invariants 2 1) :
    ∃ a ∈ LpForm.harmonic 𝓣 ℝ μ𝓣 univ ℝ 1 ⊓
        (isIsometricAction_exchange norm_signCharacter).invariants 2 1,
      ∃ x ∈ (isIsometricAction_exchange norm_signCharacter).invariants 2 0,
      ∃ y ∈ (isIsometricAction_exchange norm_signCharacter).invariants 2 2,
      ∃ v w : LpForm 𝓣 ℝ 1 2 μ𝓣, (x, v) ∈ (LpForm.extDeriv 𝓣 ℝ 0 2 μ𝓣 univ ℝ).graph ∧
        (y, w) ∈ (LpForm.codiff 𝓣 ℝ 1 μ𝓣 univ ℝ).graph ∧ u = a + v + w := by
  obtain ⟨a, h1, h2, h3⟩ := (isIsometricAction_exchange norm_signCharacter
    ).exists_harmonic_add_extDeriv_add_codiff isLocallyHaarOn_riemannianVolume hu
  exact ⟨a, ⟨h1, h2⟩, h3⟩

end torus

/-! ### The circle with a group of rotations -/

section circle

variable (Γ : Subgroup Circle)

local instance : ContMDiffConstSMul (𝓡 1) ∞ Γ Circle where
  contMDiff_const_smul γ := (contMDiff_const (c := (γ : Circle))).mul contMDiff_id

variable {Γ} {k : ℕ}

/-- The rotations act trivially on the cohomology of the circle, since they are homotopic to the
identity. -/
theorem map_rotation_circle {f : Circle → Circle} (hf : ContMDiff (𝓡 1) (𝓡 1) ∞ f) {a : Circle}
    (h : ∀ z, f z = a * z) (c : DeRhamCohomology (𝓡 1) Circle ℂ k ℂ) :
    DeRhamCohomology.map hf c = c := by
  have h1 : SmoothHomotopicOn (𝓡 1) (𝓡 1) id f univ univ :=
    (SmoothHomotopicOn.of_contMDiff (Φ := fun p : ℝ × Circle =>
      rotation (p.1 * Complex.arg a, p.2)) (contMDiff_rotation.comp
        ((contMDiff_fst.mul contMDiff_const).prodMk contMDiff_snd))).congr
          (fun z _ => by simp [rotation]) fun z _ => by simp [rotation, h]
  exact (map_eq_of_smoothHomotopicOn h1 contMDiffOn_id (mapsTo_univ _ _) hf.contMDiffOn
    (mapsTo_univ _ _) c).symm.trans (map_id c)

/-- A group `Γ` of rotations acts on the cohomology of the circle with values in the character `χ`
by the numbers `χ(γ)⁻¹`. -/
theorem twistedMap_circle (χ : Γ →* ℂ) (γ : Γ) (c : DeRhamCohomology (𝓡 1) Circle ℂ k ℂ) :
    twistedMap (scalarRepresentation ℂ χ) (γ := γ) (mapsTo_univ _ univ) c = χ γ⁻¹ • c := by
  rw [twistedMap_scalarRepresentation]
  exact congrArg (χ γ⁻¹ • ·)
    (map_rotation_circle (Diffeomorph.constSMul (𝓡 1) γ).contMDiff (fun _ => rfl) c)

/-- **For a character `χ ≠ 1` of a group of rotations the equivariant part of the cohomology of the
circle is zero**, in every degree. For a finite group this is the cohomology of the quotient, again
a circle, with values in a flat line bundle that is not trivial. -/
theorem equivariantPart_circle_eq_bot {χ : Γ →* ℂ} (hχ : χ ≠ 1) :
    equivariantPart (𝓡 1) k isOpen_univ (scalarRepresentation ℂ χ)
      (fun γ : Γ => mapsTo_univ (fun z : Circle => γ • z) univ) = ⊥ := by
  obtain ⟨γ, hγ⟩ := DFunLike.ne_iff.1 hχ
  refine (Submodule.eq_bot_iff _).2 fun c hc => ?_
  have h1 := mem_equivariantPart_iff.1 hc γ⁻¹
  rw [twistedMap_circle, inv_inv] at h1
  have h2 : (χ γ - 1) • c = 0 := by rw [sub_smul, h1, one_smul, sub_self]
  exact (smul_eq_zero.1 h2).resolve_left (sub_ne_zero.2 hγ)

/-- For the trivial character the equivariant part is the complete cohomology. In degree 1 it has
dimension 1. -/
theorem equivariantPart_circle_eq_top :
    equivariantPart (𝓡 1) k isOpen_univ (scalarRepresentation ℂ (1 : Γ →* ℂ))
      (fun γ : Γ => mapsTo_univ (fun z : Circle => γ • z) univ) = ⊤ :=
  (Submodule.eq_top_iff').2 fun c => mem_equivariantPart_iff.2 fun γ => by
    rw [twistedMap_circle, MonoidHom.one_apply, one_smul]

example : finrank ℂ (equivariantPart (𝓡 1) 1 isOpen_univ (scalarRepresentation ℂ (1 : Γ →* ℂ))
    (fun γ : Γ => mapsTo_univ (fun z : Circle => γ • z) univ)) = 1 := by
  rw [equivariantPart_circle_eq_top, finrank_top, finrank_deRham_circle_one_complex]

/-- The inclusion of a group `Γ ≠ 1` of rotations in the complex numbers is a character `≠ 1`. -/
example (hΓ : Γ ≠ ⊥) : Circle.coeHom.comp Γ.subtype ≠ 1 := fun h =>
  hΓ (Γ.eq_bot_iff_forall.2 fun γ hγ => Subtype.ext (DFunLike.congr_fun h (⟨γ, hγ⟩ : Γ)))

/-- **Every form `ω` of degree 1 on the circle that is locally in `L²` and has `γ^* ω = χ(γ) ω`, for
a character `χ ≠ 1` of a finite group of rotations, is `dg` with `g(γ z) = χ(γ) g(z)`.** For the
trivial character this is false for the form `dθ`. -/
theorem exists_equivariant_primitive_circle [Fintype Γ] {χ : Γ →* ℂ} (hχ : χ ≠ 1)
    {ω : ∀ z : Circle, TangentSpace (𝓡 1) z [⋀^Fin 1]→L[ℝ] ℂ}
    (hω : LocMemLpFormOn (𝓡 1) ω 2 (riemannianVolume (𝓡 1) Circle) univ)
    (h : ∀ γ : Γ, ∀ᵐ z ∂(riemannianVolume (𝓡 1) Circle),
      twistedPullback (𝓡 1) (scalarRepresentation ℂ χ) γ ω z = ω z) :
    ∃ g : ∀ z : Circle, TangentSpace (𝓡 1) z [⋀^Fin 0]→L[ℝ] ℂ, MHasWeakExtDeriv (𝓡 1) univ g ω ∧
      IsEquivariantFormOn (𝓡 1) (scalarRepresentation ℂ χ) g univ := by
  have hμ : IsLocallyHaarOn (𝓡 1) univ (riemannianVolume (𝓡 1) Circle) :=
    isLocallyHaarOn_riemannianVolume
  have h2 {η : ∀ z : Circle, TangentSpace (𝓡 1) z [⋀^Fin 2]→L[ℝ] ℂ} : η = 0 := funext fun _ =>
    ContinuousAlternatingMap.eq_zero_of_finrank_lt (V := EuclideanSpace ℝ (Fin 1)) (by simp) _
  have hd : MHasWeakExtDeriv (𝓡 1) univ ω (fun _ => 0) :=
    .of_finrank_le hω one_le_two hμ (by simp)
  obtain ⟨g, s, h3, h4, h5, h6, h7⟩ := hd.exists_equivariant_contMDiffFormOn_sub hμ subset_rfl
    one_le_two hω .zero (fun _ => mapsTo_univ _ _) fun γ => (h γ).mono fun _ hz _ => hz
  -- the smooth form `s` is `dβ` with an equivariant form `β`
  have h8 : s ∈ closedForms (𝓡 1) ℂ 1 ℂ isOpen_univ := ⟨h3, fun z _ => congrFun h2 z⟩
  have h9 : DeRhamCohomologyOn.mk ⟨s, h8⟩ = 0 := (Submodule.mem_bot ℂ).1
    (equivariantPart_circle_eq_bot hχ ▸ mk_mem_equivariantPart h4)
  obtain ⟨α, h10, h11⟩ := mk_eq_zero_iff.1 h9
  obtain ⟨β, h12, h13, h14⟩ := h4.exists_mextDeriv_eq (fun _ => mapsTo_univ _ _) isOpen_univ h10 h11
  refine ⟨g + β, ?_, fun γ z hz => ?_⟩
  · have h15 := h7.add (.of_contMDiffFormOn isOpen_univ (h12.of_le (by simp)))
    refine h15.congr (fun _ _ => rfl) fun z _ => ?_
    rw [h14 z trivial, sub_add_cancel]
  · rw [twistedPullback_add, Pi.add_apply, Pi.add_apply, h6 γ z hz, h13 γ z hz]

/-- A group of rotations acts by isometries. -/
theorem isIsometricAction_circle {χ : Γ →* ℂ} (hχ : ∀ γ, ‖χ γ‖ = 1) :
    IsIsometricAction (𝓡 1) (riemannianVolume (𝓡 1) Circle) (scalarRepresentation ℂ χ) := by
  refine .of_riemannianVolume (fun γ z v => ?_) fun γ a => ?_
  · have h1 (f : Circle → Circle) (t : ℝ) (h : f = fun z => rotation (t, z)) :
        ‖mfderiv (𝓡 1) (𝓡 1) f z v‖ = ‖v‖ := by
      subst h
      exact norm_mfderiv_rotation t z v
    exact h1 (fun z => γ • z) (Complex.arg (γ : Circle)) (funext fun z => by
      simp [rotation, Subgroup.smul_def])
  · rw [scalarRepresentation_apply, norm_smul, hχ, one_mul]

/-- **The Hodge decomposition for an infinite group.** Let `Γ` be a group of rotations of the
circle, finite or not, and `χ ≠ 1` a character with `|χ| = 1`. Every form `u` of degree 1 in `L²`
with `γ^* u = χ(γ) u` is `dx`, where `x` is in `L²` and `γ^* x = χ(γ) x`: there is no harmonic form
with this property. For `χ(γ) = γ` there are such forms `u ≠ 0`, see
`exists_mem_invariants_ne_zero_circle`. -/
theorem exists_mem_invariants_extDeriv_circle {χ : Γ →* ℂ} (hχ : χ ≠ 1) (hχ' : ∀ γ, ‖χ γ‖ = 1)
    {u : LpForm (𝓡 1) ℂ 1 2 (riemannianVolume (𝓡 1) Circle)}
    (hu : u ∈ (isIsometricAction_circle hχ').invariants 2 1) :
    ∃ x ∈ (isIsometricAction_circle hχ').invariants 2 0,
      (x, u) ∈ (LpForm.extDeriv (𝓡 1) ℂ 0 2 (riemannianVolume (𝓡 1) Circle) univ ℂ).graph := by
  have hμ : IsLocallyHaarOn (𝓡 1) univ (riemannianVolume (𝓡 1) Circle) :=
    isLocallyHaarOn_riemannianVolume
  obtain ⟨a, ha, ha', x, hx, y, -, v, w, hv, hw, rfl⟩ :=
    (isIsometricAction_circle hχ').exists_harmonic_add_extDeriv_add_codiff hμ hu
  -- the equivariant part of the cohomology is zero, so there is no harmonic form
  have h1 : a = 0 := by
    obtain ⟨c, hc⟩ := ((isIsometricAction_circle hχ').equivariantPartEquivHarmonic hμ 1).surjective
      ⟨a, ha, ha'⟩
    have h2 : c = 0 := Subtype.ext ((Submodule.eq_bot_iff _).1 (equivariantPart_circle_eq_bot hχ) _
      c.2)
    rw [h2, LinearEquiv.map_zero] at hc
    exact (congrArg Subtype.val hc).symm
  -- there are no forms of degree 2
  have h3 : w = 0 := by
    have h4 : y = 0 := LpForm.ext (.of_forall fun z =>
      (ContinuousAlternatingMap.eq_zero_of_finrank_lt (V := EuclideanSpace ℝ (Fin 1)) (by simp)
        _).trans (ContinuousAlternatingMap.eq_zero_of_finrank_lt (V := EuclideanSpace ℝ (Fin 1))
          (by simp) _).symm)
    subst h4
    exact LinearPMap.graph_fst_eq_zero_snd _ hw rfl
  subst h1 h3
  exact ⟨x, hx, by simpa using hv⟩

/-- For every group `Γ` of rotations of the circle, for example the group of all rotations, there is
a form `u ≠ 0` of degree 1 in `L²` with `γ^* u = γ u`, namely the differential of the function
`z`. -/
theorem exists_mem_invariants_ne_zero_circle :
    ∃ u ∈ (isIsometricAction_circle (χ := Circle.coeHom.comp Γ.subtype)
      fun γ => Circle.norm_coe γ).invariants 2 1, u ≠ 0 := by
  have hμ : IsLocallyHaarOn (𝓡 1) univ (riemannianVolume (𝓡 1) Circle) :=
    isLocallyHaarOn_riemannianVolume
  set h := isIsometricAction_circle (χ := Circle.coeHom.comp Γ.subtype) fun γ => Circle.norm_coe γ
  let f : ∀ z : Circle, TangentSpace (𝓡 1) z [⋀^Fin 0]→L[ℝ] ℂ := mzeroForm (𝓡 1) fun z => (z : ℂ)
  have h1 : ContMDiffFormOn (𝓡 1) ∞ f univ :=
    (contMDiffFormOn_mzeroForm_iff isOpen_univ le_rfl).2 contMDiff_coe_circle.contMDiffOn
  have h2 : ContMDiffFormOn (𝓡 1) ∞ (mextDeriv (𝓡 1) f) univ := h1.mextDeriv isOpen_univ (by simp)
  have h3 := ContMDiffFormOn.memLpForm_of_compactSpace (μ := riemannianVolume (𝓡 1) Circle)
    (h1.of_le (by simp)) 2
  have h4 := ContMDiffFormOn.memLpForm_of_compactSpace (μ := riemannianVolume (𝓡 1) Circle)
    (h2.of_le (by simp)) 2
  have h5 := LpForm.toLp_mem_graph_extDeriv (𝕜 := ℂ) hμ
    (.of_contMDiffFormOn isOpen_univ (h1.of_le (by simp))) h3 h4
  refine ⟨h4.toLp, h.mem_invariants_iff.2 fun γ => ?_, fun h0 => ?_⟩
  · -- the function `z` is equivariant, and the action commutes with `d`
    have h6 : h.lp 2 0 γ h3.toLp = h3.toLp := by
      refine (LpForm.toLp_eq_iff _).2 ?_
      filter_upwards [(h.measurePreserving γ).quasiMeasurePreserving.ae (LpForm.coeFn_toLp h3),
        LpForm.coeFn_toLp h3] with z h7 h8
      rw [h8]
      refine ContinuousAlternatingMap.ext fun v => ?_
      have h9 : ((γ⁻¹ : Γ) : Circle) * ((γ : Circle) * z : Circle) = z := by simp
      refine (congrArg (fun a => ((γ⁻¹ : Γ) : ℂ) * a) (DFunLike.congr_fun h7 _)).trans ?_
      exact (Circle.coe_mul _ _).symm.trans (congrArg _ h9)
    have h7 := h.lp_mem_graph_extDeriv hμ (mapsTo_univ _ _) (γ := γ) h5
    rw [h6] at h7
    exact LinearPMap.mem_graph_snd_inj _ h7 h5 rfl
  · -- if `dz = 0`, then `z` is constant
    rw [h0] at h5
    obtain ⟨c, hc⟩ := (((LpForm.mem_graph_extDeriv_iff hμ).1 h5).congr_ae hμ subset_rfl
      ((LpForm.coeFn_toLp h3).mono fun _ hz _ => hz) (LpForm.coeFn_zero.mono fun _ hz _ => hz)
        ).exists_ae_eq_const hμ subset_rfl isPreconnected_univ
    have : (riemannianVolume (𝓡 1) Circle).IsOpenPosMeasure :=
      ⟨fun U hU ⟨z, hz⟩ => (hμ.measure_pos hU ⟨z, hz, trivial⟩).ne'⟩
    have h6 : (fun z : Circle => (z : ℂ)) = fun _ => c :=
      (Continuous.ae_eq_iff_eq (riemannianVolume (𝓡 1) Circle) contMDiff_coe_circle.continuous
        continuous_const).1 (hc.mono fun z hz => DFunLike.congr_fun (hz trivial) (0 : Fin 0 → _))
    have h7 : (1 : ℂ) = -1 := (congrFun h6 1).trans (congrFun h6 (-1)).symm
    norm_num at h7

/-- **Equivariant primitives on the circle with a bound**: for a finite group of rotations and a
character `χ ≠ 1` there is a constant `C` such that every form `u` of degree 1 in `L²` with
`γ^* u = χ(γ) u` is `dv` with `γ^* v = χ(γ) v` and `‖v‖ ≤ C ‖u‖`. -/
theorem exists_mem_invariants_norm_le_circle [Fintype Γ] {χ : Γ →* ℂ} (hχ : χ ≠ 1)
    (hχ' : ∀ γ, ‖χ γ‖ = 1) : ∃ C : ℝ, ∀ u ∈ (isIsometricAction_circle hχ').invariants 2 1,
      ∃ v ∈ (isIsometricAction_circle hχ').invariants 2 0, (v, u) ∈
        (LpForm.extDeriv (𝓡 1) ℂ 0 2 (riemannianVolume (𝓡 1) Circle) univ ℂ).graph ∧
          ‖v‖ ≤ C * ‖u‖ := by
  have hμ : IsLocallyHaarOn (𝓡 1) univ (riemannianVolume (𝓡 1) Circle) :=
    isLocallyHaarOn_riemannianVolume
  obtain ⟨K, C, -, hK, -, h⟩ := (isIsometricAction_circle hχ').exists_equivariant_primitive_norm_le
    (𝕜 := ℂ) hμ isOpen_univ isCompact_univ subset_rfl (fun _ => mapsTo_univ _ _) 0
  obtain rfl := univ_subset_iff.1 hK
  refine ⟨C, fun u hu => ?_⟩
  obtain ⟨x, -, hx⟩ := exists_mem_invariants_extDeriv_circle hχ hχ' hu
  obtain ⟨v, -, hv, h1, h2⟩ := h u ⟨u.memLpForm.locMemLpFormOn univ, x,
    x.memLpForm.locMemLpFormOn univ, (LpForm.mem_graph_extDeriv_iff hμ).1 hx⟩ fun γ =>
      ((isIsometricAction_circle hχ').mem_invariants_iff_ae.1 hu γ).mono fun _ hz _ => hz
  rw [interior_univ] at h1
  rw [Measure.restrict_univ, ← LpForm.norm_def] at h2
  exact ⟨v, hv, (LpForm.mem_graph_extDeriv_iff hμ).2 h1, h2⟩

end circle

/-! ### The group `{1, -1}` on a Euclidean space -/

section euclidean

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

local instance contMDiffConstSMul_units : ContMDiffConstSMul 𝓘(ℝ, V) ∞ ℤˣ V where
  contMDiff_const_smul ε := by
    rcases Int.units_eq_one_or ε with rfl | rfl
    · exact contMDiff_id.congr fun x => one_smul ℤˣ x
    · exact contMDiff_id.neg.congr fun x => by rw [Units.neg_smul, one_smul]; rfl

theorem mfderiv_neg_one_smul (x v : V) :
    mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (fun x : V => (-1 : ℤˣ) • x) x v = -v := by
  have h1 : (fun x : V => (-1 : ℤˣ) • x) = fun x => -x := funext fun x => by
    rw [Units.neg_smul, one_smul]
  have h2 : HasFDerivAt (fun x : V => -x) (-ContinuousLinearMap.id ℝ V) x := (hasFDerivAt_id x).neg
  rw [h1]
  exact DFunLike.congr_fun h2.hasMFDerivAt.mfderiv v

/-- The action of `-1` on forms, for the representation of `{1, -1}` by a character. -/
theorem twistedPullback_neg_one_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ}
    (χ : ℤˣ →* ℝ) (u : V → V [⋀^Fin n]→L[ℝ] F) (x : V) (v : Fin n → V) :
    (twistedPullback 𝓘(ℝ, V) (scalarRepresentation F χ) (-1) u x : V [⋀^Fin n]→L[ℝ] F) v =
      χ (-1) • u (-x) fun i => -v i := by
  have h1 : (-1 : ℤˣ) • x = -x := by rw [Units.neg_smul, one_smul]
  have h2 : (fun i => mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (fun x : V => (-1 : ℤˣ) • x) x (v i)) =
      fun i => -v i := funext fun i => mfderiv_neg_one_smul x (v i)
  rw [← h1, ← h2]
  rfl

variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- The group `{1, -1}` acts by isometries. -/
theorem isIsometricAction_neg {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {τ : ℤˣ →* (F →L[ℝ] F)} (hτ : ∀ ε a, ‖τ ε a‖ = ‖a‖) :
    IsIsometricAction 𝓘(ℝ, V) (volume : Measure V) τ where
  norm_mfderiv ε x v := by
    rcases Int.units_eq_one_or ε with rfl | rfl
    · have h1 : (fun x : V => (1 : ℤˣ) • x) = id := funext fun x => one_smul ℤˣ x
      rw [h1]
      exact congrArg norm (DFunLike.congr_fun (mfderiv_id (I := 𝓘(ℝ, V)) (x := x)) v)
    · refine (congrArg norm (mfderiv_neg_one_smul x v)).trans ?_
      exact norm_neg v
  map_eq ε := by
    rcases Int.units_eq_one_or ε with rfl | rfl
    · simp only [one_smul]
      exact Measure.map_id
    · simp only [Units.neg_smul, one_smul]
      exact Measure.map_neg_eq_self volume
  norm_apply := hτ

/-- **Poincaré's inequality for odd functions on a ball**: `‖f‖ ≤ C ‖df‖` in `L²` of the ball of
radius `r` for all smooth functions `f` with `f(-x) = -f(x)`. No constant has to be subtracted from
`f`, since the only odd constant is zero: the functions `f - c` and `f + c` have the same norm, and
`f` is their mean. -/
theorem exists_eLpNorm_le_of_odd {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] {r : ℝ} (hr : 0 < r) : ∃ C : ℝ≥0, ∀ f : V → F, ContDiff ℝ ∞ f →
      (∀ x, f (-x) = -f x) → eLpNorm f 2 (volume.restrict (ball 0 r)) ≤
        C * eLpNorm (fun x => formNorm (mextDeriv 𝓘(ℝ, V) (mzeroForm 𝓘(ℝ, V) f) x)) 2
          (volume.restrict (ball 0 r)) := by
  have := FiniteDimensional.completeSpace ℝ F
  have := FiniteDimensional.proper_real V
  obtain ⟨C, hC⟩ := exists_eLpNorm_sub_const_le_ball V F hr
  refine ⟨C, fun f hf hodd => ?_⟩
  have h1 : ContMDiffFormOn 𝓘(ℝ, V) ∞ (mzeroForm 𝓘(ℝ, V) f) univ :=
    (contMDiffFormOn_mzeroForm_iff isOpen_univ le_rfl).2 hf.contMDiff.contMDiffOn
  have h2 : ContMDiffFormOn 𝓘(ℝ, V) ∞ (mextDeriv 𝓘(ℝ, V) (mzeroForm 𝓘(ℝ, V) f)) univ :=
    h1.mextDeriv isOpen_univ (by simp)
  have hloc {k : ℕ} {ω : ∀ x : V, TangentSpace 𝓘(ℝ, V) x [⋀^Fin k]→L[ℝ] F}
      (hω : ContMDiffFormOn 𝓘(ℝ, V) ∞ ω univ) : LocMemLpFormOn 𝓘(ℝ, V) ω 2 volume univ :=
    (hω.of_le (by simp)).locMemLpFormOn isOpen_univ 2
  obtain ⟨c, hc⟩ := hC _ _ ((hloc h1).mono (subset_univ _))
    ((MHasWeakExtDeriv.of_contMDiffFormOn isOpen_univ (h1.of_le (by simp))).mono (subset_univ _)
      isOpen_ball) ((hloc h2 _ (subset_univ _) (isCompact_closedBall 0 r)).mono_measure
        (Measure.restrict_mono_set _ ball_subset_closedBall))
  have hm (a : F) : AEStronglyMeasurable (fun x => f x - a) (volume.restrict (ball (0 : V) r)) :=
    (hf.continuous.sub continuous_const).aestronglyMeasurable
  have h3 : eLpNorm (fun x => formNorm (mzeroForm 𝓘(ℝ, V) f x - mzeroForm 𝓘(ℝ, V) (fun _ => c) x)) 2
      (volume.restrict (ball 0 r)) = eLpNorm (fun x => f x - c) 2 (volume.restrict (ball 0 r)) :=
    (congrArg (eLpNorm · 2 _) (funext fun x => formNorm_mzeroForm (fun x => f x - c) x)).trans
      (eLpNorm_norm _ (hm c))
  -- the reflection preserves the ball
  have h4 : MeasurePreserving (fun x : V => -x) (volume.restrict (ball 0 r))
      (volume.restrict (ball 0 r)) := by
    have h5 := (Measure.measurePreserving_neg (volume : Measure V)).restrict_preimage
      (s := ball 0 r) measurableSet_ball
    rwa [show (Neg.neg ⁻¹' ball (0 : V) r) = ball 0 r by ext; simp] at h5
  have h5 : eLpNorm (fun x => f x - -c) 2 (volume.restrict (ball 0 r)) =
      eLpNorm (fun x => f x - c) 2 (volume.restrict (ball 0 r)) := by
    rw [← eLpNorm_comp_measurePreserving (hm c) h4, ← eLpNorm_neg]
    refine congrArg (eLpNorm · 2 _) (funext fun x => ?_)
    change -(f x - -c) = f (-x) - c
    rw [hodd]
    abel
  have h6 : f = (2⁻¹ : ℝ) • ((fun x => f x - c) + fun x => f x - -c) := funext fun x => by
    change f x = (2⁻¹ : ℝ) • (f x - c + (f x - -c))
    rw [show f x - c + (f x - -c) = (2 : ℝ) • f x by rw [two_smul]; abel, smul_smul]
    norm_num
  refine le_trans ?_ (h3 ▸ hc)
  calc eLpNorm f 2 (volume.restrict (ball 0 r))
      = ‖(2⁻¹ : ℝ)‖ₑ * eLpNorm ((fun x => f x - c) + fun x => f x - -c) 2
        (volume.restrict (ball 0 r)) := by rw [← eLpNorm_const_smul, ← h6]
    _ ≤ 2⁻¹ * (eLpNorm (fun x => f x - c) 2 (volume.restrict (ball 0 r)) +
        eLpNorm (fun x => f x - c) 2 (volume.restrict (ball 0 r))) := by
      refine mul_le_mul' (le_of_eq ?_) ((eLpNorm_add_le one_le_two).trans_eq (by rw [h5]))
      rw [eNorm_inv two_ne_zero, ← ofReal_norm]
      simp
    _ = _ := by rw [← two_mul, ← mul_assoc, ENNReal.inv_mul_cancel two_ne_zero (by simp), one_mul]

private theorem angularForm_neg (z : ℂ) (v : Fin 1 → ℂ) :
    angularForm (-z) (fun i => -v i) = angularForm z v := by
  change (‖-z‖ ^ 2)⁻¹ * rotationForm (-z) (fun i => -v i) = (‖z‖ ^ 2)⁻¹ * rotationForm z v
  rw [norm_neg, rotationForm_apply, rotationForm_apply]
  simp

/-- The angular form, as a family of forms on the tangent spaces of the plane. -/
noncomputable def angularField (z : ℂ) : TangentSpace 𝓘(ℝ, ℂ) z [⋀^Fin 1]→L[ℝ] ℝ := angularForm z

theorem twistedPullback_angularField (ε : ℤˣ) (z : ℂ) :
    twistedPullback 𝓘(ℝ, ℂ) (scalarRepresentation ℝ (1 : ℤˣ →* ℝ)) ε angularField z =
      angularField z := by
  rcases Int.units_eq_one_or ε with rfl | rfl
  · exact congrFun twistedPullback_one z
  · exact ContinuousAlternatingMap.ext fun v => (twistedPullback_neg_one_apply (V := ℂ) 1
      angularForm z v).trans ((one_smul ℝ _).trans (angularForm_neg z v))

theorem isIsometricAction_neg_complex : IsIsometricAction 𝓘(ℝ, ℂ) (volume : Measure ℂ)
    (scalarRepresentation ℝ (1 : ℤˣ →* ℝ)) := isIsometricAction_neg (by simp)

private theorem locMemLpFormOn_angularField :
    LocMemLpFormOn 𝓘(ℝ, ℂ) angularField 2 (volume : Measure ℂ) {0}ᶜ := angularForm_mem_locClosed.1

private theorem weak_angularField : MHasWeakExtDeriv 𝓘(ℝ, ℂ) {0}ᶜ angularField fun _ => 0 :=
  weak_angularForm

private theorem mapsTo_compl_zero (ε : ℤˣ) : MapsTo (fun z : ℂ => ε • z) {0}ᶜ {0}ᶜ :=
  fun _ hz h0 => hz ((smul_eq_zero_iff_eq ε).1 h0)

private theorem isLocallyHaarOn_volume : IsLocallyHaarOn 𝓘(ℝ, ℂ) univ (volume : Measure ℂ) :=
  isLocallyHaarOn_univ_of_isAddHaar _

/-- **The angular form on the punctured plane is invariant under `z ↦ -z`, and there is an invariant
coclosed form with compact support that detects it**: its class is in the invariant part of the
cohomology and is not zero. -/
theorem exists_invariant_integral_angularField_ne_zero :
    ∃ φ ∈ LpForm.compactCoclosed 𝓘(ℝ, ℂ) ℝ volume {0}ᶜ ℝ 1,
      φ ∈ isIsometricAction_neg_complex.invariants 2 1 ∧
        ∫ z, formInner ℝ (angularField z) (φ z) ≠ 0 := by
  by_contra h
  obtain ⟨v, h1, h2, -⟩ := (isIsometricAction_neg_complex.exists_equivariant_primitive_iff
    isLocallyHaarOn_volume isOpen_compl_singleton mapsTo_compl_zero locMemLpFormOn_angularField
      fun ε => .of_forall fun z _ => twistedPullback_angularField ε z).2 fun φ hφ hφ' =>
        by_contra fun h0 => h ⟨φ, hφ, hφ', h0⟩
  exact not_exact_angularForm ⟨v, h1, h2⟩

/-- The space of the invariant coclosed forms with compact support in the punctured plane. -/
private noncomputable abbrev invariantCoclosed :
    Submodule ℝ (LpForm 𝓘(ℝ, ℂ) ℝ 1 2 (volume : Measure ℂ)) :=
  LpForm.compactCoclosed 𝓘(ℝ, ℂ) ℝ volume {0}ᶜ ℝ 1 ⊓ isIsometricAction_neg_complex.invariants 2 1

private theorem invariantCoclosed_le : invariantCoclosed ≤
    LpForm.compactlySupportedIn 𝓘(ℝ, ℂ) ℝ 1 2 (volume : Measure ℂ) {0}ᶜ ℝ :=
  inf_le_left.trans (LpForm.compactCoclosed_le _)

/-- The functional `φ ↦ ∫ ⟨dθ, φ⟩`. -/
private noncomputable def angularFunctional : invariantCoclosed →ₗ[ℝ] ℝ :=
  LpForm.pairing ℝ locMemLpFormOn_angularField ∘ₗ Submodule.inclusion invariantCoclosed_le

private theorem angularFunctional_apply (φ : invariantCoclosed) : angularFunctional φ =
    ∫ z, formInner ℝ (angularField z) ((φ : LpForm 𝓘(ℝ, ℂ) ℝ 1 2 (volume : Measure ℂ)) z) := rfl

private theorem angularFunctional_ne_zero : angularFunctional ≠ 0 := fun h => by
  obtain ⟨φ, hφ, hφ', h4⟩ := exists_invariant_integral_angularField_ne_zero
  have h5 := angularFunctional_apply ⟨φ, hφ, hφ'⟩
  rw [h] at h5
  exact h4 h5.symm

private theorem angularFunctional_eq_zero (φ : invariantCoclosed)
    (hφ : (φ : LpForm 𝓘(ℝ, ℂ) ℝ 1 2 (volume : Measure ℂ)) ∈
      LpForm.compactCoexact 𝓘(ℝ, ℂ) ℝ 1 volume {0}ᶜ ℝ) : angularFunctional φ = 0 :=
  (LpForm.mem_compactCoexact_iff_forall_closed isLocallyHaarOn_volume isOpen_compl_singleton
    (Submodule.mem_inf.1 φ.2).1).1 hφ angularField locMemLpFormOn_angularField weak_angularField

/-- The theorem on duality: a linear functional `ℓ ≠ 0` that vanishes on the coexact forms is given
by a closed form `w` that is invariant. -/
example : ∃ (ℓ : ↥(LpForm.compactCoclosed 𝓘(ℝ, ℂ) ℝ volume {0}ᶜ ℝ 1 ⊓
      isIsometricAction_neg_complex.invariants 2 1) →ₗ[ℝ] ℝ)
    (w : ∀ z : ℂ, TangentSpace 𝓘(ℝ, ℂ) z [⋀^Fin 1]→L[ℝ] ℝ), ℓ ≠ 0 ∧
      LocMemLpFormOn 𝓘(ℝ, ℂ) w 2 (volume : Measure ℂ) {0}ᶜ ∧
        MHasWeakExtDeriv 𝓘(ℝ, ℂ) {0}ᶜ w (fun _ => 0) ∧
          IsEquivariantFormOn 𝓘(ℝ, ℂ) (scalarRepresentation ℝ (1 : ℤˣ →* ℝ)) w univ ∧
            ∀ φ, ∫ z, formInner ℝ (w z) (φ.1 z) = ℓ φ := by
  obtain ⟨w, h⟩ := isIsometricAction_neg_complex.exists_equivariant_closed_eq
    isLocallyHaarOn_volume isOpen_compl_singleton mapsTo_compl_zero angularFunctional
      angularFunctional_eq_zero
  exact ⟨angularFunctional, w, angularFunctional_ne_zero, h⟩

end euclidean

/-! ### The rotations of the plane -/

section rotations

local instance : ContMDiffConstSMul 𝓘(ℝ, ℂ) ∞ Circle ℂ where
  contMDiff_const_smul γ :=
    ((contDiff_const (c := (γ : ℂ))).mul contDiff_id).contMDiff.congr fun z => Circle.smul_def γ z

theorem mfderiv_circle_smul (γ : Circle) (z v : ℂ) :
    (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun z : ℂ => γ • z) z : ℂ →L[ℝ] ℂ) v = (γ : ℂ) * v := by
  have h : HasFDerivAt (𝕜 := ℝ) (fun z : ℂ => γ • z) ((γ : ℂ) • ContinuousLinearMap.id ℝ ℂ) z :=
    (((γ : ℂ) • ContinuousLinearMap.id ℝ ℂ).hasFDerivAt).congr_of_eventuallyEq
      (.of_forall fun y => by simp [Circle.smul_def])
  rw [h.hasMFDerivAt.mfderiv]
  rfl

/-- The action of a rotation on a form of degree 1, for the representation by a character. -/
theorem twistedPullback_circle_apply (χ : Circle →* ℂ) (γ : Circle)
    (u : ℂ → ℂ [⋀^Fin 1]→L[ℝ] ℂ) (z : ℂ) (v : Fin 1 → ℂ) :
    (twistedPullback 𝓘(ℝ, ℂ) (scalarRepresentation ℂ χ) γ u z : ℂ [⋀^Fin 1]→L[ℝ] ℂ) v =
      χ γ⁻¹ * u (γ • z) fun i => (γ : ℂ) * v i := by
  have h : (fun i => (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun z : ℂ => γ • z) z : ℂ →L[ℝ] ℂ) (v i)) =
      fun i => (γ : ℂ) * v i := funext fun i => mfderiv_circle_smul γ z (v i)
  rw [← h]
  rfl

/-- **The direction of the action**: for the group of the rotations of the plane the form `dz`
belongs to the character `γ ↦ γ`, since `γ^* dz = γ dz`. -/
theorem isEquivariantFormOn_dz :
    IsEquivariantFormOn 𝓘(ℝ, ℂ) (scalarRepresentation ℂ Circle.coeHom) (fun _ : ℂ => dz) univ :=
  fun γ z _ => ContinuousAlternatingMap.ext fun v => by
    refine (twistedPullback_circle_apply _ γ (fun _ => dz) z v).trans ?_
    have h (a : ℂ) : ((γ⁻¹ : Circle) : ℂ) * (γ * a) = a := by
      rw [← mul_assoc, ← Circle.coe_mul, inv_mul_cancel, Circle.coe_one, one_mul]
    exact h (v 0)

/-- The form `dz̄` does not belong to this character; it belongs to `γ ↦ γ⁻¹`. -/
theorem not_isEquivariantFormOn_dzbar : ¬ IsEquivariantFormOn 𝓘(ℝ, ℂ)
    (scalarRepresentation ℂ Circle.coeHom) (fun _ : ℂ => dzbar) univ := fun h => by
  let γ : Circle := ⟨Complex.I, by simp [Submonoid.unitSphere]⟩
  have h1 := (twistedPullback_circle_apply Circle.coeHom γ (fun _ => dzbar) 0 fun _ => 1).symm.trans
    (DFunLike.congr_fun (h γ 0 trivial) fun _ => (1 : ℂ))
  change ((γ⁻¹ : Circle) : ℂ) * starRingEnd ℂ ((γ : ℂ) * 1) = starRingEnd ℂ 1 at h1
  rw [Circle.coe_inv, show (γ : ℂ) = Complex.I from rfl] at h1
  norm_num at h1

/-- The form `dz̄` belongs to the character `γ ↦ γ⁻¹`. -/
theorem isEquivariantFormOn_dzbar : IsEquivariantFormOn 𝓘(ℝ, ℂ)
    (scalarRepresentation ℂ (Circle.coeHom.comp (MulEquiv.inv Circle).toMonoidHom))
      (fun _ : ℂ => dzbar) univ :=
  fun γ z _ => ContinuousAlternatingMap.ext fun v => by
    refine (twistedPullback_circle_apply _ γ (fun _ => dzbar) z v).trans ?_
    have h (a : ℂ) : ((γ⁻¹⁻¹ : Circle) : ℂ) * starRingEnd ℂ (γ * a) = starRingEnd ℂ a := by
      rw [inv_inv, map_mul, ← Circle.coe_inv_eq_conj, ← mul_assoc, ← Circle.coe_mul, mul_inv_cancel,
        Circle.coe_one, one_mul]
    exact h (v 0)

end rotations

end HodgeExamples
