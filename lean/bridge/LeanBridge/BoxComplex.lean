/-
Context (true and complete): pure mathematics (differential forms on boxes and coverings by boxes,
in Lean 4). Nothing here concerns cryptography or security.

For claims 4.9 and 4.13 (Lemmas 16.3 and 16.4 of `papers/hausel-all/hausel-all.tex`): the double
complex of Čech and de Rham for a covering of a box by boxes, in the variables `(w, s)` or `w`.

* `Coords X κ`: orthogonal coordinates of a euclidean space; `Coords.ofBasis`.
* `Coords.unif q h`: the uniform probability measure on a small cube; `Coords.unif_le` (its density)
  and `Coords.enorm_integral_unif_le` (the mean value and the norm in `L²`).
* `Setup X F V κ`: the data, that is a covering by boxes (`BoxFamily.IsCovering`), the set `O` on
  which the forms live, and the special simplices, for which other homotopies than the cone
  operators are given. The empty simplex is always special.
* `Setup.Simp`, `Setup.size`: the simplices (sets of boxes which meet pairwise) and their sizes.
* `Setup.base`: a small cube in the set of a simplex, away from the boundary (`Setup.base_spec`).
* `Setup.cech`: the double complex (`CechData`), with the cone operators over the small cubes.
* `Setup.ofTop`: the data for which the empty simplex is the only special one; `Setup.ofTop_k`,
  `Setup.ofTop_π`.

Difference to the paper: the boxes are enlarged by `c₁ s_a / 16`; the weight of a cone operator is
the uniform measure on a small cube, not a smooth function.
-/
import Geomlib.Analysis.BoxCovering
import Geomlib.Forms.CechBound
import Geomlib.Forms.ConeBound
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Probability.ConditionalProbability

open Set MeasureTheory Filter
open scoped ENNReal Topology

local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace LeanBridge.BoxComplex

section Coords

variable {X κ : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [MeasurableSpace X] [BorelSpace X] [Fintype κ]

variable (X κ) in
/-- Orthogonal coordinates on a euclidean space, with the index set `κ`; only the properties which
are used. -/
structure Coords where
  /-- the coordinates -/
  ℓ : X ≃L[ℝ] (κ → ℝ)
  norm_le (x : X) : ‖ℓ x‖ ≤ ‖x‖
  le_norm (x : X) : ‖x‖ ≤ Fintype.card κ * ‖ℓ x‖
  measurePreserving : MeasurePreserving ℓ volume volume

namespace Coords

/-- The coordinates with respect to an orthonormal basis. -/
noncomputable def ofBasis (b : OrthonormalBasis κ ℝ X) : Coords X κ where
  ℓ := b.repr.toContinuousLinearEquiv.trans (PiLp.continuousLinearEquiv 2 ℝ fun _ : κ => ℝ)
  norm_le x := (pi_norm_le_iff_of_nonneg (norm_nonneg x)).2 fun i =>
    (PiLp.norm_apply_le (b.repr x) i).trans_eq (b.repr.norm_map x)
  le_norm x := by
    conv_lhs => rw [← b.sum_repr x]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun i _ => ?_).trans_eq
      (by rw [nsmul_eq_mul, Finset.card_univ]))
    rw [norm_smul, b.norm_eq_one, mul_one]
    exact norm_le_pi_norm (fun i => b.repr x i) i
  measurePreserving := (PiLp.volume_preserving_ofLp κ).comp b.measurePreserving_repr

theorem ofBasis_ℓ (b : OrthonormalBasis κ ℝ X) (x : X) (i : κ) :
    (ofBasis b).ℓ x i = b.repr x i := rfl

variable (co : Coords X κ)

theorem volume_preimage {s : Set (κ → ℝ)} (hs : MeasurableSet s) :
    volume (co.ℓ ⁻¹' s) = volume s := co.measurePreserving.measure_preimage hs.nullMeasurableSet

include co in
theorem finrank_eq : Module.finrank ℝ X = Fintype.card κ := by
  rw [co.ℓ.toLinearEquiv.finrank_eq, Module.finrank_fintype_fun_eq_card]

theorem opNorm_le : ‖(co.ℓ : X →L[ℝ] (κ → ℝ))‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x =>
    (co.norm_le x).trans_eq (one_mul _).symm

/-- The cube `∏ [q i, q i + h]`. -/
def cube (q : κ → ℝ) (h : ℝ) : Set X := {x | ∀ i, co.ℓ x i ∈ Icc (q i) (q i + h)}

variable {co} {q : κ → ℝ} {h : ℝ}

theorem cube_eq : co.cube q h = co.ℓ ⁻¹' Icc q fun i => q i + h := by
  ext x
  simp only [cube, mem_ofPred_eq, mem_preimage, mem_Icc, Pi.le_def, forall_and]

theorem isCompact_cube : IsCompact (co.cube q h) := by
  rw [cube_eq, ← co.ℓ.image_symm_eq_preimage]
  exact isCompact_Icc.image co.ℓ.symm.continuous

theorem volume_cube : volume (co.cube q h) = ENNReal.ofReal h ^ Fintype.card κ := by
  rw [cube_eq, co.volume_preimage measurableSet_Icc, Real.volume_Icc_pi]
  simp

theorem volume_cube_ne_zero (hh : 0 < h) : volume (co.cube q h) ≠ 0 := by
  rw [volume_cube]
  exact pow_ne_zero _ (ENNReal.ofReal_pos.2 hh).ne'

/-- The set of the points with coordinates in open intervals of length at most `L`. -/
theorem volume_le_of_forall {s : Set X} {a b : κ → ℝ} {L : ℝ}
    (hs : ∀ x ∈ s, ∀ i, co.ℓ x i ∈ Ioo (a i) (b i)) (hL : ∀ i, b i - a i ≤ L) :
    volume s ≤ ENNReal.ofReal L ^ Fintype.card κ := by
  have h1 : s ⊆ co.ℓ ⁻¹' (Set.pi univ fun i => Ioo (a i) (b i)) := fun x hx i _ => hs x hx i
  refine (measure_mono h1).trans ?_
  rw [co.volume_preimage (MeasurableSet.univ_pi fun i => measurableSet_Ioo), Real.volume_pi_Ioo]
  exact (Finset.prod_le_pow_card _ _ _ fun i _ => ENNReal.ofReal_le_ofReal (hL i)).trans_eq
    (by rw [Finset.card_univ])

theorem norm_sub_le_of_forall {x y : X} {L : ℝ} (hL : 0 ≤ L)
    (h : ∀ i, |co.ℓ x i - co.ℓ y i| ≤ L) : ‖x - y‖ ≤ Fintype.card κ * L := by
  refine (co.le_norm _).trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  rw [map_sub]
  exact (pi_norm_le_iff_of_nonneg hL).2 h

variable (co) in
/-- The uniform probability measure on a cube. -/
noncomputable def unif (q : κ → ℝ) (h : ℝ) : Measure X :=
  ProbabilityTheory.cond volume (co.cube q h)

theorem unif_eq : co.unif q h =
    (ENNReal.ofReal h ^ Fintype.card κ)⁻¹ • volume.restrict (co.cube q h) := by
  rw [unif, ProbabilityTheory.cond, volume_cube]

theorem isProbabilityMeasure_unif (hh : 0 < h) : IsProbabilityMeasure (co.unif q h) :=
  ProbabilityTheory.cond_isProbabilityMeasure_of_finite (volume_cube_ne_zero hh)
    isCompact_cube.measure_ne_top

theorem ae_unif_mem : ∀ᵐ y ∂co.unif q h, y ∈ co.cube q h :=
  ProbabilityTheory.ae_cond_mem isCompact_cube.measurableSet

theorem unif_eq' (hh : 0 < h) : co.unif q h =
    (Real.toNNReal (h ^ Fintype.card κ)⁻¹) • volume.restrict (co.cube q h) := by
  rw [unif_eq, ← ENNReal.ofReal_pow hh.le, ← ENNReal.ofReal_inv_of_pos (by positivity)]
  rfl

theorem unif_le (hh : 0 < h) : co.unif q h ≤ (Real.toNNReal (h ^ Fintype.card κ)⁻¹) • volume := by
  rw [unif_eq' hh]
  gcongr
  exact Measure.restrict_le_self

/-- The mean value over a cube is estimated by the norm in `L²` of a set which contains the cube. -/
theorem enorm_integral_unif_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (hh : 0 < h)
    {s : Set X} (hs : co.cube q h ⊆ s) (f : X → F) : ‖∫ y, f y ∂co.unif q h‖ₑ ≤
      ENNReal.ofReal (h ^ Fintype.card κ)⁻¹ ^ (1 / 2 : ℝ) * eLpNorm f 2 (volume.restrict s) := by
  have := isProbabilityMeasure_unif (co := co) (q := q) hh
  by_cases hf : AEStronglyMeasurable f (co.unif q h)
  swap
  · rw [integral_undef fun hi => hf hi.aestronglyMeasurable, eNorm_zero]
    exact zero_le
  calc ‖∫ y, f y ∂co.unif q h‖ₑ ≤ ∫⁻ y, ‖f y‖ₑ ∂co.unif q h := eNorm_integral_le_lintegral_eNorm _
    _ = eLpNorm f 1 (co.unif q h) := (eLpNorm_one_eq_lintegral_eNorm hf).symm
    _ ≤ eLpNorm f 2 (co.unif q h) := eLpNorm_le_eLpNorm_of_exponent_le one_le_two
    _ ≤ eLpNorm f 2 ((Real.toNNReal (h ^ Fintype.card κ)⁻¹) • volume.restrict s) := by
        refine eLpNorm_mono_measure _ ?_
        rw [unif_eq' hh]
        gcongr
    _ ≤ _ := by
        have h1 := eLpNorm_smul_measure_le (ENNReal.ofReal (h ^ Fintype.card κ)⁻¹) f 2
          (volume.restrict s)
        have h2 : (1 / (2 : ℝ≥0∞)).toReal = 1 / 2 := by simp
        rwa [h2] at h1

end Coords

end Coords

/-! ### The data -/

section Setup

variable (X F V κ : Type*) [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [MeasurableSpace X] [BorelSpace X] [Fintype κ] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [CompleteSpace F] [Fintype V] [LinearOrder V]

/-- **The data for the double complex of a grid.** The space `X` has the coordinates `co`, in which
the closed box `∏ [α i, β i]` is divided into the boxes `A`. The forms are defined on the open
convex set `O`, which contains the open box and is contained in the box enlarged by `ε`. For most
simplices the homotopy is the cone operator over a small cube; for the simplices in `Sp`, among them
the empty one, other homotopies `KSp` are given. The property `E₁` says that the forms on the
special simplices contain the constants. -/
structure Setup where
  /-- the coordinates -/
  co : Coords X κ
  /-- the boxes of the grid -/
  A : BoxFamily V κ
  /-- the large box -/
  α : κ → ℝ
  /-- the large box -/
  β : κ → ℝ
  /-- the constant of the grid -/
  c : ℝ
  /-- the enlargement of the large box -/
  ε : ℝ
  /-- the set on which the forms are defined -/
  O : Set X
  /-- the set on which the forms vanish -/
  N : Set X
  /-- the special simplices -/
  Sp : Set (Finset V)
  /-- the homotopies for the special simplices -/
  KSp : ∀ J ∈ Sp, FormContraction {x | x ∈ O ∧ ∀ a ∈ J, co.ℓ x ∈ A.big c a} N F
  /-- there are constants on the special simplices -/
  E₁ : Prop
  isCovering : A.IsCovering α β c
  α_le_β : ∀ i, α i ≤ β i
  ε_le : ∀ v, ε ≤ c * A.s v / 64
  isOpen_O : IsOpen O
  convex_O : Convex ℝ O
  isOpen_N : IsOpen N
  mem_O : ∀ x, (∀ i, α i < co.ℓ x i ∧ co.ℓ x i < β i) → x ∈ O
  O_subset : ∀ x ∈ O, ∀ i, α i - ε < co.ℓ x i ∧ co.ℓ x i < β i + ε
  empty_mem : ∅ ∈ Sp
  erase_mem : ∀ J ∈ Sp, ∀ a ∈ J, J.erase a ∈ Sp
  notMem_N : ∀ J ∉ Sp, ∀ x ∈ O, (∀ a ∈ J, co.ℓ x ∈ A.big c a) → x ∉ N
  special : E₁ → ∀ J, ∀ h : J ∈ Sp, (∃ x ∈ O, ∀ a ∈ J, co.ℓ x ∈ A.big c a) ∧
    (∀ x ∈ O, (∀ a ∈ J, co.ℓ x ∈ A.big c a) → x ∉ N) ∧
      ∀ e, (KSp J h).π (constForm X e) = e
  special_zero : ¬E₁ → ∀ J, ∀ h : J ∈ Sp, ∀ f, (KSp J h).π f = 0

end Setup

namespace Setup

variable {X F V κ : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [MeasurableSpace X] [BorelSpace X] [Fintype κ] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [CompleteSpace F] [Fintype V] [LinearOrder V] (D : Setup X F V κ)

/-- The sets of boxes which meet pairwise. -/
def Simp (J : Finset V) : Prop := ∀ v ∈ J, ∀ w ∈ J, D.A.Meet v w

/-- The size of a simplex: the smallest size of its boxes. -/
noncomputable def size (J : Finset V) : ℝ := if h : J.Nonempty then J.inf' h D.A.s else 1

variable {D}

theorem size_pos (J : Finset V) : 0 < D.size J := by
  rw [size]
  split_ifs with h
  · exact (Finset.lt_inf'_iff h).2 fun v _ => D.isCovering.pos v
  · exact one_pos

theorem size_le {J : Finset V} {v : V} (hv : v ∈ J) : D.size J ≤ D.A.s v := by
  rw [size, dite_eq_left ⟨v, hv⟩]
  exact Finset.inf'_le _ hv

theorem exists_size_eq {J : Finset V} (hJ : J.Nonempty) : ∃ v ∈ J, D.size J = D.A.s v := by
  rw [size, dite_eq_left hJ]
  exact Finset.exists_mem_eq_inf' hJ _

theorem Simp.le_two_mul {J : Finset V} (h : D.Simp J) {v : V} (hv : v ∈ J) :
    D.A.s v ≤ 2 * D.size J := by
  obtain ⟨w, hw, h1⟩ := D.exists_size_eq ⟨v, hv⟩
  rw [h1]
  exact D.isCovering.comparable v w (h v hv w hw)

theorem Simp.mono {I J : Finset V} (h : D.Simp J) (hI : I ⊆ J) : D.Simp I :=
  fun v hv w hw => h v (hI hv) w (hI hw)

theorem size_anti {I J : Finset V} (hI : I.Nonempty) (h : I ⊆ J) : D.size J ≤ D.size I := by
  obtain ⟨v, hv, h1⟩ := D.exists_size_eq hI
  rw [h1]
  exact size_le (h hv)

theorem simp_of_mem {J : Finset V} {x : X} (hx : ∀ a ∈ J, D.co.ℓ x ∈ D.A.big D.c a) : D.Simp J :=
  fun v hv w hw => D.isCovering.meet_of_mem_big (hx v hv) (hx w hw)

theorem exists_corner {J : Finset V} (h : J ∉ D.Sp ∧ D.Simp J) : ∃ q : κ → ℝ,
    (∀ i, D.α i + D.c * D.size J / 128 ≤ q i ∧
      q i + D.c * D.size J / 128 ≤ D.β i - D.c * D.size J / 128) ∧
    ∀ x : κ → ℝ, (∀ i, x i ∈ Icc (q i) (q i + D.c * D.size J / 128)) → ∀ v ∈ J, x ∈ D.A.big D.c v :=
  D.isCovering.exists_base (Finset.ne_empty_iff_nonempty.1 fun h' =>
    h.1 (by rw [h']; exact D.empty_mem)) h.2 (size_pos J) fun _ hv => size_le hv

variable (D) in
/-- The side of the cube of a simplex. -/
noncomputable def side (J : Finset V) : ℝ := D.c * D.size J / 128

theorem side_pos (J : Finset V) : 0 < D.side J := by
  have := mul_pos D.isCovering.c_pos (D.size_pos J)
  rw [side]
  positivity

open Classical in
variable (D) in
/-- The corner of the cube of a simplex. -/
noncomputable def corner (J : Finset V) : κ → ℝ :=
  if h : J ∉ D.Sp ∧ D.Simp J then (exists_corner h).choose else 0

variable (D) in
/-- The cube of a simplex which is not special: the carrier of the measure of the cone operator. -/
noncomputable def base (J : Finset V) : Set X := D.co.cube (D.corner J) (D.side J)

/-- The distance of the points of the cube from the boundary of the large box is at least
`side J`. -/
theorem base_spec {J : Finset V} (h : J ∉ D.Sp ∧ D.Simp J) {x : X} (hx : x ∈ D.base J) :
    (∀ i, D.α i + D.side J ≤ D.co.ℓ x i ∧ D.co.ℓ x i ≤ D.β i - D.side J) ∧
      ∀ v ∈ J, D.co.ℓ x ∈ D.A.big D.c v := by
  have h1 := (exists_corner h).choose_spec
  have h2 : ∀ i, D.co.ℓ x i ∈ Icc ((exists_corner h).choose i)
      ((exists_corner h).choose i + D.c * D.size J / 128) := by
    have h3 := hx
    rw [base, corner, dite_eq_left h] at h3
    exact h3
  exact ⟨fun i => ⟨(h1.1 i).1.trans (h2 i).1, (h2 i).2.trans (h1.1 i).2⟩, h1.2 _ h2⟩

theorem base_subset {J : Finset V} (h : J ∉ D.Sp ∧ D.Simp J) :
    D.base J ⊆ {x | x ∈ D.O ∧ ∀ a ∈ J, D.co.ℓ x ∈ D.A.big D.c a} := by
  intro x hx
  obtain ⟨h1, h2⟩ := base_spec h hx
  have h3 := D.side_pos J
  exact ⟨D.mem_O x fun i => ⟨by linarith [(h1 i).1], by linarith [(h1 i).2]⟩, h2⟩

theorem isOpen_big (v : V) : IsOpen {x : X | D.co.ℓ x ∈ D.A.big D.c v} := by
  have h1 : IsOpen (D.A.big D.c v) := by
    have h2 : D.A.big D.c v = Set.pi univ fun i => Ioo (D.A.lo v i - D.c * D.A.s v / 16)
        (D.A.hi v i + D.c * D.A.s v / 16) := by
      ext x
      simp [BoxFamily.mem_big]
    rw [h2]
    exact isOpen_set_pi finite_univ fun i _ => isOpen_Ioo
  exact h1.preimage D.co.ℓ.continuous

theorem convex_big (v : V) : Convex ℝ {x : X | D.co.ℓ x ∈ D.A.big D.c v} := by
  have h2 : {x : X | D.co.ℓ x ∈ D.A.big D.c v} = (D.co.ℓ : X →ₗ[ℝ] κ → ℝ) ⁻¹'
      (Set.pi univ fun i => Ioo (D.A.lo v i - D.c * D.A.s v / 16)
        (D.A.hi v i + D.c * D.A.s v / 16)) := by
    ext x
    simp [BoxFamily.mem_big]
  rw [h2]
  exact (convex_pi fun i _ => convex_Ioo _ _).linear_preimage _

theorem isOpen_cell' (J : Finset V) :
    IsOpen {x | x ∈ D.O ∧ ∀ a ∈ J, D.co.ℓ x ∈ D.A.big D.c a} := by
  have h : {x | x ∈ D.O ∧ ∀ a ∈ J, D.co.ℓ x ∈ D.A.big D.c a} =
      D.O ∩ ⋂ a ∈ J, {x : X | D.co.ℓ x ∈ D.A.big D.c a} := by
    ext x
    simp
  rw [h]
  exact D.isOpen_O.inter (isOpen_biInter_finset fun a _ => D.isOpen_big a)

theorem convex_cell' (J : Finset V) :
    Convex ℝ {x | x ∈ D.O ∧ ∀ a ∈ J, D.co.ℓ x ∈ D.A.big D.c a} :=
  fun _ hx _ hy _ _ hs ht hst => ⟨D.convex_O hx.1 hy.1 hs ht hst, fun a ha =>
    D.convex_big a (hx.2 a ha) (hy.2 a ha) hs ht hst⟩

open Classical in
variable (D) in
/-- The homotopy for the forms on the set of a simplex. -/
noncomputable def contr (J : Finset V) :
    FormContraction {x | x ∈ D.O ∧ ∀ a ∈ J, D.co.ℓ x ∈ D.A.big D.c a} D.N F :=
  if h : J ∈ D.Sp then D.KSp J h
  else if h' : D.Simp J then
    haveI := Coords.isProbabilityMeasure_unif (co := D.co) (q := D.corner J) (D.side_pos J)
    .cone (ρ := D.co.unif (D.corner J) (D.side J)) (D.isOpen_cell' J) (D.convex_cell' J)
      Coords.isCompact_cube (base_subset ⟨h, h'⟩) Coords.ae_unif_mem
      (disjoint_left.2 fun x hx => D.notMem_N J h x hx.1 hx.2)
  else .empty (eq_empty_iff_forall_notMem.2 fun _ hx => h' (simp_of_mem hx.2))

theorem contr_of_mem {J : Finset V} (h : J ∈ D.Sp) : D.contr J = D.KSp J h := dite_eq_left h

theorem contr_k {J : Finset V} (h : J ∉ D.Sp ∧ D.Simp J) (q : ℕ)
    (f : X → X [⋀^Fin (q + 1)]→L[ℝ] F) :
    (D.contr J).k q f = coneForm (D.co.unif (D.corner J) (D.side J)) f := by
  rw [contr, dite_eq_right h.1, dite_eq_left h.2]
  rfl

theorem contr_π {J : Finset V} (h : J ∉ D.Sp ∧ D.Simp J) (f : X → X [⋀^Fin 0]→L[ℝ] F) :
    (D.contr J).π f = ∫ y, f y ![] ∂D.co.unif (D.corner J) (D.side J) := by
  rw [contr, dite_eq_right h.1, dite_eq_left h.2]
  rfl

theorem contr_π_of_not {J : Finset V} (h : J ∉ D.Sp) (h' : ¬D.Simp J)
    (f : X → X [⋀^Fin 0]→L[ℝ] F) : (D.contr J).π f = 0 := by
  rw [contr, dite_eq_right h, dite_eq_right h']
  rfl

variable (D) in
/-- **The double complex of the grid.** -/
noncomputable def cech : CechData X F V where
  O := D.O
  A a := {x | D.co.ℓ x ∈ D.A.big D.c a}
  N := D.N
  ρ a x := D.A.part D.c a (D.co.ℓ x)
  P := {J | (J ∈ D.Sp ∧ D.E₁) ∨ (J ∉ D.Sp ∧ D.Simp J)}
  K J := D.contr J
  isOpen_O := D.isOpen_O
  isOpen_A := D.isOpen_big
  isOpen_N := D.isOpen_N
  contDiffOn_ρ a := (D.isCovering.contDiffOn_part D.ε_le D.α_le_β a).comp
    D.co.ℓ.contDiff.contDiffOn fun x hx => D.O_subset x hx
  ρ_eq_zero a x _ hx := D.co.ℓ.continuous.continuousAt.eventually
    (BoxFamily.part_eventuallyEq_zero (mul_pos D.isCovering.c_pos (D.isCovering.pos a)) hx)
  sum_ρ x hx := D.isCovering.sum_part D.ε_le (D.O_subset x hx) D.α_le_β
  nonempty_of_mem J hJ := by
    rcases hJ with h | h
    · exact (D.special h.2 J h.1).1
    · obtain ⟨x, hx⟩ : (D.base J).Nonempty :=
        nonempty_of_measure_ne_zero (Coords.volume_cube_ne_zero (D.side_pos J))
      exact ⟨x, base_subset h hx⟩
  notMem_N J hJ := by
    rcases hJ with h | h
    · exact (D.special h.2 J h.1).2.1
    · exact D.notMem_N J h.1
  erase_notMem J hJ hx a ha h := by
    obtain ⟨x, -, hx⟩ := hx
    have h1 : J ∈ D.Sp := by
      by_contra h1
      exact hJ (Or.inr ⟨h1, simp_of_mem hx⟩)
    have h2 := D.erase_mem J h1 a ha
    rcases h with h | h
    · exact hJ (Or.inl ⟨h1, h.2⟩)
    · exact h.1 h2
  π_const J hJ e := by
    rcases hJ with h | h
    · rw [contr_of_mem h.1]
      exact (D.special h.2 J h.1).2.2 e
    · have := Coords.isProbabilityMeasure_unif (co := D.co) (q := D.corner J) (D.side_pos J)
      rw [contr_π h]
      change ∫ _, e ∂_ = e
      simp
  π_eq_zero J hJ f := by
    by_cases h : J ∈ D.Sp
    · rw [contr_of_mem h]
      exact D.special_zero (fun h1 => hJ (Or.inl ⟨h, h1⟩)) J h f
    · exact contr_π_of_not h (fun h1 => hJ (Or.inr ⟨h, h1⟩)) f

/-- The data for which the empty simplex is the only special one, with a homotopy `K` for the forms
on the whole set `O`. -/
noncomputable def ofTop (co : Coords X κ) (A : BoxFamily V κ) (α β : κ → ℝ) (c ε : ℝ) {O : Set X}
    (K : FormContraction O ∅ F) (hK : ∀ e, K.π (constForm X e) = e) (hA : A.IsCovering α β c)
    (hαβ : ∀ i, α i ≤ β i) (hε : ∀ v, ε ≤ c * A.s v / 64) (hO : IsOpen O) (hO' : Convex ℝ O)
    (hO₀ : O.Nonempty) (hO₁ : ∀ x, (∀ i, α i < co.ℓ x i ∧ co.ℓ x i < β i) → x ∈ O)
    (hO₂ : ∀ x ∈ O, ∀ i, α i - ε < co.ℓ x i ∧ co.ℓ x i < β i + ε) : Setup X F V κ where
  co := co
  A := A
  α := α
  β := β
  c := c
  ε := ε
  O := O
  N := ∅
  Sp := {∅}
  KSp J hJ := K.copy (by
    rw [mem_singleton_iff.1 hJ]
    simp)
  E₁ := True
  isCovering := hA
  α_le_β := hαβ
  ε_le := hε
  isOpen_O := hO
  convex_O := hO'
  isOpen_N := isOpen_empty
  mem_O := hO₁
  O_subset := hO₂
  empty_mem := rfl
  erase_mem J hJ := by simp [mem_singleton_iff.1 hJ]
  notMem_N _ _ _ _ _ := notMem_empty _
  special _ J hJ := ⟨by
    obtain ⟨x, hx⟩ := hO₀
    refine ⟨x, hx, fun a ha => ?_⟩
    simp [mem_singleton_iff.1 hJ] at ha, fun _ _ _ => notMem_empty _, fun e => by
      rw [FormContraction.copy_π]
      exact hK e⟩
  special_zero h := (h trivial).elim

section OfTop

variable {co : Coords X κ} {A : BoxFamily V κ} {α β : κ → ℝ} {c ε : ℝ} {O : Set X}
  {K : FormContraction O ∅ F} {hK : ∀ e, K.π (constForm X e) = e} {hA : A.IsCovering α β c}
  {hαβ : ∀ i, α i ≤ β i} {hε : ∀ v, ε ≤ c * A.s v / 64} {hO : IsOpen O} {hO' : Convex ℝ O}
  {hO₀ : O.Nonempty} {hO₁ : ∀ x, (∀ i, α i < co.ℓ x i ∧ co.ℓ x i < β i) → x ∈ O}
  {hO₂ : ∀ x ∈ O, ∀ i, α i - ε < co.ℓ x i ∧ co.ℓ x i < β i + ε}

theorem ofTop_k (q : ℕ) : ((ofTop co A α β c ε K hK hA hαβ hε hO hO' hO₀ hO₁ hO₂).contr ∅).k q =
    K.k q := by
  rw [contr_of_mem (D := ofTop co A α β c ε K hK hA hαβ hε hO hO' hO₀ hO₁ hO₂) rfl]
  exact congrFun (K.copy_k _) q

theorem ofTop_π : ((ofTop co A α β c ε K hK hA hαβ hε hO hO' hO₀ hO₁ hO₂).contr ∅).π = K.π := by
  rw [contr_of_mem (D := ofTop co A α β c ε K hK hA hαβ hε hO hO' hO₀ hO₁ hO₂) rfl]
  exact K.copy_π _

end OfTop

end Setup

end LeanBridge.BoxComplex
