/-
Context (true and complete): pure mathematics (estimates of differential forms on boxes, in Lean 4).
Nothing here concerns cryptography or security.

For claims 4.9 and 4.13: the geometry of the cells and the estimate of the homotopy for one simplex.

* `Setup.Simp.card_le`: the number of the vertices of a simplex is at most `D.mult`, a number which
  depends on the constant of the grid and on the dimension only; `card_simp_le`, `card_near_le`: the
  number of the simplices which contain a vertex, or have a vertex in common with a simplex.
* `Setup.norm_fderiv_ρ_le`: the derivatives of the partition of unity, `|dρ_a| ≤ C / s_v`.
* `Setup.eLpNorm_contr_le`: the cone operator of a simplex `J` gains the factor `size J` in `L²`.
* `Setup.enorm_hT_le`: the estimate of the homotopy `CechData.hT` for one simplex.

All constants are functions of the constant `c` of the grid and of the dimension: `Setup.Const`.
-/
import LeanBridge.BoxComplex
import Mathlib.Algebra.Order.Chebyshev

open Set MeasureTheory Filter CechData
open scoped ENNReal Topology Classical

local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace LeanBridge.BoxComplex.Setup

variable {X F V κ : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [MeasurableSpace X] [BorelSpace X] [Fintype κ] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [CompleteSpace F] [Fintype V] [LinearOrder V] {D : Setup X F V κ}

/-! ### The constants

They depend only on the constant `c` of the grid and on the dimension `d`. -/

namespace Const

/-- The bound for the number of the boxes which meet a given one. -/
noncomputable def mult (c : ℝ) (d : ℕ) : ℕ := ⌊(10 / c) ^ d⌋₊

/-- The constant in the bound for the derivatives of the partition of unity. -/
noncomputable def derivC (c : ℝ) (d : ℕ) : ℝ :=
  (1 + 2 * (10 / c) ^ d) * (d * (128 * BoxFamily.transitionBound / c))

/-- The constant in the bound for the cone operators. -/
noncomputable def coneC (c : ℝ) (d : ℕ) : ℝ :=
  d * 2 * (2 ^ d * (1 + (256 / c) ^ d)) ^ (1 / 2 : ℝ)

/-- The constant in the estimate of the homotopy; `Cs` belongs to the special simplices. -/
noncomputable def homC (c : ℝ) (d : ℕ) (Cs : ℝ) : ℝ :=
  (mult c d + 1) ^ (mult c d + 1) * ((mult c d).factorial *
    (1 + mult c d * (2 * derivC c d) * (2 * coneC c d + Cs)) ^ mult c d)

/-- The constant in the estimate of the square of the homotopy. -/
noncomputable def homS (c : ℝ) (d : ℕ) (Cs : ℝ) : ℝ := 2 * homC c d Cs ^ 2 *
  ((512 / c) ^ d * (mult c d * 2 ^ mult c d) +
    (128 / c) ^ d * (1 + (2 * coneC c d + Cs)) ^ (2 * mult c d) * mult c d)

/-- The constant in the estimate of `gT`. -/
noncomputable def topC (c : ℝ) (d : ℕ) : ℝ := 2 ^ mult c d *
  ((mult c d).factorial * (1 + 4 * mult c d * derivC c d) ^ mult c d) ^ 2

end Const

/-! ### The geometry of the cells -/

theorem mem_cell_cech {J : Finset V} {x : X} :
    x ∈ D.cech.cell J ↔ x ∈ D.O ∧ ∀ a ∈ J, D.co.ℓ x ∈ D.A.big D.c a := Iff.rfl

theorem coord_mem {v : V} {x : X} (hx : D.co.ℓ x ∈ D.A.big D.c v) (i : κ) : D.co.ℓ x i ∈
    Ioo (D.A.lo v i - D.c * D.A.s v / 16) (D.A.hi v i + D.c * D.A.s v / 16) := hx i

theorem length_le (v : V) (i : κ) : D.A.hi v i + D.c * D.A.s v / 16 -
    (D.A.lo v i - D.c * D.A.s v / 16) ≤ 2 * D.A.s v := by
  have h1 := (D.isCovering.side v i).2
  have h2 := D.isCovering.pos v
  have h3 := mul_le_mul_of_nonneg_right D.isCovering.c_le_one h2.le
  linarith

theorem norm_sub_le {J : Finset V} (hJ : J.Nonempty) {x y : X} (hx : x ∈ D.cech.cell J)
    (hy : y ∈ D.cech.cell J) : ‖x - y‖ ≤ Fintype.card κ * (2 * D.size J) := by
  obtain ⟨v, hv, h1⟩ := D.exists_size_eq hJ
  have h0 := D.size_pos J
  refine Coords.norm_sub_le_of_forall (co := D.co) (by positivity) fun i => ?_
  have h2 := coord_mem (hx.2 v hv) i
  have h3 := coord_mem (hy.2 v hv) i
  have h4 := D.length_le v i
  rw [h1, abs_le]
  constructor <;> linarith [h2.1, h2.2, h3.1, h3.2]

theorem volume_cell_le {J : Finset V} (hJ : J.Nonempty) :
    volume (D.cech.cell J) ≤ ENNReal.ofReal (2 * D.size J) ^ Fintype.card κ := by
  obtain ⟨v, hv, h1⟩ := D.exists_size_eq hJ
  rw [h1]
  exact Coords.volume_le_of_forall (co := D.co) (fun x hx => coord_mem (hx.2 v hv)) (D.length_le v)

variable (D) in
/-- The bound for the number of the boxes which meet a given one. -/
noncomputable def mult : ℕ := Const.mult D.c (Fintype.card κ)

theorem card_meet_le (v : V) : Finset.card {w | D.A.Meet v w} ≤ D.mult :=
  Nat.le_floor (D.isCovering.card_meet_le v)

/-- **The number of the vertices of a simplex is bounded.** -/
theorem Simp.card_le {J : Finset V} (h : D.Simp J) : J.card ≤ D.mult := by
  rcases J.eq_empty_or_nonempty with rfl | ⟨v, hv⟩
  · simp
  · exact (Finset.card_le_card fun w hw => by simpa using h v hv w hw).trans (card_meet_le v)

/-- A point lies in a bounded number of the enlarged boxes. -/
theorem card_mem_le (x : X) : Finset.card {a | x ∈ D.cech.A a} ≤ D.mult := by
  refine Simp.card_le (D := D) fun v hv w hw => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv hw
  exact D.isCovering.meet_of_mem_big hv hw

/-- The number of the simplices with a given vertex is bounded. -/
theorem card_simp_le (v : V) : Finset.card {K : Finset V | v ∈ K ∧ D.Simp K} ≤ 2 ^ D.mult := by
  have h1 : ({K : Finset V | v ∈ K ∧ D.Simp K} : Finset (Finset V)) ⊆
      (Finset.powerset {w | D.A.Meet v w}) := fun K hK => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hK
    exact Finset.mem_powerset.2 fun w hw => by simpa using hK.2 v hK.1 w hw
  refine (Finset.card_le_card h1).trans ?_
  rw [Finset.card_powerset]
  exact Nat.pow_le_pow_right two_pos (card_meet_le v)

variable (D) in
/-- The constant in the bound for the derivatives of the partition of unity. -/
noncomputable def derivC : ℝ := Const.derivC D.c (Fintype.card κ)

theorem derivC_def : D.derivC = (1 + 2 * (10 / D.c) ^ Fintype.card κ) *
    (Fintype.card κ * (128 * BoxFamily.transitionBound / D.c)) := rfl

theorem derivC_nonneg : 0 ≤ D.derivC := by
  have h1 := D.isCovering.c_pos
  have h2 := BoxFamily.transitionBound_nonneg
  rw [derivC_def]
  positivity

/-- **The derivatives of the partition of unity**, at a point of the enlarged box `v`. -/
theorem norm_fderiv_ρ_le {v : V} {x : X} (hx : x ∈ D.O) (hv : D.co.ℓ x ∈ D.A.big D.c v) (a : V) :
    ‖fderiv ℝ (D.cech.ρ a) x‖ ≤ 2 * D.derivC / D.A.s v := by
  have hC := D.derivC_nonneg
  have hs := D.isCovering.pos v
  by_cases ha : D.co.ℓ x ∈ D.A.big D.c a
  · have h1 := D.isCovering.norm_fderiv_part_le D.ε_le D.α_le_β a (D.O_subset x hx)
    have h2 : IsOpen {y : κ → ℝ | ∀ i, D.α i - D.ε < y i ∧ y i < D.β i + D.ε} := by
      have h3 : {y : κ → ℝ | ∀ i, D.α i - D.ε < y i ∧ y i < D.β i + D.ε} =
          Set.pi univ fun i => Ioo (D.α i - D.ε) (D.β i + D.ε) := by
        ext y
        simp
      rw [h3]
      exact isOpen_set_pi finite_univ fun i _ => isOpen_Ioo
    have h3 := ((D.isCovering.contDiffOn_part D.ε_le D.α_le_β a).differentiableOn
      (by simp)).differentiableAt (h2.mem_nhds (D.O_subset x hx))
    have h4 : fderiv ℝ (D.cech.ρ a) x =
        (fderiv ℝ (D.A.part D.c a) (D.co.ℓ x)).comp (D.co.ℓ : X →L[ℝ] κ → ℝ) :=
      (h3.hasFDerivAt.comp x (D.co.ℓ : X →L[ℝ] κ → ℝ).hasFDerivAt).fderiv
    rw [h4]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _)
      D.co.opNorm_le).trans (h1.trans ?_))
    change D.derivC / D.A.s a ≤ _
    rw [div_le_div_iff₀ (D.isCovering.pos a) hs]
    have h5 := D.isCovering.comparable v a (D.isCovering.meet_of_mem_big hv ha)
    nlinarith
  · have h1 : fderiv ℝ (D.cech.ρ a) x = 0 := by
      rw [(D.cech.ρ_eq_zero a x hx ha).fderiv_eq]
      exact fderiv_const_apply 0
    rw [h1, norm_zero]
    positivity

/-- The pointwise estimate of `gT z`, at a point of the enlarged box `v`. -/
theorem norm_gT_le (z : D.cech.Cochains) {J : Finset V} {x : X} (hx : x ∈ D.cech.cell J) {v : V}
    (hv : D.co.ℓ x ∈ D.A.big D.c v) (q : ℕ) : ‖(D.cech.gT z).1 J q x‖ ≤
      q.factorial * (D.mult * (2 * D.derivC / D.A.s v)) ^ q *
        D.cech.starSum z.1 x J (J.card + 1 + q) := by
  have h1 := D.derivC_nonneg
  have h2 := D.isCovering.pos v
  exact CechData.norm_gT_le (by positivity) (norm_fderiv_ρ_le hx.1 hv) (card_mem_le x)
    (fun a => BoxFamily.part_nonneg a _) z hx q

/-! ### The cone operators -/

variable (D) in
/-- The constant in the bound for the cone operators. -/
noncomputable def coneC : ℝ := Const.coneC D.c (Fintype.card κ)

theorem coneC_def : D.coneC = Fintype.card κ * 2 *
    (2 ^ Fintype.card κ * (1 + (256 / D.c) ^ Fintype.card κ)) ^ (1 / 2 : ℝ) := rfl

theorem coneC_nonneg : 0 ≤ D.coneC := by
  have := D.isCovering.c_pos
  rw [coneC_def]
  positivity

/-- **The cone operator of a simplex gains the factor `size J`** in the norm of `L²` on a convex
part of the cell which contains the cube. -/
theorem eLpNorm_contr_le {J : Finset V} (h : J ∉ D.Sp ∧ D.Simp J) {S : Set X}
    (hS : MeasurableSet S) (hSc : Convex ℝ S) (hSJ : S ⊆ D.cech.cell J) (hbS : D.base J ⊆ S)
    {q : ℕ} {f : X → X [⋀^Fin (q + 1)]→L[ℝ] F} (hf : IsFormOn (D.cech.cell J) D.N f) :
    eLpNorm ((D.contr J).k q f) 2 (volume.restrict S) ≤
      ENNReal.ofReal (D.coneC * D.size J) * eLpNorm f 2 (volume.restrict S) := by
  have := FiniteDimensional.proper_real X
  have := Coords.isProbabilityMeasure_unif (co := D.co) (q := D.corner J) (D.side_pos J)
  have hJ : J.Nonempty := Finset.ne_empty_iff_nonempty.1 fun h' =>
    h.1 (by rw [h']; exact D.empty_mem)
  have hs := D.size_pos J
  have hc := D.isCovering.c_pos
  have h1 : AEStronglyMeasurable f (volume.restrict S) :=
    (hf.smooth.continuousOn.mono hSJ).aestronglyMeasurable hS
  have hR : 0 ≤ Fintype.card κ * (2 * D.size J) := by positivity
  have h2 := eLpNorm_coneForm_le_of_convex (Coords.unif_le (co := D.co) (q := D.corner J)
    (D.side_pos J)) one_le_two hS hSc (Coords.ae_unif_mem.mono fun y hy => hbS hy)
    (R := Real.toNNReal (Fintype.card κ * (2 * D.size J)))
    (fun x hx y hy => (D.norm_sub_le hJ (hSJ hx) (hSJ hy)).trans (Real.le_coe_toNNReal _)) h1
  rw [contr_k h]
  refine h2.trans (mul_le_mul_left ?_ _)
  have h3 : volume S ≤ ENNReal.ofReal (2 * D.size J) ^ Fintype.card κ :=
    (measure_mono hSJ).trans (D.volume_cell_le hJ)
  have h4 : ((Real.toNNReal (D.side J ^ Fintype.card κ)⁻¹ : NNReal) : ℝ≥0∞) * volume S ≤
      ENNReal.ofReal ((256 / D.c) ^ Fintype.card κ) := by
    refine (mul_le_mul_right h3 _).trans_eq ?_
    rw [← ENNReal.ofReal_pow (by positivity)]
    change ENNReal.ofReal _ * _ = _
    have h5 := D.side_pos J
    rw [← ENNReal.ofReal_mul (by positivity), ← inv_pow, ← mul_pow, side]
    congr 2
    field_simp
    norm_num
  have h5 : (2 : ℝ≥0∞) ^ Module.finrank ℝ X * (1 + ((Real.toNNReal
      (D.side J ^ Fintype.card κ)⁻¹ : NNReal) : ℝ≥0∞) * volume S) ≤
        ENNReal.ofReal (2 ^ Fintype.card κ * (1 + (256 / D.c) ^ Fintype.card κ)) := by
    rw [D.co.finrank_eq, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add zero_le_one
      (by positivity), ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_ofNat, ENNReal.ofReal_one]
    gcongr
  have h6 : (1 / (2 : ℝ≥0∞).toReal) = (1 / 2 : ℝ) := by simp
  rw [h6]
  refine (mul_le_mul_right (ENNReal.rpow_le_rpow h5 (by norm_num)) _).trans_eq ?_
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num)]
  change ENNReal.ofReal _ * _ = _
  rw [← ENNReal.ofReal_mul hR, coneC_def]
  congr 1
  ring

/-- The mean value over the cube of a simplex. -/
theorem enorm_contr_π_le {J : Finset V} (h : J ∉ D.Sp ∧ D.Simp J) {S : Set X}
    (hS : MeasurableSet S) (hSJ : S ⊆ D.cech.cell J) (hbS : D.base J ⊆ S)
    {f : X → X [⋀^Fin 0]→L[ℝ] F} (hf : IsFormOn (D.cech.cell J) D.N f) :
    ‖(D.contr J).π f‖ₑ ≤ ENNReal.ofReal (D.side J ^ Fintype.card κ)⁻¹ ^ (1 / 2 : ℝ) *
      eLpNorm f 2 (volume.restrict S) := by
  have := FiniteDimensional.proper_real X
  have h1 : AEStronglyMeasurable f (volume.restrict S) :=
    (hf.smooth.continuousOn.mono hSJ).aestronglyMeasurable hS
  rw [contr_π h]
  refine (Coords.enorm_integral_unif_le (D.side_pos J) hbS _).trans (mul_le_mul_right ?_ _)
  refine eLpNorm_mono ?_ fun y => ?_
  · exact (ContinuousAlternatingMap.apply ℝ X F ![]).continuous.comp_aestronglyMeasurable h1
  · simpa using (f y).le_opNorm ![]

/-! ### The estimate of the homotopy -/

variable (D) in
/-- The sum of `‖z K‖` over the simplices `K` with `p` vertices, one of them in `I`. -/
noncomputable def nbSum (z : Finset V → F) (I : Finset V) (p : ℕ) : ℝ :=
  ∑ K with (∃ v ∈ I, v ∈ K) ∧ K.card = p ∧ D.Simp K, ‖z K‖

theorem nbSum_nonneg (z : Finset V → F) (I : Finset V) (p : ℕ) : 0 ≤ D.nbSum z I p :=
  Finset.sum_nonneg fun _ _ => norm_nonneg _

theorem starSum_le_nbSum (z : Finset V → F) {I J : Finset V} (hJ : J.Nonempty) (hJI : J ⊆ I)
    (x : X) (p : ℕ) : D.cech.starSum z x J p ≤ D.nbSum z I p := by
  obtain ⟨v, hv⟩ := hJ
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun K hK => ?_) fun _ _ _ => norm_nonneg _
  have h1 := (Finset.mem_filter.1 hK).2
  exact Finset.mem_filter.2 ⟨Finset.mem_univ K, ⟨v, hJI hv, h1.1 hv⟩, h1.2.1, simp_of_mem h1.2.2.2⟩

/-- The number of the simplices which have a vertex in common with a given one is bounded. -/
theorem card_near_le {I : Finset V} (hI : D.Simp I) :
    Finset.card {K : Finset V | (∃ v ∈ I, v ∈ K) ∧ D.Simp K} ≤ D.mult * 2 ^ D.mult := by
  have h1 : ({K | (∃ v ∈ I, v ∈ K) ∧ D.Simp K} : Finset (Finset V)) ⊆
      I.biUnion fun v => {K | v ∈ K ∧ D.Simp K} := fun K hK => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hK
    obtain ⟨⟨v, hv, hvK⟩, h2⟩ := hK
    exact Finset.mem_biUnion.2 ⟨v, hv, by simpa using ⟨hvK, h2⟩⟩
  exact (Finset.card_le_card h1).trans ((Finset.card_biUnion_le_card_mul _ _ _ fun v _ =>
    card_simp_le v).trans (Nat.mul_le_mul_right _ hI.card_le))

theorem nbSum_sq_le (z : Finset V → F) {I : Finset V} (hI : D.Simp I) (p : ℕ) :
    D.nbSum z I p ^ 2 ≤ (D.mult * 2 ^ D.mult : ℕ) *
      ∑ K with (∃ v ∈ I, v ∈ K) ∧ K.card = p ∧ D.Simp K, ‖z K‖ ^ 2 := by
  refine sq_sum_le_card_mul_sum_sq.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 ?_)
    (Finset.sum_nonneg fun _ _ => by positivity))
  refine (Finset.card_le_card fun K hK => ?_).trans (card_near_le hI)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hK ⊢
  exact ⟨hK.1, hK.2.2⟩

variable (D) in
/-- The constant in the estimate of the homotopy; `Cs` belongs to the special simplices. -/
noncomputable def homC (Cs : ℝ) : ℝ := Const.homC D.c (Fintype.card κ) Cs

theorem homC_def (Cs : ℝ) : D.homC Cs = (D.mult + 1) ^ (D.mult + 1) * (D.mult.factorial *
    (1 + D.mult * (2 * D.derivC) * (2 * D.coneC + Cs)) ^ D.mult) := rfl

/-- **The estimate of the homotopy** on the cochains, for a simplex `I` which is not special. `Λ` is
a convex set which contains the cubes of the faces; the homotopies of the special faces are bounded
in `L²` on their cells, cut with `Λ`. The first term contains the values of `z` near `I`; the second
term comes from the homotopy `K ∅` for the forms on the whole set `D.O`. -/
theorem enorm_hT_le {I : Finset V} (hI : I ∉ D.Sp ∧ D.Simp I) {Λ : Set X} (hΛ : MeasurableSet Λ)
    (hΛc : Convex ℝ Λ) (hb : ∀ J ⊆ I, J ∉ D.Sp → D.base J ⊆ Λ) {Cs : ℝ} (hCs : 0 ≤ Cs)
    (hs : ∀ J ⊆ I, J ∈ D.Sp → J.Nonempty → ∀ q (f : X → X [⋀^Fin (q + 1)]→L[ℝ] F),
      IsFormOn (D.cech.cell J) D.N f →
        eLpNorm ((D.contr J).k q f) 2 (volume.restrict (D.cech.cell J ∩ Λ)) ≤
          ENNReal.ofReal (Cs * D.size I) * eLpNorm f 2 (volume.restrict (D.cech.cell J ∩ Λ)))
    (z : D.cech.Cochains) {p : ℕ} (hp : I.card = p + 1) : ‖(D.cech.hT z).1 I‖ₑ ≤
      ENNReal.ofReal (D.side I ^ Fintype.card κ)⁻¹ ^ (1 / 2 : ℝ) *
        (ENNReal.ofReal (D.homC Cs) * ((ENNReal.ofReal (4 * D.size I) ^ Fintype.card κ) ^
          (1 / 2 : ℝ) * ENNReal.ofReal (D.nbSum z.1 I (p + 2)) +
        ENNReal.ofReal ((2 * D.coneC + Cs) * D.size I) ^ p * ∑ b ∈ I,
          eLpNorm ((D.contr ∅).k p ((D.cech.gT z).1 ∅ (p + 1))) 2
            (volume.restrict (D.cech.cell {b} ∩ Λ)))) := by
  have hI0 : I.Nonempty := by
    rw [← Finset.card_pos, hp]
    exact Nat.succ_pos p
  have hpos := D.size_pos I
  have hC := D.derivC_nonneg
  have hK := D.coneC_nonneg
  have hpm : p + 1 ≤ D.mult := hp ▸ hI.2.card_le
  set S : Finset V → Set X := fun J => D.cech.cell J ∩ Λ with hSdef
  have hm (J : Finset V) : MeasurableSet (S J) := (isOpen_cell J).measurableSet.inter hΛ
  have hS (J : Finset V) : S J ⊆ D.cech.cell J := inter_subset_left
  have hbS (J : Finset V) (hJ : J ⊆ I) (h : J ∉ D.Sp) : D.base J ⊆ S J :=
    subset_inter (base_subset ⟨h, hI.2.mono hJ⟩) (hb J hJ h)
  set R := ENNReal.ofReal ((2 * D.coneC + Cs) * D.size I) with hR
  set f := D.cech.gT z with hf
  set T := ∑ b ∈ I, eLpNorm ((D.contr ∅).k p (f.1 ∅ (p + 1))) 2 (volume.restrict (S {b})) with hT
  set G : ℝ := D.mult.factorial * (1 + D.mult * (2 * D.derivC) * (2 * D.coneC + Cs)) ^ D.mult
    with hG
  have hG1 : 1 ≤ G := by
    have h1 : (1 : ℝ) ≤ D.mult.factorial := Nat.one_le_cast.2 (Nat.factorial_pos _)
    have h0 : 0 ≤ D.mult * (2 * D.derivC) * (2 * D.coneC + Cs) := by positivity
    have h2 : (1 : ℝ) ≤ (1 + D.mult * (2 * D.derivC) * (2 * D.coneC + Cs)) ^ D.mult :=
      one_le_pow₀ (by linarith)
    exact one_le_mul_of_one_le_of_one_le h1 h2
  set M := ENNReal.ofReal G * ((ENNReal.ofReal (4 * D.size I) ^ Fintype.card κ) ^ (1 / 2 : ℝ) *
    ENNReal.ofReal (D.nbSum z.1 I (p + 2)) + R ^ p * T) with hM
  -- the homotopies of the faces
  have hk (J : Finset V) (hJ : J ⊆ I) (hJ0 : J.Nonempty) (q : ℕ) (g : X → X [⋀^Fin (q + 1)]→L[ℝ] F)
      (hg : IsFormOn (D.cech.cell J) D.cech.N g) :
      eLpNorm ((D.cech.K J).k q g) 2 (volume.restrict (S J)) ≤
        R * eLpNorm g 2 (volume.restrict (S J)) := by
    by_cases h : J ∈ D.Sp
    · refine (hs J hJ h hJ0 q g hg).trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
      exact mul_le_mul_of_nonneg_right (by linarith) hpos.le
    · have h1 := hI.2.mono hJ
      refine (eLpNorm_contr_le ⟨h, h1⟩ (hm J) ((D.convex_cell' J).inter hΛc) (hS J) (hbS J hJ h)
        hg).trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
      obtain ⟨v, hv, h2⟩ := D.exists_size_eq hJ0
      have h3 := hI.2.le_two_mul (hJ hv)
      rw [h2]
      nlinarith
  -- the forms `gT z`
  have h1 (J : Finset V) (hJ : J ⊆ I) (hJ0 : J.Nonempty) (q : ℕ) (hq : J.card + q = I.card) :
      R ^ q * eLpNorm (f.1 J q) 2 (volume.restrict (S J)) ≤ M := by
    obtain ⟨v, hv⟩ := hJ0
    have hsv : D.size I ≤ D.A.s v := size_le (hJ hv)
    have hsv' := D.isCovering.pos v
    have hq' : q ≤ D.mult := by omega
    have h2 (x : X) (hx : x ∈ S J) : ‖f.1 J q x‖ ≤
        q.factorial * (D.mult * (2 * D.derivC / D.A.s v)) ^ q * D.nbSum z.1 I (p + 2) := by
      refine (D.norm_gT_le z hx.1 (hx.1.2 v hv) q).trans
        (mul_le_mul_of_nonneg_left ?_ (by positivity))
      rw [show J.card + 1 + q = p + 2 by omega]
      exact starSum_le_nbSum _ ⟨v, hv⟩ hJ x _
    have h3 : volume (S J) ≤ ENNReal.ofReal (4 * D.size I) ^ Fintype.card κ := by
      refine (measure_mono (hS J)).trans ((D.volume_cell_le ⟨v, hv⟩).trans ?_)
      have h4 := hI.2.le_two_mul (hJ hv)
      exact pow_le_pow_left (ENNReal.ofReal_le_ofReal (by linarith [D.size_le hv])) _
    have h4 := eLpNorm_le_of_ae_bound (p := 2) (μ := volume.restrict (S J))
      (aestronglyMeasurable_tot f hm hS J q) ((ae_restrict_mem (hm J)).mono h2)
    rw [Measure.restrict_apply_univ] at h4
    have h5 : (2 : ℝ≥0∞).toReal⁻¹ = (1 / 2 : ℝ) := by simp
    rw [h5] at h4
    have h6 : ((2 * D.coneC + Cs) * D.size I) ^ q *
        (q.factorial * (D.mult * (2 * D.derivC / D.A.s v)) ^ q * D.nbSum z.1 I (p + 2)) ≤
          G * D.nbSum z.1 I (p + 2) := by
      rw [← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (nbSum_nonneg _ _ _)
      have h7 : (2 * D.coneC + Cs) * D.size I * (D.mult * (2 * D.derivC / D.A.s v)) ≤
          D.mult * (2 * D.derivC) * (2 * D.coneC + Cs) := by
        have h8 : D.size I / D.A.s v ≤ 1 := (div_le_one hsv').2 hsv
        calc _ = D.mult * (2 * D.derivC) * (2 * D.coneC + Cs) * (D.size I / D.A.s v) := by ring
          _ ≤ _ := mul_le_of_le_one_right (by positivity) h8
      calc _ = q.factorial * ((2 * D.coneC + Cs) * D.size I *
            (D.mult * (2 * D.derivC / D.A.s v))) ^ q := by
            rw [mul_pow _ (D.mult * (2 * D.derivC / D.A.s v))]
            ring
        _ ≤ D.mult.factorial * (1 + D.mult * (2 * D.derivC) * (2 * D.coneC + Cs)) ^ D.mult := by
            refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
            · exact_mod_cast Nat.factorial_le hq'
            · have h8 : 0 ≤ D.mult * (2 * D.derivC) * (2 * D.coneC + Cs) := by positivity
              have h9 := h7.trans (le_add_of_nonneg_left zero_le_one)
              exact (pow_le_pow_left₀ (by positivity) h9 q).trans
                (pow_le_pow_right₀ (by linarith) hq')
    calc _ ≤ R ^ q * ((ENNReal.ofReal (4 * D.size I) ^ Fintype.card κ) ^ (1 / 2 : ℝ) *
          ENNReal.ofReal (q.factorial * (D.mult * (2 * D.derivC / D.A.s v)) ^ q *
            D.nbSum z.1 I (p + 2))) := by
          refine mul_le_mul_right (h4.trans (mul_le_mul_left ?_ _)) _
          exact ENNReal.rpow_le_rpow h3 (by norm_num)
      _ = (ENNReal.ofReal (4 * D.size I) ^ Fintype.card κ) ^ (1 / 2 : ℝ) *
          ENNReal.ofReal (((2 * D.coneC + Cs) * D.size I) ^ q *
            (q.factorial * (D.mult * (2 * D.derivC / D.A.s v)) ^ q * D.nbSum z.1 I (p + 2))) := by
          rw [ENNReal.ofReal_mul (p := (_ : ℝ) ^ q) (by positivity), ENNReal.ofReal_pow
            (by positivity)]
          ring
      _ ≤ (ENNReal.ofReal (4 * D.size I) ^ Fintype.card κ) ^ (1 / 2 : ℝ) *
          ENNReal.ofReal (G * D.nbSum z.1 I (p + 2)) := by gcongr
      _ = ENNReal.ofReal G * ((ENNReal.ofReal (4 * D.size I) ^ Fintype.card κ) ^ (1 / 2 : ℝ) *
          ENNReal.ofReal (D.nbSum z.1 I (p + 2))) := by
          rw [ENNReal.ofReal_mul (p := G) (zero_le_one.trans hG1)]
          ring
      _ ≤ _ := mul_le_mul_right le_self_add _
  have h0 (b : V) (hb : b ∈ I) (q : ℕ) (hq : 1 + q = I.card) :
      R ^ q * eLpNorm ((D.cech.K ∅).k q (f.1 ∅ (q + 1))) 2 (volume.restrict (S {b})) ≤ M := by
    obtain rfl : q = p := by omega
    have h2 : eLpNorm ((D.contr ∅).k q (f.1 ∅ (q + 1))) 2 (volume.restrict (S {b})) ≤ T :=
      Finset.single_le_sum (f := fun b => eLpNorm ((D.contr ∅).k q (f.1 ∅ (q + 1))) 2
        (volume.restrict (S {b}))) (fun _ _ => zero_le) hb
    calc _ ≤ R ^ q * T := mul_le_mul_right h2 _
      _ ≤ _ := le_add_self
      _ ≤ M := le_mul_of_one_le_left zero_le (by
          rw [← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal hG1)
  have hS' (J : Finset V) (_ : J ⊆ I) (b : V) (_ : b ∈ J) (_ : (J.erase b).Nonempty) :
      S J ⊆ S (J.erase b) := inter_subset_inter_left _ (cell_anti (Finset.erase_subset b J))
  have h2 := eLpNorm_altSum_le hm hS hS' hk h1 h0 hI0 (Fintype.card V + 1)
  rw [hT_apply']
  refine (enorm_contr_π_le hI (hm I) (hS I) (hbS I (Finset.Subset.refl I) hI.1)
    (isFormOn _ I 0)).trans (mul_le_mul_right (h2.trans ?_) _)
  rw [hM, ← mul_assoc]
  refine mul_le_mul_left ?_ _
  rw [homC_def, ENNReal.ofReal_mul (p := ((D.mult : ℝ) + 1) ^ (D.mult + 1)) (by positivity)]
  refine mul_le_mul_left ?_ _
  rw [hp]
  refine (pow_le_pow_left (b := ((D.mult : ℝ≥0∞) + 1)) ?_ _).trans ?_
  · gcongr
  · rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_add (by positivity) zero_le_one,
      ENNReal.ofReal_one, ENNReal.ofReal_natCast]
    exact pow_le_pow_right₀ le_add_self (by omega)

end LeanBridge.BoxComplex.Setup
