/-
Context (true and complete): pure mathematics (estimates of cochains on a grid of boxes, in Lean 4).
Nothing here concerns cryptography or security.

For claims 4.9 and 4.13: sums over the simplices, with weights.

* `Setup.sq_enorm_hT_le`: the estimate of the square of the homotopy for one simplex.
* `Setup.sum_sq_hT_le`: the weighted sum over the simplices of one dimension is bounded by the
  weighted sum of the squares of the cochain and by the integral of the form `Setup.topForm`, the
  value of the homotopy on the whole set.
* `Setup.lintegral_gT_sq_le`: the weighted estimate of the form on the whole set which belongs to a
  cochain.
-/
import LeanBridge.BoxComplexBound
import Geomlib.Analysis.L2Integral

open Set MeasureTheory Filter CechData
open scoped ENNReal Topology Classical

local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace LeanBridge.BoxComplex.Setup

variable {X F V κ : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [MeasurableSpace X] [BorelSpace X] [Fintype κ] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [CompleteSpace F] [Fintype V] [LinearOrder V] {D : Setup X F V κ}

theorem add_sq_le (a b : ℝ≥0∞) : (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by
  rcases eq_or_ne a ⊤ with rfl | ha
  · simp
  rcases eq_or_ne b ⊤ with rfl | hb
  · simp
  lift a to NNReal using ha
  lift b to NNReal using hb
  exact_mod_cast _root_.add_sq_le (a := a) (b := b)

theorem sq_sum_le_card_mul {ι : Type*} (s : Finset ι) (f : ι → ℝ≥0∞) :
    (∑ i ∈ s, f i) ^ 2 ≤ s.card * ∑ i ∈ s, f i ^ 2 := by
  by_cases h : ∀ i ∈ s, f i ≠ ⊤
  · have h1 : ∑ i ∈ s, f i = ((∑ i ∈ s, (f i).toNNReal : NNReal) : ℝ≥0∞) := by
      push_cast
      exact Finset.sum_congr rfl fun i hi => (ENNReal.coe_toNNReal (h i hi)).symm
    have h2 : ∑ i ∈ s, f i ^ 2 = ((∑ i ∈ s, (f i).toNNReal ^ 2 : NNReal) : ℝ≥0∞) := by
      push_cast
      exact Finset.sum_congr rfl fun i hi => by rw [ENNReal.coe_toNNReal (h i hi)]
    rw [h1, h2]
    exact_mod_cast sq_sum_le_card_mul_sum_sq (s := s) (f := fun i => (f i).toNNReal)
  · push Not at h
    obtain ⟨i, hi, h⟩ := h
    have h1 : ∑ i ∈ s, f i ^ 2 = ⊤ :=
      ENNReal.sum_eq_top.2 ⟨i, hi, by rw [h]; simp⟩
    rw [h1, ENNReal.mul_top (by simpa using Finset.ne_empty_of_mem hi)]
    exact le_top

variable (D) in
/-- The constant in the estimate of the square of the homotopy. -/
noncomputable def homS (Cs : ℝ) : ℝ := Const.homS D.c (Fintype.card κ) Cs

theorem homS_def (Cs : ℝ) : D.homS Cs = 2 * D.homC Cs ^ 2 *
    ((512 / D.c) ^ Fintype.card κ * (D.mult * 2 ^ D.mult) +
      (128 / D.c) ^ Fintype.card κ * (1 + (2 * D.coneC + Cs)) ^ (2 * D.mult) * D.mult) := rfl

theorem homC_nonneg {Cs : ℝ} (hCs : 0 ≤ Cs) : 0 ≤ D.homC Cs := by
  have h1 := D.derivC_nonneg
  have h2 := D.coneC_nonneg
  rw [homC_def]
  positivity

theorem homS_nonneg {Cs : ℝ} (hCs : 0 ≤ Cs) : 0 ≤ D.homS Cs := by
  have h1 := D.coneC_nonneg
  have h2 := D.isCovering.c_pos
  rw [homS_def]
  positivity

variable (D) in
/-- The form `k_∅ gT z` of degree `p`. -/
noncomputable def topForm (z : D.cech.Cochains) (p : ℕ) : X → X [⋀^Fin p]→L[ℝ] F :=
  (D.contr ∅).k p ((D.cech.gT z).1 ∅ (p + 1))

theorem isFormOn_topForm (z : D.cech.Cochains) (p : ℕ) :
    IsFormOn (D.cech.cell ∅) D.N (D.topForm z p) :=
  (D.contr ∅).isFormOn_k (isFormOn (D.cech.gT z) ∅ (p + 1))

/-- The estimate of the square of the homotopy. -/
theorem sq_enorm_hT_le {I : Finset V} (hI : I ∉ D.Sp ∧ D.Simp I) {Λ : Set X} (hΛ : MeasurableSet Λ)
    (hΛc : Convex ℝ Λ) (hb : ∀ J ⊆ I, J ∉ D.Sp → D.base J ⊆ Λ) {Cs : ℝ} (hCs : 0 ≤ Cs)
    (hs : ∀ J ⊆ I, J ∈ D.Sp → J.Nonempty → ∀ q (f : X → X [⋀^Fin (q + 1)]→L[ℝ] F),
      IsFormOn (D.cech.cell J) D.N f →
        eLpNorm ((D.contr J).k q f) 2 (volume.restrict (D.cech.cell J ∩ Λ)) ≤
          ENNReal.ofReal (Cs * D.size I) * eLpNorm f 2 (volume.restrict (D.cech.cell J ∩ Λ)))
    (z : D.cech.Cochains) {p : ℕ} (hp : I.card = p + 1) : ‖(D.cech.hT z).1 I‖ₑ ^ 2 ≤
      ENNReal.ofReal (D.homS Cs) *
        (∑ K with (∃ v ∈ I, v ∈ K) ∧ K.card = p + 2 ∧ D.Simp K, ‖z.1 K‖ₑ ^ 2 +
          ENNReal.ofReal (D.size I ^ (2 * p - Fintype.card κ : ℤ)) *
            ∑ b ∈ I, ∫⁻ x in D.cech.cell {b} ∩ Λ, ‖D.topForm z p x‖ₑ ^ 2) := by
  have hhalf (x : ℝ≥0∞) : (x ^ (1 / 2 : ℝ)) ^ 2 = x := by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  have hσ := D.size_pos I
  have hside := D.side_pos I
  have hc := D.isCovering.c_pos
  have hK := D.coneC_nonneg
  have hH := D.homC_nonneg hCs
  have hpm : p + 1 ≤ D.mult := hp ▸ hI.2.card_le
  set N₀ : ℕ := D.mult * 2 ^ D.mult with hN₀
  set S₁ := ∑ K with (∃ v ∈ I, v ∈ K) ∧ K.card = p + 2 ∧ D.Simp K, ‖z.1 K‖ₑ ^ 2 with hS₁
  set S₂ := ∑ b ∈ I, ∫⁻ x in D.cech.cell {b} ∩ Λ, ‖D.topForm z p x‖ₑ ^ 2 with hS₂
  have hN : ENNReal.ofReal (D.nbSum z.1 I (p + 2)) ^ 2 ≤ N₀ * S₁ := by
    rw [← ENNReal.ofReal_pow (nbSum_nonneg _ _ _)]
    refine (ENNReal.ofReal_le_ofReal (D.nbSum_sq_le z.1 hI.2 (p + 2))).trans_eq ?_
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
      ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity]
    congr 1
    refine Finset.sum_congr rfl fun K _ => ?_
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  have hT : (∑ b ∈ I, eLpNorm (D.topForm z p) 2 (volume.restrict (D.cech.cell {b} ∩ Λ))) ^ 2 ≤
      D.mult * S₂ := by
    refine (sq_sum_le_card_mul _ _).trans (mul_le_mul' (Nat.cast_le.2 (hp ▸ hpm))
      (Finset.sum_le_sum fun b _ => (eLpNorm_two_sq ?_).le))
    exact ((D.isFormOn_topForm z p).smooth.continuousOn.mono (inter_subset_left.trans
      (cell_anti (Finset.empty_subset _)))).aestronglyMeasurable
        ((isOpen_cell {b}).measurableSet.inter hΛ)
  have h := pow_le_pow_left (enorm_hT_le hI hΛ hΛc hb hCs hs z hp) 2
  refine h.trans ?_
  change (_ * (_ * (_ * _ + _ ^ p * ∑ b ∈ I, eLpNorm (D.topForm z p) 2
    (volume.restrict (D.cech.cell {b} ∩ Λ))))) ^ 2 ≤ _
  rw [mul_pow, mul_pow, hhalf]
  refine (mul_le_mul' le_rfl (mul_le_mul' le_rfl (add_sq_le _ _))).trans ?_
  rw [mul_pow, mul_pow, hhalf]
  refine (mul_le_mul' le_rfl (mul_le_mul' le_rfl (mul_le_mul' le_rfl
    (add_le_add (mul_le_mul' le_rfl hN) (mul_le_mul' le_rfl hT))))).trans ?_
  have hd : (D.side I ^ Fintype.card κ)⁻¹ = (128 / D.c) ^ Fintype.card κ *
      (D.size I ^ Fintype.card κ)⁻¹ := by
    rw [side, div_pow, mul_pow, div_pow]
    field_simp
  have h1 : ENNReal.ofReal (D.side I ^ Fintype.card κ)⁻¹ * (ENNReal.ofReal (D.homC Cs) ^ 2 *
      (2 * (ENNReal.ofReal (4 * D.size I) ^ Fintype.card κ * N₀))) ≤
        ENNReal.ofReal (D.homS Cs) := by
    rw [← ENNReal.ofReal_pow hH, ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h2 : (D.side I ^ Fintype.card κ)⁻¹ * (4 * D.size I) ^ Fintype.card κ =
        (512 / D.c) ^ Fintype.card κ := by
      rw [hd, mul_pow, show (512 : ℝ) / D.c = 128 / D.c * 4 by ring, mul_pow]
      field_simp
    calc _ = 2 * D.homC Cs ^ 2 * (((D.side I ^ Fintype.card κ)⁻¹ *
          (4 * D.size I) ^ Fintype.card κ) * N₀) := by ring
      _ ≤ _ := by
        rw [h2, homS_def, hN₀]
        push_cast
        exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity)
  have h2 : ENNReal.ofReal (D.side I ^ Fintype.card κ)⁻¹ * (ENNReal.ofReal (D.homC Cs) ^ 2 *
      (2 * ((ENNReal.ofReal ((2 * D.coneC + Cs) * D.size I) ^ p) ^ 2 * D.mult))) ≤
        ENNReal.ofReal (D.homS Cs) *
          ENNReal.ofReal (D.size I ^ (2 * p - Fintype.card κ : ℤ)) := by
    rw [← ENNReal.ofReal_pow hH, ← ENNReal.ofReal_pow (by positivity),
      ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_natCast D.mult,
      ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (D.homS_nonneg hCs)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h3 : (D.size I ^ Fintype.card κ)⁻¹ * (D.size I ^ p) ^ 2 =
        D.size I ^ (2 * p - Fintype.card κ : ℤ) := by
      rw [zpow_sub₀ hσ.ne', zpow_natCast, mul_comm (2 : ℤ), zpow_mul, zpow_natCast, div_eq_mul_inv,
        mul_comm]
      rfl
    have h4 : (2 * D.coneC + Cs) ^ (2 * p) ≤ (1 + (2 * D.coneC + Cs)) ^ (2 * D.mult) := by
      refine (pow_le_pow_left₀ (by positivity) (by linarith) _).trans
        (pow_le_pow_right₀ (by linarith) (by omega))
    calc _ = 2 * D.homC Cs ^ 2 * ((128 / D.c) ^ Fintype.card κ * (2 * D.coneC + Cs) ^ (2 * p) *
          D.mult) * ((D.size I ^ Fintype.card κ)⁻¹ * (D.size I ^ p) ^ 2) := by
          rw [hd, mul_pow]
          ring
      _ ≤ _ := by
        rw [h3, homS_def]
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity))
          (by positivity)
        refine le_add_of_nonneg_of_le (by positivity) ?_
        gcongr
  calc _ = ENNReal.ofReal (D.side I ^ Fintype.card κ)⁻¹ * (ENNReal.ofReal (D.homC Cs) ^ 2 *
        (2 * (ENNReal.ofReal (4 * D.size I) ^ Fintype.card κ * N₀))) * S₁ +
        ENNReal.ofReal (D.side I ^ Fintype.card κ)⁻¹ * (ENNReal.ofReal (D.homC Cs) ^ 2 *
        (2 * ((ENNReal.ofReal ((2 * D.coneC + Cs) * D.size I) ^ p) ^ 2 * D.mult))) * S₂ := by ring
    _ ≤ _ := (add_le_add (mul_le_mul' h1 le_rfl) (mul_le_mul' h2 le_rfl)).trans_eq (by ring)

/-! ### Sums over the simplices -/

/-- The cells of the pairs `b ∈ I` cover each point a bounded number of times. -/
theorem sum_lintegral_le {𝓘 : Finset (Finset V)} (h𝓘 : ∀ I ∈ 𝓘, D.Simp I) {Λ : Finset V → Set X}
    (hΛ : ∀ I ∈ 𝓘, MeasurableSet (Λ I)) {Λ₀ : Set X} (hΛ₀ : ∀ I ∈ 𝓘, Λ I ⊆ Λ₀) (G : X → ℝ≥0∞) :
    ∑ I ∈ 𝓘, ∑ b ∈ I, ∫⁻ x in D.cech.cell {b} ∩ Λ I, G x ≤
      (D.mult * 2 ^ D.mult : ℕ) * ∫⁻ x in D.O ∩ Λ₀, G x := by
  let U : (Finset V × V) → Set X := fun i =>
    if i.1 ∈ 𝓘 ∧ i.2 ∈ i.1 then D.cech.cell {i.2} ∩ Λ i.1 else ∅
  have hU (i : Finset V × V) : MeasurableSet (U i) := by
    by_cases h : i.1 ∈ 𝓘 ∧ i.2 ∈ i.1
    · simp only [U, ite_eq_left h]
      exact (isOpen_cell _).measurableSet.inter (hΛ _ h.1)
    · simp only [U, ite_eq_right h]
      exact MeasurableSet.empty
  have h1 (x : X) : {i | x ∈ U i}.encard ≤ (D.mult * 2 ^ D.mult : ℕ) := by
    have h2 : {i | x ∈ U i} ⊆ ((({b | x ∈ D.cech.A b} : Finset V).sigma fun b =>
        ({I | b ∈ I ∧ D.Simp I} : Finset (Finset V))).image fun i => (i.2, i.1) :
          Finset (Finset V × V)) := by
      intro i hi
      by_cases h : i.1 ∈ 𝓘 ∧ i.2 ∈ i.1
      · simp only [U, mem_ofPred_eq, ite_eq_left h] at hi
        refine Finset.mem_coe.2 (Finset.mem_image.2 ⟨⟨i.2, i.1⟩, ?_, rfl⟩)
        simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hi.1.2 _ (Finset.mem_singleton_self _), h.2, h𝓘 _ h.1⟩
      · simp only [U, mem_ofPred_eq, ite_eq_right h] at hi
        exact hi.elim
    refine (encard_le_encard h2).trans ?_
    rw [encard_coe_eq_coe_finsetCard]
    refine Nat.cast_le.2 (Finset.card_image_le.trans ?_)
    rw [Finset.card_sigma]
    exact (Finset.sum_le_card_nsmul _ _ _ fun b _ => card_simp_le b).trans
      (Nat.mul_le_mul_right _ (card_mem_le x))
  have h2 := Measure.sum_restrict_le (μ := (volume : Measure X)) hU h1
  have h3 : ⋃ i, U i ⊆ D.O ∩ Λ₀ := by
    refine iUnion_subset fun i x hx => ?_
    by_cases h : i.1 ∈ 𝓘 ∧ i.2 ∈ i.1
    · simp only [U, ite_eq_left h] at hx
      exact ⟨hx.1.1, hΛ₀ _ h.1 hx.2⟩
    · simp only [U, ite_eq_right h] at hx
      exact hx.elim
  calc _ = ∑ i : Finset V × V, ∫⁻ x in U i, G x := by
        rw [Fintype.sum_prod_type]
        rw [← Finset.sum_subset (Finset.subset_univ 𝓘)]
        · refine Finset.sum_congr rfl fun I hI => ?_
          rw [← Finset.sum_subset (Finset.subset_univ I)]
          · refine Finset.sum_congr rfl fun b hb => ?_
            simp only [U, ite_eq_left (And.intro hI hb)]
          · intro b _ hb
            simp [U, hb]
        · intro I _ hI
          refine Finset.sum_eq_zero fun b _ => ?_
          simp [U, hI]
    _ = ∫⁻ x, G x ∂Measure.sum fun i => volume.restrict (U i) := by
        rw [lintegral_sum_measure, tsum_fintype]
    _ ≤ ∫⁻ x, G x ∂((D.mult * 2 ^ D.mult : ℕ) • volume.restrict (D.O ∩ Λ₀)) := by
        refine lintegral_mono' (h2.trans ?_) le_rfl
        gcongr
    _ = _ := by rw [lintegral_smul_measure, nsmul_eq_mul]

/-- **The weighted estimate of the homotopy.** The weights `wo` of the simplices `I` and `wi` of the
simplices `K` are comparable for neighbours, and `wo I * size I ^ (2 p - d)` is bounded by the
weight `h` on the cells of `I`. Then the sum of the squares of `hT z` is bounded by the sum of the
squares of `z` and the integral of the form `k_∅ gT z`. -/
theorem sum_sq_hT_le {𝓘 : Finset (Finset V)} {p : ℕ}
    (h𝓘 : ∀ I ∈ 𝓘, I ∉ D.Sp ∧ D.Simp I ∧ I.card = p + 1) {Λ : Finset V → Set X}
    (hΛ : ∀ I ∈ 𝓘, MeasurableSet (Λ I)) (hΛc : ∀ I ∈ 𝓘, Convex ℝ (Λ I)) {Λ₀ : Set X}
    (hΛ₀ : ∀ I ∈ 𝓘, Λ I ⊆ Λ₀) (hb : ∀ I ∈ 𝓘, ∀ J ⊆ I, J ∉ D.Sp → D.base J ⊆ Λ I)
    {Cs : ℝ} (hCs : 0 ≤ Cs) (hs : ∀ I ∈ 𝓘, ∀ J ⊆ I, J ∈ D.Sp → J.Nonempty →
      ∀ q (f : X → X [⋀^Fin (q + 1)]→L[ℝ] F), IsFormOn (D.cech.cell J) D.N f →
        eLpNorm ((D.contr J).k q f) 2 (volume.restrict (D.cech.cell J ∩ Λ I)) ≤
          ENNReal.ofReal (Cs * D.size I) * eLpNorm f 2 (volume.restrict (D.cech.cell J ∩ Λ I)))
    (z : D.cech.Cochains) {wo wi : Finset V → ℝ≥0∞} {h : X → ℝ≥0∞} {A : ℝ≥0∞}
    (hwo : ∀ I ∈ 𝓘, wo I ≠ ⊤)
    (h1 : ∀ I ∈ 𝓘, ∀ K, D.Simp K → K.card = p + 2 → (∃ v ∈ I, v ∈ K) → wo I ≤ A * wi K)
    (h2 : ∀ I ∈ 𝓘, ∀ b ∈ I, ∀ x ∈ D.cech.cell {b} ∩ Λ I,
      wo I * ENNReal.ofReal (D.size I ^ (2 * p - Fintype.card κ : ℤ)) ≤ A * h x) (hA : A ≠ ⊤) :
    ∑ I ∈ 𝓘, wo I * ‖(D.cech.hT z).1 I‖ₑ ^ 2 ≤
      ENNReal.ofReal (D.homS Cs) * (D.mult * 2 ^ D.mult : ℕ) * A *
        (∑ K with D.Simp K ∧ K.card = p + 2, wi K * ‖z.1 K‖ₑ ^ 2 +
          ∫⁻ x in D.O ∩ Λ₀, h x * ‖D.topForm z p x‖ₑ ^ 2) := by
  set H := ENNReal.ofReal (D.homS Cs) with hH
  have h3 (I : Finset V) (hI : I ∈ 𝓘) : wo I * ‖(D.cech.hT z).1 I‖ₑ ^ 2 ≤ H * (A *
      ∑ K with (∃ v ∈ I, v ∈ K) ∧ K.card = p + 2 ∧ D.Simp K, wi K * ‖z.1 K‖ₑ ^ 2) + H * (A *
        ∑ b ∈ I, ∫⁻ x in D.cech.cell {b} ∩ Λ I, h x * ‖D.topForm z p x‖ₑ ^ 2) := by
    obtain ⟨hI1, hI2, hI3⟩ := h𝓘 I hI
    refine (mul_le_mul' le_rfl (sq_enorm_hT_le ⟨hI1, hI2⟩ (hΛ I hI) (hΛc I hI) (hb I hI) hCs
      (hs I hI) z hI3)).trans ?_
    rw [mul_left_comm, mul_add, mul_add]
    refine add_le_add (mul_le_mul' le_rfl ?_) (mul_le_mul' le_rfl ?_)
    · rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun K hK => ?_
      have hK' := (Finset.mem_filter.1 hK).2
      rw [← mul_assoc]
      exact mul_le_mul' (h1 I hI K hK'.2.2 hK'.2.1 hK'.1) le_rfl
    · rw [← mul_assoc, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun b hb => ?_
      rw [← lintegral_const_mul' _ _ (ENNReal.mul_ne_top (hwo I hI) ENNReal.ofReal_ne_top),
        ← lintegral_const_mul' _ _ hA]
      refine setLIntegral_mono' ((isOpen_cell _).measurableSet.inter (hΛ I hI)) fun x hx => ?_
      rw [← mul_assoc]
      exact mul_le_mul' (h2 I hI b hb x hx) le_rfl
  have h4 : ∑ I ∈ 𝓘, ∑ K with (∃ v ∈ I, v ∈ K) ∧ K.card = p + 2 ∧ D.Simp K,
      wi K * ‖z.1 K‖ₑ ^ 2 ≤ (D.mult * 2 ^ D.mult : ℕ) *
        ∑ K with D.Simp K ∧ K.card = p + 2, wi K * ‖z.1 K‖ₑ ^ 2 := by
    rw [Finset.sum_comm' (t' := {K | D.Simp K ∧ K.card = p + 2})
      (s' := fun K => {I ∈ 𝓘 | ∃ v ∈ I, v ∈ K}) (fun I K => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        tauto), Finset.mul_sum]
    refine Finset.sum_le_sum fun K hK => ?_
    have hK' := (Finset.mem_filter.1 hK).2
    rw [Finset.sum_const, nsmul_eq_mul]
    refine mul_le_mul' (Nat.cast_le.2 ((Finset.card_le_card fun I hI => ?_).trans
      (card_near_le hK'.1))) le_rfl
    obtain ⟨hI1, v, hv, hvK⟩ := Finset.mem_filter.1 hI
    exact Finset.mem_filter.2 ⟨Finset.mem_univ I, ⟨v, hvK, hv⟩, (h𝓘 I hI1).2.1⟩
  have h5 := sum_lintegral_le (fun I hI => (h𝓘 I hI).2.1) hΛ hΛ₀
    fun x => h x * ‖D.topForm z p x‖ₑ ^ 2
  refine (Finset.sum_le_sum h3).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.mul_sum]
  refine (add_le_add (mul_le_mul' le_rfl (mul_le_mul' le_rfl h4))
    (mul_le_mul' le_rfl (mul_le_mul' le_rfl h5))).trans_eq ?_
  ring

/-! ### The forms on the whole set -/

variable (D) in
/-- The constant in the estimate of `gT`. -/
noncomputable def topC : ℝ := Const.topC D.c (Fintype.card κ)

theorem topC_def : D.topC = 2 ^ D.mult *
    (D.mult.factorial * (1 + 4 * D.mult * D.derivC) ^ D.mult) ^ 2 := rfl

/-- The pointwise estimate of the form `gT z` on the whole set. -/
theorem sq_norm_gT_le (z : D.cech.Cochains) (q : ℕ) {x : X} (hx : x ∈ D.O) :
    ‖(D.cech.gT z).1 ∅ q x‖ ^ 2 ≤ D.topC * ∑ K with (D.Simp K ∧ K.card = q + 1) ∧ x ∈ D.cech.cell K,
      (D.size K ^ (2 * q))⁻¹ * ‖z.1 K‖ ^ 2 := by
  have hC := D.derivC_nonneg
  have hx' : x ∈ D.cech.cell ∅ := mem_cell_cech.2 ⟨hx, by simp⟩
  obtain ⟨v, hv⟩ : ∃ v, D.co.ℓ x ∈ D.A.big D.c v := by
    by_contra! h
    have h1 := D.cech.sum_ρ x hx
    rw [Finset.sum_eq_zero fun a _ => (D.cech.ρ_eq_zero a x hx (h a)).self_of_nhds] at h1
    exact zero_ne_one h1
  have h1 := D.norm_gT_le z hx' hv q
  have hv0 := D.isCovering.pos v
  set 𝓚 : Finset (Finset V) := {K | (D.Simp K ∧ K.card = q + 1) ∧ x ∈ D.cech.cell K} with h𝓚
  have h2 : D.cech.starSum z.1 x ∅ ((∅ : Finset V).card + 1 + q) ≤ ∑ K ∈ 𝓚, ‖z.1 K‖ := by
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun K hK => ?_) fun _ _ _ => norm_nonneg _
    have h3 := (Finset.mem_filter.1 hK).2
    refine Finset.mem_filter.2 ⟨Finset.mem_univ K, ⟨simp_of_mem h3.2.2.2, ?_⟩, h3.2.2⟩
    rw [h3.2.1, Finset.card_empty]
    omega
  set B : ℝ := D.mult.factorial * (1 + 4 * D.mult * D.derivC) ^ D.mult with hB
  have h3 : ‖(D.cech.gT z).1 ∅ q x‖ ≤ ∑ K ∈ 𝓚, B * ((D.size K ^ q)⁻¹ * ‖z.1 K‖) := by
    refine h1.trans ((mul_le_mul_of_nonneg_left h2 (by positivity)).trans ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun K hK => ?_
    obtain ⟨⟨hK1, hK2⟩, hK3⟩ := (Finset.mem_filter.1 hK).2
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    have hK0 := D.size_pos K
    have hq : q ≤ D.mult := by
      have := hK1.card_le
      omega
    obtain ⟨w, hw, h4⟩ := D.exists_size_eq (Finset.card_pos.1 (by rw [hK2]; exact q.succ_pos))
    have h5 : D.size K ≤ 2 * D.A.s v := h4 ▸
      D.isCovering.comparable w v (D.isCovering.meet_of_mem_big (hK3.2 w hw) hv)
    have h6 : 2 * D.derivC / D.A.s v ≤ 4 * D.derivC * (D.size K)⁻¹ := by
      rw [← div_eq_mul_inv, div_le_div_iff₀ hv0 hK0]
      nlinarith
    calc _ ≤ q.factorial * (D.mult * (4 * D.derivC * (D.size K)⁻¹)) ^ q := by gcongr
      _ = q.factorial * (4 * D.mult * D.derivC) ^ q * (D.size K ^ q)⁻¹ := by
          rw [← inv_pow, mul_assoc (q.factorial : ℝ), ← mul_pow]
          ring
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          refine mul_le_mul (Nat.cast_le.2 (Nat.factorial_le hq)) ?_ (by positivity)
            (by positivity)
          have h7 : 0 ≤ 4 * D.mult * D.derivC := by positivity
          exact (pow_le_pow_left₀ h7 (by linarith) q).trans (pow_le_pow_right₀ (by linarith) hq)
  have h4 : (𝓚.card : ℝ) ≤ 2 ^ D.mult := by
    have h5 : 𝓚 ⊆ ({a | x ∈ D.cech.A a} : Finset V).powerset := fun K hK =>
      Finset.mem_powerset.2 fun a ha => Finset.mem_filter.2 ⟨Finset.mem_univ a,
        (Finset.mem_filter.1 hK).2.2.2 a ha⟩
    have h6 := Finset.card_le_card h5
    rw [Finset.card_powerset] at h6
    exact_mod_cast h6.trans (Nat.pow_le_pow_right two_pos (card_mem_le x))
  refine (pow_le_pow_left₀ (norm_nonneg _) h3 2).trans (sq_sum_le_card_mul_sum_sq.trans
    ((mul_le_mul_of_nonneg_right h4 (Finset.sum_nonneg fun _ _ => by positivity)).trans_eq ?_))
  rw [topC_def, mul_assoc, ← hB]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun K _ => ?_
  rw [mul_pow, mul_pow (D.size K ^ q)⁻¹, inv_pow, ← pow_mul, mul_comm q]

theorem topC_nonneg : 0 ≤ D.topC := by
  have := D.derivC_nonneg
  rw [topC_def]
  positivity

/-- **The weighted estimate of the form `gT z`** on the whole set. -/
theorem lintegral_gT_sq_le (z : D.cech.Cochains) (q : ℕ) {Λ₀ : Set X} (hΛ₀ : MeasurableSet Λ₀)
    {h : X → ℝ≥0∞} (hh : Measurable h) {wi : Finset V → ℝ≥0∞} {A : ℝ≥0∞}
    (h1 : ∀ K, z.1 K ≠ 0 → D.Simp K → K.card = q + 1 →
      ENNReal.ofReal (D.size K ^ (2 * q))⁻¹ * ∫⁻ x in D.cech.cell K ∩ Λ₀, h x ≤ A * wi K) :
    ∫⁻ x in D.O ∩ Λ₀, h x * ‖(D.cech.gT z).1 ∅ q x‖ₑ ^ 2 ≤ ENNReal.ofReal D.topC * A *
      ∑ K with D.Simp K ∧ K.card = q + 1, wi K * ‖z.1 K‖ₑ ^ 2 := by
  have hC := D.topC_nonneg
  let c (K : Finset V) : ℝ≥0∞ := ENNReal.ofReal (D.size K ^ (2 * q))⁻¹ * ‖z.1 K‖ₑ ^ 2
  have h2 (x : X) (hx : x ∈ D.O ∩ Λ₀) : h x * ‖(D.cech.gT z).1 ∅ q x‖ₑ ^ 2 ≤
      ENNReal.ofReal D.topC * ∑ K with D.Simp K ∧ K.card = q + 1,
        (D.cech.cell K).indicator (fun x => h x * c K) x := by
    have h3 := ENNReal.ofReal_le_ofReal (sq_norm_gT_le z q hx.1)
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, ENNReal.ofReal_mul hC,
      ENNReal.ofReal_sum_of_nonneg fun K _ => by have := D.size_pos K; positivity] at h3
    refine (mul_le_mul' le_rfl h3).trans_eq ?_
    rw [mul_left_comm, ← Finset.filter_filter, Finset.sum_filter, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun K _ => ?_
    by_cases hK : x ∈ D.cech.cell K
    · rw [ite_eq_left hK, indicator_of_mem hK, ENNReal.ofReal_mul (by
        have := D.size_pos K; positivity), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    · rw [ite_eq_right hK, indicator_of_notMem hK, mul_zero]
  have hO : MeasurableSet (D.O ∩ Λ₀) := D.isOpen_O.measurableSet.inter hΛ₀
  refine (setLIntegral_mono' hO h2).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_finsetSum _ fun K _ =>
    (hh.mul_const _).indicator (isOpen_cell K).measurableSet, mul_assoc]
  refine mul_le_mul' le_rfl ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun K hK => ?_
  have hK' := (Finset.mem_filter.1 hK).2
  rw [lintegral_indicator (isOpen_cell K).measurableSet, Measure.restrict_restrict
    (isOpen_cell K).measurableSet, lintegral_mul_const _ hh]
  by_cases h0 : z.1 K = 0
  · simp [c, h0]
  have h3 : D.cech.cell K ∩ (D.O ∩ Λ₀) ⊆ D.cech.cell K ∩ Λ₀ :=
    inter_subset_inter_right _ inter_subset_right
  calc _ ≤ (∫⁻ x in D.cech.cell K ∩ Λ₀, h x) * c K :=
        mul_le_mul' (lintegral_mono_set h3) le_rfl
    _ = (ENNReal.ofReal (D.size K ^ (2 * q))⁻¹ * ∫⁻ x in D.cech.cell K ∩ Λ₀, h x) *
          ‖z.1 K‖ₑ ^ 2 := by
        simp only [c]
        ring
    _ ≤ (A * wi K) * ‖z.1 K‖ₑ ^ 2 := mul_le_mul' (h1 K h0 hK'.1 hK'.2) le_rfl
    _ = _ := mul_assoc _ _ _

end LeanBridge.BoxComplex.Setup
