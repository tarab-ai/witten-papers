/-
Context (true and complete): pure mathematics (cochains on a grid of cells, in Lean 4).
Nothing here concerns cryptography or security.

Lemma 16.4 (`l:gridK`) of `papers/hausel-all/hausel-all.tex` (file `part2-forms.tex`), in `L²`:
an addition to claim 4.9 which claim 4.13 uses for formula (e:KK).

* `bottomCochains`, `bottomPart`, `meanLoss`: the definitions of the plan.
* `setupQ`: the double complex for the bases of the bottom cells, a covering of the box `D`; the
  homotopy on the whole box is the averaged cone operator.
* `lemma_16_4`: the contraction of the complex of the cochains on the bottom simplices.

Differences to the paper:
* Only `q = 2`, with the weights `(s / r) ^ β` and `(s / r) ^ (-β)`, `0 ≤ β ≤ 1 / 2`, instead of the
  norms with the exponents `q₁ < q₂` and general weights. In the paper the bound of formula (e:KK)
  follows from the lemma with Hölder's inequality for the sums; here it is the lemma itself.
* `m = 2 n` is any number `≥ 1`; for `m = 0` the statement is false (docstring of the lemma).
* The homotopy is not written as a sum `k' + k''`: both parts have the bound with the loss
  `meanLoss`, since `s ² (r / s) ^ (4 β) ≤ r ²`.
* The bound of the cone operator is Schur's test with weights in the library
  (`Geomlib/Forms/ConeWeight.lean`), without the kernel `|y| ^ (1 - 2 n)` and Young's inequality for
  convolutions.
-/
import LeanBridge.BoxComplexWeight
import LeanBridge.GridMain

open Set MeasureTheory CechData
open scoped ENNReal NNReal Classical

namespace LeanBridge.Grid

open LeanCore BoxComplex HalfSpace

variable {m : ℕ} {V : Type*} [Fintype V] [LinearOrder V]

/-! ### Definitions -/

/-- The cochains on the bottom simplices: the complex `C(𝒦)` of Step 3. -/
def bottomCochains (A : V → Cell m) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    Submodule ℝ ((nerve A).S → E) where
  carrier := {z | ∀ I, ¬ IsBottom I → z I = 0}
  add_mem' := fun {_ _} ha hb I hI => by rw [Pi.add_apply, ha I hI, hb I hI, add_zero]
  zero_mem' := fun _ _ => rfl
  smul_mem' := fun c x hx I hI => by rw [Pi.smul_apply, hx I hI, smul_zero]

open Classical in
/-- The part of a cochain on the bottom simplices. -/
noncomputable def bottomPart (A : V → Cell m) (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] : Module.End ℝ ((nerve A).S → E) where
  toFun z I := if IsBottom I then z I else 0
  map_add' x y := by
    ext I
    by_cases h : IsBottom I <;> simp only [h, ite_true, ite_false, Pi.add_apply, add_zero]
  map_smul' c x := by
    ext I
    by_cases h : IsBottom I <;>
      simp only [h, ite_true, ite_false, Pi.smul_apply, smul_zero, RingHom.id_apply]

open Classical in
/-- `1 +` the mean value of `(r / s) ^ (4 m β)` over `D`, `s` the size of the bottom cell over a
point, up to the factor `|D| / r₂ ^ m`. -/
noncomputable def meanLoss (A : V → Cell m) (r r₂ β : ℝ) : ℝ :=
  1 + ∑ v, if (A v).bottom then (A v).s ^ m * (r / (A v).s) ^ (4 * m * β) / r₂ ^ m else 0

/-! ### The double complex of the bottom cells -/

/-- The bottom cells. -/
abbrev Bot (A : V → Cell m) := {v // (A v).bottom = true}

/-- The inclusion of the bottom cells. -/
abbrev botEmb (A : V → Cell m) : Bot A ↪o V := OrderEmbedding.subtype _

section Data

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {A : V → Cell m}
  {a b : Fin m → ℝ} {r c₁ ε : ℝ}

/-- **The data of the double complex** for the bases of the bottom cells. -/
noncomputable def setupQ (h : IsGrid A a b r c₁) (hc : 0 < c₁) (hc' : c₁ ≤ 1) (hr : 0 < r)
    (hε : 0 < ε) (hεs : ∀ v, ε ≤ c₁ * (A v).s / 64) {B : Set (WS m)} (hBc : IsCompact B)
    (hB₀ : B.Nonempty) (hBD : B ⊆ openBox a b ε) {ρ : Measure (WS m)} [IsProbabilityMeasure ρ]
    (hB : ∀ᵐ y ∂ρ, y ∈ B) (hab : ∀ i, a i ≤ b i) : Setup (WS m) E (Bot A) (Fin m) :=
  .ofTop (coordsW m) (bottomBoxes A) a b c₁ ε
    (.cone (isOpen_openBox a b ε) (convex_openBox a b ε) hBc hBD hB (disjoint_empty _))
    (fun e => FormContraction.cone_π_constForm e) (h.isCovering_bottom hc hc' hr.le) hab
    (fun v => hεs v) (isOpen_openBox a b ε) (convex_openBox a b ε) (hB₀.mono hBD)
    (fun x hx i => by
      have h1 := hx i
      rw [coordsW_apply] at h1
      exact ⟨by linarith [h1.1], by linarith [h1.2]⟩)
    (fun x hx i => by simpa using hx i)

variable (h : IsGrid A a b r c₁) (hc : 0 < c₁) (hc' : c₁ ≤ 1) (hr : 0 < r) (hε : 0 < ε)
  (hεs : ∀ v, ε ≤ c₁ * (A v).s / 64) {B : Set (WS m)} (hBc : IsCompact B) (hB₀ : B.Nonempty)
  (hBD : B ⊆ openBox a b ε) {ρ : Measure (WS m)} [IsProbabilityMeasure ρ] (hB : ∀ᵐ y ∂ρ, y ∈ B)
  (hab : ∀ i, a i ≤ b i)

local notation "𝒟" => setupQ (E := E) h hc hc' hr hε hεs hBc hB₀ hBD hB hab

theorem setupQ_k (p : ℕ) (f : WS m → WS m [⋀^Fin (p + 1)]→L[ℝ] E) :
    ((𝒟).contr ∅).k p f = coneForm ρ f := congrFun (Setup.ofTop_k p) f

theorem setupQ_π (f : WS m → WS m [⋀^Fin 0]→L[ℝ] E) :
    ((𝒟).contr ∅).π f = ∫ y, f y ![] ∂ρ := congrFun Setup.ofTop_π f

theorem matches_setupQ : Matches 𝒟 A (botEmb A) where
  simp_iff J hJ := by
    constructor
    · intro h1 v hv w hw
      exact (h.meet_bottom_iff hc v w).2 ((h.meet_iff hc v.1 w.1).2
        ((Finset.mem_filter.1 h1).2.2 _ (Finset.mem_map_of_mem _ hv) _
          (Finset.mem_map_of_mem _ hw)))
    · intro h1
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, hJ.map, fun v' hv' w' hw' => ?_⟩
      obtain ⟨v, hv, rfl⟩ := Finset.mem_map.1 hv'
      obtain ⟨w, hw, rfl⟩ := Finset.mem_map.1 hw'
      exact (h.meet_iff hc v.1 w.1).1 ((h.meet_bottom_iff hc v w).1 (h1 v hv w hw))
  s_eq _ := rfl

theorem active_setupQ_iff (I : (nerve A).S) : Active 𝒟 (botEmb A) I ↔ IsBottom I := by
  constructor
  · rintro ⟨J, -, h1⟩ v hv
    rw [← h1] at hv
    obtain ⟨w, -, rfl⟩ := Finset.mem_map.1 hv
    exact w.2
  · intro h1
    have h2 : (I.1.subtype fun v => (A v).bottom = true).map (botEmb A).toEmbedding = I.1 :=
      Finset.subtype_map_of_mem h1
    have h3 : (I.1.subtype fun v => (A v).bottom = true).Nonempty := by
      rw [← Finset.map_nonempty (f := (botEmb A).toEmbedding), h2]
      exact (nerve A).ne _ I.2
    exact ⟨_, Or.inr ⟨fun h4 => Finset.ne_empty_iff_nonempty.2 h3 (mem_singleton_iff.1 h4),
      ((matches_setupQ (E := E) h hc hc' hr hε hεs hBc hB₀ hBD hB hab).simp_iff _ h3).1 (by
        rw [h2]
        exact I.2)⟩, h2⟩

end Data

/-! ### The estimates -/

section Bounds

variable {V' E : Type*} [Fintype V'] [LinearOrder V'] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] {A : V → Cell m} {D : Setup (WS m) E V' (Fin m)} {ι : V' ↪o V} {r β : ℝ}

/-- The homotopy depends on the values of the cochain on the active simplices only. -/
theorem kN_congr {z w : (nerve A).S → E} (h : ∀ I, Active D ι I → z I = w I) :
    kN D ι A z = kN D ι A w := by
  have h1 : up D ι z = up D ι w := by
    refine Subtype.ext (funext fun J => ?_)
    by_cases hJ : J ∈ D.cech.P
    · rw [up_of_mem _ hJ, up_of_mem _ hJ, raw, raw]
      split_ifs with h2
      · exact h _ ⟨J, hJ, rfl⟩
      · rfl
    · rw [(up D ι z).2 _ hJ, (up D ι w).2 _ hJ]
  change down D ι (D.cech.hT (up D ι z)) = down D ι (D.cech.hT (up D ι w))
  rw [h1]

variable (D r β) in
/-- `1 + S ∫ W ^ (4 m)`, the loss in the estimate of the cone operator. -/
noncomputable def lossQ (S : ℝ≥0) : ℝ≥0∞ :=
  1 + S * ∫⁻ x in D.O, D.lossW r β x ^ (2 * m)

/-- **The homotopy** from the weight `β` to the weight `-β`. -/
theorem ofReal_cn_kN_sq_le (hD : Matches D A ι) (hSp : ∀ J ∈ D.Sp, J = ∅) (hs : ∀ v, 0 < (A v).s)
    (hsr : ∀ v, (A v).s ≤ r) (hr : 0 < r) (hβ : 0 ≤ β) (hβ1 : β ≤ 1 / 2) {ρ : Measure (WS m)}
    [IsProbabilityMeasure ρ] {S R : ℝ≥0} {B : Set (WS m)}
    (hk : ∀ p f, (D.contr ∅).k p f = coneForm ρ f) (hρ : ρ ≤ S • volume) (hm : 0 < m)
    (hBO : B ⊆ D.O) (hB : ∀ᵐ y ∂ρ, y ∈ B) (hR : ∀ x ∈ D.O, ∀ y ∈ B, ‖x - y‖ ≤ R)
    (z : (nerve A).S → E) : ENNReal.ofReal (cn 0 r 0 (-β) (kN D ι A z)) ^ 2 ≤
      ENNReal.ofReal (D.homS 0) * (D.mult * 2 ^ D.mult : ℕ) *
        ENNReal.ofReal (2 ^ (m + 2 * D.mult + 2)) * (ENNReal.ofReal (r ^ 2) +
          2 ^ (m + 2) * R ^ 2 * lossQ D r β S ^ 2 * (ENNReal.ofReal D.topC * 2 ^ m)) *
            ENNReal.ofReal (cn 0 r 0 β z) ^ 2 := by
  have hsr' (v : V') : D.A.s v ≤ r := by
    rw [hD.s_eq]
    exact hsr _
  rw [ofReal_cn_sq hs hr, ofReal_cn_sq hs hr]
  refine hD.sum_kN_le (fun J _ hJ hJ' => Finset.ne_empty_iff_nonempty.2 hJ (hSp J hJ'))
    (wo := fun p σ => ENNReal.ofReal (cw m 0 r 0 (-β) p σ))
    (wi := fun p σ => ENNReal.ofReal (cw m 0 r 0 β p σ)) z fun p => ?_
  refine D.sum_sq_hT_loss_le hSp hsr' hβ hβ1 (up D ι z) p ?_
  refine (D.lintegral_topForm_le hk hρ hm hBO hB hR hsr' hβ (up D ι z) p).trans ?_
  rw [mul_assoc _ (_ * _)]
  exact mul_le_mul' le_rfl (D.lintegral_gT_le hr (up D ι z) (p + 1))

/-- **The functional**, with the weight `β`. -/
theorem enorm_pN_sq_le (hD : Matches D A ι) (hs : ∀ v, 0 < (A v).s) (hsr : ∀ v, (A v).s ≤ r)
    (hr : 0 < r) (hβ : 0 ≤ β) {ρ : Measure (WS m)} [IsProbabilityMeasure ρ] {S : ℝ≥0}
    {B : Set (WS m)} (hπ : ∀ f, (D.contr ∅).π f = ∫ y, f y ![] ∂ρ) (hρ : ρ ≤ S • volume)
    (hm : 0 < m) (hBO : B ⊆ D.O) (hB : ∀ᵐ y ∂ρ, y ∈ B) (z : (nerve A).S → E) :
    ‖pN D ι A z‖ₑ ^ 2 ≤ lossQ D r β S * (S * (ENNReal.ofReal D.topC * 2 ^ m)) *
      ENNReal.ofReal (cn 0 r 0 β z) ^ 2 := by
  have hsr' (v : V') : D.A.s v ≤ r := by
    rw [hD.s_eq]
    exact hsr _
  set f := (D.cech.gT (up D ι z)).1 ∅ 0 with hf
  have hOm := D.isOpen_O.measurableSet
  have hfc : ContinuousOn f D.O := (isFormOn (D.cech.gT (up D ι z)) ∅ 0).smooth.continuousOn.mono
    fun x hx => Setup.mem_cell_cech.2 ⟨hx, by simp⟩
  have hρO : ρ ≤ S • volume.restrict D.O := by
    rw [← Measure.restrict_smul, ← Measure.restrict_eq_self_of_ae_mem (hB.mono fun y hy => hBO hy)]
    exact Measure.restrict_mono subset_rfl hρ
  have hlin (g : WS m → ℝ≥0∞) : ∫⁻ y, g y ∂ρ ≤ S * ∫⁻ y in D.O, g y := by
    refine (lintegral_mono' hρO le_rfl).trans_eq ?_
    rw [lintegral_smul_measure]
    rfl
  have h1 : ‖pN D ι A z‖ₑ ≤ ∫⁻ y, ‖f y‖ₑ ∂ρ := by
    rw [pN_apply, hT_empty]
    change ‖(D.contr ∅).π f‖ₑ ≤ _
    rw [hπ]
    refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun y => ?_)
    rw [← ofReal_norm, ← ofReal_norm]
    refine ENNReal.ofReal_le_ofReal (((f y).le_opNorm _).trans_eq ?_)
    simp
  have h2 : (∫⁻ y, ‖f y‖ₑ ∂ρ) ^ 2 ≤ (∫⁻ y, D.lossW r β y ∂ρ) *
      ∫⁻ y, (D.lossW r β y)⁻¹ * ‖f y‖ₑ ^ 2 ∂ρ := by
    have h3 : AEStronglyMeasurable f ρ :=
      ((hfc.aestronglyMeasurable hOm).smul_measure S).mono_measure hρO
    refine ConeWeight.sq_lintegral_le_mul Setup.measurable_lossW.aemeasurable
      (Setup.measurable_lossW.inv.aemeasurable.mul (h3.eNorm.pow_const 2)) (hB.mono fun y hy => ?_)
    rw [← mul_assoc, ENNReal.mul_inv_cancel (one_pos.trans_le
      (Setup.one_le_lossW hsr' hβ (hBO hy))).ne' (Setup.lossW_ne_top y), one_mul]
  have h3 : ∫⁻ y, D.lossW r β y ∂ρ ≤ lossQ D r β S := by
    refine (hlin _).trans (le_add_left (mul_le_mul' le_rfl (setLIntegral_mono' hOm fun y hy => ?_)))
    exact le_self_pow₀ (Setup.one_le_lossW hsr' hβ hy) (by omega)
  have h4 : ∫⁻ y, (D.lossW r β y)⁻¹ * ‖f y‖ₑ ^ 2 ∂ρ ≤
      S * (ENNReal.ofReal D.topC * 2 ^ m * ENNReal.ofReal (cn 0 r 0 β z) ^ 2) := by
    refine (hlin _).trans (mul_le_mul' le_rfl ((D.lintegral_gT_le hr (up D ι z) 0).trans
      (mul_le_mul' le_rfl ?_)))
    rw [ofReal_cn_sq hs hr]
    exact hD.sum_up_le (wi := fun p σ => ENNReal.ofReal (cw m 0 r 0 β p σ)) z 0
  refine (pow_le_pow_left h1 2).trans (h2.trans ((mul_le_mul' h3 h4).trans_eq ?_))
  ring

end Bounds

/-! ### The loss -/

section Loss

variable {A : V → Cell m} {r r₂ β : ℝ}

theorem one_le_meanLoss (hs : ∀ v, 0 < (A v).s) (hr : 0 < r) (hr₂ : 0 < r₂) :
    1 ≤ meanLoss A r r₂ β := by
  refine le_add_of_nonneg_right (Finset.sum_nonneg fun v _ => ?_)
  have := hs v
  split_ifs
  · positivity
  · exact le_rfl

theorem sum_bottom_eq (hr₂ : 0 < r₂) : ∑ v : Bot A, (A v.1).s ^ m * (r / (A v.1).s) ^ (4 * m * β) =
    r₂ ^ m * (meanLoss A r r₂ β - 1) := by
  rw [meanLoss, add_sub_cancel_left, Finset.mul_sum, ← Finset.sum_subtype
    (Finset.univ.filter fun v => (A v).bottom = true) (by simp)
    (fun v => (A v).s ^ m * (r / (A v).s) ^ (4 * m * β)), Finset.sum_filter]
  refine Finset.sum_congr rfl fun v _ => ?_
  split_ifs
  · rw [mul_div_cancel₀ _ (by positivity)]
  · exact (mul_zero _).symm

/-- The loss in the estimate of the cone operator is bounded by `meanLoss`. -/
theorem lossQ_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {D : Setup (WS m) E (Bot A) (Fin m)} (hD : ∀ v, D.A.s v = (A v.1).s) (hm : 0 < m)
    (hs : ∀ v, 0 < (A v).s) (hr : 0 < r) (hr₂ : 0 < r₂) {r₁ C₁ : ℝ} (hr₁ : 0 < r₁)
    (hr₁₂ : r₁ ≤ r₂) (hC₁ : 0 ≤ C₁) : lossQ D r β (Real.toNNReal (C₁ / r₁ ^ m)) ≤
      ENNReal.ofReal ((1 + C₁ * (D.mult ^ (2 * m - 1) * 2 ^ m)) * ((r₂ / r₁) ^ m *
        meanLoss A r r₂ β)) := by
  have hL := one_le_meanLoss (β := β) hs hr hr₂
  have hT : 1 ≤ (r₂ / r₁) ^ m := one_le_pow₀ ((one_le_div hr₁).2 hr₁₂)
  have h1 : ∑ v, ENNReal.ofReal (D.A.s v ^ m * (r / D.A.s v) ^ (2 * β * (2 * m : ℕ))) =
      ENNReal.ofReal (r₂ ^ m * (meanLoss A r r₂ β - 1)) := by
    rw [← sum_bottom_eq hr₂, ENNReal.ofReal_sum_of_nonneg fun v _ => by
      have := hs v.1
      positivity]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [hD]
    congr 3
    push_cast
    ring
  have h2 := D.lintegral_lossW_pow_le (β := β) hr (n := 2 * m) (by omega)
  rw [h1] at h2
  refine (add_le_add le_rfl (mul_le_mul' le_rfl h2)).trans ?_
  have h3 : ((D.mult : ℝ≥0∞) ^ (2 * m - 1) * 2 ^ m) =
      ENNReal.ofReal (D.mult ^ (2 * m - 1) * 2 ^ m) := by
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity),
      ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat]
  rw [h3]
  change 1 + ENNReal.ofReal (C₁ / r₁ ^ m) * _ ≤ _
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (by
      have := sub_nonneg.2 hL
      positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  set N : ℝ := D.mult ^ (2 * m - 1) * 2 ^ m with hN
  have h4 : C₁ / r₁ ^ m * (N * (r₂ ^ m * (meanLoss A r r₂ β - 1))) =
      C₁ * N * ((r₂ / r₁) ^ m * (meanLoss A r r₂ β - 1)) := by
    rw [div_pow]
    ring
  rw [h4, add_mul, one_mul]
  refine add_le_add (one_le_mul_of_one_le_of_one_le hT hL) ?_
  gcongr
  linarith

/-- The bound of the constant cochain. -/
theorem cn_bottomPart_j₁_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : Fin m → ℝ} {c₁ : ℝ} (h : IsGrid A a b r c₁) (hc : 0 < c₁) (hm : 0 < m) (hr : 0 < r)
    (hr₂ : 0 < r₂) (hβ : 0 ≤ β) (x : E) : cn 0 r 0 (-β) (bottomPart A E (j₁ A E x)) ≤
      r₂ ^ ((m : ℝ) / 2) * meanLoss A r r₂ β * ‖x‖ := by
  have hL := one_le_meanLoss (β := β) h.pos hr hr₂
  have hL0 : 0 ≤ meanLoss A r r₂ β := zero_le_one.trans hL
  refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
  rw [cn_sq_of_vertices h hc 0 (-β) (z := bottomPart A E (j₁ A E x)) fun I hI => by
    change (if IsBottom I then (if I.1.card = 1 then x else 0) else 0) = 0
    rw [ite_eq_right hI, ite_self]]
  have h1 : ∑ v, cw m 0 r 0 (-β) 0 (A v).s *
      ‖bottomPart A E (j₁ A E x) ⟨{v}, h.singleton_mem hc v⟩‖ ^ 2 ≤
        r₂ ^ m * (meanLoss A r r₂ β - 1) * ‖x‖ ^ 2 := by
    rw [meanLoss, add_sub_cancel_left, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_le_sum fun v _ => ?_
    have hv := h.pos v
    by_cases hb : (A v).bottom = true
    · have h2 : bottomPart A E (j₁ A E x) ⟨{v}, h.singleton_mem hc v⟩ = x := by
        change (if IsBottom _ then (if ({v} : Finset V).card = 1 then x else 0) else 0) = x
        have h6 : IsBottom ⟨{v}, h.singleton_mem hc v⟩ := fun w hw => by
          rw [Finset.mem_singleton.1 hw]
          exact hb
        rw [ite_eq_left h6, Finset.card_singleton, ite_eq_left rfl]
      rw [h2, ite_eq_left hb]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      have h3 : ((A v).s / r) ^ (2 * -β) = (r / (A v).s) ^ (2 * β) := by
        rw [mul_neg, Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity), inv_div]
      have h4 : (r / (A v).s) ^ (2 * β) ≤ (r / (A v).s) ^ (4 * m * β) := by
        refine Real.rpow_le_rpow_of_exponent_le ((one_le_div hv).2 (h.s_le hc v)) ?_
        have h5 : (1 : ℝ) ≤ m := Nat.one_le_cast.2 hm
        nlinarith
      have h5 : (A v).s ^ ((m : ℤ) + 2 * (0 - (0 : ℕ) - 0)) = (A v).s ^ m := by
        rw [← zpow_natCast]
        congr 1
      rw [cw, h3, h5, mul_div_cancel₀ _ (by positivity)]
      gcongr
    · have h2 : bottomPart A E (j₁ A E x) ⟨{v}, h.singleton_mem hc v⟩ = 0 :=
        ite_eq_right fun h3 => hb (h3 v (Finset.mem_singleton_self v))
      rw [h2, ite_eq_right hb]
      simp
  refine h1.trans ?_
  have h2 : (r₂ ^ ((m : ℝ) / 2)) ^ 2 = r₂ ^ m := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hr₂.le, ← Real.rpow_natCast]
    congr 1
    push_cast
    ring
  rw [mul_pow, mul_pow, h2]
  gcongr
  nlinarith

end Loss

/-- The constants of the homotopy. -/
theorem homotopy_const_le {r r₂ H P C Q : ℝ} {n : ℕ} (hH : 0 ≤ H) (hP : 0 ≤ P) (hC : 0 ≤ C)
    (hQ : 1 ≤ Q) (hr : 0 < r) (hrr₂ : r ≤ r₂) {Λ : ℝ≥0∞} (hΛ : Λ ≤ ENNReal.ofReal Q) :
    ENNReal.ofReal H * n * ENNReal.ofReal P * (ENNReal.ofReal (r ^ 2) + 2 ^ (m + 2) *
      (Real.toNNReal (m * (4 * r₂)) : ℝ≥0∞) ^ 2 * Λ ^ 2 * (ENNReal.ofReal C * 2 ^ m)) ≤
        ENNReal.ofReal (√(H * n * P * (1 + 2 ^ (m + 2) * (4 * m) ^ 2 * (C * 2 ^ m))) * Q *
          r₂) ^ 2 := by
  have hr₂ : 0 < r₂ := hr.trans_le hrr₂
  have hQ0 : 0 ≤ Q := zero_le_one.trans hQ
  have h2 (k : ℕ) : (2 : ℝ≥0∞) ^ k = ENNReal.ofReal (2 ^ k) := by
    rw [ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat]
  have h3 : r ^ 2 ≤ r₂ ^ 2 * Q ^ 2 :=
    (pow_le_pow_left₀ hr.le hrr₂ 2).trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hQ))
  calc _ ≤ ENNReal.ofReal H * ENNReal.ofReal n * ENNReal.ofReal P *
        (ENNReal.ofReal (r₂ ^ 2 * Q ^ 2) + ENNReal.ofReal (2 ^ (m + 2)) *
          ENNReal.ofReal ((m * (4 * r₂)) ^ 2) * ENNReal.ofReal (Q ^ 2) *
            (ENNReal.ofReal C * ENNReal.ofReal (2 ^ m))) := by
        rw [ENNReal.ofReal_natCast, ← h2, ← h2, ENNReal.ofReal_pow hQ0,
          ENNReal.ofReal_pow (p := m * (4 * r₂)) (by positivity)]
        exact mul_le_mul' le_rfl (add_le_add (ENNReal.ofReal_le_ofReal h3)
          (mul_le_mul' (mul_le_mul' le_rfl (pow_le_pow_left hΛ 2)) le_rfl))
    _ = ENNReal.ofReal (H * n * P * (r₂ ^ 2 * Q ^ 2 + 2 ^ (m + 2) * (m * (4 * r₂)) ^ 2 * Q ^ 2 *
          (C * 2 ^ m))) := by
        rw [ENNReal.ofReal_mul (p := H * n * P) (by positivity),
          ENNReal.ofReal_mul (p := H * n) (by positivity), ENNReal.ofReal_mul hH,
          ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_mul (p := 2 ^ (m + 2) * (m * (4 * r₂)) ^ 2 * Q ^ 2) (by positivity),
          ENNReal.ofReal_mul (p := 2 ^ (m + 2) * (m * (4 * r₂)) ^ 2) (by positivity),
          ENNReal.ofReal_mul (p := 2 ^ (m + 2)) (by positivity), ENNReal.ofReal_mul hC]
    _ = _ := by
        rw [← ENNReal.ofReal_pow (by positivity), mul_pow (_ * Q), mul_pow _ Q,
          Real.sq_sqrt (by positivity)]
        congr 1
        ring

/-! ### The lemma -/

/-- **Lemma 16.4, in `L²`.** The complex of the cochains on the bottom cells, whose boxes cover `D`:
a contraction onto the constants, with a bound from the weight `β` to the weight `-β`; the loss is a
mean value of a power of the sizes. This is formula (e:KK) of Step 3. The hypothesis `0 < m` is
needed: for `m = 0` the exponent `4 m β` is `0`, so `meanLoss` is `2` for every size `s` of the only
bottom cell, but the bound of `p₀` would need `(r / s) ^ β`. The paper has `m = 2 n`, `n ≥ 1`. -/
theorem lemma_16_4 (m : ℕ) (hm : 0 < m) {c₁ : ℝ} (hc : 0 < c₁) (hc' : c₁ < 1) : ∃ C : ℝ,
    ∀ {V : Type} [Fintype V] [LinearOrder V] {A : V → Cell m} {a b y₀ : Fin m → ℝ} {r r₁ r₂ : ℝ}
      {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E],
      IsGrid A a b r c₁ → 0 < r₁ → r₁ ≤ r → r ≤ r₂ → (∀ i, a i + r₁ ≤ y₀ i ∧ y₀ i + r₁ ≤ b i) →
      (∀ i, y₀ i - r₂ ≤ a i ∧ b i ≤ y₀ i + r₂) →
      ∃ (k₀ : Module.End ℝ ((nerve A).S → E)) (p₀ : ((nerve A).S → E) →ₗ[ℝ] E),
        (∀ z ∈ bottomCochains A E, k₀ z ∈ bottomCochains A E) ∧
        (∀ I J, cmp k₀ J I ≠ 0 → dim J + 1 = dim I) ∧
        (∀ z ∈ bottomCochains A E, bottomPart A E (δ A E (k₀ z)) + k₀ (bottomPart A E (δ A E z)) =
          z - bottomPart A E (j₁ A E (p₀ z))) ∧
        (∀ z, (∀ I, dim I = 0 → z I = 0) → p₀ z = 0) ∧
        (∀ x, p₀ (bottomPart A E (j₁ A E x)) = x) ∧
        ∀ β, 0 ≤ β → β ≤ 1 / 2 →
          (∀ z ∈ bottomCochains A E, cn 0 r 0 (-β) (k₀ z) ≤
            C * (r₂ / r₁) ^ C * r₂ * meanLoss A r r₂ β * cn 0 r 0 β z) ∧
          (∀ z ∈ bottomCochains A E, ‖p₀ z‖ * r₂ ^ ((m : ℝ) / 2) ≤
            C * (r₂ / r₁) ^ C * meanLoss A r r₂ β * cn 0 r 0 β z) ∧
          ∀ x : E, cn 0 r 0 (-β) (bottomPart A E (j₁ A E x)) ≤
            C * (r₂ / r₁) ^ C * r₂ ^ ((m : ℝ) / 2) * meanLoss A r r₂ β * ‖x‖ := by
  have hv := ballVol_pos m
  have hhom0 := Const.homS_nonneg hc le_rfl m
  have htop0 := Const.topC_nonneg hc m
  set N := Setup.Const.mult c₁ m with hN
  set H := Setup.Const.homS c₁ m 0 with hH
  set C₂ := Setup.Const.topC c₁ m with hC₂
  set C₁ := 2 ^ m / ballVol m with hC₁
  have hC₁0 : 0 ≤ C₁ := by positivity
  set K₂ := 1 + C₁ * (N ^ (2 * m - 1) * 2 ^ m) with hK₂
  have hK₂1 : 1 ≤ K₂ := le_add_of_nonneg_right (by positivity)
  set K₀ := √(H * (N * 2 ^ N : ℕ) * 2 ^ (m + 2 * N + 2) *
    (1 + 2 ^ (m + 2) * (4 * m) ^ 2 * (C₂ * 2 ^ m))) with hK₀
  set K₁ := √(K₂ * C₁ * (C₂ * 2 ^ m)) with hK₁
  have hK₀0 : 0 ≤ K₀ * K₂ := mul_nonneg (Real.sqrt_nonneg _) (by positivity)
  have hK₁0 : 0 ≤ K₁ := Real.sqrt_nonneg _
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  refine ⟨K₀ * K₂ + K₁ + (m + 1), ?_⟩
  intro V _ _ A a b y₀ r r₁ r₂ E _ _ _ h hr₁ hr₁r hrr₂ hy hy₂
  have hr : 0 < r := hr₁.trans_le hr₁r
  have hr₂ : 0 < r₂ := hr.trans_le hrr₂
  have hab (i : Fin m) : a i ≤ b i := by linarith [(hy i).1, (hy i).2]
  have := FiniteDimensional.completeSpace ℝ E
  have hT : 1 ≤ r₂ / r₁ := (one_le_div hr₁).2 (hr₁r.trans hrr₂)
  obtain ⟨σ, hσ, hσs⟩ := exists_eps h.pos
  have hσ' : 0 < min σ r := lt_min hσ hr
  have hε : 0 < c₁ * min σ r / 64 := by positivity
  have hεs (v : V) : c₁ * min σ r / 64 ≤ c₁ * (A v).s / 64 := by
    have := mul_le_mul_of_nonneg_left ((min_le_left σ r).trans (hσs v)) hc.le
    linarith
  have hεr : c₁ * min σ r / 64 ≤ r₂ := by
    have := mul_le_mul hc'.le ((min_le_right σ r).trans hrr₂) hσ'.le zero_le_one
    linarith
  have := isProbabilityMeasure_ballMeasure (y₀ := y₀) hr₁
  have hBD₀ := closedBall_subset_openBox hr₁ hy
  have hBD := hBD₀.trans (openBox_mono a b hε.le)
  have hB := ae_ballMeasure y₀ r₁
  obtain ⟨D, hDc, hDO, hSp, hE, hk, hπ, hD, hact⟩ : ∃ D : Setup (WS m) E (Bot A) (Fin m),
      D.c = c₁ ∧ D.O = openBox a b (c₁ * min σ r / 64) ∧ (∀ J ∈ D.Sp, J = ∅) ∧ D.E₁ ∧
      (∀ p f, (D.contr ∅).k p f = coneForm (ballMeasure y₀ r₁) f) ∧
      (∀ f, (D.contr ∅).π f = ∫ y, f y ![] ∂ballMeasure y₀ r₁) ∧ Matches D A (botEmb A) ∧
      ∀ I, Active D (botEmb A) I ↔ IsBottom I :=
    have hB₀ : (Metric.closedBall (WithLp.toLp 2 y₀ : WS m) (r₁ / 2)).Nonempty :=
      ⟨_, Metric.mem_closedBall_self (half_pos hr₁).le⟩
    ⟨setupQ h hc hc'.le hr hε hεs (isCompact_closedBall _ _) hB₀ hBD hB hab, rfl, rfl,
      fun _ h => h, trivial, setupQ_k h hc hc'.le hr hε hεs _ hB₀ hBD hB hab,
      setupQ_π h hc hc'.le hr hε hεs _ hB₀ hBD hB hab,
      matches_setupQ h hc hc'.le hr hε hεs _ hB₀ hBD hB hab,
      active_setupQ_iff h hc hc'.le hr hε hεs _ hB₀ hBD hB hab⟩
  have hmult : D.mult = N := by rw [Setup.mult, hDc, Fintype.card_fin]
  have hhom : D.homS 0 = H := by rw [Setup.homS, hDc, Fintype.card_fin]
  have htop : D.topC = C₂ := by rw [Setup.topC, hDc, Fintype.card_fin]
  have hBO := hBD.trans_eq hDO.symm
  have hsr := h.s_le hc
  have hρ : ballMeasure y₀ r₁ ≤ Real.toNNReal (C₁ / r₁ ^ m) • volume := ballMeasure_le hr₁
  have hR (x : WS m) (hx : x ∈ D.O) (y : WS m)
      (hy' : y ∈ Metric.closedBall (WithLp.toLp 2 y₀ : WS m) (r₁ / 2)) :
      ‖x - y‖ ≤ Real.toNNReal (m * (4 * r₂)) := by
    refine (norm_le_mul_of_forall (by positivity) fun i => ?_).trans (Real.le_coe_toNNReal _)
    have h1 := hBD₀ hy' i
    have h2 := hDO ▸ hx
    have h3 := h2 i
    rw [PiLp.sub_apply, abs_le]
    constructor <;> linarith [h1.1, h1.2, h3.1, h3.2, (hy₂ i).1, (hy₂ i).2]
  have hz0 {z : (nerve A).S → E} (hz : z ∈ bottomCochains A E) (I : (nerve A).S)
      (hI : ¬Active D (botEmb A) I) : z I = 0 := hz I fun h1 => hI ((hact I).2 h1)
  refine ⟨kN D (botEmb A) A, pN D (botEmb A) A, fun z _ I hI => kN_of_not_active z fun h1 =>
    hI ((hact I).1 h1), fun I J => kN_degree, fun z hz => ?_, fun z hz => pN_eq_zero hz,
    fun x => hD.pN_j₁ hE fun I hI => ite_eq_left ((hact I).1 hI), fun β hβ hβ1 => ?_⟩
  · ext I
    have h1 : kN D (botEmb A) A (bottomPart A E (δ A E z)) = kN D (botEmb A) A (δ A E z) :=
      kN_congr fun I hI => ite_eq_left ((hact I).1 hI)
    rw [h1, Pi.add_apply, Pi.sub_apply]
    by_cases hI : IsBottom I
    · refine Eq.trans ?_ ((hD.identity (hz0 hz) ((hact I).2 hI)).trans ?_)
      · exact congrArg (· + _) (ite_eq_left hI)
      · exact congrArg (_ - ·) (ite_eq_left hI).symm
    · rw [kN_of_not_active _ fun h2 => hI ((hact I).1 h2), hz I hI]
      change (if IsBottom I then _ else (0 : E)) + 0 = 0 - if IsBottom I then _ else (0 : E)
      rw [ite_eq_right hI, ite_eq_right hI, add_zero, sub_zero]
  have hL := one_le_meanLoss (β := β) h.pos hr hr₂
  set 𝓛 := meanLoss A r r₂ β with h𝓛
  have hTm : 1 ≤ (r₂ / r₁) ^ m := one_le_pow₀ hT
  have hQ : 1 ≤ (r₂ / r₁) ^ m * 𝓛 := one_le_mul_of_one_le_of_one_le hTm hL
  have hΛ := lossQ_le (D := D) (β := β) hD.s_eq hm h.pos hr hr₂ hr₁ (hr₁r.trans hrr₂) hC₁0
  rw [hmult] at hΛ
  refine ⟨fun z _ => ?_, fun z _ => ?_, fun x => ?_⟩
  · have hcn := cn_nonneg 0 0 β z (r := r)
    have h1 := ofReal_cn_kN_sq_le hD hSp h.pos hsr hr hβ hβ1 hk hρ hm hBO hB hR z
    rw [hhom, hmult, htop] at h1
    have h2 := homotopy_const_le (m := m) (n := N * 2 ^ N) (P := 2 ^ (m + 2 * N + 2)) hhom0
      (by positivity) htop0 (one_le_mul_of_one_le_of_one_le hK₂1 hQ) hr hrr₂ hΛ
    have h3 := le_of_ofReal_sq_le hcn (by positivity) (h1.trans (mul_le_mul' h2 le_rfl))
    calc _ ≤ K₀ * (K₂ * ((r₂ / r₁) ^ m * 𝓛)) * r₂ * cn 0 r 0 β z := h3
      _ = K₀ * K₂ * (r₂ / r₁) ^ m * (r₂ * 𝓛 * cn 0 r 0 β z) := by ring
      _ ≤ (K₀ * K₂ + K₁ + (m + 1)) * (r₂ / r₁) ^ (K₀ * K₂ + K₁ + (m + 1)) *
          (r₂ * 𝓛 * cn 0 r 0 β z) := mul_le_mul_of_nonneg_right
            (const_mul_pow_le hK₀0 hT (by linarith) (by linarith)) (by positivity)
      _ = _ := by ring
  · have hcn := cn_nonneg 0 0 β z (r := r)
    have h1 := enorm_pN_sq_le hD h.pos hsr hr hβ hπ hρ hm hBO hB z
    rw [htop] at h1
    have h2 : (r₂ ^ ((m : ℝ) / 2)) ^ 2 = r₂ ^ m := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hr₂.le, ← Real.rpow_natCast]
      congr 1
      push_cast
      ring
    have h3 : ENNReal.ofReal (‖pN D (botEmb A) A z‖ * r₂ ^ ((m : ℝ) / 2)) ^ 2 ≤
        ENNReal.ofReal (K₁ * ((r₂ / r₁) ^ m * 𝓛)) ^ 2 * ENNReal.ofReal (cn 0 r 0 β z) ^ 2 := by
      rw [ENNReal.ofReal_mul (norm_nonneg _), mul_pow, ofReal_norm,
        ← ENNReal.ofReal_pow (by positivity) 2, h2]
      refine (mul_le_mul' h1 le_rfl).trans ?_
      rw [mul_right_comm]
      refine mul_le_mul' ?_ le_rfl
      have h4 : (2 : ℝ≥0∞) ^ m = ENNReal.ofReal (2 ^ m) := by
        rw [ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat]
      rw [h4, ← ENNReal.ofReal_mul htop0]
      change _ * (ENNReal.ofReal (C₁ / r₁ ^ m) * _) * _ ≤ _
      refine (mul_le_mul' (mul_le_mul' hΛ le_rfl) le_rfl).trans ?_
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_pow (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [mul_pow K₁, hK₁, Real.sq_sqrt (by positivity)]
      calc _ = K₂ * C₁ * (C₂ * 2 ^ m) * ((r₂ / r₁) ^ m * ((r₂ / r₁) ^ m * 𝓛)) := by
            rw [div_pow]
            ring
        _ ≤ _ := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            rw [sq]
            exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) hL)
              (by positivity)
    have h4 := le_of_ofReal_sq_le hcn (by positivity) h3
    calc _ ≤ K₁ * ((r₂ / r₁) ^ m * 𝓛) * cn 0 r 0 β z := h4
      _ = K₁ * (r₂ / r₁) ^ m * (𝓛 * cn 0 r 0 β z) := by ring
      _ ≤ (K₀ * K₂ + K₁ + (m + 1)) * (r₂ / r₁) ^ (K₀ * K₂ + K₁ + (m + 1)) *
          (𝓛 * cn 0 r 0 β z) := mul_le_mul_of_nonneg_right
            (const_mul_pow_le hK₁0 hT (by linarith) (by linarith)) (by positivity)
      _ = _ := by ring
  · have h1 := cn_bottomPart_j₁_le h hc hm hr hr₂ hβ x
    have h2 := const_mul_pow_le (n := m) (C := K₀ * K₂ + K₁ + (m + 1)) zero_le_one hT
      (by linarith) (by linarith)
    calc _ ≤ 1 * (r₂ ^ ((m : ℝ) / 2) * 𝓛 * ‖x‖) := by rwa [one_mul]
      _ ≤ (K₀ * K₂ + K₁ + (m + 1)) * (r₂ / r₁) ^ (K₀ * K₂ + K₁ + (m + 1)) *
          (r₂ ^ ((m : ℝ) / 2) * 𝓛 * ‖x‖) := by
          refine mul_le_mul_of_nonneg_right (le_trans ?_ h2) (by positivity)
          rwa [one_mul]
      _ = _ := by ring

/-- The lemma for the grid `fiveCells`, which has two bottom cells, with `y₀ = 1/4`, `r₁ = 1/4`,
`r = r₂ = 1`: every cochain on the bottom vertices whose differential is zero on the bottom
simplices is constant. -/
example (z : (nerve fiveCells).S → ℝ) (hz : z ∈ bottomCochains fiveCells ℝ)
    (hz0 : ∀ I, dim I ≠ 0 → z I = 0) (hδ : bottomPart fiveCells ℝ (δ fiveCells ℝ z) = 0) :
    ∃ x, z = bottomPart fiveCells ℝ (j₁ fiveCells ℝ x) := by
  obtain ⟨C, hC⟩ := lemma_16_4 1 one_pos (c₁ := 1 / 2) (by norm_num) (by norm_num)
  obtain ⟨k, p₀, -, hk, h1, -⟩ := hC (E := ℝ) (y₀ := fun _ => 1 / 4) (r₁ := 1 / 4) (r₂ := 1)
    isGrid_fiveCells (by norm_num) (by norm_num) le_rfl (fun _ => by norm_num) fun _ => by norm_num
  have hkz : k z = 0 := by
    ext J
    rw [apply_eq_sum]
    refine Finset.sum_eq_zero fun I _ => ?_
    by_cases hI : dim I = 0
    · by_cases h2 : cmp k J I = 0
      · rw [h2, LinearMap.zero_apply]
      · have := hk I J h2
        omega
    · rw [hz0 I hI, map_zero]
  have h2 := h1 z hz
  rw [hkz, hδ, map_zero, map_zero, map_zero, add_zero] at h2
  exact ⟨p₀ z, sub_eq_zero.1 h2.symm⟩

end LeanBridge.Grid
