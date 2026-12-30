/-
Context (true and complete): pure mathematics (estimates of cochains on a grid, in Lean 4).
Nothing here concerns cryptography or security.

Claim 4.9, the two cases.

* `cn_kN_plus_le`, `wn_gT_plus_le`: `e ≥ 1`. The operators for a simplex `I` use the part
  `s > c₁ s_I / 256` of `Ω` only, where the weights are constant up to factors.
* `cn_kN_minus_le`: `e ≤ 0`. The operator `k⁻` on the sets of the bottom simplices gains a factor
  `s_I` in `L²` without a weight (`eLpNorm_lineInt_le`, Hardy's inequality); the weights are
  compared at the end only, with an inequality in one direction. In the paper the inequality of
  Cauchy and Schwarz with the weight is used here.
-/
import LeanBridge.GridBound

open Set MeasureTheory CechData
open scoped ENNReal Classical

namespace LeanBridge.Grid

open LeanCore BoxComplex HalfSpace

/-! ### The heights of the points of the cells -/

section Heights

variable {m : ℕ} {V : Type*} {A : V → Cell m} {c₁ r : ℝ}

theorem snd_lt (hs : ∀ v, 0 < (A v).s) (hc' : c₁ ≤ 1) {v : V} {x : HS (WS m)}
    (hx : (coords m).ℓ x ∈ (boxes A).big c₁ v) : x.snd < 3 * (A v).s := by
  have h1 := (hx none).2
  simp only [coords_none, boxes, Cell.up, Option.elim_none, Cell.top] at h1
  have h2 := hs v
  have h3 := mul_le_mul_of_nonneg_right hc' h2.le
  split_ifs at h1 <;> linarith

theorem lt_snd (hs : ∀ v, 0 < (A v).s) (hc' : c₁ ≤ 1) {v : V} (hv : (A v).bottom ≠ true)
    {x : HS (WS m)} (hx : (coords m).ℓ x ∈ (boxes A).big c₁ v) : (A v).s < 2 * x.snd := by
  have h1 := (hx none).1
  simp only [coords_none, boxes, Cell.low, Option.elim_none, Cell.bot, ite_eq_right hv] at h1
  have h2 := hs v
  have h3 := mul_le_mul_of_nonneg_right hc' h2.le
  linarith

theorem wt_one_eq (e : ℤ) (r β s : ℝ) : wt e r 1 β s = s ^ (2 * e - 3) * (s / r) ^ (2 * β) := by
  rw [wt, show 2 * e - 1 - 2 * 1 = 2 * e - 3 by ring]

theorem wt_zero_eq (e : ℤ) (r β s : ℝ) : wt e r 0 β s = s ^ (2 * e - 1) * (s / r) ^ (2 * β) := by
  rw [wt, mul_zero, sub_zero]

end Heights

/-! ### Facts for both cases -/

section Std

variable {m : ℕ} {V E : Type*} [Fintype V] [LinearOrder V] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [CompleteSpace E]

/-- The data `D` belong to the grid `A` of `∏ [a i, b i] × [0, r]`. -/
structure Std (D : Setup (HS (WS m)) E V (Option (Fin m))) (A : V → Cell m) (a b : Fin m → ℝ)
    (r c₁ : ℝ) : Prop where
  co_eq : D.co = coords m
  A_eq : D.A = boxes A
  c_eq : D.c = c₁
  α_eq : D.α = fun o => o.elim 0 a
  β_eq : D.β = fun o => o.elim r b

namespace Std

variable {D : Setup (HS (WS m)) E V (Option (Fin m))} {A : V → Cell m} {a b : Fin m → ℝ}
  {r c₁ : ℝ} (hD : Std D A a b r c₁)
include hD

theorem s_eq (v : V) : D.A.s v = (A v).s := by
  rw [hD.A_eq]
  rfl

theorem s_pos (v : V) : 0 < (A v).s := hD.s_eq v ▸ D.isCovering.pos v

theorem c_pos : 0 < c₁ := hD.c_eq ▸ D.isCovering.c_pos

theorem c_le_one : c₁ ≤ 1 := hD.c_eq ▸ D.isCovering.c_le_one

theorem snd_lt {v : V} {x : HS (WS m)} (hx : D.co.ℓ x ∈ D.A.big D.c v) : x.snd < 3 * D.A.s v := by
  rw [hD.s_eq]
  rw [hD.co_eq, hD.A_eq, hD.c_eq] at hx
  exact Grid.snd_lt hD.s_pos hD.c_le_one hx

theorem lt_snd {v : V} (hv : (A v).bottom ≠ true) {x : HS (WS m)}
    (hx : D.co.ℓ x ∈ D.A.big D.c v) : D.A.s v < 2 * x.snd := by
  rw [hD.s_eq]
  rw [hD.co_eq, hD.A_eq, hD.c_eq] at hx
  exact Grid.lt_snd hD.s_pos hD.c_le_one hv hx

theorem snd_lt_size {K : Finset V} (hK : K.Nonempty) {x : HS (WS m)} (hx : x ∈ D.cech.cell K) :
    x.snd < 3 * D.size K := by
  obtain ⟨v, hv, h⟩ := D.exists_size_eq hK
  rw [h]
  exact hD.snd_lt (hx.2 v hv)

/-- The cubes of the simplices lie in the large box, away from the boundary. -/
theorem base_spec {J : Finset V} (hJ : J ∉ D.Sp ∧ D.Simp J) {x : HS (WS m)} (hx : x ∈ D.base J) :
    x ∈ Om (openBox a b 0) r ∧ D.side J ≤ x.snd := by
  have h1 := (Setup.base_spec hJ hx).1
  have h2 := D.side_pos J
  rw [hD.co_eq, hD.α_eq, hD.β_eq] at h1
  have h3 := h1 none
  simp only [coords_none, Option.elim_none, zero_add] at h3
  refine ⟨⟨fun i => ?_, h2.trans_le h3.1, by linarith [h3.2]⟩, h3.1⟩
  have h4 := h1 (some i)
  simp only [coords_some, Option.elim_some] at h4
  exact ⟨by linarith [h4.1], by linarith [h4.2]⟩

/-- The heights in the cells of a simplex, compared with its size. -/
theorem snd_le_size {I : Finset V} (hI : D.Simp I) {v : V} (hv : v ∈ I) {x : HS (WS m)}
    (hx : x ∈ D.cech.cell {v}) : x.snd ≤ 256 / c₁ * D.size I := by
  have h1 := hD.snd_lt (hx.2 v (Finset.mem_singleton_self v))
  have h2 := hI.le_two_mul hv
  have h3 := D.size_pos I
  have h4 : 6 ≤ 256 / c₁ := by
    rw [le_div_iff₀ hD.c_pos]
    linarith [hD.c_le_one]
  nlinarith

theorem three_le : 3 ≤ 256 / c₁ := by
  rw [le_div_iff₀ hD.c_pos]
  linarith [hD.c_le_one]

end Std

end Std

/-! ### The case `e ≥ 1` -/

section Plus

variable {m : ℕ} {V E : Type*} [Fintype V] [LinearOrder V] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [CompleteSpace E] {A : V → Cell m} {a b : Fin m → ℝ} {r c₁ ε : ℝ}
  (h : IsGrid A a b r c₁) (hc : 0 < c₁) (hc' : c₁ ≤ 1) (hr : 0 < r)
  (hε : 0 < ε) (hεs : ∀ v, ε ≤ c₁ * (A v).s / 64) {B : Set (WS m)} (hBc : IsCompact B)
  (hB₀ : B.Nonempty) (hBD : B ⊆ openBox a b ε) {ρ : Measure (WS m)} [IsProbabilityMeasure ρ]
  (hB : ∀ᵐ y ∂ρ, y ∈ B) (hab : ∀ i, a i ≤ b i)

local notation "𝒟₊" => setupPlus (E := E) h hc hc' hr hε hεs hBc hB₀ hBD hB hab

theorem matches_setupPlus : Matches 𝒟₊ A (idV V) where
  simp_iff J hJ := by
    rw [show J.map (idV V).toEmbedding = J from Finset.map_refl]
    refine (Finset.mem_filter.trans ⟨fun h1 v hv w hw => ?_, fun h1 => ?_⟩)
    · exact (h.meet_iff hc v w).2 (h1.2.2 v hv w hw)
    · exact ⟨Finset.mem_univ J, hJ, fun v hv w hw => (h.meet_iff hc v w).1 (h1 v hv w hw)⟩
  s_eq _ := rfl

theorem topForm_setupPlus (z : (𝒟₊).cech.Cochains) (p : ℕ) :
    (𝒟₊).topForm z p = kPlus ρ r (((𝒟₊).cech.gT z).1 ∅ (p + 1)) :=
  congrFun (Setup.ofTop_k p) _

theorem pi_setupPlus (f : HS (WS m) → HS (WS m) [⋀^Fin 0]→L[ℝ] E) :
    ((𝒟₊).cech.K ∅).π f = piPlus ρ r f := congrFun Setup.ofTop_π f

theorem closure_openBox_subset (a b : Fin m → ℝ) (hε : 0 < ε) :
    closure (openBox a b 0) ⊆ openBox a b ε := by
  have h1 : closure (openBox a b 0) ⊆ {y : WS m | ∀ i, a i ≤ y i ∧ y i ≤ b i} := by
    refine closure_minimal (fun y hy i => ?_) ?_
    · have := hy i
      exact ⟨by linarith [this.1], by linarith [this.2]⟩
    · simp only [ofPred_forall]
      refine isClosed_iInter fun i => ?_
      have h2 : Continuous fun y : WS m => y i := (EuclideanSpace.proj (𝕜 := ℝ) i).continuous
      exact (isClosed_le continuous_const h2).inter (isClosed_le h2 continuous_const)
  exact fun y hy i => ⟨by linarith [(h1 hy i).1], by linarith [(h1 hy i).2]⟩

theorem Om_openBox_subset (a b : Fin m → ℝ) (r : ℝ) (hε : 0 < ε) :
    Om (openBox a b 0) r ⊆ Om (openBox a b ε) (r + ε) := fun _ hx =>
  ⟨openBox_mono a b hε.le hx.1, hx.2.1, hx.2.2.trans (lt_add_of_pos_right r hε)⟩

theorem smoothUpTo_of_isFormOn {q : ℕ} {f : HS (WS m) → HS (WS m) [⋀^Fin q]→L[ℝ] E}
    {N : Set (HS (WS m))} (hε : 0 < ε) (hf : IsFormOn (Om (openBox a b ε) (r + ε)) N f) :
    SmoothUpTo (openBox a b 0) r f :=
  ⟨_, isOpen_Om (isOpen_openBox a b ε) _, fun _ hx => ⟨closure_openBox_subset a b hε hx.1, hx.2.1,
    hx.2.2.trans_lt (lt_add_of_pos_right r hε)⟩, hf.smooth.of_le (by simp)⟩

section Bounds

theorem std_setupPlus : Std 𝒟₊ A a b r c₁ := ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem mem_P_setupPlus {J : Finset V} (_ : J ∈ (𝒟₊).cech.P) (hJ : J.Nonempty) : J ∉ (𝒟₊).Sp :=
  hJ.ne_empty

theorem active_setupPlus (I : (nerve A).S) : Active 𝒟₊ (idV V) I :=
  ⟨I.1, Or.inr ⟨((nerve A).ne _ I.2).ne_empty, ((matches_setupPlus (E := E) h hc hc' hr hε hεs hBc
    hB₀ hBD hB hab).simp_iff I.1 ((nerve A).ne _ I.2)).1 (by
      rw [show I.1.map (idV V).toEmbedding = I.1 from Finset.map_refl]
      exact I.2)⟩, Finset.map_refl⟩

/-- The set `Ω` cut at a height which belongs to the size of the simplex. -/
def cutOm (D : Setup (HS (WS m)) E V (Option (Fin m))) (a b : Fin m → ℝ) (r c₁ : ℝ)
    (I : Finset V) : Set (HS (WS m)) :=
  Om (openBox a b 0) r ∩ {x | c₁ * D.size I / 256 < x.snd}

/-- **The estimate of the homotopy for `e ≥ 1`**, from the estimate of `k⁺`. -/
theorem cn_kN_plus_le {e : ℤ} (he : 1 ≤ e) {β β' : ℝ} (hβ0 : 0 ≤ β) (hβ : β ≤ β') (hβ1 : β' ≤ 1)
    {M₁ : ℝ} (hM₁ : 0 ≤ M₁) (hM : ∀ (q : ℕ) (f : HS (WS m) → HS (WS m) [⋀^Fin (q + 1)]→L[ℝ] E),
      SmoothUpTo (openBox a b 0) r f → wn e (openBox a b 0) r 1 β' (kPlus ρ r f) ≤
        ENNReal.ofReal M₁ * wn e (openBox a b 0) r 0 β f) (z : (nerve A).S → E) :
    cn e r 1 β' (kN 𝒟₊ (idV V) A z) ≤ Real.sqrt (kC m e c₁ 0 M₁) * cn e r 0 β z := by
  have hstd := std_setupPlus (E := E) h hc hc' hr hε hεs hBc hB₀ hBD hB hab
  have hL := one_le_L hc hc'
  refine cn_kN_le rfl (matches_setupPlus h hc hc' hr hε hεs hBc hB₀ hBD hB hab)
    (fun J hJ hJ' => mem_P_setupPlus h hc hc' hr hε hεs hBc hB₀ hBD hB hab hJ hJ') hr h.pos
    (h.s_le hc) (isOpen_openBox a b 0) (Om_openBox_subset a b r hε) (Λ := cutOm 𝒟₊ a b r c₁)
    (fun I => (isOpen_Om_inter (isOpen_openBox a b 0) r _).measurableSet) (fun I => ?_)
    (fun I => inter_subset_left) (fun I hI J hJ hJs x hx => ?_) le_rfl (fun I _ J _ hJ hJ' => ?_)
    hβ0 hβ hβ1 (fun I hI hI' v hv x hx => ?_) (fun K hK hK' x hx => ?_) hM₁ z fun p => ?_
  · exact (convex_Om (convex_openBox a b 0) r).inter
      ((convex_Ioi _).linear_preimage (prS (WS m)).toLinearMap)
  · have h1 := hstd.base_spec ⟨hJs, hI.mono hJ⟩ hx
    refine ⟨h1.1, lt_of_lt_of_le ?_ h1.2⟩
    have h2 : (𝒟₊).size I ≤ (𝒟₊).size J :=
      Setup.size_anti (Finset.ne_empty_iff_nonempty.1 hJs) hJ
    have h3 := mul_le_mul_of_nonneg_left h2 hc.le
    have h4 := mul_pos hc ((𝒟₊).size_pos I)
    change c₁ * (𝒟₊).size I / 256 < c₁ * (𝒟₊).size J / 128
    linarith
  · exact (hJ'.ne_empty hJ).elim
  · have hI0 := (𝒟₊).size_pos I
    have hx0 : 0 < x.snd := hx.2.1.2.1
    have h1 : c₁ * (𝒟₊).size I / 256 < x.snd := hx.2.2
    rw [wt_one_eq]
    refine (weight_le hL hI0 hx0 ?_ (hstd.snd_le_size hI' hv hx.1) hr (hβ0.trans hβ) hβ1
      (N := 2 * e.natAbs + 3) (by omega)).trans (mul_le_mul_of_nonneg_right
        (pow_le_cmpC hc hc' (by omega)) (by positivity))
    rw [div_mul_eq_mul_div, le_div_iff₀ hc]
    linarith
  · have hK0 := (𝒟₊).size_pos K
    have hx0 : 0 < x.snd := hx.2.2.1
    rw [wt_zero_eq]
    refine weight_le_of_nonneg hL hx0 hK0 ?_ hr hβ0 (hβ.trans hβ1) (N := 2 * e.natAbs + 1)
      (by omega) (by omega)
    exact (hstd.snd_lt_size (Finset.ne_empty_iff_nonempty.1 hK) hx.1).le.trans
      (mul_le_mul_of_nonneg_right hstd.three_le hK0.le)
  · rw [topForm_setupPlus]
    refine hM p _ (smoothUpTo_of_isFormOn (N := ∅) hε ?_)
    exact (isFormOn ((𝒟₊).cech.gT _) ∅ (p + 1)).mono
      fun x hx => Setup.mem_cell_cech.2 ⟨hx, by simp⟩

/-- **The estimate of the functional for `e ≥ 1`**. -/
theorem wn_gT_plus_le {e : ℤ} (he : 1 ≤ e) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (z : (nerve A).S → E) :
    wn e (openBox a b 0) r 0 β (((𝒟₊).cech.gT (up 𝒟₊ (idV V) z)).1 ∅ 0) ≤
      ENNReal.ofReal (Real.sqrt (Setup.Const.topC c₁ (m + 1) * cmpC m e c₁) * cn e r 0 β z) := by
  have hstd := std_setupPlus (E := E) h hc hc' hr hε hεs hBc hB₀ hBD hB hab
  refine wn_gT_zero_le rfl (matches_setupPlus h hc hc' hr hε hεs hBc hB₀ hBD hB hab)
    (fun J hJ hJ' => mem_P_setupPlus h hc hc' hr hε hεs hBc hB₀ hBD hB hab hJ hJ') hr h.pos
    (isOpen_openBox a b 0) (Om_openBox_subset a b r hε) (fun K hK hK' x hx => ?_) z
  have hK0 := (𝒟₊).size_pos K
  have hx0 : 0 < x.snd := hx.2.2.1
  rw [wt_zero_eq]
  refine weight_le_of_nonneg (one_le_L hc hc') hx0 hK0 ?_ hr hβ0 hβ1 (N := 2 * e.natAbs + 1)
    (by omega) (by omega)
  exact (hstd.snd_lt_size (Finset.ne_empty_iff_nonempty.1 hK) hx.1).le.trans
    (mul_le_mul_of_nonneg_right hstd.three_le hK0.le)

end Bounds

end Plus

/-! ### The case `e ≤ 0` -/

section Minus

/-- The operator `k⁻` on `L²` without a weight: Lemma 16.2 for `e = 0` and `β = β' = 1/2`. -/
theorem eLpNorm_lineInt_le {W E : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {D : Set W} (hD : IsOpen D) {τ : ℝ} (hτ : 0 < τ) {q : ℕ}
    {f : HS W → HS W [⋀^Fin (q + 1)]→L[ℝ] E} (hf : ContinuousOn f (Om D τ))
    (hf' : ContinuousOn (lineInt 0 f) (Om D τ)) :
    eLpNorm (lineInt 0 f) 2 (volume.restrict (Om D τ)) ≤
      ENNReal.ofReal (2 * τ) * eLpNorm f 2 (volume.restrict (Om D τ)) := by
  have hm : MeasurableSet (Om D τ) := (isOpen_Om hD τ).measurableSet
  have h1 := pow_le_pow_left (minus_estimate hD hτ hf (e := 0) le_rfl (β := 1 / 2) (β' := 1 / 2)
    le_rfl (by norm_num)) 2
  rw [mul_pow, wn_sq, wn_sq] at h1
  refine HalfSpace.le_of_sq_le_sq ?_
  rw [mul_pow, eLpNorm_two_sq (hf.aestronglyMeasurable hm),
    eLpNorm_two_sq (hf'.aestronglyMeasurable hm)]
  have h2 : ∫⁻ x in Om D τ, ENNReal.ofReal (wt 0 τ 0 (1 / 2) x.snd) * ‖f x‖ₑ ^ 2 =
      ENNReal.ofReal τ⁻¹ * ∫⁻ x in Om D τ, ‖f x‖ₑ ^ 2 := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_congr_fun hm fun x hx => ?_
    have hx0 : 0 < x.snd := hx.2.1
    rw [wt_zero_eq, show 2 * (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one,
      show (2 * 0 - 1 : ℤ) = -1 by norm_num, zpow_neg_one]
    congr 2
    field_simp
  have h3 : ENNReal.ofReal (τ ^ 3)⁻¹ * ∫⁻ x in Om D τ, ‖lineInt 0 f x‖ₑ ^ 2 ≤
      ∫⁻ x in Om D τ, ENNReal.ofReal (wt 0 τ 1 (1 / 2) x.snd) * ‖lineInt 0 f x‖ₑ ^ 2 := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' hm fun x hx => mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
    have hx0 : 0 < x.snd := hx.2.1
    have hx1 : x.snd < τ := hx.2.2
    rw [wt_one_eq, show 2 * (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one,
      show (2 * 0 - 3 : ℤ) = -(3 : ℕ) by norm_num, zpow_neg, zpow_natCast]
    rw [show (x.snd ^ 3)⁻¹ * (x.snd / τ) = (x.snd ^ 2 * τ)⁻¹ by field_simp]
    refine inv_anti₀ (by positivity) ?_
    nlinarith [mul_pos hx0 hτ, mul_pos hτ hτ]
  rw [h2] at h1
  have h4 := mul_le_mul_right (h3.trans h1) (ENNReal.ofReal (τ ^ 3))
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), mul_inv_cancel₀ (by positivity),
    ENNReal.ofReal_one, one_mul] at h4
  refine h4.trans_eq ?_
  rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_pow (by norm_num), ← ENNReal.ofReal_pow
    (by positivity), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  norm_num
  field_simp
  norm_num

theorem Om_inter_Om {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] (D D' : Set W)
    (r r' : ℝ) : Om D r ∩ Om D' r' = Om (D ∩ D') (min r r') := by
  ext x
  simp only [Om, mem_inter_iff, mem_ofPred_eq, mem_Ioo, lt_min_iff]
  tauto

variable {m : ℕ} {V E : Type*} [Fintype V] [LinearOrder V] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [CompleteSpace E] {A : V → Cell m} {a b : Fin m → ℝ} {r c₁ ε : ℝ}
  (h : IsGrid A a b r c₁) (hc : 0 < c₁) (hc' : c₁ ≤ 1) (hr : 0 < r)
  (hε : 0 < ε) (hεs : ∀ v, ε ≤ c₁ * (A v).s / 64) {σ₀ : ℝ} (hσ : 0 < σ₀)
  (hσs : ∀ v, σ₀ ≤ (A v).s / 2) (hab : ∀ i, a i ≤ b i)

local notation "𝒟₋" => setupMinus (E := E) h hc hc' hr hε hεs hσ hσs hab

theorem matches_setupMinus : Matches 𝒟₋ A (idV V) where
  simp_iff J hJ := by
    rw [show J.map (idV V).toEmbedding = J from Finset.map_refl]
    refine (Finset.mem_filter.trans ⟨fun h1 v hv w hw => ?_, fun h1 => ?_⟩)
    · exact (h.meet_iff hc v w).2 (h1.2.2 v hv w hw)
    · exact ⟨Finset.mem_univ J, hJ, fun v hv w hw => (h.meet_iff hc v w).1 (h1 v hv w hw)⟩
  s_eq _ := rfl

theorem std_setupMinus : Std 𝒟₋ A a b r c₁ := ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem mem_P_setupMinus {J : Finset V} (hJ : J ∈ (𝒟₋).cech.P) : J ∉ (𝒟₋).Sp :=
  hJ.elim (fun h1 => h1.2.elim) fun h1 => h1.1

theorem active_setupMinus_iff (I : (nerve A).S) : Active 𝒟₋ (idV V) I ↔ ¬IsBottom I := by
  constructor
  · rintro ⟨J, hJ, h1⟩
    rw [show J.map (idV V).toEmbedding = J from Finset.map_refl] at h1
    subst h1
    exact mem_P_setupMinus h hc hc' hr hε hεs hσ hσs hab hJ
  · intro h1
    exact ⟨I.1, Or.inr ⟨h1, ((matches_setupMinus (E := E) h hc hc' hr hε hεs hσ hσs
      hab).simp_iff I.1 ((nerve A).ne _ I.2)).1 (by
        rw [show I.1.map (idV V).toEmbedding = I.1 from Finset.map_refl]
        exact I.2)⟩, Finset.map_refl⟩

theorem contr_setupMinus {J : Finset V} (hJ : J ∈ (𝒟₋).Sp) (q : ℕ)
    (f : HS (WS m) → HS (WS m) [⋀^Fin (q + 1)]→L[ℝ] E) :
    ((𝒟₋).contr J).k q f = lineInt 0 f := by
  rw [Setup.contr_of_mem hJ]
  exact congrFun (congrFun ((minusContraction (E := E) (isOpen_cellBase J) (cellTop A r c₁ ε J)
    hσ).copy_k (Om_cellBase (fun v => mul_pos hc (h.pos v)) hJ)) q) f

/-- **The estimate of the homotopy for `e ≤ 0`**. -/
theorem cn_kN_minus_le {e : ℤ} (he : e ≤ 0) {β β' : ℝ} (hβ0 : 0 ≤ β) (hβ : β ≤ β') (hβ1 : β' < 1)
    (z : (nerve A).S → E) : cn e r 1 β' (kN 𝒟₋ (idV V) A z) ≤
      Real.sqrt (kC m e c₁ 8 (1 / (1 - e - β'))) * cn e r 0 β z := by
  have hstd := std_setupMinus (E := E) h hc hc' hr hε hεs hσ hσs hab
  have hL := one_le_L hc hc'
  have he' : (e : ℝ) ≤ 0 := by exact_mod_cast he
  refine cn_kN_le rfl (matches_setupMinus h hc hc' hr hε hεs hσ hσs hab)
    (fun J hJ _ => mem_P_setupMinus h hc hc' hr hε hεs hσ hσs hab hJ) hr h.pos
    (h.s_le hc) (isOpen_openBox a b 0) (Om_openBox_subset a b r hε)
    (Λ := fun _ => Om (openBox a b 0) r)
    (fun I => (isOpen_Om (isOpen_openBox a b 0) r).measurableSet)
    (fun I => convex_Om (convex_openBox a b 0) r)
    (fun I => subset_rfl) (fun I hI J hJ hJs x hx => (hstd.base_spec ⟨hJs, hI.mono hJ⟩ hx).1)
    (by norm_num) (fun I hI J hJI hJ hJ' q f hf => ?_)
    hβ0 hβ hβ1.le (fun I hI hI' v hv x hx => ?_) (fun K hK hK' x hx => ?_)
    (one_div_nonneg.2 (by linarith)) z fun p => ?_
  · rw [contr_setupMinus h hc hc' hr hε hεs hσ hσs hab hJ]
    have h1 : (𝒟₋).cech.cell J ∩ Om (openBox a b 0) r =
        Om (cellBase A a b c₁ ε J ∩ openBox a b 0) (min (cellTop A r c₁ ε J) r) := by
      rw [← Om_inter_Om, Om_cellBase (fun v => mul_pos hc (h.pos v)) hJ]
      rfl
    have h2 : IsOpen (cellBase A a b c₁ ε J ∩ openBox a b 0) :=
      (isOpen_cellBase J).inter (isOpen_openBox a b 0)
    have h3 : 0 < min (cellTop A r c₁ ε J) r := by
      refine lt_min ((Finset.lt_fold_min _).2 ⟨by linarith, fun v _ => ?_⟩) hr
      have := h.pos v
      positivity
    have h4 : min (cellTop A r c₁ ε J) r ≤ 4 * (𝒟₋).size I := by
      obtain ⟨v, hv⟩ := hJ'
      have h5 : cellTop A r c₁ ε J ≤ (A v).s + c₁ * (A v).s / 16 :=
        (Finset.fold_min_le _).2 (Or.inr ⟨v, hv, le_rfl⟩)
      have h6 : (A v).s ≤ 2 * (𝒟₋).size I := hI.le_two_mul (hJI hv)
      have h7 := mul_le_mul_of_nonneg_right hc' (h.pos v).le
      have h8 := h.pos v
      exact (min_le_left _ _).trans (by linarith)
    have hf' : IsFormOn ((𝒟₋).cech.cell J ∩ Om (openBox a b 0) r) {x | x.snd < σ₀} f :=
      hf.mono inter_subset_left
    rw [h1] at hf' ⊢
    refine (eLpNorm_lineInt_le h2 h3 hf'.smooth.continuousOn (contDiffOn_lineInt_zero h2 hσ
      hf'.smooth hf'.zero).continuousOn).trans (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl)
    linarith
  · have hI0 := (𝒟₋).size_pos I
    have hx0 : 0 < x.snd := hx.2.2.1
    rw [wt_one_eq]
    refine (weight_le_of_nonpos hL hI0 hx0 (hstd.snd_le_size hI' hv hx.1) hr (hβ0.trans hβ) ?_
      (N := 2 * e.natAbs + 3) (by omega)).trans (mul_le_mul_of_nonneg_right
        (pow_le_cmpC hc hc' (by omega)) (by positivity))
    push_cast
    linarith
  · have hK0 := (𝒟₋).size_pos K
    have hx0 : 0 < x.snd := hx.2.2.1
    have h1 : K.Nonempty := Finset.ne_empty_iff_nonempty.1 fun h1 =>
      hK (by rw [h1]; exact (𝒟₋).empty_mem)
    obtain ⟨v, hv, hv'⟩ : ∃ v ∈ K, (A v).bottom ≠ true := by
      by_contra! h2
      exact hK h2
    rw [wt_zero_eq]
    refine weight_le hL hx0 hK0 ((hstd.snd_lt_size h1 hx.1).le.trans
      (mul_le_mul_of_nonneg_right hstd.three_le hK0.le)) ?_ hr hβ0 (hβ.trans hβ1.le)
        (N := 2 * e.natAbs + 1) (by omega)
    have h2 := hstd.lt_snd hv' (hx.1.2 v hv)
    have h3 := Setup.size_le (D := 𝒟₋) hv
    have h4 : 2 ≤ 256 / c₁ := by linarith [hstd.three_le]
    exact h3.trans (h2.le.trans (mul_le_mul_of_nonneg_right h4 hx0.le))
  · have h1 : (𝒟₋).topForm (up 𝒟₋ (idV V) z) p =
        lineInt 0 (((𝒟₋).cech.gT (up 𝒟₋ (idV V) z)).1 ∅ (p + 1)) :=
      contr_setupMinus h hc hc' hr hε hεs hσ hσs hab (𝒟₋).empty_mem p _
    rw [h1]
    refine minus_estimate (isOpen_openBox a b 0) hr ?_ he hβ hβ1
    refine (isFormOn ((𝒟₋).cech.gT _) ∅ (p + 1)).smooth.continuousOn.mono fun x hx => ?_
    exact Setup.mem_cell_cech.2 ⟨Om_openBox_subset a b r hε hx, by simp⟩

end Minus

end LeanBridge.Grid
