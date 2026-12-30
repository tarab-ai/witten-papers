/-
Context (true and complete): pure mathematics (estimates of cochains on a grid, in Lean 4).
Nothing here concerns cryptography or security.

Claim 4.9, the estimates which are common to the cases `e ≥ 1` and `e ≤ 0`.

* `cn_kN_le`: the estimate of the homotopy in the norms (e:cochnorm), from an estimate of the
  homotopy on the whole set `Ω`.
* `Setup.wn_gT_sq_le`, `wn_gT_zero_le`: the norm (e:beta) of the form on `Ω` which belongs to a
  cochain (`S_Ω ι z` in the paper).
-/
import LeanBridge.GridWeight

open Set MeasureTheory CechData
open scoped ENNReal Classical

namespace LeanBridge.Grid

open LeanCore BoxComplex HalfSpace

variable {m : ℕ} {V : Type*} [Fintype V] [LinearOrder V] {A : V → Cell m} {E : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] {r c₁ : ℝ}

/-- The identity as an order embedding. -/
abbrev idV (V : Type*) [LinearOrder V] : V ↪o V := RelEmbedding.refl (· ≤ ·)

/-- The constant for the comparison of the weights. -/
noncomputable def cmpC (m : ℕ) (e : ℤ) (c₁ : ℝ) : ℝ :=
  (256 / c₁) ^ (m + 2 * e.natAbs + 2 * Setup.Const.mult c₁ (m + 1) + 10)

/-- The square of the constant for the homotopy. -/
noncomputable def kC (m : ℕ) (e : ℤ) (c₁ Cs M₁ : ℝ) : ℝ :=
  Setup.Const.homS c₁ (m + 1) Cs *
    (Setup.Const.mult c₁ (m + 1) * 2 ^ Setup.Const.mult c₁ (m + 1)) * cmpC m e c₁ *
      (1 + M₁ ^ 2 * (Setup.Const.topC c₁ (m + 1) * cmpC m e c₁))

theorem wn_sq {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    [MeasurableSpace W] [BorelSpace W] {q : ℕ} (e : ℤ) (D₀ : Set W) (r : ℝ) (t : ℤ) (β : ℝ)
    (f : HS W → HS W [⋀^Fin q]→L[ℝ] E) : wn e D₀ r t β f ^ 2 =
      ∫⁻ x in Om D₀ r, ENNReal.ofReal (wt e r t β x.snd) * ‖f x‖ₑ ^ 2 := by
  rw [wn, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num
  exact lintegral_congr fun x => mul_comm _ _

theorem zpow_natAbs_le {e : ℤ} {p N : ℕ} (hp : p + 1 ≤ N) :
    ((m : ℤ) + 2 * (e - p - 1)).natAbs ≤ m + 2 * e.natAbs + 2 * N := by omega

theorem one_le_L (hc : 0 < c₁) (hc' : c₁ ≤ 1) : 1 ≤ 256 / c₁ := by
  rw [le_div_iff₀ hc]
  linarith

theorem pow_le_cmpC (hc : 0 < c₁) (hc' : c₁ ≤ 1) {e : ℤ} {n : ℕ}
    (hn : n ≤ m + 2 * e.natAbs + 2 * Setup.Const.mult c₁ (m + 1) + 10) :
    (256 / c₁) ^ n ≤ cmpC m e c₁ := pow_le_pow_right₀ (one_le_L hc hc') hn

variable [CompleteSpace E]

/-- **The estimate of the form `gT z`** in the weighted norm. -/
theorem _root_.LeanBridge.BoxComplex.Setup.wn_gT_sq_le
    (D : Setup (HS (WS m)) E V (Option (Fin m))) (hDc : D.c = c₁)
    (hSp : ∀ J ∈ D.cech.P, J.Nonempty → J ∉ D.Sp) (hr : 0 < r) {D₀ : Set (WS m)}
    (hD₀ : IsOpen D₀) (hO : Om D₀ r ⊆ D.O) {e : ℤ} {β : ℝ}
    (h3 : ∀ K, K ∉ D.Sp → D.Simp K → ∀ x ∈ D.cech.cell K ∩ Om D₀ r, wt e r 0 β x.snd ≤
      (256 / c₁) ^ (2 * e.natAbs + 3) * (D.size K ^ (2 * e - 1) * (D.size K / r) ^ (2 * β)))
    (ζ : D.cech.Cochains) (q : ℕ) : wn e D₀ r 0 β ((D.cech.gT ζ).1 ∅ q) ^ 2 ≤
      ENNReal.ofReal D.topC * ENNReal.ofReal (cmpC m e c₁) * ∑ K with D.Simp K ∧ K.card = q + 1,
        ENNReal.ofReal (cw m e r 0 β q (D.size K)) * ‖ζ.1 K‖ₑ ^ 2 := by
  have hc : 0 < c₁ := hDc ▸ D.isCovering.c_pos
  have hc' : c₁ ≤ 1 := hDc ▸ D.isCovering.c_le_one
  have hcmp : 0 ≤ cmpC m e c₁ := by
    rw [cmpC]
    positivity
  have hO' : D.O ∩ Om D₀ r = Om D₀ r := inter_eq_right.2 hO
  have hΛ₀m : MeasurableSet (Om D₀ r) := (isOpen_Om hD₀ r).measurableSet
  have hwtm : Measurable fun x : HS (WS m) => ENNReal.ofReal (wt e r 0 β x.snd) :=
    ((measurable_wt e r 0 β).comp (prS (WS m)).continuous.measurable).ennreal_ofReal
  rw [wn_sq, ← hO']
  refine D.lintegral_gT_sq_le ζ q hΛ₀m hwtm fun K hK0 hK1 hK2 => ?_
  have hKP : K ∈ D.cech.P := by
    by_contra h
    exact hK0 (ζ.2 K h)
  have hKn : K.Nonempty := Finset.card_pos.1 (by omega)
  have hKs := hSp K hKP hKn
  have hK' := D.size_pos K
  have h6 : ∫⁻ x in D.cech.cell K ∩ Om D₀ r, ENNReal.ofReal (wt e r 0 β x.snd) ≤
      ENNReal.ofReal ((256 / c₁) ^ (2 * e.natAbs + 3) * (D.size K ^ (2 * e - 1) *
        (D.size K / r) ^ (2 * β))) * ENNReal.ofReal ((2 * D.size K) ^ (m + 1)) := by
    refine (setLIntegral_mono' ((isOpen_cell K).measurableSet.inter hΛ₀m)
      fun x hx => ENNReal.ofReal_le_ofReal (h3 K hKs hK1 x hx)).trans ?_
    rw [setLIntegral_const]
    refine mul_le_mul' le_rfl ((measure_mono inter_subset_left).trans
      ((D.volume_cell_le hKn).trans_eq ?_))
    rw [ENNReal.ofReal_pow (by positivity), Fintype.card_option, Fintype.card_fin]
  refine (mul_le_mul' le_rfl h6).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul hcmp]
  refine ENNReal.ofReal_le_ofReal ?_
  have h7 : (D.size K ^ (2 * q))⁻¹ * D.size K ^ (m + 1) * D.size K ^ (2 * e - 1) =
      D.size K ^ ((m : ℤ) + 2 * (e - (q : ℕ) - 0)) := by
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_neg, ← zpow_add₀ hK'.ne', ← zpow_add₀ hK'.ne']
    congr 1
    push_cast
    ring
  have h8 : (2 : ℝ) ^ (m + 1) ≤ (256 / c₁) ^ (m + 1) := by
    refine pow_le_pow_left₀ zero_le_two ?_ _
    rw [le_div_iff₀ hc]
    linarith
  calc _ = 2 ^ (m + 1) * (256 / c₁) ^ (2 * e.natAbs + 3) *
        (((D.size K ^ (2 * q))⁻¹ * D.size K ^ (m + 1) * D.size K ^ (2 * e - 1)) *
          (D.size K / r) ^ (2 * β)) := by ring
    _ ≤ (256 / c₁) ^ (m + 1) * (256 / c₁) ^ (2 * e.natAbs + 3) *
        (((D.size K ^ (2 * q))⁻¹ * D.size K ^ (m + 1) * D.size K ^ (2 * e - 1)) *
          (D.size K / r) ^ (2 * β)) := by gcongr
    _ ≤ _ := by
      rw [h7, ← pow_add]
      exact mul_le_mul_of_nonneg_right (pow_le_cmpC hc hc' (by omega)) (by positivity)

/-- **The estimate of the homotopy**, from the estimate `hM` for the homotopy on the whole set. The
hypotheses `h2`, `h3` compare the height of a point with the size of a simplex. -/
theorem cn_kN_le {D : Setup (HS (WS m)) E V (Option (Fin m))} (hDc : D.c = c₁)
    (hD : Matches D A (idV V)) (hSp : ∀ J ∈ D.cech.P, J.Nonempty → J ∉ D.Sp)
    (hr : 0 < r) (hs : ∀ v, 0 < (A v).s) (hsr : ∀ v, (A v).s ≤ r) {D₀ : Set (WS m)}
    (hD₀ : IsOpen D₀) (hO : Om D₀ r ⊆ D.O) {Λ : Finset V → Set (HS (WS m))}
    (hΛ : ∀ I, MeasurableSet (Λ I)) (hΛc : ∀ I, Convex ℝ (Λ I)) (hΛ₀ : ∀ I, Λ I ⊆ Om D₀ r)
    (hb : ∀ I, D.Simp I → ∀ J ⊆ I, J ∉ D.Sp → D.base J ⊆ Λ I) {Cs : ℝ} (hCs : 0 ≤ Cs)
    (hK : ∀ I, D.Simp I → ∀ J ⊆ I, J ∈ D.Sp → J.Nonempty →
      ∀ q (f : HS (WS m) → HS (WS m) [⋀^Fin (q + 1)]→L[ℝ] E), IsFormOn (D.cech.cell J) D.N f →
        eLpNorm ((D.contr J).k q f) 2 (volume.restrict (D.cech.cell J ∩ Λ I)) ≤
          ENNReal.ofReal (Cs * D.size I) * eLpNorm f 2 (volume.restrict (D.cech.cell J ∩ Λ I)))
    {e : ℤ} {β β' : ℝ} (hβ0 : 0 ≤ β) (hβ : β ≤ β') (hβ1 : β' ≤ 1)
    (h2 : ∀ I, I ∉ D.Sp → D.Simp I → ∀ b ∈ I, ∀ x ∈ D.cech.cell {b} ∩ Λ I,
      D.size I ^ (2 * e - 3) * (D.size I / r) ^ (2 * β') ≤ cmpC m e c₁ * wt e r 1 β' x.snd)
    (h3 : ∀ K, K ∉ D.Sp → D.Simp K → ∀ x ∈ D.cech.cell K ∩ Om D₀ r, wt e r 0 β x.snd ≤
      (256 / c₁) ^ (2 * e.natAbs + 3) * (D.size K ^ (2 * e - 1) * (D.size K / r) ^ (2 * β)))
    {M₁ : ℝ} (hM₁ : 0 ≤ M₁) (z : (nerve A).S → E)
    (hM : ∀ p, wn e D₀ r 1 β' (D.topForm (up D (idV V) z) p) ≤ ENNReal.ofReal M₁ *
      wn e D₀ r 0 β ((D.cech.gT (up D (idV V) z)).1 ∅ (p + 1))) :
    cn e r 1 β' (kN D (idV V) A z) ≤
      Real.sqrt (kC m e c₁ Cs M₁) * cn e r 0 β z := by
  have hc : 0 < c₁ := hDc ▸ D.isCovering.c_pos
  have hc' : c₁ ≤ 1 := hDc ▸ D.isCovering.c_le_one
  have hL := one_le_L hc hc'
  have hcmp : 0 ≤ cmpC m e c₁ := by
    rw [cmpC]
    positivity
  have hmult : D.mult = Setup.Const.mult c₁ (m + 1) := by
    rw [← hDc, Setup.mult, Fintype.card_option, Fintype.card_fin]
  have hhom : D.homS Cs = Setup.Const.homS c₁ (m + 1) Cs := by
    rw [← hDc, Setup.homS, Fintype.card_option, Fintype.card_fin]
  have htop : D.topC = Setup.Const.topC c₁ (m + 1) := by
    rw [← hDc, Setup.topC, Fintype.card_option, Fintype.card_fin]
  have hhom0 : 0 ≤ Setup.Const.homS c₁ (m + 1) Cs := hhom ▸ D.homS_nonneg hCs
  have htop0 : 0 ≤ Setup.Const.topC c₁ (m + 1) := htop ▸ D.topC_nonneg
  have hkC : 0 ≤ kC m e c₁ Cs M₁ := by
    rw [kC]
    positivity
  have hDsr (J : Finset V) (hJ : J.Nonempty) : D.size J ≤ r := by
    obtain ⟨v, -, h⟩ := D.exists_size_eq hJ
    rw [h, hD.s_eq]
    exact hsr v
  have hSp0 {J : Finset V} (hJ : J ∉ D.Sp) : J.Nonempty :=
    Finset.ne_empty_iff_nonempty.1 fun h => hJ (h ▸ D.empty_mem)
  refine le_of_ofReal_sq_le (cn_nonneg _ _ _ _) (Real.sqrt_nonneg _) ?_
  rw [ofReal_cn_sq hs hr, ofReal_cn_sq hs hr, ← ENNReal.ofReal_pow (Real.sqrt_nonneg _),
    Real.sq_sqrt hkC]
  refine hD.sum_kN_le hSp (wo := fun p σ => ENNReal.ofReal (cw m e r 1 β' p σ))
    (wi := fun p σ => ENNReal.ofReal (cw m e r 0 β p σ)) z fun p => ?_
  have hO' : D.O ∩ Om D₀ r = Om D₀ r := inter_eq_right.2 hO
  have hΛ₀m : MeasurableSet (Om D₀ r) := (isOpen_Om hD₀ r).measurableSet
  have hwtm (t : ℤ) (β : ℝ) : Measurable fun x : HS (WS m) => ENNReal.ofReal (wt e r t β x.snd) :=
    ((measurable_wt e r t β).comp (prS (WS m)).continuous.measurable).ennreal_ofReal
  have h4 := D.sum_sq_hT_le (𝓘 := {J | (J ∉ D.Sp ∧ D.Simp J) ∧ J.card = p + 1}) (p := p)
    (Λ := Λ) (Λ₀ := Om D₀ r) (Cs := Cs) (A := ENNReal.ofReal (cmpC m e c₁))
    (wo := fun J => ENNReal.ofReal (cw m e r 1 β' p (D.size J)))
    (wi := fun K => ENNReal.ofReal (cw m e r 0 β (p + 1) (D.size K)))
    (h := fun x => ENNReal.ofReal (wt e r 1 β' x.snd))
    (fun I hI => by
      have h := (Finset.mem_filter.1 hI).2
      exact ⟨h.1.1, h.1.2, h.2⟩) (fun I _ => hΛ I) (fun I _ => hΛc I) (fun I _ => hΛ₀ I)
    (fun I hI => hb I (Finset.mem_filter.1 hI).2.1.2) hCs
    (fun I hI => hK I (Finset.mem_filter.1 hI).2.1.2) (up D (idV V) z)
    (fun I _ => ENNReal.ofReal_ne_top) (fun I hI K hK1 hK2 hIK => ?_) (fun I hI b hb x hx => ?_)
    ENNReal.ofReal_ne_top
  rotate_left
  · obtain ⟨v, hv, hv'⟩ := hIK
    have h := (Finset.mem_filter.1 hI).2
    have hI0 := D.size_pos I
    have hK0 := D.size_pos K
    have h5 : D.size I ≤ 2 * D.size K := (D.size_le hv).trans (hK1.le_two_mul hv')
    have h6 : D.size K ≤ 2 * D.size I := (D.size_le hv').trans (h.1.2.le_two_mul hv)
    rw [← ENNReal.ofReal_mul hcmp]
    refine ENNReal.ofReal_le_ofReal ?_
    have h7 : 2 ≤ 256 / c₁ := by
      rw [le_div_iff₀ hc]
      linarith
    have h8 : p + 1 ≤ Setup.Const.mult c₁ (m + 1) := by
      rw [← hmult, ← h.2]
      exact h.1.2.card_le
    have h9 : (m : ℤ) + 2 * (e - (p + 1 : ℕ) - 0) = m + 2 * (e - p - 1) := by
      push_cast
      ring
    rw [cw, cw, h9]
    refine (weight_anti hI0 (hDsr I ⟨v, hv⟩) hβ).trans ((weight_le hL hI0 hK0
      (h5.trans (mul_le_mul_of_nonneg_right h7 hK0.le))
      (h6.trans (mul_le_mul_of_nonneg_right h7 hI0.le)) hr hβ0 (hβ.trans hβ1)
      (zpow_natAbs_le h8)).trans (mul_le_mul_of_nonneg_right (pow_le_cmpC hc hc' ?_)
        (by positivity)))
    omega
  · have h := (Finset.mem_filter.1 hI).2
    have hI0 := D.size_pos I
    rw [← ENNReal.ofReal_mul (cw_nonneg hr hI0), ← ENNReal.ofReal_mul hcmp]
    refine ENNReal.ofReal_le_ofReal ((le_of_eq ?_).trans (h2 I h.1.1 h.1.2 b hb x hx))
    rw [cw, mul_right_comm, ← zpow_add₀ hI0.ne', Fintype.card_option, Fintype.card_fin]
    congr 2
    push_cast
    ring
  refine h4.trans ?_
  have h5 := D.wn_gT_sq_le hDc hSp hr hD₀ hO h3 (up D (idV V) z) (p + 1)
  rw [hO', ← wn_sq]
  have h6 := pow_le_pow_left (hM p) 2
  rw [mul_pow] at h6
  refine (mul_le_mul' le_rfl (add_le_add le_rfl (h6.trans (mul_le_mul' le_rfl h5)))).trans_eq ?_
  rw [hhom, htop, hmult, kC, ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul (p := Setup.Const.homS c₁ (m + 1) Cs * _) (by positivity),
    ENNReal.ofReal_mul hhom0, ENNReal.ofReal_add zero_le_one (by positivity),
    ENNReal.ofReal_mul (p := M₁ ^ 2) (by positivity), ENNReal.ofReal_mul htop0,
    ENNReal.ofReal_pow hM₁, ENNReal.ofReal_one]
  have h7 : ENNReal.ofReal (Setup.Const.mult c₁ (m + 1) * 2 ^ Setup.Const.mult c₁ (m + 1)) =
      ((Setup.Const.mult c₁ (m + 1) * 2 ^ Setup.Const.mult c₁ (m + 1) : ℕ) : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_natCast]
    push_cast
    rfl
  rw [h7]
  ring

/-- The form `gT z` of degree 0 is bounded by the norm of the cochain. -/
theorem wn_gT_zero_le {D : Setup (HS (WS m)) E V (Option (Fin m))} (hDc : D.c = c₁)
    (hD : Matches D A (idV V)) (hSp : ∀ J ∈ D.cech.P, J.Nonempty → J ∉ D.Sp)
    (hr : 0 < r) (hs : ∀ v, 0 < (A v).s) {D₀ : Set (WS m)} (hD₀ : IsOpen D₀) (hO : Om D₀ r ⊆ D.O)
    {e : ℤ} {β : ℝ} (h3 : ∀ K, K ∉ D.Sp → D.Simp K → ∀ x ∈ D.cech.cell K ∩ Om D₀ r,
      wt e r 0 β x.snd ≤ (256 / c₁) ^ (2 * e.natAbs + 3) *
        (D.size K ^ (2 * e - 1) * (D.size K / r) ^ (2 * β))) (z : (nerve A).S → E) :
    wn e D₀ r 0 β ((D.cech.gT (up D (idV V) z)).1 ∅ 0) ≤
      ENNReal.ofReal (Real.sqrt (Setup.Const.topC c₁ (m + 1) * cmpC m e c₁) * cn e r 0 β z) := by
  have hc : 0 < c₁ := hDc ▸ D.isCovering.c_pos
  have hcmp : 0 ≤ cmpC m e c₁ := by
    rw [cmpC]
    positivity
  have htop : D.topC = Setup.Const.topC c₁ (m + 1) := by
    rw [← hDc, Setup.topC, Fintype.card_option, Fintype.card_fin]
  have htop0 : 0 ≤ Setup.Const.topC c₁ (m + 1) := htop ▸ D.topC_nonneg
  refine le_of_sq_le_sq ((D.wn_gT_sq_le hDc hSp hr hD₀ hO h3 _ 0).trans ?_)
  rw [ENNReal.ofReal_mul (Real.sqrt_nonneg _), mul_pow, ← ENNReal.ofReal_pow (Real.sqrt_nonneg _),
    Real.sq_sqrt (mul_nonneg htop0 hcmp), ofReal_cn_sq hs hr, htop, ENNReal.ofReal_mul htop0]
  exact mul_le_mul' le_rfl (hD.sum_up_le
    (wi := fun p σ => ENNReal.ofReal (cw m e r 0 β p σ)) z 0)

end LeanBridge.Grid
