/-
Context (true and complete): pure mathematics (cochains of a grid of boxes, weighted norms and
homotopies, in Lean 4). Nothing here concerns cryptography or security.

Claim 4.13, Theorem 19.1 (`t:ind`) of the paper on Hausel's conjecture in odd degree
(`note-hausel-all`), Step 1, first part: one coordinate of `𝓔` with the exponent `e`.

* `exists_gridC`: **Lemma 16.3** (`Grid.lemma_16_3`) for `D = ∏ [-w_i, w_i]`, the size `s` and
  complex coefficients, with complex linear maps. The maps of Lemma 16.3 are real linear; their
  complex linear parts `clin` satisfy the same identities and the same bounds.
* `card_layer_le`: the number of the cells of a given size.
* `gn_jC_le`: the bound of the constant cochains in the norm `|s⁻¹ z|_β`, for `β ≥ β₀ > 0`. This is
  the bound for `j₁` in the proof of Lemma 19.3; Lemma 16.3 has it without the factor `s⁻¹`.
-/
import LeanBridge.GridMain
import LeanBridge.Induction.Contractions
import LeanCore.GridHomotopy

open Set Module

namespace LeanBridge.Induction.QuotientCochains

open LeanCore Grid

/-! ### The complex linear part of a real linear map -/

section ComplexLinear

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [Module ℝ V] [Module ℝ W] [IsScalarTower ℝ ℂ V] [IsScalarTower ℝ ℂ W]

theorem map_complex_smul (f : V →ₗ[ℝ] W) (c : ℂ) (z : V) :
    f (c • z) = (c.re : ℂ) • f z + (c.im : ℂ) • f (Complex.I • z) := by
  have hV (r : ℝ) (v : V) : (r : ℂ) • v = r • v := algebraMap_smul ℂ r v
  have hW (r : ℝ) (v : W) : (r : ℂ) • v = r • v := algebraMap_smul ℂ r v
  have h : c • z = c.re • z + c.im • Complex.I • z := by
    conv_lhs => rw [← Complex.re_add_im c, add_smul, mul_smul, hV, hV]
  rw [h, map_add, map_smul, map_smul, hW, hW]

/-- **The complex linear part** `z ↦ (f z - i f (i z)) / 2` of a real linear map. -/
noncomputable def clin (f : V →ₗ[ℝ] W) : V →ₗ[ℂ] W where
  toFun z := (1 / 2 : ℂ) • (f z + -Complex.I • f (Complex.I • z))
  map_add' x y := by rw [smul_add Complex.I x y, map_add, map_add]; module
  map_smul' c z := by
    rw [smul_comm Complex.I c z, map_complex_smul f c z, map_complex_smul f c (Complex.I • z),
      smul_smul Complex.I Complex.I z, Complex.I_mul_I, neg_one_smul, map_neg, RingHom.id_apply]
    conv_rhs => rw [← Complex.re_add_im c]
    match_scalars
    · ring
    · linear_combination (1 / 2 : ℂ) * c.im * Complex.I_sq

theorem clin_apply (f : V →ₗ[ℝ] W) (z : V) :
    clin f z = (1 / 2 : ℂ) • (f z + -Complex.I • f (Complex.I • z)) := rfl

end ComplexLinear

/-! ### Lemma 16.3 with complex coefficients -/

section Grid

variable {n : ℕ} {V : Type} [Fintype V] [LinearOrder V] {A : V → Cell (2 * n)}
  {w : Fin (2 * n) → ℝ} {c₁ s r₁ r₂ : ℝ}

variable (A) in
/-- The constant cochain on the vertices, as a complex linear map. -/
noncomputable def jC : ℂ →ₗ[ℂ] ((nerve A).S → ℂ) where
  toFun x := j₁ A ℂ x
  map_add' := map_add _
  map_smul' c x := by
    ext I
    by_cases h : I.1.card = 1 <;> simp [j₁, h]

variable (A) in
/-- The differential of the cochains, as a complex linear map. -/
noncomputable def δC : Module.End ℂ ((nerve A).S → ℂ) where
  toFun z := δ A ℂ z
  map_add' := map_add _
  map_smul' c z := by
    ext J
    change ∑ I, eps I.1 J.1 • (c • z I) = c • ∑ I, eps I.1 J.1 • z I
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun I _ => smul_comm _ _ _

theorem δC_apply (z : (nerve A).S → ℂ) (J : (nerve A).S) :
    δC A z J = ∑ I, eps I.1 J.1 • z I := rfl

theorem jC_apply (x : ℂ) (I : (nerve A).S) : jC A x I = if I.1.card = 1 then x else 0 := rfl

/-- The norm (e:cochnorm) for the exponent `e`, written as in Lemma 19.3. -/
noncomputable def gn (e : ℤ) (s : ℝ) (t : ℤ) (β : ℝ) (z : (nerve A).S → ℂ) : ℝ :=
  nb (fun _ : (nerve A).S => normSeminorm ℂ ℂ) (fun I => size I ^ (n + e - dim I : ℤ)) size s t β z

theorem cn_eq_gn (hA : ∀ v, 0 < (A v).s) (hs : 0 < s) (e t : ℤ) (β : ℝ) (z : (nerve A).S → ℂ) :
    cn e s t β z = gn e s (-t) β z := by
  rw [cn, gn, nb]
  congr 1
  refine Finset.sum_congr rfl fun I _ => ?_
  have h := size_pos hA I
  have h1 : 0 ≤ size I / s := by positivity
  change _ = (size I ^ (n + e - dim I : ℤ) * size I ^ (-t) * (size I / s) ^ β * ‖z I‖) ^ 2
  rw [mul_pow, mul_pow, ← zpow_add₀ h.ne', ← Real.rpow_natCast ((size I / s) ^ β),
    ← Real.rpow_mul h1, mul_comm β, ← zpow_natCast (size I ^ _), ← zpow_mul]
  congr 3
  push_cast
  ring

theorem gn_nonneg (e : ℤ) (s : ℝ) (t : ℤ) (β : ℝ) (z : (nerve A).S → ℂ) : 0 ≤ gn e s t β z :=
  nb_nonneg t β z

theorem gn_smul (e : ℤ) (s : ℝ) (c : ℂ) (t : ℤ) (β : ℝ) (z : (nerve A).S → ℂ) :
    gn e s t β (c • z) = ‖c‖ * gn e s t β z := by
  rw [gn, gn, nb, nb]
  conv_rhs => rw [← Real.sqrt_sq (norm_nonneg c), ← Real.sqrt_mul (sq_nonneg _), Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun I _ => ?_
  change (_ * ‖c * z I‖) ^ 2 = ‖c‖ ^ 2 * (_ * ‖z I‖) ^ 2
  rw [norm_mul]
  ring

/-- The bound for the complex linear part. -/
theorem gn_clin_le (hA : ∀ v, 0 < (A v).s) (hs : 0 < s) {e t t' : ℤ} {β β' B : ℝ}
    {f : Module.End ℝ ((nerve A).S → ℂ)} {z : (nerve A).S → ℂ}
    (h : gn e s t β' (f z) ≤ B * gn e s t' β z)
    (h' : gn e s t β' (f (Complex.I • z)) ≤ B * gn e s t' β (Complex.I • z)) :
    gn e s t β' (clin f z) ≤ B * gn e s t' β z := by
  rw [gn_smul, Complex.norm_I, one_mul] at h'
  rw [clin_apply, gn_smul]
  have h1 : gn e s t β' (f z + -Complex.I • f (Complex.I • z)) ≤ _ :=
    nb_add (fun I => (zpow_pos (size_pos hA I) _).le) (size_pos hA) hs t β' _ _
  have h2 := gn_smul e s (-Complex.I) t β' (f (Complex.I • z))
  rw [norm_neg, Complex.norm_I, one_mul] at h2
  change _ ≤ gn e s t β' _ + gn e s t β' _ at h1
  have h3 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  rw [h3]
  linarith

theorem const_mul_rpow_le {K y C' X : ℝ} (h : K ≤ C') (hy : y ≤ C') (h' : 0 ≤ C') (hX : 1 ≤ X) :
    K * X ^ y ≤ C' * X ^ C' := by
  have h1 : 0 ≤ X ^ y := Real.rpow_nonneg (by linarith) y
  exact (mul_le_mul_of_nonneg_right h h1).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hX hy) h')

/-- **Lemma 16.3 for `D = ∏ [-w i, w i]` with complex linear maps.** -/
theorem exists_gridC (n : ℕ) (e : ℤ) (hc : 0 < c₁) (hc' : c₁ < 1) :
    ∃ C : ℝ → ℝ, (∀ β₀, 0 ≤ C β₀) ∧ ∀ {V : Type} [Fintype V] [LinearOrder V]
      {A : V → Cell (2 * n)} {w : Fin (2 * n) → ℝ} {s r₁ r₂ : ℝ},
      IsGrid A (fun i => -w i) w s c₁ → 0 < r₁ → r₁ ≤ s → s ≤ r₂ → (∀ i, r₁ ≤ w i ∧ w i ≤ r₂) →
      ∃ (k : Module.End ℂ ((nerve A).S → ℂ)) (p : ((nerve A).S → ℂ) →ₗ[ℂ] ℂ),
        (∀ z ∈ cochains A ℂ e, k z ∈ cochains A ℂ e) ∧
        (∀ I J, dim J + 1 ≠ dim I → ∀ x, k (Pi.single I x) J = 0) ∧
        (∀ z ∈ cochains A ℂ e, δC A (k z) + k (δC A z) = z - jC A (p z)) ∧
        (∀ z, (∀ I, dim I = 0 → z I = 0) → p z = 0) ∧ (1 ≤ e → ∀ x, p (jC A x) = x) ∧
        (e ≤ 0 → p = 0) ∧ ∀ β₀, 0 < β₀ → ∀ β β', 0 ≤ β → β ≤ β' → β₀ ≤ β' → β' ≤ 1 / 2 →
          ∀ z ∈ cochains A ℂ e,
            gn e s (-1) β' (k z) ≤ C β₀ * (r₂ / r₁) ^ C β₀ * gn e s 0 β z ∧
            s ^ (n + e : ℤ) * ‖p z‖ ≤ C β₀ * (r₂ / r₁) ^ C β₀ * gn e s 0 β z := by
  obtain ⟨C, hC⟩ := lemma_16_3 (2 * n) e hc hc'
  refine ⟨fun β₀ => max (C β₀ (1 / 2)) 0, fun β₀ => le_max_right _ _, ?_⟩
  intro V _ _ A w s r₁ r₂ hG h1 h2 h3 hw
  have hs : 0 < s := h1.trans_le h2
  obtain ⟨k, p, a1, a2, a3, a4, a5, a6, a7⟩ := hC (E := ℂ) (y₀ := fun _ => 0) hG h1 h2 h3
    (fun i => ⟨by linarith [(hw i).1], by linarith [(hw i).1]⟩)
    fun i => ⟨by linarith [(hw i).2], by linarith [(hw i).2]⟩
  have hI {z : (nerve A).S → ℂ} (hz : z ∈ cochains A ℂ e) : Complex.I • z ∈ cochains A ℂ e :=
    fun he I hI => by rw [Pi.smul_apply, hz he I hI, smul_zero]
  have hsub {z z' : (nerve A).S → ℂ} (c : ℂ) (hz : z ∈ cochains A ℂ e) (hz' : z' ∈ cochains A ℂ e) :
      (1 / 2 : ℂ) • (z + c • z') ∈ cochains A ℂ e := fun he I hI => by
    rw [Pi.smul_apply, Pi.add_apply, Pi.smul_apply, hz he I hI, hz' he I hI, smul_zero, add_zero,
      smul_zero]
  refine ⟨clin k, clin p, fun z hz => hsub _ (a1 z hz) (a1 _ (hI hz)), fun I J hIJ x => ?_,
    fun z hz => ?_, fun z hz => ?_, fun he x => ?_, fun he => ?_, ?_⟩
  · have h4 : cmp k J I = 0 := not_not.1 fun h => hIJ (a2 I J h)
    have h5 (y : ℂ) : k (Pi.single I y) J = 0 := by rw [← cmp_apply, h4, LinearMap.zero_apply]
    rw [clin_apply, ← Pi.single_smul, Pi.smul_apply, Pi.add_apply, Pi.smul_apply, h5, h5, smul_zero,
      add_zero, smul_zero]
  · have b1 : δC A (k z) + k (δC A z) = z - jC A (p z) := a4 z hz
    have b2 : δC A (k (Complex.I • z)) + k (δC A (Complex.I • z)) =
      Complex.I • z - jC A (p (Complex.I • z)) := a4 _ (hI hz)
    rw [map_smul (δC A) Complex.I z] at b2
    rw [clin_apply, clin_apply, clin_apply]
    simp only [map_smul, map_add]
    calc _ = (1 / 2 : ℂ) • (δC A (k z) + k (δC A z)) + (-(1 / 2 : ℂ) * Complex.I) •
          (δC A (k (Complex.I • z)) + k (Complex.I • δC A z)) := by module
      _ = _ := by
        rw [b1, b2]
        match_scalars
        · linear_combination (-(1 / 2 : ℂ)) * Complex.I_sq
        · ring
        · ring
  · rw [clin_apply, a5 z hz, a5 _ fun I hI => by rw [Pi.smul_apply, hz I hI, smul_zero], smul_zero,
      add_zero, smul_zero]
  · have b1 (x : ℂ) : p (jC A x) = x := a6 he x
    have b2 := b1 (Complex.I • x)
    rw [map_smul] at b2
    rw [clin_apply, b1, b2, smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul]
    module
  · rw [a3 he]
    ext z
    simp [clin_apply]
  intro β₀ hβ₀ β β' b1 b2 b3 b4 z hz
  have hX : 1 ≤ r₂ / r₁ := (one_le_div h1).2 (h2.trans h3)
  obtain ⟨d1, d2, -⟩ := a7 β₀ (1 / 2) hβ₀ (by norm_num) β β' b1 b2 b3 b4
  have hCC := const_mul_rpow_le (le_max_left (C β₀ (1 / 2)) 0) (le_max_left (C β₀ (1 / 2)) 0)
    (le_max_right _ _) hX
  simp only [cn_eq_gn hG.pos hs, neg_zero] at d1 d2
  have d1' (z) (hz : z ∈ cochains A ℂ e) := (d1 z hz).trans
    (mul_le_mul_of_nonneg_right hCC (gn_nonneg e s 0 β z))
  have d2' (z) (hz : z ∈ cochains A ℂ e) := (d2 z hz).trans
    (mul_le_mul_of_nonneg_right hCC (gn_nonneg e s 0 β z))
  refine ⟨gn_clin_le hG.pos hs (d1' z hz) (d1' _ (hI hz)), ?_⟩
  have h4 : s ^ (((2 * n : ℕ) : ℝ) / 2 + e) = s ^ (n + e : ℤ) := by
    rw [← Real.rpow_intCast]
    congr 1
    push_cast
    ring
  have e1 := d2' z hz
  have e2 := d2' _ (hI hz)
  rw [gn_smul, Complex.norm_I, one_mul] at e2
  rw [h4] at e1 e2
  have e3 := norm_add_le (p z) (-Complex.I • p (Complex.I • z))
  rw [norm_smul, norm_neg, Complex.norm_I, one_mul] at e3
  have e5 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  rw [clin_apply, norm_smul, e5]
  have e4 := mul_le_mul_of_nonneg_left e3 (zpow_pos hs (n + e : ℤ)).le
  linarith

/-! ### The constant cochains -/

/-- The sum of the volumes of some of the boxes is at most the volume of a box which contains
them. -/
theorem sum_pow_le_of_subset {V κ : Type*} [Fintype V] [Fintype κ] {B : BoxFamily V κ}
    {α β α' β' : κ → ℝ} {c : ℝ} (h : B.IsCovering α β c) (F : Finset V)
    (hF : ∀ v ∈ F, ∀ i, α' i ≤ B.lo v i ∧ B.hi v i ≤ β' i) (hαβ : ∀ i, α' i ≤ β' i) :
    ∑ v ∈ F, (c * B.s v) ^ Fintype.card κ ≤ ∏ i, (β' i - α' i) := by
  open MeasureTheory in
  let U (w : V) : Set (κ → ℝ) := Set.pi univ fun i => Ioo (B.lo w i) (B.hi w i)
  have h1 : ∑ v ∈ F, volume (U v) ≤ volume (Set.pi univ fun i => Icc (α' i) (β' i)) := by
    rw [← measure_biUnion_finset]
    · exact measure_mono (iUnion₂_subset fun v hv => pi_mono fun i _ => Ioo_subset_Icc_self.trans
        (Icc_subset_Icc (hF v hv i).1 (hF v hv i).2))
    · refine fun w _ w' _ hww => disjoint_left.2 fun x hx hx' => ?_
      exact h.disjoint w w' hww x (fun i => hx i (mem_univ i)) fun i => hx' i (mem_univ i)
    · exact fun w _ => MeasurableSet.univ_pi fun i => measurableSet_Ioo
  have h2 (v : V) : ENNReal.ofReal ((c * B.s v) ^ Fintype.card κ) ≤ volume (U v) := by
    rw [Real.volume_pi_Ioo, ENNReal.ofReal_pow (mul_pos h.c_pos (h.pos v)).le, ← Finset.card_univ,
      ← Finset.prod_const]
    exact Finset.prod_le_prod fun i _ => ENNReal.ofReal_le_ofReal (h.side v i).1
  have h3 := (Finset.sum_le_sum fun v _ => h2 v).trans h1
  have h4 : volume (Set.pi univ fun i => Icc (α' i) (β' i)) =
      ∏ i, ENNReal.ofReal (β' i - α' i) := by
    rw [volume_pi_pi]
    exact Finset.prod_congr rfl fun i _ => Real.volume_Icc
  rw [h4, ← ENNReal.ofReal_prod_of_nonneg fun i _ => sub_nonneg.2 (hαβ i),
    ← ENNReal.ofReal_sum_of_nonneg fun v _ => pow_nonneg (mul_pos h.c_pos (h.pos v)).le _] at h3
  exact (ENNReal.ofReal_le_ofReal_iff (Finset.prod_nonneg fun i _ => sub_nonneg.2 (hαβ i))).1 h3

/-- **The number of the cells of a given size**: the cells with `s_a / s` in `(2^{-j-1}, 2^{-j}]`
lie in a layer of the height `2 · 2^{-j} s`. -/
theorem card_layer_le (hG : IsGrid A (fun i => -w i) w s c₁) (hc : 0 < c₁) (hc' : c₁ < 1)
    (hs : 0 < s) (hr₂ : 0 < r₂) (hw : ∀ i, 0 ≤ w i ∧ w i ≤ r₂) (j : ℕ) {F : Finset V}
    (hF : ∀ v ∈ F, (1 / 2 : ℝ) ^ (j + 1) < (A v).s / s ∧ (A v).s / s ≤ (1 / 2 : ℝ) ^ j) :
    (F.card : ℝ) ≤ (4 / c₁) ^ (2 * n + 1) * (r₂ / s) ^ (2 * n) * 4 ^ (n * j) := by
  set q := (1 / 2 : ℝ) ^ j * s with hq
  have hq0 : 0 < q := by positivity
  have h1 (v) (hv : v ∈ F) : q / 2 ≤ (A v).s ∧ (A v).s ≤ q := by
    obtain ⟨a1, a2⟩ := hF v hv
    rw [lt_div_iff₀ hs, pow_succ] at a1
    rw [div_le_iff₀ hs] at a2
    exact ⟨by linarith, a2⟩
  have h2 := sum_pow_le_of_subset (hG.isCovering hc hc'.le) F
    (α' := fun o => o.elim 0 fun i => -w i) (β' := fun o => o.elim (2 * q) w) (fun v hv o => by
      have h3 := hG.subset hc v
      have h4 := h1 v hv
      cases o with
      | none =>
        refine ⟨h3.2.1, ?_⟩
        change (A v).top ≤ 2 * q
        have h5 := hG.pos v
        rw [Cell.top]
        split_ifs <;> linarith
      | some i => exact h3.1 i) fun o => by
      cases o with
      | none => exact (by positivity : 0 ≤ 2 * q)
      | some i => exact neg_le_self (hw i).1
  rw [Fintype.prod_option, Fintype.card_option, Fintype.card_fin] at h2
  simp only [Option.elim_none, Option.elim_some, sub_zero, sub_neg_eq_add] at h2
  have h3 : ∏ i, (w i + w i) ≤ (2 * r₂) ^ (2 * n) := by
    refine (Finset.prod_le_prod₀ (fun i _ => by linarith [(hw i).1]) fun i _ =>
      (by linarith [(hw i).2] : w i + w i ≤ 2 * r₂)).trans_eq ?_
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have h4 : F.card * (c₁ * (q / 2)) ^ (2 * n + 1) ≤ 2 * q * (2 * r₂) ^ (2 * n) := by
    refine le_trans ?_ (h2.trans (mul_le_mul_of_nonneg_left h3 (by positivity)))
    rw [← nsmul_eq_mul]
    refine Finset.card_nsmul_le_sum _ _ _ fun v hv => ?_
    exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left (h1 v hv).1 hc.le) _
  refine le_of_mul_le_mul_right (h4.trans_eq ?_) (by positivity : 0 < (c₁ * (q / 2)) ^ (2 * n + 1))
  have h5 : (4 : ℝ) ^ (n * j) * ((1 / 2 : ℝ) ^ j) ^ (2 * n) = 1 := by
    have h6 : ((1 / 2 : ℝ) ^ j) ^ (2 * n) = (1 / 4 : ℝ) ^ (n * j) := by
      rw [← pow_mul, show j * (2 * n) = 2 * (n * j) by ring, pow_mul (1 / 2 : ℝ) 2]
      norm_num
    rw [h6, ← mul_pow]
    norm_num
  have h6 : 4 / c₁ * (c₁ * (q / 2)) = 2 * q := by
    field_simp
    ring
  have h7 : r₂ / s * (2 * q) = 2 * r₂ * (1 / 2 : ℝ) ^ j := by
    rw [hq]
    field_simp
  calc 2 * q * (2 * r₂) ^ (2 * n)
      = 2 * q * (2 * r₂) ^ (2 * n) * (4 ^ (n * j) * ((1 / 2 : ℝ) ^ j) ^ (2 * n)) := by
        rw [h5, mul_one]
    _ = 2 * q * (r₂ / s * (2 * q)) ^ (2 * n) * 4 ^ (n * j) := by rw [h7, mul_pow]; ring
    _ = (r₂ / s) ^ (2 * n) * 4 ^ (n * j) * (4 / c₁ * (c₁ * (q / 2))) ^ (2 * n + 1) := by
        rw [h6, mul_pow]; ring
    _ = _ := by rw [mul_pow (4 / c₁)]; ring

/-- **The bound for the constant cochains** with the factor `s⁻¹`, for `β ≥ β₀ > 0`. -/
theorem gn_jC_le (hG : IsGrid A (fun i => -w i) w s c₁) (hc : 0 < c₁) (hc' : c₁ < 1)
    (hs : 0 < s) (hr₂ : 0 < r₂) (hw : ∀ i, 0 ≤ w i ∧ w i ≤ r₂) {e : ℤ} (he : 1 ≤ e) {β₀ β : ℝ}
    (hβ₀ : 0 < β₀) (hβ : β₀ ≤ β) (x : ℂ) : gn e s (-1) β (jC A x) ≤
      √((4 / c₁) ^ (2 * n + 1) / (1 - (1 / 4 : ℝ) ^ β₀)) * (r₂ / s) ^ n *
        (s⁻¹ * (s ^ (n + e : ℤ) * ‖x‖)) := by
  classical
  set j : RuleSpace (fun _ : Unit => (n + e : ℤ)) ⟨s, hs⟩ →ₗ[ℂ] ((nerve A).S → ℂ) :=
    jC A ∘ₗ LinearMap.proj (R := ℂ) (φ := fun _ : Unit => ℂ) ()
  have hn (y : RuleSpace (fun _ : Unit => (n + e : ℤ)) ⟨s, hs⟩) :
      ‖y‖ = s ^ (n + e : ℤ) * ‖y ()‖ :=
    Fintype.sum_unique fun u => s ^ (n + e : ℤ) * ‖y u‖
  let X : RuleSpace (fun _ : Unit => (n + e : ℤ)) ⟨s, hs⟩ := fun _ => x
  have h1 := j1_bound (σ := (nerve A).S) (T := fun _ => ℂ) (N := fun _ => normSeminorm ℂ ℂ)
    (w := fun I => size I ^ (n + e - dim I : ℤ)) (s := size) (size_pos hG.pos) hs
    (fun I => (Finset.inf'_le _ ((nerve A).ne _ I.2).choose_spec).trans (hG.s_le hc _))
    (κ := Unit) (fun I => dim I = 0) (fun _ => ()) (fun _ => (n + e : ℤ)) n (fun _ _ => by linarith)
    (fun I hI => by rw [hI]; simp) (fun _ x => ‖x ()‖)
    (fun I _ y => (hn y).ge) (j₁ := j)
    (fun x I hI => ite_eq_right fun h => hI (by rw [dim, h]))
    (fun x I hI => by
      change ‖(if I.1.card = 1 then x () else 0 : ℂ)‖ ≤ _
      split_ifs
      · exact le_rfl
      · rw [norm_zero]; exact norm_nonneg _)
    (M := (4 / c₁) ^ (2 * n + 1) * (r₂ / s) ^ (2 * n)) (fun _ i => by
      refine le_trans ?_ (card_layer_le hG hc hc' hs hr₂ hw i
        (F := {v | (1 / 2 : ℝ) ^ (i + 1) < (A v).s / s ∧ (A v).s / s ≤ (1 / 2 : ℝ) ^ i})
        fun v hv => (Finset.mem_filter.1 hv).2)
      refine Nat.cast_le.2 (Finset.card_le_card_of_surjOn
        (fun v => (⟨{v}, hG.singleton_mem hc v⟩ : (nerve A).S)) fun I hI => ?_)
      obtain ⟨-, h1, -, h2⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hI)
      have h3 : I.1.card = 1 := by
        have := Finset.card_pos.2 ((nerve A).ne _ I.2)
        rw [dim] at h1
        omega
      obtain ⟨v, hv⟩ := Finset.card_eq_one.1 h3
      have h4 : (⟨{v}, hG.singleton_mem hc v⟩ : (nerve A).S) = I := Subtype.ext hv.symm
      refine ⟨v, Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ v, ?_⟩), h4⟩
      rw [← h4] at h2
      exact h2) hβ₀ β hβ X
  rw [hn X] at h1
  refine (show gn e s (-1) β (jC A x) ≤ _ from h1).trans_eq ?_
  have h2 : (r₂ / s) ^ (2 * n) = ((r₂ / s) ^ n) ^ 2 := by rw [← pow_mul, mul_comm]
  rw [Fintype.card_unit, Nat.cast_one, one_mul, h2, mul_div_right_comm,
    Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq (by positivity)]
  ring

end Grid

end LeanBridge.Induction.QuotientCochains
