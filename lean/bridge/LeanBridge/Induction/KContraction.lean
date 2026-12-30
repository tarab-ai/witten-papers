/-
Context (true and complete): pure mathematics (cochains of a grid of boxes, weighted norms and
homotopies, in Lean 4). Nothing here concerns cryptography or security.

Claim 4.13, Theorem 19.1 (`t:ind`) of the paper on Hausel's conjecture in odd degree
(`note-hausel-all`), Section 19.8: the contraction of the cochains with values in `𝒦`, and Lemma
15.6 with bounds.

* `exists_bottomC`: Lemma 16.4 (`Grid.lemma_16_4`) for `D = ∏ [-w i, w i]` with complex linear maps.
* `KMaps`: a contraction `(p₀, j₀, k₀)` of `C(𝒦)` onto `𝒦` for the differential `δ`, with degrees
  and bounds; `exists_kMaps`: **Lemma 16.4 on `C(𝒦)`**, the formula (e:KK) with the mean loss.
* `ExtMaps`, `exists_extMaps`: **Lemma 15.6** for the subcomplex `C(𝒦)` of `C(𝒩; H^*)`: the maps
  `p₁ = (pQ, p₀ Λ₀)`, `j₁ = (jQ - k₀ D jQ, j₀)`, `k₁ = kQ + k₀ Λ₀`.
* `ExtMaps.degrees`: their degrees, and `p₁` on the constant cochains; `ExtMaps.bounds`: their
  bounds with the loss `F + F₀ (1 + Λ F)`. These are the hypotheses of `Setting.Cells.pairAt`.

*Proof of the bounds.* `Λ₀ z` is the part in `𝒦` of `z - μ kQ z`, where `μ = D - δ`, because `jQ`
and `kQ` have values in `𝓔` and `δ` respects `𝓔`. So the third bound in (e:four) applies. Also
`D jQ x` is the part in `𝒦` of `μ jQ x`. The conditions `p₀ δ = 0` and `p₀ D jQ = 0` of Lemma 15.6
hold because these cochains vanish on the vertices.
-/
import LeanBridge.Induction.KForms
import LeanBridge.Induction.Quotient
import LeanBridge.GridQ

open Set Module

namespace LeanBridge.Induction

open Collation LeanCore Grid QuotientCochains

namespace KCochains

/-! ### Lemma 16.4 with complex coefficients -/

section Bottom

variable {n : ℕ} {V : Type} [Fintype V] [LinearOrder V] {A : V → Cell (2 * n)} {c₁ : ℝ}

open Classical in
variable (A) in
/-- The part of a cochain on the bottom simplices, as a complex linear map. -/
noncomputable def bC : Module.End ℂ ((nerve A).S → ℂ) where
  toFun z I := if IsBottom I then z I else 0
  map_add' x y := by
    ext I
    by_cases h : IsBottom I <;> simp only [h, ite_true, ite_false, Pi.add_apply, add_zero]
  map_smul' c x := by
    ext I
    by_cases h : IsBottom I <;>
      simp only [h, ite_true, ite_false, Pi.smul_apply, smul_zero, RingHom.id_apply]

theorem bC_of_bottom {S : (nerve A).S} (h : IsBottom S) (z : (nerve A).S → ℂ) : bC A z S = z S :=
  ite_eq_left h

theorem bC_of_not {S : (nerve A).S} (h : ¬ IsBottom S) (z : (nerve A).S → ℂ) : bC A z S = 0 :=
  ite_eq_right h

theorem bC_mem (z : (nerve A).S → ℂ) : bC A z ∈ bottomCochains A ℂ := fun _ h => bC_of_not h z

/-- **Lemma 16.4 for `D = ∏ [-w i, w i]` with complex linear maps**, in the norms with `s ^ n`. -/
theorem exists_bottomC (hn : 0 < n) (hc : 0 < c₁) (hc' : c₁ < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {V : Type} [Fintype V] [LinearOrder V]
      {A : V → Cell (2 * n)} {w : Fin (2 * n) → ℝ} {s r₁ r₂ : ℝ},
      IsGrid A (fun i => -w i) w s c₁ → 0 < r₁ → r₁ ≤ s → s ≤ r₂ → (∀ i, r₁ ≤ w i ∧ w i ≤ r₂) →
      ∃ (k : Module.End ℂ ((nerve A).S → ℂ)) (p : ((nerve A).S → ℂ) →ₗ[ℂ] ℂ),
        (∀ z ∈ bottomCochains A ℂ, k z ∈ bottomCochains A ℂ) ∧
        (∀ I J, dim J + 1 ≠ dim I → ∀ x, k (Pi.single I x) J = 0) ∧
        (∀ z ∈ bottomCochains A ℂ, bC A (δC A (k z)) + k (bC A (δC A z)) =
          z - bC A (jC A (p z))) ∧
        (∀ z, (∀ I, dim I = 0 → z I = 0) → p z = 0) ∧ (∀ x, p (bC A (jC A x)) = x) ∧
        ∀ β, 0 ≤ β → β ≤ 1 / 2 →
          (∀ z ∈ bottomCochains A ℂ, gn 0 s 0 (-β) (k z) ≤
            C * (r₂ / r₁) ^ C * s * meanLoss A s r₂ β * gn 0 s 0 β z) ∧
          (∀ z ∈ bottomCochains A ℂ, s ^ n * ‖p z‖ ≤
            C * (r₂ / r₁) ^ C * meanLoss A s r₂ β * gn 0 s 0 β z) ∧
          ∀ x, gn 0 s 0 (-β) (bC A (jC A x)) ≤
            C * (r₂ / r₁) ^ C * meanLoss A s r₂ β * (s ^ n * ‖x‖) := by
  obtain ⟨C₀, hC⟩ := lemma_16_4 (2 * n) (by omega) hc hc'
  set C := max C₀ 0 with hCdef
  have hC0 : 0 ≤ C := le_max_right _ _
  refine ⟨C + n + 1, by positivity, ?_⟩
  intro V _ _ A w s r₁ r₂ hG h1 h2 h3 hw
  have hs : 0 < s := h1.trans_le h2
  have hr₂ : 0 < r₂ := hs.trans_le h3
  obtain ⟨k, p, a1, a2, a3, a4, a5, a6⟩ := hC (E := ℂ) (y₀ := fun _ => 0) hG h1 h2 h3
    (fun i => ⟨by linarith [(hw i).1], by linarith [(hw i).1]⟩)
    fun i => ⟨by linarith [(hw i).2], by linarith [(hw i).2]⟩
  have hI {z : (nerve A).S → ℂ} (hz : z ∈ bottomCochains A ℂ) :
      Complex.I • z ∈ bottomCochains A ℂ := fun I hI => by
    rw [Pi.smul_apply, hz I hI, smul_zero]
  have hsub {z z' : (nerve A).S → ℂ} (c : ℂ) (hz : z ∈ bottomCochains A ℂ)
      (hz' : z' ∈ bottomCochains A ℂ) :
      (1 / 2 : ℂ) • (z + c • z') ∈ bottomCochains A ℂ := fun I hI => by
    rw [Pi.smul_apply, Pi.add_apply, Pi.smul_apply, hz I hI, hz' I hI, smul_zero, add_zero,
      smul_zero]
  refine ⟨clin k, clin p, fun z hz => hsub _ (a1 z hz) (a1 _ (hI hz)), fun I J hIJ x => ?_,
    fun z hz => ?_, fun z hz => ?_, fun x => ?_, ?_⟩
  · have h4 : cmp k J I = 0 := not_not.1 fun h => hIJ (a2 I J h)
    have h5 (y : ℂ) : k (Pi.single I y) J = 0 := by rw [← cmp_apply, h4, LinearMap.zero_apply]
    rw [clin_apply, ← Pi.single_smul, Pi.smul_apply, Pi.add_apply, Pi.smul_apply, h5, h5, smul_zero,
      add_zero, smul_zero]
  · have b1 : bC A (δC A (k z)) + k (bC A (δC A z)) = z - bC A (jC A (p z)) := a3 z hz
    have b2 : bC A (δC A (k (Complex.I • z))) + k (bC A (δC A (Complex.I • z))) =
      Complex.I • z - bC A (jC A (p (Complex.I • z))) := a3 _ (hI hz)
    rw [map_smul (δC A) Complex.I z, map_smul (bC A)] at b2
    rw [clin_apply, clin_apply, clin_apply]
    simp only [map_smul, map_add]
    calc _ = (1 / 2 : ℂ) • (bC A (δC A (k z)) + k (bC A (δC A z))) + (-(1 / 2 : ℂ) * Complex.I) •
          (bC A (δC A (k (Complex.I • z))) + k (Complex.I • bC A (δC A z))) := by module
      _ = _ := by
        rw [b1, b2]
        match_scalars
        · linear_combination (-(1 / 2 : ℂ)) * Complex.I_sq
        · ring
        · ring
  · rw [clin_apply, a4 z hz, a4 _ fun I hI => by rw [Pi.smul_apply, hz I hI, smul_zero], smul_zero,
      add_zero, smul_zero]
  · have b1 (x : ℂ) : p (bC A (jC A x)) = x := a5 x
    have b2 := b1 (Complex.I • x)
    rw [map_smul, map_smul] at b2
    rw [clin_apply, b1, b2, smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul]
    module
  intro β hβ hβ'
  set X := r₂ / r₁ with hXdef
  have hX : 1 ≤ X := (one_le_div h1).2 (h2.trans h3)
  have hX0 : 0 < X := by linarith
  obtain ⟨d1, d2, d3⟩ := a6 β hβ hβ'
  have hL : 0 ≤ meanLoss A s r₂ β := zero_le_one.trans (one_le_meanLoss hG.pos hs hr₂)
  set 𝓛 := meanLoss A s r₂ β
  -- the constants
  have hr : r₂ ≤ X * s := by
    rw [hXdef, div_mul_eq_mul_div, le_div_iff₀ h1]
    exact mul_le_mul_of_nonneg_left h2 hr₂.le
  have hpow : r₂ ^ (((2 * n : ℕ) : ℝ) / 2) = r₂ ^ n := by
    rw [← Real.rpow_natCast]
    congr 1
    push_cast
    ring
  have hCX : C₀ * X ^ C₀ ≤ C * X ^ C :=
    const_mul_rpow_le (le_max_left _ _) (le_max_left _ _) hC0 hX
  have hCC (j : ℝ) (hj : 0 ≤ j) (hj' : j ≤ n + 1) :
      C * X ^ C * X ^ j ≤ (C + n + 1) * X ^ (C + n + 1) := by
    rw [mul_assoc, ← Real.rpow_add hX0]
    exact mul_le_mul (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
      (Real.rpow_le_rpow_of_exponent_le hX (by linarith)) (by positivity) (by positivity)
  have hCC0 : C * X ^ C ≤ (C + n + 1) * X ^ (C + n + 1) := by
    simpa using hCC 0 le_rfl (by positivity)
  rw [hpow] at d2 d3
  simp only [cn_eq_gn hG.pos hs, neg_zero] at d1 d2 d3
  refine ⟨fun z hz => ?_, fun z hz => ?_, fun x => ?_⟩
  · have e1 : C₀ * X ^ C₀ * r₂ * 𝓛 ≤ (C + n + 1) * X ^ (C + n + 1) * s * 𝓛 := by
      refine mul_le_mul_of_nonneg_right ?_ hL
      calc C₀ * X ^ C₀ * r₂ ≤ C * X ^ C * (X * s) := mul_le_mul hCX hr hr₂.le (by positivity)
        _ = C * X ^ C * X ^ (1 : ℝ) * s := by rw [Real.rpow_one]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (hCC 1 zero_le_one
          (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])) hs.le
    have e2 (z) (hz : z ∈ bottomCochains A ℂ) := (d1 z hz).trans
      (mul_le_mul_of_nonneg_right e1 (gn_nonneg 0 s 0 β z))
    exact gn_clin_le hG.pos hs (e2 z hz) (e2 _ (hI hz))
  · have e1 (z) (hz : z ∈ bottomCochains A ℂ) : s ^ n * ‖p z‖ ≤
        (C + n + 1) * X ^ (C + n + 1) * 𝓛 * gn 0 s 0 β z := by
      calc s ^ n * ‖p z‖ ≤ ‖p z‖ * r₂ ^ n := by
            rw [mul_comm]
            exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs.le h3 n) (norm_nonneg _)
        _ ≤ _ := d2 z hz
        _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hCX.trans hCC0) hL)
          (gn_nonneg 0 s 0 β z)
    have e2 := e1 z hz
    have e3 := e1 _ (hI hz)
    rw [gn_smul, Complex.norm_I, one_mul] at e3
    have e4 := norm_add_le (p z) (-Complex.I • p (Complex.I • z))
    rw [norm_smul, norm_neg, Complex.norm_I, one_mul] at e4
    have e5 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    rw [clin_apply, norm_smul, e5]
    have e6 := mul_le_mul_of_nonneg_left e4 (pow_pos hs n).le
    linarith
  · refine (d3 x).trans ?_
    have e1 : r₂ ^ n ≤ X ^ (n : ℝ) * s ^ n := by
      rw [Real.rpow_natCast, ← mul_pow]
      exact pow_le_pow_left₀ hr₂.le hr n
    calc C₀ * X ^ C₀ * r₂ ^ n * 𝓛 * ‖x‖ ≤ C * X ^ C * (X ^ (n : ℝ) * s ^ n) * 𝓛 * ‖x‖ := by
          gcongr
      _ = C * X ^ C * X ^ (n : ℝ) * 𝓛 * (s ^ n * ‖x‖) := by ring
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hCC n (by positivity)
            (by linarith)) hL) (by positivity)

end Bottom

/-! ### The components of the cochains with values in `𝒦` -/

section Components

variable (T : TypeData) {V : Type} [Fintype V] [LinearOrder V] (A : V → Cell (2 * T.n))
  (hA : ∀ v, 0 < (A v).s)

/-- The indices of the basis of `𝒦`. -/
abbrev IK : Type := {_S : Finset (Fin (2 * T.n)) // T.kind ≠ .noK}

/-- The component of the coordinate `i` of `𝒦`, a cochain on the bottom simplices. -/
noncomputable def kc (i : IK T) : cellK T A hA →ₗ[ℂ] ((nerve A).S → ℂ) where
  toFun z S := kPart S (z.1 S) i
  map_add' x y := funext fun S => congrFun (map_add (kPart S) (x.1 S) (y.1 S)) i
  map_smul' c x := funext fun S => congrFun (map_smul (kPart S) c (x.1 S)) i

/-- The cochain with given components. -/
def ok : (IK T → (nerve A).S → ℂ) →ₗ[ℂ] cellK T A hA where
  toFun x := ⟨fun S b => match b with
    | ⟨.inl _, _⟩ => 0
    | ⟨.inr i, _⟩ => x i S, fun S b hb => by
      obtain ⟨i | i, hi⟩ := b
      · rfl
      · exact absurd hb (by simp)⟩
  map_add' x y := Subtype.ext <| funext fun S => funext fun b => by
    obtain ⟨i | i, hi⟩ := b
    · exact (add_zero (0 : ℂ)).symm
    · rfl
  map_smul' c x := Subtype.ext <| funext fun S => funext fun b => by
    obtain ⟨i | i, hi⟩ := b
    · exact (smul_zero c).symm
    · rfl

variable {T A hA}

theorem kc_of_bottom {S : (nerve A).S} (h : IsBottom S) (i : IK T) (z : cellK T A hA) :
    kc T A hA i z S = z.1 S ⟨.inr i, h⟩ := kPart_of_bottom h _ _

theorem kc_mem (i : IK T) (z : cellK T A hA) : kc T A hA i z ∈ bottomCochains A ℂ := fun S h =>
  congrFun (kPart_of_not h (z.1 S)) i

/-- Two elements with the same components are equal. -/
theorem ext_kc {z z' : cellK T A hA} (h : ∀ i, kc T A hA i z = kc T A hA i z') : z = z' := by
  refine Subtype.ext (funext fun S => funext fun b => ?_)
  obtain ⟨i | i, hi⟩ := b
  · exact (z.2 S _ rfl).trans (z'.2 S _ rfl).symm
  · rw [← kc_of_bottom hi, h, kc_of_bottom hi]

theorem kc_ok {x : IK T → (nerve A).S → ℂ} (i : IK T) (hx : x i ∈ bottomCochains A ℂ) :
    kc T A hA i (ok T A hA x) = x i := funext fun S => by
  by_cases h : IsBottom S
  · exact kc_of_bottom h _ _
  · rw [kc_mem i _ S h, hx S h]

theorem kc_δ (i : IK T) (z : cellK T A hA) :
    kc T A hA i ⟨cellδ T A hA z.1, cellδ_mem_cellK z.2⟩ = bC A (δC A (kc T A hA i z)) :=
  funext fun S' => by
    by_cases h : IsBottom S'
    · rw [kc_of_bottom h, bC_of_bottom h, δC_apply]
      change cellδ T A hA z.1 S' _ = _
      rw [cellδ_apply]
      refine (Finset.sum_apply _ _ _).trans (Finset.sum_congr rfl fun S _ => ?_)
      by_cases h0 : eps S.1 S'.1 = 0
      · rw [h0, zero_smul, zero_smul]
        rfl
      · refine congrArg (fun v : ℂ => eps S.1 S'.1 • v) ?_
        exact (kPart_of_bottom h (cellR T A hA S S' (z.1 S)) i).symm.trans
          (congrFun (kPart_cellR (eps_lt h0).le h (z.1 S)) i)
    · rw [kc_mem i _ S' h, bC_of_not h]

/-- A component is bounded by the norm. -/
theorem size_mul_norm_kc (z : cellK T A hA) (S : (nerve A).S) :
    ‖z.1 S‖ = ∑ i : IK T, size S ^ (T.n + 0 : ℤ) * ‖kc T A hA i z S‖ := by
  by_cases h : IsBottom S
  · symm
    refine Fintype.sum_of_injective (fun i : IK T => (⟨.inr i, h⟩ : T.Coord (IsBottom S)))
      (fun i j h => Sum.inr_injective (Subtype.ext_iff.1 h)) _ _ (fun b hb => ?_) fun i => ?_
    · obtain ⟨i | i, hi⟩ := b
      · change _ * ‖z.1 S _‖ = 0
        rw [z.2 S _ rfl, norm_zero, mul_zero]
      · exact absurd ⟨i, rfl⟩ hb
    · rw [kc_of_bottom h, add_zero]
      rfl
  · rw [InK.eq_zero (z.2 S) h, norm_zero]
    refine (Finset.sum_eq_zero fun i _ => ?_).symm
    rw [kc_mem i z S h, norm_zero, mul_zero]

theorem gn_kc_le {s : ℝ} (hs : 0 < s) (t : ℤ) (β : ℝ) (i : IK T) (z : cellK T A hA) :
    gn 0 s t β (kc T A hA i z) ≤ zNorm T A hA s t β z.1 := by
  refine nb_le_of_le (fun S => (zpow_pos (size_pos hA S) _).le) (size_pos hA) hs t β fun S => ?_
  have h := size_pos hA S
  rw [size_dim hA, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (zpow_pos h _).le
  change _ ≤ ‖z.1 S‖
  rw [size_mul_norm_kc]
  exact Finset.single_le_sum (f := fun i => size S ^ (T.n + 0 : ℤ) * ‖kc T A hA i z S‖)
    (fun j _ => by positivity) (Finset.mem_univ i)

/-- The norm is bounded by the sum of the norms of the components. -/
theorem zNorm_le_sum {s : ℝ} (hs : 0 < s) (t : ℤ) (β : ℝ) (z : cellK T A hA) :
    zNorm T A hA s t β z.1 ≤ ∑ i, gn 0 s t β (kc T A hA i z) := by
  let f (i : IK T) (S : (nerve A).S) : ℝ := size S ^ (T.n + 0 : ℤ) * ‖kc T A hA i z S‖
  have hf (i S) : 0 ≤ f i S := mul_nonneg (zpow_pos (size_pos hA S) _).le (norm_nonneg _)
  have h0 (S : (nerve A).S) : 0 ≤ size S ^ (-(dim S : ℤ)) := (zpow_pos (size_pos hA S) _).le
  have h1 := nb_sum (N := fun _ : (nerve A).S => normSeminorm ℝ ℝ) h0 (size_pos hA) hs t β
    Finset.univ f
  refine le_trans (nb_le_of_le h0 (size_pos hA) hs t β fun S => ?_) (h1.trans
    (Finset.sum_le_sum fun i _ => nb_le_of_le h0 (size_pos hA) hs t β fun S => ?_))
  · refine mul_le_mul_of_nonneg_left (le_of_eq ?_) (h0 S)
    change ‖z.1 S‖ = ‖(∑ i, f i) S‖
    rw [Finset.sum_apply, Real.norm_of_nonneg (Finset.sum_nonneg fun i _ => hf i S),
      size_mul_norm_kc]
  · change _ * ‖f i S‖ ≤ _ * ‖kc T A hA i z S‖
    rw [Real.norm_of_nonneg (hf i S), size_dim hA, mul_assoc]

theorem mem_cellGrad_iff {l : ℤ} {z : cellK T A hA} : z.1 ∈ cellGrad T A hA l ↔
    ∀ (i : IK T) S, ((2 * T.δ + i.1.card : ℕ) : ℤ) + dim S ≠ l → kc T A hA i z S = 0 := by
  refine mem_gradE.trans ⟨fun h i S hi => ?_, fun h S b hb => ?_⟩
  · by_cases h1 : IsBottom S
    · rw [kc_of_bottom h1]
      exact h S ⟨.inr i, h1⟩ fun h2 => hi (by
        change ((2 * T.δ + i.1.card : ℕ) : ℤ) = l - (dim S : ℕ) at h2
        omega)
    · exact kc_mem i z S h1
  · obtain ⟨i | i, hi⟩ := b
    · exact z.2 S _ rfl
    · rw [← kc_of_bottom hi]
      refine h i S fun h2 => hb ?_
      change ((2 * T.δ + i.1.card : ℕ) : ℤ) = l - (dim S : ℕ)
      omega

end Components

/-- **The contraction of `C(𝒦)`** onto `𝒦` for the differential `δ`: the maps, their degrees, and
the bounds (e:KK), with the mean loss of Lemma 16.4. -/
structure KMaps (T : TypeData) {V : Type} [Fintype V] [LinearOrder V] (A : V → Cell (2 * T.n))
    (hA : ∀ v, 0 < (A v).s) (s : ℝ) (F : ℝ → ℝ) (p₀ : cellK T A hA →ₗ[ℂ] (IK T → ℂ))
    (j₀ : (IK T → ℂ) →ₗ[ℂ] cellK T A hA) (k₀ : Module.End ℂ (cellK T A hA)) : Prop where
  htpy : ∀ z : cellK T A hA, z - j₀ (p₀ z) =
    ⟨cellδ T A hA (k₀ z).1, cellδ_mem_cellK (k₀ z).2⟩ +
      k₀ ⟨cellδ T A hA z.1, cellδ_mem_cellK z.2⟩
  pj : ∀ x, p₀ (j₀ x) = x
  p_vertex : ∀ z : cellK T A hA, (∀ S, dim S = 0 → z.1 S = 0) → p₀ z = 0
  p_const : ∀ (z : cellK T A hA) (x : T.Bo → ℂ), (∀ S, dim S = 0 → ∀ (h : IsBottom S) i,
    z.1 S ⟨.inr i, h⟩ = x (.inr i)) → ∀ i, p₀ z i = x (.inr i)
  p_degree : ∀ l, ∀ z : cellK T A hA, z.1 ∈ cellGrad T A hA l →
    ∀ i : IK T, ((2 * T.δ + i.1.card : ℕ) : ℤ) ≠ l → p₀ z i = 0
  j_degree : ∀ l x, (∀ i : IK T, ((2 * T.δ + i.1.card : ℕ) : ℤ) ≠ l → x i = 0) →
    (j₀ x).1 ∈ cellGrad T A hA l
  k_degree : ∀ l, ∀ z : cellK T A hA, z.1 ∈ cellGrad T A hA l → (k₀ z).1 ∈ cellGrad T A hA (l - 1)
  k_le : ∀ β, 0 ≤ β → β ≤ 1 / 2 → ∀ z : cellK T A hA,
    zNorm T A hA s 0 (-β) (k₀ z).1 ≤ F β * s * zNorm T A hA s 0 β z.1
  p_le : ∀ β, 0 ≤ β → β ≤ 1 / 2 → ∀ z : cellK T A hA,
    ruleNorm (fun _ => (T.n : ℤ)) s (p₀ z) ≤ F β * zNorm T A hA s 0 β z.1
  j_le : ∀ β, 0 ≤ β → β ≤ 1 / 2 → ∀ x,
    zNorm T A hA s 0 (-β) (j₀ x).1 ≤ F β * ruleNorm (fun _ => (T.n : ℤ)) s x

/-- **Lemma 16.4 on `C(𝒦)`.** -/
theorem exists_kMaps (T : TypeData) (hn : 0 < T.n) {c₁ : ℝ} (hc : 0 < c₁) (hc' : c₁ < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {V : Type} [Fintype V] [LinearOrder V] (A : V → Cell (2 * T.n))
      (hA : ∀ v, 0 < (A v).s) (w : Fin (2 * T.n) → ℝ) (s r₁ r₂ : ℝ),
      IsGrid A (fun i => -w i) w s c₁ → 0 < r₁ → r₁ ≤ s → s ≤ r₂ →
      (∀ i, r₁ ≤ w i ∧ w i ≤ r₂) → ∃ p₀ j₀ k₀,
        KMaps T A hA s (fun β => C * (r₂ / r₁) ^ C * meanLoss A s r₂ β) p₀ j₀ k₀ := by
  obtain ⟨C, hC0, hC⟩ := exists_bottomC hn hc hc'
  set N : ℝ := (Fintype.card (IK T) : ℝ) with hN
  have hN0 : 0 ≤ N := Nat.cast_nonneg _
  refine ⟨(N + 1) * C, by positivity, fun {V _ _} A hA w s r₁ r₂ hG h1 h2 h3 hw => ?_⟩
  have hs : 0 < s := h1.trans_le h2
  have hr₂ : 0 < r₂ := hs.trans_le h3
  obtain ⟨k, p, a1, a2, a3, a4, a5, a6⟩ := hC hG h1 h2 h3 hw
  set X := r₂ / r₁
  have hX : 1 ≤ X := (one_le_div h1).2 (h2.trans h3)
  have hCC : (N + 1) * (C * X ^ C) ≤ (N + 1) * C * X ^ ((N + 1) * C) := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hX (by nlinarith))
      (by positivity)
  -- the maps
  let p₀ : cellK T A hA →ₗ[ℂ] (IK T → ℂ) := LinearMap.pi fun i => p ∘ₗ kc T A hA i
  let j₀ : (IK T → ℂ) →ₗ[ℂ] cellK T A hA :=
    ok T A hA ∘ₗ LinearMap.pi fun i => bC A ∘ₗ jC A ∘ₗ LinearMap.proj i
  let k₀ : Module.End ℂ (cellK T A hA) := ok T A hA ∘ₗ LinearMap.pi fun i => k ∘ₗ kc T A hA i
  have hp₀ (z i) : p₀ z i = p (kc T A hA i z) := rfl
  have hj₀ (x i) : kc T A hA i (j₀ x) = bC A (jC A (x i)) := kc_ok i (bC_mem _)
  have hk₀ (z i) : kc T A hA i (k₀ z) = k (kc T A hA i z) := kc_ok i (a1 _ (kc_mem i z))
  -- a value on the vertices
  have hv (z : cellK T A hA) (x : ℂ) (i) (hz : ∀ S, dim S = 0 → ∀ h : IsBottom S,
      z.1 S ⟨.inr i, h⟩ = x) : p (kc T A hA i z) = x := by
    rw [← sub_eq_zero, ← a5 x, ← map_sub]
    refine a4 _ fun S hS => ?_
    rw [Pi.sub_apply, sub_eq_zero]
    by_cases h : IsBottom S
    · have h5 : S.1.card = 1 := by
        have := Finset.card_pos.2 ((nerve A).ne _ S.2)
        rw [dim] at hS
        omega
      rw [kc_of_bottom h, hz S hS h, bC_of_bottom h, jC_apply, ite_eq_left h5]
    · rw [kc_mem i z S h, bC_of_not h]
  -- the bounds
  have hL (β) : 0 ≤ meanLoss A s r₂ β := zero_le_one.trans (one_le_meanLoss hG.pos hs hr₂)
  have hF (β) : 0 ≤ C * X ^ C * meanLoss A s r₂ β := mul_nonneg (by positivity) (hL β)
  have hF' (β) : (N + 1) * (C * X ^ C * meanLoss A s r₂ β) ≤
      (N + 1) * C * X ^ ((N + 1) * C) * meanLoss A s r₂ β := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hCC (hL β)
  have hsum (f : IK T → ℝ) (B : ℝ) (hf : ∀ i, f i ≤ B) (hB : 0 ≤ B) : ∑ i, f i ≤ (N + 1) * B := by
    refine (Finset.sum_le_card_nsmul _ _ B fun i _ => hf i).trans ?_
    rw [Finset.card_univ, nsmul_eq_mul]
    nlinarith
  refine ⟨p₀, j₀, k₀, ⟨fun z => ext_kc fun i => ?_, fun x => funext fun i => ?_,
    fun z hz => funext fun i => ?_, fun z x hz i => hv z _ i fun S hS h => hz S hS h i,
    fun l z hz i hi => ?_, fun l x hx => ?_, fun l z hz => ?_, fun β hβ hβ' z => ?_,
    fun β hβ hβ' z => ?_, fun β hβ hβ' x => ?_⟩⟩
  · rw [map_sub, map_add, hj₀, kc_δ, hk₀, hk₀, kc_δ]
    exact (a3 _ (kc_mem i z)).symm
  · rw [hp₀, hj₀, a5]
  · exact hv z 0 i fun S hS h => congrFun (hz S hS) _
  · refine a4 _ fun S hS => mem_cellGrad_iff.1 hz i S ?_
    rw [hS]
    simpa using hi
  · refine mem_cellGrad_iff.2 fun i S hi => ?_
    rw [hj₀]
    by_cases h : IsBottom S
    · rw [bC_of_bottom h, jC_apply]
      split_ifs with h5
      · refine hx i fun h6 => hi ?_
        rw [dim, h5]
        simpa using h6
      · rfl
    · exact bC_of_not h _
  · refine mem_cellGrad_iff.2 fun i J hJ => ?_
    rw [hk₀, ← Finset.univ_sum_single (kc T A hA i z), map_sum, Finset.sum_apply]
    refine Finset.sum_eq_zero fun S _ => ?_
    by_cases h : dim J + 1 = dim S
    · rw [mem_cellGrad_iff.1 hz i S (by omega), Pi.single_zero, map_zero, Pi.zero_apply]
    · exact a2 S J h _
  · have h0 := zNorm_nonneg (hA := hA) (s := s) 0 β z.1
    refine (zNorm_le_sum hs 0 (-β) _).trans ((hsum _ (C * X ^ C * meanLoss A s r₂ β *
      (s * zNorm T A hA s 0 β z.1)) (fun i => ?_) (mul_nonneg (hF β) (by positivity))).trans ?_)
    · rw [hk₀]
      refine ((a6 β hβ hβ').1 _ (kc_mem i z)).trans ?_
      have h5 := mul_le_mul_of_nonneg_left (gn_kc_le hs 0 β i z)
        (mul_nonneg (hF β) hs.le)
      calc _ = C * X ^ C * meanLoss A s r₂ β * s * gn 0 s 0 β (kc T A hA i z) := by ring
        _ ≤ _ := h5
        _ = _ := by ring
    · rw [← mul_assoc, mul_assoc _ s]
      exact mul_le_mul_of_nonneg_right (hF' β) (by positivity)
  · have h0 := zNorm_nonneg (hA := hA) (s := s) 0 β z.1
    refine (hsum _ (C * X ^ C * meanLoss A s r₂ β * zNorm T A hA s 0 β z.1) (fun i => ?_)
      (mul_nonneg (hF β) h0)).trans ?_
    · rw [zpow_natCast]
      exact ((a6 β hβ hβ').2.1 _ (kc_mem i z)).trans
        (mul_le_mul_of_nonneg_left (gn_kc_le hs 0 β i z) (hF β))
    · rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hF' β) h0
  · have h0 := ruleNorm_nonneg (fun _ : IK T => (T.n : ℤ)) hs.le x
    refine (zNorm_le_sum hs 0 (-β) _).trans ((hsum _ (C * X ^ C * meanLoss A s r₂ β *
      ruleNorm (fun _ => (T.n : ℤ)) s x) (fun i => ?_) (mul_nonneg (hF β) h0)).trans ?_)
    · rw [hj₀]
      refine ((a6 β hβ hβ').2.2 _).trans (mul_le_mul_of_nonneg_left ?_ (hF β))
      rw [← zpow_natCast]
      exact le_ruleNorm (fun _ : IK T => (T.n : ℤ)) hs.le x i
    · rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hF' β) h0

/-! ### The projection to `C(𝒦)` -/

section Projection

variable (T : TypeData) {V : Type} [Fintype V] [LinearOrder V] (A : V → Cell (2 * T.n))
  (hA : ∀ v, 0 < (A v).s)

/-- The projection to `C(𝒦)` along the cochains with values in `𝓔`. -/
noncomputable def prK : Module.End ℂ (∀ S, CellH T A hA S) :=
  LinearMap.pi fun S => kProj S ∘ₗ LinearMap.proj S

variable {T A hA}

theorem prK_mem (z : ∀ S, CellH T A hA S) : prK T A hA z ∈ cellK T A hA := fun S =>
  inK_kProj (z S)

theorem prK_of_mem {z : ∀ S, CellH T A hA S} (hz : z ∈ cellK T A hA) : prK T A hA z = z :=
  funext fun S => InK.kProj_eq (hz S)

theorem prK_of_mem_cellQ {z : ∀ S, CellH T A hA S} (hz : z ∈ cellQ T A hA) : prK T A hA z = 0 :=
  funext fun S => funext fun b => by
    change (if b.1.isRight then z S b else 0) = 0
    split_ifs with h
    · exact hz S b h
    · rfl

theorem sub_prK_mem (z : ∀ S, CellH T A hA S) : z - prK T A hA z ∈ cellQ T A hA := fun S b hb => by
  change z S b - (if b.1.isRight then z S b else 0) = 0
  rw [ite_eq_left hb, sub_self]

theorem isCompl_cellK_cellQ : IsCompl (cellK T A hA) (cellQ T A hA) := by
  refine IsCompl.of_eq ((Submodule.eq_bot_iff _).2 fun z hz => ?_)
    ((Submodule.eq_top_iff').2 fun z => ?_)
  · rw [← prK_of_mem hz.1, prK_of_mem_cellQ hz.2]
  · exact Submodule.mem_sup.2 ⟨_, prK_mem z, _, sub_prK_mem z, add_sub_cancel _ _⟩

/-- `δ` maps the cochains with values in `𝓔` to such cochains. -/
theorem cellδ_mem_cellQ {z : ∀ S, CellH T A hA S} (hz : z ∈ cellQ T A hA) :
    cellδ T A hA z ∈ cellQ T A hA := fun S' b hb => by
  rw [cellδ_apply]
  refine (Finset.sum_apply _ _ _).trans (Finset.sum_eq_zero fun S _ => ?_)
  refine (congrArg (fun v : ℂ => eps S.1 S'.1 • v) ?_).trans (smul_zero _)
  by_cases h : T.On (IsBottom S) b.1
  · exact (dite_eq_left h).trans (hz S _ hb)
  · exact dite_eq_right h

theorem zNorm_prK_le {s : ℝ} (hs : 0 < s) (t : ℤ) (β : ℝ) (z : ∀ S, CellH T A hA S) :
    zNorm T A hA s t β (prK T A hA z) ≤ zNorm T A hA s t β z :=
  nb_le_of_le (fun S => (zpow_pos (size_pos hA S) _).le) (size_pos hA) hs t β fun S =>
    mul_le_mul_of_nonneg_left (norm_kProj_le (z S)) (zpow_pos (size_pos hA S) _).le

theorem cellδ_vertex (z : ∀ S, CellH T A hA S) {S : (nerve A).S} (hS : dim S = 0) :
    cellδ T A hA z S = 0 := by
  rw [cellδ_apply]
  refine Finset.sum_eq_zero fun S' _ => ?_
  have h : eps S'.1 S.1 = 0 := by
    by_contra h
    have := (nerve A).eps_rk h
    change dim S = dim S' + 1 at this
    omega
  rw [h, zero_smul]

theorem apply_vertex {μ : Module.End ℂ (∀ S, CellH T A hA S)}
    (hμ : ∀ S S', cmp μ S' S ≠ 0 → dim S + 2 ≤ dim S') (z : ∀ S, CellH T A hA S)
    {S : (nerve A).S} (hS : dim S = 0) : μ z S = 0 := by
  rw [← Finset.univ_sum_single z, map_sum, Finset.sum_apply]
  refine Finset.sum_eq_zero fun S' _ => ?_
  rw [← cmp_apply]
  by_cases h : cmp μ S S' = 0
  · rw [h, LinearMap.zero_apply]
  · have := hμ _ _ h
    omega

end Projection

theorem _root_.LeanBridge.Induction.QuotientMaps.mono {T : TypeData} {V : Type} [Fintype V]
    [LinearOrder V] {A : V → Cell (2 * T.n)} {hA : ∀ v, 0 < (A v).s} {s : ℝ} (hs : 0 < s)
    {D : Module.End ℂ (∀ S, CellH T A hA S)} {F F' β₀ η₁ : ℝ} {pQ jQ kQ}
    (h : QuotientMaps s D F β₀ η₁ pQ jQ kQ) (hF : F ≤ F') : QuotientMaps s D F' β₀ η₁ pQ jQ kQ :=
  { h with
    k_le := fun β β' h1 h2 h3 z => (h.k_le β β' h1 h2 h3 z).trans
      (mul_le_mul_of_nonneg_right hF (zNorm_nonneg _ _ _))
    j_le := fun β h1 h2 x => (h.j_le β h1 h2 x).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hF (inv_nonneg.2 hs.le)) (ruleNorm_nonneg _ hs.le _))
    p_le := fun β h1 h2 z => (h.p_le β h1 h2 z).trans
      (mul_le_mul_of_nonneg_right hF (zNorm_nonneg _ _ _)) }

/-! ### The extension (Lemma 15.6) with bounds -/

section Extension

variable {T : TypeData} {V : Type} [Fintype V] [LinearOrder V] {A : V → Cell (2 * T.n)}
  {hA : ∀ v, 0 < (A v).s} {s : ℝ} {D : Module.End ℂ (∀ S, CellH T A hA S)} {F Λ η₀ η₁ : ℝ}
  {pQ : (∀ S, CellH T A hA S) →ₗ[ℂ] (T.Pos → ℂ)} {jQ : (T.Pos → ℂ) →ₗ[ℂ] ∀ S, CellH T A hA S}
  {kQ : Module.End ℂ (∀ S, CellH T A hA S)} {F₀ : ℝ → ℝ} {p₀ : cellK T A hA →ₗ[ℂ] (IK T → ℂ)}
  {j₀ : (IK T → ℂ) →ₗ[ℂ] cellK T A hA} {k₀ : Module.End ℂ (cellK T A hA)}

theorem zNorm_add_le (hs : 0 < s) (t : ℤ) (β : ℝ) (z z' : ∀ S, CellH T A hA S) :
    zNorm T A hA s t β (z + z') ≤ zNorm T A hA s t β z + zNorm T A hA s t β z' :=
  nb_add (fun S => (zpow_pos (size_pos hA S) _).le) (size_pos hA) hs t β z z'

theorem zNorm_neg (t : ℤ) (β : ℝ) (z : ∀ S, CellH T A hA S) :
    zNorm T A hA s t β (-z) = zNorm T A hA s t β z := by
  rw [zNorm, zNorm, nb, nb]
  congr 1
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [Pi.neg_apply, map_neg_eq_map]

/-- The third bound in (e:four), for the norms with `s ^ (-1)` in Lemma 19.3. -/
theorem zNorm_mu_le (hs : 0 < s) (h0 : 0 ≤ η₀) (h1 : 0 ≤ η₁) (hb : η₀ + η₁ ≤ 1)
    (third : ∀ β, -1 ≤ β → β ≤ 1 → ∀ z, zNorm T A hA s 1 (β + η₀) (D z - cellδ T A hA z) ≤
      Λ * zNorm T A hA s 0 β z) (w : ∀ S, CellH T A hA S) :
    zNorm T A hA s 0 (2 * η₀ + η₁) ((D - cellδ T A hA) w) ≤
      Λ * zNorm T A hA s (-1) (η₀ + η₁) w := by
  have e1 := third (η₀ + η₁ - 1) (by linarith) (by linarith) w
  have e2 : zNorm T A hA s 1 (η₀ + η₁ - 1 + η₀) (D w - cellδ T A hA w) =
      s ^ (1 : ℤ) * zNorm T A hA s 0 (η₀ + η₁ - 1 + η₀ + (1 : ℤ)) (D w - cellδ T A hA w) :=
    nb_shift (size_pos hA) hs 1 _ _
  have e3 : zNorm T A hA s (-1) (η₀ + η₁) w =
      s ^ (-1 : ℤ) * zNorm T A hA s 0 (η₀ + η₁ + (-1 : ℤ)) w := nb_shift (size_pos hA) hs (-1) _ _
  have e4 : η₀ + η₁ - 1 + η₀ + ((1 : ℤ) : ℝ) = 2 * η₀ + η₁ := by push_cast; ring
  have e5 : η₀ + η₁ + ((-1 : ℤ) : ℝ) = η₀ + η₁ - 1 := by push_cast; ring
  rw [e2, e4, zpow_one] at e1
  rw [e3, e5, zpow_neg_one, mul_left_comm, ← div_eq_inv_mul, le_div_iff₀' hs]
  exact e1

/-- A contraction in other coordinates. -/
theorem _root_.LeanCore.IsContraction.conj_equiv {𝕜 X Y Z : Type*} [Field 𝕜] [AddCommGroup X]
    [Module 𝕜 X] [AddCommGroup Y] [Module 𝕜 Y] [AddCommGroup Z] [Module 𝕜 Z]
    {D : Module.End 𝕜 X} {p : X →ₗ[𝕜] Y} {j : Y →ₗ[𝕜] X} {k : Module.End 𝕜 X}
    (h : IsContraction D 0 p j k) (e : Z ≃ₗ[𝕜] Y) :
    IsContraction D 0 (e.symm.toLinearMap ∘ₗ p) (j ∘ₗ e.toLinearMap) k where
  Dj x := (h.Dj (e x)).trans ((map_zero j).trans (map_zero (j ∘ₗ e.toLinearMap)).symm)
  pD z := (congrArg e.symm (h.pD z)).trans (map_zero e.symm)
  htpy z := by
    have h1 : (j ∘ₗ e.toLinearMap) ((e.symm.toLinearMap ∘ₗ p) z) = j (p z) :=
      congrArg j (e.apply_symm_apply (p z))
    rw [h1]
    exact h.htpy z

/-- The maps of Lemma 15.6 for `C₀ = C(𝒦)`, written in the coordinates of `𝓔_e`, `e ≥ 1`, and `𝒦`:
`p₁ = (pQ, p₀ Λ₀)`, `j₁ = (jQ - k₀ D jQ, j₀)`, `k₁ = kQ + k₀ Λ₀`. The maps `Λ₀` and `D jQ` with
values in `C(𝒦)` are parts of `1 - μ kQ` and `μ jQ`, where `μ = D - δ`. -/
structure ExtMaps (D : Module.End ℂ (∀ S, CellH T A hA S))
    (pQ : (∀ S, CellH T A hA S) →ₗ[ℂ] (T.Pos → ℂ)) (jQ : (T.Pos → ℂ) →ₗ[ℂ] ∀ S, CellH T A hA S)
    (kQ : Module.End ℂ (∀ S, CellH T A hA S)) (p₀ : cellK T A hA →ₗ[ℂ] (IK T → ℂ))
    (j₀ : (IK T → ℂ) →ₗ[ℂ] cellK T A hA) (k₀ : Module.End ℂ (cellK T A hA))
    (Λ₀ : (∀ S, CellH T A hA S) →ₗ[ℂ] cellK T A hA) (Dj' : (T.Pos → ℂ) →ₗ[ℂ] cellK T A hA)
    (p₁ : (∀ S, CellH T A hA S) →ₗ[ℂ] (T.Bo → ℂ)) (j₁ : (T.Bo → ℂ) →ₗ[ℂ] ∀ S, CellH T A hA S)
    (k₁ : Module.End ℂ (∀ S, CellH T A hA S)) : Prop where
  Λ_eq : ∀ z, (Λ₀ z).1 = z - D (kQ z) - kQ (D z) - jQ (pQ z)
  Λ_eq' : ∀ z, (Λ₀ z).1 = prK T A hA (z - (D - cellδ T A hA) (kQ z))
  Dj_eq : ∀ x, (Dj' x).1 = D (jQ x)
  Dj_eq' : ∀ x, (Dj' x).1 = prK T A hA ((D - cellδ T A hA) (jQ x))
  p_inl : ∀ z i, p₁ z (.inl i) = pQ z i
  p_inr : ∀ z i, p₁ z (.inr i) = p₀ (Λ₀ z) i
  j_eq : ∀ x, j₁ x = jQ (fun i => x (.inl i)) - (k₀ (Dj' fun i => x (.inl i))).1 +
    (j₀ fun i => x (.inr i)).1
  k_eq : ∀ z, k₁ z = kQ z + (k₀ (Λ₀ z)).1
  contr : IsContraction D 0 p₁ j₁ k₁

/-- Lemma 15.6 for `C(𝒦)`. -/
theorem exists_extMaps (hDD : D * D = 0) (hD : ∀ z ∈ cellK T A hA, D z = cellδ T A hA z)
    (hμ : ∀ S S', cmp (D - cellδ T A hA) S' S ≠ 0 → dim S + 2 ≤ dim S')
    (hQ : QuotientMaps s D F η₀ η₁ pQ jQ kQ) (hK : KMaps T A hA s F₀ p₀ j₀ k₀) :
    ∃ Λ₀ Dj' p₁ j₁ k₁, ExtMaps D pQ jQ kQ p₀ j₀ k₀ Λ₀ Dj' p₁ j₁ k₁ := by
  have hDD' (z) : D (D z) = 0 := LinearMap.congr_fun hDD z
  have hC₀ (z) (hz : z ∈ cellK T A hA) : D z ∈ cellK T A hA := by
    rw [hD z hz]; exact cellδ_mem_cellK hz
  have hDK (z : cellK T A hA) : (⟨D z, hC₀ z z.2⟩ : cellK T A hA) =
      ⟨cellδ T A hA z.1, cellδ_mem_cellK z.2⟩ := Subtype.ext (hD z z.2)
  -- the part in `𝒦` of `D w`, for `w` with values in `𝓔`
  have hprD {w} (hw : w ∈ cellQ T A hA) :
      prK T A hA (D w) = prK T A hA ((D - cellδ T A hA) w) := by
    rw [LinearMap.sub_apply, map_sub, prK_of_mem_cellQ (cellδ_mem_cellQ hw), sub_zero]
  have hv {w} (hw : w ∈ cellQ T A hA) {S : (nerve A).S} (hS : dim S = 0) :
      prK T A hA (D w) S = 0 := by
    rw [hprD hw]
    change kProj S ((D - cellδ T A hA) w S) = 0
    rw [apply_vertex hμ w hS, map_zero]
  have hDj (x) : D (jQ x) = prK T A hA (D (jQ x)) := (prK_of_mem (hQ.Dj x)).symm
  -- the contraction of `C(𝒦)`
  have hδδ (z : cellK T A hA) : D (D z.1) = 0 := hDD' z
  have h₀ (z : cellK T A hA) : (z : ∀ S, CellH T A hA S) - j₀ (p₀ z) =
      D (k₀ z) + k₀ ⟨D z, hC₀ z z.2⟩ := by
    rw [hDK, hD _ (k₀ z).2]
    exact congrArg Subtype.val (hK.htpy z)
  have h₀pD (z : cellK T A hA) : p₀ ⟨D z, hC₀ z z.2⟩ = 0 := by
    rw [hDK]
    exact hK.p_vertex _ fun S hS => cellδ_vertex _ hS
  have h₀Dj (x) : D (j₀ x) = 0 := by
    have e1 := h₀ (j₀ x)
    rw [hK.pj, sub_self] at e1
    have e2 := h₀ ⟨D (j₀ x), hC₀ _ (j₀ x).2⟩
    have e3 : (⟨D (D (j₀ x)), hC₀ _ (hC₀ _ (j₀ x).2)⟩ : cellK T A hA) = 0 := Subtype.ext (hDD' _)
    rw [h₀pD, map_zero] at e2
    have e4 : k₀ ⟨D (D (j₀ x)), hC₀ _ (hC₀ _ (j₀ x).2)⟩ = 0 := by rw [e3, map_zero]
    have e5 : (D (j₀ x) : ∀ S, CellH T A hA S) = D (k₀ ⟨D (j₀ x), hC₀ _ (j₀ x).2⟩) := by
      have e6 : (D (j₀ x) : ∀ S, CellH T A hA S) - 0 = D (k₀ ⟨D (j₀ x), hC₀ _ (j₀ x).2⟩) + 0 :=
        e2.trans (congrArg _ (congrArg Subtype.val e4))
      rwa [sub_zero, add_zero] at e6
    have e7 : ((k₀ ⟨D (j₀ x), hC₀ _ (j₀ x).2⟩ : cellK T A hA) : ∀ S, CellH T A hA S) =
        -D (k₀ (j₀ x)) := (neg_eq_of_add_eq_zero_right e1.symm).symm
    rw [e5, e7, map_neg, hDD', neg_zero]
  have hobstr (x) : p₀ ⟨D (jQ x), hQ.Dj x⟩ = 0 := hK.p_vertex _ fun S hS => by
    change D (jQ x) S = 0
    rw [hDj, hv (hQ.j_mem x) hS]
  obtain ⟨Λ₀, hΛ₀, Dj', hDj', hcon⟩ := extension hDD' (cellK T A hA) (cellQ T A hA)
    isCompl_cellK_cellQ hC₀ pQ jQ kQ hQ.p_K hQ.k_K hQ.htpy hQ.Dj hQ.pD p₀ j₀ k₀ h₀ h₀Dj h₀pD hobstr
  -- the coordinates `𝓔_e`, `e ≥ 1`, and `𝒦`
  let e : (T.Bo → ℂ) ≃ₗ[ℂ] (T.Pos → ℂ) × (IK T → ℂ) := LinearEquiv.sumArrowLequivProdArrow _ _ ℂ ℂ
  refine ⟨Λ₀, Dj', _, _, _, hΛ₀, fun z => ?_, hDj', fun x => ?_, fun z i => ?_, fun z i => ?_,
    fun x => ?_, fun z => ?_, hcon.conj_equiv e⟩
  · rw [← prK_of_mem (Λ₀ z).2, hΛ₀, map_sub, map_sub, map_sub, hprD (hQ.k_mem z),
      prK_of_mem_cellQ (hQ.k_mem _), prK_of_mem_cellQ (hQ.j_mem _), sub_zero, sub_zero, map_sub]
  · rw [hDj', hDj, hprD (hQ.j_mem x)]
  all_goals rfl

/-- The degrees of the maps of Lemma 15.6, and the values on the constant cochains. -/
theorem ExtMaps.degrees {Λ₀ Dj' p₁ j₁ k₁} (h : ExtMaps D pQ jQ kQ p₀ j₀ k₀ Λ₀ Dj' p₁ j₁ k₁)
    (hμ : ∀ S S', cmp (D - cellδ T A hA) S' S ≠ 0 → dim S + 2 ≤ dim S')
    (hDd : LinearMap.HasDegree (cellGrad T A hA) (cellGrad T A hA) 1 D)
    (hQ : QuotientMaps s D F η₀ η₁ pQ jQ kQ) (hK : KMaps T A hA s F₀ p₀ j₀ k₀) :
    (∀ z x, IsConstOnVertices z x → p₁ z = x) ∧
      LinearMap.HasDegree (cellGrad T A hA) (coordDegree T.boDeg) 0 p₁ ∧
      LinearMap.HasDegree (coordDegree T.boDeg) (cellGrad T A hA) 0 j₁ ∧
      LinearMap.HasDegree (cellGrad T A hA) (cellGrad T A hA) (-1) k₁ := by
  have hΛd (l z) (hz : z ∈ cellGrad T A hA l) : (Λ₀ z).1 ∈ cellGrad T A hA l := by
    rw [h.Λ_eq]
    refine sub_mem (sub_mem (sub_mem hz ?_) ?_) ?_
    · have := hDd _ _ (hQ.k_degree l z hz)
      rwa [neg_add_cancel_right] at this
    · have := hQ.k_degree _ _ (hDd l z hz)
      rwa [add_neg_cancel_right] at this
    · have := hQ.j_degree _ _ (hQ.p_degree l z hz)
      rwa [add_zero, add_zero] at this
  refine ⟨fun z x hz => ?_, fun l z hz => ?_, fun l x hx => ?_, fun l z hz => ?_⟩
  · refine funext fun i => ?_
    obtain ⟨i⟩ | i := i
    · exact (h.p_inl z _).trans (hQ.p_const z x hz _)
    · refine (h.p_inr z _).trans ?_
      refine hK.p_const (Λ₀ z) x (fun S hS hb i => ?_) i
      rw [h.Λ_eq']
      change (z S - (D - cellδ T A hA) (kQ z) S) ⟨.inr i, hb⟩ = _
      rw [apply_vertex hμ _ hS, sub_zero]
      exact hz S hS _
  · intro i hi
    rw [add_zero] at hi
    obtain ⟨i⟩ | i := i
    · exact (h.p_inl z _).trans (hQ.p_degree l z hz _ (by rwa [add_zero]))
    · exact (h.p_inr z _).trans (hK.p_degree l _ (hΛd l z hz) i hi)
  · rw [add_zero, h.j_eq]
    have e1 : (fun i => x (.inl i)) ∈ coordDegree (fun i : T.Pos => T.deg i.1) l :=
      fun i hi => hx (.inl i) hi
    have e2 : jQ (fun i => x (.inl i)) ∈ cellGrad T A hA l := by
      have := hQ.j_degree l _ e1
      rwa [add_zero] at this
    refine add_mem (sub_mem e2 ?_) (hK.j_degree l _ fun i hi => hx (.inr i) hi)
    have e3 := hK.k_degree (l + 1) (Dj' fun i => x (.inl i))
      (by rw [h.Dj_eq]; exact hDd l _ e2)
    rwa [add_sub_cancel_right] at e3
  · rw [h.k_eq]
    exact add_mem (hQ.k_degree l z hz) (hK.k_degree l _ (hΛd l z hz))

theorem ExtMaps.zNorm_Λ_le {Λ₀ Dj' p₁ j₁ k₁} (h : ExtMaps D pQ jQ kQ p₀ j₀ k₀ Λ₀ Dj' p₁ j₁ k₁)
    (hs : 0 < s) (hle : ∀ v, (A v).s ≤ s) (hΛ : 0 ≤ Λ) (h0 : 0 ≤ η₀) (h1 : 0 ≤ η₁)
    (hb : 2 * η₀ + η₁ ≤ 1 / 2)
    (third : ∀ β, -1 ≤ β → β ≤ 1 → ∀ z, zNorm T A hA s 1 (β + η₀) (D z - cellδ T A hA z) ≤
      Λ * zNorm T A hA s 0 β z)
    (hQ : QuotientMaps s D F η₀ η₁ pQ jQ kQ) (z) :
    zNorm T A hA s 0 (2 * η₀ + η₁) (Λ₀ z).1 ≤ (1 + Λ * F) * zNorm T A hA s 0 η₀ z := by
  have e1 : zNorm T A hA s 0 (2 * η₀ + η₁) (prK T A hA (z - (D - cellδ T A hA) (kQ z))) ≤ _ :=
    zNorm_prK_le hs 0 (2 * η₀ + η₁) _
  have e2 := zNorm_add_le (hA := hA) hs 0 (2 * η₀ + η₁) z (-(D - cellδ T A hA) (kQ z))
  rw [zNorm_neg, ← sub_eq_add_neg] at e2
  have e4 := zNorm_mono (hA := hA) hs hle 0 (show η₀ ≤ (2 * η₀ + η₁) by linarith) z
  have e5 := (zNorm_mu_le hs h0 h1 (by linarith) third (kQ z)).trans (mul_le_mul_of_nonneg_left
    (hQ.k_le η₀ (η₀ + η₁) le_rfl le_rfl (by linarith) z) hΛ)
  rw [h.Λ_eq']
  linarith

theorem ExtMaps.zNorm_Dj_le {Λ₀ Dj' p₁ j₁ k₁} (h : ExtMaps D pQ jQ kQ p₀ j₀ k₀ Λ₀ Dj' p₁ j₁ k₁)
    (hs : 0 < s) (hΛ : 0 ≤ Λ) (h0 : 0 ≤ η₀) (h1 : 0 ≤ η₁)
    (hb : 2 * η₀ + η₁ ≤ 1 / 2)
    (third : ∀ β, -1 ≤ β → β ≤ 1 → ∀ z, zNorm T A hA s 1 (β + η₀) (D z - cellδ T A hA z) ≤
      Λ * zNorm T A hA s 0 β z)
    (hQ : QuotientMaps s D F η₀ η₁ pQ jQ kQ) (x) :
    zNorm T A hA s 0 (2 * η₀ + η₁) (Dj' x).1 ≤ s⁻¹ * (Λ * F *
      ruleNorm (fun i : T.Pos => (T.n + T.e i.1 : ℤ)) s x) := by
  rw [h.Dj_eq']
  refine (zNorm_prK_le hs 0 (2 * η₀ + η₁) _).trans
    ((zNorm_mu_le hs h0 h1 (by linarith) third _).trans ?_)
  refine (mul_le_mul_of_nonneg_left (hQ.j_le _ le_rfl (by linarith) x) hΛ).trans (le_of_eq ?_)
  ring

/-- The bounds of the maps of Lemma 15.6. The loss is `F + F₀ (1 + Λ F)`. -/
theorem ExtMaps.bounds {Λ₀ Dj' p₁ j₁ k₁} (h : ExtMaps D pQ jQ kQ p₀ j₀ k₀ Λ₀ Dj' p₁ j₁ k₁)
    (hs : 0 < s) (hle : ∀ v, (A v).s ≤ s) (hF : 0 ≤ F) (hΛ : 0 ≤ Λ) (h0 : 0 ≤ η₀) (h1 : 0 ≤ η₁)
    (hb : 2 * η₀ + η₁ ≤ 1 / 2)
    (third : ∀ β, -1 ≤ β → β ≤ 1 → ∀ z, zNorm T A hA s 1 (β + η₀) (D z - cellδ T A hA z) ≤
      Λ * zNorm T A hA s 0 β z)
    (hQ : QuotientMaps s D F η₀ η₁ pQ jQ kQ) (hK : KMaps T A hA s F₀ p₀ j₀ k₀)
    (hF₀ : 0 ≤ F₀ (2 * η₀ + η₁)) :
    (∀ z, ruleNorm T.boExp s (p₁ z) ≤
        (F + F₀ (2 * η₀ + η₁) * (1 + Λ * F)) * zNorm T A hA s 0 η₀ z) ∧
      (∀ x, zNorm T A hA s 0 (-η₀) (j₁ x) ≤
        (F + F₀ (2 * η₀ + η₁) * (1 + Λ * F)) * ruleNorm T.boExp s x) ∧
      ∀ z, zNorm T A hA s 0 (-η₀) (k₁ z) ≤
        s * (F + F₀ (2 * η₀ + η₁) * (1 + Λ * F)) * zNorm T A hA s 0 η₀ z := by
  have hrule (x : T.Bo → ℂ) : ruleNorm T.boExp s x =
      ruleNorm (fun i : T.Pos => (T.n + T.e i.1 : ℤ)) s (fun i => x (.inl i)) +
        ruleNorm (fun _ : IK T => (T.n : ℤ)) s fun i => x (.inr i) := Fintype.sum_sum_type _
  set b := 2 * η₀ + η₁ with hbdef
  set L := F + F₀ b * (1 + Λ * F) with hL
  have hΛb := h.zNorm_Λ_le hs hle hΛ h0 h1 hb third hQ
  have hDb := h.zNorm_Dj_le hs hΛ h0 h1 hb third hQ
  have hk (z : cellK T A hA) : zNorm T A hA s 0 (-η₀) (k₀ z).1 ≤
      F₀ b * s * zNorm T A hA s 0 b z.1 :=
    (zNorm_mono hs hle 0 (by linarith) _).trans (hK.k_le b (by linarith) hb z)
  have hadd (z z') := zNorm_add_le (hA := hA) hs 0 (-η₀) z z'
  refine ⟨fun z => ?_, fun x => ?_, fun z => ?_⟩
  · rw [hrule, funext (h.p_inl z), funext (h.p_inr z)]
    have e1 := hQ.p_le η₀ le_rfl (by linarith) z
    have e2 := (hK.p_le b (by linarith) hb (Λ₀ z)).trans (mul_le_mul_of_nonneg_left (hΛb z) hF₀)
    refine (add_le_add e1 e2).trans (le_of_eq ?_)
    ring
  · rw [hrule, h.j_eq]
    set x₁ : T.Pos → ℂ := fun i => x (.inl i)
    set x₂ : IK T → ℂ := fun i => x (.inr i)
    have n1 := ruleNorm_nonneg (fun i : T.Pos => (T.n + T.e i.1 : ℤ)) hs.le x₁
    have n2 := ruleNorm_nonneg (fun _ : IK T => (T.n : ℤ)) hs.le x₂
    have e1 : zNorm T A hA s 0 (-η₀) (jQ x₁) ≤
        F * ruleNorm (fun i : T.Pos => (T.n + T.e i.1 : ℤ)) s x₁ := by
      refine (zNorm_neg_le hs hle (β' := η₀ + η₁) (by linarith) _).trans ?_
      refine (mul_le_mul_of_nonneg_left (hQ.j_le _ le_rfl (by linarith) _) hs.le).trans
        (le_of_eq ?_)
      field_simp
    have e2 : zNorm T A hA s 0 (-η₀) (k₀ (Dj' x₁)).1 ≤ F₀ b * (Λ * F *
        ruleNorm (fun i : T.Pos => (T.n + T.e i.1 : ℤ)) s x₁) := by
      refine (hk _).trans ((mul_le_mul_of_nonneg_left (hDb x₁) (mul_nonneg hF₀ hs.le)).trans
        (le_of_eq ?_))
      field_simp
    have e3 := (zNorm_mono (hA := hA) hs hle 0 (show -b ≤ -η₀ by linarith) _).trans
      (hK.j_le b (by linarith) hb x₂)
    have e4 := hadd (jQ x₁ + -(k₀ (Dj' x₁)).1) (j₀ x₂).1
    have e5 := hadd (jQ x₁) (-(k₀ (Dj' x₁)).1)
    rw [zNorm_neg] at e5
    have e6 : zNorm T A hA s 0 (-η₀) (jQ x₁ - (k₀ (Dj' x₁)).1 + (j₀ x₂).1) ≤
        F * ruleNorm (fun i : T.Pos => (T.n + T.e i.1 : ℤ)) s x₁ + F₀ b * (Λ * F *
          ruleNorm (fun i : T.Pos => (T.n + T.e i.1 : ℤ)) s x₁) +
            F₀ b * ruleNorm (fun _ : IK T => (T.n : ℤ)) s x₂ := by
      rw [sub_eq_add_neg]
      linarith
    refine e6.trans ?_
    have e7 := mul_nonneg hF₀ n1
    have e8 := mul_nonneg (add_nonneg hF (mul_nonneg hF₀ (mul_nonneg hΛ hF))) n2
    rw [hL]
    linarith
  · have e1 : zNorm T A hA s 0 (-η₀) (kQ z) ≤ s * (F * zNorm T A hA s 0 η₀ z) :=
      (zNorm_neg_le hs hle (β' := η₀ + η₁) (by linarith) (kQ z)).trans
        (mul_le_mul_of_nonneg_left (hQ.k_le _ _ le_rfl le_rfl (by linarith) z) hs.le)
    have e2 := (hk (Λ₀ z)).trans (mul_le_mul_of_nonneg_left (hΛb z) (mul_nonneg hF₀ hs.le))
    have e3 := hadd (kQ z) (k₀ (Λ₀ z)).1
    have e4 : s * (F * zNorm T A hA s 0 η₀ z) + F₀ b * s * ((1 + Λ * F) * zNorm T A hA s 0 η₀ z) =
        s * L * zNorm T A hA s 0 η₀ z := by rw [hL]; ring
    rw [h.k_eq, ← e4]
    exact e3.trans (add_le_add e1 e2)

end Extension

end KCochains

end LeanBridge.Induction
