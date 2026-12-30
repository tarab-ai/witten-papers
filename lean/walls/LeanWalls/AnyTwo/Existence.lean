/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Analysis.ContDiffGluing
import Geomlib.Analysis.FredholmContinuation
import Geomlib.Sobolev.WeakFDeriv
import LeanWalls.AnyTwo.Cover
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Existence of walls between any two vacua on every strip

Context: pure mathematics (an elliptic system on a branched cover of a strip, Fredholm maps).
Paper: `papers/walls-any-two/walls-any-two.tex`, Theorem 3.1 (label `AT`).

* `exists_zero_of_isClopen`: the continuation argument, by the general theorem
  `exists_mem_of_isCompact_of_isFredholm` of `geomlib`. The index is `0` for all `ε`
  (`index_eq_zero`), because this is so at `ε = 0`.
* `hasWeakFDeriv_sobolev`, `coverEq_eq_zero`: a zero of `F` satisfies the equation at every point
  off the core.
* `isLocalSolution_comp`, `exists_lift`, `exists_height`, `exists_isStripSolution`: the main sheet
  of a regular solution on the cover is a solution of the strip problem, in the sense of
  `IsStripSolution` in `Bounds.lean`.
* `theorem_3_1`: Theorem 3.1.

What is assumed in `theorem_3_1`. The statement is about the objects of the paper: the space
`sobolev`, the equation `coverEq`, the space `dataSpace` of the data. The following results of the
paper are hypotheses, each as a statement about these objects:
* the set-up: `F` is a smooth map to the data (`F`, `hF`, `hsmooth`), and its derivatives are
  Fredholm operators (`hfred`);
* Lemma 3.2 (compactness), Lemma 3.3 (the limit `ε = 0`), Lemma 3.4 (positivity);
* the regularity of the solutions off the core (`regularity`).
The target of `F` carries the symmetries: in the full space `L^p` the range of the derivative has
infinite codimension, and `hfred` and `lemma_3_3` would be false.

Differences to the paper.
* The degree modulo 2 of Fredholm maps is replaced by a theorem on the continuation of zeros, which
  is proved in `geomlib`. The exponent `p > 2` is used only in the inputs.
* The conclusion gives the map on the cover and its main sheet. The height is a function on the
  plane, of class `C²` near every point of the closed strip off the core; its extension beyond the
  strip is obtained by gluing.
-/

open Filter MeasureTheory Metric Set
open scoped ComplexConjugate ContDiff ENNReal Topology

namespace WallAnyTwo

/-! ### Continuation in `ε` -/

section continuation

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y] {F : ℝ × X → Y} {b : ℝ}

/-- The partial derivative in the second variable is continuous on `[0, b] × X`. -/
theorem continuousOn_partial (hb : 0 < b) (hF : ContDiffOn ℝ ∞ F (Icc 0 b ×ˢ univ)) :
    ContinuousOn (fun q : ℝ × X => fderiv ℝ (fun x => F (q.1, x)) q.2) (Icc 0 b ×ˢ univ) := by
  have hS : UniqueDiffOn ℝ (Icc 0 b ×ˢ (univ : Set X)) :=
    (uniqueDiffOn_Icc hb).prod uniqueDiffOn_univ
  have h1 : ContinuousOn (fun q => fderivWithin ℝ F (Icc 0 b ×ˢ univ) q ∘L .inr ℝ ℝ X)
      (Icc 0 b ×ˢ univ) :=
    (hF.continuousOn_fderivWithin hS (by simp)).clm_comp continuousOn_const
  refine h1.congr fun q hq => HasFDerivAt.fderiv ?_
  have h2 : HasFDerivWithinAt F (fderivWithin ℝ F (Icc 0 b ×ˢ univ) q) (Icc 0 b ×ˢ univ)
      (q.1, q.2) := (hF.differentiableOn (by simp) q hq).hasFDerivWithinAt
  exact hasFDerivWithinAt_univ.1 (h2.comp q.2 (hasFDerivAt_prodMk_right q.1 q.2).hasFDerivWithinAt
    fun x _ => ⟨hq.1, trivial⟩)

/-- If one of the partial derivatives is invertible and all of them are Fredholm operators, then
their index is `0`. -/
theorem index_eq_zero [CompleteSpace X] [CompleteSpace Y] (hb : 0 < b)
    (hF : ContDiffOn ℝ ∞ F (Icc 0 b ×ˢ univ))
    (hfred : ∀ t ∈ Icc 0 b, ∀ x, (fderiv ℝ (fun x => F (t, x)) x).IsFredholm) {x₀ : X}
    (hinv : (fderiv ℝ (fun x => F (0, x)) x₀).IsInvertible) {t : ℝ} (ht : t ∈ Icc 0 b) (x : X) :
    (fderiv ℝ (fun x => F (t, x)) x).index = 0 := by
  have h1 : ContinuousOn (fun q : ℝ × X => (fderiv ℝ (fun x => F (q.1, x)) q.2).index)
      (Icc 0 b ×ˢ univ) :=
    ContinuousLinearMap.index_continuousOn_isFredholm.comp (continuousOn_partial hb hF)
      fun q hq => hfred q.1 hq.1 q.2
  have h2 := (isPreconnected_Icc.prod isPreconnected_univ).constant h1 (x := (t, x)) (y := (0, x₀))
    ⟨ht, trivial⟩ ⟨left_mem_Icc.2 hb.le, trivial⟩
  exact h2.trans (LinearMap.index_of_bijective hinv.bijective)

/-- The continuation argument of the paper: a set of zeros which is open and closed in the compact
set of all zeros, with exactly one non-degenerate point over `0`, has a point over `b`. -/
theorem exists_zero_of_isClopen [CompleteSpace X] [CompleteSpace Y] (hb : 0 < b)
    (hF : ContDiffOn ℝ ∞ F (Icc 0 b ×ˢ univ))
    (hfred : ∀ t ∈ Icc 0 b, ∀ x, (fderiv ℝ (fun x => F (t, x)) x).IsFredholm)
    (hcomp : IsCompact {q | q.1 ∈ Icc 0 b ∧ F q = 0}) {P : X → Prop}
    (hP : IsClopen {q : {q | q.1 ∈ Icc 0 b ∧ F q = 0} | P q.1.2}) {x₀ : X}
    (h₀ : ∀ x, F (0, x) = 0 ↔ x = x₀) (hinv : (fderiv ℝ (fun x => F (0, x)) x₀).IsInvertible)
    (hPx₀ : P x₀) : ∃ x, F (b, x) = 0 ∧ P x := by
  let m : ℝ × X ≃ₜ ℝ × X := (Homeomorph.mulLeft₀ b hb.ne').prodCongr (Homeomorph.refl X)
  have hm (t : ℝ) (x : X) : m (t, x) = (b * t, x) := rfl
  have hI {t : ℝ} : b * t ∈ Icc 0 b ↔ t ∈ Icc (0 : ℝ) 1 := by
    rw [mem_Icc, mem_Icc, mul_nonneg_iff_of_pos_left hb, mul_le_iff_le_one_right hb]
  obtain ⟨O, hO, hOP⟩ := isOpen_induced_iff.1 hP.2
  let K : Set (ℝ × X) := {q | q.1 ∈ Icc 0 1 ∧ F (m q) = 0 ∧ P q.2}
  have hK : IsCompact K := by
    have : CompactSpace {q | q.1 ∈ Icc 0 b ∧ F q = 0} := isCompact_iff_compactSpace.1 hcomp
    convert m.isCompact_preimage.2 (hP.1.isCompact.image continuous_subtypeVal) using 1
    ext q
    constructor
    · rintro ⟨h2, h3, h4⟩
      exact ⟨⟨m q, hI.2 h2, h3⟩, h4, rfl⟩
    · rintro ⟨⟨q', h2, h3⟩, h4, h5⟩
      obtain rfl : q' = m q := h5
      exact ⟨hI.1 h2, h3, h4⟩
  have hKO : K = {q | q ∈ m ⁻¹' O ∧ q.1 ∈ Icc 0 1 ∧ F (m q) = 0} := by
    ext q
    have h1 (h : (m q).1 ∈ Icc 0 b ∧ F (m q) = 0) : m q ∈ O ↔ P q.2 :=
      Set.ext_iff.1 hOP ⟨m q, h⟩
    constructor
    · rintro ⟨h2, h3, h4⟩
      exact ⟨(h1 ⟨hI.2 h2, h3⟩).2 h4, h2, h3⟩
    · rintro ⟨h2, h3, h4⟩
      exact ⟨h3, h4, (h1 ⟨hI.2 h3, h4⟩).1 h2⟩
  have hG : ContDiffOn ℝ 2 (fun q => F (m q)) (Icc 0 1 ×ˢ univ) :=
    (hF.of_le (WithTop.coe_le_coe.2 le_top)).comp
      ((contDiff_const.mul contDiff_fst).prodMk contDiff_snd).contDiffOn
      fun q hq => ⟨hI.2 hq.1, trivial⟩
  have h0 : (fun x => F (m (0, x))) = fun x => F (0, x) := by simp [hm]
  have h1 (x : X) : ((0 : ℝ), x) ∈ K ↔ x = x₀ := by
    have h2 : ((0 : ℝ), x) ∈ K ↔ (0 : ℝ) ∈ Icc (0 : ℝ) 1 ∧ F (m (0, x)) = 0 ∧ P x := Iff.rfl
    rw [h2, hm, mul_zero, h₀ x]
    exact ⟨fun h => h.2.1, fun h => ⟨left_mem_Icc.2 zero_le_one, h, h ▸ hPx₀⟩⟩
  obtain ⟨x, -, h2, h3⟩ := exists_mem_of_isCompact_of_isFredholm hG hK
    (hO.preimage m.continuous) hKO (fun q hq => ⟨hfred _ (hI.2 hq.1) q.2,
      index_eq_zero hb hF hfred hinv (hI.2 hq.1) q.2⟩) h1 (by rw [h0]; exact hinv)
    (right_mem_Icc.2 zero_le_one)
  rw [hm, mul_one] at h2
  exact ⟨x, h2, h3⟩

end continuation

/-! ### The derivatives of the elements of the Sobolev space -/

section sobolev

variable {N : ℕ} {l η₀ : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

theorem tendsto_eLpNorm_restrict {E : Type*} [NormedAddCommGroup E] (hp : p ≠ ⊤) {q : ℝ}
    {f : ℕ → Lp E p (coverMeasure N η₀ q)} {g : Lp E p (coverMeasure N η₀ q)}
    (hf : Tendsto f atTop (𝓝 g)) {u : ℕ → ℂ → E} (hu : ∀ i, f i =ᵐ[coverMeasure N η₀ q] u i)
    {K : Set ℂ} (hK : IsCompact K) (hKc : K ⊆ cover N η₀) :
    Tendsto (fun i => eLpNorm (u i - ⇑g) p (volume.restrict K)) atTop (𝓝 0) := by
  obtain ⟨c, hc, hle⟩ := exists_restrict_le q hK hKc
  have h1 := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' f g).1 hf
  have h2 : Tendsto (fun i => c ^ (1 / p).toReal * eLpNorm (⇑(f i) - ⇑g) p (coverMeasure N η₀ q))
      atTop (𝓝 0) := by
    have h3 := ENNReal.Tendsto.const_mul (a := c ^ (1 / p).toReal) h1
      (.inr (ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg hc))
    rwa [mul_zero] at h3
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun _ => zero_le)
    fun i => ?_
  have h3 : AEStronglyMeasurable (u i - ⇑g) (coverMeasure N η₀ q) :=
    ((Lp.aestronglyMeasurable (f i)).congr (hu i)).sub (Lp.aestronglyMeasurable g)
  calc eLpNorm (u i - ⇑g) p (volume.restrict K)
      ≤ eLpNorm (u i - ⇑g) p (c • coverMeasure N η₀ q) := eLpNorm_mono_measure _ hle
    _ = c ^ (1 / p).toReal * eLpNorm (u i - ⇑g) p (coverMeasure N η₀ q) := by
        rw [eLpNorm_smul_measure_of_ne_top hp, smul_eq_mul]
        exact h3
    _ = _ := by
        congr 1
        exact eLpNorm_congr_ae ((hu i).symm.sub (EventuallyEq.refl _ _))

/-- The second component of an element of the Sobolev space is the weak derivative of the first. -/
theorem hasWeakFDeriv_sobolev (hp : p ≠ ⊤) (w : sobolev N l η₀ p) :
    HasWeakFDeriv (interior (cover N η₀)) w.1.1 w.1.2 (volume : Measure ℂ) := by
  obtain ⟨v, hv, hlim⟩ := mem_closure_iff_seq_limit.1 w.2
  choose u hu h1 h2 using hv
  have h3 := (Prod.tendsto_iff _ _).1 hlim
  refine .of_tendsto_eLpNorm (l := atTop) (w := u) (w' := fun i => fderiv ℝ (u i))
    (Fact.out : 1 ≤ p) (fun i => ?_) (fun K hK hKc => ?_) fun K hK hKc => ?_
  · exact (HasWeakFDeriv.of_contDiff ((hu i).1.of_le (by simp))).mono (subset_univ _)
      isOpen_interior
  · exact tendsto_eLpNorm_restrict hp h3.1 h1 hKc (hK.trans interior_subset)
  · exact tendsto_eLpNorm_restrict hp h3.2 h2 hKc (hK.trans interior_subset)

theorem continuousOn_residual (ε : ℝ) {S : Set ℂ} {η : ℂ → ℝ} {u ux uη : ℂ → ℂ × ℂ}
    (hη : ContinuousOn η S) (hu : ContinuousOn u S) (hx : ContinuousOn ux S)
    (hy : ContinuousOn uη S) :
    ContinuousOn (fun χ => residual ε (η χ) (u χ) (ux χ) (uη χ)) S := by
  have key (s P Q : ℂ → ℝ) (c : ℂ → ℂ) (hs : ContinuousOn s S) (hP : ContinuousOn P S)
      (hQ : ContinuousOn Q S) (hc : ContinuousOn c S) : ContinuousOn (fun χ =>
        ((uη χ).1 - c χ * (((1 + P χ) * Real.exp (-(2 * s χ)) : ℝ) * conj (ux χ).2
            + ε ^ 2 * (u χ).1 * conj (u χ).2 * conj (ux χ).1),
          (uη χ).2 + c χ * (((1 + Q χ) * Real.exp (2 * s χ) : ℝ) * conj (ux χ).1
            + ε ^ 2 * conj (u χ).1 * (u χ).2 * conj (ux χ).2))) S := by fun_prop
  have hs := continuousOn_heightFn (ε := ε) hη hu.fst hu.snd
  have hP (s : ℂ → ℝ) (hs : ContinuousOn s S) : ContinuousOn (fun χ =>
      ε ^ 2 * (‖(u χ).1‖ ^ 2 * Real.exp (2 * s χ))) S := by fun_prop
  have hQ (s : ℂ → ℝ) (hs : ContinuousOn s S) : ContinuousOn (fun χ =>
      ε ^ 2 * (‖(u χ).2‖ ^ 2 * Real.exp (-(2 * s χ)))) S := by fun_prop
  have hD {P Q : ℂ → ℝ} (hP : ContinuousOn P S) (hQ : ContinuousOn Q S) (hP0 : ∀ χ, 0 ≤ P χ)
      (hQ0 : ∀ χ, 0 ≤ Q χ) : ContinuousOn (fun χ => Complex.I / ((1 + P χ + Q χ : ℝ) : ℂ)) S := by
    have h1 : ContinuousOn (fun χ => ((1 + P χ + Q χ : ℝ) : ℂ)) S := by fun_prop
    have h2 (χ : ℂ) : (0 : ℝ) < 1 + P χ + Q χ := by linarith [hP0 χ, hQ0 χ]
    have h3 : ContinuousOn (fun _ : ℂ => Complex.I) S := continuousOn_const
    exact h3.div₀ h1 fun χ _ => Complex.ofReal_ne_zero.2 (h2 χ).ne'
  exact key _ _ _ _ hs (hP _ hs) (hQ _ hs) (hD (hP _ hs) (hQ _ hs) (fun _ => by positivity)
    fun _ => by positivity)

/-- For a map of class `C¹` both sides of the equation are continuous off the core. -/
theorem continuousOn_coverEq (hN : N ≠ 0) (ε : ℝ) {V : Set ℂ} (hV : ∀ χ ∈ V, χ ≠ 0)
    {u : ℂ → ℂ × ℂ} (hu : ContinuousOn u V) (hu' : ContinuousOn (fderiv ℝ u) V) :
    ContinuousOn (coverEq N ε u (fderiv ℝ u)) V := by
  have h6 : ContinuousOn (fun χ : ℂ => (N * χ ^ (N - 1) : ℂ)⁻¹) V :=
    (by fun_prop : Continuous fun χ : ℂ => (N * χ ^ (N - 1) : ℂ)).continuousOn.inv₀ fun χ hχ =>
      mul_ne_zero (Nat.cast_ne_zero.2 hN) (pow_ne_zero _ (hV χ hχ))
  have hI : ContinuousOn (fun _ : ℂ => Complex.I) V := continuousOn_const
  have hη : ContinuousOn (fun χ : ℂ => (χ ^ N).im) V := by fun_prop
  have h8 := continuousOn_residual ε hη hu (hu'.clm_apply h6) (hu'.clm_apply (hI.mul h6))
  have h9 : ContinuousOn (fun χ : ℂ => conj (N * χ ^ (N - 1) : ℂ) * (Complex.I / 2)) V := by
    fun_prop
  have hc : Continuous fun z : ℂ => conj z := Complex.continuous_conj
  exact (h9.mul (h8.fst.add (hc.comp_continuousOn h8.snd))).prodMk
    (h9.mul ((hc.comp_continuousOn h8.fst).sub h8.snd))

/-- The equation at every point off the core. -/
theorem coverEq_eq_zero (hp : p ≠ ⊤) (hN : N ≠ 0) {ε : ℝ} {uref u : ℂ → ℂ × ℂ}
    (huref : ContDiff ℝ ∞ uref)
    (hu : ∀ χ ∈ interior (cover N η₀), χ ≠ 0 → ContDiffAt ℝ 2 u χ) (w : sobolev N l η₀ p)
    (huw : u =ᵐ[coverMeasure N η₀ 0] fun χ => uref χ + w.1.1 χ)
    (heq : ∀ᵐ χ ∂coverMeasure N η₀ p.toReal,
      coverEq N ε (fun χ => uref χ + w.1.1 χ) (fun χ => fderiv ℝ uref χ + w.1.2 χ) χ = 0) :
    ∀ χ ∈ interior (cover N η₀), χ ≠ 0 → coverEq N ε u (fderiv ℝ u) χ = 0 := by
  let V : Set ℂ := interior (cover N η₀) ∩ {0}ᶜ
  have hV : IsOpen V := isOpen_interior.inter isOpen_compl_singleton
  have huV : ContDiffOn ℝ 2 u V := fun χ hχ => (hu χ hχ.1 hχ.2).contDiffWithinAt
  -- the derivative of `u` is the weak derivative
  have hsub {P : ℂ → Prop} {q : ℝ} (h : ∀ᵐ χ ∂coverMeasure N η₀ q, P χ) :
      ∀ᵐ χ ∂(volume : Measure ℂ), χ ∈ V → P χ :=
    (ae_restrict_iff' hV.measurableSet).1 (ae_restrict_of_ae_restrict_of_subset
      (inter_subset_left.trans interior_subset) (ae_coverMeasure.1 h))
  have h1 : HasWeakFDeriv V u (fderiv ℝ u) (volume : Measure ℂ) :=
    .of_contDiffOn hV (huV.of_le one_le_two)
  have h2 : HasWeakFDeriv V (fun χ => uref χ + w.1.1 χ) (fun χ => fderiv ℝ uref χ + w.1.2 χ)
      (volume : Measure ℂ) :=
    ((HasWeakFDeriv.of_contDiff (huref.of_le (by simp))).mono (subset_univ _) hV).add
      ((hasWeakFDeriv_sobolev hp w).mono inter_subset_left hV)
  have h3 := h1.unique (h2.congr_ae (by
    filter_upwards [hsub huw] with χ h hχ using (h hχ).symm) (.of_forall fun _ _ => rfl))
  have h4 : coverEq N ε u (fderiv ℝ u) =ᵐ[volume.restrict V] fun _ => 0 := by
    refine (ae_restrict_iff' hV.measurableSet).2 ?_
    filter_upwards [h3, hsub huw, hsub heq] with χ h5 h6 h7 hχ
    rw [← h7 hχ]
    simp only [coverEq, h5 hχ, h6 hχ]
  have h5 : ContinuousOn (coverEq N ε u (fderiv ℝ u)) V :=
    continuousOn_coverEq hN ε (V := V) (fun _ hχ => hχ.2) huV.continuousOn
      (huV.continuousOn_fderiv_of_isOpen hV one_le_two)
  exact fun χ hχ h0 => Measure.eqOn_open_of_ae_eq h4 hV h5 continuousOn_const ⟨hχ, h0⟩

end sobolev

/-! ### From the cover to the strip -/

section strip

variable {n k N : ℕ} {l a T η₀ : ℝ} {u : ℂ → ℂ × ℂ}

/-- The coordinate `z = x + i μ / a` of the strip. -/
noncomputable def toZ (a : ℝ) (z : ℝ × ℝ) : ℂ := z.1 + z.2 / a * Complex.I

/-- The point of the main sheet over `(x, μ)`. -/
noncomputable def mainRoot (N : ℕ) (a : ℝ) (z : ℝ × ℝ) : ℂ := toZ a z ^ (N : ℂ)⁻¹

@[simp] theorem toZ_re (a : ℝ) (z : ℝ × ℝ) : (toZ a z).re = z.1 := by
  simp [toZ, ← Complex.ofReal_div]

@[simp] theorem toZ_im (a : ℝ) (z : ℝ × ℝ) : (toZ a z).im = z.2 / a := by
  simp [toZ, ← Complex.ofReal_div]

theorem toZ_ne_zero (ha : 0 < a) {z : ℝ × ℝ} (h : z ≠ 0) : toZ a z ≠ 0 := by
  intro h1
  have h2 := congrArg Complex.re h1
  have h3 := congrArg Complex.im h1
  rw [toZ_re] at h2
  rw [toZ_im, Complex.zero_im, div_eq_zero_iff] at h3
  exact h (Prod.ext h2 (h3.resolve_right ha.ne'))

theorem mainRoot_pow (hN : N ≠ 0) (a : ℝ) (z : ℝ × ℝ) : mainRoot N a z ^ N = toZ a z :=
  Complex.cpow_nat_inv_pow _ hN

theorem mainRoot_zero (hN : N ≠ 0) (a : ℝ) : mainRoot N a 0 = 0 := by
  simp [mainRoot, toZ, hN]

theorem mainRoot_mem (hN : N ≠ 0) (ha : 0 < a) {z : ℝ × ℝ} (hz : z ∈ strip T) :
    mainRoot N a z ∈ cover N (T / a) := by
  change |(mainRoot N a z ^ N).im| ≤ T / a
  rw [mainRoot_pow hN, toZ_im, abs_div, abs_of_pos ha]
  exact div_le_div_of_nonneg_right hz ha.le

theorem mem_interior_strip_iff {z : ℝ × ℝ} : z ∈ interior (strip T) ↔ |z.2| < T := by
  have h1 : strip T = univ ×ˢ Icc (-T) T := by
    ext z
    simp [strip, abs_le]
  rw [h1, interior_prod_eq, interior_univ, interior_Icc]
  simp [abs_lt]

theorem abs_arg_mainRoot (hN : N ≠ 0) {z : ℝ × ℝ} (h : z.2 ≠ 0 ∨ 0 < z.1) (ha : 0 < a) :
    |(mainRoot N a z).arg| < Real.pi / N := by
  have hN' : (1 : ℝ) ≤ N := Nat.one_le_cast.2 (Nat.pos_of_ne_zero hN)
  have h0 : toZ a z ≠ 0 := toZ_ne_zero ha (by rintro rfl; simp at h)
  have h1 : |(toZ a z).arg| < Real.pi := by
    refine lt_of_le_of_ne (Complex.abs_arg_le_pi _) fun h2 => ?_
    rcases (abs_eq Real.pi_pos.le).1 h2 with h3 | h3
    · have h4 := Complex.arg_eq_pi_iff.1 h3
      rw [toZ_re, toZ_im, div_eq_zero_iff] at h4
      rcases h with h | h
      · exact h4.2.elim h ha.ne'
      · exact absurd h4.1 h.not_gt
    · exact absurd h3 (Complex.neg_pi_lt_arg _).ne'
  set v := Complex.log (toZ a z) * (N : ℂ)⁻¹
  have h2 : mainRoot N a z = Complex.exp v := Complex.cpow_def_of_ne_zero h0 _
  have h3 : v.im = (toZ a z).arg / N := by
    rw [show v = Complex.log (toZ a z) * ((N : ℝ)⁻¹ : ℝ) by simp [v], Complex.im_mul_ofReal,
      Complex.log_im, div_eq_mul_inv]
  have h4 : |v.im| < Real.pi / N := by
    rw [h3, abs_div, abs_of_pos (zero_lt_one.trans_le hN')]
    exact div_lt_div_of_pos_right h1 (zero_lt_one.trans_le hN')
  have h5 := abs_lt.1 (h4.trans_le (div_le_self Real.pi_pos.le hN'))
  rwa [h2, ← Complex.log_im, Complex.log_exp h5.1 h5.2.le]

/-- Two points of the cover over the same point differ by the deck group. -/
theorem HasSymmetries.exists_deck {cA cB : ℂ} (hu : HasSymmetries N l η₀ cA cB u) (hN : N ≠ 0)
    (hl : n * l = k) {χ v : ℂ} (hχ : χ ^ N = v ^ N) (hv : v ∈ cover N η₀) :
    ∃ ζ : ℂ, ζ ^ n = 1 ∧ (u χ).1 = ζ * (u v).1 ∧ (u χ).2 = ζ⁻¹ * (u v).2 := by
  rcases eq_or_ne v 0 with rfl | hv0
  · obtain rfl : χ = 0 := by simpa [hN] using hχ
    exact ⟨1, by simp⟩
  set r := Complex.exp (2 * Real.pi * Complex.I / N)
  set E := Complex.exp (2 * Real.pi * l * Complex.I)
  have hj (j : ℕ) : r ^ j * v ∈ cover N η₀ ∧
      u (r ^ j * v) = (E ^ j * (u v).1, (E ^ j)⁻¹ * (u v).2) := by
    induction j with
    | zero => simpa using hv
    | succ j ih =>
      have h1 : r ^ (j + 1) * v = r * (r ^ j * v) := by ring
      constructor
      · change |((r ^ (j + 1) * v) ^ N).im| ≤ η₀
        rw [h1, deck_pow hN]
        exact ih.1
      · rw [h1, hu.deck _ ih.1, ih.2, Complex.exp_neg, pow_succ, mul_inv]
        exact Prod.ext (by ring) (by ring)
  have : NeZero N := ⟨hN⟩
  obtain ⟨j, -, h2⟩ := (Complex.isPrimitiveRoot_exp N hN).eq_pow_of_pow_eq_one
    (ξ := χ / v) (by rw [div_pow, hχ, div_self (pow_ne_zero _ hv0)])
  have h3 : χ = r ^ j * v := by rw [h2, div_mul_cancel₀ _ hv0]
  refine ⟨E ^ j, ?_, ?_⟩
  · have h4 : (n : ℂ) * l = k := by exact_mod_cast hl
    have h5 : E ^ n = 1 := by
      rw [← Complex.exp_natCast_mul, Complex.exp_eq_one_iff]
      exact ⟨k, by push_cast; linear_combination (2 * Real.pi * Complex.I) * h4⟩
    rw [← pow_mul, mul_comm, pow_mul, h5, one_pow]
  · rw [h3, (hj j).2]
    exact ⟨rfl, rfl⟩

/-- A map with the monodromy vanishes at the core. -/
theorem HasSymmetries.apply_zero {cA cB : ℂ} (hu : HasSymmetries N l η₀ cA cB u) (hN : N ≠ 0)
    (hη₀ : 0 < η₀) (hl : 0 < l) (hl' : l < 1) : u 0 = 0 := by
  have h1 := hu.deck 0 (interior_subset (zero_mem_cover hN hη₀))
  have h2 : Complex.exp (2 * Real.pi * l * Complex.I) ≠ 1 := by
    intro h3
    obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.1 h3
    have h4 : (l : ℂ) = m :=
      mul_right_cancel₀ Complex.two_pi_I_ne_zero (by linear_combination hm)
    have h5 : (l : ℝ) = m := by exact_mod_cast h4
    rw [h5] at hl hl'
    have h6 : (0 : ℤ) < m := by exact_mod_cast hl
    have h7 : m < 1 := by exact_mod_cast hl'
    omega
  have h3 {x E : ℂ} (hE : E ≠ 1) (h : x = E * x) : x = 0 :=
    (mul_eq_zero.1 (by linear_combination -h : (E - 1) * x = 0)).resolve_left (sub_ne_zero.2 hE)
  rw [mul_zero, Complex.exp_neg] at h1
  exact Prod.ext (h3 h2 (congrArg Prod.fst h1))
    (h3 (fun h => h2 (inv_eq_one.1 h)) (congrArg Prod.snd h1))

theorem residual_eq_zero (hN : N ≠ 0) {ε : ℝ} {du : ℂ → ℂ →L[ℝ] ℂ × ℂ} {χ : ℂ} (hχ : χ ≠ 0)
    (h : coverEq N ε u du χ = 0) : residual ε (χ ^ N).im (u χ) (du χ (N * χ ^ (N - 1))⁻¹)
      (du χ (Complex.I * (N * χ ^ (N - 1) : ℂ)⁻¹)) = 0 := by
  have hj : conj (N * χ ^ (N - 1) : ℂ) * (Complex.I / 2) ≠ 0 := by
    simp [hN, hχ]
  have h1 := (mul_eq_zero.1 (congrArg Prod.fst h)).resolve_left hj
  have h2 := (mul_eq_zero.1 (congrArg Prod.snd h)).resolve_left hj
  set R := residual ε (χ ^ N).im (u χ) (du χ (N * χ ^ (N - 1))⁻¹)
      (du χ (Complex.I * (N * χ ^ (N - 1) : ℂ)⁻¹))
  have h3 := congrArg conj h2
  rw [map_sub, Complex.conj_conj, map_zero] at h3
  have h4 : R.1 = 0 := by linear_combination (h1 + h3) / 2
  rw [h4, map_zero, zero_sub, neg_eq_zero] at h2
  exact Prod.ext h4 h2

theorem hasFDerivAt_toZ (a : ℝ) (z : ℝ × ℝ) : HasFDerivAt (toZ a)
    (Complex.ofRealCLM ∘L .fst ℝ ℝ ℝ + (Complex.I / a) • (Complex.ofRealCLM ∘L .snd ℝ ℝ ℝ)) z := by
  convert (Complex.ofRealCLM ∘L .fst ℝ ℝ ℝ +
    (Complex.I / a) • (Complex.ofRealCLM ∘L .snd ℝ ℝ ℝ) : ℝ × ℝ →L[ℝ] ℂ).hasFDerivAt using 1
  ext z
  simp [toZ]
  ring

/-- The derivatives of a local root of `z = x + iμ/a`. -/
theorem fderiv_root (hN : N ≠ 0) {V : Set (ℝ × ℝ)} (hV : IsOpen V) {ρ : ℝ × ℝ → ℂ}
    (hρN : ∀ z ∈ V, ρ z ^ N = toZ a z) {z : ℝ × ℝ} (hz : z ∈ V) (hρ : DifferentiableAt ℝ ρ z)
    (h0 : ρ z ≠ 0) : fderiv ℝ ρ z (1, 0) = (N * ρ z ^ (N - 1) : ℂ)⁻¹ ∧
      fderiv ℝ ρ z (0, 1) = a⁻¹ • (Complex.I * (N * ρ z ^ (N - 1) : ℂ)⁻¹) := by
  have hj : (N * ρ z ^ (N - 1) : ℂ) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.2 hN) (pow_ne_zero _ h0)
  have h1 := (hρ.hasFDerivAt.pow N).congr_of_eventuallyEq (f₁ := toZ a) (by
    filter_upwards [hV.mem_nhds hz] with y hy using (hρN y hy).symm)
  have h2 (v : ℝ × ℝ) := congrArg (fun L : ℝ × ℝ →L[ℝ] ℂ => L v) ((hasFDerivAt_toZ a z).unique h1)
  have h3 := h2 (1, 0)
  have h4 := h2 (0, 1)
  simp at h3 h4
  constructor
  · refine eq_inv_of_mul_eq_one_left ?_
    rw [mul_comm, ← h3]
  · refine mul_right_cancel₀ hj ?_
    rw [Complex.real_smul, Complex.ofReal_inv, mul_assoc, mul_assoc, inv_mul_cancel₀ hj, mul_one,
      mul_comm, ← h4, div_eq_inv_mul]

/-- (S) for the map `u ∘ ρ`, where `ρ` is a local root of `z = x + iμ/a`. -/
theorem isLocalSolution_comp (hN : N ≠ 0) (ha : 0 < a) {V : Set (ℝ × ℝ)} (hV : IsOpen V)
    {ρ : ℝ × ℝ → ℂ} (hρ : ContDiffOn ℝ 2 ρ V) (hρN : ∀ z ∈ V, ρ z ^ N = toZ a z)
    (h0 : ∀ z ∈ V, toZ a z ≠ 0) (hu : ∀ z ∈ V, ContDiffAt ℝ 2 u (ρ z))
    (heq : ∀ z ∈ V, coverEq N a⁻¹ u (fderiv ℝ u) (ρ z) = 0) {h : ℝ × ℝ → ℝ}
    (hh : ∀ z ∈ V, h z = a * heightFn a⁻¹ (z.2 / a) (u (ρ z)).1 (u (ρ z)).2) :
    IsLocalSolution a V (fun z => (u (ρ z)).1) (fun z => (u (ρ z)).2) h := by
  have hU : ContDiffOn ℝ 2 (fun z => u (ρ z)) V := fun z hz =>
    (hu z hz).comp_contDiffWithinAt z (hρ z hz)
  have ha' : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ha.ne'
  have hη : ContDiffOn ℝ 2 (fun z : ℝ × ℝ => z.2 / a) V := contDiffOn_snd.div_const a
  have key (z : ℝ × ℝ) (hz : z ∈ V) :
      pmu (fun z => (u (ρ z)).1) z = Complex.I
          / (a * normK2 a ((u (ρ z)).1 * Real.exp (h z / a)) ((u (ρ z)).2 * Real.exp (-(h z / a))) :
            ℝ) * ((a ^ 2 + ‖(u (ρ z)).1‖ ^ 2 * Real.exp (2 * h z / a) : ℝ)
            * Real.exp (-(2 * h z / a)) * conj (px (fun z => (u (ρ z)).2) z)
          + (u (ρ z)).1 * conj (u (ρ z)).2 * conj (px (fun z => (u (ρ z)).1) z)) ∧
      pmu (fun z => (u (ρ z)).2) z = -Complex.I
          / (a * normK2 a ((u (ρ z)).1 * Real.exp (h z / a)) ((u (ρ z)).2 * Real.exp (-(h z / a))) :
            ℝ) * ((a ^ 2 + ‖(u (ρ z)).2‖ ^ 2 * Real.exp (-(2 * h z / a)) : ℝ)
            * Real.exp (2 * h z / a) * conj (px (fun z => (u (ρ z)).1) z)
          + conj (u (ρ z)).1 * (u (ρ z)).2 * conj (px (fun z => (u (ρ z)).2) z)) := by
    have hρz : DifferentiableAt ℝ ρ z :=
      ((hρ z hz).contDiffAt (hV.mem_nhds hz)).differentiableAt two_ne_zero
    have hρ0 : ρ z ≠ 0 := by
      intro h1
      have h2 := hρN z hz
      rw [h1, zero_pow hN] at h2
      exact h0 z hz h2.symm
    have hd := ((hu z hz).differentiableAt two_ne_zero).hasFDerivAt.comp z hρz.hasFDerivAt
    obtain ⟨h1, h2⟩ := fderiv_root hN hV hρN hz hρz hρ0
    have hx (v : ℝ × ℝ) : fderiv ℝ (fun z => (u (ρ z)).1) z v =
        (fderiv ℝ u (ρ z) (fderiv ℝ ρ z v)).1 ∧ fderiv ℝ (fun z => (u (ρ z)).2) z v =
        (fderiv ℝ u (ρ z) (fderiv ℝ ρ z v)).2 := by
      constructor
      · exact congrArg (fun L : ℝ × ℝ →L[ℝ] ℂ => L v) hd.fst.fderiv
      · exact congrArg (fun L : ℝ × ℝ →L[ℝ] ℂ => L v) hd.snd.fderiv
    have hr := residual_eq_zero hN hρ0 (heq z hz)
    rw [hρN z hz, toZ_im] at hr
    set s := heightFn a⁻¹ (z.2 / a) (u (ρ z)).1 (u (ρ z)).2 with hs
    have hsa : h z / a = s := by rw [hh z hz, mul_div_cancel_left₀ _ ha.ne']
    have hsa' : 2 * h z / a = 2 * s := by rw [mul_div_assoc, hsa]
    rw [pmu, pmu, px, px, (hx _).1, (hx _).2, (hx _).1, (hx _).2, h1, h2, map_smul, hsa, hsa']
    set ux := fderiv ℝ u (ρ z) (N * ρ z ^ (N - 1) : ℂ)⁻¹
    set uη := fderiv ℝ u (ρ z) (Complex.I * (N * ρ z ^ (N - 1) : ℂ)⁻¹)
    have hr1 := sub_eq_zero.1 (congrArg Prod.fst hr)
    have hr2 := eq_neg_of_add_eq_zero_left (congrArg Prod.snd hr)
    simp only [← hs] at hr1 hr2
    have he (t : ℝ) : Real.exp t ^ 2 = Real.exp (2 * t) := by
      rw [← Real.exp_natCast_mul, Nat.cast_ofNat]
    have hK : normK2 a ((u (ρ z)).1 * Real.exp s) ((u (ρ z)).2 * Real.exp (-s)) =
        a ^ 2 * (1 + a⁻¹ ^ 2 * (‖(u (ρ z)).1‖ ^ 2 * Real.exp (2 * s))
          + a⁻¹ ^ 2 * (‖(u (ρ z)).2‖ ^ 2 * Real.exp (-(2 * s)))) := by
      rw [normK2, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow,
        mul_pow, he, he, mul_neg]
      field_simp
    have hD : (0 : ℝ) < 1 + a⁻¹ ^ 2 * (‖(u (ρ z)).1‖ ^ 2 * Real.exp (2 * s))
          + a⁻¹ ^ 2 * (‖(u (ρ z)).2‖ ^ 2 * Real.exp (-(2 * s))) := by positivity
    have hD' := Complex.ofReal_ne_zero.2 hD.ne'
    rw [hK, Prod.smul_fst, Prod.smul_snd, hr1, hr2, Complex.real_smul, Complex.real_smul]
    generalize 1 + a⁻¹ ^ 2 * (‖(u (ρ z)).1‖ ^ 2 * Real.exp (2 * s))
          + a⁻¹ ^ 2 * (‖(u (ρ z)).2‖ ^ 2 * Real.exp (-(2 * s))) = D at hD'
    push_cast
    constructor <;> field_simp
  refine ⟨⟨hU.fst, hU.snd, ?_⟩, fun z hz => ?_, fun z hz => (key z hz).1, fun z hz => (key z hz).2⟩
  · refine ContDiffOn.congr ?_ hh
    exact contDiffOn_const.mul (((contDiff_heightFn a⁻¹).of_le
      (WithTop.coe_le_coe.2 le_top)).comp_contDiffOn (hη.prodMk (hU.fst.prodMk hU.snd)))
  · have h1 := heightEq_heightFn (ε := a⁻¹) (A := (u (ρ z)).1) (B := (u (ρ z)).2) (z.2 / a)
    rw [heightEq] at h1
    rw [hh z hz, show 2 * (a * heightFn a⁻¹ (z.2 / a) (u (ρ z)).1 (u (ρ z)).2) / a =
      2 * heightFn a⁻¹ (z.2 / a) (u (ρ z)).1 (u (ρ z)).2 by field_simp]
    field_simp at h1 ⊢
    linarith

/-- A local root of `z = x + iμ/a` through a given point of the cover. -/
theorem exists_localRoot (hN : N ≠ 0) (a : ℝ) {z₀ : ℝ × ℝ} {χ₀ : ℂ} (hχ : χ₀ ^ N = toZ a z₀)
    (h0 : toZ a z₀ ≠ 0) : ∃ V : Set (ℝ × ℝ), IsOpen V ∧ z₀ ∈ V ∧ ∃ ρ : ℝ × ℝ → ℂ,
      ContDiffOn ℝ 2 ρ V ∧ ρ z₀ = χ₀ ∧ ∀ z ∈ V, ρ z ^ N = toZ a z ∧ toZ a z ≠ 0 := by
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN
  have htoZ : ContDiff ℝ 2 (toZ a) := by
    have h1 : ContDiff ℝ 2 fun z : ℝ × ℝ => (z.1 : ℂ) :=
      Complex.ofRealCLM.contDiff.comp contDiff_fst
    have h2 : ContDiff ℝ 2 fun z : ℝ × ℝ => (z.2 : ℂ) :=
      Complex.ofRealCLM.contDiff.comp contDiff_snd
    exact h1.add ((h2.div_const (a : ℂ)).mul contDiff_const)
  have hd : ContDiff ℝ 2 fun z => toZ a z / toZ a z₀ := htoZ.div_const _
  have hV0 (z : ℝ × ℝ) (hz : toZ a z / toZ a z₀ ∈ Complex.slitPlane) : toZ a z ≠ 0 := fun h1 => by
    rw [h1, zero_div] at hz
    exact Complex.zero_notMem_slitPlane hz
  refine ⟨{z | toZ a z / toZ a z₀ ∈ Complex.slitPlane},
    Complex.isOpen_slitPlane.preimage hd.continuous, ?_,
    fun z => χ₀ * Complex.exp (Complex.log (toZ a z / toZ a z₀) / N), fun z hz => ?_, ?_,
    fun z hz => ⟨?_, hV0 z hz⟩⟩
  · rw [mem_ofPred_eq, div_self h0]
    exact Complex.one_mem_slitPlane
  · have h1 : ContDiffAt ℝ 2 (fun z => Complex.log (toZ a z / toZ a z₀)) z :=
      ((Complex.contDiffAt_log hz).restrict_scalars ℝ).comp (f := fun z => toZ a z / toZ a z₀) z
        hd.contDiffAt
    exact (contDiffAt_const.mul (h1.div_const (N : ℂ)).cexp).contDiffWithinAt
  · simp [div_self h0]
  · rw [mul_pow, hχ, ← Complex.exp_natCast_mul, mul_div_cancel₀ _ hN',
      Complex.exp_log (div_ne_zero (hV0 z hz) h0), mul_div_cancel₀ _ h0]

/-- The local solutions near a point off the core. -/
theorem exists_lift (hN : N ≠ 0) (hl : n * l = k) (ha : 0 < a) (hu : IsRegularMap N l (T / a) u)
    (heq : ∀ χ ∈ interior (cover N (T / a)), χ ≠ 0 → coverEq N a⁻¹ u (fderiv ℝ u) χ = 0)
    {z₀ : ℝ × ℝ} (hz₀ : z₀ ∈ strip T) (h0 : z₀ ≠ 0) :
    ∃ U : Set (ℝ × ℝ), IsOpen U ∧ z₀ ∈ U ∧ ∃ A' B' : ℝ × ℝ → ℂ, ContDiffOn ℝ 2 A' U ∧
      ContDiffOn ℝ 2 B' U ∧
      (∀ h : ℝ × ℝ → ℝ, (∀ z ∈ U ∩ interior (strip T),
          h z = a * heightFn a⁻¹ (z.2 / a) (A' z) (B' z)) →
        IsLocalSolution a (U ∩ interior (strip T)) A' B' h) ∧
      ∀ z ∈ U ∩ strip T, ∃ ζ : ℂ, ζ ^ n = 1 ∧ (u (mainRoot N a z)).1 = ζ * A' z ∧
        (u (mainRoot N a z)).2 = ζ⁻¹ * B' z := by
  have hw₀ := toZ_ne_zero ha h0
  have hχ₀ := mainRoot_pow hN a z₀
  have hne {χ : ℂ} {z : ℝ × ℝ} (h1 : χ ^ N = toZ a z) (h2 : toZ a z ≠ 0) : χ ≠ 0 := by
    rintro rfl
    exact h2 (h1.symm.trans (zero_pow hN))
  obtain ⟨U₀, hU₀, hχU, u', hu', huu'⟩ :=
    hu.contDiff _ (mainRoot_mem hN ha hz₀) (hne hχ₀ hw₀)
  obtain ⟨V, hV, hzV, ρ, hρ, hρ₀, hρN⟩ := exists_localRoot hN a hχ₀ hw₀
  have hU : IsOpen (V ∩ ρ ⁻¹' U₀) := hρ.continuousOn.isOpen_inter_preimage hV hU₀
  have hmem {z : ℝ × ℝ} (hz : z ∈ V) : |(ρ z ^ N).im| = |z.2| / a := by
    rw [(hρN z hz).1, toZ_im, abs_div, abs_of_pos ha]
  have hu₂ : ContDiffOn ℝ 2 (fun z => u' (ρ z)) (V ∩ ρ ⁻¹' U₀) :=
    hu'.comp (hρ.mono inter_subset_left) fun z hz => hz.2
  refine ⟨V ∩ ρ ⁻¹' U₀, hU, ⟨hzV, by rwa [mem_preimage, hρ₀]⟩, fun z => (u' (ρ z)).1,
    fun z => (u' (ρ z)).2, hu₂.fst, hu₂.snd, fun h hh => ?_, fun z hz => ?_⟩
  · refine isLocalSolution_comp hN ha (hU.inter isOpen_interior)
      (hρ.mono fun z hz => hz.1.1) (fun z hz => (hρN z hz.1.1).1) (fun z hz => (hρN z hz.1.1).2)
      (fun z hz => hu'.contDiffAt (hU₀.mem_nhds hz.1.2)) (fun z hz => ?_) hh
    have h1 : ρ z ∈ interior (cover N (T / a)) := mem_interior_cover (by
      rw [hmem hz.1.1]
      exact div_lt_div_of_pos_right (mem_interior_strip_iff.1 hz.2) ha)
    have h2 : u =ᶠ[𝓝 (ρ z)] u' := by
      filter_upwards [hU₀.mem_nhds hz.1.2, isOpen_interior.mem_nhds h1] with χ h3 h4
      exact huu' ⟨h3, interior_subset h4⟩
    have h3 : ρ z ≠ 0 := hne (hρN z hz.1.1).1 (hρN z hz.1.1).2
    have h4 := heq (ρ z) h1 h3
    simp only [coverEq, h2.fderiv_eq, h2.eq_of_nhds] at h4
    exact h4
  · have h1 : ρ z ∈ cover N (T / a) := by
      change |(ρ z ^ N).im| ≤ T / a
      rw [hmem hz.1.1]
      exact div_le_div_of_nonneg_right hz.2 ha.le
    have h2 := hu.symm.exists_deck hN hl ((mainRoot_pow hN a z).trans (hρN z hz.1.1).1.symm) h1
    rw [huu' ⟨hz.1.2, h1⟩] at h2
    exact h2

/-- The height does not change under the deck group. -/
theorem heightFn_deck (hn : n ≠ 0) {ζ A B A' B' : ℂ} (hζ : ζ ^ n = 1) (hA : A = ζ * A')
    (hB : B = ζ⁻¹ * B') (ε η : ℝ) : heightFn ε η A B = heightFn ε η A' B' := by
  have h1 := norm_eq_one_of_pow (Nat.pos_of_ne_zero hn) hζ norm_one
  refine heightFn_congr ?_ ?_ _
  · rw [hA, norm_mul, h1, one_mul]
  · rw [hB, norm_mul, norm_inv, h1, inv_one, one_mul]

theorem IsLocalSolution.mono {U V : Set (ℝ × ℝ)} {A B : ℝ × ℝ → ℂ} {h : ℝ × ℝ → ℝ}
    (hs : IsLocalSolution a U A B h) (hVU : V ⊆ U) : IsLocalSolution a V A B h :=
  ⟨⟨hs.1.1.mono hVU, hs.1.2.1.mono hVU, hs.1.2.2.mono hVU⟩, fun z hz => hs.2 z (hVU hz),
    fun z hz => hs.3 z (hVU hz), fun z hz => hs.4 z (hVU hz)⟩

/-- The height as a function on the plane, `C²` near every point of the strip off the core. -/
theorem exists_height (hN : N ≠ 0) (hn : n ≠ 0) (hl : n * l = k) (ha : 0 < a)
    (hu : IsRegularMap N l (T / a) u) (hu0 : u 0 = 0)
    (heq : ∀ χ ∈ interior (cover N (T / a)), χ ≠ 0 → coverEq N a⁻¹ u (fderiv ℝ u) χ = 0) :
    ∃ h : ℝ × ℝ → ℝ, (∃ W, IsOpen W ∧ strip T \ {0} ⊆ W ∧ ContDiffOn ℝ 2 h W) ∧
      ∀ z ∈ strip T, h z = a * heightFn a⁻¹ (z.2 / a) (u (mainRoot N a z)).1
        (u (mainRoot N a z)).2 := by
  let h₀ : ℝ × ℝ → ℝ := fun z =>
    a * heightFn a⁻¹ (z.2 / a) (u (mainRoot N a z)).1 (u (mainRoot N a z)).2
  obtain ⟨W, hW, hsW, g, hg, hgh⟩ := exists_contDiffOn_eqOn_of_local (n := 2)
    (s := strip T \ {0}) (f := h₀) fun z hz => by
      obtain ⟨U, hU, hzU, A', B', hA, hB, -, hζ⟩ := exists_lift hN hl ha hu heq hz.1 hz.2
      refine ⟨U, hU, hzU, fun z => a * heightFn a⁻¹ (z.2 / a) (A' z) (B' z), ?_, fun y hy => ?_⟩
      · have h1 : ContDiffOn ℝ 2 (fun z : ℝ × ℝ => z.2 / a) U := contDiffOn_snd.div_const a
        exact contDiffOn_const.mul (((contDiff_heightFn a⁻¹).of_le
          (WithTop.coe_le_coe.2 le_top)).comp_contDiffOn (h1.prodMk (hA.prodMk hB)))
      · obtain ⟨ζ, h1, h2, h3⟩ := hζ y ⟨hy.1, hy.2.1⟩
        exact congrArg (a * ·) (heightFn_deck hn h1 h2 h3 _ _)
  classical
  refine ⟨fun z => if z = 0 then 0 else g z, ⟨W ∩ {0}ᶜ, hW.inter isOpen_compl_singleton,
    fun z hz => ⟨hsW hz, hz.2⟩, (hg.mono inter_subset_left).congr fun z hz => ite_eq_right hz.2⟩,
    fun z hz => ?_⟩
  change (if z = 0 then 0 else g z) = _
  by_cases h0 : z = 0
  · rw [ite_eq_left h0, h0, mainRoot_zero hN, hu0, heightFn_eq (s := 0) (by simp [heightEq]),
      mul_zero]
  · rw [ite_eq_right h0]
    exact (hgh ⟨hz, h0⟩).symm

/-- The main sheet of a regular map on the cover which satisfies the equation is a solution of the
strip problem. -/
theorem exists_isStripSolution (hN : N ≠ 0) (hn : n ≠ 0) (hl : n * l = k) (ha : 0 < a)
    (hT : 0 < T) (hu : IsRegularMap N l (T / a) u) (hu0 : u 0 = 0)
    (heq : ∀ χ ∈ interior (cover N (T / a)), χ ≠ 0 → coverEq N a⁻¹ u (fderiv ℝ u) χ = 0) :
    ∃ h, IsStripSolution n a T {0} (Complex.exp (-(Real.pi * l * Complex.I)))
      (Complex.exp (Real.pi * l * Complex.I)) (fun z => (u (mainRoot N a z)).1)
      (fun z => (u (mainRoot N a z)).2) h := by
  obtain ⟨h, ⟨W, hW, hsW, hhW⟩, hh⟩ := exists_height hN hn hl ha hu hu0 heq
  have hη₀ : 0 < T / a := div_pos hT ha
  -- the right end: `z₁ ≥ L`
  have hright (ε : ℝ) (hε : 0 < ε) : ∃ L, 0 < L ∧ ∀ z ∈ strip T, L ≤ z.1 →
      ‖(u (mainRoot N a z)).1 - 1‖ < ε ∧
        ‖(u (mainRoot N a z)).2 - Complex.exp (Real.pi * l * Complex.I)‖ < ε := by
    obtain ⟨L, hL⟩ := hu.vacuum ε hε
    refine ⟨max L 1, lt_max_of_lt_right one_pos, fun z hz hx => ?_⟩
    have h1 := hL _ (mainRoot_mem hN ha hz)
      (abs_arg_mainRoot hN (.inr (one_pos.trans_le ((le_max_right _ _).trans hx))) ha)
      (by rw [mainRoot_pow hN, toZ_re]; exact (le_max_left _ _).trans hx)
    exact ⟨(norm_fst_le _).trans_lt h1, (norm_snd_le _).trans_lt h1⟩
  have hexp : ‖Complex.exp (Real.pi * l * Complex.I)‖ = 1 := by
    exact_mod_cast Complex.norm_exp_ofReal_mul_I (Real.pi * l)
  have hconj : conj (Complex.exp (Real.pi * l * Complex.I)) =
      Complex.exp (-(Real.pi * l * Complex.I)) := by
    rw [← Complex.exp_conj]
    simp
  refine ⟨h, ⟨fun z hz => ?_, fun z hz => ?_, fun z hz => ?_, fun x => ?_,
    fun x => ⟨1, one_pow n, ?_⟩, ⟨by rw [← hconj, Complex.norm_conj, hexp], hexp⟩,
    fun ε hε => ?_, fun ε hε => ?_⟩⟩
  · -- the local solutions
    obtain ⟨U, hU, hzU, A', B', hA, hB, hloc, hζ⟩ := exists_lift hN hl ha hu heq hz.1 hz.2
    refine ⟨U ∩ W, hU.inter hW, ⟨hzU, hsW hz⟩, A', B', hA.mono inter_subset_left,
      hB.mono inter_subset_left, hhW.mono inter_subset_right, ?_, fun y hy => hζ y ⟨hy.1.1, hy.2⟩⟩
    refine (hloc h fun y hy => ?_).mono (inter_subset_inter_left _ inter_subset_left)
    obtain ⟨ζ, h1, h2, h3⟩ := hζ y ⟨hy.1, interior_subset hy.2⟩
    rw [hh y (interior_subset hy.2), heightFn_deck hn h1 h2 h3]
  · -- the core
    obtain rfl : z = 0 := hz
    have h1 : ContinuousWithinAt (fun z => u (mainRoot N a z)) (strip T) 0 := by
      have h2 : ContinuousAt (mainRoot N a) 0 :=
        ContinuousAt.comp (f := toZ a) (g := fun w => w ^ (N : ℂ)⁻¹)
          (Complex.continuousAt_cpow_const_of_re_pos (.inl (by simp)) (by
            rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.ofReal_re]
            exact inv_pos.2 (Nat.cast_pos.2 (Nat.pos_of_ne_zero hN))))
          (hasFDerivAt_toZ a 0).continuousAt
      refine ContinuousWithinAt.comp (t := cover N (T / a)) (hu.continuousOn _ ?_)
        h2.continuousWithinAt fun z hz => mainRoot_mem hN ha hz
      exact mainRoot_mem hN ha (by simpa [strip] using hT.le)
    refine ⟨by simpa using hT, ?_, ?_, ?_⟩
    · simp [mainRoot_zero hN, hu0]
    · simp [mainRoot_zero hN, hu0]
    · have h2 := h1.tendsto
      rw [mainRoot_zero hN, hu0] at h2
      exact h2
  · -- the height
    have h1 := heightEq_heightFn (ε := a⁻¹) (A := (u (mainRoot N a z)).1)
      (B := (u (mainRoot N a z)).2) (z.2 / a)
    rw [heightEq] at h1
    rw [hh z hz, show 2 * (a * heightFn a⁻¹ (z.2 / a) (u (mainRoot N a z)).1
      (u (mainRoot N a z)).2) / a = 2 * heightFn a⁻¹ (z.2 / a) (u (mainRoot N a z)).1
      (u (mainRoot N a z)).2 by field_simp]
    field_simp at h1 ⊢
    linarith
  · -- the top
    rw [hu.symm.top _ (by rw [mainRoot_pow hN, toZ_im])
      (abs_arg_mainRoot hN (.inl hT.ne') ha), one_pow]
  · -- the bottom
    rw [hu.symm.bottom _ (by rw [mainRoot_pow hN, toZ_im, neg_div])
      (abs_arg_mainRoot hN (.inl (neg_ne_zero.2 hT.ne')) ha), one_mul]
  · obtain ⟨L, -, hL⟩ := hright ε hε
    exact ⟨L, fun z hz hx => ⟨1, one_pow n, by simpa using hL z hz hx⟩⟩
  · -- the left end, by the reflection `x ↦ -x`
    obtain ⟨L, -, hL⟩ := hright ε hε
    refine ⟨L, fun z hz hx => ?_⟩
    let z' : ℝ × ℝ := (-z.1, z.2)
    have hz' : z' ∈ strip T := hz
    obtain ⟨h1, h2⟩ := hL z' hz' (by change L ≤ -z.1; linarith)
    set v := mainRoot N a z'
    have hv : v ∈ cover N (T / a) := mainRoot_mem hN ha hz'
    have h3 : (Complex.exp (Real.pi * Complex.I / N) * conj v) ^ N = toZ a z := by
      rw [symm_pow hN, mainRoot_pow hN]
      apply Complex.ext <;> simp [z']
    have h4 : Complex.exp (Real.pi * Complex.I / N) * conj v ∈ cover N (T / a) := by
      have h5 := mainRoot_mem hN ha hz
      rw [cover, mem_ofPred_eq, mainRoot_pow hN] at h5
      rwa [cover, mem_ofPred_eq, h3]
    obtain ⟨ζ, hζ, hA, hB⟩ :=
      hu.symm.exists_deck hN hl ((mainRoot_pow hN a z).trans h3.symm) h4
    have hζ0 : ζ ≠ 0 := by
      rintro rfl
      simp [hn] at hζ
    rw [hu.symm.symm₁ v hv] at hA hB
    refine ⟨ζ⁻¹, by rw [inv_pow, hζ, inv_one], ?_, ?_⟩
    · rw [hA, inv_mul_cancel_left₀ hζ0, ← Complex.norm_conj]
      simpa using h1
    · rw [hB, inv_inv, mul_inv_cancel_left₀ hζ0, ← Complex.norm_conj, map_sub, Complex.conj_conj,
        ← hconj, Complex.conj_conj]
      exact h2

end strip

/-- **Theorem 3.1** of `walls-any-two.tex`, from the set-up and Lemmas 3.2, 3.3 and 3.4: for all
`a, T > 0` and `0 < l = k / n < 1 / 2` the strip problem has a solution with the symmetries (iv) and
with `ζ₁ > 0` off the core. In the paper `p > 2`; this is needed for the hypotheses, not here. There
is no Lean example in which all hypotheses hold: the ones from the set-up to `regularity` are the
results of the paper about these objects, and only `huref` is proved in Lean
(`exists_isReference`). -/
theorem theorem_3_1 {n k N : ℕ} (hk : 0 < k) (hkn : 2 * k < n) (hN : N = n / n.gcd k) {l : ℝ}
    (hl : l = k / n) {a T : ℝ} (ha : 0 < a) (hT : 0 < T) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ⊤) {uref : ℂ → ℂ × ℂ} (huref : IsReference N l (T / a) uref)
    -- the set-up: `F` is a smooth map to the data with the symmetries, and its derivatives are
    -- Fredholm operators
    (F : ℝ × sobolev N l (T / a) p → dataSpace N l (T / a) p)
    (hF : ∀ ε ∈ Icc 0 a⁻¹, ∀ w, (F (ε, w)).1 =ᵐ[coverMeasure N (T / a) p.toReal]
      coverEq N ε (fun χ => uref χ + w.1.1 χ) fun χ => fderiv ℝ uref χ + w.1.2 χ)
    (hsmooth : ContDiffOn ℝ ∞ F (Icc 0 a⁻¹ ×ˢ univ))
    (hfred : ∀ ε ∈ Icc 0 a⁻¹, ∀ w, (fderiv ℝ (fun w => F (ε, w)) w).IsFredholm)
    -- Lemma 3.2: the set `𝒵` of the zeros is compact
    (lemma_3_2 : IsCompact {q | q.1 ∈ Icc 0 a⁻¹ ∧ F q = 0})
    -- Lemma 3.3: for `ε = 0` there is exactly one solution, non-degenerate, with `ζ₁ > 0`
    (lemma_3_3 : ∃ w₀, (∀ w, F (0, w) = 0 ↔ w = w₀) ∧
      (fderiv ℝ (fun w => F (0, w)) w₀).IsInvertible ∧ IsPositive uref w₀)
    -- Lemma 3.4: `𝒵⁺` is open and closed in `𝒵`
    (lemma_3_4 : IsClopen {q : {q | q.1 ∈ Icc 0 a⁻¹ ∧ F q = 0} | IsPositive uref q.1.2})
    -- solutions in `W^{1,p}` are smooth off the core
    (regularity : ∀ ε ∈ Ioc 0 a⁻¹, ∀ w, F (ε, w) = 0 → ∃ u, IsRegularMap N l (T / a) u ∧
      u =ᵐ[coverMeasure N (T / a) 0] fun χ => uref χ + w.1.1 χ) :
    ∃ u : ℂ → ℂ × ℂ,
      -- monodromy, boundary conditions, the symmetries (iv)
      HasSymmetries N l (T / a) 1 (Complex.exp (Real.pi * l * Complex.I)) u ∧ u 0 = 0 ∧
      -- `ζ₁ > 0` off the core
      (∀ χ ∈ cover N (T / a), χ ≠ 0 → 0 < ((u χ).1 * (u χ).2).re) ∧
      -- the main sheet of `u` is a solution of the strip problem
      ∃ h, IsStripSolution n a T {0} (Complex.exp (-(Real.pi * l * Complex.I)))
        (Complex.exp (Real.pi * l * Complex.I))
        (fun z => (u ((z.1 + z.2 / a * Complex.I : ℂ) ^ (N : ℂ)⁻¹)).1)
        (fun z => (u ((z.1 + z.2 / a * Complex.I : ℂ) ^ (N : ℂ)⁻¹)).2) h := by
  have hn : 0 < n := by omega
  have hN0 : N ≠ 0 := by
    rw [hN]
    exact (Nat.div_pos (Nat.le_of_dvd hn (n.gcd_dvd_left k)) (Nat.gcd_pos_of_pos_left k hn)).ne'
  have hη₀ : 0 < T / a := div_pos hT ha
  have hnl : (n : ℝ) * l = k := by
    rw [hl]
    field_simp
  -- continuation from `ε = 0` to `ε = 1 / a`
  obtain ⟨w₀, h₀, hinv, hpos₀⟩ := lemma_3_3
  have : CompleteSpace (sobolev N l (T / a) p) := Submodule.topologicalClosure.completeSpace _
  have : CompleteSpace (dataSpace N l (T / a) p) := Submodule.topologicalClosure.completeSpace _
  obtain ⟨w, hw, v, hv, hvw, hvpos⟩ := exists_zero_of_isClopen (inv_pos.2 ha) hsmooth hfred
    lemma_3_2 lemma_3_4 h₀ hinv hpos₀
  -- the regular representative
  have hmem : a⁻¹ ∈ Icc 0 a⁻¹ := right_mem_Icc.2 (inv_pos.2 ha).le
  obtain ⟨u, hu, huw⟩ := regularity a⁻¹ ⟨inv_pos.2 ha, le_rfl⟩ w hw
  have huv : EqOn u v (cover N (T / a)) := Measure.eqOn_of_ae_eq (μ := volume)
    (ae_coverMeasure.1 (huw.trans hvw.symm)) hu.continuousOn hv (cover_subset_closure hN0 hη₀)
  have hu0 : u 0 = 0 := hu.symm.apply_zero hN0 hη₀ (by rw [hl]; positivity) (by
    rw [hl, div_lt_one (Nat.cast_pos.2 hn)]
    exact Nat.cast_lt.2 (by omega))
  refine ⟨u, hu.symm, hu0, fun χ hχ h1 => ?_, exists_isStripSolution hN0 hn.ne' hnl ha hT hu hu0
    (coverEq_eq_zero hp hN0 huref.contDiff (fun χ hχ h1 => ?_) w huw ?_)⟩
  · rw [huv hχ]
    exact hvpos χ hχ h1
  · obtain ⟨U, hU, hχU, u', hu', huu'⟩ := hu.contDiff χ (interior_subset hχ) h1
    refine (hu'.contDiffAt (hU.mem_nhds hχU)).congr_of_eventuallyEq ?_
    filter_upwards [hU.mem_nhds hχU, isOpen_interior.mem_nhds hχ] with y h2 h3
    exact huu' ⟨h2, interior_subset h3⟩
  · have h1 := hF a⁻¹ hmem w
    rw [hw] at h1
    filter_upwards [h1, Lp.coeFn_zero (ℂ × ℂ) p (coverMeasure N (T / a) p.toReal)] with χ h2 h3
    rw [← h2]
    exact h3

end WallAnyTwo
