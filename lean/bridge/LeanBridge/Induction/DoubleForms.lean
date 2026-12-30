/-
Context (true and complete): pure mathematics (L² forms on Riemannian manifolds, Hodge theory,
in Lean 4). Nothing here concerns cryptography or security.

Claim 4.13, Theorem 19.1 (`t:ind`) of the paper on Hausel's conjecture in odd degree
(`note-hausel-all`), Section 19.7 (Step 2): the forms `G_S` of Theorem 10.1 (`t:C2`) on the bottom
sets of an admissible box, and the bounds for them.

* `Setting.isFibreBasis_bo`: the forms of `DoubleZeros` are a fibre basis on the large bottom set.
* `PolyBdd`: functions which are bounded by a power of `X` for `X ≥ 1`.
* `normOn_sq_le_of_density`, `exists_mean`: norms from the bound of the density, and means.
* `doubleLoss`, `polyBdd_doubleLoss`: the constant of the splitting, a function of polynomial growth
  in `X = 1 + log (t / r)`. No power of `s` is left in it.
* `Setting.Cells.exists_bottom`: there is a bottom cell, and its base contains a ball.
* `Setting.FormData`: the forms with all numbers which belong to them;
  `Setting.FormData.exists_splitting`: the splitting on `Y₋` with the constant `doubleLoss`.
-/
import LeanBridge.Induction.Frame
import Geomlib.Hodge.ConvexFactor

open Set Filter MeasureTheory Module Bundle TopologicalSpace
open scoped Manifold Topology ENNReal NNReal ManifoldOrientation

local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace LeanBridge.Induction

open Collation LeanCore

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [MeasurableSpace M]
  [BorelSpace M] [IsManifold I ∞ M] [BoundarylessManifold I M] [SecondCountableTopology M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]

/-! ### The fibre basis on the large set -/

section Standard

variable {n : ℕ}

/-- The standard basis of `Y_x`, indexed by `Fin (finrank Y_x)`. -/
noncomputable def stdBasis (n : ℕ) : OrthonormalBasis (Fin (finrank ℝ (Y n))) ℝ (Y n) :=
  (EuclideanSpace.basisFun (Fin (2 * n)) ℝ).reindex (finCongr finrank_euclideanSpace_fin.symm)

/-- The orientation of the standard basis. -/
noncomputable def stdOri (n : ℕ) : Orientation ℝ (Y n) (Fin (finrank ℝ (Y n))) :=
  (stdBasis n).toBasis.orientation

/-- The coefficient of a form of top degree on `Y_x` for the standard orientation. -/
theorem formStar_std {q : ℕ} (hq : q = finrank ℝ (Y n)) (hq' : q = 2 * n)
    (ζ : Form 𝓘(ℝ, Y n) (Y n) ℂ q) (v : Y n) :
    formStar (I := 𝓘(ℝ, Y n)) (ManifoldOrientation.const (stdOri n)).toFun (zero_add _)
      (mcastDegree hq ζ) v 0 = ζ v fun i => EuclideanSpace.single (Fin.cast hq' i) (1 : ℝ) := by
  have h1 : (formStar (I := 𝓘(ℝ, Y n)) (ManifoldOrientation.const (stdOri n)).toFun (zero_add _)
      (mcastDegree hq ζ) v : Y n [⋀^Fin 0]→L[ℝ] ℂ) =
        hodgeStar (stdOri n) (zero_add _) (ContinuousAlternatingMap.castDegree hq (ζ v)) :=
    formStar_tangentSpace (stdOri n) (zero_add _) (mcastDegree hq ζ) v
  refine (congrArg (fun α : Y n [⋀^Fin 0]→L[ℝ] ℂ => α 0) h1).trans ?_
  refine (hodgeStar_top_apply (stdOri n) (zero_add _) _ (stdBasis n) 0).trans ?_
  have h2 : volForm (stdOri n) (stdBasis n) = 1 :=
    volForm_apply_of_orientation_eq (stdBasis n) rfl
  rw [h2, one_smul]
  refine (ContinuousAlternatingMap.castDegree_apply hq (ζ v) _).trans
    (congrArg (ζ v) (funext fun i => ?_))
  change stdBasis n (Fin.cast hq i) = _
  rw [stdBasis, OrthonormalBasis.reindex_apply, EuclideanSpace.basisFun_apply]
  rfl

end Standard

namespace Setting

variable {𝒮 : Setting I M}

/-- A test form on `D` is a test form in the sense of `IsTestIn`. -/
theorem isTestIn_of_isTestForm {n p : ℕ} {ζ : Form 𝓘(ℝ, Y n) (Y n) ℂ p} {D : Opens (Y n)}
    (h : IsTestForm 𝓘(ℝ, Y n) (D : Set (Y n)) ζ) : IsTestIn ζ D :=
  ⟨h.contMDiffFormOn, formSupport ζ, h.hasCompactFormSupport, h.formSupport_subset, fun y hy => by
    by_contra h1
    exact hy (subset_closure h1)⟩

/-- **The fibre basis `G_S`, `± G_{Sᶜ}` on the bottom set `O(D, 2 c₊ r)`**, from Theorem 10.1 with
Lemma 8.1 (`DoubleZeros`), the bound for the gradient and the properness of `h`. -/
theorem isFibreBasis_bo {o : ∀ x : M, Orientation ℝ (TangentSpace I x) (Fin (finrank ℝ E))}
    (ho : IsOrientationOn I o univ) {τ : 𝒮.Ty} (hdim : finrank ℝ E = 4 * ((𝒮.T τ).n + (𝒮.T τ).δ))
    {c : Centre (𝒮.T τ).n M} {D : Opens (Y (𝒮.T τ).n)} (hD : (D : Set (Y (𝒮.T τ).n)) ⊆ c.Ad)
    {s₂ R C₀ Cy B : ℝ} (hR : R < s₂) {G : ∀ S : Sub τ, Form I M ℂ (2 * (𝒮.T τ).δ + S.card)}
    (hG : 𝒮.RepresentsK τ c (c.bo D s₂) (fun _ => R) C₀ G)
    (dens : ∀ S (f : Y (𝒮.T τ).n → ℝ≥0∞), Measurable f → ∫⁻ m in c.bo D s₂,
      f (c.y m) * ‖formNorm (G S m)‖ₑ ^ 2 ∂riemannianVolume I M ≤
        ENNReal.ofReal B * ∫⁻ y in (D : Set (Y (𝒮.T τ).n)), f y)
    {g₀ : ℂ} {sgn : Sub τ → ℤˣ} (hg₀ : 1 ≤ C₀ * ‖g₀‖)
    (int : ∀ S (ζ : Form 𝓘(ℝ, Y (𝒮.T τ).n) (Y (𝒮.T τ).n) ℂ (2 * (𝒮.T τ).n)), IsTestIn ζ D → ∀ h,
      ∫ m in c.bo D s₂, topCoeff o (mcastDegree h
        (mwedge (mwedge (mpullbackForm I 𝓘(ℝ, Y (𝒮.T τ).n) c.y ζ) (G S)) (G Sᶜ))) m
        ∂riemannianVolume I M =
          ((sgn S : ℤ) : ℂ) * g₀ * ∫ y, ζ y fun i => EuclideanSpace.single i (1 : ℝ))
    (int' : ∀ S S', S' ≠ Sᶜ → ∀ (p : ℕ) (ζ : Form 𝓘(ℝ, Y (𝒮.T τ).n) (Y (𝒮.T τ).n) ℂ p),
      IsTestIn ζ D → ∀ h, ∫ m in c.bo D s₂, topCoeff o (mcastDegree h
        (mwedge (mwedge (mpullbackForm I 𝓘(ℝ, Y (𝒮.T τ).n) c.y ζ) (G S)) (G S'))) m
        ∂riemannianVolume I M = 0)
    (hy : ContMDiffOn I 𝓘(ℝ, Y (𝒮.T τ).n) ∞ c.y c.U) (hy' : ∀ m ∈ c.U, ‖mvfderiv I c.y m‖ ≤ Cy)
    (region : ∀ K ⊆ c.Ad, IsCompact K → IsCompact {m | m ∈ c.U ∧ c.y m ∈ K ∧ c.sP m ≤ R}) :
    IsFibreBasis I (c.bo D s₂) (D : Set (Y (𝒮.T τ).n)) c.y G (fun S => G Sᶜ) o (stdOri (𝒮.T τ).n)
        (fun S => ((sgn S : ℤ) : ℂ) * g₀) B.toNNReal Cy.toNNReal ∧
      ∀ S, ‖(((sgn S : ℤ) : ℂ) * g₀)⁻¹‖ ≤ C₀ := by
  have hfin : finrank ℝ (Y (𝒮.T τ).n) = 2 * (𝒮.T τ).n := finrank_euclideanSpace_fin
  have hg0 : g₀ ≠ 0 := fun h => by
    rw [h, norm_zero, mul_zero] at hg₀
    exact absurd hg₀ (by norm_num)
  have hcard : ∀ S : Sub τ, S.card + Sᶜ.card = 2 * (𝒮.T τ).n := fun S => by
    rw [Finset.card_add_card_compl, Fintype.card_fin]
  have hsub : (c.bo D s₂ : Set M) ⊆ c.U := fun x hx => hx.1
  have fib : ∀ S, IsFibreForm I (c.bo D s₂ : Set M) (D : Set (Y (𝒮.T τ).n)) c.y (G S)
      B.toNNReal Cy.toNNReal := fun S =>
    { isOpen := (c.bo D s₂).isOpen
      isOpen_base := D.isOpen
      contMDiffOn := hy.mono hsub
      mapsTo := fun x hx => hx.2.1
      contMDiffFormOn := (hG.closed S).1
      closed := (hG.closed S).2
      norm_le := fun x hx => (hy' x hx.1).trans (Real.le_coe_toNNReal _)
      lintegral_le := dens S
      proper := fun K hK hKc => by
        refine ⟨{m | m ∈ c.U ∧ c.y m ∈ K ∧ c.sP m ≤ R}, fun x hx =>
          ⟨hx.1, hK hx.2.1, lt_of_le_of_lt hx.2.2 hR⟩, region K (hK.trans hD) hKc,
          fun x hx hxK hx' => hG.support S x hx ?_⟩
        exact (not_le.1 fun h1 => hx' ⟨hx.1, hxK, h1⟩).le }
  have hnorm : ∀ S : Sub τ, ‖((sgn S : ℤ) : ℂ) * g₀‖ = ‖g₀‖ := fun S => by
    rw [norm_mul]
    rcases Int.units_eq_one_or (sgn S) with h | h <;> rw [h] <;> simp
  refine ⟨⟨fun S => ?_, fib, fun S => fib Sᶜ, ho.mono (subset_univ _) (c.bo D s₂).isOpen,
    fun S h => ?_, fun S l p hp hd ζ hζ => ?_, fun S S' hS m hd ζ hζ => ?_⟩, fun S => ?_⟩
  · have h1 := hcard S
    rw [hfin, hdim]
    omega
  · have h1 := hnorm S
    rw [h, norm_zero] at h1
    exact hg0 (norm_eq_zero.1 h1.symm)
  · -- the integrals
    generalize l + p = q at hp hd ζ hζ
    have hq : q = 2 * (𝒮.T τ).n := hp.trans hfin
    have h1 : ∀ v, formStar (I := 𝓘(ℝ, Y (𝒮.T τ).n)) (ManifoldOrientation.const
        (stdOri (𝒮.T τ).n)).toFun (zero_add _) (mcastDegree hp ζ) v 0 =
          ζ v fun i => EuclideanSpace.single (Fin.cast hq i) (1 : ℝ) := formStar_std hp hq ζ
    simp only [h1]
    subst hq
    refine (int S ζ (isTestIn_of_isTestForm hζ) hd).trans (congrArg _ ?_)
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun v hv => ?_).symm
    have h2 : ζ v = 0 := by
      by_contra h2
      exact hv (hζ.formSupport_subset (subset_closure h2))
    rw [h2]
    rfl
  · exact int' S S'ᶜ (fun h => hS (compl_injective h)) m ζ (isTestIn_of_isTestForm hζ) hd
  · rw [norm_inv, hnorm]
    rwa [inv_le_iff_one_le_mul₀ (norm_pos_iff.2 hg0)]

end Setting

/-! ### Functions with polynomial growth -/

/-- `0 ≤ f X ≤ K X ^ N` for `X ≥ 1`, with some numbers `K`, `N ≥ 0`. -/
def PolyBdd (f : ℝ → ℝ) : Prop :=
  ∃ N K : ℝ, 0 ≤ N ∧ 0 ≤ K ∧ ∀ X : ℝ, 1 ≤ X → 0 ≤ f X ∧ f X ≤ K * X ^ N

namespace PolyBdd

variable {f g : ℝ → ℝ}

/-- A constant. -/
theorem const {c : ℝ} (hc : 0 ≤ c) : PolyBdd fun _ => c :=
  ⟨0, c, le_rfl, hc, fun X _ => ⟨hc, by rw [Real.rpow_zero, mul_one]⟩⟩

/-- A power of `X`. -/
theorem rpow {C : ℝ} (hC : 0 ≤ C) : PolyBdd fun X => X ^ C :=
  ⟨C, 1, hC, zero_le_one, fun X hX => ⟨Real.rpow_nonneg (by linarith) _, (one_mul _).ge⟩⟩

/-- `X`. -/
theorem id : PolyBdd fun X => X := by
  simpa only [Real.rpow_one] using rpow zero_le_one

/-- A product. -/
theorem mul (hf : PolyBdd f) (hg : PolyBdd g) : PolyBdd fun X => f X * g X := by
  obtain ⟨N, K, hN, hK, h⟩ := hf
  obtain ⟨N', K', hN', hK', h'⟩ := hg
  refine ⟨N + N', K * K', by positivity, by positivity, fun X hX => ⟨mul_nonneg (h X hX).1
    (h' X hX).1, (mul_le_mul (h X hX).2 (h' X hX).2 (h' X hX).1 (by positivity)).trans
      (le_of_eq ?_)⟩⟩
  rw [Real.rpow_add (by linarith)]
  ring

/-- A sum. -/
theorem add (hf : PolyBdd f) (hg : PolyBdd g) : PolyBdd fun X => f X + g X := by
  obtain ⟨N, K, hN, hK, h⟩ := hf
  obtain ⟨N', K', hN', hK', h'⟩ := hg
  refine ⟨N + N', K + K', by positivity, by positivity, fun X hX => ⟨add_nonneg (h X hX).1
    (h' X hX).1, ?_⟩⟩
  have h1 : X ^ N ≤ X ^ (N + N') := Real.rpow_le_rpow_of_exponent_le hX (by linarith)
  have h2 : X ^ N' ≤ X ^ (N + N') := Real.rpow_le_rpow_of_exponent_le hX (by linarith)
  rw [add_mul]
  exact add_le_add ((h X hX).2.trans (mul_le_mul_of_nonneg_left h1 hK))
    ((h' X hX).2.trans (mul_le_mul_of_nonneg_left h2 hK'))

/-- A power. -/
theorem pow (hf : PolyBdd f) (n : ℕ) : PolyBdd fun X => f X ^ n := by
  induction n with
  | zero => simpa only [pow_zero] using const zero_le_one
  | succ n ih => simpa only [pow_succ] using ih.mul hf

/-- A root. -/
theorem sqrt (hf : PolyBdd f) : PolyBdd fun X => √(f X) := by
  obtain ⟨N, K, hN, hK, h⟩ := (const zero_le_one).add hf
  refine ⟨N, K, hN, hK, fun X hX => ⟨Real.sqrt_nonneg _, le_trans ?_ (h X hX).2⟩⟩
  have h0 := (h X hX).1
  by_cases h1 : 0 ≤ f X
  · nlinarith [Real.sq_sqrt h1, Real.sqrt_nonneg (f X), sq_nonneg (√(f X) - 1)]
  · refine le_trans (le_of_eq ?_) h0
    exact Real.sqrt_eq_zero_of_nonpos (not_le.1 h1).le

end PolyBdd

/-! ### Volumes and means -/

section Volume

variable {n : ℕ}

/-- The volume of the unit ball of `Y_x`. -/
noncomputable def ballVol (n : ℕ) : ℝ := (volume : Measure (Y n)).real (Metric.ball 0 1)

/-- The volume of the unit ball is positive. -/
theorem ballVol_pos (n : ℕ) : 0 < ballVol n :=
  ENNReal.toReal_pos (Metric.measure_ball_pos _ _ one_pos).ne' measure_ball_lt_top.ne

/-- The volume of a ball of radius `r`. -/
theorem volume_real_closedBall (x : Y n) {r : ℝ} (hr : 0 ≤ r) :
    (volume : Measure (Y n)).real (Metric.closedBall x r) = r ^ (2 * n) * ballVol n := by
  have h1 := Measure.addHaar_real_closedBall (volume : Measure (Y n)) x hr
  rwa [finrank_euclideanSpace_fin] at h1

/-- The volume of a set in a ball of radius `r`. -/
theorem volume_le_of_subset {Ω : Set (Y n)} {x : Y n} {r : ℝ} (hr : 0 ≤ r)
    (h : Ω ⊆ Metric.closedBall x r) : volume Ω ≤ ENNReal.ofReal (r ^ (2 * n) * ballVol n) := by
  rw [← volume_real_closedBall x hr, Measure.real,
    ENNReal.ofReal_toReal measure_closedBall_lt_top.ne]
  exact measure_mono h

/-- The mean over a ball in a convex open set. -/
theorem exists_mean {Ω : Set (Y n)} (hΩ : IsOpen Ω) (hc : Convex ℝ Ω) {x : Y n} {ρ : ℝ}
    (hρ : 0 < ρ) (hb : Metric.closedBall x ρ ⊆ Ω) {R : ℝ} (hR : ∀ x ∈ Ω, ∀ y ∈ Ω, ‖x - y‖ ≤ R) :
    ∃ (μ : Measure (Y n)) (K : Set (Y n)) (S₀ : ℝ≥0), IsConvexMean μ Ω K S₀ R.toNNReal ∧
      (S₀ : ℝ) = (ρ ^ (2 * n) * ballVol n)⁻¹ := by
  have h1 : volume (Metric.closedBall x ρ) ≠ 0 :=
    ((Metric.measure_ball_pos volume x hρ).trans_le
      (measure_mono Metric.ball_subset_closedBall)).ne'
  refine ⟨_, _, _, isConvexMean_cond hΩ hc (isCompact_closedBall x ρ) hb h1
    fun x hx y hy => (hR x hx y hy).trans (Real.le_coe_toNNReal _), ?_⟩
  rw [NNReal.coe_inv, ← volume_real_closedBall x hρ.le]
  rfl

/-- The square of the norm over `O'`, which lies over `D'`, is at most `B` times the volume of `D'`,
if the density of the form is at most `B`. -/
theorem normOn_sq_le_of_density {q : ℕ} {O O' : Opens M} (hO : O' ≤ O) {y : M → Y n}
    {D D' : Set (Y n)} (hD' : MeasurableSet D') (hy : ∀ x ∈ O', y x ∈ D') {G : Form I M ℂ q}
    (hG : ContMDiffFormOn I ∞ G (O : Set M)) {B : ℝ}
    (dens : ∀ f : Y n → ℝ≥0∞, Measurable f → ∫⁻ m in O, f (y m) * ‖formNorm (G m)‖ₑ ^ 2
      ∂riemannianVolume I M ≤ ENNReal.ofReal B * ∫⁻ y in D, f y) :
    normOn (O' : Set M) G ^ 2 ≤ ENNReal.ofReal B * volume D' := by
  have hm : AEStronglyMeasurable (fun x => formNorm (G x)) ((riemannianVolume I M).restrict O') :=
    (AEStronglyMeasurableForm.of_contMDiffFormOn_of_measure_compl ((hG.mono hO).of_le (by simp))
      O'.isOpen (by simp [Measure.restrict_apply O'.isOpen.measurableSet.compl])).formNorm ℝ
  rw [normOn, eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hm]
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_ofNat]
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num
  refine le_trans ?_ ((lintegral_mono_set hO).trans ((dens (D'.indicator 1)
    (measurable_one.indicator hD')).trans ?_))
  · refine le_of_eq (setLIntegral_congr_fun O'.isOpen.measurableSet fun x hx => ?_)
    simp only [indicator_of_mem (hy x hx), Pi.one_apply, one_mul]
  · rw [lintegral_indicator_one hD']
    exact mul_le_mul_right (Measure.restrict_apply_le _ _) _

/-- The norm of a form over a smaller set, from its density. -/
theorem normOn_le_of_density {q : ℕ} {O O' : Opens M} (hO : O' ≤ O) {y : M → Y n}
    {D D' : Set (Y n)} (hD' : MeasurableSet D') (hy : ∀ x ∈ O', y x ∈ D') {G : Form I M ℂ q}
    (hG : ContMDiffFormOn I ∞ G (O : Set M)) {B v : ℝ} (hB : 0 ≤ B)
    (dens : ∀ f : Y n → ℝ≥0∞, Measurable f → ∫⁻ m in O, f (y m) * ‖formNorm (G m)‖ₑ ^ 2
      ∂riemannianVolume I M ≤ ENNReal.ofReal B * ∫⁻ y in D, f y)
    (hv : volume D' ≤ ENNReal.ofReal v) :
    normOn (O' : Set M) G ≤ ENNReal.ofReal √(B * v) := by
  have h1 : normOn (O' : Set M) G ^ 2 ≤ ENNReal.ofReal √(B * v) ^ 2 := by
    refine (normOn_sq_le_of_density hO hD' hy hG dens).trans ((mul_le_mul_right hv _).trans ?_)
    rw [← ENNReal.ofReal_mul hB, ← ENNReal.ofReal_pow (Real.sqrt_nonneg _)]
    rcases le_or_gt 0 (B * v) with h3 | h3
    · rw [Real.sq_sqrt h3]
    · rw [ENNReal.ofReal_of_nonpos h3.le]
      exact zero_le
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast] at h1
  exact (ENNReal.rpow_le_rpow_iff (by norm_num)).1 h1

end Volume

/-! ### The constant -/

/-- The bound of the operators `Q`, `N` and of the coefficients, as a function of
`X = 1 + log (t / r)`: the density of `|G_S|²` is at most `C₀ X ^ C₀`; `r₀ s` and `CL X s` are the
inradius and the half diameter of `D₋`; `a₀` belongs to the cells. -/
noncomputable def doubleLoss (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (n : ℕ)
    (C₀ Cy r₀ CL a₀ X : ℝ) : ℝ :=
  1 + IsFibreBasis.qConst E (Y n) (Finset (Fin (2 * n))) Cy C₀ * (C₀ * X ^ C₀) +
    IsFibreBasis.qConst E (Y n) (Finset (Fin (2 * n))) Cy C₀ * (C₀ * X ^ C₀) *
      (2 * (CL * X) * √(2 ^ (2 * n) * (1 + (r₀ ^ (2 * n) * ballVol n)⁻¹ *
        ((CL * X) ^ (2 * n) * ballVol n)))) +
    √((r₀ ^ (2 * n) * ballVol n)⁻¹) * (C₀ * (pwConst E Cy * √(C₀ * X ^ C₀))) +
    2 ^ (2 * n) * √(C₀ * X ^ C₀ * ((CL * X) ^ (2 * n) * ballVol n)) +
    √((a₀ ^ (2 * n) * ballVol n)⁻¹) * (C₀ * (pwConst E Cy * √(C₀ * X ^ C₀)))

/-- The constant of `IsFibreBasis.norm_psi_le` is not negative. -/
theorem qConst_nonneg {n : ℕ} {Cy C₀ : ℝ} (hC₀ : 0 ≤ C₀) :
    0 ≤ IsFibreBasis.qConst E (Y n) (Finset (Fin (2 * n))) Cy C₀ := by
  rw [IsFibreBasis.qConst]
  positivity

/-- `doubleLoss` has polynomial growth in `X`. -/
theorem polyBdd_doubleLoss {n : ℕ} {C₀ Cy r₀ CL a₀ : ℝ} (hC₀ : 0 ≤ C₀) (hCy : 0 ≤ Cy)
    (hr₀ : 0 ≤ r₀) (hCL : 0 ≤ CL) : PolyBdd (doubleLoss E n C₀ Cy r₀ CL a₀) := by
  have hω := (ballVol_pos n).le
  have q0 : 0 ≤ IsFibreBasis.qConst E (Y n) (Finset (Fin (2 * n))) Cy C₀ := qConst_nonneg hC₀
  have p0 : 0 ≤ pwConst E Cy := pwConst_nonneg hCy
  have hB : PolyBdd fun X => C₀ * X ^ C₀ := (PolyBdd.const hC₀).mul (.rpow hC₀)
  have hX : PolyBdd fun X => CL * X := (PolyBdd.const hCL).mul .id
  have hV : PolyBdd fun X => (CL * X) ^ (2 * n) * ballVol n := (hX.pow _).mul (.const hω)
  have h2 : PolyBdd fun X : ℝ => √(2 ^ (2 * n) * (1 + (r₀ ^ (2 * n) * ballVol n)⁻¹ *
      ((CL * X) ^ (2 * n) * ballVol n))) := ((PolyBdd.const (by positivity)).mul
    ((PolyBdd.const zero_le_one).add ((PolyBdd.const (by positivity)).mul hV))).sqrt
  have h3 : PolyBdd fun X : ℝ => C₀ * (pwConst E Cy * √(C₀ * X ^ C₀)) :=
    (PolyBdd.const hC₀).mul ((PolyBdd.const p0).mul hB.sqrt)
  exact (((((PolyBdd.const zero_le_one).add ((PolyBdd.const q0).mul hB)).add
    (((PolyBdd.const q0).mul hB).mul (((PolyBdd.const zero_le_two).mul hX).mul h2))).add
      ((PolyBdd.const (Real.sqrt_nonneg _)).mul h3)).add ((PolyBdd.const (by positivity)).mul
        (hB.mul hV).sqrt)).add ((PolyBdd.const (Real.sqrt_nonneg _)).mul h3)

/-- Powers of the size `s` in the roots of the volumes. -/
theorem sqrt_scale {n : ℕ} {s : ℝ} (hs : 0 < s) (A : ℝ) (r : ℝ) :
    √(A * ((r * s) ^ (2 * n) * ballVol n)) = √(A * (r ^ (2 * n) * ballVol n)) * s ^ n := by
  have h1 : A * ((r * s) ^ (2 * n) * ballVol n) = A * (r ^ (2 * n) * ballVol n) * (s ^ n) ^ 2 := by
    rw [mul_pow, ← pow_mul, mul_comm n 2]
    ring
  rw [h1, Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq (pow_nonneg hs.le _)]

/-- The power of `s` in the root of the inverse volume is cancelled by `s ^ n`. -/
theorem mul_sqrt_inv {n : ℕ} {s : ℝ} (hs : 0 < s) (r : ℝ) :
    s ^ n * √(((r * s) ^ (2 * n) * ballVol n)⁻¹) = √((r ^ (2 * n) * ballVol n)⁻¹) := by
  have h1 := sqrt_scale (n := n) hs 1 r
  rw [one_mul, one_mul] at h1
  rw [Real.sqrt_inv, Real.sqrt_inv, h1, mul_inv, mul_left_comm, mul_inv_cancel₀ (pow_pos hs _).ne',
    mul_one]

namespace Setting

variable {𝒮 : Setting I M} {τ : 𝒮.Ty} {c : Centre (𝒮.T τ).n M} {D : Box (𝒮.T τ).n}
  {s θ Rτ η a c₁ θ₁ C₁ A₀ ct : ℝ}

/-! ### Geometry of the boxes and of the bottom cells -/

/-- The dilatations of an admissible box lie in balls. -/
theorem dil_subset (hD : Admissible (𝒮.T τ) Rτ c D s θ) {A : ℝ}
    (hpt : ∀ u, ‖u‖ ≤ A * c.pt u) (hA : 0 ≤ A) {lam : ℝ} (hl : 0 < lam) :
    (D.dil lam : Set (Y (𝒮.T τ).n)) ⊆ Metric.closedBall D.y₀ (lam * (A * s)) := by
  intro y hy
  have h1 : D.y₀ + lam⁻¹ • (y - D.y₀) ∈ D.dil 1 := by
    refine Box.mem_dil.2 fun i => ?_
    have h2 := Box.mem_dil.1 hy i
    rw [add_sub_cancel_left, map_smul, PiLp.smul_apply, smul_eq_mul, abs_mul,
      abs_of_pos (inv_pos.2 hl), one_mul, inv_mul_lt_iff₀ hl]
    exact h2
  have h2 := (hpt _).trans (mul_le_mul_of_nonneg_left (hD.outer _ h1).le hA)
  rw [norm_smul, Real.norm_of_nonneg (inv_pos.2 hl).le, inv_mul_le_iff₀ hl] at h2
  rw [Metric.mem_closedBall, dist_eq_norm]
  exact h2

/-- **There is a bottom cell**; its base contains a ball. -/
theorem Cells.exists_bottom (K : 𝒮.Cells τ c D s θ Rτ η a c₁ θ₁ C₁)
    (h : 𝒮.CellBase τ c s a θ₁ A₀ ct) (hs : 0 < s) (hc₁ : 0 < c₁) (hw : ∀ i, 0 < D.w i)
    (hcl : 0 < (𝒮.T τ).cl) (hD : Admissible (𝒮.T τ) Rτ c D s θ) (hθ : 0 ≤ θ) :
    ∃ S : (Grid.nerve K.A).S, Grid.dim S = 0 ∧ Grid.IsBottom S ∧ ∃ x : Y (𝒮.T τ).n,
      Metric.closedBall x (c₁ / (4 * (𝒮.T τ).cl) * Grid.size S) ⊆
        (cellY D θ₁ S (1 / 2) ⊓ D.dil (1 + θ) : Opens (Y (𝒮.T τ).n)) := by
  have h0 : ((fun _ => 0, 0) : (Fin (2 * (𝒮.T τ).n) → ℝ) × ℝ) ∈ ⋃ v, (K.A v).box := by
    rw [K.grid.cover]
    exact ⟨⟨fun i => by simpa using (hw i).le, fun i => (hw i).le⟩, le_rfl, hs.le⟩
  obtain ⟨v, hv⟩ := mem_iUnion.1 h0
  have hb : (K.A v).bottom = true := by
    by_contra hb
    have h1 : (K.A v).bot ≤ 0 := hv.2.1
    rw [Grid.Cell.bot, ite_eq_right hb] at h1
    exact absurd (K.grid.pos v) (not_lt.2 h1)
  let S : (Grid.nerve K.A).S := ⟨{v}, K.grid.singleton_mem hc₁ v⟩
  have hlow : ∀ i, cellLow S (some i) = (K.A v).lo i := fun i => rfl
  have hup : ∀ i, cellUp S (some i) = (K.A v).hi i := fun i => rfl
  have hsize : Grid.size S = (K.A v).s := rfl
  refine ⟨S, rfl, fun w hw => by rw [Finset.mem_singleton.1 hw]; exact hb,
    D.y₀ + D.l.symm (WithLp.toLp 2 fun i => ((K.A v).lo i + (K.A v).hi i) / 2), fun y hy => ?_⟩
  have hp := K.size_pos S
  have hθS := (K.theta_pos h S).1
  -- the box lies in `D`
  have hbox : ∀ i, -D.w i ≤ (K.A v).lo i ∧ (K.A v).hi i ≤ D.w i := fun i => by
    have h1 : ((K.A v).lo, (K.A v).bot) ∈ (K.A v).box := Grid.Cell.mem_box.2
      ⟨fun i => ⟨le_rfl, (K.grid.lo_lt_hi hc₁ v i).le⟩, le_rfl, (K.grid.bot_lt_top v).le⟩
    have h2 : ((K.A v).hi, (K.A v).bot) ∈ (K.A v).box := Grid.Cell.mem_box.2
      ⟨fun i => ⟨(K.grid.lo_lt_hi hc₁ v i).le, le_rfl⟩, le_rfl, (K.grid.bot_lt_top v).le⟩
    have h3 := K.grid.cover.subset (mem_iUnion_of_mem v h1)
    have h4 := K.grid.cover.subset (mem_iUnion_of_mem v h2)
    exact ⟨h3.1.1 i, h4.1.2 i⟩
  -- the coordinates of `y`
  have hco : ∀ i, |D.l (y - D.y₀) i - ((K.A v).lo i + (K.A v).hi i) / 2| ≤ c₁ / 4 * (K.A v).s := by
    intro i
    set m := D.l.symm (WithLp.toLp 2 fun i => ((K.A v).lo i + (K.A v).hi i) / 2) with hm
    have h1 : D.l (y - (D.y₀ + m)) i = D.l (y - D.y₀) i - ((K.A v).lo i + (K.A v).hi i) / 2 := by
      have h2 : y - (D.y₀ + m) = (y - D.y₀) - m := by abel
      rw [h2, map_sub, PiLp.sub_apply, hm, ContinuousLinearEquiv.apply_symm_apply]
    rw [← h1]
    refine (PiLp.norm_apply_le (D.l (y - (D.y₀ + m))) i).trans ((hD.coordinates _).2.trans ?_)
    have h3 : ‖y - (D.y₀ + m)‖ ≤ c₁ / (4 * (𝒮.T τ).cl) * (K.A v).s := by
      rw [← dist_eq_norm]
      exact Metric.mem_closedBall.1 hy
    refine (mul_le_mul_of_nonneg_left h3 hcl.le).trans (le_of_eq ?_)
    field_simp
  have hco' : ∀ i, (K.A v).lo i < D.l (y - D.y₀) i ∧ D.l (y - D.y₀) i < (K.A v).hi i := fun i => by
    have h1 := abs_le.1 (hco i)
    have h2 := (K.grid.side v i).1
    have h3 := mul_pos hc₁ (K.grid.pos v)
    constructor <;> linarith [h1.1, h1.2]
  refine ⟨mem_iInter.2 fun i => ?_, Box.mem_dil.2 fun i => ?_⟩
  · have h1 : 0 < 1 / 2 * cellTheta θ₁ S * Grid.size S := by positivity
    rw [mem_preimage, hlow, hup]
    exact ⟨by linarith [(hco' i).1], by linarith [(hco' i).2]⟩
  · have h1 := hbox i
    have h2 := mul_nonneg hθ (hw i).le
    exact abs_lt.2 ⟨by linarith [(hco' i).1], by linarith [(hco' i).2]⟩

/-- **Restriction of a fibre basis to smaller bottom sets.** -/
theorem fibreBasis_bo {D' D₁ : Opens (Y (𝒮.T τ).n)} {s₁ s₂ R : ℝ} {d d' : Sub τ → ℕ}
    {G : ∀ S, Form I M ℂ (d S)} {G' : ∀ S, Form I M ℂ (d' S)}
    {o : ∀ x : M, Orientation ℝ (TangentSpace I x) (Fin (finrank ℝ E))}
    {o' : Orientation ℝ (Y (𝒮.T τ).n) (Fin (finrank ℝ (Y (𝒮.T τ).n)))} {g : Sub τ → ℂ} {B C : ℝ≥0}
    (h : IsFibreBasis I (c.bo D' s₂) (D' : Set (Y (𝒮.T τ).n)) c.y G G' o o' g B C)
    (hG : ∀ S, ∀ x ∈ c.bo D' s₂, R ≤ c.sP x → G S x = 0)
    (hG' : ∀ S, ∀ x ∈ c.bo D' s₂, R ≤ c.sP x → G' S x = 0) (hD₁ : D₁ ≤ D') (h1 : R < s₁)
    (h2 : s₁ ≤ s₂) : IsFibreBasis I (c.bo D₁ s₁) (D₁ : Set (Y (𝒮.T τ).n)) c.y G G' o o' g B C := by
  have h3 : ∀ x ∈ c.bo D' s₂, x ∉ ((c.sh D' R s₂ : Set M)ᶜ) → R ≤ c.sP x := fun x _ hx' =>
    (not_not.1 hx').2.2.1.le
  refine h.mono (Centre.bo_mono hD₁ h2) D₁.isOpen hD₁ (fun x hx => hx.2.1)
    (F := (c.sh D' R s₂ : Set M)ᶜ) (c.sh D' R s₂).isOpen.isClosed_compl
    (fun S x hx hx' => hG S x hx (h3 x hx hx')) (fun S x hx hx' => hG' S x hx (h3 x hx hx'))
    fun x hx hy hF => ⟨hx.1, hy, ?_⟩
  refine lt_of_le_of_lt (not_lt.1 fun h4 => hF ⟨hx.1, hx.2.1, h4, hx.2.2⟩) h1

end Setting

/-- For `e ≥ 1 ≥ ε` the weight `σ ^ e` makes up for the larger loss on a smaller cell. -/
theorem loss_mul_zpow_le {t s σ C ε : ℝ} (ht : 0 < t) (hσ : 0 < σ) (hσs : σ ≤ s) (hC : 0 ≤ C)
    (hε' : ε ≤ 1) {e : ℤ} (he : 1 ≤ e) :
    C * (t / σ) ^ ε * σ ^ e ≤ C * (t / s) ^ ε * s ^ e := by
  have hs : 0 < s := hσ.trans_le hσs
  have h1 : (t / σ) ^ ε = (t / s) ^ ε * (s / σ) ^ ε := by
    rw [← Real.mul_rpow (by positivity) (by positivity), div_mul_div_cancel₀ hs.ne']
  have h2 : (s / σ) ^ ε ≤ s / σ := by
    simpa using Real.rpow_le_rpow_of_exponent_le ((one_le_div hσ).2 hσs) hε'
  have h3 : ∀ {r : ℝ}, 0 < r → r ^ e = r * r ^ (e - 1) := fun hr => by
    rw [← zpow_one_add₀ hr.ne', add_sub_cancel]
  have h4 : s / σ * σ ^ e ≤ s ^ e := by
    rw [h3 hσ, h3 hs, ← mul_assoc, div_mul_cancel₀ _ hσ.ne']
    exact mul_le_mul_of_nonneg_left (zpow_le_zpow_left₀ (by omega) hσ.le hσs) hs.le
  have h5 := (mul_le_mul_of_nonneg_right h2 (zpow_nonneg hσ.le e)).trans h4
  rw [h1, mul_assoc C, mul_assoc C, mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h5 (by positivity)) hC

namespace Setting

variable {𝒮 : Setting I M} {τ : 𝒮.Ty} {c : Centre (𝒮.T τ).n M} {D : Box (𝒮.T τ).n}
  {s θ Rτ η a c₁ θ₁ C₁ A₀ ct : ℝ}

/-- **The forms `G_S` on the bottom set `O(D₊, 2 c₊ r)`**, `D₊ = (1 + θ) D`, and the numbers which
belong to them: they represent `𝒦`, the density of `|G_S|²` is at most `C₀ X ^ C₀`, and they are a
fibre basis; `X` is `1 + log (t / r)`. -/
structure FormData (τ : 𝒮.Ty) (c : Centre (𝒮.T τ).n M) (D : Box (𝒮.T τ).n) (s θ R C₀ Cy CL X : ℝ)
    (G : ∀ S : Sub τ, Form I M ℂ (2 * (𝒮.T τ).δ + S.card))
    (o : ∀ x : M, Orientation ℝ (TangentSpace I x) (Fin (finrank ℝ E)))
    (o' : Orientation ℝ (Y (𝒮.T τ).n) (Fin (finrank ℝ (Y (𝒮.T τ).n)))) (g : Sub τ → ℂ) : Prop where
  rep : 𝒮.RepresentsK τ c (c.bo (D.dil (1 + θ)) (2 * (𝒮.T τ).cp * c.r)) (fun _ => R) C₀ G
  dens : ∀ S (f : Y (𝒮.T τ).n → ℝ≥0∞), Measurable f →
    ∫⁻ m in c.bo (D.dil (1 + θ)) (2 * (𝒮.T τ).cp * c.r), f (c.y m) * ‖formNorm (G S m)‖ₑ ^ 2
      ∂riemannianVolume I M ≤ ENNReal.ofReal (C₀ * X ^ C₀) *
        ∫⁻ y in (D.dil (1 + θ) : Set (Y (𝒮.T τ).n)), f y
  basis : IsFibreBasis I (c.bo (D.dil (1 + θ)) (2 * (𝒮.T τ).cp * c.r))
    (D.dil (1 + θ) : Set (Y (𝒮.T τ).n)) c.y G (fun S => G Sᶜ) o o' g (C₀ * X ^ C₀).toNNReal
      Cy.toNNReal
  inv_le : ∀ S, ‖(g S)⁻¹‖ ≤ C₀
  one_le : 1 ≤ C₀
  Cy_nonneg : 0 ≤ Cy
  CL_nonneg : 0 ≤ CL
  one_le_X : 1 ≤ X
  norm_le : ∀ u, ‖u‖ ≤ CL * X * c.pt u
  s_pos : 0 < s
  θ_pos : 0 < θ
  θ_le : θ ≤ 1
  le_r : 2 * s ≤ 2 * (𝒮.T τ).cp * c.r
  R_lt : R < s
  cτ_pos : 0 < (𝒮.T τ).cτ

namespace FormData

variable {R C₀ Cy CL X : ℝ} {G : ∀ S : Sub τ, Form I M ℂ (2 * (𝒮.T τ).δ + S.card)}
  {o : ∀ x : M, Orientation ℝ (TangentSpace I x) (Fin (finrank ℝ E))}
  {o' : Orientation ℝ (Y (𝒮.T τ).n) (Fin (finrank ℝ (Y (𝒮.T τ).n)))} {g : Sub τ → ℂ}
  (Φ : 𝒮.FormData τ c D s θ R C₀ Cy CL X G o o' g) (hD : Admissible (𝒮.T τ) Rτ c D s θ)

include Φ

/-- `CL X` is not negative. -/
theorem CLX_nonneg : 0 ≤ CL * X := mul_nonneg Φ.CL_nonneg (by linarith [Φ.one_le_X])

/-- The bound of the density is not negative. -/
theorem B_nonneg : 0 ≤ C₀ * X ^ C₀ :=
  mul_nonneg (by linarith [Φ.one_le]) (Real.rpow_nonneg (by linarith [Φ.one_le_X]) _)

/-- The forms are zero where `s_P ≥ R`. -/
theorem support (S : Sub τ) : ∀ x ∈ c.bo (D.dil (1 + θ)) (2 * (𝒮.T τ).cp * c.r), R ≤ c.sP x →
    G S x = 0 := Φ.rep.support S

/-- `Y₊` lies in the large bottom set. -/
theorem Yp_le : c.bo (D.dil (1 + θ)) ((1 + θ) * s) ≤
    c.bo (D.dil (1 + θ)) (2 * (𝒮.T τ).cp * c.r) :=
  Centre.bo_mono le_rfl (by nlinarith [Φ.le_r, Φ.θ_le, Φ.s_pos])

/-- The fibre basis on a smaller bottom set. -/
theorem basis_bo {D₁ : Opens (Y (𝒮.T τ).n)} (hD₁ : D₁ ≤ D.dil (1 + θ)) {s₁ : ℝ} (h1 : R < s₁)
    (h2 : s₁ ≤ 2 * s) : IsFibreBasis I (c.bo D₁ s₁) (D₁ : Set (Y (𝒮.T τ).n)) c.y G
      (fun S => G Sᶜ) o o' g (C₀ * X ^ C₀).toNNReal Cy.toNNReal :=
  fibreBasis_bo Φ.basis Φ.support (fun S => Φ.support Sᶜ) hD₁ h1 (h2.trans Φ.le_r)

/-- `doubleLoss` is at least 1. -/
theorem one_le_doubleLoss (a : ℝ) :
    1 ≤ doubleLoss E (𝒮.T τ).n C₀ Cy ((𝒮.T τ).cτ / 2) CL a X := by
  have q0 : 0 ≤ IsFibreBasis.qConst E (Y (𝒮.T τ).n) (Finset (Fin (2 * (𝒮.T τ).n))) Cy C₀ :=
    qConst_nonneg (by linarith [Φ.one_le])
  have p0 : 0 ≤ pwConst E Cy := pwConst_nonneg Φ.Cy_nonneg
  have hω := (ballVol_pos (𝒮.T τ).n).le
  have hB := Φ.B_nonneg
  have hX := Φ.CLX_nonneg
  have hC₀ : 0 ≤ C₀ := by linarith [Φ.one_le]
  have h1 : 0 ≤ (CL * X) ^ (2 * (𝒮.T τ).n) * ballVol (𝒮.T τ).n := by positivity
  rw [doubleLoss, add_assoc, add_assoc, add_assoc, add_assoc]
  refine le_add_of_nonneg_right ?_
  positivity

include hD

/-- `D ⊆ (1 + θ) D`. -/
theorem dil_one_le : D.dil 1 ≤ D.dil (1 + θ) :=
  Box.dil_mono (fun i => (hD.w_pos Φ.cτ_pos Φ.s_pos i).le) (by linarith [Φ.θ_pos])

/-- The dilatations of `D` lie in balls of the radius `lam · CL X s`. -/
theorem dil_sub {lam : ℝ} (hl : 0 < lam) : (D.dil lam : Set (Y (𝒮.T τ).n)) ⊆
    Metric.closedBall D.y₀ (lam * (CL * X * s)) := dil_subset hD Φ.norm_le Φ.CLX_nonneg hl

/-- `D` contains a ball of the radius `cτ s / 2`. -/
theorem ball_sub : Metric.closedBall D.y₀ ((𝒮.T τ).cτ / 2 * s) ⊆ (D.dil 1 : Set _) := fun z hz => by
  have h2 : ‖z - D.y₀‖ < (𝒮.T τ).cτ * s := by
    rw [← dist_eq_norm]
    exact lt_of_le_of_lt (Metric.mem_closedBall.1 hz) (by nlinarith [mul_pos Φ.cτ_pos Φ.s_pos])
  simpa using hD.inner _ h2

/-- A mean on a convex open subset `Ω` of `D₊` which contains a ball. -/
theorem exists_mean {Ω : Opens (Y (𝒮.T τ).n)}
    (hc : Convex ℝ (Ω : Set (Y (𝒮.T τ).n))) {x : Y (𝒮.T τ).n} {ρ A : ℝ} (hρ : 0 < ρ)
    (hb : Metric.closedBall x ρ ⊆ (Ω : Set _)) (hA : (Ω : Set _) ⊆ Metric.closedBall D.y₀ A) :
    ∃ (μ : Measure (Y (𝒮.T τ).n)) (K : Set (Y (𝒮.T τ).n)) (S₀ : ℝ≥0), IsConvexMean μ Ω K S₀
      (2 * A).toNNReal ∧ (S₀ : ℝ) = (ρ ^ (2 * (𝒮.T τ).n) * ballVol (𝒮.T τ).n)⁻¹ :=
  Induction.exists_mean Ω.isOpen hc hρ hb fun x hx z hz => by
    refine (dist_eq_norm x z).symm.trans_le ((dist_triangle_right x z D.y₀).trans ?_)
    linarith [Metric.mem_closedBall.1 (hA hx), Metric.mem_closedBall.1 (hA hz)]

/-- The norms of the forms over `Y₊` are finite. -/
theorem normOn_ne_top (S : Sub τ) :
    normOn (c.bo (D.dil (1 + θ)) ((1 + θ) * s) : Set M) (G S) ≠ ⊤ := by
  have h1 : 0 < 1 + θ := by linarith [Φ.θ_pos]
  have h2 := Φ.CLX_nonneg
  have h3 := Φ.s_pos
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (normOn_le_of_density Φ.Yp_le
    (D.dil (1 + θ)).isOpen.measurableSet (fun x hx => hx.2.1) (Φ.rep.closed S).1 Φ.B_nonneg
      (Φ.dens S) (volume_le_of_subset (by positivity) (Φ.dil_sub hD h1)))

/-- **The splitting off of the forms `G_S` on `Y₋`.** -/
theorem exists_splitting {b : ℝ} (hb : doubleLoss E (𝒮.T τ).n C₀ Cy ((𝒮.T τ).cτ / 2) CL a X ≤ b)
    (bas_m : IsFibreBasis I (c.bo (D.dil 1) s) (D.dil 1 : Set (Y (𝒮.T τ).n)) c.y G
      (fun S => G Sᶜ) o o' g (C₀ * X ^ C₀).toNNReal Cy.toNNReal) :
    ∃ (μ : Measure (Y (𝒮.T τ).n)) (K : Set (Y (𝒮.T τ).n)) (S₁ R₁ : ℝ≥0)
      (hm : IsConvexMean μ (D.dil 1 : Set (Y (𝒮.T τ).n)) K S₁ R₁)
      (F : (Sub τ → ℂ) →ₗ[ℂ] aForms I ℂ ℂ (c.bo (D.dil 1) s)), IsFormMap (c.bo (D.dil 1) s) G F ∧
        𝒮.Splitting τ (c.bo (D.dil 1) s) s b F bas_m.proj (bas_m.prim hm) (bas_m.coef hm) := by
  have hs := Φ.s_pos
  have hcτ := Φ.cτ_pos
  have hn : finrank ℝ (Y (𝒮.T τ).n) = 2 * (𝒮.T τ).n := finrank_euclideanSpace_fin
  have hω := ballVol_pos (𝒮.T τ).n
  have hCLX := Φ.CLX_nonneg
  have hC₀0 : 0 ≤ C₀ := by linarith [Φ.one_le]
  have hB0 := Φ.B_nonneg
  set B : ℝ := C₀ * X ^ C₀ with hBdef
  have sub_m := Φ.dil_sub hD one_pos
  rw [one_mul] at sub_m
  obtain ⟨μ₁, K₁, S₁, hm₁, hS₁⟩ := Φ.exists_mean hD (D.convex_dil 1)
    (by positivity) (Φ.ball_sub hD) sub_m
  have hYm : c.bo (D.dil 1) s ≤ c.bo (D.dil (1 + θ)) (2 * (𝒮.T τ).cp * c.r) :=
    Centre.bo_mono (Φ.dil_one_le hD) (by linarith [Φ.le_r])
  have hvol_m := volume_le_of_subset (by positivity) sub_m
  have nrm_m : ∀ S', normOn (c.bo (D.dil 1) s : Set M) (G S') ≤
      ENNReal.ofReal √(B * ((CL * X * s) ^ (2 * (𝒮.T τ).n) * ballVol (𝒮.T τ).n)) := fun S' =>
    normOn_le_of_density hYm (D.dil 1).isOpen.measurableSet (fun x hx => hx.2.1)
      (Φ.rep.closed S').1 hB0 (Φ.dens S') hvol_m
  obtain ⟨Fm, hFm⟩ := exists_isFormMap hYm Φ.rep.closed fun S' =>
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (nrm_m S')
  -- the constants
  have hBn : (B.toNNReal : ℝ) = B := Real.coe_toNNReal _ hB0
  have hCyn : (Cy.toNNReal : ℝ) = Cy := Real.coe_toNNReal _ Φ.Cy_nonneg
  have q0 : 0 ≤ IsFibreBasis.qConst E (Y (𝒮.T τ).n) (Sub τ) Cy C₀ := qConst_nonneg hC₀0
  have p0 : 0 ≤ pwConst E Cy := pwConst_nonneg Φ.Cy_nonneg
  set t₁ := IsFibreBasis.qConst E (Y (𝒮.T τ).n) (Sub τ) Cy C₀ * B with ht₁
  set t₂ := t₁ * (2 * (CL * X) * √(2 ^ (2 * (𝒮.T τ).n) * (1 + (((𝒮.T τ).cτ / 2) ^ (2 * (𝒮.T τ).n) *
    ballVol (𝒮.T τ).n)⁻¹ * ((CL * X) ^ (2 * (𝒮.T τ).n) * ballVol (𝒮.T τ).n)))) with ht₂
  set t₃ := √((((𝒮.T τ).cτ / 2) ^ (2 * (𝒮.T τ).n) * ballVol (𝒮.T τ).n)⁻¹) *
    (C₀ * (pwConst E Cy * √B)) with ht₃
  set t₄ := 2 ^ (2 * (𝒮.T τ).n) *
    √(B * ((CL * X) ^ (2 * (𝒮.T τ).n) * ballVol (𝒮.T τ).n)) with ht₄
  set t₅ := √((a ^ (2 * (𝒮.T τ).n) * ballVol (𝒮.T τ).n)⁻¹) * (C₀ * (pwConst E Cy * √B)) with ht₅
  set bX := doubleLoss E (𝒮.T τ).n C₀ Cy ((𝒮.T τ).cτ / 2) CL a X with hbX
  have hbX' : bX = 1 + t₁ + t₂ + t₃ + t₄ + t₅ := rfl
  have ht₁0 : 0 ≤ t₁ := by positivity
  have ht₂0 : 0 ≤ t₂ := by positivity
  have ht₃0 : 0 ≤ t₃ := by positivity
  have ht₄0 : 0 ≤ t₄ := by positivity
  have ht₅0 : 0 ≤ t₅ := by positivity
  have hbX1 : 1 ≤ bX := by linarith
  -- the splitting on `Y₋`
  have scale₁ : ((𝒮.T τ).cτ / 2 * s) ^ (2 * (𝒮.T τ).n) =
      ((𝒮.T τ).cτ / 2) ^ (2 * (𝒮.T τ).n) * s ^ (2 * (𝒮.T τ).n) := mul_pow _ _ _
  have scale₂ : (CL * X * s) ^ (2 * (𝒮.T τ).n) =
      (CL * X) ^ (2 * (𝒮.T τ).n) * s ^ (2 * (𝒮.T τ).n) := mul_pow _ _ _
  have hsn : 0 < s ^ (2 * (𝒮.T τ).n) := pow_pos hs _
  have hvol : S₁ * (volume (D.dil 1 : Set (Y (𝒮.T τ).n))).toReal ≤ (((𝒮.T τ).cτ / 2) ^
      (2 * (𝒮.T τ).n) * ballVol (𝒮.T τ).n)⁻¹ *
        ((CL * X) ^ (2 * (𝒮.T τ).n) * ballVol (𝒮.T τ).n) := by
    have h2 : (volume (D.dil 1 : Set (Y (𝒮.T τ).n))).toReal ≤
        (CL * X * s) ^ (2 * (𝒮.T τ).n) * ballVol (𝒮.T τ).n :=
      ENNReal.toReal_le_of_le_ofReal (by positivity) hvol_m
    refine (mul_le_mul_of_nonneg_left h2 (NNReal.coe_nonneg S₁)).trans (le_of_eq ?_)
    rw [hS₁, scale₁, scale₂]
    field_simp
  refine ⟨μ₁, K₁, S₁, _, hm₁, Fm, hFm, splitting bas_m hm₁ hFm hs Φ.inv_le (by linarith)
    (by rw [hBn, hCyn]; linarith) (by
      rw [hBn, hCyn, hn, Real.coe_toNNReal _ (by positivity)]
      have h2 : √(2 ^ (2 * (𝒮.T τ).n) * (1 + S₁ *
          (volume (D.dil 1 : Set (Y (𝒮.T τ).n))).toReal)) ≤ √(2 ^ (2 * (𝒮.T τ).n) *
            (1 + (((𝒮.T τ).cτ / 2) ^ (2 * (𝒮.T τ).n) * ballVol (𝒮.T τ).n)⁻¹ *
              ((CL * X) ^ (2 * (𝒮.T τ).n) * ballVol (𝒮.T τ).n))) :=
        Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
      have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ t₁ * (2 * (CL * X * s)) by positivity)
      have h4 : t₂ * s ≤ b * s := mul_le_mul_of_nonneg_right (by linarith) hs.le
      refine le_trans (le_of_eq ?_) (h3.trans (le_trans (le_of_eq ?_) h4))
      · ring
      · rw [ht₂]; ring) (by
      rw [hBn, hCyn, ← mul_assoc, hS₁, mul_sqrt_inv hs]
      linarith) (by
      have h2 : ∀ S' ∈ (Finset.univ : Finset (Sub τ)),
          (normOn (c.bo (D.dil 1) s : Set M) (G S')).toReal ≤
          √(B * ((CL * X) ^ (2 * (𝒮.T τ).n) * ballVol (𝒮.T τ).n)) * s ^ (𝒮.T τ).n := fun S' _ => by
        rw [← sqrt_scale hs]
        exact ENNReal.toReal_le_of_le_ofReal (Real.sqrt_nonneg _) (nrm_m S')
      refine (Finset.sum_le_card_nsmul _ _ _ h2).trans ?_
      rw [nsmul_eq_mul, Finset.card_univ, Fintype.card_finset, Fintype.card_fin, ← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hs.le _)
      push_cast
      linarith)⟩

end FormData

end Setting

end LeanBridge.Induction
