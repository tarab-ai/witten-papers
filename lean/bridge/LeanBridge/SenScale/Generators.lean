/-
Context (true and complete): pure mathematics (L² forms on Riemannian manifolds, Hodge theory, in
Lean 4). Nothing here concerns cryptography or security.

Claim 1.6, part 8: the generators at infinity in the degrees `a` and `b` (Section 5.8 of the paper
on Sen's conjecture), from Proposition 5.10.

* `exists_ends_of_functional`: degree `a`, with the functional `λ_*`; Lemma 5.11 and (e:Kinf).
* `exists_ends_of_generator`: degree `b`, with the functional `μ_*` and the form `w_b`; Lemma 5.14.
-/
import LeanBridge.SenScale.Flux
import LeanBridge.SenScale.Tame

open Set Filter MeasureTheory Module Bundle
open LeanCore.Telescope (Ai t_pos t_ge)
open scoped Manifold Topology ENNReal NNReal

local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)
/-- the radii `t_i = 2^i t₀` -/
local notation "𝓉" => LeanCore.Telescope.t

namespace LeanBridge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [MeasurableSpace M] [BorelSpace M]
  [IsManifold I ∞ M] [BoundarylessManifold I M] [SecondCountableTopology M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)] {q n : ℕ}

namespace Sen5

variable {r : M → ℝ} {Γ : Type*} [Group Γ] [MulAction Γ M] {τ : Γ →* (ℂ →L[ℂ] ℂ)}

/-! ### The functional `λ_*` -/

/-- **The functional `m(θ) = ∫ ⟨φ_{1/2, 2t}, θ⟩`** on the closed forms on `{t < r < 3t}`,
(e:lam). -/
theorem func_of_functional {p : ℝ} {φ : ℝ → ℝ → LpForm I ℂ n 2 (riemannianVolume I M)}
    (hφ : ∀ ε, 0 < ε → ε < 1 → ∃ C s₁, 0 < s₁ ∧ ∀ s ≥ s₁,
      φ ε s ∈ LpForm.compactCoclosed I ℂ (riemannianVolume I M)
        (Ann r ((1 - ε) * s) ((1 + ε) * s)) ℂ n ∧ ‖φ ε s‖ ≤ C * s ^ (-p))
    (hφ' : ∀ ε ε', 0 < ε → ε < 1 → 0 < ε' → ε' < 1 → ∃ s₁, ∀ s ≥ s₁, ∀ s' ≥ s₁,
      ∀ u v, u ≤ (1 - ε) * s → u ≤ (1 - ε') * s' → (1 + ε) * s ≤ v → (1 + ε') * s' ≤ v →
      ∀ θ : Form I M ℂ n, Cl I τ (Ann r u v) θ →
        pair (φ ε s : Form I M ℂ n) θ = pair (φ ε' s' : Form I M ℂ n) θ) :
    ∃ R C, Func τ r p R C fun t => φ (1 / 2) (2 * t) := by
  obtain ⟨C, s₁, hs₁, h1⟩ := hφ (1 / 2) (by norm_num) (by norm_num)
  obtain ⟨s₂, h2⟩ := hφ' (1 / 2) (1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨max s₁ s₂, |C| * 2 ^ (-p), lt_max_of_lt_left hs₁, by positivity, fun t ht => ?_,
    fun t ht => ?_, fun t ht t' ht' u v hu hu' hv hv' θ hθ => ?_⟩
  · have ht1 : s₁ ≤ t := (le_max_left _ _).trans ht
    have h3 := (h1 (2 * t) (by linarith)).1
    rwa [show (1 - 1 / 2 : ℝ) * (2 * t) = t by ring,
      show (1 + 1 / 2 : ℝ) * (2 * t) = 3 * t by ring] at h3
  · have ht1 : s₁ ≤ t := (le_max_left _ _).trans ht
    refine ((h1 (2 * t) (by linarith)).2).trans ?_
    rw [Real.mul_rpow two_pos.le (by linarith), ← mul_assoc]
    have := Real.rpow_nonneg (by linarith : 0 ≤ t) (-p)
    gcongr
    exact le_abs_self C
  · have ht1 := (le_max_right _ _).trans ht
    have ht1' := (le_max_right _ _).trans ht'
    have ht2 := (le_max_left _ _).trans ht
    have ht2' := (le_max_left _ _).trans ht'
    exact h2 _ (by linarith) _ (by linarith) u v (by linarith) (by linarith) (by linarith)
      (by linarith) θ hθ

section coarse

variable [IsRiemannianManifold I M] [ContMDiffConstSMul I ∞ Γ M] [Finite Γ]
  (hΓ : IsIsometricAction I (riemannianVolume I M) τ)
  (hrΓ : ∀ (γ : Γ) x, r (γ • x) = r x) {Cr : ℝ} (hCr : 0 ≤ Cr)
  (hr : ∀ x y, |r x - r y| ≤ Cr * (1 + dist x y))

include hΓ hrΓ hCr hr in
/-- **The generator at infinity in degree `a`**: the form `K_∞` of (e:Kinf), and the decomposition
`θ = de + λ_*(θ) K_∞` on annuli, (e:anng). The argument by contradiction is Lemma 5.11. -/
theorem exists_ends_of_functional {p : ℝ} (hp : p ≠ 1)
    {φ : ℝ → ℝ → LpForm I ℂ n 2 (riemannianVolume I M)}
    (hφ : ∀ ε, 0 < ε → ε < 1 → ∃ C s₁, 0 < s₁ ∧ ∀ s ≥ s₁,
      φ ε s ∈ LpForm.compactCoclosed I ℂ (riemannianVolume I M)
        (Ann r ((1 - ε) * s) ((1 + ε) * s)) ℂ n ∧ ‖φ ε s‖ ≤ C * s ^ (-p))
    (hφ' : ∀ ε ε', 0 < ε → ε < 1 → 0 < ε' → ε' < 1 → ∃ s₁, ∀ s ≥ s₁, ∀ s' ≥ s₁,
      ∀ u v, u ≤ (1 - ε) * s → u ≤ (1 - ε') * s' → (1 + ε) * s ≤ v → (1 + ε') * s' ≤ v →
      ∀ θ : Form I M ℂ n, Cl I τ (Ann r u v) θ →
        pair (φ ε s : Form I M ℂ n) θ = pair (φ ε' s' : Form I M ℂ n) θ)
    (h510 : ∀ α β, 0 < α → α < β → ∀ s : ℕ → ℝ, Tendsto s atTop atTop →
      (∀ θ : ℕ → Form I M ℂ n, ClSeq I τ r α β s θ →
        ∀ t ε, 0 < ε → ε < 1 → α < (1 - ε) * t → (1 + ε) * t < β →
          (∀ᶠ j in atTop, pair (φ ε (t * s j) : Form I M ℂ n) (θ j) = 0) → ExactSeq I r α β s θ) ∧
      ∃ w : ℕ → Form I M ℂ n, ClSeq I τ r α β s w ∧
        ∀ t ε, 0 < ε → ε < 1 → α < (1 - ε) * t → (1 + ε) * t < β → ∀ᶠ j in atTop,
          pair (φ ε (t * s j) : Form I M ℂ n) (w j) = (s j ^ (-p) : ℝ)) :
    ∃ (R C : ℝ) (w : Form I M ℂ n), Ends τ r p R C w (fun t => φ (1 / 2) (2 * t)) ∧
      ∀ t ≥ R, pair (φ (1 / 2) (2 * t) : Form I M ℂ n) w = 1 := by
  have q1 : √2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have q2 : 1 < √2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  obtain ⟨R, C, hm⟩ := func_of_functional (τ := τ) hφ hφ'
  set m : ℝ → LpForm I ℂ n 2 (riemannianVolume I M) := fun t => φ (1 / 2) (2 * t)
  -- the class of a bounded sequence with `m = 0` is zero
  have hexact : ∀ α β, 1 / 4 ≤ α → α ≤ 1 → 4 ≤ β → β ≤ 8 → ∀ s : ℕ → ℝ, (∀ j, 0 < s j) →
      Tendsto s atTop atTop → ∀ θ : ℕ → Form I M ℂ n, ClSeq I τ r α β s θ →
        (∀ j, Cl I τ (Ann r (α * s j) (β * s j)) (θ j)) →
          (∀ j, pair (m (s j) : Form I M ℂ n) (θ j) = 0) → ExactSeq I r α β s θ := by
    intro α β hα hα' hβ hβ' s hs0 hs θ hθ hθ' h0
    obtain ⟨s₁, h1⟩ := hφ' (1 / 4) (1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    refine (h510 α β (by linarith) (by linarith) s hs).1 θ hθ 2 (1 / 4) (by norm_num) (by norm_num)
      (by linarith) (by linarith) ?_
    filter_upwards [hs.eventually_ge_atTop s₁] with j hj
    have hj0 := hs0 j
    refine (h1 (2 * s j) (by linarith) (2 * s j) (by linarith) (1 * s j) (4 * s j) (by linarith)
      (by linarith) (by linarith) (by linarith) (θ j) ((hθ' j).mono (isOpen_Ann r _ _)
        (Ann_mono r ?_ ?_))).trans (h0 j)
    · exact mul_le_mul_of_nonneg_right hα' hj0.le
    · exact mul_le_mul_of_nonneg_right hβ hj0.le
  -- primitives on the overlaps
  obtain ⟨C₁, s₁, hC₁, hs₁, k1⟩ := exists_bound (I := I) (τ := τ) (r := r) (q := n) (α := 1)
    (α' := √2) (β' := 2 * √2) (β := 4) q2 (by linarith) (by linarith)
    (P := fun s θ => pair (m s : Form I M ℂ n) θ = 0)
    (fun s θ c h => by rw [pair_smul, h, mul_zero]) fun s hs0 hs θ hθ hθ' h0 =>
      hexact 1 4 (by norm_num) le_rfl le_rfl (by norm_num) s hs0 hs θ hθ hθ' h0
  -- Lemma 5.11 (ii): forms with `m(w) = 1`
  obtain ⟨C₂, s₂, hC₂, k2⟩ : ∃ C₂ s₂ : ℝ, 0 ≤ C₂ ∧ ∀ t ≥ s₂, ∃ w : Form I M ℂ n,
      Cl I τ (Ann r (1 / 4 * t) (8 * t)) w ∧ pair (m t : Form I M ℂ n) w = 1 ∧
        normOn (Ann r (1 / 4 * t) (8 * t)) w ≤ ENNReal.ofReal (C₂ * t ^ p) := by
    by_contra hcon
    push Not at hcon
    choose! s hs hno using fun j : ℕ => hcon (j + 1) (j + 1) (by positivity)
    have hs0 (j : ℕ) : 0 < s j := lt_of_lt_of_le (by positivity) (hs j)
    have hst : Tendsto s atTop atTop := tendsto_atTop_mono hs
      (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
    obtain ⟨w, hw, hw'⟩ := (h510 (1 / 8) 16 (by norm_num) (by norm_num) s hst).2
    obtain ⟨B, hB⟩ := hw (1 / 4) 8 (by norm_num) (by norm_num) (by norm_num)
    obtain ⟨j, ⟨h1, h2⟩, h3, h4⟩ := (hB.and ((hw' 2 (1 / 2) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)).and (tendsto_natCast_atTop_atTop.eventually_ge_atTop B))).exists
    have hj := hs0 j
    refine (hno j (((s j ^ p : ℝ) : ℂ) • w j) (h1.smul _) ?_).not_ge ?_
    · rw [pair_smul]
      change _ * pair (φ (1 / 2) (2 * s j) : Form I M ℂ n) (w j) = 1
      rw [h3, ← Complex.ofReal_mul, ← Real.rpow_add hj, add_neg_cancel, Real.rpow_zero,
        Complex.ofReal_one]
    · have h5 := Real.rpow_nonneg hj.le p
      rw [normOn_smul, ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg h5]
      refine (mul_le_mul_right h2 _).trans ?_
      rw [← ENNReal.ofReal_mul h5, mul_comm]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (by linarith) h5)
  -- a functional with support near `{r = 1.4 t}`
  obtain ⟨_, s₃, hs₃, k3⟩ := hφ (1 / 14) (by norm_num) (by norm_num)
  obtain ⟨s₄, k4⟩ := hφ' (1 / 14) (1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  set R' := max (max R (max s₁ s₂)) (max s₃ s₄)
  have r1 : R ≤ R' := (le_max_left _ _).trans (le_max_left _ _)
  have r2 : s₁ ≤ R' := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _))
  have r3 : s₂ ≤ R' := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _))
  have r4 : s₃ ≤ R' := (le_max_left _ _).trans (le_max_right _ _)
  have r5 : s₄ ≤ R' := (le_max_right _ _).trans (le_max_right _ _)
  have hR' : 0 < R' := hm.pos.trans_le r1
  have g1 : ∀ t ≥ R', ∃ ψ ∈ LpForm.compactCoclosed I ℂ (riemannianVolume I M)
      (Ann r (1.3 * t) (1.5 * t)) ℂ n, ∀ θ : Form I M ℂ n, Cl I τ (Ann r t (3 * t)) θ →
        pair (ψ : Form I M ℂ n) θ = pair (m t : Form I M ℂ n) θ := fun t ht => by
    have ht' : R' ≤ t := ht
    have h1 := (k3 (1.4 * t) (by linarith)).1
    rw [show (1 - 1 / 14 : ℝ) * (1.4 * t) = 1.3 * t by ring,
      show (1 + 1 / 14 : ℝ) * (1.4 * t) = 1.5 * t by ring] at h1
    exact ⟨_, h1, fun θ hθ => k4 _ (by linarith) _ (by linarith) t (3 * t) (by linarith)
      (by linarith) (by linarith) (by linarith) θ hθ⟩
  obtain ⟨w, R₂, C₃, e1, e2, e3, e4⟩ := (hm.mono r1 le_rfl).exists_infinity hΓ hrΓ hCr hr
    (C' := max C₁ C₂) (le_max_of_le_left hC₁) g1
    (fun t ht θ hθ h0 => (k1 t (r2.trans ht) θ hθ h0).mono (isOpen_Ann r _ _) subset_rfl
      (mul_le_mul_left (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (hR'.le.trans ht))) _))
    fun t ht => by
      obtain ⟨w, h1, h2, h3⟩ := k2 t (r3.trans ht)
      exact ⟨w, h1, h2, h3.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
        (le_max_right _ _) (Real.rpow_nonneg (hR'.le.trans ht) p)))⟩
  obtain ⟨R₄, C₄, h4, h⟩ := ((hm.mono r1 le_rfl).mono e1 le_rfl).exists_ends hp e2 e3 e4 hexact
  exact ⟨R₄, C₄, w, h, fun t ht => e4 t (h4.trans ht)⟩

omit [ContMDiffConstSMul I ∞ Γ M] [Finite Γ] in
include hCr hr in
/-- **The generator at infinity in degree `b`**: a multiple of `w_b`, if `μ_*(w_b) ≠ 0` and the
cohomology of the bounded sequences has one generator (Lemma 5.14). -/
theorem exists_ends_of_generator {p : ℝ} (hp : p ≠ 1) {R C R₁ C₁ : ℝ}
    {m : ℝ → LpForm I ℂ n 2 (riemannianVolume I M)} (hm : Func τ r p R C m) {w : Form I M ℂ n}
    (hR₁ : 0 < R₁) (hw : ∀ t ≥ 4 * R₁, Cl I τ (Ann r (1 / 4 * t) (8 * t)) w ∧
      normOn (Ann r (1 / 4 * t) (8 * t)) w ≤ ENNReal.ofReal (C₁ * t ^ p))
    (h0 : ∃ᶠ t in atTop, pair (m t : Form I M ℂ n) w ≠ 0)
    (h510 : ∀ α β, 0 < α → α < β → ∀ s : ℕ → ℝ, Tendsto s atTop atTop →
      ∃ v : ℕ → Form I M ℂ n, ClSeq I τ r α β s v ∧ ∀ θ : ℕ → Form I M ℂ n,
        ClSeq I τ r α β s θ → ∃ c : ℕ → ℂ, ExactSeq I r α β s fun j => θ j - c j • v j) :
    ∃ (R' C' : ℝ) (μ : ℂ), R ≤ R' ∧ Ends τ r p R' C' (μ • w) m := by
  -- `w` is closed near infinity
  set R₂ := max (max R (4 * R₁)) (200 * Cr)
  have r1 : R ≤ R₂ := (le_max_left _ _).trans (le_max_left _ _)
  have r2 : 4 * R₁ ≤ R₂ := (le_max_right _ _).trans (le_max_left _ _)
  have r3 : 200 * Cr ≤ R₂ := le_max_right _ _
  have hR₂ : 0 < R₂ := by linarith
  have hcl (u v : ℝ) (hu : R₂ ≤ u) : Cl I τ (Ann r u v) w := by
    refine cl_of_Ai hCr hr hR₂ r3 (fun i => ?_) hu v
    have hi := t_ge hR₂ i
    exact (hw _ (by linarith)).1.mono (isOpen_Ai r R₂ i) (Ann_mono r (by linarith) (by linarith))
  -- the value of the functional is constant
  obtain ⟨t₁, h1, ht₁⟩ := (h0.and_eventually (eventually_ge_atTop R₂)).exists
  set μ := pair (m t₁ : Form I M ℂ n) w
  have hμ (t : ℝ) (ht : R₂ ≤ t) : pair (m t : Form I M ℂ n) w = μ :=
    hm.indep t (r1.trans ht) t₁ (r1.trans ht₁) R₂ (max (3 * t) (3 * t₁)) ht ht₁ (le_max_left _ _)
      (le_max_right _ _) w (hcl _ _ le_rfl)
  have k1 (t : ℝ) (ht : t ≥ 4 * R₂) : normOn (Ann r (1 / 4 * t) (8 * t)) (μ⁻¹ • w) ≤
      ENNReal.ofReal (‖μ⁻¹‖ * C₁ * t ^ p) := by
    rw [normOn_smul, mul_assoc, ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm]
    exact mul_le_mul_right (hw t (by linarith)).2 _
  have k2 (t : ℝ) (ht : t ≥ R₂) : pair (m t : Form I M ℂ n) (μ⁻¹ • w) = 1 := by
    rw [pair_smul, hμ t ht, inv_mul_cancel₀ h1]
  have hm' := hm.mono r1 le_rfl
  obtain ⟨R', C', h2, h3⟩ := hm'.exists_ends hp (fun u v hu => (hcl u v hu).smul μ⁻¹) k1 k2
    fun α β a1 a2 a3 a4 s a5 a6 θ a7 a8 a9 =>
      hm'.exactSeq_of_generator (fun u v hu => (hcl u v hu).smul μ⁻¹) k1 k2 a1 a2 a3 a4 a5 a6
        (h510 α β (by linarith) (by linarith) s a6) a7 a8 a9
  exact ⟨R', C', μ⁻¹, r1.trans h2, h3⟩

end coarse

end Sen5

end LeanBridge
