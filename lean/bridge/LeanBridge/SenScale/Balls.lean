/-
Context (true and complete): pure mathematics (L² forms on Riemannian manifolds, Hodge theory, in
Lean 4). Nothing here concerns cryptography or security.

Claim 1.6, part 7: the proof of Theorem 5.2 (b) of the paper on Sen's conjecture, in one degree.

* `Ends.exists_coefficient_ball`: the number `c` of Step 1, and primitives of `θ - cK` on the
  annuli.
* `ball_succ`, `ball_zero`: a closed form `θ` on `M(2s)` is `d e + (c + c') K` on `M(s)`, with
  `‖e‖ ≤ C s ‖θ‖`; here `c` comes from the end of `M` (Step 1) and `c'` from the core (Step 2).
-/
import LeanBridge.SenScale.Flux
import LeanBridge.SenScale.Tame

open Set Filter MeasureTheory Module Bundle
open ContinuousAlternatingMap (oneWedge)
open LeanCore.Telescope (Ai t_pos t_succ t_ge t_mono t_zero)
open LeanCore.Sen (Ball isOpen_Ball Ball_mono)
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
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)] {q n k : ℕ}

namespace Sen5

variable {r : M → ℝ} {Γ : Type*} [Group Γ] [MulAction Γ M] {τ : Γ →* (ℂ →L[ℂ] ℂ)}

/-- The triangle inequality for the norm over a set, from an inequality at every point. -/
theorem normOn_le_add {U : Set M} {u : Form I M ℂ n} {v : Form I M ℂ q} {w : Form I M ℂ k}
    (hu : AEStronglyMeasurableForm I u ((riemannianVolume I M).restrict U))
    (h : ∀ x, formNorm (u x) ≤ formNorm (v x) + formNorm (w x)) :
    normOn U u ≤ normOn U v + normOn U w := by
  refine le_trans ?_ (eLpNorm_add_le one_le_two)
  refine eLpNorm_mono_real (hu.formNorm ℂ) fun x => ?_
  rw [Real.norm_of_nonneg (formNorm_nonneg _)]
  exact h x

theorem Ann_subset_Ball {u v v' : ℝ} (h : v ≤ v') : Ann r u v ⊆ Ball r v' := by
  rw [Ann, Ball]
  exact interior_mono fun x hx => hx.2.trans_le h

/-- **The coefficient `c = m'(θ)`** of a closed form on the ball `M(8 t_N)`, with its bounds, and
the primitives of `θ - cK` on the annuli. The assumption `hK` says that `K = w'` near infinity, or
that the coefficient is zero for the forms that are closed on a ball. -/
theorem Ends.exists_coefficient_ball {p R C : ℝ} {w : Form I M ℂ q}
    {m : ℝ → LpForm I ℂ q 2 (riemannianVolume I M)} (h : Ends τ r p R C w m) {K : Form I M ℂ q}
    {R₃ : ℝ} (hK : ∀ t ≥ R₃, ∀ θ : Form I M ℂ q, Cl I τ (Ball r (3 * t)) θ →
      ∀ᵐ x ∂riemannianVolume I M, R₃ ≤ r x →
        pair (m t : Form I M ℂ q) θ • w x = pair (m t : Form I M ℂ q) θ • K x)
    {t₀ : ℝ} (hR : 4 * R ≤ t₀) (hR₃ : 2 * R₃ ≤ t₀) {N : ℕ} {θ : Form I M ℂ q}
    (hθ : Cl I τ (Ball r (8 * 𝓉 t₀ N)) θ) :
    ∃ c : ℂ, (∀ i ≤ N, ‖c‖ₑ ≤
        ENNReal.ofReal (C * 𝓉 t₀ i ^ (-p)) * normOn (Ball r (8 * 𝓉 t₀ N)) θ) ∧
      ∀ i ≤ N, HasPrimitive (Ai r t₀ i)
        (ENNReal.ofReal (C * 𝓉 t₀ i) * normOn (Ball r (8 * 𝓉 t₀ N)) θ) (θ - c • K) := by
  have hR0 := h.pos
  have h0 : 0 < t₀ := by linarith
  have hti (i : ℕ) : 4 * R ≤ 𝓉 t₀ i := hR.trans (t_ge h0 i)
  have hsub (i : ℕ) (hi : i ≤ N) : Ann r (1 / 4 * 𝓉 t₀ i) (8 * 𝓉 t₀ i) ⊆ Ball r (8 * 𝓉 t₀ N) :=
    Ann_subset_Ball (by linarith [t_mono h0 hi])
  have hcl (i : ℕ) (hi : i ≤ N) := hθ.mono (isOpen_Ann r _ _) (hsub i hi)
  have hc (i : ℕ) (hi : i ≤ N) :
      pair (m (𝓉 t₀ i) : Form I M ℂ q) θ = pair (m t₀ : Form I M ℂ q) θ := by
    have h1 := t_mono h0 hi
    have h2 := t_ge h0 i
    exact h.indep _ (by linarith [hti i]) _ (by linarith) t₀ (8 * 𝓉 t₀ N) h2 le_rfl
      (by linarith) (by linarith) θ (hθ.mono (isOpen_Ann r _ _) (Ann_subset_Ball le_rfl))
  have h4 := hK t₀ (by linarith) θ (hθ.mono (isOpen_Ball r _) (Ball_mono (by
    linarith [t_ge h0 N])))
  refine ⟨pair (m t₀ : Form I M ℂ q) θ, fun i hi => ?_, fun i hi => ?_⟩
  · have hi0 := t_pos h0 i
    rw [← hc i hi]
    exact (h.enorm_pair_le (by linarith [hti i]) (by linarith) (by linarith) (hcl i hi)).trans
      (mul_le_mul_right (normOn_mono (hsub i hi) θ) _)
  · have h5 := h.split _ (hti i) θ (hcl i hi)
    rw [hc i hi] at h5
    refine (h5.mono (isOpen_Ai r t₀ i) subset_rfl (mul_le_mul_right (normOn_mono (hsub i hi) θ) _)
      ).congr (h4.mono fun x hx hxi => ?_)
    rw [Pi.sub_apply, Pi.sub_apply, Pi.smul_apply, Pi.smul_apply,
      hx (by linarith [(mem_Ann (r := r) hxi).1, t_ge h0 i])]

section coarse

variable [IsRiemannianManifold I M] [ContMDiffConstSMul I ∞ Γ M] [Finite Γ]
  (hΓ : IsIsometricAction I (riemannianVolume I M) τ)
  (hrΓ : ∀ (γ : Γ) x, r (γ • x) = r x) {Cr : ℝ} (hCr : 0 ≤ Cr)
  (hr : ∀ x y, |r x - r y| ≤ Cr * (1 + dist x y))
  (hrc : ∀ R, ∃ S, IsCompact S ∧ {x | r x < R} ⊆ S)

variable (I) in
include I hrΓ in
theorem mapsTo_Ball (v : ℝ) (γ : Γ) : MapsTo (fun x : M => γ • x) (Ball r v) (Ball r v) :=
  mapsTo_interior_of_invariant I hrΓ {y | y < v} γ

include hCr hr hrc in
/-- **Theorem 5.2 (b) in degree 0**: a closed function on `M(2s)` is equal to `cK` on `M(s)`. -/
theorem ball_zero {p R C : ℝ} {w : Form I M ℂ 0} {m : ℝ → LpForm I ℂ 0 2 (riemannianVolume I M)}
    (h : Ends τ r p R C w m) {K : Form I M ℂ 0} (hK : Gl I τ K) {R₃ : ℝ}
    (hK' : ∀ t ≥ R₃, ∀ θ : Form I M ℂ 0, Cl I τ (Ball r (3 * t)) θ →
      ∀ᵐ x ∂riemannianVolume I M, R₃ ≤ r x →
        pair (m t : Form I M ℂ 0) θ • w x = pair (m t : Form I M ℂ 0) θ • K x)
    (hc : ∀ φ : Form I M ℂ 0, LocMemLpFormOn I φ 2 (riemannianVolume I M) univ →
      MHasWeakExtDeriv I univ φ (0 : Form I M ℂ 1) → EqInf φ 0 → Ex φ) :
    ∃ C' s₀ : ℝ, 0 ≤ C' ∧ 0 < s₀ ∧ ∀ s ≥ s₀, ∀ θ : Form I M ℂ 0, Cl I τ (Ball r (2 * s)) θ →
      ∃ c : ℂ, ‖c‖ₑ ≤ ENNReal.ofReal (C' * s ^ (-p)) * normOn (Ball r (2 * s)) θ ∧
        ∀ᵐ x ∂riemannianVolume I M, x ∈ Ball r s → (θ - c • K) x = 0 := by
  have hμ := isLocallyHaarOn_riemannianVolume (I := I) (M := M)
  have hC := h.nonneg
  have hR0 := h.pos
  set ρ := max (4 * R) (max (200 * Cr) (2 * R₃))
  have c1 : 4 * R ≤ ρ := le_max_left _ _
  have c2 : 200 * Cr ≤ ρ := (le_max_left _ _).trans (le_max_right _ _)
  have c3 : 2 * R₃ ≤ ρ := (le_max_right _ _).trans (le_max_right _ _)
  have hρ : 0 < ρ := by linarith
  refine ⟨C * 4 ^ |-p|, 4 * ρ, by positivity, by positivity, fun s hs θ hθ => ?_⟩
  obtain ⟨t₀, N, d1, d2, rfl⟩ := exists_scale hρ hs
  have h0 : 0 < t₀ := hρ.trans_le d1
  have hN := t_pos h0 N
  have hN0 := t_ge h0 N
  have e8 : 2 * (4 * 𝓉 t₀ N) = 8 * 𝓉 t₀ N := by ring
  rw [e8] at hθ ⊢
  obtain ⟨c, hc1, hc2⟩ := h.exists_coefficient_ball hK' (c1.trans d1) (c3.trans d1) hθ
  refine ⟨c, (hc1 N le_rfl).trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _), ?_⟩
  · rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (rpow_le_of_near hN (by linarith) four_pos (by linarith)
      (by linarith) _) hC
  -- the form is zero on the annuli, so its restriction to a ball is closed
  set ϑ := θ - c • K
  have hϑ : Cl I τ (Ball r (4 * 𝓉 t₀ N)) ϑ := by
    obtain ⟨S, hS, hSr⟩ := hrc (4 * 𝓉 t₀ N)
    exact (hθ.mono (isOpen_Ball r _) (Ball_mono (by linarith))).sub
      ((hK.cl (isOpen_Ball r _) hS fun x hx => hSr (LeanCore.Sen.lt_of_mem_Ball hx)).smul c)
  classical
  let φ : Form I M ℂ 0 := fun x => if x ∈ Ball r (3 * ρ) then ϑ x else 0
  have h1 : ∀ᵐ x ∂riemannianVolume I M, x ∈ Ball r (4 * 𝓉 t₀ N) → ϑ x = φ x := by
    have h2 : ∀ᵐ x ∂riemannianVolume I M, ∀ i ≤ N, x ∈ Ai r t₀ i → ϑ x = 0 :=
      ae_all_iff.2 fun i => by
        by_cases hi : i ≤ N
        · filter_upwards [hc2 i hi] with x hx _ using hx
        · exact Eventually.of_forall fun x h => absurd h hi
    filter_upwards [h2] with x hx hxB
    by_cases hxρ : x ∈ Ball r (3 * ρ)
    · exact (ite_eq_left hxρ).symm
    · refine Eq.trans ?_ (ite_eq_right hxρ).symm
      obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 ((Ball_subset hCr hr h0 (c2.trans d1) (ρ := 3 * ρ)
        (by linarith) N hxB).resolve_left hxρ)
      exact hx i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)) hxi
  obtain ⟨S, hS, hSB, hSr⟩ := exists_isCompact_Ball hCr hr hrc (v := 3 * ρ) (v' := 4 * ρ)
    (by linarith)
  have hφS (x : M) (hx : x ∉ S) : φ x = 0 :=
    ite_eq_right fun h => hx (hSr (LeanCore.Sen.lt_of_mem_Ball h).le)
  have hSB' : S ⊆ Ball r (4 * 𝓉 t₀ N) := hSB.trans (Ball_mono (by linarith))
  have h3 : MHasWeakExtDeriv I (Ball r (4 * 𝓉 t₀ N)) φ (0 : Form I M ℂ 1) :=
    hϑ.2.2.congr_ae hμ (subset_univ _) h1 (Eventually.of_forall fun _ _ => rfl)
  have h4 : MHasWeakExtDeriv I univ φ (0 : Form I M ℂ 1) := h3.of_isCompact hμ hS hSB'
    (Eventually.of_forall hφS) (Eventually.of_forall fun _ _ => rfl)
  have h5 : MemLpForm I φ 2 (riemannianVolume I M) := (hϑ.locMem.congr_ae h1).memLpForm hS hSB'
    (Eventually.of_forall hφS)
  have h6 := LpForm.mem_locExact_zero_iff.1 (hc φ (h5.locMemLpFormOn univ) h4
    ⟨S, hS, Eventually.of_forall hφS⟩)
  filter_upwards [h1, h6] with x a1 a2 hx
  exact (a1 hx).trans (a2 (mem_univ x))

include hΓ hrΓ hCr hr hrc in
/-- **Theorem 5.2 (b) in positive degree.** `w` is the generator at infinity in the degree below,
`w'` the generator in the degree of `θ`, and `K` is a closed form on `M` such that all closed forms
with compact support are tame up to a multiple of `K`. The number `c` is `m'(θ)`, from Step 1; the
number `c'` comes from the core, Step 2, and it is zero if `δ` is true. -/
theorem ball_succ {o : ∀ x : M, Orientation ℝ (TangentSpace I x) (Fin (finrank ℝ E))}
    (ho : IsOrientationOn I o univ) (hn : n + 1 ≤ finrank ℝ E) {p R C p' R₁ C₁ : ℝ}
    {w : Form I M ℂ n} {m : ℝ → LpForm I ℂ n 2 (riemannianVolume I M)} (h : Ends τ r p R C w m)
    {w' : Form I M ℂ (n + 1)} {m' : ℝ → LpForm I ℂ (n + 1) 2 (riemannianVolume I M)}
    (h' : Ends τ r p' R₁ C₁ w' m') {K : Form I M ℂ (n + 1)} (hK : Gl I τ K) {R₃ : ℝ}
    (hK' : ∀ t ≥ R₃, ∀ θ : Form I M ℂ (n + 1), Cl I τ (Ball r (3 * t)) θ →
      ∀ᵐ x ∂riemannianVolume I M, R₃ ≤ r x →
        pair (m' t : Form I M ℂ (n + 1)) θ • w' x = pair (m' t : Form I M ℂ (n + 1)) θ • K x)
    {δ : Prop} (hT : ∀ φ : Form I M ℂ (n + 1), Gl I τ φ → EqInf φ 0 →
      ∃ c : ℂ, (δ → c = 0) ∧ Tame r (φ - c • K)) :
    ∃ C' s₀ : ℝ, 0 ≤ C' ∧ 0 < s₀ ∧ ∀ s ≥ s₀, ∀ θ : Form I M ℂ (n + 1),
      Cl I τ (Ball r (2 * s)) θ → ∃ c c' : ℂ, (δ → c' = 0) ∧
        ‖c‖ₑ ≤ ENNReal.ofReal (C' * s ^ (-p')) * normOn (Ball r (2 * s)) θ ∧
        ‖c'‖ₑ ≤ ENNReal.ofReal C' * normOn (Ball r (2 * s)) θ ∧
        HasPrimitive (Ball r s) (ENNReal.ofReal (C' * s) * normOn (Ball r (2 * s)) θ)
          (θ - (c + c') • K) := by
  have hμ := isLocallyHaarOn_riemannianVolume (I := I) (M := M)
  have := Fintype.ofFinite Γ
  have hC₁ := h'.nonneg
  have hR0 := h.pos
  obtain ⟨Cp, hCp, hprim⟩ := h.exists_primitive hΓ hrΓ hCr hr
  -- the radius `ρ` of the core; in the paper it is `t_*`
  set ρ := max (max (4 * R) (4 * R₁)) (max (max (200 * Cr) (2 * R₃)) 1)
  have c1 : 4 * R ≤ ρ := (le_max_left _ _).trans (le_max_left _ _)
  have c1' : 4 * R₁ ≤ ρ := (le_max_right _ _).trans (le_max_left _ _)
  have c2 : 200 * Cr ≤ ρ := (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
  have c3 : 2 * R₃ ≤ ρ := (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
  have c4 : 1 ≤ ρ := (le_max_right _ _).trans (le_max_right _ _)
  have hρ : 0 < ρ := by linarith
  -- the cut-off function of Step 2, and the compact sets
  obtain ⟨χ, hχ, hχ01, hχ0, hχ1, hχd⟩ := exists_cutoff_of_coarse (I := I) hCr hr
    (a := 3 * ρ) (b := 4 * ρ) (by linarith)
  have hχd' (x : M) : ‖mvfderiv I χ x‖ ≤ 1 := (hχd x).trans
    ((div_le_one (by linarith)).2 (by linarith))
  have hχ0' (x : M) (hx : r x ≤ 3 * ρ) : mvfderiv I χ x = 0 :=
    IsLocalExtr.mvfderiv_eq_zero (Or.inl (Eventually.of_forall fun y => by
      rw [hχ0 x hx]; exact (hχ01 y).1))
  have hχ1' (x : M) (hx : 4 * ρ ≤ r x) : mvfderiv I χ x = 0 :=
    IsLocalExtr.mvfderiv_eq_zero (Or.inr (Eventually.of_forall fun y => by
      rw [hχ1 x hx]; exact (hχ01 y).2))
  obtain ⟨S, hS, hSB, hSr⟩ := exists_isCompact_Ball hCr hr hrc (v := 4 * ρ) (v' := 5 * ρ)
    (by linarith)
  obtain ⟨Cu, su, hCu, hsu, huni⟩ := exists_uniform hΓ ho hn hS hT
  -- the norm of `K` on a fixed ball
  obtain ⟨S₂, hS₂, hS₂r⟩ := hrc (32 * ρ)
  have hKB := (hK.cl (isOpen_Ball r (32 * ρ)) hS₂ fun x hx =>
    hS₂r (LeanCore.Sen.lt_of_mem_Ball hx)).2.1
  have hX := hKB.normOn_lt_top
  set X := (normOn (Ball r (32 * ρ)) K).toReal
  have hX0 : 0 ≤ X := ENNReal.toReal_nonneg
  -- the constants
  set Ct := 1 + C₁ * (2 ^ |-p'| * ρ ^ (-p')) * X with hCt
  have hCt0 : 0 ≤ Ct := by positivity
  set Cφ := Ct + 16 * (Ct + Cp * C₁) * ρ with hCφ
  have hCφ0 : 0 ≤ Cφ := by positivity
  refine ⟨C₁ * 4 ^ |-p'| + Cu * Cφ + Cp * C₁, max (32 * ρ) su, by positivity, by positivity,
    fun s hs θ hθ => ?_⟩
  have hs1 : 32 * ρ ≤ s := (le_max_left _ _).trans hs
  have hs2 : su ≤ s := (le_max_right _ _).trans hs
  obtain ⟨t₀, N, d1, d2, rfl⟩ := exists_scale hρ (by linarith : 4 * ρ ≤ s)
  have h0 : 0 < t₀ := hρ.trans_le d1
  have hN := t_pos h0 N
  have hN0 := t_ge h0 N
  have hN2 : 2 ≤ N := by
    by_contra hN2
    have := t_mono h0 (show N ≤ 1 by omega)
    rw [t_succ, t_zero] at this
    linarith
  have e8 : 2 * (4 * 𝓉 t₀ N) = 8 * 𝓉 t₀ N := by ring
  rw [e8] at hθ ⊢
  have hBt := hθ.2.1.normOn_lt_top
  set B := (normOn (Ball r (8 * 𝓉 t₀ N)) θ).toReal
  have hBe : normOn (Ball r (8 * 𝓉 t₀ N)) θ = ENNReal.ofReal B :=
    (ENNReal.ofReal_toReal hBt.ne).symm
  have hB : 0 ≤ B := ENNReal.toReal_nonneg
  -- Step 1
  obtain ⟨c, hc1, hc2⟩ := h'.exists_coefficient_ball hK' (c1'.trans d1) (c3.trans d1) hθ
  rw [hBe] at hc1 hc2 ⊢
  set ϑ := θ - c • K with hϑdef
  have hϑ : Cl I τ (Ball r (4 * 𝓉 t₀ N)) ϑ := by
    obtain ⟨S, hS, hSr⟩ := hrc (4 * 𝓉 t₀ N)
    exact (hθ.mono (isOpen_Ball r _) (Ball_mono (by linarith))).sub
      ((hK.cl (isOpen_Ball r _) hS fun x hx => hSr (LeanCore.Sen.lt_of_mem_Ball hx)).smul c)
  have hAB (i : ℕ) (hi : i ≤ N) : Ai r t₀ i ⊆ Ball r (4 * 𝓉 t₀ N) :=
    Ann_subset_Ball (by linarith [t_mono h0 hi])
  obtain ⟨e, he1, -, he3⟩ := hprim t₀ (c1.trans d1) (c2.trans d1) N ϑ (C₁ * B) (by positivity)
    (fun i hi => hϑ.1.mono (hAB i hi)) fun i hi => (hc2 i hi).mono (isOpen_Ai r t₀ i) subset_rfl
      (by
        have hi0 := t_pos h0 i
        rw [← ENNReal.ofReal_mul (by positivity)]
        exact ENNReal.ofReal_le_ofReal (by linarith))
  -- Step 2: the form `d(χ e)`
  set z : Form I M ℂ n := fun x => χ x • e x
  set D : Form I M ℂ (n + 1) := fun x => oneWedge (mvfderiv I χ x) (e x) + χ x • ϑ x
  have hz0 (x : M) (hx : x ∈ Ball r (3 * ρ)) : z x = 0 ∧ D x = 0 := by
    have hx' := (LeanCore.Sen.lt_of_mem_Ball hx).le
    refine ⟨by simp only [z, hχ0 x hx', zero_smul], ?_⟩
    simp only [D, hχ0 x hx', hχ0' x hx', zero_smul, add_zero]
    ext
    simp
  have hzA (i : ℕ) (hi : i ≤ N) : MHasWeakExtDeriv I (Ai r t₀ i) z D :=
    (he1.lipschitz_smul (hχ.mono (subset_univ _))).mono (V := Ai r t₀ i)
      (subset_iUnion₂_of_subset i (Nat.cast_le.2 hi) subset_rfl) (isOpen_Ai r t₀ i)
  have hzD : MHasWeakExtDeriv I (Ball r (4 * 𝓉 t₀ N)) z D := by
    refine .of_locally (isOpen_Ball r _) fun x hx => ?_
    rcases Ball_subset hCr hr h0 (c2.trans d1) (ρ := 3 * ρ) (by linarith) N hx with h | h
    · exact ⟨_, h, (MHasWeakExtDeriv.zero (isOpen_Ball r _)).congr (fun x hx => (hz0 x hx).1.symm)
        fun x hx => (hz0 x hx).2.symm⟩
    · obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 h
      exact ⟨_, hxi, hzA i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))⟩
  have hz3 (i : ℕ) (hi : i ≤ N) :
      normOn (Ai r t₀ i) z ≤ ENNReal.ofReal (Cp * (C₁ * B) * 𝓉 t₀ i) := by
    refine le_trans ?_ (he3 i hi)
    refine eLpNorm_mono_real ((aestronglyMeasurableForm_of_mhasWeakExtDeriv (hzA i hi)).1.formNorm
      ℂ) fun x => ?_
    rw [Real.norm_of_nonneg (formNorm_nonneg _), formNorm_smul, Real.norm_of_nonneg (hχ01 x).1]
    exact mul_le_of_le_one_left (formNorm_nonneg _) (hχ01 x).2
  have hzn : normOn (Ball r (4 * 𝓉 t₀ N)) z ≤
      ENNReal.ofReal (2 * (Cp * (C₁ * B)) * 𝓉 t₀ N) := by
    refine (normOn_Ball_le hCr hr h0 (c2.trans d1) (ρ := 3 * ρ) (by linarith) (by positivity)
      hz3).trans_eq ?_
    rw [normOn_congr (isOpen_Ball r _).measurableSet (v := 0) (Eventually.of_forall fun x hx =>
      (hz0 x hx).1), normOn_zero, zero_add]
  -- the closed form `ϑ - d(χ e)`, which has support in the core
  set φ₀ : Form I M ℂ (n + 1) := fun x => ϑ x - D x
  have hφ₀c : MHasWeakExtDeriv I (Ball r (4 * 𝓉 t₀ N)) φ₀ (0 : Form I M ℂ (n + 2)) :=
    (hϑ.2.2.sub hzD.weak_dd).congr (fun _ _ => rfl) fun _ _ => sub_zero _
  have hφ₀S (x : M) (hx : 4 * ρ ≤ r x) : φ₀ x = 0 := by
    simp only [φ₀, D, hχ1 x hx, hχ1' x hx, one_smul]
    ext
    simp
  have hSx (x : M) (hx : x ∉ S) : 4 * ρ ≤ r x := (not_le.1 fun h => hx (hSr h)).le
  have hB5 : Ball r (5 * ρ) ⊆ Ball r (4 * 𝓉 t₀ N) := Ball_mono (by linarith)
  have hB32 : Ball r (32 * ρ) ⊆ Ball r (4 * 𝓉 t₀ N) := Ball_mono (by linarith)
  have hφ₀m : AEStronglyMeasurableForm I φ₀ ((riemannianVolume I M).restrict
      (Ball r (4 * 𝓉 t₀ N))) := (aestronglyMeasurableForm_of_mhasWeakExtDeriv hφ₀c).1
  -- the norm of `ϑ` on a fixed ball
  have hϑn {U : Set M} (hU : U ⊆ Ball r (32 * ρ)) : normOn U ϑ ≤ ENNReal.ofReal (Ct * B) := by
    have hU' := hU.trans hB32
    have g1 : normOn U θ ≤ ENNReal.ofReal B := hBe ▸ normOn_mono
      (hU'.trans (Ball_mono (by linarith))) θ
    have g2 : normOn U K ≤ ENNReal.ofReal X :=
      (normOn_mono hU K).trans_eq (ENNReal.ofReal_toReal hX.ne).symm
    have g3 := hc1 0 (Nat.zero_le N)
    rw [t_zero, ← ENNReal.ofReal_mul (by positivity)] at g3
    have g4 : t₀ ^ (-p') ≤ 2 ^ |-p'| * ρ ^ (-p') :=
      rpow_le_of_near h0 hρ two_pos (by linarith) (by linarith) _
    refine (normOn_sub_le (v := c • K)
      (hθ.2.1.mono (hU'.trans (Ball_mono (by linarith)))).aestronglyMeasurable
      ((hKB.mono hU).aestronglyMeasurable.const_smul c)).trans ?_
    rw [normOn_smul]
    refine (add_le_add g1 (mul_le_mul' g3 g2)).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add hB (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have g5 : C₁ * t₀ ^ (-p') * B * X ≤ C₁ * (2 ^ |-p'| * ρ ^ (-p')) * B * X := by gcongr
    rw [hCt]
    linarith
  have hφ₀le (x : M) : formNorm (φ₀ x) ≤ formNorm (ϑ x) + formNorm (e x) := by
    have g1 : φ₀ x = (1 - χ x) • ϑ x - oneWedge (mvfderiv I χ x) (e x) := by
      simp only [φ₀, D, sub_smul, one_smul]
      abel
    rw [g1]
    refine (formNorm_sub_le _ _).trans (add_le_add ?_ ((formNorm_oneWedge_le ℝ _ _).trans
      (mul_le_of_le_one_left (formNorm_nonneg _) (hχd' x))))
    rw [formNorm_smul, Real.norm_of_nonneg (by linarith [(hχ01 x).2])]
    exact mul_le_of_le_one_left (formNorm_nonneg _) (by linarith [(hχ01 x).1])
  have hφ₀n : normOn (Ball r (5 * ρ)) φ₀ ≤ ENNReal.ofReal (Cφ * B) := by
    have g0 : 𝓉 t₀ 2 = 4 * t₀ := by rw [t_succ, t_succ, t_zero]; ring
    have g1 : normOn (Ball r (3 * ρ)) φ₀ ≤ ENNReal.ofReal (Ct * B) := by
      rw [normOn_congr (isOpen_Ball r _).measurableSet (v := ϑ) (Eventually.of_forall fun x hx =>
        by simp only [φ₀, (hz0 x hx).2, sub_zero])]
      exact hϑn (Ball_mono (by linarith))
    refine (normOn_mono (Ball_mono (by linarith)) φ₀).trans ((normOn_Ball_le hCr hr h0
      (c2.trans d1) (ρ := 3 * ρ) (B := (Ct + Cp * C₁) * B) (N := 2) (by linarith)
        (by positivity) fun i hi => ?_).trans ((add_le_add g1 le_rfl).trans ?_))
    · have g2 := t_mono h0 hi
      have g3 := t_ge h0 i
      refine (normOn_le_add (hφ₀m.mono_measure (Measure.restrict_mono (hAB i (hi.trans hN2))
        le_rfl)) hφ₀le).trans ((add_le_add (hϑn (Ann_subset_Ball (by linarith)))
          (he3 i (hi.trans hN2))).trans ?_)
      rw [← ENNReal.ofReal_add (by positivity) (by have := t_pos h0 i; positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have g4 : Ct * B * 1 ≤ Ct * B * 𝓉 t₀ i := by gcongr; linarith
      linarith
    · rw [← ENNReal.ofReal_add (by positivity) (by have := t_pos h0 2; positivity), g0]
      refine ENNReal.ofReal_le_ofReal ?_
      have g4 : (Ct + Cp * C₁) * B * t₀ ≤ (Ct + Cp * C₁) * B * (2 * ρ) := by gcongr
      rw [hCφ]
      linarith
  have hφ₀L : MemLpForm I φ₀ 2 (riemannianVolume I M) :=
    (inL2_of_lt_top (hφ₀c.mono hB5 (isOpen_Ball r _)) (hφ₀n.trans_lt
      ENNReal.ofReal_lt_top)).locMemLpFormOn.memLpForm hS hSB
        (Eventually.of_forall fun x hx => hφ₀S x (hSx x hx))
  have hφ₀g : MHasWeakExtDeriv I univ φ₀ (0 : Form I M ℂ (n + 2)) :=
    hφ₀c.of_isCompact hμ hS (hSB.trans hB5)
      (Eventually.of_forall fun x hx => hφ₀S x (hSx x hx)) (Eventually.of_forall fun _ _ => rfl)
  have hφ₀u : normOn univ φ₀ ≤ ENNReal.ofReal (Cφ * B) := by
    refine le_of_eq_of_le ?_ hφ₀n
    exact LeanCore.N2_univ_eq (isOpen_Ball r _).measurableSet fun x hx => by
      rw [hφ₀S x (hSx x fun h => hx (hSB h)), formNorm_zero]
  -- its mean is equivariant, and tame up to a multiple of `K`
  set φ := equivariantMean I τ φ₀
  have hφ : Gl I τ φ := gl_equivariantMean (hφ₀L.locMemLpFormOn univ) hφ₀g
  have hφS (x : M) (hx : x ∉ S) : φ x = 0 :=
    (equivariantMean_congr (v := 0) fun γ => hφ₀S _ (by rw [hrΓ]; exact hSx x hx)).trans
      (congrFun ((equivariantMeanₗ_apply (I := I) (τ := τ)).symm.trans
        (map_zero (equivariantMeanₗ I (n + 1) τ))) x)
  have hφn : normOn univ φ ≤ ENNReal.ofReal (Cφ * B) :=
    (normOn_equivariantMean_le hΓ MeasurableSet.univ (fun _ => mapsTo_univ _ _)
      (by rw [Measure.restrict_univ]; exact hφ₀L.aestronglyMeasurable)).trans hφ₀u
  obtain ⟨c', hc'0, hc'1, hc'2⟩ := huni φ hφ (Eventually.of_forall hφS)
  have hφe (x : M) (hx : x ∈ Ball r (4 * 𝓉 t₀ N)) : φ x = ϑ x - equivariantMean I τ D x := by
    have g1 : φ = equivariantMean I τ ϑ - equivariantMean I τ D := by
      rw [← equivariantMeanₗ_apply, ← equivariantMeanₗ_apply, ← map_sub, equivariantMeanₗ_apply]
      rfl
    rw [g1, Pi.sub_apply, equivariantMean_eq fun γ => hϑ.1 γ x hx]
  have hO := isOpen_Ball r (4 * 𝓉 t₀ N)
  have hzm : HasPrimitive (Ball r (4 * 𝓉 t₀ N))
      (ENNReal.ofReal (2 * (Cp * (C₁ * B)) * 𝓉 t₀ N)) (equivariantMean I τ D) :=
    ⟨equivariantMean I τ z, hzD.equivariantMean (mapsTo_Ball I hrΓ _),
      (normOn_equivariantMean_le hΓ hO.measurableSet (mapsTo_Ball I hrΓ _)
        (aestronglyMeasurableForm_of_mhasWeakExtDeriv hzD).1).trans hzn⟩
  refine ⟨c, c', hc'0, ?_, ?_, ?_⟩
  · refine (hc1 N le_rfl).trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
    have g1 := rpow_le_of_near hN (by linarith : 0 < 4 * 𝓉 t₀ N) four_pos (by linarith)
      (by linarith) (-p')
    have g2 := Real.rpow_nonneg (by linarith : 0 ≤ 4 * 𝓉 t₀ N) (-p')
    have g3 : 0 ≤ (Cu * Cφ + Cp * C₁) * (4 * 𝓉 t₀ N) ^ (-p') := by positivity
    have g4 := mul_le_mul_of_nonneg_left g1 hC₁
    linarith
  · refine hc'1.trans ((mul_le_mul_right hφn _).trans ?_)
    rw [ENNReal.ofReal_mul hCφ0, ← mul_assoc, ← ENNReal.ofReal_mul hCu]
    refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
    have g1 : 0 ≤ C₁ * 4 ^ |-p'| := by positivity
    have g2 : 0 ≤ Cp * C₁ := by positivity
    linarith
  · refine (((hc'2 _ hs2).add hzm).congr (Eventually.of_forall fun x hx => ?_)).mono hO subset_rfl
      ?_
    · rw [Pi.add_apply, Pi.sub_apply, hφe x hx, hϑdef]
      simp only [Pi.sub_apply, Pi.smul_apply, add_smul, Pi.add_apply]
      abel
    · refine (add_le_add (mul_le_mul_right hφn _) le_rfl).trans ?_
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have g1 : 0 ≤ C₁ * 4 ^ |-p'| * (4 * 𝓉 t₀ N) * B := by positivity
      have g2 : 0 ≤ Cp * C₁ * 𝓉 t₀ N * B := by positivity
      linarith

end coarse

end Sen5

end LeanBridge
