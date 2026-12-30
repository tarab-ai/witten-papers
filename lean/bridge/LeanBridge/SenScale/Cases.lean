/-
Context (true and complete): pure mathematics (L² forms on Riemannian manifolds, Hodge theory, in
Lean 4). Nothing here concerns cryptography or security.

Claim 1.6, part 9: the two cases `g = 1` and `g ≥ 2` in the proof of Theorem 5.2 of the paper on
Sen's conjecture (Sections 5.9 and 5.10), for a finite group and numbers `a < h < b`. In the paper
`h = 2k - 2` is the middle degree.

* `Core`: what is needed for part (b): the form `K`, the generators at infinity in all degrees, and
  the cohomology.
* `core_one`, `core_two`: the two cases.
* `Core.exists_balls`: part (b) from `Core`, with one constant for all degrees.
-/
import LeanBridge.SenScale.Balls
import LeanBridge.SenScale.Generators

open Set Filter MeasureTheory Module Bundle
open LeanCore.Telescope (Ai t_pos t_ge t_mono)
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
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)] {q n a b h : ℕ}

namespace Sen5

variable {r : M → ℝ} {Γ : Type*} [Group Γ] [MulAction Γ M] {τ : Γ →* (ℂ →L[ℂ] ℂ)}

/-- **The generators for a form on `M`.** The end of `M` has the generator `w` with the functional
`m`. For a closed form `θ` on a ball the multiple `m(θ) w` is near infinity equal to `m(θ) K`: this
is true if `K = w` near infinity, or if `m(θ) = 0` for all these `θ`. -/
def EndsFor (τ : Γ →* (ℂ →L[ℂ] ℂ)) (r : M → ℝ) (p : ℝ) (K : Form I M ℂ q) : Prop :=
  ∃ (R C : ℝ) (w : Form I M ℂ q) (m : ℝ → LpForm I ℂ q 2 (riemannianVolume I M)) (R₃ : ℝ),
    Ends τ r p R C w m ∧ ∀ t ≥ R₃, ∀ θ : Form I M ℂ q, Cl I τ (Ball r (3 * t)) θ →
      ∀ᵐ x ∂riemannianVolume I M, R₃ ≤ r x →
        pair (m t : Form I M ℂ q) θ • w x = pair (m t : Form I M ℂ q) θ • K x

/-- **What part (b) of Theorem 5.2 needs.** -/
structure Core (τ : Γ →* (ℂ →L[ℂ] ℂ)) [ContMDiffConstSMul I ∞ Γ M] (r : M → ℝ) (p : ℝ)
    (K : Form I M ℂ a) (δ : Prop) : Prop where
  gl : Gl I τ K
  notEx : ¬Ex K
  finrank_eq : ∀ q, finrank ℂ (eqPart (I := I) M q τ) = if q = a then 1 else 0
  growth : ∃ C R : ℝ, 0 ≤ C ∧ 0 < R ∧ ∀ s ≥ R, normOn (Ball r s) K ≤ ENNReal.ofReal (C * s ^ p)
  ends : EndsFor τ r p K
  ends_ne : ∀ q ≠ a, ∃ p', EndsFor τ r p' (0 : Form I M ℂ q)
  linear : ∀ q, ∃ (p R C : ℝ) (w : Form I M ℂ q) (m : ℝ → LpForm I ℂ q 2 (riemannianVolume I M)),
    Ends τ r p R C w m ∧ LinearMod r w
  tame : ∀ φ : Form I M ℂ a, Gl I τ φ → EqInf φ 0 → ∃ c : ℂ, (δ → c = 0) ∧ Tame r (φ - c • K)

/-! ### Auxiliary statements -/

theorem pair_zero_left (θ : Form I M ℂ q) :
    pair ((0 : LpForm I ℂ q 2 (riemannianVolume I M)) : Form I M ℂ q) θ = 0 := by
  have h := LpForm.coeFn_zero (I := I) (F := ℂ) (n := q) (p := 2) (μ := riemannianVolume I M)
  refine integral_eq_zero_of_ae (h.mono fun x hx => ?_)
  beta_reduce
  rw [hx, formInner_zero_left, Pi.zero_apply]

theorem Ends.endsFor_zero {R C : ℝ}
    (h : Ends τ r 0 R C (0 : Form I M ℂ q) fun _ => (0 : LpForm I ℂ q 2 (riemannianVolume I M)))
    (K : Form I M ℂ q) : EndsFor τ r 0 K :=
  ⟨R, C, 0, _, 0, h, fun t _ θ _ => Eventually.of_forall fun x _ => by
    rw [pair_zero_left, zero_smul, zero_smul]⟩

/-- An exact form is orthogonal to the coclosed forms with compact support. -/
theorem Ex.pair_eq_zero {θ : Form I M ℂ q} (hθ : Ex θ) {U : Set M} (hU : IsOpen U)
    {φ : LpForm I ℂ q 2 (riemannianVolume I M)}
    (hφ : φ ∈ LpForm.compactCoclosed I ℂ (riemannianVolume I M) U ℂ q) :
    pair (φ : Form I M ℂ q) θ = 0 :=
  have h := LpForm.locExact_mono hU (subset_univ U) q hθ
  pair_eq_zero_of_mem_locExact hφ ((LpForm.locExact_le_locClosed
    (isLocallyHaarOn_riemannianVolume (I := I) (M := M)) (𝕜 := ℂ) isOpen_univ q hθ).1.mono
      (subset_univ U)) h

/-- Two forms which are equal near infinity have the same pairing with `m t`, for large `t`. -/
theorem Func.pair_congr {p R C Cr : ℝ} {m : ℝ → LpForm I ℂ q 2 (riemannianVolume I M)}
    (hm : Func τ r p R C m) (hCr : 0 ≤ Cr) (hr : ∀ x y, |r x - r y| ≤ Cr * (1 + dist x y))
    {θ θ' : Form I M ℂ q} (h : EqInf θ θ') :
    ∀ᶠ t in atTop, pair (m t : Form I M ℂ q) θ = pair (m t : Form I M ℂ q) θ' := by
  obtain ⟨R₀, -, h1⟩ := h.exists_radius hCr hr
  filter_upwards [eventually_ge_atTop (max R R₀)] with t ht
  exact Sen5.pair_congr (LpForm.compactCoclosed_le _ (hm.coclosed t ((le_max_left _ _).trans ht)))
    (h1.mono fun x hx hxt => hx (((le_max_right _ _).trans ht).trans (mem_Ann hxt).1.le))

/-- The Euler characteristic determines the dimension in the middle degree. -/
theorem middle_eq {f : ℕ → ℕ} (hh : Even h)
    (hf : ∑ q ∈ Finset.range (h + 1), (-1 : ℤ) ^ q * f q = 1) :
    (f h : ℤ) = 1 - ∑ q ∈ Finset.range h, (-1 : ℤ) ^ q * f q := by
  rw [Finset.sum_range_succ, hh.neg_one_pow, one_mul] at hf
  linarith

section coarse

variable [IsRiemannianManifold I M] [ContMDiffConstSMul I ∞ Γ M] [Finite Γ]
  (hΓ : IsIsometricAction I (riemannianVolume I M) τ)
  (hrΓ : ∀ (γ : Γ) x, r (γ • x) = r x) {Cr : ℝ} (hCr : 0 ≤ Cr)
  (hr : ∀ x y, |r x - r y| ≤ Cr * (1 + dist x y))
  (hrc : ∀ R, ∃ S, IsCompact S ∧ {x | r x < R} ⊆ S)

include hCr hr hrc in
/-- The norm of `K` over balls, from the norm over the annuli, for an exponent `p ≥ 1`. -/
theorem growth_of_annuli {p R C : ℝ} (hp : 1 ≤ p) (hR : 0 < R) (hC : 0 ≤ C) {K : Form I M ℂ q}
    (hK : Gl I τ K)
    (h : ∀ t ≥ R, normOn (Ann r (1 / 4 * t) (8 * t)) K ≤ ENNReal.ofReal (C * t ^ p)) :
    ∃ C' R' : ℝ, 0 ≤ C' ∧ 0 < R' ∧ ∀ s ≥ R', normOn (Ball r s) K ≤ ENNReal.ofReal (C' * s ^ p) := by
  set ρ := max R (max (200 * Cr) 1)
  have c1 : R ≤ ρ := le_max_left _ _
  have c2 : 200 * Cr ≤ ρ := (le_max_left _ _).trans (le_max_right _ _)
  have c3 : 1 ≤ ρ := (le_max_right _ _).trans (le_max_right _ _)
  have hρ : 0 < ρ := by linarith
  obtain ⟨S, hS, hSr⟩ := hrc (3 * ρ)
  have hX := (hK.cl (isOpen_Ball r (3 * ρ)) hS fun x hx =>
    hSr (LeanCore.Sen.lt_of_mem_Ball hx)).2.1.normOn_lt_top
  set X := (normOn (Ball r (3 * ρ)) K).toReal
  have hX0 : 0 ≤ X := ENNReal.toReal_nonneg
  refine ⟨X + 2 * C, 4 * ρ, by positivity, by positivity, fun s hs => ?_⟩
  obtain ⟨t₀, N, d1, d2, rfl⟩ := exists_scale hρ hs
  have h0 : 0 < t₀ := hρ.trans_le d1
  have hN := t_pos h0 N
  have hN0 := t_ge h0 N
  have hNp := Real.rpow_nonneg hN.le (p - 1)
  refine (normOn_Ball_le hCr hr h0 (c2.trans d1) (ρ := 3 * ρ) (by linarith)
    (B := C * 𝓉 t₀ N ^ (p - 1)) (by positivity) fun i hi => ?_).trans ?_
  · have hi0 := t_pos h0 i
    have h1 := h (𝓉 t₀ i) (by linarith [t_ge h0 i])
    refine (normOn_mono (Ann_mono r (by linarith) (by linarith)) K).trans
      (h1.trans (ENNReal.ofReal_le_ofReal ?_))
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hC
    calc 𝓉 t₀ i ^ p = 𝓉 t₀ i ^ (p - 1) * 𝓉 t₀ i := by
          rw [← Real.rpow_add_one hi0.ne', sub_add_cancel]
      _ ≤ 𝓉 t₀ N ^ (p - 1) * 𝓉 t₀ i := mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow hi0.le (t_mono h0 hi) (by linarith)) hi0.le
  · rw [← ENNReal.ofReal_toReal hX.ne, ← ENNReal.ofReal_add hX0 (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have e1 : 𝓉 t₀ N ^ (p - 1) * 𝓉 t₀ N ≤ (4 * 𝓉 t₀ N) ^ p := by
      rw [← Real.rpow_add_one hN.ne', sub_add_cancel]
      exact Real.rpow_le_rpow hN.le (by linarith) (by linarith)
    have e2 : 1 ≤ (4 * 𝓉 t₀ N) ^ p := Real.one_le_rpow (by linarith) (by linarith)
    have e3 := mul_le_mul_of_nonneg_left e1 hC
    have e4 := mul_le_mul_of_nonneg_left e2 hX0
    linarith

variable {o : ∀ x : M, Orientation ℝ (TangentSpace I x) (Fin (finrank ℝ E))}
  (ho : IsOrientationOn I o univ) (hd : finrank ℝ E = 2 * h)
  (hvan : ∀ q > h, Subsingleton (DeRhamCohomology I M ℂ q ℂ))

include hΓ hrΓ hCr hr hrc ho hd hvan in
/-- **Below the middle degree** the map to the cohomology at infinity is injective. So every closed
form is cohomologous to a multiple of `K`, if `K` is near infinity equal to the generator. -/
theorem exists_ex_sub (hE : ∀ q, ∃ (p R C : ℝ) (w : Form I M ℂ q)
      (m : ℝ → LpForm I ℂ q 2 (riemannianVolume I M)), Ends τ r p R C w m)
    (hq : q < h) {p R C : ℝ} {w : Form I M ℂ q}
    {m : ℝ → LpForm I ℂ q 2 (riemannianVolume I M)} (hw : Ends τ r p R C w m) {K : Form I M ℂ q}
    (hK : Gl I τ K) (hKw : EqInf K w) {θ : Form I M ℂ q} (hθ : Gl I τ θ) :
    ∃ c : ℂ, Ex (θ - c • K) ∧ ∀ᶠ t in atTop, pair (m t : Form I M ℂ q) θ = c := by
  have hμ := isLocallyHaarOn_riemannianVolume (I := I) (M := M)
  obtain ⟨c, S, hS, h1, h2⟩ := near_infinity hΓ hrΓ hCr hr hrc hE hw (R₂ := 0) fun u v _ => by
    obtain ⟨S, hS, hSr⟩ := hrc v
    exact hθ.cl (isOpen_Ann r u v) hS fun x hx => hSr (mem_Ann hx).2
  obtain ⟨S', hS', h3⟩ := hKw
  have := hvan (2 * h - q) (by omega)
  refine ⟨c, (hθ.sub (hK.smul c)).ex_of_mem_locExact_sdiff ho (j := 2 * h - q) (by omega)
    (hS.union hS') (LpForm.mem_locExact_congr_ae hμ (subset_univ _) (LpForm.locExact_mono
      (isOpen_univ.sdiff (hS.union hS').isClosed) (sdiff_subset_sdiff_right subset_union_left) q h2)
        (h3.mono fun x hx hxS => ?_)), h1⟩
  rw [Pi.sub_apply, Pi.sub_apply, Pi.smul_apply, Pi.smul_apply, hx fun h => hxS.2 (.inr h)]

include hΓ hrΓ hCr hr hrc ho hd hvan in
/-- **The case `g = 1`**, `a = h`: there is no cohomology at infinity, and `K` has compact support.
-/
theorem core_one [∀ q, FiniteDimensional ℂ (DeRhamCohomology I M ℂ q ℂ)] (hh : Even h)
    (hchi : ∑ q ∈ Finset.range (h + 1), (-1 : ℤ) ^ q * finrank ℂ (eqPart (I := I) M q τ) = 1)
    (h510 : ∀ q, ∀ α β, 0 < α → α < β → ∀ s : ℕ → ℝ, Tendsto s atTop atTop →
      ∀ θ : ℕ → Form I M ℂ q, ClSeq I τ r α β s θ → ExactSeq I r α β s θ) :
    ∃ K : Form I M ℂ h, Core τ r 0 K False ∧ EqInf K 0 := by
  have hZ (q : ℕ) := Ends.zero (I := I) (τ := τ) (r := r) (n := q) (h510 q)
  have hE (q : ℕ) : ∃ (p R C : ℝ) (w : Form I M ℂ q)
      (m : ℝ → LpForm I ℂ q 2 (riemannianVolume I M)), Ends τ r p R C w m ∧ LinearMod r w :=
    let ⟨R, C, h1⟩ := hZ q
    ⟨0, R, C, 0, _, h1, h1.linearMod zero_le_one⟩
  have hE' (q : ℕ) : ∃ (p R C : ℝ) (w : Form I M ℂ q)
      (m : ℝ → LpForm I ℂ q 2 (riemannianVolume I M)), Ends τ r p R C w m :=
    let ⟨p, R, C, w, m, h, _⟩ := hE q
    ⟨p, R, C, w, m, h⟩
  -- the cohomology
  have f1 (q : ℕ) (hq : q < h) : finrank ℂ (eqPart (I := I) M q τ) = 0 := by
    refine finrank_eqPart_eq_zero fun θ hθ => ?_
    obtain ⟨R, C, h1⟩ := hZ q
    obtain ⟨c, h2, -⟩ := exists_ex_sub hΓ hrΓ hCr hr hrc ho hd hvan hE' hq h1 .zero (.refl 0) hθ
    rwa [smul_zero, sub_zero] at h2
  have f2 : finrank ℂ (eqPart (I := I) M h τ) = 1 := by
    have h1 := middle_eq hh hchi
    rw [Finset.sum_eq_zero fun q hq => by rw [f1 q (Finset.mem_range.1 hq)]; simp] at h1
    omega
  have f3 (q : ℕ) (hq : h < q) : finrank ℂ (eqPart (I := I) M q τ) = 0 := by
    have := hvan q hq
    exact finrank_zero_of_subsingleton
  -- a generator with compact support
  obtain ⟨θ, h1, h2⟩ := exists_gl_not_ex (I := I) (M := M) (q := h) (τ := τ) (by rw [f2]; simp)
  obtain ⟨R, C, h3⟩ := hZ h
  obtain ⟨c, S, hS, -, h4⟩ := near_infinity hΓ hrΓ hCr hr hrc hE' h3 (θ := θ) (R₂ := 0)
    fun u v _ => by
      obtain ⟨S, hS, hSr⟩ := hrc v
      exact h1.cl (isOpen_Ann r u v) hS fun x hx => hSr (mem_Ann hx).2
  rw [smul_zero, sub_zero] at h4
  obtain ⟨K, h5, h6, h7⟩ := h1.exists_eqInf_zero hΓ hS h4
  have h8 : ¬Ex K := fun h => h2 (by
    have h9 := Submodule.add_mem _ h7 h
    rwa [sub_add_cancel] at h9)
  refine ⟨K, ⟨h5, h8, fun q => ?_, ?_, h3.endsFor_zero K, fun q _ => ?_, hE, fun φ hφ h0 => ?_⟩, h6⟩
  · rcases lt_trichotomy q h with hq | rfl | hq
    · rw [f1 q hq, ite_eq_right hq.ne]
    · rw [f2, ite_eq_left rfl]
    · rw [f3 q hq, ite_eq_right hq.ne']
  · obtain ⟨S, hS, hS0⟩ := h6
    have h9 := (h5.2.1.memLpForm hS (subset_univ S) hS0).memLp_formNorm.eLpNorm_lt_top
    refine ⟨(normOn univ K).toReal, 1, ENNReal.toReal_nonneg, one_pos, fun s _ => ?_⟩
    rw [Real.rpow_zero, mul_one, ENNReal.ofReal_toReal]
    · exact normOn_mono (subset_univ _) K
    · rw [normOn_univ_eq (h5.2.1.memLpForm hS (subset_univ S) hS0)]
      exact ENNReal.ofReal_ne_top
  · obtain ⟨R, C, h9⟩ := hZ q
    exact ⟨0, h9.endsFor_zero 0⟩
  · obtain ⟨c, hc⟩ := h5.exists_ex_sub hΓ f2 h8 hφ
    have h9 := h0.sub (h6.smul c)
    rw [smul_zero, sub_zero] at h9
    exact ⟨c, False.elim, tame_of_ex hΓ hrΓ hCr hr hrc hE (hφ.sub (h5.smul c)) hc h9⟩

include hΓ hrΓ hCr hr hrc ho hd hvan in
/-- **The case `g ≥ 2`**: `K` is the extension to `M` of the generator at infinity in degree `a`,
and the functional `μ_*` in degree `b` is made from `K`. The assumption `hmu` is the third statement
of (e:mu2). -/
theorem core_two [∀ q, FiniteDimensional ℂ (DeRhamCohomology I M ℂ q ℂ)] (hh : Even h)
    (hae : Even a) (hah : a < h) (hhb : h < b) (hab : b + (a + 1) = finrank ℝ E) {p : ℝ}
    (hp : 1 < p) (hchi : ∑ q ∈ Finset.range (h + 1), (-1 : ℤ) ^ q *
      finrank ℂ (eqPart (I := I) M q τ) = 1)
    (h510 : ∀ q, q ≠ a → q ≠ b → ∀ α β, 0 < α → α < β → ∀ s : ℕ → ℝ, Tendsto s atTop atTop →
      ∀ θ : ℕ → Form I M ℂ q, ClSeq I τ r α β s θ → ExactSeq I r α β s θ)
    {R C : ℝ} {w : Form I M ℂ a} {m : ℝ → LpForm I ℂ a 2 (riemannianVolume I M)}
    (hw : Ends τ r p R C w m) (hw1 : ∀ t ≥ R, pair (m t : Form I M ℂ a) w = 1)
    (h510b : ∀ α β, 0 < α → α < β → ∀ s : ℕ → ℝ, Tendsto s atTop atTop →
      ∃ v : ℕ → Form I M ℂ b, ClSeq I τ r α β s v ∧ ∀ θ : ℕ → Form I M ℂ b,
        ClSeq I τ r α β s θ → ∃ c : ℕ → ℂ, ExactSeq I r α β s fun j => θ j - c j • v j)
    {R₁ C₁ : ℝ} (hR₁ : 0 < R₁) {wb : Form I M ℂ b}
    (hwb : ∀ t ≥ 4 * R₁, Cl I τ (Ann r (1 / 4 * t) (8 * t)) wb ∧
      normOn (Ann r (1 / 4 * t) (8 * t)) wb ≤ ENNReal.ofReal (C₁ * t ^ (1 - p)))
    (hmu : ∀ (R' : ℝ) (K' : Form I M ℂ a), R₁ ≤ R' → (∀ u v, R' ≤ u → Cl I τ (Ann r u v) K') →
      (∀ᶠ t in atTop, pair (m t : Form I M ℂ a) K' = 1) → ∃ u₀ ≥ R', ∀ (χ : M → ℝ) (u v : ℝ),
        u₀ ≤ u → u < v → MLocallyLipschitzOn I univ χ → (∀ x, r x ≤ u → χ x = 0) →
          (∀ x, v ≤ r x → χ x = 1) → pair (starWedge o hab χ K') wb ≠ 0) :
    ∃ K : Form I M ℂ a, Core τ r p K True ∧
      ∀ᶠ t in atTop, pair (m t : Form I M ℂ a) K = 1 := by
  have hvb := hvan b hhb
  -- the form `K`
  obtain ⟨K, hK, hKw⟩ := exists_global ho hCr hr hrc hΓ hab hw.closed
  have hK1 : ∀ᶠ t in atTop, pair (m t : Form I M ℂ a) K = 1 := by
    filter_upwards [hw.toFunc.pair_congr hCr hr hKw, eventually_ge_atTop R] with t h1 h2
    rw [h1, hw1 t h2]
  obtain ⟨R₀, hR₀, hKR⟩ := hKw.exists_radius hCr hr
  have hR := hw.pos
  have hKn (t : ℝ) (ht : t ≥ 4 * max R R₀) :
      normOn (Ann r (1 / 4 * t) (8 * t)) K ≤ ENNReal.ofReal (C * t ^ p) := by
    have h1 := le_max_left R R₀
    have h2 := le_max_right R R₀
    rw [normOn_congr (isOpen_Ann r _ _).measurableSet (hKR.mono fun x hx hxt =>
      hx (by linarith [(mem_Ann hxt).1]))]
    exact hw.norm_w t (by linarith)
  have hKcl (u v : ℝ) : Cl I τ (Ann r u v) K := by
    obtain ⟨S, hS, hSr⟩ := hrc v
    exact hK.cl (isOpen_Ann r u v) hS fun x hx => hSr (mem_Ann hx).2
  -- the functional in degree `b`, and the generator
  obtain ⟨R₂, C₂, m', χ, g1, -, g2, g3, g4⟩ := exists_flux (τ := τ) hCr hr hrc ho hab
    (lt_max_of_lt_left hR) hw.nonneg hK.2.1 hK.2.2 hKn
  obtain ⟨u₀, hu₀, hmu'⟩ := hmu R₁ K le_rfl (fun u v _ => hKcl u v) hK1
  have hne : ∀ᶠ t in atTop, pair (m' t : Form I M ℂ b) wb ≠ 0 := by
    filter_upwards [eventually_ge_atTop (max R₂ u₀)] with t ht
    have h1 := (le_max_left _ _).trans ht
    have h2 := (le_max_right _ _).trans ht
    have h3 := g2.pos
    obtain ⟨a1, a2, a3, a4⟩ := g3 t h1
    rw [a4]
    exact hmu' (χ t) (1.2 * t) (2.8 * t) (by linarith) (by linarith) a1 a2 a3
  obtain ⟨R₃, C₃, μ, -, hb⟩ := exists_ends_of_generator hCr hr
    (show 1 - p ≠ 1 from fun h => by linarith) g2 hR₁ hwb hne.frequently h510b
  have hZ (q : ℕ) (h1 : q ≠ a) (h2 : q ≠ b) :=
    Ends.zero (I := I) (τ := τ) (r := r) (n := q) (h510 q h1 h2)
  have hE (q : ℕ) : ∃ (p R C : ℝ) (w : Form I M ℂ q)
      (m : ℝ → LpForm I ℂ q 2 (riemannianVolume I M)), Ends τ r p R C w m ∧ LinearMod r w := by
    rcases eq_or_ne q a with rfl | h1
    · exact ⟨p, R, C, w, m, hw, hKw.linearMod hCr hr hK⟩
    rcases eq_or_ne q b with rfl | h2
    · exact ⟨1 - p, R₃, C₃, μ • wb, m', hb, hb.linearMod (by linarith)⟩
    · obtain ⟨R, C, h3⟩ := hZ q h1 h2
      exact ⟨0, R, C, 0, _, h3, h3.linearMod zero_le_one⟩
  have hE' (q : ℕ) : ∃ (p R C : ℝ) (w : Form I M ℂ q)
      (m : ℝ → LpForm I ℂ q 2 (riemannianVolume I M)), Ends τ r p R C w m :=
    let ⟨p, R, C, w, m, h, _⟩ := hE q
    ⟨p, R, C, w, m, h⟩
  -- the cohomology
  have hKx : ¬Ex K := fun h1 => by
    obtain ⟨t, h2, h3⟩ := (hK1.and (eventually_ge_atTop R)).exists
    exact one_ne_zero (h2.symm.trans (h1.pair_eq_zero (isOpen_Ann r _ _) (hw.coclosed t h3)))
  have f1 (q : ℕ) (hq : q < h) (hqa : q ≠ a) : finrank ℂ (eqPart (I := I) M q τ) = 0 := by
    refine finrank_eqPart_eq_zero fun θ hθ => ?_
    obtain ⟨R, C, h1⟩ := hZ q hqa (hq.trans hhb).ne
    obtain ⟨c, h2, -⟩ := exists_ex_sub hΓ hrΓ hCr hr hrc ho hd hvan hE' hq h1 .zero (.refl 0) hθ
    rwa [smul_zero, sub_zero] at h2
  have hKs (θ : Form I M ℂ a) (hθ : Gl I τ θ) :=
    exists_ex_sub hΓ hrΓ hCr hr hrc ho hd hvan hE' hah hw hK hKw hθ
  have f2 : finrank ℂ (eqPart (I := I) M a τ) = 1 :=
    finrank_eqPart_eq_one hΓ hK hKx fun θ hθ => (hKs θ hθ).imp fun _ => And.left
  have f3 : finrank ℂ (eqPart (I := I) M h τ) = 0 := by
    have h1 := middle_eq hh hchi
    rw [Finset.sum_eq_single a (fun q hq hqa => by rw [f1 q (Finset.mem_range.1 hq) hqa]; simp)
      (fun h2 => absurd (Finset.mem_range.2 hah) h2), f2, hae.neg_one_pow] at h1
    omega
  have f4 (q : ℕ) (hq : h < q) : finrank ℂ (eqPart (I := I) M q τ) = 0 := by
    have := hvan q hq
    exact finrank_zero_of_subsingleton
  refine ⟨K, ⟨hK, hKx, fun q => ?_, ?_, ⟨R, C, w, m, R₀, hw, fun t _ θ _ => hKR.mono
    fun x hx hxR => by rw [hx hxR]⟩, fun q hqa => ?_, hE, fun φ hφ h0 => ?_⟩, hK1⟩
  · rcases eq_or_ne q a with rfl | h1
    · rw [f2, ite_eq_left rfl]
    rw [ite_eq_right h1]
    rcases lt_trichotomy q h with hq | rfl | hq
    exacts [f1 q hq h1, f3, f4 q hq]
  · exact growth_of_annuli hCr hr hrc hp.le (by positivity) hw.nonneg hK hKn
  · rcases eq_or_ne q b with rfl | h2
    · refine ⟨1 - p, R₃, C₃, μ • wb, m', R₂, hb, fun t ht θ hθ => Eventually.of_forall
        fun x _ => ?_⟩
      rw [g4 t ht θ hθ, zero_smul, zero_smul]
    · obtain ⟨R, C, h3⟩ := hZ q hqa h2
      exact ⟨0, h3.endsFor_zero 0⟩
  · -- the coefficient of a form with compact support is zero
    obtain ⟨c, h1, h2⟩ := hKs φ hφ
    have h3 := hw.toFunc.pair_congr hCr hr h0
    obtain ⟨t, h4, h5⟩ := (h2.and h3).exists
    have h6 : c = 0 := by
      rw [← h4, h5, ← zero_smul ℂ (0 : Form I M ℂ a), pair_smul, zero_mul]
    rw [h6, zero_smul, sub_zero] at h1
    refine ⟨0, fun _ => rfl, ?_⟩
    rw [zero_smul, sub_zero]
    exact tame_of_ex hΓ hrΓ hCr hr hrc hE hφ h1 h0

include hΓ hrΓ hCr hr hrc ho hd hvan in
/-- **Theorem 5.2 (b) in one degree**, for all degrees. -/
theorem exists_ball (hh0 : 0 < h) (hE : ∀ q, ∃ (p R C : ℝ) (w : Form I M ℂ q)
      (m : ℝ → LpForm I ℂ q 2 (riemannianVolume I M)), Ends τ r p R C w m)
    {p : ℝ} {K : Form I M ℂ q} (hK : Gl I τ K) (hKe : EndsFor τ r p K) {δ : Prop}
    (hT : ∀ φ : Form I M ℂ q, Gl I τ φ → EqInf φ 0 →
      ∃ c : ℂ, (δ → c = 0) ∧ Tame r (φ - c • K)) :
    ∃ C' s₀ : ℝ, 0 ≤ C' ∧ 0 < s₀ ∧ ∀ s ≥ s₀, ∀ θ : Form I M ℂ q,
      Cl I τ (Ball r (2 * s)) θ → ∃ c c' : ℂ, (δ → c' = 0) ∧
        ‖c‖ₑ ≤ ENNReal.ofReal (C' * s ^ (-p)) * normOn (Ball r (2 * s)) θ ∧
        ‖c'‖ₑ ≤ ENNReal.ofReal C' * normOn (Ball r (2 * s)) θ ∧
        HasPrimitive (Ball r s) (ENNReal.ofReal (C' * s) * normOn (Ball r (2 * s)) θ)
          (θ - (c + c') • K) := by
  obtain ⟨R₁, C₁, w', m', R₃, h', hK'⟩ := hKe
  cases q with
  | zero =>
    have := hvan (2 * h) (by omega)
    obtain ⟨C', s₀, h1, h2, h3⟩ := ball_zero hCr hr hrc h' hK hK' fun φ a1 a2 a3 =>
      ex_of_eqInf ho (j := 2 * h) (by omega) a1 a2 a3
    refine ⟨C', s₀, h1, h2, fun s hs θ hθ => ?_⟩
    obtain ⟨c, h4, h5⟩ := h3 s hs θ hθ
    refine ⟨c, 0, fun _ => rfl, h4, by rw [eNorm_zero]; exact zero_le, ?_⟩
    rw [add_zero]
    exact h5
  | succ n =>
    by_cases hn : n + 1 ≤ finrank ℝ E
    · obtain ⟨p, R, C, w, m, h1⟩ := hE n
      exact ball_succ hΓ hrΓ hCr hr hrc ho hn h1 h' hK hK' hT
    · -- there are no forms of this degree
      have h0 (B : ℝ≥0∞) : ‖(0 : ℂ)‖ₑ ≤ B := by rw [eNorm_zero]; exact zero_le
      refine ⟨0, 1, le_rfl, one_pos, fun s _ θ _ => ⟨0, 0, fun _ => rfl, h0 _, h0 _, ?_⟩⟩
      have h1 : θ - ((0 : ℂ) + 0) • K = 0 := funext fun x =>
        ContinuousAlternatingMap.eq_zero_of_finrank_lt (V := TangentSpace I x)
          (show finrank ℝ (TangentSpace I x) < n + 1 from not_le.1 hn) _
      rw [h1]
      exact hasPrimitive_zero (isOpen_Ball r s) _

include hΓ hrΓ hCr hr hrc ho hd hvan in
/-- **Theorem 5.2 (b)** from `Core`, with one constant for all degrees. If the coefficients from the
core are not zero, then `p = 0`. -/
theorem Core.exists_balls [∀ q, FiniteDimensional ℂ (DeRhamCohomology I M ℂ q ℂ)] (hh0 : 0 < h)
    {p : ℝ} {K : Form I M ℂ a} {δ : Prop} (hc : Core τ r p K δ) (hδ : δ ∨ p = 0) :
    ∃ C s₀ : ℝ, 0 ≤ C ∧ 0 < s₀ ∧
      (∀ s ≥ s₀, normOn (Ball r s) K ≤ ENNReal.ofReal (C * s ^ p)) ∧
      (∀ s ≥ s₀, ∀ θ : Form I M ℂ a, Cl I τ (Ball r (2 * s)) θ → ∃ c : ℂ,
        HasPrimitive (Ball r s) (ENNReal.ofReal (C * s) * normOn (Ball r (2 * s)) θ)
          (θ - c • K) ∧
        ENNReal.ofReal (‖c‖ * s ^ p) ≤ ENNReal.ofReal C * normOn (Ball r (2 * s)) θ) ∧
      ∀ s ≥ s₀, ∀ q ≠ a, ∀ θ : Form I M ℂ q, Cl I τ (Ball r (2 * s)) θ →
        HasPrimitive (Ball r s) (ENNReal.ofReal (C * s) * normOn (Ball r (2 * s)) θ) θ := by
  have hE (q : ℕ) : ∃ (p R C : ℝ) (w : Form I M ℂ q)
      (m : ℝ → LpForm I ℂ q 2 (riemannianVolume I M)), Ends τ r p R C w m :=
    let ⟨p, R, C, w, m, h, _⟩ := hc.linear q
    ⟨p, R, C, w, m, h⟩
  obtain ⟨C₁, s₁, hC₁, hs₁, h1⟩ := hc.growth
  obtain ⟨C₂, s₂, hC₂, hs₂, h2⟩ := exists_ball hΓ hrΓ hCr hr hrc ho hd hvan hh0 hE hc.gl hc.ends
    hc.tame
  -- the other degrees
  have h3 (q : ℕ) : ∃ C s : ℝ, 0 ≤ C ∧ 0 < s ∧ (q ≠ a → ∀ t ≥ s, ∀ θ : Form I M ℂ q,
      Cl I τ (Ball r (2 * t)) θ →
        HasPrimitive (Ball r t) (ENNReal.ofReal (C * t) * normOn (Ball r (2 * t)) θ) θ) := by
    by_cases hq : q = a
    · exact ⟨0, 1, le_rfl, one_pos, fun h => absurd hq h⟩
    obtain ⟨p', h4⟩ := hc.ends_ne q hq
    obtain ⟨C, s, h5, h6, h7⟩ := exists_ball hΓ hrΓ hCr hr hrc ho hd hvan hh0 hE .zero h4
      (δ := True) fun φ hφ h0 => ⟨0, fun _ => rfl, by
        rw [smul_zero, sub_zero]
        exact tame_of_ex hΓ hrΓ hCr hr hrc hc.linear hφ
          (hφ.ex hΓ (by rw [hc.finrank_eq q, ite_eq_right hq])) h0⟩
    refine ⟨C, s, h5, h6, fun _ t ht θ hθ => ?_⟩
    obtain ⟨c, c', -, -, -, h8⟩ := h7 t ht θ hθ
    rwa [smul_zero, sub_zero] at h8
  choose C₃ s₃ hC₃ hs₃ h3 using h3
  set J := Finset.range (finrank ℝ E + 1)
  have hCJ : 0 ≤ ∑ q ∈ J, C₃ q := Finset.sum_nonneg fun q _ => hC₃ q
  have hsJ : 0 ≤ ∑ q ∈ J, s₃ q := Finset.sum_nonneg fun q _ => (hs₃ q).le
  refine ⟨C₁ + 2 * C₂ + ∑ q ∈ J, C₃ q, s₁ + s₂ + ∑ q ∈ J, s₃ q, by positivity, by positivity,
    fun s hs => ?_, fun s hs θ hθ => ?_, fun s hs q hq θ hθ => ?_⟩
  · have hs0 : 0 ≤ s ^ p := Real.rpow_nonneg (by linarith) p
    exact (h1 s (by linarith)).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (by linarith) hs0))
  · have hs0 : 0 < s := by linarith
    have hsp : 0 < s ^ p := Real.rpow_pos_of_pos hs0 p
    obtain ⟨c, c', k1, k2, k3, k4⟩ := h2 s (by linarith) θ hθ
    refine ⟨c + c', k4.mono (isOpen_Ball r s) subset_rfl (mul_le_mul_left
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (by linarith) hs0.le)) _), ?_⟩
    have k5 : ENNReal.ofReal (‖c‖ * s ^ p) ≤ ENNReal.ofReal C₂ * normOn (Ball r (2 * s)) θ := by
      rw [ENNReal.ofReal_mul (norm_nonneg c), ofReal_norm]
      refine (mul_le_mul_left k2 _).trans_eq ?_
      rw [mul_right_comm, ← ENNReal.ofReal_mul (by positivity), mul_assoc, ← Real.rpow_add hs0,
        neg_add_cancel, Real.rpow_zero, mul_one]
    have k6 : ENNReal.ofReal (‖c'‖ * s ^ p) ≤ ENNReal.ofReal C₂ * normOn (Ball r (2 * s)) θ := by
      rcases hδ with h | h
      · rw [k1 h, norm_zero, zero_mul, ENNReal.ofReal_zero]
        exact zero_le
      · rwa [h, Real.rpow_zero, mul_one, ofReal_norm]
    calc ENNReal.ofReal (‖c + c'‖ * s ^ p)
        ≤ ENNReal.ofReal (‖c‖ * s ^ p + ‖c'‖ * s ^ p) := by
          rw [← add_mul]
          exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (norm_add_le c c') hsp.le)
      _ ≤ ENNReal.ofReal (2 * C₂) * normOn (Ball r (2 * s)) θ := by
          rw [ENNReal.ofReal_add (by positivity) (by positivity), two_mul,
            ENNReal.ofReal_add hC₂ hC₂, add_mul]
          exact add_le_add k5 k6
      _ ≤ _ := mul_le_mul_left (ENNReal.ofReal_le_ofReal (by linarith)) _
  · have hs0 : 0 < s := by linarith
    by_cases hqd : q ≤ finrank ℝ E
    · have hqJ : q ∈ J := Finset.mem_range.2 (by omega)
      have k1 := Finset.single_le_sum (fun q _ => hC₃ q) hqJ
      have k2 := Finset.single_le_sum (fun q _ => (hs₃ q).le) hqJ
      exact (h3 q hq s (by linarith) θ hθ).mono (isOpen_Ball r s) subset_rfl (mul_le_mul_left
        (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (by linarith) hs0.le)) _)
    · have h1 : θ = 0 := funext fun x =>
        ContinuousAlternatingMap.eq_zero_of_finrank_lt (V := TangentSpace I x)
          (show finrank ℝ (TangentSpace I x) < q from not_le.1 hqd) _
      rw [h1]
      exact hasPrimitive_zero (isOpen_Ball r s) _

end coarse

end Sen5

end LeanBridge
