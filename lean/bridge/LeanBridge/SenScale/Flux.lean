/-
Context (true and complete): pure mathematics (L² forms on Riemannian manifolds, Hodge theory, in
Lean 4). Nothing here concerns cryptography or security.

Claim 1.6, part 4: the functional `μ_*` of (e:mu2) in the paper on Sen's conjecture. For a closed
form `K` on `M` of degree `a` and a cut-off function `χ`, equal to 0 for small and to 1 for large
`r`, it is `θ ↦ ∫ dχ ∧ K ∧ θ`, which is written here `∫ ⟨*(dχ ∧ K), θ⟩` (up to a sign and a
conjugation).

* `starWedge`: the form `*(dχ ∧ K)`.
* `pair_eq_of_starWedge`: the value of the functional does not depend on `χ`.
* `exists_flux`: the functional satisfies `Func`, and it vanishes on the forms that are closed on a
  ball.
-/
import LeanBridge.SenScale.Infinity
import LeanCore.SenMain

open Set Filter MeasureTheory Module Bundle
open ContinuousAlternatingMap (oneWedge)
open scoped Manifold Topology ENNReal NNReal

local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace LeanBridge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [MeasurableSpace M] [BorelSpace M]
  [IsManifold I ∞ M] [BoundarylessManifold I M] [SecondCountableTopology M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)] {a b : ℕ}

namespace Sen5

variable {o : ∀ x : M, Orientation ℝ (TangentSpace I x) (Fin (finrank ℝ E))}
  {hab : b + (a + 1) = finrank ℝ E} {χ χ' : M → ℝ} {K : Form I M ℂ a}

/-- The form `*(dχ ∧ K)`. -/
noncomputable def starWedge (o : ∀ x : M, Orientation ℝ (TangentSpace I x) (Fin (finrank ℝ E)))
    (hab : b + (a + 1) = finrank ℝ E) (χ : M → ℝ) (K : Form I M ℂ a) : Form I M ℂ b :=
  formStar o hab fun x => oneWedge (mvfderiv I χ x) (K x)

theorem starWedge_eq_zero {x : M} (h : mvfderiv I χ x = 0) : starWedge o hab χ K x = 0 := by
  refine (formStar_eq_zero_iff hab x).2 ?_
  rw [h]
  ext
  simp

theorem formNorm_starWedge_le (x : M) :
    formNorm (starWedge o hab χ K x) ≤ ‖mvfderiv I χ x‖ * formNorm (K x) :=
  (formNorm_formStar hab x).trans_le (formNorm_oneWedge_le ℝ _ _)

/-- `*(dχ ∧ K)` is in `L²` if `dχ` has compact support. -/
theorem memLpForm_starWedge (ho : IsOrientationOn I o univ) (hχ : MLocallyLipschitzOn I univ χ)
    (hK : LocMemLpFormOn I K 2 (riemannianVolume I M) univ) {S : Set M} (hS : IsCompact S)
    (hχS : ∀ x ∉ S, mvfderiv I χ x = 0) :
    MemLpForm I (starWedge o hab χ K) 2 (riemannianVolume I M) :=
  ((hK.oneWedge_mvfderiv hχ isOpen_univ).formStar ho hab).memLpForm hS (subset_univ S)
    (Eventually.of_forall fun x hx => starWedge_eq_zero (hχS x hx))

/-- `d(χ K) = dχ ∧ K` for a closed form `K`. -/
theorem mhasWeakExtDeriv_smul (hχ : MLocallyLipschitzOn I univ χ)
    (hK : MHasWeakExtDeriv I univ K (0 : Form I M ℂ (a + 1))) :
    MHasWeakExtDeriv I univ (fun x => χ x • K x) fun x => oneWedge (mvfderiv I χ x) (K x) :=
  (hK.lipschitz_smul hχ).congr (fun _ _ => rfl) fun x _ => by
    rw [Pi.zero_apply, smul_zero, add_zero]

/-- `* *(dχ ∧ K) = ± dχ ∧ K`. -/
theorem formStar_starWedge_ae {φ : LpForm I ℂ b 2 (riemannianVolume I M)}
    (hd : a + 1 + b = finrank ℝ E)
    (hφ : ∀ᵐ x ∂riemannianVolume I M, φ x = starWedge o hab χ K x) :
    ∀ᵐ x ∂riemannianVolume I M, (-1 : ℝ) ^ ((a + 1) * b) • oneWedge (mvfderiv I χ x) (K x) =
      formStar o hd φ x := hφ.mono fun x hx => by
  rw [formStar, hx]
  exact (formStar_formStar (o := o) (ω := fun x => oneWedge (mvfderiv I χ x) (K x)) hab hd x).symm

/-- `*(dχ ∧ K)` is coclosed, if `K` is closed. -/
theorem mem_compactCoclosed_of_starWedge (ho : IsOrientationOn I o univ)
    (hχ : MLocallyLipschitzOn I univ χ) (hK : MHasWeakExtDeriv I univ K (0 : Form I M ℂ (a + 1)))
    {φ : LpForm I ℂ b 2 (riemannianVolume I M)}
    (hφ : ∀ᵐ x ∂riemannianVolume I M, φ x = starWedge o hab χ K x) {U : Set M} (hU : IsOpen U)
    (hφU : φ ∈ LpForm.compactlySupportedIn I ℂ b 2 (riemannianVolume I M) U ℂ) :
    φ ∈ LpForm.compactCoclosed I ℂ (riemannianVolume I M) U ℂ b := by
  have hd : a + 1 + b = finrank ℝ E := by omega
  have hμ := isLocallyHaarOn_riemannianVolume (I := I) (M := M)
  refine (LpForm.mem_compactCoclosed_iff_formStar (ho.mono (subset_univ U) hU) hd).2 ⟨hφU, ?_⟩
  have h1 := (mhasWeakExtDeriv_smul hχ hK).weak_dd.const_smul ((-1 : ℝ) ^ ((a + 1) * b))
  exact (h1.congr_ae hμ subset_rfl ((formStar_starWedge_ae hd hφ).mono fun x hx _ => hx)
    (Eventually.of_forall fun x _ => smul_zero _)).mono (subset_univ U) hU

/-- **The functional does not depend on the cut-off function**: if `χ` and `χ'` are equal outside a
compact subset of `U`, then `*(dχ ∧ K)` and `*(dχ' ∧ K)` have the same pairing with the closed forms
on `U`. -/
theorem pair_eq_of_starWedge (ho : IsOrientationOn I o univ) (hχ : MLocallyLipschitzOn I univ χ)
    (hχ' : MLocallyLipschitzOn I univ χ')
    (hK : LocMemLpFormOn I K 2 (riemannianVolume I M) univ)
    (hK' : MHasWeakExtDeriv I univ K (0 : Form I M ℂ (a + 1)))
    {φ φ' : LpForm I ℂ b 2 (riemannianVolume I M)}
    (hφ : ∀ᵐ x ∂riemannianVolume I M, φ x = starWedge o hab χ K x)
    (hφ' : ∀ᵐ x ∂riemannianVolume I M, φ' x = starWedge o hab χ' K x) {U : Set M} (hU : IsOpen U)
    (hφU : φ ∈ LpForm.compactlySupportedIn I ℂ b 2 (riemannianVolume I M) U ℂ)
    (hφU' : φ' ∈ LpForm.compactlySupportedIn I ℂ b 2 (riemannianVolume I M) U ℂ) {S : Set M}
    (hS : IsCompact S) (hSU : S ⊆ U) (hχχ : ∀ x ∉ S, χ x = χ' x) {θ : Form I M ℂ b}
    (hθ : LocMemLpFormOn I θ 2 (riemannianVolume I M) U)
    (hθ' : MHasWeakExtDeriv I U θ (0 : Form I M ℂ (b + 1))) :
    pair (φ : Form I M ℂ b) θ = pair (φ' : Form I M ℂ b) θ := by
  have hd : a + 1 + b = finrank ℝ E := by omega
  have hμ := isLocallyHaarOn_riemannianVolume (I := I) (M := M)
  have h1 : φ - φ' ∈ LpForm.compactCoexact I ℂ b (riemannianVolume I M) U ℂ := by
    refine (LpForm.mem_compactCoexact_iff_formStar (ho.mono (subset_univ U) hU) hd).2
      ⟨Submodule.sub_mem _ hφU hφU', fun x => (-1 : ℝ) ^ ((a + 1) * b) • (χ x • K x - χ' x • K x),
        ?_, ?_, S, hS, hSU, Eventually.of_forall fun x hx => ?_⟩
    · refine ((((mhasWeakExtDeriv_smul hχ hK').sub (mhasWeakExtDeriv_smul hχ' hK')).const_smul
        ((-1 : ℝ) ^ ((a + 1) * b))).congr_ae hμ subset_rfl (Eventually.of_forall fun _ _ => rfl)
          ?_).mono (subset_univ U) hU
      filter_upwards [formStar_starWedge_ae hd hφ, formStar_starWedge_ae hd hφ',
        LpForm.coeFn_sub φ φ'] with x a1 a2 a3 _
      rw [smul_sub, a1, a2, formStar, formStar, formStar, a3]
      have : Fact (finrank ℝ (TangentSpace I x) = finrank ℝ E) := ⟨rfl⟩
      exact (hodgeStar_sub (o x) hd _ _).symm
    · exact (((hK.smul hχ.continuousOn).sub (hK.smul hχ'.continuousOn)).const_smul _).mono
        (subset_univ U)
    · beta_reduce
      rw [hχχ x hx, sub_self, smul_zero]
  have h2 := (LpForm.mem_compactCoexact_iff_forall_closed hμ hU
    (LpForm.compactCoexact_le hμ b h1)).1 h1 θ hθ hθ'
  have h3 : pair ((φ - φ' : LpForm I ℂ b 2 (riemannianVolume I M)) : Form I M ℂ b) θ = 0 := by
    rw [pair_eq_conj, h2, map_zero]
  have h4 : pair ((φ - φ' : LpForm I ℂ b 2 (riemannianVolume I M)) : Form I M ℂ b) θ =
      pair (φ : Form I M ℂ b) θ - pair (φ' : Form I M ℂ b) θ := by
    rw [pair, pair, pair, ← integral_sub (integrable_pair hφU hθ) (integrable_pair hφU' hθ)]
    refine integral_congr_ae ((LpForm.coeFn_sub φ φ').mono fun x hx => ?_)
    beta_reduce
    rw [hx, formInner_sub_left]
  rw [h4] at h3
  exact sub_eq_zero.1 h3

section flux

variable [IsRiemannianManifold I M] {Γ : Type*} [Group Γ] [MulAction Γ M]
  {τ : Γ →* (ℂ →L[ℂ] ℂ)} {r : M → ℝ} {Cr : ℝ} (hCr : 0 ≤ Cr)
  (hr : ∀ x y, |r x - r y| ≤ Cr * (1 + dist x y))
  (hrc : ∀ R, ∃ S, IsCompact S ∧ {x | r x < R} ⊆ S)

include hCr hr hrc in
/-- The points where `r` is between `u` and `v` are in a compact subset of a larger annulus. -/
theorem exists_isCompact_Ann {u v u' v' : ℝ} (hu : u' + 4 * Cr < u) (hv : v + 4 * Cr < v') :
    ∃ S, IsCompact S ∧ S ⊆ Ann r u' v' ∧ {x | u ≤ r x ∧ r x ≤ v} ⊆ S := by
  obtain ⟨S₀, h1, h2⟩ := hrc (v + 1)
  refine ⟨closure {x | u ≤ r x ∧ r x ≤ v}, h1.of_isClosed_subset isClosed_closure
    (closure_minimal (fun x hx => h2 (show r x < v + 1 by linarith [hx.2])) h1.isClosed),
      fun x hx => ?_, subset_closure⟩
  obtain ⟨y, h3, h4⟩ := (mem_closure_iff_frequently.1 hx).and_eventually
    (eventually_near hCr hr x) |>.exists
  rw [abs_le] at h4
  exact mem_Ann_of_near hCr hr (by linarith [h3.1, h4.2]) (by linarith [h3.2, h4.1])

include hCr hr hrc in
/-- As `exists_isCompact_Ann`, for a ball. -/
theorem exists_isCompact_Ball {v v' : ℝ} (hv : v + 4 * Cr < v') :
    ∃ S, IsCompact S ∧ S ⊆ LeanCore.Sen.Ball r v' ∧ {x | r x ≤ v} ⊆ S := by
  obtain ⟨S₀, h1, h2⟩ := hrc (v + 1)
  refine ⟨closure {x | r x ≤ v}, h1.of_isClosed_subset isClosed_closure
    (closure_minimal (fun x hx => h2 (show r x < v + 1 by
      have : r x ≤ v := hx
      linarith)) h1.isClosed), fun x hx => ?_, subset_closure⟩
  obtain ⟨y, h3, h4⟩ := (mem_closure_iff_frequently.1 hx).and_eventually
    (eventually_near hCr hr x) |>.exists
  have h3 : r y ≤ v := h3
  refine mem_interior_iff_mem_nhds.2 ?_
  filter_upwards [eventually_near hCr hr x] with z hz
  rw [abs_le] at h4 hz
  exact show r z < v' by linarith [h4.1, hz.2]

include hCr hr hrc in
/-- **The functional `μ_*`** of (e:mu2). `K` is a closed form on `M` with norm `≤ C t^p` on the
annuli. For every large `t` there is a cut-off function `χ t` which changes between `1.2 t` and
`2.8 t`, and `m t = *(dχ_t ∧ K)`. The functional has the exponent `1 - p`, and it is zero on the
forms that are closed on the whole ball. -/
theorem exists_flux (ho : IsOrientationOn I o univ) (hab : b + (a + 1) = finrank ℝ E) {p R C : ℝ}
    (hR : 0 < R) (hC : 0 ≤ C) (hK : LocMemLpFormOn I K 2 (riemannianVolume I M) univ)
    (hK' : MHasWeakExtDeriv I univ K (0 : Form I M ℂ (a + 1)))
    (hKn : ∀ t ≥ 4 * R, normOn (Ann r (1 / 4 * t) (8 * t)) K ≤ ENNReal.ofReal (C * t ^ p)) :
    ∃ (R' C' : ℝ) (m : ℝ → LpForm I ℂ b 2 (riemannianVolume I M)) (χ : ℝ → M → ℝ), 4 * R ≤ R' ∧
      200 * Cr ≤ R' ∧ Func τ r (1 - p) R' C' m ∧
      (∀ t ≥ R', MLocallyLipschitzOn I univ (χ t) ∧ (∀ x, r x ≤ 1.2 * t → χ t x = 0) ∧
        (∀ x, 2.8 * t ≤ r x → χ t x = 1) ∧
        ∀ θ : Form I M ℂ b, pair (m t : Form I M ℂ b) θ = pair (starWedge o hab (χ t) K) θ) ∧
      ∀ t ≥ R', ∀ θ : Form I M ℂ b, Cl I τ (LeanCore.Sen.Ball r (3 * t)) θ →
        pair (m t : Form I M ℂ b) θ = 0 := by
  set R' := max (4 * R) (200 * Cr)
  have hR1 : 4 * R ≤ R' := le_max_left _ _
  have hR2 : 200 * Cr ≤ R' := le_max_right _ _
  have h0 : 0 < R' := by linarith
  -- the cut-off functions
  have hex (t : ℝ) : ∃ χ : M → ℝ, R' ≤ t → MLocallyLipschitzOn I univ χ ∧
      (∀ x, χ x ∈ Icc (0 : ℝ) 1) ∧ (∀ x, r x ≤ 1.2 * t → χ x = 0) ∧
      (∀ x, 2.8 * t ≤ r x → χ x = 1) ∧ ∀ x, ‖mvfderiv I χ x‖ ≤ Cr / t := by
    by_cases ht : R' ≤ t
    · obtain ⟨χ, c1, c2, c3, c4, c5⟩ := exists_cutoff_of_coarse (I := I) hCr hr
        (a := 1.2 * t) (b := 2.8 * t) (by linarith)
      exact ⟨χ, fun _ => ⟨c1, c2, c3, c4, fun x => (c5 x).trans
        (div_le_div_of_nonneg_left hCr (by linarith) (by linarith))⟩⟩
    · exact ⟨0, fun h => absurd h ht⟩
  choose χ hχ using hex
  have hder (t : ℝ) (ht : R' ≤ t) (x : M) (hx : ¬(1.2 * t ≤ r x ∧ r x ≤ 2.8 * t)) :
      mvfderiv I (χ t) x = 0 := by
    obtain ⟨-, c2, c3, c4, -⟩ := hχ t ht
    rcases lt_or_ge (r x) (1.2 * t) with h | h
    · exact IsLocalExtr.mvfderiv_eq_zero (Or.inl (Eventually.of_forall fun y => by
        rw [c3 x h.le]; exact (c2 y).1))
    · have h' : 2.8 * t ≤ r x := (not_le.1 fun h' => hx ⟨h, h'⟩).le
      exact IsLocalExtr.mvfderiv_eq_zero (Or.inr (Eventually.of_forall fun y => by
        rw [c4 x h']; exact (c2 y).2))
  have hcpt (t : ℝ) (ht : R' ≤ t) : ∃ S, IsCompact S ∧ S ⊆ Ann r t (3 * t) ∧
      {x | 1.2 * t ≤ r x ∧ r x ≤ 2.8 * t} ⊆ S :=
    exists_isCompact_Ann hCr hr hrc (by linarith) (by linarith)
  have hmem (t : ℝ) (ht : R' ≤ t) :
      MemLpForm I (starWedge o hab (χ t) K) 2 (riemannianVolume I M) := by
    obtain ⟨S, h1, -, h3⟩ := hcpt t ht
    exact memLpForm_starWedge ho (hχ t ht).1 hK h1 fun x hx => hder t ht x fun h => hx (h3 h)
  classical
  let m : ℝ → LpForm I ℂ b 2 (riemannianVolume I M) := fun t =>
    if ht : R' ≤ t then (hmem t ht).toLp else 0
  have hm (t : ℝ) (ht : R' ≤ t) :
      ∀ᵐ x ∂riemannianVolume I M, m t x = starWedge o hab (χ t) K x := by
    have h1 : m t = (hmem t ht).toLp := dite_eq_left ht
    rw [h1]
    exact LpForm.coeFn_toLp (hmem t ht)
  have hsupp (t : ℝ) (ht : R' ≤ t) :
      m t ∈ LpForm.compactlySupportedIn I ℂ b 2 (riemannianVolume I M) (Ann r t (3 * t)) ℂ := by
    obtain ⟨S, h1, h2, h3⟩ := hcpt t ht
    exact ⟨S, h1, h2, (hm t ht).mono fun x hx hxS =>
      hx.trans (starWedge_eq_zero (hder t ht x fun h => hxS (h3 h)))⟩
  have hpair (t : ℝ) (ht : R' ≤ t) (θ : Form I M ℂ b) :
      pair (m t : Form I M ℂ b) θ = pair (starWedge o hab (χ t) K) θ :=
    integral_congr_ae ((hm t ht).mono fun x hx => congrArg (formInner ℂ · (θ x)) hx)
  refine ⟨R', Cr * C, m, χ, hR1, hR2, ⟨h0, by positivity, fun t ht =>
    mem_compactCoclosed_of_starWedge ho (hχ t ht).1 hK' (hm t ht) (isOpen_Ann r _ _) (hsupp t ht),
      fun t ht => ?_, fun t ht t' ht' u v hu hu' hv hv' θ hθ => ?_⟩,
        fun t ht => ⟨(hχ t ht).1, (hχ t ht).2.2.1, (hχ t ht).2.2.2.1, hpair t ht⟩,
          fun t ht θ hθ => ?_⟩
  · -- the norm of `*(dχ ∧ K)`
    have ht0 : 0 < t := by linarith
    have h1 : ENNReal.ofReal ‖m t‖ ≤ ENNReal.ofReal (Cr * C * t ^ (-(1 - p))) := by
      have h2 : m t = (hmem t ht).toLp := dite_eq_left ht
      rw [h2, LpForm.norm_toLp,
        ENNReal.ofReal_toReal (hmem t ht).memLp_formNorm.eLpNorm_lt_top.ne]
      have h3 : eLpNorm (fun x => formNorm (starWedge o hab (χ t) K x)) 2 (riemannianVolume I M) =
          normOn (Ann r t (3 * t)) (starWedge o hab (χ t) K) := by
        have h4 := LeanCore.N2_univ_eq (μ := riemannianVolume I M)
          (isOpen_Ann r t (3 * t)).measurableSet
          (f := fun x => formNorm (starWedge o hab (χ t) K x)) fun x hx => by
            obtain ⟨S, -, h2, h3⟩ := hcpt t ht
            rw [starWedge_eq_zero (hder t ht x fun h => hx (h2 (h3 h))), formNorm_zero]
        rw [LeanCore.N2, Measure.restrict_univ] at h4
        exact h4
      rw [h3]
      refine (LeanCore.N2_le_of_bound (c := Cr / t) (g := fun x => formNorm (K x))
        ((hmem t ht).aestronglyMeasurable.formNorm ℂ).restrict (Eventually.of_forall fun x => ?_)
          ).trans ?_
      · rw [Real.norm_of_nonneg (formNorm_nonneg _), Real.norm_of_nonneg (formNorm_nonneg _)]
        exact (formNorm_starWedge_le x).trans
          (mul_le_mul_of_nonneg_right ((hχ t ht).2.2.2.2 x) (formNorm_nonneg _))
      · refine (mul_le_mul_right ((normOn_mono (Ann_mono r (by linarith) (by linarith)) K).trans
          (hKn t (hR1.trans ht))) _).trans_eq ?_
        rw [← ENNReal.ofReal_mul (by positivity), neg_sub, Real.rpow_sub_one ht0.ne']
        congr 1
        ring
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h1
  · -- the value does not depend on `t`
    obtain ⟨S, h1, h2, h3⟩ := exists_isCompact_Ann hCr hr hrc (u := 1.2 * min t t')
      (v := 2.8 * max t t') (u' := u) (v' := v)
      (by have := le_min ht ht'; linarith [le_min hu hu'])
      (by have := ht.trans (le_max_left t t'); linarith [max_le (α := ℝ) (a := t) (b := t')
            (c := v / 3) (by linarith) (by linarith)])
    refine pair_eq_of_starWedge ho (hχ t ht).1 (hχ t' ht').1 hK hK' (hm t ht) (hm t' ht')
      (isOpen_Ann r u v) (LpForm.compactlySupportedIn_mono (Ann_mono r hu hv) (hsupp t ht))
        (LpForm.compactlySupportedIn_mono (Ann_mono r hu' hv') (hsupp t' ht')) h1 h2
          (fun x hx => ?_) hθ.locMem hθ.2.2
    rcases lt_or_ge (r x) (1.2 * min t t') with h | h
    · rw [(hχ t ht).2.2.1 x (by linarith [min_le_left t t']),
        (hχ t' ht').2.2.1 x (by linarith [min_le_right t t'])]
    · have h' : 2.8 * max t t' < r x := not_le.1 fun h' => hx (h3 ⟨h, h'⟩)
      rw [(hχ t ht).2.2.2.1 x (by linarith [le_max_left t t']),
        (hχ t' ht').2.2.2.1 x (by linarith [le_max_right t t'])]
  · -- on a ball `χ` may be replaced by the constant 1
    have h0' : Ann r t (3 * t) ⊆ LeanCore.Sen.Ball r (3 * t) := by
      rw [Ann, LeanCore.Sen.Ball]
      exact interior_mono fun x hx => hx.2
    obtain ⟨S, h1, h2, h3⟩ := exists_isCompact_Ball hCr hr hrc (v := 2.8 * t) (v' := 3 * t)
      (by linarith)
    have h4 := pair_eq_of_starWedge ho (hχ t ht).1 (.const 1) hK hK' (hm t ht)
      (φ' := 0) (χ' := fun _ => (1 : ℝ)) (LpForm.coeFn_zero.mono fun x hx => hx.trans
        (starWedge_eq_zero (IsLocalExtr.mvfderiv_eq_zero
          (Or.inl (Eventually.of_forall fun _ => le_rfl)))).symm) hθ.isOpen
      (LpForm.compactlySupportedIn_mono h0' (hsupp t ht))
      (Submodule.zero_mem _) h1 h2 (fun x hx => (hχ t ht).2.2.2.1 x
        (not_le.1 fun h => hx (h3 h)).le) hθ.locMem hθ.2.2
    have h5 := LpForm.coeFn_zero (I := I) (F := ℂ) (n := b) (p := 2) (μ := riemannianVolume I M)
    rw [h4, pair]
    refine integral_eq_zero_of_ae (h5.mono fun x hx => ?_)
    beta_reduce
    rw [hx, formInner_zero_left, Pi.zero_apply]

end flux

end Sen5

end LeanBridge
