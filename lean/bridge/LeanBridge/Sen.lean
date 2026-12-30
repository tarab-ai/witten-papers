/-
Context (true and complete): pure mathematics (L² forms on Riemannian manifolds, Hodge theory, in Lean 4).
Nothing here concerns cryptography or security.

Claim 1.5: Sen's conjecture (Theorem 1.1 of the paper) from Theorem 5.2 (b), for the differential forms of a
Riemannian manifold. All rules of calculus, de Rham's theorems on complete manifolds, the cut-off functions of
Lemma 5.12 and Poincaré duality come from the library; none of them is an assumption.
-/
import LeanBridge.Harmonic
import LeanBridge.SenSetting

open Set Filter MeasureTheory Module Bundle
open scoped Manifold Topology ENNReal NNReal

local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace LeanBridge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}

/-! ### Sums and multiples of harmonic forms -/

section harmonic

variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [MeasurableSpace M] [BorelSpace M]
  [IsManifold I ∞ M] [BoundarylessManifold I M] [SecondCountableTopology M] [T2Space M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {n : ℕ}

theorem isL2Harmonic_zero : IsL2Harmonic (0 : Form I M F n) := by
  refine ⟨.zero, fun x => ?_, .zero⟩
  rcases n with _ | n
  · change mcodiff I (mextDeriv I (0 : Form I M F 0)) x = 0
    rw [show mextDeriv I (0 : Form I M F 0) = 0 from funext fun x => mextDeriv_zero]
    exact mcodiff_zero x
  · change mextDeriv I (mcodiff I (0 : Form I M F (n + 1))) x +
      mcodiff I (mextDeriv I (0 : Form I M F (n + 1))) x = 0
    rw [show mextDeriv I (0 : Form I M F (n + 1)) = 0 from funext fun x => mextDeriv_zero,
      show mcodiff I (0 : Form I M F (n + 1)) = 0 from funext fun x => mcodiff_zero x]
    exact (congrArg₂ (· + ·) mextDeriv_zero (mcodiff_zero x)).trans (add_zero 0)

theorem IsL2Harmonic.add (hg : IsContDiffMetric I M ∞) {ω ω' : Form I M F n} (h : IsL2Harmonic ω)
    (h' : IsL2Harmonic ω') : IsL2Harmonic (ω + ω') := by
  have hg1 : IsContDiffMetric I M 1 := hg.of_le (by simp)
  have d1 : ∀ {k : ℕ} {α β : Form I M F k}, ContMDiffFormOn I ∞ α univ → ContMDiffFormOn I ∞ β univ →
      mextDeriv I (α + β) = mextDeriv I α + mextDeriv I β := fun hα hβ => funext fun x =>
    mextDeriv_add (hα.mdifferentiableFormAt isOpen_univ (by simp) (mem_univ x))
      (hβ.mdifferentiableFormAt isOpen_univ (by simp) (mem_univ x))
  have d2 : ∀ {k : ℕ} {α β : Form I M F (k + 1)}, ContMDiffFormOn I ∞ α univ →
      ContMDiffFormOn I ∞ β univ → mcodiff I (α + β) = mcodiff I α + mcodiff I β := fun hα hβ =>
    funext fun x => (hα.of_le (by simp)).mcodiff_add (hβ.of_le (by simp)) isOpen_univ hg1 (mem_univ x)
  have s1 : ∀ {k : ℕ} {α : Form I M F k}, ContMDiffFormOn I ∞ α univ →
      ContMDiffFormOn I ∞ (mextDeriv I α) univ := fun hα => hα.mextDeriv isOpen_univ (by simp)
  have s2 : ∀ {k : ℕ} {α : Form I M F (k + 1)}, ContMDiffFormOn I ∞ α univ →
      ContMDiffFormOn I ∞ (mcodiff I α) univ := fun hα =>
    hα.mcodiff isOpen_univ hg (r := ∞) (by simp) le_rfl
  refine ⟨h.smooth.add h'.smooth, fun x => ?_, h.memLp.add h'.memLp⟩
  have e1 := h.laplace_eq_zero x
  have e2 := h'.laplace_eq_zero x
  rcases n with _ | n
  · change mcodiff I (mextDeriv I (ω + ω')) x = 0
    rw [d1 h.smooth h'.smooth, d2 (s1 h.smooth) (s1 h'.smooth)]
    exact (congrArg₂ (· + ·) e1 e2).trans (add_zero 0)
  · change (mextDeriv I (mcodiff I (ω + ω')) + mcodiff I (mextDeriv I (ω + ω'))) x = 0
    rw [d1 h.smooth h'.smooth, d2 h.smooth h'.smooth, d2 (s1 h.smooth) (s1 h'.smooth),
      d1 (s2 h.smooth) (s2 h'.smooth), add_add_add_comm]
    exact (congrArg₂ (· + ·) e1 e2).trans (add_zero 0)

theorem IsL2Harmonic.const_smul {𝕜 : Type*} [RCLike 𝕜] [InnerProductSpace 𝕜 F] [IsScalarTower ℝ 𝕜 F]
    (c : 𝕜) {ω : Form I M F n} (h : IsL2Harmonic ω) : IsL2Harmonic (c • ω) := by
  refine ⟨h.smooth.const_smul c, fun x => ?_, h.memLp.const_smul c⟩
  have d1 : ∀ {k : ℕ} (α : Form I M F k), mextDeriv I (c • α) = c • mextDeriv I α := fun α =>
    funext fun x => mextDeriv_const_smul c
  have d2 : ∀ {k : ℕ} (α : Form I M F (k + 1)), mcodiff I (c • α) = c • mcodiff I α := fun α =>
    funext fun x => mcodiff_const_smul c α x
  have e1 := h.laplace_eq_zero x
  rcases n with _ | n
  · change mcodiff I (mextDeriv I (c • ω)) x = 0
    rw [d1, d2]
    exact (congrArg (c • ·) e1).trans (smul_zero c)
  · change (mextDeriv I (mcodiff I (c • ω)) + mcodiff I (mextDeriv I (c • ω))) x = 0
    rw [d1, d2, d1, d2, ← smul_add]
    exact (congrArg (c • ·) e1).trans (smul_zero c)

end harmonic

/-! ### The statement -/

section sen

variable {M : Type*} [MetricSpace M] [ChartedSpace H M] [MeasurableSpace M] [BorelSpace M]
  [IsManifold I ∞ M] [BoundarylessManifold I M] [SecondCountableTopology M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]

/-- The character `ζ ↦ ζ^l` of the group of the `k`-th roots of unity. -/
noncomputable def character (k : ℕ) (l : ℤ) : rootsOfUnity k ℂ →* ℂ :=
  (Units.coeHom ℂ).comp ((zpowGroupHom l).comp (rootsOfUnity k ℂ).subtype)

variable (I M) in
/-- **The space `ℋ^q_{k,l}`** of the square-integrable harmonic forms `ω` of degree `q` with
`ζ^* ω = ζ^l ω` for the `k`-th roots of unity `ζ`, which act on `M`: `ω` is smooth, `Δω = 0`,
`∫ |ω|² < ∞`. -/
noncomputable def senSpace [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    (hg : IsContDiffMetric I M ∞) (k : ℕ) (l : ℤ) [MulAction (rootsOfUnity k ℂ) M]
    (q : ℕ) : Submodule ℂ (Form I M ℂ q) where
  carrier := {ω | IsL2Harmonic ω ∧
    IsEquivariantFormOn I (scalarRepresentation ℂ (character k l)) ω univ}
  zero_mem' := ⟨isL2Harmonic_zero, fun γ x _ =>
    congrFun (map_zero (twistedPullbackₗ I q (scalarRepresentation ℂ (character k l)) γ)) x⟩
  add_mem' h h' := ⟨h.1.add hg h'.1, fun γ x hx => by
    rw [twistedPullback_add, Pi.add_apply, Pi.add_apply, h.2 γ x hx, h'.2 γ x hx]⟩
  smul_mem' c _ h := ⟨h.1.const_smul c, fun γ x hx => by
    rw [twistedPullback_smul, Pi.smul_apply, Pi.smul_apply, h.2 γ x hx]⟩

/-- **Theorem 5.2 (b) of the paper**, the only analytic assumption: `g = gcd(k,l)`, `a = 2 (k - g)`,
`d = 3 (g - 1)`, and `M(s)` is the interior of `{r < s}`. The forms `θ` are equivariant; for the primitives
this is not asked. -/
structure Thm52 [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)] (r : M → ℝ) (k : ℕ)
    (l : ℤ) [MulAction (rootsOfUnity k ℂ) M]
    (K : Form I M ℂ (LeanCore.Sen.aNum k l)) (C s₀ : ℝ) : Prop where
  equivariant : IsEquivariantFormOn I (scalarRepresentation ℂ (character k l)) K univ
  closed : MHasWeakExtDeriv I univ K (0 : Form I M ℂ (LeanCore.Sen.aNum k l + 1))
  notExact : ¬ IsExactOn univ K
  norm_le : ∀ s ≥ s₀, normOn (LeanCore.Sen.Ball r s) K ≤
    ENNReal.ofReal (C * s ^ ((LeanCore.Sen.dNum k l : ℝ) / 2))
  /-- closed forms of degree `a` on `M(2s)` are `de + cK` on `M(s)` -/
  decomp : ∀ s ≥ s₀, ∀ θ : Form I M ℂ (LeanCore.Sen.aNum k l),
    IsEquivariantFormOn I (scalarRepresentation ℂ (character k l)) θ (LeanCore.Sen.Ball r (2 * s)) →
    InL2 (LeanCore.Sen.Ball r (2 * s)) θ →
    MHasWeakExtDeriv I (LeanCore.Sen.Ball r (2 * s)) θ (0 : Form I M ℂ (LeanCore.Sen.aNum k l + 1)) →
    ∃ c : ℂ, HasPrimitive (LeanCore.Sen.Ball r s)
        (ENNReal.ofReal (C * s) * normOn (LeanCore.Sen.Ball r (2 * s)) θ) (θ - c • K) ∧
      ENNReal.ofReal (‖c‖ * s ^ ((LeanCore.Sen.dNum k l : ℝ) / 2)) ≤
        ENNReal.ofReal C * normOn (LeanCore.Sen.Ball r (2 * s)) θ
  /-- closed forms of the other degrees on `M(2s)` are `de` on `M(s)` -/
  decomp_ne : ∀ s ≥ s₀, ∀ q ≠ LeanCore.Sen.aNum k l, ∀ θ : Form I M ℂ q,
    IsEquivariantFormOn I (scalarRepresentation ℂ (character k l)) θ (LeanCore.Sen.Ball r (2 * s)) →
    InL2 (LeanCore.Sen.Ball r (2 * s)) θ →
    MHasWeakExtDeriv I (LeanCore.Sen.Ball r (2 * s)) θ (0 : Form I M ℂ (q + 1)) →
    HasPrimitive (LeanCore.Sen.Ball r s)
      (ENNReal.ofReal (C * s) * normOn (LeanCore.Sen.Ball r (2 * s)) θ) θ
  compact : Int.gcd k l = 1 → ∃ S : Set M, IsCompact S ∧ ∀ᵐ x ∂riemannianVolume I M, x ∉ S → K x = 0

/-! ### The proof -/

section proof

variable [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)] {k : ℕ} {l : ℤ}
  [MulAction (rootsOfUnity k ℂ) M] [ContMDiffConstSMul I ∞ (rootsOfUnity k ℂ) M]
  [Fintype (rootsOfUnity k ℂ)] {L : MeasurableFrame I M} {r : M → ℝ}

omit [Fintype (rootsOfUnity k ℂ)] in
theorem isIsometricAction_character [NeZero k] (hΓ : ∀ (ζ : rootsOfUnity k ℂ) (x : M)
      (v : TangentSpace I x), ‖mfderiv I I (fun y : M => ζ • y) x v‖ = ‖v‖) :
    IsIsometricAction I (riemannianVolume I M) (scalarRepresentation ℂ (character k l)) :=
  .of_riemannianVolume hΓ fun ζ a => by
    have h1 : ‖((ζ : ℂˣ) : ℂ)‖ = 1 := Complex.norm_eq_one_of_mem_rootsOfUnity ζ.2
    have h2 : character k l ζ = ((ζ : ℂˣ) : ℂ) ^ l := Units.val_zpow_eq_zpow_val _ _
    rw [scalarRepresentation_apply, norm_smul, h2, norm_zpow, h1, one_zpow, one_mul]

variable (hrΓ : ∀ (ζ : rootsOfUnity k ℂ) x, r (ζ • x) = r x)

include I hrΓ in
theorem ball_orb (s : ℝ) :
    LeanCore.Sen.Ball (X := Orb (rootsOfUnity k ℂ) M) r s = LeanCore.Sen.Ball r s := by
  have := continuousConstSMul I (rootsOfUnity k ℂ) M
  exact interior_orb (S := {x : M | r x < s}) fun ζ x hx => (hrΓ ζ x).trans_lt hx

include I hrΓ in
theorem mapsTo_ball (s : ℝ) (ζ : rootsOfUnity k ℂ) :
    MapsTo (fun x : M => ζ • x) (LeanCore.Sen.Ball r s) (LeanCore.Sen.Ball r s) := by
  have := continuousConstSMul I (rootsOfUnity k ℂ) M
  exact mapsTo_interior (S := {x : M | r x < s}) (fun ζ x hx => (hrΓ ζ x).trans_lt hx) ζ

include hrΓ in
/-- All fields of `Sen.Setting`. -/
theorem sen_setting [IsRiemannianManifold I M] [NeZero k]
    (hΓ : ∀ (ζ : rootsOfUnity k ℂ) (x : M) (v : TangentSpace I x),
      ‖mfderiv I I (fun y : M => ζ • y) x v‖ = ‖v‖) {C : ℝ} (hC : 0 ≤ C)
    (hr : ∀ x y, |r x - r y| ≤ C * (1 + dist x y)) (hrc : ∀ R, ∃ S, IsCompact S ∧ {x | r x < R} ⊆ S) :
    InvSetting L (isIsometricAction_character (l := l) hΓ) r := by
  have := continuousConstSMul I (rootsOfUnity k ℂ) M
  refine ⟨⟨2 * C, fun (x : M) => ?_⟩, fun R => ?_, fun a b ha hab => ?_, fun α _ => Iff.rfl,
    fun q z h1 h2 h3 => inv_decomposition (M := M) (L := L) _ h1 h2 h3,
    fun q θ h1 h2 h3 h4 => inv_duality (M := M) (L := L) _ h1 (LocL2OrbOn.locL2On (M := M) h2) h3 h4⟩
  · have h1 : ∀ᶠ y in 𝓝 x, |r y - r x| ≤ 2 * C := by
      filter_upwards [Metric.ball_mem_nhds x one_pos] with y hy
      exact (hr y x).trans (by nlinarith [Metric.mem_ball.1 hy])
    exact eventually_orb (Γ := rootsOfUnity k ℂ) (P := fun y : M => |r y - r x| ≤ 2 * C)
      (fun ζ y hy => by rwa [hrΓ]) h1
  · obtain ⟨S, h1, h2⟩ := hrc R
    exact ⟨S, isCompact_orb h1, h2⟩
  · have hd : 0 < b - a := sub_pos.2 hab
    refine ⟨2 * C / (b - a), 2 * C / (b - a) + 1, fun s hs => ?_⟩
    have h0 : 0 ≤ 2 * C / (b - a) := by positivity
    have hs0 : 0 < s := by linarith
    have h1 : 2 * C < (b - a) * s := by
      have h2 : 2 * C / (b - a) < s := by linarith
      rwa [div_lt_iff₀' hd] at h2
    obtain ⟨χ, c1, c2, c3, c4, c5⟩ := exists_invariant_cutoff (I := I) hΓ hrΓ hC hr
      (a := a * s) (b := b * s) (by linarith)
    refine ⟨χ, c1, c2, c3, c4, fun x => (c5 x).trans ?_⟩
    rw [div_div, div_le_div_iff₀ (by linarith) (by positivity)]
    nlinarith

variable (hΓ : IsIsometricAction I (riemannianVolume I M) (scalarRepresentation ℂ (character k l)))

omit [Fintype (rootsOfUnity k ℂ)] [ContMDiffConstSMul I ∞ (rootsOfUnity k ℂ) M] hΓ hrΓ
  [MulAction (rootsOfUnity k ℂ) M] in
/-- A form is in `L²` over the compact sets, if it is in `L²` over the sets `M(s)`. -/
theorem locMemLpFormOn_of_normOn_ball {n : ℕ} {K : Form I M ℂ n} {s₀ C' : ℝ}
    (hr : ∀ x y, |r x - r y| ≤ C' * (1 + dist x y))
    (hK : AEStronglyMeasurableForm I K (riemannianVolume I M))
    (h : ∀ s ≥ s₀, normOn (LeanCore.Sen.Ball r s) K < ⊤) :
    LocMemLpFormOn I K 2 (riemannianVolume I M) univ := by
  intro T _ hT
  obtain ⟨s, hs, hTs⟩ : ∃ s ≥ s₀, T ⊆ LeanCore.Sen.Ball r s := by
    rcases T.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
    · exact ⟨s₀, le_rfl, empty_subset _⟩
    obtain ⟨R, hR⟩ := hT.isBounded.subset_ball x₀
    have hR0 : 0 < R := Metric.pos_of_mem_ball (hR hx₀)
    have hC' : 0 ≤ C' := by
      have h1 := (abs_nonneg _).trans (hr x₀ x₀)
      rwa [dist_self, add_zero, mul_one] at h1
    refine ⟨max s₀ (r x₀ + C' * (1 + R) + 1), le_max_left _ _, hR.trans ?_⟩
    refine interior_maximal (fun y hy => ?_) Metric.isOpen_ball
    have h1 := (abs_le.1 (hr y x₀)).2
    have h2 : C' * (1 + dist y x₀) ≤ C' * (1 + R) :=
      mul_le_mul_of_nonneg_left (by linarith [Metric.mem_ball.1 hy]) hC'
    exact (show r y < r x₀ + C' * (1 + R) + 1 by linarith).trans_le (le_max_right _ _)
  exact ⟨hK.mono_measure Measure.restrict_le_self, (memLp_iff_eLpNorm_of_ne_zero (by norm_num)).2
    ((eLpNorm_mono_measure _ (Measure.restrict_mono hTs le_rfl)).trans_lt (h s hs))⟩

include hrΓ hΓ in
/-- The decomposition of a closed form on `M(2s)`, for the calculus of equivariant forms. -/
theorem decomp_core {K : Form I M ℂ (LeanCore.Sen.aNum k l)} {C s₀ s : ℝ} (h : Thm52 r k l K C s₀)
    {K' θ : M → MixedFibre (finrank ℝ E) ℂ} (hK' : ∀ᵐ x ∂riemannianVolume I M, single L K x = K' x)
    (hs0 : 0 ≤ s) (hs : s₀ ≤ s) {q : ℕ}
    (h1 : ∀ᵐ x ∂(riemannianVolume I M).restrict (LeanCore.Sen.Ball r (2 * s)),
      θ x ∈ degreePart (finrank ℝ E) ℂ ℂ q)
    (h2 : MemLp θ 2 ((riemannianVolume I M).restrict (LeanCore.Sen.Ball r (2 * s))))
    (h3 : InvWeakExtDeriv (scalarRepresentation ℂ (character k l)) L (LeanCore.Sen.Ball r (2 * s)) θ 0) :
    ∃ (e : M → MixedFibre (finrank ℝ E) ℂ) (c : ℂ), InvWeakExtDeriv
        (scalarRepresentation ℂ (character k l)) L (LeanCore.Sen.Ball r s) e (θ - c • K') ∧
      LeanCore.N2 (riemannianVolume I M) (LeanCore.Sen.Ball r s) e ≤ ENNReal.ofReal (C * s) *
        LeanCore.N2 (riemannianVolume I M) (LeanCore.Sen.Ball r (2 * s)) θ ∧
      ENNReal.ofReal (‖c‖ * s ^ ((LeanCore.Sen.dNum k l : ℝ) / 2)) ≤ ENNReal.ofReal C *
        LeanCore.N2 (riemannianVolume I M) (LeanCore.Sen.Ball r (2 * s)) θ ∧
      (q ≠ LeanCore.Sen.aNum k l → c = 0) := by
  have hμ := isLocallyHaarOn_riemannianVolume (I := I) (M := M)
  set τ := scalarRepresentation ℂ (character k l) with hτ
  have hB : ∀ t, IsOpen (LeanCore.Sen.Ball r t) := fun t => isOpen_interior
  have hsub : LeanCore.Sen.Ball r s ⊆ LeanCore.Sen.Ball r (2 * s) :=
    LeanCore.Sen.Ball_mono (by linarith)
  -- the form `ϑ` of degree `q`, equivariant at every point
  let ϑ : Form I M ℂ q := equivariantMean I τ (part L θ q)
  have e1 : ∀ᵐ x ∂riemannianVolume I M, x ∈ LeanCore.Sen.Ball r (2 * s) → ϑ x = part L θ q x := by
    filter_upwards [ae_all_iff.2 fun ζ => h3.eqv ζ q] with x hx hxB
    exact equivariantMean_eq fun ζ => hx ζ hxB
  have e2 : ∀ᵐ x ∂riemannianVolume I M, x ∈ LeanCore.Sen.Ball r (2 * s) → single L ϑ x = θ x := by
    filter_upwards [e1, (ae_restrict_iff' (hB _).measurableSet).1 ((hasDeg_iff ℂ L).1 h1)] with x a1 a2 hx
    rw [single_congr L (a1 hx), ← a2 hx]
  have e2' := (ae_restrict_iff' (hB (2 * s)).measurableSet).2 e2
  have e3 : InL2 (LeanCore.Sen.Ball r (2 * s)) ϑ := (memLpForm_part L h2 q).congr_ae
    (((ae_restrict_iff' (hB (2 * s)).measurableSet).2 e1).mono fun x hx => hx.symm)
  have e4 : MHasWeakExtDeriv I (LeanCore.Sen.Ball r (2 * s)) ϑ (0 : Form I M ℂ (q + 1)) := by
    have a1 := h3.deriv.deriv q
    rw [part_zero] at a1
    exact a1.congr_ae hμ (subset_univ _) (e1.mono fun x hx hxB => (hx hxB).symm)
      (Eventually.of_forall fun _ _ => rfl)
  have e5 : normOn (LeanCore.Sen.Ball r (2 * s)) ϑ =
      LeanCore.N2 (riemannianVolume I M) (LeanCore.Sen.Ball r (2 * s)) θ :=
    (eLpNorm_single L e3.aestronglyMeasurable 2).symm.trans (LeanCore.N2_congr e2')
  have e6 : IsEquivariantFormOn I τ ϑ univ := isEquivariantFormOn_equivariantMean τ _ univ
  by_cases hq : q = LeanCore.Sen.aNum k l
  · subst hq
    obtain ⟨c, p1, p2⟩ := h.decomp s hs ϑ (e6.mono (subset_univ _)) e3 e4
    obtain ⟨z, z1, z2⟩ := p1.exists_inv (L := L) hΓ (hB s) (mapsTo_ball (I := I) hrΓ s) fun ζ =>
      Eventually.of_forall fun x _ => by
        have a1 := h.equivariant ζ x (mem_univ x)
        have a2 := e6 ζ x (mem_univ x)
        rw [sub_eq_add_neg, ← neg_smul, twistedPullback_add, twistedPullback_smul, Pi.add_apply,
          Pi.add_apply, Pi.smul_apply, Pi.smul_apply, a1, a2]
    refine ⟨z, c, ⟨z1.deriv.congr (Eventually.of_forall fun _ _ => rfl) ?_, z1.mapsTo, z1.eqv⟩,
      e5 ▸ z2, e5 ▸ p2, fun h => absurd rfl h⟩
    filter_upwards [e2, hK'] with x a1 a2 hx
    rw [single_sub, Pi.sub_apply, Pi.sub_apply, single_const_smul, a1 (hsub hx), a2, Pi.smul_apply]
  · obtain ⟨z, z1, z2⟩ := (h.decomp_ne s hs q hq ϑ (e6.mono (subset_univ _)) e3 e4).exists_inv (L := L)
      hΓ (hB s) (mapsTo_ball (I := I) hrΓ s) fun ζ => Eventually.of_forall fun x _ => e6 ζ x (mem_univ x)
    refine ⟨z, 0, ⟨z1.deriv.congr (Eventually.of_forall fun _ _ => rfl) ?_, z1.mapsTo, z1.eqv⟩,
      e5 ▸ z2, by simp, fun _ => rfl⟩
    filter_upwards [e2] with x a1 hx
    rw [zero_smul, sub_zero, a1 (hsub hx)]

include hrΓ in
/-- Theorem 5.2 (b) in the form which `lean-core` uses, for a function equal to `K` almost everywhere. -/
theorem thm52_core {K : Form I M ℂ (LeanCore.Sen.aNum k l)} {C s₀ C' : ℝ}
    (hr : ∀ x y, |r x - r y| ≤ C' * (1 + dist x y)) (h : Thm52 r k l K C s₀) :
    ∃ K' : M → MixedFibre (finrank ℝ E) ℂ, InvThm52 L hΓ r k l K' C (max s₀ 1) := by
  classical
  have := continuousConstSMul I (rootsOfUnity k ℂ) M
  -- if `gcd(k,l) = 1`, set `K` to zero outside a compact set
  obtain ⟨K', hK', hc⟩ : ∃ K' : M → MixedFibre (finrank ℝ E) ℂ,
      (∀ᵐ x ∂riemannianVolume I M, single L K x = K' x) ∧
        (Int.gcd k l = 1 → HasOrbSupport (rootsOfUnity k ℂ) K') := by
    by_cases hkl : Int.gcd k l = 1
    · obtain ⟨S, hS, h1⟩ := h.compact hkl
      refine ⟨S.indicator (single L K), ?_, fun _ => hasCompactSupport_orb hS fun x hx =>
        indicator_of_notMem hx _⟩
      filter_upwards [h1] with x hx
      by_cases hxS : x ∈ S
      · exact (indicator_of_mem hxS _).symm
      · refine Eq.trans ?_ (indicator_of_notMem hxS _).symm
        rw [single_congr L (η := 0) (hx hxS), single_zero]
        rfl
    · exact ⟨single L K, Eventually.of_forall fun _ => rfl, fun h => absurd h hkl⟩
  have hKm : AEStronglyMeasurableForm I K (riemannianVolume I M) := by
    have h1 := (aestronglyMeasurableForm_of_mhasWeakExtDeriv h.closed).1
    rwa [Measure.restrict_univ] at h1
  have hN : ∀ s, LeanCore.N2 (riemannianVolume I M) (LeanCore.Sen.Ball r s) K' =
      normOn (LeanCore.Sen.Ball r s) K := fun s =>
    (LeanCore.N2_congr (ae_restrict_of_ae (hK'.mono fun x hx => hx.symm))).trans
      (eLpNorm_single L (hKm.mono_measure Measure.restrict_le_self) 2)
  have hKL : LocMemLpFormOn I K 2 (riemannianVolume I M) univ :=
    locMemLpFormOn_of_normOn_ball (s₀ := s₀) hr hKm fun s hs =>
      (h.norm_le s hs).trans_lt ENNReal.ofReal_lt_top
  have hpart : ∀ᵐ x ∂riemannianVolume I M, part L K' (LeanCore.Sen.aNum k l) x = K x :=
    hK'.mono fun x hx => by rw [← part_congr L hx, part_single]
  have hKeq : EqvOn (scalarRepresentation ℂ (character k l)) L univ K' :=
    EqvOn.congr hΓ (.single fun ζ => Eventually.of_forall fun x hx => h.equivariant ζ x hx)
      (fun _ => mapsTo_univ _ _) (hK'.mono fun x hx _ => hx)
  have hdeg : LeanCore.HasDeg (riemannianVolume I M) (degreePart (finrank ℝ E) ℂ ℂ)
      (LeanCore.Sen.aNum k l) K' := by
    filter_upwards [hK', hasDeg_single ℂ L K] with x h1 h2
    rwa [← h1]
  have hd : MixedWeakExtDeriv L univ K' 0 := by
    have h1 := MixedWeakExtDeriv.of_single L h.closed
    rw [single_zero] at h1
    exact h1.congr (hK'.mono fun x hx _ => hx) (Eventually.of_forall fun _ _ => rfl)
  have hloc : LeanCore.LocL2On (riemannianVolume I M) univ K' := fun T hT hTU =>
    (LeanCore.N2_congr (ae_restrict_of_ae (hK'.mono fun x hx => hx.symm))).trans_lt
      ((locL2On_single_iff L).2 hKL T hT hTU)
  refine ⟨K', hdeg, ⟨hd, fun _ => mapsTo_univ _ _, hKeq⟩, ?_, fun s hs => ?_, fun s hs q θ h1 h2 h3 => ?_,
    hc⟩
  · -- `K` is not exact
    rintro ⟨ζ, h1, h2⟩
    have h3 : LeanCore.ExactOn (mixedCalculus ℂ L) univ K' := ⟨ζ, LocL2OrbOn.locL2On h1, h2.deriv⟩
    exact h.notExact (((exactOn_iff ℂ L isOpen_univ hloc).1 h3 (LeanCore.Sen.aNum k l)).congr_ae
      (hpart.mono fun x hx _ => hx))
  · rw [ball_orb (I := I) hrΓ]
    exact (hN s).trans_le (h.norm_le s ((le_max_left _ _).trans hs))
  · -- the decomposition of closed forms
    have hs1 : (1 : ℝ) ≤ s := (le_max_right _ _).trans hs
    have hs0 : s₀ ≤ s := (le_max_left _ _).trans hs
    rw [ball_orb (I := I) hrΓ] at h1 h2 h3 ⊢
    rw [ball_orb (I := I) hrΓ]
    exact decomp_core hrΓ hΓ h hK' (by linarith) hs0 h1 h2 h3

/-! ### From harmonic forms to classes in `L²` -/

variable (hg : IsContDiffMetric I M ∞)

omit hrΓ in
/-- A harmonic form of `senSpace` is closed and coclosed for the calculus of equivariant forms. -/
theorem invHarmonic_of_mem_senSpace (hM : HasSmallCutoffs I M) {q : ℕ} {ω : Form I M ℂ q}
    (h : ω ∈ senSpace I M hg k l q) : InvHarmonic L hΓ (single L ω) := by
  obtain ⟨h1, h2⟩ := (closed_and_coclosed_single_iff ℂ L h.1.memLp).1 (h.1.isClosedCoclosed hM hg)
  exact ⟨⟨h1, fun _ => mapsTo_univ _ _, .single fun ζ => Eventually.of_forall fun x hx => h.2 ζ x hx⟩,
    coclosed_inv hΓ h2⟩

/-- A harmonic form of `senSpace` as an element of the space of `lean-core`. -/
noncomputable def senToHarm (hM : HasSmallCutoffs I M) (q : ℕ) :
    senSpace I M hg k l q →ₗ[ℂ] invHarmSpace L hΓ q where
  toFun ω := ⟨(memLp_single L ω.2.1.memLp).toLp, by
    have h1 := (memLp_single L ω.2.1.memLp).coeFn_toLp
    refine ⟨?_, (invHarmonic_of_mem_senSpace hΓ hg hM ω.2).congr_ae hΓ (h1.mono fun x hx => hx.symm)⟩
    exact hasDeg_congr (hasDeg_single ℂ L ω.1) h1⟩
  map_add' ω η := Subtype.ext <|
    have h1 := memLp_single L ω.2.1.memLp
    have h2 := memLp_single L η.2.1.memLp
    (MemLp.toLp_congr (memLp_single L (ω + η).2.1.memLp) (h1.add h2)
      (Eventually.of_forall (congrFun (single_add L ω.1 η.1)))).trans (MemLp.toLp_add h1 h2)
  map_smul' c ω := Subtype.ext <|
    have h1 := memLp_single L ω.2.1.memLp
    (MemLp.toLp_congr (memLp_single L (c • ω).2.1.memLp) (h1.const_smul c)
      (Eventually.of_forall (single_const_smul L c ω.1))).trans (MemLp.toLp_const_smul c h1)

theorem coeFn_senToHarm (hM : HasSmallCutoffs I M) {q : ℕ} (ω : senSpace I M hg k l q) :
    ∀ᵐ x ∂riemannianVolume I M, (senToHarm (L := L) hΓ hg hM q ω).1 x = single L ω.1 x :=
  (memLp_single L ω.2.1.memLp).coeFn_toLp

theorem senToHarm_bijective (hM : HasSmallCutoffs I M) (q : ℕ) :
    Function.Bijective (senToHarm (L := L) (l := l) hΓ hg hM q) := by
  have hμ := isLocallyHaarOn_riemannianVolume (I := I) (M := M)
  constructor
  · rintro ⟨ω, hω⟩ ⟨η, hη⟩ h
    have h1 : ∀ᵐ x ∂riemannianVolume I M, single L ω x = single L η x := by
      filter_upwards [coeFn_senToHarm (L := L) hΓ hg hM ⟨ω, hω⟩,
        coeFn_senToHarm (L := L) hΓ hg hM ⟨η, hη⟩] with x b1 b2
      rw [← b1, ← b2, h]
    refine Subtype.ext (funext fun x => ?_)
    refine (hω.1.smooth.of_le (by simp)).eqOn_of_ae_eq (hη.1.smooth.of_le (by simp)) hμ isOpen_univ
      subset_rfl ?_ x (mem_univ x)
    filter_upwards [h1] with y hy _
    have h2 := part_congr L (n := q) hy
    rwa [part_single, part_single] at h2
  · rintro ⟨f, hf1, hf2, hf3⟩
    have hf : MemLp (f : M → MixedFibre (finrank ℝ E) ℂ) 2 (riemannianVolume I M) := Lp.memLp f
    have a1 : ∀ᵐ x ∂riemannianVolume I M, (f : M → MixedFibre (finrank ℝ E) ℂ) x =
        single L (part L f q) x := (hasDeg_iff ℂ L).1 hf1
    have a2 := memLpForm_part L hf q
    have a3 := coclosed_of_inv hΓ hf hf2.eqv hf3
    have a4 : IsClosedCoclosed (part L (f : M → MixedFibre (finrank ℝ E) ℂ) q) :=
      (closed_and_coclosed_single_iff ℂ L a2).2 ⟨(mixedCalculus ℂ L).congr hf2.deriv
        (a1.mono fun x hx _ => hx) (Eventually.of_forall fun _ _ => rfl), coclosed_congr ℂ L a3 a1⟩
    obtain ⟨ω, h1, h2⟩ := a4.exists_isL2Harmonic hg a2
    have h3 : IsEquivariantFormOn I (scalarRepresentation ℂ (character k l)) ω univ := fun ζ x _ => by
      refine ((h1.smooth.twistedPullback isOpen_univ (mapsTo_univ _ _)).of_le (by simp)).eqOn_of_ae_eq
        (h1.smooth.of_le (by simp)) hμ isOpen_univ subset_rfl ?_ x (mem_univ x)
      filter_upwards [h2, (hΓ.measurePreserving ζ).quasiMeasurePreserving.ae h2, hf2.eqv ζ q]
        with y b1 b2 b3 hy
      rw [← b1, ← b3 hy]
      exact twistedPullback_congr b2.symm
    refine ⟨⟨ω, h1, h3⟩, Subtype.ext (Lp.ext ?_)⟩
    filter_upwards [coeFn_senToHarm (L := L) hΓ hg hM ⟨ω, h1, h3⟩, h2, a1] with x b1 b2 b3
    exact b1.trans ((single_congr L b2).symm.trans b3.symm)

end proof

/-- **Claim 1.5, Sen's conjecture**, from Theorem 5.2 (b). `M` is a Riemannian manifold with a smooth
metric; the `k`-th roots of unity act on it by isometries. `r = |Z|` is invariant, `|r x - r y| ≤
C (1 + dist x y)`, and the sets `{r < R}` are relatively compact (it follows that `M` is complete). If
`gcd(k,l) = 1`, the space `ℋ^q_{k,l}` has dimension 1 for `q = 2k - 2` and is 0 for all other `q`; if
`gcd(k,l) > 1`, it is 0 for all `q`. -/
theorem sen [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)] [IsRiemannianManifold I M]
    (hg : IsContDiffMetric I M ∞) {k : ℕ} (hk : 2 ≤ k) (l : ℤ)
    [MulAction (rootsOfUnity k ℂ) M] [ContMDiffConstSMul I ∞ (rootsOfUnity k ℂ) M]
    (hΓ : ∀ (ζ : rootsOfUnity k ℂ) (x : M) (v : TangentSpace I x),
      ‖mfderiv I I (fun y : M => ζ • y) x v‖ = ‖v‖)
    -- the coarse position `r = |Z|`: Lemma 3.8 (b), (c) of the paper
    {r : M → ℝ} (hrΓ : ∀ (ζ : rootsOfUnity k ℂ) x, r (ζ • x) = r x)
    (hr : ∃ C, ∀ x y, |r x - r y| ≤ C * (1 + dist x y))
    (hrc : ∀ R, ∃ S, IsCompact S ∧ {x | r x < R} ⊆ S)
    -- Theorem 5.2 (b) of the paper
    {K : Form I M ℂ (LeanCore.Sen.aNum k l)} {C s₀ : ℝ} (h52 : Thm52 r k l K C s₀) :
    (Int.gcd k l = 1 → finrank ℂ (senSpace I M hg k l (2 * k - 2)) = 1 ∧
      ∀ q, q ≠ 2 * k - 2 → senSpace I M hg k l q = ⊥) ∧
    (1 < Int.gcd k l → ∀ q, senSpace I M hg k l q = ⊥) := by
  have : NeZero k := ⟨by omega⟩
  have := Fintype.ofFinite (rootsOfUnity k ℂ)
  have hΓ' := isIsometricAction_character (l := l) hΓ
  obtain ⟨L⟩ := nonempty_measurableFrame (I := I) (M := M)
  -- the constant in the estimate for `r` may be taken nonnegative
  obtain ⟨C₁, hC₁, hr'⟩ : ∃ C, 0 ≤ C ∧ ∀ x y, |r x - r y| ≤ C * (1 + dist x y) := by
    obtain ⟨C₁, h1⟩ := hr
    exact ⟨max C₁ 0, le_max_right _ _, fun x y => (h1 x y).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))⟩
  -- `M` is complete
  have : ProperSpace M := ⟨fun x R => by
    obtain ⟨S, h1, h2⟩ := hrc (r x + C₁ * (1 + R) + 1)
    refine h1.of_isClosed_subset Metric.isClosed_closedBall fun y hy => h2 ?_
    have h3 := (abs_le.1 (hr' y x)).2
    have h4 : C₁ * (1 + dist y x) ≤ C₁ * (1 + R) :=
      mul_le_mul_of_nonneg_left (by linarith [Metric.mem_closedBall.1 hy]) hC₁
    exact show r y < r x + C₁ * (1 + R) + 1 by linarith⟩
  have hM : HasSmallCutoffs I M := hasSmallCutoffs_of_completeSpace
  have hS := sen_setting (L := L) (l := l) hrΓ hΓ hC₁ hr' hrc
  obtain ⟨K', hK'⟩ := thm52_core (L := L) hrΓ hΓ' hr' h52
  have key := LeanCore.Sen.sen_theorem hk l hS hK'
  have hbij := senToHarm_bijective (L := L) (l := l) hΓ' hg hM
  have hbot : ∀ q, invHarmSpace L hΓ' q = ⊥ → senSpace I M hg k l q = ⊥ := fun q hq => by
    refine (Submodule.eq_bot_iff _).2 fun ω hω => ?_
    have h1 : senToHarm (L := L) hΓ' hg hM q ⟨ω, hω⟩ = 0 :=
      Subtype.ext ((Submodule.eq_bot_iff _).1 hq _ (senToHarm (L := L) hΓ' hg hM q ⟨ω, hω⟩).2)
    exact congrArg Subtype.val ((hbij q).1 (h1.trans (map_zero _).symm))
  refine ⟨fun h => ⟨?_, fun q hq => hbot q ((key.1 h).2 q hq)⟩, fun h q => hbot q (key.2 h q)⟩
  exact (LinearEquiv.ofBijective _ (hbij (2 * k - 2))).finrank_eq.trans (key.1 h).1

end sen

end LeanBridge
