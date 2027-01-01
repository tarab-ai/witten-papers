import LeanHidden.Geodesics
import Geomlib.Analysis.QuotientBallVolume
import LeanHidden.Density
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.Quaternion

/-!
# ADE singularities: formula (2.7) and the table of Section 2.3

Context: pure mathematics (spectral geometry). Section 2.3 of the paper "One limit for the hidden
dimensions": a point where the space looks like `ℝ³ × ℂ²/Γ` has the density `1/|Γ|`, so the bound
for `m` falls by the factor `|Γ|^{-1/7}`; the values `m*₇ |Γ|^{-1/7}` for the finite subgroups `Γ`
of `SU(2)`.

"Looks like `V / G`" is the definition `HasQuotientSingularity`: small balls are nearly isometric
to balls of `V / G`. The group `SU(2)` is the group of the unit quaternions, which acts on
`ℍ = ℂ²` by left multiplication.

Quoted theorem, as a named hypothesis of `formula_2_7`: `ColdingVolume 7`.
-/

open MeasureTheory Set Filter Metric Module MetricMeasure
open scoped ENNReal NNReal Topology Quaternion

universe w w'

/-! ### Quotient singularities -/

/-- Near `p` the space `X` looks like `V / G`, for a finite group `G` of linear isometries of the
Euclidean space `V`: for every `ε` there is a map `f` from a small ball of `V` which changes the
distance of `V / G` by factors in `[1 - ε, 1 + ε]`. -/
def HasQuotientSingularity {X V : Type*} [MetricSpace X] [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (p : X) (G : Subgroup (V ≃ₗᵢ[ℝ] V)) : Prop :=
  ∀ ε ∈ Ioo (0 : ℝ) 1, ∃ r₀ > 0, ∃ f : V → X, f 0 = p ∧
    ball p ((1 - ε) * r₀) ⊆ f '' ball 0 r₀ ∧ ∀ v ∈ ball 0 r₀, ∀ w ∈ ball 0 r₀,
      (1 - ε) * (⨅ g : G, dist v (g.1 w)) ≤ dist (f v) (f w) ∧
      dist (f v) (f w) ≤ (1 + ε) * ⨅ g : G, dist v (g.1 w)

/-- The two bounds for the volume of small balls. -/
private theorem HasQuotientSingularity.exists_bounds {n : ℕ} {X V : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (hV : finrank ℝ V = n) {p : X} {G : Subgroup (V ≃ₗᵢ[ℝ] V)}
    [Finite G] (h : HasQuotientSingularity p G) {ε : ℝ} (hε : ε ∈ Ioo (0 : ℝ) 1) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ),
      ((1 - ε) / (1 + ε)) ^ n * (Nat.card G : ℝ)⁻¹ ≤
        (vol n X).real (closedBall p r) / (omega n * r ^ n) ∧
      (vol n X).real (closedBall p r) / (omega n * r ^ n) ≤
        ((1 + ε) / (1 - ε)) ^ n * (Nat.card G : ℝ)⁻¹ := by
  obtain ⟨r₀, hr₀, f, hf0, hsurj, hf⟩ := h ε hε
  obtain ⟨hε0, hε1⟩ := hε
  have hε1' : 0 < 1 - ε := by linarith
  have hN : (0 : ℝ) < Nat.card G := by exact_mod_cast Nat.card_pos
  have hω := omega_pos n
  let K : ℝ≥0 := ⟨1 + ε, by linarith⟩
  let L : ℝ≥0 := ⟨(1 - ε)⁻¹, by positivity⟩
  have hK : ((K : ℝ≥0∞)).toReal = 1 + ε := rfl
  have hL : ((L : ℝ≥0∞)).toReal = (1 - ε)⁻¹ := rfl
  have h1 : ∀ v ∈ ball (0 : V) r₀, ∀ w ∈ ball (0 : V) r₀, dist (f v) (f w) ≤ K * orbitDist G v w :=
    fun v hv w hw => (hf v hv w hw).2
  have h2 : ∀ v ∈ ball (0 : V) r₀, ∀ w ∈ ball (0 : V) r₀, orbitDist G v w ≤ L * dist (f v) (f w) :=
    fun v hv w hw => by
      have h3 := (hf v hv w hw).1
      change _ ≤ (1 - ε)⁻¹ * _
      rw [inv_mul_eq_div, le_div_iff₀ hε1', mul_comm]
      exact h3
  have hc : ContinuousOn f (ball 0 r₀) :=
    (LipschitzOnWith.of_dist_le_mul (K := K) fun v hv w hw => (h1 v hv w hw).trans
      (mul_le_mul_of_nonneg_left (orbitDist_le_dist G v w) K.coe_nonneg)).continuousOn
  have h00 : (0 : V) ∈ ball (0 : V) r₀ := mem_ball_self hr₀
  filter_upwards [Ioo_mem_nhdsGT (show 0 < (1 - ε) * r₀ by positivity)] with r hr
  obtain ⟨hr0, hr1⟩ := hr
  have hs : r / (1 - ε) < r₀ := by rwa [div_lt_iff₀ hε1', mul_comm]
  have ht : r / (1 + ε) < r₀ := lt_of_le_of_lt
    (div_le_div_of_nonneg_left hr0.le hε1' (by linarith)) hs
  -- the ball lies between the images of two balls
  have hsub1 : closedBall p r ⊆ f '' closedBall 0 (r / (1 - ε)) := by
    intro y hy
    obtain ⟨v, hv, rfl⟩ := hsurj (lt_of_le_of_lt (mem_closedBall.1 hy) hr1)
    refine ⟨v, ?_, rfl⟩
    have h3 := h2 v hv 0 h00
    rw [orbitDist_zero_right, hf0] at h3
    rw [mem_closedBall_zero_iff]
    refine h3.trans ?_
    change (1 - ε)⁻¹ * _ ≤ _
    rw [inv_mul_eq_div]
    gcongr
    exact hy
  have hsub2 : f '' closedBall 0 (r / (1 + ε)) ⊆ closedBall p r := by
    rintro _ ⟨v, hv, rfl⟩
    have h3 := h1 v (closedBall_subset_ball ht hv) 0 h00
    rw [orbitDist_zero_right, hf0] at h3
    rw [mem_closedBall_zero_iff, le_div_iff₀ (by linarith)] at hv
    exact h3.trans (by change (1 + ε) * _ ≤ r; linarith)
  have e1 := card_mul_vol_image_closedBall_le (s := r / (1 - ε)) h1 (by positivity) hs
  have e2 := le_card_mul_vol_image_closedBall (s := r / (1 + ε)) hc h2 (by positivity) ht
  rw [hV] at e1 e2
  have hNt : (Nat.card G : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hN0 : (Nat.card G : ℝ≥0∞) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  have hKt : (K : ℝ≥0∞) ^ n ≠ ⊤ := ENNReal.pow_ne_top ENNReal.coe_ne_top
  have hLt : (L : ℝ≥0∞) ^ n ≠ ⊤ := ENNReal.pow_ne_top ENNReal.coe_ne_top
  have hfin : vol n X (f '' closedBall 0 (r / (1 - ε))) ≠ ⊤ := by
    intro h3
    rw [h3, ENNReal.mul_top hN0] at e1
    exact ENNReal.mul_ne_top hKt ENNReal.ofReal_ne_top (top_le_iff.1 e1)
  have hfin' : vol n X (closedBall p r) ≠ ⊤ := ne_top_of_le_ne_top hfin (measure_mono hsub1)
  constructor
  · have e3 : ENNReal.ofReal (omega n * (r / (1 + ε)) ^ n) ≤
        Nat.card G * ((L : ℝ≥0∞) ^ n * vol n X (closedBall p r)) :=
      e2.trans (by gcongr)
    have e4 := ENNReal.toReal_mono (ENNReal.mul_ne_top hNt (ENNReal.mul_ne_top hLt hfin')) e3
    rw [ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_pow, ENNReal.toReal_natCast, hL, ← measureReal_def] at e4
    rw [le_div_iff₀ (by positivity)]
    calc ((1 - ε) / (1 + ε)) ^ n * (Nat.card G : ℝ)⁻¹ * (omega n * r ^ n) =
        (Nat.card G : ℝ)⁻¹ * (1 - ε) ^ n * (omega n * (r / (1 + ε)) ^ n) := by
          rw [div_pow, div_pow]; ring
      _ ≤ (Nat.card G : ℝ)⁻¹ * (1 - ε) ^ n *
          (Nat.card G * ((1 - ε)⁻¹ ^ n * (vol n X).real (closedBall p r))) := by gcongr
      _ = _ := by
          rw [inv_pow]
          field_simp
  · have e3 : Nat.card G * vol n X (closedBall p r) ≤
        (K : ℝ≥0∞) ^ n * ENNReal.ofReal (omega n * (r / (1 - ε)) ^ n) :=
      le_trans (by gcongr) e1
    have e4 := ENNReal.toReal_mono (ENNReal.mul_ne_top hKt ENNReal.ofReal_ne_top) e3
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
      ENNReal.toReal_pow, ENNReal.toReal_natCast, hK, ← measureReal_def] at e4
    rw [div_le_iff₀ (by positivity)]
    calc (vol n X).real (closedBall p r) =
        (Nat.card G : ℝ)⁻¹ * (Nat.card G * (vol n X).real (closedBall p r)) := by field_simp
      _ ≤ (Nat.card G : ℝ)⁻¹ * ((1 + ε) ^ n * (omega n * (r / (1 - ε)) ^ n)) := by gcongr
      _ = _ := by rw [div_pow, div_pow]; ring

/-- **The density of a quotient singularity `V / G` is `1 / |G|`.** -/
theorem HasQuotientSingularity.hasDensityAt {n : ℕ} {X V : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (hV : finrank ℝ V = n) {p : X} {G : Subgroup (V ≃ₗᵢ[ℝ] V)}
    [Finite G] (h : HasQuotientSingularity p G) :
    HasDensityAt n (vol n X) p (Nat.card G : ℝ)⁻¹ := by
  have h1 : Tendsto (fun ε : ℝ => ((1 - ε) / (1 + ε)) ^ n * (Nat.card G : ℝ)⁻¹) (𝓝[>] 0)
      (𝓝 (Nat.card G : ℝ)⁻¹) := by
    have h3 : ContinuousAt (fun ε : ℝ => ((1 - ε) / (1 + ε)) ^ n * (Nat.card G : ℝ)⁻¹) 0 := by
      fun_prop (disch := norm_num)
    simpa using h3.tendsto.mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (fun ε : ℝ => ((1 + ε) / (1 - ε)) ^ n * (Nat.card G : ℝ)⁻¹) (𝓝[>] 0)
      (𝓝 (Nat.card G : ℝ)⁻¹) := by
    have h3 : ContinuousAt (fun ε : ℝ => ((1 + ε) / (1 - ε)) ^ n * (Nat.card G : ℝ)⁻¹) 0 := by
      fun_prop (disch := norm_num)
    simpa using h3.tendsto.mono_left nhdsWithin_le_nhds
  have h4 : Ioo (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT one_pos
  refine tendsto_order.2 ⟨fun c hc => ?_, fun c hc => ?_⟩
  · obtain ⟨ε, hε, hε'⟩ := ((h1.eventually_const_lt hc).and h4).exists
    exact (h.exists_bounds hV hε').mono fun r hr => hε.trans_le hr.1
  · obtain ⟨ε, hε, hε'⟩ := ((h2.eventually_lt_const hc).and h4).exists
    exact (h.exists_bounds hV hε').mono fun r hr => hr.2.trans_lt hε

/-- The cone `V / G` itself has the singularity `V / G`: here `P` with the map `q` is any metric
space of the orbits of `G`. -/
theorem HasQuotientSingularity.of_quotient {P V : Type*} [MetricSpace P] [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {G : Subgroup (V ≃ₗᵢ[ℝ] V)} {q : V → P} (hq : Function.Surjective q)
    (h : ∀ v w, dist (q v) (q w) = ⨅ g : G, dist v (g.1 w)) : HasQuotientSingularity (q 0) G := by
  intro ε hε
  refine ⟨1, one_pos, q, rfl, fun y hy => ?_, fun v _ w _ => ?_⟩
  · obtain ⟨v, rfl⟩ := hq y
    refine ⟨v, ?_, rfl⟩
    have h1 : dist (q v) (q 0) = ‖v‖ := by simp [h]
    rw [mem_ball, h1] at hy
    rw [mem_ball_zero_iff]
    linarith [hε.1]
  · have h1 : 0 ≤ ⨅ g : G, dist v (g.1 w) := Real.iInf_nonneg fun _ => dist_nonneg
    rw [h]
    constructor <;> nlinarith [hε.1, mul_nonneg hε.1.le h1]

/-- Example: the half line `[0, ∞)` is `ℝ / ±1`, and its end point has the density `1/2`. -/
example : HasDensityAt 1 (vol 1 (Ici (0 : ℝ))) ⟨0, self_mem_Ici⟩ (2 : ℝ)⁻¹ := by
  let G : Subgroup (ℝ ≃ₗᵢ[ℝ] ℝ) := Subgroup.zpowers (LinearIsometryEquiv.neg ℝ)
  have h0 : (LinearIsometryEquiv.neg ℝ : ℝ ≃ₗᵢ[ℝ] ℝ) ≠ 1 := fun h => by
    have h1 : (-1 : ℝ) = 1 := congrArg (fun g : ℝ ≃ₗᵢ[ℝ] ℝ => g 1) h
    norm_num at h1
  have h1 : orderOf (LinearIsometryEquiv.neg ℝ : ℝ ≃ₗᵢ[ℝ] ℝ) = 2 := by
    refine orderOf_eq_prime ?_ h0
    ext x
    rw [pow_two]
    exact neg_neg x
  have hcard : Nat.card G = 2 := by rw [Nat.card_zpowers, h1]
  have : Finite G := Nat.finite_of_card_ne_zero (by rw [hcard]; norm_num)
  let q : ℝ → Ici (0 : ℝ) := fun x => ⟨|x|, abs_nonneg x⟩
  have hG : ∀ g ∈ G, ∀ w : ℝ, g w = w ∨ g w = -w := by
    intro g hg w
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 hg
    rcases Int.even_or_odd' k with ⟨m, rfl | rfl⟩
    · left
      rw [zpow_mul, zpow_ofNat, ← h1, pow_orderOf_eq_one, one_zpow]
      rfl
    · right
      rw [zpow_add, zpow_mul, zpow_ofNat, ← h1, pow_orderOf_eq_one, one_zpow, one_mul, zpow_one]
      rfl
  have key : HasQuotientSingularity (q 0) G := by
    refine .of_quotient (fun y => ⟨y, Subtype.ext (abs_of_nonneg y.2)⟩) fun v w => ?_
    have h2 : dist (q v) (q w) = |(|v| - |w|)| := rfl
    rw [h2]
    refine le_antisymm (le_ciInf fun g => ?_) ?_
    · rw [Real.dist_eq]
      rcases hG g.1 g.2 w with h3 | h3 <;> rw [h3]
      · exact abs_abs_sub_abs_le_abs_sub v w
      · simpa using abs_abs_sub_abs_le_abs_sub v (-w)
    · have h3 : ∀ g : G, (⨅ g : G, dist v (g.1 w)) ≤ dist v (g.1 w) :=
        ciInf_le (bddBelow_range_dist G v w)
      have h4 := h3 1
      have h5 := h3 ⟨_, Subgroup.mem_zpowers _⟩
      change _ ≤ |v - w| at h4
      change _ ≤ |v - -w| at h5
      rcases abs_cases v with ⟨h6, h6'⟩ | ⟨h6, h6'⟩ <;>
        rcases abs_cases w with ⟨h7, h7'⟩ | ⟨h7, h7'⟩ <;> rw [h6, h7]
      · exact h4
      · exact h5
      · refine h5.trans_eq ?_
        rw [← abs_neg]
        ring_nf
      · refine h4.trans_eq ?_
        rw [← abs_neg]
        ring_nf
  have h2 := key.hasDensityAt (n := 1) (by simp)
  rw [hcard] at h2
  have h3 : q 0 = ⟨0, self_mem_Ici⟩ := Subtype.ext abs_zero
  rw [h3] at h2
  exact_mod_cast h2

/-! ### The action of the unit quaternions on `ℝ³ × ℍ` -/

/-- `ℝ³ × ℍ`, with the Euclidean norm; `ℍ = ℂ²`. -/
abbrev R3H := WithLp 2 (EuclideanSpace ℝ (Fin 3) × ℍ[ℝ])

/-- Left multiplication by a unit quaternion, as a linear isometry of `ℍ`. -/
noncomputable def leftMulIsometry : unitary ℍ[ℝ] →* (ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) where
  toFun q :=
    { toFun := fun y => (q : ℍ[ℝ]) * y
      invFun := fun y => (star q : ℍ[ℝ]) * y
      map_add' := mul_add _
      map_smul' := fun c y => mul_smul_comm c _ y
      left_inv := fun y => by
        change (star q : ℍ[ℝ]) * ((q : ℍ[ℝ]) * y) = y
        rw [← mul_assoc, (Unitary.mem_iff.1 q.2).1, one_mul]
      right_inv := fun y => by
        change (q : ℍ[ℝ]) * ((star q : ℍ[ℝ]) * y) = y
        rw [← mul_assoc, (Unitary.mem_iff.1 q.2).2, one_mul]
      norm_map' := fun y => by
        change ‖(q : ℍ[ℝ]) * y‖ = ‖y‖
        rw [norm_mul, CStarRing.norm_coe_unitary, one_mul] }
  map_one' := LinearIsometryEquiv.ext fun y => one_mul y
  map_mul' p q := LinearIsometryEquiv.ext fun y => mul_assoc (p : ℍ[ℝ]) q y

theorem leftMulIsometry_apply (q : unitary ℍ[ℝ]) (y : ℍ[ℝ]) :
    leftMulIsometry q y = (q : ℍ[ℝ]) * y := rfl

/-- An isometry of the second factor, as an isometry of the product `U × V`. -/
noncomputable def sndIsometry (U : Type*) {V : Type*} [NormedAddCommGroup U]
    [InnerProductSpace ℝ U] [NormedAddCommGroup V] [InnerProductSpace ℝ V] :
    (V ≃ₗᵢ[ℝ] V) →* (WithLp 2 (U × V) ≃ₗᵢ[ℝ] WithLp 2 (U × V)) where
  toFun e :=
    { toLinearEquiv := (WithLp.linearEquiv 2 ℝ (U × V)).trans
        (((LinearEquiv.refl ℝ U).prodCongr e.toLinearEquiv).trans
          (WithLp.linearEquiv 2 ℝ (U × V)).symm)
      norm_map' := fun z => by
        change ‖(WithLp.toLp 2 (z.fst, e z.snd) : WithLp 2 (U × V))‖ = ‖z‖
        rw [WithLp.prod_norm_eq_of_L2, WithLp.prod_norm_eq_of_L2]
        change √(‖z.fst‖ ^ 2 + ‖e z.snd‖ ^ 2) = _
        rw [LinearIsometryEquiv.norm_map] }
  map_one' := rfl
  map_mul' _ _ := rfl

theorem sndIsometry_apply {U V : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] (e : V ≃ₗᵢ[ℝ] V) (z : WithLp 2 (U × V)) :
    sndIsometry U e z = WithLp.toLp 2 (z.fst, e z.snd) := rfl

/-- The unit quaternion `q ∈ SU(2)` acts on `ℝ³ × ℍ` by `(x, y) ↦ (x, q y)`. -/
noncomputable def leftAction : unitary ℍ[ℝ] →* (R3H ≃ₗᵢ[ℝ] R3H) :=
  (sndIsometry (EuclideanSpace ℝ (Fin 3))).comp leftMulIsometry

theorem leftAction_apply (q : unitary ℍ[ℝ]) (z : R3H) :
    leftAction q z = WithLp.toLp 2 (z.fst, (q : ℍ[ℝ]) * z.snd) := rfl

theorem leftAction_injective : Function.Injective leftAction := by
  intro p q h
  have h1 := congrArg (fun g : R3H ≃ₗᵢ[ℝ] R3H => (g (WithLp.toLp 2 (0, 1))).snd) h
  simp only [leftAction_apply] at h1
  exact Subtype.ext (by simpa using h1)

theorem finrank_R3H : finrank ℝ R3H = 7 := by
  rw [(WithLp.linearEquiv 2 ℝ (EuclideanSpace ℝ (Fin 3) × ℍ[ℝ])).finrank_eq,
    Module.finrank_prod, finrank_euclideanSpace_fin, Quaternion.finrank_eq_four]

/-- At a singularity `ℝ³ × ℂ²/Γ` the density is `1/|Γ|`. -/
theorem hasDensityAt_ade {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] {p : X}
    {Γ : Subgroup (unitary ℍ[ℝ])} [Finite Γ] (hp : HasQuotientSingularity p (Γ.map leftAction)) :
    HasDensityAt 7 (vol 7 X) p (Nat.card Γ : ℝ)⁻¹ := by
  have e := Γ.equivMapOfInjective leftAction leftAction_injective
  have : Finite (Γ.map leftAction) := Finite.of_equiv Γ e.toEquiv
  rw [Nat.card_congr e.toEquiv]
  exact hp.hasDensityAt finrank_R3H

/-- **(2.7)**: at a singularity `ℝ³ × ℂ²/Γ` the bound falls by the factor `|Γ|^{-1/7}`. -/
theorem formula_2_7 {X : Type w'} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (colding : ColdingVolume.{w, w'} 7)
    (hX : IsNoncollapsedLimit.{w, w'} 7 X) {p : X} {Γ : Subgroup (unitary ℍ[ℝ])} [Finite Γ]
    (hp : HasQuotientSingularity p (Γ.map leftAction)) :
    massNumber 7 X ≤ massBound 7 * (Nat.card Γ : ℝ) ^ (-(1 / 7) : ℝ) := by
  obtain ⟨d, -, hd, h⟩ := corollary_2_2_a (by norm_num) colding hX p
  rw [tendsto_nhds_unique hd (hasDensityAt_ade hp)] at h
  rw [Real.rpow_neg (Nat.cast_nonneg _), ← Real.inv_rpow (Nat.cast_nonneg _)]
  exact_mod_cast h

/-- The same without a quoted theorem about limits: the only facts about the space are the
inequality of Bishop and Gromov at the singular point and the form of the singularity. -/
theorem formula_2_7_of_isBishopGromovAt {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] {p : X} (h : IsBishopGromovAt 7 (vol 7 X) p) {Γ : Subgroup (unitary ℍ[ℝ])}
    [Finite Γ] (hp : HasQuotientSingularity p (Γ.map leftAction)) :
    massNumber 7 X ≤ massBound 7 * (Nat.card Γ : ℝ) ^ (-(1 / 7) : ℝ) := by
  have h1 := massNumber_le_of_isBishopGromovAt (by norm_num) h (hasDensityAt_ade hp)
  rw [Real.rpow_neg (Nat.cast_nonneg _), ← Real.inv_rpow (Nat.cast_nonneg _)]
  exact_mod_cast h1

/-! ### The table -/

private theorem massBound_mul_lt {q : ℕ} (hq : 0 < q) {b : ℝ} (hb : 0 < b)
    (h : (8.72345879 : ℝ) ^ 7 < b ^ 7 * q) : massBound 7 * (q : ℝ) ^ (-(1 / 7) : ℝ) < b := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have h1 : ((q : ℝ) ^ (-(1 / 7) : ℝ)) ^ 7 = (q : ℝ)⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hq'.le]
    norm_num [Real.rpow_neg_one]
  refine lt_of_pow_lt_pow_left₀ 7 hb.le ?_
  rw [mul_pow, h1, ← div_eq_mul_inv, div_lt_iff₀ hq']
  refine lt_of_le_of_lt ?_ h
  exact pow_le_pow_left₀ (massBound_pos (by norm_num)).le massBound_seven.2.le 7

/-- The table of Section 2.3. -/
theorem ade_table : ∀ q ∈ [((2 : ℕ), (7.9011 : ℝ)), (3, 7.4564), (5, 6.9317), (12, 6.1168),
    (24, 5.5401), (48, 5.0178), (120, 4.4022)],
    massBound 7 * (q.1 : ℝ) ^ (-(1 / 7) : ℝ) < q.2 ∧ q.2 < 8.4565 := by
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨massBound_mul_lt (by norm_num) (by norm_num) (by norm_num), by norm_num⟩
