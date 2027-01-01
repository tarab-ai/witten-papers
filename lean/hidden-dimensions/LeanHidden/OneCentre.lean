import Geomlib.MeasureTheory.BallSlab
import Geomlib.Spectral.RoundSphereVolume
import Geomlib.Spectral.ThinDisc
import LeanHidden.LipschitzTest

/-!
# Functions of the distance to one point

Context: pure mathematics (spectral geometry). Section 5.1 of the paper "One limit for the hidden
dimensions".

* `theorem_5_1`: Theorem 5.1 and Remark 5.2. There are closed `n`-manifolds with sectional curvature
  `≥ 0` and a point `p` for which the bound of Theorem 2.1 is nearly the best one for functions of
  the distance to `p`, and `m(M) ≤ 2π ω_{n-1} / ω_n^{(n-1)/n} + η`.

The manifold is the quotient of a thin ellipsoid of revolution by the antipodal map
(`Geomlib/Spectral/ThinDisc.lean`).
-/

open Set Filter Metric MeasureTheory MetricMeasure ThinEllipsoid
open scoped Topology NNReal ENNReal

noncomputable section

/-- A small number `ε`. -/
private theorem exists_eps (n : ℕ) {η c : ℝ} (hη : 0 < η) : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧
    (1 - η) * (1 + 2 * ε) ^ (n + 2) ≤ 1 ∧ (1 + 2 * ε) ^ n * c ≤ c + η := by
  have h1 : Tendsto (fun ε : ℝ => (1 - η) * (1 + 2 * ε) ^ (n + 2)) (𝓝[>] 0) (𝓝 (1 - η)) :=
    ((by fun_prop : Continuous fun ε : ℝ => (1 - η) * (1 + 2 * ε) ^ (n + 2)).tendsto' 0 _
      (by simp)).mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (fun ε : ℝ => (1 + 2 * ε) ^ n * c) (𝓝[>] 0) (𝓝 c) :=
    ((by fun_prop : Continuous fun ε : ℝ => (1 + 2 * ε) ^ n * c).tendsto' 0 _
      (by simp)).mono_left nhdsWithin_le_nhds
  obtain ⟨ε, h3, h4, h5⟩ := ((h1.eventually_lt_const (by linarith : 1 - η < 1)).and
    ((h2.eventually_lt_const (by linarith : c < c + η)).and
      (Ioc_mem_nhdsGT (zero_lt_one (α := ℝ))))).exists
  exact ⟨ε, h5.1, h5.2, h3.le, h4.le⟩

private theorem volume_real_closedBall (m : ℕ) {L : ℝ} (hL : 0 ≤ L) :
    (volume : Measure (EuclideanSpace ℝ (Fin m))).real (closedBall 0 L) = L ^ m * omega m := by
  rw [Measure.addHaar_real_closedBall _ _ hL, finrank_euclideanSpace_fin, omega]

section disc

variable {m : ℕ} {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1)

include h1 in
/-- The volume of the quotient of the thin ellipsoid. -/
private theorem le_vol_disc : radius ε ^ (m + 1) * omega (m + 1) ≤
    (1 + 2 * ε) ^ (m + 1) * (vol (m + 1) (Disc (m + 1) h0)).real univ := by
  have := isFiniteMeasure_vol (n := m + 1) h0 h1
  have h2 := map_proj_le (n := m + 1) h0 h1 univ
  rw [Measure.map_apply (lipschitzWith_proj h0 h1).continuous.measurable MeasurableSet.univ,
    preimage_univ, Measure.restrict_apply_univ, smul_apply, smul_eq_mul] at h2
  have h3 := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.coe_ne_top)
    (measure_ne_top _ _)) h2
  rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.coe_toReal, coe_factor h0] at h3
  rw [← volume_real_closedBall _ (radius_pos h0 h1).le]
  exact h3

include h1 in
/-- The bound for `m`. -/
private theorem massNumber_disc_le (hm : 0 < m) : massNumber (m + 1) (Disc (m + 1) h0) ≤
    (1 + 2 * ε) ^ (m + 1) *
      (2 * Real.pi * omega m / omega (m + 1) ^ ((m : ℝ) / ((m + 1 : ℕ) : ℝ))) := by
  have := isFiniteMeasure_vol (n := m + 1) h0 h1
  have hL := radius_pos h0 h1
  have h5 := le_vol_disc (m := m) h0 h1
  have hK := coe_factor h0
  rw [← hK] at h5 ⊢
  set K : ℝ≥0 := factor ε
  set L := radius ε
  have hK0 : K ≠ 0 := factor_ne_zero h0
  have hKpos : (0 : ℝ) < K := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hK0)
  set V := (vol (m + 1) (Disc (m + 1) h0)).real univ
  have hω := omega_pos (m + 1)
  have hω' := omega_pos m
  have hV : 0 < V := pos_of_mul_pos_right (lt_of_lt_of_le (by positivity) h5) (by positivity)
  -- the push-forward of the volume
  let b : ℝ≥0 := (volume (closedBall (0 : EuclideanSpace ℝ (Fin m)) L)).toNNReal
  have hb : (b : ℝ) = L ^ m * omega m := volume_real_closedBall m hL.le
  have h2 : (vol (m + 1) (Disc (m + 1) h0)).map (foldMap h0) ≤ (2 * b) • volume := by
    have hF := (lipschitzWith_foldMap (n := m + 1) h0 h1).continuous.measurable
    have hP := (lipschitzWith_proj (n := m + 1) h0 h1).continuous.measurable
    calc (vol (m + 1) (Disc (m + 1) h0)).map (foldMap h0)
        ≤ ((volume.restrict (closedBall 0 L)).map (proj h0 h1)).map (foldMap h0) :=
          Measure.map_mono (vol_le_map_proj h0 h1) hF
      _ = (volume.restrict (closedBall 0 L)).map
            (fun y : EuclideanSpace ℝ (Fin (m + 1)) => |y 0|) := by
          rw [Measure.map_map hF hP]
          refine Measure.map_congr ?_
          filter_upwards [ae_restrict_mem measurableSet_closedBall] with y hy
          exact foldMap_proj h0 h1 (mem_closedBall_zero_iff.1 hy)
      _ ≤ (2 * volume (closedBall (0 : EuclideanSpace ℝ (Fin m)) L)) • volume :=
          EuclideanSpace.map_abs_restrict_closedBall_le L
      _ = (2 * b) • volume := by
          have h3 : ((2 * b : ℝ≥0) : ℝ≥0∞) =
              2 * volume (closedBall (0 : EuclideanSpace ℝ (Fin m)) L) := by
            rw [ENNReal.coe_mul, ENNReal.coe_toNNReal measure_closedBall_lt_top.ne]
            rfl
          rw [← h3]
          rfl
  -- the function with the Lipschitz constant `1`
  have h3 : LipschitzWith 1 fun x : Disc (m + 1) h0 => (K : ℝ)⁻¹ * foldMap h0 x := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    have h4 := (lipschitzWith_foldMap (n := m + 1) h0 h1).dist_le_mul x y
    rw [Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos (inv_pos.2 hKpos), ← Real.dist_eq,
      NNReal.coe_one, one_mul, inv_mul_le_iff₀ hKpos]
    exact h4
  have h4 : (vol (m + 1) (Disc (m + 1) h0)).map (fun x => (K : ℝ)⁻¹ * foldMap h0 x) ≤
      (2 * b * K) • volume := by
    have hF := (lipschitzWith_foldMap (n := m + 1) h0 h1).continuous.measurable
    calc (vol (m + 1) (Disc (m + 1) h0)).map (fun x => (K : ℝ)⁻¹ * foldMap h0 x)
        = ((vol (m + 1) (Disc (m + 1) h0)).map (foldMap h0)).map fun t => (K : ℝ)⁻¹ * t :=
          (Measure.map_map (by fun_prop) hF).symm
      _ ≤ ((2 * b) • (volume : Measure ℝ)).map fun t => (K : ℝ)⁻¹ * t :=
          Measure.map_mono h2 (by fun_prop)
      _ = (2 * b * K) • volume := by
          have h5 : AEMeasurable (fun t : ℝ => (K : ℝ)⁻¹ * t) volume := by fun_prop
          rw [Measure.map_smul (hf := h5), Real.map_volume_mul_left (inv_ne_zero hKpos.ne'),
            inv_inv,
            abs_of_pos hKpos, ENNReal.ofReal_coe_nnreal]
          exact (mul_smul (2 * b) K (volume : Measure ℝ)).symm
  refine (massNumber_le_of_map_le m.succ_pos h3 h4).trans ?_
  have h6 : (((m + 1 : ℕ) : ℝ) - 1) = m := by push_cast; ring
  rw [Nat.succ_eq_add_one, h6, NNReal.coe_mul, NNReal.coe_mul, hb]
  set α : ℝ := (m : ℝ) / ((m + 1 : ℕ) : ℝ) with hα
  have hα0 : 0 ≤ α := by positivity
  have hpow : ∀ a : ℝ, 0 ≤ a → (a ^ (m + 1)) ^ α = a ^ m := fun a ha => by
    rw [← Real.rpow_natCast a (m + 1), ← Real.rpow_mul ha, hα,
      mul_div_cancel₀ _ (by positivity), Real.rpow_natCast]
  have h7 : L ^ m * omega (m + 1) ^ α ≤ (K : ℝ) ^ m * V ^ α := by
    have h8 := Real.rpow_le_rpow (by positivity) h5 hα0
    rwa [Real.mul_rpow (by positivity) hω.le, Real.mul_rpow (by positivity) hV.le,
      hpow _ hL.le, hpow _ hKpos.le] at h8
  have hωα : 0 < omega (m + 1) ^ α := by positivity
  rw [div_le_iff₀ (by positivity)]
  calc Real.pi * ((2 : ℝ≥0) * (L ^ m * omega m) * K)
      = 2 * Real.pi * omega m / omega (m + 1) ^ α * K * (L ^ m * omega (m + 1) ^ α) := by
        rw [NNReal.coe_ofNat]
        field_simp
    _ ≤ 2 * Real.pi * omega m / omega (m + 1) ^ α * K * ((K : ℝ) ^ m * V ^ α) := by gcongr
    _ = _ := by ring

end disc

/-- **Theorem 5.1 and Remark 5.2.** For every `η > 0` there are a closed `n`-manifold with sectional
curvature `≥ 0` and a point `p` such that: every function `f` in `L²` that depends only on the
distance to `p` and has mean `0` satisfies `E(f) ≥ (1 - η) j² (ω/V)^{2/n} ∫ f²`, where the energy
`E(f)` is `∫ |∇f|²` for `f ∈ H¹` and `∞` for the other functions; and
`m(M) ≤ 2π ω_{n-1} / ω_n^{(n-1)/n} + η`. -/
theorem theorem_5_1 {n : ℕ} (hn : 2 ≤ n) {η : ℝ} (hη : 0 < η) :
    ∃ (M : Type) (_ : MetricSpace M) (_ : MeasurableSpace M) (_ : BorelSpace M) (p : M),
      IsClosedSectionalNonneg n M ∧
      (∀ (f : Lp ℝ 2 (vol n M)) (h : ℝ → ℝ), (∀ᵐ x ∂vol n M, f x = h (dist x p)) →
        ∫ x, f x ∂vol n M = 0 →
          ENNReal.ofReal ((1 - η) * (besselZero n ^ 2 *
            (omega n / (vol n M).real univ) ^ (2 / n : ℝ)) * ∫ x, f x ^ 2 ∂vol n M) ≤
              cheegerEnergy (vol n M) f) ∧
      massNumber n M ≤ 2 * Real.pi * omega (n - 1) / omega n ^ ((n - 1) / n : ℝ) + η := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨ε, h0, h1, h2, h3⟩ := exists_eps (m + 1)
    (c := 2 * Real.pi * omega m / omega (m + 1) ^ ((m : ℝ) / ((m + 1 : ℕ) : ℝ))) hη
  refine ⟨Disc (m + 1) h0, inferInstance, inferInstance, inferInstance, proj h0 h1 0,
    Ellipsoid.isClosedSectionalNonneg_quotient, fun f h hf hf0 => ?_, ?_⟩
  · have := isFiniteMeasure_vol (n := m + 1) h0 h1
    have hL := radius_pos h0 h1
    set L := radius ε
    set K : ℝ := 1 + 2 * ε with hK
    have hK0 : 0 < K := by positivity
    have h4 := ofReal_mul_integral_sq_le_cheegerEnergy m.succ_pos hL (lipschitzWith_proj h0 h1)
      (fun y y' h => dist_proj_eq h0 h1 h)
      (pow_ne_zero _ (ENNReal.coe_ne_zero.2 (factor_ne_zero h0)))
      (ENNReal.pow_ne_top ENNReal.coe_ne_top) (vol_le_map_proj h0 h1) (map_proj_le h0 h1) f hf hf0
    have h5 := le_vol_disc (m := m) h0 h1
    set V := (vol (m + 1) (Disc (m + 1) h0)).real univ
    set S := ∫ x, f x ^ 2 ∂vol (m + 1) (Disc (m + 1) h0) with hS
    have hS0 : 0 ≤ S := integral_nonneg fun x => sq_nonneg _
    have hω := omega_pos (m + 1)
    have hV : 0 < V := pos_of_mul_pos_right (lt_of_lt_of_le (by positivity) h5) (by positivity)
    have h6 : (omega (m + 1) / V) ^ (2 / ((m + 1 : ℕ) : ℝ)) ≤ (K / L) ^ 2 := by
      have h7 : omega (m + 1) / V ≤ (K / L) ^ (m + 1) := by
        rw [div_pow, div_le_div_iff₀ hV (by positivity)]
        linarith
      calc (omega (m + 1) / V) ^ (2 / ((m + 1 : ℕ) : ℝ))
          ≤ ((K / L) ^ (m + 1)) ^ (2 / ((m + 1 : ℕ) : ℝ)) := by gcongr
        _ = (K / L) ^ 2 := by
            rw [← Real.rpow_natCast (K / L) (m + 1), ← Real.rpow_mul (by positivity),
              mul_div_cancel₀ _ (by positivity)]
            norm_num
    have h8 : (1 - η) * (besselZero (m + 1) ^ 2 *
        (omega (m + 1) / V) ^ (2 / ((m + 1 : ℕ) : ℝ))) * S ≤
          (besselZero (m + 1) / L) ^ 2 * S / K ^ (m + 1) := by
      rcases le_total (1 - η) 0 with h9 | h9
      · exact (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg h9 (by positivity))
          hS0).trans (by positivity)
      · rw [le_div_iff₀ (by positivity)]
        calc (1 - η) * (besselZero (m + 1) ^ 2 *
              (omega (m + 1) / V) ^ (2 / ((m + 1 : ℕ) : ℝ))) * S * K ^ (m + 1)
            ≤ (1 - η) * (besselZero (m + 1) ^ 2 * (K / L) ^ 2) * S * K ^ (m + 1) := by gcongr
          _ = ((1 - η) * K ^ (m + 1 + 2)) * ((besselZero (m + 1) / L) ^ 2 * S) := by
              rw [div_pow, div_pow]
              ring
          _ ≤ 1 * ((besselZero (m + 1) / L) ^ 2 * S) := by gcongr
          _ = _ := one_mul _
    refine (ENNReal.ofReal_le_ofReal h8).trans ?_
    rw [ENNReal.ofReal_div_of_pos (by positivity)]
    refine ENNReal.div_le_of_le_mul' (h4.trans_eq ?_)
    rw [hK, ← coe_factor h0, ENNReal.ofReal_pow NNReal.zero_le_coe, ENNReal.ofReal_coe_nnreal]
  · have h4 := massNumber_disc_le (m := m) h0 h1 (by omega)
    have h5 : (((m + 1 : ℕ) : ℝ) - 1) = m := by push_cast; ring
    rw [h5, Nat.add_sub_cancel]
    exact h4.trans h3

/-! ### The numbers of Remark 5.2 -/

private theorem omega_six : omega 6 = Real.pi ^ 3 / 6 := by
  simpa [Nat.factorial] using omega_two_mul 3

private theorem omega_eight : omega 8 = Real.pi ^ 4 / 24 := by
  simpa [Nat.factorial] using omega_two_mul 4

private theorem div_rpow_pow {x y : ℝ} (hy : 0 < y) :
    (x / y ^ (6 / 7 : ℝ)) ^ 7 = x ^ 7 / y ^ 6 := by
  rw [div_pow, ← Real.rpow_natCast (y ^ (6 / 7 : ℝ)), ← Real.rpow_mul hy.le,
    ← Real.rpow_natCast y]
  norm_num

private theorem mem_Ioo_of_pow {x y a b : ℝ} (hx : 0 < x) (hy : 0 < y) (hb : 0 < b)
    (h1 : a ^ 7 * y ^ 6 < x ^ 7) (h2 : x ^ 7 < b ^ 7 * y ^ 6) :
    x / y ^ (6 / 7 : ℝ) ∈ Ioo a b := by
  have h3 : 0 < x / y ^ (6 / 7 : ℝ) := by positivity
  constructor
  · refine lt_of_pow_lt_pow_left₀ 7 h3.le ?_
    rwa [div_rpow_pow hy, lt_div_iff₀ (by positivity)]
  · refine lt_of_pow_lt_pow_left₀ 7 hb.le ?_
    rwa [div_rpow_pow hy, div_lt_iff₀ (by positivity)]

/-- The numbers of Remark 5.2. -/
theorem remark_5_2_numbers :
    2 * Real.pi * omega 6 / omega 7 ^ (6 / 7 : ℝ) ∈ Ioo (8.5790 : ℝ) 8.5791 ∧
      2 * Real.pi * (7 * omega 7) / (8 * omega 8) ^ (6 / 7 : ℝ) ∈ Ioo (10.5221 : ℝ) 10.5222 ∧
      Real.pi * (7 * omega 7) / (8 * omega 8) ^ (6 / 7 : ℝ) ∈ Ioo (5.2610 : ℝ) 5.2611 := by
  have hπ := Real.pi_pos
  have h1 := Real.pi_gt_d6
  have h2 := Real.pi_lt_d6
  have h4 : (3.141592 : ℝ) ^ 4 < Real.pi ^ 4 := by gcongr
  have h4' : Real.pi ^ 4 < (3.141593 : ℝ) ^ 4 := by gcongr
  have h10 : (3.141592 : ℝ) ^ 10 < Real.pi ^ 10 := by gcongr
  have h10' : Real.pi ^ 10 < (3.141593 : ℝ) ^ 10 := by gcongr
  rw [omega_six, omega_seven, omega_eight]
  have h18 : 0 < Real.pi ^ 18 := by positivity
  have h24 : 0 < Real.pi ^ 24 := by positivity
  refine ⟨mem_Ioo_of_pow (by positivity) (by positivity) (by norm_num) ?_ ?_,
    mem_Ioo_of_pow (by positivity) (by positivity) (by norm_num) ?_ ?_,
    mem_Ioo_of_pow (by positivity) (by positivity) (by norm_num) ?_ ?_⟩
  · rw [show (2 * Real.pi * (Real.pi ^ 3 / 6)) ^ 7 = Real.pi ^ 10 / 3 ^ 7 * Real.pi ^ 18 by ring,
      show (8.5790 : ℝ) ^ 7 * (16 * Real.pi ^ 3 / 105) ^ 6 =
        8.5790 ^ 7 * (16 / 105) ^ 6 * Real.pi ^ 18 by ring]
    refine mul_lt_mul_of_pos_right (lt_trans ?_ ((div_lt_div_iff_of_pos_right (by norm_num)).2 h10))
      h18
    norm_num
  · rw [show (2 * Real.pi * (Real.pi ^ 3 / 6)) ^ 7 = Real.pi ^ 10 / 3 ^ 7 * Real.pi ^ 18 by ring,
      show (8.5791 : ℝ) ^ 7 * (16 * Real.pi ^ 3 / 105) ^ 6 =
        8.5791 ^ 7 * (16 / 105) ^ 6 * Real.pi ^ 18 by ring]
    refine mul_lt_mul_of_pos_right (((div_lt_div_iff_of_pos_right (by norm_num)).2 h10').trans ?_)
      h18
    norm_num
  · rw [show (2 * Real.pi * (7 * (16 * Real.pi ^ 3 / 105))) ^ 7 =
        (32 / 15) ^ 7 * Real.pi ^ 4 * Real.pi ^ 24 by ring,
      show (10.5221 : ℝ) ^ 7 * (8 * (Real.pi ^ 4 / 24)) ^ 6 =
        10.5221 ^ 7 / 3 ^ 6 * Real.pi ^ 24 by ring]
    refine mul_lt_mul_of_pos_right (lt_trans ?_ (mul_lt_mul_of_pos_left h4 (by norm_num))) h24
    norm_num
  · rw [show (2 * Real.pi * (7 * (16 * Real.pi ^ 3 / 105))) ^ 7 =
        (32 / 15) ^ 7 * Real.pi ^ 4 * Real.pi ^ 24 by ring,
      show (10.5222 : ℝ) ^ 7 * (8 * (Real.pi ^ 4 / 24)) ^ 6 =
        10.5222 ^ 7 / 3 ^ 6 * Real.pi ^ 24 by ring]
    refine mul_lt_mul_of_pos_right ((mul_lt_mul_of_pos_left h4' (by norm_num)).trans ?_) h24
    norm_num
  · rw [show (Real.pi * (7 * (16 * Real.pi ^ 3 / 105))) ^ 7 =
        (16 / 15) ^ 7 * Real.pi ^ 4 * Real.pi ^ 24 by ring,
      show (5.2610 : ℝ) ^ 7 * (8 * (Real.pi ^ 4 / 24)) ^ 6 =
        5.2610 ^ 7 / 3 ^ 6 * Real.pi ^ 24 by ring]
    refine mul_lt_mul_of_pos_right (lt_trans ?_ (mul_lt_mul_of_pos_left h4 (by norm_num))) h24
    norm_num
  · rw [show (Real.pi * (7 * (16 * Real.pi ^ 3 / 105))) ^ 7 =
        (16 / 15) ^ 7 * Real.pi ^ 4 * Real.pi ^ 24 by ring,
      show (5.2611 : ℝ) ^ 7 * (8 * (Real.pi ^ 4 / 24)) ^ 6 =
        5.2611 ^ 7 / 3 ^ 6 * Real.pi ^ 24 by ring]
    refine mul_lt_mul_of_pos_right ((mul_lt_mul_of_pos_left h4' (by norm_num)).trans ?_) h24
    norm_num

end
