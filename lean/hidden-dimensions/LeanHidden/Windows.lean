import Geomlib.Analysis.SpecialFunctions.BesselZeroBounds
import LeanHidden.DimensionThree
import LeanHidden.ExamplesSphere
import LeanHidden.Flat.Eight
import LeanHidden.Flat.LeechExample
import LeanHidden.Flat.Seven
import LeanHidden.Geodesics
import LeanHidden.Products
import LeanHidden.RicciFlat.Main
import LeanHidden.Strict
import LeanHidden.Three.Ball

/-!
# The table of windows

Context: pure mathematics (spectral geometry). Section 8.2 of the paper "One limit for the hidden
dimensions": for each class of spaces the supremum of `m` lies in the interval given there. Here are
the values of `m*₃` and `m*₈` in formula (1.3), and the rows of the table except two. The row
"holonomy `G₂`" is `FlatOrbifold.sSup_mass_g2` in `LeanHidden/Flat/JoyceManifolds.lean`. The row
"singular limits of holonomy `G₂`" is not in this file: its upper bound is in Theorem 7.1.

Quoted theorems, as named hypotheses: `ColdingVolume` and `VolumeRigidity` for `Ric ≥ 0`;
`BlichfeldtSeven` for flat tori; `ViazovskaFunction` and `CKMRVFunction` for flat orbifolds of
dimension `8` and `24`. Nothing is assumed for closed Ricci-flat manifolds and for flat orbifolds of
dimension `7`.

* `massBound_three`, `massBound_eight`: `m*₃ = 7.2433…` and `m*₈ = 9.0405…`.
* `massSup`: the supremum for `Ric ≥ 0`.
* `massSup_lt_massBound`: `sup m < m*_n` for `n ≥ 2` (Theorem 5.3).
* `windows_seven`, `windows_three`: the rows for `Ric ≥ 0`.
* `ricciFlatSup`, `windows_ricciFlat_seven`: closed Ricci-flat manifolds.
* `flatOrbifoldSup`, `windows_flatOrbifold_seven`, `_eight`, `_twentyFour`: flat orbifolds.
* `flatTorusSup`, `windows_flatTorus_seven`: flat tori.
* `flatTorus_three_lt_massSup`: in dimension `3` the best space is not a flat torus.
-/

open MeasureTheory Set MetricMeasure FlatOrbifold

noncomputable section

/-! ### The values of the bound -/

/-- The value of `m*₃`. -/
theorem massBound_three : massBound 3 ∈ Ioo (7.2433 : ℝ) 7.2434 := by
  have hπ := Real.pi_pos
  have hj := besselZero_pos three_pos
  have hp1 := Real.pi_gt_d6
  have hp2 := Real.pi_lt_d6
  obtain ⟨h1, h2⟩ := besselZero_three_mem_Ioo
  have h3 := massBound_pow three_pos
  rw [ThreePoints.omega_three] at h3
  constructor
  · refine lt_of_pow_lt_pow_left₀ 3 (massBound_pos three_pos).le ?_
    rw [h3]
    calc (7.2433 : ℝ) ^ 3 < 4.4934 ^ 3 * (4 * 3.141592 / 3) := by norm_num
      _ ≤ _ := by gcongr
  · refine lt_of_pow_lt_pow_left₀ 3 (by norm_num) ?_
    rw [h3]
    calc besselZero 3 ^ 3 * (4 * Real.pi / 3) ≤ 4.49341 ^ 3 * (4 * 3.141593 / 3) := by gcongr
      _ < _ := by norm_num

/-- The value of `m*₈`. -/
theorem massBound_eight : massBound 8 ∈ Ioo (9.0405 : ℝ) 9.0406 := by
  have hπ := Real.pi_pos
  have hj := besselZero_pos (n := 8) (by norm_num)
  have hp1 := Real.pi_gt_d6
  have hp2 := Real.pi_lt_d6
  obtain ⟨h1, h2⟩ := besselZero_eight_mem_Ioo
  have h3 := massBound_pow (n := 8) (by norm_num)
  have h4 : omega 8 = Real.pi ^ 4 / 24 := by
    rw [show (8 : ℕ) = 2 * 4 from rfl, omega_two_mul]
    norm_num [Nat.factorial]
  rw [h4] at h3
  constructor
  · refine lt_of_pow_lt_pow_left₀ 8 (massBound_pos (by norm_num)).le ?_
    rw [h3]
    calc (9.0405 : ℝ) ^ 8 < 7.5883 ^ 8 * (3.141592 ^ 4 / 24) := by norm_num
      _ ≤ _ := by gcongr
  · refine lt_of_pow_lt_pow_left₀ 8 (by norm_num) ?_
    rw [h3]
    calc besselZero 8 ^ 8 * (Real.pi ^ 4 / 24) ≤ 7.58835 ^ 8 * (3.141593 ^ 4 / 24) := by gcongr
      _ < _ := by norm_num

/-! ### Closed manifolds with `Ric ≥ 0` -/

/-- The supremum of `m` over the closed manifolds of dimension `n` with `Ric ≥ 0`. -/
def massSup (n : ℕ) : ℝ :=
  sSup {m | ∃ (M : Type) (_ : MetricSpace M) (_ : MeasurableSpace M) (_ : BorelSpace M),
    IsClosedRicciNonneg n M ∧ massNumber n M = m}

variable {n : ℕ}

theorem massNumber_le_massSup (hn : 0 < n) {M : Type}
    [MetricSpace M] [MeasurableSpace M] [BorelSpace M] (hM : IsClosedRicciNonneg n M) :
    massNumber n M ≤ massSup n := by
  refine le_csSup ⟨massBound n, ?_⟩ ⟨M, _, _, _, hM, rfl⟩
  rintro _ ⟨M, _, _, _, hM, rfl⟩
  exact massNumber_le_massBound hn hM

/-- The supremum is strictly smaller than the bound with one point. -/
theorem massSup_lt_massBound (hn : 2 ≤ n)
    (colding : ColdingVolume.{0, 0} n) (volume_rigidity : VolumeRigidity.{0, 0} n) :
    massSup n < massBound n := by
  obtain ⟨δ, hδ, h⟩ := theorem_5_3 hn colding volume_rigidity
  have h0 := massBound_pos (n := n) (by lia)
  refine (Real.sSup_le ?_ (sub_nonneg.2 (min_le_right δ (massBound n)))).trans_lt
    (sub_lt_self (massBound n) (lt_min hδ h0))
  rintro _ ⟨M, _, _, _, hM, rfl⟩
  exact (h M hM).trans (sub_le_sub_left (min_le_left _ _) _)

/-- **The window for `Ric ≥ 0` and `n = 7`.** -/
theorem windows_seven (colding : ColdingVolume.{0, 0} 7)
    (volume_rigidity : VolumeRigidity.{0, 0} 7) :
    8.4565 < massSup 7 ∧ massSup 7 < massBound 7 ∧ massBound 7 < 8.7235 := by
  obtain ⟨L, _, _, -, hL⟩ := exists_mass_torus_E₇
  have h1 := massNumber_le_massSup (by norm_num) (isClosedRicciNonneg_flatTorus L)
  rw [hL] at h1
  exact ⟨two_pi_mul_two_rpow_bounds.1.trans_le h1,
    massSup_lt_massBound (by norm_num) colding volume_rigidity,
    massBound_seven.2.trans (by norm_num)⟩

/-- **The window for `Ric ≥ 0` and `n = 3`.** -/
theorem windows_three (colding : ColdingVolume.{0, 0} 3)
    (volume_rigidity : VolumeRigidity.{0, 0} 3) :
    7.1018 < massSup 3 ∧ massSup 3 < massBound 3 ∧ massBound 3 < 7.2434 := by
  have hfin : Finite (binaryIcosahedral.map leftMul) :=
    inferInstanceAs (Finite (binaryIcosahedral.map (leftMulSphere quaternionEquiv)))
  obtain ⟨P, _, q, hq⟩ := exists_isMetricQuotient (binaryIcosahedral.map leftMul)
  let : MeasurableSpace P := borel P
  have : BorelSpace P := ⟨rfl⟩
  obtain ⟨hP, -, -, h1, -⟩ := massNumber_poincareSphere hq
  exact ⟨h1.trans_le (massNumber_le_massSup three_pos hP),
    massSup_lt_massBound (by norm_num) colding volume_rigidity, massBound_three.2⟩

/-- In dimension `3` every flat torus is below the supremum. -/
theorem flatTorus_three_lt_massSup
    (colding : ColdingVolume.{0, 0} 3) (volume_rigidity : VolumeRigidity.{0, 0} 3)
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin 3))) [DiscreteTopology L] [IsZLattice ℝ L] :
    massNumber 3 (Orbifold (translations L)) < massSup 3 := by
  have h1 := massNumber_flatTorus_three_lt L
  have h2 := (windows_three colding volume_rigidity).1
  exact (h1.1.trans_lt h1.2).trans ((by norm_num : (7.0527 : ℝ) < 7.1018).trans h2)

/-! ### Closed Ricci-flat manifolds -/

/-- The supremum of `m` over the closed Ricci-flat manifolds of dimension `n`. -/
def ricciFlatSup (n : ℕ) : ℝ :=
  sSup {m | ∃ (M : Type) (_ : MetricSpace M) (_ : MeasurableSpace M) (_ : BorelSpace M),
    IsClosedRicciFlat n M ∧ massNumber n M = m}

/-- **The window for closed Ricci-flat manifolds and `n = 7`.** The lower bound is the flat torus
`E₇`, the upper bound is Theorem 6.1. -/
theorem windows_ricciFlat_seven : 8.4565 < ricciFlatSup 7 ∧ ricciFlatSup 7 ≤ 8.72345852 := by
  have h1 : ∀ m ∈ {m | ∃ (M : Type) (_ : MetricSpace M) (_ : MeasurableSpace M) (_ : BorelSpace M),
      IsClosedRicciFlat 7 M ∧ massNumber 7 M = m}, m ≤ 8.72345852 := by
    rintro _ ⟨M, _, _, _, hM, rfl⟩
    exact (RicciFlat.theorem_6_1 hM).2
  obtain ⟨L, _, _, -, hL⟩ := exists_mass_torus_E₇
  have h2 : massNumber 7 (Orbifold (translations L)) ≤ ricciFlatSup 7 :=
    le_csSup ⟨_, h1⟩ ⟨_, _, _, _, isClosedRicciFlat_translations L finrank_euclideanSpace_fin, rfl⟩
  rw [hL] at h2
  exact ⟨two_pi_mul_two_rpow_bounds.1.trans_le h2, Real.sSup_le h1 (by norm_num)⟩

/-! ### Flat orbifolds -/

/-- The supremum of `m` over the compact flat orbifolds of dimension `n`. -/
def flatOrbifoldSup (n : ℕ) : ℝ :=
  sSup {m | ∃ (Γ : Subgroup (EuclideanSpace ℝ (Fin n) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin n)))
    (_ : IsCrystallographic Γ), massNumber n (Orbifold Γ) = m}

/-- The supremum of `m` over the flat tori of dimension `n`. -/
def flatTorusSup (n : ℕ) : ℝ :=
  sSup {m | ∃ (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) (_ : DiscreteTopology L)
    (_ : IsZLattice ℝ L), massNumber n (Orbifold (translations L)) = m}

/-- A bound for all flat orbifolds that a flat torus attains is the supremum. -/
private theorem flatOrbifoldSup_eq {b : ℝ}
    (h : ∀ (Γ : Subgroup (EuclideanSpace ℝ (Fin n) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin n)))
      [IsCrystallographic Γ], massNumber n (Orbifold Γ) ≤ b)
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) [DiscreteTopology L] [IsZLattice ℝ L]
    (hL : massNumber n (Orbifold (translations L)) = b) : flatOrbifoldSup n = b := by
  refine IsGreatest.csSup_eq ⟨⟨_, inferInstance, hL⟩, ?_⟩
  rintro _ ⟨Γ, _, rfl⟩
  exact h Γ

/-- **The window for flat orbifolds and `n = 7`.** Nothing is assumed. -/
theorem windows_flatOrbifold_seven : 8.4565 < flatOrbifoldSup 7 ∧ flatOrbifoldSup 7 ≤ 8.5825 := by
  have h1 : ∀ m ∈ {m | ∃ (Γ : Subgroup (EuclideanSpace ℝ (Fin 7) ≃ᵃⁱ[ℝ]
      EuclideanSpace ℝ (Fin 7))) (_ : IsCrystallographic Γ), massNumber 7 (Orbifold Γ) = m},
      m ≤ 8.5825 := by
    rintro _ ⟨Γ, _, rfl⟩
    exact mass_le_seven Γ
  obtain ⟨L, _, _, -, hL⟩ := exists_mass_torus_E₇
  have h2 : massNumber 7 (Orbifold (translations L)) ≤ flatOrbifoldSup 7 :=
    le_csSup ⟨_, h1⟩ ⟨_, inferInstance, rfl⟩
  rw [hL] at h2
  exact ⟨two_pi_mul_two_rpow_bounds.1.trans_le h2, Real.sSup_le h1 (by norm_num)⟩

/-- **The row for flat orbifolds and `n = 8`**: the supremum is `2π√2 = 8.8857…`, and the flat torus
`E₈` attains it. -/
theorem windows_flatOrbifold_eight (viazovska : ViazovskaFunction) :
    flatOrbifoldSup 8 = 2 * Real.pi * √2 ∧ flatOrbifoldSup 8 ∈ Ioo (8.8857 : ℝ) 8.8858 := by
  obtain ⟨L, _, _, -, hL⟩ := exists_mass_E₈
  have h1 := flatOrbifoldSup_eq (fun Γ _ => mass_le_eight viazovska Γ) L hL
  exact ⟨h1, h1 ▸ two_pi_mul_sqrt_two_bounds⟩

/-- **The row for flat orbifolds and `n = 24`**: the supremum is `4π = 12.5663…`, and the flat torus
of the Leech lattice attains it. -/
theorem windows_flatOrbifold_twentyFour (ckmrv : CKMRVFunction) :
    flatOrbifoldSup 24 = 4 * Real.pi ∧ flatOrbifoldSup 24 ∈ Ioo (12.5663 : ℝ) 12.5664 := by
  obtain ⟨L, hL⟩ := exists_isLeech
  obtain ⟨_, _⟩ := hL.isZLattice
  have h1 := flatOrbifoldSup_eq (fun Γ _ => mass_le_twentyFour ckmrv Γ) L
    (le_antisymm (mass_le_twentyFour ckmrv _) (by
      rw [massNumber_orbifold _ (by norm_num)]
      exact four_pi_le_mass_translations L hL))
  refine ⟨h1, ?_⟩
  rw [h1]
  constructor <;> linarith [Real.pi_gt_d6, Real.pi_lt_d6]

/-! ### Flat tori -/

/-- **The row for flat tori and `n = 7`**: the supremum is `2π · 2^{3/7} = 8.4565…`, and the flat
torus `E₇` attains it. -/
theorem windows_flatTorus_seven (blichfeldt : BlichfeldtSeven) :
    flatTorusSup 7 = 2 * Real.pi * 2 ^ (3 / 7 : ℝ) ∧ flatTorusSup 7 ∈ Ioo (8.4565 : ℝ) 8.4566 := by
  obtain ⟨L, h1, h2, -, hL⟩ := exists_mass_torus_E₇
  have h3 : flatTorusSup 7 = 2 * Real.pi * 2 ^ (3 / 7 : ℝ) := by
    refine IsGreatest.csSup_eq ⟨⟨L, h1, h2, hL⟩, ?_⟩
    rintro _ ⟨L', _, _, rfl⟩
    exact mass_torus_le_seven blichfeldt L'
  exact ⟨h3, h3 ▸ two_pi_mul_two_rpow_bounds⟩

end
