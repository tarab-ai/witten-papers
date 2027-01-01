/-
Copyright (c) 2027 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Manifold.Riemannian.ConeHolonomy
import LeanHidden.G2.FlatLimits
import LeanHidden.G2.LimitCone
import LeanHidden.G2.Links
import LeanHidden.G2.Main
import LeanHidden.G2.RowOne
import LeanHidden.G2.RowThree
import LeanHidden.G2.RowZero

/-!
# Theorem 7.1 (ii): the table of the singular points, and its consequences

Context (true and complete): pure mathematics, Riemannian geometry. Nothing here concerns
cryptography or security.

Paper: `papers/hidden-dimensions/hidden-dimensions.tex`, Theorem 7.1, Corollary 7.2, second sentence, and
Section 8.2, the row "singular limits". Let `x` be a singular point of density `d` of a limit of
closed manifolds with holonomy group `G₂`. By repeated passage to tangent cones one reaches a cone
`ℝᵏ × C(Z)`, `k = 3, 1, 0`, where `Z` is `S³ / Γ`, `Γ ⊂ SU(2)`, or a Sasaki-Einstein manifold, or
a nearly Kähler manifold that does not have constant curvature. The density of `x` is at most the
density `vol(Z) / vol(S^{6-k})` of the cone. So `d ≤ max(1/2, 16/27, Θ_NK)`.

"Nearly Kähler" means strictly nearly Kähler. The numbers `m*₇ (1/2)^{1/7} < 7.9011` and
`m*₇ (16/27)^{1/7} < 8.0952` are in `LeanHidden/G2/TableNumbers.lean`, `Θ_NK ≤ 1 - 1.1·10⁻⁷` is
`thetaNK_le`, and the last sentence of Theorem 7.1 is in `LeanHidden/G2/FlatLimits.lean`.

## What is quoted

* For the table: `ColdingVolumePointed`, `AndersonRegular`, `TangentConeIsCone`, `CheegerNaber`,
  `AndersonCone`, `CalabiYauConeVolume`.
* For the row "singular limits" also `CheegerColdingEigenvalue`.
* For Theorem 7.1 and Corollary 7.2 also `CheegerColdingEigenvalue`, `AndersonSmooth` and
  `JoyceFundamentalGroup`.

## Main statements

* `IsG2Limit.hasSingularTable`: the table, for every non-collapsed pointed limit.
* `HasSingularTable.le_max`, `HasSingularTable.massBound_le`: the bounds.
* `theorem_7_1_complete`: **Theorem 7.1**.
* `IsSingularG2Limit.massNumber_le`: the upper bound of the row "singular limits".
* `sSup_mem_g2MassNumbers_of_table`: **Corollary 7.2**, second sentence.
-/

open MeasureTheory Set Filter Metric Bundle Manifold MetricMeasure Module
open scoped ENNReal Topology Manifold ContDiff Quaternion

noncomputable section

variable {X : Type} [MetricSpace X]

/-! ### The table -/

/-- **The table of Theorem 7.1** for a singular point `x` of density `d`: a cone `Y = ℝᵏ × C(Z)`
that is reached from `x` by repeated passage to tangent cones, and one of the three rows

* `k = 3`, `Z = S³ / Γ` with a finite group `Γ ≠ 1` in `SU(2)`, and `d ≤ 1 / |Γ|`;
* `k = 1`, `Z` is Sasaki-Einstein, `C(Z)` a Calabi-Yau cone, and `d ≤ vol(Z) / vol(S⁵) ≤ 16 / 27`;
* `k = 0`, `Z` is nearly Kähler, not of constant curvature, and `d ≤ vol(Z) / vol(S⁶)`. -/
def HasSingularTable (x : X) (d : ℝ) : Prop :=
  ∃ (Y : Type) (_ : MetricSpace Y) (y : Y) (Z : Type) (_ : MetricSpace Z) (_ : MeasurableSpace Z)
    (_ : BorelSpace Z), IsIteratedCone x Y y ∧ ¬ IsRegularPoint 7 y ∧
    ((IsConeProduct 3 Z y ∧ ∃ Γ : Subgroup (unitary ℍ[ℝ]), Finite Γ ∧ Γ ≠ ⊥ ∧ IsADELink Γ Z ∧
        d ≤ (Nat.card Γ : ℝ)⁻¹) ∨
      (IsConeProduct 1 Z y ∧ IsClosedCalabiYauLink Z ∧ d ≤ linkRatio 5 Z ∧
        linkRatio 5 Z ≤ 16 / 27) ∨
      (IsConeProduct 0 Z y ∧ IsClosedNearlyKaehler Z ∧ ¬ IsClosedConstantCurvature 6 Z ∧
        d ≤ linkRatio 6 Z))

/-- **Theorem 7.1 (ii), the table**, for every non-collapsed pointed limit of closed manifolds
with holonomy `G₂`. -/
theorem IsG2Limit.hasSingularTable (colding : ColdingVolumePointed.{0, 0} 7)
    (regular : AndersonRegular.{0, 0} 7) (cone : TangentConeIsCone.{0, 0} 7)
    (cheeger_naber : CheegerNaber.{0, 0} 7) (anderson : AndersonCone.{0, 0} 7)
    (calabi_yau : CalabiYauConeVolume) {x₀ x : X} [MeasurableSpace X] [BorelSpace X]
    (h : IsG2Limit X x₀) (hx : ¬ IsRegularPoint 7 x) {d : ℝ}
    (hd : HasDensityAt 7 (vol 7 X) x d) :
    HasSingularTable x d := by
  obtain ⟨k, Y, _, _, _, y, Z, _, φ, d', hk, h1, h2, h3, h4, h5, h6, h7⟩ :=
    h.exists_last_cone colding regular cone cheeger_naber hx hd
  let : MeasurableSpace Z := borel Z
  have : BorelSpace Z := ⟨rfl⟩
  obtain ⟨M, _, _, _, p, f, v, hM, h8⟩ := (h.of_point x).of_isIteratedCone h1
  obtain ⟨m, hkm⟩ : ∃ m, k + m + 1 = 7 := ⟨6 - k, by omega⟩
  have hm : 3 ≤ m := by omega
  obtain ⟨_, _, _, _, _, _, i5, hRic⟩ :=
    (anderson M p Y y f v k m Z φ hkm (by omega) h8 h2 h4).1
  -- the density of the cone
  have hlink : linkRatio m Z = d' := by
    rw [← h5 1 one_pos]
    exact (IsConeParam.ballRatio_eq hkm (by omega)
      ⟨inferInstance, inferInstance, inferInstance, inferInstance, i5, trivial⟩ h2 one_pos).symm
  have hd' : d ≤ linkRatio m Z := h6.trans_eq hlink.symm
  have hne : linkRatio m Z ≠ 1 := by
    rw [hlink]
    linarith [gap_pos]
  have hG : ∀ z : Z, HasG2ConeHolonomy (𝓡 m) k z :=
    hasG2ConeHolonomy_of_limit anderson hM h8 hkm (by omega) h2 h4
  refine ⟨Y, inferInstance, y, Z, inferInstance, inferInstance, inferInstance, h1, h3, ?_⟩
  interval_cases k
  · -- `k = 0`
    obtain rfl : m = 6 := by omega
    refine .inr (.inr ⟨⟨φ, h2⟩, ⟨inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, i5, hRic, hasNearlyKaehler_of_hasG2ConeHolonomy hG⟩, ?_, hd'⟩)
    rintro ⟨-, -, _, _, _, _, _, hκ⟩
    exact hne (linkRatio_eq_one_of_hasCurvatureOne hκ
      (hasG2ConeHolonomy_of_limit anderson hM h8 hkm (by omega) h2 h4))
  · -- `k = 1`
    obtain rfl : m = 5 := by omega
    have hZ : IsClosedCalabiYauLink Z := ⟨inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, inferInstance, i5, hRic,
      fun z => (hG z).hasConeHolonomyIn_su3⟩
    exact .inr (.inl ⟨⟨φ, h2⟩, hZ, hd', (calabi_yau Z hZ).resolve_left hne⟩)
  · -- `k = 2`
    obtain ⟨z⟩ := (inferInstance : Nonempty Z)
    obtain ⟨w, hw, hw'⟩ := exists_fixed_of_two (hG z)
    exact absurd (linkRatio_eq_one_of_fixed (by omega) h2.dist_le_pi hw hw') hne
  · -- `k = 3`
    obtain rfl : m = 3 := by omega
    obtain ⟨Γ, hΓ, hΓ', hZ, h9⟩ := exists_isADELink hRic hG hne
    exact .inl ⟨⟨φ, h2⟩, Γ, hΓ, hΓ', hZ, hd'.trans_eq h9⟩

/-! ### The bounds -/

/-- **The bound of Theorem 7.1 (ii)** for the density. -/
theorem HasSingularTable.le_max {x : X} {d : ℝ} (h : HasSingularTable x d) :
    d ≤ max (max (1 / 2) (16 / 27)) thetaNK := by
  obtain ⟨Y, _, y, Z, _, _, _, -, -, h1 | h1 | h1⟩ := h
  · obtain ⟨-, Γ, _, hΓ, -, h2⟩ := h1
    have h3 : (2 : ℝ) ≤ Nat.card Γ := by
      exact_mod_cast Nat.succ_le_of_lt (Subgroup.one_lt_card_iff_ne_bot _ |>.2 hΓ)
    refine le_max_of_le_left (le_max_of_le_left (h2.trans ?_))
    rw [one_div]
    gcongr
  · exact le_max_of_le_left (le_max_of_le_right (h1.2.2.1.trans h1.2.2.2))
  · exact le_max_of_le_right (h1.2.2.2.trans (linkRatio_le_thetaNK h1.2.1 h1.2.2.1))

/-- The bound for `m`. The number `1/2` of the first row is not needed, as `1/2 < 16/27`. -/
theorem HasSingularTable.massBound_le {x : X} {d : ℝ} (h : HasSingularTable x d) (hd : 0 ≤ d) :
    massBound 7 * d ^ (1 / 7 : ℝ) ≤ massBound 7 * max (16 / 27) thetaNK ^ (1 / 7 : ℝ) := by
  have h1 := h.le_max
  rw [max_eq_right (show (1 / 2 : ℝ) ≤ 16 / 27 by norm_num)] at h1
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hd h1 (by norm_num))
    (massBound_pos (by norm_num)).le

/-! ### Theorem 7.1 -/

/-- **Theorem 7.1**: a sequence of closed manifolds with holonomy group `G₂`, volume `1` and
`m(M_i) → m > 0` has a subsequence that converges to a compact space `X` with `m(X) = m`. Either
`X` is a closed manifold with holonomy group `G₂` and is diffeomorphic to almost all manifolds of
the subsequence, or `X` has a singular point; then every singular point has a density
`d ≤ 1 - 2.9·10⁻⁷`, `d ≤ max(1/2, 16/27, Θ_NK)`, with `m ≤ m*₇ d^{1/7}`, and the table holds. -/
theorem theorem_7_1_complete (colding : ColdingVolumePointed.{0, 0} 7)
    (cheeger_colding : CheegerColdingEigenvalue.{0, 0} 7) (regular : AndersonRegular.{0, 0} 7)
    (smooth : AndersonSmooth.{0, 0} 7) (joyce : JoyceFundamentalGroup.{0})
    (cone : TangentConeIsCone.{0, 0} 7) (cheeger_naber : CheegerNaber.{0, 0} 7)
    (anderson : AndersonCone.{0, 0} 7) (calabi_yau : CalabiYauConeVolume) {M : ℕ → Type}
    [∀ i, MetricSpace (M i)] [∀ i, MeasurableSpace (M i)] [∀ i, BorelSpace (M i)]
    (hM : ∀ i, IsClosedG2 (M i))
    (hV : ∀ i, vol 7 (M i) univ = 1) {m : ℝ} (hm : 0 < m)
    (hlim : Tendsto (fun i => massNumber 7 (M i)) atTop (𝓝 m)) :
    ∃ (φ : ℕ → ℕ) (X : Type) (_ : MetricSpace X) (_ : MeasurableSpace X) (_ : BorelSpace X)
      (f : ∀ i, M (φ i) → X) (ε : ℕ → ℝ), StrictMono φ ∧ CompactSpace X ∧
      Tendsto ε atTop (𝓝 0) ∧ (∀ i, IsApproxIsometry (ε i) (f i)) ∧ massNumber 7 X = m ∧
      -- (i)
      ((IsClosedG2 X ∧ ∀ᶠ i in atTop, AreDiffeomorphic 7 X (M (φ i))) ∨
      -- (ii)
        (∃ x : X, ¬ IsRegularPoint 7 x) ∧ ∀ x : X, ¬ IsRegularPoint 7 x →
          ∃ d, HasDensityAt 7 (vol 7 X) x d ∧ d ≤ 1 - gap ∧
            d ≤ max (max (1 / 2) (16 / 27)) thetaNK ∧ m ≤ massBound 7 * d ^ (1 / 7 : ℝ) ∧
            HasSingularTable x d) := by
  obtain ⟨φ, X, _, _, _, f, ε, hφ, hX, hε, hf, hmX, h1⟩ := theorem_7_1 colding cheeger_colding
    regular smooth joyce joyce hM hV hm hlim
  refine ⟨φ, X, inferInstance, inferInstance, inferInstance, f, ε, hφ, hX, hε, hf, hmX,
    h1.imp_right fun ⟨h2, h3⟩ => ⟨h2, fun x hx => ?_⟩⟩
  obtain ⟨d, hd, hd1, hd2⟩ := h3 x hx
  have h4 : IsSingularG2Limit X := ⟨hX, h2, fun i => M (φ i), inferInstance, inferInstance,
    inferInstance, f, ε, fun i => hM _, fun i => hV _, hε, hf⟩
  have h5 := (h4.isG2Limit_and_massNumber_le colding cheeger_colding x).1.hasSingularTable colding
    regular cone cheeger_naber anderson calabi_yau hx hd
  exact ⟨d, hd, hd1, h5.le_max, hd2, h5⟩

/-! ### Section 8.2 and Corollary 7.2 -/

/-- **Section 8.2, the row "singular limits"**, upper bound. -/
theorem IsSingularG2Limit.massNumber_le (colding : ColdingVolumePointed.{0, 0} 7)
    (cheeger_colding : CheegerColdingEigenvalue.{0, 0} 7) (regular : AndersonRegular.{0, 0} 7)
    (cone : TangentConeIsCone.{0, 0} 7) (cheeger_naber : CheegerNaber.{0, 0} 7)
    (anderson : AndersonCone.{0, 0} 7) (calabi_yau : CalabiYauConeVolume)
    [MeasurableSpace X] [BorelSpace X] (h : IsSingularG2Limit X) :
    massNumber 7 X ≤ massBound 7 * max (16 / 27) thetaNK ^ (1 / 7 : ℝ) := by
  obtain ⟨x, hx⟩ := h.2.1
  obtain ⟨h1, h2⟩ := h.isG2Limit_and_massNumber_le colding cheeger_colding x
  obtain ⟨d, hd, hd0, -⟩ := h1.exists_hasDensityAt colding regular x
  exact (h2 d hd).trans ((h1.hasSingularTable colding regular cone cheeger_naber anderson
    calabi_yau hx hd).massBound_le hd0.le)

/-- **Corollary 7.2, second sentence**: if the supremum of `m` over the closed manifolds with
holonomy group `G₂` is larger than `m*₇ max(16/27, Θ_NK)^{1/7}`, it is attained. -/
theorem sSup_mem_g2MassNumbers_of_table (colding : ColdingVolumePointed.{0, 0} 7)
    (cheeger_colding : CheegerColdingEigenvalue.{0, 0} 7) (regular : AndersonRegular.{0, 0} 7)
    (smooth : AndersonSmooth.{0, 0} 7) (joyce : JoyceFundamentalGroup.{0})
    (cone : TangentConeIsCone.{0, 0} 7) (cheeger_naber : CheegerNaber.{0, 0} 7)
    (anderson : AndersonCone.{0, 0} 7) (calabi_yau : CalabiYauConeVolume)
    (h : massBound 7 * max (16 / 27) thetaNK ^ (1 / 7 : ℝ) < sSup g2MassNumbers) :
    sSup g2MassNumbers ∈ g2MassNumbers := by
  have h0 : 0 < massBound 7 * max (16 / 27) thetaNK ^ (1 / 7 : ℝ) :=
    mul_pos (massBound_pos (by norm_num))
      (Real.rpow_pos_of_pos (lt_max_of_lt_left (by norm_num)) _)
  obtain ⟨M, _, _, _, hM, hV, hlim⟩ := exists_tendsto_sSup_g2MassNumbers (h0.trans h)
  obtain ⟨φ, X, _, _, _, f, ε, -, hX, hε, hf, hmX, ⟨h1, -⟩ | ⟨h1, -⟩⟩ := theorem_7_1 colding
    cheeger_colding regular smooth joyce joyce hM hV (h0.trans h) hlim
  · exact ⟨X, inferInstance, inferInstance, inferInstance, h1, hmX⟩
  · have h2 : IsSingularG2Limit X := ⟨hX, h1, fun i => M (φ i), inferInstance, inferInstance,
      inferInstance, f, ε, fun i => hM _, fun i => hV _, hε, hf⟩
    exact absurd (hmX.symm.trans_le (h2.massNumber_le colding cheeger_colding regular cone
      cheeger_naber anderson calabi_yau)) (not_le.2 h)

end
