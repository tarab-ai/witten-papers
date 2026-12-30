/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Hodge.HomotopyExamples
import Geomlib.Hodge.PoincareDualityExamples

/-!
# The cohomology of shells, balls and the complement of a point

Let `V` be a Euclidean space of dimension `d ≥ 2` and `Q = V ∖ {0}`.

* `DeRhamCohomologyOn.bijective_restrict_of_homotopic`: if a map of `Q` into the open subset `O` is
  homotopic to the identity on `O` and on `Q`, then the restriction from `Q` to `O` is bijective.
* `DeRhamCohomologyOn.bijective_restrict_radial`, `bijective_restrict_shell`: **the shells
  `{a < |x| < b}` have the cohomology of `V ∖ {0}`**, by restriction, `0 ≤ a < b`.
* `DeRhamCohomologyOn.bijective_restrict_of_starConvex`, `bijective_restrict_ball`: balls have the
  cohomology of `V`, by restriction.
* `DeRhamCohomologyOn.bijective_restrict_zero`: in degree 0 the restriction to a connected subset
  is bijective.
* `subsingleton_deRham_compl_zero`: `H^k(V ∖ {0}) = 0` for `k ≠ 0, d - 1`. Together with
  `HodgeExamples.finrank_deRham_compl_zero` (`k = d - 1`) and `DeRhamCohomologyOn.finrank_zero`
  this gives all degrees: `finrank_deRham_compl_zero_eq`.

At the end: the shell `{1 < |x| < 2}` in dimension 4 has classes of degree 3, and none of them,
except 0, is the restriction of a class on the ball `{|x| < 2}`.
-/

open Set Module Metric Bundle
open scoped Manifold Topology

local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

/-! ### Restriction to a deformation retract -/

namespace DeRhamCohomologyOn

section general

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [BoundarylessManifold I M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ}
  {𝕜 : Type*} [RCLike 𝕜] [NormedSpace 𝕜 F] [SMulCommClass ℝ 𝕜 F] {O Q : Set M}

/-- If a map `g` of `Q` into the open subset `O` is homotopic to the identity, on `O` and on `Q`,
then the restriction from `Q` to `O` is bijective on the cohomology. -/
theorem bijective_restrict_of_homotopic [CompleteSpace F] {hO : IsOpen O} {hQ : IsOpen Q}
    (h : O ⊆ Q) {g : M → M} (hg : ContMDiffOn I I ∞ g Q) (hgO : MapsTo g Q O)
    (h1 : SmoothHomotopicOn I I g id O O) (h2 : SmoothHomotopicOn I I g id Q Q) :
    Function.Bijective (restrict (I := I) (F := F) (n := n) (𝕜 := 𝕜) (hV := hQ) (hU := hO) h) := by
  rw [restrict_eq_map]
  exact (equivOfSmoothHomotopicOn F n 𝕜 (f := id) (g := g) hO hQ contMDiffOn_id h hg hgO h1
    h2).bijective

/-- **Degree 0**: the restriction to a nonempty connected subset is bijective. -/
theorem bijective_restrict_zero {hO : IsOpen O} {hQ : IsOpen Q} (h : O ⊆ Q) (hOc : IsConnected O)
    (hQc : IsPreconnected Q) :
    Function.Bijective (restrict (I := I) (F := F) (n := 0) (𝕜 := 𝕜) (hV := hQ) (hU := hO) h) := by
  obtain ⟨x, hx⟩ := hOc.nonempty
  let e₁ := zeroEquivOfIsPreconnected (I := I) (F := F) (𝕜 := 𝕜) hQ hQc (h hx)
  let e₂ := zeroEquivOfIsPreconnected (I := I) (F := F) (𝕜 := 𝕜) hO hOc.isPreconnected hx
  refine (Function.Bijective.of_comp_iff' e₂.bijective _).1 ?_
  convert e₁.bijective using 1
  funext c
  obtain ⟨ω, rfl⟩ := mk_surjective c
  exact (zeroEquivOfIsPreconnected_mk _ hx _).trans (zeroEquivOfIsPreconnected_mk _ (h hx) ω).symm

end general

/-! ### Shells and balls -/

section euclidean

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {F : Type*}
  [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ} {𝕜 : Type*} [RCLike 𝕜] [NormedSpace 𝕜 F]
  [SMulCommClass ℝ 𝕜 F] [CompleteSpace F] {O Q : Set V}

/-- The radial homotopy from `r₀ x / |x|` to `x`, on a set without `0` which is given by a convex
condition on `|x|`. -/
theorem _root_.SmoothHomotopicOn.radial {J : Set ℝ} (hJ : Convex ℝ J) {r₀ : ℝ} (h0 : 0 < r₀)
    (hr : r₀ ∈ J) (hO : IsOpen O) (hOJ : ∀ x, x ∈ O ↔ x ≠ 0 ∧ ‖x‖ ∈ J) :
    SmoothHomotopicOn 𝓘(ℝ, V) 𝓘(ℝ, V) (fun x => (r₀ * ‖x‖⁻¹) • x) id O O := by
  let Φ (p : ℝ × V) : V := ((1 - p.1) * (r₀ * ‖p.2‖⁻¹) + p.1) • p.2
  have h1 : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, V)) 𝓘(ℝ, V) ∞ Φ (univ ×ˢ O) := by
    have h2 : ContMDiffOn 𝓘(ℝ, V) 𝓘(ℝ, ℝ) ∞ (fun x : V => r₀ * ‖x‖⁻¹) O := fun x hx =>
      (contDiffAt_const.mul ((contDiffAt_norm ℝ ((hOJ x).1 hx).1).inv
        (norm_ne_zero_iff.2 ((hOJ x).1 hx).1))).contMDiffAt.contMDiffWithinAt
    exact (((contMDiffOn_const.sub contMDiffOn_fst).mul (h2.comp contMDiffOn_snd
      mapsTo_snd_prod)).add contMDiffOn_fst).smul contMDiffOn_snd
  have h2 : MapsTo Φ (Icc (0 : ℝ) 1 ×ˢ O) O := fun p hp => by
    obtain ⟨h3, h4⟩ := (hOJ p.2).1 hp.2
    have h5 : 0 < ‖p.2‖ := norm_pos_iff.2 h3
    have h6 : 0 < (1 - p.1) * (r₀ * ‖p.2‖⁻¹) + p.1 := by
      obtain h7 | h7 := hp.1.1.eq_or_lt
      · rw [← h7]; simp only [sub_zero, one_mul, add_zero]; positivity
      · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 hp.1.2) (by positivity)) h7
    refine (hOJ _).2 ⟨smul_ne_zero h6.ne' h3, ?_⟩
    have h7 : ‖Φ p‖ = (1 - p.1) • r₀ + p.1 • ‖p.2‖ := by
      rw [norm_smul, Real.norm_of_nonneg h6.le, smul_eq_mul, smul_eq_mul]
      field_simp
    rw [h7]
    exact hJ hr h4 (sub_nonneg.2 hp.1.2) hp.1.1 (sub_add_cancel 1 p.1)
  refine (SmoothHomotopicOn.of_contMDiffOn hO h1 h2).congr (fun x _ => ?_) fun x _ => ?_
  · simp [Φ]
  · simp [Φ]

/-- **An open set which is given by a convex condition on `|x| > 0` has the cohomology of
`V ∖ {0}`**, by restriction. -/
theorem bijective_restrict_radial {J : Set ℝ} (hJ : Convex ℝ J) {r₀ : ℝ} (h0 : 0 < r₀)
    (hr : r₀ ∈ J) {hO : IsOpen O} (hOJ : ∀ x, x ∈ O ↔ x ≠ 0 ∧ ‖x‖ ∈ J) (h : O ⊆ {0}ᶜ) :
    Function.Bijective (restrict (I := 𝓘(ℝ, V)) (F := F) (n := n) (𝕜 := 𝕜)
      (hV := isOpen_compl_singleton (x := (0 : V))) (hU := hO) h) := by
  have h3 := SmoothHomotopicOn.radial (O := ({0}ᶜ : Set V)) convex_univ h0 (mem_univ _)
    isOpen_compl_singleton fun x => (and_iff_left (mem_univ _)).symm
  refine bijective_restrict_of_homotopic h h3.contMDiffOn_left (fun x hx => ?_)
    (.radial hJ h0 hr hO hOJ) h3
  have h4 : 0 < ‖x‖ := norm_pos_iff.2 hx
  refine (hOJ _).2 ⟨smul_ne_zero (mul_pos h0 (inv_pos.2 h4)).ne' hx, ?_⟩
  rwa [norm_smul, Real.norm_of_nonneg (mul_pos h0 (inv_pos.2 h4)).le,
    inv_mul_cancel_right₀ h4.ne']

/-- **The shell `{a < |x| < b}` has the cohomology of `V ∖ {0}`**, by restriction. -/
theorem bijective_restrict_shell {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    {hO : IsOpen {x : V | a < ‖x‖ ∧ ‖x‖ < b}} (h : {x : V | a < ‖x‖ ∧ ‖x‖ < b} ⊆ {0}ᶜ) :
    Function.Bijective (restrict (I := 𝓘(ℝ, V)) (F := F) (n := n) (𝕜 := 𝕜)
      (hV := isOpen_compl_singleton (x := (0 : V))) (hU := hO) h) :=
  bijective_restrict_radial (convex_Ioo a b) (r₀ := (a + b) / 2) (by linarith)
    ⟨by linarith, by linarith⟩ (fun _ => ⟨fun hx => ⟨h hx, hx⟩, fun hx => hx.2⟩) h

omit [InnerProductSpace ℝ V] in
/-- Between open sets that are star-shaped with respect to the same point the restriction is
bijective. -/
theorem bijective_restrict_of_starConvex [NormedSpace ℝ V] {x₀ : V} {hO : IsOpen O} {hQ : IsOpen Q}
    (hOs : StarConvex ℝ x₀ O) (hQs : StarConvex ℝ x₀ Q) (hx : x₀ ∈ O) (h : O ⊆ Q) :
    Function.Bijective (restrict (I := 𝓘(ℝ, V)) (F := F) (n := n) (𝕜 := 𝕜) (hV := hQ) (hU := hO)
      h) :=
  bijective_restrict_of_homotopic h (g := fun _ => x₀) contMDiffOn_const (fun _ _ => hx)
    (SmoothHomotopicOn.of_starConvex hO hOs).symm (SmoothHomotopicOn.of_starConvex hQ hQs).symm

omit [InnerProductSpace ℝ V] in
/-- Balls have the cohomology of the whole space, by restriction. -/
theorem bijective_restrict_ball [NormedSpace ℝ V] (x₀ : V) {b : ℝ} (hb : 0 < b) :
    Function.Bijective (restrict (I := 𝓘(ℝ, V)) (F := F) (n := n) (𝕜 := 𝕜)
      (hV := isOpen_univ) (hU := isOpen_ball) (subset_univ (ball x₀ b))) :=
  bijective_restrict_of_starConvex ((convex_ball x₀ b).starConvex (mem_ball_self hb))
    (starConvex_univ x₀) (mem_ball_self hb) _

end euclidean

end DeRhamCohomologyOn

/-! ### The complement of a point -/

section punctured

variable (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℝ F] (𝕜 : Type*) [RCLike 𝕜]
  [InnerProductSpace 𝕜 F] [IsScalarTower ℝ 𝕜 F] [FiniteDimensional 𝕜 F] {k : ℕ}

/-- `H^k(V ∖ {0}) = 0` for `k ≠ 0` and `k ≠ d - 1`, where `d ≥ 1` is the dimension. -/
theorem subsingleton_deRham_compl_zero (hd : 1 ≤ finrank ℝ V) (h0 : k ≠ 0)
    (hk : k + 1 ≠ finrank ℝ V) : Subsingleton
      (DeRhamCohomologyOn 𝓘(ℝ, V) F k 𝕜 (isOpen_compl_singleton (x := (0 : V)))) := by
  have := FiniteDimensional.completeSpace 𝕜 F
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hd
  have : Fact (finrank ℝ V = m + 1) := ⟨hm⟩
  refine (DeRhamCohomology.puncturedEquivSphere V m F k 𝕜).toEquiv.subsingleton_congr.2 ?_
  obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0
  obtain h | h : l + 1 < m ∨ m < l + 1 := by omega
  · exact HodgeExamples.subsingleton_deRham_sphere V F 𝕜 h
  · exact DeRhamCohomologyOn.subsingleton_of_finrank_lt (by simpa using h) isOpen_univ

/-- **The cohomology of `V ∖ {0}` in dimension `d ≥ 2`**: one copy of the coefficients in degree 0
and one in degree `d - 1`. -/
theorem finrank_deRham_compl_zero_eq (hd : 2 ≤ finrank ℝ V) (k : ℕ) :
    finrank 𝕜 (DeRhamCohomologyOn 𝓘(ℝ, V) F k 𝕜 (isOpen_compl_singleton (x := (0 : V)))) =
      if k = 0 ∨ k + 1 = finrank ℝ V then finrank 𝕜 F else 0 := by
  split_ifs with h
  · obtain rfl | h := h
    · have h1 : IsConnected ({0}ᶜ : Set V) := isConnected_compl_singleton_of_one_lt_rank (by
        rw [← finrank_eq_rank]; exact_mod_cast hd) 0
      exact DeRhamCohomologyOn.finrank_zero _ h1.isPreconnected h1.nonempty
    · exact HodgeExamples.finrank_deRham_compl_zero V F 𝕜 hd h
  · rw [not_or] at h
    have := subsingleton_deRham_compl_zero V F 𝕜 (by omega) h.1 h.2
    exact finrank_zero_of_subsingleton

/-- **Example**: in dimension 4 the shell `{1 < |x| < 2}` has classes of degree 3 which are not 0,
and the restriction from the ball `{|x| < 2}` to the shell is zero in this degree. -/
example (hV : finrank ℝ V = 4) (hO : IsOpen {x : V | 1 < ‖x‖ ∧ ‖x‖ < 2})
    (h : {x : V | 1 < ‖x‖ ∧ ‖x‖ < 2} ⊆ ball 0 2) :
    finrank ℝ (DeRhamCohomologyOn 𝓘(ℝ, V) ℝ 3 ℝ hO) = 1 ∧
      ∀ c : DeRhamCohomologyOn 𝓘(ℝ, V) ℝ 3 ℝ (isOpen_ball (x := (0 : V)) (ε := 2)),
        c.restrict (hU := hO) h = 0 := by
  have h0 : {x : V | 1 < ‖x‖ ∧ ‖x‖ < 2} ⊆ {0}ᶜ := fun x hx =>
    norm_pos_iff.1 (one_pos.trans hx.1)
  constructor
  · rw [← (LinearEquiv.ofBijective _ (DeRhamCohomologyOn.bijective_restrict_shell (F := ℝ) (n := 3)
      (𝕜 := ℝ) zero_le_one one_lt_two (hO := hO) h0)).finrank_eq,
      finrank_deRham_compl_zero_eq V ℝ ℝ (by omega), ite_eq_left (Or.inr (by omega)), finrank_self]
  · intro c
    have := DeRhamCohomologyOn.subsingleton_of_starConvex (F := ℝ) (𝕜 := ℝ) (n := 2)
      (isOpen_ball (x := (0 : V)) (ε := 2)) ((convex_ball 0 2).starConvex (mem_ball_self two_pos))
    rw [Subsingleton.elim c 0, map_zero]

variable {V F} in
/-- **Example**: a ball has the cohomology of the space. In degree 0 the dimension is that of `F`,
and in the positive degrees it is 0. -/
example (x₀ : V) {b : ℝ} (hb : 0 < b) :
    finrank 𝕜 (DeRhamCohomologyOn 𝓘(ℝ, V) F 0 𝕜 (isOpen_ball (x := x₀) (ε := b))) = finrank 𝕜 F ∧
      finrank 𝕜 (DeRhamCohomologyOn 𝓘(ℝ, V) F (k + 1) 𝕜 (isOpen_ball (x := x₀) (ε := b))) = 0 := by
  have := FiniteDimensional.completeSpace 𝕜 F
  rw [← (LinearEquiv.ofBijective _ (DeRhamCohomologyOn.bijective_restrict_ball (F := F) (n := 0)
      (𝕜 := 𝕜) x₀ hb)).finrank_eq,
    ← (LinearEquiv.ofBijective _ (DeRhamCohomologyOn.bijective_restrict_ball (F := F) (n := k + 1)
      (𝕜 := 𝕜) x₀ hb)).finrank_eq]
  have := DeRhamCohomologyOn.subsingleton_of_starConvex (F := F) (𝕜 := 𝕜) (n := k)
    (isOpen_univ (X := V)) (convex_univ.starConvex (mem_univ x₀))
  exact ⟨DeRhamCohomologyOn.finrank_zero _ isPreconnected_univ univ_nonempty,
    finrank_zero_of_subsingleton⟩

end punctured
