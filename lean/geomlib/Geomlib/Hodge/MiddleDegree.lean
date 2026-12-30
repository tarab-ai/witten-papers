/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Hodge.Duality
import Geomlib.Hodge.Compact
import Geomlib.Hodge.Star

/-!
# Harmonic forms in `L²` and the cohomology, the middle degree

Let `M` be a Riemannian manifold, which need not be complete. Every closed form `z` in `L²` differs
from its projection `Πz` to the harmonic forms by a form `dv` with `v` locally in `L²`
(`LpForm.sub_starProjection_harmonic_mem_locExact`). In general `v` is not in `L²`, and `Πz` may be
different from zero for an exact form `z` with compact support.

In the middle degree `n` of an oriented manifold of dimension `2 n` more is true for a form `Πz`
with `*Πz = c Πz`. Such a relation holds for all harmonic forms of degree `n` in many cases of
interest, for example if all of them are self-dual, or all of them anti-self-dual.

* `LpForm.mem_locExact_of_mem_orthogonal_harmonic`: a closed form in `L²` that is orthogonal to the
  harmonic forms is exact locally in `L²`.
* `LpForm.norm_starProjection_harmonic_sq`: `‖Πz‖² = (-1)^n c ⟪z, *z⟫` for a closed form `z` with
  compact support, if `*Πz = c Πz`.
* `LpForm.starProjection_harmonic_eq_zero_iff`: then `Πz = 0` if and only if `z` is exact locally in
  `L²`.
* `LpForm.mem_locExact_iff_forall_starProjection`: a harmonic form `h` with `*h = c h` is exact
  locally in `L²` if and only if it is orthogonal to all `Πz`.
* `LpForm.sq_eq_of_hodgeStar_eq`: if `*h = c h` and `h ≠ 0`, then `c² = (-1)^n`.
* `LpForm.eq_zero_of_mem_closure_of_hodgeStar_mem_locExact`: vanishing by cutting off, in all
  degrees.
-/

open Set Filter MeasureTheory Module Bundle
open scoped Manifold Topology ManifoldOrientation

local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [MeasurableSpace M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [BorelSpace M] [IsManifold I ∞ M] [BoundarylessManifold I M] [SecondCountableTopology M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F] {k l n : ℕ}
  {μ : Measure M} {O L : Set M}
  {o : ∀ x : M, Orientation ℝ (TangentSpace I x) (Fin (finrank ℝ E))}
  {𝕜 : Type*} [RCLike 𝕜] [InnerProductSpace 𝕜 F] [IsScalarTower ℝ 𝕜 F]

local notation "⟪" x ", " y "⟫" => inner 𝕜 x y

namespace LpForm

/-! ### Closed forms orthogonal to the harmonic forms -/

open scoped LinearPMap in
private theorem mem_ker_codiff_of_mem_orthogonal (hμ : IsLocallyHaarOn I univ μ)
    {b : LpForm I F (n + 1) 2 μ} (hb : b ∈ (extDeriv I F (n + 1) 2 μ univ 𝕜).kerᗮ) :
    b ∈ (codiff I F n μ univ 𝕜).ker := by
  have h1 := LinearPMap.orthogonal_ker_le_ker_adjoint (A := extDeriv I F n 2 μ univ 𝕜)
    (B := extDeriv I F (n + 1) 2 μ univ 𝕜) (fun x => extDeriv_mem_ker_extDeriv hμ x)
    (dense_domain_extDeriv hμ ENNReal.ofNat_ne_top)
  exact h1 hb

/-- A coclosed form with compact support is the sum of a harmonic form and of a form orthogonal to
the closed forms. -/
theorem compactCoclosed_le_harmonic_sup (hμ : IsLocallyHaarOn I univ μ) (n : ℕ) :
    compactCoclosed I F μ univ 𝕜 n ≤
      harmonic I F μ univ 𝕜 n ⊔ (extDeriv I F n 2 μ univ 𝕜).kerᗮ := by
  intro φ hφ
  have h0 : CompleteSpace (extDeriv I F n 2 μ univ 𝕜).ker :=
    (LinearPMap.isClosed_ker (T := extDeriv I F n 2 μ univ 𝕜)
      (isClosed_extDeriv hμ)).completeSpace_coe
  obtain ⟨a, ha, b, hb, h⟩ := Submodule.exists_add_mem_mem_orthogonal
    (K := (extDeriv I F n 2 μ univ 𝕜).ker) φ
  have h1 : a ∈ harmonic I F μ univ 𝕜 n := by
    cases n with
    | zero => exact ha
    | succ n =>
      have h2 : φ ∈ (codiff I F n μ univ 𝕜).ker :=
        LinearPMap.mem_ker_iff_mem_graph.2 (mem_compactCoclosed_succ_iff.1 hφ).2
      have h3 := Submodule.sub_mem _ h2 (mem_ker_codiff_of_mem_orthogonal hμ hb)
      rw [h, add_sub_cancel_right] at h3
      rw [harmonic_succ]
      exact Submodule.mem_inf.2 ⟨ha, h3⟩
  rw [h]
  exact Submodule.add_mem_sup h1 hb

/-- A closed form in `L²` orthogonal to the harmonic forms is orthogonal to all coclosed forms with
compact support. -/
theorem inner_eq_zero_of_mem_orthogonal_harmonic (hμ : IsLocallyHaarOn I univ μ)
    {z φ : LpForm I F n 2 μ} (hz : z ∈ (extDeriv I F n 2 μ univ 𝕜).ker)
    (h : z ∈ (harmonic I F μ univ 𝕜 n)ᗮ) (hφ : φ ∈ compactCoclosed I F μ univ 𝕜 n) :
    ⟪z, φ⟫ = 0 := by
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 (compactCoclosed_le_harmonic_sup hμ n hφ)
  rw [inner_add_right, (Submodule.mem_orthogonal' _ _).1 h a ha,
    (Submodule.mem_orthogonal _ _).1 hb z hz, add_zero]

/-- **A closed form in `L²` that is orthogonal to the harmonic forms is exact locally in `L²`**: it
is `dv` with `v` locally in `L²`. The manifold is arbitrary; in general `v` is not in `L²`. -/
theorem mem_locExact_of_mem_orthogonal_harmonic [FiniteDimensional 𝕜 F]
    (hμ : IsLocallyHaarOn I univ μ) {z : LpForm I F n 2 μ}
    (hz : z ∈ (extDeriv I F n 2 μ univ 𝕜).ker) (h : z ∈ (harmonic I F μ univ 𝕜 n)ᗮ) :
    (z : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F) ∈ locExact I F μ 𝕜 isOpen_univ n :=
  (mem_locExact_iff hμ isOpen_univ (z.memLpForm.locMemLpFormOn univ)).2 fun φ hφ => by
    rw [← inner_def, inner_eq_zero_of_mem_orthogonal_harmonic hμ hz h hφ]

/-- The harmonic forms are a closed subspace of `L²`. -/
theorem isClosed_harmonic (hμ : IsLocallyHaarOn I O μ) (n : ℕ) :
    IsClosed (harmonic I F μ O 𝕜 n : Set (LpForm I F n 2 μ)) := by
  cases n with
  | zero => exact LinearPMap.isClosed_ker (T := extDeriv I F 0 2 μ O 𝕜) (isClosed_extDeriv hμ)
  | succ n =>
    rw [harmonic_succ, Submodule.coe_inf]
    exact (LinearPMap.isClosed_ker (T := extDeriv I F (n + 1) 2 μ O 𝕜) (isClosed_extDeriv hμ)).inter
      (LinearPMap.isClosed_ker (T := codiff I F n μ O 𝕜) (isClosed_codiff hμ))

/-- **Every class of closed forms locally in `L²` with a representative `z` in `L²` contains a
harmonic form in `L²`**: the orthogonal projection of `z` to the harmonic forms. No completeness is
assumed. -/
theorem sub_starProjection_harmonic_mem_locExact [FiniteDimensional 𝕜 F]
    [(harmonic I F μ univ 𝕜 n).HasOrthogonalProjection]
    (hμ : IsLocallyHaarOn I univ μ) {z : LpForm I F n 2 μ}
    (hz : z ∈ (extDeriv I F n 2 μ univ 𝕜).ker) :
    (↑(z - (harmonic I F μ univ 𝕜 n).starProjection z) :
      ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F) ∈ locExact I F μ 𝕜 isOpen_univ n :=
  mem_locExact_of_mem_orthogonal_harmonic hμ (Submodule.sub_mem _ hz
    (harmonic_le_ker n (Submodule.starProjection_apply_mem _ z)))
      (Submodule.sub_starProjection_mem_orthogonal z)

/-! ### The star operator and the inner product -/

omit [T2Space M] [CompleteSpace F] in
/-- `⟪u, *z⟫ = (-1)^(k l) ⟪*u, z⟫`. -/
theorem inner_hodgeStar_right (ho : IsOrientationOn I o univ) (h : k + l = finrank ℝ E)
    (h' : l + k = finrank ℝ E) (u : LpForm I F k 2 (riemannianVolume I M))
    (z : LpForm I F l 2 (riemannianVolume I M)) :
    ⟪u, hodgeStar 𝕜 ho (by simp) h z⟫ =
      (-1) ^ (k * l) * ⟪hodgeStar 𝕜 ho (by simp) h' u, z⟫ := by
  rw [← (hodgeStar 𝕜 ho (by simp) h').inner_map_map u, hodgeStar_hodgeStar, mul_comm k l]
  rcases Nat.even_or_odd (l * k) with h1 | h1
  · rw [h1.neg_one_pow, h1.neg_one_pow, one_smul, one_mul]
  · rw [h1.neg_one_pow, h1.neg_one_pow, neg_one_smul, inner_neg_right, neg_one_mul]

/-- **`*z` is coclosed with compact support if and only if `z` is closed with compact support.** -/
theorem hodgeStar_mem_compactCoclosed_univ_iff (ho : IsOrientationOn I o univ)
    (h : k + l = finrank ℝ E) {z : LpForm I F l 2 (riemannianVolume I M)} :
    hodgeStar 𝕜 ho (by simp) h z ∈ compactCoclosed I F (riemannianVolume I M) univ 𝕜 k ↔
      z ∈ compactlySupportedIn I F l 2 (riemannianVolume I M) univ 𝕜 ⊓
        (extDeriv I F l 2 (riemannianVolume I M) univ 𝕜).ker := by
  rw [hodgeStar_mem_compactCoclosed_iff ho isOpen_univ h, Submodule.mem_inf,
    mem_ker_extDeriv_iff isLocallyHaarOn_riemannianVolume]

/-- **Vanishing by cutting off.** Let `h` be a limit in `L²` of closed forms with compact support,
and let `*h` be exact locally in `L²`. Then `h = 0`. -/
theorem eq_zero_of_mem_closure_of_hodgeStar_mem_locExact [FiniteDimensional 𝕜 F]
    (ho : IsOrientationOn I o univ) (h : k + l = finrank ℝ E)
    {u : LpForm I F l 2 (riemannianVolume I M)}
    (hu : u ∈ (compactlySupportedIn I F l 2 (riemannianVolume I M) univ 𝕜 ⊓
      (extDeriv I F l 2 (riemannianVolume I M) univ 𝕜).ker).topologicalClosure)
    (h1 : (hodgeStar 𝕜 ho (by simp) h u : ∀ x : M, TangentSpace I x [⋀^Fin k]→L[ℝ] F) ∈
      locExact I F (riemannianVolume I M) 𝕜 isOpen_univ k) : u = 0 := by
  have hμ := isLocallyHaarOn_riemannianVolume (I := I) (M := M)
  have h2 : u ∈ (compactlySupportedIn I F l 2 (riemannianVolume I M) univ 𝕜 ⊓
      (extDeriv I F l 2 (riemannianVolume I M) univ 𝕜).ker)ᗮ := by
    refine (Submodule.mem_orthogonal' _ _).2 fun s hs => ?_
    rw [← (hodgeStar 𝕜 ho (by simp) h).inner_map_map u s, inner_def]
    exact (mem_locExact_iff hμ isOpen_univ ((LpForm.memLpForm _).locMemLpFormOn univ)).1 h1 _
      ((hodgeStar_mem_compactCoclosed_univ_iff ho h).2 hs)
  rw [← Submodule.orthogonal_closure] at h2
  exact inner_self_eq_zero.1 ((Submodule.mem_orthogonal _ _).1 h2 u hu)

/-! ### The middle degree -/

section middle

instance : (harmonic I F (riemannianVolume I M) univ 𝕜 n).HasOrthogonalProjection :=
  have : CompleteSpace (harmonic I F (riemannianVolume I M) univ 𝕜 n) :=
    (isClosed_harmonic isLocallyHaarOn_riemannianVolume n).completeSpace_coe
  inferInstance

omit [T2Space M] [CompleteSpace F] in
/-- If `*h = c h` for a form `h ≠ 0` of the middle degree, then `|c| = 1`. -/
theorem norm_eq_one_of_hodgeStar_eq (ho : IsOrientationOn I o univ) (hn : n + n = finrank ℝ E)
    {c : 𝕜} {h : LpForm I F n 2 (riemannianVolume I M)}
    (h1 : hodgeStar 𝕜 ho (by simp) hn h = c • h) (h0 : h ≠ 0) : ‖c‖ = 1 := by
  have h2 := (hodgeStar 𝕜 ho (by simp) hn).norm_map h
  rw [h1, norm_smul] at h2
  exact (mul_eq_right₀ (norm_ne_zero_iff.2 h0)).1 h2

omit [T2Space M] [CompleteSpace F] in
/-- If `*h = c h` for a form `h ≠ 0` of the middle degree `n`, then `c² = (-1)^n`. So for real
scalars and odd `n`, for example on a surface, only `h = 0` has this property, and for even `n` the
number `c` is `1` or `-1`. -/
theorem sq_eq_of_hodgeStar_eq (ho : IsOrientationOn I o univ) (hn : n + n = finrank ℝ E)
    {c : 𝕜} {h : LpForm I F n 2 (riemannianVolume I M)}
    (h1 : hodgeStar 𝕜 ho (by simp) hn h = c • h) (h0 : h ≠ 0) : c ^ 2 = (-1) ^ n := by
  have h2 := hodgeStar_hodgeStar (𝕜 := 𝕜) ho (by simp) hn hn h
  rw [h1, map_smul, h1, smul_smul, ← sq] at h2
  have h3 : (c ^ 2 - (-1) ^ n) • h = 0 := by
    rw [sub_smul, h2, sub_eq_zero]
    rcases Nat.even_or_odd n with h3 | h3
    · rw [h3.neg_one_pow, (h3.mul_left n).neg_one_pow, one_smul, one_smul]
    · rw [h3.neg_one_pow, (h3.mul h3).neg_one_pow, neg_one_smul, neg_one_smul]
  exact sub_eq_zero.1 ((smul_eq_zero.1 h3).resolve_right h0)

omit [T2Space M] [CompleteSpace F] in
/-- `⟪h, *z⟫ = (-1)^n conj(c) ⟪h, z⟫` if `*h = c h`. -/
private theorem inner_hodgeStar_of_eq (ho : IsOrientationOn I o univ) (hn : n + n = finrank ℝ E)
    {c : 𝕜} {h : LpForm I F n 2 (riemannianVolume I M)}
    (h1 : hodgeStar 𝕜 ho (by simp) hn h = c • h) (z : LpForm I F n 2 (riemannianVolume I M)) :
    ⟪h, hodgeStar 𝕜 ho (by simp) hn z⟫ = (-1) ^ n * starRingEnd 𝕜 c * ⟪h, z⟫ := by
  have h2 : (-1 : 𝕜) ^ (n * n) = (-1) ^ n := by
    rcases Nat.even_or_odd n with h3 | h3
    · rw [h3.neg_one_pow, (h3.mul_left n).neg_one_pow]
    · rw [h3.neg_one_pow, (h3.mul h3).neg_one_pow]
  rw [inner_hodgeStar_right ho hn hn, h1, inner_smul_left, h2, mul_assoc]

/-- **The middle degree, first part.** Let `M` be oriented of dimension `2 n`, let `z` be a closed
form of degree `n` with compact support, and let `Πz` be its projection to the harmonic forms in
`L²`. If `*Πz = c Πz` for a number `c`, then `‖Πz‖² = (-1)^n c ⟪z, *z⟫`. So the norm of `Πz` is a
topological quantity: up to the factor it is the self-intersection number `∫ z̄ ∧ z`. The hypothesis
holds for all `z` if `*h = c h` for all harmonic forms `h` of degree `n`. -/
theorem norm_starProjection_harmonic_sq (ho : IsOrientationOn I o univ) (hn : n + n = finrank ℝ E)
    {c : 𝕜} {z : LpForm I F n 2 (riemannianVolume I M)}
    (hc : hodgeStar 𝕜 ho (by simp) hn
      ((harmonic I F (riemannianVolume I M) univ 𝕜 n).starProjection z) =
        c • (harmonic I F (riemannianVolume I M) univ 𝕜 n).starProjection z)
    (hz : z ∈ compactlySupportedIn I F n 2 (riemannianVolume I M) univ 𝕜 ⊓
      (extDeriv I F n 2 (riemannianVolume I M) univ 𝕜).ker) :
    ((‖(harmonic I F (riemannianVolume I M) univ 𝕜 n).starProjection z‖ ^ 2 : ℝ) : 𝕜) =
      (-1) ^ n * c * ⟪z, hodgeStar 𝕜 ho (by simp) hn z⟫ := by
  have hμ := isLocallyHaarOn_riemannianVolume (I := I) (M := M)
  set h := (harmonic I F (riemannianVolume I M) univ 𝕜 n).starProjection z with hh
  have h1 : h ∈ harmonic I F (riemannianVolume I M) univ 𝕜 n :=
    Submodule.starProjection_apply_mem _ z
  have h2 : z - h ∈ (harmonic I F (riemannianVolume I M) univ 𝕜 n)ᗮ :=
    Submodule.sub_starProjection_mem_orthogonal z
  have h3 : ⟪z, hodgeStar 𝕜 ho (by simp) hn z⟫ = ⟪h, hodgeStar 𝕜 ho (by simp) hn z⟫ := by
    rw [← sub_eq_zero, ← inner_sub_left]
    exact inner_eq_zero_of_mem_orthogonal_harmonic hμ (Submodule.sub_mem _ hz.2
      (harmonic_le_ker n h1)) h2 ((hodgeStar_mem_compactCoclosed_univ_iff ho hn).2 hz)
  have h4 : ⟪h, z⟫ = ((‖h‖ ^ 2 : ℝ) : 𝕜) := by
    have h5 := (Submodule.mem_orthogonal _ _).1 h2 h h1
    rw [inner_sub_right, sub_eq_zero] at h5
    rw [h5, inner_self_eq_norm_sq_to_K, RCLike.ofReal_pow]
  rw [h3, inner_hodgeStar_of_eq ho hn hc, h4]
  by_cases h0 : h = 0
  · simp [h0]
  · have h5 : c * starRingEnd 𝕜 c = 1 := by
      rw [RCLike.mul_conj, norm_eq_one_of_hodgeStar_eq ho hn hc h0]
      simp
    have h6 : (-1 : 𝕜) ^ n * (-1) ^ n = 1 := by
      rw [← mul_pow]
      simp
    linear_combination (-(((‖h‖ ^ 2 : ℝ) : 𝕜) * c * starRingEnd 𝕜 c)) * h6 -
      ((‖h‖ ^ 2 : ℝ) : 𝕜) * h5

variable [FiniteDimensional 𝕜 F]

/-- **The middle degree, second part.** Let `dim M = 2 n`, and let `z` be a closed form of degree
`n` with compact support whose projection `Πz` to the harmonic forms satisfies `*Πz = c Πz` for a
number `c`. Then `Πz = 0` if and only if `z` is exact locally in `L²`. If the hypothesis holds for
all harmonic forms, the projection therefore maps the image of the cohomology with compact supports
in the cohomology injectively to the harmonic forms. Without the hypothesis only one direction is
true, `mem_locExact_of_mem_orthogonal_harmonic`: on the surface `ℝ × S¹` with the complete metric
`dx² + cosh² x dθ²` the form `dx / cosh x` is harmonic and in `L²`, and it is not orthogonal to the
exact form `χ'(x) dx` with compact support, where `χ` goes from `0` to `1`. -/
theorem starProjection_harmonic_eq_zero_iff (ho : IsOrientationOn I o univ)
    (hn : n + n = finrank ℝ E) {c : 𝕜} {z : LpForm I F n 2 (riemannianVolume I M)}
    (hc : hodgeStar 𝕜 ho (by simp) hn
      ((harmonic I F (riemannianVolume I M) univ 𝕜 n).starProjection z) =
        c • (harmonic I F (riemannianVolume I M) univ 𝕜 n).starProjection z)
    (hz : z ∈ compactlySupportedIn I F n 2 (riemannianVolume I M) univ 𝕜 ⊓
      (extDeriv I F n 2 (riemannianVolume I M) univ 𝕜).ker) :
    (harmonic I F (riemannianVolume I M) univ 𝕜 n).starProjection z = 0 ↔
      (z : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F) ∈
        locExact I F (riemannianVolume I M) 𝕜 isOpen_univ n := by
  have hμ := isLocallyHaarOn_riemannianVolume (I := I) (M := M)
  constructor
  · intro h
    refine mem_locExact_of_mem_orthogonal_harmonic (𝕜 := 𝕜) hμ hz.2 ?_
    have h1 := (harmonic I F (riemannianVolume I M) univ 𝕜 n).sub_starProjection_mem_orthogonal z
    rwa [h, sub_zero] at h1
  · intro h
    have h1 := norm_starProjection_harmonic_sq ho hn hc hz
    rw [inner_def, (mem_locExact_iff hμ isOpen_univ (z.memLpForm.locMemLpFormOn univ)).1 h _
      ((hodgeStar_mem_compactCoclosed_univ_iff ho hn).2 hz), mul_zero] at h1
    simpa using h1

/-- **The middle degree, third part.** Let `dim M = 2 n`, and let `h` be a harmonic form of degree
`n` in `L²` with `*h = c h` for a number `c`. Then `h` is exact locally in `L²` if and only if it is
orthogonal to the projections of all closed forms with compact support. The hypothesis cannot be
omitted, see the example at `starProjection_harmonic_eq_zero_iff`. -/
theorem mem_locExact_iff_forall_starProjection (ho : IsOrientationOn I o univ)
    (hn : n + n = finrank ℝ E) {c : 𝕜} {h : LpForm I F n 2 (riemannianVolume I M)}
    (hc : hodgeStar 𝕜 ho (by simp) hn h = c • h)
    (hh : h ∈ harmonic I F (riemannianVolume I M) univ 𝕜 n) :
    (h : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F) ∈
        locExact I F (riemannianVolume I M) 𝕜 isOpen_univ n ↔
      ∀ z ∈ compactlySupportedIn I F n 2 (riemannianVolume I M) univ 𝕜 ⊓
          (extDeriv I F n 2 (riemannianVolume I M) univ 𝕜).ker,
        ⟪h, (harmonic I F (riemannianVolume I M) univ 𝕜 n).starProjection z⟫ = 0 := by
  have hμ := isLocallyHaarOn_riemannianVolume (I := I) (M := M)
  rw [mem_locExact_iff (𝕜 := 𝕜) hμ isOpen_univ (h.memLpForm.locMemLpFormOn univ)]
  by_cases h0 : h = 0
  · subst h0
    refine iff_of_true (fun φ _ => ?_) fun z _ => inner_zero_left _
    rw [← inner_def, inner_zero_left]
  have hc0 : starRingEnd 𝕜 c ≠ 0 := fun h1 => by
    have h2 := norm_eq_one_of_hodgeStar_eq ho hn hc h0
    rw [(map_eq_zero _).1 h1, norm_zero] at h2
    exact zero_ne_one h2
  have h1 (z : LpForm I F n 2 (riemannianVolume I M)) :
      ⟪h, hodgeStar 𝕜 ho (by simp) hn z⟫ = 0 ↔
        ⟪h, (harmonic I F (riemannianVolume I M) univ 𝕜 n).starProjection z⟫ = 0 := by
    have h2 := (Submodule.mem_orthogonal _ _).1
      ((harmonic I F (riemannianVolume I M) univ 𝕜 n).sub_starProjection_mem_orthogonal z) h hh
    rw [inner_sub_right, sub_eq_zero] at h2
    rw [inner_hodgeStar_of_eq ho hn hc, h2, mul_eq_zero, or_iff_right]
    exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)) hc0
  constructor
  · intro h2 z hz
    rw [← h1, inner_def]
    exact h2 _ ((hodgeStar_mem_compactCoclosed_univ_iff ho hn).2 hz)
  · intro h2 φ hφ
    obtain ⟨z, rfl⟩ := (hodgeStar 𝕜 ho (by simp) hn).surjective φ
    rw [← inner_def, h1]
    exact h2 z ((hodgeStar_mem_compactCoclosed_univ_iff ho hn).1 hφ)

end middle

end LpForm
