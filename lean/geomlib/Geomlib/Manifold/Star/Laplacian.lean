/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Manifold.Star.Stokes

/-!
# The star operator commutes with the Hodge Laplacian

Let `M` be an oriented Riemannian manifold with small cut-offs, for example a complete one. On `L²`
the star operator carries the Hodge Laplacian in degree `k` to the one in degree `dim M - k`. So it
carries harmonic forms to harmonic forms.

There are two cases. For two degrees `n + 1` and `m + 1` with the sum `dim M` the Laplacian is
`d δ + δ d`, that is `LinearPMap.hodgeLaplacian`. In degree `0` it is `δ d`, that is
`(extDeriv …).adjointCompSelf`, and in degree `dim M` it is `d δ`, that is
`(codiff …).adjointCompSelf`. More generally the star operator exchanges `δ d` and `d δ` in all
degrees.

## Main statements

* `LpForm.hodgeStar_mem_graph_extDeriv_iff_of_hasSmallCutoffs`: `d(*u) = (-1)^(n + 1) *δu`.
* `LpForm.hodgeStar_mem_graph_hodgeLaplacian_iff_of_hasSmallCutoffs`: `Δ * = * Δ`, with the domains.
* `LpForm.hodgeStar_mem_ker_hodgeLaplacian_iff_of_hasSmallCutoffs`: the kernels.
* `LpForm.map_hodgeStar_ker_hodgeLaplacian_of_hasSmallCutoffs`: the image of the kernel is the
  kernel.
* `LpForm.hodgeStar_mem_graph_adjointCompSelf_codiff_iff_of_hasSmallCutoffs`: `d δ(*u) = *(δ d u)`;
  for a function `u` this is `Δ * = * Δ`.
  `LpForm.hodgeStar_mem_graph_adjointCompSelf_extDeriv_iff_of_hasSmallCutoffs`:
  `δ d(*u) = *(d δ u)`; for `u` of degree `dim M` this is `Δ * = * Δ`.
* `LpForm.hodgeStar_mem_ker_codiff_iff_of_hasSmallCutoffs`,
  `LpForm.hodgeStar_mem_ker_extDeriv_iff_of_hasSmallCutoffs`: the star operator exchanges the
  kernels of `d` and `δ`.
-/

open Set Filter MeasureTheory Module Bundle
open scoped Manifold Topology ManifoldOrientation LinearPMap

local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {k l m n : ℕ}
  {o : ∀ x : M, Orientation ℝ (TangentSpace I x) (Fin (finrank ℝ E))}
  [MeasurableSpace M] [BorelSpace M] [MeasurableSpace E] [BorelSpace E] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [SecondCountableTopology M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)] [T2Space M] [CompleteSpace F]
  {𝕜 : Type*} [RCLike 𝕜] [InnerProductSpace 𝕜 F] [IsScalarTower ℝ 𝕜 F]

/-- A sign may be moved from one component of an element of a subspace to the other. -/
private theorem smul_mem_of_mem_smul {V V' : Type*} [AddCommGroup V] [Module 𝕜 V] [Module ℝ V]
    [AddCommGroup V'] [Module 𝕜 V'] [Module ℝ V'] {S : Submodule 𝕜 (V × V')} {j : ℕ} {a : V}
    {b : V'} (h : (a, (-1 : ℝ) ^ j • b) ∈ S) : ((-1 : ℝ) ^ j • a, b) ∈ S := by
  rcases neg_one_pow_eq_or ℝ j with hj | hj
  · simpa [hj] using h
  · simpa [hj] using neg_mem h

private theorem smul_mem_iff_mem {V V' : Type*} [AddCommGroup V] [Module 𝕜 V] [Module ℝ V]
    [AddCommGroup V'] [Module 𝕜 V'] [Module ℝ V'] {S : Submodule 𝕜 (V × V')} {j : ℕ} {a : V}
    {b : V'} : ((-1 : ℝ) ^ j • a, (-1 : ℝ) ^ j • b) ∈ S ↔ (a, b) ∈ S := by
  rcases neg_one_pow_eq_or ℝ j with hj | hj
  · simp [hj]
  · rw [hj, neg_one_smul, neg_one_smul, ← Prod.neg_mk, neg_mem_iff]

namespace LpForm

omit [T2Space M] [CompleteSpace F] in
/-- The star operator commutes with signs. -/
private theorem hodgeStar_neg_one_pow_smul (ho : IsOrientationOn I o univ)
    (h : l + k = finrank ℝ E) (j : ℕ) (u : LpForm I F k 2 (riemannianVolume I M)) :
    hodgeStar 𝕜 ho (by simp) h ((-1 : ℝ) ^ j • u) =
      (-1 : ℝ) ^ j • hodgeStar 𝕜 ho (by simp) h u := by
  rcases neg_one_pow_eq_or ℝ j with hj | hj
  · rw [hj, one_smul, one_smul]
  · rw [hj, neg_one_smul, neg_one_smul, map_neg]

/-- **`d(*u) = (-1)^(n + 1) *w` if and only if `δu = w`**, for the closed operators on `L²` and `u`
of degree `n + 1`, on an oriented manifold with small cut-offs. -/
theorem hodgeStar_mem_graph_extDeriv_iff_of_hasSmallCutoffs (hM : HasSmallCutoffs I M)
    (ho : IsOrientationOn I o univ) (hd : k + (n + 1) = finrank ℝ E)
    {u : LpForm I F (n + 1) 2 (riemannianVolume I M)} {w : LpForm I F n 2 (riemannianVolume I M)} :
    (hodgeStar 𝕜 ho (by simp) hd u,
      (-1 : ℝ) ^ (n + 1) • hodgeStar 𝕜 ho (by simp) (by omega) w) ∈
        (extDeriv I F k 2 (riemannianVolume I M) univ 𝕜).graph ↔
          (u, w) ∈ (codiff I F n (riemannianVolume I M) univ 𝕜).graph := by
  have h0 : riemannianVolume I M univᶜ = 0 := by simp
  have hd1 : n + 1 + k = finrank ℝ E := by omega
  have hd2 : k + 1 + n = finrank ℝ E := by omega
  have hd3 : n + (k + 1) = finrank ℝ E := by omega
  rw [← hodgeStar_mem_graph_codiff_iff_of_hasSmallCutoffs hM ho hd1, hodgeStar_hodgeStar,
    hodgeStar_neg_one_pow_smul, hodgeStar_hodgeStar, smul_smul, smul_smul, ← pow_add, ← pow_add]
  have h1 : (-1 : ℝ) ^ (k + 1 + (n + 1) + n * (k + 1)) = (-1 : ℝ) ^ ((n + 1) * k) := by
    rw [show k + 1 + (n + 1) + n * (k + 1) = (n + 1) * k + 2 * (n + 1) by ring, pow_add, pow_mul]
    simp
  rw [h1]
  exact smul_mem_iff_mem

/-- One direction of the theorem. -/
private theorem hodgeStar_mem_graph_hodgeLaplacian (hM : HasSmallCutoffs I M)
    (ho : IsOrientationOn I o univ) (hd : m + 1 + (n + 1) = finrank ℝ E)
    {u z : LpForm I F (n + 1) 2 (riemannianVolume I M)}
    (h : (u, z) ∈ (LinearPMap.hodgeLaplacian (extDeriv I F n 2 (riemannianVolume I M) univ 𝕜)
      (extDeriv I F (n + 1) 2 (riemannianVolume I M) univ 𝕜)).graph) :
    (hodgeStar 𝕜 ho (by simp) hd u, hodgeStar 𝕜 ho (by simp) hd z) ∈
      (LinearPMap.hodgeLaplacian (extDeriv I F m 2 (riemannianVolume I M) univ 𝕜)
        (extDeriv I F (m + 1) 2 (riemannianVolume I M) univ 𝕜)).graph := by
  have hμ := isLocallyHaarOn_riemannianVolume (I := I) (M := M)
  have h0 : riemannianVolume I M univᶜ = 0 := by simp
  rw [mem_graph_hodgeLaplacian_iff hμ] at h ⊢
  obtain ⟨v, w, z₁, z₂, h1, h2, h3, h4, rfl⟩ := h
  rw [← mem_graph_extDeriv_iff (𝕜 := 𝕜) hμ] at h1 h4
  refine ⟨(-1 : ℝ) ^ (n + 1) • hodgeStar 𝕜 ho h0 (by omega) w,
    (-1 : ℝ) ^ (n + 1 + 1) • hodgeStar 𝕜 ho h0 (by omega) v, hodgeStar 𝕜 ho h0 hd z₂,
    hodgeStar 𝕜 ho h0 hd z₁, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← mem_graph_extDeriv_iff (𝕜 := 𝕜) hμ]
    exact (hodgeStar_mem_graph_extDeriv_iff_of_hasSmallCutoffs hM ho hd).2 h2
  · exact (hodgeStar_mem_graph_codiff_iff_of_hasSmallCutoffs hM ho hd).2 h1
  · exact smul_mem_of_mem_smul
      ((hodgeStar_mem_graph_codiff_iff_of_hasSmallCutoffs hM ho (by omega)).2 h4)
  · rw [← mem_graph_extDeriv_iff (𝕜 := 𝕜) hμ]
    exact smul_mem_of_mem_smul
      ((hodgeStar_mem_graph_extDeriv_iff_of_hasSmallCutoffs hM ho (by omega)).2 h3)
  · rw [map_add, add_comm (hodgeStar 𝕜 ho h0 hd z₁)]

/-- **The star operator commutes with the Hodge Laplacian** on `L²`: `u` is in the domain of the
Laplacian with the value `z` if and only if `*u` is in the domain with the value `*z`. The degrees
are `n + 1` and `m + 1` with the sum `dim M`, and the manifold is oriented with small cut-offs. -/
theorem hodgeStar_mem_graph_hodgeLaplacian_iff_of_hasSmallCutoffs (hM : HasSmallCutoffs I M)
    (ho : IsOrientationOn I o univ) (hd : m + 1 + (n + 1) = finrank ℝ E)
    {u z : LpForm I F (n + 1) 2 (riemannianVolume I M)} :
    (hodgeStar 𝕜 ho (by simp) hd u, hodgeStar 𝕜 ho (by simp) hd z) ∈
      (LinearPMap.hodgeLaplacian (extDeriv I F m 2 (riemannianVolume I M) univ 𝕜)
        (extDeriv I F (m + 1) 2 (riemannianVolume I M) univ 𝕜)).graph ↔
    (u, z) ∈ (LinearPMap.hodgeLaplacian (extDeriv I F n 2 (riemannianVolume I M) univ 𝕜)
      (extDeriv I F (n + 1) 2 (riemannianVolume I M) univ 𝕜)).graph := by
  refine ⟨fun h => ?_, hodgeStar_mem_graph_hodgeLaplacian hM ho hd⟩
  have h1 := hodgeStar_mem_graph_hodgeLaplacian hM ho ((add_comm _ _).trans hd) h
  rwa [hodgeStar_hodgeStar, hodgeStar_hodgeStar, smul_mem_iff_mem] at h1

/-- **`d δ(*u) = *(δ d u)`**, with the domains, for `u` of degree `k` with `k + 1 ≤ dim M`. For
`k = 0` the operator on the right is the Laplacian on functions, the one on the left is the
Laplacian on forms of the highest degree. -/
theorem hodgeStar_mem_graph_adjointCompSelf_codiff_iff_of_hasSmallCutoffs (hM : HasSmallCutoffs I M)
    (ho : IsOrientationOn I o univ) (hd : l + 1 + k = finrank ℝ E)
    {u z : LpForm I F k 2 (riemannianVolume I M)} :
    (hodgeStar 𝕜 ho (by simp) hd u, hodgeStar 𝕜 ho (by simp) hd z) ∈
      (codiff I F l (riemannianVolume I M) univ 𝕜).adjointCompSelf.graph ↔
    (u, z) ∈ (extDeriv I F k 2 (riemannianVolume I M) univ 𝕜).adjointCompSelf.graph := by
  have h0 : riemannianVolume I M univᶜ = 0 := by simp
  have hd' : l + (k + 1) = finrank ℝ E := by omega
  rw [LinearPMap.mem_graph_adjointCompSelf_iff_exists,
    LinearPMap.mem_graph_adjointCompSelf_iff_exists,
    adjoint_codiff (isLocallyHaarOn_riemannianVolume (I := I) (M := M))]
  have h1 (v : LpForm I F (k + 1) 2 (riemannianVolume I M)) :
      ((-1 : ℝ) ^ (k + 1) • hodgeStar 𝕜 ho h0 hd' v, hodgeStar 𝕜 ho h0 hd z) ∈
        (extDeriv I F l 2 (riemannianVolume I M) univ 𝕜).graph ↔
      (v, z) ∈ (codiff I F k (riemannianVolume I M) univ 𝕜).graph := by
    rw [← hodgeStar_mem_graph_extDeriv_iff_of_hasSmallCutoffs hM ho hd',
      ← smul_mem_iff_mem (j := k + 1), smul_smul, ← pow_add, Even.neg_one_pow ⟨_, rfl⟩, one_smul]
  constructor
  · rintro ⟨w, h2, h3⟩
    obtain ⟨v, hv⟩ := (hodgeStar 𝕜 ho h0 hd').surjective ((-1 : ℝ) ^ (k + 1) • w)
    have hw : w = (-1 : ℝ) ^ (k + 1) • hodgeStar 𝕜 ho h0 hd' v := by
      rw [hv, smul_smul, ← pow_add, Even.neg_one_pow ⟨_, rfl⟩, one_smul]
    subst hw
    exact ⟨v, (hodgeStar_mem_graph_codiff_iff_of_hasSmallCutoffs hM ho hd).1 h2, (h1 v).1 h3⟩
  · rintro ⟨v, h2, h3⟩
    exact ⟨_, (hodgeStar_mem_graph_codiff_iff_of_hasSmallCutoffs hM ho hd).2 h2, (h1 v).2 h3⟩

/-- **`δ d(*u) = *(d δ u)`**, with the domains, for `u` of degree `n + 1`. For `n + 1 = dim M` the
operator on the right is the Laplacian on forms of the highest degree, the one on the left is the
Laplacian on functions. -/
theorem hodgeStar_mem_graph_adjointCompSelf_extDeriv_iff_of_hasSmallCutoffs
    (hM : HasSmallCutoffs I M) (ho : IsOrientationOn I o univ) (hd : k + (n + 1) = finrank ℝ E)
    {u z : LpForm I F (n + 1) 2 (riemannianVolume I M)} :
    (hodgeStar 𝕜 ho (by simp) hd u, hodgeStar 𝕜 ho (by simp) hd z) ∈
      (extDeriv I F k 2 (riemannianVolume I M) univ 𝕜).adjointCompSelf.graph ↔
    (u, z) ∈ (codiff I F n (riemannianVolume I M) univ 𝕜).adjointCompSelf.graph := by
  rw [← hodgeStar_mem_graph_adjointCompSelf_codiff_iff_of_hasSmallCutoffs hM ho
    ((add_comm _ _).trans hd), hodgeStar_hodgeStar, hodgeStar_hodgeStar, smul_mem_iff_mem]

/-! ### The kernels -/

/-- **`δ(*u) = 0` if and only if `du = 0`**, for `u` of degree `k` with `k + 1 ≤ dim M`. -/
theorem hodgeStar_mem_ker_codiff_iff_of_hasSmallCutoffs (hM : HasSmallCutoffs I M)
    (ho : IsOrientationOn I o univ) (hd : l + 1 + k = finrank ℝ E)
    {u : LpForm I F k 2 (riemannianVolume I M)} :
    hodgeStar 𝕜 ho (by simp) hd u ∈ (codiff I F l (riemannianVolume I M) univ 𝕜).ker ↔
      u ∈ (extDeriv I F k 2 (riemannianVolume I M) univ 𝕜).ker := by
  rw [LinearPMap.mem_ker_iff_mem_graph, LinearPMap.mem_ker_iff_mem_graph,
    ← hodgeStar_mem_graph_codiff_iff_of_hasSmallCutoffs hM ho hd, map_zero, smul_zero]

/-- **`d(*u) = 0` if and only if `δu = 0`**, for `u` of degree `n + 1`. -/
theorem hodgeStar_mem_ker_extDeriv_iff_of_hasSmallCutoffs (hM : HasSmallCutoffs I M)
    (ho : IsOrientationOn I o univ) (hd : k + (n + 1) = finrank ℝ E)
    {u : LpForm I F (n + 1) 2 (riemannianVolume I M)} :
    hodgeStar 𝕜 ho (by simp) hd u ∈ (extDeriv I F k 2 (riemannianVolume I M) univ 𝕜).ker ↔
      u ∈ (codiff I F n (riemannianVolume I M) univ 𝕜).ker := by
  rw [LinearPMap.mem_ker_iff_mem_graph, LinearPMap.mem_ker_iff_mem_graph,
    ← hodgeStar_mem_graph_extDeriv_iff_of_hasSmallCutoffs hM ho hd, map_zero, smul_zero]

/-- **`*u` is harmonic if and only if `u` is harmonic**, in `L²` and for the degrees `n + 1` and
`m + 1` with the sum `dim M`. -/
theorem hodgeStar_mem_ker_hodgeLaplacian_iff_of_hasSmallCutoffs (hM : HasSmallCutoffs I M)
    (ho : IsOrientationOn I o univ) (hd : m + 1 + (n + 1) = finrank ℝ E)
    {u : LpForm I F (n + 1) 2 (riemannianVolume I M)} :
    hodgeStar 𝕜 ho (by simp) hd u ∈
      (LinearPMap.hodgeLaplacian (extDeriv I F m 2 (riemannianVolume I M) univ 𝕜)
        (extDeriv I F (m + 1) 2 (riemannianVolume I M) univ 𝕜)).ker ↔
    u ∈ (LinearPMap.hodgeLaplacian (extDeriv I F n 2 (riemannianVolume I M) univ 𝕜)
      (extDeriv I F (n + 1) 2 (riemannianVolume I M) univ 𝕜)).ker := by
  rw [LinearPMap.mem_ker_iff_mem_graph, LinearPMap.mem_ker_iff_mem_graph,
    ← hodgeStar_mem_graph_hodgeLaplacian_iff_of_hasSmallCutoffs hM ho hd, map_zero]

/-- **The star operator carries the harmonic forms of degree `n + 1` in `L²` onto those of degree
`m + 1`**, where the sum of the degrees is `dim M`. -/
theorem map_hodgeStar_ker_hodgeLaplacian_of_hasSmallCutoffs (hM : HasSmallCutoffs I M)
    (ho : IsOrientationOn I o univ) (hd : m + 1 + (n + 1) = finrank ℝ E) :
    (LinearPMap.hodgeLaplacian (extDeriv I F n 2 (riemannianVolume I M) univ 𝕜)
      (extDeriv I F (n + 1) 2 (riemannianVolume I M) univ 𝕜)).ker.map
        (hodgeStar 𝕜 ho (by simp) hd).toLinearEquiv.toLinearMap =
    (LinearPMap.hodgeLaplacian (extDeriv I F m 2 (riemannianVolume I M) univ 𝕜)
      (extDeriv I F (m + 1) 2 (riemannianVolume I M) univ 𝕜)).ker := by
  ext w
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact (hodgeStar_mem_ker_hodgeLaplacian_iff_of_hasSmallCutoffs hM ho hd).2 hu
  · intro hw
    obtain ⟨u, rfl⟩ := (hodgeStar 𝕜 ho (by simp) hd).surjective w
    exact ⟨u, (hodgeStar_mem_ker_hodgeLaplacian_iff_of_hasSmallCutoffs hM ho hd).1 hw, rfl⟩

end LpForm
