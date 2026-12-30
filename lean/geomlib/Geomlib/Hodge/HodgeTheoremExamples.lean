/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Hodge.CompactnessExamples
import Geomlib.Hodge.HodgeTheorem
import Geomlib.Hodge.SmoothExamples
import Geomlib.Manifold.L2.Ball

/-!
# Consequences of the theorem of Hodge: examples

The theorems of `Geomlib.Hodge.HodgeTheorem`, and of `Geomlib.Hodge.Compact`, on an interval, on
spheres and on the punctured plane.

* `HodgeExamples.dt_notMem_harmonic`: the space `LpForm.harmonic` contains a boundary condition. On
  the interval `(-1, 1)` the form `dx` is closed and weakly coclosed, but not in `harmonic`.
* `HodgeExamples.exists_subseq_tendsto_neg_one_pow`: the theorem on local compactness for the
  sequence `(-1)^j dx`, which does not converge.
* `HodgeExamples.laplace_sphere_iff`: for forms of top degree on a sphere `Δ x = z` has a solution
  if and only if `z` is orthogonal to the volume form, and then one that is orthogonal to it. The
  primitive `δGz` of such a form `z`, and Poincaré's inequality for forms and for functions.
* `HodgeExamples.exists_hilbertBasis_sphere`, `HodgeExamples.exists_hilbertBasis_sphere_zero`:
  orthonormal bases of smooth eigenforms, in which exactly one eigenvalue is zero.
* `HodgeExamples.exists_eigenfunction_sphere`, `HodgeExamples.exists_eigenform_sphere`: `d` and `δ`
  map eigenforms that are not harmonic to eigenforms that are not zero, with the same eigenvalue.
* `HodgeExamples.exists_codiff_heightForm`: a coclosed form that is not zero, and its canonical
  coprimitive.
* The harmonic components of a form that is almost everywhere equal to the angular form; the
  restriction of closed forms from the punctured plane to an annulus has finite rank, not zero.
-/

open MeasureTheory Set Filter Module Bundle MetricExamples FormExamples
open scoped Manifold Topology ManifoldOrientation InnerProductSpace

local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace HodgeExamples

/-! ### The boundary condition in `harmonic` -/

section interval

open BallExample

local notation "J" => Metric.ball (0 : ℝ) ((1 : NNReal) : ℝ)

private theorem memLpForm_dt : MemLpForm 𝓘(ℝ, ℝ) (fun _ : ℝ => dt) 2 (ballVolume (0 : ℝ) 1) := by
  have : IsFiniteMeasure (ballVolume (0 : ℝ) 1) :=
    isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  exact memLpForm_iff_memLp.2 (memLp_const _)

private theorem weak_dt : MHasWeakExtDeriv 𝓘(ℝ, ℝ) J (fun _ : ℝ => dt) fun _ => 0 := by
  refine (MHasWeakExtDeriv.of_contMDiffFormOn Metric.isOpen_ball
    ((contMDiffFormOn_iff_contDiffOn Metric.isOpen_ball (by simp)).2 contDiffOn_const)).congr
      (fun _ _ => rfl) fun x _ => ContinuousAlternatingMap.eq_zero_of_finrank_lt
        (V := TangentSpace 𝓘(ℝ, ℝ) x) (by change finrank ℝ ℝ < 2; simp) _

private theorem weakCodiff_dt (c : ℝ) :
    MHasWeakCodiff 𝓘(ℝ, ℝ) J volume (fun _ : ℝ => c • dt) fun _ => 0 := by
  refine ((weakCodiff_smul_dt (u := fun _ => c) contDiff_const).mono Metric.isOpen_ball
    (subset_univ _)).congr_ae (.of_forall fun x _ => rfl) (.of_forall fun x _ => ?_)
  have h : const ℝ (-deriv (fun _ : ℝ => c) x) = 0 := by
    ext
    simp [const]
  exact h

/-- **The space `LpForm.harmonic` contains a boundary condition**: the form `dx` on the interval
`(-1, 1)` is in `L²`, closed and weakly coclosed, but it is not in `harmonic`. The operator `δ` is
the adjoint of the maximal operator `d`, and `dx` is not orthogonal to `d(x)`. -/
theorem dt_notMem_harmonic (h : MemLpForm 𝓘(ℝ, ℝ) (fun _ : ℝ => dt) 2 (ballVolume (0 : ℝ) 1)) :
    MHasWeakExtDeriv 𝓘(ℝ, ℝ) J (fun _ : ℝ => dt) (fun _ => 0) ∧
      MHasWeakCodiff 𝓘(ℝ, ℝ) J volume (fun _ : ℝ => dt) (fun _ => 0) ∧
        h.toLp ∉ LpForm.harmonic 𝓘(ℝ, ℝ) ℝ (ballVolume (0 : ℝ) 1) J ℝ 1 := by
  refine ⟨weak_dt, by simpa only [one_smul] using weakCodiff_dt 1, fun hh => ?_⟩
  have h4 := LpForm.coeFn_toLp h
  rw [eq_zero_of_harmonic one_pos hh.1 hh.2] at h4
  have h5 : ∀ᵐ x ∂ballVolume (0 : ℝ) 1, (dt : ℝ [⋀^Fin 1]→L[ℝ] ℝ) = 0 := by
    filter_upwards [h4, LpForm.coeFn_zero (I := 𝓘(ℝ, ℝ)) (F := ℝ) (n := 1) (p := 2)
      (μ := ballVolume (0 : ℝ) 1)] with x h5 h6
    exact h5.symm.trans h6
  have : NeBot (ae (ballVolume (0 : ℝ) 1)) := ae_neBot.2 fun h => by
    have := congrArg (fun μ : Measure ℝ => μ univ) h
    simp at this
  exact dt_ne_zero h5.exists.choose_spec

/-- **A sequence of closed and coclosed forms that does not converge**, `(-1)^j dx` on the interval
`(-1, 1)`, satisfies the hypotheses of the theorem on local compactness, although these forms are
not in `harmonic`. The theorem gives a subsequence with a smooth limit. -/
theorem exists_subseq_tendsto_neg_one_pow : ∃ (s : ℝ → ℝ [⋀^Fin 1]→L[ℝ] ℝ) (φ : ℕ → ℕ),
    StrictMono φ ∧ ContMDiffFormOn 𝓘(ℝ, ℝ) ∞ s J ∧ ∀ K ⊆ J, IsCompact K →
      Tendsto (fun j => eLpNorm (fun x => formNorm (V := TangentSpace 𝓘(ℝ, ℝ) x)
        ((-1 : ℝ) ^ φ j • dt - s x)) 2 (volume.restrict K)) atTop (𝓝 0) := by
  have hv := riemannianVolume_eq_volume (V := ℝ)
  have h1 : MemLpForm 𝓘(ℝ, ℝ) (fun _ : ℝ => dt) 2 ((riemannianVolume 𝓘(ℝ, ℝ) ℝ).restrict J) := by
    rw [hv]
    exact memLpForm_dt
  have hμ : IsLocallyHaarOn 𝓘(ℝ, ℝ) univ (riemannianVolume 𝓘(ℝ, ℝ) ℝ) :=
    isLocallyHaarOn_riemannianVolume
  have h2 (j : ℕ) : ∀ᵐ x ∂riemannianVolume 𝓘(ℝ, ℝ) ℝ, x ∈ J →
      (-1 : ℝ) ^ j • dt = ((-1 : ℝ) ^ j • h1.toLp) x := by
    refine (ae_restrict_iff' measurableSet_ball).1 ?_
    filter_upwards [LpForm.coeFn_smul ((-1 : ℝ) ^ j) h1.toLp, LpForm.coeFn_toLp h1] with x h3 h4
    exact (congrArg _ h4.symm).trans h3.symm
  have h3 (j : ℕ) : MHasWeakExtDeriv 𝓘(ℝ, ℝ) J ((-1 : ℝ) ^ j • h1.toLp) fun _ => 0 :=
    (weak_dt.const_smul ((-1 : ℝ) ^ j)).congr_ae hμ (subset_univ _) (h2 j)
      (.of_forall fun x _ => smul_zero _)
  have h4 (j : ℕ) : MHasWeakCodiff 𝓘(ℝ, ℝ) J (riemannianVolume 𝓘(ℝ, ℝ) ℝ)
      ((-1 : ℝ) ^ j • h1.toLp) fun _ => 0 := by
    refine MHasWeakCodiff.congr_ae ?_ (h2 j) (.of_forall fun x _ => rfl)
    rw [hv]
    exact weakCodiff_dt _
  have hJ : IsOpen J := Metric.isOpen_ball
  obtain ⟨s, φ, hφ, hs, -, -, h⟩ := LpForm.exists_subseq_tendsto_of_closed_of_coclosed
    (isContDiffMetric_euclidean le_rfl) hJ
    (h := fun j => (-1 : ℝ) ^ j • h1.toLp) (C := ‖h1.toLp‖)
    (fun j => by rw [norm_smul, norm_pow, norm_neg, norm_one, one_pow, one_mul]) h3 h4
  refine ⟨s, φ, hφ, hs, fun K hK hKc => ?_⟩
  rw [← hv]
  refine (h K hK hKc).congr fun j => eLpNorm_congr_ae ?_
  refine (ae_restrict_iff' hKc.measurableSet).2 ((h2 (φ j)).mono fun x hx hxK => ?_)
  beta_reduce
  rw [← hx (hK hxK)]
  rfl

end interval

/-! ### The sphere -/

section sphere

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {n : ℕ}
  [Fact (finrank ℝ V = n + 1 + 1)] [MeasurableSpace (Metric.sphere (0 : V) 1)]
  [BorelSpace (Metric.sphere (0 : V) 1)] (o : Orientation ℝ V (Fin (n + 1 + 1)))

local notation "vol" => riemannianVolume (𝓡 (n + 1)) (Metric.sphere (0 : V) 1)

local notation "D" => LpForm.extDeriv (𝓡 (n + 1)) ℝ

local notation "δ" => LpForm.codiff (𝓡 (n + 1)) ℝ

local notation "ω₀" => LpForm.MemLpForm.toLp (memLpForm_sphereForm o)

private theorem haar_sphere : IsLocallyHaarOn (𝓡 (n + 1)) univ vol :=
  isLocallyHaarOn_riemannianVolume

omit [MeasurableSpace (Metric.sphere (0 : V) 1)] [BorelSpace (Metric.sphere (0 : V) 1)]
  [Fact (finrank ℝ V = n + 1 + 1)] in
private theorem connectedSpace_sphere (h : finrank ℝ V = n + 1 + 1) :
    ConnectedSpace (Metric.sphere (0 : V) 1) := by
  have hV : 1 < Module.rank ℝ V := by
    rw [← finrank_eq_rank, h]
    exact_mod_cast (by omega : 1 < n + 1 + 1)
  exact isConnected_iff_connectedSpace.1 (isConnected_sphere hV 0 zero_le_one)

private theorem mem_ker_extDeriv_top (z : LpForm (𝓡 (n + 1)) ℝ (n + 1) 2 vol) :
    z ∈ (D (n + 1) 2 vol univ ℝ).ker := by
  have h := (LpForm.mem_locClosed_of_finrank_le (𝕜 := ℝ) (hO := isOpen_univ) (haar_sphere (V := V))
    (by simp) (z.memLpForm.locMemLpFormOn univ)).2
  refine LinearPMap.mem_ker_iff_mem_graph.2 ((LpForm.mem_graph_extDeriv_iff haar_sphere).2 ?_)
  exact h.congr_ae haar_sphere subset_rfl (.of_forall fun _ _ => rfl)
    (LpForm.coeFn_zero.mono fun _ hx _ => hx.symm)

/-- A form of top degree is orthogonal to the harmonic forms if and only if it is orthogonal to the
volume form. -/
theorem mem_orthogonal_harmonic_sphere_iff {z : LpForm (𝓡 (n + 1)) ℝ (n + 1) 2 vol} :
    z ∈ (LpForm.harmonic (𝓡 (n + 1)) ℝ vol univ ℝ (n + 1))ᗮ ↔
      ⟪(memLpForm_sphereForm o).toLp, z⟫_ℝ = 0 := by
  refine ⟨fun h => h _ (sphereForm_mem_harmonic o), fun h x hx => ?_⟩
  obtain ⟨c, hc⟩ := exists_ae_eq_smul_sphereForm o hx
  have h1 : x = c • (memLpForm_sphereForm o).toLp := by
    refine LpForm.ext ?_
    filter_upwards [hc, LpForm.coeFn_smul c (memLpForm_sphereForm o).toLp,
      LpForm.coeFn_toLp (memLpForm_sphereForm o)] with y h1 h2 h3
    rw [h1, h2, h3]
  rw [h1, inner_smul_left, h, mul_zero]

/-- **The equation `Δ x = z` for forms of top degree on a sphere** has a solution if and only if `z`
is orthogonal to the volume form `ω₀`, that is `∫ z = 0`; then exactly one solution is orthogonal
to `ω₀`. -/
theorem laplace_sphere_iff {z : LpForm (𝓡 (n + 1)) ℝ (n + 1) 2 vol} :
    ((∃ x, (x, z) ∈ (LinearPMap.hodgeLaplacian (D n 2 vol univ ℝ)
      (D (n + 1) 2 vol univ ℝ)).graph) ↔ ⟪(memLpForm_sphereForm o).toLp, z⟫_ℝ = 0) ∧
    (⟪(memLpForm_sphereForm o).toLp, z⟫_ℝ = 0 → ∃! x, ⟪(memLpForm_sphereForm o).toLp, x⟫_ℝ = 0 ∧
      (x, z) ∈ (LinearPMap.hodgeLaplacian (D n 2 vol univ ℝ) (D (n + 1) 2 vol univ ℝ)).graph) := by
  constructor
  · rw [← mem_orthogonal_harmonic_sphere_iff]
    exact LpForm.exists_mem_graph_hodgeLaplacian_iff haar_sphere
  · simp only [← mem_orthogonal_harmonic_sphere_iff]
    exact LpForm.existsUnique_mem_graph_hodgeLaplacian haar_sphere

/-- **A form `z` of top degree on a sphere with `∫ z = 0` is exact**, with the primitive `δGz`. -/
example {z : LpForm (𝓡 (n + 1)) ℝ (n + 1) 2 vol}
    (hz : ⟪(memLpForm_sphereForm o).toLp, z⟫_ℝ = 0) : ∃ w,
      (LpForm.green (𝓡 (n + 1)) ℝ vol ℝ haar_sphere (n + 1) z, w) ∈ (δ n vol univ ℝ).graph ∧
        (w, z) ∈ (D n 2 vol univ ℝ).graph :=
  LpForm.exists_mem_graph_extDeriv_codiff_green haar_sphere
    (mem_ker_extDeriv_top z) ((mem_orthogonal_harmonic_sphere_iff o).2 hz)

/-- **Poincaré's inequality** `‖u‖ ≤ C ‖δu‖` for the forms of top degree on a sphere with
`∫ u = 0`. -/
example : ∃ C : ℝ, ∀ (u : LpForm (𝓡 (n + 1)) ℝ (n + 1) 2 vol) (w : LpForm (𝓡 (n + 1)) ℝ n 2 vol),
    ⟪(memLpForm_sphereForm o).toLp, u⟫_ℝ = 0 → (u, w) ∈ (δ n vol univ ℝ).graph →
      ‖u‖ ≤ C * ‖w‖ := by
  obtain ⟨C, hC⟩ := LpForm.exists_norm_le_of_mem_orthogonal_harmonic (I := 𝓡 (n + 1)) (F := ℝ)
    (𝕜 := ℝ) (haar_sphere (V := V)) n
  refine ⟨C, fun u w hu huw => ?_⟩
  have h := hC u ((mem_orthogonal_harmonic_sphere_iff o).2 hu) 0 w
    (LinearPMap.mem_ker_iff_mem_graph.1 (mem_ker_extDeriv_top u)) huw
  rwa [norm_zero, zero_add] at h

/-- **Poincaré's inequality for functions on a sphere** with `∫ u = 0`. -/
example : ∃ C : ℝ, ∀ (u : LpForm (𝓡 (n + 1)) ℝ 0 2 vol) (v : LpForm (𝓡 (n + 1)) ℝ 1 2 vol),
    (u, v) ∈ (D 0 2 vol univ ℝ).graph → ∫ x, u x 0 ∂vol = 0 → ‖u‖ ≤ C * ‖v‖ :=
  have := connectedSpace_sphere (V := V) (n := n) Fact.out
  LpForm.exists_norm_le_of_integral_eq_zero ℝ haar_sphere

/-- Every function in `L²` on a sphere is a constant plus the codifferential of a 1-form. -/
example (u : LpForm (𝓡 (n + 1)) ℝ 0 2 vol) : ∃ (c : ℝ) (y : LpForm (𝓡 (n + 1)) ℝ 1 2 vol)
    (w : LpForm (𝓡 (n + 1)) ℝ 0 2 vol), (y, w) ∈ (δ 0 vol univ ℝ).graph ∧
      ∀ᵐ x ∂vol, u x = mzeroForm (𝓡 (n + 1)) (fun _ => c) x + w x := by
  have := connectedSpace_sphere (V := V) (n := n) Fact.out
  obtain ⟨h, hh, y, hy⟩ := LpForm.exists_harmonic_add_codiff_of_compactSpace (𝕜 := ℝ)
    haar_sphere u
  have h0 : (h, (0 : LpForm (𝓡 (n + 1)) ℝ 1 2 vol)) ∈ (D 0 2 vol univ ℝ).graph :=
    LinearPMap.mem_ker_iff_mem_graph.1 hh
  have h1 : MHasWeakExtDeriv (𝓡 (n + 1)) univ h fun _ => 0 :=
    ((LpForm.mem_graph_extDeriv_iff (𝕜 := ℝ) haar_sphere).1 h0).congr_ae haar_sphere subset_rfl
      (.of_forall fun _ _ => rfl) (LpForm.coeFn_zero.mono fun _ hx _ => hx)
  obtain ⟨c, hc⟩ := h1.exists_ae_eq_const haar_sphere subset_rfl isPreconnected_univ
  refine ⟨c, y, δ 0 vol univ ℝ y, (δ 0 vol univ ℝ).mem_graph y, ?_⟩
  filter_upwards [hc, LpForm.coeFn_add h (δ 0 vol univ ℝ y)] with x h2 h3
  rw [hy, h3, h2 trivial]

/-! ### Eigenforms on the sphere -/

/-- The form `⟪e, x⟫ ω₀` of top degree on the sphere, where `ω₀` is the volume form. -/
noncomputable def heightForm (e : V) (x : Metric.sphere (0 : V) 1) :
    TangentSpace (𝓡 (n + 1)) x [⋀^Fin (n + 1)]→L[ℝ] ℝ :=
  ⟪e, (x : V)⟫_ℝ • sphereForm (n := n + 1) o x

omit [FiniteDimensional ℝ V] [MeasurableSpace (Metric.sphere (0 : V) 1)]
  [BorelSpace (Metric.sphere (0 : V) 1)] in
theorem contMDiffFormOn_heightForm (e : V) :
    ContMDiffFormOn (𝓡 (n + 1)) ∞ (heightForm o e) univ :=
  (contMDiffFormOn_sphereForm (n := n + 1) o).smul (χ := fun x => ⟪e, (x : V)⟫_ℝ)
    (((innerSL ℝ e).contDiff.contMDiff.comp contMDiff_coe_sphere).contMDiffOn) le_rfl

theorem memLpForm_heightForm (e : V) : MemLpForm (𝓡 (n + 1)) (heightForm o e) 2 vol :=
  ((contMDiffFormOn_heightForm o e).of_le (by simp)).memLpForm_of_compactSpace 2

omit [FiniteDimensional ℝ V] [Fact (finrank ℝ V = n + 1 + 1)]
  [MeasurableSpace (Metric.sphere (0 : V) 1)] [BorelSpace (Metric.sphere (0 : V) 1)] in
private theorem not_forall_inner_eq {e : V} (he : e ≠ 0) (c : ℝ) :
    ¬ ∀ x : Metric.sphere (0 : V) 1, ⟪e, (x : V)⟫_ℝ = c := by
  intro h2
  -- the points `e / ‖e‖` and `-e / ‖e‖`
  have h0 : ‖e‖ ≠ 0 := norm_ne_zero_iff.2 he
  have h4 : ‖‖e‖⁻¹ • e‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h0]
  have h5 := h2 ⟨‖e‖⁻¹ • e, mem_sphere_zero_iff_norm.2 h4⟩
  have h6 := h2 ⟨-(‖e‖⁻¹ • e), mem_sphere_zero_iff_norm.2 (by rw [norm_neg, h4])⟩
  have h7 : ⟪e, ‖e‖⁻¹ • e⟫_ℝ = ‖e‖ := by
    rw [inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp
  simp only [inner_neg_right, h7] at h5 h6
  exact h0 (by linarith)

omit [FiniteDimensional ℝ V] [MeasurableSpace (Metric.sphere (0 : V) 1)]
  [BorelSpace (Metric.sphere (0 : V) 1)] in
theorem contMDiffFormOn_height (e : V) : ContMDiffFormOn (𝓡 (n + 1)) ∞
    (mzeroForm (𝓡 (n + 1)) fun x : Metric.sphere (0 : V) 1 => ⟪e, (x : V)⟫_ℝ) univ :=
  (contMDiffFormOn_mzeroForm_iff isOpen_univ le_rfl).2
    ((innerSL ℝ e).contDiff.contMDiff.comp contMDiff_coe_sphere).contMDiffOn

/-- The form `⟪e, x⟫ ω₀` is not harmonic for `e ≠ 0`. -/
theorem heightForm_notMem_harmonic {e : V} (he : e ≠ 0) :
    (memLpForm_heightForm o e).toLp ∉ LpForm.harmonic (𝓡 (n + 1)) ℝ vol univ ℝ (n + 1) := by
  intro h
  obtain ⟨c, hc⟩ := exists_ae_eq_smul_sphereForm o h
  have h1 := ContMDiffFormOn.eqOn_of_ae_eq ((contMDiffFormOn_heightForm o e).of_le (by simp))
    (((contMDiffFormOn_sphereForm (n := n + 1) o).const_smul c).of_le (by simp))
    (haar_sphere (V := V)) isOpen_univ subset_rfl (by
      filter_upwards [hc, LpForm.coeFn_toLp (memLpForm_heightForm o e)] with x h1 h2 _
      exact h2.symm.trans h1)
  have h2 (x : Metric.sphere (0 : V) 1) : ⟪e, (x : V)⟫_ℝ = c := by
    have h3 := sub_eq_zero.2 (h1 x trivial)
    rw [heightForm, ← sub_smul, smul_eq_zero, sub_eq_zero] at h3
    exact h3.resolve_right (sphereForm_ne_zero o x)
  exact not_forall_inner_eq he c h2

/-- The function `⟪e, x⟫` on the sphere, as a form of degree 0. -/
theorem memLpForm_height (e : V) : MemLpForm (𝓡 (n + 1))
    (mzeroForm (𝓡 (n + 1)) fun x : Metric.sphere (0 : V) 1 => ⟪e, (x : V)⟫_ℝ) 2 vol :=
  ((contMDiffFormOn_height e).of_le (by simp)).memLpForm_of_compactSpace 2

/-- The function `⟪e, x⟫` is not harmonic for `e ≠ 0`. -/
theorem height_notMem_harmonic {e : V} (he : e ≠ 0) :
    (memLpForm_height (n := n) e).toLp ∉ LpForm.harmonic (𝓡 (n + 1)) ℝ vol univ ℝ 0 := by
  intro h
  have := connectedSpace_sphere (V := V) (n := n) Fact.out
  have h0 : ((memLpForm_height (n := n) e).toLp, (0 : LpForm (𝓡 (n + 1)) ℝ 1 2 vol)) ∈
      (D 0 2 vol univ ℝ).graph := LinearPMap.mem_ker_iff_mem_graph.1 h
  have h1 : MHasWeakExtDeriv (𝓡 (n + 1)) univ (memLpForm_height (n := n) e).toLp fun _ => 0 :=
    ((LpForm.mem_graph_extDeriv_iff (𝕜 := ℝ) haar_sphere).1 h0).congr_ae haar_sphere subset_rfl
      (.of_forall fun _ _ => rfl) (LpForm.coeFn_zero.mono fun _ hx _ => hx)
  obtain ⟨c, hc⟩ := h1.exists_ae_eq_const haar_sphere subset_rfl isPreconnected_univ
  have h1 := ContMDiffFormOn.eqOn_of_ae_eq
    ((contMDiffFormOn_height (V := V) (n := n) e).of_le (by simp))
    ((contMDiffFormOn_mzeroForm_iff isOpen_univ (by simp)).2 contMDiffOn_const)
    (haar_sphere (V := V)) isOpen_univ subset_rfl (by
      filter_upwards [hc, LpForm.coeFn_toLp (memLpForm_height (n := n) e)] with x h1 h2 _
      exact h2.symm.trans (h1 trivial))
  exact not_forall_inner_eq he c fun x => DFunLike.congr_fun (h1 x trivial) 0

/-- **An orthonormal basis of smooth eigenforms of top degree on a sphere.** For exactly one `i` the
eigenvalue is zero, since the space of the harmonic forms has dimension 1. -/
theorem exists_hilbertBasis_sphere : ∃ (ι : Type) (b : HilbertBasis ι ℝ
    (LpForm (𝓡 (n + 1)) ℝ (n + 1) 2 vol)) (l : ι → ℝ), (∀ i, 0 ≤ l i) ∧ Tendsto l cofinite atTop ∧
      (∀ i, (b i, l i • b i) ∈ (LinearPMap.hodgeLaplacian (D n 2 vol univ ℝ)
        (D (n + 1) 2 vol univ ℝ)).graph) ∧ (∃! i, l i = 0) ∧
          ∀ i, ∃ s, ContMDiffFormOn (𝓡 (n + 1)) ∞ s univ ∧ ∀ᵐ x ∂vol, b i x = s x := by
  obtain ⟨ι, b, l, s, h1, h2, h3, h4, h5, -⟩ := LpForm.exists_hilbertBasis_smooth (𝕜 := ℝ)
    (F := ℝ) (isContDiffMetric_sphere (V := V) (d := n + 1)) n
  refine ⟨ι, b, l, h1, h2, h3, ?_, fun i => ⟨s i, h4 i, h5 i⟩⟩
  have h6 := (LpForm.finrank_harmonic_eq_card (haar_sphere (V := V) (n := n)) h3 h2).symm.trans
    (finrank_harmonic_sphere_top (finBasisOfFinrankEq ℝ V Fact.out).orientation)
  obtain ⟨h7, ⟨i, hi⟩⟩ := Nat.card_eq_one_iff_unique.1 h6
  exact ⟨i, hi, fun j hj => congrArg Subtype.val (h7.elim ⟨j, hj⟩ ⟨i, hi⟩)⟩

/-- The same for functions. -/
theorem exists_hilbertBasis_sphere_zero : ∃ (ι : Type) (b : HilbertBasis ι ℝ
    (LpForm (𝓡 (n + 1)) ℝ 0 2 vol)) (l : ι → ℝ), (∀ i, 0 ≤ l i) ∧ Tendsto l cofinite atTop ∧
      (∀ i, (b i, l i • b i) ∈ (D 0 2 vol univ ℝ).adjointCompSelf.graph) ∧ (∃! i, l i = 0) ∧
        ∀ i, ∃ s, ContMDiffFormOn (𝓡 (n + 1)) ∞ s univ ∧ ∀ᵐ x ∂vol, b i x = s x := by
  obtain ⟨ι, b, l, s, h1, h2, h3, h4, h5, -⟩ := LpForm.exists_hilbertBasis_smooth_zero (𝕜 := ℝ)
    (F := ℝ) (isContDiffMetric_sphere (V := V) (d := n + 1))
  refine ⟨ι, b, l, h1, h2, h3, ?_, fun i => ⟨s i, h4 i, h5 i⟩⟩
  have h6 := (LpForm.finrank_harmonic_zero_eq_card (haar_sphere (V := V) (n := n)) h3 h2).symm.trans
    (finrank_harmonic_sphere_zero (V := V) (n := n))
  obtain ⟨h7, ⟨i, hi⟩⟩ := Nat.card_eq_one_iff_unique.1 h6
  exact ⟨i, hi, fun j hj => congrArg Subtype.val (h7.elim ⟨j, hj⟩ ⟨i, hi⟩)⟩

/-- **The only coclosed smooth form in the class of the volume form** is the volume form. -/
example {t : ∀ x : Metric.sphere (0 : V) 1, TangentSpace (𝓡 (n + 1)) x [⋀^Fin (n + 1)]→L[ℝ] ℝ}
    (ht : ContMDiffFormOn (𝓡 (n + 1)) ∞ t univ) (h : mextDeriv (𝓡 (n + 1)) t = 0)
    (h' : ∀ x, mcodiff (𝓡 (n + 1)) t x = 0)
    (hc : DeRhamCohomology.of ℝ ht h = DeRhamCohomology.of ℝ
      (contMDiffFormOn_sphereForm (n := n + 1) o) (funext (mextDeriv_sphereForm o))) :
    t = sphereForm (n := n + 1) o :=
  (DeRhamCohomology.existsUnique_harmonic isContDiffMetric_sphere _).unique
    ⟨h', ht, h, hc⟩ ⟨mcodiff_sphereForm o, contMDiffFormOn_sphereForm o, _, rfl⟩

/-- The Hodge decomposition of a smooth function on a sphere. -/
example {ω : ∀ x : Metric.sphere (0 : V) 1, TangentSpace (𝓡 (n + 1)) x [⋀^Fin 0]→L[ℝ] ℂ}
    (hω : ContMDiffFormOn (𝓡 (n + 1)) ∞ ω univ) :=
  hω.exists_hodge_decomposition_zero isContDiffMetric_sphere

/-- If a vector is not in the closed kernel of `T`, an orthonormal basis of eigenvectors of `T`
contains a vector whose eigenvalue is not zero. -/
private theorem exists_eigenvalue_ne_zero {X ι : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] (b : HilbertBasis ι ℝ X) {T : X →ₗ.[ℝ] X} {l : ι → ℝ}
    (hb : ∀ i, (b i, l i • b i) ∈ T.graph) (hT : IsClosed (T.ker : Set X)) {x : X}
    (hx : x ∉ T.ker) : ∃ i, l i ≠ 0 := by
  by_contra! h
  refine hx ?_
  have h1 : (Submodule.span ℝ (range b)).topologicalClosure ≤ T.ker := by
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.2 ?_) hT
    rintro _ ⟨i, rfl⟩
    have h2 := hb i
    rw [h i, zero_smul] at h2
    exact LinearPMap.mem_ker_iff_mem_graph.2 h2
  exact h1 (b.dense_span ▸ Submodule.mem_top)

/-- **An eigenfunction and its derivative.** There are a function `f ≠ 0` on the sphere with
`δdf = c f` and `c > 0`, and the 1-form `v = df ≠ 0` is an eigenform with the same eigenvalue. -/
theorem exists_eigenfunction_sphere : ∃ c > (0 : ℝ), ∃ (f : LpForm (𝓡 (n + 1)) ℝ 0 2 vol)
    (v : LpForm (𝓡 (n + 1)) ℝ 1 2 vol), f ≠ 0 ∧ v ≠ 0 ∧ (f, v) ∈ (D 0 2 vol univ ℝ).graph ∧
      (v, c • f) ∈ (δ 0 vol univ ℝ).graph ∧ (f, c • f) ∈ (D 0 2 vol univ ℝ).adjointCompSelf.graph ∧
      (v, c • v) ∈ (LinearPMap.hodgeLaplacian (D 0 2 vol univ ℝ) (D 1 2 vol univ ℝ)).graph := by
  have hμ : IsLocallyHaarOn (𝓡 (n + 1)) univ vol := haar_sphere
  have : Nontrivial V := Module.nontrivial_of_finrank_pos (R := ℝ) (by
    rw [(Fact.out : finrank ℝ V = n + 1 + 1)]
    omega)
  obtain ⟨e, he⟩ := exists_ne (0 : V)
  obtain ⟨ι, b, l, h1, -, h2, -⟩ := exists_hilbertBasis_sphere_zero (V := V) (n := n)
  have h3 := LinearPMap.ker_adjointCompSelf (T := D 0 2 vol univ ℝ)
    (LpForm.dense_domain_extDeriv hμ (by simp))
  have h4 : (memLpForm_height e).toLp ∉ (D 0 2 vol univ ℝ).adjointCompSelf.ker := by
    rw [h3]
    exact height_notMem_harmonic he
  obtain ⟨i, hi⟩ := exists_eigenvalue_ne_zero b h2
    (LinearPMap.isClosed_ker (LpForm.isSelfAdjoint_adjointCompSelf_extDeriv hμ).isClosed) h4
  obtain ⟨v, h5, h6⟩ := LinearPMap.mem_graph_adjointCompSelf_iff_exists.1 (h2 i)
  refine ⟨l i, (h1 i).lt_of_ne' hi, b i, v, b.orthonormal.ne_zero i, fun h => ?_, h5, h6, h2 i,
    LpForm.hodgeLaplacian_smul_of_extDeriv_zero hμ (h2 i) h5⟩
  exact smul_ne_zero hi (b.orthonormal.ne_zero i)
    ((δ 0 vol univ ℝ).mem_graph_snd_inj h6 (Submodule.zero_mem _) h)

/-- The codifferential of an eigenform of degree 1 is an eigenfunction. -/
example : ∃ c > (0 : ℝ), ∃ (v : LpForm (𝓡 (n + 1)) ℝ 1 2 vol) (g : LpForm (𝓡 (n + 1)) ℝ 0 2 vol),
    g ≠ 0 ∧ (v, g) ∈ (δ 0 vol univ ℝ).graph ∧
      (g, c • g) ∈ (D 0 2 vol univ ℝ).adjointCompSelf.graph := by
  obtain ⟨c, hc, f, v, hf, -, -, h1, -, h2⟩ := exists_eigenfunction_sphere (V := V) (n := n)
  exact ⟨c, hc, v, c • f, smul_ne_zero hc.ne' hf, h1,
    LpForm.hodgeLaplacian_smul_of_codiff_zero haar_sphere h2 h1⟩

end sphere

section sphere_two

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {n : ℕ}
  [Fact (finrank ℝ V = n + 1 + 1 + 1)] [MeasurableSpace (Metric.sphere (0 : V) 1)]
  [BorelSpace (Metric.sphere (0 : V) 1)]

local notation "vol" => riemannianVolume (𝓡 (n + 1 + 1)) (Metric.sphere (0 : V) 1)

local notation "D" => LpForm.extDeriv (𝓡 (n + 1 + 1)) ℝ

local notation "δ" => LpForm.codiff (𝓡 (n + 1 + 1)) ℝ

/-- **Eigenforms of degree `n + 1` on the sphere of dimension `n + 2`.** There are an eigenform
`w ≠ 0` of top degree with an eigenvalue `c > 0`, and `v = δw ≠ 0` with `dv = c w`; the form `v` is
an eigenform with the same eigenvalue. -/
theorem exists_eigenform_sphere : ∃ c > (0 : ℝ), ∃ (w : LpForm (𝓡 (n + 1 + 1)) ℝ (n + 2) 2 vol)
    (v : LpForm (𝓡 (n + 1 + 1)) ℝ (n + 1) 2 vol), w ≠ 0 ∧ v ≠ 0 ∧
      (w, v) ∈ (δ (n + 1) vol univ ℝ).graph ∧ (v, c • w) ∈ (D (n + 1) 2 vol univ ℝ).graph ∧
      (w, c • w) ∈ (LinearPMap.hodgeLaplacian (D (n + 1) 2 vol univ ℝ)
        (D (n + 2) 2 vol univ ℝ)).graph ∧
      (v, c • v) ∈ (LinearPMap.hodgeLaplacian (D n 2 vol univ ℝ)
        (D (n + 1) 2 vol univ ℝ)).graph := by
  have hμ : IsLocallyHaarOn (𝓡 (n + 1 + 1)) univ vol := haar_sphere
  have : Nontrivial V := Module.nontrivial_of_finrank_pos (R := ℝ) (by
    rw [(Fact.out : finrank ℝ V = n + 1 + 1 + 1)]
    omega)
  obtain ⟨e, he⟩ := exists_ne (0 : V)
  obtain ⟨ι, b, l, h1, -, h2, -⟩ := exists_hilbertBasis_sphere (V := V) (n := n + 1)
  let o : Orientation ℝ V (Fin (n + 1 + 1 + 1)) := (finBasisOfFinrankEq ℝ V Fact.out).orientation
  have h3 := LpForm.ker_hodgeLaplacian (F := ℝ) (𝕜 := ℝ) (n := n + 1) hμ
  have h4 : (memLpForm_heightForm o e).toLp ∉ (LinearPMap.hodgeLaplacian (D (n + 1) 2 vol univ ℝ)
      (D (n + 2) 2 vol univ ℝ)).ker := by
    rw [h3, ← LpForm.harmonic_succ]
    exact heightForm_notMem_harmonic o he
  obtain ⟨i, hi⟩ := exists_eigenvalue_ne_zero b h2
    (LinearPMap.isClosed_ker (LpForm.isSelfAdjoint_hodgeLaplacian hμ).isClosed) h4
  obtain ⟨u, v, z₁, z₂, -, h5, h6, h7, h8⟩ := (LpForm.mem_graph_hodgeLaplacian_iff hμ).1 (h2 i)
  -- there are no forms of degree `n + 3`
  have h9 : u = 0 := LpForm.eq_zero_of_finrank_lt (by simp) u
  have h10 : z₁ = 0 := (δ (n + 2) vol univ ℝ).mem_graph_snd_inj h6 (Submodule.zero_mem _) h9
  rw [h10, zero_add] at h8
  have h11 : l i • b i ≠ 0 := smul_ne_zero hi (b.orthonormal.ne_zero i)
  have h12 : (v, l i • b i) ∈ (D (n + 1) 2 vol univ ℝ).graph :=
    h8 ▸ (LpForm.mem_graph_extDeriv_iff hμ).2 h7
  refine ⟨l i, (h1 i).lt_of_ne' hi, b i, v, b.orthonormal.ne_zero i, fun h => h11 ?_, h5, h12, h2 i,
    LpForm.hodgeLaplacian_smul_of_codiff hμ (h2 i) h5⟩
  exact (D (n + 1) 2 vol univ ℝ).mem_graph_snd_inj h12 (Submodule.zero_mem _) h

/-- **A coclosed form of positive degree that is not zero.** The form `v = δ(⟪e, x⟫ ω₀)` with
`e ≠ 0` on the sphere of dimension `n + 2` satisfies the hypotheses of
`LpForm.exists_mem_graph_codiff_extDeriv_green`, so that `v = δw` with `w = dGv`. -/
theorem exists_codiff_heightForm (o : Orientation ℝ V (Fin (n + 1 + 1 + 1))) {e : V} (he : e ≠ 0) :
    ∃ v : LpForm (𝓡 (n + 1 + 1)) ℝ (n + 1) 2 vol,
      ((memLpForm_heightForm o e).toLp, v) ∈ (δ (n + 1) vol univ ℝ).graph ∧ v ≠ 0 ∧ ∃ w,
        (LpForm.green (𝓡 (n + 1 + 1)) ℝ vol ℝ haar_sphere (n + 1) v, w) ∈
          (D (n + 1) 2 vol univ ℝ).graph ∧ (w, v) ∈ (δ (n + 1) vol univ ℝ).graph := by
  have hμ : IsLocallyHaarOn (𝓡 (n + 1 + 1)) univ vol := haar_sphere
  have hs := contMDiffFormOn_heightForm o e
  have hg := isContDiffMetric_sphere (V := V) (d := n + 1 + 1)
  have h1 : MemLpForm (𝓡 (n + 1 + 1)) (mcodiff (𝓡 (n + 1 + 1)) (heightForm o e)) 2 vol :=
    ContMDiffFormOn.memLpForm_of_compactSpace
      ((hs.mcodiff isOpen_univ hg (r := ∞) (by simp) le_rfl).of_le (by simp)) 2
  have h2 : ((memLpForm_heightForm o e).toLp, h1.toLp) ∈ (δ (n + 1) vol univ ℝ).graph :=
    (LpForm.mem_graph_codiff_iff_of_hasSmallCutoffs hasSmallCutoffs_of_compactSpace hμ).2
      (((hs.of_le (by simp)).mhasWeakCodiff_mcodiff isOpen_univ (hg.of_le (by simp))).congr_ae
        ((LpForm.coeFn_toLp _).mono fun _ hx _ => hx.symm)
        ((LpForm.coeFn_toLp h1).mono fun _ hx _ => hx.symm))
  refine ⟨h1.toLp, h2, fun h0 => ?_, ?_⟩
  · refine heightForm_notMem_harmonic o he ⟨mem_ker_extDeriv_top _, ?_⟩
    exact LinearPMap.mem_ker_iff_mem_graph.2 (h0 ▸ h2)
  · obtain ⟨y, -, hy⟩ := (LinearPMap.mem_graph_iff _).1 h2
    have h3 := LpForm.codiff_mem_ker_codiff hμ y
    rw [hy] at h3
    refine LpForm.exists_mem_graph_codiff_extDeriv_green hμ h3 fun x hx => ?_
    exact LinearPMap.inner_eq_zero_of_mem_ker (A := D (n + 1) 2 vol univ ℝ)
      (LpForm.dense_domain_extDeriv hμ (by simp)) hx.1 h2

/-- The exterior derivative of an eigenform of degree `n + 1` is an eigenform. -/
example : ∃ c > (0 : ℝ), ∃ (v : LpForm (𝓡 (n + 1 + 1)) ℝ (n + 1) 2 vol)
    (w : LpForm (𝓡 (n + 1 + 1)) ℝ (n + 2) 2 vol), w ≠ 0 ∧
      (v, w) ∈ (D (n + 1) 2 vol univ ℝ).graph ∧
      (w, c • w) ∈ (LinearPMap.hodgeLaplacian (D (n + 1) 2 vol univ ℝ)
        (D (n + 2) 2 vol univ ℝ)).graph := by
  obtain ⟨c, hc, w, v, hw, -, -, h1, -, h2⟩ := exists_eigenform_sphere (V := V) (n := n)
  exact ⟨c, hc, v, c • w, smul_ne_zero hc.ne' hw, h1,
    LpForm.hodgeLaplacian_smul_of_extDeriv haar_sphere h2 h1⟩

end sphere_two

/-! ### The punctured plane -/

/-- A form that is only almost everywhere equal to the angular form is, after a change on a null
set, a form whose components are harmonic functions on the punctured plane. -/
example {u : ℂ → ℂ [⋀^Fin 1]→L[ℝ] ℝ} (hu : ∀ᵐ z, u z = angularForm z) :
    ∃ v : ℂ → ℂ [⋀^Fin 1]→L[ℝ] ℝ, (∀ᵐ z, z ∈ ({0}ᶜ : Set ℂ) → u z = v z) ∧
      InnerProductSpace.HarmonicOnNhd v {0}ᶜ := by
  have hμ := isLocallyHaarOn_univ_of_isAddHaar (volume : Measure ℂ)
  have hu' : ∀ᵐ z, z ∈ ({0}ᶜ : Set ℂ) → angularForm z = u z := hu.mono fun z hz _ => hz.symm
  have h1 : MHasWeakExtDeriv 𝓘(ℝ, ℂ) {0}ᶜ u fun _ => 0 :=
    weak_angularForm.congr_ae hμ (subset_univ _) hu' (.of_forall fun _ _ => rfl)
  have h2 : MHasWeakCodiff 𝓘(ℝ, ℂ) {0}ᶜ volume u fun _ => 0 :=
    (mhasWeakCodiff_flatCodiff isOpen_compl_singleton
      (contDiffOn_angularForm.of_le (by simp))).congr_ae hu'
        (.of_forall fun z hz => flatCodiff_angularForm hz)
  have h3 (K : Set ℂ) (hK : K ⊆ {0}ᶜ) (hKc : IsCompact K) : MemLp u 2 (volume.restrict K) := by
    have h := (FormFibre.equivL ℂ ℝ 1).toContinuousLinearMap.comp_memLp'
      (memLpForm_iff_memLp.1 (angularForm_mem_locClosed.1 K hK hKc))
    exact h.ae_eq (ae_restrict_of_ae (hu.mono fun _ hz => hz.symm))
  obtain ⟨v, -, h3, -, -, h4⟩ :=
    ((mhasWeakExtDeriv_iff volume).1 h1).exists_harmonicOnNhd h2 h3
  exact ⟨v, h3, h4⟩

/-- **The restriction of the closed 1-forms** from the punctured plane to the annulus
`1/2 < |z| < 3`, modulo the exact forms, has finite rank, and the rank is not zero. -/
example : FiniteDimensional ℝ ((LpForm.locClosed 𝓘(ℝ, ℂ) ℝ 1 volume ℝ
      (isOpen_compl_singleton (x := (0 : ℂ)))).map
        (LpForm.locExact 𝓘(ℝ, ℂ) ℝ volume ℝ (isOpen_openAnnulus (1 / 2) 3) 1).mkQ) ∧
    (LpForm.locClosed 𝓘(ℝ, ℂ) ℝ 1 volume ℝ (isOpen_compl_singleton (x := (0 : ℂ)))).map
      (LpForm.locExact 𝓘(ℝ, ℂ) ℝ volume ℝ (isOpen_openAnnulus (1 / 2) 3) 1).mkQ ≠ ⊥ := by
  have hμ := isLocallyHaarOn_univ_of_isAddHaar (volume : Measure ℂ)
  refine ⟨LpForm.finiteDimensional_map_locClosed hμ _ _ (isCompact_closure_openAnnulus _ _)
    (fun z hz => mem_compl_singleton_iff.2 fun h => ?_) 1, fun h => ?_⟩
  · have h1 := (closure_openAnnulus_subset _ _ hz).1
    rw [h, norm_zero] at h1
    norm_num at h1
  · have h1 := Submodule.mem_map_of_mem (f := (LpForm.locExact 𝓘(ℝ, ℂ) ℝ volume ℝ
      (isOpen_openAnnulus (1 / 2) 3) 1).mkQ) angularForm_mem_locClosed
    rw [h, Submodule.mem_bot] at h1
    exact not_exact_angularForm_openAnnulus (by norm_num) (by norm_num)
      ((Submodule.Quotient.mk_eq_zero _).1 h1).2

end HodgeExamples
