import Geomlib.Lattice.SmallRoot
import Geomlib.Manifold.Riemannian.ClosedProduct
import LeanHidden.ExamplesSphere
import LeanHidden.Levenshtein
import LeanHidden.Products

/-!
# Examples: a product with the Poincaré sphere

Context: pure mathematics (spectral geometry). A row of the table of examples in dimension `7` of
the paper "One limit for the hidden dimensions".

* `massNumber_poincareSphere_prod`: `S³/2I × T⁴`, where the dual lattice of the torus is of type
  `D₄` and has shortest vectors of length `√168 / 2π`, has `m = 7.3111`.
* `exists_massNumber_poincareSphere_prod`: this product exists.
-/

open MeasureTheory Set MetricMeasure FlatOrbifold

noncomputable section

/-- `S³/2I × ℝ⁴/Λ`, where the dual lattice is `D₄` with shortest vectors of length `√168 / 2π`:
`m = 7.3111`. The lattice enters only by the length of its shortest vectors and by its covolume. -/
theorem massNumber_poincareSphere_prod {P : Type} [MetricSpace P] [CompactSpace P]
    [MeasurableSpace P] [BorelSpace P] {q : RoundSphere 3 → P}
    (hq : IsMetricQuotient (binaryIcosahedral.map leftMul) q)
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin 4))) [DiscreteTopology L] [IsZLattice ℝ L]
    (h : 4 * Real.pi ^ 2 * minNorm (dual L) ^ 2 = 168)
    (h' : ZLattice.covolume (dual L) volume = minNorm (dual L) ^ 4 / 2) :
    massNumber 7 (RProd P (Orbifold (translations L))) ∈ Ioo (7.3110 : ℝ) 7.3111 := by
  obtain ⟨hP, hl, hV, -⟩ := massNumber_poincareSphere hq
  have hT := isClosedRicciNonneg_flatTorus L
  have hl' := (firstEigenvalue_flatTorus L (by norm_num)).trans h
  have hπ := Real.pi_pos
  -- the volume of the torus
  have h1 : minNorm (dual L) ^ 4 = 1764 / Real.pi ^ 4 := by
    rw [eq_div_iff (by positivity)]
    have h2 : minNorm (dual L) ^ 2 * Real.pi ^ 2 = 42 := by linarith
    calc _ = (minNorm (dual L) ^ 2 * Real.pi ^ 2) ^ 2 := by ring
      _ = _ := by rw [h2]; norm_num
  have hV' : (vol 4 (Orbifold (translations L))).real univ = Real.pi ^ 4 / 882 := by
    rw [vol_flatTorus]
    have h2 := covolume_dual L
    rw [h', h1] at h2
    have h3 := ZLattice.covolume_pos L volume
    field_simp at h2 ⊢
    linarith
  have h2 : massNumber 7 (RProd P (Orbifold (translations L))) ^ 7 =
      √168 ^ 7 * (Real.pi ^ 6 / 52920) := by
    rw [massNumber_pow (by norm_num)]
    have h3 := hP.firstEigenvalue_prod (k := 3) (l := 4) (by norm_num) (by norm_num) hT
    have h4 := hP.vol_prod (k := 3) (l := 4) hT
    rw [hl, hl', min_self] at h3
    rw [hV, hV'] at h4
    rw [h3, h4]
    ring
  have h3 : (massNumber 7 (RProd P (Orbifold (translations L))) ^ 7) ^ 2 =
      168 ^ 7 * Real.pi ^ 12 / 52920 ^ 2 := by
    rw [h2, mul_pow, ← pow_mul, mul_comm 7 2, pow_mul, Real.sq_sqrt (by norm_num)]
    ring
  have h4 := massNumber_nonneg 7 (RProd P (Orbifold (translations L)))
  have h5 : (3.141592 : ℝ) ^ 12 < Real.pi ^ 12 := by gcongr; exact Real.pi_gt_d6
  have h6 : Real.pi ^ 12 < (3.141593 : ℝ) ^ 12 := by gcongr; exact Real.pi_lt_d6
  constructor
  · refine lt_of_pow_lt_pow_left₀ 7 h4 (lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_)
    rw [h3, lt_div_iff₀ (by norm_num)]
    norm_num at h5 ⊢
    linarith
  · refine lt_of_pow_lt_pow_left₀ 7 (by norm_num) (lt_of_pow_lt_pow_left₀ 2 (by norm_num) ?_)
    rw [h3, div_lt_iff₀ (by norm_num)]
    norm_num at h6 ⊢
    linarith

/-- The product `S³/2I × T⁴` of `massNumber_poincareSphere_prod` exists, and it is a closed manifold
with `Ric ≥ 0` of dimension `7`. -/
theorem exists_massNumber_poincareSphere_prod :
    ∃ (P : Type) (_ : MetricSpace P) (_ : CompactSpace P) (_ : MeasurableSpace P)
      (_ : BorelSpace P) (q : RoundSphere 3 → P) (L : Submodule ℤ (EuclideanSpace ℝ (Fin 4)))
      (_ : DiscreteTopology L) (_ : IsZLattice ℝ L),
      IsMetricQuotient (binaryIcosahedral.map leftMul) q ∧
      4 * Real.pi ^ 2 * minNorm (dual L) ^ 2 = 168 ∧
      ZLattice.covolume (dual L) volume = minNorm (dual L) ^ 4 / 2 ∧
      IsClosedRicciNonneg 7 (RProd P (Orbifold (translations L))) ∧
      massNumber 7 (RProd P (Orbifold (translations L))) ∈ Ioo (7.3110 : ℝ) 7.3111 := by
  have hπ := Real.pi_pos
  have hfin : Finite (binaryIcosahedral.map leftMul) :=
    inferInstanceAs (Finite (binaryIcosahedral.map (leftMulSphere quaternionEquiv)))
  obtain ⟨P, _, q, hq⟩ := exists_isMetricQuotient (binaryIcosahedral.map leftMul)
  let : MeasurableSpace P := borel P
  have : BorelSpace P := ⟨rfl⟩
  have : CompactSpace P := (massNumber_poincareSphere hq).1.1
  obtain ⟨L, _, _, h1, h2⟩ := exists_lattice_D_four (r := √168 / (2 * Real.pi)) (by positivity)
  have h3 : 4 * Real.pi ^ 2 * minNorm (dual (dual L)) ^ 2 = 168 := by
    rw [dual_dual, h1, div_pow, Real.sq_sqrt (by norm_num)]
    field_simp
    norm_num
  have h4 : ZLattice.covolume (dual (dual L)) volume = minNorm (dual (dual L)) ^ 4 / 2 := by
    have h5 := covolume_dual (dual L)
    rw [covolume_dual L, inv_inv] at h5
    rw [h5, dual_dual, h2]
    ring
  exact ⟨P, inferInstance, inferInstance, borel P, inferInstance, q, dual L, inferInstance,
    inferInstance, hq, h3, h4,
    (massNumber_poincareSphere hq).1.prod (k := 3) (l := 4) (isClosedRicciNonneg_flatTorus _),
    massNumber_poincareSphere_prod hq (dual L) h3 h4⟩

end
