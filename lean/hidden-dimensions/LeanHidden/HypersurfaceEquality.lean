import Geomlib.Crystallographic.TorusFibre
import Geomlib.Manifold.Riemannian.CircleManifold
import LeanHidden.Levenshtein
import LeanHidden.Products

/-!
# Equality in Theorem 4.2

Context: pure mathematics (spectral geometry). Section 4 of the paper "One limit for the hidden
dimensions": the bounds `m ≤ 2π |Σ| / V^{(n-1)/n}` for a minimal hypersurface `Σ`, and
`m ≤ π |Σ| / V^{(n-1)/n}` for a minimal hypersurface that bounds a domain, are equalities in some
cases.

* `vol_fibre`, `exists_riemannian_flatTorus`: the fibres of `ξ · x` on a flat torus, where `ξ` is a
  shortest vector of the dual lattice, are connected minimal hypersurfaces of area `|ξ| V`, and two
  of them bound a domain.
* `theorem_4_2_equality_torus`: both bounds are equalities on every flat torus.
* `theorem_4_2_equality_product`: products `N × S¹(L)` with `Σ = N × {t}`, or with two copies of
  `N`. There is equality if and only if `4π²/L² ≤ λ₁(N)`.
-/

open MeasureTheory Set Bundle Manifold MetricMeasure FlatOrbifold
open scoped ContDiff

noncomputable section

universe w

/-! ### Flat tori -/

section torus

variable {n : ℕ} (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) [DiscreteTopology L] [IsZLattice ℝ L]
  {ξ : EuclideanSpace ℝ (Fin n)}

private theorem ne_zero_of_shortest (hn : 0 < n) (hmin : ‖ξ‖ = minNorm (dual L)) : ξ ≠ 0 := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rw [← norm_pos_iff, hmin]
  exact minNorm_pos (dual L)

private theorem exists_inner_eq_one (hn : 0 < n) (hξ : ξ ∈ dual L)
    (hmin : ‖ξ‖ = minNorm (dual L)) : ∃ v ∈ L, inner ℝ ξ v = (1 : ℝ) :=
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  exists_mem_inner_eq_one hξ (ne_zero_of_shortest L hn hmin) fun _ hη h0 =>
    hmin.trans_le (minNorm_le (dual L) hη h0)

/-- The area of a fibre: `|Σ| = |ξ| V`. -/
theorem vol_fibre (hn : 0 < n) (hξ : ξ ∈ dual L) (h0 : ξ ≠ 0) (t : ℝ) :
    (vol (n - 1) (Orbifold (translations L))).real (torusFibre L ξ t) =
      ‖ξ‖ * ZLattice.covolume L volume := by
  rw [measureReal_def, vol_torusFibre hn hξ h0, ENNReal.toReal_ofReal (mul_nonneg (norm_nonneg ξ)
    (ZLattice.covolume_pos L volume).le)]

/-- The torus as a Riemannian manifold, with a connected and minimal fibre, and with two fibres that
bound a slab. -/
theorem exists_riemannian_flatTorus (hn : 0 < n) (hξ : ξ ∈ dual L)
    (hmin : ‖ξ‖ = minNorm (dual L)) {s t : ℝ} (hs : s < t) (ht : t < s + 1) :
    ∃ (_ : ChartedSpace (EuclideanSpace ℝ (Fin n)) (Orbifold (translations L)))
      (_ : IsManifold (𝓡 n) ∞ (Orbifold (translations L)))
      (_ : RiemannianBundle fun x : Orbifold (translations L) => TangentSpace (𝓡 n) x)
      (_ : IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
        fun x : Orbifold (translations L) => TangentSpace (𝓡 n) x)
      (_ : IsRiemannianManifold (𝓡 n) (Orbifold (translations L))),
      RicciFlat (𝓡 n) (Orbifold (translations L)) ∧ IsHypersurface (𝓡 n) (torusFibre L ξ t) ∧
      IsConnected (torusFibre L ξ t) ∧ IsMinimal (𝓡 n) (torusFibre L ξ t) ∧
      IsHypersurface (𝓡 n) (torusFibre L ξ s ∪ torusFibre L ξ t) ∧
      IsMinimal (𝓡 n) (torusFibre L ξ s ∪ torusFibre L ξ t) ∧
      IsDomainWithBoundary (𝓡 n) (torusSlab L ξ s t) (torusFibre L ξ s ∪ torusFibre L ξ t) := by
  obtain ⟨i1, i2, i3, i4, i5, h1, h2⟩ := exists_riemannian_torus L
  exact ⟨i1, i2, i3, i4, i5, h1, h2 ξ hξ (exists_inner_eq_one L hn hξ hmin) s t hs ht⟩

/-- **(a) and (b) are equalities on every flat torus**, for a shortest vector `ξ` of the dual
lattice: (a) for one fibre, (b) for two parallel fibres. -/
theorem theorem_4_2_equality_torus (hn : 0 < n) (hξ : ξ ∈ dual L)
    (hmin : ‖ξ‖ = minNorm (dual L)) {s t : ℝ} (hs : s < t) (ht : t < s + 1) :
    massNumber n (Orbifold (translations L)) =
        2 * Real.pi * (vol (n - 1) (Orbifold (translations L))).real (torusFibre L ξ t) /
          (vol n (Orbifold (translations L))).real univ ^ ((n - 1) / n : ℝ) ∧
      massNumber n (Orbifold (translations L)) =
        Real.pi * (vol (n - 1) (Orbifold (translations L))).real
            (torusFibre L ξ s ∪ torusFibre L ξ t) /
          (vol n (Orbifold (translations L))).real univ ^ ((n - 1) / n : ℝ) := by
  have h0 := ne_zero_of_shortest L hn hmin
  have h1 := exists_inner_eq_one L hn hξ hmin
  have hV := ZLattice.covolume_pos L volume
  have hπ := Real.pi_pos
  set V := ZLattice.covolume L volume
  have hfin : ∀ r, vol (n - 1) (Orbifold (translations L)) (torusFibre L ξ r) ≠ ⊤ := fun r => by
    rw [vol_torusFibre hn hξ h0]
    exact ENNReal.ofReal_ne_top
  have hd : Disjoint (torusFibre L ξ s) (torusFibre L ξ t) := by
    refine Set.disjoint_left.2 fun p hp hp' => ?_
    obtain ⟨x, rfl⟩ := Orbifold.mk_surjective _ p
    obtain ⟨k, hk⟩ := (mk_mem_torusFibre hξ).1 hp
    obtain ⟨l, hl⟩ := (mk_mem_torusFibre hξ).1 hp'
    have h2 : (l : ℝ) < k := by linarith
    have h3 : (k : ℝ) < l + 1 := by linarith
    have h4 : l < k := by exact_mod_cast h2
    have h5 : k < l + 1 := by exact_mod_cast h3
    lia
  have h2 : V ^ (1 / n : ℝ) = V / V ^ ((n - 1) / n : ℝ) := by
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    rw [eq_div_iff (by positivity), ← Real.rpow_add hV, ← add_div, add_sub_cancel, div_self hn',
      Real.rpow_one]
  have h3 : massNumber n (Orbifold (translations L)) =
      2 * Real.pi * (‖ξ‖ * V) / V ^ ((n - 1) / n : ℝ) := by
    rw [massNumber, firstEigenvalue_flatTorus L hn, vol_flatTorus, h2, ← hmin,
      show 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 = (2 * Real.pi * ‖ξ‖) ^ 2 by ring,
      Real.sqrt_sq (by positivity)]
    ring
  rw [measureReal_union hd (isClosed_torusFibre hξ h1 t).measurableSet (hfin s) (hfin t),
    vol_fibre L hn hξ h0, vol_fibre L hn hξ h0, vol_flatTorus]
  refine ⟨h3, h3.trans ?_⟩
  ring

end torus

/-! ### Products with a circle -/

section product

variable {N : Type w} [MetricSpace N] [CompactSpace N] [MeasurableSpace N] [BorelSpace N]

omit [CompactSpace N] in
/-- The volume of a copy `N × {y}` of `N` in a product. -/
theorem vol_copy {Y : Type*} [MetricSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (k : ℕ) (y : Y) : vol k (RProd N Y) {z | z.snd = y} = vol k N univ := by
  have h1 : Isometry fun x : N => (WithLp.toLp 2 (x, y) : RProd N Y) :=
    Isometry.of_dist_eq fun x x' => by
      rw [WithLp.dist_eq_sqrt]
      simp
  have h2 : {z : RProd N Y | z.snd = y} =
      (fun x : N => (WithLp.toLp 2 (x, y) : RProd N Y)) '' univ := by
    ext z
    constructor
    · rintro rfl
      exact ⟨z.fst, mem_univ _, rfl⟩
    · rintro ⟨x, -, rfl⟩
      rfl
  rw [h2]
  exact h1.euclideanHausdorffMeasure_image univ

/-- **Equality on `N × S¹(L)` if and only if `4π²/L² ≤ λ₁(N)`**: (a) for `Σ = N × {t}`, with
`|Σ| = |N|` and `V = L |N|`, and (b) for two copies `N × {s, t}`. -/
theorem theorem_4_2_equality_product {k : ℕ} (hk : 0 < k) (hN : IsClosedRicciNonneg k N) {L : ℝ}
    [Fact (0 < L)] {s t : AddCircle L} (hst : s ≠ t) :
    (vol k (RProd N (AddCircle L))).real {z | z.snd = t} = (vol k N).real univ ∧
      (massNumber (k + 1) (RProd N (AddCircle L)) =
        2 * Real.pi * (vol k (RProd N (AddCircle L))).real {z | z.snd = t} /
          (vol (k + 1) (RProd N (AddCircle L))).real univ ^ (k / (k + 1) : ℝ) ↔
        4 * Real.pi ^ 2 / L ^ 2 ≤ firstEigenvalue (vol k N)) ∧
      (massNumber (k + 1) (RProd N (AddCircle L)) =
        Real.pi * (vol k (RProd N (AddCircle L))).real {z | z.snd = s ∨ z.snd = t} /
          (vol (k + 1) (RProd N (AddCircle L))).real univ ^ (k / (k + 1) : ℝ) ↔
        4 * Real.pi ^ 2 / L ^ 2 ≤ firstEigenvalue (vol k N)) := by
  have hL : 0 < L := Fact.out
  have hπ := Real.pi_pos
  have hfin := hN.isFiniteMeasure_vol
  have hA := hN.vol_real_univ_pos
  have hC : IsClosedRicciNonneg 1 (AddCircle L) := isClosedRicciNonneg_addCircle
  have h1 : ∀ t : AddCircle L,
      (vol k (RProd N (AddCircle L))).real {z | z.snd = t} = (vol k N).real univ := fun t => by
    rw [measureReal_def, vol_copy, measureReal_def]
  have hm : ∀ t : AddCircle L, MeasurableSet {z : RProd N (AddCircle L) | z.snd = t} := fun t => by
    have h2 : Continuous fun z : RProd N (AddCircle L) => z.snd :=
      continuous_snd.comp (WithLp.homeomorphProd 2 N (AddCircle L)).continuous
    exact (isClosed_singleton.preimage h2).measurableSet
  have h2 : (vol k (RProd N (AddCircle L))).real {z | z.snd = s ∨ z.snd = t} =
      2 * (vol k N).real univ := by
    have h3 : {z : RProd N (AddCircle L) | z.snd = s ∨ z.snd = t} =
        {z | z.snd = s} ∪ {z | z.snd = t} := rfl
    have h4 : Disjoint {z : RProd N (AddCircle L) | z.snd = s} {z | z.snd = t} :=
      Set.disjoint_left.2 fun z hz hz' => hst (hz.symm.trans hz')
    rw [h3, measureReal_union h4 (hm t) (by rw [vol_copy]; exact measure_ne_top _ _)
      (by rw [vol_copy]; exact measure_ne_top _ _), h1, h1, two_mul]
  have hV := hN.vol_prod hC
  rw [vol_real_univ_addCircle] at hV
  have hl := hN.firstEigenvalue_prod hk one_pos hC
  rw [firstEigenvalue_addCircle] at hl
  set A := (vol k N).real univ
  set l := firstEigenvalue (vol k N)
  -- both numbers in terms of `λ₁`
  have key : massNumber (k + 1) (RProd N (AddCircle L)) =
      2 * Real.pi * A / (A * L) ^ (k / (k + 1) : ℝ) ↔ 4 * Real.pi ^ 2 / L ^ 2 ≤ l := by
    have h3 : (A * L) ^ (1 / ((k + 1 : ℕ) : ℝ)) = A * L / (A * L) ^ (k / (k + 1) : ℝ) := by
      rw [eq_div_iff (by positivity), ← Real.rpow_add (by positivity)]
      push_cast
      rw [← add_div, add_comm (1 : ℝ), div_self (by positivity), Real.rpow_one]
    rw [massNumber, hl, hV, h3, ← mul_div_assoc, div_left_inj₀ (by positivity)]
    have h4 : 4 * Real.pi ^ 2 / L ^ 2 = (2 * Real.pi / L) ^ 2 := by ring
    rw [h4]
    constructor
    · intro h
      have h5 : √(min l ((2 * Real.pi / L) ^ 2)) = 2 * Real.pi / L := by
        rw [eq_div_iff hL.ne']
        refine mul_right_cancel₀ hA.ne' ?_
        linarith
      have h6 := Real.sq_sqrt (le_min (firstEigenvalue_nonneg (vol k N))
        (sq_nonneg (2 * Real.pi / L)))
      rw [h5] at h6
      exact min_eq_right_iff.1 h6.symm
    · intro h
      rw [min_eq_right h, Real.sqrt_sq (by positivity)]
      field_simp
  refine ⟨h1 t, ?_, ?_⟩
  · rw [h1, hV]
    exact key
  · rw [h2, hV, ← mul_assoc, mul_comm Real.pi 2]
    exact key

end product
