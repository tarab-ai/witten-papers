/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Hodge.DeRhamHodge
import Geomlib.Manifold.Star.Laplacian

/-!
# The star operator on coclosed forms with compact support

Let `O` be an oriented open subset of a Riemannian manifold `M` of dimension `d`. The star operator
exchanges closed and coclosed forms: a form `φ` in `L²` with compact support in `O` is coclosed if
and only if `*φ` is closed, and it is `δψ` for a form `ψ` with compact support in `O` if and only if
`*φ` is `dv` for such a form `v`. So the coclosed forms modulo the coexact ones, which appear in the
duality theorem of `Geomlib.Hodge.Duality`, are the cohomology with compact supports in the
complementary degree. The metric need only be continuous, and the orientation is given on `O` only.

* `LpForm.mem_graph_codiff_iff_formStar`: `δφ = ζ` if and only if `d(*φ) = ± *ζ`.
* `LpForm.mem_compactCoclosed_iff_formStar`: `φ` is coclosed if and only if `*φ` is closed, in all
  degrees.
* `LpForm.mem_compactCoexact_iff_formStar`: `φ` is coexact if and only if `*φ` is exact.
* `LpForm.hodgeStar_mem_compactCoclosed_iff`: the same for the operator `*` on `L²`, if `M` is
  oriented.
* `LpForm.hodgeStar_mem_harmonic_iff_of_hasSmallCutoffs`: on an oriented manifold with small
  cut-offs, for example on a complete one, `*` maps harmonic forms to harmonic forms.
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
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {k l n : ℕ} {O : Set M}
  {o : ∀ x : M, Orientation ℝ (TangentSpace I x) (Fin (finrank ℝ E))}
  {𝕜 : Type*} [RCLike 𝕜] [InnerProductSpace 𝕜 F] [IsScalarTower ℝ 𝕜 F]

/-! ### The star operator on forms with compact support -/

section star

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [SecondCountableTopology M] [T2Space M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)] in
/-- The inverse of the star operator is `(-1)^(k l) *`. -/
theorem neg_one_pow_smul_formStar_formStar (h : l + k = finrank ℝ E) (h' : k + l = finrank ℝ E)
    (φ : ∀ x : M, TangentSpace I x [⋀^Fin k]→L[ℝ] F) (x : M) :
    (-1 : ℝ) ^ (k * l) • formStar o h' (formStar o h φ) x = φ x := by
  rw [formStar_formStar h h', smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul]

variable [CompleteSpace F]

namespace LpForm

omit [CompleteSpace F] in
/-- The star of a form in `L²` with compact support in `O` is in `L²`. The orientation is given on
`O` only. -/
theorem memLpForm_formStar (ho : IsOrientationOn I o O) (h : l + k = finrank ℝ E)
    {φ : LpForm I F k 2 (riemannianVolume I M)}
    (hφ : φ ∈ compactlySupportedIn I F k 2 (riemannianVolume I M) O 𝕜) :
    MemLpForm I (formStar o h φ) 2 (riemannianVolume I M) := by
  obtain ⟨K, hK, hKO, h0⟩ := hφ
  exact ((φ.memLpForm.locMemLpFormOn O).formStar ho h).memLpForm hK hKO
    ((mem_supportedIn_iff.1 h0).mono fun x hx hxK => (formStar_eq_zero_iff h x).2 (hx hxK))

/-- `δφ = ζ` if and only if `d(*φ) = (-1)^(n + 1) *ζ`, for forms in `L²` with compact support in the
oriented set `O`. -/
theorem mem_graph_codiff_iff_formStar (ho : IsOrientationOn I o O)
    (hd : k + (n + 1) = finrank ℝ E) (hd' : k + 1 + n = finrank ℝ E)
    {φ : LpForm I F (n + 1) 2 (riemannianVolume I M)} {ζ : LpForm I F n 2 (riemannianVolume I M)}
    (hφ : φ ∈ compactlySupportedIn I F (n + 1) 2 (riemannianVolume I M) O 𝕜)
    (hζ : ζ ∈ compactlySupportedIn I F n 2 (riemannianVolume I M) O 𝕜) :
    (φ, ζ) ∈ (codiff I F n (riemannianVolume I M) univ 𝕜).graph ↔
      MHasWeakExtDeriv I O (formStar o hd φ)
        fun x => (-1 : ℝ) ^ (n + 1) • formStar o hd' ζ x := by
  have hμ := isLocallyHaarOn_riemannianVolume (I := I) (M := M)
  obtain ⟨K, hK, hKO, h0⟩ := hφ
  obtain ⟨K', hK', hKO', h0'⟩ := hζ
  rw [mem_graph_codiff_iff_of_isCompact hμ hK (subset_univ K) h0, ← mhasWeakCodiff_iff ho
    (((φ.memLpForm.locMemLpFormOn univ).mono_exponent hμ (by simp)).mono (subset_univ O))
    (((ζ.memLpForm.locMemLpFormOn univ).mono_exponent hμ (by simp)).mono (subset_univ O)) hd]
  refine ⟨fun h => h.mono ho.isOpen (subset_univ O), fun h => h.of_isCompact hμ (hK.union hK')
    (union_subset hKO hKO') ?_ ?_⟩
  · exact (mem_supportedIn_iff.1 h0).mono fun x hx hx' => hx fun h1 => hx' (.inl h1)
  · exact (mem_supportedIn_iff.1 h0').mono fun x hx hx' => hx fun h1 => hx' (.inr h1)

/-- **`φ` is coclosed with compact support in `O` if and only if `*φ` is closed with compact support
in `O`**, in all degrees. -/
theorem mem_compactCoclosed_iff_formStar (ho : IsOrientationOn I o O) :
    ∀ {n : ℕ} (hd : k + n = finrank ℝ E) {φ : LpForm I F n 2 (riemannianVolume I M)},
      φ ∈ compactCoclosed I F (riemannianVolume I M) O 𝕜 n ↔
        φ ∈ compactlySupportedIn I F n 2 (riemannianVolume I M) O 𝕜 ∧
          MHasWeakExtDeriv I O (formStar o hd φ) fun _ => 0
  | 0, hd, φ => by
    rw [compactCoclosed_zero]
    refine ⟨fun h => ⟨h, ?_⟩, And.left⟩
    exact .of_finrank_le (locMemLpFormOn_restrict_iff.2
      ((φ.memLpForm.locMemLpFormOn O).formStar ho hd)) one_le_two
        (isLocallyHaarOn_riemannianVolume.restrict ho.isOpen (subset_univ O)) (by omega)
  | n + 1, hd, φ => by
    rw [mem_compactCoclosed_succ_iff]
    refine and_congr_right fun h => ?_
    rw [mem_graph_codiff_iff_formStar ho hd (by omega) h (Submodule.zero_mem _)]
    have h1 : ∀ᵐ x ∂(riemannianVolume I M).restrict O, x ∈ O → (-1 : ℝ) ^ (n + 1) •
        formStar o (by omega) (0 : LpForm I F n 2 (riemannianVolume I M)) x =
          (0 : TangentSpace I x [⋀^Fin (k + 1)]→L[ℝ] F) :=
      ae_restrict_of_ae ((coeFn_zero (I := I) (F := F) (n := n) (p := 2)
        (μ := riemannianVolume I M)).mono fun x hx _ => by
          rw [(formStar_eq_zero_iff _ x).2 hx, smul_zero])
    have hμ := (isLocallyHaarOn_riemannianVolume (I := I) (M := M)).restrict ho.isOpen
      (subset_univ O)
    exact ⟨fun h2 => h2.congr_ae hμ subset_rfl (Eventually.of_forall fun _ _ => rfl) h1,
      fun h2 => h2.congr_ae hμ subset_rfl (Eventually.of_forall fun _ _ => rfl)
        (h1.mono fun x hx hxO => (hx hxO).symm)⟩

/-- **`φ = δψ` with `ψ` of compact support in `O` if and only if `*φ = dv` with `v` of compact
support in `O`.** -/
theorem mem_compactCoexact_iff_formStar (ho : IsOrientationOn I o O)
    (hd : k + 1 + n = finrank ℝ E) {φ : LpForm I F n 2 (riemannianVolume I M)} :
    φ ∈ compactCoexact I F n (riemannianVolume I M) O 𝕜 ↔
      φ ∈ compactlySupportedIn I F n 2 (riemannianVolume I M) O 𝕜 ∧
        ∃ v : ∀ x : M, TangentSpace I x [⋀^Fin k]→L[ℝ] F,
          MHasWeakExtDeriv I O v (formStar o hd φ) ∧
          LocMemLpFormOn I v 2 (riemannianVolume I M) O ∧ ∃ K, IsCompact K ∧ K ⊆ O ∧
            ∀ᵐ x ∂riemannianVolume I M, x ∉ K → v x = 0 := by
  have hμ := isLocallyHaarOn_riemannianVolume (I := I) (M := M)
  have hd' : k + (n + 1) = finrank ℝ E := by omega
  have hs : (-1 : ℝ) ^ (n + 1) * (-1 : ℝ) ^ (n + 1) = 1 := by rw [← mul_pow]; simp
  constructor
  · intro h
    have h0 := (compactCoexact_le hμ n h : φ ∈ _)
    have h1 := compactCoclosed_le n h0
    obtain ⟨ψ, h2, h3⟩ := h
    refine ⟨h1, fun x => (-1 : ℝ) ^ (n + 1) • formStar o hd' ψ x, ?_, ?_, ?_⟩
    · refine (((mem_graph_codiff_iff_formStar ho hd' hd h2 h1).1 h3).const_smul
        ((-1 : ℝ) ^ (n + 1))).congr (fun _ _ => rfl) fun x _ => ?_
      rw [smul_smul, hs, one_smul]
    · exact ((ψ.memLpForm.locMemLpFormOn O).formStar ho hd').const_smul _
    · obtain ⟨K, hK, hKO, h4⟩ := h2
      exact ⟨K, hK, hKO, (mem_supportedIn_iff.1 h4).mono fun x hx hxK => by
        dsimp only
        rw [(formStar_eq_zero_iff hd' x).2 (hx hxK), smul_zero]⟩
  · rintro ⟨h1, v, h2, h3, K, hK, hKO, h4⟩
    have hd'' : n + 1 + k = finrank ℝ E := by omega
    have h5 : MemLpForm I (fun x => (-1 : ℝ) ^ (n + 1) • (-1 : ℝ) ^ (k * (n + 1)) •
        formStar o hd'' v x) 2 (riemannianVolume I M) :=
      (((h3.formStar ho hd'').const_smul _).const_smul _).memLpForm hK hKO (h4.mono fun x hx hxK =>
        by rw [(formStar_eq_zero_iff hd'' x).2 (hx hxK), smul_zero, smul_zero])
    have h6 : h5.toLp ∈ compactlySupportedIn I F (n + 1) 2 (riemannianVolume I M) O 𝕜 :=
      ⟨K, hK, hKO, (toLp_mem_supportedIn_iff h5).2 (h4.mono fun x hx hxK => by
        rw [(formStar_eq_zero_iff hd'' x).2 (hx hxK), smul_zero, smul_zero])⟩
    refine ⟨h5.toLp, h6, (mem_graph_codiff_iff_formStar ho hd' hd h6 h1).2 ?_⟩
    refine ((h2.const_smul ((-1 : ℝ) ^ (n + 1))).congr_ae (hμ.restrict ho.isOpen (subset_univ O))
      subset_rfl ?_ (Eventually.of_forall fun _ _ => rfl))
    refine ae_restrict_of_ae ((coeFn_toLp h5).mono fun x hx _ => ?_)
    rw [formStar, hx]
    refine Eq.trans ?_ (hodgeStar_smul _ _ _ _).symm
    refine congrArg _ (Eq.trans ?_ (hodgeStar_smul _ _ _ _).symm)
    exact (neg_one_pow_smul_formStar_formStar hd'' hd' v x).symm

omit [T2Space M] in
/-- In the highest degree only zero is coexact, as in degree `0` for the exterior derivative. -/
theorem mem_compactCoexact_iff_eq_zero (hn : finrank ℝ E ≤ n)
    {φ : LpForm I F n 2 (riemannianVolume I M)} :
    φ ∈ compactCoexact I F n (riemannianVolume I M) O 𝕜 ↔ φ = 0 := by
  refine ⟨fun ⟨ψ, _, h⟩ => ?_, fun h => h ▸ Submodule.zero_mem _⟩
  exact LinearPMap.graph_fst_eq_zero_snd _ h (eq_zero_of_finrank_lt (Nat.lt_succ_of_le hn) ψ)

omit [CompleteSpace F] [T2Space M] in
/-- The star operator does not change the support. -/
theorem hodgeStar_mem_compactlySupportedIn_iff (ho : IsOrientationOn I o univ)
    (h : k + l = finrank ℝ E) {z : LpForm I F l 2 (riemannianVolume I M)} :
    hodgeStar 𝕜 ho (by simp) h z ∈ compactlySupportedIn I F k 2 (riemannianVolume I M) O 𝕜 ↔
      z ∈ compactlySupportedIn I F l 2 (riemannianVolume I M) O 𝕜 := by
  refine exists_congr fun K => and_congr_right fun _ => and_congr_right fun _ => ?_
  rw [mem_supportedIn_iff, mem_supportedIn_iff]
  refine eventually_congr ((coeFn_hodgeStar (𝕜 := 𝕜) ho (by simp) h z).mono fun x hx => ?_)
  rw [hx, formStar_eq_zero_iff]

omit [T2Space M] in
/-- The kernel of the operator `d` on `L²` consists of the weakly closed forms. -/
theorem mem_ker_extDeriv_iff {μ : Measure M} (hμ : IsLocallyHaarOn I univ μ)
    {u : LpForm I F n 2 μ} :
    u ∈ (extDeriv I F n 2 μ univ 𝕜).ker ↔ MHasWeakExtDeriv I univ u fun _ => 0 := by
  rw [LinearPMap.mem_ker_iff_mem_graph, mem_graph_extDeriv_iff hμ]
  have h1 : ∀ᵐ x ∂μ, x ∈ univ → (0 : LpForm I F (n + 1) 2 μ) x = 0 :=
    coeFn_zero.mono fun _ hx _ => hx
  exact ⟨fun h2 => h2.congr_ae hμ subset_rfl (Eventually.of_forall fun _ _ => rfl) h1,
    fun h2 => h2.congr_ae hμ subset_rfl (Eventually.of_forall fun _ _ => rfl)
      (h1.mono fun x hx hxO => (hx hxO).symm)⟩

/-- **`*z` is coclosed with compact support in `O` if and only if `z` is closed with compact support
in `O`.** Here the orientation is given on all of `M`, and `*` is the operator on `L²`. -/
theorem hodgeStar_mem_compactCoclosed_iff (ho : IsOrientationOn I o univ) (hO : IsOpen O)
    (h : k + l = finrank ℝ E) {z : LpForm I F l 2 (riemannianVolume I M)} :
    hodgeStar 𝕜 ho (by simp) h z ∈ compactCoclosed I F (riemannianVolume I M) O 𝕜 k ↔
      z ∈ compactlySupportedIn I F l 2 (riemannianVolume I M) O 𝕜 ∧
        MHasWeakExtDeriv I O z fun _ => 0 := by
  have h' : l + k = finrank ℝ E := (add_comm l k).trans h
  rw [mem_compactCoclosed_iff_formStar (ho.mono (subset_univ O) hO) h',
    hodgeStar_mem_compactlySupportedIn_iff ho h]
  refine and_congr_right fun _ => ?_
  have hμ := (isLocallyHaarOn_riemannianVolume (I := I) (M := M)).restrict hO (subset_univ O)
  have h1 : ∀ᵐ x ∂(riemannianVolume I M).restrict O, x ∈ O →
      formStar o h' (hodgeStar 𝕜 ho (by simp) h z) x = (-1 : ℝ) ^ (l * k) • z x :=
    ae_restrict_of_ae ((coeFn_hodgeStar (𝕜 := 𝕜) ho (by simp) h z).mono fun x hx _ => by
      rw [formStar, hx]
      exact formStar_formStar h h' x)
  constructor
  · intro h2
    refine (h2.const_smul ((-1 : ℝ) ^ (l * k))).congr_ae hμ subset_rfl (h1.mono fun x hx hxO => ?_)
      (Eventually.of_forall fun _ _ => smul_zero _)
    rw [hx hxO, smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul]
  · intro h2
    exact (h2.const_smul ((-1 : ℝ) ^ (l * k))).congr_ae hμ subset_rfl
      (h1.mono fun x hx hxO => (hx hxO).symm) (Eventually.of_forall fun _ _ => smul_zero _)

end LpForm

end star

/-! ### Harmonic forms -/

section harmonic

variable [CompleteSpace F]

/-- **The star operator maps harmonic forms to harmonic forms**, in all degrees, on an oriented
manifold with small cut-offs, for example on a complete or on a compact one. -/
theorem LpForm.hodgeStar_mem_harmonic_iff_of_hasSmallCutoffs (hM : HasSmallCutoffs I M)
    (ho : IsOrientationOn I o univ) (h : l + k = finrank ℝ E)
    {u : LpForm I F k 2 (riemannianVolume I M)} :
    hodgeStar 𝕜 ho (by simp) h u ∈ harmonic I F (riemannianVolume I M) univ 𝕜 l ↔
      u ∈ harmonic I F (riemannianVolume I M) univ 𝕜 k := by
  have hμ := isLocallyHaarOn_riemannianVolume (I := I) (M := M)
  have htop {m : ℕ} (hm : finrank ℝ E ≤ m) (v : LpForm I F m 2 (riemannianVolume I M)) :
      v ∈ (extDeriv I F m 2 (riemannianVolume I M) univ 𝕜).ker :=
    (ker_extDeriv_eq_top_of_finrank_le hμ hm).ge Submodule.mem_top
  match k, l with
  | 0, 0 => exact iff_of_true (htop (by omega) _) (htop (by omega) _)
  | 0, l + 1 =>
    rw [harmonic_succ, harmonic_zero, Submodule.mem_inf, and_iff_right (htop (by omega) _)]
    exact hodgeStar_mem_ker_codiff_iff_of_hasSmallCutoffs hM ho h
  | k + 1, 0 =>
    rw [harmonic_succ, harmonic_zero, Submodule.mem_inf, and_iff_right (htop (by omega) _)]
    exact hodgeStar_mem_ker_extDeriv_iff_of_hasSmallCutoffs hM ho h
  | k + 1, l + 1 =>
    rw [harmonic_succ, harmonic_succ, Submodule.mem_inf, Submodule.mem_inf, and_comm]
    exact and_congr (hodgeStar_mem_ker_codiff_iff_of_hasSmallCutoffs hM ho h)
      (hodgeStar_mem_ker_extDeriv_iff_of_hasSmallCutoffs hM ho h)

end harmonic
