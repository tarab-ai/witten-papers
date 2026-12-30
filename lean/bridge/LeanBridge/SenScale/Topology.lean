/-
Context (true and complete): pure mathematics (de Rham cohomology and L² forms on Riemannian
manifolds, in Lean 4). Nothing here concerns cryptography or security.

Claim 1.6, part 5: the topology in the proof of Theorem 5.2 (a) of the paper on Sen's conjecture.
The exact sequence (e:les) is not stated as a sequence. The steps which the paper takes from it are
the following theorems, for closed equivariant forms with coefficients in `L²_loc`.

* `exists_compact_primitive`, `ex_of_eqInf`: `H_c^q = 0` if `H^{d-q} = 0` (duality).
* `exists_global`: a closed form near infinity is near infinity equal to a closed form on `M`, if
  `H_c^{n+1} = 0`.
* `Gl.exists_eqInf_zero`: a closed form that is exact near infinity is cohomologous to a closed form
  with compact support.
* `finrank_eqPart_eq_one` and the theorems next to it: the dimension of the equivariant
  part of the cohomology, by forms in `L²_loc`.
-/
import LeanBridge.SenScale.Infinity
import LeanBridge.SenSetting
import Geomlib.Hodge.PoincareDuality

open Set Filter MeasureTheory Module Bundle
open scoped Manifold Topology ENNReal NNReal

local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace LeanBridge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [MeasurableSpace M] [BorelSpace M]
  [IsManifold I ∞ M] [BoundarylessManifold I M] [SecondCountableTopology M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)] {q n : ℕ}

namespace Sen5

variable {Γ : Type*} [Group Γ] [MulAction Γ M] {τ : Γ →* (ℂ →L[ℂ] ℂ)}

/-! ### Closed forms on `M`, exact forms, and equality near infinity -/

variable (I) in
/-- `θ` is a closed equivariant form on `M` with coefficients in `L²_loc`. -/
def Gl (τ : Γ →* (ℂ →L[ℂ] ℂ)) (θ : Form I M ℂ q) : Prop :=
  IsEquivariantFormOn I τ θ univ ∧ LocMemLpFormOn I θ 2 (riemannianVolume I M) univ ∧
    MHasWeakExtDeriv I univ θ (0 : Form I M ℂ (q + 1))

/-- `θ` is exact on `M`, with a primitive in `L²_loc`; in degree 0 it is zero almost everywhere. -/
def Ex (θ : Form I M ℂ q) : Prop :=
  θ ∈ LpForm.locExact I ℂ (riemannianVolume I M) ℂ (isOpen_univ (X := M)) q

/-- Two forms are equal (almost everywhere) near infinity, that is outside a compact set. -/
def EqInf (θ θ' : Form I M ℂ q) : Prop :=
  ∃ S : Set M, IsCompact S ∧ ∀ᵐ x ∂riemannianVolume I M, x ∉ S → θ x = θ' x

variable {θ θ' θ'' : Form I M ℂ q}

theorem EqInf.refl (θ : Form I M ℂ q) : EqInf θ θ :=
  ⟨∅, isCompact_empty, Eventually.of_forall fun _ _ => rfl⟩

theorem EqInf.symm (h : EqInf θ θ') : EqInf θ' θ :=
  let ⟨S, h1, h2⟩ := h
  ⟨S, h1, h2.mono fun _ hx hxS => (hx hxS).symm⟩

theorem EqInf.trans (h : EqInf θ θ') (h' : EqInf θ' θ'') : EqInf θ θ'' := by
  obtain ⟨S, h1, h2⟩ := h
  obtain ⟨S', h1', h2'⟩ := h'
  refine ⟨S ∪ S', h1.union h1', ?_⟩
  filter_upwards [h2, h2'] with x a1 a2 hx
  exact (a1 fun h => hx (.inl h)).trans (a2 fun h => hx (.inr h))

theorem EqInf.sub {η η' : Form I M ℂ q} (h : EqInf θ θ') (h' : EqInf η η') :
    EqInf (θ - η) (θ' - η') := by
  obtain ⟨S, h1, h2⟩ := h
  obtain ⟨S', h1', h2'⟩ := h'
  refine ⟨S ∪ S', h1.union h1', ?_⟩
  filter_upwards [h2, h2'] with x a1 a2 hx
  rw [Pi.sub_apply, Pi.sub_apply, a1 fun h => hx (.inl h), a2 fun h => hx (.inr h)]

theorem EqInf.smul (c : ℂ) (h : EqInf θ θ') : EqInf (c • θ) (c • θ') :=
  let ⟨S, h1, h2⟩ := h
  ⟨S, h1, h2.mono fun _ hx hxS => congrArg (c • ·) (hx hxS)⟩

theorem Gl.mem_locClosed (h : Gl I τ θ) :
    θ ∈ LpForm.locClosed I ℂ q (riemannianVolume I M) ℂ (isOpen_univ (X := M)) := h.2

theorem Gl.sub (h : Gl I τ θ) (h' : Gl I τ θ') : Gl I τ (θ - θ') :=
  ⟨fun γ x hx => by
    rw [← twistedPullbackₗ_apply, map_sub, Pi.sub_apply, Pi.sub_apply, twistedPullbackₗ_apply,
      twistedPullbackₗ_apply, h.1 γ x hx, h'.1 γ x hx],
    h.2.1.sub h'.2.1, (h.2.2.sub h'.2.2).congr (fun _ _ => rfl) fun _ _ => sub_zero _⟩

theorem Gl.smul (c : ℂ) (h : Gl I τ θ) : Gl I τ (c • θ) :=
  ⟨fun γ x hx => by rw [twistedPullback_smul, Pi.smul_apply, Pi.smul_apply, h.1 γ x hx],
    h.2.1.const_smul c, (h.2.2.const_smul c).congr (fun _ _ => rfl) fun _ _ => smul_zero _⟩

protected theorem Gl.zero : Gl I τ (0 : Form I M ℂ q) :=
  ⟨fun γ x _ => congrFun (map_zero (twistedPullbackₗ I q τ γ)) x, .zero, .zero isOpen_univ⟩

/-- On an open set that is contained in a compact set a closed form on `M` is in `L²`. -/
theorem Gl.cl (h : Gl I τ θ) {U S : Set M} (hU : IsOpen U) (hS : IsCompact S) (hUS : U ⊆ S) :
    Cl I τ U θ :=
  ⟨h.1.mono (subset_univ U), (h.2.1 S (subset_univ S) hS).mono_measure
    (Measure.restrict_mono hUS le_rfl), h.2.2.mono (subset_univ U) hU⟩

section mean

variable [ContMDiffConstSMul I ∞ Γ M] [Fintype Γ]

/-- The mean of a closed form. -/
theorem gl_equivariantMean (h1 : LocMemLpFormOn I θ 2 (riemannianVolume I M) univ)
    (h2 : MHasWeakExtDeriv I univ θ (0 : Form I M ℂ (q + 1))) :
    Gl I τ (equivariantMean I τ θ) :=
  ⟨isEquivariantFormOn_equivariantMean τ θ univ,
    h1.equivariantMean (isLocallyHaarOn_riemannianVolume (I := I) (M := M)) subset_rfl isOpen_univ
      (fun _ => mapsTo_univ _ _) one_le_two,
    (h2.equivariantMean (τ := τ) fun _ => mapsTo_univ _ _).congr (fun _ _ => rfl) fun x _ =>
      congrFun ((equivariantMeanₗ_apply (I := I) (τ := τ)).symm.trans
        (map_zero (equivariantMeanₗ I (q + 1) τ))) x⟩

variable (hΓ : IsIsometricAction I (riemannianVolume I M) τ)

include hΓ in
theorem Ex.equivariantMean (h : Ex θ) : Ex (equivariantMean I τ θ) :=
  equivariantMean_mem fun _ => hΓ.twistedPullback_mem_locExact
    (isLocallyHaarOn_riemannianVolume (I := I) (M := M)) subset_rfl isOpen_univ
      (mapsTo_univ _ _) h

include hΓ in
/-- The mean of a form `θ`, near infinity equal to a form `w` which is equivariant there. -/
theorem EqInf.equivariantMean {w : Form I M ℂ q} (h : EqInf θ w)
    (hw : ∃ S : Set M, IsCompact S ∧ ∀ x ∉ S, ∀ γ, twistedPullback I τ γ w x = w x) :
    EqInf (equivariantMean I τ θ) w := by
  have := continuousConstSMul I Γ M
  obtain ⟨S, h1, h2⟩ := h
  obtain ⟨S', h1', h2'⟩ := hw
  refine ⟨S' ∪ ⋃ γ : Γ, (fun x : M => γ⁻¹ • x) '' S, h1'.union (isCompact_iUnion fun γ =>
    h1.image (continuous_const_smul _)), ?_⟩
  filter_upwards [ae_all_iff.2 fun γ : Γ =>
    (hΓ.measurePreserving γ).quasiMeasurePreserving.ae h2] with x hx hxS
  have h3 (γ : Γ) : θ (γ • x) = w (γ • x) := hx γ fun h => hxS (.inr (mem_iUnion.2 ⟨γ, _, h, by
    beta_reduce
    rw [inv_smul_smul]⟩))
  exact (equivariantMean_congr h3).trans (equivariantMean_eq (h2' x fun h => hxS (.inl h)))

end mean

/-! ### Duality: the cohomology with compact supports -/

section compact

variable {o : ∀ x : M, Orientation ℝ (TangentSpace I x) (Fin (finrank ℝ E))}
  (ho : IsOrientationOn I o univ)

include ho in
/-- The star of a closed form with compact support is coexact, if `H^j = 0`, `j` the
complementary degree. -/
theorem exists_star_mem_compactCoexact {j : ℕ} (hj : j + q = finrank ℝ E)
    [Subsingleton (DeRhamCohomology I M ℂ j ℂ)]
    (h1 : LocMemLpFormOn I θ 2 (riemannianVolume I M) univ)
    (h2 : MHasWeakExtDeriv I univ θ (0 : Form I M ℂ (q + 1))) (h0 : EqInf θ 0) :
    ∃ φ ∈ LpForm.compactCoexact I ℂ j (riemannianVolume I M) (univ : Set M) ℂ,
      ∀ (hd : q + j = finrank ℝ E), ∀ᵐ x ∂riemannianVolume I M,
        formStar o hd φ x = (-1 : ℝ) ^ (q * j) • θ x := by
  have hμ := isLocallyHaarOn_riemannianVolume (I := I) (M := M)
  obtain ⟨S, hS, h0⟩ := h0
  have h3 : MemLpForm I (formStar o hj θ) 2 (riemannianVolume I M) :=
    (h1.formStar ho hj).memLpForm hS (subset_univ S) (h0.mono fun x hx hxS =>
      (formStar_eq_zero_iff hj x).2 (hx hxS))
  have h4 (hd : q + j = finrank ℝ E) : ∀ᵐ x ∂riemannianVolume I M,
      formStar o hd h3.toLp x = (-1 : ℝ) ^ (q * j) • θ x := (LpForm.coeFn_toLp h3).mono
    fun x hx => by
      rw [formStar, hx]
      exact formStar_formStar hj hd x
  have h5 : h3.toLp ∈ LpForm.compactCoclosed I ℂ (riemannianVolume I M) (univ : Set M) ℂ j := by
    have hd : q + j = finrank ℝ E := (add_comm q j).trans hj
    refine (LpForm.mem_compactCoclosed_iff_formStar ho hd).2 ⟨⟨S, hS, subset_univ S,
      (LpForm.coeFn_toLp h3).mp (h0.mono fun x hx h hxS => h.trans
        ((formStar_eq_zero_iff hj x).2 (hx hxS)))⟩, ?_⟩
    exact (h2.const_smul ((-1 : ℝ) ^ (q * j))).congr_ae hμ subset_rfl
      ((h4 hd).mono fun x hx _ => hx.symm) (Eventually.of_forall fun x _ => smul_zero _)
  refine ⟨h3.toLp, (LpForm.mem_compactCoexact_iff_forall_closed hμ isOpen_univ h5).2
    fun u hu hu' => ?_, h4⟩
  -- every closed form of degree `j` is exact
  obtain ⟨s, hs, h6⟩ := LpForm.exists_mem_closedForms_sub (𝕜 := ℂ) (hO := isOpen_univ) hμ
    subset_rfl ⟨hu, hu'⟩
  have h7 := (mem_locExact_iff_mem_exactForms hμ subset_rfl isOpen_univ hs).2
    (DeRhamCohomologyOn.mk_eq_zero_iff.1 (Subsingleton.elim
      (DeRhamCohomologyOn.mk ⟨s, hs⟩ : DeRhamCohomology I M ℂ j ℂ) 0))
  have h8 := Submodule.sub_mem _ h7 h6
  rw [sub_sub_cancel] at h8
  exact (LpForm.mem_locExact_iff hμ isOpen_univ hu).1 h8 _ h5

include ho in
/-- **`H_c^{n+1} = 0` if `H^j = 0`**, `j + (n + 1) = dim M`. -/
theorem exists_compact_primitive {j : ℕ} (hj : j + (n + 1) = finrank ℝ E)
    [Subsingleton (DeRhamCohomology I M ℂ j ℂ)] {θ : Form I M ℂ (n + 1)}
    (h1 : LocMemLpFormOn I θ 2 (riemannianVolume I M) univ)
    (h2 : MHasWeakExtDeriv I univ θ (0 : Form I M ℂ (n + 2))) (h0 : EqInf θ 0) :
    ∃ v : Form I M ℂ n, MHasWeakExtDeriv I univ v θ ∧
      LocMemLpFormOn I v 2 (riemannianVolume I M) univ ∧ EqInf v 0 := by
  have hd : n + 1 + j = finrank ℝ E := (add_comm _ j).trans hj
  obtain ⟨φ, h3, h4⟩ := exists_star_mem_compactCoexact ho hj h1 h2 h0
  obtain ⟨-, v, h5, h6, S, hS, -, h7⟩ := (LpForm.mem_compactCoexact_iff_formStar ho hd).1 h3
  refine ⟨(-1 : ℝ) ^ ((n + 1) * j) • v, (h5.const_smul ((-1 : ℝ) ^ ((n + 1) * j))).congr_ae
    (isLocallyHaarOn_riemannianVolume (I := I) (M := M)) subset_rfl
      (Eventually.of_forall fun _ _ => rfl) ((h4 hd).mono fun x hx _ => ?_), h6.const_smul _,
        S, hS, h7.mono fun x hx hxS => ?_⟩
  · rw [hx, smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul]
  · rw [Pi.smul_apply, hx hxS, smul_zero, Pi.zero_apply]

include ho in
/-- **`H_c^q = 0` if `H^j = 0`**, `j + q = dim M`: a closed form with compact support is exact. -/
theorem ex_of_eqInf {j : ℕ} (hj : j + q = finrank ℝ E)
    [Subsingleton (DeRhamCohomology I M ℂ j ℂ)] {θ : Form I M ℂ q}
    (h1 : LocMemLpFormOn I θ 2 (riemannianVolume I M) univ)
    (h2 : MHasWeakExtDeriv I univ θ (0 : Form I M ℂ (q + 1))) (h0 : EqInf θ 0) : Ex θ := by
  cases q with
  | zero =>
    obtain ⟨φ, h3, h4⟩ := exists_star_mem_compactCoexact ho hj h1 h2 h0
    rw [LpForm.mem_compactCoexact_iff_eq_zero (by omega)] at h3
    refine LpForm.mem_locExact_zero_iff.2 ?_
    filter_upwards [h4 (by omega), LpForm.coeFn_zero (I := I) (F := ℂ) (n := j) (p := 2)
      (μ := riemannianVolume I M)] with x a1 a2 _
    have : Fact (finrank ℝ (TangentSpace I x) = finrank ℝ E) := ⟨rfl⟩
    rw [formStar, h3, a2, hodgeStar_zero, zero_mul, pow_zero, one_smul] at a1
    exact a1.symm
  | succ n =>
    obtain ⟨v, h3, h4, -⟩ := exists_compact_primitive ho hj h1 h2 h0
    exact ⟨h1, v, h4, h3⟩

/-! ### Closed forms near infinity -/

section near

variable {r : M → ℝ} {Cr : ℝ} (hCr : 0 ≤ Cr) (hr : ∀ x y, |r x - r y| ≤ Cr * (1 + dist x y))
  (hrc : ∀ R, ∃ S, IsCompact S ∧ {x | r x < R} ⊆ S)

include hCr hr hrc in
/-- A closed form on all the annuli `{u < r < v}`, `u ≥ R`, is a closed form outside a compact
set. -/
theorem exists_mem_locClosed_sdiff {R : ℝ} {w : Form I M ℂ q}
    (hw : ∀ u v, R ≤ u → Cl I τ (Ann r u v) w) :
    ∃ (S : Set M) (hS : IsCompact S), {x | r x < R} ⊆ S ∧
      w ∈ LpForm.locClosed I ℂ q (riemannianVolume I M) ℂ (isOpen_univ.sdiff hS.isClosed) ∧
        ∀ x ∉ S, ∀ γ, twistedPullback I τ γ w x = w x := by
  have := Manifold.locallyCompact_of_finiteDimensional (M := M) I
  obtain ⟨S, hS, hSr⟩ := hrc (R + 4 * Cr + 1)
  have h1 (x : M) (hx : x ∉ S) : x ∈ Ann r R (r x + 4 * Cr + 1) := by
    have h2 : R + 4 * Cr + 1 ≤ r x := not_lt.1 fun h => hx (hSr h)
    exact mem_Ann_of_near hCr hr (by linarith) (by linarith)
  refine ⟨S, hS, fun x hx => hSr (by
    have : r x < R := hx
    exact show r x < R + 4 * Cr + 1 by linarith), ⟨?_, ?_⟩, fun x hx γ =>
      (hw _ _ le_rfl).1 γ x (h1 x hx)⟩
  · refine .of_locally (fun x hx => ?_) (isOpen_univ.sdiff hS.isClosed)
    exact ⟨_, (isOpen_Ann r _ _).mem_nhds (h1 x hx.2),
      (hw _ _ le_rfl).locMem.mono inter_subset_left⟩
  · exact .of_locally (isOpen_univ.sdiff hS.isClosed) fun x hx =>
      ⟨_, h1 x hx.2, (hw _ _ le_rfl).2.2⟩

include ho hCr hr hrc in
/-- **Extension of closed forms from infinity**: if `H_c^{n+1} = 0`, then a closed form near
infinity is equal, near infinity, to a closed form on `M`. -/
theorem exists_global [ContMDiffConstSMul I ∞ Γ M] [Finite Γ]
    (hΓ : IsIsometricAction I (riemannianVolume I M) τ) {j : ℕ} (hj : j + (n + 1) = finrank ℝ E)
    [Subsingleton (DeRhamCohomology I M ℂ j ℂ)] {R : ℝ} {w : Form I M ℂ n}
    (hw : ∀ u v, R ≤ u → Cl I τ (Ann r u v) w) : ∃ K : Form I M ℂ n, Gl I τ K ∧ EqInf K w := by
  have := Fintype.ofFinite Γ
  obtain ⟨S, hS, -, h1, h2⟩ := exists_mem_locClosed_sdiff hCr hr hrc hw
  obtain ⟨v, u, h3, h4, h5, ⟨S', hS', -, h6⟩, -⟩ := LpForm.exists_extension_compact_primitive_iff
    (isLocallyHaarOn_riemannianVolume (I := I) (M := M)) subset_rfl isOpen_univ hS
      (subset_univ S) h1
  obtain ⟨v', h7, h8, h9⟩ := exists_compact_primitive ho hj h5 h3.weak_dd
    ⟨S', hS', Eventually.of_forall fun x hx => (h6 x hx).2⟩
  have h10 : EqInf v w := ⟨S', hS', Eventually.of_forall fun x hx => (h6 x hx).1⟩
  have h11 := h10.sub h9
  rw [sub_zero] at h11
  exact ⟨equivariantMean I τ (v - v'), gl_equivariantMean (h4.sub h8)
    ((h3.sub h7).congr (fun _ _ => rfl) fun _ _ => sub_self _), h11.equivariantMean hΓ ⟨S, hS, h2⟩⟩

end near

/-- **A closed form that is exact near infinity** is cohomologous to a closed form with compact
support. -/
theorem Gl.exists_eqInf_zero [ContMDiffConstSMul I ∞ Γ M] [Finite Γ]
    (hΓ : IsIsometricAction I (riemannianVolume I M) τ) (hθ : Gl I τ θ) {S : Set M}
    (hS : IsCompact S) (h : θ ∈ LpForm.locExact I ℂ (riemannianVolume I M) ℂ
      (isOpen_univ.sdiff hS.isClosed) q) :
    ∃ K : Form I M ℂ q, Gl I τ K ∧ EqInf K 0 ∧ Ex (θ - K) := by
  have := Fintype.ofFinite Γ
  obtain ⟨K, h1, ⟨S', h2, -, h3⟩, h4⟩ := (LpForm.exists_mem_locExact_sdiff_iff
    (isLocallyHaarOn_riemannianVolume (I := I) (M := M)) subset_rfl hθ.mem_locClosed).1
      ⟨S, hS, subset_univ S, h⟩
  have h5 : EqInf K 0 := ⟨S', h2, h3.mono fun x hx hxS => hx ⟨mem_univ x, hxS⟩⟩
  refine ⟨equivariantMean I τ K, gl_equivariantMean h1.1 h1.2, h5.equivariantMean hΓ
    ⟨∅, isCompact_empty, fun x _ γ => congrFun (map_zero (twistedPullbackₗ I q τ γ)) x⟩, ?_⟩
  have h6 := Ex.equivariantMean hΓ (θ := θ - K) h4
  rwa [← equivariantMeanₗ_apply, map_sub, equivariantMeanₗ_apply, equivariantMeanₗ_apply,
    show equivariantMean I τ θ = θ from funext fun x => equivariantMean_eq fun γ =>
      hθ.1 γ x (mem_univ x)] at h6

include ho in
/-- **`H^q → H^q_∞` is injective if `H_c^q = 0`**: a closed form that is exact near infinity is
exact. -/
theorem Gl.ex_of_mem_locExact_sdiff {j : ℕ} (hj : j + q = finrank ℝ E)
    [Subsingleton (DeRhamCohomology I M ℂ j ℂ)] (hθ : Gl I τ θ) {S : Set M}
    (hS : IsCompact S) (h : θ ∈ LpForm.locExact I ℂ (riemannianVolume I M) ℂ
      (isOpen_univ.sdiff hS.isClosed) q) : Ex θ := by
  obtain ⟨K, h1, ⟨S', h2, -, h3⟩, h4⟩ := (LpForm.exists_mem_locExact_sdiff_iff
    (isLocallyHaarOn_riemannianVolume (I := I) (M := M)) subset_rfl hθ.mem_locClosed).1
      ⟨S, hS, subset_univ S, h⟩
  have h5 := Submodule.add_mem _ h4 (ex_of_eqInf ho hj h1.1 h1.2
    ⟨S', h2, h3.mono fun x hx hxS => hx ⟨mem_univ x, hxS⟩⟩)
  rwa [sub_add_cancel] at h5

end compact

/-! ### The dimension of the equivariant part of the cohomology -/

section finrank

variable [ContMDiffConstSMul I ∞ Γ M] [Finite Γ]
  (hΓ : IsIsometricAction I (riemannianVolume I M) τ)

variable (M q τ) in
/-- The equivariant part of the cohomology of `M`; for `ℤ_k` and the character `ζ ↦ ζ^l` this is
`H^q(M)_l`. -/
noncomputable def eqPart : Submodule ℂ (DeRhamCohomology I M ℂ q ℂ) :=
  DeRhamCohomologyOn.equivariantPart I q (isOpen_univ (X := M)) τ fun _ => mapsTo_univ _ _

theorem mk_eq_zero_iff_ex {ω : closedForms I ℂ q ℂ (isOpen_univ (X := M))} :
    (DeRhamCohomologyOn.mk ω : DeRhamCohomology I M ℂ q ℂ) = 0 ↔ Ex (ω.1 : Form I M ℂ q) :=
  DeRhamCohomologyOn.mk_eq_zero_iff.trans (mem_locExact_iff_mem_exactForms
    (isLocallyHaarOn_riemannianVolume (I := I) (M := M)) subset_rfl isOpen_univ ω.2).symm

theorem gl_of_mem_closedForms {ω : closedForms I ℂ q ℂ (isOpen_univ (X := M))}
    (h : IsEquivariantFormOn I τ ω.1 univ) : Gl I τ (ω.1 : Form I M ℂ q) :=
  have h1 := closedForms_le_locClosed (isLocallyHaarOn_riemannianVolume (I := I) (M := M))
    subset_rfl isOpen_univ ω.2
  ⟨h, h1.1, h1.2⟩

include hΓ in
/-- Every closed equivariant form in `L²_loc` is cohomologous to a smooth one. -/
theorem Gl.exists_mem_eqPart (hθ : Gl I τ θ) : ∃ ω : closedForms I ℂ q ℂ (isOpen_univ (X := M)),
    (DeRhamCohomologyOn.mk ω : DeRhamCohomology I M ℂ q ℂ) ∈ eqPart M q τ ∧
      Ex ((ω.1 : Form I M ℂ q) - θ) := by
  have := Fintype.ofFinite Γ
  obtain ⟨s, hs, h1⟩ := LpForm.exists_mem_closedForms_sub (𝕜 := ℂ) (hO := isOpen_univ)
    (isLocallyHaarOn_riemannianVolume (I := I) (M := M)) subset_rfl hθ.mem_locClosed
  refine ⟨⟨equivariantMean I τ s, equivariantMean_mem fun _ =>
    twistedPullback_mem_closedForms (mapsTo_univ _ _) hs⟩,
      DeRhamCohomologyOn.mk_mem_equivariantPart (isEquivariantFormOn_equivariantMean τ s univ), ?_⟩
  have h6 := Ex.equivariantMean hΓ (θ := s - θ) h1
  rwa [← equivariantMeanₗ_apply, map_sub, equivariantMeanₗ_apply, equivariantMeanₗ_apply,
    show equivariantMean I τ θ = θ from funext fun x => equivariantMean_eq fun γ =>
      hθ.1 γ x (mem_univ x)] at h6

theorem exists_gl_of_mem_eqPart {c : DeRhamCohomology I M ℂ q ℂ} (hc : c ∈ eqPart M q τ) :
    ∃ ω : closedForms I ℂ q ℂ (isOpen_univ (X := M)), Gl I τ (ω.1 : Form I M ℂ q) ∧
      DeRhamCohomologyOn.mk ω = c := by
  have := Fintype.ofFinite Γ
  obtain ⟨ω, h1, h2⟩ := DeRhamCohomologyOn.mem_equivariantPart_iff_exists.1 hc
  exact ⟨ω, gl_of_mem_closedForms h1, h2⟩

/-- `H^q(M)_l = 0` if all closed forms are exact. -/
theorem finrank_eqPart_eq_zero (h : ∀ θ : Form I M ℂ q, Gl I τ θ → Ex θ) :
    finrank ℂ (eqPart (I := I) M q τ) = 0 := by
  have h1 : eqPart (I := I) M q τ = ⊥ := (Submodule.eq_bot_iff _).2 fun c hc => by
    obtain ⟨ω, h2, rfl⟩ := exists_gl_of_mem_eqPart hc
    exact mk_eq_zero_iff_ex.2 (h _ h2)
  rw [h1, finrank_bot]

include hΓ in
/-- `H^q(M)_l` has dimension one, if the class of `K` is not zero and generates it. -/
theorem finrank_eqPart_eq_one {K : Form I M ℂ q} (hK : Gl I τ K) (hK' : ¬Ex K)
    (h : ∀ θ : Form I M ℂ q, Gl I τ θ → ∃ c : ℂ, Ex (θ - c • K)) :
    finrank ℂ (eqPart (I := I) M q τ) = 1 := by
  obtain ⟨κ, h1, h2⟩ := hK.exists_mem_eqPart hΓ
  refine finrank_eq_one (⟨_, h1⟩ : eqPart (I := I) M q τ) (fun h3 => hK' ?_) fun ⟨c, hc⟩ => ?_
  · have h4 := Submodule.sub_mem _ (mk_eq_zero_iff_ex.1 (congrArg Subtype.val h3)) h2
    rwa [sub_sub_cancel] at h4
  · obtain ⟨ω, h3, rfl⟩ := exists_gl_of_mem_eqPart hc
    obtain ⟨c, h4⟩ := h _ h3
    refine ⟨c, Subtype.ext (sub_eq_zero.1 ?_)⟩
    change c • DeRhamCohomologyOn.mk κ - DeRhamCohomologyOn.mk ω = 0
    rw [← map_smul, ← map_sub]
    refine mk_eq_zero_iff_ex.2 ?_
    have h5 := Submodule.sub_mem _ (Submodule.smul_mem _ c h2) h4
    have h6 : c • ((κ.1 : Form I M ℂ q) - K) - (ω.1 - c • K) = c • κ.1 - ω.1 := by
      rw [smul_sub]
      abel
    rwa [h6] at h5

variable [FiniteDimensional ℂ (DeRhamCohomology I M ℂ q ℂ)]

include hΓ in
/-- If `H^q(M)_l = 0`, then all closed forms are exact. -/
theorem Gl.ex (h : finrank ℂ (eqPart (I := I) M q τ) = 0) (hθ : Gl I τ θ) : Ex θ := by
  obtain ⟨ω, h1, h2⟩ := hθ.exists_mem_eqPart hΓ
  rw [Submodule.finrank_eq_zero.1 h] at h1
  have h4 := Submodule.sub_mem _ (mk_eq_zero_iff_ex.1 ((Submodule.mem_bot ℂ).1 h1)) h2
  rwa [sub_sub_cancel] at h4

include hΓ in
/-- If `H^q(M)_l` has dimension one and `K` is not exact, then the class of `K` generates it. -/
theorem Gl.exists_ex_sub (h : finrank ℂ (eqPart (I := I) M q τ) = 1) {K : Form I M ℂ q}
    (hK : Gl I τ K) (hK' : ¬Ex K) (hθ : Gl I τ θ) : ∃ c : ℂ, Ex (θ - c • K) := by
  obtain ⟨κ, h1, h2⟩ := hK.exists_mem_eqPart hΓ
  obtain ⟨ω, h3, h4⟩ := hθ.exists_mem_eqPart hΓ
  obtain ⟨c, hc⟩ := exists_smul_eq_of_finrank_eq_one h
    (x := (⟨_, h1⟩ : eqPart (I := I) M q τ)) (fun h5 => hK' (by
      have h6 := Submodule.sub_mem _ (mk_eq_zero_iff_ex.1 (congrArg Subtype.val h5)) h2
      rwa [sub_sub_cancel] at h6)) ⟨_, h3⟩
  have hc' : c • DeRhamCohomologyOn.mk κ = DeRhamCohomologyOn.mk ω := congrArg Subtype.val hc
  refine ⟨c, ?_⟩
  have h5 : Ex ((ω - c • κ : closedForms I ℂ q ℂ (isOpen_univ (X := M))).1 : Form I M ℂ q) :=
    mk_eq_zero_iff_ex.1 (by rw [map_sub, map_smul, hc', sub_self])
  have h6 := Submodule.sub_mem _ h5 (Submodule.sub_mem _ h4 (Submodule.smul_mem _ c h2))
  have h7 : ((ω - c • κ : closedForms I ℂ q ℂ (isOpen_univ (X := M))).1 : Form I M ℂ q) -
      ((ω.1 : Form I M ℂ q) - θ - c • ((κ.1 : Form I M ℂ q) - K)) = θ - c • K := by
    change (ω.1 : Form I M ℂ q) - c • κ.1 - _ = _
    rw [smul_sub]
    abel
  rwa [h7] at h6

/-- If `H^q(M)_l ≠ 0`, then there is a closed form which is not exact. -/
theorem exists_gl_not_ex (h : finrank ℂ (eqPart (I := I) M q τ) ≠ 0) :
    ∃ θ : Form I M ℂ q, Gl I τ θ ∧ ¬Ex θ := by
  obtain ⟨c, hc, h1⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := eqPart (I := I) M q τ)
    fun h2 => h (by rw [h2, finrank_bot])
  obtain ⟨ω, h2, rfl⟩ := exists_gl_of_mem_eqPart hc
  exact ⟨_, h2, fun h3 => h1 (mk_eq_zero_iff_ex.2 h3)⟩

end finrank

end Sen5

end LeanBridge
