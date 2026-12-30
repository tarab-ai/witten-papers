/-
Context (true and complete): pure mathematics (de Rham cohomology and L² forms on Riemannian
manifolds, in Lean 4). Nothing here concerns cryptography or security.

The hypotheses of `theorem_3_3` hold for the Euclidean spaces of dimension `4 N`: `h` is the
identity, `μ_t` the multiplication by `t`, `r` the norm, and the shell `1 ≤ ‖x‖ ≤ 2` is covered by
finitely many balls of radius `1/2`. The sets `O_I` are convex, so (S1) and the four parts of (S2)
can be proved:

* `lerayDegenerates_of_subsingleton`: (S1) for a covering by sets without cohomology in positive
  degrees;
* `SchemeExample.exists_hasPrimitive_smul`: (S2)(b), Poincaré's lemma on `t Ω`, `Ω` convex and
  bounded, with a constant proportional to `t`;
* `SchemeExample.iso_restrict`: (S2)(a);
* `SchemeExample.norm_iso_le`, `SchemeExample.exists_representative`: (S2)(c), with `d_S = 2 N`;
* `SchemeExample.exists_deriv_bound`: (S2)(d);
* `SchemeExample.euclidean`: the conclusion of the theorem, without hypotheses;
* `SchemeExample.point`: for `N = 0` the isomorphism is one of spaces that are not zero.
* `SchemeExample.compact`: compact manifolds, with `B = 0`.
-/
import LeanBridge.Scheme
import Geomlib.Hodge.ConvexFactor
import Geomlib.Hodge.PoincareDualityExamples
import Geomlib.Hodge.CompleteExamples
import Geomlib.Hodge.FiniteType

open Set Filter MeasureTheory Module Bundle TopologicalSpace Metric
open scoped Manifold Topology ENNReal NNReal Pointwise

local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace LeanBridge

open Scheme Collation

/-! ### (S1) for acyclic sets -/

section acyclic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [MeasurableSpace M]
  [BorelSpace M] [IsManifold I ∞ M] [BoundarylessManifold I M] [SecondCountableTopology M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
  {ι : Type*} [Fintype ι] [LinearOrder ι] {𝒩 : LeanCore.Nerve ι}

/-- The cocycle condition in degree 0, at a point of `U j`. -/
theorem sum_eps_smul_eq_zero {U : 𝒩.S → Opens M} (hU : ∀ i j, i ≤ j → U j ≤ U i)
    {x : ∀ i, DeRhamCohomologyOn I ℂ 0 ℂ (U i).isOpen} (hdx : cechD U hU x = 0)
    {ω : ∀ i, closedForms I ℂ 0 ℂ (U i).isOpen} (hω : ∀ i, DeRhamCohomologyOn.mk (ω i) = x i)
    (j : 𝒩.S) {y : M} (hy : y ∈ U j) : ∑ i, LeanCore.eps i.1 j.1 • (ω i).1 y = 0 := by
  classical
  let ev : DeRhamCohomologyOn I ℂ 0 ℂ (U j).isOpen →+ ℂ := AddMonoidHom.mk'
    (fun c => DeRhamCohomologyOn.zeroEquiv I ℂ ℂ (U j).isOpen c ⟨y, hy⟩) fun a b => by
      rw [map_add]; rfl
  have h3 := (map_sum ev _ _).symm.trans (congrArg ev (congrFun hdx j))
  ext v
  rw [sum_apply]
  refine (Finset.sum_congr rfl fun i _ => ?_).trans (h3.trans (map_zero ev))
  rw [map_zsmul]
  by_cases h0 : LeanCore.eps i.1 j.1 = 0
  · rw [h0, zero_smul, zero_smul]; rfl
  · have hij : i ≤ j := (show i < j from LeanCore.eps_lt h0).le
    rw [dite_eq_left hij, ← hω i, Subsingleton.elim v 0]
    rfl

/-- **The spectral sequence of an acyclic covering degenerates**: if the sets `U i` have no
cohomology in positive degrees, then a cocycle with values in `H^0` is itself a cycle of the
complex of all cochains. -/
theorem lerayDegenerates_of_subsingleton {U : 𝒩.S → Opens M} (hU : ∀ i j, i ≤ j → U j ≤ U i)
    (h : ∀ i, ∀ q ≠ 0, Subsingleton (DeRhamCohomologyOn I ℂ q ℂ (U i).isOpen)) :
    LerayDegenerates (I := I) U hU := by
  classical
  intro p q x hx hdx
  by_cases hq : (q : ℕ) = 0
  swap
  · refine ⟨0, map_zero _, fun _ _ _ => rfl, fun _ _ => rfl, fun i _ => ⟨zero_mem _, ?_⟩⟩
    have := h i q hq
    exact Subsingleton.elim _ _
  obtain rfl : q = 0 := Fin.ext hq
  -- representatives
  have h1 (i : 𝒩.S) : ∃ ω : closedForms I ℂ ((0 : Fin (finrank ℝ E + 1)) : ℕ) ℂ (U i).isOpen,
      DeRhamCohomologyOn.mk ω = x i ∧ (i.1.card ≠ p + 1 → ω = 0) := by
    by_cases hi : i.1.card = p + 1
    · obtain ⟨ω, hω⟩ := DeRhamCohomologyOn.mk_surjective (x i)
      exact ⟨ω, hω, fun h => (h hi).elim⟩
    · exact ⟨0, (map_zero _).trans (hx i hi).symm, fun _ => rfl⟩
  choose ω hω hω0 using h1
  have h2 (j : 𝒩.S) {y : M} (hy : y ∈ U j) := sum_eps_smul_eq_zero hU hdx hω j hy
  let w (i : 𝒩.S) : ∀ n : Fin (finrank ℝ E + 1), smoothForms I ℂ ℂ (U i) n :=
    Fin.cases ⟨cut (U i) (ω i).1, cut_mem (ω i).2.1⟩ fun _ => 0
  have hw0 (i : 𝒩.S) : w i 0 = ⟨cut (U i) (ω i).1, cut_mem (ω i).2.1⟩ := rfl
  have hw1 (i : 𝒩.S) (n : Fin (finrank ℝ E)) : w i n.succ = 0 := rfl
  refine ⟨w, ?_, fun i n hn => ?_, fun i hi => ?_, fun i hi => ?_⟩
  · refine funext fun j => funext fun n => smoothForms.ext' fun y hy => ?_
    rw [deRhamDiagram_D_apply hU w j n hy]
    have h3 : ∀ n, n ≠ 0 → cδ (fun i => (w i n).1) j = 0 := fun n hn => by
      obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.2 hn
      rw [cδ_apply]
      exact Finset.sum_eq_zero fun i _ => smul_zero _
    refine (congrArg₂ (· + ·) (x' := 0) (y' := 0) ?_ ?_).trans (add_zero _)
    · refine (congrArg (sg j • ·) ?_).trans (smul_zero _)
      induction n using Fin.cases with
      | zero => rfl
      | succ k =>
        refine (cut_of_mem hy).trans ?_
        obtain ⟨k, hk⟩ := k
        cases k with
        | zero => exact (mextDeriv_cut hy).trans ((ω j).2.2 y hy)
        | succ k => exact mextDeriv_zero
    · by_cases hn : n = 0
      · subst hn
        rw [cδ_apply, Finset.sum_apply]
        refine (Finset.sum_congr rfl fun i _ => ?_).trans (h2 j hy)
        by_cases h0 : LeanCore.eps i.1 j.1 = 0
        · rw [h0, zero_smul, zero_smul]; rfl
        · have hij : i ≤ j := (show i < j from LeanCore.eps_lt h0).le
          exact congrArg (LeanCore.eps i.1 j.1 • ·)
            (cut_of_mem (ω := (ω i).1) (hU i j hij hy))
      · exact congrFun (h3 n hn) y
  · induction n using Fin.cases with
    | zero =>
      have h4 := hω0 i fun h => hn (by simpa using h)
      refine smoothForms.ext' fun y hy => ?_
      rw [hw0, h4]
      exact cut_of_mem hy
    | succ n => rfl
  · have h4 := hω0 i hi.ne
    refine funext fun n => ?_
    induction n using Fin.cases with
    | zero =>
      refine smoothForms.ext' fun y hy => ?_
      rw [hw0, h4]
      exact cut_of_mem hy
    | succ n => rfl
  · have h4 : cut (U i) (ω i).1 ∈ closedForms I ℂ 0 ℂ (U i).isOpen :=
      mem_closedForms_congr (ω i).2 fun y hy => cut_of_mem hy
    refine ⟨h4, (hω i).symm.trans (DeRhamCohomologyOn.mk_eq_mk_iff.2 ?_)⟩
    exact mem_exactForms_zero_iff.2 fun y hy => sub_eq_zero.2 (cut_of_mem hy).symm

end acyclic

namespace SchemeExample

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-! ### Poincaré's lemma with a bound -/

/-- The `L²` norm over `Ω`, for the volume of the Euclidean space. -/
theorem normOn_eq (Ω : Set V) {q : ℕ} (β : Form 𝓘(ℝ, V) V ℂ q) :
    normOn Ω β = eLpNorm (fun x => formNorm (β x)) 2 (volume.restrict Ω) := by
  rw [normOn, riemannianVolume_eq_volume]

theorem normOn_coeFn (Ω : Set V) {q : ℕ} (u : LpForm 𝓘(ℝ, V) ℂ q 2 (volume.restrict Ω)) :
    normOn Ω (u : Form 𝓘(ℝ, V) V ℂ q) = ENNReal.ofReal ‖u‖ := by
  rw [normOn_eq, LpForm.norm_def, ENNReal.ofReal_toReal]
  exact u.memLpForm.memLp_formNorm.eLpNorm_ne_top

/-- **Poincaré's lemma with a bound** on a bounded convex open set. -/
theorem hasPrimitive_of_isConvexMean {ρ : Measure V} {Ω : Opens V} {B : Set V} {S R : ℝ≥0}
    (h : IsConvexMean ρ Ω B S R) {q : ℕ} {β : Form 𝓘(ℝ, V) V ℂ q} (hβ : InL2 Ω β)
    (he : IsExactOn Ω β) : HasPrimitive Ω (ENNReal.ofReal
      (R * √(2 ^ finrank ℝ V * (1 + S * (volume (Ω : Set V)).toReal))) * normOn Ω β) β := by
  have hvol : riemannianVolume 𝓘(ℝ, V) V = volume := riemannianVolume_eq_volume
  cases q with
  | zero => exact he.2
  | succ k =>
    have h1 := (mem_clForms.1 (exForms_le_clForms (isExactOn_iff.1 he))).2
    have hβ' : MemLpForm 𝓘(ℝ, V) β 2 (volume.restrict (Ω : Set V)) := by rw [← hvol]; exact hβ
    have h2 : (hβ'.toLp, (0 : LpForm 𝓘(ℝ, V) ℂ (k + 2) 2 (volume.restrict (Ω : Set V)))) ∈
        LpForm.weakGraph 𝓘(ℝ, V) ℂ (k + 1) 2 (volume.restrict (Ω : Set V)) Ω ℂ :=
      (LpForm.mem_weakGraph_iff h.isLocallyHaarOn).2 (h1.congr_ae h.isLocallyHaarOn subset_rfl
        ((LpForm.coeFn_toLp hβ').mono fun x hx _ => hx.symm)
        ((LpForm.coeFn_zero).mono fun x hx _ => hx.symm))
    have h3 := (h.isHomotopy_coneLp (F := ℂ) (𝕜 := ℂ)).succ k _ h2
    have h4 := (LpForm.mem_weakGraph_iff h.isLocallyHaarOn).1 h3
    refine ⟨h.coneLp ℂ k ℂ hβ'.toLp, h4.congr_ae h.isLocallyHaarOn subset_rfl
      (.of_forall fun _ _ => rfl) ?_, ?_⟩
    · have h5 : (ContinuousLinearMap.id ℂ (LpForm 𝓘(ℝ, V) ℂ (k + 1) 2
          (volume.restrict (Ω : Set V))) - h.incl ℂ ℂ (k + 1) ∘L h.coeff ℂ ℂ (k + 1)) hβ'.toLp -
          h.coneLp ℂ (k + 1) ℂ 0 = hβ'.toLp := by
        rw [(h.coneLp ℂ (k + 1) ℂ).map_zero, sub_zero]
        exact (sub_eq_self (a := hβ'.toLp)
          (b := h.incl ℂ ℂ (k + 1) (h.coeff ℂ ℂ (k + 1) hβ'.toLp))).2 rfl
      rw [h5]
      exact (LpForm.coeFn_toLp hβ').mono fun x hx _ => hx
    · have h6 := (h.coneLp ℂ k ℂ).le_of_opNorm_le h.norm_coneLp_le hβ'.toLp
      have h7 : normOn (Ω : Set V) β = ENNReal.ofReal ‖hβ'.toLp‖ := by
        rw [← normOn_coeFn, normOn_eq, normOn_eq]
        exact eLpNorm_congr_ae ((LpForm.coeFn_toLp hβ').mono fun x hx => congrArg _ hx.symm)
      rw [normOn_coeFn, h7, ← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal h6

/-- The bound is proportional to `t` for the sets `t Ω`. -/
theorem exists_hasPrimitive_smul (Ω : Set V) (hΩ : IsOpen Ω) (hc : Convex ℝ Ω)
    (hb : Bornology.IsBounded Ω) : ∃ K : ℝ, 0 ≤ K ∧ ∀ t > 0, ∀ Ω' : Opens V,
      (Ω' : Set V) = t • Ω → ∀ (q : ℕ) (β : Form 𝓘(ℝ, V) V ℂ q), InL2 Ω' β → IsExactOn Ω' β →
        HasPrimitive Ω' (ENNReal.ofReal (K * t) * normOn Ω' β) β := by
  obtain rfl | ⟨a, ha⟩ := Ω.eq_empty_or_nonempty
  · refine ⟨0, le_rfl, fun t _ Ω' hΩ' q β _ _ => ?_⟩
    have h0 : (Ω' : Set V) = ∅ := by rw [hΩ', smul_set_empty]
    cases q with
    | zero => exact .of_forall fun x hx => (h0 ▸ hx : x ∈ (∅ : Set V)).elim
    | succ k =>
      refine ⟨0, (MHasWeakExtDeriv.zero Ω'.isOpen).congr (fun _ _ => rfl)
        fun x hx => (h0 ▸ hx : x ∈ (∅ : Set V)).elim, ?_⟩
      rw [Singular.normOn_zero]
      exact zero_le
  obtain ⟨r, hr, hrΩ⟩ := nhds_basis_closedBall.mem_iff.1 (hΩ.mem_nhds ha)
  obtain ⟨R, hR⟩ := isBounded_iff.1 hb
  have hB0 : volume (closedBall a r) ≠ 0 := (measure_closedBall_pos volume a hr).ne'
  have hBt : volume (closedBall a r) ≠ ⊤ := (isCompact_closedBall a r).measure_lt_top.ne
  have hR0 : 0 ≤ R := dist_nonneg.trans (hR ha ha)
  refine ⟨R * √(2 ^ finrank ℝ V * (1 + (volume (closedBall a r)).toReal⁻¹ * (volume Ω).toReal)),
    by positivity, fun t ht Ω' hΩ' q β hβ he => ?_⟩
  have hsm : (volume (t • closedBall a r)) = ENNReal.ofReal (t ^ finrank ℝ V) *
      volume (closedBall a r) := by
    rw [Measure.addHaar_smul, abs_of_nonneg (by positivity)]
  have hsΩ : (volume (t • Ω)) = ENNReal.ofReal (t ^ finrank ℝ V) * volume Ω := by
    rw [Measure.addHaar_smul, abs_of_nonneg (by positivity)]
  have h := isConvexMean_cond (Ω := (Ω' : Set V)) (B := t • closedBall a r)
    (R := ⟨t * R, by positivity⟩) Ω'.isOpen (hΩ' ▸ hc.smul t) ((isCompact_closedBall a r).smul t)
    (hΩ' ▸ smul_set_mono hrΩ) (by
      rw [hsm]
      exact mul_ne_zero (ENNReal.ofReal_pos.2 (by positivity)).ne' hB0) (by
      rw [hΩ']
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      change ‖t • x - t • y‖ ≤ t * R
      rw [← smul_sub, norm_smul, Real.norm_of_nonneg ht.le, ← dist_eq_norm]
      exact mul_le_mul_of_nonneg_left (hR hx hy) ht.le)
  refine HasPrimitive.mono_bound (le_of_eq ?_) (hasPrimitive_of_isConvexMean h hβ he)
  congr 2
  have h1 : 0 < t ^ finrank ℝ V := by positivity
  rw [hΩ', NNReal.coe_inv, ENNReal.coe_toNNReal_eq_toReal, hsm, hsΩ, ENNReal.toReal_mul,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal h1.le]
  have h2 : (t ^ finrank ℝ V * (volume (closedBall a r)).toReal)⁻¹ *
      (t ^ finrank ℝ V * (volume Ω).toReal) =
      (volume (closedBall a r)).toReal⁻¹ * (volume Ω).toReal := by
    rw [mul_inv]
    field_simp
  rw [h2]
  change t * R * _ = _
  ring

/-! ### The cohomology of a convex open set -/

/-- The value of a form of degree 0 at a point, and `0` in positive degrees. -/
noncomputable def value : ∀ {q : ℕ}, Form 𝓘(ℝ, V) V ℂ q → V → ℂ
  | 0, ω, x => ω x 0
  | _ + 1, _, _ => 0

open Classical in
/-- The cohomology of a convex set, which is not empty if `P` is true: `ℂ` in degree 0. -/
noncomputable def cell (q : ℕ) (P : Prop) : Submodule ℂ ℂ := if q = 0 ∧ P then ⊤ else ⊥

theorem cell_eq_top {P : Prop} (h : P) : cell 0 P = ⊤ := ite_eq_left ⟨rfl, h⟩

theorem cell_eq_bot {q : ℕ} {P : Prop} (h : ¬(q = 0 ∧ P)) : cell q P = ⊥ := ite_eq_right h

theorem subsingleton_cell {q : ℕ} {P : Prop} (h : ¬(q = 0 ∧ P)) : Subsingleton (cell q P) := by
  rw [cell_eq_bot h]
  infer_instance

theorem subsingleton_of_convex {O : Opens V} (hO : Convex ℝ (O : Set V))
    {q : ℕ} (h : ¬(q = 0 ∧ (O : Set V).Nonempty)) :
    Subsingleton (DeRhamCohomologyOn 𝓘(ℝ, V) ℂ q ℂ O.isOpen) := by
  obtain h0 | ⟨a, ha⟩ := (O : Set V).eq_empty_or_nonempty
  · refine subsingleton_of_forall_eq 0 fun c => ?_
    obtain ⟨ω, rfl⟩ := DeRhamCohomologyOn.mk_surjective c
    refine DeRhamCohomologyOn.mk_eq_zero_iff.2 (mem_exactForms_of_eqOn_zero fun x hx => ?_)
    exact (h0 ▸ hx : x ∈ (∅ : Set V)).elim
  · cases q with
    | zero => exact (h ⟨rfl, a, ha⟩).elim
    | succ q => exact DeRhamCohomologyOn.subsingleton_of_starConvex O.isOpen (hO.starConvex ha)

/-- **The cohomology of a convex open set** `O`, given by the value of a closed form of degree 0 at
any point of `O`. -/
theorem exists_equiv_cell {O : Opens V} (hO : Convex ℝ (O : Set V)) {P : Prop}
    (hP : P ↔ (O : Set V).Nonempty) (q : ℕ) :
    ∃ e : DeRhamCohomologyOn 𝓘(ℝ, V) ℂ q ℂ O.isOpen ≃ₗ[ℂ] cell q P,
      ∀ ω, ∀ x ∈ O, (e (DeRhamCohomologyOn.mk ω) : ℂ) = value ω.1 x := by
  by_cases h : q = 0 ∧ (O : Set V).Nonempty
  · obtain ⟨rfl, a, ha⟩ := h
    refine ⟨(DeRhamCohomologyOn.zeroEquivOfIsPreconnected O.isOpen hO.isPreconnected ha).trans
      (LinearEquiv.ofTop _ (cell_eq_top (hP.2 ⟨a, ha⟩))).symm, fun ω x hx => ?_⟩
    refine (DeRhamCohomologyOn.zeroEquivOfIsPreconnected_mk hO.isPreconnected ha ω).trans ?_
    obtain ⟨c, hc⟩ := DeRhamCohomologyOn.exists_eq_const hO.isPreconnected ω.2
    exact (congrArg (fun u => u 0) (hc a ha)).trans (congrArg (fun u => u 0) (hc x hx)).symm
  · have := subsingleton_of_convex hO h
    have h1 : ¬(q = 0 ∧ P) := fun h' => h ⟨h'.1, hP.1 h'.2⟩
    have := subsingleton_cell h1
    refine ⟨.ofLinearMap 0 0 (LinearMap.ext fun _ => Subsingleton.elim _ _)
      (LinearMap.ext fun _ => Subsingleton.elim _ _), fun ω x hx => ?_⟩
    cases q with
    | zero => exact (h ⟨rfl, x, hx⟩).elim
    | succ q => rfl

/-! ### The norm of a constant function -/

theorem normOn_const (Ω : Set V) (hΩ : volume Ω ≠ ⊤) (c : ℂ) :
    normOn Ω (mzeroForm 𝓘(ℝ, V) fun _ : V => c) =
      ENNReal.ofReal (‖c‖ * √(volume Ω).toReal) := by
  rw [normOn_eq]
  simp only [formNorm_mzeroForm]
  rw [eLpNorm_const' _ (by norm_num) (by norm_num), Measure.restrict_apply_univ,
    Real.eNorm_of_nonneg (norm_nonneg c), ENNReal.ofReal_mul (norm_nonneg c), Real.sqrt_eq_rpow,
    ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by norm_num), ENNReal.ofReal_toReal hΩ]
  norm_num

theorem inL2_const (Ω : Set V) (hΩ : volume Ω ≠ ⊤) (c : ℂ) :
    InL2 Ω (mzeroForm 𝓘(ℝ, V) fun _ : V => c) := by
  have : IsFiniteMeasure (volume.restrict Ω) := ⟨by simpa using hΩ.lt_top⟩
  rw [InL2, riemannianVolume_eq_volume, memLpForm_mzeroForm_iff]
  exact memLp_const c

/-- The volume of `t Ω`. -/
theorem sqrt_volume_smul (Ω : Set V) {t : ℝ} (ht : 0 < t) :
    √(volume (t • Ω)).toReal = t ^ ((finrank ℝ V : ℝ) / 2) * √(volume Ω).toReal := by
  rw [Measure.addHaar_smul, abs_of_nonneg (by positivity), ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow,
    ← Real.rpow_natCast, ← Real.rpow_mul ht.le, mul_one_div]

/-! ### The dilations and the sets of the covering -/

/-- The factor of the dilation; only `t > 0` matters. -/
noncomputable def factor (t : ℝ) : ℝ := if t = 0 then 1 else t

theorem factor_ne_zero (t : ℝ) : factor t ≠ 0 := by
  unfold factor
  split_ifs with h
  exacts [one_ne_zero, h]

theorem factor_of_pos {t : ℝ} (ht : 0 < t) : factor t = t := ite_eq_right ht.ne'

variable (V) in
/-- The dilation `x ↦ t x`. -/
noncomputable def dil (t : ℝ) : V ≃ₜ V := Homeomorph.smulOfNeZero (factor t) (factor_ne_zero t)

theorem dil_apply {t : ℝ} (ht : 0 < t) (x : V) : dil V t x = t • x := by
  change factor t • x = t • x
  rw [factor_of_pos ht]

theorem dil_symm_apply (t : ℝ) (x : V) : (dil V t).symm x = (factor t)⁻¹ • x := rfl

variable {n : ℕ} (c : Fin n → V)

/-- The balls of radius `1/2` with the centres `c a`. -/
noncomputable def balls (a : Fin n) : Opens V := ⟨ball (c a) (1 / 2), isOpen_ball⟩

/-- The intersection of the balls with indices in `i`. -/
def inter (i : (fullNerve (Fin n)).S) : Set V := {x | ∀ a ∈ i.1, x ∈ balls c a}

theorem isOpen_inter (i : (fullNerve (Fin n)).S) : IsOpen (inter c i) := by
  simp only [inter, ofPred_forall]
  exact i.1.finite_toSet.isOpen_biInter fun a _ => (balls c a).isOpen

theorem convex_inter (i : (fullNerve (Fin n)).S) : Convex ℝ (inter c i) := by
  simp only [inter, ofPred_forall]
  exact convex_iInter fun a => convex_iInter fun _ => convex_ball _ _

theorem isBounded_inter (i : (fullNerve (Fin n)).S) : Bornology.IsBounded (inter c i) := by
  obtain ⟨a, ha⟩ := (fullNerve (Fin n)).ne _ i.2
  exact isBounded_ball.subset fun x hx => hx a ha

variable (V) in
/-- The Hitchin map of the example: the identity. -/
def hid : C(V, V) := ContinuousMap.id V

/-- The sets `h⁻¹(μ_t O_I)` are the sets `t O_I`. -/
theorem coe_tube (t : ℝ) (i : (fullNerve (Fin n)).S) :
    (tube (hid V) (dil V) (balls c) t i : Set V) = factor t • inter c i := by
  ext x
  rw [mem_smul_set_iff_inv_smul_mem₀ (factor_ne_zero t)]
  rfl

theorem convex_tube (t : ℝ) (i : (fullNerve (Fin n)).S) :
    Convex ℝ (tube (hid V) (dil V) (balls c) t i : Set V) := by
  rw [coe_tube]
  exact (convex_inter c i).smul _

theorem tube_nonempty_iff (t : ℝ) (i : (fullNerve (Fin n)).S) :
    (inter c i).Nonempty ↔ (tube (hid V) (dil V) (balls c) t i : Set V).Nonempty := by
  rw [coe_tube, smul_set_nonempty]

theorem volume_tube_ne_top (t : ℝ) (i : (fullNerve (Fin n)).S) :
    volume (tube (hid V) (dil V) (balls c) t i : Set V) ≠ ⊤ := by
  rw [coe_tube]
  exact ((isBounded_inter c i).smul₀ _).measure_lt_top.ne

/-- The isomorphism of (S2)(a). -/
noncomputable def iso (t : ℝ) (q : ℕ) (i : (fullNerve (Fin n)).S) :
    DeRhamCohomologyOn 𝓘(ℝ, V) ℂ q ℂ (tube (hid V) (dil V) (balls c) t i).isOpen ≃ₗ[ℂ]
      (Unit → cell q (inter c i).Nonempty) :=
  (exists_equiv_cell (convex_tube c t i) (tube_nonempty_iff c t i) q).choose.trans
    (LinearEquiv.funUnique Unit ℂ _).symm

theorem coe_iso_mk {t : ℝ} {q : ℕ} {i : (fullNerve (Fin n)).S} (ω) {x : V}
    (hx : x ∈ tube (hid V) (dil V) (balls c) t i) (S : Unit) :
    (iso c t q i (DeRhamCohomologyOn.mk ω) S : ℂ) = value ω.1 x :=
  (exists_equiv_cell (convex_tube c t i) (tube_nonempty_iff c t i) q).choose_spec ω x hx

open Classical in
/-- The restriction maps of the spaces `cell`. -/
noncomputable def cellRes (q : ℕ) (P P' : Prop) : cell q P →ₗ[ℂ] cell q P' :=
  LinearMap.codRestrict (cell q P') ((if q = 0 ∧ P' then 1 else 0 : ℂ) • (cell q P).subtype)
    fun z => by
      by_cases h : q = 0 ∧ P'
      · rw [cell, ite_eq_left h]; trivial
      · rw [ite_eq_right h, zero_smul]; exact zero_mem _

/-- (S2)(a) -/
theorem iso_restrict (t : ℝ) (q : ℕ) (i j : (fullNerve (Fin n)).S) (hij : i ≤ j) (z) (S : Unit) :
    iso c t q j (DeRhamCohomologyOn.restrict (tube_anti (hid V) (dil V) (balls c) t i j hij) z) S =
      cellRes q _ _ (iso c t q i z S) := by
  by_cases h : q = 0 ∧ (inter c j).Nonempty
  · obtain ⟨ω, rfl⟩ := DeRhamCohomologyOn.mk_surjective z
    obtain ⟨x, hx⟩ := (tube_nonempty_iff c t j).1 h.2
    refine Subtype.ext ((coe_iso_mk c _ hx S).trans ?_)
    refine (coe_iso_mk c ω (tube_anti (hid V) (dil V) (balls c) t i j hij hx) S).symm.trans ?_
    refine Eq.trans ?_ (congrArg (fun a : ℂ => a • ((iso c t q i
      (DeRhamCohomologyOn.mk ω) S : cell q (inter c i).Nonempty) : ℂ)) (ite_eq_left h).symm)
    exact (one_smul ℂ _).symm
  · have := subsingleton_cell h
    exact Subsingleton.elim _ _

/-! ### The inequalities (S2)(b) and (S2)(c) -/

theorem const_mem_closedForms (O : Opens V) (a : ℂ) :
    (mzeroForm 𝓘(ℝ, V) fun _ : V => a) ∈ closedForms 𝓘(ℝ, V) ℂ 0 ℂ O.isOpen :=
  mzeroForm_mem_closedForms fun _ _ => .of_forall fun _ => rfl

theorem coe_iso_const {t : ℝ} {i : (fullNerve (Fin n)).S} (h : (inter c i).Nonempty) (a : ℂ)
    (S : Unit) :
    (iso c t 0 i (DeRhamCohomologyOn.mk ⟨_, const_mem_closedForms _ a⟩) S : ℂ) = a := by
  obtain ⟨x, hx⟩ := (tube_nonempty_iff c t i).1 h
  exact coe_iso_mk c _ hx S

/-- A closed form of degree 0 on a convex set is constant almost everywhere. -/
theorem exists_ae_eq_const {O : Opens V} (hO : Convex ℝ (O : Set V)) {β : Form 𝓘(ℝ, V) V ℂ 0}
    (hβ : MHasWeakExtDeriv 𝓘(ℝ, V) (O : Set V) β fun _ => 0) :
    ∃ a : ℂ, ∀ᵐ x ∂(riemannianVolume 𝓘(ℝ, V) V).restrict (O : Set V),
      β x = mzeroForm 𝓘(ℝ, V) (fun _ : V => a) x := by
  obtain ⟨a, ha⟩ := ((mhasWeakExtDeriv_iff volume).1 hβ).exists_ae_eq_const_of_convex hO
  refine ⟨a 0, ?_⟩
  rw [riemannianVolume_eq_volume, ae_restrict_iff' O.isOpen.measurableSet]
  filter_upwards [ha] with x hx hxO
  refine (hx hxO).trans (ContinuousAlternatingMap.ext fun v => ?_)
  exact congrArg a (Subsingleton.elim v 0)

theorem normOn_const_tube {t : ℝ} (ht : 0 < t) (i : (fullNerve (Fin n)).S) (a : ℂ) :
    normOn (tube (hid V) (dil V) (balls c) t i : Set V) (mzeroForm 𝓘(ℝ, V) fun _ : V => a) =
      ENNReal.ofReal (‖a‖ * (t ^ ((finrank ℝ V : ℝ) / 2) * √(volume (inter c i)).toReal)) := by
  rw [normOn_const _ (volume_tube_ne_top c t i), coe_tube, factor_of_pos ht, sqrt_volume_smul _ ht]

/-- One constant for all the inequalities. -/
theorem exists_constant : ∃ C > 0, (∀ t > 0, ∀ (i : (fullNerve (Fin n)).S) (q : ℕ)
      (β : Form 𝓘(ℝ, V) V ℂ q), InL2 (tube (hid V) (dil V) (balls c) t i) β →
      IsExactOn (tube (hid V) (dil V) (balls c) t i) β →
      HasPrimitive (tube (hid V) (dil V) (balls c) t i)
        (ENNReal.ofReal (C * t) * normOn (tube (hid V) (dil V) (balls c) t i) β) β) ∧
    ∀ i, √(volume (inter c i)).toReal ≤ C ∧
      ((inter c i).Nonempty → 1 ≤ C * √(volume (inter c i)).toReal) := by
  choose K hK0 hK using fun i => exists_hasPrimitive_smul (inter c i) (isOpen_inter c i)
    (convex_inter c i) (isBounded_inter c i)
  let v (i : (fullNerve (Fin n)).S) : ℝ := √(volume (inter c i)).toReal
  have hv (i) : 0 ≤ v i := Real.sqrt_nonneg _
  let f (i : (fullNerve (Fin n)).S) : ℝ := K i + v i + (v i)⁻¹
  have hf (i) : 0 ≤ f i := add_nonneg (add_nonneg (hK0 i) (hv i)) (inv_nonneg.2 (hv i))
  have hC (i) : f i ≤ 1 + ∑ i, f i :=
    (Finset.single_le_sum (fun i _ => hf i) (Finset.mem_univ i)).trans
      (le_add_of_nonneg_left zero_le_one)
  refine ⟨1 + ∑ i, f i, add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun i _ => hf i),
    fun t ht i q β hβ he => ?_, fun i => ⟨?_, fun hi => ?_⟩⟩
  · refine HasPrimitive.mono_bound (mul_le_mul_left (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_trans ?_ (hC i)) ht.le)) _)
      (hK i t ht _ (by rw [coe_tube, factor_of_pos ht]) q β hβ he)
    linarith [hv i, inv_nonneg.2 (hv i)]
  · linarith [hC i, hK0 i, inv_nonneg.2 (hv i)]
  · have h1 : 0 < v i := Real.sqrt_pos.2 (ENNReal.toReal_pos ((isOpen_inter c i).measure_pos
      volume hi).ne' (isBounded_inter c i).measure_lt_top.ne)
    calc (1 : ℝ) = (v i)⁻¹ * v i := (inv_mul_cancel₀ h1.ne').symm
      _ ≤ (1 + ∑ i, f i) * v i := mul_le_mul_of_nonneg_right (by linarith [hC i, hK0 i, hv i]) h1.le

/-- (S2)(c), first inequality. -/
theorem norm_iso_le {C : ℝ} (hC0 : 0 < C)
    (hC : ∀ i, (inter c i).Nonempty → 1 ≤ C * √(volume (inter c i)).toReal) {t : ℝ} (ht : 0 < t)
    (i : (fullNerve (Fin n)).S) (q : ℕ) (β : Form 𝓘(ℝ, V) V ℂ q)
    (hβ : β ∈ LpForm.locClosed 𝓘(ℝ, V) ℂ q (riemannianVolume 𝓘(ℝ, V) V) ℂ
      (tube (hid V) (dil V) (balls c) t i).isOpen) :
    ENNReal.ofReal (∑ S, t ^ ((finrank ℝ V : ℝ) / 2) * ‖iso c t q i (cls _ β hβ) S‖) ≤
      ENNReal.ofReal C * normOn (tube (hid V) (dil V) (balls c) t i) β := by
  rw [Fintype.sum_unique]
  by_cases h : q = 0 ∧ (inter c i).Nonempty
  · obtain ⟨rfl, hi⟩ := h
    obtain ⟨a, ha⟩ := exists_ae_eq_const (convex_tube c t i) hβ.2
    have h1 : cls _ β hβ = DeRhamCohomologyOn.mk ⟨_, const_mem_closedForms _ a⟩ :=
      (cls_congr ha).trans (mk_eq_cls ⟨_, const_mem_closedForms _ a⟩).symm
    have h2 : normOn (tube (hid V) (dil V) (balls c) t i : Set V) β =
        normOn (tube (hid V) (dil V) (balls c) t i : Set V) (mzeroForm 𝓘(ℝ, V) fun _ : V => a) :=
      eLpNorm_congr_ae (ha.mono fun x hx => congrArg _ hx)
    rw [h2, normOn_const_tube c ht, ← ENNReal.ofReal_mul hC0.le, h1]
    refine ENNReal.ofReal_le_ofReal ?_
    have h3 : ‖iso c t 0 i (DeRhamCohomologyOn.mk ⟨_, const_mem_closedForms _ a⟩) default‖ = ‖a‖ :=
      congrArg norm (coe_iso_const c hi a default)
    rw [h3]
    have h4 : 0 ≤ t ^ ((finrank ℝ V : ℝ) / 2) * ‖a‖ := by positivity
    calc t ^ ((finrank ℝ V : ℝ) / 2) * ‖a‖ = t ^ ((finrank ℝ V : ℝ) / 2) * ‖a‖ * 1 :=
          (mul_one _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (hC i hi) h4
      _ = _ := by ring
  · have := subsingleton_cell h
    have h0 : ‖iso c t q i (cls _ β hβ) default‖ = 0 :=
      (congrArg norm (Subsingleton.elim _ (0 : cell q (inter c i).Nonempty))).trans norm_zero
    rw [h0, mul_zero, ENNReal.ofReal_zero]
    exact zero_le

/-- (S2)(c), second inequality. -/
theorem exists_representative {C : ℝ} (hC : ∀ i, √(volume (inter c i)).toReal ≤ C) {t : ℝ}
    (ht : 0 < t) (i : (fullNerve (Fin n)).S) (q : ℕ)
    (z : DeRhamCohomologyOn 𝓘(ℝ, V) ℂ q ℂ (tube (hid V) (dil V) (balls c) t i).isOpen) :
    ∃ (β : Form 𝓘(ℝ, V) V ℂ q) (hβ : β ∈ LpForm.locClosed 𝓘(ℝ, V) ℂ q
      (riemannianVolume 𝓘(ℝ, V) V) ℂ (tube (hid V) (dil V) (balls c) t i).isOpen),
      cls _ β hβ = z ∧ InL2 (tube (hid V) (dil V) (balls c) t i) β ∧
      normOn (tube (hid V) (dil V) (balls c) t i) β ≤
        ENNReal.ofReal (C * ∑ S, t ^ ((finrank ℝ V : ℝ) / 2) * ‖iso c t q i z S‖) := by
  rw [Fintype.sum_unique]
  by_cases h : q = 0 ∧ (inter c i).Nonempty
  · obtain ⟨rfl, hi⟩ := h
    let a : ℂ := iso c t 0 i z default
    refine ⟨_, _, (mk_eq_cls ⟨_, const_mem_closedForms _ a⟩).symm.trans ?_,
      inL2_const _ (volume_tube_ne_top c t i) a, ?_⟩
    · refine (iso c t 0 i).injective (funext fun S => Subtype.ext ?_)
      exact coe_iso_const c hi a S
    · rw [normOn_const_tube c ht]
      refine ENNReal.ofReal_le_ofReal ?_
      change ‖a‖ * _ ≤ C * (_ * ‖a‖)
      have h4 : 0 ≤ t ^ ((finrank ℝ V : ℝ) / 2) * ‖a‖ := by positivity
      calc ‖a‖ * (t ^ ((finrank ℝ V : ℝ) / 2) * √(volume (inter c i)).toReal) =
          √(volume (inter c i)).toReal * (t ^ ((finrank ℝ V : ℝ) / 2) * ‖a‖) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (hC i) h4
  · have := subsingleton_of_convex (convex_tube c t i) (q := q)
      fun h' => h ⟨h'.1, (tube_nonempty_iff c t i).2 h'.2⟩
    refine ⟨0, zero_mem _, Subsingleton.elim _ _, MemLpForm.zero, ?_⟩
    rw [Singular.normOn_zero]
    exact zero_le

/-! ### The covering, (S2)(d) and the harmonic forms -/

omit [MeasurableSpace V] [BorelSpace V] in
variable (V) in
/-- Finitely many balls of radius `1/2` cover the shell `1 ≤ ‖x‖ ≤ 2`. -/
theorem exists_centres : ∃ (n : ℕ) (c : Fin n → V), (∀ a, 1 ≤ ‖c a‖) ∧
    ∀ x : V, 1 ≤ ‖x‖ → ‖x‖ ≤ 2 → ∃ a, x ∈ balls c a := by
  have := FiniteDimensional.proper_real V
  have hK : IsCompact {x : V | 1 ≤ ‖x‖ ∧ ‖x‖ ≤ 2} :=
    (isCompact_closedBall (0 : V) 2).of_isClosed_subset ((isClosed_le continuous_const
      continuous_norm).inter (isClosed_le continuous_norm continuous_const))
      fun x hx => mem_closedBall_zero_iff.2 hx.2
  obtain ⟨T, hT, hT'⟩ := hK.elim_nhds_subcover (fun x => ball x (1 / 2))
    fun x _ => ball_mem_nhds x (by norm_num)
  refine ⟨T.card, fun a => T.equivFin.symm a, fun a => (hT _ (T.equivFin.symm a).2).1,
    fun x h1 h2 => ?_⟩
  obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (hT' (show x ∈ {x : V | 1 ≤ ‖x‖ ∧ ‖x‖ ≤ 2} from ⟨h1, h2⟩))
  refine ⟨T.equivFin ⟨y, hy⟩, ?_⟩
  change x ∈ ball ((T.equivFin.symm (T.equivFin ⟨y, hy⟩) : T) : V) (1 / 2)
  rwa [Equiv.symm_apply_apply]

variable {c} (hc : ∀ a, 1 ≤ ‖c a‖)

include hc in
omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem zero_notMem_closedBall (a : Fin n) : (0 : V) ∉ closedBall (c a) (1 / 2) := fun h => by
  rw [mem_closedBall, dist_zero_left] at h
  linarith [hc a]

include hc in
/-- (S2)(d) -/
theorem exists_deriv_bound (k : V → ℝ) (hk : ContDiffOn ℝ ∞ k {0}ᶜ) : ∃ Ck : ℝ, ∀ t ≥ (1 : ℝ),
    ∀ i, ∀ x ∈ tube (hid V) (dil V) (balls c) t i,
      ‖mvfderiv 𝓘(ℝ, V) (fun y => k ((dil V t).symm (hid V y))) x‖ ≤ Ck / t := by
  have := FiniteDimensional.proper_real V
  have h0 : IsOpen ({0}ᶜ : Set V) := isOpen_compl_singleton
  have hK : IsCompact (⋃ a, closedBall (c a) (1 / 2)) :=
    isCompact_iUnion fun a => isCompact_closedBall _ _
  have hK0 : (⋃ a, closedBall (c a) (1 / 2)) ⊆ {0}ᶜ := iUnion_subset fun a x hx h =>
    zero_notMem_closedBall hc a (h ▸ hx)
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn
    ((hk.continuousOn_fderiv_of_isOpen h0 (by simp)).mono hK0)
  refine ⟨C, fun t ht i x hx => ?_⟩
  have ht0 : 0 < t := one_pos.trans_le ht
  obtain ⟨a, ha⟩ := (fullNerve (Fin n)).ne _ i.2
  have h1 : t⁻¹ • x ∈ ⋃ a, closedBall (c a) (1 / 2) := by
    refine mem_iUnion.2 ⟨a, ball_subset_closedBall ?_⟩
    rw [← factor_of_pos ht0]
    exact hx a ha
  have h2 : HasFDerivAt (fun y => k (t⁻¹ • y))
      ((fderiv ℝ k (t⁻¹ • x)).comp (t⁻¹ • ContinuousLinearMap.id ℝ V)) x :=
    ((hk.contDiffAt (h0.mem_nhds (hK0 h1))).differentiableAt (by simp)).hasFDerivAt.comp x
      ((hasFDerivAt_id x).const_smul t⁻¹)
  have h3 : (fun y => k ((dil V t).symm (hid V y))) = fun y => k (t⁻¹ • y) := by
    funext y
    rw [dil_symm_apply, factor_of_pos ht0]
    rfl
  rw [h3, mvfderiv_eq_fderiv, h2.fderiv]
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC _ h1)
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_
  rw [norm_tangentSpace_vectorSpace]
  let w' : V := NormedSpace.fromTangentSpace (𝕜 := ℝ) x w
  change ‖fderiv ℝ k (t⁻¹ • x) (t⁻¹ • w')‖ ≤ C / t * ‖w'‖
  have h4 := (fderiv ℝ k (t⁻¹ • x)).le_of_opNorm_le (hC _ h1) (t⁻¹ • w')
  rw [norm_smul, norm_inv, Real.norm_of_nonneg ht0.le] at h4
  refine h4.trans_eq ?_
  ring

/-- A Euclidean space has no square-integrable harmonic forms except `0`. -/
theorem eq_zero_of_isL2Harmonic [Nontrivial V] {q : ℕ} {ω : Form 𝓘(ℝ, V) V ℂ q}
    (hω : IsL2Harmonic ω) : ω = 0 := by
  have := FiniteDimensional.proper_real V
  have hM : HasSmallCutoffs 𝓘(ℝ, V) V := hasSmallCutoffs_of_completeSpace
  have hμ := isLocallyHaarOn_riemannianVolume (I := 𝓘(ℝ, V)) (M := V)
  have h1 := (mem_harmonic_iff hM).1
    (hω.toLp_mem_harmonic hM (isContDiffMetric_euclidean le_rfl))
  -- the space of the harmonic forms, over the real numbers
  have h2 : LpForm.harmonic 𝓘(ℝ, V) ℂ (riemannianVolume 𝓘(ℝ, V) V) univ ℝ q = ⊥ := by
    rw [riemannianVolume_eq_volume]
    exact HodgeExamples.harmonic_euclidean q
  have h3 : hω.memLp.toLp ∈
      LpForm.harmonic 𝓘(ℝ, V) ℂ (riemannianVolume 𝓘(ℝ, V) V) univ ℝ q := by
    cases q with
    | zero => exact (LpForm.mem_ker_extDeriv_iff hμ).2 h1
    | succ q => exact (LpForm.mem_harmonic_succ_iff_of_hasSmallCutoffs hM hμ).2 h1
  rw [h2, Submodule.mem_bot] at h3
  have h4 := LpForm.coeFn_toLp hω.memLp
  rw [h3] at h4
  refine funext fun x => (hω.smooth.of_le (by simp)).eqOn_of_ae_eq .zero hμ isOpen_univ
    subset_rfl ?_ x (mem_univ x)
  filter_upwards [h4, LpForm.coeFn_zero (I := 𝓘(ℝ, V)) (F := ℂ) (n := q) (p := 2)
    (μ := riemannianVolume 𝓘(ℝ, V) V)] with x k1 k2 _
  exact k1.symm.trans k2

/-- On a vector space of dimension 0 with the positive orientation the star operator is the
identity. -/
theorem hodgeStar_eq_self {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] {d : ℕ} [Fact (finrank ℝ W = d)] (hd : d = 0) (b : Basis (Fin d) ℝ W)
    (h : 0 + 0 = d) (α : W [⋀^Fin 0]→L[ℝ] ℂ) : hodgeStar b.orientation h α = α := by
  subst hd
  obtain ⟨e⟩ := nonempty_orthonormalBasis_fin (V := W) (d := 0)
  ext w
  have h1 : volForm b.orientation w = 1 := by
    rw [Subsingleton.elim w e]
    exact volForm_apply_of_orientation_eq e
      ((Basis.orientation_isEmpty _).trans (Basis.orientation_isEmpty _).symm)
  rw [hodgeStar_zero_apply, h1, one_smul, Subsingleton.elim w 0]

theorem formStar_eq_self {q : ℕ} (hq : q = 0) (h : q + q = finrank ℝ V)
    (ω : Form 𝓘(ℝ, V) V ℂ q) :
    formStar (HodgeExamples.vectorSpaceOrientation V).toFun h ω = ω := by
  subst hq
  refine funext fun x => (formStar_tangentSpace (finBasis ℝ V).orientation h ω x).trans ?_
  have : Fact (finrank ℝ V = finrank ℝ V) := ⟨rfl⟩
  exact hodgeStar_eq_self h.symm (finBasis ℝ V) h (ω x)

theorem finiteDimensional_compact (q : ℕ) :
    FiniteDimensional ℂ (DeRhamCohomologyCompact 𝓘(ℝ, V) ℂ q ℂ (univ : Set V)) :=
  DeRhamCohomologyCompact.finiteDimensional_of_smoothHomotopicOn
    (HodgeExamples.vectorSpaceOrientation V).isOrientationOn
    (.of_starConvex (y₀ := (0 : V)) isOpen_univ (starConvex_univ 0))
    isCompact_singleton (subset_univ {0}) fun _ _ => rfl

/-- **The hypotheses of Theorem 3.3 hold** for the Euclidean spaces of dimension `4 N`, with
`h` the identity, `μ_t` the multiplication by `t`, `r` the norm, and the covering of the shell
`1 ≤ ‖x‖ ≤ 2` by balls of radius `1/2`. There is one `S`, the local system is constant, and
`d_S = 2 N`. The conclusion follows without any hypothesis. -/
theorem euclidean {N : ℕ} (hN : 2 * N + 2 * N = finrank ℝ V) :
    (∀ ω : Form 𝓘(ℝ, V) V ℂ (2 * N), IsL2Harmonic ω → IsExactOn univ ω → ω = 0) ∧
    ∃ e : l2Harmonic 𝓘(ℝ, V) V (isContDiffMetric_euclidean le_rfl) (2 * N) ≃ₗ[ℂ]
        LinearMap.range (DeRhamCohomologyCompact.toDeRhamCohomologyOn (I := 𝓘(ℝ, V)) (M := V)
          (F := ℂ) (n := 2 * N) (𝕜 := ℂ) isOpen_univ),
      ∀ ω, ∃ hc, (e ω).1 = DeRhamCohomologyOn.mk ⟨ω.1, hc⟩ := by
  have := FiniteDimensional.proper_real V
  obtain ⟨n, c, hc, hcover⟩ := exists_centres V
  obtain ⟨C, hC, hb, hC'⟩ := exists_constant c
  have := finiteDimensional_compact (V := V) (2 * N)
  refine theorem_3_3 (isContDiffMetric_euclidean le_rfl) hN
    (HodgeExamples.vectorSpaceOrientation V).isOrientationOn (hid V) contMDiff_id
    (Homeomorph.refl V).isProperMap (dil V) (fun t _ => contDiff_const_smul (factor t)⁻¹)
    (fun x => ‖x‖) continuous_norm (fun _ => norm_eq_zero) (fun R => ?_) (fun t ht x => ?_)
    (balls c) (fun a => ⟨?_, ?_⟩) hcover hC one_pos (fun _ : Unit => (finrank ℝ V : ℝ) / 2)
    (fun _ q i => cell q (inter c i).Nonempty) (fun _ q i j _ => cellRes q _ _)
    (fun t q i => iso c t q i) (fun t _ q i j hij z S => iso_restrict c t q i j hij z S)
    (fun t _ => ?_) (fun t ht i q β => hb t (one_pos.trans_le ht) i q β)
    (fun t ht i q β hβ => ?_) (fun t ht i q z => ?_) (fun k hk => ?_) fun ω hω => ?_
  · simpa only [closedBall, dist_zero_right] using isCompact_closedBall (0 : V) R
  · rw [dil_apply ht, norm_smul, Real.norm_of_nonneg ht.le]
  · exact isBounded_ball.isCompact_closure
  · exact fun h => zero_notMem_closedBall hc a (closure_ball_subset_closedBall h)
  · exact lerayDegenerates_of_subsingleton _ fun i q hq =>
      subsingleton_of_convex (convex_tube c t i) fun h => hq h.1
  · exact norm_iso_le c hC (fun i => (hC' i).2) (one_pos.trans_le ht) i q β hβ
  · exact exists_representative c (fun i => (hC' i).1) (one_pos.trans_le ht) i q z
  · exact exists_deriv_bound hc k hk
  · obtain rfl | hN0 := N.eq_zero_or_pos
    · exact (formStar_eq_self (mul_zero 2) hN ω).trans (by rw [pow_zero, one_smul])
    · have : Nontrivial V := nontrivial_of_finrank_pos (R := ℝ) (by omega)
      rw [eq_zero_of_isL2Harmonic hω, smul_zero]
      exact funext fun x => (formStar_eq_zero_iff hN x).2 rfl

/-- **The case of a point**, `N = 0`: here the conclusion is an isomorphism of spaces that are not
zero. The constant function `1` is a harmonic form, and its class in the image of `H_c^0 → H^0` is
not zero. -/
theorem point (h : finrank ℝ V = 0) :
    ∃ x ∈ LinearMap.range (DeRhamCohomologyCompact.toDeRhamCohomologyOn (I := 𝓘(ℝ, V)) (M := V)
      (F := ℂ) (n := 2 * 0) (𝕜 := ℂ) isOpen_univ), x ≠ 0 := by
  obtain ⟨e, -⟩ := (euclidean (V := V) (N := 0) (by omega)).2
  have h0 := const_mem_closedForms (V := V) ⊤ 1
  have h1 : IsL2Harmonic (mzeroForm 𝓘(ℝ, V) fun _ : V => (1 : ℂ)) := by
    refine ⟨h0.1, fun x => ?_, ?_⟩
    · change mcodiff 𝓘(ℝ, V) (mextDeriv 𝓘(ℝ, V) (mzeroForm 𝓘(ℝ, V) fun _ : V => (1 : ℂ))) x = 0
      rw [show mextDeriv 𝓘(ℝ, V) (mzeroForm 𝓘(ℝ, V) fun _ : V => (1 : ℂ)) = 0 from
        funext fun x => h0.2 x (mem_univ x)]
      exact mcodiff_zero x
    · have : Subsingleton V := finrank_zero_iff.1 h
      have h2 := inL2_const (univ : Set V) (isCompact_univ.measure_lt_top (μ := volume)).ne 1
      rwa [InL2, Measure.restrict_univ] at h2
  let ω : l2Harmonic 𝓘(ℝ, V) V (isContDiffMetric_euclidean le_rfl) (2 * 0) := ⟨_, h1⟩
  refine ⟨(e ω).1, (e ω).2, fun h2 => ?_⟩
  have h3 : ω = 0 := e.map_eq_zero_iff.1 (Subtype.ext h2)
  have h4 := congrArg (fun u : l2Harmonic 𝓘(ℝ, V) V (isContDiffMetric_euclidean le_rfl) (2 * 0) =>
    u.1 0 0) h3
  exact one_ne_zero h4

/-- The space `ℝ⁴`. -/
example : (∀ ω : Form 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (EuclideanSpace ℝ (Fin 4)) ℂ (2 * 1),
      IsL2Harmonic ω → IsExactOn univ ω → ω = 0) :=
  (euclidean (by simp)).1

/-! ### Compact manifolds -/

section compact

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [MeasurableSpace M]
  [BorelSpace M] [IsManifold I ∞ M] [BoundarylessManifold I M] [SecondCountableTopology M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]

/-- **The hypotheses of Theorem 3.3 hold for compact manifolds**, with `B = 0` and without any sets
`O_i`, if `*ω = (-1)^N ω` for the harmonic forms of the middle degree. The conclusion is then the
theorem of Hodge, in the middle degree. -/
theorem compact [CompactSpace M] (hg : IsContDiffMetric I M ∞) {N : ℕ}
    (hN : 2 * N + 2 * N = finrank ℝ E)
    {o : ∀ x : M, Orientation ℝ (TangentSpace I x) (Fin (finrank ℝ E))}
    (ho : IsOrientationOn I o univ)
    (hitchin : ∀ ω : Form I M ℂ (2 * N), IsL2Harmonic ω →
      formStar o hN ω = (-1 : ℂ) ^ N • ω) :
    ∃ e : l2Harmonic I M hg (2 * N) ≃ₗ[ℂ]
        LinearMap.range (DeRhamCohomologyCompact.toDeRhamCohomologyOn (I := I) (M := M) (F := ℂ)
          (n := 2 * N) (𝕜 := ℂ) isOpen_univ),
      ∀ ω, ∃ hc, (e ω).1 = DeRhamCohomologyOn.mk ⟨ω.1, hc⟩ := by
  have hS : IsEmpty (fullNerve (Fin 0)).S := ⟨fun i => ((fullNerve (Fin 0)).ne _ i.2).elim
    fun a _ => a.elim0⟩
  have : FiniteDimensional ℂ (DeRhamCohomologyCompact I ℂ (2 * N) ℂ (univ : Set M)) :=
    DeRhamCohomologyCompact.finiteDimensional_of_smoothHomotopicOn ho
      (.refl isOpen_univ contMDiffOn_id (mapsTo_univ _ _)) isCompact_univ subset_rfl
      (mapsTo_univ _ _)
  refine (theorem_3_3 (B := EuclideanSpace ℝ (Fin 0)) (ι := Fin 0) (C := 1) (t₀ := 1) (𝒮 := Unit)
    hg hN ho (.const M 0) contMDiff_const ?_ (fun _ => .refl _) (fun _ _ => contDiff_id)
    (fun _ => 0) continuous_const (fun b => ?_) (fun _ => ?_) (fun _ _ _ => (mul_zero _).symm)
    (fun a => a.elim0) (fun a => a.elim0) (fun _ h => ?_) one_pos one_pos (fun _ => 0)
    (fun _ _ _ => ℂ) (fun _ _ i => hS.elim i) (fun _ _ i => hS.elim i)
    (fun _ _ _ i => hS.elim i) (fun _ _ _ _ _ _ _ => ?_) (fun _ _ i => hS.elim i)
    (fun _ _ i => hS.elim i) (fun _ _ i => hS.elim i) (fun _ _ => ⟨0, fun _ _ i => hS.elim i⟩)
    hitchin).2
  · exact (ContinuousMap.const M 0).continuous.isProperMap
  · exact iff_of_true rfl (Subsingleton.elim _ _)
  · exact (toFinite _).isCompact
  · norm_num at h
  · exact ⟨fun i => hS.elim i, funext fun i => hS.elim i,
      fun i => hS.elim i, fun i => hS.elim i, fun i => hS.elim i⟩

end compact

end SchemeExample

end LeanBridge
