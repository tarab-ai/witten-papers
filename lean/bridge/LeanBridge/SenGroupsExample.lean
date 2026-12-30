/-
Context (true and complete): pure mathematics (harmonic forms on the circle with a character, in
Lean 4). Nothing here concerns cryptography or security.

Claim 2.4, example for `LeanBridge.SenGroups`: the hypotheses of `corollary_6_5` and of
`theorem_1_1` hold together, for a charge with `ℋ(m, λ) ≠ 0`.
The root system is `A₁`, with `𝔱 = ℝ`, the root `1` and the coroot `2`, so `α(ξ) = ξ`. The charge is
`m = α^∨`, and `λ = l` is an integer, so `λ m^* = l α`. The space `M^c_m` is the unit circle with
the rotations `z ↦ e^{iξ} z`, and `m_∞ = 2π`. Then `Ω_λ` consists of the multiples of the function
`z^l`, and `d_λ (z^l) = 0` because `P = K_{2π}` has the length `2π`; for other values of `m_∞ ≠ 0`
and `l ≠ 0` this fails. So `ℋ⁰` and `H_c⁰` have dimension 1, all other spaces are 0, and `n_0 = 1`.
-/
import Geomlib.Manifold.Riemannian.Examples
import Geomlib.Manifold.Star.StarForm
import LeanBridge.SenGroups
import Mathlib.MeasureTheory.Group.Circle

open Set Filter MeasureTheory Module Bundle SenGroups
open scoped Manifold Topology MetricExamples

local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace LeanBridge.SenGroupsExample

/-! ### The root system of type `A₁` -/

/-- The roots `1` and `-1`. -/
private def rt : Fin 2 → ℝ := ![1, -1]

private theorem rt_injective : Function.Injective rt := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp [rt] at h ⊢ <;> norm_num at h

private theorem two_rt_injective : Function.Injective fun i => 2 * rt i :=
  fun _ _ h => rt_injective (mul_left_cancel₀ two_ne_zero h)

private instance : (LinearMap.mul ℝ ℝ).IsPerfPair := by
  refine .of_injective ((injective_iff_map_eq_zero _).2 fun v hv => ?_)
    ((injective_iff_map_eq_zero _).2 fun w hw => ?_)
  · simpa using LinearMap.congr_fun hv 1
  · simpa using LinearMap.congr_fun hw 1

/-- **The root system `A₁`**: the pairing of `𝔱* = ℝ` and `𝔱 = ℝ` is the product, the roots are
`±1` and the coroots `±2`. -/
noncomputable def a1 : RootPairing (Fin 2) ℝ ℝ ℝ :=
  .mk' (LinearMap.mul ℝ ℝ) ⟨rt, rt_injective⟩ ⟨fun i => 2 * rt i, two_rt_injective⟩
    (fun i => by fin_cases i <;> simp [rt])
    (by
      rintro i _ ⟨j, rfl⟩
      refine ⟨1 - j, ?_⟩
      change rt (1 - j) = rt j - rt j * (2 * rt i) * rt i
      fin_cases i <;> fin_cases j <;> norm_num [rt])
    (by
      rintro i _ ⟨j, rfl⟩
      refine ⟨1 - j, ?_⟩
      change 2 * rt (1 - j) = 2 * rt j - rt i * (2 * rt j) * (2 * rt i)
      fin_cases i <;> fin_cases j <;> norm_num [rt])

private theorem root_zero : a1.root 0 = 1 := rfl
private theorem coroot_zero : a1.coroot 0 = 2 := mul_one 2
private theorem toLinearMap_apply (x y : ℝ) : a1.toLinearMap x y = x * y := rfl

private instance : a1.IsCrystallographic where
  exists_value i j := by
    refine ⟨if i = j then 2 else -2, ?_⟩
    change _ = rt i * (2 * rt j)
    fin_cases i <;> fin_cases j <;> simp [rt]

private theorem span_eq_top {s : Set ℝ} {x : ℝ} (hx : x ∈ s) (h : x ≠ 0) :
    Submodule.span ℝ s = ⊤ :=
  eq_top_iff.2 fun y _ => by
    have h1 := Submodule.smul_mem _ (y / x) (Submodule.subset_span (R := ℝ) hx)
    rwa [smul_eq_mul, div_mul_cancel₀ _ h] at h1

private instance : a1.IsRootSystem where
  span_root_eq_top := span_eq_top ⟨0, root_zero⟩ one_ne_zero
  span_coroot_eq_top := span_eq_top ⟨0, coroot_zero⟩ two_ne_zero

private instance : a1.IsReduced where
  eq_or_eq_neg i j _ := by
    change rt i = rt j ∨ rt i = -rt j
    fin_cases i <;> fin_cases j <;> simp [rt]

/-- The base of the simple root `1`. -/
noncomputable def base : a1.Base where
  support := {0}
  linearIndepOn_root := by
    rw [Finset.coe_singleton, linearIndepOn_singleton_iff, root_zero]
    exact one_ne_zero
  linearIndepOn_coroot := by
    rw [Finset.coe_singleton, linearIndepOn_singleton_iff, coroot_zero]
    exact two_ne_zero
  root_mem_or_neg_mem i := by
    rw [Finset.coe_singleton, image_singleton]
    have h : a1.root i = a1.root 0 ∨ -a1.root i = a1.root 0 := by
      change rt i = 1 ∨ -rt i = 1
      fin_cases i <;> simp [rt]
    exact h.imp (fun h => by rw [h]; exact AddSubmonoid.subset_closure rfl)
      fun h => by rw [h]; exact AddSubmonoid.subset_closure rfl
  coroot_mem_or_neg_mem i := by
    rw [Finset.coe_singleton, image_singleton]
    have h : a1.coroot i = a1.coroot 0 ∨ -a1.coroot i = a1.coroot 0 := by
      change 2 * rt i = 2 * 1 ∨ -(2 * rt i) = 2 * 1
      fin_cases i <;> simp [rt]
    exact h.imp (fun h => by rw [h]; exact AddSubmonoid.subset_closure rfl)
      fun h => by rw [h]; exact AddSubmonoid.subset_closure rfl

/-- The map `η ↦ η*`. -/
noncomputable def dual : ℝ →ₗ[ℝ] ℝ := (2 : ℝ)⁻¹ • LinearMap.id

private theorem isNormalised : IsNormalised a1 dual fun _ => 1 where
  star_coroot i := by
    change (2 : ℝ)⁻¹ * (2 * rt i) = ((1 : ℕ) : ℝ) * rt i
    ring
  pos _ := one_pos
  long := ⟨0, rfl⟩

/-- The charge `α^∨`. -/
def one : base.support → ℕ := fun _ => 1

private instance : Unique base.support := inferInstanceAs (Unique ({0} : Finset (Fin 2)))

private theorem charge_one : charge base one = 2 := by
  rw [charge, Fintype.sum_unique]
  change ((1 : ℕ) : ℝ) • a1.coroot 0 = 2
  rw [coroot_zero, Nat.cast_one, one_smul]

private theorem isPos_zero : base.IsPos 0 :=
  RootPairing.Base.isPos_of_mem_support (Finset.mem_singleton_self 0)

private theorem electric_one (lam ξ : ℝ) : electric base dual one lam ξ = lam * ξ := by
  change (lam * ((2 : ℝ)⁻¹ * charge base one)) * ξ = _
  rw [charge_one]
  ring

/-! ### The circle with its rotations -/

/-- The action of `𝔱 = ℝ` on the circle by rotations. -/
noncomputable local instance rotation : AddAction ℝ Circle where
  vadd ξ z := Circle.exp ξ * z
  zero_vadd z := by
    change Circle.exp 0 * z = z
    rw [Circle.exp_zero, one_mul]
  add_vadd ξ η z := by
    change Circle.exp (ξ + η) * z = Circle.exp ξ * (Circle.exp η * z)
    rw [Circle.exp_add, mul_assoc]

local instance : IsContMDiffRiemannianBundle (𝓡 1) ∞ (EuclideanSpace ℝ (Fin 1))
    (fun z : Circle => TangentSpace (𝓡 1) z) :=
  ⟨MetricExamples.circleMetric.inner, MetricExamples.circleMetric.contMDiff, fun _ _ _ => rfl⟩

private theorem vadd_def (ξ : ℝ) (z : Circle) : ξ +ᵥ z = Circle.exp ξ * z := rfl

/-- The derivative of a function along the vector field `K_ξ`. -/
private theorem mvfderiv_killing {u : Circle → ℂ} (hu : MDifferentiable (𝓡 1) 𝓘(ℝ, ℂ) u)
    {ξ : ℝ} {z : Circle} {c : ℂ} (h : HasDerivAt (fun t : ℝ => u (Circle.exp (t * ξ) * z)) c 0) :
    mvfderiv (𝓡 1) u z (killing (𝓡 1) ξ z) = c := by
  let γ : ℝ → Circle := fun t => (t • ξ) +ᵥ z
  have h0 : γ 0 = z := by simp [γ]
  have h1 : ContMDiff 𝓘(ℝ, ℝ) (𝓡 1) ∞ γ :=
    (contMDiff_circleExp.comp (contDiff_id.mul contDiff_const).contMDiff).mul contMDiff_const
  have h2 := mfderiv_comp (0 : ℝ) (hu (γ 0)) (h1.mdifferentiable (by simp) 0)
  rw [mfderiv_eq_fderiv] at h2
  have h3 : ∀ y, y = z → ∀ w : EuclideanSpace ℝ (Fin 1),
      (mvfderiv (𝓡 1) u y w : ℂ) = mvfderiv (𝓡 1) u z w := by
    rintro _ rfl _
    rfl
  refine (h3 _ h0 _).symm.trans ((DFunLike.congr_fun h2 (1 : ℝ)).symm.trans ?_)
  exact (DFunLike.congr_fun h.hasFDerivAt.fderiv (1 : ℝ)).trans (one_smul ℝ c)

private theorem inner_eq (z : Circle) (v w : TangentSpace (𝓡 1) z) : inner ℝ v w =
    inner ℝ (mvfderiv (𝓡 1) (fun z : Circle => (z : ℂ)) z v)
      (mvfderiv (𝓡 1) (fun z : Circle => (z : ℂ)) z w) := rfl

/-- The vector field `K_ξ` has the length `|ξ|`. -/
private theorem inner_killing (ξ : ℝ) (z : Circle) :
    inner ℝ (killing (𝓡 1) ξ z) (killing (𝓡 1) ξ z) = ξ ^ 2 := by
  have h1 : HasDerivAt (fun t : ℝ => ((Circle.exp (t * ξ) * z : Circle) : ℂ))
      (ξ * Complex.I * z) 0 := by
    have h2 := ((((hasDerivAt_id (0 : ℝ)).mul_const ξ).ofReal_comp.mul_const Complex.I).cexp
      ).mul_const (z : ℂ)
    simpa [Circle.coe_exp] using h2
  rw [inner_eq, mvfderiv_killing (MetricExamples.contMDiff_coe_circle.mdifferentiable (by simp)) h1,
    real_inner_self_eq_norm_sq]
  simp

/-- Every tangent vector of the circle is a multiple of `K_ξ`, if `ξ ≠ 0`. -/
private theorem exists_eq_smul {ξ : ℝ} (hξ : ξ ≠ 0) {z : Circle} (v : TangentSpace (𝓡 1) z) :
    ∃ c : ℝ, v = c • killing (𝓡 1) ξ z := by
  have h1 : killing (𝓡 1) ξ z ≠ 0 := fun h => by
    have h2 := inner_killing ξ z
    rw [h, inner_zero_left] at h2
    exact hξ (pow_eq_zero_iff two_ne_zero |>.1 h2.symm)
  have h2 : finrank ℝ (TangentSpace (𝓡 1) z) = 1 := finrank_euclideanSpace_fin
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_ne_zero' _ h1).1 h2 v
  exact ⟨c, hc.symm⟩

/-! ### The spaces of forms -/

section forms

variable {m₀ : ℝ} {w : ℝ →ₗ[ℝ] ℝ}

/-- In the degrees `q ≥ 1` the condition `i_P β = 0` implies `β = 0`. -/
private theorem OmegaTwist_succ (hm : m₀ ≠ 0) (q : ℕ) :
    OmegaTwist (𝓡 1) Circle m₀ w (q + 1) = ⊥ := by
  refine eq_bot_iff.2 fun β hβ => funext fun z => ContinuousAlternatingMap.ext fun v => ?_
  obtain ⟨c, hc⟩ := exists_eq_smul hm (v 0)
  have h1 : v = Function.update v 0 (c • killing (𝓡 1) m₀ z) := by
    rw [← hc, Function.update_eq_self]
  rw [h1, ContinuousAlternatingMap.map_update_smul,
    hβ.2.1 z _ ⟨0, Function.update_self _ _ _⟩, smul_zero]
  rfl

/-- The character `z ↦ z^l`. -/
private noncomputable def chi (l : ℤ) (z : Circle) : ℂ := ((z ^ l : Circle) : ℂ)

private theorem chi_mul (l : ℤ) (ξ : ℝ) (z : Circle) :
    chi l (Circle.exp ξ * z) = Complex.exp (Complex.I * (l * ξ : ℝ)) * chi l z := by
  rw [chi, chi, mul_zpow, Circle.coe_mul, ← Circle.exp_zsmul, Circle.coe_exp, zsmul_eq_mul,
    mul_comm Complex.I]

private theorem contMDiff_chi (l : ℤ) : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (chi l) := by
  refine MetricExamples.contMDiff_coe_circle.comp (g := fun z : Circle => (z : ℂ)) ?_
  cases l with
  | ofNat n => simpa using contMDiff_pow (I := 𝓡 1) (n := ∞) (G := Circle) n
  | negSucc n =>
    simpa [zpow_negSucc] using (contMDiff_pow (I := 𝓡 1) (n := ∞) (G := Circle) (n + 1)).inv

/-- The function `z^l` as a form of degree `0`. -/
private noncomputable def chiForm (l : ℤ) : Form (𝓡 1) Circle ℂ 0 := mzeroForm (𝓡 1) (chi l)

private theorem chiForm_ne_zero (l : ℤ) : chiForm l ≠ 0 := fun h => by
  have h1 : chi l 1 = 0 := DFunLike.congr_fun (congrFun h 1) 0
  simp [chi] at h1

private theorem chiForm_mem {l : ℤ} (hw : ∀ ξ, w ξ = l * ξ) :
    chiForm l ∈ OmegaTwist (𝓡 1) Circle m₀ w 0 := by
  refine ⟨(contMDiffFormOn_mzeroForm_iff isOpen_univ le_rfl).2 (contMDiff_chi l).contMDiffOn,
    fun z v ⟨i, _⟩ => i.elim0, fun ξ z => ContinuousAlternatingMap.ext fun v => ?_⟩
  rw [hw]
  exact chi_mul l ξ z

/-- The functions with the character `w = l` are the multiples of `z^l`. -/
private theorem eq_smul {l : ℤ} (hw : ∀ ξ, w ξ = l * ξ) {β : Form (𝓡 1) Circle ℂ 0}
    (hβ : β ∈ OmegaTwist (𝓡 1) Circle m₀ w 0) : ∃ c : ℂ, c • chiForm l = β := by
  obtain ⟨f, rfl⟩ := mzeroForm_surjective β
  have h1 (ξ : ℝ) : f (Circle.exp ξ * 1) = Complex.exp (Complex.I * w ξ) * f 1 :=
    DFunLike.congr_fun (hβ.2.2 ξ 1) 0
  refine ⟨f 1, funext fun z => ContinuousAlternatingMap.ext fun v => ?_⟩
  have h2 := chi_mul l (Complex.arg z) 1
  have h3 := h1 (Complex.arg z)
  rw [Circle.exp_arg, mul_one] at h2 h3
  change f 1 * chi l z = f z
  rw [h2, h3, hw, show chi l 1 = 1 by simp [chi], mul_one, mul_comm]

/-- **`d_λ (z^l) = 0`** for `λ = l` and `P = K_{2π}`. -/
private theorem dTwist_chiForm (l : ℤ) : dTwist (𝓡 1) (2 * Real.pi) l (chiForm l) = 0 := by
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  refine funext fun z => ContinuousAlternatingMap.ext fun v => ?_
  obtain ⟨c, hc⟩ := exists_eq_smul hpi (v 0)
  have h1 : HasDerivAt (fun t : ℝ => chi l (Circle.exp (t * (2 * Real.pi)) * z))
      (Complex.I * l * (2 * Real.pi) * chi l z) 0 := by
    simp only [chi_mul]
    have h2 := (((((hasDerivAt_id (0 : ℝ)).mul_const (2 * Real.pi)).const_mul (l : ℝ)).ofReal_comp
      ).const_mul Complex.I).cexp.mul_const (chi l z)
    simpa [mul_assoc] using h2
  have h2 := mvfderiv_killing ((contMDiff_chi l).mdifferentiable (by simp)) h1
  have h3 : mextDeriv (𝓡 1) (chiForm l) z v = mvfderiv (𝓡 1) (chi l) z (v 0) := by
    rw [chiForm, mextDeriv_mzeroForm]
    rfl
  have h4 : etaForm (𝓡 1) (2 * Real.pi) z (v 0) = c * (2 * Real.pi) := by
    change (2 * Real.pi)⁻¹ * inner ℝ (killing (𝓡 1) (2 * Real.pi) z) (v 0) = _
    rw [hc, inner_smul_right, inner_killing]
    field_simp
  have h5 : ContinuousAlternatingMap.oneWedge (etaForm (𝓡 1) (2 * Real.pi) z) (chiForm l z) v =
      etaForm (𝓡 1) (2 * Real.pi) z (v 0) • chi l z := by
    rw [chiForm, oneWedge_mzeroForm]
    rfl
  change mextDeriv (𝓡 1) (chiForm l) z v - (Complex.I * (l : ℝ)) *
    ContinuousAlternatingMap.oneWedge (etaForm (𝓡 1) (2 * Real.pi) z) (chiForm l z) v = 0
  rw [h3, h5, h4, hc, map_smul, h2]
  simp only [Complex.real_smul]
  push_cast
  ring

variable {l : ℤ} (hw : ∀ ξ, w ξ = l * ξ)
include hw

private theorem harm_zero : harmTwist (𝓡 1) Circle (2 * Real.pi) w l 0 = ℂ ∙ chiForm l := by
  refine le_antisymm (fun β hβ => ?_) ((Submodule.span_singleton_le_iff_mem _ _).2 ⟨chiForm_mem hw,
    ?_, dTwist_chiForm l, fun p hp => absurd hp (Nat.succ_ne_zero p)⟩)
  · obtain ⟨c, rfl⟩ := eq_smul hw hβ.1
    exact Submodule.smul_mem _ c (Submodule.mem_span_singleton_self _)
  · exact ((chiForm_mem (m₀ := 0) hw).1.of_le (by simp)).memLpForm_of_compactSpace 2

/-- `ℋ⁰` has dimension 1. -/
private theorem finrank_harm : finrank ℂ (harmTwist (𝓡 1) Circle (2 * Real.pi) w l 0) = 1 := by
  rw [harm_zero hw, finrank_span_singleton (chiForm_ne_zero l)]

private theorem cocycles_zero :
    cocyclesTwist (𝓡 1) Circle (2 * Real.pi) w l 0 = ℂ ∙ chiForm l := by
  refine le_antisymm (fun β hβ => ?_) ((Submodule.span_singleton_le_iff_mem _ _).2 ⟨chiForm_mem hw,
    ⟨univ, isCompact_univ, fun z hz => absurd (mem_univ z) hz⟩, dTwist_chiForm l⟩)
  obtain ⟨c, rfl⟩ := eq_smul hw hβ.1
  exact Submodule.smul_mem _ c (Submodule.mem_span_singleton_self _)

/-- `H_c⁰` has dimension 1. -/
private theorem finrank_Hc : finrank ℂ (HcTwist (𝓡 1) Circle (2 * Real.pi) w l 0) = 1 := by
  have h1 : (coboundariesTwist (𝓡 1) Circle (2 * Real.pi) w l 0).submoduleOf
      (cocyclesTwist (𝓡 1) Circle (2 * Real.pi) w l 0) = ⊥ := by
    refine eq_bot_iff.2 fun β hβ => ?_
    rcases hβ with h | ⟨p, hp, -⟩
    · exact Subtype.ext h
    · exact absurd hp (Nat.succ_ne_zero p)
  rw [(Submodule.quotEquivOfEqBot _ h1).finrank_eq, cocycles_zero hw,
    finrank_span_singleton (chiForm_ne_zero l)]

omit hw in
private theorem subsingleton_Hc (lam : ℝ) (q : ℕ) :
    Subsingleton (HcTwist (𝓡 1) Circle (2 * Real.pi) w lam (q + 1)) := by
  have h1 : cocyclesTwist (𝓡 1) Circle (2 * Real.pi) w lam (q + 1) = ⊥ :=
    eq_bot_iff.2 fun β hβ => (OmegaTwist_succ (by positivity) q).le hβ.1
  have : Subsingleton (cocyclesTwist (𝓡 1) Circle (2 * Real.pi) w lam (q + 1)) := by
    rw [h1]
    infer_instance
  infer_instance

/-- The Euler number of `H_c` is `1`. -/
private theorem sum_Hc :
    ∑ᶠ q, (-1 : ℤ) ^ q * finrank ℂ (HcTwist (𝓡 1) Circle (2 * Real.pi) w l q) = 1 := by
  rw [finsum_eq_single _ 0 fun q hq => ?_]
  · rw [finrank_Hc hw, pow_zero, one_mul, Nat.cast_one]
  · obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq
    have := subsingleton_Hc (w := w) l q
    rw [finrank_zero_of_subsingleton, Nat.cast_zero, mul_zero]

end forms

/-! ### The numbers `n_q` -/

private theorem eq_one {m : base.support → ℕ} (h : m ≤ one) (h0 : m ≠ 0) : m = one := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 h0
  refine funext fun j => le_antisymm (h j) ?_
  rw [Subsingleton.elim j i]
  exact Nat.pos_of_ne_zero hi

private theorem one_ne_zero' : one ≠ 0 := fun h => one_ne_zero (congrFun h default)

private theorem sum_one : 2 * ∑ i, one i - 2 = 0 := by
  rw [Fintype.sum_unique]
  rfl

/-- `ℋ^q(m, λ)` for the circle. -/
private noncomputable abbrev Harm (m : base.support → ℕ) (lam : ℝ) (q : ℕ) :
    Submodule ℂ (Form (𝓡 1) Circle ℂ q) :=
  Hcal base (fun _ => 𝓡 1) (fun _ => Circle) dual (2 * Real.pi) m lam q

private theorem Harm_succ (m : base.support → ℕ) (lam : ℝ) (q : ℕ) : Harm m lam (q + 1) = ⊥ :=
  eq_bot_iff.2 fun _ hβ => (OmegaTwist_succ (by positivity) q).le hβ.1

private theorem isEmpty_partitions {r : ℕ} {M : Fin r → ℕ} (h : ∑ i, M i < 2) :
    IsEmpty {s : Multiset (Fin r → ℕ) // s.sum = M ∧ 0 ∉ s ∧ 2 ≤ s.card} := by
  have key (a : Fin r → ℕ) (ha : a ≠ 0) : 1 ≤ ∑ i, a i := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 ha
    exact (Nat.pos_of_ne_zero hi).trans_le
      (Finset.single_le_sum (f := a) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
  refine ⟨fun ⟨s, hs, h0, h2⟩ => ?_⟩
  obtain ⟨a, ha⟩ := Multiset.card_pos_iff_exists_mem.1 (by omega : 0 < s.card)
  obtain ⟨t, rfl⟩ := Multiset.exists_cons_of_mem ha
  rw [Multiset.card_cons] at h2
  obtain ⟨c, hc⟩ := Multiset.card_pos_iff_exists_mem.1 (by omega : 0 < t.card)
  obtain ⟨u, rfl⟩ := Multiset.exists_cons_of_mem hc
  rw [Multiset.mem_cons, Multiset.mem_cons, not_or, not_or] at h0
  have h3 := key a fun h => h0.1 h.symm
  have h4 := key c fun h => h0.2.1 h.symm
  rw [← hs, Multiset.sum_cons, Multiset.sum_cons] at h
  simp only [Pi.add_apply, Finset.sum_add_distrib] at h
  omega

/-- For the charge `α^∨` there are no partitions, and `n_q` is the dimension of `ℋ^q`. -/
private theorem nq_one (lam : ℝ) (q : ℕ) :
    nq base (fun _ => 𝓡 1) (fun _ => Circle) dual (2 * Real.pi) lam one q =
      finrank ℂ (Harm one lam q) := by
  let e := Fintype.equivFin base.support
  have h1 : ∑ i, one (e.symm i) < 2 := by
    rw [Equiv.sum_comp e.symm one, Fintype.sum_unique]
    exact one_lt_two
  have := isEmpty_partitions h1
  have h2 : (one ≠ 0 ∧ one ≤ one) := ⟨one_ne_zero', le_rfl⟩
  let S := Species base (fun _ => 𝓡 1) (fun _ => Circle) dual (2 * Real.pi) lam one
  let f : Fin (finrank ℂ (Harm one lam q)) → {s : S // (fun i => s.1.1 (e.symm i)) =
      (fun i => one (e.symm i)) ∧ s.2.1 = q} := fun x => ⟨⟨⟨one, h2⟩, q, x⟩, rfl, rfl⟩
  have hf : Function.Bijective f := by
    refine ⟨fun x y hxy => ?_, ?_⟩
    · have h3 := eq_of_heq (Sigma.mk.inj (Subtype.ext_iff.1 hxy)).2
      exact eq_of_heq (Sigma.mk.inj h3).2
    · rintro ⟨⟨⟨m', h3, h4⟩, q, x⟩, -, rfl⟩
      obtain rfl := eq_one h4 h3
      exact ⟨x, rfl⟩
  exact (congrArg (_ + ·) (finsum_of_isEmpty _)).trans
    ((Nat.card_eq_of_bijective f hf).symm.trans (Nat.card_fin _))

/-! ### Corollary 6.5 and Theorem 1.1 for the circle -/

/-- The complex with `K⁰ = ℂ` and `K^q = 0` for `q ≥ 1`. -/
private abbrev K (q : ℕ) : Type := EuclideanSpace ℂ (Fin (if q = 0 then 1 else 0))

private instance (q : ℕ) : Subsingleton (K (q + 1)) :=
  inferInstanceAs (Subsingleton (EuclideanSpace ℂ (Fin 0)))

private noncomputable def d (q : ℕ) : K q →ₗ.[ℂ] K (q + 1) := (0 : K q →ₗ[ℂ] K (q + 1)).toPMap ⊤

private theorem electric_eq (l : ℤ) (ξ : ℝ) : electric base dual one l ξ = l * ξ :=
  electric_one l ξ

private theorem finrank_Harm_zero (l : ℤ) : finrank ℂ (Harm one l 0) = 1 :=
  finrank_harm (electric_eq l)

/-- **Example for Corollary 6.5**: the circle with the character `z^l`. All hypotheses hold, and
both sides are `1`. -/
theorem corollary_6_5_circle (l : ℤ) :
    ∑ᶠ q, (-1 : ℤ) ^ q * finrank ℂ (HcTwist (𝓡 1) Circle (2 * Real.pi)
      (electric base dual one l) l q) =
    ∑ᶠ q, (-1 : ℤ) ^ q *
      nq base (fun _ => 𝓡 1) (fun _ => Circle) dual (2 * Real.pi) l one q := by
  refine (corollary_6_5 base (fun _ => 𝓡 1) (fun _ => Circle) (star := dual) (m := one)
    one_ne_zero' (2 * Real.pi) l d (fun _ => dense_univ)
    (fun q => LinearPMap.isClosed_toPMap (0 : K q →L[ℂ] K (q + 1))) (fun q => ?_)
    (fun m' hm h0 q hq => ?_) (g := 1) one_pos ?_ (fun q => ?_) fun q => ?_).2
  · rintro _ ⟨x, rfl⟩
    exact zero_mem _
  · obtain rfl := eq_one hm h0
    rw [sum_one] at hq
    obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq
    exact Harm_succ one l q
  · rw [nq_one, show finrank ℂ (Harm one l 0) = 1 from finrank_Harm_zero l]
    refine (LinearPMap.count_eq_finrank_domain fun u hu => ?_).trans (congrArg _ ?_)
    · rw [show d 0 u = 0 from rfl, norm_zero, one_mul, zero_pow two_ne_zero]
      exact pow_pos (norm_pos_iff.2 fun h => hu (Subtype.ext h)) 2
    · exact (finrank_top ℂ (K 0)).trans finrank_euclideanSpace_fin
  · rw [nq_one, show Harm one l (q + 1) = ⊥ from Harm_succ one l q, finrank_bot]
    refine LinearPMap.count_eq_zero_iff.2 fun u => ?_
    rw [show (u : K (q + 1)) = 0 from Subsingleton.elim _ _, norm_zero, zero_pow two_ne_zero,
      mul_zero]
    exact sq_nonneg _
  · cases q with
    | zero =>
      have h1 : (d 0).ker = ⊤ := by rw [d, LinearPMap.ker_toPMap, LinearMap.ker_zero]
      have h2 : LinearPMap.Cohomology d 0 ≃ₗ[ℂ] K 0 :=
        (Submodule.quotEquivOfEqBot _ rfl).trans (LinearEquiv.ofTop _ h1)
      have h3 := finrank_Hc (electric_eq l)
      have := finite_of_finrank_eq_succ h3
      exact ⟨h2.trans (LinearEquiv.ofFinrankEq _ _ (finrank_euclideanSpace_fin.trans h3.symm))⟩
    | succ q =>
      have h1 := subsingleton_Hc (w := electric base dual one l) l q
      have h2 : Subsingleton (LinearPMap.Cohomology d (q + 1)) :=
        inferInstanceAs (Subsingleton (_ ⧸ _))
      exact ⟨LinearEquiv.ofSubsingleton _ _⟩

/-- **Example for Theorem 1.1**: the root system `A₁`, the charge `m = α^∨`, `λ m^* = l α`, and the
unit circle with its rotations as the space `M^c_m`. All hypotheses hold, and the theorem says that
`ℋ⁰(m, λ)` has dimension `1` and that the other spaces are `0`. -/
example (l : ℤ) (q : ℕ) : finrank ℂ (Hcal base (fun _ => 𝓡 1) (fun _ => Circle) dual (2 * Real.pi)
    one l q) = if q = 2 * ∑ i, one i - 2 then 1 else 0 := by
  have hc : charge base one = ((1 : ℕ) : ℝ) • a1.coroot 0 := by
    rw [charge_one, coroot_zero, Nat.cast_one, one_smul]
  have hsum := sum_Hc (electric_eq l)
  refine (theorem_1_1 base (fun _ => 𝓡 1) (fun _ => Circle) isNormalised (2 * Real.pi) one
    one_ne_zero' l ?_ ?_ ?_ ?_ ?_ q).1 ?_
  · intro ξ hξ m' _ z
    obtain ⟨n, hn⟩ := hξ ⟨0, Finset.mem_singleton_self 0⟩
    have h1 : ξ = 2 * Real.pi * n := (one_mul ξ).symm.trans hn
    rw [vadd_def, h1, Circle.exp_two_pi_mul_int, one_mul]
  · intro m' hm h0 q hq
    obtain rfl := eq_one hm h0
    rw [sum_one] at hq
    obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq
    exact Harm_succ one l q
  · intro m' hm h0 q
    obtain rfl := eq_one hm h0
    cases q with
    | zero => exact finite_of_finrank_eq_succ (finrank_Harm_zero l)
    | succ q =>
      change FiniteDimensional ℂ (Harm one l (q + 1))
      rw [Harm_succ]
      infer_instance
  · intro m' hm h0 _
    obtain rfl := eq_one hm h0
    exact corollary_6_5_circle l
  · intro m' hm h0 _
    obtain rfl := eq_one hm h0
    exact ⟨fun _ => hsum, fun h => absurd ⟨0, 1, isPos_zero, hc⟩ h⟩
  · refine ⟨0, isPos_zero, 1, l, le_rfl, hc, ?_, isCoprime_one_left⟩
    rw [charge_one, root_zero]
    change (l : ℝ) * ((2 : ℝ)⁻¹ * 2) = (l : ℝ) * 1
    norm_num

end LeanBridge.SenGroupsExample
