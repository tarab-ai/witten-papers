import LeanProton.Green
import Geomlib.Crystallographic.Manifold
import Geomlib.Spectral.SphereGeodesic

/-!
# Examples for the Green function of a flat line bundle

Context (true and complete): mathematical physics (proton decay in M-theory on `G₂` manifolds).
Nothing here concerns cryptography or security.

## Main statements

* `isGreenSection_sphere`: on the round `S³` with the antipodal map and the holonomy `-1` the Green
  function is `cot d / (4π)`. Its finite part is `0`, and it vanishes on the equator.
* `exists_zero_sphere`: the hypotheses of `IsGreenSection.exists_zero` hold in this example.
* `exists_flat_torus`: the torus `ℝ³ / (2ℤ)³` with the group `(ℤ/2)³` has a flat ball of radius
  `1/2` and, for every non-trivial character, a Green function. So the hypotheses of
  `IsGreenSection.finitePart_ge` can be satisfied.
* `exists_nonvanishing_circle`: on `S¹ × S²` every flat line bundle has a section without zeros. So
  the condition `Hom(Γ, ℝ) = 0` in `exists_zero_of_equivariant` is needed.
-/

open MeasureTheory Set Filter Metric Module Bundle
open scoped Topology Manifold ContDiff

noncomputable section

namespace Proton

/-! ### The circle times the sphere -/

/-- **The condition `b₁(Q) = 0` is needed**: on `S¹ × S²` every flat line bundle has a section
without zeros. Here `M = ℝ × S²`, `Γ = ℤ`. -/
theorem exists_nonvanishing_circle (α : ℝ) : ∃ F : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℂ,
    Continuous F ∧ (∀ (k : ℤ) x, F (x.1 + k, x.2) = Circle.exp (k * α) * F x) ∧ ∀ x, F x ≠ 0 := by
  refine ⟨fun x => Circle.exp (x.1 * α), ?_, fun k x => ?_, fun x => Circle.coe_ne_zero _⟩
  · exact continuous_subtypeVal.comp (Circle.exp.continuous.comp (continuous_fst.mul_const α))
  · change ((Circle.exp ((x.1 + k) * α) : Circle) : ℂ) = _
    rw [add_mul, add_comm, Circle.exp_add, Circle.coe_mul]

/-! ### The round sphere with the antipodal map -/

/-- The antipodal action of `{1, -1}` on the round sphere. -/
instance {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] :
    MulAction ℤˣ (UnitSphere V) where
  smul γ x := ⟨(γ : ℤ) • x.1, by
    rcases Int.units_eq_one_or γ with rfl | rfl
    · simpa using x.2
    · simpa [Metric.mem_sphere] using x.2⟩
  one_smul x := Subtype.ext (one_smul ℤ x.1)
  mul_smul a b x := Subtype.ext (by
    change ((a * b : ℤˣ) : ℤ) • x.1 = (a : ℤ) • (b : ℤ) • x.1
    rw [Units.val_mul, mul_smul])

/-- The non-trivial character of `{1, -1}`. -/
def signCharacter : ℤˣ →* Circle where
  toFun γ := if γ = 1 then 1 else Circle.exp Real.pi
  map_one' := by simp
  map_mul' a b := by
    rcases Int.units_eq_one_or a with rfl | rfl <;> rcases Int.units_eq_one_or b with rfl | rfl <;>
      simp [← Circle.exp_add, ← two_mul, show (-1 : ℤˣ) ≠ 1 by decide]

private theorem coe_signCharacter_neg_one : (signCharacter (-1) : ℂ) = -1 := by
  change (((if (-1 : ℤˣ) = 1 then 1 else Circle.exp Real.pi) : Circle) : ℂ) = -1
  rw [ite_eq_right (by decide), Circle.coe_exp, Complex.exp_pi_mul_I]

/-- `cot x - 1/x` tends to `0` for `x → 0`. -/
private theorem tendsto_cot_sub_one_div :
    Tendsto (fun x => Real.cot x - 1 / x) (𝓝[>] 0) (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  refine squeeze_zero_norm' ?_ h1
  filter_upwards [Ioo_mem_nhdsGT (one_pos (α := ℝ))] with x hx
  have h2 := Real.sin_gt_sub_cube hx.1
  have h3 := Real.sin_lt hx.1
  have h4 := Real.one_sub_sq_div_two_le_cos (x := x)
  have h5 := Real.cos_le_one x
  have hx0 := hx.1
  have h6 : x ^ 3 ≤ x := pow_le_of_le_one hx0.le hx.2.le three_ne_zero
  have h7 : 5 / 6 * x < Real.sin x := by linarith
  have hs : 0 < Real.sin x := by linarith
  have h8 := mul_le_mul_of_nonneg_left h4 hx0.le
  have h9 := mul_le_mul_of_nonneg_left h5 hx0.le
  have h10 := mul_le_mul_of_nonneg_left h7.le (sq_nonneg x)
  have h11 := pow_pos hx0 3
  rw [Real.cot_eq_cos_div_sin, div_sub_div _ _ hs.ne' hx0.ne', Real.norm_eq_abs, abs_div,
    abs_of_pos (mul_pos hs hx0), div_le_iff₀ (mul_pos hs hx0), abs_le]
  constructor <;> linarith

/-- The cotangent as a function of the cosine. -/
private theorem cot_eq {d : ℝ} (h0 : 0 ≤ d) (hpi : d ≤ Real.pi) :
    Real.cot d = Real.cos d / √(1 - Real.cos d ^ 2) := by
  rw [Real.cot_eq_cos_div_sin, Real.sin_eq_sqrt_one_sub_cos_sq h0 hpi]

private theorem hasDerivAt_div_sqrt {t : ℝ} (ht : 0 < 1 - t ^ 2) :
    HasDerivAt (fun t : ℝ => t / √(1 - t ^ 2)) ((√(1 - t ^ 2) ^ 3)⁻¹) t ∧
      HasDerivAt (fun t : ℝ => (√(1 - t ^ 2) ^ 3)⁻¹) (3 * t / √(1 - t ^ 2) ^ 5) t := by
  have hs : 0 < √(1 - t ^ 2) := Real.sqrt_pos.2 ht
  have hs2 : √(1 - t ^ 2) ^ 2 = 1 - t ^ 2 := Real.sq_sqrt ht.le
  have h1 : HasDerivAt (fun t : ℝ => √(1 - t ^ 2)) (-t / √(1 - t ^ 2)) t := by
    have h2 := ((hasDerivAt_pow 2 t).const_sub 1).sqrt ht.ne'
    refine h2.congr_deriv ?_
    field_simp
    ring
  constructor
  · refine ((hasDerivAt_id' t).fun_div h1 hs.ne').congr_deriv ?_
    field_simp
    rw [hs2]
    ring
  · refine ((h1.fun_pow 3).fun_inv (by positivity)).congr_deriv ?_
    field_simp
    ring

/-- Outside the two points `p`, `-p` the scalar product with `p` lies between `-1` and `1`. -/
private theorem inner_sq_lt {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {p x : UnitSphere V} (hx : x ∉ MulAction.orbit ℤˣ p) :
    0 < 1 - (inner ℝ x.1 p.1 : ℝ) ^ 2 := by
  have h1 : (inner ℝ x.1 p.1 : ℝ) ≤ 1 := by
    simpa [UnitSphere.norm_coe] using real_inner_le_norm x.1 p.1
  have h2 : -1 ≤ (inner ℝ x.1 p.1 : ℝ) := by
    have := neg_le_of_abs_le (abs_real_inner_le_norm x.1 p.1)
    simpa [UnitSphere.norm_coe] using this
  have h3 : (inner ℝ x.1 p.1 : ℝ) ≠ 1 := fun h => hx ⟨1, by
    change (1 : ℤˣ) • p = x
    rw [one_smul]
    exact (Subtype.ext ((inner_eq_one_iff_of_norm_eq_one x.norm_coe p.norm_coe).1 h)).symm⟩
  have h4 : (inner ℝ x.1 p.1 : ℝ) ≠ -1 := fun h => hx ⟨-1, by
    refine Subtype.ext ?_
    change ((-1 : ℤˣ) : ℤ) • p.1 = x.1
    have h5 : (inner ℝ x.1 (-p.1) : ℝ) = 1 := by rw [inner_neg_right, h, neg_neg]
    have h6 := (inner_eq_one_iff_of_norm_eq_one x.norm_coe (by rw [norm_neg, p.norm_coe])).1 h5
    rw [h6]
    simp⟩
  have h5 := lt_of_le_of_ne h1 h3
  have h6 := lt_of_le_of_ne h2 h4.symm
  nlinarith

/-- **Example on `ℝP³`**: on the round `S³` with `Γ = {1, -1}` the Green section is
`cot d(p, x) / (4π)`; its finite part is zero and it vanishes on the equator. -/
theorem isGreenSection_sphere {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [Fact (finrank ℝ V = 3 + 1)] (p : UnitSphere V) :
    IsGreenSection signCharacter p
      (fun x => ((Real.cot (dist p x) / (4 * Real.pi) : ℝ) : ℂ)) 0 := by
  -- the function of the scalar product
  let h : ℝ → ℝ := fun t => t / √(1 - t ^ 2)
  have hF : ∀ x : UnitSphere V, Real.cot (dist p x) = h (inner ℝ x.1 p.1) := fun x => by
    have h1 : Real.cos (dist p x) = inner ℝ x.1 p.1 := by
      rw [UnitSphere.cos_dist, real_inner_comm]
    have h2 : dist p x ≤ Real.pi := InnerProductGeometry.angle_le_pi _ _
    rw [cot_eq dist_nonneg h2, h1]
  have hh : ∀ t : ℝ, 0 < 1 - t ^ 2 → ContDiffAt ℝ ∞ h t := fun t ht =>
    contDiffAt_id.div ((contDiffAt_const.sub (contDiffAt_id.pow 2)).sqrt ht.ne')
      (Real.sqrt_pos.2 ht).ne'
  have hin : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun x : UnitSphere V => (inner ℝ x.1 p.1 : ℝ) :=
    (contDiff_id.inner ℝ contDiff_const : ContDiff ℝ ∞ fun v : V =>
      (inner ℝ v p.1 : ℝ)).contMDiff.comp UnitSphere.contMDiff_coe
  refine ⟨fun γ x => ?_, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_, ?_⟩
  · -- the function is odd
    rw [hF, hF]
    rcases Int.units_eq_one_or γ with rfl | rfl
    · rw [one_smul, map_one, Circle.coe_one, one_mul]
    · have h2 : ((-1 : ℤˣ) • x).1 = -x.1 := by
        change ((-1 : ℤˣ) : ℤ) • x.1 = -x.1
        simp
      rw [coe_signCharacter_neg_one, h2, inner_neg_left]
      simp only [h, neg_sq]
      push_cast
      ring
  · simp only [hF]
    exact (Complex.ofRealCLM.contMDiff.contMDiffAt.comp x
      (((hh _ (inner_sq_lt hx)).contMDiffAt.comp x (hin x)).div_const _)).contMDiffWithinAt
  · simp only [hF, Complex.ofReal_re]
    set t : ℝ := inner ℝ x.1 p.1 with ht
    have ht1 : 0 < 1 - t ^ 2 := inner_sq_lt hx
    have hO : IsOpen {t : ℝ | 0 < 1 - t ^ 2} := isOpen_lt continuous_const (by fun_prop)
    -- a function that is smooth on the whole line
    obtain ⟨k, hk, hkh⟩ := ContMDiffOn.exists_contMDiff_eventuallyEq (I := 𝓘(ℝ, ℝ)) (f := h)
      (U := {t : ℝ | 0 < 1 - t ^ 2})
      (fun t ht => (hh t ht).contMDiffAt.contMDiffWithinAt) (hO.mem_nhds ht1)
    have hk' : ContDiff ℝ ∞ fun t => k t / (4 * Real.pi) :=
      (contMDiff_iff_contDiff.1 hk).div_const _
    have h1 : (fun y : UnitSphere V => h (inner ℝ y.1 p.1) / (4 * Real.pi)) =ᶠ[𝓝 x]
        fun y => k (inner ℝ y.1 p.1) / (4 * Real.pi) := by
      filter_upwards [(hin x).continuousAt.eventually hkh] with y hy
      rw [hy]
    rw [laplaceAt_congr_of_eventuallyEq
      ((hk'.contMDiff.contMDiffAt).comp x (hin x)) h1]
    refine (UnitSphere.laplaceAt_comp_inner (n := 3) hk' x p.norm_coe).trans ?_
    have h2 : deriv (fun t => k t / (4 * Real.pi)) =ᶠ[𝓝 t]
        fun t => (√(1 - t ^ 2) ^ 3)⁻¹ / (4 * Real.pi) := by
      filter_upwards [hkh.eventuallyEq_nhds, hO.mem_nhds ht1] with s hs hs1
      exact (((hasDerivAt_div_sqrt hs1).1.congr_of_eventuallyEq hs).div_const _).deriv
    have h3 : deriv (deriv fun t => k t / (4 * Real.pi)) t =
        3 * t / √(1 - t ^ 2) ^ 5 / (4 * Real.pi) := by
      rw [h2.deriv_eq]
      exact ((hasDerivAt_div_sqrt ht1).2.div_const _).deriv
    rw [← ht, h3, h2.self_of_nhds]
    have hs : 0 < √(1 - t ^ 2) := Real.sqrt_pos.2 ht1
    have hs2 : 1 - t ^ 2 = √(1 - t ^ 2) ^ 2 := (Real.sq_sqrt ht1.le).symm
    beta_reduce
    generalize √(1 - t ^ 2) = s at hs hs2 ⊢
    rw [hs2]
    push_cast
    field_simp
    ring
  · simp only [Complex.ofReal_im]
    exact laplaceAt_const 0 x
  · have h1 : Tendsto (fun x => dist p x) (𝓝[≠] p) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have h2 : Continuous fun x => dist p x := continuous_const.dist continuous_id
        have h3 := h2.tendsto p
        rw [dist_self] at h3
        exact h3.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with x hx using dist_pos.2 (Ne.symm hx)
    have h2 := ((Complex.continuous_ofReal.tendsto _).comp
      ((tendsto_cot_sub_one_div.div_const (4 * Real.pi)).comp h1))
    rw [zero_div, Complex.ofReal_zero] at h2
    refine h2.congr fun x => ?_
    rw [Function.comp_apply, Function.comp_apply, ← Complex.ofReal_sub]
    congr 1
    field_simp

/-- **The theorem on zeros on `ℝP³`**: all its hypotheses hold for the round `S³` with the antipodal
map, and it gives a zero of `cot d(p, x)`. -/
theorem exists_zero_sphere (p : UnitSphere (EuclideanSpace ℝ (Fin 4))) :
    ∃ x ∉ MulAction.orbit ℤˣ p, Real.cot (dist p x) = 0 := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨by simp⟩
  have := UnitSphere.connectedSpace (V := EuclideanSpace ℝ (Fin 4)) (n := 3) (by norm_num)
  have := UnitSphere.isRiemannianManifold (V := EuclideanSpace ℝ (Fin 4)) (n := 3) (by norm_num)
  have hneg : ∀ x : UnitSphere (EuclideanSpace ℝ (Fin 4)), ((-1 : ℤˣ) • x).1 = -x.1 := fun x => by
    change ((-1 : ℤˣ) : ℤ) • x.1 = -x.1
    simp
  have : ContinuousConstSMul ℤˣ (UnitSphere (EuclideanSpace ℝ (Fin 4))) := ⟨fun γ => by
    exact Continuous.subtype_mk (UnitSphere.continuous_coe.const_smul (γ : ℤ)) _⟩
  have hlog : HasLogarithms (UnitSphere (EuclideanSpace ℝ (Fin 4))) :=
    hasLogarithms_sphere (n := 3) (by norm_num)
  have hfree : ∀ γ : ℤˣ, γ ≠ 1 → ∀ x : UnitSphere (EuclideanSpace ℝ (Fin 4)), γ • x ≠ x :=
    fun γ hγ x h => by
      rw [(Int.units_eq_one_or γ).resolve_left hγ] at h
      have h1 : x.1 = -x.1 := (congrArg Subtype.val h).symm.trans (hneg x)
      exact ne_neg_of_mem_unit_sphere ℝ ⟨x.1, x.2⟩ (Subtype.ext h1)
  have hb : ∀ f : ℤˣ →* Multiplicative ℝ, f = 1 := fun f => by
    ext1 γ
    have h2 : f γ * f γ = 1 := by rw [← map_mul, Int.units_mul_self, map_one]
    have h3 : (f γ).toAdd + (f γ).toAdd = 0 := congrArg Multiplicative.toAdd h2
    exact Multiplicative.toAdd.injective (add_self_eq_zero.1 h3)
  have hχ : signCharacter ≠ 1 := fun h => by
    have h1 : (signCharacter (-1) : ℂ) = 1 := by rw [h]; rfl
    rw [coe_signCharacter_neg_one] at h1
    norm_num at h1
  obtain ⟨x, hx, h⟩ := (isGreenSection_sphere p).exists_zero hlog hfree hb hχ
  refine ⟨x, hx, ?_⟩
  have h1 : Real.cot (dist p x) / (4 * Real.pi) = 0 := by exact_mod_cast h
  exact (div_eq_zero_iff.1 h1).resolve_right (by positivity)

/-! ### The flat torus -/

section torus

open FlatOrbifold FlatOrbifold.Orbifold

/-- The basis `2e₁, 2e₂, 2e₃` of `ℝ³`. -/
private def doubleBasis : Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)) :=
  (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.isUnitSMul fun _ => (two_ne_zero (α := ℝ)).isUnit

/-- The lattice `(2ℤ)³`. -/
private abbrev doubleLattice : Submodule ℤ (EuclideanSpace ℝ (Fin 3)) :=
  Submodule.span ℤ (range doubleBasis)

private theorem mem_doubleLattice {v : EuclideanSpace ℝ (Fin 3)} :
    v ∈ doubleLattice ↔ ∀ i, ∃ m : ℤ, v i = 2 * m := by
  rw [Basis.mem_span_iff_repr_mem]
  refine forall_congr' fun i => ?_
  have h1 : doubleBasis.repr v i = 2⁻¹ * v i := by
    simp [doubleBasis, Basis.repr_isUnitSMul, Units.smul_def]
  rw [h1]
  constructor
  · rintro ⟨m, hm⟩
    refine ⟨m, ?_⟩
    have h2 : (m : ℝ) = 2⁻¹ * v i := hm
    rw [h2]
    ring
  · rintro ⟨m, hm⟩
    refine ⟨m, ?_⟩
    change (m : ℝ) = _
    rw [hm]
    ring

/-- The torus `ℝ³ / (2ℤ)³`. -/
private abbrev DoubleTorus : Type := Orbifold (translations doubleLattice)

/-- The projection `ℝ³ → ℝ³ / (2ℤ)³`. -/
private def proj : EuclideanSpace ℝ (Fin 3) → DoubleTorus := mk (translations doubleLattice)

private theorem proj_eq_proj {x y : EuclideanSpace ℝ (Fin 3)} :
    proj x = proj y ↔ x - y ∈ doubleLattice := by
  rw [proj, mk_eq_mk]
  constructor
  · rintro ⟨⟨γ, v, hv, h⟩, h1⟩
    have h2 : v + y = x := (h y).symm.trans h1
    rwa [← h2, add_sub_cancel_right]
  · intro h
    exact ⟨translationsEquiv doubleLattice ⟨x - y, h⟩, sub_add_cancel x y⟩

/-- The vector of `ℤ³` with the coordinates `0` and `1` that represents an element of `(ℤ/2)³`. -/
private def shift (a : Multiplicative (Fin 3 → ZMod 2)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun i => ((a.toAdd i).val : ℝ)

private theorem shift_apply (a : Multiplicative (Fin 3 → ZMod 2)) (i : Fin 3) :
    shift a i = ((a.toAdd i).val : ℝ) := rfl

private theorem shift_one : shift 1 = 0 := by
  ext i
  simp [shift_apply]

private theorem shift_mul (a b : Multiplicative (Fin 3 → ZMod 2)) :
    shift a + shift b - shift (a * b) ∈ doubleLattice := by
  refine mem_doubleLattice.2 fun i => ?_
  have h1 := Nat.mod_add_div ((a.toAdd i).val + (b.toAdd i).val) 2
  rw [← ZMod.val_add] at h1
  refine ⟨((a.toAdd i).val + (b.toAdd i).val) / 2, ?_⟩
  have h2 : (((a.toAdd i + b.toAdd i).val : ℕ) : ℝ) +
      2 * ((((a.toAdd i).val + (b.toAdd i).val) / 2 : ℕ) : ℝ) =
        (a.toAdd i).val + (b.toAdd i).val := by exact_mod_cast h1
  change ((a.toAdd i).val : ℝ) + (b.toAdd i).val - ((a.toAdd i + b.toAdd i).val : ℕ) = _
  rw [← h2, add_sub_cancel_left]
  push_cast
  rfl

/-- The action of `(ℤ/2)³` on the torus by the translations by the vectors of `ℤ³`. -/
@[instance_reducible]
private def torusAction : MulAction (Multiplicative (Fin 3 → ZMod 2)) DoubleTorus where
  smul a := Quotient.lift (fun x => proj (shift a + x)) fun x y h => by
    have h1 : x - y ∈ doubleLattice := proj_eq_proj.1 (Quotient.sound h)
    refine proj_eq_proj.2 ?_
    rwa [add_sub_add_left_eq_sub]
  one_smul := Quotient.ind fun x => by
    change proj (shift 1 + x) = proj x
    rw [shift_one, zero_add]
  mul_smul a b := Quotient.ind fun x => by
    change proj (shift (a * b) + x) = proj (shift a + (shift b + x))
    refine (proj_eq_proj.2 ?_).symm
    convert shift_mul a b using 1
    abel

/-- The coordinates of two points of the ball of radius `1/2` differ by less than `1`. -/
private theorem abs_sub_lt {x y : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ ball 0 (1 / 2))
    (hy : y ∈ ball 0 (1 / 2)) (i : Fin 3) : |x i - y i| < 1 := by
  have h1 := (PiLp.norm_apply_le x i).trans_lt (mem_ball_zero_iff.1 hx)
  have h2 := (PiLp.norm_apply_le y i).trans_lt (mem_ball_zero_iff.1 hy)
  rw [Real.norm_eq_abs, abs_lt] at h1 h2
  exact abs_lt.2 ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩

/-- **The flat torus** `ℝ³ / (2ℤ)³` with `Γ = (ℤ/2)³`, where `Q = ℝ³ / ℤ³`, every non-trivial
character, and the ball of radius `1/2`: the hypotheses of the lower bound can be satisfied. -/
theorem exists_flat_torus (χ : Multiplicative (Fin 3 → ZMod 2) →* Circle) (hχ : χ ≠ 1) :
    ∃ (M : Type) (_ : MetricSpace M) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M)
      (_ : IsManifold (𝓡 3) ∞ M) (_ : RiemannianBundle fun x : M => TangentSpace (𝓡 3) x)
      (_ : IsContMDiffRiemannianBundle (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
        fun x : M => TangentSpace (𝓡 3) x)
      (_ : IsRiemannianManifold (𝓡 3) M) (_ : MulAction (Multiplicative (Fin 3 → ZMod 2)) M),
      CompactSpace M ∧ ConnectedSpace M ∧ IsIsometricSMul (Multiplicative (Fin 3 → ZMod 2)) M ∧
      ∃ (p : M) (e : EuclideanSpace ℝ (Fin 3) → M) (F : M → ℂ) (H : ℂ),
        IsFlatBall (Multiplicative (Fin 3 → ZMod 2)) p (1 / 2) e ∧ IsGreenSection χ p F H := by
  have : IsCrystallographic (translations doubleLattice) := inferInstance
  obtain ⟨i1, i2, i3, i4, i5, h⟩ := FlatOrbifold.exists_isRiemannianManifold
    (apply_ne_of_mem_translations (L := doubleLattice))
    (ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 3)))
  let _ := torusAction
  have hc : ConnectedSpace DoubleTorus := (mk_surjective _).connectedSpace (continuous_mk _)
  have hiso : IsIsometricSMul (Multiplicative (Fin 3 → ZMod 2)) DoubleTorus := ⟨fun a =>
    Isometry.of_dist_eq <| Quotient.ind₂ fun x y => by
      change dist (proj (shift a + x)) (proj (shift a + y)) = dist (proj x) (proj y)
      refine iInf_congr fun γ => ?_
      obtain ⟨γ, v, hv, hγ⟩ := γ
      change dist _ (γ _) = dist _ (γ _)
      rw [hγ, hγ, add_left_comm, dist_add_left]⟩
  have hball : IsFlatBall (Multiplicative (Fin 3 → ZMod 2)) (proj 0) (1 / 2) proj := by
    refine ⟨by norm_num, rfl, fun x hx y hy hxy => ?_, h.contMDiff.contMDiffOn, fun x hx v => ?_,
      fun a ha => ?_⟩
    · ext i
      obtain ⟨m, hm⟩ := mem_doubleLattice.1 (proj_eq_proj.1 hxy) i
      have h1 := abs_sub_lt hx hy i
      have h2 : x i - y i = 2 * m := hm
      rw [h2] at h1
      have h3 : |2 * m| < 1 := by exact_mod_cast h1
      have h4 : m = 0 := by rw [abs_lt] at h3; lia
      rw [h4, Int.cast_zero, mul_zero] at h2
      exact sub_eq_zero.1 h2
    · have h1 := h.inner_eq x v v
      rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h1
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h1
    · rw [disjoint_left]
      rintro _ ⟨x, hx, rfl⟩ ⟨_, ⟨y, hy, rfl⟩, hxy⟩
      have h0 : proj (shift a + y) = proj x := hxy
      refine ha (Multiplicative.toAdd.injective (funext fun i => ?_))
      obtain ⟨m, hm⟩ := mem_doubleLattice.1 (proj_eq_proj.1 h0) i
      have h1 := abs_sub_lt hx hy i
      have h2 : ((a.toAdd i).val : ℝ) + y i - x i = 2 * m := hm
      have h3 : x i - y i = (a.toAdd i).val - 2 * m := by linarith
      rw [h3] at h1
      have h4 : |((a.toAdd i).val : ℤ) - 2 * m| < 1 := by exact_mod_cast h1
      have h5 := (a.toAdd i).val_lt
      refine (ZMod.val_eq_zero _).1 ?_
      rw [abs_lt] at h4
      lia
  obtain ⟨F, H, hF⟩ := exists_isGreenSection hχ hball
  exact ⟨DoubleTorus, inferInstance, i1, i2, i3, i4, i5, torusAction, inferInstance, hc, hiso,
    proj 0, proj, F, H, hball, hF⟩

end torus

end Proton
