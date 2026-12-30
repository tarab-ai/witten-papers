/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Operators.AdjointCompSelf
import Mathlib.Analysis.InnerProductSpace.Completion

/-!
# Closed semibounded forms and their operators

## Main definitions

* `SemiboundedForm 𝕜 H`: a symmetric sesquilinear form `q` on a subspace of the Hilbert space `H`,
  with `c ‖x‖² ≤ q(x, x)` for a real number `c`.
* `SemiboundedForm.IsClosed`, `SemiboundedForm.IsClosable`: closed and closable forms in the sense
  of T. Kato, by sequences. `SemiboundedForm.closure`: the closure of a closable form.
* `SemiboundedForm.FormSpace`: the domain with the norm `‖x‖² = q(x, x) + c ‖x‖²`.
* `SemiboundedForm.operator`: the operator `A` of the form, `q(x, y) = ⟪A x, y⟫`.
* `SemiboundedForm.ofLinearPMap T`: the form `⟪T x, T y⟫`.

## Main results

* `SemiboundedForm.isClosed_iff_completeSpace`: a form is closed if and only if its domain is
  complete with the norm of the form.
* `SemiboundedForm.isClosed_ofLinearPMap_iff`: `⟪T x, T y⟫` is closed if and only if `T` is closed.
  Its operator is `T† T` (`SemiboundedForm.operator_ofLinearPMap`). Every form is of this kind, up
  to a multiple of `‖x‖²` (`SemiboundedForm.ofLinearPMap_toLinearPMap`).
* `SemiboundedForm.IsClosed.isSelfAdjoint_operator`: **the first representation theorem**. The
  operator of a closed form with a dense domain is self-adjoint. By the last item this is
  von Neumann's theorem on `T† T`. Its domain is a core of the form
  (`SemiboundedForm.IsClosed.exists_seq_operator`), it has the same lower bounds, and it determines
  the form (`SemiboundedForm.IsClosed.eq_of_operator_eq`).
* `SemiboundedForm.isClosable_iff_exists_isClosed`: a form is closable if and only if it has a
  closed extension. The closure is the smallest one
  (`SemiboundedForm.IsClosable.closure_isRestriction`).
* `SemiboundedForm.IsClosed.add`: the sum of two closed forms is closed.
  `SemiboundedForm.IsClosed.of_le`: forms that can be estimated by each other.

## References

* T. Kato, *Perturbation theory for linear operators*, VI, §1 and §2.
* M. Reed, B. Simon, *Methods of modern mathematical physics I*, Theorem VIII.15.
-/

open Filter Topology
open scoped LinearPMap InnerProductSpace

variable {𝕜 H K : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [NormedAddCommGroup K] [InnerProductSpace 𝕜 K]

/-! ### Semibounded forms -/

variable (𝕜 H) in
/-- **A semibounded form** on a Hilbert space: a symmetric sesquilinear form on a subspace, the
domain, with `c ‖x‖² ≤ q(x, x)` for a real number `c`. The number `c` is not a part of the data. -/
structure SemiboundedForm where
  /-- The domain. -/
  domain : Submodule 𝕜 H
  /-- The values, conjugate linear in the first variable. -/
  toFun : domain →ₗ⋆[𝕜] domain →ₗ[𝕜] 𝕜
  isSymm : toFun.IsSymm
  bddBelow : ∃ c : ℝ, ∀ x : domain, c * ‖(x : H)‖ ^ 2 ≤ RCLike.re (toFun x x)

namespace SemiboundedForm

instance : CoeFun (SemiboundedForm 𝕜 H) fun q => q.domain → q.domain → 𝕜 :=
  ⟨fun q x y => q.toFun x y⟩

variable {q p : SemiboundedForm 𝕜 H} {c : ℝ}

/-- The values `q(x, x)`, which are real. -/
def quad (q : SemiboundedForm 𝕜 H) (x : q.domain) : ℝ := RCLike.re (q x x)

theorem conj_apply (x y : q.domain) : (starRingEnd 𝕜) (q x y) = q y x := q.isSymm.eq x y

theorem ofReal_quad (x : q.domain) : ((q.quad x : ℝ) : 𝕜) = q x x :=
  RCLike.conj_eq_iff_re.1 (q.conj_apply x x)

@[simp]
theorem quad_zero : q.quad 0 = 0 := by simp [quad]

theorem quad_neg (x : q.domain) : q.quad (-x) = q.quad x := by simp [quad]

/-- The real number `c` is a lower bound of the form. -/
def IsLowerBound (q : SemiboundedForm 𝕜 H) (c : ℝ) : Prop :=
  ∀ x : q.domain, c * ‖(x : H)‖ ^ 2 ≤ q.quad x

/-- **The form `p` is an extension of `q`.** -/
def IsRestriction (q p : SemiboundedForm 𝕜 H) : Prop :=
  ∃ h : q.domain ≤ p.domain, ∀ x y : q.domain,
    p (Submodule.inclusion h x) (Submodule.inclusion h y) = q x y

theorem IsRestriction.antisymm (h : q.IsRestriction p) (h' : p.IsRestriction q) : q = p := by
  obtain ⟨D, f, hf, hf'⟩ := q
  obtain ⟨D', g, hg, hg'⟩ := p
  obtain ⟨h1, h2⟩ := h
  obtain rfl : D = D' := le_antisymm h1 h'.1
  obtain rfl : f = g := LinearMap.ext fun x => LinearMap.ext fun y => (h2 x y).symm
  rfl

/-! ### Closed forms -/

/-- **Closed forms** (T. Kato). If `uₙ` is a sequence in the domain with `uₙ → x` in `H` and
`q(uₙ - uₘ) → 0`, then `x` is in the domain and `q(uₙ - x) → 0`. -/
def IsClosed (q : SemiboundedForm 𝕜 H) : Prop :=
  ∀ (u : ℕ → q.domain) (x : H), Tendsto (fun n => (u n : H)) atTop (𝓝 x) →
    Tendsto (fun m : ℕ × ℕ => q.quad (u m.1 - u m.2)) atTop (𝓝 0) →
      ∃ y : q.domain, (y : H) = x ∧ Tendsto (fun n => q.quad (u n - y)) atTop (𝓝 0)

/-- **Closable forms** (T. Kato). If `uₙ` is a sequence in the domain with `uₙ → 0` in `H` and
`q(uₙ - uₘ) → 0`, then `q(uₙ) → 0`. -/
def IsClosable (q : SemiboundedForm 𝕜 H) : Prop :=
  ∀ u : ℕ → q.domain, Tendsto (fun n => (u n : H)) atTop (𝓝 0) →
    Tendsto (fun m : ℕ × ℕ => q.quad (u m.1 - u m.2)) atTop (𝓝 0) →
      Tendsto (fun n => q.quad (u n)) atTop (𝓝 0)

/-- The number `c` is so large that `‖x‖² ≤ q(x, x) + c ‖x‖²`. -/
def IsShift (q : SemiboundedForm 𝕜 H) (c : ℝ) : Prop :=
  ∀ x : q.domain, ‖(x : H)‖ ^ 2 ≤ q.quad x + c * ‖(x : H)‖ ^ 2

variable (q) in
theorem exists_isShift : ∃ c, q.IsShift c := by
  obtain ⟨c, hc⟩ := q.bddBelow
  exact ⟨1 - c, fun x => by have := hc x; rw [quad]; linarith⟩

theorem IsShift.isLowerBound (hc : q.IsShift c) : q.IsLowerBound (1 - c) := fun x => by
  have := hc x
  linarith

/-- A lower bound of the form gives `q(uᵢ) → 0`, if `q(uᵢ) ≤ fᵢ` with `fᵢ → 0`, and `uᵢ → 0`. -/
theorem tendsto_quad_of_le {ι : Type*} {l : Filter ι} {u : ι → q.domain} {f : ι → ℝ}
    (hu : Tendsto (fun i => ‖(u i : H)‖) l (𝓝 0)) (hf : Tendsto f l (𝓝 0))
    (h : ∀ i, q.quad (u i) ≤ f i) : Tendsto (fun i => q.quad (u i)) l (𝓝 0) := by
  obtain ⟨c, hc⟩ := q.bddBelow
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le ?_ hf (fun i => hc (u i)) h
  simpa using (hu.pow 2).const_mul c

theorem cauchySeq_iff_tendsto_norm {E : Type*} [NormedAddCommGroup E] {w : ℕ → E} :
    CauchySeq w ↔ Tendsto (fun m : ℕ × ℕ => ‖w m.1 - w m.2‖) atTop (𝓝 0) := by
  simp only [cauchySeq_iff_tendsto_dist_atTop_0, dist_eq_norm]

theorem tendsto_norm_sub {ι : Type*} [SemilatticeSup ι] [Nonempty ι]
    {u : ι → q.domain} {x : H} (hu : Tendsto (fun n => (u n : H)) atTop (𝓝 x)) :
    Tendsto (fun m : ι × ι => ‖((u m.1 - u m.2 : q.domain) : H)‖) atTop (𝓝 0) := by
  simpa [dist_eq_norm] using cauchySeq_iff_tendsto_dist_atTop_0.1 hu.cauchySeq

/-- **Forms that can be estimated by each other** are closed at the same time. -/
theorem IsClosed.of_le (hp : p.IsClosed) (hdom : q.domain = p.domain) {a b : ℝ}
    (h1 : ∀ (x : q.domain) (y : p.domain), (x : H) = y →
      q.quad x ≤ a * p.quad y + b * ‖(x : H)‖ ^ 2)
    (h2 : ∀ (x : q.domain) (y : p.domain), (x : H) = y →
      p.quad y ≤ a * q.quad x + b * ‖(x : H)‖ ^ 2) : q.IsClosed := by
  have hle : q.domain ≤ p.domain := hdom.le
  have hge : p.domain ≤ q.domain := hdom.ge
  intro u x hu hq
  have h3 := tendsto_norm_sub hu
  have h5 : Tendsto (fun m : ℕ × ℕ => a * q.quad (u m.1 - u m.2) +
      b * ‖((u m.1 - u m.2 : q.domain) : H)‖ ^ 2) atTop (𝓝 0) := by
    simpa using (hq.const_mul a).add ((h3.pow 2).const_mul b)
  obtain ⟨y, rfl, hy⟩ := hp (fun n => Submodule.inclusion hle (u n)) x hu
    (tendsto_quad_of_le h3 h5 fun m => h2 (u m.1 - u m.2) _ rfl)
  refine ⟨Submodule.inclusion hge y, rfl, ?_⟩
  have h4 : Tendsto (fun n => ‖((u n - Submodule.inclusion hge y : q.domain) : H)‖) atTop (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.1 hu
  have h6 : Tendsto (fun n => a * p.quad (Submodule.inclusion hle (u n) - y) +
      b * ‖((u n - Submodule.inclusion hge y : q.domain) : H)‖ ^ 2) atTop (𝓝 0) := by
    simpa using (hy.const_mul a).add ((h4.pow 2).const_mul b)
  exact tendsto_quad_of_le h4 h6 fun n => h1 _ _ rfl

theorem IsClosed.isClosable (hq : q.IsClosed) : q.IsClosable := fun u hu h => by
  obtain ⟨y, hy, h1⟩ := hq u 0 hu h
  obtain rfl : y = 0 := Subtype.ext hy
  simpa using h1

/-- A form with a closed extension is closable. -/
theorem IsClosable.of_isRestriction (hp : p.IsClosable) (h : q.IsRestriction p) :
    q.IsClosable := fun u hu h1 => by
  have h2 (x : q.domain) : p.quad (Submodule.inclusion h.1 x) = q.quad x :=
    congrArg RCLike.re (h.2 x x)
  refine (hp (fun n => Submodule.inclusion h.1 (u n)) hu (h1.congr fun m => ?_)).congr
    fun n => h2 _
  rw [← h2, map_sub]

/-! ### The sum of a form and a multiple of `‖x‖²` -/

/-- The form `q(x, y) + a ⟪x, y⟫` for a real number `a`. -/
noncomputable def shift (q : SemiboundedForm 𝕜 H) (a : ℝ) : SemiboundedForm 𝕜 H where
  domain := q.domain
  toFun := LinearMap.mk₂'ₛₗ (starRingEnd 𝕜) (.id 𝕜) (fun x y => q x y + a * ⟪(x : H), y⟫_𝕜)
    (fun x x' y => by simp [inner_add_left, mul_add, add_add_add_comm])
    (fun c x y => by simp [inner_smul_left, mul_add, mul_left_comm])
    (fun x y y' => by simp [inner_add_right, mul_add, add_add_add_comm])
    (fun c x y => by simp [inner_smul_right, mul_add, mul_left_comm])
  isSymm := ⟨fun x y => by simp [q.conj_apply x y]⟩
  bddBelow := by
    obtain ⟨c, hc⟩ := q.bddBelow
    refine ⟨c + a, fun x => ?_⟩
    have h1 : RCLike.re ((a : 𝕜) * ⟪(x : H), x⟫_𝕜) = a * ‖(x : H)‖ ^ 2 := by
      rw [RCLike.re_ofReal_mul, inner_self_eq_norm_sq]
    have h2 := hc x
    simp only [LinearMap.mk₂'ₛₗ_apply, map_add, h1]
    linarith

theorem shift_apply (a : ℝ) (x y : q.domain) :
    q.shift a x y = q x y + a * ⟪(x : H), y⟫_𝕜 := rfl

theorem quad_shift (a : ℝ) (x : q.domain) :
    (q.shift a).quad x = q.quad x + a * ‖(x : H)‖ ^ 2 := by
  change RCLike.re (q x x + a * ⟪(x : H), x⟫_𝕜) = q.quad x + _
  rw [map_add, RCLike.re_ofReal_mul, inner_self_eq_norm_sq, quad]

/-- Two forms with the same domain and the same values are equal. -/
theorem ext_of_domain (h : q.domain = p.domain)
    (h' : ∀ (x y : q.domain) (x' y' : p.domain), (x : H) = x' → (y : H) = y' → p x' y' = q x y) :
    q = p := by
  refine IsRestriction.antisymm ⟨h.le, fun x y => h' _ _ _ _ rfl rfl⟩
    ⟨h.ge, fun x y => (h' _ _ _ _ rfl rfl).symm⟩

theorem shift_shift (a b : ℝ) : (q.shift a).shift b = q.shift (a + b) := by
  refine ext_of_domain rfl fun x y x' y' hx hy => ?_
  obtain rfl : x = x' := Subtype.ext hx
  obtain rfl : y = y' := Subtype.ext hy
  refine Eq.trans (b := q x y + ((a + b : ℝ) : 𝕜) * ⟪(x : H), y⟫_𝕜) rfl (Eq.trans ?_
    (b := q x y + a * ⟪(x : H), y⟫_𝕜 + b * ⟪(x : H), y⟫_𝕜) rfl)
  push_cast
  ring

@[simp]
theorem shift_zero : q.shift 0 = q := by
  refine ext_of_domain rfl fun x y x' y' hx hy => ?_
  obtain rfl : x = x' := Subtype.ext hx
  obtain rfl : y = y' := Subtype.ext hy
  exact Eq.symm (Eq.trans (b := q x y + ((0 : ℝ) : 𝕜) * ⟪(x : H), y⟫_𝕜) rfl (by simp))

theorem IsClosed.shift (hq : q.IsClosed) (a : ℝ) : (q.shift a).IsClosed := by
  refine hq.of_le (a := 1) (b := |a|) rfl ?_ ?_
  · rintro (x : q.domain) y h
    obtain rfl : x = y := Subtype.ext h
    refine (quad_shift a x).le.trans ?_
    nlinarith [le_abs_self a, sq_nonneg ‖(x : H)‖]
  · rintro (x : q.domain) y h
    obtain rfl : x = y := Subtype.ext h
    refine le_trans ?_ (add_le_add_left (mul_le_mul_of_nonneg_left (quad_shift a x).ge
      zero_le_one) _)
    nlinarith [neg_abs_le a, sq_nonneg ‖(x : H)‖]

theorem isClosed_shift_iff {a : ℝ} : (q.shift a).IsClosed ↔ q.IsClosed :=
  ⟨fun h => by simpa [shift_shift] using h.shift (-a), fun h => h.shift a⟩

/-! ### The form `⟪T x, T y⟫` -/

section ofLinearPMap

variable {T : H →ₗ.[𝕜] K}

variable (T) in
/-- **The form `⟪T x, T y⟫`** of a linear operator `T`, on the domain of `T`. -/
noncomputable def ofLinearPMap : SemiboundedForm 𝕜 H where
  domain := T.domain
  toFun := LinearMap.mk₂'ₛₗ (starRingEnd 𝕜) (.id 𝕜) (fun x y => ⟪T x, T y⟫_𝕜)
    (fun x x' y => by rw [T.map_add, inner_add_left])
    (fun c x y => by rw [T.map_smul, inner_smul_left, smul_eq_mul])
    (fun x y y' => by rw [T.map_add, inner_add_right])
    (fun c x y => by rw [T.map_smul, inner_smul_right, RingHom.id_apply, smul_eq_mul])
  isSymm := ⟨fun x y => inner_conj_symm _ _⟩
  bddBelow := ⟨0, fun x => by simp⟩

theorem ofLinearPMap_apply (x y : T.domain) : ofLinearPMap T x y = ⟪T x, T y⟫_𝕜 := rfl

theorem quad_ofLinearPMap (x : T.domain) : (ofLinearPMap T).quad x = ‖T x‖ ^ 2 :=
  inner_self_eq_norm_sq _

theorem tendsto_quad_ofLinearPMap_iff {ι : Type*} {l : Filter ι} {u : ι → T.domain} :
    Tendsto (fun i => (ofLinearPMap T).quad (u i)) l (𝓝 0) ↔
      Tendsto (fun i => T (u i)) l (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero (f := fun i => T (u i))]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h1 := h.sqrt
    rw [Real.sqrt_zero] at h1
    exact h1.congr fun i => by rw [quad_ofLinearPMap, Real.sqrt_sq (norm_nonneg _)]
  · have h1 := h.pow 2
    rw [zero_pow two_ne_zero] at h1
    exact h1.congr fun i => (quad_ofLinearPMap _).symm

/-- **The form `⟪T x, T y⟫` is closed if and only if `T` is closed.** -/
theorem isClosed_ofLinearPMap_iff [CompleteSpace K] : (ofLinearPMap T).IsClosed ↔ T.IsClosed := by
  constructor
  · intro h
    refine IsSeqClosed.isClosed fun z w hz hw => ?_
    choose u hu1 hu2 using fun n => (LinearPMap.mem_graph_iff _).1 (hz n)
    have h1 : Tendsto (fun n => (u n : H)) atTop (𝓝 w.1) :=
      ((continuous_fst.tendsto _).comp hw).congr fun n => (hu1 n).symm
    have h2 : Tendsto (fun n => T (u n)) atTop (𝓝 w.2) :=
      ((continuous_snd.tendsto _).comp hw).congr fun n => (hu2 n).symm
    have h3 : Tendsto (fun m : ℕ × ℕ => T (u m.1 - u m.2)) atTop (𝓝 0) := by
      simp only [LinearPMap.map_sub]
      exact tendsto_zero_iff_norm_tendsto_zero.2 (cauchySeq_iff_tendsto_norm.1 h2.cauchySeq)
    obtain ⟨y, hy, h4⟩ := h u w.1 h1 (tendsto_quad_ofLinearPMap_iff.2 h3)
    have h5 : Tendsto (fun n => T (u n) - T y) atTop (𝓝 0) :=
      (tendsto_quad_ofLinearPMap_iff.1 h4).congr fun n => LinearPMap.map_sub _ _ _
    exact (LinearPMap.mem_graph_iff _).2 ⟨y, hy, tendsto_nhds_unique
      (tendsto_sub_nhds_zero_iff.1 h5) h2⟩
  · intro h (u : ℕ → T.domain) x hu hq
    have h1 : CauchySeq fun n => T (u n) := by
      have h2 : Tendsto (fun m : ℕ × ℕ => T (u m.1 - u m.2)) atTop (𝓝 0) :=
        tendsto_quad_ofLinearPMap_iff.1 hq
      simp only [LinearPMap.map_sub] at h2
      exact cauchySeq_iff_tendsto_norm.2 (tendsto_zero_iff_norm_tendsto_zero.1 h2)
    obtain ⟨w, hw⟩ := cauchySeq_tendsto_of_complete h1
    obtain ⟨y, hy, hy'⟩ := (LinearPMap.mem_graph_iff _).1 (h.mem_graph_of_tendsto hu hw)
    refine ⟨y, hy, tendsto_quad_ofLinearPMap_iff.2 ((tendsto_sub_nhds_zero_iff.2 hw).congr
      fun n => ?_)⟩
    exact (congrArg (T (u n) - ·) hy'.symm).trans (LinearPMap.map_sub _ _ _).symm

private theorem tendsto_quad_shift_ofLinearPMap (a : ℝ) {ι : Type*} {l : Filter ι}
    {u : ι → T.domain} {x : T.domain} (h1 : Tendsto (fun i => (u i : H)) l (𝓝 x))
    (h2 : Tendsto (fun i => T (u i)) l (𝓝 (T x))) :
    Tendsto (fun i => ((ofLinearPMap T).shift a).quad (u i - x)) l (𝓝 0) := by
  have h3 : Tendsto (fun i => T (u i - x)) l (𝓝 0) :=
    (tendsto_sub_nhds_zero_iff.2 h2).congr fun n => (LinearPMap.map_sub _ _ _).symm
  have h4 := (tendsto_quad_ofLinearPMap_iff.2 h3).add
    (((tendsto_iff_norm_sub_tendsto_zero.1 h1).pow 2).const_mul a)
  rw [zero_pow two_ne_zero, mul_zero, add_zero] at h4
  exact h4.congr fun n => (quad_shift (q := ofLinearPMap T) a (u n - x)).symm

end ofLinearPMap

/-! ### The norm of the form -/

/-- The inner product `q(x, y) + c ⟪x, y⟫` on the domain of `q`, if `‖x‖² ≤ q(x, x) + c ‖x‖²`. -/
@[instance_reducible]
noncomputable def core (hc : q.IsShift c) : InnerProductSpace.Core 𝕜 q.domain where
  inner x y := q.shift c x y
  conj_inner_symm x y := (q.shift c).conj_apply y x
  re_inner_nonneg x := (sq_nonneg _).trans ((hc x).trans (quad_shift c x).ge)
  add_left x y z := LinearMap.congr_fun ((q.shift c).toFun.map_add x y) z
  smul_left x y r := LinearMap.congr_fun ((q.shift c).toFun.map_smulₛₗ r x) y
  definite x h := by
    have h1 : (q.shift c).quad x = 0 := (congrArg RCLike.re h).trans (map_zero _)
    have h2 := (hc x).trans ((quad_shift c x).ge.trans h1.le)
    exact Subtype.ext (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h2
      (sq_nonneg _))))

/-- **The domain of `q` with the norm of the form**, `‖x‖² = q(x, x) + c ‖x‖²`. The domain itself is
a subspace of `H` and has the norm of `H`. -/
def FormSpace (_ : q.IsShift c) : Type _ := q.domain

noncomputable instance (hc : q.IsShift c) : NormedAddCommGroup (FormSpace hc) :=
  @InnerProductSpace.Core.toNormedAddCommGroup 𝕜 q.domain _ _ _ (core hc)

noncomputable instance (hc : q.IsShift c) : InnerProductSpace 𝕜 (FormSpace hc) :=
  @InnerProductSpace.ofCore 𝕜 q.domain _ _ _ (core hc).toCore

/-- An element of the domain of `q` as an element of `FormSpace`. -/
noncomputable def toFormSpace (hc : q.IsShift c) : q.domain ≃ₗ[𝕜] FormSpace hc :=
  LinearEquiv.refl 𝕜 q.domain

theorem inner_toFormSpace (hc : q.IsShift c) (x y : q.domain) :
    ⟪toFormSpace hc x, toFormSpace hc y⟫_𝕜 = q x y + c * ⟪(x : H), y⟫_𝕜 := rfl

theorem norm_sq_toFormSpace (hc : q.IsShift c) (x : q.domain) :
    ‖toFormSpace hc x‖ ^ 2 = q.quad x + c * ‖(x : H)‖ ^ 2 := by
  rw [← inner_self_eq_norm_sq (𝕜 := 𝕜), inner_toFormSpace, map_add, RCLike.re_ofReal_mul,
    inner_self_eq_norm_sq, quad]

theorem norm_le_norm_toFormSpace (hc : q.IsShift c) (x : q.domain) :
    ‖(x : H)‖ ≤ ‖toFormSpace hc x‖ :=
  pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero |>.1
    ((hc x).trans (norm_sq_toFormSpace hc x).ge)

/-- Convergence to zero in the norm of the form. -/
theorem tendsto_norm_toFormSpace_iff (hc : q.IsShift c) {ι : Type*} {l : Filter ι}
    {u : ι → q.domain} : Tendsto (fun i => ‖toFormSpace hc (u i)‖) l (𝓝 0) ↔
      Tendsto (fun i => ‖(u i : H)‖) l (𝓝 0) ∧ Tendsto (fun i => q.quad (u i)) l (𝓝 0) := by
  constructor
  · intro h
    have h1 : Tendsto (fun i => ‖(u i : H)‖) l (𝓝 0) :=
      squeeze_zero (fun _ => norm_nonneg _) (fun i => norm_le_norm_toFormSpace hc (u i)) h
    refine ⟨h1, ?_⟩
    have h2 := (h.pow 2).sub ((h1.pow 2).const_mul c)
    simpa [norm_sq_toFormSpace] using h2
  · rintro ⟨h1, h2⟩
    have h3 := (h2.add ((h1.pow 2).const_mul c)).sqrt
    rw [zero_pow two_ne_zero, mul_zero, add_zero, Real.sqrt_zero] at h3
    exact h3.congr fun i => by rw [← norm_sq_toFormSpace hc, Real.sqrt_sq (norm_nonneg _)]

/-- **A form is closed if and only if its domain is complete** with the norm of the form. -/
theorem isClosed_iff_completeSpace [CompleteSpace H] (hc : q.IsShift c) :
    q.IsClosed ↔ CompleteSpace (FormSpace hc) := by
  constructor
  · intro h
    refine Metric.complete_of_cauchySeq_tendsto fun v hv => ?_
    obtain ⟨u, rfl⟩ : ∃ u : ℕ → q.domain, v = fun n => toFormSpace hc (u n) := ⟨v, rfl⟩
    have h1 : Tendsto (fun m : ℕ × ℕ => ‖toFormSpace hc (u m.1 - u m.2)‖) atTop (𝓝 0) := by
      simpa [dist_eq_norm, map_sub] using cauchySeq_iff_tendsto_dist_atTop_0.1 hv
    have h2 := (tendsto_norm_toFormSpace_iff hc).1 h1
    obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete (u := fun n => (u n : H))
      (cauchySeq_iff_tendsto_dist_atTop_0.2 (by simpa [dist_eq_norm] using h2.1))
    obtain ⟨y, rfl, hy⟩ := h u x hx h2.2
    refine ⟨toFormSpace hc y, tendsto_iff_norm_sub_tendsto_zero.2 ?_⟩
    simp only [← map_sub]
    exact (tendsto_norm_toFormSpace_iff hc).2 ⟨tendsto_iff_norm_sub_tendsto_zero.1 hx, hy⟩
  · intro h u x hu hq
    have h1 := (tendsto_norm_toFormSpace_iff hc).2 ⟨tendsto_norm_sub hu, hq⟩
    obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete (u := fun n => toFormSpace hc (u n))
      (cauchySeq_iff_tendsto_dist_atTop_0.2 (by simpa [dist_eq_norm, map_sub] using h1))
    obtain ⟨y, rfl⟩ := (toFormSpace hc).surjective v
    have h2 := tendsto_iff_norm_sub_tendsto_zero.1 hv
    simp only [← map_sub] at h2
    obtain ⟨h3, h4⟩ := (tendsto_norm_toFormSpace_iff hc).1 h2
    exact ⟨y, tendsto_nhds_unique (tendsto_iff_norm_sub_tendsto_zero.2 h3) hu, h4⟩

/-! ### Sequences -/

/-- Convergence in the sense of the form implies the convergence of the values. -/
theorem tendsto_apply {ι : Type*} {l : Filter ι} {u v : ι → q.domain} {x y : q.domain}
    (hu : Tendsto (fun i => (u i : H)) l (𝓝 x)) (hu' : Tendsto (fun i => q.quad (u i - x)) l (𝓝 0))
    (hv : Tendsto (fun i => (v i : H)) l (𝓝 y))
    (hv' : Tendsto (fun i => q.quad (v i - y)) l (𝓝 0)) :
    Tendsto (fun i => q (u i) (v i)) l (𝓝 (q x y)) := by
  obtain ⟨c, hc⟩ := q.exists_isShift
  have h1 {u : ι → q.domain} {x : q.domain} (hu : Tendsto (fun i => (u i : H)) l (𝓝 x))
      (hu' : Tendsto (fun i => q.quad (u i - x)) l (𝓝 0)) :
      Tendsto (fun i => toFormSpace hc (u i)) l (𝓝 (toFormSpace hc x)) := by
    refine tendsto_iff_norm_sub_tendsto_zero.2 ?_
    simp only [← map_sub]
    exact (tendsto_norm_toFormSpace_iff hc).2 ⟨tendsto_iff_norm_sub_tendsto_zero.1 hu, hu'⟩
  have h2 := ((h1 hu hu').inner (𝕜 := 𝕜) (h1 hv hv')).sub
    ((hu.inner (𝕜 := 𝕜) hv).const_mul (c : 𝕜))
  simpa [inner_toFormSpace] using h2

/-- **The extension principle.** Let `p` be a closed form, and let every element of the domain of
`q` be the limit, in the sense of `q`, of a sequence in a subspace `D` on which `q` and `p` agree.
Then `p` is an extension of `q`. -/
theorem IsClosed.isRestriction_of_exists_seq (hp : p.IsClosed) {D : Submodule 𝕜 H}
    (hD : D ≤ p.domain) (h : ∀ (x y : q.domain) (x' y' : p.domain), (x : H) ∈ D → (y : H) ∈ D →
      (x : H) = x' → (y : H) = y' → p x' y' = q x y)
    (hs : ∀ x : q.domain, ∃ u : ℕ → q.domain, (∀ n, (u n : H) ∈ D) ∧
      Tendsto (fun n => (u n : H)) atTop (𝓝 x) ∧
        Tendsto (fun n => q.quad (u n - x)) atTop (𝓝 0)) : q.IsRestriction p := by
  have key (x : q.domain) : ∃ (u : ℕ → q.domain) (v : ℕ → p.domain) (x' : p.domain),
      (∀ n, (u n : H) ∈ D) ∧ (∀ n, (u n : H) = v n) ∧ (x : H) = x' ∧
      Tendsto (fun n => (u n : H)) atTop (𝓝 x) ∧ Tendsto (fun n => q.quad (u n - x)) atTop (𝓝 0) ∧
        Tendsto (fun n => p.quad (v n - x')) atTop (𝓝 0) := by
    obtain ⟨u, hu, h1, h2⟩ := hs x
    let v (n : ℕ) : p.domain := ⟨u n, hD (hu n)⟩
    have h3 : Tendsto (fun m : ℕ × ℕ => p.quad (v m.1 - v m.2)) atTop (𝓝 0) := by
      obtain ⟨c, hc⟩ := q.exists_isShift
      have h4 := (tendsto_norm_toFormSpace_iff hc).2 ⟨tendsto_iff_norm_sub_tendsto_zero.1 h1, h2⟩
      have h5 : CauchySeq fun n => toFormSpace hc (u n) :=
        ((tendsto_iff_norm_sub_tendsto_zero (b := toFormSpace hc x)).2
          (by simpa only [map_sub] using h4)).cauchySeq
      have h6 : Tendsto (fun m : ℕ × ℕ => ‖toFormSpace hc (u m.1 - u m.2)‖) atTop (𝓝 0) := by
        simpa [dist_eq_norm, map_sub] using cauchySeq_iff_tendsto_dist_atTop_0.1 h5
      exact ((tendsto_norm_toFormSpace_iff hc).1 h6).2.congr fun m =>
        congrArg RCLike.re (h _ _ _ _ (D.sub_mem (hu _) (hu _)) (D.sub_mem (hu _) (hu _))
          rfl rfl).symm
    obtain ⟨x', h4, h5⟩ := hp v x h1 h3
    exact ⟨u, v, x', hu, fun _ => rfl, h4.symm, h1, h2, h5⟩
  have hle : q.domain ≤ p.domain := fun x hx => by
    obtain ⟨-, -, x', -, -, h1, -⟩ := key ⟨x, hx⟩
    rw [show x = x' from h1]
    exact x'.2
  refine ⟨hle, fun x y => ?_⟩
  obtain ⟨u, v, x', hu, huv, hx, h1, h2, h3⟩ := key x
  obtain ⟨u₁, v₁, y', hu₁, huv₁, hy, k1, k2, k3⟩ := key y
  obtain rfl : Submodule.inclusion hle x = x' := Subtype.ext hx
  obtain rfl : Submodule.inclusion hle y = y' := Subtype.ext hy
  refine tendsto_nhds_unique (tendsto_apply (u := v) (v := v₁) ?_ h3 ?_ k3)
    ((tendsto_apply h1 h2 k1 k2).congr fun n => (h _ _ _ _ (hu n) (hu₁ n) (huv n) (huv₁ n)).symm)
  · exact h1.congr huv
  · exact k1.congr huv₁

/-! ### Every closed form is a square, up to a shift -/

open UniformSpace (Completion)

/-- **A semibounded form as a square**: the inclusion of the domain of `q` in the completion of
`FormSpace`, as an operator with `‖T x‖² = q(x, x) + c ‖x‖²`. -/
noncomputable def toLinearPMap (hc : q.IsShift c) : H →ₗ.[𝕜] Completion (FormSpace hc) where
  domain := q.domain
  toFun := (Completion.toComplₗᵢ (𝕜 := 𝕜) (E := FormSpace hc)).toLinearMap ∘ₗ
    (toFormSpace hc : q.domain →ₗ[𝕜] FormSpace hc)

theorem toLinearPMap_apply (hc : q.IsShift c) (x : q.domain) :
    toLinearPMap hc x = (toFormSpace hc x : Completion (FormSpace hc)) := rfl

theorem norm_toLinearPMap_sub (hc : q.IsShift c) (x y : q.domain) :
    ‖toLinearPMap hc x - toLinearPMap hc y‖ = ‖toFormSpace hc (x - y)‖ := by
  rw [toLinearPMap_apply, toLinearPMap_apply, ← Completion.coe_sub, Completion.norm_coe, map_sub]

theorem inner_toLinearPMap (hc : q.IsShift c) (x y : q.domain) :
    ⟪toLinearPMap hc x, toLinearPMap hc y⟫_𝕜 = q x y + c * ⟪(x : H), y⟫_𝕜 :=
  (Completion.inner_coe _ _).trans (inner_toFormSpace hc x y)

theorem ofLinearPMap_toLinearPMap (hc : q.IsShift c) :
    ofLinearPMap (toLinearPMap hc) = q.shift c := by
  refine ext_of_domain rfl fun x y x' y' hx hy => ?_
  obtain rfl : x = x' := Subtype.ext hx
  obtain rfl : y = y' := Subtype.ext hy
  exact (inner_toLinearPMap hc x y).symm

/-- A form is closed if and only if the operator `T` with `‖T x‖² = q(x, x) + c ‖x‖²` is closed. -/
theorem isClosed_toLinearPMap_iff (hc : q.IsShift c) : (toLinearPMap hc).IsClosed ↔ q.IsClosed := by
  rw [← isClosed_ofLinearPMap_iff, ofLinearPMap_toLinearPMap, isClosed_shift_iff]

private theorem isClosable_of_seq {T : H →ₗ.[𝕜] K} (h : ∀ (u : ℕ → T.domain) (y : K),
    Tendsto (fun n => (u n : H)) atTop (𝓝 0) → Tendsto (fun n => T (u n)) atTop (𝓝 y) → y = 0) :
    T.IsClosable := by
  refine ⟨T.graph.topologicalClosure.toLinearPMap, (Submodule.toLinearPMap_graph_eq _ ?_).symm⟩
  rintro ⟨x, y⟩ hz rfl
  rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe, mem_closure_iff_seq_limit] at hz
  obtain ⟨z, hz, hlim⟩ := hz
  choose u hu1 hu2 using fun n => (LinearPMap.mem_graph_iff _).1 (hz n)
  exact h u y (((continuous_fst.tendsto _).comp hlim).congr fun n => (hu1 n).symm)
    (((continuous_snd.tendsto _).comp hlim).congr fun n => (hu2 n).symm)

theorem isClosable_toLinearPMap (hc : q.IsShift c) (hq : q.IsClosable) :
    (toLinearPMap hc).IsClosable := by
  refine isClosable_of_seq fun (u : ℕ → q.domain) y hu hy => ?_
  have h1 : Tendsto (fun m : ℕ × ℕ => ‖toFormSpace hc (u m.1 - u m.2)‖) atTop (𝓝 0) := by
    exact (cauchySeq_iff_tendsto_norm.1 hy.cauchySeq).congr fun m => norm_toLinearPMap_sub hc _ _
  have h2 := hq u hu ((tendsto_norm_toFormSpace_iff hc).1 h1).2
  have h3 := (tendsto_norm_toFormSpace_iff hc).2 ⟨tendsto_zero_iff_norm_tendsto_zero.1 hu, h2⟩
  refine tendsto_nhds_unique hy (tendsto_zero_iff_norm_tendsto_zero.2 (h3.congr fun n => ?_))
  exact (Completion.norm_coe _).symm

/-! ### The closure of a closable form -/

variable (q) in
/-- **The closure of a closable form.** If `q` is not closable, this is `q` itself. -/
noncomputable def closure : SemiboundedForm 𝕜 H :=
  (ofLinearPMap (toLinearPMap q.exists_isShift.choose_spec).closure).shift
    (-q.exists_isShift.choose)

theorem IsClosable.isClosed_closure (hq : q.IsClosable) : q.closure.IsClosed :=
  (isClosed_ofLinearPMap_iff.2 (isClosable_toLinearPMap _ hq).closure_isClosed).shift _

variable (q) in
theorem isRestriction_closure : q.IsRestriction q.closure := by
  have hc := q.exists_isShift.choose_spec
  have h1 := (toLinearPMap hc).le_closure
  refine ⟨h1.1, fun x y => ?_⟩
  refine Eq.trans (b := ⟪(toLinearPMap hc).closure (Submodule.inclusion h1.1 x),
    (toLinearPMap hc).closure (Submodule.inclusion h1.1 y)⟫_𝕜 +
      ((-q.exists_isShift.choose : ℝ) : 𝕜) * ⟪(x : H), y⟫_𝕜) rfl ?_
  rw [← h1.2 (x := x) rfl, ← h1.2 (x := y) rfl, inner_toLinearPMap]
  push_cast
  ring

theorem quad_closure (x : q.domain) :
    q.closure.quad (Submodule.inclusion q.isRestriction_closure.1 x) = q.quad x :=
  congrArg RCLike.re (q.isRestriction_closure.2 x x)

/-- Every element of the domain of the closure is a limit of elements of the domain, in the sense of
the form. -/
theorem IsClosable.exists_seq (hq : q.IsClosable) (x : q.closure.domain) : ∃ u : ℕ → q.domain,
    Tendsto (fun n => (u n : H)) atTop (𝓝 x) ∧ Tendsto (fun n =>
      q.closure.quad (Submodule.inclusion q.isRestriction_closure.1 (u n) - x)) atTop (𝓝 0) := by
  have hc := q.exists_isShift.choose_spec
  obtain ⟨u, h1, h2⟩ := (isClosable_toLinearPMap hc hq).exists_seq x
  exact ⟨u, h1, tendsto_quad_shift_ofLinearPMap _
    (u := fun n => Submodule.inclusion (toLinearPMap hc).le_closure.1 (u n)) h1
      (h2.congr fun n => (toLinearPMap hc).le_closure.2 rfl)⟩

/-- **The closure is the smallest closed extension.** -/
theorem IsClosable.closure_isRestriction (hq : q.IsClosable) (hp : p.IsClosed)
    (h : q.IsRestriction p) : q.closure.IsRestriction p := by
  refine hp.isRestriction_of_exists_seq h.1 (fun x y x' y' hx hy hxx' hyy' => ?_) fun x => ?_
  · have h1 := h.2 ⟨x, hx⟩ ⟨y, hy⟩
    have h2 := q.isRestriction_closure.2 ⟨x, hx⟩ ⟨y, hy⟩
    obtain rfl : Submodule.inclusion h.1 ⟨x, hx⟩ = x' := Subtype.ext hxx'
    obtain rfl : Submodule.inclusion h.1 ⟨y, hy⟩ = y' := Subtype.ext hyy'
    exact h1.trans h2.symm
  · obtain ⟨u, h1, h2⟩ := hq.exists_seq x
    exact ⟨_, fun n => (u n).2, h1, h2⟩

/-- **A form is closable if and only if it has a closed extension.** -/
theorem isClosable_iff_exists_isClosed :
    q.IsClosable ↔ ∃ p : SemiboundedForm 𝕜 H, p.IsClosed ∧ q.IsRestriction p :=
  ⟨fun h => ⟨_, h.isClosed_closure, q.isRestriction_closure⟩,
    fun ⟨_, hp, h⟩ => hp.isClosable.of_isRestriction h⟩

theorem isRestriction_refl : q.IsRestriction q := ⟨le_rfl, fun _ _ => rfl⟩

theorem IsClosed.closure_eq (hq : q.IsClosed) : q.closure = q :=
  (hq.isClosable.closure_isRestriction hq isRestriction_refl).antisymm q.isRestriction_closure

/-- The closure has the same lower bounds. -/
theorem IsClosable.isLowerBound_closure_iff (hq : q.IsClosable) {a : ℝ} :
    q.closure.IsLowerBound a ↔ q.IsLowerBound a := by
  refine ⟨fun h x => (h (Submodule.inclusion q.isRestriction_closure.1 x)).trans
    (quad_closure x).le, fun h x => ?_⟩
  obtain ⟨u, h1, h2⟩ := hq.exists_seq x
  refine le_of_tendsto_of_tendsto' ((h1.norm.pow 2).const_mul a)
    ((RCLike.continuous_re.tendsto _).comp (tendsto_apply h1 h2 h1 h2)) fun n => ?_
  exact (h (u n)).trans (quad_closure (u n)).ge

/-! ### The operator of a form -/

variable (q) in
/-- The graph of the operator of the form `q`: the pairs `(x, w)` with `q(x, y) = ⟪w, y⟫` for all
`y` in the domain of `q`. -/
def operatorGraph : Submodule 𝕜 (H × H) where
  carrier := {z | ∃ x : q.domain, (x : H) = z.1 ∧ ∀ y : q.domain, q x y = ⟪z.2, (y : H)⟫_𝕜}
  zero_mem' := ⟨0, rfl, fun y => by simp⟩
  add_mem' := by
    rintro _ _ ⟨x, hx, h⟩ ⟨x', hx', h'⟩
    exact ⟨x + x', by simp [hx, hx'], fun y => by simp [h, h', inner_add_left]⟩
  smul_mem' := by
    rintro a _ ⟨x, hx, h⟩
    exact ⟨a • x, by simp [hx], fun y => by simp [h, inner_smul_left]⟩

variable (q) in
/-- **The operator of a form** with a dense domain: `A x = w` means that `x` is in the domain of
`q` and `q(x, y) = ⟪w, y⟫` for all `y` in the domain of `q`. -/
noncomputable def operator : H →ₗ.[𝕜] H := q.operatorGraph.toLinearPMap

theorem mem_graph_operator_iff (hd : Dense (q.domain : Set H)) {x w : H} :
    (x, w) ∈ q.operator.graph ↔ ∃ h : x ∈ q.domain, ∀ y, q ⟨x, h⟩ y = ⟪w, y⟫_𝕜 := by
  rw [operator, Submodule.toLinearPMap_graph_eq]
  · exact ⟨fun ⟨u, hu, h⟩ => by subst hu; exact ⟨u.2, h⟩, fun ⟨hx, h⟩ => ⟨⟨x, hx⟩, rfl, h⟩⟩
  · rintro ⟨_, w⟩ ⟨x, hx, h⟩ hx'
    obtain rfl : x = 0 := Subtype.ext (hx.trans hx')
    refine hd.eq_zero_of_inner_left (𝕜 := 𝕜) fun y hy => ?_
    rw [← h ⟨y, hy⟩]
    simp

theorem domain_operator_le : q.operator.domain ≤ q.domain := by
  rintro _ ⟨z, ⟨x, hx, -⟩, rfl⟩
  rw [show LinearMap.fst 𝕜 H H z = x from hx.symm]
  exact x.2

theorem inner_operator (hd : Dense (q.domain : Set H)) (x : q.operator.domain) (y : q.domain) :
    ⟪q.operator x, y⟫_𝕜 = q ⟨x, domain_operator_le x.2⟩ y :=
  have h := (mem_graph_operator_iff hd).1 (q.operator.mem_graph x)
  (h.2 y).symm

/-- The operator of the form `⟪T x, T y⟫` is `T† T`. -/
theorem operator_ofLinearPMap [CompleteSpace H] {T : H →ₗ.[𝕜] K}
    (hd : Dense (T.domain : Set H)) : (ofLinearPMap T).operator = T.adjointCompSelf := by
  refine LinearPMap.eq_of_eq_graph (Submodule.ext fun z => ?_)
  rw [mem_graph_operator_iff (q := ofLinearPMap T) hd, LinearPMap.mem_graph_adjointCompSelf_iff hd]
  rfl

theorem operator_shift (hd : Dense (q.domain : Set H)) (a : ℝ) : (q.shift a).operator =
    (((a : 𝕜) • ContinuousLinearMap.id 𝕜 H : H →L[𝕜] H) : H →ₗ[𝕜] H) +ᵥ q.operator := by
  refine LinearPMap.eq_of_eq_graph (Submodule.ext fun z => ?_)
  rw [mem_graph_operator_iff (q := q.shift a) hd, LinearPMap.mem_graph_vadd_iff,
    mem_graph_operator_iff hd]
  refine exists_congr fun h => forall_congr' fun (y : q.domain) => ?_
  change q ⟨z.1, h⟩ y + a * ⟪z.1, (y : H)⟫_𝕜 = _ ↔ _
  have h1 : ⟪z.2 - (a : 𝕜) • z.1, (y : H)⟫_𝕜 = ⟪z.2, (y : H)⟫_𝕜 - a * ⟪z.1, (y : H)⟫_𝕜 := by
    rw [inner_sub_left, inner_smul_left, RCLike.conj_ofReal]
  exact eq_sub_iff_add_eq.symm.trans (Eq.congr_right h1.symm)

/-! ### The first representation theorem -/

section representation

variable [CompleteSpace H]

/-- **The first representation theorem.** The operator of a closed form with a dense domain is
self-adjoint. -/
theorem IsClosed.isSelfAdjoint_operator (hq : q.IsClosed) (hd : Dense (q.domain : Set H)) :
    IsSelfAdjoint q.operator := by
  obtain ⟨c, hc⟩ := q.exists_isShift
  have h1 : q = (ofLinearPMap (toLinearPMap hc)).shift (-c) := by
    rw [ofLinearPMap_toLinearPMap, shift_shift, add_neg_cancel, shift_zero]
  have hd' : Dense ((toLinearPMap hc).domain : Set H) := hd
  rw [h1, operator_shift (q := ofLinearPMap (toLinearPMap hc)) hd', operator_ofLinearPMap hd']
  refine (LinearPMap.isSelfAdjoint_adjointCompSelf ((isClosed_toLinearPMap_iff hc).2 hq)
    hd').vadd_clm ?_
  exact (isSelfAdjoint_iff.2 (RCLike.conj_ofReal _)).smul (.one _)

/-- **The domain of the operator is a core of the form.** -/
theorem IsClosed.exists_seq_operator (hq : q.IsClosed) (hd : Dense (q.domain : Set H))
    (x : q.domain) : ∃ u : ℕ → q.domain, (∀ n, (u n : H) ∈ q.operator.domain) ∧
      Tendsto (fun n => (u n : H)) atTop (𝓝 x) ∧
        Tendsto (fun n => q.quad (u n - x)) atTop (𝓝 0) := by
  obtain ⟨c, hc⟩ := q.exists_isShift
  have hd' : Dense ((toLinearPMap hc).domain : Set H) := hd
  have hT := (isClosed_toLinearPMap_iff hc).2 hq
  have hop : (q.shift c).operator = (toLinearPMap hc).adjointCompSelf := by
    rw [← ofLinearPMap_toLinearPMap hc, operator_ofLinearPMap hd']
  obtain ⟨u, hu, h1, h2⟩ := (LinearPMap.hasCore_iff_exists_seq hT
    LinearPMap.domain_adjointCompSelf_le).1 (LinearPMap.hasCore_domain_adjointCompSelf hT hd') x
  refine ⟨u, fun n => ?_, h1, ?_⟩
  · have h3 := hu n
    rwa [← hop, operator_shift hd] at h3
  · exact ((tendsto_norm_toFormSpace_iff hc).1 ((tendsto_iff_norm_sub_tendsto_zero.1 h2).congr
      fun n => norm_toLinearPMap_sub hc _ _)).2

/-- The form and its operator have the same lower bounds. -/
theorem IsClosed.isLowerBound_iff_operator (hq : q.IsClosed) (hd : Dense (q.domain : Set H))
    {a : ℝ} : q.IsLowerBound a ↔
      ∀ x : q.operator.domain, a * ‖(x : H)‖ ^ 2 ≤ RCLike.re ⟪q.operator x, x⟫_𝕜 := by
  constructor
  · intro h x
    have h1 := inner_operator hd x ⟨x, domain_operator_le x.2⟩
    exact (h ⟨x, domain_operator_le x.2⟩).trans (congrArg RCLike.re h1).ge
  · intro h x
    obtain ⟨u, hu, h1, h2⟩ := hq.exists_seq_operator hd x
    refine le_of_tendsto_of_tendsto' ((h1.norm.pow 2).const_mul a)
      ((RCLike.continuous_re.tendsto _).comp (tendsto_apply h1 h2 h1 h2)) fun n => ?_
    exact (h ⟨u n, hu n⟩).trans (congrArg RCLike.re (inner_operator hd ⟨u n, hu n⟩ (u n))).le

/-- **A closed form is determined by its operator.** -/
theorem IsClosed.eq_of_operator_eq (hq : q.IsClosed) (hp : p.IsClosed)
    (hqd : Dense (q.domain : Set H)) (hpd : Dense (p.domain : Set H))
    (h : q.operator = p.operator) : q = p := by
  have key {q p : SemiboundedForm 𝕜 H} (hq : q.IsClosed) (hp : p.IsClosed)
      (hqd : Dense (q.domain : Set H)) (hpd : Dense (p.domain : Set H))
      (h : q.operator = p.operator) : q.IsRestriction p := by
    refine hp.isRestriction_of_exists_seq (D := q.operator.domain)
      (by rw [h]; exact domain_operator_le)
      (fun x y x' y' hx _ hxx' hyy' => ?_) (hq.exists_seq_operator hqd)
    have h1 := (mem_graph_operator_iff hqd).1 (q.operator.mem_graph ⟨x, hx⟩)
    have h2 := (mem_graph_operator_iff hpd).1 
      ((congrArg LinearPMap.graph h).le (q.operator.mem_graph ⟨x, hx⟩))
    obtain ⟨x', hx'⟩ := x'
    obtain rfl : (x : H) = x' := hxx'
    rw [h2.2 y', ← hyy']
    exact (h1.2 y).symm
  exact (key hq hp hqd hpd h).antisymm (key hp hq hpd hqd h.symm)

end representation

/-! ### The sum of two forms -/

/-- **The sum of two forms**, on the intersection of the domains. -/
noncomputable instance : Add (SemiboundedForm 𝕜 H) where
  add q p :=
    { domain := q.domain ⊓ p.domain
      toFun := LinearMap.mk₂'ₛₗ (starRingEnd 𝕜) (.id 𝕜)
        (fun x y => q (Submodule.inclusion inf_le_left x) (Submodule.inclusion inf_le_left y) +
          p (Submodule.inclusion inf_le_right x) (Submodule.inclusion inf_le_right y))
        (fun x x' y => by
          simp only [map_add, LinearMap.add_apply]; exact add_add_add_comm _ _ _ _)
        (fun c x y => by simp only [map_smul, map_smulₛₗ, LinearMap.smul_apply, smul_add])
        (fun x y y' => by simp only [map_add]; exact add_add_add_comm _ _ _ _)
        (fun c x y => by simp only [map_smul, smul_add, RingHom.id_apply])
      isSymm := ⟨fun x y => by simp only [LinearMap.mk₂'ₛₗ_apply, map_add, conj_apply]⟩
      bddBelow := by
        obtain ⟨a, ha⟩ := q.bddBelow
        obtain ⟨b, hb⟩ := p.bddBelow
        refine ⟨a + b, fun x => ?_⟩
        have h1 := ha (Submodule.inclusion inf_le_left x)
        have h2 := hb (Submodule.inclusion inf_le_right x)
        rw [LinearMap.mk₂'ₛₗ_apply, map_add, add_mul]
        exact add_le_add h1 h2 }

theorem domain_add : (q + p).domain = q.domain ⊓ p.domain := rfl

theorem quad_add (x : (q + p).domain) : (q + p).quad x =
    q.quad (Submodule.inclusion inf_le_left x) + p.quad (Submodule.inclusion inf_le_right x) :=
  map_add _ _ _

/-- **The sum of two closed forms is closed.** -/
theorem IsClosed.add (hq : q.IsClosed) (hp : p.IsClosed) : (q + p).IsClosed := by
  intro u x hu h
  let v (n : ℕ) : q.domain := Submodule.inclusion inf_le_left (u n)
  let w (n : ℕ) : p.domain := Submodule.inclusion inf_le_right (u n)
  have h0 := tendsto_norm_sub hu
  obtain ⟨a, ha⟩ := q.bddBelow
  obtain ⟨b, hb⟩ := p.bddBelow
  have h1 : Tendsto (fun m : ℕ × ℕ => q.quad (v m.1 - v m.2)) atTop (𝓝 0) := by
    refine tendsto_quad_of_le (f := fun m : ℕ × ℕ => (q + p).quad (u m.1 - u m.2) -
      b * ‖((u m.1 - u m.2 : (q + p).domain) : H)‖ ^ 2) h0
        (by simpa using h.sub ((h0.pow 2).const_mul b)) fun m => ?_
    have h2 := hb (w m.1 - w m.2)
    rw [quad_add]
    exact le_sub_iff_add_le.2 (add_le_add_right h2 _)
  have h2 : Tendsto (fun m : ℕ × ℕ => p.quad (w m.1 - w m.2)) atTop (𝓝 0) := by
    have h3 := h.sub h1
    rw [sub_zero] at h3
    refine h3.congr fun m => ?_
    rw [quad_add]
    exact add_sub_cancel_left _ _
  obtain ⟨⟨y, hyq⟩, rfl, hy⟩ := hq v x hu h1
  obtain ⟨⟨z, hzp⟩, hz, hz'⟩ := hp w y hu h2
  obtain rfl : z = y := hz
  refine ⟨⟨z, hyq, hzp⟩, rfl, ?_⟩
  have h3 := hy.add hz'
  rw [add_zero] at h3
  exact h3.congr fun n => (quad_add _).symm

end SemiboundedForm
