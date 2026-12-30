/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Analysis.LocalMaxSecondDeriv
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Analysis.InnerProductSpace.Positive

/-!
# Linear differential operators of second order

An operator `L u = a (D² u) + D u (b) + c u` for real functions `u` on a normed space `E` is given
by three functions on `E` (`SecondOrderOp`):

* `a x` is a continuous linear functional on the bilinear forms on `E`. In a basis it is a matrix
  `(a^{ij})`, and `a (D² u) = ∑ a^{ij} ∂_i ∂_j u` (`EllipticFunctional.ofMatrix`);
* `b x` is a vector, `c x` a number.

No regularity of the three functions is assumed anywhere in this file.

## Main definitions

* `SecondOrderOp`, `SecondOrderOp.app`: the operator and its value `L.app u x`. The second
  derivative is `fderiv ℝ (fderiv ℝ u) x`.
* `EllipticFunctional lam a`: ellipticity with the constant `lam` of a functional `a` on bilinear
  forms. For `lam = 0` this is degenerate ellipticity: `a B ≤ 0` for symmetric `B ≤ 0`. This is the
  only property that the maximum principle uses.
* `EllipticFunctional.ofMatrix`, `EllipticFunctional.laplace`: functionals from matrices; the
  functional of the Laplace operator.

## Main results

* `ellipticFunctional_iff`: `EllipticFunctional lam a` holds if and only if
  `lam * ‖ℓ‖ ^ 2 ≤ a (ℓ ⊗ ℓ)` for all covectors `ℓ`.
* `EllipticFunctional.ofMatrix_iff`: for matrices this is the usual condition
  `lam * |ξ|² ≤ ∑ a^{ij} ξ_i ξ_j`.
* `SecondOrderOp.laplacian_app`: the Laplace operator of Mathlib is an example.
* `SecondOrderOp.app_comp`: the value of `L` at a function `g ∘ φ`.
-/

open Filter Set
open scoped Topology InnerProductSpace

/-! ### Bilinear forms -/

section Bilinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The norm of bilinear forms, found by a direct instance. It is Mathlib's, but the search for it
in functionals on bilinear forms, `(E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] ℝ`, the type of the coefficient
`SecondOrderOp.a`, needs the option `maxSynthPendingDepth = 3`, which Mathlib and this library set
for themselves. With this instance and the next one `‖L.a x‖` also has a meaning in projects with
the default value `1`. -/
noncomputable instance SecondOrderOp.instNormedAddCommGroupBilin :
    NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup

/-- See `SecondOrderOp.instNormedAddCommGroupBilin`. -/
noncomputable instance SecondOrderOp.instNormedSpaceBilin :
    NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace

namespace EllipticFunctional

/-- The evaluation `B ↦ B v w` of bilinear forms, as a continuous linear functional. -/
noncomputable def evalBilin (v w : E) : (E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.apply ℝ ℝ w) ∘L (ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) v)

@[simp]
theorem evalBilin_apply (v w : E) (B : E →L[ℝ] E →L[ℝ] ℝ) : evalBilin v w B = B v w := rfl

end EllipticFunctional

/-- `map_sub` for functionals on bilinear forms; `rw [map_sub]` does not find the instances. -/
theorem bilinFunctional_sub (a : (E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] ℝ) (B B' : E →L[ℝ] E →L[ℝ] ℝ) :
    a (B - B') = a B - a B' := map_sub a B B'

/-- `map_neg` for functionals on bilinear forms; `rw [map_neg]` does not find the instances. -/
theorem bilinFunctional_neg (a : (E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] ℝ) (B : E →L[ℝ] E →L[ℝ] ℝ) :
    a (-B) = -a B := map_neg a B

end Bilinear

/-! ### Second derivatives of sums and of compositions -/

section SecondDeriv

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {u v : E → ℝ} {x : E}

theorem ContDiffAt.fderiv_fderiv_add (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x) :
    fderiv ℝ (fderiv ℝ fun y => u y + v y) x
      = fderiv ℝ (fderiv ℝ u) x + fderiv ℝ (fderiv ℝ v) x := by
  have h : fderiv ℝ (fun y => u y + v y) =ᶠ[𝓝 x] fun y => fderiv ℝ u y + fderiv ℝ v y := by
    filter_upwards [hu.eventually_differentiableAt, hv.eventually_differentiableAt] with y h1 h2
    exact fderiv_fun_add h1 h2
  rw [h.fderiv_eq]
  exact fderiv_fun_add hu.differentiableAt_fderiv hv.differentiableAt_fderiv

theorem ContDiffAt.fderiv_fderiv_const_mul (hu : ContDiffAt ℝ 2 u x) (m : ℝ) :
    fderiv ℝ (fderiv ℝ fun y => m * u y) x = m • fderiv ℝ (fderiv ℝ u) x := by
  have h : fderiv ℝ (fun y => m * u y) =ᶠ[𝓝 x] fun y => m • fderiv ℝ u y := by
    filter_upwards [hu.eventually_differentiableAt] with y h1
    exact fderiv_const_mul h1 m
  rw [h.fderiv_eq]
  exact fderiv_fun_const_smul hu.differentiableAt_fderiv m

theorem ContDiffAt.fderiv_fderiv_sub (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x) :
    fderiv ℝ (fderiv ℝ fun y => u y - v y) x
      = fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ v) x := by
  have h : fderiv ℝ (fun y => u y - v y) =ᶠ[𝓝 x] fun y => fderiv ℝ u y - fderiv ℝ v y := by
    filter_upwards [hu.eventually_differentiableAt, hv.eventually_differentiableAt] with y h1 h2
    exact fderiv_fun_sub h1 h2
  rw [h.fderiv_eq]
  exact fderiv_fun_sub hu.differentiableAt_fderiv hv.differentiableAt_fderiv

/-- The second derivative of `g ∘ φ` for a function `g` of one variable. -/
theorem hasFDerivAt_fderiv_comp {g g' : ℝ → ℝ} {g'' : ℝ} {φ : E → ℝ} {φ' : E → E →L[ℝ] ℝ}
    {φ'' : E →L[ℝ] E →L[ℝ] ℝ} (hφ : ∀ᶠ y in 𝓝 x, HasFDerivAt φ (φ' y) y)
    (hφ' : HasFDerivAt φ' φ'' x) (hg : ∀ᶠ y in 𝓝 x, HasDerivAt g (g' (φ y)) (φ y))
    (hg' : HasDerivAt g' g'' (φ x)) :
    HasFDerivAt (fderiv ℝ fun y => g (φ y))
      (g' (φ x) • φ'' + g'' • (φ' x).smulRight (φ' x)) x := by
  have h : fderiv ℝ (fun y => g (φ y)) =ᶠ[𝓝 x] fun y => g' (φ y) • φ' y := by
    filter_upwards [hφ, hg] with y h1 h2
    exact (h2.comp_hasFDerivAt y h1).fderiv
  refine HasFDerivAt.congr_of_eventuallyEq ?_ h
  have h3 := (hg'.comp_hasFDerivAt x hφ.self_of_nhds).smul hφ'
  refine h3.congr_fderiv ?_
  ext v w
  simp [mul_assoc]

/-- The second derivative of a product. -/
theorem ContDiffAt.fderiv_fderiv_mul (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x) :
    fderiv ℝ (fderiv ℝ fun y => u y * v y) x
      = u x • fderiv ℝ (fderiv ℝ v) x + v x • fderiv ℝ (fderiv ℝ u) x
        + (fderiv ℝ u x).smulRight (fderiv ℝ v x) + (fderiv ℝ v x).smulRight (fderiv ℝ u x) := by
  have h : fderiv ℝ (fun y => u y * v y)
      =ᶠ[𝓝 x] fun y => u y • fderiv ℝ v y + v y • fderiv ℝ u y := by
    filter_upwards [hu.eventually_differentiableAt, hv.eventually_differentiableAt] with y h1 h2
    exact fderiv_fun_mul h1 h2
  have h1 := (hu.differentiableAt (by simp)).hasFDerivAt.smul hv.differentiableAt_fderiv.hasFDerivAt
  have h2 := (hv.differentiableAt (by simp)).hasFDerivAt.smul hu.differentiableAt_fderiv.hasFDerivAt
  rw [h.fderiv_eq]
  refine (h1.add h2).fderiv.trans ?_
  ext y z
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul]
  ring

end SecondDeriv

/-! ### Operators -/

/-- The coefficients of a linear differential operator of second order on a normed space `E`. The
coefficient `a x` of the second derivatives is a linear functional on bilinear forms. There are no
conditions on `a`, `b`, `c` as functions of `x`; where a theorem needs one, it is a hypothesis. -/
structure SecondOrderOp (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  /-- the coefficient of the second derivative -/
  a : E → (E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] ℝ
  /-- the coefficient of the first derivative -/
  b : E → E
  /-- the coefficient of order zero -/
  c : E → ℝ

namespace SecondOrderOp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (L : SecondOrderOp E)
  {u v : E → ℝ} {x : E}

/-- The value of the operator: `L u = a (D² u) + D u (b) + c u`. The derivatives are Mathlib's
`fderiv`, which is zero at a point without a derivative. So the value has its usual meaning only
where `u` is of class `C²` near `x`; for `|x|` on the line, for example, the second derivative in
this sense is zero at `0`. The theorems assume `ContDiffOn ℝ 2 u Ω` on an open set `Ω`. -/
noncomputable def app (u : E → ℝ) (x : E) : ℝ :=
  L.a x (fderiv ℝ (fderiv ℝ u) x) + fderiv ℝ u x (L.b x) + L.c x * u x

theorem app_def (u : E → ℝ) (x : E) :
    L.app u x = L.a x (fderiv ℝ (fderiv ℝ u) x) + fderiv ℝ u x (L.b x) + L.c x * u x := rfl

/-- The value of `L` from given first and second derivatives. -/
theorem app_eq {u' : E → E →L[ℝ] ℝ} {u'' : E →L[ℝ] E →L[ℝ] ℝ}
    (h₁ : ∀ᶠ y in 𝓝 x, HasFDerivAt u (u' y) y) (h₂ : HasFDerivAt u' u'' x) :
    L.app u x = L.a x u'' + u' x (L.b x) + L.c x * u x := by
  have h : fderiv ℝ u =ᶠ[𝓝 x] u' := h₁.mono fun y hy => hy.fderiv
  rw [app, h.fderiv_eq, h₂.fderiv, h.eq_of_nhds]

/-- `L u` depends only on `u` near the point. -/
theorem app_congr (h : u =ᶠ[𝓝 x] v) : L.app u x = L.app v x := by
  rw [app, app, h.fderiv.fderiv_eq, h.fderiv_eq, h.eq_of_nhds]

theorem app_add (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x) :
    L.app (fun y => u y + v y) x = L.app u x + L.app v x := by
  rw [app, hu.fderiv_fderiv_add hv, fderiv_fun_add (hu.differentiableAt (by simp))
    (hv.differentiableAt (by simp)), app, app]
  simp only [map_add, add_apply]
  ring

theorem app_sub (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x) :
    L.app (fun y => u y - v y) x = L.app u x - L.app v x := by
  rw [app, hu.fderiv_fderiv_sub hv, fderiv_fun_sub (hu.differentiableAt (by simp))
    (hv.differentiableAt (by simp)), app, app]
  rw [bilinFunctional_sub, sub_apply]
  ring

theorem app_const_mul (hu : ContDiffAt ℝ 2 u x) (m : ℝ) :
    L.app (fun y => m * u y) x = m * L.app u x := by
  rw [app, hu.fderiv_fderiv_const_mul m, fderiv_const_mul (hu.differentiableAt (by simp)) m, app]
  simp only [map_smul, smul_apply, smul_eq_mul]
  ring

/-- The value of `L` at a product. -/
theorem app_mul (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x) :
    L.app (fun y => u y * v y) x = u x * L.app v x + v x * L.app u x - L.c x * u x * v x
      + L.a x ((fderiv ℝ u x).smulRight (fderiv ℝ v x))
      + L.a x ((fderiv ℝ v x).smulRight (fderiv ℝ u x)) := by
  rw [app, hu.fderiv_fderiv_mul hv, fderiv_fun_mul (hu.differentiableAt (by simp))
    (hv.differentiableAt (by simp)), app, app]
  simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
  ring

theorem app_const (m : ℝ) (x : E) : L.app (fun _ => m) x = L.c x * m := by
  rw [L.app_eq (u' := fun _ => 0) (u'' := 0) (Eventually.of_forall fun y => hasFDerivAt_const m y)
    (hasFDerivAt_const _ x)]
  simp

theorem app_neg (u : E → ℝ) (x : E) : L.app (fun y => -u y) x = -L.app u x := by
  have h1 : fderiv ℝ (fun y => -u y) = fun y => -fderiv ℝ u y := funext fun y => fderiv_fun_neg
  rw [app, h1, fderiv_fun_neg, app, bilinFunctional_neg, neg_apply]
  ring

/-- The value of `L` at `g ∘ φ`, for a function `g` of one variable:
`L (g ∘ φ) = g''(φ) a (Dφ ⊗ Dφ) + g'(φ) (a (D² φ) + Dφ (b)) + c g(φ)`. -/
theorem app_comp {g g' : ℝ → ℝ} {g'' : ℝ} {φ : E → ℝ} {φ' : E → E →L[ℝ] ℝ}
    {φ'' : E →L[ℝ] E →L[ℝ] ℝ} (hφ : ∀ᶠ y in 𝓝 x, HasFDerivAt φ (φ' y) y)
    (hφ' : HasFDerivAt φ' φ'' x) (hg : ∀ᶠ y in 𝓝 x, HasDerivAt g (g' (φ y)) (φ y))
    (hg' : HasDerivAt g' g'' (φ x)) :
    L.app (fun y => g (φ y)) x = g'' * L.a x ((φ' x).smulRight (φ' x))
      + g' (φ x) * (L.a x φ'' + φ' x (L.b x)) + L.c x * g (φ x) := by
  have h : HasFDerivAt (fun y => g (φ y)) (g' (φ x) • φ' x) x :=
    hg.self_of_nhds.comp_hasFDerivAt x hφ.self_of_nhds
  rw [app, (hasFDerivAt_fderiv_comp hφ hφ' hg hg').fderiv, h.fderiv]
  simp only [map_add, map_smul, smul_apply, smul_eq_mul]
  ring

end SecondOrderOp

/-! ### Ellipticity -/

section Elliptic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Ellipticity** with the constant `lam` of a linear functional `a` on bilinear forms: for every
symmetric `B` with `B v v ≤ 0` for all `v`, and every `e` in the unit ball, `a B ≤ lam * B e e`.
On an inner product space this is equivalent to `lam * ‖ℓ‖ ^ 2 ≤ a (ℓ ⊗ ℓ)` for all covectors `ℓ`
(`ellipticFunctional_iff`), and for the functional of a matrix to the usual condition
(`EllipticFunctional.ofMatrix_iff`). For `lam = 0` it is degenerate ellipticity. A negative `lam`
gives nothing new: the case `e = 0` shows that the condition is then the one for `lam = 0`. -/
def EllipticFunctional (lam : ℝ) (a : (E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] ℝ) : Prop :=
  ∀ B : E →L[ℝ] E →L[ℝ] ℝ, (∀ v w, B v w = B w v) → (∀ v, B v v ≤ 0) →
    ∀ e, ‖e‖ ≤ 1 → a B ≤ lam * B e e

namespace EllipticFunctional

variable {lam mu : ℝ} {a a' : (E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] ℝ} {B : E →L[ℝ] E →L[ℝ] ℝ}

theorem mono (h : EllipticFunctional lam a) (hl : mu ≤ lam) : EllipticFunctional mu a :=
  fun B hs hB e he => (h B hs hB e he).trans (mul_le_mul_of_nonpos_right hl (hB e))

/-- Degenerate ellipticity: `a B ≤ 0` for symmetric `B ≤ 0`. -/
theorem apply_nonpos (h : EllipticFunctional lam a) (hs : ∀ v w, B v w = B w v)
    (hB : ∀ v, B v v ≤ 0) : a B ≤ 0 := by
  simpa using h B hs hB 0 (by simp)

/-- `a B` is monotone in the symmetric form `B`. -/
theorem apply_mono (h : EllipticFunctional lam a) {B' : E →L[ℝ] E →L[ℝ] ℝ}
    (hs : ∀ v w, B v w = B w v) (hs' : ∀ v w, B' v w = B' w v) (hB : ∀ v, B v v ≤ B' v v) :
    a B ≤ a B' := by
  have := h.apply_nonpos (B := B - B') (fun v w => by simp [hs v w, hs' v w])
    (fun v => by simpa using hB v)
  rw [bilinFunctional_sub] at this
  linarith

theorem add (h : EllipticFunctional lam a) (h' : EllipticFunctional mu a') :
    EllipticFunctional (lam + mu) (a + a') := fun B hs hB e he => by
  have := add_le_add (h B hs hB e he) (h' B hs hB e he)
  rwa [← add_mul] at this

theorem smul (h : EllipticFunctional lam a) {t : ℝ} (ht : 0 ≤ t) :
    EllipticFunctional (t * lam) (t • a) := fun B hs hB e he => by
  have := mul_le_mul_of_nonneg_left (h B hs hB e he) ht
  simpa [mul_assoc] using this

/-- At a point where `u` has a local maximum, `a (D² u) ≤ 0`. -/
theorem apply_fderiv_fderiv_nonpos (h : EllipticFunctional lam a) {u : E → ℝ} {x : E}
    (hu : ContDiffAt ℝ 2 u x) (hx : IsLocalMax u x) : a (fderiv ℝ (fderiv ℝ u) x) ≤ 0 :=
  h.apply_nonpos (fderiv_fderiv_symm hu.eventually_differentiableAt hu.differentiableAt_fderiv)
    (hx.fderiv_fderiv_apply_nonpos hu.eventually_differentiableAt hu.differentiableAt_fderiv)

/-- One direction of `ellipticFunctional_iff`, on any normed space. -/
theorem mul_sq_le_apply_smulRight (h : EllipticFunctional lam a) (ℓ : E →L[ℝ] ℝ) {e : E}
    (he : ‖e‖ ≤ 1) : lam * ℓ e ^ 2 ≤ a (ℓ.smulRight ℓ) := by
  have := h (-ℓ.smulRight ℓ) (fun v w => by simp [mul_comm])
    (fun v => by simpa using mul_self_nonneg (ℓ v)) e he
  simp only [bilinFunctional_neg, neg_apply, ContinuousLinearMap.smulRight_apply, smul_apply,
    smul_eq_mul] at this
  nlinarith

theorem apply_smulRight_nonneg (h : EllipticFunctional lam a) (ℓ : E →L[ℝ] ℝ) :
    0 ≤ a (ℓ.smulRight ℓ) := by
  simpa using h.mul_sq_le_apply_smulRight ℓ (e := 0) (by simp)

end EllipticFunctional

end Elliptic

section InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

namespace EllipticFunctional

variable (E) in
/-- The inner product of a real inner product space as a bilinear form. This is Mathlib's
`innerSL ℝ`, with the type `E →L[ℝ] E →L[ℝ] ℝ` in the place of `E →L⋆[ℝ] E →L[ℝ] ℝ`. -/
noncomputable def innerBilin : E →L[ℝ] E →L[ℝ] ℝ := innerSL ℝ

theorem innerBilin_eq_innerSL : innerBilin E = innerSL ℝ := rfl

@[simp]
theorem innerBilin_apply (v w : E) : innerBilin E v w = ⟪v, w⟫_ℝ := rfl

theorem innerBilin_symm (v w : E) : innerBilin E v w = innerBilin E w v :=
  real_inner_comm w v

variable {lam mu : ℝ} {a a' : (E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] ℝ} {B : E →L[ℝ] E →L[ℝ] ℝ}

/-- The value of an elliptic functional at the inner product, its trace, controls its values at all
symmetric forms. -/
theorem abs_apply_le (h : EllipticFunctional lam a) (hs : ∀ v w, B v w = B w v) :
    |a B| ≤ ‖B‖ * a (innerBilin E) := by
  have key : ∀ C : E →L[ℝ] E →L[ℝ] ℝ, (∀ v w, C v w = C w v) → a C ≤ ‖C‖ * a (innerBilin E) := by
    intro C hC
    have := h.apply_mono (B := C) (B' := ‖C‖ • innerBilin E) hC
      (fun v w => by simp [real_inner_comm]) (fun v => ?_)
    · simpa using this
    · have h1 := (le_abs_self _).trans (C.le_opNorm₂ v v)
      simpa [real_inner_self_eq_norm_sq, pow_two, mul_assoc] using h1
  refine abs_le.2 ⟨?_, key B hs⟩
  have := key (-B) (fun v w => by simp [hs v w])
  have hn : ‖-B‖ = ‖B‖ := norm_neg B
  rw [bilinFunctional_neg, hn] at this
  linarith

/-- The trace of an elliptic functional is at least the constant of ellipticity. -/
theorem le_apply_innerBilin [Nontrivial E] (h : EllipticFunctional lam a) :
    lam ≤ a (innerBilin E) := by
  obtain ⟨e, he⟩ := exists_norm_eq E zero_le_one
  have := h (-innerBilin E) (fun v w => by simp [real_inner_comm])
    (fun v => by simp) e he.le
  simp only [bilinFunctional_neg, neg_apply, innerBilin_apply, real_inner_self_eq_norm_sq,
    he] at this
  linarith

theorem apply_innerBilin_nonneg (h : EllipticFunctional lam a) : 0 ≤ a (innerBilin E) := by
  have := h.apply_nonpos (B := -innerBilin E)
    (fun v w => by simp [real_inner_comm])
    (fun v => by simp)
  rw [bilinFunctional_neg] at this
  linarith

/-- For complete `E` the constant `lam * ‖ℓ‖ ^ 2`. -/
theorem mul_norm_sq_le_apply_smulRight [CompleteSpace E] (h : EllipticFunctional lam a)
    (ℓ : E →L[ℝ] ℝ) : lam * ‖ℓ‖ ^ 2 ≤ a (ℓ.smulRight ℓ) := by
  set y := (InnerProductSpace.toDual ℝ E).symm ℓ with hy
  have hℓ : ∀ w, ℓ w = ⟪y, w⟫_ℝ := fun w => InnerProductSpace.toDual_symm_apply.symm
  have hn : ‖y‖ = ‖ℓ‖ := by simp [hy]
  rcases eq_or_ne ‖ℓ‖ 0 with h0 | h0
  · simpa [h0] using h.apply_smulRight_nonneg ℓ
  · have he : ‖‖ℓ‖⁻¹ • y‖ ≤ 1 := by
      rw [norm_smul, norm_inv, norm_norm, hn, inv_mul_cancel₀ h0]
    have := h.mul_sq_le_apply_smulRight ℓ he
    have h1 : ℓ (‖ℓ‖⁻¹ • y) = ‖ℓ‖ := by
      rw [hℓ, real_inner_smul_right, real_inner_self_eq_norm_sq, hn]
      field_simp
    rwa [h1] at this

end EllipticFunctional

variable [FiniteDimensional ℝ E]

/-- A symmetric positive semidefinite bilinear form is a sum of squares of covectors. -/
theorem exists_eq_sum_smulRight {B : E →L[ℝ] E →L[ℝ] ℝ} (hs : ∀ v w, B v w = B w v)
    (hB : ∀ v, 0 ≤ B v v) :
    ∃ (m : ℕ) (ℓ : Fin m → E →L[ℝ] ℝ), B = ∑ i, (ℓ i).smulRight (ℓ i) := by
  have := FiniteDimensional.completeSpace ℝ E
  set T : E →L[ℝ] E := InnerProductSpace.continuousLinearMapOfBilin B
  have hT : ∀ v w, ⟪T v, w⟫_ℝ = B v w := InnerProductSpace.continuousLinearMapOfBilin_apply B
  have hpos : T.IsPositive := by
    refine ⟨fun v w => ?_, fun v => ?_⟩
    · have h1 := hT v w
      have h2 := hT w v
      rw [real_inner_comm] at h2
      exact h1.trans ((hs v w).trans h2.symm)
    · have h1 := hT v v
      simpa [ContinuousLinearMap.reApplyInnerSelf, h1] using hB v
  obtain ⟨m, y, hy⟩ := ContinuousLinearMap.isPositive_iff_eq_sum_rankOne.1 hpos
  refine ⟨m, fun i => EllipticFunctional.innerBilin E (y i), ?_⟩
  ext v w
  rw [← hT, hy]
  simp [sum_inner, real_inner_smul_left]

/-- **Ellipticity in terms of covectors**: `EllipticFunctional lam a` holds if and only if
`lam * ‖ℓ‖ ^ 2 ≤ a (ℓ ⊗ ℓ)` for all `ℓ`. -/
theorem ellipticFunctional_iff {lam : ℝ} (hl : 0 ≤ lam) {a : (E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] ℝ} :
    EllipticFunctional lam a ↔ ∀ ℓ : E →L[ℝ] ℝ, lam * ‖ℓ‖ ^ 2 ≤ a (ℓ.smulRight ℓ) := by
  have := FiniteDimensional.completeSpace ℝ E
  refine ⟨fun h ℓ => h.mul_norm_sq_le_apply_smulRight ℓ, fun h B hs hB e he => ?_⟩
  obtain ⟨m, ℓ, hℓ⟩ := exists_eq_sum_smulRight (B := -B) (fun v w => by simp [hs v w])
    (fun v => by simpa using hB v)
  have h1 : lam * -B e e ≤ a (-B) := by
    have h2 : -B e e = ∑ i, ℓ i e ^ 2 := by
      have := congrArg (fun C : E →L[ℝ] E →L[ℝ] ℝ => C e e) hℓ
      simpa [pow_two] using this
    rw [h2, hℓ, map_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => le_trans ?_ (h (ℓ i))
    refine mul_le_mul_of_nonneg_left ?_ hl
    have h3 : |ℓ i e| ≤ ‖ℓ i‖ :=
      ((ℓ i).le_opNorm e).trans (mul_le_of_le_one_right (norm_nonneg _) he)
    exact sq_le_sq' (by linarith [abs_le.1 h3]) (abs_le.1 h3).2
  rw [bilinFunctional_neg] at h1
  linarith

/-! ### Matrices and the Laplace operator -/

namespace EllipticFunctional

variable {ι : Type*} [Fintype ι]

omit [FiniteDimensional ℝ E] in
/-- The functional `B ↦ ∑ M i j * B (e i) (e j)` of a matrix `M`, in an orthonormal basis `e`. -/
noncomputable def ofMatrix (e : OrthonormalBasis ι ℝ E) (M : Matrix ι ι ℝ) :
    (E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] ℝ := ∑ i, ∑ j, M i j • evalBilin (e i) (e j)

omit [FiniteDimensional ℝ E] in
theorem ofMatrix_apply (e : OrthonormalBasis ι ℝ E) (M : Matrix ι ι ℝ)
    (B : E →L[ℝ] E →L[ℝ] ℝ) : ofMatrix e M B = ∑ i, ∑ j, M i j * B (e i) (e j) := by
  simp [ofMatrix, sum_apply]

/-- For the functional of a matrix, `EllipticFunctional` is the usual condition of ellipticity. -/
theorem ofMatrix_iff (e : OrthonormalBasis ι ℝ E) (M : Matrix ι ι ℝ) {lam : ℝ} (hl : 0 ≤ lam) :
    EllipticFunctional lam (ofMatrix e M) ↔
      ∀ ξ : ι → ℝ, lam * ∑ i, ξ i ^ 2 ≤ ∑ i, ∑ j, M i j * ξ i * ξ j := by
  have hc := FiniteDimensional.completeSpace ℝ E
  have key : ∀ ℓ : E →L[ℝ] ℝ, ‖ℓ‖ ^ 2 = ∑ i, ℓ (e i) ^ 2 := by
    intro ℓ
    have h1 := e.sum_sq_norm_inner_right ((InnerProductSpace.toDual ℝ E).symm ℓ)
    simp only [LinearIsometryEquiv.norm_map] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [real_inner_comm, InnerProductSpace.toDual_symm_apply, Real.norm_eq_abs, sq_abs]
  rw [ellipticFunctional_iff hl]
  constructor
  · intro h ξ
    have h1 := h (innerBilin E (∑ i, ξ i • e i))
    have h2 : ∀ i, innerBilin E (∑ j, ξ j • e j) (e i) = ξ i := fun i => by
      classical
      rw [innerBilin_apply, sum_inner]
      simp [real_inner_smul_left, e.inner_eq_ite]
    rw [key, ofMatrix_apply] at h1
    simpa only [ContinuousLinearMap.smulRight_apply, smul_apply, h2, smul_eq_mul,
      mul_assoc] using h1
  · intro h ℓ
    rw [key, ofMatrix_apply]
    simpa [mul_assoc] using h fun i => ℓ (e i)

/-- The functional of the Laplace operator, the trace of a bilinear form. -/
noncomputable def laplace (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] : (E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] ℝ :=
  ∑ i, evalBilin (stdOrthonormalBasis ℝ E i) (stdOrthonormalBasis ℝ E i)

/-- The trace can be computed in every orthonormal basis. -/
theorem laplace_apply (e : OrthonormalBasis ι ℝ E) (B : E →L[ℝ] E →L[ℝ] ℝ) :
    laplace E B = ∑ i, B (e i) (e i) := by
  have h := (InnerProductSpace.canonicalCovariantTensor_eq_sum E
    (stdOrthonormalBasis ℝ E)).symm.trans (InnerProductSpace.canonicalCovariantTensor_eq_sum E e)
  have h' := congrArg (TensorProduct.lift
    ((ContinuousLinearMap.coeLM ℝ).comp (B : E →ₗ[ℝ] E →L[ℝ] ℝ))) h
  simpa [laplace, sum_apply] using h'

theorem laplace_smulRight (ℓ : E →L[ℝ] ℝ) : laplace E (ℓ.smulRight ℓ) = ‖ℓ‖ ^ 2 := by
  have hc := FiniteDimensional.completeSpace ℝ E
  have h1 := (stdOrthonormalBasis ℝ E).sum_sq_norm_inner_right
    ((InnerProductSpace.toDual ℝ E).symm ℓ)
  simp only [LinearIsometryEquiv.norm_map] at h1
  rw [← h1, laplace_apply (stdOrthonormalBasis ℝ E)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [real_inner_comm, InnerProductSpace.toDual_symm_apply, Real.norm_eq_abs, sq_abs]
  simp [pow_two]

/-- The Laplace operator is elliptic with the constant `1`. -/
theorem ellipticFunctional_laplace : EllipticFunctional 1 (laplace E) :=
  (ellipticFunctional_iff zero_le_one).2 fun ℓ => by rw [laplace_smulRight, one_mul]

/-- The trace of the inner product is the dimension. -/
theorem laplace_innerBilin : laplace E (innerBilin E) = Module.finrank ℝ E := by
  rw [laplace_apply (stdOrthonormalBasis ℝ E)]
  simp

/-- On the real line. -/
theorem laplace_real (B : ℝ →L[ℝ] ℝ →L[ℝ] ℝ) : laplace ℝ B = B 1 1 := by
  simp [laplace_apply (OrthonormalBasis.singleton (Fin 1) ℝ)]

end EllipticFunctional

namespace SecondOrderOp

open EllipticFunctional Laplacian

/-- The Laplace operator. -/
noncomputable def laplacian (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] : SecondOrderOp E := ⟨fun _ => laplace E, fun _ => 0, fun _ => 0⟩

/-- `SecondOrderOp.laplacian` is the Laplace operator of Mathlib. -/
theorem laplacian_app (u : E → ℝ) (x : E) : (laplacian E).app u x = (Δ u) x := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  simp [app, laplacian, laplace_apply (stdOrthonormalBasis ℝ E), iteratedFDeriv_two_apply]

/-- On the real line the Laplace operator is the second derivative. -/
theorem laplacian_app_real (u : ℝ → ℝ) (x : ℝ) : (laplacian ℝ).app u x = deriv (deriv u) x := by
  rw [laplacian_app, InnerProductSpace.laplacian_eq_iteratedDeriv_real, iteratedDeriv_succ,
    iteratedDeriv_one]

omit [FiniteDimensional ℝ E] in
/-- The derivatives of `‖y - p‖ ^ 2`. -/
theorem hasFDerivAt_norm_sub_sq (p x : E) :
    HasFDerivAt (fun y => ‖y - p‖ ^ 2) ((2 : ℝ) • innerBilin E (x - p)) x := by
  have := ((hasStrictFDerivAt_norm_sq (x - p)).hasFDerivAt).comp x ((hasFDerivAt_id x).sub_const p)
  refine this.congr_fderiv ?_
  ext v
  simp [two_mul]

omit [FiniteDimensional ℝ E] in
/-- The second derivative of `‖y - p‖ ^ 2`. -/
theorem hasFDerivAt_innerBilin_sub (p x : E) :
    HasFDerivAt (fun y : E => (2 : ℝ) • innerBilin E (y - p))
      ((2 : ℝ) • innerBilin E : E →L[ℝ] E →L[ℝ] ℝ) x := by
  have h : HasFDerivAt (fun y : E => innerBilin E (y - p)) (innerBilin E) x :=
    (innerBilin E).hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const p)
  exact h.const_smul (2 : ℝ)

/-- `Δ ‖x - p‖² = 2 n`. -/
theorem laplacian_app_norm_sub_sq (p x : E) :
    (laplacian E).app (fun y => ‖y - p‖ ^ 2) x = 2 * Module.finrank ℝ E := by
  rw [app_eq _ (Eventually.of_forall fun y => hasFDerivAt_norm_sub_sq p y)
    (hasFDerivAt_innerBilin_sub p x)]
  simp [laplacian, laplace_innerBilin]

end SecondOrderOp

end InnerProductSpace
