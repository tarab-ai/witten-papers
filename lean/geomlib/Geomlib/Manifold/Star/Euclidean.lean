/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Manifold.L2.Examples
import Geomlib.Manifold.Star.Examples
import Geomlib.Manifold.Star.SmoothCodiff

/-!
# The star operator and the codifferential on a Euclidean space

On a Euclidean space `V` with a constant orientation the star operator on forms is the star operator
on `V` at every point; in the plane `*(u dx) = u dy`. As a test of the signs we compute
`(-1)^(n * k + 1) * d * (u dx)` on the line from the definitions. The result is `-u'`, the same as
the codifferential that was computed by integration by parts in `FormExamples.weakCodiff_smul_dt`.
-/

open Set Filter MeasureTheory Module Bundle
open ContinuousAlternatingMap (oneWedge)
open scoped Manifold Topology ManifoldOrientation

section euclidean

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {k l : ℕ}

/-- The metric of a Euclidean space is smooth. -/
theorem isContDiffMetric_euclidean {r : WithTop ℕ∞} (hr : r ≤ ((⊤ : ℕ∞) : WithTop ℕ∞)) :
    IsContDiffMetric 𝓘(ℝ, V) V r := isContDiffMetric_of_isContMDiffRiemannianBundle hr

/-- **On a Euclidean space** with a constant orientation the star operator, computed in the tangent
space at `x`, is the star operator on `V`. -/
theorem formStar_tangentSpace (o : Orientation ℝ V (Fin (finrank ℝ V))) (h : l + k = finrank ℝ V)
    (ω : V → V [⋀^Fin k]→L[ℝ] F) (x : V) :
    formStar (I := 𝓘(ℝ, V)) (fun _ => o) h ω x = hodgeStar o h (ω x) := by
  have h1 := hodgeStar_map (V := TangentSpace 𝓘(ℝ, V) x) o (tangentSpaceIsometry x) h (ω x)
  have h2 : Orientation.map (Fin (finrank ℝ V)) (tangentSpaceIsometry x).toLinearEquiv o = o :=
    DFunLike.congr_fun (Orientation.map_refl (R := ℝ) (M := V) (Fin (finrank ℝ V))) o
  rw [h2] at h1
  exact h1

/-- **The dimension as a number**: for an orientation indexed by `Fin d`, for example `d = 2`, the
oriented manifold is `ManifoldOrientation.const o.toFinrank`. The star operator on forms is the one
of `o` at every point. -/
theorem formStar_const_toFinrank {d : ℕ} [h : Fact (finrank ℝ V = d)] (o : Orientation ℝ V (Fin d))
    (hd : l + k = finrank ℝ V) (ω : V → V [⋀^Fin k]→L[ℝ] F) (x : V) :
    formStar (ManifoldOrientation.const o.toFinrank).toFun hd ω x =
      hodgeStar o (hd.trans h.out) (ω x) :=
  (formStar_tangentSpace o.toFinrank hd ω x).trans (hodgeStar_toFinrank o hd (ω x))

end euclidean

namespace FormExamples

/-! ### The plane -/

/-- **`*(u dx) = u dy` on the plane**, as forms on a manifold. The orientation is given on `Fin 2`,
as usual for the plane. -/
theorem formStar_plane_smul_dx {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [Fact (finrank ℝ V = 2)] (b : OrthonormalBasis (Fin 2) ℝ V)
    (h : 1 + 1 = finrank ℝ V) (u : V → ℝ) (x : V) :
    formStar (ManifoldOrientation.const b.toBasis.orientation.toFinrank).toFun h
      (fun x => u x • dual b 0 (one V)) x = u x • dual b 1 (one V) :=
  (formStar_const_toFinrank _ h _ x).trans ((hodgeStar_smul _ _ _ _).trans
    (congrArg (u x • ·) (star_plane_dx b rfl)))

/-- The plane `ℝ²` with the standard basis. -/
example (u : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    let b := EuclideanSpace.basisFun (Fin 2) ℝ
    formStar (ManifoldOrientation.const b.toBasis.orientation.toFinrank).toFun (by simp)
      (fun x => u x • dual b 0 (one _)) x = u x • dual b 1 (one _) :=
  formStar_plane_smul_dx _ _ u x

/-! ### Orientations of the line -/

/-- **An orientation cannot jump.** A field of orientations of the line that is `o` at the point `1`
and `-o` at the point `-1` is not an orientation of the line. -/
theorem not_isOrientationOn_of_eq_neg (o : Orientation ℝ ℝ (Fin (finrank ℝ ℝ)))
    {s : ℝ → Orientation ℝ ℝ (Fin (finrank ℝ ℝ))} (h1 : s 1 = o) (h2 : s (-1) = -o) :
    ¬IsOrientationOn 𝓘(ℝ, ℝ) s univ := fun h => by
  rcases h.eq_or_eq_neg (ManifoldOrientation.const o).isOrientationOn isPreconnected_univ
    with h | h
  · exact Module.Ray.ne_neg_self o ((h (-1) (mem_univ _)).symm.trans h2)
  · exact Module.Ray.ne_neg_self o (h1.symm.trans (h 1 (mem_univ _)))

/-! ### The codifferential on the line -/

/-- The number `1` as an orthonormal basis of the line. -/
private theorem exists_orthonormalBasis_eq_one {d : ℕ} (h : 0 + 1 = d) :
    ∃ b : OrthonormalBasis (Fin d) ℝ ℝ, (b : Fin d → ℝ) = fun _ => 1 := by
  refine ⟨(OrthonormalBasis.singleton (Fin 1) ℝ).reindex (finCongr ((zero_add 1).symm.trans h)),
    funext fun i => ?_⟩
  simp

/-- `*(a dx) = ± a` on the line, with the sign `vol(1)`. -/
theorem hodgeStar_smul_dt {d : ℕ} [Fact (finrank ℝ ℝ = d)] (o : Orientation ℝ ℝ (Fin d))
    (h : 0 + 1 = d) (a : ℝ) :
    hodgeStar o h (a • dt) = const ℝ (a * volForm o fun _ => 1) := by
  obtain ⟨b, hb⟩ := exists_orthonormalBasis_eq_one h
  subst h
  refine ContinuousAlternatingMap.ext fun w => ?_
  rw [hodgeStar_top_apply o rfl _ b, hb, _root_.smul_apply, dt_apply, smul_eq_mul, smul_eq_mul,
    mul_one, mul_comm]
  rfl

theorem volForm_one_mul_self {d : ℕ} [Fact (finrank ℝ ℝ = d)] (o : Orientation ℝ ℝ (Fin d))
    (h : 0 + 1 = d) : (volForm o fun _ => 1) * (volForm o fun _ => 1) = 1 := by
  obtain ⟨b, hb⟩ := exists_orthonormalBasis_eq_one h
  rw [← hb]
  exact volForm_apply_sq o b

/-- `du = u' dx` on the line. -/
theorem mextDeriv_const_comp (u : ℝ → ℝ) (x : ℝ) :
    mextDeriv 𝓘(ℝ, ℝ) (fun x => const ℝ (u x)) x = deriv u x • dt := by
  rw [mextDeriv_eq_extDeriv]
  refine (congrFun (extDeriv_zeroForm u) x).trans (ContinuousAlternatingMap.ext fun v => ?_)
  change fderiv ℝ u x (v 0) = deriv u x * dt v
  rw [dt_apply, fderiv_eq_smul_deriv, smul_eq_mul, mul_comm]

/-- **The sign on the line**: `(-1)^(n * k + 1) * d * (u dx) = -u'`, where `n = k = 0`, for both
orientations. The left side is computed from the definitions. -/
theorem starDStar_smul_dt (o : Orientation ℝ ℝ (Fin (finrank ℝ ℝ)))
    (h : 0 + (0 + 1) = finrank ℝ ℝ) (u : ℝ → ℝ) (x : ℝ) :
    starDStar (I := 𝓘(ℝ, ℝ)) (fun _ => o) h (fun x => u x • dt) x = const ℝ (-deriv u x) := by
  set s : ℝ := volForm o fun _ => 1
  have hs : s * s = 1 := volForm_one_mul_self o h
  have h1 : formStar (I := 𝓘(ℝ, ℝ)) (fun _ => o) h (fun x => u x • dt) =
      fun x => const ℝ (u x * s) := funext fun x =>
    (formStar_tangentSpace o h (fun x => u x • dt) x).trans (hodgeStar_smul_dt o h (u x))
  have h2 : mextDeriv 𝓘(ℝ, ℝ) (formStar (I := 𝓘(ℝ, ℝ)) (fun _ => o) h fun x => u x • dt) =
      fun x => (deriv u x * s) • dt := by
    rw [h1]
    exact funext fun x => (mextDeriv_const_comp _ x).trans (by rw [deriv_mul_const_field])
  have h3 : formStar (I := 𝓘(ℝ, ℝ)) (fun _ => o) h
      (mextDeriv 𝓘(ℝ, ℝ) (formStar (I := 𝓘(ℝ, ℝ)) (fun _ => o) h fun x => u x • dt)) x =
        const ℝ (deriv u x) := by
    rw [h2]
    refine (formStar_tangentSpace o h (fun x => (deriv u x * s) • dt) x).trans
      ((hodgeStar_smul_dt o h _).trans ?_)
    rw [mul_assoc, hs, mul_one]
  refine (congrArg (fun β : ℝ [⋀^Fin 0]→L[ℝ] ℝ => (-1 : ℝ) ^ (0 * 0 + 1) • β) h3).trans ?_
  rw [smul_const]
  congr 1
  ring

/-- **A second proof of `weakCodiff_smul_dt`**, by the star operator: `δ(u dx) = -u'`. -/
theorem weakCodiff_smul_dt_of_star {u : ℝ → ℝ} (hu : ContDiff ℝ 1 u) :
    MHasWeakCodiff 𝓘(ℝ, ℝ) univ volume (fun x => u x • dt) fun x => const ℝ (-deriv u x) := by
  have h : 0 + (0 + 1) = finrank ℝ ℝ := by simp
  let o : Orientation ℝ ℝ (Fin (finrank ℝ ℝ)) := (finBasis ℝ ℝ).orientation
  have h1 : ContMDiffFormOn 𝓘(ℝ, ℝ) 1 (fun x : ℝ => u x • dt) univ :=
    .of_charts (by simp) fun x _ => ⟨_, IsSmoothChart.refl, mem_univ x, by
      rw [formInChart_refl]
      exact (hu.smul contDiff_const).contDiffAt⟩
  have h2 := mhasWeakCodiff_starDStar h1 (ManifoldOrientation.const o).isOrientationOn
    (isContDiffMetric_euclidean (by simp)) h
  rw [riemannianVolume_eq_volume] at h2
  exact h2.congr_ae (Eventually.of_forall fun _ _ => rfl)
    (Eventually.of_forall fun x _ => starDStar_smul_dt o h u x)

end FormExamples
