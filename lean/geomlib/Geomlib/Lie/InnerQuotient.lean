/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Lie.CosetVolume
import Geomlib.Metric.InnerDistance

/-!
# Quotients `G / H` with the quotient metric

`G` is a closed group in a normed algebra `A`, and the multiplications by its elements preserve the
norm. The distance on `G` is `innerDist`, the infimum of the lengths of the curves in `G`; it is
invariant under left and right multiplications. The distance of the cosets `a H` and `b H` in the
quotient metric with the factor `c` is `c inf_h d(a, b h)`.

## Main statements

* `exists_innerEDist_le`: for points of `G` with a small distance in `A` the inner distance is at
  most `K` times the distance in `A`, for every `K > 1`.
* `isCosetMap_inner`: the map to a quotient with this distance is a coset map in the sense of
  `IsCosetMap`, with the same constant `c`.
* `exists_inner_quotient`: the quotient exists as a metric space.
-/

open MeasureTheory Set Filter Metric Module NormedSpace
open scoped ENNReal NNReal Topology unitInterval

noncomputable section

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] {G H : Submonoid A}

omit [NormedAlgebra ℝ A] in
/-- The distance is invariant under left multiplication. -/
theorem dist_mul_left_of_mem (hGi : IsIsometricGroup G) (g a b : G) :
    dist (g * a) (g * b) = dist a b := by
  rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm, Submonoid.coe_mul,
    Submonoid.coe_mul, ← mul_sub, hGi.norm_mul_left g g.2]

omit [NormedAlgebra ℝ A] in
/-- The distance is invariant under right multiplication. -/
theorem dist_mul_right_of_mem (hGi : IsIsometricGroup G) (g a b : G) :
    dist (a * g) (b * g) = dist a b := by
  rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm, Submonoid.coe_mul,
    Submonoid.coe_mul, ← sub_mul, hGi.norm_mul_right g g.2]

omit [NormedAlgebra ℝ A] in
/-- The inner distance is invariant under left multiplication. -/
theorem innerEDist_mul_left (hGi : IsIsometricGroup G) (g a b : G) :
    innerEDist (g * a) (g * b) = innerEDist a b := by
  have h : ∀ g : G, LipschitzWith 1 fun x : G => g * x := fun g =>
    LipschitzWith.of_dist_le_mul fun a b => by
      rw [dist_mul_left_of_mem hGi, NNReal.coe_one, one_mul]
  obtain ⟨g', -, h2⟩ := hGi.exists_inv' g
  refine le_antisymm (innerEDist_map_le (h g) a b) ?_
  have h3 := innerEDist_map_le (h g') (g * a) (g * b)
  rwa [← mul_assoc, ← mul_assoc, h2, one_mul, one_mul] at h3

omit [NormedAlgebra ℝ A] in
/-- The inner distance is invariant under right multiplication. -/
theorem innerEDist_mul_right (hGi : IsIsometricGroup G) (g a b : G) :
    innerEDist (a * g) (b * g) = innerEDist a b := by
  have h : ∀ g : G, LipschitzWith 1 fun x : G => x * g := fun g =>
    LipschitzWith.of_dist_le_mul fun a b => by
      rw [dist_mul_right_of_mem hGi, NNReal.coe_one, one_mul]
  obtain ⟨g', h1, -⟩ := hGi.exists_inv' g
  refine le_antisymm (innerEDist_map_le (h g) a b) ?_
  have h3 := innerEDist_map_le (h g') (a * g) (b * g)
  rwa [mul_assoc, mul_assoc, h1, mul_one, mul_one] at h3

variable [FiniteDimensional ℝ A]

section exp

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {ι : F →ₗᵢ[ℝ] A}

/-- The curve `t ↦ g exp (t ι x)` has the length at most `|x|`. -/
theorem innerEDist_mul_map_le (hGi : IsIsometricGroup G) (hG : IsExpChart G ι) (g : G) (x : F) :
    innerEDist g (g * hG.map x) ≤ ‖x‖₊ := by
  have := FiniteDimensional.completeSpace ℝ A
  have h1 : ∀ s t : ℝ, ‖exp (s • ι x) - exp (t • ι x)‖ ≤ ‖x‖ * ‖s - t‖ := fun s t => by
    refine convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le (𝕜 := ℝ)
      (f := fun u : ℝ => exp (u • ι x)) (f' := fun u => exp (u • ι x) * ι x)
      (fun u _ => (hasDerivAt_exp_smul_const (ι x) u).hasDerivWithinAt) (fun u _ => ?_)
      (mem_univ t) (mem_univ s)
    rw [← map_smul, hGi.norm_mul_left _ (hG.exp_mem _), ι.norm_map]
  have h2 : LipschitzWith ‖x‖₊ fun t : I => g * hG.map ((t : ℝ) • x) :=
    LipschitzWith.of_dist_le_mul fun s t => by
      rw [dist_mul_left_of_mem hGi, Subtype.dist_eq, dist_eq_norm, Subtype.dist_eq, dist_eq_norm]
      change ‖exp (ι ((s : ℝ) • x)) - exp (ι ((t : ℝ) • x))‖ ≤ _
      rw [map_smul, map_smul]
      exact h1 s t
  let γ : Path g (g * hG.map x) :=
    { toFun := fun t => g * hG.map ((t : ℝ) • x)
      continuous_toFun := h2.continuous
      source' := by
        refine Subtype.ext ?_
        change (g : A) * exp (ι ((0 : ℝ) • x)) = g
        rw [zero_smul, map_zero, exp_zero, mul_one]
      target' := by
        change g * hG.map ((1 : ℝ) • x) = _
        rw [one_smul] }
  exact innerEDist_le_of_lipschitz γ h2

/-- For near points of `G` the inner distance is nearly the distance in `A`. -/
theorem exists_innerEDist_le (hGi : IsIsometricGroup G) (hG : IsExpChart G ι) {K : ℝ}
    (hK : 1 < K) : ∃ δ > 0, ∀ a b : G, dist a b < δ →
      innerEDist a b ≤ ENNReal.ofReal (K * dist a b) := by
  obtain ⟨r, hr, h1⟩ := (hasStrictFDerivAt_exp_comp ι).exists_bilipschitz one_pos
    (fun x => (ι.norm_map x).trans (one_mul _).symm) hK
  obtain ⟨δ, hδ, h2⟩ := Metric.mem_nhdsWithin_iff.1 (hG.image_mem _ (ball_mem_nhds 0 hr))
  refine ⟨δ, hδ, fun a b hab => ?_⟩
  obtain ⟨a', ha1, ha2⟩ := hGi.exists_inv' a
  have h3 : ‖((a' * b : G) : A) - 1‖ = dist a b := by
    rw [← dist_mul_left_of_mem hGi a' a b, ha2, dist_comm, Subtype.dist_eq, dist_eq_norm]
    rfl
  obtain ⟨x, hx, hxb⟩ := h2 ⟨by rwa [mem_ball, dist_eq_norm, h3], (a' * b).2⟩
  have h4 : b = a * hG.map x := by
    have h5 : hG.map x = a' * b := Subtype.ext hxb
    rw [h5, ← mul_assoc, ha1, one_mul]
  have h5 := (h1 x hx 0 (mem_ball_self hr)).1
  change exp (ι x) = ((a' * b : G) : A) at hxb
  rw [map_zero, exp_zero, sub_zero, one_mul, hxb, h3] at h5
  calc innerEDist a b = innerEDist a (a * hG.map x) := by rw [← h4]
    _ ≤ ‖x‖₊ := innerEDist_mul_map_le hGi hG a x
    _ = ENNReal.ofReal ‖x‖ := (ofReal_norm x).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal h5

/-- In a connected group the inner distance is finite. -/
theorem innerEDist_ne_top_of_isExpChart [PreconnectedSpace G] (hGi : IsIsometricGroup G)
    (hG : IsExpChart G ι) (a b : G) : innerEDist a b ≠ ⊤ := by
  obtain ⟨δ, hδ, h⟩ := exists_innerEDist_le hGi hG one_lt_two
  refine innerEDist_ne_top (fun x => ⟨ball x δ, ball_mem_nhds x hδ, fun y hy => ?_⟩) a b
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (h x y (by rwa [dist_comm]))

end exp

/-! ### The quotient -/

omit [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] in
/-- The inner distances to a family of points are bounded below. -/
theorem bddBelow_innerDist {κ : Type*} (a : G) (f : κ → G) :
    BddBelow (range fun h => innerDist a (f h)) :=
  ⟨0, by rintro _ ⟨h, rfl⟩; exact ENNReal.toReal_nonneg⟩

omit [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] in
/-- The distance is at most the inner distance, if the latter is finite. -/
theorem dist_le_innerDist {a b : G} (h : innerEDist a b ≠ ⊤) : dist a b ≤ innerDist a b := by
  rw [dist_edist]
  exact ENNReal.toReal_mono h (edist_le_innerEDist a b)

variable {F₁ F₂ : Type*} [NormedAddCommGroup F₁] [InnerProductSpace ℝ F₁]
  [NormedAddCommGroup F₂] [InnerProductSpace ℝ F₂] {ι : WithLp 2 (F₁ × F₂) →ₗᵢ[ℝ] A}

/-- **The quotient with the distance `c inf_h d(a, b h)` is a homogeneous space** in the sense of
`IsCosetMap`. -/
theorem isCosetMap_inner {B : Type*} [MetricSpace B] {c : ℝ≥0} (hc : 0 < c) {q : G → B}
    (hGi : IsIsometricGroup G) (hHi : IsIsometricGroup H) (hHG : H ≤ G) (hG : IsExpChart G ι)
    (hH : IsExpChart H (ι.comp (l2Inr F₁ F₂))) (hfin : ∀ a b : G, innerEDist a b ≠ ⊤)
    (hs : Function.Surjective q)
    (hq : ∀ a b : G, dist (q a) (q b) = c * ⨅ h : H, innerDist a (b * ⟨h, hHG h.2⟩)) :
    IsCosetMap hG H c q where
  surjective := hs
  dist_mul g a b := by
    rw [hq, hq]
    congr 1
    refine iInf_congr fun h => ?_
    rw [innerDist, mul_assoc, innerEDist_mul_left hGi]
    rfl
  eq_iff a b := by
    constructor
    · intro h
      obtain ⟨b', h1, h2⟩ := hGi.exists_inv' b
      have h3 : ⨅ h : H, innerDist a (b * ⟨h, hHG h.2⟩) = 0 := by
        have h4 := hq a b
        rw [h, dist_self] at h4
        exact (mul_eq_zero.1 h4.symm).resolve_left (by exact_mod_cast hc.ne')
      have h4 : ((b' * a : G) : A) ∈ closure (H : Set A) := by
        refine Metric.mem_closure_iff.2 fun ε hε => ?_
        obtain ⟨h, hh⟩ := exists_lt_of_ciInf_lt (h3.trans_lt hε)
        refine ⟨h, h.2, ?_⟩
        have h5 := (dist_le_innerDist (hfin _ _)).trans_lt hh
        rwa [← dist_mul_left_of_mem hGi b', ← mul_assoc, h2, one_mul] at h5
      rw [hHi.isClosed.closure_eq] at h4
      obtain ⟨h', hh', h5, h6⟩ := hHi.exists_inv _ h4
      refine ⟨h', hh', ?_⟩
      have h7 : (b : A) * b' = 1 := congrArg Subtype.val h1
      calc (b : A) = b * ((b' * a : G) * h') := by rw [h5, mul_one]
        _ = a * h' := by rw [Submonoid.coe_mul, ← mul_assoc, ← mul_assoc, h7, one_mul]
    · rintro ⟨h, hh, h1⟩
      obtain ⟨h', hh', h2, h3⟩ := hHi.exists_inv h hh
      refine dist_le_zero.1 ?_
      rw [hq]
      refine mul_nonpos_of_nonneg_of_nonpos c.coe_nonneg
        ((ciInf_le (bddBelow_innerDist a _) ⟨h', hh'⟩).trans (le_of_eq ?_))
      have h4 : b * ⟨h', hHG hh'⟩ = a := Subtype.ext (by
        change (b : A) * h' = a
        rw [h1, mul_assoc, h2, mul_one])
      rw [h4, innerDist, innerEDist_self, ENNReal.toReal_zero]
  similar K hK := by
    set L := √K with hL
    have hL1 : 1 < L := by rw [hL, Real.lt_sqrt one_pos.le]; simpa using hK
    have hL0 : 0 < L := one_pos.trans hL1
    have hLK : L * L = K := Real.mul_self_sqrt (one_pos.trans hK).le
    have hK0 : 0 < K := one_pos.trans hK
    obtain ⟨r, hr, δ, hδ, h1⟩ := exists_mul_bilipschitz hHi hH hL1
    obtain ⟨δ', hδ', h2⟩ := exists_innerEDist_le hGi hG hL1
    set s : ℝ := min r (min (δ / (4 * (1 + L))) (δ' / (4 * L))) with hs
    refine ⟨s, lt_min hr (lt_min (by positivity) (by positivity)), fun x hx y hy => ?_⟩
    have hx1 := ball_subset_ball (min_le_left _ _) hx
    have hy1 := ball_subset_ball (min_le_left _ _) hy
    have hxy : ‖x - y‖ < 2 * s := by
      have h3 := norm_sub_le x y
      have h4 := mem_ball_zero_iff.1 hx
      have h5 := mem_ball_zero_iff.1 hy
      linarith
    have hs1 : 2 * s * (2 * (1 + L)) ≤ δ := by
      have h3 : s ≤ δ / (4 * (1 + L)) := (min_le_right _ _).trans (min_le_left _ _)
      rw [le_div_iff₀ (by positivity)] at h3
      linarith
    have hs2 : 2 * s * (2 * L) ≤ δ' := by
      have h3 : s ≤ δ' / (4 * L) := (min_le_right _ _).trans (min_le_right _ _)
      rw [le_div_iff₀ (by positivity)] at h3
      linarith
    set a : G := hG.map (l2Inl F₁ F₂ x)
    set b : G := hG.map (l2Inl F₁ F₂ y)
    have hdist : ∀ k ∈ H, ‖(1 : A) - k‖ < δ → ‖x - y‖ ≤ L * ‖(a : A) - b * k‖ := fun k hk h3 => by
      have h4 := (h1 x hx1 y hy1 1 (one_mem H) k hk h3).1
      rw [mul_one] at h4
      refine le_trans (Real.le_sqrt_of_sq_le ?_) h4
      exact le_add_of_nonneg_right (sq_nonneg _)
    have hab : dist a b ≤ L * ‖x - y‖ := by
      have h4 := (h1 x hx1 y hy1 1 (one_mem H) 1 (one_mem H) (by rwa [sub_self, norm_zero])).2
      rw [mul_one, mul_one, sub_self, norm_zero, zero_pow two_ne_zero, add_zero,
        Real.sqrt_sq (norm_nonneg _)] at h4
      rw [Subtype.dist_eq, dist_eq_norm]
      exact h4
    rw [hq]
    constructor
    · have h3 : ‖x - y‖ / K ≤ ⨅ h : H, innerDist a (b * ⟨h, hHG h.2⟩) := by
        refine le_ciInf fun k => (div_le_iff₀' hK0).2 ?_
        have h4 : ‖(a : A) - b * k‖ ≤ innerDist a (b * ⟨k, hHG k.2⟩) := by
          have h5 := dist_le_innerDist (hfin a (b * ⟨k, hHG k.2⟩))
          rwa [Subtype.dist_eq, dist_eq_norm] at h5
        rcases lt_or_ge ‖(1 : A) - k‖ δ with h5 | h5
        · calc ‖x - y‖ ≤ L * ‖(a : A) - b * k‖ := hdist k k.2 h5
            _ ≤ L * innerDist a (b * ⟨k, hHG k.2⟩) := by gcongr
            _ ≤ K * innerDist a (b * ⟨k, hHG k.2⟩) := by
                gcongr
                · exact ENNReal.toReal_nonneg
                · rw [← hLK]
                  exact le_mul_of_one_le_left hL0.le hL1.le
        · have h6 : ‖(1 : A) - k‖ = ‖(b : A) - b * k‖ := by
            rw [← hGi.norm_mul_left b b.2 (1 - k), mul_sub, mul_one]
          have h7 : ‖(b : A) - b * k‖ ≤ ‖(b : A) - a‖ + ‖(a : A) - b * k‖ :=
            norm_sub_le_norm_sub_add_norm_sub _ _ _
          have h8 : ‖(b : A) - a‖ ≤ L * ‖x - y‖ := by
            rwa [dist_comm, Subtype.dist_eq, dist_eq_norm] at hab
          have h9 : ‖x - y‖ ≤ innerDist a (b * ⟨k, hHG k.2⟩) := by nlinarith
          exact h9.trans (le_mul_of_one_le_left (ENNReal.toReal_nonneg) hK.le)
      rw [div_le_iff₀' hK0] at h3
      calc (c : ℝ) * ‖x - y‖ ≤ c * (K * ⨅ h : H, innerDist a (b * ⟨h, hHG h.2⟩)) := by gcongr
        _ = _ := by ring
    · have h3 : innerDist a (b * ⟨(1 : H), hHG (1 : H).2⟩) ≤ L * dist a b := by
        have h4 : b * ⟨((1 : H) : A), hHG (1 : H).2⟩ = b := mul_one b
        rw [h4]
        refine ENNReal.toReal_le_of_le_ofReal (by positivity) (h2 a b ?_)
        nlinarith
      calc (c : ℝ) * ⨅ h : H, innerDist a (b * ⟨h, hHG h.2⟩)
          ≤ c * innerDist a (b * ⟨(1 : H), hHG (1 : H).2⟩) := by
            gcongr
            exact ciInf_le (bddBelow_innerDist a _) (1 : H)
        _ ≤ c * (L * (L * ‖x - y‖)) := by
            gcongr
            exact h3.trans (by gcongr)
        _ = _ := by rw [← mul_assoc L L, hLK]; ring
  exists_near ε hε := by
    refine ⟨c * ε, by positivity, fun g hg => ?_⟩
    rw [hq, mul_lt_mul_iff_right₀ (by exact_mod_cast hc)] at hg
    obtain ⟨h, hh⟩ := exists_lt_of_ciInf_lt hg
    obtain ⟨h', hh', h1, h2⟩ := hHi.exists_inv h h.2
    refine ⟨h', hh', ?_⟩
    rw [one_mul] at hh
    have h3 := (dist_le_innerDist (hfin _ _)).trans_lt hh
    rw [Subtype.dist_eq, dist_eq_norm] at h3
    rwa [← h1, ← sub_mul, hHi.norm_mul_right h' hh']

/-- The metric space of a pseudometric. -/
theorem exists_metric_quotient (X : Type) [PseudoMetricSpace X] :
    ∃ (B : Type) (_ : MetricSpace B) (q : X → B), Function.Surjective q ∧
      ∀ a b : X, dist (q a) (q b) = dist a b :=
  ⟨SeparationQuotient X, inferInstance, SeparationQuotient.mk,
    SeparationQuotient.surjective_mk, fun a b => SeparationQuotient.dist_mk a b⟩

/-- **The quotient `G / H` exists as a metric space.** -/
theorem exists_inner_quotient {A : Type} [NormedRing A] {G H : Submonoid A}
    (hGi : IsIsometricGroup G) (hHi : IsIsometricGroup H) (hHG : H ≤ G)
    (hfin : ∀ a b : G, innerEDist a b ≠ ⊤) (c : ℝ≥0) :
    ∃ (B : Type) (_ : MetricSpace B) (q : G → B), Function.Surjective q ∧
      ∀ a b : G, dist (q a) (q b) = c * ⨅ h : H, innerDist a (b * ⟨h, hHG h.2⟩) := by
  let d : G → G → ℝ := fun a b => ⨅ h : H, innerDist a (b * ⟨h, hHG h.2⟩)
  have h0 : ∀ a b, 0 ≤ d a b := fun a b => Real.iInf_nonneg fun h => ENNReal.toReal_nonneg
  have hle : ∀ a b (h : H), d a b ≤ innerDist a (b * ⟨h, hHG h.2⟩) := fun a b h =>
    ciInf_le (bddBelow_innerDist a _) h
  have hself : ∀ a, d a a = 0 := fun a => by
    refine le_antisymm ((hle a a 1).trans (le_of_eq ?_)) (h0 a a)
    have h4 : a * ⟨((1 : H) : A), hHG (1 : H).2⟩ = a := mul_one a
    rw [h4, innerDist, innerEDist_self, ENNReal.toReal_zero]
  have hcomm : ∀ a b, d a b ≤ d b a := fun a b => le_ciInf fun h => by
    obtain ⟨h', hh', h1, -⟩ := hHi.exists_inv h h.2
    refine (hle a b ⟨h', hh'⟩).trans (le_of_eq ?_)
    have h2 : (a * ⟨h, hHG h.2⟩) * ⟨h', hHG hh'⟩ = a := Subtype.ext (by
      change (a : A) * h * h' = a
      rw [mul_assoc, h1, mul_one])
    rw [innerDist, innerDist, ← innerEDist_mul_right hGi ⟨h', hHG hh'⟩ b, h2, innerEDist_comm]
  have htri : ∀ a b e, d a e ≤ d a b + d b e := fun a b e => by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨h, hh⟩ := exists_lt_of_ciInf_lt (lt_add_of_pos_right (d a b) (half_pos hε))
    obtain ⟨k, hk⟩ := exists_lt_of_ciInf_lt (lt_add_of_pos_right (d b e) (half_pos hε))
    have h1 := hle a e (k * h)
    have h2 : e * ⟨((k * h : H) : A), hHG (k * h).2⟩ = e * ⟨k, hHG k.2⟩ * ⟨h, hHG h.2⟩ :=
      Subtype.ext (mul_assoc (e : A) k h).symm
    have h3 : innerDist a (e * ⟨((k * h : H) : A), hHG (k * h).2⟩) ≤
        innerDist a (b * ⟨h, hHG h.2⟩) + innerDist b (e * ⟨k, hHG k.2⟩) := by
      rw [h2, innerDist, innerDist, innerDist, ← ENNReal.toReal_add (hfin _ _) (hfin _ _),
        ← innerEDist_mul_right hGi ⟨h, hHG h.2⟩ b]
      exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hfin _ _, hfin _ _⟩)
        (innerEDist_triangle _ _ _)
    linarith
  let D : PseudoMetricSpace G :=
    { dist := fun a b => c * d a b
      dist_self := fun a => by
        rw [hself, mul_zero]
      dist_comm := fun a b => congrArg _ (le_antisymm (hcomm a b) (hcomm b a))
      dist_triangle := fun a b e => by
        rw [← mul_add]
        exact mul_le_mul_of_nonneg_left (htri a b e) c.coe_nonneg }
  exact @exists_metric_quotient G D
