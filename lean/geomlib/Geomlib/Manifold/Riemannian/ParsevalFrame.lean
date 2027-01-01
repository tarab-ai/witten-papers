/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Manifold.Riemannian.CurvatureIdentities
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Parseval frames of vector fields on a compact manifold

A compact Riemannian manifold has in general no global orthonormal frame. But there are finitely
many smooth vector fields `U₁, …, U_N` with `u = ∑ ⟪u, Uᵢ⟫ Uᵢ` for all tangent vectors `u`: the
products of local orthonormal frames with functions `χ_α`, `∑ χ_α² = 1`.

## Main definitions

* `IsParsevalFrame I U`: the vector fields `U i` are smooth and `u = ∑ ⟪u, Uᵢ⟫ Uᵢ`.

## Main statements

* `exists_isParsevalFrame`: such a family exists on a compact manifold.
* `IsParsevalFrame.sum_inner_mul_inner`: `∑ ⟪u, Uᵢ⟫ ⟪Uᵢ, v⟫ = ⟪u, v⟫`.
* `IsParsevalFrame.sum_leviCivitaConnection`: the derivative of this identity,
  `∑ (⟪u, ∇_w Uᵢ⟫ ⟪Uᵢ, v⟫ + ⟪u, Uᵢ⟫ ⟪∇_w Uᵢ, v⟫) = 0`.
-/

open Set Filter Module Bundle CovariantDerivative
open scoped Manifold Topology ContDiff

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]

/-- **A Parseval frame**: smooth vector fields `Uᵢ` with `u = ∑ ⟪u, Uᵢ⟫ Uᵢ` for all tangent
vectors `u`. -/
structure IsParsevalFrame {ι : Type*} [Fintype ι] (U : ι → Π x : M, TangentSpace I x) : Prop where
  contMDiff : ∀ i, CMDiff ∞ (T% (U i))
  sum_smul : ∀ (x : M) (u : TangentSpace I x), ∑ i, (inner ℝ u (U i x) : ℝ) • U i x = u

variable {I}

namespace IsParsevalFrame

variable {ι : Type*} [Fintype ι] {U : ι → Π x : M, TangentSpace I x}

omit [FiniteDimensional ℝ E] in
theorem sum_inner_mul_inner (hU : IsParsevalFrame I U) (x : M) (u v : TangentSpace I x) :
    ∑ i, (inner ℝ u (U i x) : ℝ) * inner ℝ (U i x) v = inner ℝ u v := by
  conv_rhs => rw [← hU.sum_smul x u, sum_inner]
  simp only [real_inner_smul_left]

omit [FiniteDimensional ℝ E] in
theorem sum_inner_sq (hU : IsParsevalFrame I U) (x : M) (u : TangentSpace I x) :
    ∑ i, (inner ℝ u (U i x) : ℝ) ^ 2 = ‖u‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← hU.sum_inner_mul_inner]
  exact Finset.sum_congr rfl fun i _ => by rw [pow_two, real_inner_comm (U i x)]

omit [FiniteDimensional ℝ E] in
theorem abs_inner_le (hU : IsParsevalFrame I U) (x : M) (u : TangentSpace I x) (i : ι) :
    |(inner ℝ u (U i x) : ℝ)| ≤ ‖u‖ := by
  refine abs_le_of_sq_le_sq ?_ (norm_nonneg u)
  rw [← hU.sum_inner_sq x u]
  exact Finset.single_le_sum (f := fun i => (inner ℝ u (U i x) : ℝ) ^ 2)
    (fun i _ => sq_nonneg _) (Finset.mem_univ i)

variable [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)] [T2Space M]

/-- **The derivative of the identity `∑ ⟪u, Uᵢ⟫ ⟪Uᵢ, v⟫ = ⟪u, v⟫`.** -/
theorem sum_leviCivitaConnection (hU : IsParsevalFrame I U) (x : M) (u v w : TangentSpace I x) :
    ∑ i, ((inner ℝ u (leviCivitaConnection I M (U i) x w) : ℝ) * inner ℝ (U i x) v +
      inner ℝ u (U i x) * inner ℝ (leviCivitaConnection I M (U i) x w) v) = 0 := by
  obtain ⟨Y, hY, rfl⟩ := exists_contMDiff_apply_eq x u
  obtain ⟨Z, hZ, rfl⟩ := exists_contMDiff_apply_eq x v
  have hs : ∀ {A B : Π x : M, TangentSpace I x}, CMDiff ∞ (T% A) → CMDiff ∞ (T% B) →
      CMDiffAt ∞ (fun y => (inner ℝ (A y) (B y) : ℝ)) x := fun hA hB =>
    contMDiffAt_inner_tangent (hA x) (hB x)
  have hd : ∀ {A B : Π x : M, TangentSpace I x}, CMDiff ∞ (T% A) → CMDiff ∞ (T% B) →
      d% (fun y => (inner ℝ (A y) (B y) : ℝ)) x w =
        inner ℝ (leviCivitaConnection I M A x w) (B x) +
          inner ℝ (A x) (leviCivitaConnection I M B x w) := fun hA hB =>
    mvfderiv_inner_tangent (mdiffAt_vectorField (hA x)) (mdiffAt_vectorField (hB x)) w
  have h1 : d% (fun y => ∑ i, (inner ℝ (Y y) (U i y) : ℝ) * inner ℝ (U i y) (Z y)) x w =
      d% (fun y => (inner ℝ (Y y) (Z y) : ℝ)) x w := by
    simp only [hU.sum_inner_mul_inner]
  rw [mvfderiv_fun_finset_sum _ (f := fun i y => (inner ℝ (Y y) (U i y) : ℝ) *
    inner ℝ (U i y) (Z y)) (fun i => mdiffAt_function
    ((hs hY (hU.contMDiff i)).mul (hs (hU.contMDiff i) hZ))), hd hY hZ] at h1
  have h2 : ∀ i, d% (fun y => (inner ℝ (Y y) (U i y) : ℝ) * inner ℝ (U i y) (Z y)) x w =
      (inner ℝ (leviCivitaConnection I M Y x w) (U i x) * inner ℝ (U i x) (Z x) +
        inner ℝ (Y x) (U i x) * inner ℝ (U i x) (leviCivitaConnection I M Z x w)) +
      (inner ℝ (Y x) (leviCivitaConnection I M (U i) x w) * inner ℝ (U i x) (Z x) +
        inner ℝ (Y x) (U i x) * inner ℝ (leviCivitaConnection I M (U i) x w) (Z x)) := by
    intro i
    have h3 := mvfderiv_fun_mul (mdiffAt_function (hs hY (hU.contMDiff i)))
      (mdiffAt_function (hs (hU.contMDiff i) hZ))
    rw [h3]
    simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul, hd hY (hU.contMDiff i),
      hd (hU.contMDiff i) hZ]
    ring
  simp only [h2] at h1
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hU.sum_inner_mul_inner,
    hU.sum_inner_mul_inner] at h1
  linarith

end IsParsevalFrame

variable [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]

variable (I M) in
/-- **A compact Riemannian manifold has a Parseval frame.** -/
theorem exists_isParsevalFrame [CompactSpace M] [T2Space M] :
    ∃ (N : ℕ) (U : Fin N → Π x : M, TangentSpace I x), IsParsevalFrame I U := by
  classical
  -- orthonormal frames near the points
  have h1 : ∀ x : M, ∃ (d : ℕ) (W : Fin d → Π y : M, TangentSpace I y),
      (∀ i, CMDiff ∞ (T% (W i))) ∧
      ∀ᶠ y in 𝓝 x, ∃ b : OrthonormalBasis (Fin d) ℝ (TangentSpace I y), ∀ i, b i = W i y := by
    intro x
    obtain ⟨W, -, hW, hW'⟩ :=
      exists_contMDiff_orthonormalFrame x (stdOrthonormalBasis ℝ (TangentSpace I x))
    exact ⟨_, W, hW, hW'⟩
  choose d W hW hW' using h1
  choose O hO hOo hxO using fun x => eventually_nhds_iff.1 (hW' x)
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover O hOo
    fun x _ => mem_iUnion.2 ⟨x, hxO x⟩
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate I isClosed_univ
    (fun x : t => O x) (fun x => hOo x) (by simpa [iUnion_subtype] using ht)
  -- functions with `∑ χ² = 1`
  let σ : M → ℝ := fun y => ∑ a : t, ρ a y ^ 2
  have hσ : ∀ y, 0 < σ y := by
    intro y
    have h2 : ∑ a : t, ρ a y = 1 := by
      rw [← finsum_eq_sum_of_fintype]
      exact ρ.sum_eq_one (mem_univ y)
    obtain ⟨a, -, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero (h2.trans_ne one_ne_zero)
    exact Finset.sum_pos' (fun a _ => sq_nonneg _) ⟨a, Finset.mem_univ a, by positivity⟩
  have hσs : CMDiff ∞ σ := ContMDiff.sum fun a _ => (ρ a).contMDiff.pow 2
  let χ : t → M → ℝ := fun a y => (√(σ y))⁻¹ * ρ a y
  have hχs : ∀ a, CMDiff ∞ (χ a) := by
    intro a y
    refine ContMDiffAt.mul ?_ ((ρ a).contMDiff y)
    have h3 : ContDiffAt ℝ ∞ (fun r : ℝ => (√r)⁻¹) (σ y) :=
      (contDiffAt_id.sqrt (hσ y).ne').inv (Real.sqrt_pos.2 (hσ y)).ne'
    exact h3.contMDiffAt.comp y (hσs y)
  have hχ : ∀ y, ∑ a, χ a y ^ 2 = 1 := by
    intro y
    simp only [χ, mul_pow, inv_pow, Real.sq_sqrt (hσ y).le, ← Finset.mul_sum]
    exact inv_mul_cancel₀ (hσ y).ne'
  let V : (Σ a : t, Fin (d a)) → Π y : M, TangentSpace I y := fun p y => χ p.1 y • W p.1 p.2 y
  have hV : IsParsevalFrame I V := by
    refine ⟨fun p => fun y => ContMDiffAt.smul_section (hχs p.1 y) (hW p.1 p.2 y), fun y u => ?_⟩
    rw [Fintype.sum_sigma]
    have h4 : ∀ a : t, ∑ i, (inner ℝ u (V ⟨a, i⟩ y) : ℝ) • V ⟨a, i⟩ y = χ a y ^ 2 • u := by
      intro a
      by_cases h5 : ρ a y = 0
      · simp [V, χ, h5]
      · obtain ⟨b, hb⟩ := hO a y (hρ a (subset_tsupport _ h5))
        have h6 := b.sum_repr u
        simp only [b.repr_apply_apply, hb] at h6
        conv_rhs => rw [← h6, Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [V, real_inner_smul_right, smul_smul, real_inner_comm u]
        congr 1
        ring
    simp only [h4, ← Finset.sum_smul, hχ, one_smul]
  let e := Fintype.equivFin (Σ a : t, Fin (d a))
  refine ⟨_, fun i => V (e.symm i), fun i => hV.contMDiff _, fun y u => ?_⟩
  rw [e.symm.sum_comp fun p => (inner ℝ u (V p y) : ℝ) • V p y]
  exact hV.sum_smul y u

end
