/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Hodge.Smooth
import Geomlib.Manifold.HolomorphicBundle
import Geomlib.Manifold.Residue

/-!
# The sum of the residues is zero

On a compact Riemann surface let `ω` be a holomorphic 1-form outside of finitely many points, with
poles of order at most 1 in these points: `ω = (k / (z - z(p))) dz` near `p`, with a holomorphic
function `k`. The residue of `ω` in `p` is `k(p)`. The proof takes a smooth function `f` that is `1`
near the poles. By Stokes' theorem for the form `(1 - f) ω` the integral of `∂̄f ∧ ω` is zero, and
by `RiemannSurface.integral_dbar_wedge_div` it is `-2πi` times the sum of the residues.

## Main results

* `RiemannSurface.sum_residue_eq_zero`: the sum of the residues is zero.
* `RiemannSurface.residue_eq_zero`: so there is no form with exactly one pole, if it is of order 1.
  On a complex torus this says that no elliptic function has exactly one pole, if it is of order 1.
-/

open Set Filter
open scoped Manifold Topology

/-- smooth, i.e. `C^∞` -/
local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace RiemannSurface

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ, ℂ) 1 M]

/-- A form that is smooth outside of a finite set and zero near its points is smooth. -/
private theorem contMDiffFormOn_univ_of_compl [T2Space M] {n : ℕ} {S : Finset M}
    {α : ∀ x : M, TangentSpace 𝓘(ℝ, ℂ) x [⋀^Fin n]→L[ℝ] ℂ}
    (h : ContMDiffFormOn 𝓘(ℝ, ℂ) ∞ α (S : Set M)ᶜ) (h0 : ∀ p ∈ S, ∀ᶠ x in 𝓝 p, α x = 0) :
    ContMDiffFormOn 𝓘(ℝ, ℂ) ∞ α univ := by
  have := isManifold_real (M := M)
  refine .of_locally le_rfl fun x _ => ?_
  by_cases hx : x ∈ S
  · obtain ⟨V, hV, h1, h2⟩ := eventually_nhds_iff.1 (h0 x hx)
    exact ⟨V, h1, h2, ContMDiffFormOn.zero.congr hV⟩
  · exact ⟨_, S.finite_toSet.isClosed.isOpen_compl, hx, h⟩

variable [CompactSpace M] [T2Space M] {S : Finset M}
  {ω : ∀ x : M, TangentSpace 𝓘(ℝ, ℂ) x [⋀^Fin 1]→L[ℝ] ℂ}

omit [CompactSpace M] in
/-- `∂̄f ∧ ω` is smooth, if `f` is constant near the poles of `ω`. -/
private theorem contMDiffFormOn_wedge_dbar (h1 : ContMDiffFormOn 𝓘(ℝ, ℂ) ∞ ω (S : Set M)ᶜ)
    {f : M → ℂ} (hf : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f)
    (h : ∀ p ∈ S, ∃ c, ∀ᶠ x in 𝓝 p, f x = c) :
    ContMDiffFormOn 𝓘(ℝ, ℂ) ∞ (wedge (dbar f) ω) univ := by
  refine contMDiffFormOn_univ_of_compl (((contMDiffFormOn_dbar hf).mono (subset_univ _)).wedge h1)
    fun p hp => ?_
  obtain ⟨c, hc⟩ := h p hp
  filter_upwards [hc.eventually_nhds] with x hx
  ext v
  rw [wedge_apply, dbar_congr (f' := fun _ => c) hx, dbar_const]
  simp

/-- `∫ ∂̄f ∧ ω = 0`, if `f` is `1` near the poles of `ω`: this is Stokes' theorem for the form
`(1 - f) ω`. -/
private theorem integral_wedge_dbar_eq_zero (h1 : ContMDiffFormOn 𝓘(ℝ, ℂ) ∞ ω (S : Set M)ᶜ)
    (h2 : IsOneZero ω) (h3 : ∀ x ∉ S, mextDeriv 𝓘(ℝ, ℂ) ω x = 0) {f : M → ℂ}
    (hf : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f) (h : ∀ p ∈ S, ∀ᶠ x in 𝓝 p, f x = 1) :
    integral (wedge (dbar f) ω) = 0 := by
  have hg : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ fun x => 1 + -1 * f x :=
    (contDiff_const.add (contDiff_const.mul contDiff_id)).contMDiff.comp hf
  have h4 : ∀ p ∈ S, ∀ᶠ x in 𝓝 p, (1 + -1 * f x) • ω x = 0 := fun p hp =>
    (h p hp).mono fun x hx => by rw [hx]; simp
  have h5 := contMDiffFormOn_univ_of_compl (h1.smul_complex le_rfl hg.contMDiffOn) h4
  have h6 : mextDeriv 𝓘(ℝ, ℂ) (fun x => (1 + -1 * f x) • ω x) =
      fun x => (-1 : ℂ) • wedge (dbar f) ω x := by
    funext x
    have h7 : dbar (fun x => 1 + -1 * f x) x = (-1 : ℂ) • dbar f x := by
      have hf' : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ fun x => -1 * f x :=
        (contDiff_const.mul contDiff_id).contMDiff.comp hf
      rw [dbar_add (f := fun _ => 1) mdifferentiableAt_const (hf'.mdifferentiable (by simp) x),
        dbar_const, zero_add, dbar_mul (f := fun _ => -1) mdifferentiableAt_const
        (hf.mdifferentiable (by simp) x), dbar_const, smul_zero, add_zero]
    by_cases hx : x ∈ S
    · rw [mextDeriv_congr (h4 x hx), mextDeriv_zero]
      ext v
      rw [_root_.smul_apply, wedge_apply, dbar_congr (f' := fun _ => 1) (h x hx), dbar_const]
      simp
    · have := isManifold_real (M := M)
      rw [mextDeriv_smul_complex (hg.mdifferentiable (by simp) x)
        (h1.mdifferentiableFormAt S.finite_toSet.isClosed.isOpen_compl (by simp) hx), h3 x hx,
        smul_zero, add_zero, wedge_mvfderiv h2]
      ext v
      rw [_root_.smul_apply, wedge_apply, wedge_apply, h7]
      simp only [_root_.smul_apply, smul_eq_mul]
      ring
  have h7 := integral_mextDeriv (h5.of_le (by simp))
  rw [h6, integral_smul] at h7
  simpa using h7

/-- **The sum of the residues is zero.** Let `ω` be a form of type `(1,0)` on a compact Riemann
surface that is smooth and closed, so holomorphic, outside of the finite set `S`. Near each point
`p` of `S` let it be `(k / (z - z(p))) dz` outside of `p`, with a function `k` that is holomorphic
near `p`. Then the sum of the values `k(p)` is zero. -/
theorem sum_residue_eq_zero (h1 : ContMDiffFormOn 𝓘(ℝ, ℂ) ∞ ω (S : Set M)ᶜ) (h2 : IsOneZero ω)
    (h3 : ∀ x ∉ S, mextDeriv 𝓘(ℝ, ℂ) ω x = 0) {k : M → M → ℂ}
    (h4 : ∀ p ∈ S, ∀ᶠ x in 𝓝 p, MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (k p) x ∧ (x ≠ p → ω x =
      (k p x / (chartAt ℂ p x - chartAt ℂ p p)) •
        mpullbackForm 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (chartAt ℂ p) (fun _ => dz) x)) :
    ∑ p ∈ S, k p p = 0 := by
  classical
  -- cut-off functions
  have h5 (p : M) : ∃ χ : M → ℂ, ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ χ ∧ (p ∈ S → (∀ᶠ z in 𝓝 p, χ z = 1) ∧
      (∀ q ∈ S, q ≠ p → ∀ᶠ z in 𝓝 q, χ z = 0) ∧
      integral (wedge (dbar χ) ω) = -(2 * Real.pi * Complex.I) * k p p) := by
    by_cases hp : p ∈ S
    · obtain ⟨V, hV, hVo, hpV⟩ := eventually_nhds_iff.1 (h4 p hp)
      let U : Set M := (V ∩ (chartAt ℂ p).source) ∩ ((S : Set M) \ {p})ᶜ
      have hU : IsOpen U := (hVo.inter (chartAt ℂ p).open_source).inter
        (S.finite_toSet.subset sdiff_subset).isClosed.isOpen_compl
      have hpU : p ∈ U := ⟨⟨hpV, mem_chart_source ℂ p⟩, by simp⟩
      obtain ⟨χ, h6, h7, h8⟩ := exists_contMDiff_eventually_eq_one (hU.mem_nhds hpU)
      refine ⟨χ, h6, fun _ => ⟨h7, fun q hq hqp => ?_, ?_⟩⟩
      · exact notMem_tsupport_iff_eventuallyEq.1 fun h => (h8 h).2 ⟨hq, hqp⟩
      · exact integral_dbar_wedge_div (IsManifold.chart_mem_maximalAtlas p) hU
          (fun x hx => hx.1.2) h6 h7 h8
          (fun x hx => (hV x hx.1.1).1.mdifferentiableWithinAt) fun x hx => (hV x hx.1.1).2
    · exact ⟨fun _ => 0, contMDiff_const, fun h => absurd h hp⟩
  choose χ h6 h7 using h5
  have h8 (s : Finset M) (hs : s ⊆ S) : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (fun x => ∑ p ∈ s, χ p x) ∧
      (∀ q ∈ S, ∀ᶠ x in 𝓝 q, ∑ p ∈ s, χ p x = if q ∈ s then 1 else 0) ∧
      integral (wedge (dbar fun x => ∑ p ∈ s, χ p x) ω) =
        ∑ p ∈ s, -(2 * Real.pi * Complex.I) * k p p := by
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨contMDiff_const, fun q _ => by simp, ?_⟩
      have h : wedge (dbar fun x => ∑ p ∈ (∅ : Finset M), χ p x) ω =
          fun x => (0 : ℂ) • wedge (dbar fun x => ∑ p ∈ (∅ : Finset M), χ p x) ω x := by
        funext x
        ext v
        simp [wedge_apply, dbar_const]
      rw [h, integral_smul, zero_mul, Finset.sum_empty]
    | insert p s hp ih =>
      obtain ⟨h9, h10, h11⟩ := ih ((Finset.subset_insert p s).trans hs)
      have hpS := hs (Finset.mem_insert_self p s)
      obtain ⟨h12, h13, h14⟩ := h7 p hpS
      simp only [Finset.sum_insert hp]
      have h15 : ∀ q ∈ S, ∀ᶠ x in 𝓝 q, χ p x = if q = p then 1 else 0 := fun q hq => by
        split_ifs with h
        · rwa [h]
        · exact h13 q hq h
      refine ⟨(contDiff_fst.add contDiff_snd).contMDiff.comp ((h6 p).prodMk_space h9),
        fun q hq => ?_, ?_⟩
      · filter_upwards [h15 q hq, h10 q hq] with x hx hx'
        rw [hx, hx']
        by_cases h : q = p
        · simp [h, hp]
        · simp [h]
      · rw [← h14, ← h11, ← integral_add]
        · refine congrArg integral (funext fun x => ?_)
          ext v
          rw [_root_.add_apply, wedge_apply, wedge_apply, wedge_apply, dbar_add
            ((h6 p).mdifferentiable (by simp) x) (h9.mdifferentiable (by simp) x)]
          simp only [_root_.add_apply]
          ring
        · exact (contMDiffFormOn_wedge_dbar h1 (h6 p) fun q hq => ⟨_, h15 q hq⟩).of_le (by simp)
        · exact (contMDiffFormOn_wedge_dbar h1 h9 fun q hq => ⟨_, h10 q hq⟩).of_le (by simp)
  obtain ⟨h9, h10, h11⟩ := h8 S subset_rfl
  rw [integral_wedge_dbar_eq_zero h1 h2 h3 h9 fun p hp => by simpa [hp] using h10 p hp,
    ← Finset.mul_sum] at h11
  simpa [Real.pi_ne_zero] using h11.symm

/-- **There is no holomorphic form with exactly one pole, if it is of order 1.** -/
theorem residue_eq_zero {p : M} (h1 : ContMDiffFormOn 𝓘(ℝ, ℂ) ∞ ω {p}ᶜ) (h2 : IsOneZero ω)
    (h3 : ∀ x ≠ p, mextDeriv 𝓘(ℝ, ℂ) ω x = 0) {k : M → ℂ}
    (h4 : ∀ᶠ x in 𝓝 p, MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) k x ∧ (x ≠ p → ω x =
      (k x / (chartAt ℂ p x - chartAt ℂ p p)) •
        mpullbackForm 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (chartAt ℂ p) (fun _ => dz) x)) : k p = 0 := by
  have h := sum_residue_eq_zero (S := {p}) (by simpa using h1) h2 (by simpa using h3)
    (k := fun _ => k) fun q hq => by rwa [Finset.mem_singleton.1 hq]
  simpa using h

end RiemannSurface
