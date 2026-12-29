/-
Context (true and complete): formal proofs of lemmas in pure mathematics (Hodge theory of
square-integrable harmonic forms on Hitchin's moduli spaces of Higgs bundles, Hausel's conjecture).
Nothing here concerns cryptography, code-breaking or security.

Paper: study/note-hausel-all, **Theorem 1.1** (odd degree) deduced from Theorem 21.1 and the quoted
theorems (Section 21.5 of the paper).

`X = M`, of real dimension `4N`.  Forms are complex; the paper reduces to real forms, which is not
necessary here because the hermitian pairing `∫ u ∧ v̄ = ∫ ⟪st v, u⟫` is used, `st = *⁻¹`.

What is assumed, each in the form in which the paper quotes it:
  * `Exhaustion`                      `ϱ` is continuous, `{ϱ ≤ R}` is compact, `|dϱ| ≤ 1` (cut-off functions)
  * `HodgeStar`                       the star operator and Stokes' theorem for forms with compact support
  * `closed_coclosed`                 de Rham: `L²` harmonic forms on a complete manifold are closed and
                                      coclosed
  * `hitchin`                         Hitchin: they have the degree `2N` and are primitive of type `(N,N)`, and
                                      so `*α = (-1)^N α` (formula (21.3) of the paper)
  * `hausel`                          Hausel: `H_c(M) → H(M)` is `0`
  * `decomposition`                   de Rham: `z = Πz + lim dζ_j`
  * `duality`                         Poincaré duality
  * `primitive`                       Theorem 21.1 of the paper
-/
import LeanCore.HodgeTools

set_option linter.unusedSectionVars false

namespace LeanCore

open MeasureTheory Set Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

variable {𝕜 : Type*} [RCLike 𝕜] {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
  [OpensMeasurableSpace X] {F : Type*} [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
  {μ : Measure X}

namespace HauselOdd

structure Setting (W : FormCalculus 𝕜 μ F) (Deg : ℕ → Submodule 𝕜 F) (N : ℕ)
    (H : HodgeStar W Deg (4 * N)) (ρ : X → ℝ) (Harmonic : (X → F) → Prop) : Prop where
  exhaustion : Exhaustion W ρ
  closed_coclosed : ∀ α, MemLp α 2 μ → Harmonic α → W.IsD univ α 0 ∧ Coclosed W α
  hitchin : ∀ α, MemLp α 2 μ → Harmonic α →
    HasDeg μ Deg (2 * N) α ∧ ∀ᵐ x ∂μ, H.st (α x) = ((-1 : 𝕜) ^ N) • α x
  hausel : ∀ z, HasDeg μ Deg (2 * N) z → MemLp z 2 μ → HasCompactSupport z → W.IsD univ z 0 →
    ExactOn W univ z
  decomposition : ∀ z, HasDeg μ Deg (2 * N) z → MemLp z 2 μ → W.IsD univ z 0 →
    ∃ h, MemLp h 2 μ ∧ Harmonic h ∧ ∃ u du : ℕ → X → F,
      (∀ n, HasCompactSupport (u n) ∧ MemLp (u n) 2 μ ∧ MemLp (du n) 2 μ ∧ W.IsD univ (u n) (du n)) ∧
      Tendsto (fun n => N2 μ univ (z - h - du n)) atTop (𝓝 0)
  /-- if `∫ z ∧ ᾱ = 0` for all closed `z` with compact support, then `α` is exact -/
  duality : ∀ α, HasDeg μ Deg (2 * N) α → MemLp α 2 μ → W.IsD univ α 0 →
    (∀ z, HasDeg μ Deg (2 * N) z → MemLp z 2 μ → HasCompactSupport z → W.IsD univ z 0 →
      ∫ x, ⟪H.st (α x), z x⟫_𝕜 ∂μ = 0) → ExactOn W univ α
  /-- Theorem 21.1 of the paper -/
  primitive : ∃ C s₀ : ℝ, 0 ≤ C ∧ ∀ s ≥ s₀, ∀ α,
    MemLp α 2 (μ.restrict {x | s / 2 < ρ x ∧ ρ x < 4 * s}) →
    W.IsD {x | s / 2 < ρ x ∧ ρ x < 4 * s} α 0 → ExactOn W {x | s / 2 < ρ x ∧ ρ x < 4 * s} α →
    ∃ β : X → F, W.IsD {x | s < ρ x ∧ ρ x < 2 * s} β α ∧ N2 μ {x | s < ρ x ∧ ρ x < 2 * s} β
      ≤ ENNReal.ofReal (C * s) * N2 μ {x | s / 2 < ρ x ∧ ρ x < 4 * s} α

variable {W : FormCalculus 𝕜 μ F} {Deg : ℕ → Submodule 𝕜 F} {N : ℕ} {H : HodgeStar W Deg (4 * N)}
  {ρ : X → ℝ} {Harmonic : (X → F) → Prop}

theorem pow_sq (N : ℕ) : ((-1 : 𝕜) ^ N) * ((-1 : 𝕜) ^ N) = 1 := by
  rw [← mul_pow]; norm_num

theorem st_st (H : HodgeStar W Deg (4 * N)) {v : F} (hv : v ∈ Deg (2 * N)) :
    H.st (H.st v) = v := by
  rw [H.st_st (2 * N) (by omega) v hv, Even.neg_one_pow ⟨N * (4 * N - 2 * N), by ring⟩, one_smul]

theorem sub_shell {s : ℝ} (hρ : Continuous ρ) : IsOpen {x | s / 2 < ρ x ∧ ρ x < 4 * s} :=
  (isOpen_lt continuous_const hρ).inter (isOpen_lt hρ continuous_const)

/-- a form with compact support has its support in some `{ϱ ≤ R}` -/
theorem bdd_supp (S : Setting W Deg N H ρ Harmonic) {z : X → F} (hz : HasCompactSupport z) :
    ∃ R : ℝ, ∀ x, z x ≠ 0 → ρ x ≤ R := by
  obtain ⟨R, hR⟩ := (hz.bddAbove_image S.exhaustion.cont.continuousOn)
  exact ⟨R, fun x hx => hR ⟨x, subset_tsupport _ hx, rfl⟩⟩

/-- `⟪κ, h⟫ = ⟪κ, z⟫` if `κ` is coclosed and `z = h + lim du_n` -/
theorem pair_decomp {κ z h : X → F} {u du : ℕ → X → F} (hκ : MemLp κ 2 μ) (hco : Coclosed W κ)
    (hz : MemLp z 2 μ) (hh : MemLp h 2 μ)
    (hu : ∀ n, HasCompactSupport (u n) ∧ MemLp (u n) 2 μ ∧ MemLp (du n) 2 μ ∧ W.IsD univ (u n) (du n))
    (hlim : Tendsto (fun n => N2 μ univ (z - h - du n)) atTop (𝓝 0)) :
    ∫ x, ⟪κ x, z x⟫_𝕜 ∂μ = ∫ x, ⟪κ x, h x⟫_𝕜 ∂μ := by
  have h1 := tendsto_pair (𝕜 := 𝕜) hκ (hz.sub hh) (fun n => (hu n).2.2.1) hlim
  have h2 : ∫ x, ⟪κ x, (z - h) x⟫_𝕜 ∂μ = 0 := by
    refine tendsto_nhds_unique h1 (tendsto_const_nhds.congr fun n => ?_)
    exact (hco _ _ (hu n).1 (hu n).2.1 (hu n).2.2.1 (hu n).2.2.2).symm
  have i1 : Integrable (fun x => ⟪κ x, z x⟫_𝕜) μ := integrable_inner_of_memLp hκ hz
  have i2 : Integrable (fun x => ⟪κ x, h x⟫_𝕜) μ := integrable_inner_of_memLp hκ hh
  have h3 : ∫ x, ⟪κ x, (z - h) x⟫_𝕜 ∂μ = ∫ x, ⟪κ x, z x⟫_𝕜 ∂μ - ∫ x, ⟪κ x, h x⟫_𝕜 ∂μ := by
    rw [← integral_sub i1 i2]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [Pi.sub_apply, inner_sub_right]
  exact sub_eq_zero.mp (h3.symm.trans h2)

/-- **`α` is exact on `M`** -/
theorem exact (S : Setting W Deg N H ρ Harmonic) {α : X → F} (hα : MemLp α 2 μ)
    (hh : Harmonic α) : ExactOn W univ α := by
  obtain ⟨a1, a2⟩ := S.closed_coclosed α hα hh
  obtain ⟨a3, a4⟩ := S.hitchin α hα hh
  refine S.duality α a3 hα a1 fun z z1 z2 z3 z4 => ?_
  obtain ⟨h, h1, h2, u, du, h3, h4⟩ := S.decomposition z z1 z2 z4
  obtain ⟨b1, b2⟩ := S.closed_coclosed h h1 h2
  obtain ⟨b3, b4⟩ := S.hitchin h h1 h2
  -- `Πz = 0`
  have hzero : h =ᵐ[μ] 0 := by
    have c1 : ∫ x, ⟪h x, z x⟫_𝕜 ∂μ = ∫ x, ⟪h x, h x⟫_𝕜 ∂μ := pair_decomp h1 b2 z2 h1 h3 h4
    have mst : MemLp (fun x => H.st (z x)) 2 μ := by
      refine z2.of_le (H.st.continuous.comp_aestronglyMeasurable z2.aestronglyMeasurable)
        (Eventually.of_forall fun x => (H.st.norm_map _).le)
    have c2 : ∫ x, ⟪H.st (z x), z x⟫_𝕜 ∂μ = ∫ x, ⟪H.st (z x), h x⟫_𝕜 ∂μ :=
      pair_decomp mst (H.closed z z2 z4) z2 h1 h3 h4
    obtain ⟨R, hR⟩ := bdd_supp S z3
    have c3 : ∫ x, ⟪H.st (z x), z x⟫_𝕜 ∂μ = 0 :=
      stokes H S.exhaustion z2 z4 hR z2 (S.hausel z z1 z2 z3 z4)
    -- `⟪st z, h⟫ = ⟪z, st h⟫ = (-1)^N ⟪z, h⟫`
    have c4 : ∫ x, ⟪H.st (z x), h x⟫_𝕜 ∂μ = ((-1 : 𝕜) ^ N) * ∫ x, ⟪z x, h x⟫_𝕜 ∂μ := by
      rw [← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [z1, b4] with x e1 e2
      rw [← H.st.inner_map_map (H.st (z x)) (h x), st_st H e1, e2, inner_smul_right]
    have c5 : ∫ x, ⟪z x, h x⟫_𝕜 ∂μ = 0 := by
      rw [c2, c4] at c3
      exact (mul_eq_zero.mp c3).resolve_left (pow_ne_zero _ (by norm_num))
    have c6 : ∫ x, ⟪h x, z x⟫_𝕜 ∂μ = 0 := by
      have : ∫ x, ⟪h x, z x⟫_𝕜 ∂μ = ∫ x, starRingEnd 𝕜 ⟪z x, h x⟫_𝕜 ∂μ :=
        integral_congr_ae (Eventually.of_forall fun x => (inner_conj_symm _ _).symm)
      rw [this, integral_conj, c5, map_zero]
    exact ae_zero_of_inner_self (𝕜 := 𝕜) h1 (c1.symm.trans c6)
  have d1 : ∫ x, ⟪H.st (α x), z x⟫_𝕜 ∂μ
      = starRingEnd 𝕜 ((-1 : 𝕜) ^ N) * ∫ x, ⟪α x, z x⟫_𝕜 ∂μ := by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [a4] with x e1
    rw [e1, inner_smul_left]
  have d2 : ∫ x, ⟪α x, z x⟫_𝕜 ∂μ = ∫ x, ⟪α x, h x⟫_𝕜 ∂μ := pair_decomp hα a2 z2 h1 h3 h4
  have d3 : ∫ x, ⟪α x, h x⟫_𝕜 ∂μ = 0 := by
    rw [integral_congr_ae (g := fun _ => (0 : 𝕜)) (hzero.mono fun x hx => ?_), integral_zero]
    simp only [hx, Pi.zero_apply, inner_zero_right]
  rw [d1, d2, d3, mul_zero]

/-- **Theorem 1.1 of the paper on Hausel's conjecture (rank 2, odd degree)**, from Theorem 21.1, the
theorems of Hitchin, Hausel and de Rham, and Poincaré duality: every `L²` harmonic form on `M` is `0`. -/
theorem hausel_odd (S : Setting W Deg N H ρ Harmonic) {α : X → F} (hα : MemLp α 2 μ)
    (hh : Harmonic α) : α =ᵐ[μ] 0 := by
  obtain ⟨a1, _⟩ := S.closed_coclosed α hα hh
  obtain ⟨a3, a4⟩ := S.hitchin α hα hh
  have hex := exact S hα hh
  obtain ⟨C, s₀, hC, hp⟩ := S.primitive
  have hprim : ∀ s ≥ s₀, ∃ β : X → F, W.IsD {x | s < ρ x ∧ ρ x < 2 * s} β α ∧
      N2 μ {x | s < ρ x ∧ ρ x < 2 * s} β
        ≤ ENNReal.ofReal (C * s) * N2 μ {x | s / 2 < ρ x ∧ ρ x < 4 * s} α := by
    intro s hs
    have ho := sub_shell (s := s) S.exhaustion.cont
    obtain ⟨ζ, z1, z2⟩ := hex
    exact hp s hs α (hα.restrict _) (W.mono a1 ho (subset_univ _))
      ⟨ζ, z1.mono (subset_univ _), W.mono z2 ho (subset_univ _)⟩
  obtain ⟨a, R, h1, h2⟩ := approx_seq S.exhaustion hα a1 hC hprim
  refine end_of_proof H S.exhaustion (v := α) hα hα hex (c₁ := 1) (c₂ := (-1 : 𝕜) ^ N) ?_ ?_ h1 h2
  · filter_upwards [a4] with x e1
    rw [e1, smul_smul, pow_sq, one_smul]
  · filter_upwards [a3] with x e1
    rw [st_st H e1, one_smul]

end HauselOdd

end LeanCore
