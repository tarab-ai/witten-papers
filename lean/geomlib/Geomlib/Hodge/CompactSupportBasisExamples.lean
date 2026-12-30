/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Hodge.CompactSupportBasis
import Geomlib.Hodge.PoincareDualityExamples

/-!
# Example: closed forms with support in the unit ball

The theorem `LpForm.exists_sum_add_extDeriv_of_isCompact` for the forms of degree `n + 1` on a
vector space `V` of dimension at least `n + 1`, with support in the closed unit ball.
-/

open Set Filter Module Metric MeasureTheory Bundle LpForm
open scoped Manifold Topology

namespace HodgeExamples

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- Closed forms on `V` with support in the unit ball are combinations of finitely many of them, up
to derivatives of forms with support in a fixed compact set, with bounds. -/
example {n : ℕ} (hn : n + 1 ≤ finrank ℝ V) :
    ∃ (m : ℕ) (x : Fin m → LpForm 𝓘(ℝ, V) ℝ (n + 1) 2 (riemannianVolume 𝓘(ℝ, V) V)) (L' : Set V)
      (C : ℝ), IsCompact L' ∧ ∀ ψ : LpForm 𝓘(ℝ, V) ℝ (n + 1) 2 (riemannianVolume 𝓘(ℝ, V) V),
        ψ ∈ supportedIn 𝓘(ℝ, V) ℝ (n + 1) 2 (riemannianVolume 𝓘(ℝ, V) V) (closedBall 0 1) ℝ →
        MHasWeakExtDeriv 𝓘(ℝ, V) univ ψ (fun _ => 0) →
        ∃ c : Fin m → ℝ, (∀ i, ‖c i‖ ≤ C * ‖ψ‖) ∧
          ∃ η ∈ supportedIn 𝓘(ℝ, V) ℝ n 2 (riemannianVolume 𝓘(ℝ, V) V) L' ℝ,
            (η, ψ - ∑ i, c i • x i) ∈
              (extDeriv 𝓘(ℝ, V) ℝ n 2 (riemannianVolume 𝓘(ℝ, V) V) univ ℝ).graph ∧
                ‖η‖ ≤ C * ‖ψ‖ := by
  obtain ⟨m, x, L', C, -, h1, -, h2⟩ := exists_sum_add_extDeriv_of_isCompact (F := ℝ) (𝕜 := ℝ)
    (vectorSpaceOrientation V).isOrientationOn hn (isCompact_closedBall (0 : V) 1) ⊤
  exact ⟨m, x, L', C, h1, fun ψ hψ hψ' => h2 ψ Submodule.mem_top hψ hψ'⟩

/-- Coordinates modulo a closed subspace: the plane modulo a subspace `P`. -/
example (P : Submodule ℝ (EuclideanSpace ℝ (Fin 2))) : ∃ (m : ℕ)
    (x : Fin m → EuclideanSpace ℝ (Fin 2)) (a : Fin m → EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ),
      ∀ v, v - ∑ i, a i v • x i ∈ P :=
  Submodule.exists_coordinates_of_finiteDimensional_quotient P.isClosed_of_finiteDimensional

end HodgeExamples
