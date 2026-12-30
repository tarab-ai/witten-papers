/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Mathlib.Algebra.Lie.Derivation.Killing
import Mathlib.Algebra.Lie.Weights.Basic

/-!
# Gradings of a Lie algebra by functions of the eigenvalues of `ad X`

Let `X` be an element of a finite-dimensional Lie algebra `L` with nondegenerate Killing form, over
an algebraically closed field `K`, and let `φ : K → K` be additive. Then there is an element `G` of
`L` with `⁅G, a⁆ = φ μ • a` for every eigenvector `a` of `ad X` with the eigenvalue `μ`. For the
proof let `D` act on the generalised eigenspace of `μ` as the number `φ μ`; this is a derivation
because `φ` is additive, and all derivations are inner.

## Main statements

* `Module.End.exists_forall_mem_maxGenEigenspace_apply_eq_smul`: the operator `D`, for one
  endomorphism.
* `LieAlgebra.IsKilling.exists_lie_eq_smul`: the element `G`.
-/

open Module

variable {K : Type*} [Field K] [IsAlgClosed K]

/-- For every function `φ` there is an operator that acts on the generalised eigenspaces of `T` as
the number `φ μ`. -/
theorem Module.End.exists_forall_mem_maxGenEigenspace_apply_eq_smul {V : Type*} [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] (T : End K V) (φ : K → K) :
    ∃ D : End K V, ∀ μ, ∀ a ∈ T.maxGenEigenspace μ, D a = φ μ • a := by
  classical
  have hint : DirectSum.IsInternal T.maxGenEigenspace :=
    DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top T.independent_maxGenEigenspace
      (iSup_maxGenEigenspace_eq_top T)
  let e := LinearEquiv.ofBijective (DirectSum.coeLinearMap T.maxGenEigenspace) hint
  let D : End K V := DirectSum.coeLinearMap T.maxGenEigenspace ∘ₗ
    DirectSum.lmap (fun μ => φ μ • (LinearMap.id : T.maxGenEigenspace μ →ₗ[K] _)) ∘ₗ
      e.symm.toLinearMap
  refine ⟨D, fun μ a ha => ?_⟩
  have h1 : e.symm a = DirectSum.lof K K (fun μ => T.maxGenEigenspace μ) μ ⟨a, ha⟩ := by
    rw [LinearEquiv.symm_apply_eq]
    show a = DirectSum.coeLinearMap T.maxGenEigenspace _
    rw [DirectSum.coeLinearMap_lof]
  show DirectSum.coeLinearMap T.maxGenEigenspace
    (DirectSum.lmap (fun μ => φ μ • (LinearMap.id : T.maxGenEigenspace μ →ₗ[K] _)) (e.symm a)) = _
  rw [h1, DirectSum.lmap_lof, DirectSum.coeLinearMap_lof]
  rfl

variable {L : Type*} [LieRing L] [LieAlgebra K L] [FiniteDimensional K L]

/-- In a Lie algebra with nondegenerate Killing form every additive function of the eigenvalues of
`ad X` is given by the bracket with an element. -/
theorem LieAlgebra.IsKilling.exists_lie_eq_smul [LieAlgebra.IsKilling K L] (X : L) (φ : K →+ K) :
    ∃ G : L, ∀ (μ : K) (a : L), ⁅X, a⁆ = μ • a → ⁅G, a⁆ = φ μ • a := by
  let T := LieAlgebra.ad K L X
  obtain ⟨D, hD⟩ := T.exists_forall_mem_maxGenEigenspace_apply_eq_smul φ
  have htop : ⨆ μ, T.maxGenEigenspace μ = ⊤ := Module.End.iSup_maxGenEigenspace_eq_top T
  have hmem : ∀ {μ ν : K} {a b : L}, a ∈ T.maxGenEigenspace μ → b ∈ T.maxGenEigenspace ν →
      ⁅a, b⁆ ∈ T.maxGenEigenspace (μ + ν) := fun ha hb =>
    LieModule.lie_mem_maxGenEigenspace_toEnd ha hb
  have hleib : ∀ a b : L, D ⁅a, b⁆ = ⁅a, D b⁆ - ⁅b, D a⁆ := fun a b => by
    have ha : a ∈ ⨆ μ, T.maxGenEigenspace μ := by rw [htop]; exact Submodule.mem_top
    induction ha using Submodule.iSup_induction' with
    | zero => simp
    | add x y _ _ hx hy => rw [add_lie, map_add, hx, hy, add_lie, map_add, lie_add]; abel
    | mem μ a ha =>
      have hb : b ∈ ⨆ μ, T.maxGenEigenspace μ := by rw [htop]; exact Submodule.mem_top
      induction hb using Submodule.iSup_induction' with
      | zero => simp
      | add x y _ _ hx hy => rw [lie_add, map_add, hx, hy, map_add, lie_add, add_lie]; abel
      | mem ν b hb =>
        rw [hD _ _ (hmem ha hb), hD _ _ ha, hD _ _ hb, map_add, lie_smul, lie_smul,
          ← lie_skew a b]
        module
  obtain ⟨G, hG⟩ := LieDerivation.IsKilling.exists_eq_ad
    ({ toLinearMap := D, leibniz' := hleib } : LieDerivation K L L)
  refine ⟨G, fun μ a ha => ?_⟩
  have h1 : a ∈ T.maxGenEigenspace μ :=
    Module.End.mem_maxGenEigenspace _ _ _ |>.mpr ⟨1, by simp [T, ha]⟩
  have h2 : ⁅G, a⁆ = D a := by
    rw [← LieDerivation.ad_apply_apply (R := K), hG]; rfl
  rw [h2, hD μ a h1]

/-- For `φ = id` the element `X` itself would do for the eigenvectors; the statement for the
generalised eigenspaces gives the semisimple part of an endomorphism. -/
example {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V] (T : End K V) :
    ∃ S : End K V, ∀ μ, ∀ a ∈ T.maxGenEigenspace μ, S a = μ • a :=
  T.exists_forall_mem_maxGenEigenspace_apply_eq_smul id
