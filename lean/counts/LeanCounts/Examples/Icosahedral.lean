/-
Context (true and complete): pure mathematics (homomorphisms of finite groups to matrix groups, in
Lean 4). Nothing here concerns cryptography or security.

Examples for `LeanCounts/Icosahedral`: the trivial homomorphism to `SL_2` has infinite centraliser
and there is one with finite centraliser; `IsCover` holds for a central extension with a kernel
different from 1, and the bounds of `comp_cover_le` for `SO_8` and `SO_14`.
-/
import LeanCounts.Icosahedral.TypeD

namespace Counts.Examples
open Matrix Counts

/-- The trivial homomorphism to `SL_2` has infinite centraliser. -/
example : ¬(cent (1 : Γ →* SpecialLinearGroup (Fin 2) ℂ)).Finite := by
  rw [cent_finite_iff (by norm_num)]
  intro h
  let U : Submodule ℂ (Fin 2 → ℂ) := LinearMap.ker (LinearMap.proj 1)
  rcases h U (fun x v hv => by simpa using hv) with h | h
  · have h1 : ![(1 : ℂ), 0] ∈ U := by simp [U]
    rw [h, Submodule.mem_bot] at h1
    simpa using congrFun h1 0
  · have h1 : ![(0 : ℂ), 1] ∈ U := by rw [h]; exact Submodule.mem_top
    simp [U] at h1

/-- There is a homomorphism to `SL_2` with finite centraliser. -/
example : ∃ ρ : Γ →* SpecialLinearGroup (Fin 2) ℂ, (cent ρ).Finite := by
  have h : Nat.card (Comp (SpecialLinearGroup (Fin 2) ℂ)) ≠ 0 := by
    rw [comp_SL 2 (by norm_num) (by norm_num)]; decide
  obtain ⟨⟨S, ρ, hρ, -⟩⟩ := (Nat.card_ne_zero.mp h).1
  exact ⟨ρ, hρ⟩

/-- a central extension of `SO_n` with kernel of order 2 -/
theorem isCover_prod (n : ℕ) : IsCover n (SOC n × Multiplicative (ZMod 2)) := by
  refine ⟨MonoidHom.fst _ _, fun x => ⟨(x, 1), rfl⟩, fun x hx => ?_⟩
  have h1 : x.1 = 1 := hx
  refine Subgroup.mem_center_iff.mpr fun y => Prod.ext ?_ (mul_comm _ _)
  show y.1 * x.1 = x.1 * y.1
  rw [h1, mul_one, one_mul]

example : Nat.card (Comp (SOC 8 × Multiplicative (ZMod 2))) ≤ 4 :=
  (comp_cover_le (isCover_prod 8) (finite_comp_SO 4 (by norm_num) (by norm_num))).2.trans
    (comp_SO 4 (by norm_num) (by norm_num)).le

/-- no classes for a central extension of `SO_14` -/
example {S : Type*} [Group S] (h : IsCover 14 S) : IsEmpty (Comp S) := by
  obtain ⟨h1, h2⟩ := comp_cover_le h (finite_comp_SO 7 (by norm_num) (by norm_num))
  rw [comp_SO 7 (by norm_num) (by norm_num)] at h2
  exact (Nat.card_eq_zero.mp (Nat.le_zero.mp h2)).resolve_right (not_infinite_iff_finite.mpr h1)

end Counts.Examples
