/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Operators.CliffordCounting

/-!
# The number of zero vectors is at most the index

`D(h, m) = θ(E p - h B + m L)` are supercharges with a homogeneous `B` of degree 2, and `M` is a
sector. The zero vectors of the massless operator `D(1, 0)` are compared with the massive operators
`D(h, 1)` for `h → ∞`: by dilation and a cut-off they give even low-energy vectors.

## Main statement

* `CliffordModel.finrank_zero_le_index`: if there is no odd low-energy sequence in `M`, then a space
  of even zero vectors in `M` has at most the dimension given by the index of `D(h, 1)` on `M`.

The theorem `CliffordModel.finrank_zero_add_finrank` gives equality, but it needs the knowledge of
all low-energy sequences. Here only the odd ones are needed.
-/

open Filter Topology MeasureTheory InnerProductSpace

namespace CliffordModel

variable {Z Θ S : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]
  [MeasurableSpace Z] [BorelSpace Z] [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ]
  [FiniteDimensional ℝ Θ] [NormedAddCommGroup S] [InnerProductSpace ℂ S] [FiniteDimensional ℂ S]
  {θ : Θ →ₗ[ℝ] S →L[ℂ] S} {E : Z →L[ℝ] Θ} {B : Z → Θ} {L : Z →L[ℝ] Θ} {P : S →L[ℂ] S}
  {M K : Submodule ℂ (States Z S)}

/-- **The number of the zero vectors is at most the index.** `K` is a space of even zero vectors of
`D(1, 0)` in the sector `M`; `D(h, 1)` has compact resolvent and an index `≤ d` on the sector for
all `h > 0`; and no low-energy sequence in `M` consists of odd states. Then `dim K ≤ d`. -/
theorem finrank_zero_le_index (hθ : IsCliffordRep θ) (hB : Continuous B)
    (hB2 : ∀ (r : ℝ) z, B (r • z) = r ^ 2 • B z) (hP : IsParity θ P)
    (hM : IsSector θ E B L P M) (hK : K ≤ ((massD θ E B L 1 0).closedOp volume).ker ⊓ M)
    (heven : K ≤ evenStates P) {d : ℤ}
    (hc : ∀ h : ℝ, 0 < h → CompactOn M (massD θ E B L h 1))
    (hd : ∀ h : ℝ, 0 < h → sectorIndex P M (massD θ E B L h 1) ≤ d)
    (hodd : ∀ (h : ℕ → ℝ) (ψ : ℕ → States Z S), IsLowEnergy (fun h => massD θ E B L h 1) M h ψ →
      ¬∀ n, ψ n ∈ oddStates P) :
    FiniteDimensional ℂ K ∧ (Module.finrank ℂ K : ℤ) ≤ d := by
  obtain ⟨J, hJ1, hJ2, hJ3, hJ4⟩ := exists_lowEnergy_of_zero (L := L) (E := E) hθ hB hB2
  have := hM.isClosed.completeSpace_coe
  have hKk : K ≤ ((massD θ E B L 1 0).closedOp volume).ker := hK.trans inf_le_left
  have hKM : K ≤ M := hK.trans inf_le_right
  set h : ℕ → ℝ := fun n => (n : ℝ) + 1
  have hh (n : ℕ) : 0 < h n := by positivity
  have hht : Tendsto h atTop atTop := tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  set D : ℕ → States Z S →ₗ.[ℂ] States Z S := fun n => (massD θ E B L (h n) 1).closedOp volume
  have hr (n : ℕ) : (D n).Reduces M M := hM.reduces hθ hB _ _
  let Q (n : ℕ) : M →ₗ.[ℂ] M := (D n).part M M
  have hQ (n : ℕ) (u : (Q n).domain) :
      (((u : M) : States Z S), ((Q n u : M) : States Z S)) ∈ (D n).graph :=
    LinearPMap.mem_graph_part_iff.1 (LinearPMap.mem_graph _ u)
  choose w hw hw' using hJ2
  have hdom (n : ℕ) (v : K) : J (h n) ⟨v, hKk v.2⟩ ∈ (D n).domain :=
    LinearPMap.mem_domain_of_mem_graph (hw _ _ (hh n))
  let J' (n : ℕ) : K →ₗ[ℂ] (Q n).domain :=
    LinearMap.codRestrict _ (LinearMap.codRestrict M (J (h n) ∘ₗ Submodule.inclusion hKk)
      fun v => hJ4 P M hM _ _ (hKM v.2)) fun v => (hr n).mem_domain_part_iff.2 (hdom n v)
  have hJ' (n : ℕ) (v : K) : ((J' n v : M) : States Z S) = J (h n) ⟨v, hKk v.2⟩ := rfl
  have key := LinearPMap.IsSupercharge.finrank_le_superIndex_add (Q := Q) (d := d)
    (γ := (P.compLpL 2 volume).restrict hM.parity)
    (fun n => (isSupercharge_massD hθ hB hP _ _).part (hr n) hM.parity) (fun n => hc _ (hh n))
    (fun n => (superIndex_part_eq_sectorIndex _ hM.parity).trans_le (hd _ (hh n))) J'
    (fun n v => Subtype.ext (hJ3 P _ _ (heven v.2)))
    (fun v => (tendsto_norm_of_sub_toScale (hJ1 ⟨v, hKk v.2⟩)).comp hht) (fun v => ?_)
    (L' := PUnit.{1}) (fun _ => 0) fun φ hφ v hv1 hv2 _ hv3 => ?_
  · rwa [Module.finrank_zero_of_subsingleton (M := PUnit.{1}), Nat.cast_zero, add_zero] at key
  · refine ((tendsto_zero_iff_norm_tendsto_zero.1 (hw' ⟨v, hKk v.2⟩)).comp hht).congr fun n => ?_
    exact congrArg norm ((D n).mem_graph_snd_inj (hw _ _ (hh n)) (hQ n _) rfl)
  · refine hodd (h ∘ φ) (fun k => ((v k : M) : States Z S)) ⟨hht.comp hφ.tendsto_atTop,
      fun n => hh _, fun k => (v k : M).2, hv1, fun k => ((Q (φ k) (v k) : M) : States Z S),
      fun k => hQ _ _, tendsto_zero_iff_norm_tendsto_zero.2 hv3⟩ fun k => ?_
    exact congrArg Subtype.val (hv2 k)

/-! ### Example -/

/-- The hypothesis on the odd sequences holds if every low-energy sequence splits into even states,
as in `finrank_zero_add_finrank`: the distance of an odd unit vector from the even states is at
least `1`. So the examples of `Geomlib.Operators.CliffordCountingExamples` are examples here, among
them the oscillator on the line, and a model on a point with `K ≠ 0`. -/
example (hP : IsParity θ P) (heven : K ≤ evenStates P) {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] {Ψ : ℝ → V →ₗ[ℂ] States Z S}
    (hΨ : IsTrial P (fun h => massD θ E B L h 1) M Ψ)
    (hsplit : SplitsInto (fun h => massD θ E B L h 1) M K Ψ) (h : ℕ → ℝ) (ψ : ℕ → States Z S)
    (hψ : IsLowEnergy (fun h => massD θ E B L h 1) M h ψ) : ¬∀ n, ψ n ∈ oddStates P := by
  intro hodd
  obtain ⟨j, hj, F, hF, v, hlim⟩ := hsplit h ψ hψ
  refine not_le_of_gt one_pos (ge_of_tendsto hlim ?_)
  filter_upwards [(hψ.tendsto.comp hj.tendsto_atTop).eventually hΨ.mem] with n hn
  set b := toScale (h (j n)) F + Ψ (h (j n)) v
  have hb : b ∈ evenStates P := Submodule.add_mem _ (toScale_mem_evenStates (heven hF) _) (hn v).2
  have h1 : ψ (j n) ∈ (evenStates P)ᗮ := by
    rw [evenStates, hP.isGrading.orthogonal_evenPart]
    exact hodd _
  have h2 : ⟪ψ (j n), ψ (j n) - b⟫_ℂ = 1 := by
    rw [inner_sub_right, inner_eq_zero_symm.1 (h1 _ hb), sub_zero, inner_self_eq_norm_sq_to_K,
      hψ.norm_eq]
    simp
  calc (1 : ℝ) = ‖⟪ψ (j n), ψ (j n) - b⟫_ℂ‖ := by rw [h2, norm_one]
    _ ≤ ‖ψ (j n)‖ * ‖ψ (j n) - b‖ := norm_inner_le_norm _ _
    _ = _ := by rw [hψ.norm_eq, one_mul, sub_add_eq_sub_sub]

end CliffordModel
