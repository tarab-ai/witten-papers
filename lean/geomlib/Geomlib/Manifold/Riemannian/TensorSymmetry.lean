/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Manifold.Riemannian.CurvatureIdentities

/-!
# Symmetries and traces of covariant derivatives of tensors

An identity between the components of a smooth tensor field holds also for the components of its
covariant derivative.

## Main statements

* `IsSmoothTensor.sum_nablaAt_perm_eq_zero`: a linear relation between `T` and the tensors with
  permuted arguments holds for `∇T`.
* `IsTraceFree`, `IsTraceFree.nablaAt`: the covariant derivative of a tensor whose trace in two
  places vanishes has the same property.
-/

open Set Filter Module Bundle CovariantDerivative
open scoped Manifold Topology ContDiff

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
  {k : ℕ} {T : ∀ x : M, (Fin k → TangentSpace I x) → ℝ}

section trace

variable (I) in
/-- The trace of the tensor `T` in the places `p` and `q` vanishes, in every orthonormal basis. -/
def IsTraceFree (T : ∀ x : M, (Fin k → TangentSpace I x) → ℝ) (p q : Fin k) : Prop :=
  ∀ (x : M) (d : ℕ) (b : OrthonormalBasis (Fin d) ℝ (TangentSpace I x)) (f : Fin k → Fin d),
    ∑ i, T x (fun l => b (Function.update (Function.update f p i) q i l)) = 0

end trace

variable [T2Space M]

/-- **A linear relation between a tensor and its permutations** holds for the covariant
derivative. -/
theorem IsSmoothTensor.sum_nablaAt_perm_eq_zero (hT : IsSmoothTensor T) {S : Type*} [Fintype S]
    (c : S → ℝ) (σ : S → Equiv.Perm (Fin k))
    (h : ∀ (x : M) (a : Fin k → TangentSpace I x), ∑ s, c s * T x (a ∘ σ s) = 0) (x : M)
    (u : TangentSpace I x) (a : Fin k → TangentSpace I x) :
    ∑ s, c s * _root_.nablaAt I T x (Fin.cons u (a ∘ σ s)) = 0 := by
  choose A hA hAa using fun i => exists_contMDiff_apply_eq x (a i)
  have ha : a = fun i => A i x := funext fun i => (hAa i).symm
  subst ha
  have h1 : ∀ s, _root_.nablaAt I T x (Fin.cons u ((fun i => A i x) ∘ σ s)) =
      d% (fun y => T y ((fun i => A i y) ∘ σ s)) x u - ∑ j, T x (Function.update
        (fun i => A i x) j (leviCivitaConnection I M (A j) x u) ∘ σ s) := by
    intro s
    rw [hT.nablaAt_apply (A := fun i => A (σ s i)) (fun i => hA _ x) (fun i => rfl),
      ← Equiv.sum_comp (σ s) fun j => T x (Function.update (fun i => A i x) j
        (leviCivitaConnection I M (A j) x u) ∘ σ s)]
    simp only [Fin.cons_zero]
    congr 1
    refine Finset.sum_congr rfl fun i _ => congrArg (T x) (funext fun j => ?_)
    by_cases hj : j = i
    · subst hj; simp
    · rw [Function.update_of_ne hj, Function.comp_apply,
        Function.update_of_ne ((σ s).injective.ne hj)]
  have h2 : ∀ s, MDiffAt (fun y => T y ((fun i => A i y) ∘ σ s)) x := fun s =>
    mdiffAt_function (hT.contMDiff (fun i => A (σ s i)) (fun i => hA _) x)
  have h3 : ∑ s, c s * d% (fun y => T y ((fun i => A i y) ∘ σ s)) x u = 0 := by
    have h4 : d% (fun y => ∑ s, c s * T y ((fun i => A i y) ∘ σ s)) x = 0 := by
      have : (fun y => ∑ s, c s * T y ((fun i => A i y) ∘ σ s)) = fun _ => 0 :=
        funext fun y => h y _
      rw [this, mvfderiv_const]
    have h5 := congrArg (fun L : TangentSpace I x →L[ℝ] ℝ => L u) h4
    have h6 : ∀ s, d% (fun y => c s * T y ((fun i => A i y) ∘ σ s)) x u =
        c s * d% (fun y => T y ((fun i => A i y) ∘ σ s)) x u := fun s => by
      rw [mvfderiv_fun_mul mdifferentiableAt_const (h2 s), mvfderiv_const]
      simp
    have h7 : ∀ s, MDiffAt (fun y => c s * T y ((fun i => A i y) ∘ σ s)) x := fun s =>
      mdifferentiableAt_const.mul (h2 s)
    rw [mvfderiv_fun_finset_sum _ h7] at h5
    simpa [h6] using h5
  simp only [h1, mul_sub, Finset.sum_sub_distrib, h3, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp [h]

/-- **The covariant derivative of a trace-free tensor is trace-free.** -/
theorem IsTraceFree.nablaAt (hT : IsSmoothTensor T) {p q : Fin k} (hpq : p ≠ q)
    (h : IsTraceFree I T p q) : IsTraceFree I (_root_.nablaAt I T) p.succ q.succ := by
  intro x d b f
  obtain ⟨W, hWx, hW, hW'⟩ := exists_contMDiff_orthonormalFrame x b
  let g : Fin k → Fin d := fun i => f i.succ
  let F : Fin d → Fin k → Fin d := fun i => Function.update (Function.update g p i) q i
  have hF : ∀ i, (fun l => b (Function.update (Function.update f p.succ i) q.succ i l)) =
      (Fin.cons (b (f 0)) fun l => b (F i l) : Fin (k + 1) → TangentSpace I x) := by
    intro i
    have h1 : f = Fin.cons (f 0) g := (Fin.cons_self_tail f).symm
    funext l
    rw [h1, ← Fin.cons_update, ← Fin.cons_update]
    refine Fin.cases rfl (fun _ => rfl) l
  simp only [hF]
  let c : Fin d → Fin d → ℝ := fun p q =>
    inner ℝ (b q) (leviCivitaConnection I M (W p) x (b (f 0)))
  have hc : ∀ p q, c p q = -c q p := fun p q => by
    simpa only [hWx] using inner_leviCivitaConnection_frame hW hW' (b (f 0)) p q
  have h1 : ∀ i, _root_.nablaAt I T x (Fin.cons (b (f 0)) fun l => b (F i l)) =
      d% (fun y => T y fun l => W (F i l) y) x (b (f 0)) -
        ∑ l, ∑ r, c (F i l) r * T x fun j => b (Function.update (F i) l r j) := fun i => by
    rw [hT.mvfderiv_frame hW b hWx]
    ring
  have h2 : ∑ i, d% (fun y => T y fun l => W (F i l) y) x (b (f 0)) = 0 := by
    have h3 : ∀ᶠ y in 𝓝 x, ∑ i, T y (fun l => W (F i l) y) = 0 := by
      filter_upwards [hW'] with y hy
      obtain ⟨b', hb'⟩ := hy
      simp only [← hb']
      exact h y d b' g
    have h4 := mvfderiv_congr_of_eventuallyEq h3 (b (f 0))
    rw [mvfderiv_fun_finset_sum _ fun i => mdiffAt_function
      (hT.contMDiff (fun l => W (F i l)) (fun l => hW _) x), mvfderiv_const] at h4
    simpa using h4
  simp only [h1, Finset.sum_sub_distrib, h2, zero_sub, neg_eq_zero]
  rw [Finset.sum_comm]
  -- the places `p` and `q` together, and every other place, give zero
  have h3 : ∀ l, l ≠ p → l ≠ q →
      ∑ i, ∑ r, c (F i l) r * T x (fun j => b (Function.update (F i) l r j)) = 0 := by
    intro l hp hq
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun r _ => ?_
    have h4 : ∀ i, F i l = g l := fun i => by simp [F, hp, hq]
    have h5 : ∀ i, Function.update (F i) l r =
        Function.update (Function.update (Function.update g l r) p i) q i := fun i => by
      simp only [F]
      rw [Function.update_comm hq.symm, Function.update_comm hp.symm]
    simp only [h4, h5, ← Finset.mul_sum]
    rw [h x d b, mul_zero]
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ p), ← Finset.sum_erase_add _ _
    (Finset.mem_erase.2 ⟨hpq.symm, Finset.mem_univ q⟩), Finset.sum_eq_zero fun l hl => ?_]
  · have h4 : ∀ i r, Function.update (F i) p r = Function.update (Function.update g p r) q i :=
      fun i r => by
        simp only [F]
        rw [Function.update_comm hpq.symm, Function.update_idem]
    have h5 : ∀ i r, Function.update (F i) q r = Function.update (Function.update g p i) q r :=
      fun i r => by simp only [F, Function.update_idem]
    have h6 : ∀ i, F i p = i := fun i => by simp [F, hpq]
    have h7 : ∀ i, F i q = i := fun i => by simp [F]
    simp only [h4, h5, h6, h7]
    rw [zero_add, Finset.sum_comm, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun r _ => ?_
    rw [hc]
    ring
  · simp only [Finset.mem_erase] at hl
    exact h3 l hl.2.1 hl.1

end
