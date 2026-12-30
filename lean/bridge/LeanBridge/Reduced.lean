/-
Context (true and complete): pure mathematics (L² forms on Riemannian manifolds, Hodge theory, in
Lean 4). Nothing here concerns cryptography or security.

Claim 5.4: Corollary 1.2 of the paper on the conjecture of Hausel in even degree, the reduced L²
cohomology of the regular part of a singular space is zero, from Theorem 1.1 (claim 5.3) and the
decomposition of Hodge and Kodaira.
-/
import Geomlib.Hodge.ReducedCohomology
import LeanBridge.SingularEven

open Set Filter MeasureTheory Module Bundle TopologicalSpace
open scoped Manifold Topology ENNReal ManifoldOrientation

local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace LeanBridge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [MeasurableSpace M] [BorelSpace M]
  [IsManifold I ∞ M] [BoundarylessManifold I M] [SecondCountableTopology M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]

/-- **Corollary 1.2 from the statement of Theorem 1.1**, on every Riemannian manifold, complete or
not: if every form in `L²` of degree `l` which is weakly closed and coclosed is zero, then every
weakly closed form in `L²` of degree `l` is the limit in `L²` of forms `dζ` with `ζ` and `dζ` in
`L²`. -/
theorem l2Closed_eq_closure_of_closedCoclosed {l : ℕ}
    (h : ∀ u : Form I M ℂ l, MemLpForm I u 2 (riemannianVolume I M) → IsClosedCoclosed u →
      ∀ᵐ x ∂riemannianVolume I M, u x = 0) :
    LpForm.l2Closed I ℂ (riemannianVolume I M) univ ℂ l =
      (LpForm.l2Exact I ℂ (riemannianVolume I M) univ ℂ l).topologicalClosure := by
  have hμ : IsLocallyHaarOn I univ (riemannianVolume I M) := isLocallyHaarOn_riemannianVolume
  refine (LpForm.l2Closed_eq_topologicalClosure_l2Exact_iff hμ l).2 (eq_bot_iff.2 fun u hu => ?_)
  have h1 : IsClosedCoclosed (u : Form I M ℂ l) := by
    rcases l with _ | l
    · rw [LpForm.harmonic_zero, ← LpForm.l2Closed_eq_ker hμ] at hu
      exact (LpForm.mem_l2Closed_iff hμ).1 hu
    · exact (LpForm.mem_closedCoclosed_iff hμ).1 (LpForm.harmonic_le_closedCoclosed hμ hu)
  refine (Submodule.mem_bot ℂ).2 (LpForm.ext ?_)
  filter_upwards [h u u.memLpForm h1, LpForm.coeFn_zero (I := I) (F := ℂ) (n := l) (p := 2)
    (μ := riemannianVolume I M)] with x hx hx'
  exact hx.trans hx'.symm

/-- The same with `ε`: if the closed forms in `L²` are the closure of the exact ones, then for every
weakly closed `u` in `L²` and `ε > 0` there is `θ = dζ`, `ζ` and `θ` in `L²`, with `‖u - θ‖ ≤ ε`. -/
theorem exists_hasPrimitive_normOn_sub_le {l : ℕ}
    (h : LpForm.l2Closed I ℂ (riemannianVolume I M) univ ℂ l =
      (LpForm.l2Exact I ℂ (riemannianVolume I M) univ ℂ l).topologicalClosure)
    {u : Form I M ℂ l} (hu : MemLpForm I u 2 (riemannianVolume I M))
    (hu' : MHasWeakExtDeriv I univ u (0 : Form I M ℂ (l + 1))) {ε : ℝ} (hε : 0 < ε) :
    ∃ (θ : Form I M ℂ l) (B : ℝ), MemLpForm I θ 2 (riemannianVolume I M) ∧
      HasPrimitive univ (ENNReal.ofReal B) θ ∧ normOn univ (u - θ) ≤ ENNReal.ofReal ε := by
  have hμ : IsLocallyHaarOn I univ (riemannianVolume I M) := isLocallyHaarOn_riemannianVolume
  have h1 : hu.toLp ∈ LpForm.l2Closed I ℂ (riemannianVolume I M) univ ℂ l :=
    (LpForm.mem_l2Closed_iff hμ).2 (hu'.congr_ae hμ subset_rfl
      ((LpForm.coeFn_toLp hu).mono fun x hx _ => hx.symm) (.of_forall fun _ _ => rfl))
  obtain ⟨v, hv, h2⟩ := LpForm.exists_l2Exact_norm_sub_le hμ
    ((LpForm.l2Closed_eq_topologicalClosure_l2Exact_iff hμ l).1 h) h1 hε
  have h3 : normOn univ (u - (v : Form I M ℂ l)) ≤ ENNReal.ofReal ε := by
    have h4 : normOn univ (u - (v : Form I M ℂ l)) =
        eLpNorm (fun x => formNorm ((hu.toLp - v) x)) 2 (riemannianVolume I M) := by
      rw [normOn, Measure.restrict_univ]
      refine eLpNorm_congr_ae ?_
      filter_upwards [LpForm.coeFn_toLp hu, LpForm.coeFn_sub hu.toLp v] with x hx hx'
      rw [hx', Pi.sub_apply, hx]
    rw [h4, ← ENNReal.ofReal_toReal (hu.toLp - v).memLpForm.memLp_formNorm.eLpNorm_lt_top.ne,
      ← LpForm.norm_def]
    exact ENNReal.ofReal_le_ofReal h2
  rcases l with _ | l
  · refine ⟨v, 0, v.memLpForm, ?_, h3⟩
    rw [LpForm.mem_l2Exact_zero.1 hv]
    exact LpForm.coeFn_zero.mono fun x hx _ => hx
  · obtain ⟨ζ, hζ⟩ := (LpForm.mem_l2Exact_succ hμ).1 hv
    refine ⟨v, (normOn univ (ζ : Form I M ℂ l)).toReal, v.memLpForm, ⟨ζ, hζ, ?_⟩, h3⟩
    rw [ENNReal.ofReal_toReal]
    rw [normOn, Measure.restrict_univ]
    exact ζ.memLpForm.memLp_formNorm.eLpNorm_lt_top.ne

namespace Singular

variable {X : Type*} [TopologicalSpace X] {j : C(M, X)} {ϱ : X → ℝ} {IHs : ℕ → Type*}
  [∀ l, AddCommGroup (IHs l)] [∀ l, Module ℂ (IHs l)] {G : ℕ → ℕ → Type*}
  [∀ l i, NormedAddCommGroup (G l i)] [∀ l i, NormedSpace ℂ (G l i)]

/-- **Claim 5.4, Corollary 1.2 of the paper in even degree**: the reduced `L²` cohomology of the
regular part `M` of `X` is zero. For every weakly closed form `u` in `L²` and every `ε > 0` there is
`θ = dζ`, `ζ` and `θ` in `L²`, with `‖u - θ‖ ≤ ε`; in degree 0 this means `u = 0`, see
`HasPrimitive`. The hypotheses are those of `hausel_even` (claim 5.3), in the same order;
`vanishing` rests on the decomposition theorem with the supports of Mauri and Migliorini, and no
weights are used or assumed here.

On a manifold which is not complete this is weaker than Theorem 1.1: on the interval `(-1, 1)` the
reduced cohomology is zero in degree 1, but `dx` is closed and weakly coclosed. The hypotheses hold
for `X = M = ℝ^{4N}`, by hand and not in Lean. An example for the conclusion, which shows that `ε`
cannot be omitted, is in `Geomlib.Hodge.ReducedCohomologyExamples`. -/
theorem corollary_1_2 (hj : Topology.IsOpenEmbedding j) {N : ℕ} (hN : finrank ℝ E = 4 * N)
    {o : ∀ x : M, Orientation ℝ (TangentSpace I x) (Fin (finrank ℝ E))}
    (ho : IsOrientationOn I o univ) (hϱ : Continuous ϱ) (hϱc : ∀ R, IsCompact {x | ϱ x ≤ R})
    (hϱl : MLocallyLipschitzOn I univ (ϱ ∘ j)) (hϱ1 : ∀ x, ‖mvfderiv I (ϱ ∘ j) x‖ ≤ 1)
    -- Proposition 3.3 (a)
    (stokes : ∀ (m l : ℕ) (h : m + 1 + l = finrank ℝ E) (β : Form I M ℂ m)
      (θ : Form I M ℂ (m + 1)) (v : Form I M ℂ l), MemLpForm I β 2 (riemannianVolume I M) →
      MemLpForm I θ 2 (riemannianVolume I M) → HasCompactSupportIn j β →
      MHasWeakExtDeriv I univ β θ → MemLpForm I v 2 (riemannianVolume I M) →
      MHasWeakExtDeriv I univ v (0 : Form I M ℂ (l + 1)) →
      ∫ x, formInner ℂ (formStar o h v x) (θ x) ∂riemannianVolume I M = 0)
    -- Proposition 5.6
    (vanishing : ∀ l, ∀ v : closed I j (⊤ : Opens X) l, HasCompactSupportIn j v.1 →
      (Submodule.Quotient.mk v : Coh I j (⊤ : Opens X) l) = 0)
    -- the constancy along the rays, the decomposition theorem, Proposition 9.3
    (S : Shells (I := I) j ϱ IHs)
    (kernel : ∀ s ≥ S.s₀, ∀ l (u : closed I j (⊤ : Opens X) l),
      res j (O' := S.Yp s) le_top l (Submodule.Quotient.mk u) = 0 →
        ∃ v : closed I j (⊤ : Opens X) l, HasCompactSupportIn j v.1 ∧
          (Submodule.Quotient.mk u : Coh I j (⊤ : Opens X) l) = Submodule.Quotient.mk v)
    {q : ∀ l i, IHs l →ₗ[ℂ] G l i} (D : Splitting S N q)
    (hcontr : ∃ L s₀ : ℝ, ∀ s ≥ s₀, ∃ p y k, Contraction S N q L s p y k)
    (l : ℕ) {u : Form I M ℂ l} (hu : MemLpForm I u 2 (riemannianVolume I M))
    (hu' : MHasWeakExtDeriv I univ u (0 : Form I M ℂ (l + 1))) :
    ∀ ε > 0, ∃ (θ : Form I M ℂ l) (B : ℝ), MemLpForm I θ 2 (riemannianVolume I M) ∧
      HasPrimitive univ (ENNReal.ofReal B) θ ∧ normOn univ (u - θ) ≤ ENNReal.ofReal ε :=
  fun _ hε => exists_hasPrimitive_normOn_sub_le (l2Closed_eq_closure_of_closedCoclosed
    fun _ h1 h2 => hausel_even hj hN ho hϱ hϱc hϱl hϱ1 stokes vanishing S kernel D hcontr h1 h2)
    hu hu' hε

end Singular

end LeanBridge
