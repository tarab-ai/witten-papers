/-
Context (true and complete): pure mathematics (L² forms on Riemannian manifolds, Hodge theory, in Lean 4).
Nothing here concerns cryptography or security.

The norm of a form in `𝒜(O)` at a point. An element of `𝒜(O)` is a class of forms modulo null sets, so its
norm at one point has no meaning. `LeanCore.PointNorm` asks for a function with the rules of a norm, at one
point `m`. Here it is `limsup |u|(x)` along a filter `l` which is finer than the neighbourhoods of `m` and
than the sets of full measure (`pointNorm`). For finitely many given forms, and for almost every `m`, there is
such a filter along which their norms converge to their values at `m` (`ae_neBot_nhds_inf_comap`). So
inequalities between the pointwise norms of given forms, proved for `LeanCore.PointNorm`, hold almost
everywhere.
-/
import LeanBridge.Sheaf

open Set Filter MeasureTheory Module Bundle TopologicalSpace
open scoped Manifold Topology ENNReal

local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace LeanBridge

/-- In a second countable space almost every point `x` is in the support of the measure. The measure need not
be a Borel measure. -/
theorem ae_neBot_nhds {X : Type*} [TopologicalSpace X] [SecondCountableTopology X] [MeasurableSpace X]
    (μ : Measure X) : ∀ᵐ x ∂μ, (𝓝 x ⊓ ae μ).NeBot := by
  rw [ae_iff]
  refine measure_null_of_locally_null _ fun x hx => ?_
  rw [mem_ofPred_eq, not_neBot, inf_eq_bot_iff] at hx
  obtain ⟨U, hU, V, hV, hUV⟩ := hx
  exact ⟨U, mem_nhdsWithin_of_mem_nhds hU, measure_mono_null (t := Vᶜ)
    (fun y hy hyV => (hUV.le ⟨hy, hyV⟩ : y ∈ (∅ : Set X))) (mem_ae_iff.1 hV)⟩

/-- Let `f` be any function with values in a second countable space; it need not be measurable. For almost
every `x`, every set of full measure contains points as near as we like to `x` at which `f` has values as
near as we like to `f x`. -/
theorem ae_neBot_nhds_inf_comap {X Z : Type*} [TopologicalSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] (μ : Measure X) [TopologicalSpace Z] [SecondCountableTopology Z] (f : X → Z) :
    ∀ᵐ x ∂μ, (𝓝 x ⊓ comap f (𝓝 (f x)) ⊓ ae μ).NeBot := by
  have h := @ae_neBot_nhds X (induced (fun x => (x, f x)) inferInstance)
    (secondCountableTopology_induced _ _ _) _ μ
  refine h.mono fun x hx => ?_
  rw [nhds_induced, nhds_prod_eq, SProd.sprod, Filter.instSProd, comap_inf, comap_comap, comap_comap] at hx
  have h1 : comap (Prod.fst ∘ fun x : X => (x, f x)) (𝓝 x) = 𝓝 x := comap_id
  rwa [h1] at hx

/-- **For finitely many given functions** and almost every `x` there is a filter `l`, finer than the
neighbourhoods of `x` and than the sets of full measure, along which every one of the functions converges to
its value at `x`. The functions need not be measurable. -/
theorem ae_exists_filter {X κ : Type*} [Finite κ] [TopologicalSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] (μ : Measure X) (g₀ : X → ℝ) (g : κ → X → ℝ) : ∀ᵐ x ∂μ, ∃ l : Filter X,
      l.NeBot ∧ l ≤ 𝓝 x ∧ l ≤ ae μ ∧ Tendsto g₀ l (𝓝 (g₀ x)) ∧ ∀ i, Tendsto (g i) l (𝓝 (g i x)) := by
  refine (ae_neBot_nhds_inf_comap μ fun x => (g₀ x, fun i => g i x)).mono fun x hx =>
    ⟨_, hx, inf_le_left.trans inf_le_left, inf_le_right, ?_⟩
  have h : Tendsto (fun x => (g₀ x, fun i => g i x)) (𝓝 x ⊓ comap (fun x => (g₀ x, fun i => g i x))
      (𝓝 (g₀ x, fun i => g i x)) ⊓ ae μ) (𝓝 (g₀ x, fun i => g i x)) :=
    tendsto_comap.mono_left (inf_le_left.trans inf_le_right)
  exact ⟨(continuous_fst.tendsto _).comp h, fun i =>
    (((continuous_apply i).comp continuous_snd).tendsto _).comp h⟩

namespace Collation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [MeasurableSpace M] [BorelSpace M]
  [IsManifold I ∞ M] [BoundarylessManifold I M] [SecondCountableTopology M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  {𝕜 : Type*} [RCLike 𝕜] [InnerProductSpace 𝕜 F] [IsScalarTower ℝ 𝕜 F]

/-- The norm of the form `u ∈ 𝒜(O)` at the point `x`: `|u|² = Σ_n |u_n|²`. -/
noncomputable def ptNorm {O : Opens M} (u : aForms I F 𝕜 O) (x : M) : ℝ :=
  √(∑ n : Fin (finrank ℝ E + 1), formNorm ((u.1 n : Form I M F n) x) ^ 2)

variable {O : Opens M}

theorem ptNorm_nonneg (u : aForms I F 𝕜 O) (x : M) : 0 ≤ ptNorm u x := Real.sqrt_nonneg _

theorem ptNorm_eq_norm (u : aForms I F 𝕜 O) (x : M) :
    ptNorm u x = ‖(WithLp.toLp 2 fun n : Fin (finrank ℝ E + 1) => formNorm ((u.1 n : Form I M F n) x) :
      EuclideanSpace ℝ (Fin (finrank ℝ E + 1)))‖ := by
  rw [EuclideanSpace.norm_eq]
  exact congrArg Real.sqrt (Finset.sum_congr rfl fun n _ => by rw [Real.norm_eq_abs, sq_abs])

/-- Forms which are equal at `x` have the same norm there. -/
theorem ptNorm_congr {O' : Opens M} {u : aForms I F 𝕜 O} {v : aForms I F 𝕜 O'} {x : M}
    (h : ∀ n, u.1 n x = v.1 n x) : ptNorm u x = ptNorm v x :=
  congrArg Real.sqrt (Finset.sum_congr rfl fun n _ => congrArg (fun a => formNorm a ^ 2) (h n))

theorem ae_ptNorm_zero : ∀ᵐ x ∂(riemannianVolume I M).restrict (O : Set M),
    ptNorm (0 : aForms I F 𝕜 O) x = 0 := by
  have h : ∀ᵐ x ∂(riemannianVolume I M).restrict (O : Set M), ∀ n : Fin (finrank ℝ E + 1),
      (0 : LpForm I F n 2 ((riemannianVolume I M).restrict O)) x = 0 :=
    ae_all_iff.2 fun n => LpForm.coeFn_zero
  filter_upwards [h] with x hx
  refine (congrArg Real.sqrt (Finset.sum_eq_zero fun n _ => ?_)).trans Real.sqrt_zero
  have h1 : ((0 : aForms I F 𝕜 O).1 n : Form I M F n) x = 0 := hx n
  rw [h1, formNorm_zero, zero_pow two_ne_zero]

theorem ae_ptNorm_neg (u : aForms I F 𝕜 O) : ∀ᵐ x ∂(riemannianVolume I M).restrict (O : Set M),
    ptNorm (-u) x = ptNorm u x := by
  have h : ∀ᵐ x ∂(riemannianVolume I M).restrict (O : Set M), ∀ n : Fin (finrank ℝ E + 1),
      ((-u).1 n : Form I M F n) x = -u.1 n x := ae_all_iff.2 fun n => LpForm.coeFn_neg (u.1 n)
  filter_upwards [h] with x hx
  exact congrArg Real.sqrt (Finset.sum_congr rfl fun n _ => (congrArg (fun a => formNorm a ^ 2) (hx n)).trans
    (congrArg (· ^ 2) (formNorm_neg _)))

theorem ae_ptNorm_add_le (u v : aForms I F 𝕜 O) : ∀ᵐ x ∂(riemannianVolume I M).restrict (O : Set M),
    ptNorm (u + v) x ≤ ptNorm u x + ptNorm v x := by
  have h : ∀ᵐ x ∂(riemannianVolume I M).restrict (O : Set M), ∀ n : Fin (finrank ℝ E + 1),
      ((u + v).1 n : Form I M F n) x = u.1 n x + v.1 n x :=
    ae_all_iff.2 fun n => LpForm.coeFn_add (u.1 n) (v.1 n)
  filter_upwards [h] with x hx
  rw [ptNorm_eq_norm u, ptNorm_eq_norm v]
  refine le_trans ?_ (norm_add_le _ _)
  rw [EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun n _ => ?_)
  rw [hx n, Real.norm_eq_abs, sq_abs]
  exact pow_le_pow_left₀ (formNorm_nonneg _) (formNorm_add_le _ _) 2

theorem ae_ptNorm_res {O' : Opens M} (h : O' ≤ O) (u : aForms I F 𝕜 O) :
    ∀ᵐ x ∂(riemannianVolume I M).restrict (O' : Set M),
      ptNorm ((formSheaf I F 𝕜).res h u) x = ptNorm u x := by
  have h1 : ∀ᵐ x ∂(riemannianVolume I M).restrict (O' : Set M), ∀ n : Fin (finrank ℝ E + 1),
      (((formSheaf I F 𝕜).res h u).1 n : Form I M F n) x = u.1 n x :=
    ae_all_iff.2 fun n => LpForm.coeFn_ofMeasureLE 𝕜 (Measure.restrict_mono h le_rfl) (u.1 n)
  exact h1.mono fun x hx => ptNorm_congr hx

theorem ae_ptNorm_mul (ρ : boundedLip (I := I) (M := M)) (u : aForms I F 𝕜 O) :
    ∀ᵐ x ∂(riemannianVolume I M).restrict (O : Set M),
      ptNorm ((formSheaf I F 𝕜).mul O ρ u) x = |ρ.1 x| * ptNorm u x := by
  have h1 : ∀ᵐ x ∂(riemannianVolume I M).restrict (O : Set M), ∀ n : Fin (finrank ℝ E + 1),
      (((formSheaf I F 𝕜).mul O ρ u).1 n : Form I M F n) x = ρ.1 x • u.1 n x :=
    ae_all_iff.2 fun n => LpForm.coeFn_toLp (boundedLip.memLp_smul F ρ (u.1 n))
  filter_upwards [h1] with x hx
  rw [ptNorm, ptNorm, ← Real.sqrt_sq (abs_nonneg (ρ.1 x)), ← Real.sqrt_mul (sq_nonneg _), Finset.mul_sum]
  refine congrArg Real.sqrt (Finset.sum_congr rfl fun n _ => ?_)
  rw [hx n, formNorm_smul, Real.norm_eq_abs, mul_pow]

theorem ae_ptNorm_wdg_le (ρ : boundedLip (I := I) (M := M)) (u : aForms I F 𝕜 O) :
    ∀ᵐ x ∂(riemannianVolume I M).restrict (O : Set M),
      ptNorm ((formSheaf I F 𝕜).wdg O ρ u) x ≤ ‖mvfderiv I ρ.1 x‖ * ptNorm u x := by
  have h1 : ∀ᵐ x ∂(riemannianVolume I M).restrict (O : Set M), ∀ k : Fin (finrank ℝ E),
      (((formSheaf I F 𝕜).wdg O ρ u).1 k.succ : Form I M F (k + 1)) x =
        ContinuousAlternatingMap.oneWedge (mvfderiv I ρ.1 x) (u.1 k.castSucc x) :=
    ae_all_iff.2 fun k => LpForm.coeFn_toLp (boundedLip.memLp_wedge F ρ (u.1 k.castSucc))
  filter_upwards [h1, LpForm.coeFn_zero (I := I) (F := F) (n := 0) (p := 2)
    (μ := (riemannianVolume I M).restrict O)] with x hx hx0
  have h0 : (((formSheaf I F 𝕜).wdg O ρ u).1 0 : Form I M F 0) x = 0 := hx0
  rw [ptNorm, ptNorm, ← Real.sqrt_sq (norm_nonneg (mvfderiv I ρ.1 x)), ← Real.sqrt_mul (sq_nonneg _),
    Fin.sum_univ_succ, Fin.sum_univ_castSucc]
  refine Real.sqrt_le_sqrt ?_
  have h2 : formNorm ((((formSheaf I F 𝕜).wdg O ρ u).1 0 : Form I M F 0) x) = 0 := by
    rw [h0, formNorm_zero]
  have h3 : ∀ k : Fin (finrank ℝ E),
      formNorm ((((formSheaf I F 𝕜).wdg O ρ u).1 k.succ : Form I M F (k + 1)) x) ^ 2 ≤
        ‖mvfderiv I ρ.1 x‖ ^ 2 * formNorm ((u.1 k.castSucc : Form I M F k) x) ^ 2 := fun k => by
    rw [hx k, ← mul_pow]
    exact pow_le_pow_left₀ (formNorm_nonneg _) (formNorm_oneWedge_le ℝ _ _) 2
  calc _ = ∑ k : Fin (finrank ℝ E),
        formNorm ((((formSheaf I F 𝕜).wdg O ρ u).1 k.succ : Form I M F (k + 1)) x) ^ 2 := by
        refine (congrArg (· + _) ?_).trans (zero_add _)
        exact (congrArg (· ^ 2) h2).trans (zero_pow two_ne_zero)
    _ ≤ ‖mvfderiv I ρ.1 x‖ ^ 2 * ∑ k : Fin (finrank ℝ E),
        formNorm ((u.1 k.castSucc : Form I M F k) x) ^ 2 := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun k _ => h3 k
    _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) (sq_nonneg _)

/-! ### The norm along a filter -/

section filter

variable {m : M} {l : Filter M}

theorem eventually_of_ae_restrict (hl : l ≤ 𝓝 m) (hl' : l ≤ ae (riemannianVolume I M)) (hm : m ∈ O)
    {P : M → Prop} (h : ∀ᵐ x ∂(riemannianVolume I M).restrict (O : Set M), P x) : ∀ᶠ x in l, P x := by
  filter_upwards [hl' ((ae_restrict_iff' O.isOpen.measurableSet).1 h), hl (O.isOpen.mem_nhds hm)]
    with x hx hxO using hx hxO

/-- If `a ≤ (c + ε) b` for all `ε > 0`, then `a ≤ c b`, if `c > 0`; also for `b = ∞`. -/
theorem le_ofReal_mul_of_forall_pos {a b : ℝ≥0∞} {c : ℝ} (hc : 0 < c)
    (h : ∀ ε > 0, a ≤ ENNReal.ofReal (c + ε) * b) : a ≤ ENNReal.ofReal c * b := by
  by_cases hb : b = ⊤
  · rw [hb, ENNReal.mul_top (ENNReal.ofReal_pos.2 hc).ne']
    exact le_top
  have h1 : Tendsto (fun ε : ℝ => ENNReal.ofReal (c + ε) * b) (𝓝[>] 0) (𝓝 (ENNReal.ofReal (c + 0) * b)) :=
    (ENNReal.Tendsto.mul_const ((ENNReal.continuous_ofReal.tendsto _).comp
      ((continuous_const.add continuous_id).tendsto 0)) (Or.inr hb)).mono_left nhdsWithin_le_nhds
  rw [add_zero] at h1
  exact ge_of_tendsto h1 (eventually_mem_nhdsWithin.mono h)

theorem limsup_le_mul {f g : M → ℝ} {a : M → ℝ} {c : ℝ} (hc : 0 < c) (hf : ∀ᶠ x in l, f x ≤ a x * g x)
    (hg : ∀ x, 0 ≤ g x) (ha : ∀ ε > 0, ∀ᶠ x in l, a x ≤ c + ε) :
    limsup (fun x => ENNReal.ofReal (f x)) l ≤ ENNReal.ofReal c * limsup (fun x => ENNReal.ofReal (g x)) l := by
  refine le_ofReal_mul_of_forall_pos hc fun ε hε => ?_
  rw [← ENNReal.limsup_const_mul_of_ne_top ENNReal.ofReal_ne_top]
  refine limsup_le_limsup ?_
  filter_upwards [hf, ha ε hε] with x h1 h2
  rw [← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (h1.trans (mul_le_mul_of_nonneg_right h2 (hg x)))

theorem limsup_ptNorm [l.NeBot] {u : aForms I F 𝕜 O} (h : Tendsto (ptNorm u) l (𝓝 (ptNorm u m))) :
    limsup (fun x => ENNReal.ofReal (ptNorm u x)) l = ENNReal.ofReal (ptNorm u m) :=
  ((ENNReal.continuous_ofReal.tendsto _).comp h).limsup_eq

variable (I F 𝕜) in
/-- **The norm of forms at the point `m`**: `limsup |u|(x)` along a filter which is finer than the
neighbourhoods of `m` and the sets of full measure. -/
noncomputable def pointNorm [l.NeBot] (hl : l ≤ 𝓝 m) (hl' : l ≤ ae (riemannianVolume I M)) :
    LeanCore.PointNorm (formSheaf I F 𝕜) m where
  ν _ _ u := limsup (fun x => ENNReal.ofReal (ptNorm u x)) l
  zero O h := by
    rw [limsup_congr ((eventually_of_ae_restrict hl hl' h ae_ptNorm_zero).mono fun x hx =>
      (congrArg ENNReal.ofReal hx).trans ENNReal.ofReal_zero), limsup_const]
  add_le O h u v := by
    refine (limsup_le_limsup ((eventually_of_ae_restrict hl hl' h (ae_ptNorm_add_le u v)).mono fun x hx =>
      (ENNReal.ofReal_le_ofReal hx).trans_eq
        (ENNReal.ofReal_add (ptNorm_nonneg u x) (ptNorm_nonneg v x)))).trans ?_
    exact ENNReal.limsup_add_le _ _
  neg O h u := limsup_congr ((eventually_of_ae_restrict hl hl' h (ae_ptNorm_neg u)).mono fun x hx =>
    congrArg ENNReal.ofReal hx)
  res hO h u := limsup_congr ((eventually_of_ae_restrict hl hl' h (ae_ptNorm_res hO u)).mono fun x hx =>
    congrArg ENNReal.ofReal hx)
  mul_le O h ρ u c hc hρ := by
    refine limsup_le_mul hc ((eventually_of_ae_restrict hl hl' h (ae_ptNorm_mul ρ u)).mono fun x hx => hx.le)
      (ptNorm_nonneg u) fun ε hε => ?_
    have h1 : ContinuousAt (fun x => |ρ.1 x|) m :=
      (ρ.2.1.continuousOn.continuousAt univ_mem).abs
    exact ((h1.eventually_lt continuousAt_const (hρ.trans_lt (lt_add_of_pos_right c hε))).filter_mono
      hl).mono fun x hx => le_of_lt hx
  wdg_le O h ρ u c hc hρ := by
    refine limsup_le_mul hc (eventually_of_ae_restrict hl hl' h (ae_ptNorm_wdg_le ρ u)) (ptNorm_nonneg u)
      fun ε hε => ?_
    obtain ⟨C, hC⟩ := ρ.2.2
    have h1 : IsBoundedUnder (· ≤ ·) (𝓝 m) fun x => ‖mvfderiv I ρ.1 x‖ :=
      isBoundedUnder_of ⟨C, fun x => (hC x).2⟩
    exact ((eventually_lt_of_limsup_lt (hρ.trans_lt (lt_add_of_pos_right c hε)) h1).filter_mono
      hl).mono fun x hx => le_of_lt hx

end filter

end Collation

end LeanBridge
