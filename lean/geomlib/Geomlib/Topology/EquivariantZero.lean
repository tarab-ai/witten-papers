/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Topology.CircleLogarithm

/-!
# Zeros of sections of a flat line bundle outside one point

Context (true and complete): pure mathematics, topology. Nothing here concerns cryptography or
security.

A group `Γ` acts properly discontinuously and without fixed points on a connected manifold `M` of
dimension `n ≥ 3`. The sections of the flat line bundle on `M / Γ` with the holonomy
`χ : Γ → U(1)` are the functions `F` on `M` with `F(γ x) = χ(γ) F(x)`. If every map of `M` to the
circle has a logarithm, `Hom(Γ, ℝ) = 0` and `χ ≠ 1`, then every section that is continuous outside
one orbit has a zero.

Proof: if not, `u = F / |F|` is a map to the circle outside the orbit of `p`. Near `p` it has a
logarithm `θ`, since a punctured ball of dimension `≥ 3` has logarithms. With a cutoff `ζ` that is
`0` near `p` one replaces `e^{iθ}` by `e^{iζθ}`. This gives an equivariant map `M → U(1)`; its
logarithm changes under `γ` by a constant `c(γ)`, `c` is a homomorphism to `ℝ`, and `χ = e^{ic}`.

## Main statements

* `eq_one_of_equivariant_circle`: an equivariant map to the circle on the whole space exists only
  for `χ = 1`.
* `exists_zero_of_equivariant`: the theorem.
* `exists_zero_of_flat`: the same for the universal covering `M` of `Q`, with the condition
  `Hom(π₁(Q), ℝ) = 0`.
* `exists_zero_of_odd`: an odd function on the sphere of dimension `≥ 3` has a zero.
-/

open Set Metric Module Filter
open scoped Topology Pointwise

section equivariant

variable {M : Type*} [TopologicalSpace M] {Γ : Type*} [Group Γ] [MulAction Γ M]

/-- If there is an equivariant map to the circle on the whole space, and `Hom(Γ, ℝ) = 0`, then the
holonomy is trivial. -/
theorem eq_one_of_equivariant_circle [ContinuousConstSMul Γ M] [ConnectedSpace M]
    (hM : HasLogarithms M) (hb : ∀ f : Γ →* Multiplicative ℝ, f = 1) {χ : Γ →* Circle}
    {u : M → Circle} (hu : Continuous u) (hequiv : ∀ γ x, u (γ • x) = χ γ * u x) : χ = 1 := by
  obtain ⟨θ, hθ⟩ := hM ⟨u, hu⟩
  have hθ' : ∀ x, u x = Circle.exp (θ x) := hθ
  obtain ⟨p⟩ : Nonempty M := inferInstance
  have h1 : ∀ (γ : Γ) (x : M), Circle.exp (θ (γ • x) - θ x) = χ γ := fun γ x => by
    rw [Circle.exp_sub, ← hθ', ← hθ', hequiv, mul_div_cancel_right]
  have h2 : ∀ (γ : Γ) (x y : M), θ (γ • x) - θ x = θ (γ • y) - θ y := fun γ x y =>
    Circle.isCoveringMap_exp.const_of_comp (g := fun x => θ (γ • x) - θ x)
      ((θ.continuous.comp (continuous_const_smul γ)).sub θ.continuous)
      (fun a b => by rw [h1, h1]) x y
  let c : Γ →* Multiplicative ℝ := MonoidHom.mk' (fun γ => .ofAdd (θ (γ • p) - θ p)) fun γ δ => by
    rw [← ofAdd_add, mul_smul]
    congr 1
    have := h2 γ (δ • p) p
    linarith
  have h3 : ∀ γ : Γ, θ (γ • p) - θ p = 0 := fun γ =>
    congrArg Multiplicative.toAdd (DFunLike.congr_fun (hb c) γ)
  ext1 γ
  rw [← h1 γ p, h3, Circle.exp_zero, MonoidHom.one_apply]

/-- The equivariant continuation of a map: `w` on the open set `W`, whose translates are disjoint,
and `u` outside. They agree outside a compact subset `C` of `W`. -/
private theorem exists_equivariant_gluing [T2Space M] [LocallyCompactSpace M]
    [ContinuousConstSMul Γ M] [ProperlyDiscontinuousSMul Γ M] {χ : Γ →* Circle} {W C : Set M}
    (hW : IsOpen W) (hC : IsCompact C) (hCW : C ⊆ W)
    (hd : ∀ γ : Γ, γ ≠ 1 → Disjoint ((γ • ·) '' W) W) {u w : M → Circle}
    (hw : ContinuousOn w W) (hu : ContinuousOn u (⋃ γ : Γ, (γ • ·) '' C)ᶜ)
    (huw : EqOn u w (W \ C))
    (hequiv : ∀ (γ : Γ), ∀ x ∉ ⋃ γ : Γ, (γ • ·) '' C, u (γ • x) = χ γ * u x) :
    ∃ v : M → Circle, Continuous v ∧ ∀ (γ : Γ) x, v (γ • x) = χ γ * v x := by
  classical
  have huniq : ∀ (γ δ : Γ) x, γ • x ∈ W → δ • x ∈ W → γ = δ := fun γ δ x h1 h2 => by
    by_contra h
    have h3 : γ • x ∈ ((γ * δ⁻¹) • ·) '' W := ⟨δ • x, h2, by simp [mul_smul]⟩
    exact disjoint_left.1 (hd (γ * δ⁻¹) fun h3 => h (mul_inv_eq_one.1 h3)) h3 h1
  let v : M → Circle := fun x =>
    if h : ∃ γ : Γ, γ • x ∈ W then (χ h.choose)⁻¹ * w (h.choose • x) else u x
  have hv1 : ∀ (γ : Γ) x, γ • x ∈ W → v x = (χ γ)⁻¹ * w (γ • x) := fun γ x h => by
    have h' : ∃ γ : Γ, γ • x ∈ W := ⟨γ, h⟩
    simp only [v, dite_eq_left h', huniq _ _ x h'.choose_spec h]
  have hv2 : ∀ x, (¬ ∃ γ : Γ, γ • x ∈ W) → v x = u x := fun x h => by
    simp only [v, dite_eq_right h]
  have hve : ∀ (γ : Γ) x, v (γ • x) = χ γ * v x := fun γ x => by
    by_cases h : ∃ δ : Γ, δ • x ∈ W
    · obtain ⟨δ, hδ⟩ := h
      have h1 : (δ * γ⁻¹) • γ • x = δ • x := by simp [mul_smul]
      rw [hv1 (δ * γ⁻¹) (γ • x) (h1 ▸ hδ), hv1 δ x hδ, h1, map_mul, map_inv, mul_inv, inv_inv]
      rw [mul_comm (χ δ)⁻¹, mul_assoc]
    · rw [hv2 x h, hv2, hequiv]
      · intro hx
        obtain ⟨δ, y, hy, rfl⟩ := mem_iUnion.1 hx
        exact h ⟨δ⁻¹, by simpa using hCW hy⟩
      · rintro ⟨δ, hδ⟩
        exact h ⟨δ * γ, by rwa [mul_smul]⟩
  have hvu : ∀ x, x ∉ ⋃ γ : Γ, (γ • ·) '' C → v x = u x := fun x hx => by
    by_cases h : ∃ δ : Γ, δ • x ∈ W
    · obtain ⟨δ, hδ⟩ := h
      have h1 : δ • x ∉ C := fun h1 => hx (mem_iUnion.2 ⟨δ⁻¹, δ • x, h1, by simp⟩)
      rw [hv1 δ x hδ, ← huw ⟨hδ, h1⟩, hequiv δ x hx, inv_mul_cancel_left]
    · exact hv2 x h
  have hcl : IsClosed (⋃ γ : Γ, (γ • ·) '' C) := by
    refine LocallyFinite.isClosed_iUnion (fun x => ?_)
      fun γ => (hC.image (continuous_const_smul γ)).isClosed
    obtain ⟨K, hK, hxK⟩ := exists_compact_mem_nhds x
    exact ⟨K, hxK, ProperlyDiscontinuousSMul.finite_disjoint_inter_image hC hK⟩
  refine ⟨v, continuous_iff_continuousAt.2 fun x => ?_, hve⟩
  by_cases hx : x ∈ ⋃ γ : Γ, (γ • ·) '' C
  · obtain ⟨γ, y, hy, rfl⟩ := mem_iUnion.1 hx
    have h1 : ContinuousAt v y := by
      refine (hw.continuousAt (hW.mem_nhds (hCW hy))).congr ?_
      filter_upwards [hW.mem_nhds (hCW hy)] with z hz
      rw [hv1 1 z (by rwa [one_smul]), map_one, inv_one, one_mul, one_smul]
    have h2 : v = fun z => χ γ * v (γ⁻¹ • z) := by
      funext z
      rw [← hve, smul_inv_smul]
    have h3 : ContinuousAt (fun z : M => γ⁻¹ • z) (γ • y) :=
      (continuous_const_smul γ⁻¹).continuousAt
    have h4 : ContinuousAt (fun z : M => v (γ⁻¹ • z)) (γ • y) :=
      ContinuousAt.comp (f := fun z : M => γ⁻¹ • z) (g := v) (by rwa [inv_smul_smul]) h3
    rw [h2]
    exact continuousAt_const.mul h4
  · refine (hu.continuousAt (hcl.isOpen_compl.mem_nhds hx)).congr ?_
    filter_upwards [hcl.isOpen_compl.mem_nhds hx] with z hz using (hvu z hz).symm

end equivariant

/-- The point `z / |z|` of the circle; `1` for `z = 0`. -/
private noncomputable def unitPart (z : ℂ) : Circle :=
  if h : z = 0 then 1 else ⟨z / ‖z‖, by
    refine mem_sphere_zero_iff_norm.2 ?_
    rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 h)]⟩

private theorem coe_unitPart {z : ℂ} (h : z ≠ 0) : (unitPart z : ℂ) = z / ‖z‖ := by
  have h1 : unitPart z = _ := dite_eq_right h
  rw [h1]

private theorem unitPart_mul {z : ℂ} (h : z ≠ 0) (a : Circle) :
    unitPart (a * z) = a * unitPart z := by
  refine Circle.ext ?_
  rw [Circle.coe_mul, coe_unitPart h, coe_unitPart (mul_ne_zero a.coe_ne_zero h), norm_mul,
    a.norm_coe, one_mul, mul_div_assoc]

private theorem continuousOn_unitPart : ContinuousOn unitPart {0}ᶜ := by
  have h1 : ContinuousOn (fun z : ℂ => z / ‖z‖) {0}ᶜ :=
    continuousOn_id.div (by fun_prop) fun z hz => by simpa using hz
  exact Topology.IsInducing.subtypeVal.continuousOn_iff.2 (h1.congr fun z hz => coe_unitPart hz)

section sections

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] {Γ : Type*} [Group Γ] [MulAction Γ M]
  [ContinuousConstSMul Γ M] [ProperlyDiscontinuousSMul Γ M]

/-- **Zeros of sections of a flat line bundle**, in any dimension `≥ 3`. If `Hom(Γ, ℝ) = 0` and the
holonomy `χ` is not trivial, a section that is continuous outside one point of `M / Γ` has a
zero. -/
theorem exists_zero_of_equivariant [ConnectedSpace M] (hn : 3 ≤ n) (hM : HasLogarithms M)
    (hfree : ∀ γ : Γ, γ ≠ 1 → ∀ x : M, γ • x ≠ x)
    (hb : ∀ f : Γ →* Multiplicative ℝ, f = 1) {χ : Γ →* Circle} (hχ : χ ≠ 1) (p : M) {F : M → ℂ}
    (hF : ContinuousOn F (MulAction.orbit Γ p)ᶜ) (hequiv : ∀ γ x, F (γ • x) = χ γ * F x) :
    ∃ x ∉ MulAction.orbit Γ p, F x = 0 := by
  by_contra! hne
  refine hχ ?_
  have : LocallyCompactSpace M :=
    ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin n)) M
  obtain ⟨U, hU, hUd⟩ := ProperlyDiscontinuousSMul.exists_nhds_disjoint_image Γ p
  set φ := chartAt (EuclideanSpace ℝ (Fin n)) p with hφ
  have hp : p ∈ φ.source := mem_chart_source _ p
  have hT : φ.target ∩ φ.symm ⁻¹' interior U ∈ 𝓝 (φ p) :=
    (φ.symm.isOpen_inter_preimage isOpen_interior).mem_nhds
      ⟨φ.map_source hp, by
        rw [mem_preimage, φ.left_inv hp]
        exact mem_interior_iff_mem_nhds.2 hU⟩
  obtain ⟨ρ, hρ, hρT⟩ := Metric.mem_nhds_iff.1 hT
  -- the punctured ball does not meet the orbit
  have horb : ∀ y ∈ ball (φ p) ρ \ {φ p}, φ.symm y ∉ MulAction.orbit Γ p := by
    rintro y ⟨hy, hyp⟩ ⟨γ, hγ⟩
    have hyU := interior_subset (hρT hy).2
    have hpU := mem_of_mem_nhds hU
    by_cases h1 : γ = 1
    · refine hyp ?_
      rw [mem_singleton_iff, ← φ.right_inv (hρT hy).1, ← hγ, h1]
      exact congrArg φ (one_smul Γ p)
    · exact disjoint_left.1 (hUd γ (hfree γ h1 p)) ⟨p, hpU, hγ⟩ hyU
  have hu : ContinuousOn (fun x => unitPart (F x)) (MulAction.orbit Γ p)ᶜ :=
    continuousOn_unitPart.comp hF fun x hx => hne x hx
  have hmem : ∀ y : (ball (0 : EuclideanSpace ℝ (Fin n)) ρ \ {0} : Set _),
      φ p + y.1 ∈ ball (φ p) ρ \ {φ p} := fun y =>
    ⟨by simpa using y.2.1, by simpa using y.2.2⟩
  -- the logarithm in the punctured ball
  obtain ⟨θ, hθ⟩ := hasLogarithms_ball_diff hn hρ
    ⟨fun y => unitPart (F (φ.symm (φ p + y.1))), by
      refine hu.comp_continuous ?_ fun y => horb _ (hmem y)
      exact φ.continuousOn_symm.comp_continuous (by fun_prop) fun y => (hρT (hmem y).1).1⟩
  have hθ' : ∀ y, unitPart (F (φ.symm (φ p + y.1))) = Circle.exp (θ y) := hθ
  -- the cutoff
  let ζ : EuclideanSpace ℝ (Fin n) → ℝ := fun y => max 0 (min 1 (4 * ‖y‖ / ρ - 1))
  have hζc : Continuous ζ := by fun_prop
  have hζ0 : ∀ y, ‖y‖ < ρ / 4 → ζ y = 0 := fun y hy => by
    refine max_eq_left ((min_le_right _ _).trans ?_)
    rw [sub_nonpos, div_le_one hρ]
    linarith
  have hζ1 : ∀ y, ρ / 2 < ‖y‖ → ζ y = 1 := fun y hy => by
    have h1 : 1 ≤ 4 * ‖y‖ / ρ - 1 := by
      rw [le_sub_iff_add_le, le_div_iff₀ hρ]
      linarith
    simp only [ζ, min_eq_left h1]
    exact max_eq_right zero_le_one
  classical
  let Θ : EuclideanSpace ℝ (Fin n) → ℝ := fun y =>
    if h : y ∈ (ball (0 : EuclideanSpace ℝ (Fin n)) ρ \ {0} : Set _) then ζ y * θ ⟨y, h⟩ else 0
  have hΘ : ∀ y (h : y ∈ (ball (0 : EuclideanSpace ℝ (Fin n)) ρ \ {0} : Set _)),
      Θ y = ζ y * θ ⟨y, h⟩ := fun y h => dite_eq_left h
  have hΘc : ContinuousOn Θ (ball 0 ρ) := by
    intro y hy
    refine ContinuousAt.continuousWithinAt ?_
    by_cases h0 : y = 0
    · refine continuousAt_const.congr (f := fun _ => (0 : ℝ)) ?_
      filter_upwards [ball_mem_nhds y (by positivity : 0 < ρ / 4)] with z hz
      rw [h0, mem_ball_zero_iff] at hz
      by_cases h : z ∈ (ball (0 : EuclideanSpace ℝ (Fin n)) ρ \ {0} : Set _)
      · rw [hΘ z h, hζ0 z hz, zero_mul]
      · simp only [Θ, dite_eq_right h]
    · have h1 : ContinuousOn Θ (ball (0 : EuclideanSpace ℝ (Fin n)) ρ \ {0} : Set _) :=
        continuousOn_iff_continuous_domRestrict.2 (((hζc.comp continuous_subtypeVal).mul
          θ.continuous).congr fun z => (hΘ z.1 z.2).symm)
      exact h1.continuousAt ((isOpen_ball.sdiff isClosed_singleton).mem_nhds ⟨hy, h0⟩)
  -- the gluing
  set W := φ.source ∩ φ ⁻¹' ball (φ p) ρ with hWdef
  have hW : IsOpen W := φ.isOpen_inter_preimage isOpen_ball
  have hWU : W ⊆ U := fun x hx => by
    have h1 := interior_subset (hρT hx.2).2
    rwa [φ.left_inv hx.1] at h1
  set C := φ.symm '' closedBall (φ p) (ρ / 2) with hCdef
  have hCb : closedBall (φ p) (ρ / 2) ⊆ ball (φ p) ρ := closedBall_subset_ball (by linarith)
  have hC : IsCompact C := (isCompact_closedBall _ _).image_of_continuousOn
    (φ.continuousOn_symm.mono fun y hy => (hρT (hCb hy)).1)
  have hCW : C ⊆ W := by
    rintro _ ⟨y, hy, rfl⟩
    have h1 := (hρT (hCb hy)).1
    exact ⟨φ.map_target h1, by rw [mem_preimage, φ.right_inv h1]; exact hCb hy⟩
  have hd : ∀ γ : Γ, γ ≠ 1 → Disjoint ((γ • ·) '' W) W := fun γ hγ =>
    (hUd γ (hfree γ hγ p)).mono (image_mono hWU) hWU
  have hpC : p ∈ C := ⟨φ p, mem_closedBall_self (by positivity), φ.left_inv hp⟩
  have hsub : ∀ x ∉ ⋃ γ : Γ, (γ • ·) '' C, x ∉ MulAction.orbit Γ p := by
    rintro _ hx ⟨γ, rfl⟩
    exact hx (mem_iUnion.2 ⟨γ, p, hpC, rfl⟩)
  obtain ⟨v, hv, hve⟩ := exists_equivariant_gluing (χ := χ) hW hC hCW hd
    (u := fun x => unitPart (F x)) (w := fun x => Circle.exp (Θ (φ x - φ p)))
    (Circle.exp.continuous.comp_continuousOn (hΘc.comp
      ((φ.continuousOn.mono inter_subset_left).sub continuousOn_const)
      fun x hx => by simpa [dist_eq_norm] using hx.2)) (hu.mono hsub) (fun x hx => by
      have h1 : ρ / 2 < ‖φ x - φ p‖ := by
        by_contra! h
        exact hx.2 ⟨φ x, by rwa [mem_closedBall, dist_eq_norm], φ.left_inv hx.1.1⟩
      have h2 : φ x - φ p ∈ (ball (0 : EuclideanSpace ℝ (Fin n)) ρ \ {0} : Set _) :=
        ⟨by simpa [dist_eq_norm] using hx.1.2, by
          rw [mem_singleton_iff, ← norm_eq_zero]
          exact ((by positivity : 0 < ρ / 2).trans h1).ne'⟩
      change unitPart (F x) = Circle.exp (Θ (φ x - φ p))
      rw [hΘ _ h2, hζ1 _ h1, one_mul, ← hθ', add_sub_cancel, φ.left_inv hx.1.1])
    (fun γ x hx => by
      rw [hequiv, unitPart_mul (hne x (hsub x hx))])
  exact eq_one_of_equivariant_circle hM hb hv hve

/-- **Zeros of sections of a flat line bundle on `Q`**: `M` is the universal covering of `Q`, and
`b₁(Q) = 0` in the form `Hom(π₁(Q), ℝ) = 0`. -/
theorem exists_zero_of_flat [SimplyConnectedSpace M] (hn : 3 ≤ n)
    (hfree : ∀ γ : Γ, γ ≠ 1 → ∀ x : M, γ • x ≠ x) {Q : Type*} [TopologicalSpace Q] {q : M → Q}
    (hq : IsQuotientCoveringMap q Γ) (x₀ : Q)
    (hb : ∀ f : FundamentalGroup Q x₀ →* Multiplicative ℝ, f = 1) {χ : Γ →* Circle} (hχ : χ ≠ 1)
    (p : M) {F : M → ℂ} (hF : ContinuousOn F (MulAction.orbit Γ p)ᶜ)
    (hequiv : ∀ γ x, F (γ • x) = χ γ * F x) :
    ∃ x, q x ≠ q p ∧ F x = 0 := by
  have : LocallyPathConnectedSpace M :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin n)) M
  obtain ⟨m₀, hm₀⟩ := hq.surjective x₀
  have hb' : ∀ f : Γ →* Multiplicative ℝ, f = 1 := fun f => by
    let E := hq.fundamentalGroupEquiv ⟨m₀, hm₀⟩
    let g : FundamentalGroup Q x₀ →* Multiplicative ℝ :=
      MonoidHom.mk' (fun δ => f (E δ).unop) fun δ δ' => by
        rw [map_mul, MulOpposite.unop_mul, map_mul, mul_comm]
    ext1 γ
    have h1 : f (E (E.symm (MulOpposite.op γ))).unop = 1 := DFunLike.congr_fun (hb g) _
    rwa [E.apply_symm_apply] at h1
  obtain ⟨x, hx, hx0⟩ := exists_zero_of_equivariant hn (hasLogarithms_of_simplyConnected M) hfree
    hb' hχ p hF hequiv
  exact ⟨x, fun h => hx (hq.apply_eq_iff_mem_orbit.1 h), hx0⟩

end sections

/-! ### Example: odd functions on a sphere -/

/-- **Example**: an odd complex function on the sphere of dimension `n ≥ 3` that is continuous
outside two opposite points has a zero outside these points. For `n = 2` this is false: the function
`(x₁ + i x₂) / |x₁ + i x₂|` has no zero outside the poles. -/
theorem exists_zero_of_odd {n : ℕ} (hn : 3 ≤ n)
    (p : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
    {F : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℂ} (hF : ContinuousOn F {p, -p}ᶜ)
    (hodd : ∀ x, F (-x) = -F x) : ∃ x, x ≠ p ∧ x ≠ -p ∧ F x = 0 := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) := ⟨by simp⟩
  -- the group `{1, -1}`
  have h1 : ∀ γ : sphere (0 : ℝ) 1, γ = 1 ∨ γ = -1 := fun γ => by
    have h2 : |γ.1| = 1 := mem_sphere_zero_iff_norm.1 γ.2
    exact (eq_or_eq_neg_of_abs_eq h2).imp (fun h => Subtype.ext h) fun h => Subtype.ext h
  have hne : (-1 : sphere (0 : ℝ) 1) ≠ 1 := fun h => by
    have h2 : (-1 : ℝ) = 1 := congrArg Subtype.val h
    norm_num at h2
  have : Finite (sphere (0 : ℝ) 1) :=
    Set.finite_univ_iff.1 ((Set.toFinite {1, -1}).subset fun γ _ => h1 γ)
  have hneg : ∀ x : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
      (-1 : sphere (0 : ℝ) 1) • x = -x := fun x => Subtype.ext (neg_one_smul ℝ x.1)
  have hsq : ∀ γ : sphere (0 : ℝ) 1, γ * γ = 1 := fun γ => by
    rcases h1 γ with rfl | rfl
    · exact one_mul 1
    · exact Subtype.ext (by simp)
  -- the character with the value `-1`
  let χ : sphere (0 : ℝ) 1 →* Circle := MonoidHom.mk'
    (fun γ => ⟨(γ.1 : ℂ), mem_sphere_zero_iff_norm.2 (by
      rw [Complex.norm_real]
      exact mem_sphere_zero_iff_norm.1 γ.2)⟩) fun γ δ => Circle.ext (Complex.ofReal_mul _ _)
  have hχ : ∀ γ, (χ γ : ℂ) = (γ.1 : ℂ) := fun γ => rfl
  have : ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
    isConnected_iff_connectedSpace.1 (isConnected_sphere (by
      rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
      exact_mod_cast (by omega : 1 < n + 1)) _ zero_le_one)
  have horb : MulAction.orbit (sphere (0 : ℝ) 1) p = {p, -p} := by
    ext x
    constructor
    · rintro ⟨γ, rfl⟩
      rcases h1 γ with rfl | rfl
      · exact Or.inl (one_smul _ p)
      · exact Or.inr (hneg p)
    · rintro (rfl | rfl)
      · exact MulAction.mem_orbit_self _
      · exact ⟨-1, hneg p⟩
  have hfree : ∀ γ : sphere (0 : ℝ) 1, γ ≠ 1 →
      ∀ x : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, γ • x ≠ x := fun γ hγ x => by
    rw [(h1 γ).resolve_left hγ, hneg]
    exact (ne_neg_of_mem_unit_sphere ℝ x).symm
  have hb : ∀ f : sphere (0 : ℝ) 1 →* Multiplicative ℝ, f = 1 := fun f => by
    ext1 γ
    have h2 : f γ * f γ = 1 := by rw [← map_mul, hsq, map_one]
    have h3 : (f γ).toAdd + (f γ).toAdd = 0 := congrArg Multiplicative.toAdd h2
    exact Multiplicative.toAdd.injective (add_self_eq_zero.1 h3)
  have hχ1 : χ ≠ 1 := fun h => by
    have h2 : (χ (-1) : ℂ) = 1 := by rw [h]; rfl
    rw [hχ] at h2
    have h3 : ((-1 : ℝ) : ℂ) = 1 := h2
    norm_num at h3
  have hequiv : ∀ γ x, F (γ • x) = χ γ * F x := fun γ x => by
    rcases h1 γ with rfl | rfl
    · rw [one_smul, map_one, Circle.coe_one, one_mul]
    · rw [hneg, hodd, hχ]
      simp
  obtain ⟨x, hx, hx0⟩ := exists_zero_of_equivariant hn (hasLogarithms_sphere (by omega)) hfree hb
    hχ1 p (horb ▸ hF) hequiv
  rw [horb] at hx
  exact ⟨x, fun h => hx (Or.inl h), fun h => hx (Or.inr h), hx0⟩
