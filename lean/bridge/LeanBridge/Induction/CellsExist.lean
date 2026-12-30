/-
Context (true and complete): pure mathematics (L² forms on Riemannian manifolds, coverings by boxes,
in Lean 4). Nothing here concerns cryptography or security.

Claim 4.13, Step 0 of the proof of Theorem 19.1 (`t:ind`) of the paper on Hausel's conjecture in odd
degree (`note-hausel-all/part2-forms.tex`, Section "Step 0: the cells", label `ss:cells`): the cells
for an admissible box, the partition of unity on `M`, and the contractions of the pairs.

* `Setting.exists_gridOn`: the grid for an admissible box, with (e:mingood).
* `GridOn.exists_partition`: the partition of unity on `M`, from Lemmas `l:grad` and `l:region`.
* `Setting.exists_thresholds`: Proposition 19.2 for a finite list of thresholds.
* `Setting.Cells.contractible`: the contractions of the pairs `O_S(lam θ_k) ⊂ O_S(lam' θ_k)`.
* `Setting.cellsExist`: **Step 0**.

The constants are chosen in this order: `η`, the sides `η' s_v` of the cells with
`η' ≤ c / (cl n)` for the constants of `ŝ` and for `η`, `c₁ = η' / 2`, `θ₁ = η' / 128`, a bound `N`
for `|S|`, `a = θ₁ / (4 cl 32 ^ N)`, `C₁`, and `R₀`. They depend on the type only.
-/
import LeanBridge.Induction.Assembly
import LeanBridge.Induction.CellsGeometry

open Set Filter MeasureTheory Module Bundle TopologicalSpace
open scoped Manifold Topology ENNReal NNReal

local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace LeanBridge.Induction

open Collation LeanCore

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [MeasurableSpace M]
  [BorelSpace M] [IsManifold I ∞ M] [BoundarylessManifold I M] [SecondCountableTopology M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]

/-! ### Contractions: change of the index set -/

/-- Another index set for the coordinates. -/
theorem HasContraction.reindex {Om Op : Opens M} {B B' : Type*} [Fintype B] [Fintype B']
    {κ : DR I ℂ ℂ Om →ₗ[ℂ] (B → ℂ)} {deg : B → ℕ} {a : B → ℤ} {s L : ℝ}
    (h : HasContraction I Om Op κ deg a s L) {e : B' → B} (he : Function.Bijective e) :
    HasContraction I Om Op (LinearMap.funLeft ℂ ℂ e ∘ₗ κ) (deg ∘ e) (a ∘ e) s L := by
  obtain ⟨hO, ⟨c⟩⟩ := h
  let σ : B' ≃ B := Equiv.ofBijective e he
  have hσ (b : B) : e (σ.symm b) = b := σ.apply_symm_apply b
  have hσ' (b : B') : σ.symm (e b) = b := σ.symm_apply_apply b
  have hr (x : B → ℂ) : ruleNorm (a ∘ e) s (fun b => x (e b)) = ruleNorm a s x :=
    he.sum_comp fun b => s ^ a b * ‖x b‖
  have hr' (x : B' → ℂ) : ruleNorm a s (fun b => x (σ.symm b)) = ruleNorm (a ∘ e) s x := by
    rw [← hr]
    simp only [hσ']
  refine ⟨hO, ⟨{
    p := LinearMap.funLeft ℂ ℂ e ∘ₗ c.p
    j := c.j ∘ₗ LinearMap.funLeft ℂ ℂ σ.symm
    k := c.k
    j_closed := fun x => c.j_closed _
    j_class := fun x => ?_
    homotopy := fun u => ?_
    p_degree := fun l u hu b hb => c.p_degree l u hu (e b) hb
    j_degree := fun l x hx => c.j_degree l _ fun b hb => hx _ ?_
    k_degree := c.k_degree
    p_le := fun u => (hr (c.p u)).trans_le (c.p_le u)
    j_le := fun x => (c.j_le _).trans_eq (congrArg _ (hr' x))
    k_le := c.k_le }⟩⟩
  · have h1 := c.j_class (LinearMap.funLeft ℂ ℂ σ.symm x)
    funext b
    exact (congrFun h1 (e b)).trans (congrArg x (hσ' b))
  · have h1 : LinearMap.funLeft ℂ ℂ σ.symm (LinearMap.funLeft ℂ ℂ e (c.p u)) = c.p u :=
      funext fun b => congrArg (c.p u) (hσ b)
    exact (congrArg (fun x => (formSheaf I ℂ ℂ).res hO u - c.j x) h1).trans (c.homotopy u)
  · change (deg (e (σ.symm b)) : ℤ) ≠ l
    rwa [hσ]

/-! ### The partition of unity on `M` -/

/-- Functions on `Y_x` which are Lipschitz and have values in `[0, 1]`. -/
theorem mem_boundedLip_of_lipschitz {n : ℕ} {f : Y n → ℝ} {L : ℝ≥0} (h : LipschitzWith L f)
    (h0 : ∀ x, 0 ≤ f x) (h1 : ∀ x, f x ≤ 1) : f ∈ boundedLip (I := 𝓘(ℝ, Y n)) (M := Y n) :=
  ⟨(mlocallyLipschitzOn_iff isOpen_univ).2 h.locallyLipschitz.locallyLipschitzOn, max 1 L,
    fun x => ⟨((Real.norm_of_nonneg (h0 x)).trans_le (h1 x)).trans (le_max_left _ _),
      (h.norm_mvfderiv_le x).trans (le_max_right _ _)⟩⟩

/-- **The partition of unity of Step 0**: the functions `ρ_v (y, s_P)`, extended by zero. If the
sizes are at least `R`, they do not depend on `s_P` where `s_P ≤ R / 2`. -/
theorem GridOn.exists_partition {n : ℕ} {c : Centre n M} {D : Box n} {V : Type*} [Fintype V]
    [LinearOrder V] {A : V → Grid.Cell (2 * n)} {s η c₁ θ₁ θ cl : ℝ} {N : ℕ}
    (G : GridOn D A s η c₁ θ₁ θ cl N) (hθ : 0 < θ) {R : ℝ} (hR : 1 < R) (h2 : ∀ v, R ≤ (A v).s)
    (hy : ContMDiffOn I 𝓘(ℝ, Y n) ∞ c.y c.U)
    (hs : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ c.sP (c.U ∩ {m | c.sP m ≠ 0})) {C : ℝ} (hC : 0 ≤ C)
    (hy' : ∀ m ∈ c.U, ‖mvfderiv I c.y m‖ ≤ C)
    (hs' : ∀ m ∈ c.U, 1 / 2 ≤ c.sP m → ‖mvfderiv I c.sP m‖ ≤ C)
    (hK : ∀ K ⊆ (D.dil (1 + θ) : Set (Y n)), IsCompact K → IsCompact (c.part K (2 * s))) :
    ∃ ρ : V → M → ℝ, (∀ v, ρ v ∈ boundedLip (I := I) (M := M)) ∧ (∀ v x, 0 ≤ ρ v x) ∧
      (∀ x ∈ c.bo (D.dil 1) s, ∑ v, ρ v x = 1) ∧
      (∀ S : (Grid.nerve A).S, ∀ x ∈ c.bo (D.dil 1) s, (∀ v ∈ S.1, x ∈ tsupport (ρ v)) →
        x ∈ cellO D θ₁ c S (1 / 2)) ∧
      (∀ S : Finset V, S.Nonempty → S ∉ (Grid.nerve A).simp → ∀ x ∈ c.bo (D.dil 1) s,
        ¬∀ v ∈ S, x ∈ tsupport (ρ v)) ∧
      (∀ v x, ‖mvfderiv I (ρ v) x‖ ≤ rhoC (2 * n) (θ₁ / 32 ^ N) * cl * C / (A v).s) ∧
      ∀ v, ∃ f ∈ boundedLip (I := 𝓘(ℝ, Y n)) (M := Y n), ∀ x ∈ c.U, c.sP x ≤ R / 2 →
        ρ v x = f (c.y x) := by
  have hs0 := G.s_pos
  have hcl := G.one_le_cl
  set c' : ℝ := θ₁ / 32 ^ N with hc'
  have h0 : 0 < c' := div_pos G.θ₁_pos (by positivity)
  have h1 : c' ≤ c₁ := (div_le_self G.θ₁_pos.le (one_le_pow₀ (by norm_num))).trans
    (by linarith [G.θ₁_le, G.θ₁_pos])
  have hrho : 0 ≤ rhoC (2 * n) c' := by
    have := BoxFamily.transitionBound_nonneg
    rw [rhoC]; positivity
  have hw (i : Fin (2 * n)) : 0 < D.w i := by
    have h3 := G.θ₁_w i
    have h4 := mul_pos G.θ₁_pos hs0
    by_contra h5
    nlinarith
  obtain ⟨K, hK1, hK2, hK3⟩ := Box.exists_isCompact (D := D) (lam := 1 + θ / 2) (lam' := 1 + θ)
    hw (by linarith)
  have hKc := hK K hK3 hK1
  have hsupp (v : V) (y : Y n) (t : ℝ) (h : cellRho D A c' (R / 2) v (y, t) ≠ 0) :
      y ∈ K ∧ t ≤ 2 * s :=
    ⟨hK2 (G.cellRho_supp h0 le_rfl v h).1, (G.cellRho_supp h0 le_rfl v h).2⟩
  have hpos (v : V) : 0 ≤ rhoC (2 * n) c' * cl / (A v).s := by
    have := G.grid.pos v
    positivity
  have hflat (v : V) (y : Y n) (t : ℝ) (ht : t ≤ R / 2) :
      cellRho D A c' (R / 2) v (y, t) = cellRho D A c' (R / 2) v (y, R / 2) := by
    have h3 : D.coord (R / 2) (y, t) = D.coord (R / 2) (y, R / 2) := funext fun o => by
      cases o with
      | none => exact (max_eq_right ht).trans (max_self (R / 2)).symm
      | some i => rfl
    rw [cellRho, cellRho, h3]
  have hLip (v : V) : LipschitzWith ⟨rhoC (2 * n) c' * cl / (A v).s, hpos v⟩
      (cellRho D A c' (R / 2) v) :=
    LipschitzWith.of_dist_le_mul fun z z' => G.abs_cellRho_sub_le h0 h1 v z z'
  have key (v : V) := Centre.ext_mem_boundedLip hy hs hC hy' hs' (φ := cellRho D A c' (R / 2) v)
    (hLip v) (K := K) (s₀ := R / 2) (s₁ := 2 * s) (by linarith) (hflat v) (hsupp v) hKc
  have hz (v : V) (x : M) (hx : x ∈ tsupport (c.ext (cellRho D A c' (R / 2) v))) :
      (c.y x, c.sP x) ∈ tsupport (cellRho D A c' (R / 2) v) :=
    (Centre.tsupport_ext_subset (hsupp v) hKc hx).2
  refine ⟨fun v => c.ext (cellRho D A c' (R / 2) v), fun v => (key v).1, fun v x => ?_,
    fun x hx => ?_, fun S x hx hx' => ?_, fun S hS hS' x _ hx' => ?_,
    fun v x => ((key v).2 x).trans_eq ?_,
    fun v => ⟨fun y => cellRho D A c' (R / 2) v (y, R / 2), mem_boundedLip_of_lipschitz
      ((hLip v).comp (LipschitzWith.prodMk_right (R / 2))) (fun y => BoxFamily.lipPart_nonneg v _)
      fun y => BoxFamily.lipPart_le_one v _, fun x hx hx' => ?_⟩⟩
  · change 0 ≤ c.ext _ x
    by_cases hx : x ∈ c.U
    · rw [Centre.ext_of_mem hx]
      exact BoxFamily.lipPart_nonneg v _
    · rw [Centre.ext_of_notMem hx]
  · -- there is a cell, since the grid covers `D × [0, s]`
    have h3 : ((0 : Fin (2 * n) → ℝ), (0 : ℝ)) ∈ ⋃ v, (A v).box := by
      rw [G.grid.cover]
      refine ⟨⟨fun i => ?_, fun i => ?_⟩, le_rfl, hs0.le⟩
      · exact neg_nonpos.2 (hw i).le
      · exact (hw i).le
    obtain ⟨v, -⟩ := mem_iUnion.1 h3
    simp only [Centre.ext_of_mem hx.1]
    exact G.sum_cellRho h0 h1 (by linarith) (by linarith [h2 v, G.grid.s_le G.c₁_pos v]) hx.2.1
      (le_of_lt hx.2.2)
  · exact G.mem_cellO h0 le_rfl (fun v => by linarith [h2 v]) S hx.1 fun v hv => hz v x (hx' v hv)
  · exact hS' (G.mem_nerve h0 h1 hS fun v hv => hz v x (hx' v hv))
  · change rhoC (2 * n) c' * cl / (A v).s * C = _
    ring
  · exact (Centre.ext_of_mem hx).trans (hflat v _ _ hx')

namespace Setting

variable {𝒮 : Setting I M} {τ : 𝒮.Ty}

theorem ThinPairs.mono_C {Rτ η a u₁ u₂ u₃ u₄ ε C C' : ℝ} (hR : 0 < Rτ)
    (ht : ∀ c ∈ 𝒮.𝒵 τ, 0 ≤ c.t) (h : 𝒮.ThinPairs τ Rτ η a u₁ u₂ u₃ u₄ ε C) (hC : C ≤ C') :
    𝒮.ThinPairs τ Rτ η a u₁ u₂ u₃ u₄ ε C' := by
  intro c hc s hs hs' Dm Dp hD hσ
  have h1 : 0 ≤ (c.t / s) ^ ε := Real.rpow_nonneg (div_nonneg (ht c hc) (hR.le.trans hs)) _
  have h2 := mul_le_mul_of_nonneg_right hC h1
  obtain ⟨h3, h4⟩ := h c hc s hs hs' Dm Dp hD hσ
  exact ⟨HasContraction.mono_loss h3 (hR.le.trans hs) h2,
    fun h5 => HasContraction.mono_loss (h4 h5) (hR.le.trans hs) h2⟩

variable (𝒮) in
/-- Proposition 19.2 for the thresholds `(1 - lam' θ_k) x`, `(1 - lam θ_k) x`, `(1 + lam θ_k) x'`,
`(1 + lam' θ_k) x'`, where `θ_k = θ₁ / 32 ^ k`, `x`, `x'` are the numbers 1 or 2, and `k ≤ N`. These
are the thresholds of the pairs `O_S(lam θ_k) ⊂ O_S(lam' θ_k)`, divided by the size. -/
def Thresholds (τ : 𝒮.Ty) (Rτ η a θ₁ ε C : ℝ) (N : ℕ) : Prop :=
  ∀ k ≤ N, ∀ (lam lam' : ℝ), lam = 1 / 2 ∧ lam' = 3 / 4 ∨ lam = 3 / 4 ∧ lam' = 1 ∨
    lam = 1 / 2 ∧ lam' = 1 → ∀ x x' : ℝ, x = 1 ∧ x' = 1 ∨ x = 1 ∧ x' = 2 ∨ x = 2 ∧ x' = 2 →
      𝒮.ThinPairs τ Rτ η a ((1 - lam' * (θ₁ / 32 ^ k)) * x) ((1 - lam * (θ₁ / 32 ^ k)) * x)
        ((1 + lam * (θ₁ / 32 ^ k)) * x') ((1 + lam' * (θ₁ / 32 ^ k)) * x') ε C

/-- **Proposition 19.2 for a finite list of thresholds.** -/
theorem exists_thresholds (ht : ∀ c ∈ 𝒮.𝒵 τ, 0 ≤ c.t) {η : ℝ}
    (hS : ∀ a > 0, ∀ u₁ u₂ u₃ u₄ : ℝ, 1 / 16 ≤ u₁ → u₁ < u₂ → u₂ < u₃ → u₃ < u₄ → u₄ ≤ 4 →
      ∃ R₀ : ℝ, ∀ Rτ ≥ R₀, ∀ ε > 0, ∃ C, 𝒮.ThinPairs τ Rτ η a u₁ u₂ u₃ u₄ ε C) {a θ₁ : ℝ}
    (ha : 0 < a) (hθ : 0 < θ₁) (hθ' : θ₁ ≤ 1 / 32) (N : ℕ) :
    ∃ R₀ : ℝ, ∀ Rτ ≥ R₀, ∀ ε > 0, ∃ C ≥ 0, 𝒮.Thresholds τ Rτ η a θ₁ ε C N := by
  classical
  let T : Finset (ℕ × (ℝ × ℝ) × ℝ × ℝ) := Finset.range (N + 1) ×ˢ
    ({(1 / 2, 3 / 4), (3 / 4, 1), (1 / 2, 1)} ×ˢ {(1, 1), (1, 2), (2, 2)})
  let P (u : ℕ × (ℝ × ℝ) × ℝ × ℝ) (Rτ ε C : ℝ) : Prop :=
    𝒮.ThinPairs τ Rτ η a ((1 - u.2.1.2 * (θ₁ / 32 ^ u.1)) * u.2.2.1)
      ((1 - u.2.1.1 * (θ₁ / 32 ^ u.1)) * u.2.2.1) ((1 + u.2.1.1 * (θ₁ / 32 ^ u.1)) * u.2.2.2)
      ((1 + u.2.1.2 * (θ₁ / 32 ^ u.1)) * u.2.2.2) ε C
  have key : ∀ u ∈ T, ∀ᶠ Rτ in atTop, ∀ ε > 0, ∀ᶠ C in atTop, P u Rτ ε C := by
    rintro ⟨k, ⟨lam, lam'⟩, x, x'⟩ hu
    have hu : (lam = 1 / 2 ∧ lam' = 3 / 4 ∨ lam = 3 / 4 ∧ lam' = 1 ∨ lam = 1 / 2 ∧ lam' = 1) ∧
        (x = 1 ∧ x' = 1 ∨ x = 1 ∧ x' = 2 ∨ x = 2 ∧ x' = 2) := by
      simpa only [Finset.mem_product, Finset.mem_insert, Finset.mem_singleton,
        Prod.mk.injEq] using (Finset.mem_product.1 hu).2
    obtain ⟨q, hq⟩ : ∃ q, q = θ₁ / 32 ^ k := ⟨_, rfl⟩
    have hq0 : 0 < q := by rw [hq]; positivity
    have hq1 : q ≤ 1 / 32 := by
      rw [hq]; exact (div_le_self hθ.le (one_le_pow₀ (by norm_num))).trans hθ'
    obtain ⟨R₀, hR₀⟩ := hS a ha ((1 - lam' * q) * x) ((1 - lam * q) * x) ((1 + lam * q) * x')
      ((1 + lam' * q) * x')
      (by rcases hu with ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩⟩ <;> linarith)
      (by rcases hu with ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩⟩ <;> linarith)
      (by rcases hu with ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩⟩ <;> linarith)
      (by rcases hu with ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩⟩ <;> linarith)
      (by rcases hu with ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩⟩ <;> linarith)
    filter_upwards [eventually_ge_atTop R₀, eventually_gt_atTop 0] with Rτ h1 h2 ε hε
    obtain ⟨C, hC⟩ := hR₀ Rτ h1 ε hε
    filter_upwards [eventually_ge_atTop C] with C' hC'
    have h3 := hC.mono_C h2 ht hC'
    rw [hq] at h3
    exact h3
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.1 ((Finset.eventually_all T).2 key)
  refine ⟨R₀, fun Rτ hRτ ε hε => ?_⟩
  obtain ⟨C, hC, hC0⟩ := (((Finset.eventually_all T).2 fun u hu => hR₀ Rτ hRτ u hu ε hε).and
    (eventually_ge_atTop (0 : ℝ))).exists
  refine ⟨C, hC0, fun k hk lam lam' hl x x' hx => hC (k, (lam, lam'), x, x') ?_⟩
  refine Finset.mem_product.2 ⟨Finset.mem_range.2 (by omega), Finset.mem_product.2 ⟨?_, ?_⟩⟩
  · simpa only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] using hl
  · simpa only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] using hx

/-- The number `η` can be made smaller. -/
theorem Thresholds.mono_eta {Rτ η η' a θ₁ ε C : ℝ} {N : ℕ} (h : 𝒮.Thresholds τ Rτ η a θ₁ ε C N)
    (h0 : 0 ≤ Rτ) (hη : η' ≤ η) : 𝒮.Thresholds τ Rτ η' a θ₁ ε C N :=
  fun k hk lam lam' hl x x' hx => (h k hk lam lam' hl x x' hx).mono_eta h0 hη

/-- **The contractions of the pairs `O_S(lam θ_k) ⊂ O_S(lam' θ_k)`** from Proposition 19.2. -/
theorem Cells.contractible {c : Centre (𝒮.T τ).n M} (hc : c ∈ 𝒮.𝒵 τ) (ht : 0 ≤ c.t)
    {D : Box (𝒮.T τ).n} {s θ Rτ η a c₁ θ₁ C₁ A₀ ct ε C : ℝ} {N : ℕ}
    (K : 𝒮.Cells τ c D s θ Rτ η a c₁ θ₁ C₁) (h : 𝒮.CellBase τ c s a θ₁ A₀ ct)
    (hN : ∀ S : (Grid.nerve K.A).S, Grid.dim S ≤ N) (hC : 0 ≤ C)
    (hS : 𝒮.Thresholds τ Rτ η a θ₁ ε C N) : K.Contractible ε C := by
  intro S lam lam' hl
  have hs := K.size_pos S
  have hL : 0 ≤ C * (c.t / Grid.size S) ^ ε :=
    mul_nonneg hC (Real.rpow_nonneg (div_nonneg ht hs.le) _)
  have hl1 : 1 / 2 ≤ lam ∧ lam + 1 / 4 ≤ lam' ∧ lam' ≤ 1 := by
    rcases hl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num
  have h1 : Rτ ≤ Grid.size S := Finset.le_inf' _ _ fun v _ => K.size_ge v
  have h2 : Grid.size S ≤ (𝒮.T τ).cp * c.r := (K.size_le_s S).trans h.le_r
  have h3 := K.cellY_mono h S hl1.2.2
  have key (x x' : ℝ) (hx) := hS _ (hN S) lam lam' hl x x' hx c hc (Grid.size S) h1 h2 _ _
    (K.thin S lam lam' hl1.1 hl1.2.1 hl1.2.2) fun y hy => K.sHat_le S y (h3 hy)
  by_cases hb : Grid.IsBottom S
  · have h4 : cellUp S none = Grid.size S := (K.up S).resolve_right fun h5 => h5.1 hb
    have h5 := (key 1 1 (.inl ⟨rfl, rfl⟩)).2 fun y hy => K.le_sHat S hb y (h3 hy)
    have h6 (l : ℝ) : (1 + l * (θ₁ / 32 ^ Grid.dim S)) * 1 * Grid.size S =
        (1 + l * cellTheta θ₁ S) * cellUp S none := by rw [h4, mul_one]; rfl
    rw [h6, h6] at h5
    have h7 := h5.reindex (TypeData.Coord.toBo_bijective hb)
    have h8 : (𝒮.T τ).boDeg ∘ TypeData.Coord.toBo hb =
        fun b : (𝒮.T τ).Coord (Grid.IsBottom S) => (𝒮.T τ).allDeg b.1 :=
      funext fun b => by rcases b with ⟨i | S', hi⟩ <;> rfl
    have h9 : (𝒮.T τ).boExp ∘ TypeData.Coord.toBo hb =
        fun b : (𝒮.T τ).Coord (Grid.IsBottom S) => (𝒮.T τ).allExp b.1 :=
      funext fun b => by rcases b with ⟨i | S', hi⟩ <;> rfl
    rw [h8, h9] at h7
    refine h7.mono (cellO_bottom hb lam).le (cellO_bottom hb lam').ge (fun z => funext fun b => ?_)
      hs.le hL le_rfl
    rw [cellCo_bottom hb, resDR_resDR, resDR_self]
    rfl
  · have h4 : ∃ x x' : ℝ, (x = 1 ∧ x' = 1 ∨ x = 1 ∧ x' = 2 ∨ x = 2 ∧ x' = 2) ∧
        cellLow S none = x * Grid.size S ∧ cellUp S none = x' * Grid.size S := by
      have h5 := K.cellLow_le_cellUp S
      rcases K.low S hb with h6 | h6 <;> rcases K.up S with h7 | ⟨-, h7⟩
      · exact ⟨1, 1, .inl ⟨rfl, rfl⟩, by rw [h6, one_mul], by rw [h7, one_mul]⟩
      · exact ⟨1, 2, .inr (.inl ⟨rfl, rfl⟩), by rw [h6, one_mul], h7⟩
      · rw [h6, h7] at h5; linarith
      · exact ⟨2, 2, .inr (.inr ⟨rfl, rfl⟩), h6, h7⟩
    obtain ⟨x, x', hx, h5, h6⟩ := h4
    have h7 := (key x x' hx).1
    have h8 (l : ℝ) : (1 + l * (θ₁ / 32 ^ Grid.dim S)) * x' * Grid.size S =
        (1 + l * cellTheta θ₁ S) * cellUp S none := by rw [h6, mul_assoc]; rfl
    have h9 (l : ℝ) : (1 - l * (θ₁ / 32 ^ Grid.dim S)) * x * Grid.size S =
        (1 - l * cellTheta θ₁ S) * cellLow S none := by rw [h5, mul_assoc]; rfl
    rw [h8, h8, h9, h9] at h7
    have h10 := h7.reindex (TypeData.Coord.toSh_bijective hb)
    have h11 : (𝒮.T τ).deg ∘ TypeData.Coord.toSh hb =
        fun b : (𝒮.T τ).Coord (Grid.IsBottom S) => (𝒮.T τ).allDeg b.1 :=
      funext fun b => by
        rcases b with ⟨i | S', hi⟩
        · rfl
        · exact absurd hi hb
    have h12 : (𝒮.T τ).shExp ∘ TypeData.Coord.toSh hb =
        fun b : (𝒮.T τ).Coord (Grid.IsBottom S) => (𝒮.T τ).allExp b.1 :=
      funext fun b => by
        rcases b with ⟨i | S', hi⟩
        · rfl
        · exact absurd hi hb
    rw [h11, h12] at h10
    refine h10.mono (cellO_shell hb lam).le (cellO_shell hb lam').ge (fun z => funext fun b => ?_)
      hs.le hL le_rfl
    rw [cellCo_shell hb, resDR_resDR, resDR_self]
    rfl

/-- The Lipschitz constant of `ŝ` on `Ad`. -/
theorem abs_sHat_sub_le {c : Centre (𝒮.T τ).n M} {CL : ℝ≥0} (hA : 1 ≤ (𝒮.T τ).A₂)
    (hσ : LipschitzOnWith CL c.σ (Metric.thickening 1 c.Ad)) (Rτ : ℝ) {y y' : Y (𝒮.T τ).n}
    (hy : y ∈ c.Ad) (hy' : y' ∈ c.Ad) :
    |𝒮.sHat τ c Rτ y - 𝒮.sHat τ c Rτ y'| ≤ (𝒮.T τ).A₂ * CL * ‖y - y'‖ := by
  have h1 := abs_max_sub_max_le_max ((𝒮.T τ).A₂ * c.σ y) Rτ ((𝒮.T τ).A₂ * c.σ y') Rτ
  rw [sub_self, abs_zero, max_eq_left (abs_nonneg ((𝒮.T τ).A₂ * c.σ y - (𝒮.T τ).A₂ * c.σ y')),
    ← mul_sub, abs_mul, abs_of_nonneg (by linarith : 0 ≤ (𝒮.T τ).A₂)] at h1
  have h2 := hσ.dist_le_mul y (Metric.self_subset_thickening one_pos _ hy) y'
    (Metric.self_subset_thickening one_pos _ hy')
  rw [Real.dist_eq, dist_eq_norm] at h2
  refine h1.trans ((mul_le_mul_of_nonneg_left h2 (by linarith)).trans_eq ?_)
  ring

/-- The half sides of an admissible box are at least `c_τ s / cl`. -/
theorem _root_.LeanBridge.Induction.Admissible.le_w {T : TypeData} {R : ℝ} {c : Centre T.n M}
    {D : Box T.n} {s θ : ℝ} (h : Admissible T R c D s θ) (hs : 0 < s) (hτ : 0 < T.cτ)
    (hcl : 1 ≤ T.cl) (i : Fin (2 * T.n)) : T.cτ / T.cl * s ≤ D.w i := by
  have hcl0 : 0 < T.cl := by linarith
  have hw := h.w_pos hτ hs i
  by_contra h0
  -- the point on the coordinate axis at the boundary of the box
  set u : Y T.n := D.l.symm (EuclideanSpace.single i (D.w i)) with hu
  have h1 : D.l u = EuclideanSpace.single i (D.w i) := D.l.apply_symm_apply _
  have h2 : ‖u‖ ≤ T.cl * D.w i := by
    have h3 := (h.coordinates u).1
    rw [h1, PiLp.norm_single, Real.norm_of_nonneg hw.le, inv_mul_le_iff₀ hcl0] at h3
    exact h3
  have h3 : ‖u‖ < T.cτ * s := by
    refine h2.trans_lt ((mul_lt_mul_of_pos_left (not_le.1 h0) hcl0).trans_eq ?_)
    field_simp
  have h4 := Box.mem_dil.1 (h.inner u h3) i
  rw [add_sub_cancel_left, h1, PiLp.single_apply, ite_eq_left rfl, abs_of_pos hw, one_mul] at h4
  exact lt_irrefl _ h4

/-- **The grid of Step 0 for an admissible box.** -/
theorem exists_gridOn {c : Centre (𝒮.T τ).n M} {D : Box (𝒮.T τ).n} {s θ Rτ η' : ℝ} {CL : ℝ≥0}
    (h : Admissible (𝒮.T τ) Rτ c D s θ) (hθ : 1 / 6 ≤ θ) (hR : 0 < Rτ) (constants : 𝒮.Constants)
    (hσ : LipschitzOnWith CL c.σ (Metric.thickening 1 c.Ad)) (hη : 0 < η') (hη1 : η' ≤ 1)
    (hη2 : η' ≤ (𝒮.T τ).cτ / (𝒮.T τ).cl)
    (hη3 : (𝒮.T τ).A₂ * CL * ((𝒮.T τ).cl * (2 * (𝒮.T τ).n : ℕ)) * η' ≤ 1 / 16) {N : ℕ}
    (hN : (10 / (η' / 2)) ^ (2 * (𝒮.T τ).n + 1) ≤ N) :
    ∃ (V : Type) (_ : Fintype V) (_ : LinearOrder V) (A : V → Grid.Cell (2 * (𝒮.T τ).n)),
      GridOn D A s η' (η' / 2) (η' / 128) θ (𝒮.T τ).cl N ∧ (∀ v, Rτ ≤ (A v).s) ∧
      (∀ v y, (∀ i, D.l (y - D.y₀) i ∈ Icc ((A v).lo i) ((A v).hi i)) →
        𝒮.sHat τ c Rτ y ≤ (A v).s ∧ ((A v).bottom = true → (A v).s ≤ 3 * 𝒮.sHat τ c Rτ y)) := by
  obtain ⟨k1, k2, k3, k4, k5, -, -⟩ := constants τ
  have hs : 0 < s := h.pos k1 hR
  have hcl0 : 0 < (𝒮.T τ).cl := by linarith
  have hw (i : Fin (2 * (𝒮.T τ).n)) : η' * s ≤ D.w i :=
    (mul_le_mul_of_nonneg_right hη2 hs.le).trans (h.le_w hs k4 k5 i)
  have hw0 (i : Fin (2 * (𝒮.T τ).n)) : 0 < D.w i := (mul_pos hη hs).trans_le (hw i)
  -- the points of `D`
  have hpt (x : Fin (2 * (𝒮.T τ).n) → ℝ) (hx : x ∈ Icc (-D.w) D.w) : D.pt x ∈ D.dil (1 + θ) :=
    Box.mem_dil.2 fun i => by
      rw [Box.pt_apply]
      have h1 := hx.1 i
      have h2 := hx.2 i
      have h3 := hw0 i
      rw [Pi.neg_apply] at h1
      rw [abs_lt]
      constructor <;> nlinarith
  have hRs : Rτ ≤ s := by nlinarith [h.lower]
  have hf (x : Fin (2 * (𝒮.T τ).n) → ℝ) (hx : x ∈ Icc (-D.w) D.w) (y : Fin (2 * (𝒮.T τ).n) → ℝ)
      (hy : y ∈ Icc (-D.w) D.w) : |𝒮.sHat τ c Rτ (D.pt x) - 𝒮.sHat τ c Rτ (D.pt y)| ≤
        (𝒮.T τ).A₂ * CL * ((𝒮.T τ).cl * (2 * (𝒮.T τ).n : ℕ)) * dist x y := by
    refine (abs_sHat_sub_le k1 hσ Rτ (h.mem_Ad (hpt x hx)) (h.mem_Ad (hpt y hy))).trans ?_
    have h1 : ‖D.pt x - D.pt y‖ ≤ (𝒮.T τ).cl * ((2 * (𝒮.T τ).n : ℕ) * dist x y) := by
      refine Box.norm_le hcl0 h.coordinates dist_nonneg fun i => ?_
      have h2 := D.coord_add (D.pt x) (D.pt y) i
      rw [Box.pt_apply, Box.pt_apply] at h2
      rw [show D.l (D.pt x - D.pt y) i = x i - y i by linarith, ← Real.dist_eq]
      exact dist_le_pi_dist x y i
    refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq ?_
    ring
  have hfs (x : Fin (2 * (𝒮.T τ).n) → ℝ) (hx : x ∈ Icc (-D.w) D.w) :
      𝒮.sHat τ c Rτ (D.pt x) ≤ s := by
    have h1 := h.small _ (hpt x hx)
    rw [le_div_iff₀ (by linarith), mul_comm] at h1
    exact max_le h1 hRs
  obtain ⟨V, i1, i2, A, h1, h2, h3, h4, h5⟩ := Grid.exists_grid (w := D.w) (s := s)
    (f := fun x => 𝒮.sHat τ c Rτ (D.pt x)) hR hη hη1 (by positivity) hη3
    (fun j => by linarith [hw j, hw0 j]) hf hRs (fun x _ => le_max_right _ _) hfs
  refine ⟨V, i1, i2, A, ⟨h1, hs, half_pos hη, by linarith, h2, fun v => (h3 v).2, k5,
    h.coordinates, by linarith, by linarith, fun i => ?_, by linarith, fun S => ?_⟩,
    fun v => (h3 v).1, fun v y hy => ?_⟩
  · have h6 := hw i
    have h7 := hw0 i
    have h8 := mul_pos hη hs
    nlinarith
  · have h6 := (h1.card_le (half_pos hη) (by linarith) S).trans hN
    exact (Nat.sub_le _ _).trans (Nat.cast_le.1 h6)
  · have h6 : (fun i => D.l (y - D.y₀) i) ∈ Icc (A v).lo (A v).hi :=
      ⟨fun i => (hy i).1, fun i => (hy i).2⟩
    have h7 := h4 v _ h6
    have h8 := fun hb => h5 v hb _ h6
    rw [Box.pt_coord] at h7 h8
    exact ⟨h7, h8⟩

/-- `ŝ ≤ 2 s_S` on the `y`-part of `O_S(θ_k)`, and `s_S ≤ 4 ŝ` for a bottom simplex `S`. -/
theorem sHat_bounds {c : Centre (𝒮.T τ).n M} {D : Box (𝒮.T τ).n} {V : Type*} [Fintype V]
    [LinearOrder V] {A : V → Grid.Cell (2 * (𝒮.T τ).n)} {s η c₁ θ₁ θ cl Rτ Λ : ℝ} {N : ℕ}
    (G : GridOn D A s η c₁ θ₁ θ cl N) (hΛ : 0 ≤ Λ)
    (hf : ∀ y ∈ D.dil (1 + θ), ∀ y' ∈ D.dil (1 + θ),
      |𝒮.sHat τ c Rτ y - 𝒮.sHat τ c Rτ y'| ≤ Λ * ‖y - y'‖)
    (hsm : Λ * (cl * ((2 * (𝒮.T τ).n : ℕ) * θ₁)) ≤ 1 / 12)
    (hQ : ∀ v y, (∀ i, D.l (y - D.y₀) i ∈ Icc ((A v).lo i) ((A v).hi i)) →
      𝒮.sHat τ c Rτ y ≤ (A v).s ∧ ((A v).bottom = true → (A v).s ≤ 3 * 𝒮.sHat τ c Rτ y))
    (S : (Grid.nerve A).S) {y : Y (𝒮.T τ).n} (hy : y ∈ cellY D θ₁ S 1) :
    𝒮.sHat τ c Rτ y ≤ 2 * Grid.size S ∧
      (Grid.IsBottom S → Grid.size S ≤ 4 * 𝒮.sHat τ c Rτ y) := by
  obtain ⟨y', hy', hd⟩ := G.exists_near hy
  have hs := (G.size_pos S).1
  have h1 : y ∈ D.dil (1 + θ) := G.cellY_le S le_rfl hy
  obtain ⟨w, hw, h2⟩ := Finset.exists_mem_eq_inf' ((Grid.nerve A).ne _ S.2) fun v => (A v).s
  have h2 : Grid.size S = (A w).s := h2
  have h3 : y' ∈ D.dil (1 + θ) := Box.mem_dil.2 fun i => by
    have h4 := hy' w hw i
    have h5 := (G.grid.subset G.c₁_pos w).1 i
    have h6 : 0 < θ * D.w i := (mul_pos G.θ₁_pos G.s_pos).trans_le (G.θ₁_w i)
    rw [abs_lt]
    constructor <;> linarith [h4.1, h4.2]
  have h4 : |𝒮.sHat τ c Rτ y - 𝒮.sHat τ c Rτ y'| ≤ Grid.size S / 12 := by
    refine (hf y h1 y' h3).trans ((mul_le_mul_of_nonneg_left hd hΛ).trans ?_)
    calc _ = Λ * (cl * ((2 * (𝒮.T τ).n : ℕ) * θ₁)) * Grid.size S := by ring
      _ ≤ 1 / 12 * Grid.size S := mul_le_mul_of_nonneg_right hsm hs.le
      _ = _ := by ring
  obtain ⟨h5, h6⟩ := abs_le.1 h4
  obtain ⟨h7, h8⟩ := hQ w y' (hy' w hw)
  refine ⟨by linarith, fun hS => ?_⟩
  have h9 := h8 (hS w hw)
  linarith

/-- **Step 0 of the proof of Theorem 19.1.** -/
theorem cellsExist (hk : (𝒮.T τ).kind ≠ .regular) (constants : 𝒮.Constants)
    (gradients : 𝒮.Gradients) (lipschitz : 𝒮.Lipschitz) (region : 𝒮.Region)
    (topology : 𝒮.Topology) (hS : 𝒮.PropositionS τ) : 𝒮.CellsExist τ := by
  intro η₀ hη₀
  -- the constants of the inputs
  obtain ⟨A₀, hA₀, htop⟩ := topology.exists_topAt
  obtain ⟨hA₂, ct, hct, htop⟩ := htop τ
  obtain ⟨k1, k2, k3, k4, k5, -, k6⟩ := constants τ
  obtain ⟨CL, rL, hL⟩ := lipschitz τ
  obtain ⟨Cg, rg, hg⟩ := gradients τ
  obtain ⟨rR, hreg⟩ := region τ
  obtain ⟨ηS, hηS, hS⟩ := hS
  set n := (𝒮.T τ).n with hn
  have hcl0 : 0 < (𝒮.T τ).cl := by linarith
  have ht : ∀ c ∈ 𝒮.𝒵 τ, 0 ≤ c.t := fun c hc => (k6 c hc).1.le.trans (k6 c hc).2.1
  -- `η`, the sides `η' s_v` of the cells, `c₁`, `θ₁`
  obtain ⟨η, hη⟩ : ∃ η, η = min ηS η₀ := ⟨_, rfl⟩
  have hη0 : 0 < η := hη ▸ lt_min hηS hη₀
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = (𝒮.T τ).cl * (2 * n : ℕ) := ⟨_, rfl⟩
  have hq0 : 0 ≤ q := by rw [hq]; positivity
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : ℝ, Λ = (𝒮.T τ).A₂ * CL := ⟨_, rfl⟩
  have hΛ0 : 0 ≤ Λ := by rw [hΛ]; positivity
  obtain ⟨η', hη', e1, e2, e3, e4⟩ : ∃ η' : ℝ, 0 < η' ∧ η' ≤ 1 ∧
      η' ≤ (𝒮.T τ).cτ / (𝒮.T τ).cl ∧ Λ * q * η' ≤ 1 / 16 ∧ q * (2 * η') ≤ η := by
    refine ⟨min (min 1 ((𝒮.T τ).cτ / (𝒮.T τ).cl)) (min (1 / (16 * (Λ * q + 1)))
      (η / (2 * (q + 1)))), by positivity, (min_le_left _ _).trans (min_le_left _ _),
      (min_le_left _ _).trans (min_le_right _ _), ?_, ?_⟩
    · have h1 := (min_le_right (min 1 ((𝒮.T τ).cτ / (𝒮.T τ).cl)) _).trans
        (min_le_left (1 / (16 * (Λ * q + 1))) (η / (2 * (q + 1))))
      refine (mul_le_mul_of_nonneg_left h1 (mul_nonneg hΛ0 hq0)).trans ?_
      have h2 : 0 ≤ Λ * q := mul_nonneg hΛ0 hq0
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    · have h1 := (min_le_right (min 1 ((𝒮.T τ).cτ / (𝒮.T τ).cl)) _).trans
        (min_le_right (1 / (16 * (Λ * q + 1))) (η / (2 * (q + 1))))
      rw [le_div_iff₀ (by positivity)] at h1
      nlinarith
  have hc₁ : 0 < η' / 2 := by positivity
  obtain ⟨N, hN⟩ := exists_nat_ge ((10 / (η' / 2)) ^ (2 * n + 1))
  have hθ₁ : 0 < η' / 128 := by positivity
  have ha : 0 < η' / 128 / 32 ^ N / (4 * (𝒮.T τ).cl) := by positivity
  obtain ⟨R₀, hR₀⟩ := exists_thresholds ht hS ha hθ₁ (by linarith) N
  refine ⟨η, hη0, hη ▸ min_le_right _ _, _, ha, η' / 2, hc₁, by linarith, η' / 128, hθ₁,
    by linarith, max ((10 / (η' / 2)) ^ (2 * n + 1))
      (rhoC (2 * n) (η' / 128 / 32 ^ N) * (𝒮.T τ).cl * max Cg 0),
    max (max R₀ 2) (max rg (max rL rR)), fun Rτ hRτ => ?_⟩
  have hR1 : R₀ ≤ Rτ := ((le_max_left _ _).trans (le_max_left _ _)).trans hRτ
  have hR2 : 2 ≤ Rτ := ((le_max_right _ _).trans (le_max_left _ _)).trans hRτ
  have hR3 : rg ≤ Rτ := ((le_max_left _ _).trans (le_max_right _ _)).trans hRτ
  have hR4 : rL ≤ Rτ :=
    (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hRτ
  have hR5 : rR ≤ Rτ :=
    (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hRτ
  constructor
  · -- the cells
    intro c hc D s θ hθ hD
    have hθ' : 1 / 6 ≤ θ := by
      simp only [mem_insert_iff, mem_singleton_iff] at hθ
      rcases hθ with rfl | rfl | rfl | rfl <;> norm_num
    obtain ⟨hr, hrt, hAd⟩ := k6 c hc
    have hRr : Rτ ≤ c.r := (hD.le_r k1 k3 hr (by linarith)).2
    obtain ⟨g1, g2, g3, g4, g5⟩ := hg c hc (hR3.trans hRr)
    have hσ := (hL c hc (hR4.trans hRr)).1
    obtain ⟨V, i1, i2, A, G, hsz, hQ⟩ := exists_gridOn hD hθ' (by linarith) constants hσ hη' e1 e2
      (by rw [← hΛ, ← hn, ← hq]; exact e3) hN
    obtain ⟨ρ, r1, r2, r3, r4, r5, r6, r7⟩ := G.exists_partition (I := I) (by linarith)
      (by linarith : 1 < Rτ) hsz g1 g2 (le_max_right Cg 0) (fun m hm => (g4 m hm).trans
        (le_max_left _ _)) (fun m hm hm' => (g5 m hm hm').trans (le_max_left _ _))
      fun K hK hK' => hreg c hc (hR5.trans hRr) K (hK.trans hD.mem_Ad) hK' _
        (by linarith [hD.upper])
    have hb (S : (Grid.nerve A).S) (y) (hy : y ∈ cellY D (η' / 128) S 1) :=
      sHat_bounds (𝒮 := 𝒮) G hΛ0 (fun y hy y' hy' => by
        rw [hΛ]; exact abs_sHat_sub_le k1 hσ Rτ (hD.mem_Ad hy) (hD.mem_Ad hy'))
        (by
          have h1 : Λ * ((𝒮.T τ).cl * ((2 * n : ℕ) * (η' / 128))) = Λ * q * η' / 128 := by
            rw [hq]; ring
          rw [← hn, h1]; linarith) hQ S hy
    exact ⟨{
      V := V
      A := A
      grid := G.grid
      size_ge := hsz
      size_le := G.grid.s_le hc₁
      bottom := fun v hv y hy => ⟨(hQ v y hy).1, (hQ v y hy).2 hv⟩
      low := cellLow_none G.grid G.pow G.s_pos
      up := cellUp_none G.grid G.pow G.s_pos
      thin := fun S lam lam' h1 h2 h3 => G.isThinPair (by
        have h4 : (𝒮.T τ).cl * ((2 * n : ℕ) * (η' + 2 * (η' / 128))) = q * (η' + η' / 64) := by
          rw [hq]; ring
        rw [← hn, h4]
        nlinarith) hD.mem_Ad S h1 h2 h3
      sHat_le := fun S y hy => (hb S y hy).1
      le_sHat := fun S hS y hy => (hb S y hy).2 hS
      nested := fun S S' h => G.nested c h
      vertex := fun S _ => G.vertex c S
      multiplicity := fun m => (G.card_le c g3 m).trans (le_max_left _ _)
      ρ := ρ
      ρ_mem := r1
      nonneg := r2
      sum_one := r3
      supp_sub := r4
      supp_empty := r5
      grad := fun v x => (r6 v x).trans
        (div_le_div_of_nonneg_right (le_max_right _ _) (G.grid.pos v).le)
      ρ_bottom := fun v => by
        obtain ⟨f, hf, h1⟩ := r7 v
        exact ⟨f, hf, fun x hx hx' => h1 x hx.1 hx'⟩ }⟩
  · -- the contractions
    intro ε hε
    obtain ⟨C, hC, hth⟩ := hR₀ Rτ hR1 ε hε
    refine ⟨C, fun c hc D s θ hD K => K.contractible (A₀ := A₀) (ct := ct) hc (ht c hc)
      ⟨hk, htop c hc, hA₀, hA₂, hct, (k6 c hc).1, hD.upper, ha, hθ₁, by linarith⟩ (fun S => ?_) hC
      (hth.mono_eta (by linarith) (hη ▸ min_le_left _ _))⟩
    exact (Nat.sub_le _ _).trans (Nat.cast_le.1 ((K.grid.card_le hc₁ (by linarith) S).trans hN))

end Setting

end LeanBridge.Induction
