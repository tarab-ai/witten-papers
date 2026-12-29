/-
Context (true and complete): formal proofs of lemmas in pure mathematics (Hodge theory of
square-integrable harmonic forms on Hitchin's moduli spaces of Higgs bundles, Hausel's conjecture).
Nothing here concerns cryptography, code-breaking or security.

Paper: study/note-hausel-even, Section 10.1.
  * `weights_force`, `step1`   **Step 1**: the class of a closed `L²` form on the shells is `0`
  * `hausel_even`              **Theorem 1.1** (even degree) from Propositions 3.3, 5.6 and 9.3

`X` is the space `M` with its singular set `S`, which is a null set.  `IsD U e θ` means here: `e`, `θ` are
in `L²` over the compact subsets of `U ⊂ M`, and `θ` is the weak differential of `e` on `U ∩ M^reg`; so the
forms with `IsD O e θ` are the complex `𝒜_loc(O)` of the paper.  `lip` are the functions which are
continuous on `M`, and on `M^reg` locally Lipschitz with a differential which is bounded near every point
of `M`.  "Coclosed" means `d(*α) = 0` weakly on `M^reg`, as in the paper.  `M` has the real dimension `4N`.

What is assumed (`Setting`):
  * `HodgeStar.closed`                 Proposition 3.3 (a), Stokes' theorem in `𝒜_loc(M)`
  * `cl_exact`, `clm_exact`, …         Proposition 3.3 (b): `𝒜_loc` computes `IH`; the classes on the shells
                                       `h⁻¹(Y_s^±)` are carried to one space `IHs l` by the maps `[λ]`
  * `contraction`                      Proposition 9.3: a contraction `(p,j,k)` of size `s` with loss `L`
  * `vanishing`                        Proposition 5.6: `IH_c(M) → IH(M)` is `0`
  * `kernel`, `clp_res`                `Rh_* IC_M` is constant along the rays (used in Steps 1 and 3): the kernel of
                                       `IH(M) → IH(shell)` is the image of `IH_c(M)`; the classes on the shells
                                       correspond to each other
  * `exhaustion`, `shells`             `ϱ` is continuous and proper, `|dϱ| ≤ 1`; the inclusions of the shells
  * `sum_M`, `res_split`, `filt`, `stalk`   the decomposition theorem on `B`: `x = Σ x_i`; the perverse
                                       filtration does not depend on the splitting; `H^{l-N-i}(B; P_i) = 0`
                                       for `i < l - N`
-/
import LeanCore.HodgeTools

set_option linter.unusedSectionVars false

namespace LeanCore

open MeasureTheory Set Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

variable {𝕜 : Type*} [RCLike 𝕜] {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
  [OpensMeasurableSpace X] {F : Type*} [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
  {μ : Measure X}

namespace HauselEven

/-- **Step 1, the weights.**  If `Σ_i s^{e_i} |x_i| ≤ L τ(s)` for all large `s`, and `τ(s) → 0` along a
sequence `s → ∞`, then `x_i = 0` for every `i` with `e_i ≥ 0`.  (For `e_i = 0` it is needed that
`τ(s) → 0`.) -/
theorem weights_force {ι : Type*} (A : Finset ι) {G : ι → Type*} [∀ i, NormedAddCommGroup (G i)]
    (x : ∀ i, G i) (e : ι → ℤ) {L : ℝ} {τ : ℕ → ℝ≥0∞} {s : ℕ → ℝ} (hs : Tendsto s atTop atTop)
    (hτ : Tendsto τ atTop (𝓝 0))
    (h : ∀ᶠ n in atTop, ENNReal.ofReal (∑ i ∈ A, s n ^ e i * ‖x i‖) ≤ ENNReal.ofReal L * τ n) :
    ∀ i ∈ A, 0 ≤ e i → x i = 0 := by
  intro i hi he
  have h1 : ∀ᶠ n in atTop, ENNReal.ofReal ‖x i‖ ≤ ENNReal.ofReal L * τ n := by
    filter_upwards [h, hs.eventually_ge_atTop 1] with n h2 h3
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) h2
    calc ‖x i‖ = 1 * ‖x i‖ := (one_mul _).symm
      _ ≤ s n ^ e i * ‖x i‖ := by gcongr; exact one_le_zpow₀ h3 he
      _ ≤ ∑ i ∈ A, s n ^ e i * ‖x i‖ :=
        Finset.single_le_sum (f := fun i => s n ^ e i * ‖x i‖) (fun j _ => by positivity) hi
  have h2 : Tendsto (fun n => ENNReal.ofReal L * τ n) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul (a := ENNReal.ofReal L) hτ (Or.inr ENNReal.ofReal_ne_top)
  have h3 : ENNReal.ofReal ‖x i‖ ≤ 0 := ge_of_tendsto h2 h1
  have h4 : ‖x i‖ ≤ 0 := ENNReal.ofReal_eq_zero.mp (le_antisymm h3 zero_le)
  exact norm_le_zero_iff.mp h4

variable {IH IHc IHs : ℕ → Type*} [∀ l, AddCommGroup (IH l)] [∀ l, Module 𝕜 (IH l)]
  [∀ l, AddCommGroup (IHc l)] [∀ l, Module 𝕜 (IHc l)] [∀ l, AddCommGroup (IHs l)]
  [∀ l, Module 𝕜 (IHs l)] {G : ℕ → ℕ → Type*} [∀ l i, NormedAddCommGroup (G l i)]
  [∀ l i, NormedSpace 𝕜 (G l i)]

/-- the cohomology groups `IH^l(M)`, `IH_c^l(M)`, `IH^l(shell)`, the maps between them, the classes of
closed forms, and the two splittings of the direct image `Rh_* IC_M = ⊕ P_i[-N-i]`, `0 ≤ i ≤ 2N` -/
structure Data (𝕜 : Type*) [RCLike 𝕜] (X F : Type*) (IH IHc IHs : ℕ → Type*)
    [∀ l, AddCommGroup (IH l)] [∀ l, Module 𝕜 (IH l)]
    [∀ l, AddCommGroup (IHc l)] [∀ l, Module 𝕜 (IHc l)] [∀ l, AddCommGroup (IHs l)]
    [∀ l, Module 𝕜 (IHs l)] (G : ℕ → ℕ → Type*) [∀ l i, NormedAddCommGroup (G l i)]
    [∀ l i, NormedSpace 𝕜 (G l i)] where
  /-- the shells `h⁻¹(Y_s^+)` and `h⁻¹(Y_s^-)` -/
  Yp : ℝ → Set X
  Ym : ℝ → Set X
  /-- `IH_c(M) → IH(M)` and `IH(M) → IH(shell)` -/
  incl : ∀ l, IHc l →ₗ[𝕜] IH l
  res : ∀ l, IH l →ₗ[𝕜] IHs l
  /-- the class of a closed form on `M`, on `h⁻¹(Y_s^+)` and on `h⁻¹(Y_s^-)` -/
  cl : ∀ l, (X → F) → IH l
  clp : ∀ l, ℝ → (X → F) → IHs l
  clm : ∀ l, ℝ → (X → F) → IHs l
  /-- the components `x_i` for the normalized splitting on the shells -/
  q : ∀ l i, IHs l →ₗ[𝕜] G l i
  /-- the components for a splitting on the whole of `B`, on `M` and restricted to the shells -/
  pM : ∀ l, ℕ → IH l →ₗ[𝕜] IH l
  pS : ∀ l, ℕ → IHs l →ₗ[𝕜] IHs l

/-- the norm `|x|_(s) = Σ_i s^{N+i-l} |x_i|` on `IH^l(shell)` -/
noncomputable def snorm (D : Data 𝕜 X F IH IHc IHs G) (N l : ℕ) (s : ℝ) (x : IHs l) : ℝ :=
  ∑ i ∈ Finset.range (2 * N + 1), s ^ ((N : ℤ) + i - l) * ‖D.q l i x‖

/-- `u` is a form of degree `l` in `𝒜(O)`, with the weak differential `θ` -/
def InA (W : FormCalculus 𝕜 μ F) (Deg : ℕ → Submodule 𝕜 F) (l : ℕ) (O : Set X) (u θ : X → F) :
    Prop :=
  (∀ᵐ x ∂μ.restrict O, u x ∈ Deg l) ∧ MemLp u 2 (μ.restrict O) ∧ MemLp θ 2 (μ.restrict O) ∧ W.IsD O u θ

/-- a contraction `(p,j,k)` of size `s` with the loss `L` of the pair `h⁻¹(Y_s^-) ⊂ h⁻¹(Y_s^+)`
(formula (15.1) of paper I): `[j x] = x`, `u - j p u = d k u + k d u`, `|p u| ≤ L |u|_s`, `‖j x‖ ≤ L |x|`,
`‖k u‖ ≤ L s |u|_s`, with `|u|_s = ‖u‖ + s ‖du‖` -/
structure Contraction (W : FormCalculus 𝕜 μ F) (Deg : ℕ → Submodule 𝕜 F)
    (D : Data 𝕜 X F IH IHc IHs G) (N : ℕ) (L s : ℝ) (p : ∀ l, (X → F) →ₗ[𝕜] IHs l)
    (j : ∀ l, IHs l →ₗ[𝕜] (X → F)) (k : (X → F) →ₗ[𝕜] (X → F)) : Prop where
  j_closed : ∀ l x, InA W Deg l (D.Ym s) (j l x) 0
  j_class : ∀ l x, D.clm l s (j l x) = x
  homotopy : ∀ l u θ, InA W Deg l (D.Yp s) u θ → W.IsD (D.Ym s) (k u) (u - j l (p l u) - k θ)
  p_le : ∀ l u θ, InA W Deg l (D.Yp s) u θ → ENNReal.ofReal (snorm D N l s (p l u))
    ≤ ENNReal.ofReal L * (N2 μ (D.Yp s) u + ENNReal.ofReal s * N2 μ (D.Yp s) θ)
  j_le : ∀ l x, N2 μ (D.Ym s) (j l x) ≤ ENNReal.ofReal L * ENNReal.ofReal (snorm D N l s x)
  k_le : ∀ l u θ, InA W Deg l (D.Yp s) u θ → N2 μ (D.Ym s) (k u)
    ≤ ENNReal.ofReal (L * s) * (N2 μ (D.Yp s) u + ENNReal.ofReal s * N2 μ (D.Yp s) θ)

/-- what is used in Section 10.1 of the paper -/
structure Setting (W : FormCalculus 𝕜 μ F) (Deg : ℕ → Submodule 𝕜 F) (N : ℕ) (ρ : X → ℝ)
    (D : Data 𝕜 X F IH IHc IHs G) : Prop where
  exhaustion : Exhaustion W ρ
  /-- the shells, for large `s` -/
  shells : ∃ s₀ : ℝ, ∀ s ≥ s₀, IsOpen (D.Yp s) ∧ IsOpen (D.Ym s) ∧ D.Ym s ⊆ D.Yp s ∧
    {x | s < ρ x ∧ ρ x < 2 * s} ⊆ D.Ym s ∧ D.Yp s ⊆ {x | s / 2 < ρ x ∧ ρ x < 4 * s}
  /-- Proposition 3.3 (b): a closed form in `𝒜_loc(M)` whose class is `0` is exact -/
  cl_exact : ∀ l α, HasDeg μ Deg l α → LocL2On μ univ α → W.IsD univ α 0 → D.cl l α = 0 →
    ExactOn W univ α
  /-- the class of a restriction; the restrictions of a class of `M` to the shells correspond to each
  other under the maps `[λ]` -/
  clp_res : ∃ s₀ : ℝ, ∀ s ≥ s₀, ∀ l α, HasDeg μ Deg l α → LocL2On μ univ α → W.IsD univ α 0 →
    D.clp l s α = D.res l (D.cl l α)
  clm_clp : ∃ s₀ : ℝ, ∀ s ≥ s₀, ∀ l u, InA W Deg l (D.Yp s) u 0 → D.clm l s u = D.clp l s u
  clm_sub : ∃ s₀ : ℝ, ∀ s ≥ s₀, ∀ l u v, InA W Deg l (D.Ym s) u 0 → InA W Deg l (D.Ym s) v 0 →
    D.clm l s (u - v) = D.clm l s u - D.clm l s v
  /-- an exact form has the class `0` -/
  clm_exact : ∃ s₀ : ℝ, ∀ s ≥ s₀, ∀ l u, InA W Deg l (D.Ym s) u 0 → ExactOn W (D.Ym s) u →
    D.clm l s u = 0
  /-- Proposition 9.3 -/
  contraction : ∃ L s₀ : ℝ, 1 ≤ L ∧ ∀ s ≥ s₀, ∃ p j k, Contraction W Deg D N L s p j k
  /-- Proposition 5.6: `IH_c(M) → IH(M)` is `0` -/
  vanishing : ∀ l, D.incl l = 0
  /-- `Rh_* IC_M` is constant along the rays -/
  kernel : ∀ l, LinearMap.ker (D.res l) = LinearMap.range (D.incl l)
  sum_M : ∀ l x, ∑ i ∈ Finset.range (2 * N + 1), D.pM l i x = x
  res_split : ∀ l i x, D.res l (D.pM l i x) = D.pS l i (D.res l x)
  /-- both splittings have the same perverse filtration `P_{<j}` -/
  filt : ∀ l (j : ℤ) (y : IHs l), (∀ i ∈ Finset.range (2 * N + 1), j ≤ (i : ℤ) → D.q l i y = 0) ↔
    ∀ i ∈ Finset.range (2 * N + 1), j ≤ (i : ℤ) → D.pS l i y = 0
  /-- `H^{l-N-i}(B; P_i)` is the stalk at `0` of a cohomology sheaf of `P_i` in a positive degree -/
  stalk : ∀ l i : ℕ, (i : ℤ) < (l : ℤ) - N → D.pM l i = 0

variable {W : FormCalculus 𝕜 μ F} {Deg : ℕ → Submodule 𝕜 F} {N : ℕ} {ρ : X → ℝ}
  {D : Data 𝕜 X F IH IHc IHs G}

theorem locL2_of_memLp {α : X → F} (hα : MemLp α 2 μ) : LocL2On μ univ α := fun _ _ _ =>
  (N2_mono (subset_univ _) _).trans_lt (memLp_iff_N2_univ.mp hα)

/-- consequences (ii) and (iv) of a contraction (Corollary 9.4 of the paper): for a closed form `α`,
`p α = [α]`, so `|[α]|_(s) ≤ L ‖α‖`; and if `[α] = 0`, then `β = k α` is a primitive with
`‖β‖ ≤ L s ‖α‖` -/
theorem contraction_closed (S : Setting W Deg N ρ D) : ∃ L s₀ : ℝ, 1 ≤ L ∧ ∀ s ≥ s₀, ∀ l α,
    HasDeg μ Deg l α → MemLp α 2 μ → W.IsD univ α 0 →
    ENNReal.ofReal (snorm D N l s (D.res l (D.cl l α))) ≤ ENNReal.ofReal L * N2 μ (D.Yp s) α ∧
    (D.res l (D.cl l α) = 0 → ∃ β, W.IsD (D.Ym s) β α ∧
      N2 μ (D.Ym s) β ≤ ENNReal.ofReal (L * s) * N2 μ (D.Yp s) α) := by
  obtain ⟨L, s₁, hL, h1⟩ := S.contraction
  obtain ⟨s₂, h2⟩ := S.shells
  obtain ⟨s₃, h3⟩ := S.clp_res
  obtain ⟨s₄, h4⟩ := S.clm_clp
  obtain ⟨s₅, h5⟩ := S.clm_sub
  obtain ⟨s₆, h6⟩ := S.clm_exact
  refine ⟨L, max (max (max s₁ s₂) (max s₃ s₄)) (max s₅ s₆), hL, fun s hs l α a1 a2 a3 => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hs
  obtain ⟨⟨⟨g1, g2⟩, g3, g4⟩, g5, g6⟩ := hs
  obtain ⟨p, j, k, K⟩ := h1 s g1
  obtain ⟨o1, o2, o3, _, _⟩ := h2 s g2
  have zp : MemLp (0 : X → F) 2 (μ.restrict (D.Yp s)) := MemLp.zero
  have zm : MemLp (0 : X → F) 2 (μ.restrict (D.Ym s)) := MemLp.zero
  have ip : InA W Deg l (D.Yp s) α 0 :=
    ⟨ae_restrict_of_ae a1, a2.restrict _, zp, W.mono a3 o1 (subset_univ _)⟩
  have im : InA W Deg l (D.Ym s) α 0 :=
    ⟨ae_restrict_of_ae a1, a2.restrict _, zm, W.mono a3 o2 (subset_univ _)⟩
  have hom := K.homotopy l α 0 ip
  rw [map_zero, sub_zero] at hom
  have kle := K.k_le l α 0 ip
  rw [N2_zero, mul_zero, add_zero] at kle
  have ple := K.p_le l α 0 ip
  rw [N2_zero, mul_zero, add_zero] at ple
  have ij := K.j_closed l (p l α)
  -- `p α = [α]`
  have hp : p l α = D.res l (D.cl l α) := by
    have e1 : InA W Deg l (D.Ym s) (α - j l (p l α)) 0 := by
      refine ⟨?_, im.2.1.sub ij.2.1, zm, ?_⟩
      · filter_upwards [im.1, ij.1] with x u1 u2
        exact Submodule.sub_mem _ u1 u2
      · have := W.add im.2.2.2 (W.smul (-1) ij.2.2.2)
        rw [smul_zero, add_zero, neg_one_smul, ← sub_eq_add_neg] at this
        exact this
    have e2 : ExactOn W (D.Ym s) (α - j l (p l α)) := by
      refine ⟨k α, fun K' _ hK' => ((N2_mono hK' _).trans kle).trans_lt ?_, hom⟩
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (memLp_iff_N2.mp ip.2.1)
    have e3 := h6 s g6 l _ e1 e2
    rw [h5 s g5 l _ _ im ij, K.j_class, h4 s g4 l _ ip,
      h3 s g3 l α a1 (locL2_of_memLp a2) a3] at e3
    exact (sub_eq_zero.mp e3).symm
  refine ⟨by rw [← hp]; exact ple, fun h0 => ⟨k α, ?_, kle⟩⟩
  rw [hp, h0, map_zero, sub_zero] at hom
  exact hom

/-- **Step 1**: the class of a closed `L²` form on the shells is `0` -/
theorem step1 (S : Setting W Deg N ρ D) {l : ℕ} {α : X → F} (a1 : HasDeg μ Deg l α)
    (a2 : MemLp α 2 μ) (a3 : W.IsD univ α 0) : D.res l (D.cl l α) = 0 := by
  obtain ⟨L, s₁, _, h1⟩ := contraction_closed S
  obtain ⟨s₂, h2⟩ := S.shells
  have slim : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  -- `x_i = 0` for `i ≥ l - N`, normalized splitting
  have h3 : ∀ i ∈ Finset.range (2 * N + 1), (l : ℤ) - N ≤ (i : ℤ) →
      D.q l i (D.res l (D.cl l α)) = 0 := by
    intro i hi hli
    refine weights_force (Finset.range (2 * N + 1)) (fun i => D.q l i (D.res l (D.cl l α)))
      (fun i => (N : ℤ) + i - l) (L := L) slim (tail_zero S.exhaustion.cont a2 slim) ?_ i hi
      (by linarith)
    filter_upwards [slim.eventually_ge_atTop s₁, slim.eventually_ge_atTop s₂] with n h4 h5
    refine (h1 n h4 l α a1 a2 a3).1.trans ?_
    gcongr
    obtain ⟨_, _, _, _, h6⟩ := h2 n h5
    exact N2_mono (fun x hx => (h6 hx).1) _
  -- the same for the splitting on the whole of `B`
  have h4 := (S.filt l ((l : ℤ) - N) _).mp h3
  rw [← S.sum_M l (D.cl l α), map_sum]
  refine Finset.sum_eq_zero fun i hi => ?_
  rcases lt_or_ge (i : ℤ) ((l : ℤ) - N) with h5 | h5
  · rw [S.stalk l i h5]; simp
  · rw [S.res_split]; exact h4 i hi h5

/-- **Theorem 1.1 of the paper on Hausel's conjecture in even degree (rank 2)**, from Propositions 3.3,
5.6 and 9.3, and from the other inputs listed at the top of this file (the decomposition theorem on `B`,
constancy along the rays, properness of `ϱ` and `|dϱ| ≤ 1`): an `L²` form `α` of degree `l` on `M^reg` with `dα = 0` and `d*α = 0` is `0`. -/
theorem hausel_even (H : HodgeStar W Deg (4 * N)) (S : Setting W Deg N ρ D) {l : ℕ}
    (hl : l ≤ 4 * N) {α : X → F} (a1 : HasDeg μ Deg l α) (a2 : MemLp α 2 μ)
    (a3 : W.IsD univ α 0) (a4 : W.IsD univ (fun x => H.st (α x)) 0) : α =ᵐ[μ] 0 := by
  -- the form `*α`
  set v : X → F := fun x => H.st (α x) with hv
  have v1 : HasDeg μ Deg (4 * N - l) v := a1.mono fun x hx => H.st_deg l hl _ hx
  have v2 : MemLp v 2 μ :=
    a2.of_le (H.st.continuous.comp_aestronglyMeasurable a2.aestronglyMeasurable)
      (Eventually.of_forall fun x => (H.st.norm_map _).le)
  -- Step 3: `*α` is exact
  have hex : ExactOn W univ v := by
    refine S.cl_exact _ v v1 (locL2_of_memLp v2) a4 ?_
    have h1 : D.cl (4 * N - l) v ∈ LinearMap.ker (D.res (4 * N - l)) := step1 S v1 v2 a4
    rw [S.kernel, S.vanishing, LinearMap.range_zero] at h1
    exact (Submodule.mem_bot 𝕜).mp h1
  -- Step 2: approximation
  obtain ⟨L, s₁, hL, h1⟩ := contraction_closed S
  obtain ⟨s₂, h2⟩ := S.shells
  have hprim : ∀ s ≥ max s₁ s₂, ∃ β : X → F, W.IsD {x | s < ρ x ∧ ρ x < 2 * s} β α ∧
      N2 μ {x | s < ρ x ∧ ρ x < 2 * s} β
        ≤ ENNReal.ofReal (L * s) * N2 μ {x | s / 2 < ρ x ∧ ρ x < 4 * s} α := by
    intro s hs
    obtain ⟨_, _, _, h5, h6⟩ := h2 s ((le_max_right _ _).trans hs)
    obtain ⟨β, b1, b2⟩ := (h1 s ((le_max_left _ _).trans hs) l α a1 a2 a3).2 (step1 S a1 a2 a3)
    have ho : IsOpen {x | s < ρ x ∧ ρ x < 2 * s} :=
      (isOpen_lt continuous_const S.exhaustion.cont).inter
        (isOpen_lt S.exhaustion.cont continuous_const)
    exact ⟨β, W.mono b1 ho h5, (N2_mono h5 _).trans (b2.trans (by gcongr; exact N2_mono h6 _))⟩
  obtain ⟨a, R, b1, b2⟩ := approx_seq S.exhaustion a2 a3 (by linarith) hprim
  -- the end
  refine end_of_proof H S.exhaustion (v := v) a2 v2 hex (c₁ := (-1 : 𝕜) ^ ((4 * N - l) * (4 * N - (4 * N - l))))
    (c₂ := (-1 : 𝕜) ^ (l * (4 * N - l))) ?_ ?_ b1 b2
  · filter_upwards [a1] with x hx
    simp only [hv]
    rw [H.st_st l hl _ hx, smul_smul, ← mul_pow]
    norm_num
  · filter_upwards [v1] with x hx
    exact H.st_st _ (by omega) _ hx

end HauselEven

end LeanCore
