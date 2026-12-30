/-
Context (true and complete): pure mathematics (L² forms on Riemannian manifolds, Hodge theory, in
Lean 4). Nothing here concerns cryptography or security.

Claim 4.13, Theorem 19.1 (`t:ind`) of the paper on Hausel's conjecture in odd degree
(`note-hausel-all`): the parts of the proof which the cases of Steps 1 to 3 share.

* `zNorm_mono`, `zNorm_neg_le`: the norms (e:znorm) for different weights, (e:nolog).
* `Admissible.exists_radii`, `exists_log_pow_le`, `exists_loss_le`: (e:diamD) and the losses.
* `Setting.Start`, `Setting.exists_start`: **the common beginning**: cells for `θ / 2`, their
  contractions, the radii, closed forms for the classes.
* `Cells.isConst_PP_RY`: the classes of closed forms as cochains on the vertices.
* `Cells.pairAt`: **the composition** (e:compos) with bounds, degrees and classes.
-/
import LeanBridge.Induction.Interfaces

open Set Filter MeasureTheory Module Bundle TopologicalSpace
open scoped Manifold Topology ENNReal

local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace LeanBridge.Induction

open Collation LeanCore

/-! ### Inequalities for the norms of cochains and the losses -/

section Norms

variable {T : TypeData} {V : Type*} [Fintype V] [LinearOrder V] {A : V → Grid.Cell (2 * T.n)}
  {hA : ∀ v, 0 < (A v).s} {s : ℝ}

theorem zNorm_nonneg (t : ℤ) (β : ℝ) (z : ∀ S, CellH T A hA S) : 0 ≤ zNorm T A hA s t β z :=
  nb_nonneg _ _ _

theorem zNorm_mono (hs : 0 < s) (hle : ∀ v, (A v).s ≤ s) (t : ℤ) {β β' : ℝ} (h : β ≤ β')
    (z : ∀ S, CellH T A hA S) : zNorm T A hA s t β' z ≤ zNorm T A hA s t β z :=
  nb_mono (fun S => (zpow_pos (Grid.size_pos hA S) _).le) (fun S => Grid.size_pos hA S) hs
    (fun S => by
      obtain ⟨v, hv⟩ := (Grid.nerve A).ne _ S.2
      exact (Finset.inf'_le _ hv).trans (hle v)) t h z

/-- (e:nolog): the weight `s_S ^ (-1)` makes up for a change of `β`; no logarithm is left. -/
theorem zNorm_neg_le (hs : 0 < s) (hle : ∀ v, (A v).s ≤ s) {β β' : ℝ} (h : β' ≤ 1 + β)
    (z : ∀ S, CellH T A hA S) : zNorm T A hA s 0 β z ≤ s * zNorm T A hA s (-1) β' z := by
  have h1 : zNorm T A hA s (-1) β' z = s ^ (-1 : ℤ) * zNorm T A hA s 0 (β' + (-1 : ℤ)) z :=
    nb_shift (fun S => Grid.size_pos hA S) hs (-1) β' z
  rw [h1, zpow_neg_one, mul_inv_cancel_left₀ hs.ne']
  exact zNorm_mono hs hle 0 (by push_cast; linarith) z

end Norms

section Boxes

variable {M : Type*} [TopologicalSpace M] {T : TypeData} {R : ℝ} {c : Centre T.n M} {D : Box T.n}
  {s θ : ℝ}

/-- **(e:diamD)**: the half sides of an admissible box lie between `r₁` and `r₂`, and `r₂ / r₁` is
bounded by a power of the logarithm. -/
theorem Admissible.exists_radii (h : Admissible T R c D s θ) (hs : 0 < s) (hτ : 0 < T.cτ)
    (hcl : 1 ≤ T.cl) (hcp : T.cp ≤ 1) (hr : 0 < c.r) (hrt : c.r ≤ c.t) {C : ℝ} (hC : 0 ≤ C)
    (hpt : ∀ u, ‖u‖ ≤ C * (1 + Real.log (c.t / c.r)) ^ (1 / 2 : ℝ) * c.pt u) :
    ∃ r₁ r₂ : ℝ, 0 < r₁ ∧ r₁ ≤ s ∧ s ≤ r₂ ∧ (∀ i, r₁ ≤ D.w i ∧ D.w i ≤ r₂) ∧
      r₂ / r₁ ≤ (1 + T.cl * C) * (1 + T.cl / T.cτ) * (1 + Real.log (c.t / s)) := by
  have hcl0 : 0 < T.cl := by linarith
  have hsr : s ≤ c.r := h.upper.trans (by nlinarith)
  have hlog : 0 ≤ Real.log (c.t / c.r) := Real.log_nonneg ((_root_.one_le_div hr).2 hrt)
  have hlog' : Real.log (c.t / c.r) ≤ Real.log (c.t / s) :=
    Real.log_le_log (div_pos (hr.trans_le hrt) hr)
      (div_le_div_of_nonneg_left (hr.trans_le hrt).le hs hsr)
  set X := 1 + Real.log (c.t / s) with hX
  have hX1 : 1 ≤ X := by linarith
  have hrpow : (1 + Real.log (c.t / c.r)) ^ (1 / 2 : ℝ) ≤ X :=
    (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)).trans
      ((Real.rpow_one _).trans_le (by linarith))
  -- the points on the coordinate axes
  let u : Fin (2 * T.n) → ℝ → Y T.n := fun i x => D.l.symm (EuclideanSpace.single i x)
  have hu (i x) : D.l (u i x) = EuclideanSpace.single i x := D.l.apply_symm_apply _
  have hu1 (i x) : ‖u i x‖ ≤ T.cl * |x| := by
    have h1 := (h.coordinates (u i x)).1
    rw [hu, PiLp.norm_single, Real.norm_eq_abs, inv_mul_le_iff₀ hcl0] at h1
    exact h1
  have hu2 (i x) : |x| ≤ T.cl * ‖u i x‖ := by
    have h1 := (h.coordinates (u i x)).2
    rwa [hu, PiLp.norm_single, Real.norm_eq_abs] at h1
  have hw := h.w_pos hτ hs
  have hdil (i x) : D.y₀ + u i x ∈ D.dil 1 ↔ |x| < D.w i := by
    rw [Box.mem_dil, add_sub_cancel_left, hu]
    constructor
    · intro h1
      have h2 := h1 i
      rwa [PiLp.single_apply, ite_eq_left rfl, one_mul] at h2
    · intro h1 j
      rw [PiLp.single_apply, one_mul]
      split_ifs with h2
      · exact h2 ▸ h1
      · rw [abs_zero]; exact hw j
  have hT : 0 < 1 + T.cl / T.cτ := by positivity
  refine ⟨s / (1 + T.cl / T.cτ), (1 + T.cl * C) * X * s, by positivity,
    div_le_self hs.le (by linarith [div_pos hcl0 hτ]), ?_, fun i => ⟨?_, ?_⟩, ?_⟩
  · have h1 : 1 ≤ (1 + T.cl * C) * X := by nlinarith [mul_nonneg hcl0.le hC]
    nlinarith
  · by_contra h1
    have h1 := not_le.1 h1
    refine absurd ((hdil i (D.w i)).1 (h.inner _ ((hu1 i _).trans_lt ?_)))
      (by rw [abs_of_pos (hw i)]; exact lt_irrefl _)
    rw [abs_of_pos (hw i)]
    have h2 : T.cl * (s / (1 + T.cl / T.cτ)) ≤ T.cτ * s := by
      rw [mul_div_assoc', div_le_iff₀ hT]
      have h3 : T.cτ * s * (1 + T.cl / T.cτ) = T.cτ * s + T.cl * s := by field_simp
      rw [h3]; nlinarith
    exact (mul_lt_mul_of_pos_left h1 hcl0).trans_le h2
  · refine le_of_forall_lt_imp_le_of_dense fun x hx => ?_
    rcases lt_or_ge x 0 with h1 | h1
    · exact h1.le.trans (by positivity)
    have h2 := h.outer _ ((hdil i x).2 (by rwa [abs_of_nonneg h1]))
    have h3 := hu2 i x
    rw [abs_of_nonneg h1] at h3
    have h4 : ‖u i x‖ ≤ C * X * s := by
      refine (hpt _).trans ?_
      have h5 : 0 ≤ C * (1 + Real.log (c.t / c.r)) ^ (1 / 2 : ℝ) := by positivity
      exact (mul_le_mul_of_nonneg_left h2.le h5).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrpow hC) hs.le)
    have h6 : 0 ≤ X * s := by positivity
    nlinarith
  · refine le_of_eq ?_
    field_simp

/-- A power of `1 + log x` is smaller than every power of `x`. -/
theorem exists_log_pow_le (q δ : ℝ) (hq : 0 ≤ q) (hδ : 0 < δ) : ∃ C : ℝ, 0 < C ∧ ∀ x ≥ (1 : ℝ),
    (1 + Real.log x) ^ q ≤ C * x ^ δ := by
  rcases hq.eq_or_lt with rfl | hq
  · exact ⟨1, one_pos, fun x hx => by
      rw [Real.rpow_zero, one_mul]; exact Real.one_le_rpow hx hδ.le⟩
  refine ⟨(1 + q / δ) ^ q, by positivity, fun x hx => ?_⟩
  have hx0 : 0 < x := by linarith
  have h1 := Real.log_le_rpow_div hx0.le (div_pos hδ hq)
  have h2 : 1 ≤ x ^ (δ / q) := Real.one_le_rpow hx (by positivity)
  have h3 : 1 + Real.log x ≤ (1 + q / δ) * x ^ (δ / q) := by
    have h4 : x ^ (δ / q) / (δ / q) = q / δ * x ^ (δ / q) := by field_simp
    rw [h4] at h1
    linarith
  refine (Real.rpow_le_rpow (by linarith [Real.log_nonneg hx]) h3 hq.le).trans (le_of_eq ?_)
  rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hx0.le,
    div_mul_cancel₀ _ hq.ne']

end Boxes

/-- The product of the losses at the end of Steps 1 and 3: `Λ = (C (t/s)^ε₁) ^ Cf` from (e:four),
`F = Cq (r₂/r₁)^Cq Λ^Kq` from the contraction of the cochains. -/
theorem exists_loss_le {Cf Kq Cq B C ε₁ ε : ℝ} (hCf : 1 ≤ Cf) (hKq : 1 ≤ Kq) (hCq : 0 ≤ Cq)
    (hB : 0 ≤ B) (hC : 1 ≤ C) (hε : 0 < ε) (hε₁ : 0 < ε₁) (h1 : ε₁ * (Cf * (2 + Kq)) ≤ ε / 2) :
    ∃ C' : ℝ, ∀ X ≥ (1 : ℝ), ∀ ρ, 0 ≤ ρ → ρ ≤ B * (1 + Real.log X) →
      3 * ((C * X ^ ε₁) ^ Cf) ^ 2 * (1 + Cq * ρ ^ Cq * ((C * X ^ ε₁) ^ Cf) ^ Kq) ≤ C' * X ^ ε := by
  obtain ⟨C₂, hC₂, hlog⟩ := exists_log_pow_le Cq (ε / 2) hCq (by positivity)
  refine ⟨3 * C ^ (Cf * (2 + Kq)) * (1 + Cq * B ^ Cq * C₂), fun X hX ρ hρ hρ' => ?_⟩
  have hX0 : 0 < X := by linarith
  have hlogX := Real.log_nonneg hX
  set Λ := (C * X ^ ε₁) ^ Cf with hΛ
  have h2 : 1 ≤ C * X ^ ε₁ := by nlinarith [Real.one_le_rpow hX hε₁.le]
  have hΛ1 : 1 ≤ Λ := Real.one_le_rpow h2 (by linarith)
  have hΛ0 : 0 < Λ := by linarith
  have h3 : ρ ^ Cq ≤ B ^ Cq * (C₂ * X ^ (ε / 2)) := by
    refine (Real.rpow_le_rpow hρ hρ' hCq).trans ?_
    rw [Real.mul_rpow hB (by linarith)]
    exact mul_le_mul_of_nonneg_left (hlog X hX) (by positivity)
  have h4 : 1 ≤ X ^ (ε / 2) := Real.one_le_rpow hX (by positivity)
  have h5 : 1 ≤ Λ ^ Kq := Real.one_le_rpow hΛ1 (by linarith)
  have h6 : 1 + Cq * ρ ^ Cq * Λ ^ Kq ≤ (1 + Cq * B ^ Cq * C₂) * (X ^ (ε / 2) * Λ ^ Kq) := by
    have h7 : Cq * ρ ^ Cq * Λ ^ Kq ≤ Cq * (B ^ Cq * (C₂ * X ^ (ε / 2))) * Λ ^ Kq := by gcongr
    have h8 : 1 ≤ X ^ (ε / 2) * Λ ^ Kq := by nlinarith
    nlinarith
  have h9 : Λ ^ 2 * Λ ^ Kq = (C * X ^ ε₁) ^ (Cf * (2 + Kq)) := by
    rw [← Real.rpow_natCast Λ 2, ← Real.rpow_add hΛ0, hΛ, ← Real.rpow_mul (by linarith)]
    norm_num
  have h10 : (C * X ^ ε₁) ^ (Cf * (2 + Kq)) ≤ C ^ (Cf * (2 + Kq)) * X ^ (ε / 2) := by
    rw [Real.mul_rpow (by linarith) (by positivity), ← Real.rpow_mul hX0.le]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hX h1) (by positivity)
  have h11 : X ^ (ε / 2) * X ^ (ε / 2) = X ^ ε := by
    rw [← Real.rpow_add hX0, add_halves]
  have h12 : 0 ≤ 1 + Cq * B ^ Cq * C₂ := by positivity
  calc _ ≤ 3 * Λ ^ 2 * ((1 + Cq * B ^ Cq * C₂) * (X ^ (ε / 2) * Λ ^ Kq)) := by gcongr
    _ = 3 * (1 + Cq * B ^ Cq * C₂) * X ^ (ε / 2) * (Λ ^ 2 * Λ ^ Kq) := by ring
    _ ≤ 3 * (1 + Cq * B ^ Cq * C₂) * X ^ (ε / 2) * (C ^ (Cf * (2 + Kq)) * X ^ (ε / 2)) := by
        rw [h9]; gcongr
    _ = _ := by rw [← h11]; ring

section Vertices

variable {X : Type*} [TopologicalSpace X] {V 𝕜 : Type*} [NormedField 𝕜] [Fintype V] [LinearOrder V]
  {𝒩 : Nerve V} {A : Opens X → Type*} [∀ U, SeminormedAddCommGroup (A U)]
  [∀ U, NormedSpace 𝕜 (A U)] {F : FormSheaf 𝕜 X A} {H : 𝒩.S → Type*}
  [∀ I, NormedAddCommGroup (H I)] [∀ I, NormedSpace 𝕜 (H I)] {C : CollData F 𝒩 H}

/-- On the vertices `𝖯 = p_𝒦 (1 + δ k_𝒦)⁻¹` is `p_𝒦`. So `(𝖯 𝖱_Y u)_a = p (u|_{O_a})`. -/
theorem PP_RY_vertex (k : ∀ I, Module.End 𝕜 (C.T I)) {J : 𝒩.S} (hJ : 𝒩.idx.rk J = 0)
    (u : A C.Yp) : C.PP k (C.RY u) J = (C.k J).p (F.res (C.Op_le J) u) := by
  have h1 := congrArg (fun f : Module.End 𝕜 (∀ I, C.T I) => f (C.RY u) J)
    (X'_mul_inv (nilpotent_swap (CollDegrees.isNilpotent k)))
  set w := invX' (CollData.kT k) C.diaK.δ (C.RY u) with hw
  have h2 : C.diaK.δ (CollData.kT k w) J = 0 := by
    rw [Diagram.δ_apply]
    refine Finset.sum_eq_zero fun I _ => ?_
    have h3 : eps I.1 J.1 = 0 := by
      by_contra h3
      have h4 := 𝒩.eps_rk h3
      omega
    rw [h3, zero_smul]
  have h3 : w J = C.RY u J := by
    have h4 : w J + C.diaK.δ (CollData.kT k w) J = C.RY u J := h1
    rwa [h2, add_zero] at h4
  change (w J).1 = _
  rw [h3, C.RY_zero hJ]
  rfl

end Vertices

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [MeasurableSpace M]
  [BorelSpace M] [IsManifold I ∞ M] [BoundarylessManifold I M] [SecondCountableTopology M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]

/-- A contraction with the loss `L` is one with a larger loss. -/
theorem HasContraction.mono_loss {Om Op : Opens M} {B : Type*} [Fintype B]
    {κ : DR I ℂ ℂ Om →ₗ[ℂ] (B → ℂ)} {deg : B → ℕ} {a : B → ℤ} {s L L' : ℝ}
    (hc : HasContraction I Om Op κ deg a s L) (hs : 0 ≤ s) (hL : L ≤ L') :
    HasContraction I Om Op κ deg a s L' := by
  obtain ⟨h, ⟨c⟩⟩ := hc
  exact ⟨h, ⟨{ c with
    p_le := fun u => (c.p_le u).trans (mul_le_mul_of_nonneg_right hL (nrm_nonneg hs u))
    j_le := fun x => (c.j_le x).trans (mul_le_mul_of_nonneg_right hL (ruleNorm_nonneg a hs x))
    k_le := fun u => (c.k_le u).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hL hs) (nrm_nonneg hs u)) }⟩⟩

namespace Setting

variable {𝒮 : Setting I M}

/-- The contractions of `Cells.Contractible` for the pairs `O_S^- ⊂ O_S^+`. -/
theorem Cells.exists_con {τ : 𝒮.Ty} {c : Centre (𝒮.T τ).n M} {D : Box (𝒮.T τ).n}
    {s θ Rτ η a c₁ θ₁ C₁ A₀ ct : ℝ} (K : 𝒮.Cells τ c D s θ Rτ η a c₁ θ₁ C₁)
    (h : 𝒮.CellBase τ c s a θ₁ A₀ ct) {ε C C' : ℝ} (hc : K.Contractible ε C) (ht : 0 ≤ c.t)
    (hC : C ≤ C') : Nonempty (K.Con h fun S => C' * (c.t / Grid.size S) ^ ε) := by
  have h1 : ∀ S, HasContraction I (K.Om S) (K.Op S) (𝒮.cellCo τ c D θ₁ S (1 / 2))
      (fun b => (𝒮.T τ).allDeg b) (fun b => (𝒮.T τ).allExp b) (Grid.size S)
      (C' * (c.t / Grid.size S) ^ ε) := fun S => by
    have h2 : 0 ≤ (c.t / Grid.size S) ^ ε :=
      Real.rpow_nonneg (div_nonneg ht (K.size_pos S).le) _
    exact (hc S _ _ (.inr (.inr ⟨rfl, rfl⟩))).mono_loss (K.size_pos S).le
      (mul_le_mul_of_nonneg_right hC h2)
  exact ⟨fun S => (h1 S).choose_spec.some⟩

/-- **What all three cases have in common**: for an admissible box the cells for `θ / 2`, their
contractions, the radii `r₁`, `r₂`, and closed forms for the classes. -/
structure Start (τ : 𝒮.Ty) (c : Centre (𝒮.T τ).n M) (D : Box (𝒮.T τ).n)
    (s θ Rτ η a c₁ θ₁ C₁ A₀ ct ε C B : ℝ) : Prop where
  s_pos : 0 < s
  adm : Admissible (𝒮.T τ) Rτ c D s (θ / 2)
  base : 𝒮.CellBase τ c s a θ₁ A₀ ct
  one_le : 1 ≤ c.t / s
  good_m : c.IsGood A₀ ct (D.dil 1) s
  good_p : c.IsGood A₀ ct (D.dil (1 + θ / 2)) ((1 + θ / 2) * s)
  cells : Nonempty (𝒮.Cells τ c D s (θ / 2) Rτ η a c₁ θ₁ C₁)
  con : ∀ K : 𝒮.Cells τ c D s (θ / 2) Rτ η a c₁ θ₁ C₁, K.Contractible ε C
  radii : ∃ r₁ r₂ : ℝ, 0 < r₁ ∧ r₁ ≤ s ∧ s ≤ r₂ ∧ (∀ i, r₁ ≤ D.w i ∧ D.w i ≤ r₂) ∧
    r₂ / r₁ ≤ B * (1 + Real.log (c.t / s))
  forms : ∀ (h : c.bo (D.dil 1) s ≤ c.bo (D.dil (1 + θ / 2)) ((1 + θ / 2) * s)) x,
    ∃ (u : aForms I ℂ ℂ (c.bo (D.dil (1 + θ / 2)) ((1 + θ / 2) * s))) (hu : (cx I ℂ ℂ _).d u = 0),
      𝒮.coB τ c (D.dil 1) s (resDR I ℂ ℂ h (classOf I ℂ ℂ _ ⟨u, hu⟩)) = x
  /-- it is enough to have a contraction for `θ / 2` -/
  pair : ∀ {L L' : ℝ}, 0 ≤ L → L ≤ L' → 𝒮.PairAt τ c D s (θ / 2) L → 𝒮.PairAt τ c D s θ L'

theorem exists_start {τ : 𝒮.Ty} (hk : (𝒮.T τ).kind ≠ .regular) (constants : 𝒮.Constants)
    (lipschitz : 𝒮.Lipschitz) (region : 𝒮.Region) (topology : 𝒮.Topology) (cells : 𝒮.CellsExist τ)
    {η₀ : ℝ} (hη₀ : 0 < η₀) :
    ∃ A₀ ct B, 0 ≤ B ∧ ∃ η > 0, η ≤ η₀ ∧ ∃ a > 0, ∃ c₁ > 0, c₁ < 1 ∧ ∃ θ₁ > 0, ∃ C₁ R₀ : ℝ,
      ∀ Rτ ≥ R₀, ∀ ε > 0, ∃ C, ∀ c ∈ 𝒮.𝒵 τ, ∀ (D : Box (𝒮.T τ).n) (s θ : ℝ),
        (θ = 1 ∨ θ = 1 / 3) → Admissible (𝒮.T τ) Rτ c D s θ →
          𝒮.Start τ c D s θ Rτ η a c₁ θ₁ C₁ A₀ ct ε C B := by
  obtain ⟨A₀, hA₀, htop⟩ := topology.exists_topAt
  obtain ⟨hA₂, ct, hct, htop⟩ := htop τ
  obtain ⟨k1, k2, k3, k4, k5, -, k6⟩ := constants τ
  obtain ⟨CL, rL, hL⟩ := lipschitz τ
  obtain ⟨rR, hR⟩ := region τ
  obtain ⟨η, hη, hη', a, ha, c₁, hc₁, hc₁', θ₁, hθ₁, hθ₁', C₁, R₀, hR₀⟩ := cells η₀ hη₀
  refine ⟨A₀, ct, (1 + (𝒮.T τ).cl * CL) * (1 + (𝒮.T τ).cl / (𝒮.T τ).cτ), by positivity, η, hη, hη',
    a, ha, c₁, hc₁, hc₁', θ₁, hθ₁, C₁, max (max R₀ 1) (max rL rR), fun Rτ hRτ ε hε => ?_⟩
  have hRτ₀ : R₀ ≤ Rτ := ((le_max_left _ _).trans (le_max_left _ _)).trans hRτ
  have hRτ₁ : 1 ≤ Rτ := ((le_max_right _ _).trans (le_max_left _ _)).trans hRτ
  have hRτ₂ : rL ≤ Rτ := ((le_max_left _ _).trans (le_max_right _ _)).trans hRτ
  have hRτ₃ : rR ≤ Rτ := ((le_max_right _ _).trans (le_max_right _ _)).trans hRτ
  obtain ⟨h1, h2⟩ := hR₀ Rτ hRτ₀
  obtain ⟨C, hC⟩ := h2 ε hε
  refine ⟨C, fun c hc D s θ hθ hD => ?_⟩
  have hθ0 : 0 < θ := by rcases hθ with rfl | rfl <;> norm_num
  have hθ1 : θ ≤ 1 := by rcases hθ with rfl | rfl <;> norm_num
  obtain ⟨hr, hrt, hAd⟩ := k6 c hc
  have hs : 0 < s := hD.pos k1 (by linarith)
  have hw := hD.w_pos k4 hs
  have hRr : Rτ ≤ c.r := (hD.le_r k1 k3 hr (by linarith)).2
  have hD' : Admissible (𝒮.T τ) Rτ c D s (θ / 2) :=
    hD.mono_theta (fun i => (hw i).le) (by linarith)
  have hB : 𝒮.CellBase τ c s a θ₁ A₀ ct :=
    ⟨hk, htop c hc, hA₀, hA₂, hct, hr, hD.upper, ha, hθ₁, hθ₁'⟩
  have g1 : c.IsGood A₀ ct (D.dil 1) s :=
    hD.isGood_dil hs k4 hA₀ hA₂ hr hct one_pos (by linarith) (by linarith) (by linarith)
  have g2 : c.IsGood A₀ ct (D.dil (1 + θ / 2)) ((1 + θ / 2) * s) :=
    hD.isGood_dil hs k4 hA₀ hA₂ hr hct (by linarith) (by linarith) (by nlinarith) (by nlinarith)
  have g3 : c.IsGood A₀ ct (D.dil (1 + θ)) ((1 + θ) * s) :=
    hD.isGood_dil hs k4 hA₀ hA₂ hr hct (by linarith) le_rfl (by nlinarith) (by nlinarith)
  refine ⟨hs, hD', hB, hD.one_le_div hs k3 hr hrt, g1, g2, h1 c hc D s _ ?_ hD',
    fun K => hC c hc D s _ hD' K, hD.exists_radii hs k4 k5 k3 hr hrt CL.2
      (hL c hc (hRτ₂.trans hRr)).2, fun hle x => ?_, fun hL0 hLL hP => ?_⟩
  · rcases hθ with rfl | rfl <;> norm_num
  · obtain ⟨K, hK, hK1, hK2⟩ := Box.exists_isCompact (D := D) hw
      (show 1 + θ / 2 < 1 + θ by linarith)
    have h3 : IsCompact (c.part K ((1 + θ / 2) * s)) :=
      hR c hc (hRτ₃.trans hRr) K (hK2.trans hD.mem_Ad) hK _ (by nlinarith [hD.upper])
    obtain ⟨u, hu, hx⟩ := (htop c hc).exists_form_bo g2 g3
      (Centre.closure_bo h3 hK1 hK2 (by nlinarith)) x
    exact ⟨u, hu, ((htop c hc).coB_res g1 g2 hle _).trans hx⟩
  · exact hP.mono le_rfl (Centre.bo_mono (Box.dil_mono (fun i => (hw i).le) (by linarith))
      (by nlinarith)) (fun z => congrArg _ (resDR_self z)) hs.le hL0 hLL

namespace Cells

variable {τ : 𝒮.Ty} {c : Centre (𝒮.T τ).n M} {D : Box (𝒮.T τ).n} {s θ Rτ η a c₁ θ₁ C₁ A₀ ct : ℝ}
  (K : 𝒮.Cells τ c D s θ Rτ η a c₁ θ₁ C₁) (h : 𝒮.CellBase τ c s a θ₁ A₀ ct)

/-- **The classes**: for a closed form `u` on `Y₊` the values of `𝖯 𝖱_Y u` on the vertices are the
coordinates of the class of `u`. -/
theorem isConst_PP_RY {L : (Grid.nerve K.A).S → ℝ} (con : K.Con h L)
    (k : ∀ S, Module.End ℂ ((K.collation h con).coll.T S)) (good_m : c.IsGood A₀ ct (D.dil 1) s)
    (good_p : c.IsGood A₀ ct (D.dil (1 + θ)) ((1 + θ) * s)) (u : aForms I ℂ ℂ K.Yp)
    (hu : (cx I ℂ ℂ K.Yp).d u = 0) :
    IsConstOnVertices ((K.collation h con).coll.PP k ((K.collation h con).coll.RY u))
      (𝒮.coB τ c (D.dil 1) s (resDR I ℂ ℂ (K.Ym_le_Yp h) (classOf I ℂ ℂ K.Yp ⟨u, hu⟩))) := by
  classical
  intro S hS b
  have h1 : (cx I ℂ ℂ (K.Op S)).d ((formSheaf I ℂ ℂ).res (K.vertex S hS) u) = 0 :=
    ((formSheaf I ℂ ℂ).res_d (K.vertex S hS) u).symm.trans
      ((congrArg _ hu).trans (map_zero _))
  have h2 : (K.collation h con).coll.PP k ((K.collation h con).coll.RY u) S =
      𝒮.cellCo τ c D θ₁ S 1 (resDR I ℂ ℂ (K.vertex S hS) (classOf I ℂ ℂ K.Yp ⟨u, hu⟩)) := by
    refine (PP_RY_vertex k hS u).trans ?_
    refine (((K.collation h con).contraction S).p_closed h1).trans ?_
    refine Eq.trans ?_ (collation_η con S _)
    exact congrArg ((K.collation h con).η S)
      (classOf_res I ℂ ℂ (K.vertex S hS) u hu h1)
  rw [h2]
  set z := classOf I ℂ ℂ K.Yp ⟨u, hu⟩
  obtain ⟨e1, e2, e3⟩ := K.ends h S (lam := 1) (by norm_num) le_rfl
  have hp := K.size_pos S
  rw [h.top.coB_res good_m good_p (K.Ym_le_Yp h) z]
  by_cases hb : Grid.IsBottom S
  · have g := K.isGood h S (lam := 1) (by norm_num) le_rfl (by linarith) e2
    rw [cellCo_bottom hb, resDR_resDR, h.top.coB_res g good_p _ z]
    obtain ⟨i | T, hi⟩ := b
    · change _ = dite (1 ≤ (𝒮.T τ).e i) (fun h => 𝒮.coB τ c _ _ z (.inl ⟨i, h⟩)) fun _ => 0
      rw [dite_eq_left (hi hb)]
      rfl
    · rfl
  · have g := K.isGood h S (lam := 1) (by norm_num) le_rfl (e3 hb).1 (e3 hb).2
    obtain ⟨g1, g2⟩ := K.shell_hyp h S (lam := 1) (by norm_num) le_rfl hb
    rw [cellCo_shell hb, resDR_resDR, h.top.coS_bo h.kind g g1 g2 good_p _ z]
    obtain ⟨i | T, hi⟩ := b
    · rfl
    · exact absurd hi hb

/-- The norms of `z = 𝖯 𝖱_Y u` and of `D_𝖤 z = 𝖯 𝖱_Y du`, from (e:four). -/
theorem norm_PP_RY_le {L : (Grid.nerve K.A).S → ℝ} (con : K.Con h L)
    {y : ∀ S, CellH (𝒮.T τ) K.A K.grid.pos S →ₗ[ℂ] (K.collation h con).coll.T S}
    {k : ∀ S, Module.End ℂ ((K.collation h con).coll.T S)} {c₀ : ℝ} {m₀ : ℕ}
    (hyk : ∀ S, KContr ((K.collation h con).contraction S) (y S) (k S) c₀ m₀) {Λ η₀ η₁ : ℝ}
    (hF : FourBounds con y k Λ η₀) (hΛ : 1 ≤ Λ) (hs : 0 < s) (h01 : η₀ ≤ η₁) (h1 : η₁ ≤ 1)
    (u : aForms I ℂ ℂ K.Yp) : zNorm (𝒮.T τ) K.A K.grid.pos s 0 η₁
      ((K.collation h con).coll.PP k ((K.collation h con).coll.RY u)) +
        s * zNorm (𝒮.T τ) K.A K.grid.pos s 0 η₁ ((K.collation h con).coll.DE y k
          ((K.collation h con).coll.PP k ((K.collation h con).coll.RY u))) ≤
      2 * Λ * (cx I ℂ ℂ K.Yp).nrm s u := by
  have e1 := hF.first η₁ h01 h1 u
  have e2 := hF.first η₁ h01 h1 ((cx I ℂ ℂ K.Yp).d u)
  have e3 : (K.collation h con).coll.PP k ((K.collation h con).coll.RY ((cx I ℂ ℂ K.Yp).d u)) =
      (K.collation h con).coll.DE y k
        ((K.collation h con).coll.PP k ((K.collation h con).coll.RY u)) :=
    (congrArg _ ((K.collation h con).coll.RY_chain u)).trans
      (((K.collation h con).coll.contr_D hyk).pD _)
  rw [e3] at e2
  have e4 : (cx I ℂ ℂ K.Yp).nrm s ((cx I ℂ ℂ K.Yp).d u) = ‖(cx I ℂ ℂ K.Yp).d u‖ := by
    rw [FormCx.nrm, (cx I ℂ ℂ K.Yp).dd, norm_zero, mul_zero, add_zero]
  rw [e4] at e2
  have e5 := mul_le_mul_of_nonneg_left e2 hs.le
  have e6 : (cx I ℂ ℂ K.Yp).nrm s u = ‖u‖ + s * ‖(cx I ℂ ℂ K.Yp).d u‖ := rfl
  rw [e6] at e1 ⊢
  have e7 := mul_nonneg (by linarith : 0 ≤ Λ) (norm_nonneg u)
  linarith

end Cells

private theorem composition_loss {Λ Λ₁ s N : ℝ} (hΛ : 1 ≤ Λ) (hΛ₁ : 1 ≤ Λ₁) (hs : 0 ≤ s)
    (hN : 0 ≤ N) : Λ₁ * (2 * Λ * N) ≤ 3 * Λ ^ 2 * Λ₁ * N ∧ Λ * (Λ₁ * N) ≤ 3 * Λ ^ 2 * Λ₁ * N ∧
      s * Λ * N + Λ * (s * Λ₁ * (2 * Λ * N)) ≤ 3 * Λ ^ 2 * Λ₁ * s * N := by
  have hΛ0 : 0 ≤ Λ := by linarith
  have hΛ₁0 : 0 ≤ Λ₁ := by linarith
  have h1 : Λ * Λ₁ ≤ Λ ^ 2 * Λ₁ := by nlinarith [mul_nonneg hΛ0 hΛ₁0]
  have h2 := mul_le_mul_of_nonneg_right h1 hN
  have h3 := mul_nonneg (mul_nonneg hΛ0 hΛ₁0) hN
  have h4 : Λ ≤ Λ ^ 2 * Λ₁ := by nlinarith [mul_nonneg hΛ0 hΛ0]
  have h5 := mul_le_mul_of_nonneg_right h4 (mul_nonneg hs hN)
  exact ⟨by nlinarith, by nlinarith, by nlinarith⟩

/-- **The composition (e:compos) with its bounds, degrees and classes**, as it is used at the end of
Steps 1 and 3: a contraction `(p₁, j₁, k₁)` of `C(𝒩; H^*)` onto the classes on `Y₋` gives one of the
pair `Y₋ ⊂ Y₊`. The bounds of `p₁` and `k₁` may contain `D_𝖤 z`; for `z = 𝖯 𝖱_Y u` this is
`𝖯 𝖱_Y du`. -/
theorem Cells.pairAt {τ : 𝒮.Ty} {c : Centre (𝒮.T τ).n M} {D : Box (𝒮.T τ).n}
    {s θ Rτ η a c₁ θ₁ C₁ A₀ ct : ℝ} (K : 𝒮.Cells τ c D s θ Rτ η a c₁ θ₁ C₁)
    (h : 𝒮.CellBase τ c s a θ₁ A₀ ct) {L : (Grid.nerve K.A).S → ℝ} (con : K.Con h L)
    {y : ∀ S, CellH (𝒮.T τ) K.A K.grid.pos S →ₗ[ℂ] (K.collation h con).coll.T S}
    {k : ∀ S, Module.End ℂ ((K.collation h con).coll.T S)} {c₀ : ℝ} {m₀ : ℕ} {Λ Λ₁ η₀ η₁ : ℝ}
    -- `y`, `k` and their degrees
    (hyk : ∀ S, KContr ((K.collation h con).contraction S) (y S) (k S) c₀ m₀)
    (hyd : ∀ S, LinearMap.HasDegree (RuleSpace.degree _ _ fun b : (𝒮.T τ).Coord
      (Grid.IsBottom S) => (𝒮.T τ).allDeg b) (gradK (formsOfDegree I ℂ ℂ (K.Op S))
        (RuleSpace.degree _ _ fun b : (𝒮.T τ).Coord (Grid.IsBottom S) => (𝒮.T τ).allDeg b)) 0 (y S))
    (hkd : ∀ S, LinearMap.HasDegree (gradK (formsOfDegree I ℂ ℂ (K.Op S)) (RuleSpace.degree _ _
      fun b : (𝒮.T τ).Coord (Grid.IsBottom S) => (𝒮.T τ).allDeg b))
        (gradK (formsOfDegree I ℂ ℂ (K.Op S)) (RuleSpace.degree _ _
          fun b : (𝒮.T τ).Coord (Grid.IsBottom S) => (𝒮.T τ).allDeg b)) (-1) (k S))
    (hF : Cells.FourBounds con y k Λ η₀) (hΛ : 1 ≤ Λ) (hΛ₁ : 1 ≤ Λ₁) (h01 : η₀ ≤ η₁) (h1 : η₁ ≤ 1)
    (good_m : c.IsGood A₀ ct (D.dil 1) s) (good_p : c.IsGood A₀ ct (D.dil (1 + θ)) ((1 + θ) * s))
    -- every class on `Y₋` comes from a closed form in `𝒜(Y₊)`
    (forms : ∀ x, ∃ (u : aForms I ℂ ℂ K.Yp) (hu : (cx I ℂ ℂ K.Yp).d u = 0),
      𝒮.coB τ c (D.dil 1) s (resDR I ℂ ℂ (K.Ym_le_Yp h) (classOf I ℂ ℂ K.Yp ⟨u, hu⟩)) = x)
    -- the contraction of the complex of the coordinates
    {p₁ : (∀ S, CellH (𝒮.T τ) K.A K.grid.pos S) →ₗ[ℂ] ((𝒮.T τ).Bo → ℂ)}
    {j₁ : ((𝒮.T τ).Bo → ℂ) →ₗ[ℂ] (∀ S, CellH (𝒮.T τ) K.A K.grid.pos S)}
    {k₁ : Module.End ℂ (∀ S, CellH (𝒮.T τ) K.A K.grid.pos S)}
    (hc : IsContraction ((K.collation h con).coll.DE y k) 0 p₁ j₁ k₁)
    (hconst : ∀ z x, IsConstOnVertices z x → p₁ z = x)
    (hp : LinearMap.HasDegree (cellGrad _ _ _) (coordDegree (𝒮.T τ).boDeg) 0 p₁)
    (hj : LinearMap.HasDegree (coordDegree (𝒮.T τ).boDeg) (cellGrad _ _ _) 0 j₁)
    (hk : LinearMap.HasDegree (cellGrad _ _ _) (cellGrad _ _ _) (-1) k₁)
    (p_le : ∀ z, ruleNorm (𝒮.T τ).boExp s (p₁ z) ≤ Λ₁ * (zNorm _ _ K.grid.pos s 0 η₁ z +
      s * zNorm _ _ K.grid.pos s 0 η₁ ((K.collation h con).coll.DE y k z)))
    (j_le : ∀ x, zNorm _ _ K.grid.pos s 0 (-η₀) (j₁ x) ≤ Λ₁ * ruleNorm (𝒮.T τ).boExp s x)
    (k_le : ∀ z, zNorm _ _ K.grid.pos s 0 (-η₀) (k₁ z) ≤ s * Λ₁ * (zNorm _ _ K.grid.pos s 0 η₁ z +
      s * zNorm _ _ K.grid.pos s 0 η₁ ((K.collation h con).coll.DE y k z))) :
    𝒮.PairAt τ c D s θ (3 * Λ ^ 2 * Λ₁) := by
  have hs : 0 < s := good_m.pos
  have hcd := (K.collation h con).collDegrees fun S => (con S).pairDegrees
    (t := ⟨Grid.size S, K.size_pos S⟩) (hb := K.bijective_res h S)
    (hκ := K.bijective_cellCo h S le_rfl (by norm_num))
  have hcl : ∀ x, (cx I ℂ ℂ K.Ym).d ((K.collation h con).coll.jHat y k j₁ x) = 0 :=
    (K.collation h con).coll.jHat_closed hyk hc
  have hz := K.norm_PP_RY_le h con hyk hF hΛ hs h01 h1
  have hΛ0 : 0 ≤ Λ := by linarith
  have hΛ₁0 : 0 ≤ Λ₁ := by linarith
  refine ⟨K.Ym_le_Yp h, ⟨{
    p := (K.collation h con).coll.pHat k p₁
    j := (K.collation h con).coll.jHat y k j₁
    k := (K.collation h con).coll.kHat y k k₁
    j_closed := hcl
    j_class := fun x => ?_
    homotopy := (K.collation h con).composition hyk hc
    p_degree := fun l u hu b hb => ?_
    j_degree := fun l x hx => ?_
    k_degree := fun l u hu => ?_
    p_le := fun u => ?_
    j_le := fun x => ?_
    k_le := fun u => ?_ }⟩⟩
  · -- the class of `ĵ x`
    obtain ⟨u, hu, hx⟩ := forms x
    have hconstu := K.isConst_PP_RY h con k good_m good_p u hu
    rw [hx] at hconstu
    have hpu : (K.collation h con).coll.pHat k p₁ u = x := hconst _ _ hconstu
    have hd : (cx I ℂ ℂ K.Ym).d ((formSheaf I ℂ ℂ).res (K.Ym_le_Yp h) u) = 0 :=
      ((formSheaf I ℂ ℂ).res_d (K.Ym_le_Yp h) u).symm.trans ((congrArg _ hu).trans (map_zero _))
    have h5 : (K.collation h con).coll.kHat y k k₁ ((cx I ℂ ℂ K.Yp).d u) = 0 :=
      (congrArg _ hu).trans (map_zero _)
    have h2 := ((K.collation h con).composition hyk hc u).trans
      ((congrArg (HAdd.hAdd _) h5).trans (add_zero _))
    have h3 : (⟨(formSheaf I ℂ ℂ).res (K.Ym_le_Yp h) u, hd⟩ : LinearMap.ker (cx I ℂ ℂ K.Ym).d) =
        ⟨(K.collation h con).coll.jHat y k j₁ ((K.collation h con).coll.pHat k p₁ u), hcl _⟩ +
          ⟨(cx I ℂ ℂ K.Ym).d ((K.collation h con).coll.kHat y k k₁ u), (cx I ℂ ℂ K.Ym).dd _⟩ :=
      Subtype.ext (sub_eq_iff_eq_add'.1 h2)
    have h4 := congrArg (classOf I ℂ ℂ K.Ym) h3
    have h6 := (map_add (classOf I ℂ ℂ K.Ym) ⟨(K.collation h con).coll.jHat y k j₁
      ((K.collation h con).coll.pHat k p₁ u), hcl _⟩ _).trans ((congrArg (HAdd.hAdd _)
        (classOf_d I ℂ ℂ (O := K.Ym) ((K.collation h con).coll.kHat y k k₁ u))).trans (add_zero _))
    have h7 := (h4.trans h6).symm.trans (classOf_res I ℂ ℂ (K.Ym_le_Yp h) u hu hd)
    subst hpu
    exact (congrArg _ h7).trans hx
  · have h2 := hcd.pHat hkd hp l u hu
    exact h2 b (by rwa [add_zero])
  · have h2 := hcd.jHat hyd hkd hj l x hx
    rwa [add_zero] at h2
  · exact hcd.kHat hyd hkd hk l u hu
  · exact ((p_le _).trans (mul_le_mul_of_nonneg_left (hz u) hΛ₁0)).trans
      (composition_loss hΛ hΛ₁ hs.le (nrm_nonneg hs.le u)).1
  · exact ((hF.second _).trans (mul_le_mul_of_nonneg_left (j_le x) hΛ0)).trans
      (composition_loss hΛ hΛ₁ hs.le (ruleNorm_nonneg (𝒮.T τ).boExp hs.le x)).2.1
  · set z := (K.collation h con).coll.PP k ((K.collation h con).coll.RY u) with hzdef
    have e1 : ‖(K.collation h con).coll.SY ((K.collation h con).coll.JJ y k (k₁ z))‖ ≤
        Λ * (s * Λ₁ * (2 * Λ * (cx I ℂ ℂ K.Yp).nrm s u)) :=
      (hF.second _).trans (mul_le_mul_of_nonneg_left ((k_le z).trans
        (mul_le_mul_of_nonneg_left (hz u) (mul_nonneg hs.le hΛ₁0))) hΛ0)
    have e4 := map_add (K.collation h con).coll.SY ((K.collation h con).coll.KK k
      ((K.collation h con).coll.RY u)) ((K.collation h con).coll.JJ y k (k₁ z))
    exact (congrArg norm e4).trans_le ((norm_add_le _ _).trans ((add_le_add (hF.fourth u) e1).trans
      (composition_loss hΛ hΛ₁ hs.le (nrm_nonneg hs.le u)).2.2))

end Setting

end LeanBridge.Induction
