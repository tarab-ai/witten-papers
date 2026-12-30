/-
Context (true and complete): pure mathematics (L² forms on Riemannian manifolds, Hodge theory, in
Lean 4). Nothing here concerns cryptography or security.

Claim 4.13, Theorem 19.1 (`t:ind`) of the paper on Hausel's conjecture in odd degree
(`note-hausel-all`): the empty pattern, and Step 1, the types with `𝒦 = 0`.

* `Setting.caseResult_regular`: the empty pattern.
* `Setting.caseResult_noK`: the types with an odd order or a simple zero, from `CellsExist`,
  `QuotientStep` and `FourBoundsStep`.
-/
import LeanBridge.Induction.Assembly

open Set Filter MeasureTheory Module Bundle TopologicalSpace
open scoped Manifold Topology ENNReal

local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace LeanBridge.Induction

open Collation LeanCore

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [MeasurableSpace M]
  [BorelSpace M] [IsManifold I ∞ M] [BoundarylessManifold I M] [SecondCountableTopology M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]

namespace Setting

variable {𝒮 : Setting I M}

/-- **The empty pattern**: Theorem 19.1 from the contractions of the regular cells. -/
theorem caseResult_regular {τ : 𝒮.Ty} (hk : (𝒮.T τ).kind = .regular) (constants : 𝒮.Constants)
    (regular : 𝒮.RegularCells) : 𝒮.CaseResult τ := by
  intro R _
  obtain ⟨k1, -, k3, k4, -, -, k6⟩ := constants τ
  obtain ⟨C, R₀, h⟩ := regular τ hk
  refine ⟨max R₀ 1, fun Rτ hRτ ε hε => ?_⟩
  obtain ⟨C₂, hC₂, hlog⟩ := exists_log_pow_le (max C 0) ε (le_max_right _ _) hε
  refine ⟨max C 0 * C₂, fun c hc D s θ hθ hD => ?_⟩
  have hθ0 : 0 < θ := by rcases hθ with rfl | rfl <;> norm_num
  obtain ⟨hr, hrt, -⟩ := k6 c hc
  have hR₁ : 1 ≤ Rτ := (le_max_right _ _).trans hRτ
  have hs : 0 < s := hD.pos k1 (by linarith)
  have hw := hD.w_pos k4 hs
  have hX := hD.one_le_div hs k3 hr hrt
  have hD₀ : Admissible (𝒮.T τ) R₀ c D s 0 :=
    { hD.mono_theta (fun i => (hw i).le) hθ0.le with
      lower := (mul_le_mul_of_nonneg_left ((le_max_left _ _).trans hRτ) (by linarith)).trans
        hD.lower }
  have h1 : C * (1 + Real.log (c.t / s)) ^ C ≤ max C 0 * C₂ * (c.t / s) ^ ε := by
    have h2 : 1 ≤ 1 + Real.log (c.t / s) := by linarith [Real.log_nonneg hX]
    rw [mul_assoc]
    refine (mul_le_mul (le_max_left C 0) (Real.rpow_le_rpow_of_exponent_le h2 (le_max_left C 0))
      (by positivity) (le_max_right _ _)).trans ?_
    exact mul_le_mul_of_nonneg_left (hlog _ hX) (le_max_right _ _)
  exact ((h c hc D s hD₀).mono_loss hs.le h1).mono le_rfl
    (Centre.bo_mono (Box.dil_mono (fun i => (hw i).le) (by linarith)) (by nlinarith))
    (fun z => congrArg _ (resDR_self z)) hs.le (by positivity) le_rfl

/-- Step 1 for given cells: a contraction of the cochains modulo `𝒦 = 0` gives one of the pair. -/
theorem Cells.pairAt_noK {τ : 𝒮.Ty} {c : Centre (𝒮.T τ).n M} {D : Box (𝒮.T τ).n}
    {s θ Rτ η a c₁ θ₁ C₁ A₀ ct : ℝ} (K : 𝒮.Cells τ c D s θ Rτ η a c₁ θ₁ C₁)
    (hb : 𝒮.CellBase τ c s a θ₁ A₀ ct)
    {L : (Grid.nerve K.A).S → ℝ} (con : K.Con hb L) (hk : (𝒮.T τ).kind = .noK)
    {y : ∀ S, CellH (𝒮.T τ) K.A K.grid.pos S →ₗ[ℂ] (K.collation hb con).coll.T S}
    {k : ∀ S, Module.End ℂ ((K.collation hb con).coll.T S)} {c₀ : ℝ} {m₀ : ℕ}
    (hyk : ∀ S, KContr ((K.collation hb con).contraction S) (y S) (k S) c₀ m₀)
    (hyd : ∀ S, LinearMap.HasDegree (RuleSpace.degree _ _ fun b : (𝒮.T τ).Coord
      (Grid.IsBottom S) => (𝒮.T τ).allDeg b) (gradK (formsOfDegree I ℂ ℂ (K.Op S))
        (RuleSpace.degree _ _ fun b : (𝒮.T τ).Coord (Grid.IsBottom S) => (𝒮.T τ).allDeg b)) 0 (y S))
    (hkd : ∀ S, LinearMap.HasDegree (gradK (formsOfDegree I ℂ ℂ (K.Op S)) (RuleSpace.degree _ _
      fun b : (𝒮.T τ).Coord (Grid.IsBottom S) => (𝒮.T τ).allDeg b))
        (gradK (formsOfDegree I ℂ ℂ (K.Op S)) (RuleSpace.degree _ _
          fun b : (𝒮.T τ).Coord (Grid.IsBottom S) => (𝒮.T τ).allDeg b)) (-1) (k S))
    {Λ Λ₁ F η₀ η₁ : ℝ} (hF : Cells.FourBounds con y k Λ η₀) (hΛ1 : 1 ≤ Λ) (h0 : 0 ≤ η₀)
    (h1 : 0 ≤ η₁) (h01 : 2 * η₀ + η₁ ≤ 1 / 2) (good_m : c.IsGood A₀ ct (D.dil 1) s)
    (good_p : c.IsGood A₀ ct (D.dil (1 + θ)) ((1 + θ) * s))
    (forms : ∀ x, ∃ (u : aForms I ℂ ℂ K.Yp) (hu : (cx I ℂ ℂ K.Yp).d u = 0),
      𝒮.coB τ c (D.dil 1) s (resDR I ℂ ℂ (K.Ym_le_Yp hb) (classOf I ℂ ℂ K.Yp ⟨u, hu⟩)) = x)
    {pQ : (∀ S, CellH (𝒮.T τ) K.A K.grid.pos S) →ₗ[ℂ] ((𝒮.T τ).Pos → ℂ)}
    {jQ : ((𝒮.T τ).Pos → ℂ) →ₗ[ℂ] (∀ S, CellH (𝒮.T τ) K.A K.grid.pos S)}
    {kQ : Module.End ℂ (∀ S, CellH (𝒮.T τ) K.A K.grid.pos S)}
    (hQ : QuotientMaps s ((K.collation hb con).coll.DE y k) F η₀ η₁ pQ jQ kQ) (hFle : F ≤ Λ₁)
    (hΛ₁1 : 1 ≤ Λ₁) : 𝒮.PairAt τ c D s θ (3 * Λ ^ 2 * Λ₁) := by
  have hs : 0 < s := good_m.pos
  have hle := K.size_le
  have hemp : IsEmpty {_S : Finset (Fin (2 * (𝒮.T τ).n)) // (𝒮.T τ).kind ≠ .noK} :=
    ⟨fun S => S.2 hk⟩
  have hKtop : ∀ z, z ∈ cellQ (𝒮.T τ) K.A K.grid.pos := fun z S b hbr => by
    obtain ⟨i | S', hi⟩ := b
    · exact absurd hbr (by simp)
    · exact hemp.elim S'
  have hKbot : ∀ z ∈ cellK (𝒮.T τ) K.A K.grid.pos, z = 0 := fun z hz => by
    refine funext fun S => funext fun b => ?_
    obtain ⟨i | S', hi⟩ := b
    · exact hz S _ rfl
    · exact hemp.elim S'
  -- the contraction of `C(𝒩; H^*)`, with the coordinates of the classes on `Y₋`
  let g : (𝒮.T τ).Bo → (𝒮.T τ).Pos := Sum.elim id fun S => hemp.elim S
  let p₁ : (∀ S, CellH (𝒮.T τ) K.A K.grid.pos S) →ₗ[ℂ] ((𝒮.T τ).Bo → ℂ) :=
    LinearMap.funLeft ℂ ℂ g ∘ₗ pQ
  let j₁ : ((𝒮.T τ).Bo → ℂ) →ₗ[ℂ] (∀ S, CellH (𝒮.T τ) K.A K.grid.pos S) :=
    jQ ∘ₗ LinearMap.funLeft ℂ ℂ Sum.inl
  have hrule : ∀ x : (𝒮.T τ).Bo → ℂ, ruleNorm (𝒮.T τ).boExp s x =
      ruleNorm (fun i : (𝒮.T τ).Pos => (𝒮.T τ).n + (𝒮.T τ).e i.1) s fun i => x (.inl i) := by
    intro x
    rw [ruleNorm, ruleNorm, Fintype.sum_sum_type, Finset.univ_eq_empty (α := {_S : Finset
      (Fin (2 * (𝒮.T τ).n)) // (𝒮.T τ).kind ≠ .noK}), Finset.sum_empty, add_zero]
    rfl
  have hhtpy : ∀ z, z - jQ (pQ z) = (K.collation hb con).coll.DE y k (kQ z) +
      kQ ((K.collation hb con).coll.DE y k z) := fun z =>
    sub_eq_zero.1 (hKbot _ (hQ.htpy z (hKtop z)))
  refine K.pairAt hb con hyk hyd hkd hF hΛ1 hΛ₁1 le_rfl (by linarith) good_m good_p forms
    (p₁ := p₁) (j₁ := j₁) (k₁ := kQ) ⟨fun x => ?_, fun z => ?_, hhtpy⟩
    (fun z x hz => ?_) ?_ ?_ hQ.k_degree (fun z => ?_) (fun x => ?_) fun z => ?_
  · exact (hKbot _ (hQ.Dj _)).trans (map_zero j₁).symm
  · refine funext fun b => ?_
    exact congrFun (hQ.pD z (hKtop z)) (g b)
  · refine funext fun b => ?_
    obtain ⟨i⟩ | S := b
    · exact hQ.p_const z x hz _
    · exact hemp.elim S
  · intro l z hz b hb'
    obtain ⟨i⟩ | S := b
    · exact hQ.p_degree l z hz _ hb'
    · exact hemp.elim S
  · exact fun l x hx => hQ.j_degree l _ fun i hi => hx (.inl i) hi
  · rw [hrule]
    have h1 := zNorm_nonneg (hA := K.grid.pos) (s := s) 0 η₀ z
    have h2 := zNorm_nonneg (hA := K.grid.pos) (s := s) 0 η₀ ((K.collation hb con).coll.DE y k z)
    refine (hQ.p_le η₀ le_rfl (by linarith) z).trans ?_
    refine (mul_le_mul_of_nonneg_right hFle h1).trans ?_
    exact mul_le_mul_of_nonneg_left (by nlinarith) (by linarith)
  · rw [hrule]
    have h1 := ruleNorm_nonneg (fun i : (𝒮.T τ).Pos => (𝒮.T τ).n + (𝒮.T τ).e i.1) hs.le
      fun i => x (.inl i)
    refine (zNorm_neg_le hs hle (β' := η₀ + η₁) (by linarith) _).trans ?_
    refine (mul_le_mul_of_nonneg_left (hQ.j_le _ le_rfl (by linarith) _) hs.le).trans ?_
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hFle h1)
    rw [← mul_assoc, mul_comm F, ← mul_assoc, mul_inv_cancel₀ hs.ne', one_mul]
    rfl
  · have h1 := zNorm_nonneg (hA := K.grid.pos) (s := s) 0 η₀ z
    have h2 := zNorm_nonneg (hA := K.grid.pos) (s := s) 0 η₀ ((K.collation hb con).coll.DE y k z)
    refine (zNorm_neg_le hs hle (β' := η₀ + η₁) (by nlinarith) _).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hs.le
    refine (hQ.k_le _ _ le_rfl le_rfl (by linarith) z).trans ?_
    refine (mul_le_mul_of_nonneg_right hFle h1).trans ?_
    exact mul_le_mul_of_nonneg_left (by nlinarith) (by linarith)

/-- **Step 1, `𝒦 = 0`**: Theorem 19.1 for the types with an odd order or a simple zero, from Step 0,
the contraction of the cochains and the bounds (e:four). -/
theorem caseResult_noK {τ : 𝒮.Ty} (hk : (𝒮.T τ).kind = .noK) (constants : 𝒮.Constants)
    (lipschitz : 𝒮.Lipschitz) (region : 𝒮.Region) (topology : 𝒮.Topology)
    (cells : ∀ R, 𝒮.KnownBelow R τ → 𝒮.CellsExist τ) (quot : QuotientStep (𝒮.T τ))
    (four : 𝒮.FourBoundsStep τ) : 𝒮.CaseResult τ := by
  intro R hR
  have hk' : (𝒮.T τ).kind ≠ .regular := by rw [hk]; decide
  have hemp : IsEmpty {_S : Finset (Fin (2 * (𝒮.T τ).n)) // (𝒮.T τ).kind ≠ .noK} :=
    ⟨fun S => S.2 hk⟩
  obtain ⟨A₀, ct, B, hB, η, hη, -, a, ha, c₁, hc₁, hc₁', θ₁, hθ₁, C₁, R₀, hst⟩ :=
    exists_start hk' constants lipschitz region topology (cells R hR) one_pos
  obtain ⟨Cf, hCf, hfour⟩ := four η a c₁ θ₁ C₁ A₀ ct 1 0 hc₁ hc₁'
  obtain ⟨Kq, hKq, hquot⟩ := quot c₁ hc₁ hc₁'
  refine ⟨R₀, fun Rτ hRτ ε hε => ?_⟩
  -- the choice of `ε₁`
  set ε₁ := min ε 1 / (2 * (Cf * (2 + Kq))) with hε₁
  have hP : 0 < Cf * (2 + Kq) := by positivity
  have hε' : 0 < min ε 1 := lt_min hε one_pos
  have hε₁0 : 0 < ε₁ := by positivity
  have hε₁1 : ε₁ * (Cf * (2 + Kq)) = min ε 1 / 2 := by rw [hε₁]; field_simp
  set η₀ := Cf * ε₁ with hη₀
  have hη₀0 : 0 < η₀ := by positivity
  have hη₀1 : η₀ * (2 + Kq) ≤ 1 / 2 := by
    have h1 : η₀ * (2 + Kq) = ε₁ * (Cf * (2 + Kq)) := by rw [hη₀]; ring
    rw [h1, hε₁1]; linarith [min_le_right ε 1]
  obtain ⟨Cq, hquot⟩ := hquot η₀ hη₀0
  obtain ⟨C, hst⟩ := hst Rτ hRτ ε₁ hε₁0
  obtain ⟨C', hC'⟩ := exists_loss_le (C := max C 2) hCf hKq (le_max_right Cq 0) hB
    (le_trans one_le_two (le_max_right _ _)) hε' hε₁0 hε₁1.le
  refine ⟨max C' 0, fun c hc D s θ hθ hD => ?_⟩
  have h := hst c hc D s θ hθ hD
  obtain ⟨-, -, hcp, -, -, -, k6⟩ := constants τ
  obtain ⟨hr, hrt, -⟩ := k6 c hc
  obtain ⟨K⟩ := h.cells
  have hb := h.base
  have hs := h.s_pos
  obtain ⟨con⟩ := K.exists_con hb (h.con K) (hr.le.trans hrt) (le_max_left C 2)
  set X := c.t / s with hX
  -- the collation, with the contractions (15.2)
  set y : ∀ S, CellH (𝒮.T τ) K.A K.grid.pos S →ₗ[ℂ] (K.collation hb con).coll.T S := fun S =>
    PairContraction.jK ℂ _ _
  set k : ∀ S, Module.End ℂ ((K.collation hb con).coll.T S) := fun S => PairContraction.kK ℂ _ _
  have hyk : ∀ S, KContr ((K.collation hb con).contraction S) (y S) (k S) 1 0 := fun S =>
    kContr_self _ (K.size_pos S).le
  have hF := hfour (max C 2) (le_max_right _ _) ε₁ hε₁0 (by nlinarith) K hb hs hrt hcp con y k hyk
  set Λ := (max C 2 * X ^ ε₁) ^ Cf with hΛ
  have hX1 : 1 ≤ X := h.one_le
  have hΛ1 : 1 ≤ Λ := Real.one_le_rpow (by
    nlinarith [Real.one_le_rpow hX1 hε₁0.le, le_max_right C 2]) (by linarith)
  obtain ⟨hDD, hμ⟩ := K.collation_μ con hyk
  have hcd := (K.collation hb con).collDegrees fun S => (con S).pairDegrees
    (t := ⟨Grid.size S, K.size_pos S⟩) (hb := K.bijective_res hb S)
    (hκ := K.bijective_cellCo hb S le_rfl (by norm_num))
  have hyd : ∀ S, LinearMap.HasDegree (RuleSpace.degree _ _ fun b : (𝒮.T τ).Coord
      (Grid.IsBottom S) => (𝒮.T τ).allDeg b) (gradK (formsOfDegree I ℂ ℂ (K.Op S))
        (RuleSpace.degree _ _ fun b : (𝒮.T τ).Coord (Grid.IsBottom S) => (𝒮.T τ).allDeg b)) 0
          (y S) := fun S => gradK_j
  have hkd : ∀ S, LinearMap.HasDegree (gradK (formsOfDegree I ℂ ℂ (K.Op S)) (RuleSpace.degree _ _
      fun b : (𝒮.T τ).Coord (Grid.IsBottom S) => (𝒮.T τ).allDeg b))
        (gradK (formsOfDegree I ℂ ℂ (K.Op S)) (RuleSpace.degree _ _
          fun b : (𝒮.T τ).Coord (Grid.IsBottom S) => (𝒮.T τ).allDeg b)) (-1) (k S) :=
    fun S => gradK_k
  have hDE := hcd.DE hyd hkd
  -- `𝒦 = 0`
  have hKtop : ∀ z, z ∈ cellQ (𝒮.T τ) K.A K.grid.pos := fun z S b hbr => by
    obtain ⟨i | S', hi⟩ := b
    · exact absurd hbr (by simp)
    · exact hemp.elim S'
  have hKbot : ∀ z ∈ cellK (𝒮.T τ) K.A K.grid.pos, z = 0 := fun z hz => by
    refine funext fun S => funext fun b => ?_
    obtain ⟨i | S', hi⟩ := b
    · exact hz S _ rfl
    · exact hemp.elim S'
  obtain ⟨r₁, r₂, hr₁, hr₁s, hr₂, hw, hρ⟩ := h.radii
  have hsum : cellδ (𝒮.T τ) K.A K.grid.pos + ((K.collation hb con).coll.DE y k -
      cellδ (𝒮.T τ) K.A K.grid.pos) = (K.collation hb con).coll.DE y k := add_sub_cancel _ _
  obtain ⟨pQ, jQ, kQ, hQ⟩ := hquot K.A K.grid.pos D.w s r₁ r₂ K.grid hr₁ hr₁s hr₂ hw
    ((K.collation hb con).coll.DE y k - cellδ (𝒮.T τ) K.A K.grid.pos) hμ (by rw [hsum]; exact hDD)
    (fun z hz => by rw [hKbot z hz, map_zero]; exact Submodule.zero_mem _)
    (hDE.sub cellδ_degree) Λ η₀ hΛ1 hη₀0.le hF.third
  rw [hsum] at hQ
  -- the loss
  set ρ := r₂ / r₁ with hρ'
  have hρ1 : 1 ≤ ρ := (_root_.one_le_div hr₁).2 (hr₁s.trans hr₂)
  set F := Cq * ρ ^ Cq * Λ ^ Kq with hFdef
  set Λ₁ := 1 + max Cq 0 * ρ ^ (max Cq 0) * Λ ^ Kq with hΛ₁
  have hFle : F ≤ Λ₁ := by
    have h1 : 0 ≤ Λ ^ Kq := by positivity
    have h2 : Cq * ρ ^ Cq ≤ max Cq 0 * ρ ^ (max Cq 0) :=
      mul_le_mul (le_max_left _ _) (Real.rpow_le_rpow_of_exponent_le hρ1 (le_max_left _ _))
        (by positivity) (le_max_right _ _)
    have h3 := mul_le_mul_of_nonneg_right h2 h1
    linarith
  have hΛ₁1 : 1 ≤ Λ₁ := by
    have h1 : 0 ≤ max Cq 0 * ρ ^ (max Cq 0) * Λ ^ Kq := by positivity
    linarith
  have hηK : 0 ≤ Kq * η₀ := by positivity
  refine h.pair (L := 3 * Λ ^ 2 * Λ₁) (by positivity) ?_ (K.pairAt_noK hb con hk hyk hyd hkd hF
    hΛ1 hη₀0.le hηK (by nlinarith) h.good_m h.good_p (h.forms _) hQ hFle hΛ₁1)
  refine (hC' X hX1 ρ (by linarith) hρ).trans ?_
  refine mul_le_mul (le_max_left _ _) ?_ (by positivity) (le_max_right _ _)
  exact Real.rpow_le_rpow_of_exponent_le hX1 (min_le_left _ _)

end Setting

end LeanBridge.Induction
