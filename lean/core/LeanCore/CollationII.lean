/-
Context (true and complete): formal proofs of lemmas in pure mathematics (homological algebra used
for square-integrable harmonic forms on moduli spaces of Higgs bundles).
Nothing here concerns cryptography, code-breaking or security.

Paper: study/note-hausel-all, Section 15.3: Lemma 15.4 (collation), parts (ii) and (iii).
-/
import LeanCore.Collation

set_option linter.unusedSectionVars false

namespace LeanCore

open Finset TopologicalSpace PairContraction

variable {𝕜 : Type*} [NormedField 𝕜] {X : Type*} [TopologicalSpace X]
variable {A : Opens X → Type*} [∀ O, SeminormedAddCommGroup (A O)] [∀ O, NormedSpace 𝕜 (A O)]
variable {V : Type*} [Fintype V] [LinearOrder V]

namespace CollData

variable {F : FormSheaf 𝕜 X A} {𝒩 : Nerve V} {H : 𝒩.S → Type*}
  [∀ I, NormedAddCommGroup (H I)] [∀ I, NormedSpace 𝕜 (H I)] (C : CollData F 𝒩 H)

/-- `p_𝒦` on `𝖳 = ⊕ 𝒦_I` -/
def pT : (∀ I, C.T I) →ₗ[𝕜] (∀ I, H I) :=
  LinearMap.pi fun I => pK 𝕜 (A (C.Op I)) (H I) ∘ₗ LinearMap.proj I

variable {C} in
/-- `j` on `⊕ 𝖧_I` -/
def jT (j : ∀ I, H I →ₗ[𝕜] C.T I) : (∀ I, H I) →ₗ[𝕜] (∀ I, C.T I) :=
  LinearMap.pi fun I => j I ∘ₗ LinearMap.proj I

variable {C} in
/-- `(-1)^{p(I)} k` on `𝖳 = ⊕ 𝒦_I` -/
def kT (k : ∀ I, Module.End 𝕜 (C.T I)) : Module.End 𝕜 (∀ I, C.T I) :=
  LinearMap.pi fun I => ((-1 : ℤ) ^ 𝒩.idx.rk I) • (k I ∘ₗ LinearMap.proj I)

theorem pT_apply (z : ∀ I, C.T I) (I : 𝒩.S) : C.pT z I = (z I).1 := rfl
variable {C} in
theorem jT_apply (j : ∀ I, H I →ₗ[𝕜] C.T I) (x : ∀ I, H I) (I : 𝒩.S) : jT j x I = j I (x I) := rfl
variable {C} in
theorem kT_apply (k : ∀ I, Module.End 𝕜 (C.T I)) (z : ∀ I, C.T I) (I : 𝒩.S) :
    kT k z I = ((-1 : ℤ) ^ 𝒩.idx.rk I) • k I (z I) := rfl

section Dia

variable {T T' : 𝒩.S → Type*} [∀ a, AddCommGroup (T a)] [∀ a, Module 𝕜 (T a)]
  [∀ a, AddCommGroup (T' a)] [∀ a, Module 𝕜 (T' a)]

/-- a map which acts component by component is diagonal -/
theorem dia_of {f : (∀ a, T a) →ₗ[𝕜] (∀ a, T' a)} (n : PUnit.{1})
    (h : ∀ z b, z b = 0 → f z b = 0) : 𝒩.idx.Dia n f := by
  intro a b hb
  refine ⟨?_, Subsingleton.elim _ _⟩
  by_contra hab
  have hab : b ≠ a := fun e => hab e.symm
  exact hb (LinearMap.ext fun x => by
    rw [cmp_apply, h _ _ (Pi.single_eq_of_ne hab x)]; rfl)

/-- the order of a map which acts component by component -/
theorem hasOrder_of {s : 𝒩.S → ℝ} (hs : ∀ I, 0 < s I) {N : ∀ a, Seminorm 𝕜 (T a)}
    {N' : ∀ a, Seminorm 𝕜 (T' a)} {f : (∀ a, T a) →ₗ[𝕜] (∀ a, T' a)}
    (h : ∀ z b, z b = 0 → f z b = 0) {ϱ : ℤ} {Λ : 𝒩.S → ℝ} (hΛ : ∀ I, 0 ≤ Λ I)
    (hb : ∀ I x, N' I (f (Pi.single I x) I) ≤ Λ I * s I ^ ϱ * N I x) :
    HasOrder 𝒩.idx s N N' ϱ Λ f := by
  have hd := dia_of (𝕜 := 𝕜) 0 h
  refine ⟨fun a b hab => (hd a b hab).1.le, fun a b hab x => ?_⟩
  change N' b (cmp f b a x) ≤ Λ a * s a ^ (ϱ + 𝒩.idx.rk b - 𝒩.idx.rk a : ℤ) * N a x
  by_cases hba : b = a
  · subst hba
    rw [cmp_apply, show (ϱ + 𝒩.idx.rk b - 𝒩.idx.rk b : ℤ) = ϱ by ring]
    exact hb b x
  · rw [cmp_apply, h _ _ (Pi.single_eq_of_ne hba x), map_zero]
    have := hs a; have := hΛ a; have := apply_nonneg (N a) x
    positivity

end Dia

section Contr

variable {j : ∀ I, H I →ₗ[𝕜] C.T I} {k : ∀ I, Module.End 𝕜 (C.T I)} {c : ℝ} {m : ℕ}
  (hk : ∀ I, KContr (C.k I) (j I) (k I) c m)
include hk

/-- the diagonal contraction of `(𝖳, D₀)`, with the signs of Lemma 15.4 (ii) -/
theorem diag_contr : IsContraction C.diaK.D₀ 0 C.pT (jT j) (kT k) ∧
    SideConditions C.pT (jT j) (kT k) := by
  have sq : ∀ I : 𝒩.S, ((-1 : ℤ) ^ 𝒩.idx.rk I) * (-1) ^ 𝒩.idx.rk I = 1 := fun I => by
    rw [← mul_pow]; norm_num
  refine ⟨⟨fun x => funext fun I => ?_, fun z => funext fun I => ?_, fun z => funext fun I => ?_⟩,
    ⟨fun x => funext fun I => ?_, fun z => funext fun I => ?_, fun x => funext fun I => ?_,
      fun z => funext fun I => ?_⟩⟩
  · rw [Diagram.D₀_apply, jT_apply, LinearMap.zero_apply, map_zero]
    have := (hk I).contr.Dj (x I)
    rw [LinearMap.zero_apply, map_zero] at this
    change ((-1 : ℤ) ^ 𝒩.idx.rk I) • (DK 𝕜 (A (C.Op I)) (H I)) (j I (x I)) = 0
    rw [this, smul_zero]
  · rw [pT_apply, Diagram.D₀_apply]
    have := (hk I).contr.pD (z I)
    rw [LinearMap.zero_apply] at this
    change (((-1 : ℤ) ^ 𝒩.idx.rk I) • (DK 𝕜 (A (C.Op I)) (H I)) (z I)).1 = 0
    rw [Prod.smul_fst]
    have this : ((DK 𝕜 (A (C.Op I)) (H I)) (z I)).1 = 0 := this
    rw [this, smul_zero]
  · rw [Pi.sub_apply, jT_apply, pT_apply, Pi.add_apply, Diagram.D₀_apply, kT_apply, kT_apply,
      Diagram.D₀_apply]
    rw [map_zsmul, map_zsmul, smul_smul, smul_smul, sq, one_smul, one_smul]
    exact (hk I).contr.htpy (z I)
  · exact (hk I).side.pj (x I)
  · rw [kT_apply, kT_apply, map_zsmul, (hk I).side.kk]; simp
  · rw [kT_apply, jT_apply, (hk I).side.kj]; simp
  · rw [pT_apply, kT_apply, Prod.smul_fst]
    have := (hk I).side.pk (z I)
    have this : (k I (z I)).1 = 0 := this
    rw [this, smul_zero]; rfl

end Contr

theorem dia_pT : 𝒩.idx.Dia 0 C.pT := dia_of 0 fun z b h => by rw [pT_apply, h]; rfl
variable {C} in
theorem dia_jT (j : ∀ I, H I →ₗ[𝕜] C.T I) : 𝒩.idx.Dia 0 (jT j) :=
  dia_of 0 fun z b h => by rw [jT_apply, h, map_zero]
variable {C} in
theorem dia_kT (k : ∀ I, Module.End 𝕜 (C.T I)) : 𝒩.idx.Dia (-1) (kT k) :=
  dia_of _ fun z b h => by rw [kT_apply, h, map_zero, smul_zero]

/-- The restriction maps `H*(O_I) → H*(O_J)` in cohomology: compatible with the classes of closed
forms. -/
structure CohRes (C : CollData F 𝒩 H) where
  r : ∀ I J, I < J → H I →ₗ[𝕜] H J
  cl : ∀ I J (h : I < J) (u : A (C.Om I)) (hu : (F.cx (C.Om I)).d u = 0),
    (C.P J).clp ⟨F.res (C.nested I J h) u, by rw [LinearMap.mem_ker, ← F.res_d, hu, map_zero]⟩
      = r I J h ((C.P I).clm ⟨u, hu⟩)

/-- `C(𝒩; 𝖧*)` with the restriction maps is a diagram (of complexes with differential `0`) -/
def CohRes.dia {C : CollData F 𝒩 H} (R : CohRes C) : Diagram 𝕜 𝒩 H where
  d _ := 0
  dd _ _ := rfl
  r := R.r
  r_d I J h x := by simp
  r_r I J K h h' x := by
    -- represent `x` by the closed form `j_I x`
    set u := (C.k I).j x with hu
    have hd : (F.cx (C.Om I)).d u = 0 := (C.k I).j_closed x
    have hx : (C.P I).clm ⟨u, hd⟩ = x := (C.k I).j_class x
    set v := F.res (C.nested I J h) u with hv
    have hdv : (F.cx (C.Op J)).d v = 0 := by rw [hv, ← F.res_d, hd, map_zero]
    have h1 := R.cl I J h u hd
    rw [hx] at h1
    set w := F.res (C.hpm J) v with hw
    have hdw : (F.cx (C.Om J)).d w = 0 := by rw [hw, ← F.res_d, hdv, map_zero]
    have h2 : (C.P J).clm ⟨w, hdw⟩ = (C.P J).clp ⟨v, hdv⟩ := by
      rw [← (C.P J).cl_res v hdv]
      congr 1
      exact Subtype.ext (C.P_res J v).symm
    have h3 := R.cl J K h' w hdw
    have h4 := R.cl I K (h.trans h') u hd
    rw [h2, h1] at h3
    rw [hx] at h4
    rw [← h3, ← h4]
    congr 1
    apply Subtype.ext
    change F.res _ (F.res _ (F.res _ u)) = F.res _ u
    rw [F.res_res, F.res_res]

/-- the seminorms of the spaces `𝒦_I` -/
def NT (hs : ∀ I, 0 < C.s I) (I : 𝒩.S) : Seminorm 𝕜 (C.T I) :=
  semiK (F.cx (C.Op I)) (H I) (hs I).le

theorem NT_apply (hs : ∀ I, 0 < C.s I) (I : 𝒩.S) (z : C.T I) :
    C.NT hs I z = nrmK (F.cx (C.Op I)) (C.s I) z := rfl

/-- `r_{JI}` has the norm `≤ 12 C₀⁴ L³`, so `δ` has order `-1` -/
theorem order_δ {C₀ : ℝ} (hC₀ : 1 ≤ C₀) (hs : Comparable C₀ C.s) (hL : Comparable C₀ C.L)
    (hL1 : ∀ I, 1 ≤ C.L I) :
    HasOrder 𝒩.idx C.s (C.NT hs.pos) (C.NT hs.pos) (-1) (fun I => (12 * C₀ ^ 2) * C.L I ^ 3)
      C.diaK.δ := by
  refine ⟨fun a b hab => ((Diagram.str_δ C.diaK) a b hab).1.le, fun I J hIJ z => ?_⟩
  change C.NT hs.pos J (cmp C.diaK.δ J I z)
    ≤ (12 * C₀ ^ 2) * C.L I ^ 3 * C.s I ^ (-1 + 𝒩.idx.rk J - 𝒩.idx.rk I : ℤ) * C.NT hs.pos I z
  rw [Diagram.cmp_δ, LinearMap.smul_apply]
  have hsI := hs.pos I
  have hLI := hL1 I
  have hz : 0 ≤ C.NT hs.pos I z := apply_nonneg _ _
  by_cases h0 : eps I.1 J.1 = 0
  · rw [h0, zero_smul, map_zero]; positivity
  · have hlt : I < J := eps_lt h0
    have hrk := 𝒩.eps_rk h0
    rw [Diagram.rr_of_lt _ hlt, show (-1 + 𝒩.idx.rk J - 𝒩.idx.rk I : ℤ) = 0 by
      rw [hrk]; push_cast; ring, zpow_zero, mul_one]
    have hsign : C.NT hs.pos J (eps I.1 J.1 • C.diaK.r I J hlt z) = C.NT hs.pos J (C.diaK.r I J hlt z) := by
      obtain ⟨a, ha, h1⟩ := eps_ne_zero h0
      rw [← h1, eps_insert ha]
      rcases neg_one_pow_eq_or ℤ (#{b ∈ I.1 | b < a}) with h2 | h2 <;> rw [h2]
      · rw [one_smul]
      · rw [neg_smul, one_smul, map_neg_eq_map]
    rw [hsign]
    set w := (C.k I).S z with hw
    have b1 : (F.cx (C.Om I)).nrm (C.s I) w ≤ 4 * C.L I ^ 2 * C.NT hs.pos I z :=
      (C.k I).S_le hsI.le hLI z
    have b2 : (F.cx (C.Op J)).nrm (C.s J) (F.res (C.nested I J hlt) w)
        ≤ C₀ * (F.cx (C.Om I)).nrm (C.s I) w := by
      unfold FormCx.nrm
      rw [← F.res_d]
      have e1 := F.res_le (C.nested I J hlt) w
      have e2 := F.res_le (C.nested I J hlt) ((F.cx (C.Om I)).d w)
      have e3 : C.s J ≤ C₀ * C.s I := hs.ge I J hlt.le
      have e4 := norm_nonneg w
      have e5 := norm_nonneg ((F.cx (C.Om I)).d w)
      have e6 := (hs.pos J).le
      calc _ ≤ ‖w‖ + (C₀ * C.s I) * ‖(F.cx (C.Om I)).d w‖ := by gcongr
        _ ≤ C₀ * ‖w‖ + (C₀ * C.s I) * ‖(F.cx (C.Om I)).d w‖ := by
            gcongr; exact le_mul_of_one_le_left e4 hC₀
        _ = _ := by ring
    have b3 : C.NT hs.pos J (C.diaK.r I J hlt z)
        ≤ 3 * C.L J * (F.cx (C.Op J)).nrm (C.s J) (F.res (C.nested I J hlt) w) :=
      (C.k J).R_le (hs.pos J).le (hL1 J) _
    have b4 : C.L J ≤ C₀ * C.L I := hL.ge I J hlt.le
    have n1 : 0 ≤ (F.cx (C.Om I)).nrm (C.s I) w := nrm_nonneg _ hsI.le _
    have hC0 : 0 ≤ C₀ := by linarith
    have hLJ := hL1 J
    calc _ ≤ 3 * C.L J * (F.cx (C.Op J)).nrm (C.s J) (F.res (C.nested I J hlt) w) := b3
      _ ≤ 3 * (C₀ * C.L I) * (C₀ * (4 * C.L I ^ 2 * C.NT hs.pos I z)) := by
          have : C₀ * (F.cx (C.Om I)).nrm (C.s I) w ≤ C₀ * (4 * C.L I ^ 2 * C.NT hs.pos I z) := by
            gcongr
          have n2 : 0 ≤ (F.cx (C.Op J)).nrm (C.s J) (F.res (C.nested I J hlt) w) :=
            nrm_nonneg _ (hs.pos J).le _
          gcongr
          exact b2.trans this
      _ = _ := by ring

variable {j : ∀ I, H I →ₗ[𝕜] C.T I} {k : ∀ I, Module.End 𝕜 (C.T I)} {c : ℝ} {m : ℕ}

/-- `𝖯, 𝖩, 𝖪, D_𝖤` of Lemma 15.4 (ii) -/
noncomputable def PP (k : ∀ I, Module.End 𝕜 (C.T I)) : (∀ I, C.T I) →ₗ[𝕜] (∀ I, H I) :=
  pertP C.pT (kT k) C.diaK.δ
@[inherit_doc PP]
noncomputable def JJ (j : ∀ I, H I →ₗ[𝕜] C.T I) (k : ∀ I, Module.End 𝕜 (C.T I)) :
    (∀ I, H I) →ₗ[𝕜] (∀ I, C.T I) := pertJ (jT j) (kT k) C.diaK.δ
@[inherit_doc PP]
noncomputable def KK (k : ∀ I, Module.End 𝕜 (C.T I)) : Module.End 𝕜 (∀ I, C.T I) :=
  pertK (kT k) C.diaK.δ
@[inherit_doc PP]
noncomputable def DE (j : ∀ I, H I →ₗ[𝕜] C.T I) (k : ∀ I, Module.End 𝕜 (C.T I)) :
    Module.End 𝕜 (∀ I, H I) := pertD C.pT (jT j) (kT k) C.diaK.δ
/-- `μ_i` of Lemma 15.4 (ii) -/
noncomputable def mu (j : ∀ I, H I →ₗ[𝕜] C.T I) (k : ∀ I, Module.End 𝕜 (C.T I)) (i : ℕ) :
    Module.End 𝕜 (∀ I, H I) := pertMu C.pT (jT j) (kT k) C.diaK.δ i

/-- `μ₁ = δ`, formed with the restriction maps in cohomology -/
theorem mu_one (hk : ∀ I, KContr (C.k I) (j I) (k I) c m) (R : CohRes C) :
    C.mu j k 1 = R.dia.δ := by
  refine LinearMap.ext fun x => funext fun J => ?_
  have h1 : C.mu j k 1 x J = (C.diaK.δ (jT j x) J).1 := by
    simp [mu, pertMu, pT_apply]
  rw [h1, Diagram.δ_apply, Diagram.δ_apply]
  change pK 𝕜 (A (C.Op J)) (H J) (∑ I, _) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [map_zsmul]
  by_cases h0 : eps I.1 J.1 = 0
  · rw [h0, zero_smul, zero_smul]
  · have hlt : I < J := eps_lt h0
    rw [Diagram.rr_of_lt _ hlt, Diagram.rr_of_lt _ hlt, jT_apply]
    congr 1
    have hcl : (F.cx (C.Om I)).d ((C.k I).S (j I (x I))) = 0 := by
      rw [(C.k I).S_chain, (hk I).contr.Dj]; simp
    change (C.k J).p (F.res _ ((C.k I).S (j I (x I)))) = R.r I J hlt (x I)
    have hcl' : (F.cx (C.Op J)).d (F.res (C.nested I J hlt) ((C.k I).S (j I (x I)))) = 0 := by
      rw [← F.res_d, hcl, map_zero]
    rw [(C.k J).p_closed hcl', R.cl I J hlt _ hcl, (hk I).cls]

/-- the constant and the exponent of the losses in Lemma 15.4 (ii); they depend only on the constant
`C₀` in (15.5), the bound `n` for the number of simplices `J ⊃ I`, the bound `K` for `p(I)`, and the
constants `c`, `m` of the contractions. -/
noncomputable def cColl (C₀ : ℝ) (n K : ℕ) (c : ℝ) (m : ℕ) : ℝ :=
  cPert C₀ n K (12 * C₀ ^ 2 + c + 1) (m + 3)
@[inherit_doc cColl]
def mColl (K m : ℕ) : ℕ := mPert K (m + 3)

/-- **Lemma 15.4 (ii).** -/
theorem collation_ii (hk : ∀ I, KContr (C.k I) (j I) (k I) c m) (R : CohRes C) (hc : 0 ≤ c)
    {C₀ : ℝ} (hC₀ : 1 ≤ C₀) (hs : Comparable C₀ C.s) (hL : Comparable C₀ C.L)
    (hL1 : ∀ I, 1 ≤ C.L I) {n K : ℕ} (hn : ∀ I : 𝒩.S, Nat.card {J : 𝒩.S // I ≤ J} ≤ n)
    (hK : ∀ I, 𝒩.idx.rk I ≤ K) :
    -- the identities of Lemma 15.2
    IsContraction C.diaK.D (C.DE j k) (C.PP k) (C.JJ j k) (C.KK k) ∧
    SideConditions (C.PP k) (C.JJ j k) (C.KK k) ∧
    C.DE j k * C.DE j k = 0 ∧
    -- the maps are local, `D_𝖤` is `0` on the diagonal
    𝒩.idx.Loc 0 (C.PP k) ∧ 𝒩.idx.Loc 0 (C.JJ j k) ∧ 𝒩.idx.Loc (-1) (C.KK k) ∧
    𝒩.idx.Str 1 (C.DE j k) ∧
    -- `D_𝖤 = δ + μ₂ + μ₃ + …`, `μ_i` raises `p(I)` by `i`
    C.DE j k = R.dia.δ + ∑ i ∈ Finset.Icc 2 (K + 1), C.mu j k i ∧
    (∀ i, 1 ≤ i → ∀ I J, cmp (C.mu j k i) J I ≠ 0 → 𝒩.idx.rk J = 𝒩.idx.rk I + i) ∧
    -- orders and losses
    HasOrder 𝒩.idx C.s (C.NT hs.pos) (fun I => normSeminorm 𝕜 (H I)) 0
      (fun I => cColl C₀ n K c m * C.L I ^ mColl K m) (C.PP k) ∧
    HasOrder 𝒩.idx C.s (fun I => normSeminorm 𝕜 (H I)) (C.NT hs.pos) 0
      (fun I => cColl C₀ n K c m * C.L I ^ mColl K m) (C.JJ j k) ∧
    HasOrder 𝒩.idx C.s (C.NT hs.pos) (C.NT hs.pos) 1
      (fun I => cColl C₀ n K c m * C.L I ^ mColl K m) (C.KK k) ∧
    HasOrder 𝒩.idx C.s (fun I => normSeminorm 𝕜 (H I)) (fun I => normSeminorm 𝕜 (H I)) (-1)
      (fun I => cColl C₀ n K c m * C.L I ^ mColl K m) (C.DE j k) := by
  classical
  obtain ⟨h1, h2⟩ := C.diag_contr hk
  have hpl := perturb_local (X := 𝒩.idx) C.diaK.loc_D C.diaK.D_D C.dia_pT (dia_jT j) (dia_kT k)
    (by rw [Diagram.diag_D]; exact h1) h2
  rw [Diagram.D_sub_diag] at hpl
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := hpl
  have hnil : (kT k * C.diaK.δ) ^ (K + 1) = 0 := by
    have s1 : 𝒩.idx.Str 0 (kT k * C.diaK.δ) :=
      (dia_kT k).loc.comp_str' C.diaK.str_δ (Subsingleton.elim _ _)
    exact s1.pow_eq_zero fun I => Nat.lt_succ_of_le (hK I)
  have hcard : ∀ a : 𝒩.S, #{b | 𝒩.idx.sx a ≤ 𝒩.idx.sx b} ≤ n := by
    intro a
    refine le_trans (le_of_eq ?_) (hn a)
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]; rfl
  have hc' : c ≤ 12 * C₀ ^ 2 + c + 1 := by nlinarith [sq_nonneg C₀]
  have hc0 : 0 ≤ 12 * C₀ ^ 2 + c + 1 := by positivity
  have hδ := (C.order_δ hC₀ hs hL hL1).mono_pow hs.pos hL1 hc0
    (show 12 * C₀ ^ 2 ≤ 12 * C₀ ^ 2 + c + 1 by linarith) (show 3 ≤ m + 3 by omega)
  have hkO : HasOrder 𝒩.idx C.s (C.NT hs.pos) (C.NT hs.pos) 1 (fun I => c * C.L I ^ m) (kT k) := by
    refine hasOrder_of hs.pos (fun z b h => by rw [kT_apply, h, map_zero, smul_zero])
      (fun I => by have := hL.pos I; positivity) fun I x => ?_
    rw [kT_apply, Pi.single_eq_same, zpow_one]
    have hsg : C.NT hs.pos I (((-1 : ℤ) ^ 𝒩.idx.rk I) • k I x) = C.NT hs.pos I (k I x) := by
      rcases neg_one_pow_eq_or ℤ (𝒩.idx.rk I) with h | h <;> rw [h]
      · rw [one_smul]
      · rw [neg_smul, one_smul, map_neg_eq_map]
    rw [hsg]
    exact (hk I).k_le x
  have hpO : HasOrder 𝒩.idx C.s (C.NT hs.pos) (fun I => normSeminorm 𝕜 (H I)) 0
      (fun I => 1 * C.L I ^ 0) C.pT := by
    refine hasOrder_of hs.pos (fun z b h => by rw [pT_apply, h]; rfl) (fun I => by positivity)
      fun I x => ?_
    rw [pT_apply, Pi.single_eq_same, zpow_zero, pow_zero, one_mul, one_mul, one_mul]
    change ‖x.1‖ ≤ nrmK _ _ x
    have b1 := nrm_nonneg (F.cx (C.Op I)) (hs.pos I).le x.2.1
    have b2 := mul_nonneg (hs.pos I).le (nrm_nonneg (F.cx (C.Op I)) (hs.pos I).le x.2.2)
    unfold nrmK; linarith
  have hjO : HasOrder 𝒩.idx C.s (fun I => normSeminorm 𝕜 (H I)) (C.NT hs.pos) 0
      (fun I => c * C.L I ^ m) (jT j) := by
    refine hasOrder_of hs.pos (fun z b h => by rw [jT_apply, h, map_zero])
      (fun I => by have := hL.pos I; positivity) fun I x => ?_
    rw [jT_apply, Pi.single_eq_same, zpow_zero, mul_one]
    exact (hk I).j_le x
  obtain ⟨o1, o2, o3, o4⟩ := perturb_orders (X := 𝒩.idx) hC₀ hs hL hL1
    (fun a => by convert hcard a) hK hc0
    C.diaK.str_δ (dia_kT k) hδ
    (hkO.mono_pow hs.pos hL1 hc0 hc' (show m ≤ m + 3 by omega))
    (hpO.mono_pow hs.pos hL1 hc0 (by nlinarith [sq_nonneg C₀]) (show 0 ≤ m + 3 by omega))
    (hjO.mono_pow hs.pos hL1 hc0 hc' (show m ≤ m + 3 by omega))
  refine ⟨a1, a2, a3, a4, a5, a6, a7, ?_, ?_, o1, o2, o3, o4⟩
  · have h := pertD_eq_sum C.pT (jT j) hnil
    change C.DE j k = _ at h
    rw [h, ← C.mu_one hk R]
    have : Finset.Icc 1 (K + 1) = insert 1 (Finset.Icc 2 (K + 1)) := by
      ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [this, Finset.sum_insert (by simp)]; rfl
  · intro i hi I J h
    refine pertMu_raises_exact (rk := 𝒩.idx.rk) (fun I J h => ?_) (fun a b h => ?_) (fun a b h => ?_)
      (fun a b h => ?_) hi I J h
    · exact 𝒩.eps_rk fun h0 => h (by rw [Diagram.cmp_δ, h0, zero_smul])
    · exact congrArg _ (dia_kT k a b h).1.symm
    · exact congrArg _ (C.dia_pT a b h).1.symm
    · exact congrArg _ (dia_jT j a b h).1.symm

end CollData

end LeanCore
