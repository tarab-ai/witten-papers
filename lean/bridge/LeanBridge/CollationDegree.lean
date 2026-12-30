/-
Context (true and complete): pure mathematics (complexes of L² forms on Riemannian manifolds, in
Lean 4). Nothing here concerns cryptography or security.

Claim 4.13 (Theorem 19.1 of the paper on Hausel's conjecture in odd degree, `note-hausel-all`), the
degrees in Section 15: **if the contractions in Lemma 15.4 (collation) are homogeneous, of the
degrees `0`, `0`, `-1`, then so are the maps `𝖯`, `𝖩`, `𝖪`, `D_𝖤` of Lemma 15.4 (ii), of the
degrees `0`, `0`, `-1`, `1`, and the maps `p̂`, `ĵ`, `k̂` of Lemma 15.5 (composition), of the
degrees `0`, `0`, `-1`.**

The grading of `⨁ T_I` is `LinearMap.piGrading`: an element of `T_I` of degree `q` counts in the
degree `q + p(I)`.

* `FormGrading`: a grading of the spaces `𝒜(O)` for which `d`, the restriction, `ρ u`, `dρ ∧ u` have
  the degrees `1, 0, 0, 1`, and which is local.
* `formGrading`: the grading of the `L²` forms by their degree is one.
* `PairDegrees`: the degrees of the maps of a contraction of a pair.
* `CollDegrees`, `CollationData.collDegrees`: the data of Lemma 15.4 are homogeneous.
* `CollDegrees.PP`, `JJ`, `KK`, `DE`, `pHat`, `jHat`, `kHat`: the result.
* `gradK_changeJ`, `gradK_changeK`: the contraction of `𝒦_I` changed by (15.3) is homogeneous.
-/
import LeanBridge.Collation
import Geomlib.Sheaves.LocalMap

open Set Filter MeasureTheory Module Bundle TopologicalSpace LinearMap
open scoped Manifold Topology ENNReal

local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace LeanBridge

namespace Collation

open LeanCore LeanCore.PairContraction

section Abstract

variable {𝕜 : Type*} [NormedField 𝕜] {X : Type*} [TopologicalSpace X]
  {A : Opens X → Type*} [∀ O, SeminormedAddCommGroup (A O)] [∀ O, NormedSpace 𝕜 (A O)]

/-- **A grading of the spaces `𝒜(O)`**: `d`, the restriction, `u ↦ ρ u` and `u ↦ dρ ∧ u` have the
degrees `1, 0, 0, 1`, and it can be tested on a finite open cover whether a form has the degree `n`.
The grading by the degree of forms is one, `formGrading`. -/
structure FormGrading (F : FormSheaf 𝕜 X A) (𝒜 : ∀ O, ℤ → Submodule 𝕜 (A O)) : Prop where
  d : ∀ O, HasDegree (𝒜 O) (𝒜 O) 1 (F.cx O).d
  res : ∀ {O O' : Opens X} (h : O' ≤ O), HasDegree (𝒜 O) (𝒜 O') 0 (F.res h)
  mul : ∀ O ρ, HasDegree (𝒜 O) (𝒜 O) 0 (F.mul O ρ)
  wdg : ∀ O ρ, HasDegree (𝒜 O) (𝒜 O) 1 (F.wdg O ρ)
  loc : ∀ (O : Opens X) (S : Set (Opens X)) (_ : S.Finite) (hS : ∀ B ∈ S, B ≤ O)
    (_ : ∀ x ∈ O, ∃ B ∈ S, x ∈ B) (n : ℤ) (u : A O),
    (∀ B (hB : B ∈ S), F.res (hS B hB) u ∈ 𝒜 B n) → u ∈ 𝒜 O n

/-! ### Inverses of `1 + x` -/

variable {T : Type*} [AddCommGroup T] [Module 𝕜 T] {𝒯 : ℤ → Submodule 𝕜 T}

/-- `(1 + k δ)⁻¹` has the degree `0`. -/
theorem HasDegree.invX {k δ : Module.End 𝕜 T} (hk : HasDegree 𝒯 𝒯 (-1) k)
    (hδ : HasDegree 𝒯 𝒯 1 δ) (hn : IsNilpotent (k * δ)) : HasDegree 𝒯 𝒯 0 (invX k δ) := by
  obtain ⟨n, hn⟩ := hn
  rw [invX_eq_sum hn]
  exact HasDegree.sum fun i _ => (hk.mul hδ (add_neg_cancel 1)).neg.pow_zero i

/-- `(1 + δ k)⁻¹` has the degree `0`. -/
theorem HasDegree.invX' {k δ : Module.End 𝕜 T} (hk : HasDegree 𝒯 𝒯 (-1) k)
    (hδ : HasDegree 𝒯 𝒯 1 δ) (hn : IsNilpotent (δ * k)) : HasDegree 𝒯 𝒯 0 (invX' k δ) := by
  obtain ⟨n, hn⟩ := hn
  change HasDegree 𝒯 𝒯 0 (LeanCore.invX δ k)
  rw [invX_eq_sum hn]
  exact HasDegree.sum fun i _ => (hδ.mul hk (neg_add_cancel 1)).neg.pow_zero i

/-! ### The space `𝒦` of a pair -/

section Pair

variable {Ap Am H : Type*} [SeminormedAddCommGroup Ap] [NormedSpace 𝕜 Ap]
  [SeminormedAddCommGroup Am] [NormedSpace 𝕜 Am] [NormedAddCommGroup H] [NormedSpace 𝕜 H]
  (𝒜p : ℤ → Submodule 𝕜 Ap) (𝒜m : ℤ → Submodule 𝕜 Am) (ℋ : ℤ → Submodule 𝕜 H)

/-- The grading of `𝒦 = 𝖧 ⊕ 𝒜(O₊) ⊕ 𝒜(O₊)`; the last summand is shifted by one degree. -/
def gradK (n : ℤ) : Submodule 𝕜 (H × (Ap × Ap)) := (ℋ n).prod ((𝒜p n).prod (𝒜p (n + 1)))

variable {𝒜p 𝒜m ℋ}

theorem mem_gradK {n : ℤ} {z : H × (Ap × Ap)} :
    z ∈ gradK 𝒜p ℋ n ↔ z.1 ∈ ℋ n ∧ z.2.1 ∈ 𝒜p n ∧ z.2.2 ∈ 𝒜p (n + 1) := Iff.rfl

theorem gradK_D : HasDegree (gradK 𝒜p ℋ) (gradK 𝒜p ℋ) 1 (DK 𝕜 Ap H) :=
  fun _ _ hz => ⟨zero_mem _, hz.2.2, zero_mem _⟩

theorem gradK_p : HasDegree (gradK 𝒜p ℋ) ℋ 0 (pK 𝕜 Ap H) :=
  fun n _ hz => by rw [add_zero]; exact hz.1

theorem gradK_j : HasDegree ℋ (gradK 𝒜p ℋ) 0 (jK 𝕜 Ap H) :=
  fun n _ hx => by rw [add_zero]; exact ⟨hx, zero_mem _, zero_mem _⟩

theorem gradK_k : HasDegree (gradK 𝒜p ℋ) (gradK 𝒜p ℋ) (-1) (kK 𝕜 Ap H) :=
  fun n _ hz => ⟨zero_mem _, zero_mem _, by rw [neg_add_cancel_right]; exact hz.2.1⟩

variable {Xp : FormCx 𝕜 Ap} {Xm : FormCx 𝕜 Am} {P : Pair Xp Xm H} {s L : ℝ}

variable (𝒜p 𝒜m ℋ) in
/-- The maps `p`, `j`, `k` of a contraction have the degrees `0`, `0`, `-1`. -/
structure PairDegrees (c : PairContraction P s L) : Prop where
  p : HasDegree 𝒜p ℋ 0 c.p
  j : HasDegree ℋ 𝒜m 0 c.j
  k : HasDegree 𝒜p 𝒜m (-1) c.k

variable {c : PairContraction P s L} (hc : PairDegrees 𝒜p 𝒜m ℋ c)
include hc

theorem PairDegrees.R (hd : HasDegree 𝒜p 𝒜p 1 Xp.d) : HasDegree 𝒜p (gradK 𝒜p ℋ) 0 c.R :=
  fun n u hu => ⟨hc.p n u hu, by rw [add_zero]; exact hu, by rw [add_zero]; exact hd n u hu⟩

theorem PairDegrees.S (hd : HasDegree 𝒜m 𝒜m 1 Xm.d) : HasDegree (gradK 𝒜p ℋ) 𝒜m 0 c.S := by
  rintro n ⟨x, u, v⟩ ⟨hx, hu, hv⟩
  refine add_mem (hc.j n x hx) (add_mem ?_ ?_)
  · have h := hd _ _ (hc.k n u hu)
    rwa [neg_add_cancel_right, ← add_zero n] at h
  · have h := hc.k _ v hv
    rwa [add_neg_cancel_right, ← add_zero n] at h

/-- The map `j_new` of (15.3) has the degree `0`. -/
theorem gradK_changeJ (hd : HasDegree 𝒜p 𝒜p 1 Xp.d) {q' : Module.End 𝕜 H} (hq : HasDegree ℋ ℋ 0 q')
    {j' : H →ₗ[𝕜] Ap} (hj : HasDegree ℋ 𝒜p 0 (j' ∘ₗ q')) :
    HasDegree ℋ (gradK 𝒜p ℋ) 0 (jK 𝕜 Ap H ∘ₗ (LinearMap.id - q') + c.R ∘ₗ j' ∘ₗ q') :=
  (gradK_j.comp' (HasDegree.id.sub hq) (add_zero 0)).add ((hc.R hd).comp' hj (add_zero 0))

/-- The map `k_new` of (15.3) has the degree `-1`. -/
theorem gradK_changeK (hd : HasDegree 𝒜p 𝒜p 1 Xp.d) {q' : Module.End 𝕜 H}
    {j' : H →ₗ[𝕜] Ap} (hj : HasDegree ℋ 𝒜p 0 (j' ∘ₗ q')) :
    HasDegree (gradK 𝒜p ℋ) (gradK 𝒜p ℋ) (-1)
      (kK 𝕜 Ap H ∘ₗ (LinearMap.id - c.R ∘ₗ j' ∘ₗ q' ∘ₗ pK 𝕜 Ap H)) :=
  gradK_k.comp' (HasDegree.id.sub ((hc.R hd).comp' (hj.comp' gradK_p (add_zero 0)) (add_zero 0)))
    (zero_add _)

end Pair

/-! ### The gluing map -/

variable {V : Type*} [Fintype V] [LinearOrder V] {F : FormSheaf 𝕜 X A} {𝒩 : Nerve V}
  {𝒜 : ∀ O, ℤ → Submodule 𝕜 (A O)}

/-- `p(I) = |I| - 1` as an integer. -/
def rkZ (𝒩 : Nerve V) (I : 𝒩.S) : ℤ := 𝒩.idx.rk I

theorem rkZ_of_eps {I J : 𝒩.S} (h : eps I.1 J.1 ≠ 0) : rkZ 𝒩 J = rkZ 𝒩 I + 1 := by
  rw [rkZ, rkZ, 𝒩.eps_rk h, Nat.cast_add, Nat.cast_one]

namespace FormGrading

variable (hF : FormGrading F 𝒜) (C : CoverData F 𝒩)
include hF

theorem wE (B : Opens X) : ∀ l : List V, ∀ n, ∀ u ∈ 𝒜 B n,
    LeanCore.wE (fun a => F.wdg B (C.ρ a)) l u ∈ 𝒜 B (n + l.length)
  | [], n, u, hu => by simpa [LeanCore.wE] using hu
  | b :: l, n, u, hu => by
    have h := hF.wdg B (C.ρ b) _ _ (wE B l n u hu)
    rwa [add_assoc] at h

theorem wU (B : Opens X) : ∀ l : List V, ∀ n, ∀ u ∈ 𝒜 B n,
    LeanCore.wU (fun a => F.mul B (C.ρ a)) (fun a => F.wdg B (C.ρ a)) l u ∈
      𝒜 B (n + (l.length - 1))
  | [], n, u, hu => zero_mem _
  | b :: l, n, u, hu => by
    have h1 := hF.mul B (C.ρ b) _ _ (hF.wE C B l n u hu)
    have h2 := hF.wdg B (C.ρ b) _ _ (wU B l n u hu)
    have e : n + (((b :: l).length : ℤ) - 1) = n + l.length := by simp
    rw [e]
    rw [add_zero] at h1
    rw [add_assoc, sub_add_cancel] at h2
    exact sub_mem h1 h2

/-- **The gluing map** `(c_I) ↦ Σ_I p(I)! W_I ∧ c_I` of (15.10) has the degree `0`. -/
theorem S : HasDegree (piGrading (rkZ 𝒩) fun I => 𝒜 (C.Om I)) (𝒜 C.Y) 0 C.S := by
  intro n c hc
  rw [mem_piGrading_iff] at hc
  rw [add_zero]
  refine hF.loc C.Y (Set.range C.cov) (Set.finite_range _)
    (by rintro _ ⟨K, rfl⟩; exact (C.good_cov K).le)
    (fun x hx => ⟨_, ⟨_, rfl⟩, C.mem_cov_Ix hx⟩) n _ ?_
  rintro _ ⟨K, rfl⟩
  rw [C.res_S c (C.good_cov K)]
  refine Submodule.sum_mem _ fun I _ => nsmul_mem ?_ _
  have h1 : C.xB (C.cov K) c I ∈ 𝒜 (C.cov K) (n - rkZ 𝒩 I) := by
    unfold CoverData.xB
    split_ifs with h
    · have h2 := hF.res h _ _ (hc I)
      rwa [add_zero] at h2
    · exact zero_mem _
  have h2 := hF.wU C (C.cov K) (I.1.sort (· ≤ ·)) _ _ h1
  have h3 : (((I.1.sort (· ≤ ·)).length : ℤ) - 1) = rkZ 𝒩 I := by
    have h4 : 0 < I.1.card := Finset.card_pos.2 (𝒩.ne I.1 I.2)
    have h5 : 𝒩.idx.rk I = I.1.card - 1 := rfl
    rw [Finset.length_sort, rkZ, h5]
    omega
  rwa [h3, sub_add_cancel] at h2

end FormGrading

/-! ### Lemma 15.4 (ii) and Lemma 15.5 -/

variable {H : 𝒩.S → Type*} [∀ I, NormedAddCommGroup (H I)] [∀ I, NormedSpace 𝕜 (H I)]
  {C : CollData F 𝒩 H} {ℋ : ∀ I, ℤ → Submodule 𝕜 (H I)}

variable (C 𝒜 ℋ) in
/-- The gradings of `⨁ 𝒦_I` and of `𝖤 = ⨁ 𝖧_I`. -/
def gradT : ℤ → Submodule 𝕜 (∀ I, C.T I) :=
  piGrading (rkZ 𝒩) fun I => gradK (𝒜 (C.Op I)) (ℋ I)

variable (𝒩 ℋ) in
@[inherit_doc gradT]
def gradE : ℤ → Submodule 𝕜 (∀ I, H I) := piGrading (rkZ 𝒩) ℋ

theorem mem_gradT {n : ℤ} {z : ∀ I, C.T I} :
    z ∈ gradT 𝒜 C ℋ n ↔ ∀ I, z I ∈ gradK (𝒜 (C.Op I)) (ℋ I) (n - rkZ 𝒩 I) := mem_piGrading_iff

theorem mem_gradE {n : ℤ} {x : ∀ I, H I} : x ∈ gradE 𝒩 ℋ n ↔ ∀ I, x I ∈ ℋ I (n - rkZ 𝒩 I) :=
  mem_piGrading_iff

variable (C 𝒜 ℋ) in
/-- The data of Lemma 15.4 are homogeneous: all contractions have the degrees `0`, `0`, `-1`. -/
structure CollDegrees : Prop where
  form : FormGrading F 𝒜
  pair : ∀ I, PairDegrees (𝒜 (C.Op I)) (𝒜 (C.Om I)) (ℋ I) (C.k I)

namespace CollDegrees

variable (h : CollDegrees 𝒜 C ℋ)
include h

/-- `δ` has the degree `1`. -/
theorem δ : HasDegree (gradT 𝒜 C ℋ) (gradT 𝒜 C ℋ) 1 C.diaK.δ := by
  intro n z hz
  rw [mem_gradT] at hz ⊢
  intro J
  rw [Diagram.δ_apply]
  refine Submodule.sum_mem _ fun I _ => ?_
  by_cases h0 : eps I.1 J.1 = 0
  · rw [h0, zero_smul]; exact zero_mem _
  · refine zsmul_mem ?_ _
    rw [Diagram.rr_of_lt _ (eps_lt h0), rkZ_of_eps h0, add_sub_add_right_eq_sub]
    have h1 := (h.pair J).R (h.form.d _) _ _ (h.form.res (C.nested I J (eps_lt h0)) _ _
      ((h.pair I).S (h.form.d _) _ _ (hz I)))
    rw [add_zero, add_zero, add_zero] at h1
    exact h1

omit h in
theorem pT : HasDegree (gradT 𝒜 C ℋ) (gradE 𝒩 ℋ) 0 C.pT := by
  intro n z hz
  rw [add_zero, mem_gradE]
  exact fun I => (mem_gradT.1 hz I).1

variable {j : ∀ I, H I →ₗ[𝕜] C.T I} {k : ∀ I, Module.End 𝕜 (C.T I)}
  (hj : ∀ I, HasDegree (ℋ I) (gradK (𝒜 (C.Op I)) (ℋ I)) 0 (j I))
  (hk : ∀ I, HasDegree (gradK (𝒜 (C.Op I)) (ℋ I)) (gradK (𝒜 (C.Op I)) (ℋ I)) (-1) (k I))

omit h in
include hj in
theorem jT : HasDegree (gradE 𝒩 ℋ) (gradT 𝒜 C ℋ) 0 (CollData.jT j) := by
  intro n x hx
  rw [add_zero, mem_gradT]
  intro I
  have h1 := hj I _ _ (mem_gradE.1 hx I)
  rwa [add_zero] at h1

omit h in
include hk in
theorem kT : HasDegree (gradT 𝒜 C ℋ) (gradT 𝒜 C ℋ) (-1) (CollData.kT k) := by
  intro n x hx
  rw [mem_gradT]
  intro I
  rw [CollData.kT_apply, add_sub_right_comm]
  exact zsmul_mem (hk I _ _ (mem_gradT.1 hx I)) _

omit h in
theorem isNilpotent (k : ∀ I, Module.End 𝕜 (C.T I)) :
    IsNilpotent (CollData.kT k * C.diaK.δ) := by
  classical
  have s1 : 𝒩.idx.Str 0 (CollData.kT k * C.diaK.δ) :=
    (CollData.dia_kT k).loc.comp_str' C.diaK.str_δ (Subsingleton.elim _ _)
  exact s1.isNilpotent

include hk in
/-- `𝖯` has the degree `0`. -/
theorem PP : HasDegree (gradT 𝒜 C ℋ) (gradE 𝒩 ℋ) 0 (C.PP k) :=
  pT.comp' (HasDegree.invX' (kT hk) h.δ (nilpotent_swap (isNilpotent k))) (add_zero 0)

include hj hk in
/-- `𝖩` has the degree `0`. -/
theorem JJ : HasDegree (gradE 𝒩 ℋ) (gradT 𝒜 C ℋ) 0 (C.JJ j k) :=
  (HasDegree.invX (kT hk) h.δ (isNilpotent k)).comp' (jT hj) (add_zero 0)

include hk in
/-- `𝖪` has the degree `-1`. -/
theorem KK : HasDegree (gradT 𝒜 C ℋ) (gradT 𝒜 C ℋ) (-1) (C.KK k) :=
  (HasDegree.invX (kT hk) h.δ (isNilpotent k)).mul (kT hk) (add_zero _)

include hj hk in
/-- `D_𝖤` has the degree `1`. -/
theorem DE : HasDegree (gradE 𝒩 ℋ) (gradE 𝒩 ℋ) 1 (C.DE j k) :=
  pT.comp' ((h.δ.mul (HasDegree.invX (kT hk) h.δ (isNilpotent k)) (zero_add 1)).comp' (jT hj)
    (zero_add 1)) (add_zero 1)

/-- `𝖱_Y` has the degree `0`. -/
theorem RY : HasDegree (𝒜 C.Yp) (gradT 𝒜 C ℋ) 0 C.RY := by
  intro n u hu
  rw [add_zero, mem_gradT]
  intro I
  by_cases h0 : 𝒩.idx.rk I = 0
  · rw [C.RY_zero h0, rkZ, h0, Nat.cast_zero, sub_zero]
    simpa only [add_zero] using (h.pair I).R (h.form.d _) _ _ (h.form.res (C.Op_le I) _ _ hu)
  · rw [C.RY_pos h0]; exact zero_mem _

/-- `𝖲_Y` has the degree `0`. -/
theorem SY : HasDegree (gradT 𝒜 C ℋ) (𝒜 C.Y) 0 C.SY := by
  refine (h.form.S C.toCoverData).comp' (a := 0) (fun n z hz => ?_) (add_zero 0)
  rw [add_zero, mem_piGrading_iff]
  intro I
  have h1 := (h.pair I).S (h.form.d _) _ _ (mem_gradT.1 hz I)
  rwa [add_zero] at h1

/-! **Lemma 15.5.** -/

variable {H₁ : Type*} [AddCommGroup H₁] [Module 𝕜 H₁] {ℋ₁ : ℤ → Submodule 𝕜 H₁}

include hk in
/-- `p̂ = p₁ 𝖯 𝖱_Y` has the degree `0`. -/
theorem pHat {p₁ : (∀ I, H I) →ₗ[𝕜] H₁} (h₁ : HasDegree (gradE 𝒩 ℋ) ℋ₁ 0 p₁) :
    HasDegree (𝒜 C.Yp) ℋ₁ 0 (C.pHat k p₁) :=
  h₁.comp' ((h.PP hk).comp' h.RY (add_zero 0)) (add_zero 0)

include hj hk in
/-- `ĵ = 𝖲_Y 𝖩 j₁` has the degree `0`. -/
theorem jHat {j₁ : H₁ →ₗ[𝕜] (∀ I, H I)} (h₁ : HasDegree ℋ₁ (gradE 𝒩 ℋ) 0 j₁) :
    HasDegree ℋ₁ (𝒜 C.Y) 0 (C.jHat j k j₁) :=
  h.SY.comp' ((h.JJ hj hk).comp' h₁ (add_zero 0)) (add_zero 0)

include hj hk in
/-- `k̂ = 𝖲_Y (𝖪 + 𝖩 k₁ 𝖯) 𝖱_Y` has the degree `-1`. -/
theorem kHat {k₁ : Module.End 𝕜 (∀ I, H I)}
    (h₁ : HasDegree (gradE 𝒩 ℋ) (gradE 𝒩 ℋ) (-1) k₁) :
    HasDegree (𝒜 C.Yp) (𝒜 C.Y) (-1) (C.kHat j k k₁) :=
  h.SY.comp' (((h.KK hk).add ((h.JJ hj hk).comp' (h₁.comp' (h.PP hk) (zero_add _))
    (add_zero _))).comp' h.RY (zero_add _)) (add_zero _)

end CollDegrees

end Abstract

/-! ### The `L²` forms -/

section Forms

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [MeasurableSpace M] [BorelSpace M]
  [IsManifold I ∞ M] [BoundarylessManifold I M] [SecondCountableTopology M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
  (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  (𝕜 : Type*) [RCLike 𝕜] [InnerProductSpace 𝕜 F] [IsScalarTower ℝ 𝕜 F]

/-- The forms of degree `l` in `𝒜(O)`: the components of the other degrees are `0`. -/
def formsOfDegree (O : Opens M) (l : ℤ) : Submodule 𝕜 (aForms I F 𝕜 O) where
  carrier := {u | ∀ m : Fin (finrank ℝ E + 1), (m : ℤ) ≠ l → u.1 m = 0}
  zero_mem' _ _ := rfl
  add_mem' hu hv m hm := (congrArg₂ _ (hu m hm) (hv m hm)).trans (add_zero _)
  smul_mem' c _ hu m hm := (congrArg _ (hu m hm)).trans (smul_zero c)

/-- **The grading of the `L²` forms by their degree.** -/
theorem formGrading : FormGrading (formSheaf (M := M) I F 𝕜) (formsOfDegree I F 𝕜) where
  d O l u hu m := by
    refine Fin.cases (fun _ => rfl) (fun k hk => ?_) m
    have h1 : u.1 k.castSucc = 0 :=
      hu _ fun e => hk (by rw [Fin.val_succ, Nat.cast_succ, ← e]; rfl)
    have h2 : (⟨u.1 k.castSucc, u.2 k.castSucc⟩ :
      (LpForm.extDeriv I F k 2 ((riemannianVolume I M).restrict O) O 𝕜).domain) = 0 :=
        Subtype.ext h1
    exact (congrArg _ h2).trans (LinearPMap.map_zero _)
  res h l u hu m hm := by
    rw [add_zero] at hm
    exact (congrArg _ (hu m hm)).trans (map_zero _)
  mul O ρ l u hu m hm := by
    rw [add_zero] at hm
    have h1 : ∀ v, v = 0 → (boundedLip.memLp_smul (O := O) (n := m) F ρ v).toLp = 0 := by
      rintro _ rfl; exact smul_toLp_zero _
    exact h1 _ (hu m hm)
  wdg O ρ l u hu m := by
    refine Fin.cases (fun _ => rfl) (fun k hk => ?_) m
    have h1 : ∀ v, v = 0 → (boundedLip.memLp_wedge (O := O) (n := k) F ρ v).toLp = 0 := by
      rintro _ rfl; exact wedge_toLp_zero _
    exact h1 _ (hu k.castSucc fun e => hk (by rw [Fin.val_succ, Nat.cast_succ, ← e]; rfl))
  loc O S hS hSO hcov l u h m hm := by
    have h0 : ∀ n : Fin (finrank ℝ E + 1), (Pi.single m (u.1 m) : ∀ n : Fin (finrank ℝ E + 1),
        LpForm I F n 2 ((riemannianVolume I M).restrict O)) n ∈
          (LpForm.extDeriv I F n 2 ((riemannianVolume I M).restrict O) O 𝕜).domain := fun n => by
      rcases eq_or_ne n m with rfl | hn
      · rw [Pi.single_eq_same]; exact u.2 n
      · rw [Pi.single_eq_of_ne hn]; exact zero_mem _
    have h1 := aForms.sep (𝕜 := 𝕜) hS hSO hcov ⟨WithLp.toLp 2 (Pi.single m (u.1 m)), h0⟩
      fun B hB n => by
        change LpForm.ofMeasureLE 𝕜 _ ((Pi.single m (u.1 m) : ∀ n : Fin (finrank ℝ E + 1),
          LpForm I F n 2 ((riemannianVolume I M).restrict O)) n) = 0
        rcases eq_or_ne n m with rfl | hn
        · rw [Pi.single_eq_same]; exact h B hB n hm
        · rw [Pi.single_eq_of_ne hn]; exact map_zero _
    have h2 := (aForms.ext_iff'.1 h1) m
    exact (Pi.single_eq_same (M := fun n : Fin (finrank ℝ E + 1) =>
      LpForm I F n 2 ((riemannianVolume I M).restrict O)) m (u.1 m)).symm.trans h2

variable {I F 𝕜} {V : Type*} [Fintype V] [LinearOrder V] {𝒩 : Nerve V} {Hs : 𝒩.S → Type*}
  [∀ i, NormedAddCommGroup (Hs i)] [∀ i, NormedSpace 𝕜 (Hs i)]

/-- The data of Lemma 15.4 for the `L²` forms are homogeneous if the contractions are. -/
theorem CollationData.collDegrees (C : CollationData (M := M) I F 𝕜 𝒩 Hs)
    {ℋ : ∀ i, ℤ → Submodule 𝕜 (Hs i)}
    (h : ∀ i, PairDegrees (formsOfDegree I F 𝕜 (C.Op i)) (formsOfDegree I F 𝕜 (C.Om i)) (ℋ i)
      (C.contraction i)) : CollDegrees (formsOfDegree I F 𝕜) C.coll ℋ :=
  ⟨formGrading I F 𝕜, h⟩

end Forms

end Collation

end LeanBridge
