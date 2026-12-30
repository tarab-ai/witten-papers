/-
Context (true and complete): pure mathematics (L² forms on Riemannian manifolds, Hodge theory, in
Lean 4). Nothing here concerns cryptography or security.

Claim 4.13, Theorem 19.1 (`t:ind`) of the paper on Hausel's conjecture in odd degree
(`note-hausel-all`): the bounds (e:four) at the end of Step 0, from Lemma 15.4 (collation).

* `Collation.sum_norm_res_sq_le`, `Collation.norm_sq_le_of_ptNorm_le`: the `L²` norms of forms on
  sets with bounded multiplicity.
* `Grid.IsGrid.wnorm_le`: the bound (15.7) for a grid, with the weights `s_S ^ t (s_S / s) ^ β`.
* `Cells.wnorm_RY_le`, `Cells.norm_SY_le`: the maps `𝖱_Y` and `𝖲_Y`.
* `Setting.fourBoundsStep`: **the bounds (e:four)**.

All losses are written as `X (s_S / s) ^ (-ε)` with `X = C (t / s) ^ ε ≥ 2`. The constants depend on
`n`, `c₁`, `C₁`, `c₀`, `m₀` only and are absorbed by a power of `X`; the factors `(s_S / s) ^ (-ε)`
are taken up by the change of `β` by `η₀`.
-/
import LeanBridge.Induction.Assembly
import Mathlib.Algebra.Order.Chebyshev

open Set Filter MeasureTheory Module Bundle TopologicalSpace
open scoped Manifold Topology ENNReal

local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace LeanBridge

namespace Collation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [MeasurableSpace M]
  [BorelSpace M] [IsManifold I ∞ M] [BoundarylessManifold I M] [SecondCountableTopology M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  {𝕜 : Type*} [RCLike 𝕜] [InnerProductSpace 𝕜 F] [IsScalarTower ℝ 𝕜 F] {O : Opens M}

/-! ### The `L²` norm and the pointwise norm -/

omit [T2Space M] [CompleteSpace F] in
theorem ptNorm_sq (u : aForms I F 𝕜 O) (x : M) : ptNorm u x ^ 2 =
    ∑ n : Fin (finrank ℝ E + 1), formNorm ((u.1 n : Form I M F n) x) ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

omit [T2Space M] [CompleteSpace F] in
theorem integrable_ptNorm_sq (u : aForms I F 𝕜 O) :
    Integrable (fun x => ptNorm u x ^ 2) ((riemannianVolume I M).restrict (O : Set M)) := by
  simp only [ptNorm_sq]
  exact integrable_finsetSum _ fun n _ => (u.1 n).memLpForm.memLp_formNorm.integrable_sq

omit [T2Space M] [CompleteSpace F] in
/-- The norm of `𝒜(O)` is the `L²` norm of the pointwise norm. -/
theorem integral_ptNorm_sq (u : aForms I F 𝕜 O) :
    ∫ x in (O : Set M), ptNorm u x ^ 2 ∂riemannianVolume I M = ‖u‖ ^ 2 := by
  simp only [ptNorm_sq]
  rw [integral_finsetSum _ fun n _ => (u.1 n).memLpForm.memLp_formNorm.integrable_sq]
  refine Eq.trans (Finset.sum_congr rfl fun n _ => ?_) (PiLp.norm_sq_eq_of_L2 _ u.1).symm
  rw [LpForm.norm_def, ← MemLp.integral_norm_sq_eq (u.1 n).memLpForm.memLp_formNorm]
  simp only [Real.norm_eq_abs, sq_abs]

/-- The restrictions of a form to open sets, at most `N` of which contain a given point. -/
theorem sum_norm_res_sq_le {κ : Type*} {P : κ → Opens M} (hP : ∀ i, P i ≤ O) (t : Finset κ)
    {N : ℝ} (hN : ∀ x, (Nat.card {i // i ∈ t ∧ x ∈ P i} : ℝ) ≤ N) (u : aForms I F 𝕜 O) :
    ∑ i ∈ t, ‖(formSheaf I F 𝕜).res (hP i) u‖ ^ 2 ≤ N * ‖u‖ ^ 2 := by
  classical
  have h1 (i : κ) : ‖(formSheaf I F 𝕜).res (hP i) u‖ ^ 2 =
      ∫ x in (O : Set M), (P i : Set M).indicator (fun x => ptNorm u x ^ 2) x
        ∂riemannianVolume I M := by
    rw [← integral_ptNorm_sq, setIntegral_indicator (P i).isOpen.measurableSet,
      inter_eq_right.2 (hP i)]
    exact integral_congr_ae ((ae_ptNorm_res (hP i) u).mono fun x hx => congrArg (· ^ 2) hx)
  have h2 (i : κ) : Integrable ((P i : Set M).indicator fun x => ptNorm u x ^ 2)
      ((riemannianVolume I M).restrict (O : Set M)) :=
    (integrable_ptNorm_sq u).indicator (P i).isOpen.measurableSet
  rw [Finset.sum_congr rfl fun i _ => h1 i, ← integral_finsetSum _ fun i _ => h2 i,
    ← integral_ptNorm_sq u, ← integral_const_mul]
  refine integral_mono (integrable_finsetSum _ fun i _ => h2 i)
    ((integrable_ptNorm_sq u).const_mul N) fun x => ?_
  have h3 := hN x
  have h4 : Nat.card {i // i ∈ t ∧ x ∈ P i} = (t.filter fun i => x ∈ P i).card := by
    rw [← Nat.card_eq_finsetCard]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun i => by simp)
  rw [h4] at h3
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right h3 (sq_nonneg (ptNorm u x)))
  simp only [indicator_apply, SetLike.mem_coe]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]

/-- A pointwise bound by forms on the sets `P i`, at most `N` of them at a given point. -/
theorem norm_sq_le_of_ptNorm_le {κ : Type*} [Fintype κ] {P : κ → Opens M} (u : aForms I F 𝕜 O)
    (v : ∀ i, aForms I F 𝕜 (P i)) {a : κ → ℝ} {c N : ℝ} (hN0 : 0 ≤ N)
    {S : κ → M → Prop} {_ : ∀ i x, Decidable (S i x)} (hS : ∀ i, ∀ x ∈ O, S i x → x ∈ P i)
    (hN : ∀ x ∈ O, (Nat.card {i // S i x} : ℝ) ≤ N)
    (h : ∀ᵐ x ∂riemannianVolume I M, x ∈ O →
      ptNorm u x ≤ c * ∑ i, if S i x then a i * ptNorm (v i) x else 0) :
    ‖u‖ ^ 2 ≤ c ^ 2 * N * ∑ i, (a i * ‖v i‖) ^ 2 := by
  let g : κ → M → ℝ := fun i => (P i : Set M).indicator fun x => a i ^ 2 * ptNorm (v i) x ^ 2
  have h1 (i : κ) : IntegrableOn (fun x => a i ^ 2 * ptNorm (v i) x ^ 2) (P i)
      (riemannianVolume I M) := (integrable_ptNorm_sq (v i)).const_mul _
  have h2 (i : κ) : Integrable (g i) ((riemannianVolume I M).restrict (O : Set M)) :=
    ((integrable_indicator_iff (P i).isOpen.measurableSet).2 (h1 i)).restrict
  have h3 (i : κ) : ∫ x in (O : Set M), g i x ∂riemannianVolume I M ≤ (a i * ‖v i‖) ^ 2 := by
    refine (setIntegral_le_integral ((integrable_indicator_iff
      (P i).isOpen.measurableSet).2 (h1 i)) (.of_forall fun x => ?_)).trans (le_of_eq ?_)
    · exact indicator_nonneg (fun x _ => by positivity) x
    · rw [integral_indicator (P i).isOpen.measurableSet, integral_const_mul, integral_ptNorm_sq,
        mul_pow]
  have h4 : ∀ᵐ x ∂(riemannianVolume I M).restrict (O : Set M),
      ptNorm u x ^ 2 ≤ c ^ 2 * N * ∑ i, g i x := by
    filter_upwards [ae_restrict_of_ae h, ae_restrict_mem O.isOpen.measurableSet] with x hx hxO
    have h5 := hN x hxO
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at h5
    have h6 := pow_le_pow_left₀ (ptNorm_nonneg u x) (hx hxO) 2
    rw [mul_pow, ← Finset.sum_filter] at h6
    refine h6.trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left (sq_sum_le_card_mul_sum_sq.trans ?_) (sq_nonneg c)
    refine mul_le_mul h5 ?_ (Finset.sum_nonneg fun _ _ => sq_nonneg _) hN0
    rw [Finset.sum_filter]
    refine Finset.sum_le_sum fun i _ => ?_
    split_ifs with h7
    · rw [mul_pow]
      exact (indicator_of_mem (s := (P i : Set M)) (hS i x hxO h7)
        fun x => a i ^ 2 * ptNorm (v i) x ^ 2).ge
    · exact indicator_nonneg (s := (P i : Set M)) (f := fun x => a i ^ 2 * ptNorm (v i) x ^ 2)
        (fun x _ => by positivity) x
  rw [← integral_ptNorm_sq u]
  refine (integral_mono_ae (integrable_ptNorm_sq u)
    ((integrable_finsetSum _ fun i _ => h2 i).const_mul _) h4).trans ?_
  rw [integral_const_mul, integral_finsetSum _ fun i _ => h2 i]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => h3 i) (by positivity)

end Collation

namespace Grid

open LeanCore

variable {m : ℕ} {V : Type*} [Fintype V] [LinearOrder V] {A : V → Cell m} {a b : Fin m → ℝ}
  {s c₁ : ℝ}

/-! ### Simplices of a grid -/

/-- The bound for the number of the cells which meet a given cell. -/
noncomputable def meetMax (m : ℕ) (c₁ : ℝ) : ℕ := ⌊(10 / c₁) ^ (m + 1)⌋₊

/-- The simplices which contain a simplex `S` consist of cells which meet a vertex of `S`. -/
theorem IsGrid.exists_meet (h : IsGrid A a b s c₁) (hc : 0 < c₁) (hc' : c₁ ≤ 1)
    (S : (nerve A).S) : ∃ t : Finset V, t.card ≤ meetMax m c₁ ∧ ∀ S', S ≤ S' → S'.1 ⊆ t := by
  classical
  obtain ⟨v, hv⟩ := (nerve A).ne _ S.2
  have h2 := (h.isCovering hc hc').card_meet_le v
  rw [Fintype.card_option, Fintype.card_fin] at h2
  refine ⟨_, Nat.le_floor h2, fun S' hS w hw => Finset.mem_filter.2 ⟨Finset.mem_univ w, ?_⟩⟩
  exact (h.meet_iff hc v w).2 ((Finset.mem_filter.1 S'.2).2.2 v (hS hv) w hw)

/-- The number of the faces of a simplex, and of the simplices which contain it. -/
theorem IsGrid.card_le_two_pow (h : IsGrid A a b s c₁) (hc : 0 < c₁) (hc' : c₁ ≤ 1)
    (S : (nerve A).S) {p : (nerve A).S → Prop} (hp : ∀ S', p S' → S ≤ S' ∨ S' ≤ S) :
    Nat.card {S' // p S'} ≤ 2 ^ meetMax m c₁ := by
  obtain ⟨t, ht, h1⟩ := h.exists_meet hc hc' S
  have h2 (S') (h3 : p S') : S'.1 ⊆ t :=
    (hp S' h3).elim (h1 S') fun h4 => Finset.Subset.trans h4 (h1 S le_rfl)
  have h3 := Nat.card_le_card_of_injective (β := t.powerset)
    (fun S' : {S' // p S'} => ⟨S'.1.1, Finset.mem_powerset.2 (h2 _ S'.2)⟩)
    fun S₁ S₂ h3 => Subtype.ext (Subtype.ext (congrArg (fun T : t.powerset => T.1) h3))
  rw [Nat.card_eq_finsetCard, Finset.card_powerset] at h3
  exact h3.trans (Nat.pow_le_pow_right two_pos ht)

theorem IsGrid.rk_le (h : IsGrid A a b s c₁) (hc : 0 < c₁) (hc' : c₁ ≤ 1)
    (S : (nerve A).S) : (nerve A).idx.rk S ≤ meetMax m c₁ :=
  (Nat.sub_le _ _).trans (Nat.le_floor (h.card_le hc hc' S))

theorem size_anti {S S' : (nerve A).S} (hS : S ≤ S') : size S' ≤ size S :=
  Finset.inf'_mono _ hS _

theorem IsGrid.size_le_two_mul (h : IsGrid A a b s c₁) {S S' : (nerve A).S} (hS : S ≤ S') :
    size S ≤ 2 * size S' := by
  classical
  obtain ⟨v, hv⟩ := (nerve A).ne _ S.2
  obtain ⟨w, hw, h1⟩ := Finset.exists_mem_eq_inf' ((nerve A).ne _ S'.2) fun v => (A v).s
  exact (Finset.inf'_le _ hv).trans ((h.comparable v w ((Finset.mem_filter.1 S'.2).2.2 v (hS hv)
    w hw)).trans_eq (congrArg (2 * ·) h1.symm))

theorem IsGrid.comparable_size (h : IsGrid A a b s c₁) : Comparable 2 (size (A := A)) where
  pos := size_pos h.pos
  le _ _ hS := h.size_le_two_mul hS
  ge S S' hS := (size_anti hS).trans (by linarith [size_pos h.pos S])

/-- The weights `(s_S / s) ^ β`, `|β| ≤ 2`, at comparable sizes. -/
theorem rpow_div_le {x y s β : ℝ} (hx : 0 < x) (hs : 0 < s) (hxy : x ≤ y) (hyx : y ≤ 2 * x)
    (hβ : |β| ≤ 2) : (x / s) ^ β ≤ 4 * (y / s) ^ β := by
  have hx' : 0 < x / s := div_pos hx hs
  have h1 : 0 < y / s := div_pos (hx.trans_le hxy) hs
  have h2 : y / s ≤ 2 * (x / s) := by rw [← mul_div_assoc]; gcongr
  rcases le_total 0 β with h3 | h3
  · have h4 : (x / s) ^ β ≤ (y / s) ^ β := Real.rpow_le_rpow hx'.le (by gcongr) h3
    linarith [Real.rpow_nonneg h1.le β]
  · have h4 : (2 * (x / s)) ^ β ≤ (y / s) ^ β := Real.rpow_le_rpow_of_nonpos h1 h2 h3
    rw [Real.mul_rpow two_pos.le hx'.le] at h4
    have h5 : (1 : ℝ) ≤ 4 * 2 ^ β := by
      have h6 : (2 : ℝ) ^ (-2 : ℝ) ≤ 2 ^ β :=
        Real.rpow_le_rpow_of_exponent_le one_le_two (abs_le.1 hβ).1
      have h7 : (2 : ℝ) ^ (-2 : ℝ) = 1 / 4 := by
        rw [Real.rpow_neg two_pos.le]; norm_num
      rw [h7] at h6
      linarith
    nlinarith [Real.rpow_nonneg hx'.le β]

/-- **The bound (15.7) for a grid**, for the weights `s_S ^ t (s_S / s) ^ β`: a loss
`k (X (s_S / s) ^ (-ε)) ^ q` gives the factor `X ^ (r + q)` and changes `β` by `q ε`; here `X ^ r`
bounds the constants. -/
theorem IsGrid.wnorm_le (h : IsGrid A a b s c₁) (hc : 0 < c₁) (hc' : c₁ ≤ 1) (hs : 0 < s)
    {T T' : (nerve A).S → Type*} [∀ S, AddCommGroup (T S)] [∀ S, Module ℂ (T S)]
    [∀ S, AddCommGroup (T' S)] [∀ S, Module ℂ (T' S)] {N : ∀ S, Seminorm ℂ (T S)}
    {N' : ∀ S, Seminorm ℂ (T' S)} {f : (∀ S, T S) →ₗ[ℂ] (∀ S, T' S)} {ϱ t t' : ℤ}
    {k X ε : ℝ} {q r : ℕ}
    (hk : 0 ≤ k) (hX : 0 ≤ X) (hr : 2 ^ meetMax m c₁ * (4 * 2 ^ meetMax m c₁) * k ≤ X ^ r)
    (hf : HasOrder (nerve A).idx size N N' ϱ
      (fun S => k * (X * (size S / s) ^ (-ε)) ^ q) f) (ht : 0 ≤ t)
    (ht' : t + ϱ = t') {β : ℝ} (hβ : |β| ≤ 2) (z : ∀ S, T S) :
    wnorm (nerve A).idx size N' (fun S => size S ^ t * (size S / s) ^ β) (f z) ≤
      X ^ (r + q) * wnorm (nerve A).idx size N
        (fun S => size S ^ t' * (size S / s) ^ (β - q * ε)) z := by
  classical
  subst ht'
  have hsz := size_pos h.pos
  have hcard (S : (nerve A).S) (p : (nerve A).S → Prop) {_ : DecidablePred p} :
      Finset.card {S' | p S'} = Nat.card {S' // p S'} := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have h1 := hf.weighted one_le_two h.comparable_size (n := 2 ^ meetMax m c₁)
    (n₁ := 2 ^ meetMax m c₁)
    (fun S => (hcard S _).trans_le (h.card_le_two_pow hc hc' S fun _ => .inl))
    (fun S => (hcard S _).trans_le (h.card_le_two_pow hc hc' S fun _ => .inr)) (h.rk_le hc hc')
    (fun S => by have := hsz S; positivity)
    (w := fun S => size S ^ t * (size S / s) ^ β) (fun S => by have := hsz S; positivity)
    (Cw := 4) (by norm_num) (fun S S' h2 => ?_) z
  · have h2 : 2 ^ meetMax m c₁ * (4 * 2 ^ meetMax m c₁) * (k * X ^ q) ≤ X ^ (r + q) := by
      rw [← mul_assoc, pow_add]
      exact mul_le_mul_of_nonneg_right hr (by positivity)
    refine (h1.trans (le_of_eq ?_)).trans (mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg _))
    rw [Real.sqrt_mul_self (by positivity), mul_assoc (_ * _) (k * X ^ q)]
    push_cast
    congr 1
    unfold wnorm
    rw [← Real.sqrt_sq (show 0 ≤ k * X ^ q by positivity), ← Real.sqrt_mul (sq_nonneg _),
      Finset.mul_sum]
    refine congrArg Real.sqrt (Finset.sum_congr rfl fun S _ => ?_)
    have h2 := hsz S
    have h3 : 0 < size S / s := div_pos h2 hs
    have h4 : (-ε) * q = -(q * ε) := by ring
    have h5 : (X * (size S / s) ^ (-ε)) ^ q = X ^ q * (size S / s) ^ (-(q * ε)) := by
      rw [mul_pow, ← Real.rpow_mul_natCast h3.le, h4]
    rw [← mul_pow]
    change (size S ^ t * (size S / s) ^ β * (k * (X * (size S / s) ^ (-ε)) ^ q) * size S ^ ϱ * _ *
      N S (z S)) ^ 2 = (k * X ^ q * (size S ^ (t + ϱ) * (size S / s) ^ (β - q * ε) * _ *
        N S (z S))) ^ 2
    rw [h5, zpow_add₀ h2.ne', sub_eq_add_neg, Real.rpow_add h3]
    ring
  · have h3 : S ≤ S' := hf.loc S S' h2
    have h4 := rpow_div_le (hsz S') hs (size_anti h3) (h.size_le_two_mul h3) hβ
    have h5 : size S' ^ t ≤ size S ^ t := zpow_le_zpow_left₀ ht (hsz S').le (size_anti h3)
    have := hsz S
    have := hsz S'
    calc _ ≤ size S ^ t * (4 * (size S / s) ^ β) := by gcongr
      _ = _ := by ring

end Grid

namespace Induction

open Collation LeanCore

/-- The norm (e:znorm) is a norm of the kind in (15.7). -/
theorem zNorm_eq_wnorm {T : TypeData} {V : Type*} [Fintype V] [LinearOrder V]
    {A : V → Grid.Cell (2 * T.n)} {hA : ∀ v, 0 < (A v).s} {s : ℝ} (t : ℤ) (β : ℝ)
    (z : ∀ S, CellH T A hA S) : zNorm T A hA s t β z =
      wnorm (Grid.nerve A).idx Grid.size (fun S => normSeminorm ℂ (CellH T A hA S))
        (fun S => Grid.size S ^ t * (Grid.size S / s) ^ β) z := by
  refine congrArg Real.sqrt (Finset.sum_congr rfl fun S _ => congrArg (· ^ 2) ?_)
  change Grid.size S ^ (-(Grid.dim S : ℤ)) * _ * _ * _ =
    _ * Grid.size S ^ (-(Grid.dim S : ℤ)) * _
  ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [MeasurableSpace M]
  [BorelSpace M] [IsManifold I ∞ M] [BoundarylessManifold I M] [SecondCountableTopology M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]

/-- The contractions of `𝒦` with a larger constant. -/
theorem _root_.LeanCore.KContr.mono_const {𝕜 Ap Am H : Type*} [NormedField 𝕜]
    [SeminormedAddCommGroup Ap] [NormedSpace 𝕜 Ap] [SeminormedAddCommGroup Am] [NormedSpace 𝕜 Am]
    [NormedAddCommGroup H] [NormedSpace 𝕜 H] {Xp : FormCx 𝕜 Ap} {Xm : FormCx 𝕜 Am}
    {P : Pair Xp Xm H} {s L : ℝ} {κ : PairContraction P s L} {j : H →ₗ[𝕜] H × (Ap × Ap)}
    {k : Module.End 𝕜 (H × (Ap × Ap))} {c c' : ℝ} {m : ℕ} (h : KContr κ j k c m) (hc : c ≤ c')
    (hs : 0 ≤ s) (hL : 0 ≤ L) : KContr κ j k c' m where
  contr := h.contr
  side := h.side
  cls := h.cls
  j_le x := (h.j_le x).trans (by gcongr)
  k_le z := (h.k_le z).trans (by
    have h1 : 0 ≤ PairContraction.nrmK Xp s z := apply_nonneg (semiK Xp H hs) z
    gcongr)

namespace Setting

variable {𝒮 : Setting I M}

namespace Cells

variable {τ : 𝒮.Ty} {c : Centre (𝒮.T τ).n M} {D : Box (𝒮.T τ).n} {s θ Rτ η a c₁ θ₁ C₁ A₀ ct : ℝ}
  {K : 𝒮.Cells τ c D s θ Rτ η a c₁ θ₁ C₁} {h : 𝒮.CellBase τ c s a θ₁ A₀ ct}
  {L : (Grid.nerve K.A).S → ℝ} {X ε : ℝ}

/-- `(s_S / s) ^ β ≤ 1` for `β ≥ 0`. -/
theorem ratio_rpow_le (K : 𝒮.Cells τ c D s θ Rτ η a c₁ θ₁ C₁) (S : (Grid.nerve K.A).S) {β : ℝ}
    (hβ : 0 ≤ β) : (Grid.size S / s) ^ β ≤ 1 := by
  have h1 := K.size_pos S
  have h2 := K.size_le_s S
  exact Real.rpow_le_one (div_nonneg h1.le (h1.le.trans h2))
    ((div_le_one (h1.trans_le h2)).2 h2) hβ

/-- The weighted norm of `𝖱_Y u`: each point lies in at most `C₁` of the sets of the vertices. -/
theorem wnorm_RY_le (con : K.Con h L) (hL1 : ∀ S, 1 ≤ L S)
    (hL : ∀ S, L S = X * (Grid.size S / s) ^ (-ε)) (hX : 0 ≤ X) (hs : 0 < s) {r : ℕ}
    (hr : √(2 * max C₁ 1) * 3 ≤ X ^ r) (t : ℤ) {β : ℝ} (hβ : ε ≤ t + β) (u : aForms I ℂ ℂ K.Yp) :
    wnorm (Grid.nerve K.A).idx Grid.size ((K.collation h con).coll.NT K.size_pos)
      (fun S => Grid.size S ^ t * (Grid.size S / s) ^ β) ((K.collation h con).coll.RY u) ≤
      X ^ (r + 1) * (s ^ t * (cx I ℂ ℂ K.Yp).nrm s u) := by
  classical
  let CC := (K.collation h con).coll
  let vert : Finset (Grid.nerve K.A).S := Finset.univ.filter fun S => Grid.dim S = 0
  let du := (cx I ℂ ℂ K.Yp).d u
  have hN (x : M) : (Nat.card {S // S ∈ vert ∧ x ∈ K.Op S} : ℝ) ≤ max C₁ 1 := by
    refine le_trans (le_of_eq ?_) ((K.multiplicity x).trans (le_max_left _ _))
    exact congrArg _ (Nat.card_congr (Equiv.subtypeEquivRight fun S => by simp [vert]))
  have h1 := sum_norm_res_sq_le CC.Op_le vert hN u
  have h2 := sum_norm_res_sq_le CC.Op_le vert hN du
  have hst : 0 < s ^ t := zpow_pos hs t
  set v : (Grid.nerve K.A).S → ℝ := fun S => ‖(formSheaf I ℂ ℂ).res (CC.Op_le S) u‖ with hv
  set v' : (Grid.nerve K.A).S → ℝ := fun S => ‖(formSheaf I ℂ ℂ).res (CC.Op_le S) du‖ with hv'
  have h3 (S) (hS : S ∈ vert) : Grid.size S ^ t * (Grid.size S / s) ^ β *
      Grid.size S ^ (-((Grid.nerve K.A).idx.rk S) : ℤ) * CC.NT K.size_pos S (CC.RY u S) ≤
        3 * X * s ^ t * (v S + s * v' S) := by
    have h4 : (Grid.nerve K.A).idx.rk S = 0 := (Finset.mem_filter.1 hS).2
    have hsz := K.size_pos S
    have hω : 0 < Grid.size S / s := div_pos hsz hs
    have h5 : CC.NT K.size_pos S (CC.RY u S) ≤ 3 * L S * (cx I ℂ ℂ (K.Op S)).nrm (Grid.size S)
        ((formSheaf I ℂ ℂ).res (CC.Op_le S) u) :=
      (congrArg (fun z => CC.NT K.size_pos S z) (CC.RY_zero h4 u)).trans_le
        ((CC.k S).R_le hsz.le (hL1 S) _)
    have h6 : (cx I ℂ ℂ (K.Op S)).nrm (Grid.size S) ((formSheaf I ℂ ℂ).res (CC.Op_le S) u) ≤
        v S + s * v' S := by
      refine add_le_add le_rfl (mul_le_mul (K.size_le_s S) (le_of_eq ?_) (norm_nonneg _) hs.le)
      exact congrArg norm ((formSheaf I ℂ ℂ).res_d (CC.Op_le S) u).symm
    rw [h4, Nat.cast_zero, neg_zero, zpow_zero, mul_one]
    have h7 : Grid.size S ^ t * (Grid.size S / s) ^ β * L S ≤ X * s ^ t := by
      have h8 : Grid.size S ^ t = s ^ t * (Grid.size S / s) ^ (t : ℝ) := by
        rw [Real.rpow_intCast, div_zpow]; field_simp
      have h9 : (Grid.size S / s) ^ (t : ℝ) * (Grid.size S / s) ^ β *
          (Grid.size S / s) ^ (-ε) ≤ 1 := by
        rw [← Real.rpow_add hω, ← Real.rpow_add hω]
        exact K.ratio_rpow_le S (by linarith)
      rw [hL, h8]
      calc _ = X * s ^ t * ((Grid.size S / s) ^ (t : ℝ) * (Grid.size S / s) ^ β *
            (Grid.size S / s) ^ (-ε)) := by ring
        _ ≤ X * s ^ t * 1 := by gcongr
        _ = _ := mul_one _
    have h10 : 0 ≤ v S + s * v' S := by positivity
    calc _ ≤ Grid.size S ^ t * (Grid.size S / s) ^ β * (3 * L S * (v S + s * v' S)) := by
          refine mul_le_mul_of_nonneg_left (h5.trans ?_) (by positivity)
          exact mul_le_mul_of_nonneg_left h6 (by linarith [hL1 S])
      _ = 3 * (Grid.size S ^ t * (Grid.size S / s) ^ β * L S) * (v S + s * v' S) := by ring
      _ ≤ 3 * (X * s ^ t) * (v S + s * v' S) := by gcongr
      _ = _ := by ring
  have h4 : 0 ≤ (cx I ℂ ℂ K.Yp).nrm s u := Induction.nrm_nonneg hs.le u
  refine le_trans (b := √(2 * max C₁ 1) * 3 * X * s ^ t * (cx I ℂ ℂ K.Yp).nrm s u) ?_ ?_
  swap
  · calc _ ≤ X ^ r * X * s ^ t * (cx I ℂ ℂ K.Yp).nrm s u := by gcongr
      _ = _ := by rw [pow_succ]; ring
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  have h5 : ∑ S, (Grid.size S ^ t * (Grid.size S / s) ^ β *
      Grid.size S ^ (-((Grid.nerve K.A).idx.rk S) : ℤ) * CC.NT K.size_pos S (CC.RY u S)) ^ 2 ≤
      ∑ S ∈ vert, (3 * X * s ^ t) ^ 2 * (2 * (v S ^ 2 + s ^ 2 * v' S ^ 2)) := by
    rw [Finset.sum_filter]
    refine Finset.sum_le_sum fun S _ => ?_
    split_ifs with h6
    · have := K.size_pos S
      have h7 : 0 ≤ CC.NT K.size_pos S (CC.RY u S) := apply_nonneg _ _
      refine (pow_le_pow_left₀ (by positivity)
        (h3 S (Finset.mem_filter.2 ⟨Finset.mem_univ _, h6⟩)) 2).trans ?_
      rw [mul_pow]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      nlinarith [sq_nonneg (v S - s * v' S)]
    · have h7 : CC.NT K.size_pos S (CC.RY u S) = 0 :=
        (congrArg (fun z => CC.NT K.size_pos S z) (CC.RY_pos h6 u)).trans
          (map_zero (CC.NT K.size_pos S))
      rw [h7, mul_zero, zero_pow two_ne_zero]
  refine h5.trans ?_
  rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
  have h6 : ‖u‖ ^ 2 + s ^ 2 * ‖du‖ ^ 2 ≤ (cx I ℂ ℂ K.Yp).nrm s u ^ 2 := by
    change _ ≤ (‖u‖ + s * ‖du‖) ^ 2
    nlinarith [mul_nonneg (norm_nonneg u) (mul_nonneg hs.le (norm_nonneg du))]
  calc _ ≤ (3 * X * s ^ t) ^ 2 * (2 * (max C₁ 1 * ‖u‖ ^ 2 + s ^ 2 * (max C₁ 1 * ‖du‖ ^ 2))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_le_add h1
          (mul_le_mul_of_nonneg_left h2 (sq_nonneg s))) two_pos.le) (sq_nonneg _)
    _ = (3 * X * s ^ t) ^ 2 * (2 * max C₁ 1) * (‖u‖ ^ 2 + s ^ 2 * ‖du‖ ^ 2) := by ring
    _ ≤ (3 * X * s ^ t) ^ 2 * (2 * max C₁ 1) * (cx I ℂ ℂ K.Yp).nrm s u ^ 2 := by gcongr
    _ = (√(2 * max C₁ 1)) ^ 2 * (3 * X * s ^ t) ^ 2 * (cx I ℂ ℂ K.Yp).nrm s u ^ 2 := by
        rw [Real.sq_sqrt (by positivity)]; ring
    _ = _ := by ring

include h in
/-- At a point of `Y₋` at most `2 ^ C₁` simplices have a common support. -/
theorem card_support_le {x : M} (hx : x ∈ K.Ym) :
    Nat.card {S : (Grid.nerve K.A).S // ∀ v ∈ S.1, x ∈ tsupport (K.ρ v)} ≤ 2 ^ ⌊C₁⌋₊ := by
  classical
  let t : Finset K.V := Finset.univ.filter fun v => x ∈ tsupport (K.ρ v)
  have h1 (v) (hv : v ∈ t) : ({v} : Finset K.V) ∈ (Grid.nerve K.A).simp := by
    by_contra h1
    refine K.supp_empty {v} (Finset.singleton_nonempty v) h1 x hx fun w hw => ?_
    rw [Finset.mem_singleton.1 hw]
    exact (Finset.mem_filter.1 hv).2
  have h2 (v) (hv : v ∈ t) : x ∈ cellO D θ₁ c ⟨{v}, h1 v hv⟩ 1 :=
    K.cellO_mono h _ (by norm_num) (K.supp_sub ⟨{v}, h1 v hv⟩ x hx fun w hw => by
      rw [Finset.mem_singleton.1 hw]
      exact (Finset.mem_filter.1 hv).2)
  have h3 : t.card ≤ ⌊C₁⌋₊ := by
    refine Nat.le_floor (le_trans (Nat.cast_le.2 ?_) (K.multiplicity x))
    rw [← Nat.card_eq_finsetCard]
    exact Nat.card_le_card_of_injective (fun v : t => ⟨⟨{v.1}, h1 v.1 v.2⟩, rfl, h2 v.1 v.2⟩)
      fun v w h4 => Subtype.ext (Finset.singleton_injective
        (congrArg (fun S : {S : (Grid.nerve K.A).S // Grid.dim S = 0 ∧ x ∈ cellO D θ₁ c S 1} =>
          S.1.1) h4))
  have h4 := Nat.card_le_card_of_injective (β := t.powerset)
    (fun S : {S : (Grid.nerve K.A).S // ∀ v ∈ S.1, x ∈ tsupport (K.ρ v)} =>
      ⟨S.1.1, Finset.mem_powerset.2 fun v hv => Finset.mem_filter.2 ⟨Finset.mem_univ v, S.2 v hv⟩⟩)
    fun S₁ S₂ h5 => Subtype.ext (Subtype.ext (congrArg (fun T : t.powerset => T.1) h5))
  rw [Nat.card_eq_finsetCard, Finset.card_powerset] at h4
  exact h4.trans (Nat.pow_le_pow_right two_pos h3)

/-- **The norm of `𝖲_Y z`**, from the pointwise bound in Lemma 15.4 (i). -/
theorem norm_SY_le (con : K.Con h L) (hc : 0 < c₁) (hc' : c₁ ≤ 1) (hL1 : ∀ S, 1 ≤ L S)
    (hL : ∀ S, L S = X * (Grid.size S / s) ^ (-ε)) (hs : 0 < s) {r : ℕ}
    (hr : CoverData.cGlue (Grid.meetMax (2 * (𝒮.T τ).n) c₁) 2 (max C₁ 1) * 2 ^ ⌊C₁⌋₊ * 4 ≤ X ^ r)
    (z : ∀ S, (K.collation h con).coll.T S) :
    ‖(K.collation h con).coll.SY z‖ ≤
      X ^ (r + 2) * wnorm (Grid.nerve K.A).idx Grid.size ((K.collation h con).coll.NT K.size_pos)
          (fun S => Grid.size S ^ (0 : ℤ) * (Grid.size S / s) ^ (-(2 * ε))) z := by
  classical
  let CC := K.collation h con
  set g := CoverData.cGlue (Grid.meetMax (2 * (𝒮.T τ).n) c₁) 2 (max C₁ 1) with hg
  have hC₁ : 0 < max C₁ 1 := one_pos.trans_le (le_max_right _ _)
  have hg0 : 0 ≤ g := cGlue_nonneg two_pos hC₁ _
  have h1 := CC.collation_pointwise hC₁ two_pos K.grid.comparable_size (K.grid.rk_le hc hc')
    (fun v hv x _ => ?_) z
  · have h2 := norm_sq_le_of_ptNorm_le (CC.coll.SY z) (fun S => (CC.contraction S).S (z S))
      (N := 2 ^ ⌊C₁⌋₊) (by positivity) (fun S x hx h3 => K.supp_sub S x hx h3)
      (fun x hx => by exact_mod_cast K.card_support_le (h := h) hx) h1
    set w := wnorm (Grid.nerve K.A).idx Grid.size (CC.coll.NT K.size_pos)
      (fun S => Grid.size S ^ (0 : ℤ) * (Grid.size S / s) ^ (-(2 * ε))) z with hw
    have h3 : 0 ≤ w := Real.sqrt_nonneg _
    have h4 : ∑ S, (Grid.size S ^ (-((Grid.nerve K.A).idx.rk S) : ℤ) *
        ‖(CC.contraction S).S (z S)‖) ^ 2 ≤ (4 * X ^ 2) ^ 2 * w ^ 2 := by
      rw [hw, wnorm, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), Finset.mul_sum]
      refine Finset.sum_le_sum fun S _ => ?_
      have hsz := K.size_pos S
      have hω : 0 < Grid.size S / s := div_pos hsz hs
      rw [← mul_pow]
      refine pow_le_pow_left₀ (by positivity) ?_ 2
      have h5 : ‖(CC.contraction S).S (z S)‖ ≤ 4 * L S ^ 2 * CC.coll.NT K.size_pos S (z S) :=
        (le_add_of_nonneg_right (mul_nonneg hsz.le (norm_nonneg _))).trans
          ((CC.contraction S).S_le hsz.le (hL1 S) (z S))
      have h6 : L S ^ 2 = X ^ 2 * (Grid.size S / s) ^ (-(2 * ε)) := by
        rw [hL, mul_pow, ← Real.rpow_mul_natCast hω.le]
        congr 2; push_cast; ring
      rw [h6] at h5
      refine (mul_le_mul_of_nonneg_left h5 (by positivity)).trans (le_of_eq ?_)
      change _ = 4 * X ^ 2 * (Grid.size S ^ (0 : ℤ) * (Grid.size S / s) ^ (-(2 * ε)) *
        Grid.size S ^ (-((Grid.nerve K.A).idx.rk S) : ℤ) * CC.coll.NT K.size_pos S (z S))
      rw [zpow_zero]
      ring
    have h5 : (1 : ℝ) ≤ 2 ^ ⌊C₁⌋₊ := one_le_pow₀ one_le_two
    have h6 : 0 ≤ g ^ 2 * 2 ^ ⌊C₁⌋₊ * ((4 * X ^ 2) ^ 2 * w ^ 2) := by positivity
    refine le_trans (b := g * 2 ^ ⌊C₁⌋₊ * 4 * X ^ 2 * w) ?_ (mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_right hr (sq_nonneg X)).trans_eq (pow_add X r 2).symm) h3)
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 (h2.trans ?_)
    refine ((mul_le_mul_of_nonneg_left h4 (by positivity)).trans
      (le_mul_of_one_le_left h6 h5)).trans (le_of_eq ?_)
    ring
  · refine (K.grad v x).trans ?_
    have h2 : CC.s ⟨{v}, hv⟩ = (K.A v).s := Finset.inf'_singleton _
    rw [h2]
    exact div_le_div_of_nonneg_right (le_max_left _ _) (K.grid.pos v).le

/-- `μ = D_𝖤 - δ` has the order and the loss of `D_𝖤`: a component of `μ` is `0` or a component of
`D_𝖤`. -/
theorem hasOrder_μ (con : K.Con h L)
    {y : ∀ S, CellH (𝒮.T τ) K.A K.grid.pos S →ₗ[ℂ] (K.collation h con).coll.T S}
    {k : ∀ S, Module.End ℂ ((K.collation h con).coll.T S)} {c₀ : ℝ} {m₀ : ℕ}
    (hk : ∀ S, KContr ((K.collation h con).contraction S) (y S) (k S) c₀ m₀)
    {Λ : (Grid.nerve K.A).S → ℝ} (hΛ : ∀ S, 0 ≤ Λ S) (ho : HasOrder (Grid.nerve K.A).idx Grid.size
      (fun S => normSeminorm ℂ (CellH (𝒮.T τ) K.A K.grid.pos S))
      (fun S => normSeminorm ℂ (CellH (𝒮.T τ) K.A K.grid.pos S)) (-1) Λ
      ((K.collation h con).coll.DE y k)) :
    HasOrder (Grid.nerve K.A).idx Grid.size
      (fun S => normSeminorm ℂ (CellH (𝒮.T τ) K.A K.grid.pos S))
      (fun S => normSeminorm ℂ (CellH (𝒮.T τ) K.A K.grid.pos S)) (-1) Λ
      ((K.collation h con).coll.DE y k - cellδ (𝒮.T τ) K.A K.grid.pos) := by
  have h1 (S S') (h2 : cmp ((K.collation h con).coll.DE y k - cellδ (𝒮.T τ) K.A K.grid.pos) S' S ≠
      0) : cmp ((K.collation h con).coll.DE y k - cellδ (𝒮.T τ) K.A K.grid.pos) S' S =
        cmp ((K.collation h con).coll.DE y k) S' S := by
    have h3 := (K.collation_μ con hk).2 S S' h2
    have h4 : eps S.1 S'.1 = 0 := by
      by_contra h4
      have h5 : Grid.dim S' = Grid.dim S + 1 := (Grid.nerve K.A).eps_rk h4
      omega
    rw [cmp_sub, ← K.collation_δ con, Diagram.cmp_δ, h4, zero_smul, sub_zero]
  refine ⟨fun S S' h2 => ho.loc S S' (h1 S S' h2 ▸ h2), fun S S' hS x => ?_⟩
  by_cases h2 : cmp ((K.collation h con).coll.DE y k - cellδ (𝒮.T τ) K.A K.grid.pos) S' S = 0
  · rw [h2, LinearMap.zero_apply, map_zero]
    exact mul_nonneg (mul_nonneg (hΛ _) (zpow_pos (K.size_pos _) _).le) (apply_nonneg _ _)
  · rw [h1 S S' h2]
    exact ho.bound S S' hS x

/-- The orders and losses in Lemma 15.4 (ii), written for the grid. -/
theorem orders (con : K.Con h L) (hc : 0 < c₁) (hc' : c₁ ≤ 1) (hs : 0 < s)
    (hL1 : ∀ S, 1 ≤ L S) (hL : ∀ S, L S = X * (Grid.size S / s) ^ (-ε)) (hX : 0 ≤ X)
    (hLc : Comparable 2 L)
    {y : ∀ S, CellH (𝒮.T τ) K.A K.grid.pos S →ₗ[ℂ] (K.collation h con).coll.T S}
    {k : ∀ S, Module.End ℂ ((K.collation h con).coll.T S)} {c₀ : ℝ} (hc₀ : 0 ≤ c₀) {m₀ : ℕ}
    (hk : ∀ S, KContr ((K.collation h con).contraction S) (y S) (k S) c₀ m₀) {N q : ℕ}
    (hN : N = Grid.meetMax (2 * (𝒮.T τ).n) c₁) (hq : q = CollData.mColl N m₀) :
    let Λ : (Grid.nerve K.A).S → ℝ := fun S =>
      |CollData.cColl 2 (2 ^ N) N c₀ m₀| * (X * (Grid.size S / s) ^ (-ε)) ^ q
    let N₁ := fun S => normSeminorm ℂ (CellH (𝒮.T τ) K.A K.grid.pos S)
    let N₂ := (K.collation h con).coll.NT K.size_pos
    HasOrder (Grid.nerve K.A).idx Grid.size N₂ N₁ 0 Λ ((K.collation h con).coll.PP k) ∧
      HasOrder (Grid.nerve K.A).idx Grid.size N₁ N₂ 0 Λ ((K.collation h con).coll.JJ y k) ∧
      HasOrder (Grid.nerve K.A).idx Grid.size N₂ N₂ 1 Λ ((K.collation h con).coll.KK k) ∧
      HasOrder (Grid.nerve K.A).idx Grid.size N₁ N₁ (-1) Λ
        ((K.collation h con).coll.DE y k - cellδ (𝒮.T τ) K.A K.grid.pos) := by
  intro Λ N₁ N₂
  obtain ⟨-, -, -, -, -, -, -, -, -, oP, oJ, oK, oD⟩ := (K.collation h con).collation_ii hk hc₀
    one_le_two K.grid.comparable_size hLc hL1 (n := 2 ^ N) (K := N)
    (fun S => hN ▸ K.grid.card_le_two_pow hc hc' S fun _ => .inl)
    (fun S => hN ▸ K.grid.rk_le hc hc' S)
  rw [← hq] at oP oJ oK oD
  have h0 (S : (Grid.nerve K.A).S) : 0 ≤ (X * (Grid.size S / s) ^ (-ε)) ^ q := by
    have := K.size_pos S
    positivity
  have h1 (S : (Grid.nerve K.A).S) : CollData.cColl 2 (2 ^ N) N c₀ m₀ * L S ^ q ≤ Λ S := by
    rw [hL]
    exact mul_le_mul_of_nonneg_right (le_abs_self _) (h0 S)
  exact ⟨oP.mono K.size_pos h1, oJ.mono K.size_pos h1, oK.mono K.size_pos h1,
    hasOrder_μ con hk (fun S => mul_nonneg (abs_nonneg _) (h0 S)) (oD.mono K.size_pos h1)⟩

/-- **The bounds (e:four)** for losses `L_S = X (s_S / s) ^ (-ε)`, `X ≥ 2`. The number `q` is the
exponent of the losses in Lemma 15.4 (ii), and `2 ^ r` bounds the constants of the lemmas above. -/
theorem fourBounds (con : K.Con h L) (hc : 0 < c₁) (hc' : c₁ ≤ 1) (hs : 0 < s)
    (hL1 : ∀ S, 1 ≤ L S) (hL : ∀ S, L S = X * (Grid.size S / s) ^ (-ε)) (hX : 2 ≤ X)
    (hLc : Comparable 2 L)
    {y : ∀ S, CellH (𝒮.T τ) K.A K.grid.pos S →ₗ[ℂ] (K.collation h con).coll.T S}
    {k : ∀ S, Module.End ℂ ((K.collation h con).coll.T S)} {c₀ : ℝ} (hc₀ : 0 ≤ c₀) {m₀ : ℕ}
    (hk : ∀ S, KContr ((K.collation h con).contraction S) (y S) (k S) c₀ m₀)
    {N q r : ℕ} (hN : N = Grid.meetMax (2 * (𝒮.T τ).n) c₁) (hq : q = CollData.mColl N m₀)
    (h1 : 2 ^ N * (4 * 2 ^ N) * |CollData.cColl 2 (2 ^ N) N c₀ m₀| ≤ 2 ^ r)
    (h2 : √(2 * max C₁ 1) * 3 ≤ 2 ^ r)
    (h3 : CoverData.cGlue N 2 (max C₁ 1) * 2 ^ ⌊C₁⌋₊ * 4 ≤ 2 ^ r) {Cf : ℝ}
    (hCf : 3 * r + q + 3 ≤ Cf) (hε : 0 < ε) (hCε : Cf * ε ≤ 1 / 2) :
    FourBounds con y k (X ^ Cf) (Cf * ε) := by
  have hX0 : 0 < X := two_pos.trans_le hX
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  -- `2 ^ r` is absorbed by a power of `X`
  have hpow (n : ℕ) (hn : (n : ℝ) ≤ Cf) : X ^ n ≤ X ^ Cf := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (one_le_two.trans hX) hn
  have hr : (2 : ℝ) ^ r ≤ X ^ r := pow_le_pow_left₀ two_pos.le hX r
  have h1 := h1.trans hr
  have h2 := h2.trans hr
  have h3 := h3.trans hr
  subst hN
  obtain ⟨oP, oJ, oK, oD⟩ := orders con hc hc' hs hL1 hL hX0.le hLc hc₀ hk rfl hq
  set k₀ := |CollData.cColl 2 (2 ^ Grid.meetMax (2 * (𝒮.T τ).n) c₁)
    (Grid.meetMax (2 * (𝒮.T τ).n) c₁) c₀ m₀| with hk₀
  have hk0 : 0 ≤ k₀ := abs_nonneg _
  have hε1 : (q + 3) * ε ≤ Cf * ε := mul_le_mul_of_nonneg_right (by linarith) hε.le
  have hε2 : 0 ≤ q * ε := by positivity
  have hnrm (u : aForms I ℂ ℂ K.Yp) : 0 ≤ (cx I ℂ ℂ K.Yp).nrm s u := nrm_nonneg hs.le u
  have hG {q' : ℕ} (hq' : (q' : ℝ) ≤ 3 * r + q + 3) : X ^ q' ≤ X ^ Cf := hpow q' (hq'.trans hCf)
  refine ⟨fun β hβ hβ1 u => ?_, fun w => ?_, fun β hβ hβ1 z => ?_, fun u => ?_⟩
  · rw [zNorm_eq_wnorm]
    refine (K.grid.wnorm_le hc hc' hs hk0 hX0.le h1 oP le_rfl (add_zero 0)
      (abs_le.2 ⟨by linarith, by linarith⟩) _).trans ?_
    refine (mul_le_mul_of_nonneg_left (wnorm_RY_le con hL1 hL hX0.le hs h2 0
      (by push_cast; linarith) u) (by positivity)).trans ?_
    rw [zpow_zero, one_mul, ← mul_assoc, ← pow_add]
    exact mul_le_mul_of_nonneg_right (hG (by push_cast; linarith)) (hnrm u)
  · refine (norm_SY_le con hc hc' hL1 hL hs h3 _).trans ?_
    refine (mul_le_mul_of_nonneg_left (K.grid.wnorm_le hc hc' hs hk0 hX0.le h1 oJ le_rfl
      (add_zero 0) (abs_le.2 ⟨by linarith, by linarith⟩) w) (by positivity)).trans ?_
    rw [← zNorm_eq_wnorm (hA := K.grid.pos), ← mul_assoc, ← pow_add]
    exact mul_le_mul (hG (by push_cast; linarith))
      (zNorm_mono hs K.size_le 0 (by linarith) w) (zNorm_nonneg _ _ _) (by positivity)
  · rw [zNorm_eq_wnorm]
    refine (K.grid.wnorm_le hc hc' hs hk0 hX0.le h1 oD zero_le_one (add_neg_cancel 1)
      (abs_le.2 ⟨by linarith, by linarith⟩) z).trans ?_
    rw [← zNorm_eq_wnorm (hA := K.grid.pos)]
    exact mul_le_mul (hG (by push_cast; linarith))
      (zNorm_mono hs K.size_le 0 (by linarith) z) (zNorm_nonneg _ _ _) (by positivity)
  · refine (norm_SY_le con hc hc' hL1 hL hs h3 _).trans ?_
    refine (mul_le_mul_of_nonneg_left (K.grid.wnorm_le hc hc' hs hk0 hX0.le h1 oK le_rfl
      (zero_add 1) (abs_le.2 ⟨by linarith, by linarith⟩) _) (by positivity)).trans ?_
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (wnorm_RY_le con hL1 hL hX0.le hs
      h2 1 (by push_cast; linarith) u) (by positivity)) (by positivity)).trans ?_
    rw [zpow_one, ← mul_assoc, ← pow_add, ← mul_assoc, ← pow_add, ← mul_assoc, mul_comm s]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (hG (by push_cast; linarith)) hs.le) (hnrm u)

end Cells

/-- **The bounds (e:four) from Lemma 15.4.** -/
theorem fourBoundsStep (τ : 𝒮.Ty) : 𝒮.FourBoundsStep τ := by
  intro η a c₁ θ₁ C₁ A₀ ct c₀ m₀ hc₁ hc₁'
  set N := Grid.meetMax (2 * (𝒮.T τ).n) c₁ with hN
  set q := CollData.mColl N m₀ with hq
  obtain ⟨r, hr⟩ := pow_unbounded_of_one_lt (max (max (2 ^ N * (4 * 2 ^ N) *
    |CollData.cColl 2 (2 ^ N) N (max c₀ 0) m₀|) (√(2 * max C₁ 1) * 3))
      (CoverData.cGlue N 2 (max C₁ 1) * 2 ^ ⌊C₁⌋₊ * 4)) (one_lt_two (α := ℝ))
  have hr1 := (max_lt_iff.1 hr).1
  have hCf : (1 : ℝ) ≤ 3 * r + q + 3 := by
    linarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r), (Nat.cast_nonneg q : (0 : ℝ) ≤ q)]
  refine ⟨3 * r + q + 3, hCf, fun C hC ε hε hCε Rτ s θ c D K h hs hrt hcp con y k hk => ?_⟩
  have hst : s ≤ c.t := (h.le_r.trans (mul_le_of_le_one_left h.r_pos.le hcp)).trans hrt
  have ht : 0 < c.t := hs.trans_le hst
  have hε1 : ε ≤ 1 := by linarith [le_mul_of_one_le_left hε.le hCf]
  have hsz := K.size_pos
  have hX : 2 ≤ C * (c.t / s) ^ ε := by
    nlinarith [Real.one_le_rpow ((_root_.one_le_div hs).2 hst) hε.le]
  have hL (S : (Grid.nerve K.A).S) : C * (c.t / Grid.size S) ^ ε =
      C * (c.t / s) ^ ε * (Grid.size S / s) ^ (-ε) := by
    have h1 := hsz S
    rw [Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity), inv_div, mul_assoc,
      ← Real.mul_rpow (by positivity) (by positivity), div_mul_div_cancel₀ hs.ne']
  have hL1 (S : (Grid.nerve K.A).S) : 1 ≤ C * (c.t / Grid.size S) ^ ε := by
    nlinarith [Real.one_le_rpow ((_root_.one_le_div (hsz S)).2 ((K.size_le_s S).trans hst)) hε.le]
  -- the losses are comparable, too
  have hLc {S S' : (Grid.nerve K.A).S} (h1 : Grid.size S ≤ 2 * Grid.size S') :
      C * (c.t / Grid.size S') ^ ε ≤ 2 * (C * (c.t / Grid.size S) ^ ε) := by
    have := hsz S; have := hsz S'
    have h2 : (c.t / Grid.size S') ^ ε ≤ 2 * (c.t / Grid.size S) ^ ε := by
      calc _ ≤ (2 * (c.t / Grid.size S)) ^ ε := by
            refine Real.rpow_le_rpow (by positivity) ?_ hε.le
            rw [mul_div_assoc', div_le_div_iff₀ (hsz S') (hsz S)]
            nlinarith
        _ = 2 ^ ε * (c.t / Grid.size S) ^ ε := Real.mul_rpow two_pos.le (by positivity)
        _ ≤ _ := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            exact (Real.rpow_le_rpow_of_exponent_le one_le_two hε1).trans_eq (Real.rpow_one 2)
    nlinarith
  have hcs := K.grid.comparable_size
  exact Cells.fourBounds con hc₁ hc₁'.le hs hL1 hL hX ⟨fun S => one_pos.trans_le (hL1 S),
    fun S S' hS => hLc (hcs.ge S S' hS), fun S S' hS => hLc (hcs.le S S' hS)⟩ (le_max_right c₀ 0)
    (fun S => (hk S).mono_const (le_max_left c₀ 0) (hsz S).le (zero_le_one.trans (hL1 S))) rfl hq
    (max_lt_iff.1 hr1).1.le (max_lt_iff.1 hr1).2.le (max_lt_iff.1 hr).2.le le_rfl hε hCε

end Setting

end Induction

end LeanBridge
