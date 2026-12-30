/-
Context (true and complete): pure mathematics (L² forms on Riemannian manifolds, Hodge theory, in
Lean 4). Nothing here concerns cryptography or security.

Claim 3.2, part 1: the complex of all cochains of a covering with values in the forms with
coefficients in `L²_loc`, and the descent: if the Leray spectral sequence of the covering
degenerates, then the classes of the leading term of a total boundary are a boundary
(`Scheme.IsTot.descent`).
-/
import LeanBridge.Collation
import LeanBridge.Degrees

open Set Filter MeasureTheory Module Bundle TopologicalSpace
open scoped Manifold Topology ENNReal NNReal

local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace LeanBridge

open Collation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [MeasurableSpace M]
  [BorelSpace M] [IsManifold I ∞ M] [BoundarylessManifold I M] [SecondCountableTopology M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
  {ι : Type*} [Fintype ι] [LinearOrder ι] {𝒩 : LeanCore.Nerve ι}
/-! ### The definitions of the statement -/

open Classical in
/-- The differential of Čech on the cochains with values in the cohomology `H^q` of the open sets
`U i` of a decreasing family. -/
noncomputable def cechD (U : 𝒩.S → Opens M) (hU : ∀ i j, i ≤ j → U j ≤ U i) {q : ℕ}
    (x : ∀ i, DeRhamCohomologyOn I ℂ q ℂ (U i).isOpen) (j : 𝒩.S) :
    DeRhamCohomologyOn I ℂ q ℂ (U j).isOpen :=
  ∑ i, LeanCore.eps i.1 j.1 •
    if hij : i ≤ j then DeRhamCohomologyOn.restrict (hU i j hij) (x i) else 0

/-- **The Leray spectral sequence of the covering `U` degenerates**, in terms of cochains: every
cocycle `x` of the covering, of degree `p`, with values in `H^q`, is the leading term of a cycle `w`
of the complex of all cochains with values in the smooth forms. (`x` is in `E_2^{p,q}`; that `w`
exists means that all differentials `d_2, d_3, …` vanish on `x`.) A simplex with `p + 1` vertices
has degree `p`. -/
def LerayDegenerates (U : 𝒩.S → Opens M) (hU : ∀ i j, i ≤ j → U j ≤ U i) : Prop :=
  ∀ (p : ℕ) (q : Fin (finrank ℝ E + 1)) (x : ∀ i, DeRhamCohomologyOn I ℂ q ℂ (U i).isOpen),
    (∀ i, i.1.card ≠ p + 1 → x i = 0) → cechD U hU x = 0 →
    ∃ w : ∀ i, ∀ n : Fin (finrank ℝ E + 1), smoothForms I ℂ ℂ (U i) n,
      (deRhamDiagram I ℂ ℂ U fun i j hij => hU i j hij.le).D w = 0 ∧
      (∀ i (n : Fin (finrank ℝ E + 1)), i.1.card + n ≠ p + 1 + q → w i n = 0) ∧
      (∀ i, i.1.card < p + 1 → w i = 0) ∧
      ∀ i, i.1.card = p + 1 → ∃ hc, x i = DeRhamCohomologyOn.mk ⟨(w i q).1, hc⟩

namespace Scheme

section

/-! ### Forms on the sets of a covering, up to null sets -/

section spaces

variable (I) (O : Opens M) (n : ℕ)

/-- The forms which are zero almost everywhere on `O`. -/
def nullForms : Submodule ℂ (Form I M ℂ n) where
  carrier := {u | ∀ᵐ x ∂riemannianVolume I M, x ∈ O → u x = 0}
  zero_mem' := (.of_forall fun _ _ => rfl : ∀ᵐ x ∂riemannianVolume I M, x ∈ O → _ = _)
  add_mem' {u v} (h : ∀ᵐ x ∂riemannianVolume I M, x ∈ O → u x = 0)
      (h' : ∀ᵐ x ∂riemannianVolume I M, x ∈ O → v x = 0) := by
    filter_upwards [h, h'] with x hx hx' hxO
    exact (congrArg₂ _ (hx hxO) (hx' hxO)).trans (add_zero _)
  smul_mem' c u (h : ∀ᵐ x ∂riemannianVolume I M, x ∈ O → u x = 0) :=
    h.mono fun x hx hxO => (congrArg _ (hx hxO)).trans (smul_zero c)

/-- The forms with coefficients in `L²_loc(O)`. -/
def locForms : Submodule ℂ (Form I M ℂ n) where
  carrier := {u | LocMemLpFormOn I u 2 (riemannianVolume I M) (O : Set M)}
  zero_mem' := .zero
  add_mem' h h' := h.add h'
  smul_mem' c _ h := h.const_smul c

/-- The pairs `(u, v)` with `du = v` weakly on `O`. -/
def derivPairs : Submodule ℂ (Form I M ℂ n × Form I M ℂ (n + 1)) where
  carrier := {u | MHasWeakExtDeriv I (O : Set M) u.1 u.2}
  zero_mem' := .zero O.isOpen
  add_mem' h h' := h.add h'
  smul_mem' c _ h := h.const_smul c

/-- The exact forms, `LpForm.locExact`, for the volume and complex scalars. -/
noncomputable abbrev exForms : Submodule ℂ (Form I M ℂ n) :=
  LpForm.locExact I ℂ (riemannianVolume I M) ℂ O.isOpen n

/-- The closed forms, `LpForm.locClosed`, for the volume and complex scalars. -/
noncomputable abbrev clForms : Submodule ℂ (Form I M ℂ n) :=
  LpForm.locClosed I ℂ n (riemannianVolume I M) ℂ O.isOpen

end spaces

variable {O O' : Opens M} {n : ℕ} {u u' : Form I M ℂ n} {v v' : Form I M ℂ (n + 1)}

theorem mem_nullForms {O : Opens M} {n : ℕ} {u : Form I M ℂ n} :
    u ∈ nullForms I O n ↔ ∀ᵐ x ∂riemannianVolume I M, x ∈ O → u x = 0 := Iff.rfl

theorem mem_nullForms_of_forall (h : ∀ x ∈ O, u x = 0) : u ∈ nullForms I O n :=
  mem_nullForms.2 (.of_forall h)

theorem nullForms_mono (h : O' ≤ O) (hu : u ∈ nullForms I O n) : u ∈ nullForms I O' n :=
  (mem_nullForms.1 hu).mono fun _ hx hxO => hx (h hxO)

theorem locForms_mono (h : O' ≤ O) (hu : u ∈ locForms I O n) : u ∈ locForms I O' n :=
  LocMemLpFormOn.mono hu h

theorem derivPairs_mono (h : O' ≤ O) (hu : (u, v) ∈ derivPairs I O n) :
    (u, v) ∈ derivPairs I O' n :=
  MHasWeakExtDeriv.mono hu h O'.isOpen

theorem derivPairs_congr (hu : (u, v) ∈ derivPairs I O n) (h : u - u' ∈ nullForms I O n)
    (h' : v - v' ∈ nullForms I O (n + 1)) : (u', v') ∈ derivPairs I O n :=
  MHasWeakExtDeriv.congr_ae hu (isLocallyHaarOn_riemannianVolume (I := I) (M := M))
    (subset_univ _) ((mem_nullForms.1 h).mono fun _ hx hxO => sub_eq_zero.1 (hx hxO))
    ((mem_nullForms.1 h').mono fun _ hx hxO => sub_eq_zero.1 (hx hxO))

theorem nullForms_le_exForms : nullForms I O n ≤ exForms I O n := fun _ hu =>
  LpForm.mem_locExact_of_ae_eq_zero (isLocallyHaarOn_riemannianVolume (I := I) (M := M))
    (subset_univ _) hu

theorem mem_clForms : u ∈ clForms I O n ↔ u ∈ locForms I O n ∧ (u, 0) ∈ derivPairs I O n := Iff.rfl

theorem mem_exForms_succ : v ∈ exForms I O (n + 1) ↔ v ∈ locForms I O (n + 1) ∧
    ∃ u, u ∈ locForms I O n ∧ (u, v) ∈ derivPairs I O n := Iff.rfl

theorem exForms_le_clForms : exForms I O n ≤ clForms I O n := by
  cases n with
  | zero =>
    intro u (hu : u ∈ nullForms I O 0)
    refine ⟨LocMemLpFormOn.zero.congr_ae
      ((mem_nullForms.1 hu).mono fun _ hx hxO => (hx hxO).symm), ?_⟩
    exact derivPairs_congr (Submodule.zero_mem (derivPairs I O 0))
      (u' := u) (v' := 0) (by simpa using neg_mem hu) (by simp)
  | succ n => exact fun _ ⟨hu, _, _, h⟩ => ⟨hu, h.weak_dd⟩

theorem exForms_mono {O O' : Opens M} (h : O' ≤ O) : ∀ {n : ℕ} {u : Form I M ℂ n},
    u ∈ exForms I O n → u ∈ exForms I O' n
  | 0, _, hu => nullForms_mono h hu
  | _ + 1, _, ⟨hu, v, hv, hd⟩ => ⟨locForms_mono h hu, v, locForms_mono h hv, derivPairs_mono h hd⟩

/-! ### Cochains -/

/-- The differential of Čech on cochains with values in the forms: `(δ a)_J = ∑ ± a_I`. The forms
are defined on `M`, so that there is no restriction in the formula. -/
noncomputable def cδ : (𝒩.S → Form I M ℂ n) →ₗ[ℂ] (𝒩.S → Form I M ℂ n) :=
  LinearMap.pi fun j => ∑ i, LeanCore.eps i.1 j.1 • LinearMap.proj i

theorem cδ_apply (a : 𝒩.S → Form I M ℂ n) (j : 𝒩.S) :
    cδ a j = ∑ i, LeanCore.eps i.1 j.1 • a i := by simp [cδ]

end

section

variable {O O' : Opens M} {n : ℕ}

/-- `δ² = 0`. -/
theorem cδ_cδ (a : 𝒩.S → Form I M ℂ n) : cδ (cδ a) = 0 := by
  funext l
  simp only [cδ_apply, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [← Finset.sum_smul, Finset.sum_congr rfl fun j _ => mul_comm (LeanCore.eps j.1 l.1) _,
    LeanCore.eps_eps_nerve, zero_smul]

/-- The value of `δ a` on a simplex with `c + 1` vertices depends only on the values of `a` on
simplices with `c` vertices. -/
theorem cδ_congr {a b : 𝒩.S → Form I M ℂ n} {j : 𝒩.S}
    (h : ∀ i, i ≤ j → j.1.card = i.1.card + 1 → a i = b i) : cδ a j = cδ b j := by
  rw [cδ_apply, cδ_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h0 : LeanCore.eps i.1 j.1 = 0
  · rw [h0, zero_smul, zero_smul]
  · rw [h i (LeanCore.eps_lt h0).le (LeanCore.eps_card h0)]

theorem cδ_eq_zero {a : 𝒩.S → Form I M ℂ n} {j : 𝒩.S}
    (h : ∀ i, i ≤ j → j.1.card = i.1.card + 1 → a i = 0) : cδ a j = 0 :=
  (cδ_congr (b := 0) h).trans (by rw [map_zero]; rfl)

/-- `δ a` has at `j` all the properties of the `a i`, `i ≤ j`, which are closed under sums. -/
theorem cδ_mem {a : 𝒩.S → Form I M ℂ n} {j : 𝒩.S} {S : Submodule ℂ (Form I M ℂ n)}
    (h : ∀ i, i ≤ j → j.1.card = i.1.card + 1 → a i ∈ S) : cδ a j ∈ S := by
  rw [cδ_apply]
  refine sum_mem fun i _ => ?_
  by_cases h0 : LeanCore.eps i.1 j.1 = 0
  · rw [h0, zero_smul]
    exact zero_mem _
  · exact zsmul_mem (h i (LeanCore.eps_lt h0).le (LeanCore.eps_card h0)) _

theorem cδ_mem_derivPairs {a : 𝒩.S → Form I M ℂ n} {b : 𝒩.S → Form I M ℂ (n + 1)} {j : 𝒩.S}
    (h : ∀ i, i ≤ j → (a i, b i) ∈ derivPairs I O n) : (cδ a j, cδ b j) ∈ derivPairs I O n := by
  have h1 : (cδ a j, cδ b j) = ∑ i, LeanCore.eps i.1 j.1 • (a i, b i) := by
    rw [cδ_apply, cδ_apply]
    refine Prod.ext ?_ ?_
    · simp [Prod.fst_sum]
    · simp [Prod.snd_sum]
  rw [h1]
  refine sum_mem fun i _ => ?_
  by_cases h0 : LeanCore.eps i.1 j.1 = 0
  · rw [h0, zero_smul]
    exact zero_mem _
  · exact zsmul_mem (h i (LeanCore.eps_lt h0).le) _

/-- The sign `(-1)^p` of a simplex with `p + 1` vertices. -/
def sg (i : 𝒩.S) : ℤ := (-1) ^ 𝒩.idx.rk i

theorem sg_mul_sg (i : 𝒩.S) : sg i * sg i = 1 := by
  rw [sg, ← mul_pow, neg_one_mul, neg_neg, one_pow]

theorem sg_smul_sg {A : Type*} [AddCommGroup A] (i : 𝒩.S) (a : A) : sg i • sg i • a = a := by
  rw [smul_smul, sg_mul_sg, one_smul]

theorem sg_of_eps {i j : 𝒩.S} (h : LeanCore.eps i.1 j.1 ≠ 0) : sg j = -sg i := by
  rw [sg, sg, 𝒩.eps_rk h, pow_succ, mul_neg_one]

theorem sg_eq_of_card {i j : 𝒩.S} (h : i.1.card = j.1.card) : sg i = sg j :=
  congrArg (fun k => (-1 : ℤ) ^ (k - 1)) h

variable (U : 𝒩.S → Opens M)

/-- **The total differential of a cochain of forms**, up to null sets. The cochain `w` has in all
degrees `n` and on all simplices `i` a component `w n i`, a form on `M` of which only the values on
`U i` matter. The structure says that `D w = z`, `D = δ + (-1)^p d`, where `d` is the weak
derivative, and that all components of `w` and `z` are in `L²_loc`. -/
structure IsTot (w z : ∀ n, 𝒩.S → Form I M ℂ n) : Prop where
  loc : ∀ n i, w n i ∈ locForms I (U i) n
  locz : ∀ n i, z n i ∈ locForms I (U i) n
  zero : ∀ i, z 0 i - cδ (w 0) i ∈ nullForms I (U i) 0
  succ : ∀ n i, (w n i, sg i • (z (n + 1) i - cδ (w (n + 1)) i)) ∈ derivPairs I (U i) n

variable {U} {w w' z z' : ∀ n, 𝒩.S → Form I M ℂ n}

theorem IsTot.sub (h : IsTot U w z) (h' : IsTot U w' z') : IsTot U (w - w') (z - z') where
  loc n i := sub_mem (h.loc n i) (h'.loc n i)
  locz n i := sub_mem (h.locz n i) (h'.locz n i)
  zero i := by
    have h1 := sub_mem (h.zero i) (h'.zero i)
    rwa [show z 0 i - cδ (w 0) i - (z' 0 i - cδ (w' 0) i) = (z - z') 0 i - cδ ((w - w') 0) i by
      rw [Pi.sub_apply (f := w), map_sub]; simp only [Pi.sub_apply]; abel] at h1
  succ n i := by
    have h1 := sub_mem (h.succ n i) (h'.succ n i)
    rwa [Prod.mk_sub_mk, ← smul_sub,
      show z (n + 1) i - cδ (w (n + 1)) i - (z' (n + 1) i - cδ (w' (n + 1)) i) =
        (z - z') (n + 1) i - cδ ((w - w') (n + 1)) i by
      rw [Pi.sub_apply (f := w), map_sub]; simp only [Pi.sub_apply]; abel] at h1

theorem IsTot.zsmul (h : IsTot U w z) (c : ℤ) : IsTot U (c • w) (c • z) where
  loc n i := zsmul_mem (h.loc n i) c
  locz n i := zsmul_mem (h.locz n i) c
  zero i := by
    have h1 := zsmul_mem (h.zero i) c
    rwa [show c • (z 0 i - cδ (w 0) i) = (c • z) 0 i - cδ ((c • w) 0) i by
      rw [Pi.smul_apply c w, map_zsmul, smul_sub]; rfl] at h1
  succ n i := by
    have h1 := zsmul_mem (h.succ n i) c
    rwa [Prod.smul_mk, smul_comm c (sg i),
      show c • (z (n + 1) i - cδ (w (n + 1)) i) = (c • z) (n + 1) i - cδ ((c • w) (n + 1)) i by
      rw [Pi.smul_apply c w, map_zsmul, smul_sub]; rfl] at h1

theorem IsTot.congr_right (h : IsTot U w z) (hz : z = z') : IsTot U w z' := hz ▸ h

/-- The total differential of a total differential is zero: if `d (v n i) = e (n + 1) i`, then the
cochain `δ v + (-1)^p e` is a cycle. -/
theorem isTot_of_deriv (hU : ∀ i j, i ≤ j → U j ≤ U i) {v e : ∀ n, 𝒩.S → Form I M ℂ n}
    (hv : ∀ n i, v n i ∈ locForms I (U i) n) (he : ∀ n i, e n i ∈ locForms I (U i) n)
    (h0 : ∀ i, e 0 i = 0) (h : ∀ n i, (v n i, e (n + 1) i) ∈ derivPairs I (U i) n) :
    IsTot U (fun n i => cδ (v n) i + sg i • e n i) 0 := by
  -- `δ (δ v + (-1)^p e) = - (-1)^p δ e`
  have h1 (n : ℕ) (i : 𝒩.S) :
      cδ (fun i => cδ (v n) i + sg i • e n i) i = -sg i • cδ (e n) i := by
    rw [show (fun i => cδ (v n) i + sg i • e n i) = cδ (v n) + fun i => sg i • e n i from rfl,
      map_add, cδ_cδ, zero_add, cδ_apply, cδ_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases h0 : LeanCore.eps k.1 i.1 = 0
    · rw [h0, zero_smul, zero_smul, smul_zero]
    · rw [sg_of_eps h0, neg_neg, smul_comm]
  refine ⟨fun n i => add_mem (cδ_mem fun k hk _ => locForms_mono (hU k i hk) (hv n k))
    (zsmul_mem (he n i) _), fun n i => zero_mem _, fun i => ?_, fun n i => ?_⟩
  · rw [h1, cδ_eq_zero fun k _ _ => h0 k, smul_zero, sub_zero]
    exact zero_mem _
  · rw [h1, show ((0 : ∀ n, 𝒩.S → Form I M ℂ n) (n + 1) i) = 0 from rfl, zero_sub, neg_smul,
      neg_neg,      sg_smul_sg]
    have h2 : (cδ (v n) i, cδ (e (n + 1)) i) ∈ derivPairs I (U i) n :=
      cδ_mem_derivPairs fun k hk => derivPairs_mono (hU k i hk) (h n k)
    have h3 : (e n i, 0) ∈ derivPairs I (U i) n := by
      cases n with
      | zero => rw [h0]; exact zero_mem _
      | succ n => exact MHasWeakExtDeriv.weak_dd (h n i)
    simpa using add_mem h2 (zsmul_mem h3 (sg i))

/-- `D w = z` says in particular that `z - δ w` is exact. -/
theorem IsTot.sub_mem_exForms (hU : ∀ i j, i ≤ j → U j ≤ U i) (h : IsTot U w z) :
    ∀ n i, z n i - cδ (w n) i ∈ exForms I (U i) n
  | 0, i => nullForms_le_exForms (h.zero i)
  | n + 1, i => by
    have h1 := zsmul_mem (h.succ n i) (sg i)
    rw [Prod.smul_mk, sg_smul_sg] at h1
    exact ⟨sub_mem (h.locz (n + 1) i) (cδ_mem fun k hk _ => locForms_mono (hU k i hk)
      (h.loc (n + 1) k)), _, zsmul_mem (h.loc n i) (sg i), h1⟩

/-- `d (w n i) = 0` if `z - δ w` is zero on `U i` in the next degree. -/
theorem IsTot.mem_clForms (h : IsTot U w z) {n : ℕ} {i : 𝒩.S}
    (h' : z (n + 1) i - cδ (w (n + 1)) i ∈ nullForms I (U i) (n + 1)) :
    w n i ∈ clForms I (U i) n :=
  ⟨h.loc n i, derivPairs_congr (h.succ n i) (by rw [sub_self]; exact zero_mem _)
    (by
    have h1 := zsmul_mem h' (sg i)
    rwa [← sub_zero (sg i • _)] at h1)⟩

end

section

/-! ### The classes of cochains of closed forms -/

/-- The class of a closed form, as a linear map. -/
noncomputable def clsL (O : Opens M) (n : ℕ) :
    clForms I O n →ₗ[ℂ] DeRhamCohomologyOn I ℂ n ℂ O.isOpen where
  toFun u := cls O u.1 u.2
  map_add' u v := cls_add u.2 v.2
  map_smul' c u := cls_smul u.2 c

theorem clsL_apply {O : Opens M} {n : ℕ} (u : clForms I O n) : clsL O n u = cls O u.1 u.2 := rfl

variable {U : 𝒩.S → Opens M} (hU : ∀ i j, i ≤ j → U j ≤ U i)

/-- The class of `δ a` is the differential of Čech of the classes of `a`. -/
theorem cechD_cls {n : ℕ} {a : 𝒩.S → Form I M ℂ n} (ha : ∀ i, a i ∈ clForms I (U i) n) (j : 𝒩.S) :
    cechD U hU (fun i => cls (U i) (a i) (ha i)) j =
      cls (U j) (cδ a j) (cδ_mem fun i hi _ => LpForm.locClosed_mono _ (hU i j hi) (ha i)) := by
  classical
  let b : 𝒩.S → clForms I (U j) n := fun i =>
    if h : i ≤ j then ⟨a i, LpForm.locClosed_mono (U j).isOpen (hU i j h) (ha i)⟩ else 0
  have h1 : (⟨cδ a j, cδ_mem fun i hi _ => LpForm.locClosed_mono _ (hU i j hi) (ha i)⟩ :
      clForms I (U j) n) = ∑ i, LeanCore.eps i.1 j.1 • b i := by
    refine Subtype.ext ?_
    refine (cδ_apply a j).trans (Eq.trans ?_ (AddSubmonoidClass.coe_finsetSum _ _).symm)
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h0 : LeanCore.eps i.1 j.1 = 0
    · rw [h0, zero_smul, zero_smul]; rfl
    · have h : i ≤ j := (LeanCore.eps_lt h0).le
      simp [b, h]
  refine Eq.trans ?_ (congrArg (clsL (U j) n) h1).symm
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_zsmul]
  by_cases h : i ≤ j
  · simp only [b, dite_eq_left h]
    exact congrArg _ (restrict_cls (ha i) (hU i j h))
  · simp only [b, dite_eq_right h, map_zero]

/-- The differential of the complex of the smooth cochains, at a point of `U j`, in degree `n`. -/
theorem deRhamDiagram_D_apply (W : ∀ i, ∀ n : Fin (finrank ℝ E + 1), smoothForms I ℂ ℂ (U i) n)
    (j : 𝒩.S) (n : Fin (finrank ℝ E + 1)) {x : M} (hx : x ∈ U j) :
    ((deRhamDiagram I ℂ ℂ U fun i j hij => hU i j hij.le).D W j n).1 x =
      sg j • (((deRhamDiagram I ℂ ℂ U fun i j hij => hU i j hij.le).d j (W j)) n).1 x +
        cδ (fun i => (W i n).1) j x := by
  let ev : (∀ n : Fin (finrank ℝ E + 1), smoothForms I ℂ ℂ (U j) n) →+
      TangentSpace I x [⋀^Fin n]→L[ℝ] ℂ := AddMonoidHom.mk' (fun ω => (ω n).1 x) fun _ _ => rfl
  refine (congrArg ev (LeanCore.Diagram.D_apply _ W j)).trans ?_
  rw [map_add, map_zsmul, map_sum]
  refine congrArg (sg j • (((deRhamDiagram I ℂ ℂ U fun i j hij => hU i j hij.le).d j
    (W j)) n).1 x + ·) ?_
  rw [cδ_apply, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_zsmul]
  by_cases h0 : LeanCore.eps i.1 j.1 = 0
  · rw [h0, zero_smul, zero_smul]; rfl
  · rw [LeanCore.Diagram.rr_of_lt _ (show i < j from LeanCore.eps_lt h0)]
    exact congrArg (LeanCore.eps i.1 j.1 • ·) (cut_of_mem (ω := (W i n).1) hx)

/-- A cycle of the complex of the smooth cochains, as a cochain of forms. -/
theorem isTot_of_smooth {W : ∀ i, ∀ n : Fin (finrank ℝ E + 1), smoothForms I ℂ ℂ (U i) n}
    (hW : (deRhamDiagram I ℂ ℂ U fun i j hij => hU i j hij.le).D W = 0) :
    IsTot U (fun n i => if h : n < finrank ℝ E + 1 then (W i ⟨n, h⟩).1 else 0) 0 := by
  -- the equation on `U j`, in degree `n`
  have h1 (j : 𝒩.S) (n : Fin (finrank ℝ E + 1)) {x : M} (hx : x ∈ U j) :
      sg j • (((deRhamDiagram I ℂ ℂ U fun i j hij => hU i j hij.le).d j (W j)) n).1 x +
        cδ (fun i => (W i n).1) j x = 0 := by
    rw [← deRhamDiagram_D_apply hU W j n hx, hW]
    rfl
  have h3 (n : ℕ) (h : n < finrank ℝ E + 1) (j : 𝒩.S) :
      cδ (fun i => if h : n < finrank ℝ E + 1 then (W i ⟨n, h⟩).1 else 0) j =
        cδ (fun i => (W i ⟨n, h⟩).1) j := cδ_congr fun i _ _ => dite_eq_left h
  refine ⟨fun n i => ?_, fun _ _ => zero_mem _, fun j => ?_, fun n j => ?_⟩
  · split_ifs with h
    · exact smoothForms.locMemLp _
    · exact zero_mem _
  · refine mem_nullForms_of_forall fun x hx => ?_
    have h4 := h1 j 0 hx
    rw [h3 0 (Nat.succ_pos _)]
    refine (zero_sub _).trans (neg_eq_zero.2 ?_)
    refine Eq.trans ?_ h4
    refine (zero_add _).symm.trans (congrArg (· + _) ?_)
    exact (smul_zero _).symm
  · by_cases h : n + 1 < finrank ℝ E + 1
    · have h' : n < finrank ℝ E + 1 := (Nat.lt_succ_self n).trans h
      rw [dite_eq_left h', h3 (n + 1) h]
      refine derivPairs_congr (smoothForms.hasWeakDeriv le_rfl (W j ⟨n, h'⟩))
        (by rw [sub_self]; exact zero_mem _) (mem_nullForms_of_forall fun x hx => ?_)
      have h4 := h1 j ⟨n + 1, h⟩ hx
      have h5 : (((deRhamDiagram I ℂ ℂ U fun i j hij => hU i j hij.le).d j (W j))
          ⟨n + 1, h⟩).1 x = mextDeriv I (W j ⟨n, h'⟩).1 x := cut_of_mem hx
      rw [h5] at h4
      have h6 : cδ (fun i => (W i ⟨n + 1, h⟩).1) j x = -(sg j • mextDeriv I (W j ⟨n, h'⟩).1 x) :=
        eq_neg_of_add_eq_zero_right h4
      refine sub_eq_zero.2 ?_
      have h7 : sg j • ((0 : ∀ n, 𝒩.S → Form I M ℂ n) (n + 1) j x -
          cδ (fun i => (W i ⟨n + 1, h⟩).1) j x) = mextDeriv I (W j ⟨n, h'⟩).1 x := by
        rw [h6, sub_neg_eq_add]
        exact (congrArg (sg j • ·) (zero_add _)).trans (sg_smul_sg j _)
      exact h7.symm
    · by_cases h' : n < finrank ℝ E + 1
      · rw [dite_eq_left h']
        refine derivPairs_congr (smoothForms.hasWeakDeriv le_rfl (W j ⟨n, h'⟩))
          (by rw [sub_self]; exact zero_mem _) ?_
        rw [form_eq_zero (by omega) (_ - _)]
        exact zero_mem _
      · rw [dite_eq_right h', form_eq_zero (by omega) (_ • _)]
        exact zero_mem _

/-! ### The descent -/

/-- The part of a cochain on the simplices with `c` vertices, and its differential. -/
theorem cδ_leading_of_card {n c : ℕ} (a : 𝒩.S → Form I M ℂ n) {j : 𝒩.S} (hj : j.1.card = c + 1) :
    cδ (fun i => if i.1.card = c then a i else 0) j = cδ a j :=
  cδ_congr fun _ _ hi => ite_eq_left (by omega)

theorem cδ_leading_of_card_ne {n c : ℕ} (a : 𝒩.S → Form I M ℂ n) {j : 𝒩.S}
    (hj : j.1.card ≠ c + 1) : cδ (fun i => if i.1.card = c then a i else 0) j = 0 :=
  cδ_eq_zero fun _ _ hi => ite_eq_right (by omega)

include hU in
/-- Let `D w = z`, where `w` is zero on the simplices with fewer than `c` vertices and `z` on those
with `c` vertices. Then the part of `w` on the simplices with `c` vertices is closed. -/
theorem IsTot.leading_mem_clForms {p c : ℕ} {w z : ∀ n, 𝒩.S → Form I M ℂ n} (h : IsTot U w z)
    (hz : ∀ n i, i.1.card ≠ p + 1 → z n i = 0) (hc : c ≤ p)
    (hw : ∀ n i, i.1.card < c → w n i ∈ nullForms I (U i) n) (n : ℕ) (i : 𝒩.S) :
    (if i.1.card = c then w n i else 0) ∈ clForms I (U i) n := by
  split_ifs with hi
  · refine h.mem_clForms ?_
    rw [hz _ i (by omega), zero_sub]
    exact neg_mem (cδ_mem fun k hk hk' => nullForms_mono (hU k i hk) (hw _ k (by omega)))
  · exact zero_mem _

/-- Two closed forms with the same class differ by an exact form. -/
theorem sub_mem_exForms_of_cls_eq {O : Opens M} {n : ℕ} {u v : Form I M ℂ n}
    (hu : u ∈ clForms I O n) (hv : v ∈ clForms I O n) (h : cls O u hu = cls O v hv) :
    u - v ∈ exForms I O n := by
  refine (cls_eq_zero_iff (sub_mem hu hv)).1 ?_
  exact (map_sub (clsL O n) ⟨u, hu⟩ ⟨v, hv⟩).trans (sub_eq_zero.2 h)

theorem IsTot.sum {κ : Type*} (s : Finset κ) {f : κ → ∀ n, 𝒩.S → Form I M ℂ n}
    (h : ∀ k ∈ s, IsTot U (f k) 0) : IsTot U (∑ k ∈ s, f k) 0 := by
  refine Finset.sum_induction f (fun w => IsTot U w 0) (fun w w' hw hw' => ?_) ?_ h
  · have h1 := hw.sub (hw'.zsmul (-1))
    rwa [neg_one_zsmul, neg_one_zsmul, neg_zero, sub_zero, sub_neg_eq_add] at h1
  · have h1 (n : ℕ) (i : 𝒩.S) : (0 : Form I M ℂ n) - cδ (0 : 𝒩.S → Form I M ℂ n) i = 0 := by
      rw [map_zero]
      exact sub_self 0
    refine ⟨fun _ _ => zero_mem _, fun _ _ => zero_mem _, fun i => ?_, fun n i => ?_⟩
    · exact (h1 0 i).symm ▸ zero_mem (nullForms I (U i) 0)
    · have h2 : ((0, sg i • ((0 : Form I M ℂ (n + 1)) - cδ (0 : 𝒩.S → Form I M ℂ (n + 1)) i)) :
          Form I M ℂ n × Form I M ℂ (n + 1)) ∈ derivPairs I (U i) n := by
        rw [h1, smul_zero]
        exact zero_mem _
      exact h2

/-- **The descent.** Let `z` be a cochain in one Čech degree `p`, and let `z = D w`. If the spectral
sequence degenerates, the classes of `z` are a boundary: `z - δ y` is exact, for a cochain `y` of
closed forms in degree `p - 1`. In the statement `p` is the number of vertices minus 1, `w` is zero
on the simplices with fewer than `c` vertices, and `c + m = p`: the proof is an induction on `m`. -/
theorem IsTot.descent (s1 : LerayDegenerates (I := I) U hU) {p : ℕ} {w z : ∀ n, 𝒩.S → Form I M ℂ n}
    (h : IsTot U w z) (hz : ∀ n i, i.1.card ≠ p + 1 → z n i = 0) (m c : ℕ) (hc : c + m = p)
    (hc1 : 1 ≤ c) (hw : ∀ n i, i.1.card < c → w n i ∈ nullForms I (U i) n) :
    ∃ y : ∀ n, 𝒩.S → Form I M ℂ n, (∀ n i, y n i ∈ clForms I (U i) n) ∧
      (∀ n i, i.1.card ≠ p → y n i = 0) ∧ ∀ n i, z n i - cδ (y n) i ∈ exForms I (U i) n := by
  classical
  induction m generalizing w c with
  | zero =>
    obtain rfl : c = p := hc
    refine ⟨fun n i => if i.1.card = c then w n i else 0,
      fun n i => h.leading_mem_clForms hU hz le_rfl hw n i, fun n i hi => ite_eq_right hi,
      fun n i => ?_⟩
    by_cases hi : i.1.card = c + 1
    · rw [cδ_leading_of_card (w n) hi]
      exact h.sub_mem_exForms hU n i
    · rw [hz n i hi, cδ_leading_of_card_ne (w n) hi, sub_zero]
      exact zero_mem _
  | succ m ih =>
    have hcp : c < p := by omega
    -- the leading part `a` of `w` consists of closed forms, and `δ a` is exact
    let a : ∀ n, 𝒩.S → Form I M ℂ n := fun n i => if i.1.card = c then w n i else 0
    have ha : ∀ n i, a n i ∈ clForms I (U i) n := h.leading_mem_clForms hU hz hcp.le hw
    have ha' (n : ℕ) (j : 𝒩.S) : cδ (a n) j ∈ exForms I (U j) n := by
      by_cases hj : j.1.card = c + 1
      · have h1 := neg_mem (h.sub_mem_exForms hU n j)
        rwa [hz n j (by omega), zero_sub, neg_neg, ← cδ_leading_of_card (w n) hj] at h1
      · rw [cδ_leading_of_card_ne (w n) hj]
        exact zero_mem _
    -- the cycles with the same leading classes
    have h1 (q : Fin (finrank ℝ E + 1)) := s1 (c - 1) q
      (fun i => cls (U i) (a q i) (ha q i)) (fun i hi => (cls_eq_zero_iff _).2 (by
        rw [show a q i = 0 from ite_eq_right (by omega)]
        exact zero_mem _)) (funext fun j => (cechD_cls hU (ha q) j).trans
          ((cls_eq_zero_iff _).2 (ha' q j)))
    choose W hW1 hW2 hW3 hW4 using h1
    let W' : ∀ n, 𝒩.S → Form I M ℂ n :=
      ∑ q, fun n i => if h : n < finrank ℝ E + 1 then (W q i ⟨n, h⟩).1 else 0
    have hW : IsTot U W' 0 := .sum _ fun q _ => isTot_of_smooth hU (hW1 q)
    have hW' (n : ℕ) (i : 𝒩.S) :
        W' n i = ∑ q, if h : n < finrank ℝ E + 1 then (W q i ⟨n, h⟩).1 else 0 := by
      simp only [W', Finset.sum_apply]
    have hW0 (n : ℕ) (i : 𝒩.S) (hi : i.1.card < c) : W' n i = 0 := by
      rw [hW']
      refine Finset.sum_eq_zero fun q _ => ?_
      split_ifs with hn
      · rw [hW3 q i (by omega)]
        rfl
      · rfl
    have h2 (n : ℕ) (i : 𝒩.S) (hi : i.1.card = c) : w n i - W' n i ∈ exForms I (U i) n := by
      by_cases hn : n < finrank ℝ E + 1
      · obtain ⟨h3, h4⟩ := hW4 ⟨n, hn⟩ i (by omega)
        have h5 : W' n i = (W ⟨n, hn⟩ i ⟨n, hn⟩).1 := by
          rw [hW', Finset.sum_eq_single ⟨n, hn⟩ (fun q _ hq => ?_)
              fun h => (h (Finset.mem_univ _)).elim,
            dite_eq_left hn]
          rw [dite_eq_left hn, hW2 q i ⟨n, hn⟩ fun h => hq (Fin.ext (by simp at h ⊢; omega))]
          rfl
        have h6 := sub_mem_exForms_of_cls_eq (ha n i) _ (h4.trans (mk_eq_cls _))
        rwa [show a n i = w n i from ite_eq_left hi, ← h5] at h6
      · rw [form_eq_zero (by omega) (_ - _)]
        exact zero_mem _
    -- the primitives
    let e : ∀ n, 𝒩.S → Form I M ℂ n
      | 0, _ => 0
      | n + 1, i => if i.1.card = c then w (n + 1) i - W' (n + 1) i else 0
    have he (n : ℕ) (i : 𝒩.S) : e n i ∈ locForms I (U i) n := by
      cases n with
      | zero => exact zero_mem _
      | succ n =>
        simp only [e]
        split_ifs
        exacts [sub_mem (h.loc _ i) (hW.loc _ i), zero_mem _]
    have h3 (n : ℕ) (i : 𝒩.S) : ∃ v, v ∈ locForms I (U i) n ∧
        (v, e (n + 1) i) ∈ derivPairs I (U i) n ∧ (i.1.card ≠ c → v = 0) := by
      by_cases hi : i.1.card = c
      · obtain ⟨-, v, hv, hv'⟩ := h2 (n + 1) i hi
        exact ⟨v, hv, by
          rwa [show e (n + 1) i = w (n + 1) i - W' (n + 1) i from ite_eq_left hi],
          fun h => (h hi).elim⟩
      · refine ⟨0, zero_mem _, ?_, fun _ => rfl⟩
        simp only [e, ite_eq_right hi]
        exact zero_mem _
    choose v hv hve hv0 using h3
    have hD := isTot_of_deriv hU hv he (fun _ => rfl) hve
    have h4 := (h.sub hW).sub (hD.zsmul ((-1) ^ (c - 1)))
    rw [sub_zero, smul_zero, sub_zero] at h4
    refine ih h4 (c + 1) (by omega) (by omega) fun n i hi => ?_
    have h5 : cδ (v n) i = 0 := cδ_eq_zero fun k _ hk => hv0 n k (by omega)
    have h6 : (w - W' - (-1 : ℤ) ^ (c - 1) • fun n i => cδ (v n) i + sg i • e n i) n i =
        w n i - W' n i - (-1 : ℤ) ^ (c - 1) • sg i • e n i := by
      simp only [Pi.sub_apply, Pi.smul_apply, h5, zero_add]
    rw [h6]
    rcases (Nat.lt_succ_iff.1 hi).lt_or_eq with hi | hi
    · have h7 : e n i = 0 := by
        cases n with
        | zero => rfl
        | succ n => exact ite_eq_right hi.ne
      rw [h7, hW0 n i hi, smul_zero, smul_zero, sub_zero, sub_zero]
      exact hw n i hi
    · cases n with
      | zero =>
        rw [show e 0 i = 0 from rfl, smul_zero, smul_zero, sub_zero]
        exact h2 0 i hi
      | succ n =>
        have h7 : (-1 : ℤ) ^ (c - 1) = sg i := by rw [← hi]; rfl
        rw [h7, sg_smul_sg, show e (n + 1) i = w (n + 1) i - W' (n + 1) i from ite_eq_left hi,
          sub_self]
        exact zero_mem _

theorem cls_eq_of_sub_mem {O : Opens M} {n : ℕ} {u v : Form I M ℂ n}
    (hu : u ∈ clForms I O n) (hv : v ∈ clForms I O n) (h : u - v ∈ exForms I O n) :
    cls O u hu = cls O v hv := by
  have h1 := (cls_eq_zero_iff (sub_mem hu hv)).2 h
  exact sub_eq_zero.1 ((map_sub (clsL O n) ⟨u, hu⟩ ⟨v, hv⟩).symm.trans h1)

end

end Scheme

end LeanBridge
