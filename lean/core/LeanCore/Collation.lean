/-
Context (true and complete): formal proofs of lemmas in pure mathematics (homological algebra used
for square-integrable harmonic forms on moduli spaces of Higgs bundles).
Nothing here concerns cryptography, code-breaking or security.

Paper: study/note-hausel-all, Section 15.3: **Lemma 15.4 (collation)**, parts (i), (ii), (iii), and the
operation (a) "change of `j`", formula (15.3), of Section 15.1.

  * `CollData`       the data of Lemma 15.4
  * `collation_i`    part (i): `D² = 0`, chain maps `𝖱_Y`, `𝖲_Y`, `𝖲_Y 𝖱_Y = ` restriction
  * `collation_pointwise`  part (i), the pointwise bound
  * `collation_ii`   part (ii): the contraction onto `C(𝒩; 𝖧*)`, its orders and losses, `D_𝖤 = δ + μ₂ + …`
  * `collation_iii`  part (iii): `(C(𝒩; 𝖧*), D_𝖤)` is the minimal model of a diagram of de Rham complexes
  * `KContr`, `change_j`  the contractions which are allowed in (ii): the given one, or one changed by (15.3)
-/
import LeanCore.GlueBound
import LeanCore.Minimal

set_option linter.unusedSectionVars false

namespace LeanCore

open Finset TopologicalSpace
open scoped ENNReal

variable {𝕜 : Type*} [NormedField 𝕜] {X : Type*} [TopologicalSpace X]
variable {A : Opens X → Type*} [∀ O, SeminormedAddCommGroup (A O)] [∀ O, NormedSpace 𝕜 (A O)]
variable {V : Type*} [Fintype V] [LinearOrder V]

/-- The data of Lemma 15.4 (collation). `Om I = O_I^-`, `Op I = O_I^+`, `Y = Y₋`, `Yp = Y₊`. -/
structure CollData (F : FormSheaf 𝕜 X A) (𝒩 : Nerve V) (H : 𝒩.S → Type*)
    [∀ I, NormedAddCommGroup (H I)] [∀ I, NormedSpace 𝕜 (H I)] extends CoverData F 𝒩 where
  Op : 𝒩.S → Opens X
  hpm : ∀ I, Om I ≤ Op I
  /-- (15.9) `O_J^+ ⊂ O_I^-` for `I ⊊ J` -/
  nested : ∀ I J, I < J → Op J ≤ Om I
  Yp : Opens X
  hY : Y ≤ Yp
  /-- `O_a^+ ⊂ Y₊` for the vertices -/
  hYv : ∀ I, 𝒩.idx.rk I = 0 → Op I ≤ Yp
  /-- the size -/
  s : 𝒩.S → ℝ
  /-- the loss -/
  L : 𝒩.S → ℝ
  P : ∀ I, Pair (F.cx (Op I)) (F.cx (Om I)) (H I)
  P_res : ∀ I u, (P I).res u = F.res (hpm I) u
  k : ∀ I, PairContraction (P I) (s I) (L I)

namespace CollData

variable {F : FormSheaf 𝕜 X A} {𝒩 : Nerve V} {H : 𝒩.S → Type*}
  [∀ I, NormedAddCommGroup (H I)] [∀ I, NormedSpace 𝕜 (H I)] (C : CollData F 𝒩 H)

theorem Op_le (I : 𝒩.S) : C.Op I ≤ C.Yp := by
  by_cases h : 𝒩.idx.rk I = 0
  · exact C.hYv I h
  · obtain ⟨a, ha⟩ := 𝒩.ne I.1 I.2
    have hv : {a} ∈ 𝒩.simp :=
      𝒩.down I.1 I.2 {a} (Finset.singleton_subset_iff.mpr ha) (Finset.singleton_nonempty a)
    have hr : 𝒩.idx.rk ⟨{a}, hv⟩ = 0 := by change #({a} : Finset V) - 1 = 0; simp
    have hlt : (⟨{a}, hv⟩ : 𝒩.S) < I := by
      refine lt_of_le_of_ne (Finset.singleton_subset_iff.mpr ha) fun h1 => h ?_
      rw [← h1]; exact hr
    exact (C.nested _ _ hlt).trans ((C.hpm _).trans (C.hYv _ hr))

/-- the space `𝒦_I` -/
abbrev T (I : 𝒩.S) : Type _ := H I × (A (C.Op I) × A (C.Op I))

/-- The diagram of the complexes `𝒦_I` with the maps `r_{JI} = 𝖱_J ∘ res ∘ 𝖲_I`; that these are chain
maps with `r_{LJ} r_{JI} = r_{LI}` is part of the statement. -/
def diaK : Diagram 𝕜 𝒩 C.T where
  d I := PairContraction.DK 𝕜 (A (C.Op I)) (H I)
  dd _ := PairContraction.DK_DK
  r I J h := (C.k J).R ∘ₗ F.res (C.nested I J h) ∘ₗ (C.k I).S
  r_d I J h x := by
    simp only [LinearMap.comp_apply]
    rw [← (C.k I).S_chain, F.res_d, (C.k J).R_chain]
  r_r I J K h h' x := by
    simp only [LinearMap.comp_apply]
    rw [(C.k J).S_R, C.P_res, F.res_res, F.res_res]

/-- `𝖱_Y`: `(𝖱_Y u)_a = 𝖱_a (u|_{O_a^+})` for the vertices, `(𝖱_Y u)_I = 0` for `|I| ≥ 2` -/
def RY : A C.Yp →ₗ[𝕜] (∀ I, C.T I) :=
  LinearMap.pi fun I => if 𝒩.idx.rk I = 0 then (C.k I).R ∘ₗ F.res (C.Op_le I) else 0

/-- `𝖲_Y`: formula (15.10) with `c_I = 𝖲_I z_I` -/
noncomputable def SY : (∀ I, C.T I) →ₗ[𝕜] A C.Y :=
  C.toCoverData.S ∘ₗ LinearMap.pi fun I => (C.k I).S ∘ₗ LinearMap.proj I

theorem RY_zero {I : 𝒩.S} (h : 𝒩.idx.rk I = 0) (u : A C.Yp) :
    C.RY u I = (C.k I).R (F.res (C.Op_le I) u) := by simp [RY, h]
theorem RY_pos {I : 𝒩.S} (h : 𝒩.idx.rk I ≠ 0) (u : A C.Yp) : C.RY u I = 0 := by simp [RY, h]
theorem SY_apply (z : ∀ I, C.T I) : C.SY z = C.toCoverData.S fun I => (C.k I).S (z I) := rfl

/-- the signs of the two vertices of an edge cancel -/
theorem sum_eps_edge (J : 𝒩.S) (h : 𝒩.idx.rk J = 1) : ∑ I : 𝒩.S, eps I.1 J.1 = 0 := by
  have hc : #J.1 = 2 := by change #J.1 - 1 = 1 at h; omega
  have h1 := eps_eps (∅ : Finset V) J.1
  have h2 : ∀ K : Finset V, eps ∅ K * eps K J.1 = eps K J.1 := by
    intro K
    by_cases h0 : eps K J.1 = 0
    · rw [h0, mul_zero]
    · have hK : #K = 1 := by have := eps_card h0; omega
      obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hK
      have : eps ∅ {a} = 1 := by
        have h3 := eps_insert (I := (∅ : Finset V)) (a := a) (by simp)
        simpa using h3
      rw [this, one_mul]
  simp only [h2] at h1
  have h3 : ∑ I : 𝒩.S, eps I.1 J.1 = ∑ I ∈ 𝒩.simp, eps I J.1 :=
    Finset.sum_coe_sort 𝒩.simp (fun I => eps I J.1)
  rw [h3, ← h1]
  refine Finset.sum_subset (Finset.subset_univ _) fun I _ hI => ?_
  by_contra h0
  have hK : #I = 1 := by have := eps_card h0; omega
  exact hI (𝒩.down J.1 J.2 I (eps_lt h0).subset (Finset.card_pos.mp (by omega)))

/-- `𝖱_Y` is a chain map -/
theorem RY_chain (u : A C.Yp) : C.RY ((F.cx C.Yp).d u) = C.diaK.D (C.RY u) := by
  funext J
  rw [Diagram.D_apply]
  rcases Nat.lt_trichotomy (𝒩.idx.rk J) 1 with h | h | h
  · have h : 𝒩.idx.rk J = 0 := by omega
    rw [Finset.sum_eq_zero, add_zero, C.RY_zero h, C.RY_zero h, h, pow_zero, one_smul, F.res_d,
      (C.k J).R_chain]
    · rfl
    · intro I _
      by_cases h0 : eps I.1 J.1 = 0
      · rw [h0, zero_smul]
      · have := 𝒩.eps_rk h0; omega
  · rw [C.RY_pos (by omega), C.RY_pos (by omega), map_zero, smul_zero, zero_add]
    have h1 : ∀ I : 𝒩.S, eps I.1 J.1 • C.diaK.rr I J (C.RY u I)
        = eps I.1 J.1 • (C.k J).R (F.res (C.Op_le J) u) := by
      intro I
      by_cases h0 : eps I.1 J.1 = 0
      · rw [h0, zero_smul, zero_smul]
      · have hr : 𝒩.idx.rk I = 0 := by have := 𝒩.eps_rk h0; omega
        rw [Diagram.rr_of_lt _ (eps_lt h0), C.RY_zero hr]
        congr 1
        change (C.k J).R (F.res (C.nested I J (eps_lt h0)) ((C.k I).S ((C.k I).R _))) = _
        rw [(C.k I).S_R, C.P_res, F.res_res, F.res_res]
    simp only [h1]
    rw [← Finset.sum_smul, sum_eps_edge J h, zero_smul]
  · rw [C.RY_pos (by omega), C.RY_pos (by omega), map_zero, smul_zero, zero_add]
    refine (Finset.sum_eq_zero fun I _ => ?_).symm
    by_cases h0 : eps I.1 J.1 = 0
    · rw [h0, zero_smul]
    · have := 𝒩.eps_rk h0
      rw [C.RY_pos (by omega), map_zero, smul_zero]

/-- `𝖲_Y` is a chain map -/
theorem SY_chain (z : ∀ I, C.T I) : (F.cx C.Y).d (C.SY z) = C.SY (C.diaK.D z) := by
  rw [SY_apply, SY_apply, CoverData.S_chain]
  congr 1
  funext J
  rw [Diagram.D_apply, Diagram.D_apply, map_add, map_zsmul, map_sum]
  congr 1
  · congr 1
    exact (C.k J).S_chain (z J)
  · refine Finset.sum_congr rfl fun I _ => ?_
    rw [map_zsmul]
    by_cases h0 : eps I.1 J.1 = 0
    · rw [h0, zero_smul, zero_smul]
    · rw [Diagram.rr_of_lt _ (eps_lt h0), Diagram.rr_of_lt _ (eps_lt h0)]
      congr 1
      change F.res _ _ = (C.k J).S ((C.k J).R (F.res _ ((C.k I).S (z I))))
      rw [(C.k J).S_R, C.P_res, F.res_res]

/-- `𝖲_Y 𝖱_Y` is the restriction -/
theorem SY_RY (u : A C.Yp) : C.SY (C.RY u) = F.res C.hY u := by
  rw [SY_apply]
  refine C.toCoverData.S_vertices C.hY u _ (fun I h => ?_) fun I h B hB hB' => ?_
  · rw [C.RY_pos h, map_zero]
  · rw [C.RY_zero h, (C.k I).S_R, C.P_res, F.res_res, F.res_res]

/-- **Lemma 15.4 (i).**  `r_{LJ} r_{JI} = r_{LI}`, `D² = 0`, the chain maps `𝖱_Y` and `𝖲_Y`, and
`𝖲_Y 𝖱_Y = ` restriction. -/
theorem collation_i :
    (∀ I J K (h : I < J) (h' : J < K) x,
      C.diaK.r J K h' (C.diaK.r I J h x) = C.diaK.r I K (h.trans h') x) ∧
    C.diaK.D * C.diaK.D = 0 ∧
    (∀ u, C.RY ((F.cx C.Yp).d u) = C.diaK.D (C.RY u)) ∧
    (∀ z, (F.cx C.Y).d (C.SY z) = C.SY (C.diaK.D z)) ∧
    (∀ u, C.SY (C.RY u) = F.res C.hY u) ∧
    (∀ I u, 𝒩.idx.rk I = 0 → C.RY u I = (C.k I).R (F.res (C.Op_le I) u)) ∧
    (∀ I u, 𝒩.idx.rk I ≠ 0 → C.RY u I = 0) :=
  ⟨C.diaK.r_r, C.diaK.D_D, C.RY_chain, C.SY_chain, C.SY_RY, fun _ u h => C.RY_zero h u,
    fun _ u h => C.RY_pos h u⟩

open Classical in
/-- **Lemma 15.4 (i), the pointwise bound**: at every point `m` of `Y₋`,
`|𝖲_Y z| ≤ C Σ_I s_I^{-p(I)} |𝖲_I z_I|`, the sum over the `I` with `m` in the common support of the
`ρ_a`, `a ∈ I`; the constant depends only on the bound `K` of `p(I)` and on `C₀`, `C₁`. -/
theorem collation_pointwise {C₀ C₁ : ℝ} (hC₁ : 0 < C₁) (hC₀ : 0 < C₀) (hs : Comparable C₀ C.s)
    {K : ℕ} (hK : ∀ I, 𝒩.idx.rk I ≤ K)
    (hgrad : ∀ (a : V) (h : {a} ∈ 𝒩.simp), ∀ x ∈ C.Y, F.grad (C.ρ a) x ≤ C₁ / C.s ⟨{a}, h⟩)
    {m : X} (hm : m ∈ C.Y) (N : PointNorm F m) (z : ∀ I, C.T I) :
    N.ν C.Y hm (C.SY z) ≤ ENNReal.ofReal (CoverData.cGlue K C₀ C₁) *
      ∑ I : 𝒩.S, if h : ∀ a ∈ I.1, m ∈ tsupport (C.ρ a).1 then
        ENNReal.ofReal (C.s I ^ (-(𝒩.idx.rk I) : ℤ))
          * N.ν (C.Om I) (C.supp_sub I m hm h) ((C.k I).S (z I)) else 0 :=
  C.toCoverData.S_pointwise hC₁ hC₀ hs hK hgrad hm N _

end CollData

/-! ### The contractions of `𝒦` -/

section KContr

variable {Ap Am H : Type*} [SeminormedAddCommGroup Ap] [NormedSpace 𝕜 Ap]
  [SeminormedAddCommGroup Am] [NormedSpace 𝕜 Am] [NormedAddCommGroup H] [NormedSpace 𝕜 H]
  {Xp : FormCx 𝕜 Ap} {Xm : FormCx 𝕜 Am} {P : Pair Xp Xm H} {s L : ℝ}

open PairContraction in
/-- A contraction `(p_𝒦, j, k)` of `𝒦` onto `𝖧` with (15.2), such that `[𝖲 j x] = x`, with bounds
`|j x| ≤ c Lᵐ |x|` and `|k z| ≤ c Lᵐ s |z|`. -/
structure KContr (κ : PairContraction P s L) (j : H →ₗ[𝕜] H × (Ap × Ap))
    (k : Module.End 𝕜 (H × (Ap × Ap))) (c : ℝ) (m : ℕ) : Prop where
  contr : IsContraction (DK 𝕜 Ap H) 0 (pK 𝕜 Ap H) j k
  side : SideConditions (pK 𝕜 Ap H) j k
  cls : ∀ x (h : Xm.d (κ.S (j x)) = 0), P.clm ⟨κ.S (j x), h⟩ = x
  j_le : ∀ x, nrmK Xp s (j x) ≤ c * L ^ m * ‖x‖
  k_le : ∀ z, nrmK Xp s (k z) ≤ c * L ^ m * s * nrmK Xp s z

open PairContraction

theorem nrmK_add (hs : 0 ≤ s) (z z' : H × (Ap × Ap)) :
    nrmK Xp s (z + z') ≤ nrmK Xp s z + nrmK Xp s z' := by
  have h : ∀ u v : Ap, Xp.nrm s (u + v) ≤ Xp.nrm s u + Xp.nrm s v := by
    intro u v
    unfold FormCx.nrm
    rw [map_add]
    have h1 := norm_add_le u v
    have h2 := mul_le_mul_of_nonneg_left (norm_add_le (Xp.d u) (Xp.d v)) hs
    linarith
  unfold nrmK
  have h1 := norm_add_le z.1 z'.1
  have h2 := h z.2.1 z'.2.1
  have h3 := mul_le_mul_of_nonneg_left (h z.2.2 z'.2.2) hs
  simp only [Prod.fst_add, Prod.snd_add]
  linarith

theorem nrmK_smul (t : 𝕜) (z : H × (Ap × Ap)) : nrmK Xp s (t • z) = ‖t‖ * nrmK Xp s z := by
  unfold nrmK FormCx.nrm
  simp only [Prod.smul_fst, Prod.smul_snd, map_smul, norm_smul]; ring

/-- the norm of `𝒦` as a seminorm -/
def semiK (Xp : FormCx 𝕜 Ap) (H : Type*) [NormedAddCommGroup H] [NormedSpace 𝕜 H] {s : ℝ}
    (hs : 0 ≤ s) : Seminorm 𝕜 (H × (Ap × Ap)) :=
  Seminorm.of (nrmK Xp s) (nrmK_add hs) nrmK_smul

theorem semiK_apply (hs : 0 ≤ s) (z : H × (Ap × Ap)) : semiK Xp H hs z = nrmK Xp s z := rfl

/-- The contraction of Lemma 15.1 itself. -/
theorem kContr_self (κ : PairContraction P s L) (hs : 0 ≤ s) : KContr κ (jK 𝕜 Ap H) (kK 𝕜 Ap H) 1 0 where
  contr := K_contraction.1
  side := K_contraction.2
  cls x h := by
    have h1 : κ.S (jK 𝕜 Ap H x) = κ.j x := by simp
    have h2 : (⟨κ.S (jK 𝕜 Ap H x), h⟩ : LinearMap.ker Xm.d) = ⟨κ.j x, κ.j_closed x⟩ :=
      Subtype.ext h1
    rw [h2, κ.j_class]
  j_le x := by
    simp only [jK_apply, nrmK, FormCx.nrm, map_zero, norm_zero]; simp
  k_le z := by simpa using kK_le (Xp := Xp) hs z

/-- **Change of `j`**, formula (15.3): `q'` a projection of `𝖧` onto a subspace `𝖧'`, `j'` a choice of
closed forms on `O₊` for the classes in `𝖧'` (here `j'` is a linear map on `𝖧` which is used on `𝖧'`
only); `j_new = j_𝒦 (1 - q') + 𝖱 j' q'`, `k_new = k_𝒦 (1 - 𝖱 j' q' p_𝒦)`.  All identities (15.2) hold,
and `[𝖲 j_new x] = x`. -/
theorem change_j (κ : PairContraction P s L) (hs : 0 ≤ s) (hL : 1 ≤ L)
    {q' : Module.End 𝕜 H} (_hq : ∀ x, q' (q' x) = q' x)
    {j' : H →ₗ[𝕜] Ap} (hcl : ∀ x, Xp.d (j' (q' x)) = 0)
    (hj' : ∀ x, P.clp ⟨j' (q' x), hcl x⟩ = q' x)
    {c' : ℝ} (hc' : 0 ≤ c') {m' : ℕ} (hq_le : ∀ x, ‖q' x‖ ≤ c' * L ^ m' * ‖x‖)
    (hj_le : ∀ x, Xp.nrm s (j' (q' x)) ≤ c' * L ^ m' * ‖x‖) :
    KContr κ (jK 𝕜 Ap H ∘ₗ (LinearMap.id - q') + κ.R ∘ₗ j' ∘ₗ q')
      (kK 𝕜 Ap H ∘ₗ (LinearMap.id - κ.R ∘ₗ j' ∘ₗ q' ∘ₗ pK 𝕜 Ap H)) (1 + 4 * c') (m' + 1) := by
  have hp : ∀ x, κ.p (j' (q' x)) = q' x := fun x => by rw [κ.p_closed (hcl x), hj']
  have hL0 : 0 ≤ L := by linarith
  have hLm : (1 : ℝ) ≤ L ^ (m' + 1) := one_le_pow₀ hL
  have hLm' : L ^ m' ≤ L ^ (m' + 1) := pow_le_pow_right₀ hL (by omega)
  have hR : ∀ x, nrmK Xp s (κ.R (j' (q' x))) ≤ 3 * c' * L ^ (m' + 1) * ‖x‖ := by
    intro x
    refine (κ.R_le hs hL _).trans ?_
    calc 3 * L * Xp.nrm s (j' (q' x)) ≤ 3 * L * (c' * L ^ m' * ‖x‖) := by
          gcongr; exact hj_le x
      _ = _ := by rw [pow_succ]; ring
  refine ⟨⟨fun x => ?_, ?_, ?_⟩, ⟨fun x => ?_, ?_, fun x => ?_, ?_⟩, fun x h => ?_, fun x => ?_, fun z => ?_⟩
  · simp [hcl]
  · rintro ⟨x, u, v⟩; simp
  · rintro ⟨x, u, v⟩
    simp [hcl, hp]
  · simp [hp]
  · rintro ⟨x, u, v⟩; simp
  · have e : ((x - q' x, (0 : Ap × Ap)) : H × (Ap × Ap)) = (x - q' x, 0, 0) := rfl
    simp [hp, e]
  · rintro ⟨x, u, v⟩; simp
  · -- the class
    have hr : ∀ y, Xm.d (P.res (j' (q' y))) = 0 := fun y => by rw [← P.res_d, hcl, map_zero]
    have h1 : κ.S ((jK 𝕜 Ap H ∘ₗ (LinearMap.id - q') + κ.R ∘ₗ j' ∘ₗ q' : H →ₗ[𝕜] H × (Ap × Ap)) x)
        = κ.j (x - q' x) + P.res (j' (q' x)) := by
      simp only [LinearMap.add_apply, LinearMap.comp_apply, map_add, κ.S_R]
      simp
    have h2 : (⟨_, h⟩ : LinearMap.ker Xm.d)
        = ⟨κ.j (x - q' x), κ.j_closed _⟩ + ⟨P.res (j' (q' x)), hr x⟩ := Subtype.ext h1
    rw [h2, map_add, κ.j_class, P.cl_res _ (hcl x), hj']; abel
  · have h1 : nrmK Xp s ((jK 𝕜 Ap H ∘ₗ (LinearMap.id - q')) x) = ‖x - q' x‖ := by
      simp [nrmK, FormCx.nrm]
    rw [LinearMap.add_apply]
    refine (nrmK_add hs _ _).trans ?_
    rw [h1]
    have h2 : ‖x - q' x‖ ≤ ‖x‖ + c' * L ^ m' * ‖x‖ := (norm_sub_le _ _).trans (by gcongr; exact hq_le x)
    have h3 := hR x
    have hx := norm_nonneg x
    calc ‖x - q' x‖ + nrmK Xp s ((κ.R ∘ₗ j' ∘ₗ q') x)
        ≤ (‖x‖ + c' * L ^ m' * ‖x‖) + 3 * c' * L ^ (m' + 1) * ‖x‖ := add_le_add h2 h3
      _ ≤ (L ^ (m' + 1) * ‖x‖ + c' * L ^ (m' + 1) * ‖x‖) + 3 * c' * L ^ (m' + 1) * ‖x‖ := by
          gcongr
          exact le_mul_of_one_le_left hx hLm
      _ = _ := by ring
  · have hz1 : ‖z.1‖ ≤ nrmK Xp s z := by
      have a1 := nrm_nonneg Xp hs z.2.1
      have a2 := mul_nonneg hs (nrm_nonneg Xp hs z.2.2)
      unfold nrmK; linarith
    have hz0 : 0 ≤ nrmK Xp s z := (norm_nonneg _).trans hz1
    rw [LinearMap.comp_apply]
    refine (kK_le hs _).trans ?_
    have h2 : nrmK Xp s ((LinearMap.id - κ.R ∘ₗ j' ∘ₗ q' ∘ₗ pK 𝕜 Ap H : Module.End 𝕜 (H × (Ap × Ap))) z)
        ≤ nrmK Xp s z + 3 * c' * L ^ (m' + 1) * nrmK Xp s z := by
      have e : (LinearMap.id - κ.R ∘ₗ j' ∘ₗ q' ∘ₗ pK 𝕜 Ap H : Module.End 𝕜 (H × (Ap × Ap))) z
          = z + (-1 : 𝕜) • κ.R (j' (q' z.1)) := by
        rw [neg_one_smul, ← sub_eq_add_neg]; rfl
      rw [e]
      refine (nrmK_add hs _ _).trans ?_
      rw [nrmK_smul, norm_neg, norm_one, one_mul]
      gcongr
      refine (hR z.1).trans ?_
      gcongr
    calc s * nrmK Xp s ((LinearMap.id - κ.R ∘ₗ j' ∘ₗ q' ∘ₗ pK 𝕜 Ap H : Module.End 𝕜 (H × (Ap × Ap))) z)
        ≤ s * (nrmK Xp s z + 3 * c' * L ^ (m' + 1) * nrmK Xp s z) := by gcongr
      _ ≤ s * (L ^ (m' + 1) * nrmK Xp s z + 4 * c' * L ^ (m' + 1) * nrmK Xp s z) := by
          gcongr
          · exact le_mul_of_one_le_left hz0 hLm
          · norm_num
      _ = _ := by ring

end KContr

end LeanCore
