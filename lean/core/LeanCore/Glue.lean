/-
Context (true and complete): formal proofs of lemmas in pure mathematics (homological algebra used
for square-integrable harmonic forms on moduli spaces of Higgs bundles).
Nothing here concerns cryptography, code-breaking or security.

Paper: study/note-hausel-all, Section 15.3, Lemma 15.4 (i): the gluing map `𝖲_Y`, formula (15.10).

Model.  `FormSheaf` lists the properties of `O ↦ 𝒜(O)` which are used: `𝒜(O)` = the `L²` forms on the
open set `O` whose weak differential is in `L²`.
  * `res`       restriction to a smaller open set; it does not increase the `L²` norm
  * `sep`,`glue` forms are determined by, and can be glued from, their restrictions to the members of a
                 FINITE open cover (for a finite cover the `L²` condition is preserved)
  * `Lip`       real functions which are bounded and Lipschitz; `mul ρ u = ρ u`, `wdg ρ u = dρ ∧ u`
  * `grad ρ m`  the size of `dρ` near the point `m`
`PointNorm` is the norm of a form at a point `m` (for `L²` forms: `limsup` of the mean values of `|u|²`
over small balls, square root; this may be `∞`, hence the values in `[0,∞]`).
-/
import LeanCore.Whitney
import LeanCore.Pair

set_option linter.unusedSectionVars false

namespace LeanCore

open Finset TopologicalSpace
open scoped ENNReal

variable {𝕜 : Type*} [NormedField 𝕜] {X : Type*} [TopologicalSpace X]

/-- The complexes `𝒜(O)` of `L²` forms with `L²` differential on the open sets `O` of `X`. -/
structure FormSheaf (𝕜 : Type*) [NormedField 𝕜] (X : Type*) [TopologicalSpace X]
    (A : Opens X → Type*) [∀ O, SeminormedAddCommGroup (A O)] [∀ O, NormedSpace 𝕜 (A O)] where
  cx : ∀ O, FormCx 𝕜 (A O)
  /-- restriction -/
  res : ∀ {O O' : Opens X}, O' ≤ O → A O →ₗ[𝕜] A O'
  res_self : ∀ {O} (u : A O), res le_rfl u = u
  res_res : ∀ {O O' O'' : Opens X} (h : O' ≤ O) (h' : O'' ≤ O') (u : A O),
    res h' (res h u) = res (h'.trans h) u
  res_d : ∀ {O O' : Opens X} (h : O' ≤ O) (u : A O), res h ((cx O).d u) = (cx O').d (res h u)
  res_le : ∀ {O O' : Opens X} (h : O' ≤ O) (u : A O), ‖res h u‖ ≤ ‖u‖
  /-- a form is `0` if its restrictions to a finite open cover are `0` -/
  sep : ∀ (O : Opens X) (S : Set (Opens X)) (_ : S.Finite) (hS : ∀ B ∈ S, B ≤ O)
    (_ : ∀ x ∈ O, ∃ B ∈ S, x ∈ B) (u : A O), (∀ B (hB : B ∈ S), res (hS B hB) u = 0) → u = 0
  /-- gluing over a finite open cover -/
  glue : ∀ (O : Opens X) (S : Set (Opens X)) (_ : S.Finite) (hS : ∀ B ∈ S, B ≤ O)
    (_ : ∀ x ∈ O, ∃ B ∈ S, x ∈ B) (t : ∀ B ∈ S, A B)
    (_ : ∀ B (hB : B ∈ S) B' (hB' : B' ∈ S),
      res (inf_le_left : B ⊓ B' ≤ B) (t B hB) = res (inf_le_right : B ⊓ B' ≤ B') (t B' hB')),
    ∃ u : A O, ∀ B (hB : B ∈ S), res (hS B hB) u = t B hB
  /-- the bounded Lipschitz functions -/
  Lip : AddSubgroup (X → ℝ)
  /-- `u ↦ ρ u` -/
  mul : ∀ O, Lip →+ Module.End 𝕜 (A O)
  /-- `u ↦ dρ ∧ u` -/
  wdg : ∀ O, Lip →+ Module.End 𝕜 (A O)
  /-- the size of `dρ` near a point: the limit of `ess sup |dρ|` over small balls -/
  grad : Lip → X → ℝ
  res_mul : ∀ {O O' : Opens X} (h : O' ≤ O) ρ (u : A O), res h (mul O ρ u) = mul O' ρ (res h u)
  res_wdg : ∀ {O O' : Opens X} (h : O' ≤ O) ρ (u : A O), res h (wdg O ρ u) = wdg O' ρ (res h u)
  mul_const : ∀ (O : Opens X) (ρ : Lip) (n : ℤ), (∀ x ∈ O, ρ.1 x = n) → ∀ u, mul O ρ u = n • u
  wdg_const : ∀ (O : Opens X) (ρ : Lip) (c : ℝ), (∀ x ∈ O, ρ.1 x = c) → ∀ u, wdg O ρ u = 0
  mul_wdg : ∀ O ρ ρ' (u : A O), mul O ρ (wdg O ρ' u) = wdg O ρ' (mul O ρ u)
  wdg_wdg : ∀ O ρ ρ' (u : A O), wdg O ρ (wdg O ρ' u) = -wdg O ρ' (wdg O ρ u)
  wdg_self : ∀ O ρ (u : A O), wdg O ρ (wdg O ρ u) = 0
  /-- `d(ρ u) = dρ ∧ u + ρ du` -/
  d_mul : ∀ O ρ (u : A O), (cx O).d (mul O ρ u) = wdg O ρ u + mul O ρ ((cx O).d u)
  /-- `d(dρ ∧ u) = -dρ ∧ du` -/
  d_wdg : ∀ O ρ (u : A O), (cx O).d (wdg O ρ u) = -wdg O ρ ((cx O).d u)

variable {A : Opens X → Type*} [∀ O, SeminormedAddCommGroup (A O)] [∀ O, NormedSpace 𝕜 (A O)]

/-- the norm of forms at the point `m` -/
structure PointNorm (F : FormSheaf 𝕜 X A) (m : X) where
  ν : ∀ O : Opens X, m ∈ O → A O → ℝ≥0∞
  zero : ∀ O h, ν O h 0 = 0
  add_le : ∀ O h u v, ν O h (u + v) ≤ ν O h u + ν O h v
  neg : ∀ O h u, ν O h (-u) = ν O h u
  res : ∀ {O O' : Opens X} (hO : O' ≤ O) (h : m ∈ O') u, ν O' h (F.res hO u) = ν O (hO h) u
  /-- `|ρ u| ≤ c |u|` at `m`, for every `c > 0` with `|ρ(m)| ≤ c`.  (With `c = |ρ(m)| = 0` this would be
  false for a form with `|u| = ∞` at `m`, for example `u = ω/ρ`.) -/
  mul_le : ∀ O h ρ u (c : ℝ), 0 < c → |ρ.1 m| ≤ c →
    ν O h (F.mul O ρ u) ≤ ENNReal.ofReal c * ν O h u
  /-- `|dρ ∧ u| ≤ c |u|` at `m`, for every `c > 0` with `|dρ| ≤ c` near `m` -/
  wdg_le : ∀ O h ρ u (c : ℝ), 0 < c → F.grad ρ m ≤ c →
    ν O h (F.wdg O ρ u) ≤ ENNReal.ofReal c * ν O h u

variable {V : Type*} [Fintype V] [LinearOrder V]

/-- The part of the data of Lemma 15.4 which concerns the partition of unity: open sets `O_I^-` for the
simplices, an open set `Y₋`, Lipschitz functions `ρ_a ≥ 0` with `Σ ρ_a = 1` on `Y₋`; for every non-empty
set `I` of vertices the set `Y₋ ∩ ⋂_{a ∈ I} supp ρ_a` lies in `O_I^-` if `I ∈ 𝒩`, and is empty if not. -/
structure CoverData (F : FormSheaf 𝕜 X A) (𝒩 : Nerve V) where
  Om : 𝒩.S → Opens X
  anti : ∀ I J, I < J → Om J ≤ Om I
  Y : Opens X
  ρ : V → F.Lip
  nonneg : ∀ a, ∀ x ∈ Y, 0 ≤ (ρ a).1 x
  sum_one : ∀ x ∈ Y, ∑ a, (ρ a).1 x = 1
  supp_sub : ∀ I : 𝒩.S, ∀ x ∈ Y, (∀ a ∈ I.1, x ∈ tsupport (ρ a).1) → x ∈ Om I
  supp_empty : ∀ I : Finset V, I.Nonempty → I ∉ 𝒩.simp → ∀ x ∈ Y,
    ¬ ∀ a ∈ I, x ∈ tsupport (ρ a).1

namespace CoverData

variable {F : FormSheaf 𝕜 X A} {𝒩 : Nerve V} (C : CoverData F 𝒩)

theorem partitionOps {B : Opens X} (hB : B ≤ C.Y) :
    PartitionOps (fun a => F.mul B (C.ρ a)) (fun a => F.wdg B (C.ρ a)) (F.cx B).d where
  me a b := LinearMap.ext fun u => F.mul_wdg B _ _ u
  ee a b := LinearMap.ext fun u => F.wdg_wdg B _ _ u
  e2 a := LinearMap.ext fun u => F.wdg_self B _ u
  dm a := LinearMap.ext fun u => F.d_mul B _ u
  de a := LinearMap.ext fun u => F.d_wdg B _ u
  sum_m := by
    rw [← map_sum]
    refine LinearMap.ext fun u => ?_
    rw [F.mul_const B _ 1 (fun x hx => ?_) u, one_smul]; · rfl
    rw [AddSubgroup.val_finsetSum, Finset.sum_apply, C.sum_one x (hB hx)]; simp
  sum_e := by
    rw [← map_sum]
    refine LinearMap.ext fun u => ?_
    rw [F.wdg_const B _ 1 (fun x hx => ?_) u]; · rfl
    rw [AddSubgroup.val_finsetSum, Finset.sum_apply, C.sum_one x (hB hx)]

/-- `ρ_a = 0` on `B` -/
def Van (B : Opens X) (a : V) : Prop := ∀ x ∈ B, (C.ρ a).1 x = 0

theorem Van.mono {B B' : Opens X} (h : B' ≤ B) {a : V} (hv : C.Van B a) : C.Van B' a :=
  fun x hx => hv x (h hx)

theorem Van.mul {B : Opens X} {a : V} (h : C.Van B a) : F.mul B (C.ρ a) = 0 :=
  LinearMap.ext fun u => by
    rw [F.mul_const B _ 0 (fun x hx => by rw [h x hx]; simp) u, zero_smul]; rfl

theorem Van.wdg {B : Opens X} {a : V} (h : C.Van B a) : F.wdg B (C.ρ a) = 0 :=
  LinearMap.ext fun u => F.wdg_const B _ 0 (fun x hx => h x hx) u

/-- A small open set `B ⊂ Y₋`: every set `J` of vertices is a simplex with `B ⊂ O_J^-`, or contains a
vertex `a` with `ρ_a = 0` on `B`. -/
structure Good (B : Opens X) : Prop where
  le : B ≤ C.Y
  dich : ∀ J : Finset V, J.Nonempty → (∃ h : J ∈ 𝒩.simp, B ≤ C.Om ⟨J, h⟩) ∨ ∃ a ∈ J, C.Van B a

theorem Good.mono {B B' : Opens X} (h : B' ≤ B) (hB : C.Good B) : C.Good B' :=
  ⟨h.trans hB.le, fun J hJ => (hB.dich J hJ).imp (fun ⟨h1, h2⟩ => ⟨h1, h.trans h2⟩)
    (fun ⟨a, h1, h2⟩ => ⟨a, h1, h2.mono C h⟩)⟩

/-- the Whitney form of the simplex `I`, as an operator on the forms on `B` -/
def W (B : Opens X) (I : Finset V) : Module.End 𝕜 (A B) :=
  wUF (fun a => F.mul B (C.ρ a)) (fun a => F.wdg B (C.ρ a)) I

theorem W_zero {B : Opens X} {I : Finset V} {a : V} (ha : a ∈ I) (h : C.Van B a) : C.W B I = 0 :=
  wUF_zero (V := V) (a := a) (h.mul C) (h.wdg C) ha

theorem res_wU {B B' : Opens X} (h : B' ≤ B) (l : List V) (u : A B) :
    F.res h (wE (fun a => F.wdg B (C.ρ a)) l u) = wE (fun a => F.wdg B' (C.ρ a)) l (F.res h u) ∧
    F.res h (wU (fun a => F.mul B (C.ρ a)) (fun a => F.wdg B (C.ρ a)) l u)
      = wU (fun a => F.mul B' (C.ρ a)) (fun a => F.wdg B' (C.ρ a)) l (F.res h u) := by
  induction l with
  | nil => simp [wE, wU]
  | cons b l ih =>
    simp only [wE, wU, LinearMap.sub_apply, mul_apply_eq_comp, map_sub]
    rw [F.res_wdg, F.res_mul, F.res_wdg, ih.1, ih.2]
    exact ⟨rfl, rfl⟩

theorem res_W {B B' : Opens X} (h : B' ≤ B) (I : Finset V) (u : A B) :
    F.res h (C.W B I u) = C.W B' I (F.res h u) := (C.res_wU h _ u).2

open Classical in
/-- `c_I` restricted to `B`, if `B ⊂ O_I^-` -/
noncomputable def xB (B : Opens X) (c : ∀ I, A (C.Om I)) (I : 𝒩.S) : A B :=
  if h : B ≤ C.Om I then F.res h (c I) else 0

/-- the local expression of (15.10): `Σ_I p(I)! W_I ∧ c_I` -/
noncomputable def SB (B : Opens X) (c : ∀ I, A (C.Om I)) : A B :=
  ∑ I, (𝒩.idx.rk I).factorial • C.W B I.1 (C.xB B c I)

theorem res_SB {B B' : Opens X} (h : B' ≤ B) (hB : C.Good B) (c : ∀ I, A (C.Om I)) :
    F.res h (C.SB B c) = C.SB B' c := by
  rw [SB, SB, map_sum]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [map_nsmul, res_W]
  rcases hB.dich I.1 (𝒩.ne I.1 I.2) with ⟨h1, h2⟩ | ⟨a, h1, h2⟩
  · have h2 : B ≤ C.Om I := h2
    rw [xB, xB, dite_eq_left h2, dite_eq_left (h.trans h2), F.res_res]
  · rw [C.W_zero h1 (h2.mono C h)]; simp

/-- the diagram of the complexes `𝒜(O_I^-)` -/
def dia : Diagram 𝕜 𝒩 (fun I => A (C.Om I)) where
  d I := (F.cx (C.Om I)).d
  dd I := (F.cx (C.Om I)).dd
  r I J h := F.res (C.anti I J h)
  r_d _ _ _ x := F.res_d _ x
  r_r _ _ _ _ _ x := F.res_res _ _ x

/-- `d 𝖲_Y = 𝖲_Y D` on a small open set -/
theorem SB_chain {B : Opens X} (hB : C.Good B) (c : ∀ I, A (C.Om I)) :
    (F.cx B).d (C.SB B c) = C.SB B (C.dia.D c) := by
  have h := whitney_chain (C.partitionOps hB.le) 𝒩
    (fun J hJ => (hB.dich J hJ).imp (fun ⟨h1, _⟩ => h1)
      (fun ⟨a, h1, h2⟩ => ⟨a, h1, h2.mul C, h2.wdg C⟩)) (C.xB B c)
  refine h.trans ?_
  rw [SB]
  refine Finset.sum_congr rfl fun J _ => ?_
  rcases hB.dich J.1 (𝒩.ne J.1 J.2) with ⟨h1, h2⟩ | ⟨a, h1, h2⟩
  · have h2 : B ≤ C.Om J := h2
    congr 2
    have e1 : C.xB B c J = F.res h2 (c J) := by rw [xB, dite_eq_left h2]
    have e2 : C.xB B (C.dia.D c) J = F.res h2 (C.dia.D c J) := by
      rw [xB, dite_eq_left h2]
    rw [e1, e2, Diagram.D_apply, map_add, map_zsmul, map_sum]
    congr 1
    · rw [← F.res_d]; rfl
    · refine Finset.sum_congr rfl fun I _ => ?_
      rw [map_zsmul]
      by_cases h0 : eps I.1 J.1 = 0
      · rw [h0, zero_smul, zero_smul]
      · have hIJ : I < J := eps_lt h0
        rw [Diagram.rr_of_lt _ hIJ]
        have h3 : B ≤ C.Om I := h2.trans (C.anti I J hIJ)
        rw [xB, dite_eq_left h3]
        congr 1
        exact (F.res_res (C.anti I J hIJ) h2 (c I)).symm
  · change _ • C.W B J.1 _ = _
    rw [C.W_zero h1 h2]; simp

theorem SB_add (B : Opens X) (c c' : ∀ I, A (C.Om I)) : C.SB B (c + c') = C.SB B c + C.SB B c' := by
  rw [SB, SB, SB, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [← smul_add, ← map_add]
  congr 2
  unfold xB
  split_ifs <;> simp

theorem SB_smul (B : Opens X) (t : 𝕜) (c : ∀ I, A (C.Om I)) : C.SB B (t • c) = t • C.SB B c := by
  rw [SB, SB, Finset.smul_sum]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [smul_comm t, ← map_smul (C.W B I.1) t]
  congr 2
  unfold xB
  split_ifs <;> simp

/-! ### The finite cover of `Y₋` by small open sets -/

/-- For a simplex `K`: the points of `Y₋` which are in `O_J^-` for all `J ⊂ K` and not in the support of
`ρ_a` for all `a ∉ K`. -/
def cov (K : 𝒩.S) : Opens X where
  carrier := {x | x ∈ C.Y ∧ (∀ a, a ∉ K.1 → x ∉ tsupport (C.ρ a).1) ∧
    ∀ J : 𝒩.S, J ≤ K → x ∈ C.Om J}
  is_open' := by
    have h1 : IsOpen {x | ∀ a, a ∉ K.1 → x ∉ tsupport (C.ρ a).1} := by
      simp only [Set.ofPred_forall]
      exact isOpen_iInter_of_finite fun a => isOpen_iInter_of_finite fun _ =>
        (isClosed_tsupport _).isOpen_compl
    have h2 : IsOpen {x | ∀ J : 𝒩.S, J ≤ K → x ∈ C.Om J} := by
      simp only [Set.ofPred_forall]
      exact isOpen_iInter_of_finite fun J => isOpen_iInter_of_finite fun _ => (C.Om J).isOpen
    exact C.Y.isOpen.inter (h1.inter h2)

theorem mem_cov {K : 𝒩.S} {x : X} : x ∈ C.cov K ↔ x ∈ C.Y ∧
    (∀ a, a ∉ K.1 → x ∉ tsupport (C.ρ a).1) ∧ ∀ J : 𝒩.S, J ≤ K → x ∈ C.Om J := Iff.rfl

theorem good_cov (K : 𝒩.S) : C.Good (C.cov K) := by
  refine ⟨fun x hx => hx.1, fun J hJ => ?_⟩
  by_cases h : J ⊆ K.1
  · have hJ' : J ∈ 𝒩.simp := 𝒩.down K.1 K.2 J h hJ
    exact Or.inl ⟨hJ', fun x hx => hx.2.2 ⟨J, hJ'⟩ h⟩
  · obtain ⟨a, h1, h2⟩ := Finset.not_subset.mp h
    exact Or.inr ⟨a, h1, fun x hx => image_eq_zero_of_notMem_tsupport (hx.2.1 a h2)⟩

open Classical in
/-- the set of the vertices `a` with `x ∈ supp ρ_a` -/
noncomputable def Ix (x : X) : Finset V := {a | x ∈ tsupport (C.ρ a).1}

theorem mem_Ix {x : X} {a : V} : a ∈ C.Ix x ↔ x ∈ tsupport (C.ρ a).1 := by simp [Ix]

theorem Ix_mem {x : X} (hx : x ∈ C.Y) : C.Ix x ∈ 𝒩.simp := by
  by_contra h
  have hne : (C.Ix x).Nonempty := by
    by_contra h0
    have h1 := C.sum_one x hx
    rw [Finset.sum_eq_zero] at h1
    · exact zero_ne_one h1
    · intro a _
      refine image_eq_zero_of_notMem_tsupport fun ha => h0 ⟨a, C.mem_Ix.mpr ha⟩
  exact C.supp_empty _ hne h x hx fun a ha => C.mem_Ix.mp ha

theorem mem_cov_Ix {x : X} (hx : x ∈ C.Y) : x ∈ C.cov ⟨C.Ix x, C.Ix_mem hx⟩ := by
  refine ⟨hx, fun a ha h => ha (C.mem_Ix.mpr h), fun J hJ => C.supp_sub J x hx fun a ha => ?_⟩
  exact C.mem_Ix.mp (hJ ha)

theorem exists_glued (c : ∀ I, A (C.Om I)) :
    ∃ u : A C.Y, ∀ (B : Opens X) (hB : C.Good B), F.res hB.le u = C.SB B c := by
  have hfin : (Set.range C.cov).Finite := Set.finite_range _
  have hle : ∀ B ∈ Set.range C.cov, B ≤ C.Y := by rintro _ ⟨K, rfl⟩; exact (C.good_cov K).le
  have hg : ∀ B ∈ Set.range C.cov, C.Good B := by rintro _ ⟨K, rfl⟩; exact C.good_cov K
  have hcov : ∀ x ∈ C.Y, ∃ B ∈ Set.range C.cov, x ∈ B := fun x hx => ⟨_, ⟨_, rfl⟩, C.mem_cov_Ix hx⟩
  obtain ⟨u, hu⟩ := F.glue C.Y (Set.range C.cov) hfin hle hcov (fun B _ => C.SB B c)
    (fun B hB B' hB' => by rw [C.res_SB _ (hg B hB), C.res_SB _ (hg B' hB')])
  refine ⟨u, fun B hB => ?_⟩
  rw [← sub_eq_zero]
  refine F.sep B ((fun B' => B ⊓ B') '' Set.range C.cov) (hfin.image _) ?_ ?_ _ ?_
  · rintro _ ⟨B', _, rfl⟩; exact inf_le_left
  · intro x hx
    obtain ⟨B', h1, h2⟩ := hcov x (hB.le hx)
    exact ⟨B ⊓ B', ⟨B', h1, rfl⟩, hx, h2⟩
  · rintro _ ⟨B', h1, rfl⟩
    rw [map_sub, F.res_res, C.res_SB _ hB, sub_eq_zero]
    have h2 := congrArg (F.res (inf_le_right : B ⊓ B' ≤ B')) (hu B' h1)
    rw [F.res_res, C.res_SB _ (hg B' h1)] at h2
    exact h2

theorem ext_good {u v : A C.Y}
    (h : ∀ (B : Opens X) (hB : C.Good B), F.res hB.le u = F.res hB.le v) : u = v := by
  rw [← sub_eq_zero]
  refine F.sep C.Y (Set.range C.cov) (Set.finite_range _)
    (by rintro _ ⟨K, rfl⟩; exact (C.good_cov K).le)
    (fun x hx => ⟨_, ⟨_, rfl⟩, C.mem_cov_Ix hx⟩) _ ?_
  rintro _ ⟨K, rfl⟩
  rw [map_sub, sub_eq_zero]
  exact h _ (C.good_cov K)

/-- **The gluing map** `(c_I) ↦ Σ_I p(I)! W_I ∧ c_I`, formula (15.10). -/
noncomputable def S : (∀ I, A (C.Om I)) →ₗ[𝕜] A C.Y where
  toFun c := (C.exists_glued c).choose
  map_add' c c' := C.ext_good fun B hB => by
    rw [map_add, (C.exists_glued _).choose_spec B hB, (C.exists_glued _).choose_spec B hB,
      (C.exists_glued _).choose_spec B hB, SB_add]
  map_smul' t c := C.ext_good fun B hB => by
    rw [RingHom.id_apply, map_smul, (C.exists_glued _).choose_spec B hB,
      (C.exists_glued _).choose_spec B hB, SB_smul]

theorem res_S (c : ∀ I, A (C.Om I)) {B : Opens X} (hB : C.Good B) :
    F.res hB.le (C.S c) = C.SB B c := (C.exists_glued c).choose_spec B hB

/-- `𝖲` is a chain map -/
theorem S_chain (c : ∀ I, A (C.Om I)) : (F.cx C.Y).d (C.S c) = C.S (C.dia.D c) :=
  C.ext_good fun B hB => by rw [F.res_d, C.res_S c hB, C.SB_chain hB, C.res_S _ hB]

/-- if `c_a = u` for the vertices and `c_I = 0` for `|I| ≥ 2`, then `𝖲 c = u` -/
theorem S_vertices {Yp : Opens X} (hY : C.Y ≤ Yp) (u : A Yp) (c : ∀ I, A (C.Om I))
    (h1 : ∀ I, 𝒩.idx.rk I ≠ 0 → c I = 0)
    (h0 : ∀ I, 𝒩.idx.rk I = 0 → ∀ (B : Opens X) (hB : B ≤ C.Om I) (hB' : B ≤ Yp),
      F.res hB (c I) = F.res hB' u) :
    C.S c = F.res hY u := by
  refine C.ext_good fun B hB => ?_
  rw [C.res_S c hB, F.res_res]
  set v := F.res (hB.le.trans hY) u with hv
  have hsum : v = ∑ a, F.mul B (C.ρ a) v := by
    have h := (C.partitionOps hB.le).sum_m
    have h2 := congrArg (fun f : Module.End 𝕜 (A B) => f v) h
    simp only [LinearMap.sum_apply, one_apply_eq_self] at h2
    exact h2.symm
  rw [SB]
  -- the sum over the simplices is the sum over the vertices
  have hterm : ∀ I : 𝒩.S, (𝒩.idx.rk I).factorial • C.W B I.1 (C.xB B c I)
      = ∑ a, if I.1 = {a} then F.mul B (C.ρ a) v else 0 := by
    intro I
    by_cases hr : 𝒩.idx.rk I = 0
    · have hcard : #I.1 = 1 := by
        have h3 := Finset.card_pos.mpr (𝒩.ne I.1 I.2)
        change #I.1 - 1 = 0 at hr
        omega
      obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hcard
      rw [Finset.sum_eq_single a, ite_eq_left ha, hr, Nat.factorial_zero, one_smul]
      · have hW : C.W B I.1 = F.mul B (C.ρ a) := by
          rw [W, wUF, ha, Finset.sort_singleton]; simp [wU, wE]
        rw [hW]
        rcases hB.dich I.1 (𝒩.ne I.1 I.2) with ⟨_, h2⟩ | ⟨b, h2, h3⟩
        · have h2 : B ≤ C.Om I := h2
          rw [xB, dite_eq_left h2, h0 I hr B h2 (hB.le.trans hY)]
        · have hba : b = a := by simpa [ha] using h2
          rw [← hba, h3.mul C]; simp
      · intro b _ hb
        rw [ite_eq_right]
        intro h; exact hb (Finset.singleton_injective (h.symm.trans ha))
      · intro h; exact absurd (Finset.mem_univ _) h
    · have hx : C.xB B c I = 0 := by unfold xB; split_ifs <;> simp [h1 I hr]
      rw [hx, map_zero, smul_zero, Finset.sum_eq_zero]
      intro a _
      rw [ite_eq_right]
      intro ha
      refine hr ?_
      change #I.1 - 1 = 0
      rw [ha]; simp
  simp only [hterm]
  rw [Finset.sum_comm]
  conv_rhs => rw [hsum]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases ha : ({a} : Finset V) ∈ 𝒩.simp
  · rw [Finset.sum_eq_single ⟨{a}, ha⟩, ite_eq_left rfl]
    · intro I _ hI
      rw [ite_eq_right]
      intro h; exact hI (Subtype.ext h)
    · intro h; exact absurd (Finset.mem_univ _) h
  · have hz : F.mul B (C.ρ a) = 0 := by
      rcases hB.dich {a} (Finset.singleton_nonempty a) with ⟨h, _⟩ | ⟨b, h2, h3⟩
      · exact absurd h ha
      · rw [Finset.mem_singleton] at h2
        rw [← h2]; exact h3.mul C
    rw [hz, Finset.sum_eq_zero]; · rfl
    intro I _
    split_ifs <;> rfl

end CoverData

end LeanCore
