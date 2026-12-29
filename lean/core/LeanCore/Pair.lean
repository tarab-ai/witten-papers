/-
Context (true and complete): formal proofs of lemmas in pure mathematics (homological algebra used
for square-integrable harmonic forms on moduli spaces of Higgs bundles).
Nothing here concerns cryptography, code-breaking or security.

Paper: study/note-hausel-all, Section 15.1.
This file: contractions of pairs `O₋ ⊂ O₊` with a size `s` and a loss `L`; the four consequences
(i)-(iv); **Lemma 15.1 (strict factorization)** with all its bounds.

Model.  `𝒜(O)` = the `L²` forms on `O` whose weak differential is in `L²`: a (semi)normed space with
the `L²` norm and a linear map `d` with `d² = 0`; `d` is not assumed to be bounded, the space is not
assumed to be complete.  All degrees are taken together.
-/
import LeanCore.Contraction

namespace LeanCore

variable (𝕜 : Type*) [NormedField 𝕜]

/-- The complex `𝒜(O)` of `L²` forms with `L²` differential, with the `L²` norm. -/
structure FormCx (A : Type*) [SeminormedAddCommGroup A] [NormedSpace 𝕜 A] where
  d : A →ₗ[𝕜] A
  dd : ∀ u, d (d u) = 0

variable {𝕜}

/-- `|u|_s = ‖u‖ + s ‖d u‖` -/
def FormCx.nrm {A : Type*} [SeminormedAddCommGroup A] [NormedSpace 𝕜 A] (X : FormCx 𝕜 A)
    (s : ℝ) (u : A) : ℝ := ‖u‖ + s * ‖X.d u‖

variable {Ap Am H : Type*} [SeminormedAddCommGroup Ap] [NormedSpace 𝕜 Ap]
  [SeminormedAddCommGroup Am] [NormedSpace 𝕜 Am] [NormedAddCommGroup H] [NormedSpace 𝕜 H]

/-- A pair `O₋ ⊂ O₊`.  `H` is the common value of `H*(O₊) = H*(O₋)`; `clp`, `clm` are the classes of
closed forms on `O₊`, `O₋`. -/
structure Pair (Xp : FormCx 𝕜 Ap) (Xm : FormCx 𝕜 Am) (H : Type*) [NormedAddCommGroup H]
    [NormedSpace 𝕜 H] where
  res : Ap →ₗ[𝕜] Am
  res_d : ∀ u, res (Xp.d u) = Xm.d (res u)
  res_le : ∀ u, ‖res u‖ ≤ ‖u‖
  clp : LinearMap.ker Xp.d →ₗ[𝕜] H
  clm : LinearMap.ker Xm.d →ₗ[𝕜] H
  clm_exact : ∀ w, clm ⟨Xm.d w, Xm.dd w⟩ = 0
  cl_res : ∀ (u : Ap) (hu : Xp.d u = 0),
    clm ⟨res u, by rw [LinearMap.mem_ker, ← res_d, hu, map_zero]⟩ = clp ⟨u, hu⟩

/-- A contraction of a pair of size `s` with loss `L`, formula (15.1). -/
structure PairContraction {Xp : FormCx 𝕜 Ap} {Xm : FormCx 𝕜 Am} (P : Pair Xp Xm H) (s L : ℝ) where
  p : Ap →ₗ[𝕜] H
  j : H →ₗ[𝕜] Am
  k : Ap →ₗ[𝕜] Am
  j_closed : ∀ x, Xm.d (j x) = 0
  j_class : ∀ x, P.clm ⟨j x, j_closed x⟩ = x
  htpy : ∀ u, P.res u - j (p u) = Xm.d (k u) + k (Xp.d u)
  p_le : ∀ u, ‖p u‖ ≤ L * Xp.nrm s u
  j_le : ∀ x, ‖j x‖ ≤ L * ‖x‖
  k_le : ∀ u, ‖k u‖ ≤ L * s * Xp.nrm s u

namespace PairContraction

variable {Xp : FormCx 𝕜 Ap} {Xm : FormCx 𝕜 Am} {P : Pair Xp Xm H} {s L : ℝ}

theorem j_inj (c : PairContraction P s L) {x : H} (h : c.j x = 0) : x = 0 := by
  have h1 := c.j_class x
  have h2 : (⟨c.j x, c.j_closed x⟩ : LinearMap.ker Xm.d) = 0 := Subtype.ext h
  rw [h2, map_zero] at h1
  exact h1.symm

/-- consequence (i): `p d w = 0` -/
theorem p_d (c : PairContraction P s L) (w : Ap) : c.p (Xp.d w) = 0 := by
  have h1 := congrArg Xm.d (c.htpy w)
  rw [map_sub, c.j_closed, sub_zero, map_add, Xm.dd, zero_add, ← P.res_d] at h1
  have h2 := c.htpy (Xp.d w)
  rw [Xp.dd, map_zero, add_zero, ← h1, sub_eq_self] at h2
  exact c.j_inj h2

/-- consequence (ii): if `u` is closed, then `p u = [u]` -/
theorem p_closed (c : PairContraction P s L) {u : Ap} (hu : Xp.d u = 0) :
    c.p u = P.clp ⟨u, hu⟩ := by
  have h := c.htpy u
  rw [hu, map_zero, add_zero] at h
  have hr : Xm.d (P.res u) = 0 := by rw [← P.res_d, hu, map_zero]
  have h3 : (⟨P.res u, hr⟩ : LinearMap.ker Xm.d)
      = ⟨c.j (c.p u), c.j_closed _⟩ + ⟨Xm.d (c.k u), Xm.dd _⟩ := by
    apply Subtype.ext
    change P.res u = c.j (c.p u) + Xm.d (c.k u)
    rw [← h]; abel
  have h4 := congrArg P.clm h3
  rw [map_add, c.j_class, P.clm_exact, add_zero, P.cl_res u hu] at h4
  exact h4.symm

theorem nrm_nonneg (X : FormCx 𝕜 Ap) (hs : 0 ≤ s) (u : Ap) : 0 ≤ X.nrm s u := by
  unfold FormCx.nrm; positivity

theorem norm_le_nrm (X : FormCx 𝕜 Ap) (hs : 0 ≤ s) (u : Ap) : ‖u‖ ≤ X.nrm s u := by
  unfold FormCx.nrm; linarith [mul_nonneg hs (norm_nonneg (X.d u))]

theorem s_norm_d_le_nrm (X : FormCx 𝕜 Ap) (u : Ap) : s * ‖X.d u‖ ≤ X.nrm s u := by
  unfold FormCx.nrm; linarith [norm_nonneg u]

theorem nrm_d (X : FormCx 𝕜 Ap) (u : Ap) : X.nrm s (X.d u) = ‖X.d u‖ := by
  unfold FormCx.nrm; rw [X.dd, norm_zero, mul_zero, add_zero]

/-- consequence (iii): `‖d k u‖ ≤ 3 L² |u|_s` -/
theorem dk_le (c : PairContraction P s L) (hs : 0 ≤ s) (hL : 1 ≤ L) (u : Ap) :
    ‖Xm.d (c.k u)‖ ≤ 3 * L ^ 2 * Xp.nrm s u := by
  have h : Xm.d (c.k u) = P.res u - c.j (c.p u) - c.k (Xp.d u) := by
    rw [c.htpy u]; abel
  have n0 := nrm_nonneg Xp hs u
  have a1 : ‖P.res u‖ ≤ Xp.nrm s u := (P.res_le u).trans (norm_le_nrm Xp hs u)
  have a2 : ‖c.j (c.p u)‖ ≤ L * (L * Xp.nrm s u) :=
    (c.j_le _).trans (mul_le_mul_of_nonneg_left (c.p_le u) (by linarith))
  have a3 : ‖c.k (Xp.d u)‖ ≤ L * Xp.nrm s u := by
    refine (c.k_le _).trans ?_
    rw [nrm_d, mul_assoc]
    exact mul_le_mul_of_nonneg_left (s_norm_d_le_nrm Xp u) (by linarith)
  have a4 : ‖Xm.d (c.k u)‖ ≤ ‖P.res u‖ + ‖c.j (c.p u)‖ + ‖c.k (Xp.d u)‖ := by
    rw [h]; exact (norm_sub_le _ _).trans (by gcongr; exact norm_sub_le _ _)
  have b0 : 1 ≤ L ^ 2 := by nlinarith
  have b0' : L ≤ L ^ 2 := by nlinarith
  have b1 : 1 * Xp.nrm s u ≤ L ^ 2 * Xp.nrm s u := mul_le_mul_of_nonneg_right b0 n0
  have b2 : L * Xp.nrm s u ≤ L ^ 2 * Xp.nrm s u := mul_le_mul_of_nonneg_right b0' n0
  nlinarith

/-- consequence (iv): a closed form with class `0` has the primitive `k u`, `‖k u‖ ≤ L s ‖u‖`. -/
theorem primitive (c : PairContraction P s L) {u : Ap} (hu : Xp.d u = 0)
    (h0 : P.clp ⟨u, hu⟩ = 0) : Xm.d (c.k u) = P.res u ∧ ‖c.k u‖ ≤ L * s * ‖u‖ := by
  constructor
  · have h := c.htpy u
    rw [c.p_closed hu, h0, map_zero, sub_zero, hu, map_zero, add_zero] at h
    exact h.symm
  · have := c.k_le u
    rwa [FormCx.nrm, hu, norm_zero, mul_zero, add_zero] at this

/-! ### The space `𝒦 = 𝖧 ⊕ 𝓔` -/

/-- `𝒦 = 𝖧 ⊕ 𝒜(O₊) ⊕ 𝒜(O₊)`; the last summand is shifted by one degree. -/
abbrev Kk (_ : PairContraction P s L) : Type _ := H × (Ap × Ap)

variable (c : PairContraction P s L)

variable (𝕜 Ap H) in
/-- `D(x;u,v) = (0;v,0)` -/
def DK : Module.End 𝕜 (H × (Ap × Ap)) :=
  (0 : _ →ₗ[𝕜] H).prod (((LinearMap.snd 𝕜 Ap Ap) ∘ₗ LinearMap.snd 𝕜 H (Ap × Ap)).prod 0)
variable (𝕜 Ap H) in
/-- `p_𝒦(x;u,v) = x` -/
def pK : (H × (Ap × Ap)) →ₗ[𝕜] H := LinearMap.fst 𝕜 H (Ap × Ap)
variable (𝕜 Ap H) in
/-- `j_𝒦 x = (x;0,0)` -/
def jK : H →ₗ[𝕜] (H × (Ap × Ap)) := LinearMap.inl 𝕜 H (Ap × Ap)
variable (𝕜 Ap H) in
/-- `k_𝒦(x;u,v) = (0;0,u)` -/
def kK : Module.End 𝕜 (H × (Ap × Ap)) :=
  (0 : _ →ₗ[𝕜] H).prod ((0 : _ →ₗ[𝕜] Ap).prod
    ((LinearMap.fst 𝕜 Ap Ap) ∘ₗ LinearMap.snd 𝕜 H (Ap × Ap)))
/-- `𝖱 u = (p u; u, d u)` -/
def R : Ap →ₗ[𝕜] (H × (Ap × Ap)) := c.p.prod (LinearMap.id.prod Xp.d)
/-- `𝖲(x;u,v) = j x + d k u + k v` -/
def S : (H × (Ap × Ap)) →ₗ[𝕜] Am := c.j.coprod ((Xm.d ∘ₗ c.k).coprod c.k)

@[simp] theorem DK_apply (x : H) (u v : Ap) : (DK 𝕜 Ap H) (x, u, v) = (0, v, 0) := rfl
@[simp] theorem pK_apply (x : H) (u v : Ap) : (pK 𝕜 Ap H) (x, u, v) = x := rfl
@[simp] theorem jK_apply (x : H) : (jK 𝕜 Ap H) x = (x, 0, 0) := rfl
@[simp] theorem kK_apply (x : H) (u v : Ap) : (kK 𝕜 Ap H) (x, u, v) = (0, 0, u) := rfl
@[simp] theorem R_apply (u : Ap) : c.R u = (c.p u, u, Xp.d u) := rfl
@[simp] theorem S_apply (x : H) (u v : Ap) : c.S (x, u, v) = c.j x + (Xm.d (c.k u) + c.k v) := rfl

/-- the norm `|(x;u,v)| = |x| + |u|_s + s |v|_s` on `𝒦` -/
def nrmK (Xp : FormCx 𝕜 Ap) (s : ℝ) (z : H × (Ap × Ap)) : ℝ :=
  ‖z.1‖ + Xp.nrm s z.2.1 + s * Xp.nrm s z.2.2

/-- **Lemma 15.1**: `𝖱` is a chain map. -/
theorem R_chain (u : Ap) : c.R (Xp.d u) = DK 𝕜 Ap H (c.R u) := by
  simp [c.p_d, Xp.dd]

/-- **Lemma 15.1**: `𝖲` is a chain map. -/
theorem S_chain (z : H × (Ap × Ap)) : Xm.d (c.S z) = c.S (DK 𝕜 Ap H z) := by
  obtain ⟨x, u, v⟩ := z
  simp [c.j_closed, Xm.dd]

/-- **Lemma 15.1**: `𝖲 𝖱` is the restriction. -/
theorem S_R (u : Ap) : c.S (c.R u) = P.res u := by
  rw [R_apply, S_apply, ← c.htpy]; abel

/-- **Lemma 15.1**, (15.2): `(p_𝒦,j_𝒦,k_𝒦)` contracts `𝒦` onto `𝖧`, with the side conditions. -/
theorem K_contraction :
    IsContraction (DK 𝕜 Ap H) 0 (pK 𝕜 Ap H) (jK 𝕜 Ap H) (kK 𝕜 Ap H)
      ∧ SideConditions (pK 𝕜 Ap H) (jK 𝕜 Ap H) (kK 𝕜 Ap H) := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩
  · intro x; simp
  · rintro ⟨x, u, v⟩; simp
  · rintro ⟨x, u, v⟩; simp
  · intro x; simp
  · rintro ⟨x, u, v⟩; simp
  · intro x; simp
  · rintro ⟨x, u, v⟩; simp

theorem DK_DK (z : H × (Ap × Ap)) : DK 𝕜 Ap H (DK 𝕜 Ap H z) = 0 := by
  obtain ⟨x, u, v⟩ := z; simp

/-- **Lemma 15.1**: `|𝖱 u| ≤ 3 L |u|_s` -/
theorem R_le (hs : 0 ≤ s) (hL : 1 ≤ L) (u : Ap) : nrmK Xp s (c.R u) ≤ 3 * L * Xp.nrm s u := by
  have n0 := nrm_nonneg Xp hs u
  simp only [nrmK, R_apply, nrm_d]
  have := c.p_le u
  have := s_norm_d_le_nrm (s := s) Xp u
  nlinarith

/-- **Lemma 15.1**: `|𝖲 z|_s ≤ 4 L² |z|` -/
theorem S_le (hs : 0 ≤ s) (hL : 1 ≤ L) (z : H × (Ap × Ap)) :
    Xm.nrm s (c.S z) ≤ 4 * L ^ 2 * nrmK Xp s z := by
  obtain ⟨x, u, v⟩ := z
  have nu := nrm_nonneg Xp hs u
  have nv := mul_nonneg hs (nrm_nonneg Xp hs v)
  have nx := norm_nonneg x
  have a1 : ‖c.S (x, u, v)‖ ≤ L * ‖x‖ + (3 * L ^ 2 * Xp.nrm s u + L * s * Xp.nrm s v) := by
    rw [S_apply]
    refine (norm_add_le _ _).trans (add_le_add (c.j_le x) ?_)
    exact (norm_add_le _ _).trans (add_le_add (c.dk_le hs hL u) (c.k_le v))
  have a2 : Xm.d (c.S (x, u, v)) = Xm.d (c.k v) := by simp [c.j_closed, Xm.dd]
  have a3 : s * ‖Xm.d (c.k v)‖ ≤ s * (3 * L ^ 2 * Xp.nrm s v) :=
    mul_le_mul_of_nonneg_left (c.dk_le hs hL v) hs
  have hL2 : L ≤ L ^ 2 := by nlinarith
  simp only [FormCx.nrm] at *
  rw [a2]
  simp only [nrmK, FormCx.nrm] at *
  have b1 : L * ‖x‖ ≤ L ^ 2 * ‖x‖ := mul_le_mul_of_nonneg_right hL2 nx
  have b2 := mul_le_mul_of_nonneg_right hL2 nv
  have b3 : 0 ≤ L ^ 2 := by positivity
  have b4 := mul_nonneg b3 nx
  have b5 := mul_nonneg b3 nu
  nlinarith

/-- **Lemma 15.1**: `|k_𝒦| ≤ s` -/
theorem kK_le (hs : 0 ≤ s) (z : H × (Ap × Ap)) :
    nrmK Xp s (kK 𝕜 Ap H z) ≤ s * nrmK Xp s z := by
  obtain ⟨x, u, v⟩ := z
  have nv := mul_nonneg hs (mul_nonneg hs (nrm_nonneg Xp hs v))
  have nx := mul_nonneg hs (norm_nonneg x)
  have h0 : Xp.nrm s 0 = 0 := by simp [FormCx.nrm]
  simp only [nrmK, kK_apply, norm_zero, h0, zero_add]
  nlinarith

/-- **Lemma 15.1**: `|D| ≤ 1/s` -/
theorem DK_le (hs : 0 < s) (z : H × (Ap × Ap)) :
    nrmK Xp s (DK 𝕜 Ap H z) ≤ 1 / s * nrmK Xp s z := by
  obtain ⟨x, u, v⟩ := z
  have nu := nrm_nonneg Xp hs.le u
  have nx := norm_nonneg x
  have h0 : Xp.nrm s 0 = 0 := by simp [FormCx.nrm]
  simp only [nrmK, DK_apply, norm_zero, h0, zero_add, mul_zero, add_zero]
  rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hs]
  linarith

end PairContraction

end LeanCore
