/-
Context (true and complete): pure mathematics (L² forms on Riemannian manifolds, Hodge theory, in Lean 4).
Nothing here concerns cryptography or security.

Claim 5.1, the weights, for the differential forms of the regular part of a singular space. `X` is the
singular space, `M` its regular part, a Riemannian manifold which is not complete, and `j : M → X` the
inclusion, an open embedding. All forms are forms on `M`. The space `X` enters only through the condition at
the singular points: `𝒜_loc(O)`, `O ⊆ X` open, consists of the forms which are in `L²` near every point of
`O`, with a weak differential of the same kind.
-/
import LeanBridge.Mixed
import LeanCore.HauselEven

open Set Filter MeasureTheory Module Bundle TopologicalSpace
open scoped Manifold Topology ENNReal

local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace LeanBridge

namespace Singular

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [MeasurableSpace M] [BorelSpace M]
  [IsManifold I ∞ M] [BoundarylessManifold I M] [SecondCountableTopology M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
  {X : Type*} [TopologicalSpace X]

/-! ### The complex `𝒜_loc` and its cohomology -/

/-- The form `u` on `M` is in `L²` near every point of the subset `O` of `X`. -/
def L2Near (j : M → X) (O : Set X) {n : ℕ} (u : Form I M ℂ n) : Prop :=
  ∀ p ∈ O, ∃ V ∈ 𝓝 p, InL2 (j ⁻¹' V) u

/-- **The complex `𝒜_loc(O)`**: `u` and its weak differential `θ` are in `L²` near every point of `O`,
the singular points included. -/
structure InALoc (j : M → X) (O : Set X) {n : ℕ} (u : Form I M ℂ n) (θ : Form I M ℂ (n + 1)) : Prop where
  weak : MHasWeakExtDeriv I (j ⁻¹' O) u θ
  left : L2Near j O u
  right : L2Near j O θ

section basic

variable {j : M → X} {O O' : Set X} {n : ℕ}

theorem L2Near.of_inL2 (hO : IsOpen O) {u : Form I M ℂ n} (h : InL2 (j ⁻¹' O) u) : L2Near j O u :=
  fun _ hp => ⟨O, hO.mem_nhds hp, h⟩

theorem L2Near.mono {u : Form I M ℂ n} (h : L2Near j O u) (hO : O' ⊆ O) : L2Near j O' u :=
  fun p hp => h p (hO hp)

theorem L2Near.zero : L2Near j O (0 : Form I M ℂ n) := fun _ _ => ⟨univ, univ_mem, .zero⟩

theorem L2Near.add {u v : Form I M ℂ n} (h : L2Near j O u) (h' : L2Near j O v) : L2Near j O (u + v) :=
  fun p hp => by
    obtain ⟨V, hV, h1⟩ := h p hp
    obtain ⟨V', hV', h2⟩ := h' p hp
    exact ⟨V ∩ V', inter_mem hV hV', MemLpForm.add
      (h1.mono_measure (Measure.restrict_mono (preimage_mono inter_subset_left) le_rfl))
      (h2.mono_measure (Measure.restrict_mono (preimage_mono inter_subset_right) le_rfl))⟩

theorem L2Near.smul (c : ℂ) {u : Form I M ℂ n} (h : L2Near j O u) : L2Near j O (c • u) := fun p hp => by
  obtain ⟨V, hV, h1⟩ := h p hp
  exact ⟨V, hV, MemLpForm.const_smul h1 c⟩

theorem InALoc.zero (hj : Continuous j) (hO : IsOpen O) :
    InALoc j O (0 : Form I M ℂ n) (0 : Form I M ℂ (n + 1)) := ⟨.zero (hO.preimage hj), .zero, .zero⟩

variable {u u' : Form I M ℂ n} {θ θ' : Form I M ℂ (n + 1)}

theorem InALoc.add (h : InALoc j O u θ) (h' : InALoc j O u' θ') : InALoc j O (u + u') (θ + θ') :=
  ⟨h.weak.add h'.weak, h.left.add h'.left, h.right.add h'.right⟩

theorem InALoc.smul (c : ℂ) (h : InALoc j O u θ) : InALoc j O (c • u) (c • θ) :=
  ⟨h.weak.const_smul c, h.left.smul c, h.right.smul c⟩

theorem InALoc.mono (h : InALoc j O u θ) (hO : IsOpen O') (hj : Continuous j) (hOO' : O' ⊆ O) :
    InALoc j O' u θ :=
  ⟨h.weak.mono (preimage_mono hOO') (hO.preimage hj), h.left.mono hOO', h.right.mono hOO'⟩

/-- A form with a weak differential and a finite norm is in `L²`. -/
theorem inL2_of_normOn_lt_top {U : Set M} (h : MHasWeakExtDeriv I U u θ) (h' : normOn U u < ⊤) :
    InL2 U u := ⟨(aestronglyMeasurableForm_of_mhasWeakExtDeriv h).1,
  (memLp_iff_eLpNorm_of_ne_zero (by norm_num)).2 h'⟩

end basic

variable (j : C(M, X))

variable (I) in
/-- The closed forms in `𝒜_loc(O)`. -/
def closed (O : Opens X) (n : ℕ) : Submodule ℂ (Form I M ℂ n) where
  carrier := {u | InALoc j O u (0 : Form I M ℂ (n + 1))}
  zero_mem' := .zero j.continuous O.2
  add_mem' h h' := by
    have h1 := InALoc.add h h'
    rwa [add_zero] at h1
  smul_mem' c _ h := by
    have h1 := InALoc.smul c h
    rwa [smul_zero] at h1

variable (I) in
/-- The exact forms in `𝒜_loc(O)`: the forms `du`, `u ∈ 𝒜_loc(O)`. In degree 0 these are the functions
which are zero almost everywhere on `O`. -/
def exact (O : Opens X) : ∀ n : ℕ, Submodule ℂ (Form I M ℂ n)
  | 0 =>
    { carrier := {u | ∀ᵐ x ∂riemannianVolume I M, j x ∈ O → u x = 0}
      zero_mem' := by
        change ∀ᵐ x ∂riemannianVolume I M, j x ∈ O → (0 : Form I M ℂ 0) x = 0
        exact Eventually.of_forall fun _ _ => rfl
      add_mem' {u v} h h' := by
        change ∀ᵐ x ∂riemannianVolume I M, j x ∈ O → (u + v) x = 0
        filter_upwards [h, h'] with x h1 h2 hx
        exact (congrArg₂ (· + ·) (h1 hx) (h2 hx)).trans (add_zero _)
      smul_mem' c u h := by
        change ∀ᵐ x ∂riemannianVolume I M, j x ∈ O → (c • u) x = 0
        filter_upwards [h] with x h1 hx
        exact (congrArg (c • ·) (h1 hx)).trans (smul_zero _) }
  | n + 1 =>
    { carrier := {θ | ∃ u : Form I M ℂ n, InALoc j O u θ}
      zero_mem' := ⟨0, .zero j.continuous O.2⟩
      add_mem' := fun ⟨u, h⟩ ⟨u', h'⟩ => ⟨u + u', h.add h'⟩
      smul_mem' := fun c _ ⟨u, h⟩ => ⟨c • u, h.smul c⟩ }

variable (I) in
/-- **The cohomology of `𝒜_loc(O)`**; by Proposition 3.3 (b) of the paper it is the intersection cohomology
`IH^n(O)`. -/
abbrev Coh (O : Opens X) (n : ℕ) : Type _ :=
  closed I j O n ⧸ (exact I j O n).comap (closed I j O n).subtype

theorem closed_le {O O' : Opens X} (h : O' ≤ O) (n : ℕ) : closed I j O n ≤ closed I j O' n := fun _ hu =>
  InALoc.mono hu O'.2 j.continuous h

theorem exact_le {O O' : Opens X} (h : O' ≤ O) : ∀ n, exact I j O n ≤ exact I j O' n
  | 0 => fun _ hu => Eventually.mono (f := ae (riemannianVolume I M)) hu fun _ h1 hx => h1 (h hx)
  | _ + 1 => fun _ ⟨v, hv⟩ => ⟨v, hv.mono O'.2 j.continuous h⟩

/-- The restriction `IH^n(O) → IH^n(O')`. -/
noncomputable def res {O O' : Opens X} (h : O' ≤ O) (n : ℕ) : Coh I j O n →ₗ[ℂ] Coh I j O' n :=
  Submodule.mapQ _ _ (Submodule.inclusion (closed_le j h n)) fun _ hu => exact_le j h n hu

/-- The form vanishes almost everywhere outside a compact subset of `X`. -/
def HasCompactSupportIn (j : M → X) {n : ℕ} (u : Form I M ℂ n) : Prop :=
  ∃ K : Set X, IsCompact K ∧ ∀ᵐ x ∂riemannianVolume I M, j x ∉ K → u x = 0

/-! ### What is assumed -/

/-- **The shells.** `Yp s` and `Ym s` are the sets `h⁻¹(Y_s^±)`. The
cohomology groups of the shells are identified with one space `IHs l` by the maps `[λ]`. -/
structure Shells (ϱ : X → ℝ) (IHs : ℕ → Type*) [∀ l, AddCommGroup (IHs l)] [∀ l, Module ℂ (IHs l)] where
  Yp : ℝ → Opens X
  Ym : ℝ → Opens X
  s₀ : ℝ
  Ym_le : ∀ s, Ym s ≤ Yp s
  subset_Ym : ∀ s ≥ s₀, {x | s < ϱ x ∧ ϱ x < 2 * s} ⊆ (Ym s : Set X)
  Yp_subset : ∀ s ≥ s₀, (Yp s : Set X) ⊆ {x | s / 2 < ϱ x ∧ ϱ x < 4 * s}
  /-- the identification of `IH^l(h⁻¹(Y_s^+))` with `IHs l` -/
  lam : ∀ (s : ℝ) (l : ℕ), Coh I j (Yp s) l →ₗ[ℂ] IHs l
  lam_injective : ∀ s ≥ s₀, ∀ l, Function.Injective (lam s l)
  /-- the restrictions of a class of `M` to the shells correspond to each other -/
  lam_res : ∀ s ≥ s₀, ∀ s' ≥ s₀, ∀ l (c : Coh I j (⊤ : Opens X) l),
    lam s l (res j le_top l c) = lam s' l (res j le_top l c)
  /-- `h⁻¹(Y_s^-) ⊂ h⁻¹(Y_s^+)` is a pair -/
  res_injective : ∀ s ≥ s₀, ∀ l, Function.Injective (res (I := I) j (Ym_le s) l)

variable {j} {ϱ : X → ℝ} {IHs : ℕ → Type*} [∀ l, AddCommGroup (IHs l)] [∀ l, Module ℂ (IHs l)]
  {G : ℕ → ℕ → Type*} [∀ l i, NormedAddCommGroup (G l i)] [∀ l i, NormedSpace ℂ (G l i)]

/-- **The decomposition theorem**: the splittings of the direct image `⊕ P_i[-N-i]`, `0 ≤ i ≤ 2N`. `q` are
the components for the normalized splitting on the shells, `pM` and `pS` the projections for a splitting on
the whole base, for `M` and for the shells. -/
structure Splitting (S : Shells (I := I) j ϱ IHs) (N : ℕ) (q : ∀ l i, IHs l →ₗ[ℂ] G l i) where
  pM : ∀ l, ℕ → Coh I j (⊤ : Opens X) l →ₗ[ℂ] Coh I j (⊤ : Opens X) l
  pS : ∀ l, ℕ → IHs l →ₗ[ℂ] IHs l
  sum_pM : ∀ l c, ∑ i ∈ Finset.range (2 * N + 1), pM l i c = c
  lam_pM : ∀ s ≥ S.s₀, ∀ l i c,
    S.lam s l (res j le_top l (pM l i c)) = pS l i (S.lam s l (res j le_top l c))
  /-- both splittings have the same perverse filtration -/
  filtration : ∀ l (m : ℤ) (y : IHs l),
    (∀ i ∈ Finset.range (2 * N + 1), m ≤ (i : ℤ) → q l i y = 0) ↔
      ∀ i ∈ Finset.range (2 * N + 1), m ≤ (i : ℤ) → pS l i y = 0
  /-- the stalk at `0` of a cohomology sheaf of `P_i` in a positive degree -/
  stalk : ∀ l i : ℕ, (i : ℤ) < (l : ℤ) - N → pM l i = 0

/-- The norm `|x|_(s) = Σ_i s^{N+i-l} |x_i|` on `IH^l(shell)`. -/
noncomputable def shellNorm (q : ∀ l i, IHs l →ₗ[ℂ] G l i) (N l : ℕ) (s : ℝ) (x : IHs l) : ℝ :=
  ∑ i ∈ Finset.range (2 * N + 1), s ^ ((N : ℤ) + i - l) * ‖q l i x‖

/-- **A contraction `(p, y, k)` of size `s` with loss `L`** of the pair `h⁻¹(Y_s^-) ⊂ h⁻¹(Y_s^+)`, formula
(15.1) of the paper in odd degree, for the forms with `L²` norm. -/
structure Contraction (S : Shells (I := I) j ϱ IHs) (N : ℕ) (q : ∀ l i, IHs l →ₗ[ℂ] G l i) (L s : ℝ)
    (p : ∀ l, Form I M ℂ l →ₗ[ℂ] IHs l) (y : ∀ l, IHs l →ₗ[ℂ] Form I M ℂ l)
    (k : ∀ l, Form I M ℂ (l + 1) →ₗ[ℂ] Form I M ℂ l) : Prop where
  y_mem : ∀ l x, InL2 (j ⁻¹' S.Ym s) (y l x) ∧
    MHasWeakExtDeriv I (j ⁻¹' S.Ym s) (y l x) (0 : Form I M ℂ (l + 1))
  /-- the class of `y x` is `x` -/
  y_class : ∀ l x (h : y l x ∈ closed I j (S.Ym s) l), ∃ c, S.lam s l c = x ∧
    res j (S.Ym_le s) l c = Submodule.Quotient.mk ⟨y l x, h⟩
  /-- `u - y p u = d k u + k d u` -/
  homotopy : ∀ l (u : Form I M ℂ (l + 1)) θ, InL2 (j ⁻¹' S.Yp s) u → InL2 (j ⁻¹' S.Yp s) θ →
    MHasWeakExtDeriv I (j ⁻¹' S.Yp s) u θ →
    MHasWeakExtDeriv I (j ⁻¹' S.Ym s) (k l u) (u - y (l + 1) (p (l + 1) u) - k (l + 1) θ)
  homotopy_zero : ∀ (u : Form I M ℂ 0) θ, InL2 (j ⁻¹' S.Yp s) u → InL2 (j ⁻¹' S.Yp s) θ →
    MHasWeakExtDeriv I (j ⁻¹' S.Yp s) u θ →
    ∀ᵐ x ∂riemannianVolume I M, j x ∈ S.Ym s → u x - y 0 (p 0 u) x - k 0 θ x = 0
  p_le : ∀ l (u : Form I M ℂ l) θ, InL2 (j ⁻¹' S.Yp s) u → InL2 (j ⁻¹' S.Yp s) θ →
    MHasWeakExtDeriv I (j ⁻¹' S.Yp s) u θ → ENNReal.ofReal (shellNorm q N l s (p l u)) ≤
      ENNReal.ofReal L * (normOn (j ⁻¹' S.Yp s) u + ENNReal.ofReal s * normOn (j ⁻¹' S.Yp s) θ)
  y_le : ∀ l x, normOn (j ⁻¹' S.Ym s) (y l x) ≤
    ENNReal.ofReal L * ENNReal.ofReal (shellNorm q N l s x)
  k_le : ∀ l (u : Form I M ℂ (l + 1)) θ, InL2 (j ⁻¹' S.Yp s) u → InL2 (j ⁻¹' S.Yp s) θ →
    MHasWeakExtDeriv I (j ⁻¹' S.Yp s) u θ → normOn (j ⁻¹' S.Ym s) (k l u) ≤
      ENNReal.ofReal (L * s) * (normOn (j ⁻¹' S.Yp s) u + ENNReal.ofReal s * normOn (j ⁻¹' S.Yp s) θ)

/-! ### A contraction on closed forms -/

omit [∀ l, AddCommGroup (IHs l)] [∀ l, Module ℂ (IHs l)] in
theorem InALoc.of_inL2 {O : Opens X} {n : ℕ} {u : Form I M ℂ n} {θ : Form I M ℂ (n + 1)}
    (h : MHasWeakExtDeriv I (j ⁻¹' O) u θ) (hu : InL2 (j ⁻¹' O) u) (hθ : InL2 (j ⁻¹' O) θ) :
    InALoc j O u θ := ⟨h, .of_inL2 O.2 hu, .of_inL2 O.2 hθ⟩

theorem mk_eq_mk_iff {O : Opens X} {n : ℕ} (u v : closed I j O n) :
    (Submodule.Quotient.mk u : Coh I j O n) = Submodule.Quotient.mk v ↔ u.1 - v.1 ∈ exact I j O n :=
  Submodule.Quotient.eq _

theorem normOn_zero {n : ℕ} (U : Set M) : normOn U (0 : Form I M ℂ n) = 0 := by
  have h : (fun x => formNorm ((0 : Form I M ℂ n) x)) = fun _ : M => (0 : ℝ) :=
    funext fun _ => formNorm_zero
  rw [normOn, h]
  exact eLpNorm_zero

variable {S : Shells (I := I) j ϱ IHs} {N : ℕ} {q : ∀ l i, IHs l →ₗ[ℂ] G l i} {L s : ℝ}
  {p : ∀ l, Form I M ℂ l →ₗ[ℂ] IHs l} {y : ∀ l, IHs l →ₗ[ℂ] Form I M ℂ l}
  {k : ∀ l, Form I M ℂ (l + 1) →ₗ[ℂ] Form I M ℂ l}

/-- For a closed form `u` in `L²(h⁻¹(Y_s^+))` the class `p u` is the class of `u`. -/
theorem Contraction.p_eq (K : Contraction S N q L s p y k) (hs : S.s₀ ≤ s) {l : ℕ} {u : Form I M ℂ l}
    (hu : InL2 (j ⁻¹' S.Yp s) u) (h : u ∈ closed I j (S.Yp s) l) :
    p l u = S.lam s l (Submodule.Quotient.mk ⟨u, h⟩) := by
  have h0 : ∀ n, InL2 (j ⁻¹' S.Yp s) (0 : Form I M ℂ n) := fun n => .zero
  have hsub : (j ⁻¹' S.Ym s : Set M) ⊆ j ⁻¹' S.Yp s := preimage_mono (S.Ym_le s)
  obtain ⟨y1, y2⟩ := K.y_mem l (p l u)
  have hy : y l (p l u) ∈ closed I j (S.Ym s) l := InALoc.of_inL2 y2 y1 .zero
  obtain ⟨c, c1, c2⟩ := K.y_class l (p l u) hy
  have hu' : u ∈ closed I j (S.Ym s) l := closed_le j (S.Ym_le s) l h
  rw [← c1]
  refine congrArg _ (S.res_injective s hs l (c2.trans ?_))
  refine ((mk_eq_mk_iff ⟨u, hu'⟩ ⟨y l (p l u), hy⟩).2 ?_).symm
  rcases l with _ | l
  · refine (K.homotopy_zero u 0 hu (h0 1) h.weak).mono fun x hx hxO => ?_
    have h1 := hx hxO
    rw [map_zero] at h1
    exact (sub_zero _).symm.trans h1
  · have h1 := K.homotopy l u 0 hu (h0 _) h.weak
    rw [map_zero, sub_zero] at h1
    have h2 := K.k_le l u 0 hu (h0 _) h.weak
    have h3 : normOn (j ⁻¹' S.Ym s) (k l u) < ⊤ := by
      refine h2.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_)
      rw [normOn_zero, mul_zero, add_zero]
      exact LeanCore.memLp_iff_N2.1 hu.memLp_formNorm
    exact ⟨k l u, .of_inL2 h1 (inL2_of_normOn_lt_top h1 h3)
      ((hu.mono_measure (Measure.restrict_mono hsub le_rfl)).sub y1)⟩

/-- The class `x` of a closed form `u` in `L²` satisfies `|x|_(s) ≤ L ‖u‖`. -/
theorem Contraction.shellNorm_le (K : Contraction S N q L s p y k) (hs : S.s₀ ≤ s) {l : ℕ}
    {u : Form I M ℂ l} (hu : InL2 (j ⁻¹' S.Yp s) u) (h : u ∈ closed I j (S.Yp s) l) :
    ENNReal.ofReal (shellNorm q N l s (S.lam s l (Submodule.Quotient.mk ⟨u, h⟩))) ≤
      ENNReal.ofReal L * normOn (j ⁻¹' S.Yp s) u := by
  have h1 := K.p_le l u 0 hu .zero h.weak
  rwa [normOn_zero, mul_zero, add_zero, K.p_eq hs hu h] at h1

/-! ### The claims -/

/-- **Claim 5.1, the weights.** The class of a closed form in `L²` on `M` is zero on the shells. Assumed are
Proposition 9.3 (`hcontr`), the decomposition theorem (`D`) and the constancy along the rays (`S`). -/
theorem class_shell_eq_zero (hϱ : Continuous ϱ) {N : ℕ}
    (S : Shells (I := I) j ϱ IHs) {q : ∀ l i, IHs l →ₗ[ℂ] G l i}
    (D : Splitting S N q)
    (hcontr : ∃ L s₀ : ℝ, ∀ s ≥ s₀, ∃ p y k, Contraction S N q L s p y k)
    {l : ℕ} {u : Form I M ℂ l} (hu : MemLpForm I u 2 (riemannianVolume I M))
    (hd : MHasWeakExtDeriv I univ u (0 : Form I M ℂ (l + 1))) :
    ∃ hmem : u ∈ closed I j (⊤ : Opens X) l, ∀ s ≥ S.s₀,
      res j (O' := S.Yp s) le_top l (Submodule.Quotient.mk ⟨u, hmem⟩) = 0 := by
  have hmem : u ∈ closed I j (⊤ : Opens X) l :=
    InALoc.of_inL2 (O := ⊤) hd (hu.restrict _) .zero
  refine ⟨hmem, fun s hs => ?_⟩
  obtain ⟨L, s₁, hK⟩ := hcontr
  set c : Coh I j (⊤ : Opens X) l := Submodule.Quotient.mk ⟨u, hmem⟩ with hc
  set x : IHs l := S.lam s l (res j le_top l c) with hx
  -- `x_i = 0` for `i ≥ l - N`, for the normalized splitting
  have h1 : ∀ i ∈ Finset.range (2 * N + 1), (l : ℤ) - N ≤ (i : ℤ) → q l i x = 0 := by
    intro i hi hli
    have slim : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    refine LeanCore.HauselEven.weights_force (Finset.range (2 * N + 1)) (fun i => q l i x)
      (fun i => (N : ℤ) + i - l) (L := L) slim
      (LeanCore.tail_zero (hϱ.comp j.continuous) hu.memLp_formNorm slim) ?_ i hi (by linarith)
    filter_upwards [slim.eventually_ge_atTop s₁, slim.eventually_ge_atTop S.s₀] with n h2 h3
    obtain ⟨p, y, k, K⟩ := hK n h2
    have h4 := K.shellNorm_le h3 (hu.restrict _) (closed_le j le_top l hmem)
    have h5 : S.lam n l (Submodule.Quotient.mk ⟨u, closed_le j le_top l hmem⟩) = x :=
      S.lam_res n h3 s hs l c
    rw [h5] at h4
    have h6 : (j ⁻¹' S.Yp n : Set M) ⊆ {x | (n : ℝ) / 2 < (ϱ ∘ j) x} := fun x hx =>
      (S.Yp_subset n h3 hx).1
    exact h4.trans (mul_le_mul' le_rfl (LeanCore.N2_mono h6 _))
  -- the same for the splitting on the whole base
  have h2 := (D.filtration l ((l : ℤ) - N) x).1 h1
  refine S.lam_injective s hs l (Eq.trans ?_ (map_zero _).symm)
  change x = 0
  rw [hx, ← D.sum_pM l c, map_sum, map_sum]
  refine Finset.sum_eq_zero fun i hi => ?_
  rcases lt_or_ge (i : ℤ) ((l : ℤ) - N) with h3 | h3
  · rw [D.stalk l i h3, LinearMap.zero_apply, map_zero, map_zero]
  · rw [D.lam_pM s hs]
    exact h2 i hi h3

end Singular

end LeanBridge
