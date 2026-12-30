/-
Context (true and complete): pure mathematics (L² forms on Riemannian manifolds, Hodge theory, in
Lean 4). Nothing here concerns cryptography or security.

Claim 4.13, Theorem 19.1 (`t:ind`) of the paper on Hausel's conjecture in odd degree
(`note-hausel-all`): the definitions of the statement. The theorem is proved from inputs, which are
the propositions `Setting.Constants`, …, `Setting.DeepZeros` below, each with its number in the
paper. Nothing is assumed in the structures.

What is real: the manifold `M`, the forms, norms, weak derivatives, de Rham groups and restrictions
(`aForms`, `cx`, `DR`, `classOf`, `resDR` of `LeanBridge.Collation`). What appears only by its data:
the types of the towers (`TypeData`: numbers and a finite index set) and the centres (`Centre`: the
set `U = h⁻¹(𝒰_x)` and the functions `y ∘ h`, `s_P ∘ h`, `σ_P`).

* `Contraction`: a contraction of a pair `O₋ ⊂ O₊` of size `s` with the loss `L`, with degrees.
* `Setting.PairAt`: the pair of Theorem 19.1 has a contraction with the loss `L`.
* `Setting.Conclusion`: the conclusion of Theorem 19.1 for one type.
-/
import LeanBridge.Collation
import Geomlib.Manifold.Wedge
import Geomlib.Manifold.Star.StarForm

open Set Filter MeasureTheory Module Bundle TopologicalSpace
open scoped Manifold Topology ENNReal

local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace LeanBridge.Induction

open Collation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [MeasurableSpace M]
  [BorelSpace M] [IsManifold I ∞ M] [BoundarylessManifold I M] [SecondCountableTopology M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]

/-! ### Contractions with degrees -/

variable {I} in
/-- `u` is a form of the degree `l`. -/
def IsOfDegree {O : Opens M} (l : ℤ) (u : aForms I ℂ ℂ O) : Prop :=
  ∀ m : Fin (finrank ℝ E + 1), (m : ℤ) ≠ l → u.1 m = 0

/-- The rule (e:rule) for the norms of classes: `|x|_(s) = ∑_b s ^ a_b |x_b|`, `a_b = n + e_b`. -/
noncomputable def ruleNorm {B : Type*} [Fintype B] (a : B → ℤ) (s : ℝ) (x : B → ℂ) : ℝ :=
  ∑ b, s ^ a b * ‖x b‖

/-- **A contraction of the pair `O₋ ⊂ O₊` of size `s` with the loss `L`**, formula (e:contr) of
Section 15, for the rule (e:rule). `κ` are the coordinates of the classes on `O₋`, `deg b` is the
degree of the coordinate `b`. The maps `p`, `j`, `k` have the degrees `0`, `0`, `-1`. -/
structure Contraction {Om Op : Opens M} (h : Om ≤ Op) {B : Type*} [Fintype B]
    (κ : DR I ℂ ℂ Om →ₗ[ℂ] (B → ℂ)) (deg : B → ℕ) (a : B → ℤ) (s L : ℝ) where
  p : aForms I ℂ ℂ Op →ₗ[ℂ] (B → ℂ)
  j : (B → ℂ) →ₗ[ℂ] aForms I ℂ ℂ Om
  k : aForms I ℂ ℂ Op →ₗ[ℂ] aForms I ℂ ℂ Om
  j_closed : ∀ x, (cx I ℂ ℂ Om).d (j x) = 0
  j_class : ∀ x, κ (classOf I ℂ ℂ Om ⟨j x, j_closed x⟩) = x
  homotopy : ∀ u, (formSheaf I ℂ ℂ).res h u - j (p u) =
    (cx I ℂ ℂ Om).d (k u) + k ((cx I ℂ ℂ Op).d u)
  p_degree : ∀ l u, IsOfDegree l u → ∀ b, (deg b : ℤ) ≠ l → p u b = 0
  j_degree : ∀ l x, (∀ b, (deg b : ℤ) ≠ l → x b = 0) → IsOfDegree l (j x)
  k_degree : ∀ l u, IsOfDegree l u → IsOfDegree (l - 1) (k u)
  p_le : ∀ u, ruleNorm a s (p u) ≤ L * (cx I ℂ ℂ Op).nrm s u
  j_le : ∀ x, ‖j x‖ ≤ L * ruleNorm a s x
  k_le : ∀ u, ‖k u‖ ≤ L * s * (cx I ℂ ℂ Op).nrm s u

/-- `O₋ ⊂ O₊`, and the pair has a contraction. -/
def HasContraction (Om Op : Opens M) {B : Type*} [Fintype B] (κ : DR I ℂ ℂ Om →ₗ[ℂ] (B → ℂ))
    (deg : B → ℕ) (a : B → ℤ) (s L : ℝ) : Prop :=
  ∃ h : Om ≤ Op, Nonempty (Contraction I h κ deg a s L)

/-! ### Types, centres, boxes: data only -/

/-- The space `Y_x` of complex dimension `n` with the norm `𝒩`. -/
abbrev Y (n : ℕ) : Type := EuclideanSpace ℝ (Fin (2 * n))

/-- The four cases of the proof: the empty pattern; `𝒦 = 0`; all zeros of the centre double; all
orders even, no simple zeros and some order `≥ 4`. -/
inductive Kind | regular | noK | double | deep
  deriving DecidableEq

/-- What belongs to a type of towers: the case, the depth of the last pattern, `n`, `δ`; an index
set `ι` for a basis of `𝓔 = H^*(Sh)` with the degrees `deg` and the exponents `e = δ + i - l`; the
constants `A₂`, `c₊`, `c_τ`, and the constant `cl` of the linear coordinates of the boxes. -/
structure TypeData where
  kind : Kind
  depth : ℕ
  n : ℕ
  δ : ℕ
  ι : Type
  [fintype : Fintype ι]
  deg : ι → ℕ
  e : ι → ℤ
  A₂ : ℝ
  cp : ℝ
  cτ : ℝ
  cl : ℝ

attribute [instance] TypeData.fintype

namespace TypeData

variable (T : TypeData)

/-- The index set for `H^*(Bo) = ⊕_{e ≥ 1} 𝓔_e ⊕ 𝒦`; `𝒦` has a basis indexed by the subsets of
`{1, …, 2n}`. For the empty pattern `δ = 0` and `H^*(X_x) = Λ^* H^1(X_x)`. -/
abbrev Bo : Type := {i : T.ι // 1 ≤ T.e i} ⊕ {_S : Finset (Fin (2 * T.n)) // T.kind ≠ .noK}

/-- Degrees and exponents `n + e` of the basis elements. -/
def boDeg : T.Bo → ℕ := Sum.elim (fun i => T.deg i) fun S => 2 * T.δ + S.1.card
def boExp : T.Bo → ℤ := Sum.elim (fun i => T.n + T.e i) fun _ => T.n
def shExp : T.ι → ℤ := fun i => T.n + T.e i

end TypeData

/-- A centre `(x, b_x, r)`: the numbers `t`, `r`, the set `U = h⁻¹(𝒰_x)`, the maps `y ∘ h` and
`s_P ∘ h`, the function `σ_P`, the set `Ad` and the norm `|·|_pt` on `Y_x`. For the empty pattern
`s_P = 0` and `σ_P = 0`; the paper puts `σ_P = 1` there and leaves out the conditions on `σ_P`,
which are empty for `σ_P = 0`. -/
structure Centre (n : ℕ) (M : Type*) [TopologicalSpace M] where
  t : ℝ
  r : ℝ
  U : Opens M
  y : M → Y n
  sP : M → ℝ
  σ : Y n → ℝ
  Ad : Set (Y n)
  pt : Y n → ℝ
  continuousOn_y : ContinuousOn y U
  continuousOn_sP : ContinuousOn sP U

namespace Centre

variable {n : ℕ} (c : Centre n M)

/-- The bottom set `O(D, s) = {y ∈ D, s_P < s}`. -/
def bo (D : Opens (Y n)) (s : ℝ) : Opens M :=
  ⟨c.U ∩ (fun m => (c.y m, c.sP m)) ⁻¹' ((D : Set (Y n)) ×ˢ Iio s),
    (c.continuousOn_y.prodMk c.continuousOn_sP).isOpen_inter_preimage c.U.isOpen
      (D.isOpen.prod isOpen_Iio)⟩

/-- The shell `{y ∈ D, s' < s_P < s}`. -/
def sh (D : Opens (Y n)) (s' s : ℝ) : Opens M :=
  ⟨c.U ∩ (fun m => (c.y m, c.sP m)) ⁻¹' ((D : Set (Y n)) ×ˢ Ioo s' s),
    (c.continuousOn_y.prodMk c.continuousOn_sP).isOpen_inter_preimage c.U.isOpen
      (D.isOpen.prod isOpen_Ioo)⟩

end Centre

/-- A box `{|l_i(y - y₀)| < w_i}` with linear coordinates `l`. -/
structure Box (n : ℕ) where
  l : Y n ≃L[ℝ] Y n
  y₀ : Y n
  w : Fin (2 * n) → ℝ

/-- The dilatation `lam D` from `y₀`. -/
def Box.dil {n : ℕ} (D : Box n) (lam : ℝ) : Opens (Y n) :=
  ⟨⋂ i, {y | |D.l (y - D.y₀) i| < lam * D.w i}, isOpen_iInter_of_finite fun i =>
    isOpen_lt (by fun_prop) continuous_const⟩

/-- The box `D / 2`. -/
noncomputable def Box.half {n : ℕ} (D : Box n) : Box n := { D with w := fun i => D.w i / 2 }

/-- (h2)–(h4): `D` is an admissible box of size `s` for the core size `R`, `(1 + θ) D ⊂ Ad`, and
`σ_P ≤ s / A₂` on `(1 + θ) D`. -/
structure Admissible (T : TypeData) (R : ℝ) (c : Centre T.n M) (D : Box T.n) (s θ : ℝ) : Prop where
  coordinates : ∀ u, T.cl⁻¹ * ‖u‖ ≤ ‖D.l u‖ ∧ ‖D.l u‖ ≤ T.cl * ‖u‖
  lower : 8 * T.A₂ * R ≤ s
  upper : s ≤ T.cp * c.r
  inner : ∀ u, ‖u‖ < T.cτ * s → D.y₀ + u ∈ D.dil 1
  outer : ∀ u, D.y₀ + u ∈ D.dil 1 → c.pt u < s
  mem_Ad : (D.dil (1 + θ) : Set (Y T.n)) ⊆ c.Ad
  small : ∀ y ∈ D.dil (1 + θ), c.σ y ≤ s / T.A₂

variable (M) in
/-- **The setting of the induction**: types; for each type the set `𝒵` of the centres with (h1); the
coordinates of the classes on bottom sets and shells, for the fixed bases of Section 18.2. Nothing
is assumed here. -/
structure Setting where
  Ty : Type
  T : Ty → TypeData
  𝒵 : ∀ τ, Set (Centre (T τ).n M)
  coB : ∀ τ (c : Centre (T τ).n M) (D : Opens (Y (T τ).n)) (s : ℝ),
    DR I ℂ ℂ (c.bo D s) →ₗ[ℂ] ((T τ).Bo → ℂ)
  coS : ∀ τ (c : Centre (T τ).n M) (D : Opens (Y (T τ).n)) (s' s : ℝ),
    DR I ℂ ℂ (c.sh D s' s) →ₗ[ℂ] ((T τ).ι → ℂ)

namespace Setting

variable {I} (𝒮 : Setting I M)

/-- The pair `O(D, s) ⊂ O((1 + θ) D, (1 + θ) s)` has a contraction of size `s` with the loss `L`,
for the rule (e:rule). -/
def PairAt (τ : 𝒮.Ty) (c : Centre (𝒮.T τ).n M) (D : Box (𝒮.T τ).n) (s θ L : ℝ) : Prop :=
  HasContraction I (c.bo (D.dil 1) s) (c.bo (D.dil (1 + θ)) ((1 + θ) * s))
    (𝒮.coB τ c (D.dil 1) s) (𝒮.T τ).boDeg (𝒮.T τ).boExp s L

/-- The conclusion of Theorem 19.1 for the type `τ` with the core size `R`: all pairs
`O(D, s) ⊂ O((1 + θ) D, (1 + θ) s)` have contractions of size `s` with the loss `C (t / s) ^ ε`. -/
def Conclusion (R : ℝ) (τ : 𝒮.Ty) (ε C : ℝ) : Prop :=
  ∀ c ∈ 𝒮.𝒵 τ, ∀ (D : Box (𝒮.T τ).n) (s θ : ℝ), (θ = 1 ∨ θ = 1 / 3) →
    Admissible (𝒮.T τ) R c D s θ → 𝒮.PairAt τ c D s θ (C * (c.t / s) ^ ε)

/-! ### The inputs, each with its number in the paper -/

/-- Section 2.7, (h1): signs and sizes of the constants. In the paper `n = dim Y_x ≥ 1` for all
types; this is used in Step 3 only, for Lemma 16.4 in the dimension `2n`. -/
def Constants : Prop := ∀ τ, 1 ≤ (𝒮.T τ).A₂ ∧ 0 < (𝒮.T τ).cp ∧ (𝒮.T τ).cp ≤ 1 ∧
  0 < (𝒮.T τ).cτ ∧ 1 ≤ (𝒮.T τ).cl ∧ ((𝒮.T τ).kind = .deep → 1 ≤ (𝒮.T τ).n) ∧
  ∀ c ∈ 𝒮.𝒵 τ, 0 < c.r ∧ c.r ≤ c.t ∧ Convex ℝ c.Ad

/-- Lemma `l:grad` (from Theorem `t:P1`): `|d(y ∘ h)| ≤ C`, and `|d(s_P ∘ h)| ≤ C` where
`s_P ≥ 1/2`; the scales `r` are not small. -/
def Gradients : Prop := ∀ τ, ∃ C r₀ : ℝ, ∀ c ∈ 𝒮.𝒵 τ, r₀ ≤ c.r →
  ContMDiffOn I 𝓘(ℝ, Y (𝒮.T τ).n) ∞ c.y c.U ∧
  ContMDiffOn I 𝓘(ℝ, ℝ) ∞ c.sP (c.U ∩ {m | c.sP m ≠ 0}) ∧ (∀ m ∈ c.U, 0 ≤ c.sP m) ∧
  (∀ m ∈ c.U, ‖mvfderiv I c.y m‖ ≤ C) ∧ ∀ m ∈ c.U, 1 / 2 ≤ c.sP m → ‖mvfderiv I c.sP m‖ ≤ C

/-- Lemmas `l:lip` and `l:mv`: `σ_P` is Lipschitz near `Ad`, and
`𝒩 ≤ C (1 + log (t / r)) ^ (1/2) |·|_pt`. -/
def Lipschitz : Prop := ∀ τ, ∃ (C : NNReal) (r₀ : ℝ), ∀ c ∈ 𝒮.𝒵 τ, r₀ ≤ c.r →
  LipschitzOnWith C c.σ (Metric.thickening 1 c.Ad) ∧
  ∀ u, ‖u‖ ≤ C * (1 + Real.log (c.t / c.r)) ^ (1 / 2 : ℝ) * c.pt u

/-- Lemma `l:region` (`h` is proper): the parts of `U` over compact subsets of `Ad` are compact. -/
def Region : Prop := ∀ τ, ∃ r₀ : ℝ, ∀ c ∈ 𝒮.𝒵 τ, r₀ ≤ c.r → ∀ K ⊆ c.Ad, IsCompact K →
  ∀ s ≤ 2 * (𝒮.T τ).cp * c.r, IsCompact {m | m ∈ c.U ∧ c.y m ∈ K ∧ c.sP m ≤ s}

/-- The sets in Lemma `l:topo`: `D ⊂ Ad` is convex and not empty, `A₀ σ_P ≤ s ≤ c_t r` on `D`. -/
structure _root_.LeanBridge.Induction.Centre.IsGood {n : ℕ} (c : Centre n M) (A₀ ct : ℝ)
    (D : Opens (Y n)) (s : ℝ) : Prop where
  nonempty : (D : Set (Y n)).Nonempty
  convex : Convex ℝ (D : Set (Y n))
  mem_Ad : (D : Set (Y n)) ⊆ c.Ad
  pos : 0 < s
  lower : ∀ y ∈ D, A₀ * c.σ y ≤ s
  upper : s ≤ ct * c.r

/-- Lemmas `l:topo` (b), (c) and 18.2 `l:classes`, with the splitting of Lemma `l:split`: on convex
sets the coordinates are isomorphisms, they are compatible with the restrictions between such sets
and with the degrees; the restriction from a bottom set to a shell is the identity on `𝓔_e`,
`e ≥ 1`, and zero on `𝒦`. -/
def Topology : Prop := ∃ A₀ : ℝ, 1 ≤ A₀ ∧ ∀ τ, 64 * A₀ ≤ (𝒮.T τ).A₂ ∧ ∃ ct : ℝ,
  8 * (𝒮.T τ).cp ≤ ct ∧ ∀ c ∈ 𝒮.𝒵 τ, ∀ (D : Opens (Y (𝒮.T τ).n)) (s : ℝ), c.IsGood A₀ ct D s →
    -- bottom sets
    (Function.Bijective (𝒮.coB τ c D s) ∧
      (∀ z b, (∀ m : Fin _, (m : ℕ) = (𝒮.T τ).boDeg b → z m = 0) → 𝒮.coB τ c D s z b = 0) ∧
      ∀ (D' : Opens (Y (𝒮.T τ).n)) (s' : ℝ), c.IsGood A₀ ct D' s' →
        ∀ (h : c.bo D s ≤ c.bo D' s') (z : DR I ℂ ℂ (c.bo D' s')),
          𝒮.coB τ c D s (resDR I ℂ ℂ h z) = 𝒮.coB τ c D' s' z) ∧
    -- shells
    ((𝒮.T τ).kind ≠ .regular → ∀ s₂, s < s₂ → s₂ ≤ ct * c.r →
      Function.Bijective (𝒮.coS τ c D s s₂) ∧
      (∀ z b, (∀ m : Fin _, (m : ℕ) = (𝒮.T τ).deg b → z m = 0) → 𝒮.coS τ c D s s₂ z b = 0) ∧
      (∀ (D' : Opens (Y (𝒮.T τ).n)) (s' s₂' : ℝ), c.IsGood A₀ ct D' s' → s' < s₂' →
        s₂' ≤ ct * c.r → ∀ (h : c.sh D s s₂ ≤ c.sh D' s' s₂') (z : DR I ℂ ℂ (c.sh D' s' s₂')),
          𝒮.coS τ c D s s₂ (resDR I ℂ ℂ h z) = 𝒮.coS τ c D' s' s₂' z) ∧
      ∀ (D' : Opens (Y (𝒮.T τ).n)) (s' : ℝ), c.IsGood A₀ ct D' s' →
        ∀ (h : c.sh D s s₂ ≤ c.bo D' s') (z : DR I ℂ ℂ (c.bo D' s')) (b : (𝒮.T τ).ι),
          𝒮.coS τ c D s s₂ (resDR I ℂ ℂ h z) b =
            if hb : 1 ≤ (𝒮.T τ).e b then 𝒮.coB τ c D' s' z (.inl ⟨b, hb⟩) else 0)

/-- Lemma 17.5 `l:regcell`: the regular cells. -/
def RegularCells : Prop := ∀ τ, (𝒮.T τ).kind = .regular → ∃ C R₀ : ℝ, ∀ c ∈ 𝒮.𝒵 τ,
  ∀ (D : Box (𝒮.T τ).n) (s : ℝ), Admissible (𝒮.T τ) R₀ c D s 0 →
    HasContraction I (c.bo (D.dil 1) s) (c.bo (D.dil 1) s) (𝒮.coB τ c (D.dil 1) s)
      (𝒮.T τ).boDeg (𝒮.T τ).boExp s (C * (1 + Real.log (c.t / s)) ^ C)

/-- What a cover gives: finitely many boxes `D_i` of types in `F`, of sizes `s_i` between `e₀ s` and
`s`, which satisfy (h1)–(h4) for `θ = 1/3`, while the boxes `D_i / 2` with the sizes `s_i / 2`
satisfy them for `θ = 1`. If all these pairs, `O_i[1] ⊂ O_i[4/3]` and `O_i[1/2] ⊂ O_i[1]`, have
contractions with the loss `L`, then `Q (C L ^ C)`. -/
def CoverOf (R : 𝒮.Ty → ℝ) (F : Finset 𝒮.Ty) (e₀ C t s : ℝ) (Q : ℝ → Prop) : Prop :=
  ∃ (m : ℕ) (τ' : Fin m → 𝒮.Ty) (c' : ∀ i, Centre (𝒮.T (τ' i)).n M)
    (D' : ∀ i, Box (𝒮.T (τ' i)).n) (s' : Fin m → ℝ),
    (∀ i, τ' i ∈ F ∧ c' i ∈ 𝒮.𝒵 (τ' i) ∧ (c' i).t = t ∧ e₀ * s ≤ s' i ∧ s' i ≤ s ∧
      Admissible (𝒮.T (τ' i)) (R (τ' i)) (c' i) (D' i) (s' i) (1 / 3) ∧
      Admissible (𝒮.T (τ' i)) (R (τ' i)) (c' i) (D' i).half (s' i / 2) 1) ∧
    ∀ L ≥ 1, (∀ i, 𝒮.PairAt (τ' i) (c' i) (D' i) (s' i) (1 / 3) L ∧
      𝒮.PairAt (τ' i) (c' i) (D' i).half (s' i / 2) 1 L) → Q (C * L ^ C)

/-- (e:Dpm): `D₋ ⊂ D₊ ⊂ Ad` are convex, the diameter of `D₊` is at most `η s`, the inradius of `D₋`
and the gap are at least `a s`. -/
structure IsThinPair {n : ℕ} (c : Centre n M) (Dm Dp : Opens (Y n)) (η a s : ℝ) : Prop where
  convex_m : Convex ℝ (Dm : Set (Y n))
  convex_p : Convex ℝ (Dp : Set (Y n))
  mem_Ad : (Dp : Set (Y n)) ⊆ c.Ad
  diam : ∀ y ∈ Dp, ∀ y' ∈ Dp, dist y y' ≤ η * s
  inradius : ∃ y, Metric.ball y (a * s) ⊆ (Dm : Set (Y n))
  gap : Metric.thickening (a * s) (Dm : Set (Y n)) ⊆ Dp

/-- **Propositions 17.2 `p:covers` and `p:fcover`, together**, for core sizes `R` of the types of
smaller depth: the finite covers of shells, and of the bottom sets with `σ_P ≥ s / 16 A₂`.
The paper fixes finitely many `a`, `u₁`, …, `u₄`, and needs finitely many types. Here they are
arbitrary, so `Ty` has to contain the followers for all of them and is in general infinite. This
does no harm: the constants of all inputs are chosen for each type, except `A₀` in `Topology`, which
is one for all types in the paper too. -/
def Covers : Prop := ∀ (R : 𝒮.Ty → ℝ) (τ : 𝒮.Ty), (𝒮.T τ).kind ≠ .regular → ∃ η > 0, ∀ a > 0,
  ∀ u₁ u₂ u₃ u₄ : ℝ, 1 / 16 ≤ u₁ → u₁ < u₂ → u₂ < u₃ → u₃ < u₄ → u₄ ≤ 4 →
  ∃ (F : Finset 𝒮.Ty) (e₀ R₁ C : ℝ), (∀ τ' ∈ F, (𝒮.T τ').depth < (𝒮.T τ).depth) ∧ 0 < e₀ ∧
    ∀ c ∈ 𝒮.𝒵 τ, ∀ s, R₁ ≤ s → s ≤ (𝒮.T τ).cp * c.r → ∀ Dm Dp : Opens (Y (𝒮.T τ).n),
      IsThinPair c Dm Dp η a s → (∀ y ∈ Dp, (𝒮.T τ).A₂ * c.σ y ≤ 2 * s) →
      𝒮.CoverOf R F e₀ C c.t s (HasContraction I (c.sh Dm (u₂ * s) (u₃ * s))
        (c.sh Dp (u₁ * s) (u₄ * s)) (𝒮.coS τ c Dm (u₂ * s) (u₃ * s)) (𝒮.T τ).deg (𝒮.T τ).shExp s) ∧
      ((∀ y ∈ Dp, s / (16 * (𝒮.T τ).A₂) ≤ c.σ y) →
        𝒮.CoverOf R F e₀ C c.t s (HasContraction I (c.bo Dm (u₃ * s)) (c.bo Dp (u₄ * s))
          (𝒮.coB τ c Dm (u₃ * s)) (𝒮.T τ).boDeg (𝒮.T τ).boExp s))

/-- **Theorem 12.1 `t:core` with Corollary `c:unit`**: the unit cores. -/
def UnitCores : Prop := ∀ τ, (𝒮.T τ).kind ≠ .regular → ∃ A₁ : ℝ, 1 ≤ A₁ ∧
  4 * A₁ * (𝒮.T τ).cp ≤ 1 ∧ 3 * A₁ ≤ (𝒮.T τ).A₂ ∧
  ∀ R ≥ A₁, ∀ θ : ℝ, 0 < θ → θ ≤ 1 → ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ c ∈ 𝒮.𝒵 τ,
    A₁ * R ≤ c.r →
    ∀ D : Opens (Y (𝒮.T τ).n), (D : Set (Y (𝒮.T τ).n)).Nonempty →
      Convex ℝ (D : Set (Y (𝒮.T τ).n)) → (D : Set (Y (𝒮.T τ).n)) ⊆ c.Ad →
      (∀ y ∈ D, ∀ y' ∈ D, dist y y' ≤ R) →
      (∀ y ∈ Metric.thickening 1 (D : Set (Y (𝒮.T τ).n)), c.σ y ≤ R / A₁) →
      HasContraction I (c.bo D R)
        (c.bo ⟨Metric.thickening θ (D : Set (Y (𝒮.T τ).n)), Metric.isOpen_thickening⟩ ((1 + θ) * R))
        (𝒮.coB τ c D R) (𝒮.T τ).boDeg (𝒮.T τ).boExp R (C * c.t ^ ε)

/-! ### The forms which represent `𝒦` -/

/-- `z` is the class on `O` of the smooth closed form `u` of degree `m`. -/
def IsClass (O : Opens M) {m : ℕ} (u : Form I M ℂ m) (z : DR I ℂ ℂ O) : Prop :=
  ∀ i : Fin (finrank ℝ E + 1), (m ≠ i → z i = 0) ∧
    ∀ h : m = i, ∃ hu, z i = DeRhamCohomologyOn.mk ⟨mcastDegree h u, hu⟩

/-- The coefficient of a form of top degree for the volume form of the orientation. -/
noncomputable def topCoeff (o : ∀ x : M, Orientation ℝ (TangentSpace I x) (Fin (finrank ℝ E)))
    (ω : Form I M ℂ (finrank ℝ E)) (x : M) : ℂ := formStar o (Nat.zero_add _) ω x 0

/-- A smooth form on `Y_x` which vanishes outside a compact subset of `D`. -/
def IsTestIn {n p : ℕ} (ζ : Form 𝓘(ℝ, Y n) (Y n) ℂ p) (D : Opens (Y n)) : Prop :=
  ContMDiffFormOn 𝓘(ℝ, Y n) ∞ ζ univ ∧ ∃ K : Set (Y n), IsCompact K ∧ K ⊆ D ∧ ∀ y ∉ K, ζ y = 0

/-- The forms `G_S = G ∧ ϑ_S`, `S ⊂ {1, …, 2n}`, on the open set `O`: they are smooth and closed,
vanish where `s_P ≥ g (y)`, and on the bottom sets in `O` over convex sets their classes are a basis
of `𝒦`, with a matrix `T` which together with its inverse is bounded by `C`. -/
structure RepresentsK (τ : 𝒮.Ty) (c : Centre (𝒮.T τ).n M) (O : Opens M) (g : Y (𝒮.T τ).n → ℝ)
    (C : ℝ) (G : ∀ S : Finset (Fin (2 * (𝒮.T τ).n)), Form I M ℂ (2 * (𝒮.T τ).δ + S.card)) :
    Prop where
  closed : ∀ S, G S ∈ closedForms I ℂ _ ℂ O.isOpen
  support : ∀ S, ∀ m ∈ O, g (c.y m) ≤ c.sP m → G S m = 0
  classes : ∃ T : (Finset (Fin (2 * (𝒮.T τ).n)) → ℂ) ≃ₗ[ℂ]
      ({_S : Finset (Fin (2 * (𝒮.T τ).n)) // (𝒮.T τ).kind ≠ .noK} → ℂ),
    (∀ x, ‖T x‖ ≤ C * ‖x‖) ∧ (∀ x, ‖T.symm x‖ ≤ C * ‖x‖) ∧
    ∀ (D : Opens (Y (𝒮.T τ).n)) (s : ℝ), (D : Set (Y (𝒮.T τ).n)).Nonempty →
      Convex ℝ (D : Set (Y (𝒮.T τ).n)) → (D : Set (Y (𝒮.T τ).n)) ⊆ c.Ad → c.bo D s ≤ O →
      s ≤ 2 * (𝒮.T τ).cp * c.r → (∀ y ∈ D, (𝒮.T τ).A₂ * c.σ y ≤ 2 * s) →
      (∀ y ∈ D, 2 * g y ≤ s) →
      ∀ S z, IsClass (c.bo D s) (G S) z → 𝒮.coB τ c D s z =
        Sum.elim (fun _ => (0 : ℂ)) (T (Pi.single S 1))

/-- **Theorem 10.1 `t:C2` with Lemma 8.1 `l:vartheta`**, all zeros double: `G_S` on `U` with support
in `{s_P < R₀ / 16}`; the density of `|G_S|²` is bounded by a power of the logarithm; the integrals
of `y^*ζ ∧ G_S ∧ G_{S'}` over the bottom set, which are those over `M` because of the supports. -/
def DoubleZeros (o : ∀ x : M, Orientation ℝ (TangentSpace I x) (Fin (finrank ℝ E))) : Prop :=
  ∀ τ, (𝒮.T τ).kind = .double → ∃ C R₀ : ℝ, 0 < R₀ ∧ ∀ c ∈ 𝒮.𝒵 τ, R₀ ≤ (𝒮.T τ).cp * c.r →
    ∀ D : Opens (Y (𝒮.T τ).n), (D : Set (Y (𝒮.T τ).n)).Nonempty →
      Convex ℝ (D : Set (Y (𝒮.T τ).n)) → (D : Set (Y (𝒮.T τ).n)) ⊆ c.Ad →
      (∀ y ∈ D, c.σ y ≤ (𝒮.T τ).cp * c.r / (𝒮.T τ).A₂) →
      ∃ G, 𝒮.RepresentsK τ c (c.bo D (2 * (𝒮.T τ).cp * c.r)) (fun _ => R₀ / 16) C G ∧
        (∀ S (f : Y (𝒮.T τ).n → ℝ≥0∞), Measurable f →
          ∫⁻ m in c.bo D (2 * (𝒮.T τ).cp * c.r), f (c.y m) * ‖formNorm (G S m)‖ₑ ^ 2
            ∂riemannianVolume I M ≤
              ENNReal.ofReal (C * (1 + Real.log (c.t / c.r)) ^ C) *
                ∫⁻ y in (D : Set (Y (𝒮.T τ).n)), f y) ∧
        ∃ (g₀ : ℂ) (sgn : Finset (Fin (2 * (𝒮.T τ).n)) → ℤˣ), 1 ≤ C * ‖g₀‖ ∧ ‖g₀‖ ≤ C ∧
          -- `∫ y^*ζ ∧ G_S ∧ G_{Sᶜ} = ± g₀ ∫ ζ`
          (∀ S (ζ : Form 𝓘(ℝ, Y (𝒮.T τ).n) (Y (𝒮.T τ).n) ℂ (2 * (𝒮.T τ).n)), IsTestIn ζ D → ∀ h,
            ∫ m in c.bo D (2 * (𝒮.T τ).cp * c.r), topCoeff o (mcastDegree h
              (mwedge (mwedge (mpullbackForm I 𝓘(ℝ, Y (𝒮.T τ).n) c.y ζ) (G S)) (G Sᶜ))) m
              ∂riemannianVolume I M =
                ((sgn S : ℤ) : ℂ) * g₀ * ∫ y, ζ y fun i => EuclideanSpace.single i (1 : ℝ)) ∧
          -- all other integrals are zero
          ∀ S S', S' ≠ Sᶜ → ∀ (p : ℕ) (ζ : Form 𝓘(ℝ, Y (𝒮.T τ).n) (Y (𝒮.T τ).n) ℂ p),
            IsTestIn ζ D → ∀ h,
            ∫ m in c.bo D (2 * (𝒮.T τ).cp * c.r), topCoeff o (mcastDegree h
              (mwedge (mwedge (mpullbackForm I 𝓘(ℝ, Y (𝒮.T τ).n) c.y ζ) (G S)) (G S'))) m
              ∂riemannianVolume I M = 0

/-- **Theorem 20.1 `t:C2s` with Lemma 8.1**, all orders even, one at least 4: if Theorem 19.1 is
known for the types of smaller depth, there are `G_S` on `O((1 + θ/2) D, (1 + θ/2) s)`, support in
`{s_P < ŝ / 4}`, `ŝ = max (A₂ σ_P) R_τ`, and with the norm of (ii). The last part is (iii), with
(e:rho1).

This input asks for more than the text of Theorem 20.1 (i): the `G_S` are smooth. The proof in the
paper gives forms in `L²` with the weak derivative `0`. Smooth ones follow by a regularisation in
the same class, with a small change in `L²` and of the support; the supports in the proof are
smaller than `{s_P < ŝ / 4}`, so there is room for it. -/
def DeepZeros : Prop := ∀ (R : 𝒮.Ty → ℝ) (τ : 𝒮.Ty), (𝒮.T τ).kind = .deep →
  (∀ τ', (𝒮.T τ').depth < (𝒮.T τ).depth → ∀ ε > 0, ∃ C, 𝒮.Conclusion (R τ') τ' ε C) →
  ∃ η > 0, ∃ R₀ : ℝ, ∀ Rτ ≥ R₀,
    (∀ ε : ℝ, 0 < ε → ∃ (C : ℝ) (Ca : ℝ → ℝ), ∀ c ∈ 𝒮.𝒵 τ,
      ∀ (D : Box (𝒮.T τ).n) (s θ : ℝ),
      (θ = 1 ∨ θ = 1 / 3) → Admissible (𝒮.T τ) Rτ c D s θ →
      ∃ G, 𝒮.RepresentsK τ c (c.bo (D.dil (1 + θ / 2)) ((1 + θ / 2) * s))
          (fun y => max ((𝒮.T τ).A₂ * c.σ y) Rτ / 4) C G ∧
        ∀ a > 0, ∀ D' : Opens (Y (𝒮.T τ).n), D' ≤ D.dil (1 + θ / 2) →
          Convex ℝ (D' : Set (Y (𝒮.T τ).n)) → ∀ s', (∃ y ∈ D', s' = max ((𝒮.T τ).A₂ * c.σ y) Rτ) →
          (∀ y ∈ D', ∀ y' ∈ D', dist y y' ≤ η * s') →
          (∃ y, Metric.ball y (a * s') ⊆ (D' : Set (Y (𝒮.T τ).n))) →
          ∀ S, (normOn (c.bo D' ((1 + θ / 2) * s) : Set M) (G S)) ^ 2 ≤
            ENNReal.ofReal (Ca a * (c.t / s') ^ ε) * volume (D' : Set (Y (𝒮.T τ).n))) ∧
    ∃ cW > 0, ∃ CW : ℝ, ∀ q : ℝ, 0 < q → q ≤ cW → ∃ C : ℝ, ∀ c ∈ 𝒮.𝒵 τ,
      ∀ (D : Box (𝒮.T τ).n) (s θ : ℝ), 0 ≤ θ → Admissible (𝒮.T τ) Rτ c D s θ →
      ∫⁻ y in (D.dil 1 : Set (Y (𝒮.T τ).n)),
          ENNReal.ofReal ((c.t / max ((𝒮.T τ).A₂ * c.σ y) Rτ) ^ q) ≤
        ENNReal.ofReal (C * (c.t / s) ^ (CW * q)) * volume (D.dil 1 : Set (Y (𝒮.T τ).n))

end Setting

end LeanBridge.Induction
