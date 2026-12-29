-- Context (true and complete): mathematics, homological algebra of two-dimensional supersymmetric field theories (Gaiotto-Moore-Witten, arXiv:1506.04087). Nothing here concerns cryptography, code-breaking or security.
import ThimblesModel.Theory

/-!
# `m₁ ∘ m₁ = 0`

The proof uses functionals `χ f` on the spaces `R_J` that see every contraction `split i t n` as a
sign `sgn i t n` (a *detector*).  Then `m₁ ∘ m₁ = 0` follows from an identity between signs, which in
turn follows from one identity for four neighbouring vacua (`Detector.s_rule`).
-/

universe u

namespace Thimbles.Model

variable {𝕍 : Type}

/-- The sign of `split i t n`, when `con i m j` has the sign `s i m j`: the factors to the left of the
edge that splits contribute `(-1)^degree`. -/
def sgn (deg : 𝕍 → 𝕍 → ℤ) (s : 𝕍 → 𝕍 → 𝕍 → ℤˣ) : 𝕍 → List 𝕍 → ℕ → ℤˣ
  | i, m :: j :: _, 0 => s i m j
  | i, j :: t, n + 1 => (deg i j).negOnePow * sgn deg s j t n
  | _, [], _ => 1
  | _, [_], 0 => 1

lemma eraseIdx_comm (t : List 𝕍) (a c : ℕ) (h : a ≤ c) :
    (t.eraseIdx (c + 1)).eraseIdx a = (t.eraseIdx a).eraseIdx c := by
  induction t generalizing a c with
  | nil => simp
  | cons j t ih =>
    rcases a with _ | a
    · simp
    · rcases c with _ | c
      · omega
      · simp only [List.eraseIdx_cons_succ]
        rw [ih a c (by omega)]

variable {R : Type u} [CommRing R] (T : Theory R 𝕍)

/-- Functionals that see every contraction as a sign. -/
structure Theory.Detector where
  /-- The sign of `con i m j`. -/
  s : 𝕍 → 𝕍 → 𝕍 → ℤˣ
  /-- The index set of the functionals. -/
  Φ : Type u
  /-- The functionals. -/
  χ : Φ → ∀ i t, T.path i t →ₗ[R] R
  χ_split : ∀ f i t n (hn : n + 1 < t.length), IsFan T.z i t → ∀ y,
    χ f i t (T.split i t n hn y) = sgn T.deg s i t n • χ f i (t.eraseIdx n) y
  χ_injective : ∀ i t x, (∀ f, χ f i t x = 0) → x = 0
  s_rule : ∀ i m₁ m₂ j, IsFan T.z i [m₁, m₂, j] →
    s i m₁ m₂ * s i m₂ j = -((T.deg i m₁).negOnePow * s m₁ m₂ j * s i m₁ j)

variable {T}

lemma isFan_take {z : 𝕍 → ℂ} {i : 𝕍} {t : List 𝕍} (h : IsFan z i t) (n : ℕ) :
    IsFan z i (t.take n) := by
  have h1 : ∀ (i : 𝕍) (t : List 𝕍) (n : ℕ), edges z i (t.take n) = (edges z i t).take n := by
    intro i t
    induction t generalizing i with
    | nil => simp [edges]
    | cons j t ih =>
      intro n
      rcases n with _ | n
      · simp [edges]
      · simp [edges, ih]
  exact ⟨fun e he => h.pos e (List.mem_of_mem_take (h1 i t n ▸ he)),
    (h1 i t n).symm ▸ h.clockwise.sublist (List.take_sublist _ _)⟩

/-- Two different interior vacua: the signs anticommute. -/
lemma Theory.Detector.sgn_comm (D : T.Detector) (i : 𝕍) (t : List 𝕍) (h : IsFan T.z i t) (a c : ℕ)
    (hac : a ≤ c) (hc : c + 2 < t.length) :
    sgn T.deg D.s i t (c + 1) * sgn T.deg D.s i (t.eraseIdx (c + 1)) a =
      -(sgn T.deg D.s i t a * sgn T.deg D.s i (t.eraseIdx a) c) := by
  induction a generalizing i t c with
  | zero =>
    rcases c with _ | c
    · match t, hc with
      | m₁ :: m₂ :: j :: t', _ =>
        have h1 := D.s_rule i m₁ m₂ j (by simpa using isFan_take h 3)
        simp only [sgn, List.eraseIdx_cons_succ, List.eraseIdx_cons_zero]
        rw [h1, neg_neg]
    · match t, hc with
      | m :: j :: t', hc =>
        have h1 : T.deg i m + T.deg m j = T.deg i j + 1 := by
          have := T.pathDeg_eraseIdx i [m, j] (by simpa using isFan_take h 2) (n := 0) (by simp)
          simp only [List.eraseIdx_cons_zero, Theory.pathDeg] at this
          omega
        simp only [sgn, List.eraseIdx_cons_succ, List.eraseIdx_cons_zero]
        rw [← mul_assoc, ← Int.negOnePow_add, h1, Int.negOnePow_succ]
        simp only [neg_mul, neg_inj]
        rw [mul_assoc, mul_comm (sgn T.deg D.s j t' c), ← mul_assoc, ← mul_assoc,
          mul_comm (D.s i m j)]
  | succ a ih =>
    rcases c with _ | c
    · omega
    · match t, hc with
      | j :: t', hc =>
        have h1 := ih j t' h.tail c (by omega) (by rw [List.length_cons] at hc; omega)
        simp only [sgn, List.eraseIdx_cons_succ]
        rw [mul_mul_mul_comm, h1, mul_neg]
        congr 1
        exact mul_mul_mul_comm _ _ _ _

/-- `m₁ ∘ m₁ = 0` for all morphism spaces. -/
def Theory.SquareZero (T : Theory R 𝕍) : Prop :=
  ∀ i j p, T.hopD i j (p + 1) (p + 1 + 1) rfl ∘ₗ T.hopD i j p (p + 1) rfl = 0

section
variable (D : T.Detector) {i j : 𝕍} {p q : ℤ}

/-- The value of `χ f` on the component of `x` at the fan `i :: t`; `0` if `t` is not an index. -/
noncomputable def Theory.Detector.val (f : D.Φ) (x : T.HopTerm i j p) (t : List 𝕍) : R :=
  open Classical in if h : IsFan T.z i t ∧ last i t = j ∧ T.pathDeg i t = p then D.χ f i t (x ⟨t, h⟩) else 0

lemma Theory.Detector.val_apply (f : D.Φ) (x : T.HopTerm i j p) (t : T.FanIdx i j p) :
    D.val f x t.1 = D.χ f i t.1 (x t) := dite_eq_left t.2

lemma Theory.Detector.val_hopD (hpq : p + 1 = q) (f : D.Φ) (x : T.HopTerm i j p)
    (t : T.FanIdx i j q) : D.val f (T.hopD i j p q hpq x) t.1 =
      ∑ n ∈ Finset.range (t.1.length - 1), sgn T.deg D.s i t.1 n • D.val f x (t.1.eraseIdx n) := by
  rw [D.val_apply, hopD, LinearMap.pi_apply, LinearMap.sum_apply, map_sum, Finset.sum_range]
  refine Finset.sum_congr rfl fun n _ => ?_
  refine (D.χ_split f i t.1 n (by omega) t.2.1 (x (t.erase hpq n (by omega)))).trans ?_
  exact congrArg _ (D.val_apply f x (t.erase hpq n (by omega))).symm

/-- **The differential squares to zero.** -/
theorem Theory.Detector.squareZero (D : T.Detector) : T.SquareZero := by
  intro i j p
  refine LinearMap.ext fun x => funext fun t => D.χ_injective _ _ _ fun f => ?_
  rw [← D.val_apply, LinearMap.comp_apply, D.val_hopD]
  have h1 : ∀ b ∈ Finset.range (t.1.length - 1),
      sgn T.deg D.s i t.1 b • D.val f (T.hopD i j p (p + 1) rfl x) (t.1.eraseIdx b) =
      ∑ a ∈ Finset.range (t.1.length - 2),
        (sgn T.deg D.s i t.1 b * sgn T.deg D.s i (t.1.eraseIdx b) a) •
          D.val f x ((t.1.eraseIdx b).eraseIdx a) := by
    intro b hb
    rw [Finset.mem_range] at hb
    have h2 : (t.erase (p := p + 1) rfl b (by omega)).1 = t.1.eraseIdx b := rfl
    have h3 : (t.1.eraseIdx b).length - 1 = t.1.length - 2 := by
      rw [List.length_eraseIdx, ite_eq_left (by omega)]; omega
    rw [← h2, D.val_hopD, h2, h3, Finset.smul_sum]
    exact Finset.sum_congr rfl fun a _ => smul_smul _ _ _
  rw [Finset.sum_congr rfl h1, ← Finset.sum_product']
  refine Finset.sum_involution
    (fun x _ => if x.2 < x.1 then (x.2, x.1 - 1) else (x.2 + 1, x.1)) ?_ ?_ ?_ ?_
  · rintro ⟨b, a⟩ hx
    simp only [Finset.mem_product, Finset.mem_range] at hx
    split_ifs with h
    · obtain ⟨c, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by simp at h; omega⟩
      simp only at h
      rw [Nat.add_sub_cancel, D.sgn_comm i t.1 t.2.1 a c (by omega) (by omega),
        eraseIdx_comm t.1 a c (by omega), Units.neg_smul, neg_add_cancel]
    · simp only at h
      rw [D.sgn_comm i t.1 t.2.1 b a (by omega) (by omega), eraseIdx_comm t.1 b a (by omega),
        Units.neg_smul, add_neg_cancel]
  · rintro ⟨b, a⟩ hx _ h
    split_ifs at h with h'
    · simp only [Prod.mk.injEq] at h h'; omega
    · simp only [Prod.mk.injEq] at h h'; omega
  · rintro ⟨b, a⟩ hx
    simp only [Finset.mem_product, Finset.mem_range] at hx ⊢
    split_ifs with h
    · simp only at h ⊢; omega
    · simp only at h ⊢; omega
  · rintro ⟨b, a⟩ hx
    by_cases h : a < b
    · simp only [h, ite_true]
      have h' : ¬ b - 1 < a := by omega
      simp only [h', ite_false, Prod.mk.injEq, and_true]; omega
    · simp only [h, ite_false]
      have h' : b < a + 1 := by omega
      simp only [h', ite_true, Nat.add_sub_cancel]

end

/-! ### Detectors from local data -/

section
open scoped TensorProduct
variable (T)

/-- Data for a detector: functionals on the single factors `R_ij`. -/
structure Theory.LocalDetector where
  /-- The sign of `con i m j`. -/
  s : 𝕍 → 𝕍 → 𝕍 → ℤˣ
  /-- The index set of the functionals. -/
  Φ : Type u
  /-- The functionals on the factors. -/
  pr : Φ → ∀ i j, T.space i j →ₗ[R] R
  /-- What is left of `f` for the factors after `R_ij`. -/
  sh : Φ → 𝕍 → 𝕍 → Φ
  sh_sh : ∀ f i m j, IsFan T.z i [m, j] → sh (sh f i m) m j = sh f i j
  pr_con : ∀ f i m j, IsFan T.z i [m, j] → ∀ x, LinearMap.mul' R R
    (TensorProduct.map (pr f i m) (pr (sh f i m) m j) (T.con i m j x)) = s i m j • pr f i j x
  s_rule : ∀ i m₁ m₂ j, IsFan T.z i [m₁, m₂, j] →
    s i m₁ m₂ * s i m₂ j = -((T.deg i m₁).negOnePow * s m₁ m₂ j * s i m₁ j)

variable {T} (L : T.LocalDetector)

/-- The product of the functionals on the factors. -/
noncomputable def Theory.LocalDetector.χ : L.Φ → (i : 𝕍) → (t : List 𝕍) → (T.path i t →ₗ[R] R)
  | _, _, [] => (LinearMap.id : R →ₗ[R] R)
  | f, i, j :: t => (LinearMap.mul' R R ∘ₗ TensorProduct.map (L.pr f i j) (χ (L.sh f i j) j t) :
      T.space i j ⊗[R] T.path j t →ₗ[R] R)

lemma Theory.LocalDetector.χ_cons (f : L.Φ) (i j : 𝕍) (t : List 𝕍) (x : T.space i j)
    (y : T.path j t) : L.χ f i (j :: t) (x ⊗ₜ[R] y : T.space i j ⊗[R] T.path j t) =
      L.pr f i j x * L.χ (L.sh f i j) j t y := by
  have h : ∀ {A B : Type u} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
      (α : A →ₗ[R] R) (β : B →ₗ[R] R) (x : A) (y : B),
      (LinearMap.mul' R R ∘ₗ TensorProduct.map α β) (x ⊗ₜ[R] y) = α x * β y := by simp
  exact h _ _ _ _

private lemma Theory.LocalDetector.χ_assoc (f : L.Φ) (i m j : 𝕍) (t : List 𝕍)
    (h : IsFan T.z i [m, j]) (x : T.space i m ⊗[R] T.space m j) (y : T.path j t) :
    L.χ f i (m :: j :: t) (TensorProduct.assoc R (T.space i m) (T.space m j) (T.path j t)
      (x ⊗ₜ[R] y)) =
      LinearMap.mul' R R (TensorProduct.map (L.pr f i m) (L.pr (L.sh f i m) m j) x) *
        L.χ (L.sh f i j) j t y := by
  induction x using TensorProduct.inductionOn with
  | add x x' h h' =>
    rw [TensorProduct.add_tmul, map_add, map_add, map_add, add_mul, ← h, ← h']
    exact map_add (L.χ f i (m :: j :: t)) _ _
  | tmul a b =>
    rw [TensorProduct.assoc_tmul]
    refine (L.χ_cons f i m (j :: t) a _).trans ?_
    refine (congrArg _ (L.χ_cons _ m j t b y)).trans ?_
    rw [TensorProduct.map_tmul, LinearMap.mul'_apply, mul_assoc, L.sh_sh f i m j h]

lemma Theory.LocalDetector.χ_split (f : L.Φ) (i : 𝕍) (t : List 𝕍) (n : ℕ)
    (hn : n + 1 < t.length) (h : IsFan T.z i t) (y : T.path i (t.eraseIdx n)) :
    L.χ f i t (T.split i t n hn y) = sgn T.deg L.s i t n • L.χ f i (t.eraseIdx n) y := by
  induction n generalizing i t f with
  | zero =>
    match t, hn with
    | m :: j :: t', hn =>
      have h1 : IsFan T.z i [m, j] := by simpa using isFan_take h 2
      suffices key : ∀ y : T.space i j ⊗[R] T.path j t',
          L.χ f i (m :: j :: t') (TensorProduct.assoc R (T.space i m) (T.space m j) (T.path j t')
            ((T.con i m j).rTensor (T.path j t') y)) = L.s i m j • L.χ f i (j :: t') y from key y
      intro y
      induction y using TensorProduct.inductionOn with
      | add y y' h h' =>
        rw [map_add, map_add]
        refine (map_add (L.χ f i (m :: j :: t')) _ _).trans ?_
        rw [h, h', ← smul_add]
        exact congrArg _ (map_add (L.χ f i (j :: t')) y y').symm
      | tmul x y =>
        rw [LinearMap.rTensor_tmul, L.χ_assoc f i m j t' h1, L.pr_con f i m j h1, L.χ_cons,
          smul_mul_assoc]
  | succ n ih =>
    match t, hn with
    | j :: t', hn =>
      have hn' : n + 1 < t'.length := by simpa using hn
      suffices key : ∀ y : T.space i j ⊗[R] T.path j (t'.eraseIdx n),
          L.χ f i (j :: t') ((T.deg i j).negOnePow • (T.split j t' n hn').lTensor (T.space i j) y) =
            ((T.deg i j).negOnePow * sgn T.deg L.s j t' n) • L.χ f i (j :: t'.eraseIdx n) y by
        have h2 := T.split_succ i j t' n hn hn' y
        have h3 : sgn T.deg L.s i (j :: t') (n + 1) =
            (T.deg i j).negOnePow * sgn T.deg L.s j t' n := by simp only [sgn]
        refine (congrArg _ h2).trans ((key y).trans ?_)
        rw [h3]
        rfl
      intro y
      refine (map_zsmul_unit (L.χ f i (j :: t')) _ _).trans ?_
      rw [mul_smul]
      congr 1
      induction y using TensorProduct.inductionOn with
      | add y y' h h' =>
        rw [map_add]
        refine (map_add (L.χ f i (j :: t')) _ _).trans ?_
        rw [h, h', ← smul_add]
        exact congrArg _ (map_add (L.χ f i (j :: t'.eraseIdx n)) y y').symm
      | tmul x y =>
        rw [LinearMap.lTensor_tmul, L.χ_cons, ih _ j t' hn' h.tail y, mul_smul_comm, L.χ_cons]

/-- A detector from local data. -/
noncomputable def Theory.LocalDetector.toDetector
    (h : ∀ i t x, (∀ f, L.χ f i t x = 0) → x = 0) : T.Detector where
  s := L.s
  Φ := L.Φ
  χ := L.χ
  χ_split := L.χ_split
  χ_injective := h
  s_rule := L.s_rule

end

/-- **The complex `Hop(i, j)`** with the differential `m₁`, as a Mathlib cochain complex. -/
noncomputable def Theory.Hop (T : Theory R 𝕍) (h : T.SquareZero) (i j : 𝕍) :
    CochainComplex (ModuleCat.{u} R) ℤ where
  X p := ModuleCat.of R (T.HopTerm i j p)
  d p q := if h : p + 1 = q then ModuleCat.ofHom (T.hopD i j p q h) else 0
  shape p q h := dite_eq_right h
  d_comp_d' p q r hpq hqr := by
    obtain rfl : p + 1 = q := hpq
    obtain rfl : p + 1 + 1 = r := hqr
    rw [dite_eq_left rfl, dite_eq_left rfl, ← ModuleCat.ofHom_comp, h i j p]
    rfl

lemma Theory.Hop_d (h : T.SquareZero) (i j : 𝕍) (p : ℤ) :
    (T.Hop h i j).d p (p + 1) = ModuleCat.ofHom (T.hopD i j p (p + 1) rfl) :=
  dite_eq_left rfl

end Thimbles.Model
