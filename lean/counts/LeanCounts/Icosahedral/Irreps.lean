/-
Context (true and complete): pure mathematics (characters of finite groups, in Lean 4). Nothing here
concerns cryptography or security.

Paper: `papers/note-2I-E8/note-2I-E8.tex`, notation of Section 2: the irreducible representations of
the binary icosahedral group `Γ = SL(2,5)` are `1, 2, 2', 3, 3', 4, 4', 5, 6`.
  * `Γ_perfect`       `Γ` is equal to its commutator subgroup
  * `irr`, `irr_char`, `irr_irreducible`   the nine representations and their characters
  * `char_eq`         every character is the sum of the nine with the multiplicities `mult ρ i`;
                      so there is no tenth irreducible representation
  * `hom_eq_sum`      the pairing of two representations, in terms of the multiplicities
  * `sum_char_sq`     `∑ χ(x²)`, with the signs `eps` of Frobenius and Schur
Nothing is assumed. The names that are not in the plan are in the namespace `Counts.Icosahedral`.
-/
import Geomlib.Algebra.FiniteGroupCharacter
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

namespace Counts
open Matrix Representation Module
open scoped commutatorElement

/-- the binary icosahedral group, as `SL(2,5)` -/
abbrev Γ := SpecialLinearGroup (Fin 2) (ZMod 5)

namespace Icosahedral

/-- a generator of order 4 -/
def s₀ : Γ := ⟨!![0, -1; 1, 0], by decide⟩
/-- a generator of order 10 -/
def g₀ : Γ := ⟨!![-1, 1; 0, -1], by decide⟩

/-! ## Normal forms -/

section Words
variable {α : Type*} (mul : α → α → α) (one s g : α)

/-- powers -/
def pw : ℕ → α
  | 0 => one
  | n + 1 => mul (pw n) g

/-- representatives of the 12 cosets of `⟨g⟩` -/
def cosetRep : Fin 12 → α :=
  let p := fun n x => mul (pw mul one g n) x
  let t := mul s (p 2 s)
  ![one, s, p 1 s, p 2 s, p 3 s, p 4 s, t, p 1 t, p 2 t, p 3 t, p 4 t, mul s (p 3 t)]

/-- the 120 words -/
def word (p : Fin 12 × Fin 10) : α := mul (cosetRep mul one s g p.1) (pw mul one g p.2)
end Words

/-- multiplication by `s` on the cosets, with the power of `g` -/
def sT : Fin 12 → Fin 12 × ℕ :=
  ![(1, 0), (0, 5), (5, 4), (6, 0), (7, 1), (2, 1), (3, 5), (4, 4), (10, 4), (11, 0), (8, 1),
    (9, 5)]
/-- multiplication by `g` on the cosets, with the power of `g` -/
def gT : Fin 12 → Fin 12 × ℕ :=
  ![(0, 1), (2, 0), (3, 0), (4, 0), (5, 0), (1, 5), (7, 0), (8, 0), (9, 0), (10, 0), (6, 5),
    (11, 9)]
/-- the number of the word `x * word p` -/
def shift (T : Fin 12 → Fin 12 × ℕ) (p : Fin 12 × Fin 10) : Fin 12 × Fin 10 :=
  ((T p.1).1, ⟨((T p.1).2 + p.2.val) % 10, Nat.mod_lt _ (by norm_num)⟩)

/-- the words in `Γ` -/
def nf : Fin 12 × Fin 10 → Γ := word (· * ·) 1 s₀ g₀

theorem nf_bijective : Function.Bijective nf := by
  constructor
  · unfold Function.Injective; decide +kernel
  · unfold Function.Surjective; decide +kernel

theorem nf_s : ∀ p, s₀ * nf p = nf (shift sT p) := by decide +kernel
theorem nf_g : ∀ p, g₀ * nf p = nf (shift gT p) := by decide +kernel

/-- `s₀` and `g₀` generate `Γ`. -/
theorem mem_of_generators (Q : Submonoid Γ) (hs : s₀ ∈ Q) (hg : g₀ ∈ Q) (x : Γ) : x ∈ Q := by
  obtain ⟨p, rfl⟩ := nf_bijective.2 x
  have hp : ∀ n, pw (· * ·) 1 g₀ n ∈ Q := fun n => by
    induction n with
    | zero => exact Q.one_mem
    | succ n ih => exact Q.mul_mem ih hg
  have hm : ∀ n x, x ∈ Q → pw (· * ·) 1 g₀ n * x ∈ Q := fun n x hx => Q.mul_mem (hp n) hx
  have ht := Q.mul_mem hs (hm 2 _ hs)
  refine Q.mul_mem ?_ (hp _)
  generalize p.1 = i
  fin_cases i
  exacts [Q.one_mem, hs, hm 1 _ hs, hm 2 _ hs, hm 3 _ hs, hm 4 _ hs, ht, hm 1 _ ht, hm 2 _ ht,
    hm 3 _ ht, hm 4 _ ht, Q.mul_mem hs (hm 3 _ ht)]

theorem s₀_commutator : ∃ x y : Γ, ⁅x, y⁆ = s₀ :=
  ⟨⟨!![0, 2; 2, 0], by decide⟩, ⟨!![1, 1; 2, 3], by decide⟩, by decide +kernel⟩
theorem g₀_commutator : ∃ x y : Γ, ⁅x, y⁆ = g₀ :=
  ⟨⟨!![0, 1; 4, 3], by decide⟩, ⟨!![0, 1; 4, 2], by decide⟩, by decide +kernel⟩

end Icosahedral
open Icosahedral

/-- `Γ` is perfect. -/
theorem Γ_perfect : commutator Γ = ⊤ := by
  refine top_le_iff.mp fun x _ => mem_of_generators (commutator Γ).toSubmonoid ?_ ?_ x
  · obtain ⟨x, y, h⟩ := s₀_commutator
    rw [← h]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
  · obtain ⟨x, y, h⟩ := g₀_commutator
    rw [← h]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)

namespace Icosahedral

/-- A homomorphism from `Γ` to a commutative group is trivial. -/
theorem hom_comm_trivial {A : Type*} [Group A] [IsMulCommutative A] (f : Γ →* A) (x : Γ) :
    f x = 1 := by
  have h : commutator Γ ≤ f.ker := Group.Abelianization.commutator_le_ker f
  rw [Γ_perfect] at h
  exact h (Subgroup.mem_top x)

/-! ## The nine classes -/

/-- representatives of the nine classes -/
def cr : Fin 9 → Γ :=
  ![1, s₀ * s₀, g₀ * g₀, g₀ * (g₀ * (g₀ * g₀)), g₀, g₀ * (g₀ * g₀), s₀, s₀ * g₀,
    s₀ * (g₀ * (s₀ * g₀))]
/-- the numbers of elements of the classes -/
def cn : Fin 9 → ℕ := ![1, 1, 12, 12, 12, 12, 30, 20, 20]
/-- the class of the square -/
def sq : Fin 9 → Fin 9 := ![0, 0, 3, 2, 2, 3, 1, 8, 8]
/-- the class of an element, from its trace and one entry outside of the diagonal -/
def cl (x : Γ) : Fin 9 :=
  let t := x.1 0 0 + x.1 1 1
  let c := if x.1 0 1 = 0 then x.1 1 0 else x.1 0 1
  if t = 0 then 6 else if t = 1 then 7 else if t = 4 then 8
  else if t = 2 then (if c = 0 then 0 else if c = 1 ∨ c = 4 then 3 else 2)
  else (if c = 0 then 1 else if c = 1 ∨ c = 4 then 4 else 5)

theorem cl_conj : ∀ x : Γ, ∃ y : Γ, y * x = cr (cl x) * y := by decide +kernel
theorem cl_card : ∀ i : Fin 9, (Finset.univ.filter fun x : Γ => cl x = i).card = cn i := by
  decide +kernel
theorem cl_inv : ∀ x : Γ, cl x⁻¹ = cl x := by decide +kernel
theorem cl_sq : ∀ x : Γ, cl (x * x) = sq (cl x) := by decide +kernel
theorem cl_cr : ∀ i, cl (cr i) = i := by decide +kernel
theorem card_Γ : Nat.card Γ = 120 := by rw [Nat.card_eq_fintype_card]; decide +kernel

/-- a sum over the group, as a sum over the classes -/
theorem sum_cl (f : Fin 9 → ℂ) : ∑ x : Γ, f (cl x) = ∑ i, (cn i : ℂ) * f i := by
  rw [← Finset.sum_fiberwise (s := Finset.univ) (g := cl)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_congr rfl (g := fun _ => f i)
    (fun x hx => by rw [(Finset.mem_filter.mp hx).2]), Finset.sum_const, cl_card, nsmul_eq_mul]

/-- a character depends only on the class -/
theorem char_cl {V : Type*} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ Γ V) (x : Γ) :
    ρ.character x = ρ.character (cr (cl x)) := by
  obtain ⟨y, hy⟩ := cl_conj x
  have h : cr (cl x) = y * x * y⁻¹ := by rw [hy]; group
  rw [h, char_conj]

/-! ## Numbers `a + b φ` with integers `a, b`, where `φ² = φ + 1` -/

/-- the product `(a + b φ) (c + d φ)` -/
def zmul (x y : ℤ × ℤ) : ℤ × ℤ := (x.1 * y.1 + x.2 * y.2, x.1 * y.2 + x.2 * y.1 + x.2 * y.2)

/-- the value `a + b φ` -/
noncomputable def ev (φ : ℂ) (x : ℤ × ℤ) : ℂ := x.1 + x.2 * φ

theorem ev_add (φ : ℂ) (x y : ℤ × ℤ) : ev φ (x + y) = ev φ x + ev φ y := by
  simp only [ev, Prod.fst_add, Prod.snd_add]; push_cast; ring
theorem ev_sub (φ : ℂ) (x y : ℤ × ℤ) : ev φ (x - y) = ev φ x - ev φ y := by
  simp only [ev, Prod.fst_sub, Prod.snd_sub]; push_cast; ring
theorem ev_nsmul (φ : ℂ) (n : ℕ) (x : ℤ × ℤ) : ev φ (n • x) = n * ev φ x := by
  simp only [ev, Prod.smul_fst, Prod.smul_snd]; simp only [nsmul_eq_mul]; push_cast; ring
theorem ev_mul {φ : ℂ} (h : φ ^ 2 = φ + 1) (x y : ℤ × ℤ) :
    ev φ (zmul x y) = ev φ x * ev φ y := by
  simp only [ev, zmul]; push_cast; linear_combination (-(x.2 : ℂ) * y.2) * h
theorem ev_sum (φ : ℂ) {ι : Type*} (s : Finset ι) (f : ι → ℤ × ℤ) :
    ev φ (∑ i ∈ s, f i) = ∑ i ∈ s, ev φ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ev]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ev_add, ih]

/-- Two by two matrices with entries `x + y β`, where `x, y` are as above and `β² = β - 1`. -/
abbrev M2 := Fin 2 → Fin 2 → (ℤ × ℤ) × (ℤ × ℤ)

/-- the product `(x + y β) (z + t β)` -/
def wmul (x y : (ℤ × ℤ) × (ℤ × ℤ)) : (ℤ × ℤ) × (ℤ × ℤ) :=
  (zmul x.1 y.1 - zmul x.2 y.2, zmul x.1 y.2 + zmul x.2 y.1 + zmul x.2 y.2)

/-- the product of matrices -/
def mmul (A B : M2) : M2 := fun i j => wmul (A i 0) (B 0 j) + wmul (A i 1) (B 1 j)

/-- the matrix of complex numbers -/
noncomputable def em (φ β : ℂ) (A : M2) : Matrix (Fin 2) (Fin 2) ℂ :=
  fun i j => ev φ (A i j).1 + ev φ (A i j).2 * β

theorem em_mul {φ β : ℂ} (h : φ ^ 2 = φ + 1) (hβ : β ^ 2 = β - 1) (A B : M2) :
    em φ β (mmul A B) = em φ β A * em φ β B := by
  ext i j
  simp only [em, mmul, wmul, Matrix.mul_apply, Fin.sum_univ_two, Prod.fst_add, Prod.snd_add,
    ev_add, ev_sub, ev_mul h]
  linear_combination (-(ev φ (A i 0).2 * ev φ (B 0 j).2) - ev φ (A i 1).2 * ev φ (B 1 j).2) * hβ

/-- the image of `s₀` in the representation `2` -/
def sR : M2 := ![![((0, 0), (0, 0)), ((0, 0), (1, 0))], ![((-1, 0), (1, 0)), ((0, 0), (0, 0))]]
/-- the image of `g₀` in the representation `2` -/
def gR : M2 := ![![((0, 0), (0, 0)), ((-1, 0), (0, 0))], ![((1, 0), (0, 0)), ((0, 1), (0, 0))]]
/-- the unit matrix -/
def oneR : M2 := ![![((1, 0), (0, 0)), ((0, 0), (0, 0))], ![((0, 0), (0, 0)), ((1, 0), (0, 0))]]

/-- the images of the words -/
def nfR : Fin 12 × Fin 10 → M2 := word mmul oneR sR gR

theorem nfR_s : ∀ p, mmul sR (nfR p) = nfR (shift sT p) := by decide +kernel
theorem nfR_g : ∀ p, mmul gR (nfR p) = nfR (shift gT p) := by decide +kernel
theorem nfR_one : nfR (0, 0) = oneR := by decide +kernel
theorem nf_one : nf (0, 0) = 1 := by decide +kernel

/-! ## The character table -/

/-- The character table: rows `1, 2, 2', 3, 3', 4, 4', 5, 6`, columns the nine classes; the entry
`(a, b)` stands for `a + b φ`, where `φ` is the golden ratio. -/
def tab : Fin 9 → Fin 9 → ℤ × ℤ := ![
  ![(1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0)],
  ![(2, 0), (-2, 0), (-1, 1), (0, -1), (0, 1), (1, -1), (0, 0), (1, 0), (-1, 0)],
  ![(2, 0), (-2, 0), (0, -1), (-1, 1), (1, -1), (0, 1), (0, 0), (1, 0), (-1, 0)],
  ![(3, 0), (3, 0), (1, -1), (0, 1), (0, 1), (1, -1), (-1, 0), (0, 0), (0, 0)],
  ![(3, 0), (3, 0), (0, 1), (1, -1), (1, -1), (0, 1), (-1, 0), (0, 0), (0, 0)],
  ![(4, 0), (4, 0), (-1, 0), (-1, 0), (-1, 0), (-1, 0), (0, 0), (1, 0), (1, 0)],
  ![(4, 0), (-4, 0), (-1, 0), (-1, 0), (1, 0), (1, 0), (0, 0), (-1, 0), (1, 0)],
  ![(5, 0), (5, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (-1, 0), (-1, 0)],
  ![(6, 0), (-6, 0), (1, 0), (1, 0), (-1, 0), (-1, 0), (0, 0), (0, 0), (0, 0)]]

/-- the dimensions -/
def dm : Fin 9 → ℕ := ![1, 2, 2, 3, 3, 4, 4, 5, 6]
/-- the signs of Frobenius and Schur: 1 orthogonal, -1 symplectic -/
def eps : Fin 9 → ℤ := ![1, -1, -1, 1, 1, 1, -1, 1, -1]

/-- 120 times the pairing of two class functions -/
def ip (f g : Fin 9 → ℤ × ℤ) : ℤ × ℤ := ∑ c, cn c • zmul (f c) (g c)

theorem ip_tab : ∀ i j, ip (tab i) (tab j) = if i = j then (120, 0) else 0 := by decide +kernel
theorem tab_columns : ∀ c c', cn c • ∑ i, zmul (tab i c) (tab i c') =
    if c = c' then (120, 0) else 0 := by decide +kernel
theorem tab_sq : ∀ i, ∑ c, cn c • tab i (sq c) = (120 * eps i, 0) := by decide +kernel
theorem nfR_trace : ∀ p, nfR p 0 0 + nfR p 1 1 = (tab 1 (cl (nf p)), 0) := by decide +kernel

/-- the values at the golden ratio -/
noncomputable def val (x : ℤ × ℤ) : ℂ := ev Real.goldenRatio x

theorem golden : (Real.goldenRatio : ℂ) ^ 2 = Real.goldenRatio + 1 := by
  exact_mod_cast Real.goldenRatio_sq

theorem val_mul (x y : ℤ × ℤ) : val (zmul x y) = val x * val y := ev_mul golden x y
theorem val_int (n : ℤ) : val (n, 0) = n := by simp [val, ev]
theorem val_zero : val 0 = 0 := by simp [val, ev]

/-! ## The nine representations -/

/-- the representation on `ℂⁿ` given by matrices -/
noncomputable def ofMat {G : Type*} [Group G] {n : ℕ} (M : G →* Matrix (Fin n) (Fin n) ℂ) :
    Representation ℂ G (Fin n → ℂ) :=
  (Matrix.toLinAlgEquiv' (R := ℂ) (n := Fin n)).toAlgHom.toMonoidHom.comp M

theorem ofMat_char {G : Type*} [Group G] {n : ℕ} (M : G →* Matrix (Fin n) (Fin n) ℂ) (x : G) :
    (ofMat M).character x = (M x).trace :=
  Matrix.trace_mulVecLin_eq _

/-- the class function `f` is a character -/
def IsChar (f : Fin 9 → ℤ × ℤ) : Prop :=
  ∃ (n : ℕ) (ρ : Representation ℂ Γ (Fin n → ℂ)), ∀ x, ρ.character x = val (f (cl x))

/-- the representation of dimension 2 for a root of `φ² = φ + 1` -/
theorem exists_two {φ : ℂ} (h : φ ^ 2 = φ + 1) :
    ∃ ρ : Representation ℂ Γ (Fin 2 → ℂ), ∀ x, ρ.character x = ev φ (tab 1 (cl x)) := by
  obtain ⟨β, hβ⟩ : ∃ β : ℂ, β ^ 2 = β - 1 := by
    have h3 : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by
      exact_mod_cast Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
    refine ⟨(1 + Real.sqrt 3 * Complex.I) / 2, ?_⟩
    linear_combination (3 / 4 : ℂ) * Complex.I_sq + (Complex.I ^ 2 / 4) * h3
  let e := Equiv.ofBijective _ nf_bijective
  let r : Γ → Matrix (Fin 2) (Fin 2) ℂ := fun x => em φ β (nfR (e.symm x))
  have hr : ∀ p, r (nf p) = em φ β (nfR p) := fun p => by
    show em φ β (nfR (e.symm (e p))) = _
    rw [Equiv.symm_apply_apply]
  have h1 : r 1 = 1 := by
    rw [← nf_one, hr, nfR_one]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [em, oneR, ev]
  have hs : ∀ x, r (s₀ * x) = em φ β sR * r x := fun x => by
    obtain ⟨p, rfl⟩ := nf_bijective.2 x
    rw [nf_s, hr, hr, ← em_mul h hβ, nfR_s]
  have hg : ∀ x, r (g₀ * x) = em φ β gR * r x := fun x => by
    obtain ⟨p, rfl⟩ := nf_bijective.2 x
    rw [nf_g, hr, hr, ← em_mul h hβ, nfR_g]
  let Q : Submonoid Γ :=
    { carrier := {x | ∀ y, r (x * y) = r x * r y}
      one_mem' := fun y => by rw [one_mul, h1, one_mul]
      mul_mem' := fun {a b} ha hb y => by rw [mul_assoc, ha, hb, ha b, mul_assoc] }
  have hQ : ∀ x, x ∈ Q := mem_of_generators Q
    (fun y => by
      have h2 := hs 1
      rw [mul_one, h1, mul_one] at h2
      rw [hs, h2])
    (fun y => by
      have h2 := hg 1
      rw [mul_one, h1, mul_one] at h2
      rw [hg, h2])
  refine ⟨ofMat ⟨⟨r, h1⟩, fun x y => hQ x y⟩, fun x => ?_⟩
  obtain ⟨p, rfl⟩ := nf_bijective.2 x
  rw [ofMat_char]
  show (r (nf p)).trace = _
  have h2 := nfR_trace p
  rw [hr, Matrix.trace_fin_two]
  simp only [em]
  have h3 : ev φ (nfR p 0 0).2 + ev φ (nfR p 1 1).2 = 0 := by
    rw [← ev_add, ← Prod.snd_add, h2]; simp [ev]
  have h4 : ev φ (nfR p 0 0).1 + ev φ (nfR p 1 1).1 = ev φ (tab 1 (cl (nf p))) := by
    rw [← ev_add, ← Prod.fst_add, h2]
  linear_combination h4 + β * h3

theorem IsChar.mul {f g : Fin 9 → ℤ × ℤ} (hf : IsChar f) (hg : IsChar g) :
    IsChar fun c => zmul (f c) (g c) := by
  obtain ⟨n, ρ, hρ⟩ := hf
  obtain ⟨m, σ, hσ⟩ := hg
  obtain ⟨τ, ⟨e⟩⟩ := exists_equiv_fin (ρ.tprod σ) rfl
  refine ⟨_, τ, fun x => ?_⟩
  rw [← char_iso e, char_tensor, Pi.mul_apply, hρ, hσ, val_mul]

/-- the pairing of two representations with given characters -/
theorem hom_ip {V W : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    {f g : Fin 9 → ℤ × ℤ} {ρ : Representation ℂ Γ V} {σ : Representation ℂ Γ W}
    (hρ : ∀ x, ρ.character x = val (f (cl x))) (hσ : ∀ x, σ.character x = val (g (cl x))) :
    (120 : ℂ) * homRank ρ σ = val (ip g f) := by
  have h := sum_character_mul_character ρ σ
  simp only [hρ, hσ, cl_inv, card_Γ] at h
  rw [sum_cl fun c => val (g c) * val (f c)] at h
  rw [ip, val, ev_sum]
  push_cast at h
  rw [← h]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [ev_nsmul]
  exact congrArg _ (val_mul _ _).symm

/-- an irreducible constituent can be subtracted -/
theorem IsChar.sub {f g : Fin 9 → ℤ × ℤ} (hf : IsChar f) (hg : IsChar g)
    (h1 : ip f f = (120, 0)) {k : ℤ} (hk : k ≠ 0) (h2 : ip g f = (k, 0)) :
    IsChar fun c => g c - f c := by
  obtain ⟨n, ρ, hρ⟩ := hf
  obtain ⟨m, σ, hσ⟩ := hg
  have hirr : IsIrreducible ρ := isIrreducible_iff_homRank_eq_one.mpr (by
    have h := hom_ip hρ hρ
    rw [h1, val_int] at h
    have h' : (homRank ρ ρ : ℂ) = 1 := by
      push_cast at h; linear_combination h / 120
    exact_mod_cast h')
  have hne : homRank ρ σ ≠ 0 := fun h0 => by
    have h := hom_ip hρ hσ
    rw [h2, val_int, h0] at h
    simp at h
    exact hk (by exact_mod_cast h.symm)
  obtain ⟨F, hF⟩ := homRank_ne_zero_iff.mp hne
  obtain ⟨l, τ, ⟨e⟩⟩ := exists_equiv_prod hirr F hF
  refine ⟨l, τ, fun x => ?_⟩
  have h := hσ x
  rw [char_iso e, character_prod, hρ] at h
  rw [val, ev_sub]
  exact eq_sub_of_add_eq' h

/-- All rows of the table are characters. -/
theorem isChar_tab (i : Fin 9) : IsChar (tab i) := by
  have h1 : IsChar (tab 0) := ⟨1, Representation.trivial ℂ Γ (Fin 1 → ℂ), fun x => by
    have : tab 0 (cl x) = (1, 0) := (show ∀ c, tab 0 c = (1, 0) by decide) _
    rw [this, val_int]
    simp [Representation.character, Representation.trivial]⟩
  have h2 : IsChar (tab 1) := by
    obtain ⟨ρ, h⟩ := exists_two golden
    exact ⟨2, ρ, h⟩
  have h2' : IsChar (tab 2) := by
    obtain ⟨ρ, h⟩ := exists_two (φ := 1 - Real.goldenRatio) (by linear_combination golden)
    refine ⟨2, ρ, fun x => ?_⟩
    have hc : ∀ c, tab 2 c = ((tab 1 c).1 + (tab 1 c).2, -(tab 1 c).2) := by decide
    rw [h, hc]
    simp only [val, ev]; push_cast; ring
  have h3 : IsChar (tab 3) := by
    have h := h1.sub (h2.mul h2) (by decide +kernel) (k := 120) (by decide) (by decide +kernel)
    convert! h using 1
    decide +kernel
  have h3' : IsChar (tab 4) := by
    have h := h1.sub (h2'.mul h2') (by decide +kernel) (k := 120) (by decide) (by decide +kernel)
    convert! h using 1
    decide +kernel
  have h4 : IsChar (tab 5) := by
    have h := h2.mul h2'
    convert! h using 1
    decide +kernel
  have h4' : IsChar (tab 6) := by
    have h := h2.sub (h2.mul h3) (by decide +kernel) (k := 120) (by decide) (by decide +kernel)
    convert! h using 1
    decide +kernel
  have h5 : IsChar (tab 7) := by
    have h := h4.sub (h3.mul h3') (by decide +kernel) (k := 120) (by decide) (by decide +kernel)
    convert! h using 1
    decide +kernel
  have h6 : IsChar (tab 8) := by
    have h := h2'.mul h3
    convert! h using 1
    decide +kernel
  fin_cases i
  exacts [h1, h2, h2', h3, h3', h4, h4', h5, h6]

theorem exists_irr (i : Fin 9) :
    ∃ ρ : Representation ℂ Γ (Fin (dm i) → ℂ), ∀ x, ρ.character x = val (tab i (cl x)) := by
  obtain ⟨n, ρ, h⟩ := isChar_tab i
  have h1 := h 1
  have h0 : ∀ i, tab i (cl 1) = ((dm i : ℤ), 0) := by decide +kernel
  rw [char_one, h0, val_int, finrank_fin_fun] at h1
  have h2 : n = dm i := by exact_mod_cast h1
  subst h2
  exact ⟨ρ, h⟩

/-- the irreducible representation with number `i`, in the order `1, 2, 2', 3, 3', 4, 4', 5, 6` -/
noncomputable def irr (i : Fin 9) : Representation ℂ Γ (Fin (dm i) → ℂ) := (exists_irr i).choose

theorem irr_char (i : Fin 9) (x : Γ) : (irr i).character x = val (tab i (cl x)) :=
  (exists_irr i).choose_spec x

theorem hom_irr (i j : Fin 9) : homRank (irr i) (irr j) = if i = j then 1 else 0 := by
  have h := hom_ip (irr_char i) (irr_char j)
  rw [ip_tab] at h
  by_cases hij : i = j
  · rw [ite_eq_left hij.symm, val_int] at h
    rw [ite_eq_left hij]
    have h' : (homRank (irr i) (irr j) : ℂ) = 1 := by push_cast at h; linear_combination h / 120
    exact_mod_cast h'
  · rw [ite_eq_right (Ne.symm hij), val_zero] at h
    rw [ite_eq_right hij]
    simpa using h

theorem irr_irreducible (i : Fin 9) : IsIrreducible (irr i) :=
  isIrreducible_iff_homRank_eq_one.mpr (by rw [hom_irr, ite_eq_left rfl])

/-! ## Multiplicities -/

section Mult
variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]

/-- the multiplicity of the irreducible representation with number `i` -/
noncomputable def mult (ρ : Representation ℂ Γ V) (i : Fin 9) : ℕ := homRank (irr i) ρ

/-- Every character is a sum of the nine characters: there is no tenth representation. -/
theorem char_eq (ρ : Representation ℂ Γ V) (x : Γ) :
    ρ.character x = ∑ i, (mult ρ i : ℂ) * val (tab i (cl x)) := by
  have hm : ∀ i, (120 : ℂ) * mult ρ i =
      ∑ c, (cn c : ℂ) * (ρ.character (cr c) * val (tab i c)) := fun i => by
    have h := sum_character_mul_character (irr i) ρ
    simp only [irr_char, cl_inv, card_Γ] at h
    rw [← sum_cl fun c => ρ.character (cr c) * val (tab i c)]
    push_cast at h
    exact h.symm.trans (Finset.sum_congr rfl fun y _ => by rw [← char_cl])
  have hc : ∀ c, (cn c : ℂ) * ∑ i, val (tab i c) * val (tab i (cl x)) =
      if c = cl x then 120 else 0 := fun c => by
    have h := congrArg val (tab_columns c (cl x))
    rw [val, ev_nsmul, ev_sum] at h
    rw [Finset.sum_congr rfl fun i _ => (val_mul (tab i c) (tab i (cl x))).symm]
    refine h.trans ?_
    split_ifs
    · rw [val_int]; norm_num
    · exact val_zero
  have h1 : (120 : ℂ) * ∑ i, (mult ρ i : ℂ) * val (tab i (cl x)) = 120 * ρ.character x := by
    calc (120 : ℂ) * ∑ i, (mult ρ i : ℂ) * val (tab i (cl x))
        = ∑ i, ∑ c, (cn c : ℂ) * (ρ.character (cr c) * val (tab i c)) * val (tab i (cl x)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← mul_assoc, hm, Finset.sum_mul]
      _ = ∑ c, ρ.character (cr c) *
            ((cn c : ℂ) * ∑ i, val (tab i c) * val (tab i (cl x))) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by ring
      _ = 120 * ρ.character x := by
          simp only [hc, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
          rw [← char_cl, mul_comm]
  exact (mul_left_cancel₀ (by norm_num) h1).symm

theorem mult_congr {ρ : Representation ℂ Γ V} {σ : Representation ℂ Γ W}
    (h : ρ.character = σ.character) : mult ρ = mult σ :=
  funext fun _ => homRank_congr rfl h

theorem char_ext {ρ : Representation ℂ Γ V} {σ : Representation ℂ Γ W}
    (h : mult ρ = mult σ) : ρ.character = σ.character :=
  funext fun x => by rw [char_eq, char_eq, h]

/-- the pairing of two representations, in terms of the multiplicities -/
theorem hom_eq_sum (ρ : Representation ℂ Γ V) (σ : Representation ℂ Γ W) :
    homRank ρ σ = ∑ i, mult ρ i * mult σ i := by
  have h := sum_character_mul_character ρ σ
  have h1 : ∀ x : Γ, σ.character x * ρ.character x⁻¹ =
      ∑ i, (mult ρ i : ℂ) * (σ.character x * (irr i).character x⁻¹) := fun x => by
    rw [char_eq ρ, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [irr_char]; ring
  simp only [h1] at h
  rw [Finset.sum_comm] at h
  simp only [← Finset.mul_sum, sum_character_mul_character] at h
  have h2 : (Nat.card Γ : ℂ) * ∑ i, (mult ρ i : ℂ) * mult σ i = Nat.card Γ * homRank ρ σ := by
    rw [← h, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by simp only [mult]; ring
  have h3 := mul_left_cancel₀ (Nat.cast_ne_zero.mpr Nat.card_pos.ne') h2
  exact_mod_cast h3.symm

/-- the dimension, in terms of the multiplicities -/
theorem finrank_eq_sum (ρ : Representation ℂ Γ V) : finrank ℂ V = ∑ i, mult ρ i * dm i := by
  have h := char_eq ρ 1
  have h0 : ∀ i, tab i (cl 1) = ((dm i : ℤ), 0) := by decide +kernel
  simp only [char_one, h0, val_int] at h
  exact_mod_cast h

/-- the sum over the squares, with the signs of Frobenius and Schur -/
theorem sum_char_sq (ρ : Representation ℂ Γ V) :
    ∑ x : Γ, ρ.character (x * x) = 120 * ∑ i, (mult ρ i : ℂ) * eps i := by
  have h1 : ∀ i, ∑ x : Γ, val (tab i (cl (x * x))) = 120 * eps i := fun i => by
    simp only [cl_sq]
    rw [sum_cl fun c => val (tab i (sq c))]
    have h := congrArg val (tab_sq i)
    rw [val, ev_sum, val_int] at h
    simp only [ev_nsmul] at h
    refine h.trans ?_
    push_cast; ring
  simp only [char_eq ρ (_ * _)]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.mul_sum, h1]; ring

theorem mult_prod (ρ : Representation ℂ Γ V) (σ : Representation ℂ Γ W) (i : Fin 9) :
    mult (ρ.prod σ) i = mult ρ i + mult σ i := homRank_prod_right _ _ _
end Mult

/-- a representation with given multiplicities 0 and 1 -/
theorem exists_sum (S : Finset (Fin 9)) {n : ℕ} (hn : ∑ i ∈ S, dm i = n) :
    ∃ ρ : Representation ℂ Γ (Fin n → ℂ), ∀ i, mult ρ i = if i ∈ S then 1 else 0 := by
  induction S using Finset.induction_on generalizing n with
  | empty =>
    rw [Finset.sum_empty] at hn
    subst hn
    refine ⟨1, fun i => ?_⟩
    have h := finrank_eq_sum (1 : Representation ℂ Γ (Fin 0 → ℂ))
    rw [finrank_fin_fun] at h
    have h1 := (Finset.sum_eq_zero_iff.mp h.symm) i (Finset.mem_univ i)
    have h2 : ∀ i, dm i ≠ 0 := by decide
    simpa [h2 i] using h1
  | insert a S ha ih =>
    obtain ⟨ρ, hρ⟩ := ih rfl
    rw [Finset.sum_insert ha] at hn
    obtain ⟨σ, ⟨e⟩⟩ := exists_equiv_fin (n := n) ((irr a).prod ρ) (by simpa using hn)
    refine ⟨σ, fun i => ?_⟩
    rw [← mult_congr (char_iso e), mult_prod, hρ, mult, hom_irr]
    by_cases h : i = a
    · subst h; simp [ha]
    · simp [h]

end Icosahedral
end Counts
