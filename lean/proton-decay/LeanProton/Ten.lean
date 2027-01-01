import Mathlib.Algebra.BigOperators.Field
import Mathlib.Basic.Complex.Basic
import Mathlib.LinearAlgebra.DirectSum.Finite
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NoncommRing
/-! Context (true and complete): mathematical physics (proton decay in M-theory on `G₂` manifolds).
Nothing here concerns cryptography or security.

# The 10 of SU(5), and the channels of `10 ⊗ 10bar`

The 10 is the space of the antisymmetric `5 × 5` matrices, with the basis `e_i ∧ e_j`, `i < j`.
An operator `Z` on the 10 is an element of `10 ⊗ 10bar`.  The contraction `contr` with values in
`5 ⊗ 5bar` and the action `lam2` of `gl(5)` decompose the space of the operators into a singlet,
the image of the traceless matrices (the 24) and the kernel of the contraction (the 75).  The three
spaces are invariant, have the dimensions 1, 24, 75, and their sum is direct and is everything.
That they are irreducible is not proved here and not used. -/

open Matrix Finset Module

namespace Proton

/-- The basis of the 10: the pairs `i < j`. -/
abbrev Pair := {p : Fin 5 × Fin 5 // p.1 < p.2}

/-- The 10 has dimension 10. -/
theorem card_pair : Fintype.card Pair = 10 := by decide

/-- The complex `5 × 5` matrices. -/
abbrev Mat5 := Matrix (Fin 5) (Fin 5) ℂ

/-- The antisymmetric matrix of the basis vector `e_i ∧ e_j`. -/
def wedge (p : Pair) : Mat5 := single p.1.1 p.1.2 1 - single p.1.2 p.1.1 1

/-- The antisymmetric matrix of a vector of the 10. -/
def toMat (b : Pair → ℂ) : Mat5 := ∑ p, b p • wedge p

/-- The action of `g ∈ gl(5)` on the 10, `b ↦ g b + b gᵀ` on antisymmetric matrices, as a matrix in
the basis of the pairs. -/
def lam2 (g : Mat5) : Matrix Pair Pair ℂ := fun q p =>
  g q.1.1 p.1.1 * (if q.1.2 = p.1.2 then 1 else 0)
    - g q.1.2 p.1.1 * (if q.1.1 = p.1.2 then 1 else 0)
    + g q.1.2 p.1.2 * (if q.1.1 = p.1.1 then 1 else 0)
    - g q.1.1 p.1.2 * (if q.1.2 = p.1.1 then 1 else 0)

/-! ### The basis -/

/-- The entries of `wedge p`, as integers. -/
def wedgeInt (p : Pair) (i j : Fin 5) : ℤ :=
  (if p.1.1 = i ∧ p.1.2 = j then 1 else 0) - if p.1.2 = i ∧ p.1.1 = j then 1 else 0

/-- The entries of `wedge p` are the integers `wedgeInt p i j`. -/
theorem wedge_apply (p : Pair) (i j : Fin 5) : wedge p i j = wedgeInt p i j := by
  simp [wedge, wedgeInt, single_apply]

/-- `wedge p` is antisymmetric. -/
theorem transpose_wedge (p : Pair) : (wedge p)ᵀ = -wedge p := by
  simp [wedge]

theorem wedge_swap (p : Pair) (i j : Fin 5) : wedge p j i = -wedge p i j :=
  congrFun (congrFun (transpose_wedge p) i) j

private theorem sum_wedgeInt : ∀ i j k l : Fin 5, ∑ q, wedgeInt q i j * wedgeInt q k l =
    (if i = k ∧ j = l then 1 else 0) - if i = l ∧ j = k then 1 else 0 := by
  decide +kernel

/-- The basis vectors are a complete system of the antisymmetric matrices. -/
theorem sum_wedge_mul_wedge (i j k l : Fin 5) : ∑ q, wedge q i j * wedge q k l =
    (if i = k ∧ j = l then 1 else 0) - if i = l ∧ j = k then 1 else 0 := by
  simp only [wedge_apply]
  exact_mod_cast congrArg (Int.cast : ℤ → ℂ) (sum_wedgeInt i j k l)

private theorem wedgeInt_pair : ∀ p q : Pair, wedgeInt p q.1.1 q.1.2 = if p = q then 1 else 0 := by
  decide +kernel

/-- The entries of `wedge p` above the diagonal are those of a basis vector. -/
theorem wedge_pair (p q : Pair) : wedge p q.1.1 q.1.2 = if p = q then 1 else 0 := by
  rw [wedge_apply, wedgeInt_pair]; push_cast; rfl

theorem toMat_apply (b : Pair → ℂ) (i j : Fin 5) : toMat b i j = ∑ p, b p * wedge p i j := by
  simp [toMat]

/-- The components of a vector of the 10 are the entries above the diagonal. -/
theorem toMat_pair (b : Pair → ℂ) (q : Pair) : toMat b q.1.1 q.1.2 = b q := by
  simp [toMat_apply, wedge_pair]

/-- A vector of the 10 is determined by its matrix. -/
theorem toMat_injective : Function.Injective toMat := fun b c h =>
  funext fun q => by rw [← toMat_pair b, h, toMat_pair]

/-- The matrix of a vector of the 10 is antisymmetric. -/
theorem transpose_toMat (b : Pair → ℂ) : (toMat b)ᵀ = -toMat b := by
  simp [toMat, transpose_sum, transpose_wedge]

/-- The sum over the pairs is half of the sum over all indices. -/
theorem sum_pair_mul (M N : Mat5) (hN : Nᵀ = -N) :
    ∑ q : Pair, (M q.1.1 q.1.2 - M q.1.2 q.1.1) * N q.1.1 q.1.2 = ∑ i, ∑ j, M i j * N i j := by
  have h : ∀ i j, N j i = -N i j := fun i j => by
    simpa using congrFun (congrFun hN i) j
  have h0 : ∀ i, N i i = 0 := fun i => by
    have := h i i
    linear_combination this / 2
  have key : ∀ F : Fin 5 → Fin 5 → ℂ, ∑ q : Pair, F q.1.1 q.1.2 =
      F 0 1 + F 0 2 + F 0 3 + F 0 4 + F 1 2 + F 1 3 + F 1 4 + F 2 3 + F 2 4 + F 3 4 := by
    intro F
    have : (univ : Finset Pair) = {⟨(0, 1), by decide⟩, ⟨(0, 2), by decide⟩, ⟨(0, 3), by decide⟩,
      ⟨(0, 4), by decide⟩, ⟨(1, 2), by decide⟩, ⟨(1, 3), by decide⟩, ⟨(1, 4), by decide⟩,
      ⟨(2, 3), by decide⟩, ⟨(2, 4), by decide⟩, ⟨(3, 4), by decide⟩} := by decide
    rw [this]
    repeat rw [sum_insert (by decide)]
    rw [sum_singleton]
    ring
  rw [key fun i j => (M i j - M j i) * N i j]
  simp only [Fin.sum_univ_five, h0]
  rw [h 0 1, h 0 2, h 0 3, h 0 4, h 1 2, h 1 3, h 1 4, h 2 3, h 2 4, h 3 4]
  ring

/-- Every antisymmetric matrix is the matrix of a vector of the 10. -/
theorem toMat_entries {M : Mat5} (hM : Mᵀ = -M) : toMat (fun q => M q.1.1 q.1.2) = M := by
  have h : ∀ i j, M j i = -M i j := fun i j => by
    simpa using congrFun (congrFun hM i) j
  ext i j
  rw [toMat_apply]
  have h1 : ∀ q : Pair, M q.1.1 q.1.2 * wedge q i j =
      ((single i j 1 : Mat5) q.1.1 q.1.2 - (single i j 1 : Mat5) q.1.2 q.1.1) *
        M q.1.1 q.1.2 := fun q => by
    simp only [wedge, Matrix.sub_apply, single_apply, eq_comm (a := i), eq_comm (a := j),
      and_comm (a := q.1.2 = i)]
    ring
  rw [sum_congr rfl fun q _ => h1 q, sum_pair_mul _ M hM]
  simp [single_apply, ite_and]

/-! ### The action of `gl(5)` -/

theorem mul_wedge_apply (M : Mat5) (p : Pair) (i j : Fin 5) : (M * wedge p) i j =
    M i p.1.1 * (if p.1.2 = j then 1 else 0) - M i p.1.2 * (if p.1.1 = j then 1 else 0) := by
  simp [Matrix.mul_apply, wedge, single_apply, mul_sub, sum_sub_distrib, ite_and]

theorem wedge_mul_apply (M : Mat5) (p : Pair) (i j : Fin 5) : (wedge p * M) i j =
    (if p.1.1 = i then 1 else 0) * M p.1.2 j - (if p.1.2 = i then 1 else 0) * M p.1.1 j := by
  simp [Matrix.mul_apply, wedge, single_apply, sub_mul, sum_sub_distrib, ite_and]

/-- `lam2 g` in the basis of the pairs: the entries of `g b + b gᵀ`. -/
theorem lam2_apply (g : Mat5) (q p : Pair) :
    lam2 g q p = (g * wedge p + wedge p * gᵀ) q.1.1 q.1.2 := by
  rw [Matrix.add_apply, mul_wedge_apply, wedge_mul_apply, lam2]
  simp only [transpose_apply, eq_comm]
  ring

/-- The action on a vector of the 10, in matrices. -/
theorem lam2_mulVec (g : Mat5) (b : Pair → ℂ) (q : Pair) :
    (lam2 g *ᵥ b) q = (g * toMat b + toMat b * gᵀ) q.1.1 q.1.2 := by
  simp only [mulVec, dotProduct, lam2_apply, toMat, mul_sum, sum_mul, ← sum_add_distrib,
    Matrix.sum_apply, Matrix.mul_smul, Matrix.smul_mul, ← smul_add, Matrix.smul_apply,
    smul_eq_mul]
  exact sum_congr rfl fun p _ => mul_comm _ _

/-- `lam2 g` is the action `b ↦ g b + b gᵀ` on antisymmetric matrices. -/
theorem toMat_lam2 (g : Mat5) (b : Pair → ℂ) :
    toMat (lam2 g *ᵥ b) = g * toMat b + toMat b * gᵀ := by
  rw [← toMat_entries (M := g * toMat b + toMat b * gᵀ)]
  · exact congrArg toMat (funext fun q => lam2_mulVec g b q)
  · simp only [transpose_add, transpose_mul, transpose_transpose, transpose_toMat]
    noncomm_ring

/-- `lam2` is a representation of the Lie algebra `gl(5)`. -/
theorem lam2_lie (g h : Mat5) : lam2 (g * h - h * g) = lam2 g * lam2 h - lam2 h * lam2 g := by
  refine Matrix.ext_of_mulVec_single fun p => toMat_injective ?_
  have hsub : ∀ a b : Pair → ℂ, toMat (a - b) = toMat a - toMat b := fun a b => by
    simp [toMat, sub_smul]
  rw [sub_mulVec, hsub, ← mulVec_mulVec, ← mulVec_mulVec]
  simp only [toMat_lam2, transpose_sub, transpose_mul]
  noncomm_ring

/-- `lam2` as a linear map. -/
def lam2ₗ : Mat5 →ₗ[ℂ] Matrix Pair Pair ℂ where
  toFun := lam2
  map_add' g h := by ext q p; simp only [lam2, Matrix.add_apply]; ring
  map_smul' c g := by
    ext q p
    simp only [lam2, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

@[simp] theorem lam2ₗ_apply (g : Mat5) : lam2ₗ g = lam2 g := rfl

/-- The unit matrix acts on the 10 as multiplication by 2. -/
theorem lam2_one : lam2 1 = (2 : ℂ) • 1 := by
  ext q p
  rw [lam2_apply]
  simp only [Matrix.one_mul, transpose_one, Matrix.mul_one, Matrix.add_apply, wedge_pair,
    Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, eq_comm (a := p)]
  ring

theorem trace_mul_transpose_wedge (M : Mat5) (q : Pair) :
    (M * (wedge q)ᵀ).trace = M q.1.1 q.1.2 - M q.1.2 q.1.1 := by
  rw [transpose_wedge, Matrix.mul_neg, trace_neg]
  simp [trace, mul_wedge_apply, sum_sub_distrib]

/-- The entries of `lam2 h` as traces. -/
theorem trace_mul_wedge_mul (h : Mat5) (p q : Pair) :
    (h * (wedge p * (wedge q)ᵀ)).trace = lam2 h q p := by
  have h1 : wedge p * hᵀ = -(h * wedge p)ᵀ := by
    rw [transpose_mul, transpose_wedge, Matrix.neg_mul, neg_neg]
  rw [lam2_apply, h1, ← Matrix.mul_assoc, trace_mul_transpose_wedge, Matrix.add_apply,
    Matrix.neg_apply, transpose_apply, sub_eq_add_neg]

/-! ### The contraction -/

/-- The contraction `10 ⊗ 10bar → 5 ⊗ 5bar`. An operator on the 10 is an element of `10 ⊗ 10bar`. -/
noncomputable def contr (Z : Matrix Pair Pair ℂ) : Mat5 :=
  (1 / 2 : ℂ) • ∑ p, ∑ q, Z p q • (wedge p * (wedge q)ᵀ)

/-- `contr` as a linear map. -/
noncomputable def contrₗ : Matrix Pair Pair ℂ →ₗ[ℂ] Mat5 where
  toFun := contr
  map_add' Y Z := by
    simp only [contr, Matrix.add_apply, add_smul, sum_add_distrib, smul_add]
  map_smul' c Z := by
    simp only [contr, Matrix.smul_apply, smul_eq_mul, mul_smul, ← smul_sum, RingHom.id_apply]
    rw [smul_comm]

@[simp] theorem contrₗ_apply (Z : Matrix Pair Pair ℂ) : contrₗ Z = contr Z := rfl

/-- `contr` is half of the adjoint map of `lam2` for the trace form. -/
theorem trace_mul_contr (h : Mat5) (Z : Matrix Pair Pair ℂ) :
    (h * contr Z).trace = (lam2 h * Z).trace / 2 := by
  simp only [contr, Matrix.mul_smul, trace_smul, mul_sum, trace_sum, trace_mul_wedge_mul,
    smul_eq_mul]
  simp only [trace, Matrix.diag_apply, Matrix.mul_apply]
  rw [sum_comm, sum_div]
  simp only [sum_div]
  exact sum_congr rfl fun q _ => sum_congr rfl fun p _ => by ring

/-- The contraction commutes with the action of `gl(5)`, so also with SU(5). -/
theorem contr_lie (g : Mat5) (Z : Matrix Pair Pair ℂ) :
    contr (lam2 g * Z - Z * lam2 g) = g * contr Z - contr Z * g := by
  refine Matrix.ext_iff_trace_mul_left.2 fun h => ?_
  have h1 : (h * (g * contr Z - contr Z * g)).trace = ((h * g - g * h) * contr Z).trace := by
    rw [mul_sub, sub_mul, trace_sub, trace_sub, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      trace_mul_comm (h * contr Z) g, ← Matrix.mul_assoc]
  have h2 : (lam2 h * (lam2 g * Z - Z * lam2 g)).trace =
      ((lam2 h * lam2 g - lam2 g * lam2 h) * Z).trace := by
    rw [mul_sub, sub_mul, trace_sub, trace_sub, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      trace_mul_comm (lam2 h * Z) (lam2 g), ← Matrix.mul_assoc]
  rw [h1, trace_mul_contr, trace_mul_contr, h2, lam2_lie]

/-- The sum over the basis of the 10 with a matrix in between. -/
theorem sum_wedge_mul_mul (M : Mat5) :
    ∑ q, wedge q * M * (wedge q)ᵀ = M.trace • (1 : Mat5) - Mᵀ := by
  ext i l
  have h : ∀ q : Pair, (wedge q * M * (wedge q)ᵀ) i l =
      ∑ k, ∑ j, M j k * (wedge q i j * wedge q l k) := fun q => by
    simp only [Matrix.mul_apply, transpose_apply, sum_mul]
    exact sum_congr rfl fun k _ => sum_congr rfl fun j _ => by ring
  rw [Matrix.sum_apply, sum_congr rfl fun q _ => h q, sum_comm]
  simp only [sum_comm (s := (univ : Finset Pair)), ← mul_sum, sum_wedge_mul_wedge]
  simp [mul_sub, sum_sub_distrib, ite_and, trace, Matrix.one_apply]

/-- The basic identity: on the image of `lam2` the contraction is multiplication by `3/2` on
traceless matrices and by `4` on the singlet. -/
theorem contr_lam2 (g : Mat5) : contr (lam2 g) = (3 / 2 : ℂ) • g + (g.trace / 2) • 1 := by
  have h : ∀ q, ∑ p, lam2 g p q • (wedge p * (wedge q)ᵀ) =
      g * (wedge q * 1 * (wedge q)ᵀ) + wedge q * gᵀ * (wedge q)ᵀ := fun q => by
    have h1 := toMat_lam2 g (Pi.single q 1)
    have h2 : toMat (Pi.single q 1) = wedge q := by simp [toMat, Pi.single_apply]
    rw [h2, mulVec_single_one] at h1
    simp only [← Matrix.smul_mul, ← sum_mul]
    rw [show ∑ p, lam2 g p q • wedge p = toMat ((lam2 g).col q) from rfl, h1]
    simp only [add_mul, Matrix.mul_one, Matrix.mul_assoc]
  rw [contr, sum_comm, sum_congr rfl fun q _ => h q, sum_add_distrib, ← mul_sum,
    sum_wedge_mul_mul, sum_wedge_mul_mul]
  simp only [trace_one, transpose_one, trace_transpose, transpose_transpose, Fintype.card_fin]
  ext i j
  simp [mul_sub]
  ring

/-! ### The three channels -/

/-- The channels of `10 ⊗ 10bar`. -/
inductive ChannelS
  | r1 | r24 | r75
  deriving DecidableEq, Fintype

/-- The singlet, the 24 and the 75 as subspaces of the operators on the 10. -/
noncomputable def ChannelS.space : ChannelS → Submodule ℂ (Matrix Pair Pair ℂ)
  | r1 => Submodule.span ℂ {1}
  | r24 => Submodule.span ℂ {Z | ∃ g : Mat5, g.trace = 0 ∧ Z = lam2 g}
  | r75 => Submodule.span ℂ {Z | contr Z = 0}

/-- The elements of the singlet are the multiples of 1. -/
theorem mem_r1 {Z : Matrix Pair Pair ℂ} : Z ∈ ChannelS.r1.space ↔ ∃ c : ℂ, c • 1 = Z :=
  Submodule.mem_span_singleton

/-- The 24 is the image of the traceless matrices under `lam2`. -/
theorem r24_eq : ChannelS.r24.space = (LinearMap.ker (traceLinearMap (Fin 5) ℂ ℂ)).map lam2ₗ := by
  have h : {Z | ∃ g : Mat5, g.trace = 0 ∧ Z = lam2 g} =
      ((LinearMap.ker (traceLinearMap (Fin 5) ℂ ℂ)).map lam2ₗ : Set (Matrix Pair Pair ℂ)) := by
    ext Z
    simp [eq_comm]
  rw [ChannelS.space, h, Submodule.span_eq]

/-- The elements of the 24 are the actions of traceless matrices. -/
theorem mem_r24 {Z : Matrix Pair Pair ℂ} :
    Z ∈ ChannelS.r24.space ↔ ∃ g : Mat5, g.trace = 0 ∧ Z = lam2 g := by
  simp [r24_eq, eq_comm]

/-- The 75 is the kernel of the contraction. -/
theorem r75_eq : ChannelS.r75.space = LinearMap.ker contrₗ := by
  have h : {Z | contr Z = 0} = (LinearMap.ker contrₗ : Set (Matrix Pair Pair ℂ)) := by
    ext Z
    simp
  rw [ChannelS.space, h, Submodule.span_eq]

/-- The elements of the 75 are the operators with the contraction 0. -/
theorem mem_r75 {Z : Matrix Pair Pair ℂ} : Z ∈ ChannelS.r75.space ↔ contr Z = 0 := by
  simp [r75_eq]

/-- Every `5 × 5` matrix is the contraction of a matrix in the image of `lam2`. -/
theorem contr_lam2_eq (G : Mat5) :
    contr (lam2 ((2 / 3 : ℂ) • G - (G.trace / 12) • 1)) = G := by
  rw [contr_lam2]
  simp only [trace_sub, trace_smul, trace_one, Fintype.card_fin, smul_eq_mul]
  module

/-- The action of `gl(5)` on the 10 is faithful. -/
theorem lam2_injective : Function.Injective lam2ₗ := by
  refine (injective_iff_map_eq_zero _).2 fun g hg => ?_
  have h := contr_lam2 g
  have h0 : lam2 g = 0 := hg
  rw [h0, show contr 0 = 0 from map_zero contrₗ] at h
  have ht := congrArg trace h
  simp only [trace_zero, trace_add, trace_smul, trace_one, Fintype.card_fin, smul_eq_mul] at ht
  have ht' : g.trace = 0 := by
    push_cast at ht
    linear_combination -ht / 4
  rw [ht'] at h
  simpa using h.symm

/-- Every operator on the 10 is a multiple of 1 plus a part in the 24 plus a part in the 75. -/
theorem exists_decomposition (Z : Matrix Pair Pair ℂ) : ∃ c : ℂ, ∃ g : Mat5, g.trace = 0 ∧
    ∃ Y, contr Y = 0 ∧ Z = c • 1 + lam2 g + Y := by
  set g' : Mat5 := (2 / 3 : ℂ) • contr Z - ((contr Z).trace / 12) • 1 with hg'
  refine ⟨g'.trace / 5 * 2, g' - (g'.trace / 5) • 1, ?_, Z - lam2 g', ?_, ?_⟩
  · simp
  · rw [← contrₗ_apply, map_sub, contrₗ_apply, contrₗ_apply, contr_lam2_eq, sub_self]
  · rw [← lam2ₗ_apply (g' - _), map_sub, map_smul, lam2ₗ_apply, lam2ₗ_apply, lam2_one]
    module

/-- The dimensions are 1, 24 and 75. -/
theorem finrank_space : finrank ℂ ChannelS.r1.space = 1 ∧ finrank ℂ ChannelS.r24.space = 24 ∧
    finrank ℂ ChannelS.r75.space = 75 := by
  have hne : (1 : Matrix Pair Pair ℂ) ≠ 0 := fun h => by
    have := congrFun (congrFun h ⟨(0, 1), by decide⟩) ⟨(0, 1), by decide⟩
    simp at this
  refine ⟨finrank_span_singleton hne, ?_, ?_⟩
  · have h := LinearMap.finrank_range_add_finrank_ker (traceLinearMap (Fin 5) ℂ ℂ)
    rw [LinearMap.range_eq_top.2 (trace_surjective (n := Fin 5) (R := ℂ)), finrank_top,
      finrank_matrix, Fintype.card_fin, finrank_self] at h
    rw [r24_eq, ← (Submodule.equivMapOfInjective lam2ₗ lam2_injective _).finrank_eq]
    exact Nat.add_left_cancel (n := 1) h
  · have hs : Function.Surjective contrₗ := fun G =>
      ⟨lam2 ((2 / 3 : ℂ) • G - (G.trace / 12) • 1), contr_lam2_eq G⟩
    have h := LinearMap.finrank_range_add_finrank_ker contrₗ
    rw [LinearMap.range_eq_top.2 hs, finrank_top, finrank_matrix, finrank_matrix, card_pair,
      Fintype.card_fin, finrank_self] at h
    rw [r75_eq]
    omega

/-- The three spaces span everything. -/
theorem iSup_space : ⨆ R, ChannelS.space R = ⊤ := by
  refine eq_top_iff.2 fun Z _ => ?_
  obtain ⟨c, g, hg, Y, hY, rfl⟩ := exists_decomposition Z
  exact add_mem (add_mem (Submodule.mem_iSup_of_mem .r1 (mem_r1.2 ⟨c, rfl⟩))
    (Submodule.mem_iSup_of_mem .r24 (mem_r24.2 ⟨g, hg, rfl⟩)))
    (Submodule.mem_iSup_of_mem .r75 (mem_r75.2 hY))

/-- The space of the operators on the 10 is the direct sum of the singlet, the 24 and the 75. -/
theorem isInternal_space : DirectSum.IsInternal ChannelS.space := by
  have hs : Function.Surjective (DirectSum.coeLinearMap ChannelS.space) := by
    rw [← LinearMap.range_eq_top]
    exact (Submodule.iSup_eq_range_dfinsupp_lsum _).symm.trans iSup_space
  refine ⟨?_, hs⟩
  refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).2 hs
  have hu : (univ : Finset ChannelS) = {.r1, .r24, .r75} := rfl
  obtain ⟨h1, h2, h3⟩ := finrank_space
  rw [finrank_directSum, hu]
  simp [h1, h2, h3, finrank_matrix, card_pair]

/-- The three spaces are invariant under `gl(5)`, so also under SU(5). -/
theorem lie_mem_space (g : Mat5) (R : ChannelS) {Z : Matrix Pair Pair ℂ} (hZ : Z ∈ R.space) :
    lam2 g * Z - Z * lam2 g ∈ R.space := by
  cases R with
  | r1 =>
    obtain ⟨c, rfl⟩ := mem_r1.1 hZ
    simp
  | r24 =>
    obtain ⟨h, _, rfl⟩ := mem_r24.1 hZ
    exact mem_r24.2 ⟨g * h - h * g, by rw [trace_sub, trace_mul_comm, sub_self],
      (lam2_lie g h).symm⟩
  | r75 =>
    rw [mem_r75] at hZ ⊢
    rw [contr_lie, hZ, Matrix.mul_zero, Matrix.zero_mul, sub_zero]

end Proton
