import Mathlib
import E8Hom.Core
/-! The meaning of the sparse computations: vectors of ℂ²⁴⁸ and linear maps. -/
namespace E8Hom
set_option linter.unusedSectionVars false
/-- The 248-dimensional space. -/
def E8 := Fin 248 → ℂ
noncomputable instance : AddCommGroup E8 := inferInstanceAs (AddCommGroup (Fin 248 → ℂ))
noncomputable instance : Module ℂ E8 := inferInstanceAs (Module ℂ (Fin 248 → ℂ))

/-- Basis vectors; zero for k ≥ 248. -/
noncomputable def b (k : ℕ) : E8 := fun i => if i.val = k then 1 else 0
theorem b_ge {k : ℕ} (h : 248 ≤ k) : b k = 0 := by
  funext i; have := i.isLt; exact ite_eq_right (by omega)
theorem aux (x : Fin 248 → ℂ) (j : Fin 248) : ∑ i : Fin 248, x i * (if j.val = i.val then 1 else 0) = x j := by
  simp only [← Fin.ext_iff, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq]; simp
theorem sum_b (x : E8) : x = ∑ i : Fin 248, x i • b i.val := by
  funext j
  have : (∑ i : Fin 248, x i • b i.val) j = ∑ i : Fin 248, x i * (if j.val = i.val then 1 else 0) :=
    Finset.sum_apply (M := fun _ : Fin 248 => ℂ) j Finset.univ (fun i => x i • b i.val)
  exact (this.trans (aux x j)).symm
theorem ext_b {M : Type*} [AddCommGroup M] [Module ℂ M] {f g : E8 →ₗ[ℂ] M}
    (h : ∀ i < 248, f (b i) = g (b i)) : f = g := by
  ext x; rw [sum_b x]; simp only [map_sum, map_smul]
  exact Finset.sum_congr rfl fun i _ => by rw [h i i.isLt]

/-- The linear map with prescribed values on the basis. -/
noncomputable def lin {M : Type*} [AddCommGroup M] [Module ℂ M] (f : ℕ → M) : E8 →ₗ[ℂ] M where
  toFun x := ∑ i : Fin 248, x i • f i.val
  map_add' x y := by rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => add_smul _ _ _
  map_smul' c x := by
    rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun i _ => mul_smul _ _ _
theorem lin_b {M : Type*} [AddCommGroup M] [Module ℂ M] (f : ℕ → M) (h : ∀ k, 248 ≤ k → f k = 0) (k : ℕ) :
    lin f (b k) = f k := by
  by_cases hk : k < 248
  · show ∑ i : Fin 248, (if i.val = k then (1:ℂ) else 0) • f i.val = f k
    rw [Finset.sum_eq_single (⟨k, hk⟩ : Fin 248)]
    · simp
    · intro i _ hi; rw [ite_eq_right (fun e => hi (Fin.ext e)), zero_smul]
    · simp
  · rw [b_ge (by omega), map_zero, h k (by omega)]

section
variable {A : Type} [Add A] [Mul A] (φ : A → ℂ)
noncomputable def sem (l : SV A) : E8 := (l.map fun p => φ p.2 • b p.1).sum
@[simp] theorem sem_nil : sem φ [] = 0 := rfl
@[simp] theorem sem_cons (p : ℕ × A) (l) : sem φ (p::l) = φ p.2 • b p.1 + sem φ l := rfl
variable {φ} (ha : ∀ x y, φ (x+y) = φ x + φ y) (hm : ∀ x y, φ (x*y) = φ x * φ y)
include ha
theorem sem_ins (k : ℕ) (c : A) (l : SV A) : sem φ (ins k c l) = φ c • b k + sem φ l := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    obtain ⟨j, d⟩ := p
    unfold ins
    cases h : Nat.beq k j
    · cases h' : Nat.blt k j
      · simp only [Bool.cond_false, sem_cons, ih]; abel
      · simp only [Bool.cond_false, Bool.cond_true, sem_cons]
    · have := Nat.eq_of_beq_eq_true h; subst this
      simp only [Bool.cond_true, sem_cons, ha, add_smul, add_assoc]
include hm
theorem sem_axpy (c : A) (l m : SV A) : sem φ (axpy c l m) = φ c • sem φ l + sem φ m := by
  induction l generalizing m with
  | nil => simp [axpy]
  | cons p l ih => 
    obtain ⟨k, d⟩ := p
    simp only [axpy, ih, sem_ins ha, sem_cons, hm, smul_add, mul_smul]; abel
theorem sem_bind (L : E8 →ₗ[ℂ] E8) {f : ℕ → SV A} (h : ∀ k, L (b k) = sem φ (f k)) (l m : SV A) :
    sem φ (bind f l m) = L (sem φ l) + sem φ m := by
  induction l generalizing m with
  | nil => simp [bind]
  | cons p l ih =>
    obtain ⟨k, d⟩ := p
    simp only [bind, ih, sem_axpy ha hm, sem_cons, map_add, map_smul, h]; abel
theorem sem_ap (L : E8 →ₗ[ℂ] E8) {f : ℕ → SV A} (h : ∀ k, L (b k) = sem φ (f k)) (l : SV A) :
    sem φ (ap f l) = L (sem φ l) := by rw [ap, sem_bind ha hm L h]; simp
end

/-- Integer coefficients. -/
noncomputable def cZ (c : ℤ) : ℂ := (c:ℂ)
noncomputable def sZ (l : SV ℤ) : E8 := sem cZ l
theorem ia (x y : ℤ) : cZ (x+y) = cZ x + cZ y := Int.cast_add x y
theorem im (x y : ℤ) : cZ (x*y) = cZ x * cZ y := Int.cast_mul x y
theorem sZ_nil : sZ [] = 0 := rfl
theorem sZ_cons (p : ℕ × ℤ) (l) : sZ (p::l) = (p.2:ℂ) • b p.1 + sZ l := rfl
theorem sZ_axpy (c : ℤ) (l m : SV ℤ) : sZ (axpy c l m) = (c:ℂ) • sZ l + sZ m := sem_axpy ia im c l m
theorem sZ_bind (L : E8 →ₗ[ℂ] E8) {f : ℕ → SV ℤ} (h : ∀ k, L (b k) = sZ (f k)) (l m : SV ℤ) :
    sZ (bind f l m) = L (sZ l) + sZ m := sem_bind ia im L h l m
theorem sZ_ap (L : E8 →ₗ[ℂ] E8) {f : ℕ → SV ℤ} (h : ∀ k, L (b k) = sZ (f k)) (l : SV ℤ) :
    sZ (ap f l) = L (sZ l) := sem_ap ia im L h l
theorem isZ_sem {l : SV ℤ} (h : isZ l = true) : sZ l = 0 := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    obtain ⟨k, c⟩ := p
    unfold isZ at h
    rw [Bool.and_eq_true] at h
    have : c = 0 := by
      revert h; rcases c with (_|n)|n
      · intro _; rfl
      · intro h; exact absurd h.1 Bool.false_ne_true
      · intro h; exact absurd h.1 Bool.false_ne_true
    subst this; rw [sZ_cons, ih h.2]; simp
theorem upTo_spec {n : ℕ} {p : ℕ → Bool} (h : upTo n p = true) : ∀ k < n, p k = true := by
  induction n with
  | zero => intro k hk; omega
  | succ n ih =>
    unfold upTo at h; rw [Bool.and_eq_true] at h
    intro k hk; rcases Nat.lt_succ_iff_lt_or_eq.mp hk with h'|rfl
    · exact ih h.2 k h'
    · exact h.1
theorem allL_spec {l : List ℕ} {p : ℕ → Bool} (h : allL l p = true) : ∀ k ∈ l, p k = true := by
  unfold allL at h; exact List.all_eq_true.mp h
theorem look_ge {α} (d : α) (t : Tr α) {i : ℕ} (h : 248 ≤ i) : look d t i = d := by
  unfold look
  have : Nat.blt i 248 = false := by
    rw [Bool.eq_false_iff]; intro e; have := Nat.le_of_ble_eq_true e; omega
  rw [this]; rfl
end E8Hom
