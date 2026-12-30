/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Algebra.DoubleContraction
import Geomlib.Algebra.FinsetCochain
import Geomlib.Forms.FormContraction
import Geomlib.Forms.Rules

/-!
# The double complex of a covering with a partition of unity

Let the open set `O` be covered by finitely many open sets `A a`, with a partition of unity `ρ`. The
smooth forms on the intersections `O ∩ ⋂ a ∈ J, A a` are a double complex, with the exterior
derivative `d` and the differential `δ` of the cochains. Here the simplices `J` include the empty
set, with the forms on `O` itself. The partition of unity gives a contraction `c` for `δ`. If there
is a homotopy for the forms on each of the intersections, for example on convex sets, the theorem on
double complexes with two contractions gives a homotopy for the cochains with constant values. It is
a finite sum of products of the given operators, so that estimates of these operators give estimates
of the homotopy.

The forms may be required to vanish on an open set `N`. Then the constants occur for the simplices
in a set `P` only, and the cochains are zero outside of `P`.

## Main definitions

* `CechData X F V`: the open sets, the partition of unity and the homotopies.
* `CechData.Tot`, with the operators `dT`, `δT`, `cT`, `kT`: the double complex.
* `CechData.Cochains`, with the differential `δC`: the cochains, zero outside of `P`.
* `CechData.hT`: the homotopy for the cochains.
* `CechData.ofConvex`: the data for a covering of a convex open set by convex open sets.

## Main results

* `CechData.δC_hT_add`: `δ H + H δ = 1` for `H = D.hT`.
* `CechData.hT_apply_eq_zero`: `H z` in dimension `p` depends on `z` in dimension `p + 1` only.
* `CechData.dT_cT_add_succ`, `CechData.δT_kT_apply`: formulas for the two operators which are
  iterated in `H`.
* `TwoIntervals.exists_eq_sub`: an example, the covering of the real line by two half-lines.
-/

open Set Finset Filter FinsetCochain
open scoped Topology

local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

variable {X F V : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

variable [Fintype V] [LinearOrder V]

variable (X F V) in
/-- **The data for the double complex of a covering.** The open set `O` is covered by the open sets
`A a`; `ρ` is a partition of unity. The simplices are the sets `J` for which
`O ∩ ⋂ a ∈ J, A a` is not empty, with `∅` as a simplex of dimension `-1`. For each `J` there is a
homotopy for the forms that vanish on `N`; for `J ∈ P` these forms contain the constants, and for
the other `J` the functional `π` is zero. -/
structure CechData where
  /-- the open set which is covered -/
  O : Set X
  /-- the sets of the covering -/
  A (a : V) : Set X
  /-- the set where all forms vanish -/
  N : Set X
  /-- the partition of unity -/
  ρ (a : V) (x : X) : ℝ
  /-- the simplices with constants -/
  P : Set (Finset V)
  /-- the homotopies -/
  K (J : Finset V) : FormContraction {x | x ∈ O ∧ ∀ a ∈ J, x ∈ A a} N F
  isOpen_O : IsOpen O
  isOpen_A (a) : IsOpen (A a)
  isOpen_N : IsOpen N
  contDiffOn_ρ (a) : ContDiffOn ℝ ∞ (ρ a) O
  ρ_eq_zero (a) : ∀ x ∈ O, x ∉ A a → ρ a =ᶠ[𝓝 x] 0
  sum_ρ : ∀ x ∈ O, ∑ a, ρ a x = 1
  nonempty_of_mem : ∀ J ∈ P, ∃ x ∈ O, ∀ a ∈ J, x ∈ A a
  notMem_N : ∀ J ∈ P, ∀ x ∈ O, (∀ a ∈ J, x ∈ A a) → x ∉ N
  erase_notMem : ∀ J ∉ P, (∃ x ∈ O, ∀ a ∈ J, x ∈ A a) → ∀ a ∈ J, J.erase a ∉ P
  π_const : ∀ J ∈ P, ∀ e, (K J).π (constForm X e) = e
  π_eq_zero : ∀ J ∉ P, ∀ f, (K J).π f = 0

namespace CechData

variable (D : CechData X F V)

/-- The set `O ∩ ⋂ a ∈ J, A a`. -/
def cell (J : Finset V) : Set X := {x | x ∈ D.O ∧ ∀ a ∈ J, x ∈ D.A a}

variable {D}

theorem mem_cell {J : Finset V} {x : X} : x ∈ D.cell J ↔ x ∈ D.O ∧ ∀ a ∈ J, x ∈ D.A a := Iff.rfl

theorem cell_empty : D.cell ∅ = D.O := by
  ext x
  simp [mem_cell]

theorem cell_anti {I J : Finset V} (h : I ⊆ J) : D.cell J ⊆ D.cell I :=
  fun _ hx => ⟨hx.1, fun a ha => hx.2 a (h ha)⟩

theorem mem_cell_insert {J : Finset V} {a : V} {x : X} :
    x ∈ D.cell (insert a J) ↔ x ∈ D.A a ∧ x ∈ D.cell J := by
  simp only [mem_cell, Finset.forall_mem_insert]
  tauto

theorem isOpen_cell (J : Finset V) : IsOpen (D.cell J) := by
  have h : D.cell J = D.O ∩ ⋂ a ∈ J, D.A a := by
    ext x
    simp [mem_cell]
  rw [h]
  exact D.isOpen_O.inter (isOpen_biInter_finset fun a _ => D.isOpen_A a)

/-! ### The double complex -/

variable (D) in
/-- The double complex: families of forms `f J q` of degree `q`, smooth on `D.cell J`, zero on `N`
and outside of `D.cell J`. -/
def Tot : Submodule ℝ (∀ (_ : Finset V) (q : ℕ), X → X [⋀^Fin q]→L[ℝ] F) where
  carrier := {f | ∀ J q, IsFormOn (D.cell J) D.N (f J q) ∧ ∀ x ∉ D.cell J, f J q x = 0}
  add_mem' hf hg J q := ⟨(hf J q).1.add (hg J q).1, fun x hx =>
    (congrArg₂ (· + ·) ((hf J q).2 x hx) ((hg J q).2 x hx)).trans (add_zero _)⟩
  zero_mem' _ _ := ⟨.fun_zero, fun _ _ => rfl⟩
  smul_mem' c _ hf J q := ⟨(hf J q).1.const_smul c, fun x hx =>
    (congrArg (c • ·) ((hf J q).2 x hx)).trans (smul_zero c)⟩

theorem isFormOn (f : D.Tot) (J : Finset V) (q : ℕ) : IsFormOn (D.cell J) D.N (f.1 J q) :=
  (f.2 J q).1

theorem eq_zero_of_notMem (f : D.Tot) {J : Finset V} {q : ℕ} {x : X} (hx : x ∉ D.cell J) :
    f.1 J q x = 0 := (f.2 J q).2 x hx

theorem tot_ext {f g : D.Tot} (h : ∀ J q, ∀ x ∈ D.cell J, f.1 J q x = g.1 J q x) : f = g := by
  refine Subtype.ext (funext fun J => funext fun q => funext fun x => ?_)
  by_cases hx : x ∈ D.cell J
  · exact h J q x hx
  · rw [eq_zero_of_notMem f hx, eq_zero_of_notMem g hx]

/-- A linear map into the double complex, from its values on the sets `D.cell J`. -/
noncomputable def mkMap {M : Type*} [AddCommGroup M] [Module ℝ M]
    (T : M → ∀ (_ : Finset V) (q : ℕ), X → X [⋀^Fin q]→L[ℝ] F)
    (hT : ∀ f J q, IsFormOn (D.cell J) D.N (T f J q))
    (hadd : ∀ f g J q, ∀ x ∈ D.cell J, T (f + g) J q x = T f J q x + T g J q x)
    (hsmul : ∀ (c : ℝ) f J q, ∀ x ∈ D.cell J, T (c • f) J q x = c • T f J q x) : M →ₗ[ℝ] D.Tot where
  toFun f := ⟨fun J q => (D.cell J).indicator (T f J q), fun J q =>
    ⟨(hT f J q).indicator, fun _ hx => indicator_of_notMem hx _⟩⟩
  map_add' f g := tot_ext fun J q x hx => by
    change (D.cell J).indicator (T (f + g) J q) x =
      (D.cell J).indicator (T f J q) x + (D.cell J).indicator (T g J q) x
    simp only [indicator_of_mem hx, hadd f g J q x hx]
  map_smul' c f := tot_ext fun J q x hx => by
    change (D.cell J).indicator (T (c • f) J q) x = c • (D.cell J).indicator (T f J q) x
    simp only [indicator_of_mem hx, hsmul c f J q x hx]

section mkMap

variable {M : Type*} [AddCommGroup M] [Module ℝ M]
    {T : M → ∀ (_ : Finset V) (q : ℕ), X → X [⋀^Fin q]→L[ℝ] F}
    {hT : ∀ f J q, IsFormOn (D.cell J) D.N (T f J q)}
    {hadd : ∀ f g J q, ∀ x ∈ D.cell J, T (f + g) J q x = T f J q x + T g J q x}
    {hsmul : ∀ (c : ℝ) f J q, ∀ x ∈ D.cell J, T (c • f) J q x = c • T f J q x}

theorem mkMap_apply (f : M) {J : Finset V} {q : ℕ} {x : X} (hx : x ∈ D.cell J) :
    (mkMap T hT hadd hsmul f).1 J q x = T f J q x := indicator_of_mem hx _

end mkMap

/-- The sign `(-1) ^ #J`. -/
def sg (J : Finset V) : ℝ := (-1) ^ #J

omit [Fintype V] [LinearOrder V] in
theorem sg_mul_self (J : Finset V) : sg J * sg J = 1 := by
  rw [sg, ← mul_pow]
  simp

omit [Fintype V] [LinearOrder V] in
theorem abs_sg (J : Finset V) : |sg J| = 1 := by simp [sg, abs_pow]

omit [Fintype V] in
theorem sg_erase {J : Finset V} {b : V} (hb : b ∈ J) : sg (J.erase b) = -sg J := by
  have h := card_erase_add_one hb
  rw [sg, sg, ← h, pow_succ]
  ring

omit [Fintype V] in
theorem sg_insert {J : Finset V} {a : V} (ha : a ∉ J) : sg (insert a J) = -sg J := by
  rw [sg, sg, card_insert_of_notMem ha, pow_succ]
  ring

variable (D) in
/-- The exterior derivative with the sign `(-1) ^ #J`. -/
noncomputable def dT : Module.End ℝ D.Tot :=
  mkMap (fun f J q => match q with
    | 0 => 0
    | q + 1 => sg J • extDeriv (f.1 J q))
    (fun f J q => match q with
      | 0 => .fun_zero
      | q + 1 => ((isFormOn f J q).extDeriv (isOpen_cell J) D.isOpen_N).const_smul _)
    (fun f g J q x hx => match q with
      | 0 => (add_zero _).symm
      | q + 1 => by
        change sg J • extDeriv (f.1 J q + g.1 J q) x = sg J • extDeriv (f.1 J q) x +
          sg J • extDeriv (g.1 J q) x
        rw [extDeriv_add ((isFormOn f J q).differentiableAt (isOpen_cell J) hx)
          ((isFormOn g J q).differentiableAt (isOpen_cell J) hx), smul_add])
    (fun c f J q x _ => match q with
      | 0 => (smul_zero _).symm
      | q + 1 => by
        change sg J • extDeriv (c • f.1 J q) x = c • sg J • extDeriv (f.1 J q) x
        rw [extDeriv_smul, smul_comm])

theorem dT_zero (f : D.Tot) (J : Finset V) (x : X) : (D.dT f).1 J 0 x = 0 := by
  by_cases hx : x ∈ D.cell J
  · exact mkMap_apply f hx
  · exact eq_zero_of_notMem _ hx

theorem dT_succ (f : D.Tot) {J : Finset V} (q : ℕ) {x : X} (hx : x ∈ D.cell J) :
    (D.dT f).1 J (q + 1) x = sg J • extDeriv (f.1 J q) x := mkMap_apply f hx

variable (D) in
/-- The differential of the cochains. -/
noncomputable def δT : Module.End ℝ D.Tot :=
  mkMap (fun f J q x => coboundary (fun I => f.1 I q x) J)
    (fun f J q => .sum fun b _ => by
      have h := ((isFormOn f (J.erase b) q).mono (cell_anti (erase_subset b J))).const_smul
        (sgn b J : ℝ)
      exact h.congr fun x _ => (Int.cast_smul_eq_zsmul ℝ _ _).symm)
    (fun f g J q x _ => coboundary_add (fun I => f.1 I q x) (fun I => g.1 I q x) J)
    (fun c f J q x _ => (map_coboundary (DistribSMul.toAddMonoidHom _ c)
      (fun I => f.1 I q x) J).symm)

theorem δT_apply (f : D.Tot) {J : Finset V} (q : ℕ) {x : X} (hx : x ∈ D.cell J) :
    (D.δT f).1 J q x = coboundary (fun I => f.1 I q x) J := mkMap_apply f hx

variable (D) in
/-- The homotopies on the sets of the covering, with the sign `(-1) ^ #J`. -/
noncomputable def kT : Module.End ℝ D.Tot :=
  mkMap (fun f J q => sg J • (D.K J).k q (f.1 J (q + 1)))
    (fun f J q => ((D.K J).isFormOn_k (isFormOn f J (q + 1))).const_smul _)
    (fun f g J q x hx => (congrArg (sg J • ·) ((D.K J).k_add (isFormOn f J (q + 1))
      (isFormOn g J (q + 1)) x hx)).trans (smul_add _ _ _))
    (fun c f J q x hx => (congrArg (sg J • ·) ((D.K J).k_smul c (isFormOn f J (q + 1)) x hx)).trans
      (smul_comm _ _ _))

theorem kT_apply (f : D.Tot) {J : Finset V} (q : ℕ) {x : X} (hx : x ∈ D.cell J) :
    (D.kT f).1 J q x = sg J • (D.K J).k q (f.1 J (q + 1)) x := mkMap_apply f hx

/-- The product of `ρ a` with a form on `D.cell (insert a J)` is a form on `D.cell J`. -/
theorem isFormOn_ρ_smul (f : D.Tot) (a : V) (J : Finset V) (q : ℕ) :
    IsFormOn (D.cell J) D.N fun x => D.ρ a x • f.1 (insert a J) q x := by
  refine ⟨fun x hx => ?_, fun x hx hN => ?_⟩
  · by_cases ha : x ∈ D.A a
    · have h1 := (isOpen_cell (D := D) (insert a J)).mem_nhds (mem_cell_insert.2 ⟨ha, hx⟩)
      exact (((D.contDiffOn_ρ a).contDiffAt (D.isOpen_O.mem_nhds hx.1)).smul
        ((isFormOn f (insert a J) q).smooth.contDiffAt h1)).contDiffWithinAt
    · refine (contDiffAt_const (c := 0)).congr_of_eventuallyEq ?_ |>.contDiffWithinAt
      filter_upwards [D.ρ_eq_zero a x hx.1 ha] with y hy
      rw [hy, Pi.zero_apply, zero_smul]
  · by_cases ha : x ∈ D.A a
    · rw [(isFormOn f (insert a J) q).zero x (mem_cell_insert.2 ⟨ha, hx⟩) hN, smul_zero]
    · rw [eq_zero_of_notMem f fun h => ha (mem_cell_insert.1 h).1, smul_zero]

variable (D) in
/-- The contraction that belongs to the partition of unity. -/
noncomputable def cT : Module.End ℝ D.Tot :=
  mkMap (fun f J q x => contract (fun a => DistribSMul.toAddMonoidHom _ (D.ρ a x))
      (fun I => f.1 I q x) J)
    (fun f J q => .sum fun a _ => by
      refine ((isFormOn_ρ_smul f a J q).const_smul (sgn a J : ℝ)).congr fun x _ => ?_
      exact (Int.cast_smul_eq_zsmul ℝ _ _).symm)
    (fun f g J q x _ => contract_add _ (fun I => f.1 I q x) (fun I => g.1 I q x) J)
    (fun c f J q x _ => (map_contract (DistribSMul.toAddMonoidHom _ c)
      (fun a y => smul_comm c (D.ρ a x) y) (fun I => f.1 I q x) J).symm)

theorem cT_apply (f : D.Tot) {J : Finset V} (q : ℕ) {x : X} (hx : x ∈ D.cell J) :
    (D.cT f).1 J q x = ∑ a ∈ Jᶜ, sgn a J • D.ρ a x • f.1 (insert a J) q x := mkMap_apply f hx

variable (D) in
/-- The cochains with values in `F` which vanish outside of `D.P`. -/
def Cochains : Submodule ℝ (Finset V → F) where
  carrier := {z | ∀ J ∉ D.P, z J = 0}
  add_mem' hz hw J hJ := (congrArg₂ (· + ·) (hz J hJ) (hw J hJ)).trans (add_zero _)
  zero_mem' _ _ := rfl
  smul_mem' c _ hz J hJ := (congrArg (c • ·) (hz J hJ)).trans (smul_zero c)

theorem mem_P_of_erase {J : Finset V} {x : X} (hx : x ∈ D.cell J) {a : V} (ha : a ∈ J)
    (h : J.erase a ∈ D.P) : J ∈ D.P := by
  by_contra hJ
  exact D.erase_notMem J hJ ⟨x, hx⟩ a ha h

open Classical in
variable (D) in
/-- The differential of the cochains; the values outside of `D.P` are replaced by 0. -/
noncomputable def δC : Module.End ℝ D.Cochains where
  toFun z := ⟨fun J => if J ∈ D.P then coboundary z.1 J else 0, fun J hJ => ite_eq_right hJ⟩
  map_add' z w := Subtype.ext (funext fun J => by
    by_cases hJ : J ∈ D.P
    · simpa [hJ] using coboundary_add z.1 w.1 J
    · simp [hJ])
  map_smul' c z := Subtype.ext (funext fun J => by
    by_cases hJ : J ∈ D.P
    · have h := (map_coboundary (DistribSMul.toAddMonoidHom F c) z.1 J).symm
      change (if J ∈ D.P then coboundary (c • z.1) J else 0) =
        c • if J ∈ D.P then coboundary z.1 J else 0
      simp only [hJ, ite_true]
      exact h
    · simp [hJ])

theorem δC_apply (z : D.Cochains) {J : Finset V} (hJ : J ∈ D.P) :
    (D.δC z).1 J = coboundary z.1 J := ite_eq_left hJ

variable (D) in
/-- The constant functions on the sets of the covering. -/
noncomputable def ιT : D.Cochains →ₗ[ℝ] D.Tot :=
  mkMap (fun z J q => match q with
    | 0 => constForm X (z.1 J)
    | _ + 1 => 0)
    (fun z J q => match q with
      | 0 => ⟨contDiffOn_const, fun x hx hN => by
          have hJ : J ∉ D.P := fun hJ => D.notMem_N J hJ x hx.1 hx.2 hN
          change constForm X (z.1 J) x = 0
          rw [z.2 J hJ, constForm_zero]⟩
      | _ + 1 => .fun_zero)
    (fun z w J q x _ => match q with
      | 0 => rfl
      | _ + 1 => (add_zero _).symm)
    (fun c z J q x _ => match q with
      | 0 => rfl
      | _ + 1 => (smul_zero _).symm)

theorem ιT_zero (z : D.Cochains) {J : Finset V} {x : X} (hx : x ∈ D.cell J) :
    (D.ιT z).1 J 0 x = constForm X (z.1 J) x := mkMap_apply z hx

theorem ιT_succ (z : D.Cochains) (J : Finset V) (q : ℕ) : (D.ιT z).1 J (q + 1) = 0 := by
  funext x
  by_cases hx : x ∈ D.cell J
  · exact mkMap_apply z hx
  · exact eq_zero_of_notMem _ hx

variable (D) in
/-- The functionals on the sets of the covering, for example mean values. -/
noncomputable def πT : D.Tot →ₗ[ℝ] D.Cochains where
  toFun f := ⟨fun J => (D.K J).π (f.1 J 0), fun J hJ => D.π_eq_zero J hJ _⟩
  map_add' f g := Subtype.ext (funext fun J => (D.K J).π_add (isFormOn f J 0) (isFormOn g J 0))
  map_smul' c f := Subtype.ext (funext fun J => (D.K J).π_smul c (isFormOn f J 0))

theorem πT_apply (f : D.Tot) (J : Finset V) : (D.πT f).1 J = (D.K J).π (f.1 J 0) := rfl

/-! ### The relations -/

theorem dT_dT : D.dT * D.dT = 0 := by
  refine LinearMap.ext fun f => tot_ext fun J q x hx => ?_
  change (D.dT (D.dT f)).1 J q x = 0
  match q with
  | 0 => exact dT_zero _ _ _
  | 1 =>
    rw [dT_succ _ _ hx, extDeriv_congr_of_isOpen (isOpen_cell J) (g := fun _ => 0)
      (fun y _ => dT_zero f J y) hx, extDeriv, fderiv_fun_const]
    exact (congrArg _ (map_zero (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ X F))).trans
      (smul_zero _)
  | q + 2 =>
    rw [dT_succ _ _ hx, extDeriv_congr_of_isOpen (isOpen_cell J) (g := sg J • extDeriv (f.1 J q))
      (fun y hy => dT_succ f q hy) hx, extDeriv_smul,
      extDeriv_extDeriv_apply (r := ∞) ((isFormOn f J q).smooth.contDiffAt
        ((isOpen_cell J).mem_nhds hx)) (by simp), smul_zero, smul_zero]

theorem δT_δT : D.δT * D.δT = 0 := by
  refine LinearMap.ext fun f => tot_ext fun J q x hx => ?_
  change (D.δT (D.δT f)).1 J q x = 0
  rw [δT_apply _ _ hx, ← coboundary_coboundary (fun I => f.1 I q x) J]
  exact coboundary_congr fun b _ => δT_apply f q (cell_anti (erase_subset b J) hx)

theorem dT_δT : D.dT * D.δT + D.δT * D.dT = 0 := by
  refine LinearMap.ext fun f => tot_ext fun J q x hx => ?_
  change (D.dT (D.δT f)).1 J q x + (D.δT (D.dT f)).1 J q x = 0
  have hc (b : V) := cell_anti (D := D) (erase_subset b J)
  rw [δT_apply _ _ hx]
  match q with
  | 0 => simp [dT_zero, coboundary]
  | q + 1 =>
    rw [dT_succ _ _ hx, extDeriv_congr_of_isOpen (isOpen_cell J)
      (fun y hy => δT_apply f q hy) hx]
    have h1 : extDeriv (fun y => coboundary (fun I => f.1 I q y) J) x =
        coboundary (fun I => extDeriv (f.1 I q) x) J :=
      extDeriv_sum_zsmul J _ fun b _ =>
        (isFormOn f (J.erase b) q).differentiableAt (isOpen_cell _) (hc b hx)
    rw [h1, coboundary, coboundary, smul_sum, ← sum_add_distrib]
    refine sum_eq_zero fun b hb => ?_
    rw [dT_succ _ _ (hc b hx), sg_erase hb, neg_smul, smul_neg, smul_comm, add_neg_cancel]

theorem dT_kT : D.dT * D.kT + D.kT * D.dT = 1 - D.ιT ∘ₗ D.πT := by
  refine LinearMap.ext fun f => tot_ext fun J q x hx => ?_
  change (D.dT (D.kT f)).1 J q x + (D.kT (D.dT f)).1 J q x =
    f.1 J q x - (D.ιT (D.πT f)).1 J q x
  have h1 : (D.kT (D.dT f)).1 J q x = (D.K J).k q (extDeriv (f.1 J q)) x := by
    rw [kT_apply _ _ hx, (D.K J).k_congr (g := sg J • extDeriv (f.1 J q))
      (fun y hy => dT_succ f q hy) x hx, (D.K J).k_smul _
        ((isFormOn f J q).extDeriv (isOpen_cell J) D.isOpen_N) x hx, smul_smul, sg_mul_self,
      one_smul]
  rw [h1]
  match q with
  | 0 => rw [dT_zero, zero_add, (D.K J).homotopy_zero (isFormOn f J 0) x hx, ιT_zero _ hx]; rfl
  | q + 1 =>
    rw [dT_succ _ _ hx, extDeriv_congr_of_isOpen (isOpen_cell J)
      (g := sg J • (D.K J).k q (f.1 J (q + 1))) (fun y hy => kT_apply f q hy) hx, extDeriv_smul,
      smul_smul, sg_mul_self, one_smul, (D.K J).homotopy (isFormOn f J (q + 1)) x hx, ιT_succ]
    exact (sub_zero _).symm

theorem πT_ιT : D.πT ∘ₗ D.ιT = LinearMap.id := by
  refine LinearMap.ext fun z => Subtype.ext (funext fun J => ?_)
  change (D.K J).π ((D.ιT z).1 J 0) = z.1 J
  by_cases hJ : J ∈ D.P
  · rw [(D.K J).π_congr (fun x hx => ιT_zero z hx), D.π_const J hJ]
  · rw [D.π_eq_zero J hJ, z.2 J hJ]

theorem πT_dT : D.πT ∘ₗ D.dT = 0 := by
  refine LinearMap.ext fun f => Subtype.ext (funext fun J => ?_)
  change (D.K J).π ((D.dT f).1 J 0) = 0
  rw [(D.K J).π_congr (g := 0) (fun x _ => dT_zero f J x), (D.K J).π_zero]

theorem dT_ιT : D.dT ∘ₗ D.ιT = 0 := by
  refine LinearMap.ext fun z => tot_ext fun J q x hx => ?_
  change (D.dT (D.ιT z)).1 J q x = 0
  match q with
  | 0 => exact dT_zero _ _ _
  | 1 =>
    rw [dT_succ _ _ hx, extDeriv_congr_of_isOpen (isOpen_cell J) (fun y hy => ιT_zero z hy) hx,
      extDeriv_constForm, smul_zero]
  | q + 2 =>
    rw [dT_succ _ _ hx, ιT_succ]
    have h := extDeriv_smul (0 : ℝ) (0 : X → X [⋀^Fin (q + 1)]→L[ℝ] F) (x := x)
    rw [zero_smul, zero_smul] at h
    rw [h, smul_zero]

theorem δT_ιT : D.δT ∘ₗ D.ιT = D.ιT ∘ₗ D.δC := by
  refine LinearMap.ext fun z => tot_ext fun J q x hx => ?_
  change (D.δT (D.ιT z)).1 J q x = (D.ιT (D.δC z)).1 J q x
  rw [δT_apply _ _ hx]
  match q with
  | 0 =>
    have h1 : coboundary (fun I => (D.ιT z).1 I 0 x) J =
        coboundary (fun I => constForm X (z.1 I) x) J :=
      coboundary_congr fun b _ => ιT_zero z (cell_anti (erase_subset b J) hx)
    have h2 : coboundary (fun I => constForm X (z.1 I) x) J = constForm X (coboundary z.1 J) x :=
      (map_coboundary (AddMonoidHom.mk' (fun e : F => constForm X e x) fun a b =>
        constForm_add a b x) z.1 J).symm
    rw [h1, h2, ιT_zero _ hx]
    by_cases hJ : J ∈ D.P
    · rw [δC_apply z hJ]
    · rw [(D.δC z).2 J hJ, coboundary, sum_eq_zero fun b hb => ?_]
      rw [z.2 _ fun h => hJ (mem_P_of_erase hx hb h), smul_zero]
  | q + 1 => simp [ιT_succ, coboundary]

theorem kT_ιT : D.kT ∘ₗ D.ιT = 0 := by
  refine LinearMap.ext fun z => tot_ext fun J q x hx => ?_
  change (D.kT (D.ιT z)).1 J q x = 0
  rw [kT_apply _ _ hx, ιT_succ, (D.K J).k_zero hx, smul_zero]

theorem δT_cT : D.δT * D.cT + D.cT * D.δT = 1 := by
  refine LinearMap.ext fun f => tot_ext fun J q x hx => ?_
  change (D.δT (D.cT f)).1 J q x + (D.cT (D.δT f)).1 J q x = f.1 J q x
  let T (a : V) := DistribSMul.toAddMonoidHom (X [⋀^Fin q]→L[ℝ] F) (D.ρ a x)
  have h1 : (D.δT (D.cT f)).1 J q x = coboundary (contract T fun I => f.1 I q x) J := by
    rw [δT_apply _ _ hx]
    exact coboundary_congr fun b _ => cT_apply f q (cell_anti (erase_subset b J) hx)
  have h2 : (D.cT (D.δT f)).1 J q x = contract T (coboundary fun I => f.1 I q x) J := by
    rw [cT_apply _ _ hx]
    refine sum_congr rfl fun a _ => ?_
    by_cases ha : x ∈ D.A a
    · rw [δT_apply _ _ (mem_cell_insert.2 ⟨ha, hx⟩)]
      rfl
    · have h3 : D.ρ a x = 0 := (D.ρ_eq_zero a x hx.1 ha).self_of_nhds
      change _ = sgn a J • D.ρ a x • coboundary (fun I => f.1 I q x) (insert a J)
      rw [h3, zero_smul, zero_smul]
  rw [h1, h2, coboundary_contract_add]
  change ∑ a, D.ρ a x • f.1 J q x = _
  rw [← sum_smul, D.sum_ρ x hx.1, one_smul]

/-! ### Nilpotence and degrees -/

theorem dT_cT_add_zero (f : D.Tot) (J : Finset V) (x : X) :
    ((D.dT * D.cT + D.cT * D.dT) f).1 J 0 x = 0 := by
  by_cases hx : x ∈ D.cell J
  · change (D.dT (D.cT f)).1 J 0 x + (D.cT (D.dT f)).1 J 0 x = 0
    rw [dT_zero, zero_add, cT_apply _ _ hx]
    exact sum_eq_zero fun a _ => by rw [dT_zero, smul_zero, smul_zero]
  · exact eq_zero_of_notMem _ hx

/-- `d c + c d` is the wedge product with the derivatives of the partition of unity. -/
theorem dT_cT_add_succ (f : D.Tot) {J : Finset V} (q : ℕ) {x : X} (hx : x ∈ D.cell J) :
    ((D.dT * D.cT + D.cT * D.dT) f).1 J (q + 1) x = sg J • ∑ a ∈ Jᶜ, sgn a J •
      ContinuousAlternatingMap.oneWedge (fderiv ℝ (D.ρ a) x) (f.1 (insert a J) q x) := by
  change (D.dT (D.cT f)).1 J (q + 1) x + (D.cT (D.dT f)).1 J (q + 1) x = _
  have hd (a : V) : DifferentiableAt ℝ (fun y => D.ρ a y • f.1 (insert a J) q y) x :=
    (isFormOn_ρ_smul f a J q).differentiableAt (isOpen_cell J) hx
  have h1 : extDeriv ((D.cT f).1 J q) x =
      ∑ a ∈ Jᶜ, sgn a J • extDeriv (fun y => D.ρ a y • f.1 (insert a J) q y) x := by
    rw [extDeriv_congr_of_isOpen (isOpen_cell J) (fun y hy => cT_apply f q hy) hx]
    exact extDeriv_sum_zsmul _ _ fun a _ => hd a
  rw [dT_succ _ _ hx, h1, cT_apply _ _ hx, smul_sum, smul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun a ha => ?_
  have ha' : a ∉ J := by simpa using ha
  by_cases hA : x ∈ D.A a
  · have h2 := mem_cell_insert.2 ⟨hA, hx⟩
    rw [dT_succ _ _ h2, sg_insert ha', extDeriv_smul_of_differentiableAt
      (((D.contDiffOn_ρ a).differentiableOn (by simp)).differentiableAt
        (D.isOpen_O.mem_nhds hx.1)) ((isFormOn f _ q).differentiableAt (isOpen_cell _) h2),
      smul_add, smul_add, neg_smul, smul_neg, smul_neg, smul_comm (D.ρ a x), smul_comm (sg J)
        (sgn a J) (D.ρ a x • _), add_neg_cancel_right]
  · have h3 := D.ρ_eq_zero a x hx.1 hA
    have h4 : (fun y => D.ρ a y • f.1 (insert a J) q y) =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [h3] with y hy
      rw [hy, Pi.zero_apply, zero_smul]
    have h5 : fderiv ℝ (D.ρ a) x = 0 := by
      rw [h3.fderiv_eq]
      exact fderiv_const_apply 0
    rw [h4.extDeriv_eq, h5, h3.self_of_nhds, Pi.zero_apply, zero_smul, smul_zero, add_zero,
      ContinuousAlternatingMap.zero_oneWedge, extDeriv, fderiv_fun_const]
    congr 2
    exact map_zero (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ X F)

theorem δT_kT_apply (f : D.Tot) {J : Finset V} (q : ℕ) {x : X} (hx : x ∈ D.cell J) :
    ((D.δT * D.kT) f).1 J q x = ∑ b ∈ J, sgn b J • sg (J.erase b) •
      (D.K (J.erase b)).k q (f.1 (J.erase b) (q + 1)) x :=
  (δT_apply _ _ hx).trans (sum_congr rfl fun b _ => congrArg (sgn b J • ·)
    (kT_apply f q (cell_anti (erase_subset b J) hx)))

theorem pow_δT_kT_eq_zero (f : D.Tot) (m : ℕ) : ∀ J : Finset V, #J < m →
    ∀ q x, (((D.δT * D.kT) ^ m) f).1 J q x = 0 := by
  induction m with
  | zero => exact fun J hJ => absurd hJ (Nat.not_lt_zero _)
  | succ m ih =>
    intro J hJ q x
    rw [pow_succ', mul_apply_eq_comp]
    by_cases hx : x ∈ D.cell J
    · rw [δT_kT_apply _ _ hx]
      refine sum_eq_zero fun b hb => ?_
      have hx' := cell_anti (D := D) (erase_subset b J) hx
      have h1 : #(J.erase b) < m := by
        have := card_erase_add_one hb
        omega
      rw [(D.K _).k_congr (g := 0) (fun y _ => ih _ h1 (q + 1) y) x hx',
        (D.K _).k_zero hx', smul_zero, smul_zero]
    · exact eq_zero_of_notMem _ hx

theorem pow_dT_cT_eq_zero (f : D.Tot) (m : ℕ) : ∀ J : Finset V, Fintype.card V < #J + m →
    ∀ q x, (((D.dT * D.cT + D.cT * D.dT) ^ m) f).1 J q x = 0 := by
  induction m with
  | zero => exact fun J hJ => absurd hJ (not_lt.2 (card_le_univ J))
  | succ m ih =>
    intro J hJ q x
    rw [pow_succ', mul_apply_eq_comp]
    match q with
    | 0 => exact dT_cT_add_zero _ J x
    | q + 1 =>
      by_cases hx : x ∈ D.cell J
      · rw [dT_cT_add_succ _ _ hx, sum_eq_zero, smul_zero]
        intro a ha
        have h1 : Fintype.card V < #(insert a J) + m := by
          rw [card_insert_of_notMem (by simpa using ha)]
          omega
        rw [ih _ h1, ContinuousAlternatingMap.oneWedge_zero, smul_zero]
      · exact eq_zero_of_notMem _ hx

variable (D) in
/-- **The homotopy on the cochains of the covering**, `π (1 + δ k)⁻¹ c (1 + q)⁻¹ ι`. -/
noncomputable def hT : Module.End ℝ D.Cochains :=
  LinearMap.zigzag D.dT D.δT D.kT D.cT D.πT D.ιT (Fintype.card V + 1) (Fintype.card V + 1)

theorem hT_apply (z : D.Cochains) (J : Finset V) : (D.hT z).1 J =
    (D.K J).π ((Module.End.altSum (D.δT * D.kT) (Fintype.card V + 1) (D.cT (Module.End.altSum
      (D.dT * D.cT + D.cT * D.dT) (Fintype.card V + 1) (D.ιT z)))).1 J 0) := rfl

/-- **The complex of the cochains, with the empty simplex, is contractible.** -/
theorem δC_hT_add : D.δC * D.hT + D.hT * D.δC = 1 := by
  refine LinearMap.zigzag_homotopy dT_dT δT_δT dT_δT dT_kT πT_ιT πT_dT dT_ιT δT_ιT kT_ιT δT_cT
    (LinearMap.ext fun f => tot_ext fun J q x _ => ?_)
    (LinearMap.ext fun f => tot_ext fun J q x _ => ?_)
  · exact pow_δT_kT_eq_zero f _ J (Nat.lt_succ_of_le (card_le_univ J)) q x
  · exact pow_dT_cT_eq_zero f _ J (by omega) q x

variable (D) in
/-- The families whose components `f J q` with `#J + q = n` are zero. -/
def degSub (n : ℕ) : Submodule ℝ D.Tot where
  carrier := {f | ∀ J q, #J + q = n → ∀ x, f.1 J q x = 0}
  add_mem' hf hg J q h x := (congrArg₂ (· + ·) (hf J q h x) (hg J q h x)).trans (add_zero _)
  zero_mem' _ _ _ _ := rfl
  smul_mem' c _ hf J q h x := (congrArg (c • ·) (hf J q h x)).trans (smul_zero c)

/-- `D.hT z` depends in dimension `p` on the values of `z` in dimension `p + 1` only. -/
theorem hT_apply_eq_zero {z : D.Cochains} {J : Finset V} (hz : ∀ I, #I = #J + 1 → z.1 I = 0) :
    (D.hT z).1 J = 0 := by
  have h1 : D.ιT z ∈ D.degSub (#J + 1) := by
    intro I q h x
    match q with
    | 0 =>
      by_cases hx : x ∈ D.cell I
      · rw [ιT_zero _ hx, hz I h, constForm_zero]
      · exact eq_zero_of_notMem _ hx
    | q + 1 => rw [ιT_succ]; rfl
  have h2 : ∀ f ∈ D.degSub (#J + 1), (D.dT * D.cT + D.cT * D.dT) f ∈ D.degSub (#J + 1) := by
    intro f hf I q h x
    match q with
    | 0 => exact dT_cT_add_zero _ _ _
    | q + 1 =>
      by_cases hx : x ∈ D.cell I
      · rw [dT_cT_add_succ _ _ hx, sum_eq_zero, smul_zero]
        intro a ha
        rw [hf _ _ (by rw [card_insert_of_notMem (by simpa using ha)]; omega),
          ContinuousAlternatingMap.oneWedge_zero, smul_zero]
      · exact eq_zero_of_notMem _ hx
  have h3 := Module.End.altSum_mem h2 (Fintype.card V + 1) h1
  have h4 : D.cT (Module.End.altSum (D.dT * D.cT + D.cT * D.dT) (Fintype.card V + 1) (D.ιT z)) ∈
      D.degSub #J := by
    intro I q h x
    by_cases hx : x ∈ D.cell I
    · rw [cT_apply _ _ hx]
      refine sum_eq_zero fun a ha => ?_
      rw [h3 _ _ (by rw [card_insert_of_notMem (by simpa using ha)]; omega), smul_zero, smul_zero]
    · exact eq_zero_of_notMem _ hx
  have h5 : ∀ f ∈ D.degSub #J, (D.δT * D.kT) f ∈ D.degSub #J := by
    intro f hf I q h x
    by_cases hx : x ∈ D.cell I
    · rw [δT_kT_apply _ _ hx]
      refine sum_eq_zero fun b hb => ?_
      have hx' := cell_anti (D := D) (erase_subset b I) hx
      have h6 := card_erase_add_one hb
      rw [(D.K _).k_congr (g := 0) (fun y _ => hf _ (q + 1) (by omega) y) x hx',
        (D.K _).k_zero hx', smul_zero, smul_zero]
    · exact eq_zero_of_notMem _ hx
  have h6 := Module.End.altSum_mem h5 (Fintype.card V + 1) h4
  rw [hT_apply, (D.K J).π_congr (g := 0) fun x _ => h6 J 0 rfl x, (D.K J).π_zero]

end CechData

/-! ### Convex sets -/

section Convex

open MeasureTheory

variable [FiniteDimensional ℝ X] [CompleteSpace F] {O : Set X} {A : V → Set X} {ρ : V → X → ℝ}

open Classical in
/-- The data for a covering of a convex open set by convex open sets. The homotopies are the cone
operators over one point of each intersection. -/
noncomputable def CechData.ofConvex (hO : IsOpen O) (hOc : Convex ℝ O) (hA : ∀ a, IsOpen (A a))
    (hAc : ∀ a, Convex ℝ (A a)) (hρ : ∀ a, ContDiffOn ℝ ∞ (ρ a) O)
    (hρ0 : ∀ a, ∀ x ∈ O, x ∉ A a → ρ a =ᶠ[𝓝 x] 0) (hρ1 : ∀ x ∈ O, ∑ a, ρ a x = 1) :
    CechData X F V where
  O := O
  A := A
  N := ∅
  ρ := ρ
  P := {J | ∃ x ∈ O, ∀ a ∈ J, x ∈ A a}
  K J := if h : ∃ x, x ∈ {x | x ∈ O ∧ ∀ a ∈ J, x ∈ A a} then
      letI : MeasurableSpace X := borel X
      haveI : BorelSpace X := ⟨rfl⟩
      .cone (ρ := Measure.dirac h.choose) (B := {h.choose})
        (by
          have h1 : {x | x ∈ O ∧ ∀ a ∈ J, x ∈ A a} = O ∩ ⋂ a ∈ J, A a := by
            ext x
            simp
          rw [h1]
          exact hO.inter (isOpen_biInter_finset fun a _ => hA a))
        (fun x hx y hy s t hs ht hst => ⟨hOc hx.1 hy.1 hs ht hst, fun a ha =>
          hAc a (hx.2 a ha) (hy.2 a ha) hs ht hst⟩)
        isCompact_singleton (Set.singleton_subset_iff.2 h.choose_spec)
        (by rw [ae_dirac_eq]; rfl) (disjoint_empty _)
    else .empty (Set.eq_empty_iff_forall_notMem.2 fun x hx => h ⟨x, hx⟩)
  isOpen_O := hO
  isOpen_A := hA
  isOpen_N := isOpen_empty
  contDiffOn_ρ := hρ
  ρ_eq_zero := hρ0
  sum_ρ := hρ1
  nonempty_of_mem _ h := h
  notMem_N _ _ _ _ _ := Set.notMem_empty _
  erase_notMem _ hJ h := (hJ h).elim
  π_const J hJ e := by
    have h : ∃ x, x ∈ {x | x ∈ O ∧ ∀ a ∈ J, x ∈ A a} := hJ
    let : MeasurableSpace X := borel X
    have : BorelSpace X := ⟨rfl⟩
    rw [dite_eq_left h]
    exact FormContraction.cone_π_constForm e
  π_eq_zero J hJ f := by
    have h : ¬∃ x, x ∈ {x | x ∈ O ∧ ∀ a ∈ J, x ∈ A a} := hJ
    rw [dite_eq_right h]
    rfl

end Convex

/-! ### An example -/

namespace TwoIntervals

open Real

/-- The covering of the real line by the half-lines `x < 1` and `0 < x`, with a partition of unity
that changes between `1 / 3` and `2 / 3`. -/
noncomputable def data : CechData ℝ ℝ (Fin 2) :=
  CechData.ofConvex (O := univ) (A := ![Iio 1, Ioi 0])
    (ρ := ![fun x => 1 - smoothTransition (3 * x - 1), fun x => smoothTransition (3 * x - 1)])
    isOpen_univ convex_univ
    (by simp [Fin.forall_fin_two, isOpen_Iio, isOpen_Ioi])
    (by simp [Fin.forall_fin_two, convex_Iio, convex_Ioi])
    (by
      have h : ContDiff ℝ ∞ fun x : ℝ => smoothTransition (3 * x - 1) :=
        smoothTransition.contDiff.comp (by fun_prop)
      simp only [Fin.forall_fin_two]
      exact ⟨(contDiff_const.sub h).contDiffOn, h.contDiffOn⟩)
    (by
      simp only [Fin.forall_fin_two]
      refine ⟨fun x _ hx => ?_, fun x _ hx => ?_⟩
      · have h : 1 ≤ x := not_lt.1 hx
        filter_upwards [lt_mem_nhds (show 2 / 3 < x by linarith)] with y hy
        simp [smoothTransition.one_of_one_le (show 1 ≤ 3 * y - 1 by linarith)]
      · have h : x ≤ 0 := not_lt.1 hx
        filter_upwards [gt_mem_nhds (show x < 1 / 3 by linarith)] with y hy
        simp [smoothTransition.zero_of_nonpos (show 3 * y - 1 ≤ 0 by linarith)])
    (by simp [Fin.sum_univ_two])

theorem mem_P (J : Finset (Fin 2)) : J ∈ data.P := by
  refine ⟨1 / 2, trivial, fun a _ => ?_⟩
  fin_cases a
  · exact (by norm_num : (1 / 2 : ℝ) < 1)
  · exact (by norm_num : (0 : ℝ) < 1 / 2)

/-- The value of a cochain on the edge `{0, 1}` is the difference of the two values which the
homotopy gives on the vertices. -/
theorem exists_eq_sub (z : data.Cochains) :
    z.1 {0, 1} = (data.hT z).1 {1} - (data.hT z).1 {0} := by
  have h1 : (data.δC (data.hT z)).1 {0, 1} + (data.hT (data.δC z)).1 {0, 1} = z.1 {0, 1} :=
    congrArg (fun w : data.Cochains => w.1 {0, 1}) (LinearMap.congr_fun data.δC_hT_add z)
  have h2 : (data.hT (data.δC z)).1 {0, 1} = 0 := by
    refine CechData.hT_apply_eq_zero fun I hI => ?_
    have h3 : #I ≤ 2 := card_le_univ I
    rw [hI] at h3
    exact absurd h3 (by decide)
  rw [h2, add_zero, CechData.δC_apply _ (mem_P _)] at h1
  rw [← h1]
  have h4 : sgn (0 : Fin 2) {0, 1} = 1 := by decide
  have h5 : sgn (1 : Fin 2) {0, 1} = -1 := by decide
  have h6 : ({0, 1} : Finset (Fin 2)).erase 0 = {1} := by decide
  have h7 : ({0, 1} : Finset (Fin 2)).erase 1 = {0} := by decide
  rw [coboundary, sum_pair (by decide), h4, h5, h6, h7]
  simp [sub_eq_add_neg]

end TwoIntervals
