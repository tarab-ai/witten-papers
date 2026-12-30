/-
Context (true and complete): pure mathematics (cochains of a grid of boxes, weighted norms and
homotopies, in Lean 4). Nothing here concerns cryptography or security.

Claim 4.13, Theorem 19.1 (`t:ind`) of the paper on Hausel's conjecture in odd degree
(`note-hausel-all`), Step 1 (Section 19.6) on the level of cochains.

* `quotientStep`: **`QuotientStep T`**. For the differential `D = δ + μ` on the quotient by the
  cochains with values in `𝒦` there is a contraction onto `⨁ 𝓔_e`, `e ≥ 1`, with the bounds of
  Lemma 19.3.

*Proof.* The quotient is the space `∀ S, QH S` of the cochains with values in `𝓔`, with the maps
`toQ` and `ofQ`. For each coordinate Lemma 16.3 gives a contraction for `δ` (`exists_gridC`); `qK`,
`qp`, `qj` put them together. Lemma 19.3 (`lemma_19_3_identities`, `lemma_19_3_bounds` of
`lean-core`) is the perturbation by `μ`. It asks for `δ² = 0`, which follows from `(δ + μ)² = 0`
because `μ` raises the dimension by at least two.

*Differences to the paper.* The paper has Step 1 for `𝒦 = 0` and uses it in Step 3 (b) for the
quotient `𝖰` by the cochains with values in `𝒦`. Here the quotient is treated at once: the maps are
zero on these cochains, and the identities with `D` hold up to such cochains. For `𝒦 = 0` this is
Lemma 19.3. The number `C_♭ ε`, the lower bound for `β` in the paper, is the parameter `β₀`, and the
loss of `μ` in the exponent `β` is the second parameter `η₀`. The powers `L^{C_♭}` are explicit
functions of `r₂ / r₁` and of the bound `Λ` for `μ`. The bound for the constant cochains is proved
by counting the cells of each size, not with an integral.

*Constants.* `Kq = 2 K + 1`, where `K` is a bound for the dimension of the simplices, from `n` and
`c₁` only. `Cq` comes from the constants of Lemma 16.3 for `β₀`, from `n`, `c₁`, `K` and the number
of the coordinates. The bound for `p` has no loss in the exponent `β`, since `p` is not changed by
`μ`. If `β₀ + Kq η₀ > 1/2`, the bounds for `k` and `j` say nothing, and all other statements remain.

*Example*: a grid of one bottom cell and one shell cell, with one coordinate `e = 1`, one coordinate
`e = 0`, and `𝒦`; all hypotheses hold with `μ = 0`.
-/
import LeanBridge.Induction.Interfaces
import LeanBridge.Induction.QuotientGrid

open Set Module

namespace LeanBridge.Induction

open Collation LeanCore Grid

namespace QuotientCochains

/-! ### The quotient by the cochains with values in `𝒦` -/

section Quotient

variable (T : TypeData) {V : Type} [Fintype V] [LinearOrder V] (A : V → Cell (2 * T.n))
  (hA : ∀ v, 0 < (A v).s)

/-- The coordinates of `𝓔` on a bottom set or on a shell. -/
abbrev QI (bot : Prop) : Type := {i : T.ι // bot → 1 ≤ T.e i}

noncomputable instance (bot : Prop) : Fintype (QI T bot) := by classical exact Subtype.fintype _

/-- The quotient of `H^*(O_S)` by `𝒦`, with the norm (e:rule). -/
abbrev QH (S : (nerve A).S) : Type :=
  RuleSpace (fun i : QI T (IsBottom S) => (T.n + T.e i.1 : ℤ)) ⟨size S, size_pos hA S⟩

/-- The projection to the coordinates of `𝓔`. -/
def toQ : (∀ S, CellH T A hA S) →ₗ[ℂ] ∀ S, QH T A hA S where
  toFun z S i := z S ⟨.inl i.1, i.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The cochains with values in `𝓔` as a subspace. -/
def ofQ : (∀ S, QH T A hA S) →ₗ[ℂ] ∀ S, CellH T A hA S where
  toFun y S b := match b with
    | ⟨.inl i, hi⟩ => y S ⟨i, hi⟩
    | ⟨.inr _, _⟩ => 0
  map_add' x y := funext fun S => funext fun b => by
    obtain ⟨i | i, hi⟩ := b
    · rfl
    · exact (add_zero (0 : ℂ)).symm
  map_smul' c x := funext fun S => funext fun b => by
    obtain ⟨i | i, hi⟩ := b
    · rfl
    · exact (smul_zero c).symm

open Classical in
/-- The component of the coordinate `i`, a cochain with complex values. -/
noncomputable def pr (i : T.ι) : (∀ S, QH T A hA S) →ₗ[ℂ] ((nerve A).S → ℂ) where
  toFun y S := if h : IsBottom S → 1 ≤ T.e i then y S ⟨i, h⟩ else 0
  map_add' x y := funext fun S => by
    by_cases h : IsBottom S → 1 ≤ T.e i
    · simp only [Pi.add_apply, dite_eq_left h]; rfl
    · simp only [Pi.add_apply, dite_eq_right h, add_zero]
  map_smul' c x := funext fun S => by
    by_cases h : IsBottom S → 1 ≤ T.e i
    · simp only [Pi.smul_apply, dite_eq_left h]; rfl
    · simp only [Pi.smul_apply, dite_eq_right h, smul_zero]

/-- A family of operators, one for each coordinate. -/
noncomputable def qK (k : T.ι → Module.End ℂ ((nerve A).S → ℂ)) :
    Module.End ℂ (∀ S, QH T A hA S) where
  toFun y S i := k i.1 (pr T A hA i.1 y) S
  map_add' x y := funext fun S => funext fun i => by rw [map_add, map_add]; rfl
  map_smul' c x := funext fun S => funext fun i => by rw [map_smul, map_smul]; rfl

/-- `⨁ 𝓔_e`, `e ≥ 1`, with the norm (e:rule) of the size `s`. -/
abbrev HPos (s : {s : ℝ // 0 < s}) : Type := RuleSpace (fun i : T.Pos => (T.n + T.e i.1 : ℤ)) s

variable {s : {s : ℝ // 0 < s}}

/-- A family of functionals. -/
noncomputable def qp (p : T.ι → ((nerve A).S → ℂ) →ₗ[ℂ] ℂ) : (∀ S, QH T A hA S) →ₗ[ℂ] HPos T s where
  toFun y i := p i.1 (pr T A hA i.1 y)
  map_add' x y := funext fun i => by rw [map_add, map_add]; rfl
  map_smul' c x := funext fun i => by rw [map_smul, map_smul]; rfl

open Classical in
/-- The coordinate `i` of an element of `⨁ 𝓔_e`, `e ≥ 1`; zero if `e_i ≤ 0`. -/
noncomputable def ext0 (i : T.ι) : HPos T s →ₗ[ℂ] ℂ where
  toFun x := if h : 1 ≤ T.e i then x ⟨i, h⟩ else 0
  map_add' x y := by
    by_cases h : 1 ≤ T.e i
    · simp only [dite_eq_left h]; rfl
    · simp only [dite_eq_right h, add_zero]
  map_smul' c x := by
    by_cases h : 1 ≤ T.e i
    · simp only [dite_eq_left h]; rfl
    · simp only [dite_eq_right h, smul_zero]

/-- The constant cochains on the vertices. -/
noncomputable def qj : HPos T s →ₗ[ℂ] ∀ S, QH T A hA S where
  toFun x S i := jC A (ext0 T i.1 x) S
  map_add' x y := funext fun S => funext fun i => by rw [map_add, map_add]; rfl
  map_smul' c x := funext fun S => funext fun i => by rw [map_smul, map_smul]; rfl

variable {T A hA}

theorem pr_of_on {i : T.ι} {S : (nerve A).S} (h : IsBottom S → 1 ≤ T.e i) (y : ∀ S, QH T A hA S) :
    pr T A hA i y S = y S ⟨i, h⟩ := dite_eq_left h

theorem pr_of_not {i : T.ι} {S : (nerve A).S} (h : ¬(IsBottom S → 1 ≤ T.e i))
    (y : ∀ S, QH T A hA S) : pr T A hA i y S = 0 := dite_eq_right h

theorem pr_mem (i : T.ι) (y : ∀ S, QH T A hA S) : pr T A hA i y ∈ cochains A ℂ (T.e i) :=
  fun he _ hS => pr_of_not (fun h => absurd (h hS) (by omega)) y

/-- Two elements with the same components are equal. -/
theorem ext_pr {y y' : ∀ S, QH T A hA S} (h : ∀ i, pr T A hA i y = pr T A hA i y') : y = y' :=
  funext fun S => funext fun i => by
    have h1 := congrFun (h i.1) S
    rwa [pr_of_on i.2, pr_of_on i.2] at h1

theorem pr_qK {k : T.ι → Module.End ℂ ((nerve A).S → ℂ)}
    (hk : ∀ i, ∀ z ∈ cochains A ℂ (T.e i), k i z ∈ cochains A ℂ (T.e i)) (i : T.ι)
    (y : ∀ S, QH T A hA S) : pr T A hA i (qK T A hA k y) = k i (pr T A hA i y) := funext fun S => by
  by_cases h : IsBottom S → 1 ≤ T.e i
  · exact pr_of_on h _
  · rw [Classical.not_imp, not_le] at h
    rw [pr_of_not (by rw [Classical.not_imp, not_le]; exact h)]
    exact (hk i _ (pr_mem i y) (by omega) S h.1).symm

theorem pr_qj (i : T.ι) (x : HPos T s) :
    pr T A hA i (qj T A hA x) = jC A (ext0 T i x) := funext fun S => by
  by_cases h : IsBottom S → 1 ≤ T.e i
  · exact pr_of_on h _
  · have h1 : ext0 T i x = 0 := dite_eq_right fun h1 => h fun _ => h1
    rw [pr_of_not h, h1, map_zero]
    rfl

/-- A face of a bottom simplex is a bottom simplex. -/
theorem δC_mem {e : ℤ} {z : (nerve A).S → ℂ} (hz : z ∈ cochains A ℂ e) :
    δC A z ∈ cochains A ℂ e := fun he J hJ => by
  refine Finset.sum_eq_zero fun I _ => ?_
  by_cases h : eps I.1 J.1 = 0
  · rw [h, zero_smul]
  · rw [hz he I fun v hv => hJ v ((eps_lt h).1 hv), smul_zero]

theorem toQ_ofQ (y : ∀ S, QH T A hA S) : toQ T A hA (ofQ T A hA y) = y := rfl

theorem mem_cellK {z : ∀ S, CellH T A hA S} : z ∈ cellK T A hA ↔ toQ T A hA z = 0 := by
  refine ⟨fun h => funext fun S => funext fun i => h S _ rfl, fun h S b hb => ?_⟩
  obtain ⟨i | i, hi⟩ := b
  · exact congrFun (congrFun h S) ⟨i, hi⟩
  · exact absurd hb (by simp)

theorem ofQ_mem (y : ∀ S, QH T A hA S) : ofQ T A hA y ∈ cellQ T A hA := fun S b hb => by
  obtain ⟨i | i, hi⟩ := b
  · exact absurd hb (by simp)
  · rfl

theorem ofQ_toQ {z : ∀ S, CellH T A hA S} (hz : z ∈ cellQ T A hA) : ofQ T A hA (toQ T A hA z) = z :=
  funext fun S => funext fun b => by
    obtain ⟨i | i, hi⟩ := b
    · rfl
    · exact (hz S _ rfl).symm

theorem toQ_cellδ (z : ∀ S, CellH T A hA S) :
    toQ T A hA (cellδ T A hA z) = qK T A hA (fun _ => δC A) (toQ T A hA z) :=
  funext fun S' => funext fun i => by
    change cellδ T A hA z S' ⟨.inl i.1, i.2⟩ = δC A (pr T A hA i.1 (toQ T A hA z)) S'
    rw [cellδ_apply, δC_apply]
    refine (Finset.sum_apply _ _ _).trans (Finset.sum_congr rfl fun S _ => ?_)
    refine congrArg (fun v : ℂ => eps S.1 S'.1 • v) ?_
    by_cases h : IsBottom S → 1 ≤ T.e i.1
    · exact (dite_eq_left (c := T.On (IsBottom S) (.inl i.1)) h).trans
        (pr_of_on h (toQ T A hA z)).symm
    · exact (dite_eq_right (c := T.On (IsBottom S) (.inl i.1)) h).trans
        (pr_of_not h (toQ T A hA z)).symm

/-! ### The norms -/

/-- The norm (e:znorm) on the quotient. -/
noncomputable def qn (s : ℝ) (t : ℤ) (β : ℝ) (y : ∀ S, QH T A hA S) : ℝ :=
  nb (fun S => normSeminorm ℂ (QH T A hA S)) (fun S => size S ^ (-(dim S : ℤ))) size s t β y

theorem nb_le_of_le {𝕜 𝕜' σ : Type*} [NormedField 𝕜] [NormedField 𝕜'] [Fintype σ] {X X' : σ → Type*}
    [∀ a, AddCommGroup (X a)] [∀ a, Module 𝕜 (X a)] [∀ a, AddCommGroup (X' a)]
    [∀ a, Module 𝕜' (X' a)] {N : ∀ a, Seminorm 𝕜 (X a)} {N' : ∀ a, Seminorm 𝕜' (X' a)}
    {w w' r : σ → ℝ} {s : ℝ} (hw : ∀ a, 0 ≤ w a) (hr : ∀ a, 0 < r a) (hs : 0 < s) (t : ℤ) (β : ℝ)
    {z : ∀ a, X a} {z' : ∀ a, X' a} (h : ∀ a, w a * N a (z a) ≤ w' a * N' a (z' a)) :
    nb N w r s t β z ≤ nb N' w' r s t β z' := by
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun a _ => ?_)
  have h1 := hr a
  have h2 := mul_nonneg (hw a) (apply_nonneg (N a) (z a))
  have h3 : 0 ≤ r a ^ t * (r a / s) ^ β := by positivity
  calc _ = (r a ^ t * (r a / s) ^ β * (w a * N a (z a))) ^ 2 := by ring
    _ ≤ (r a ^ t * (r a / s) ^ β * (w' a * N' a (z' a))) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg h3 h2) (mul_le_mul_of_nonneg_left (h a) h3) 2
    _ = _ := by ring

theorem size_dim (hA : ∀ v, 0 < (A v).s) (S : (nerve A).S) (e : ℤ) :
    size S ^ (T.n + e - dim S : ℤ) = size S ^ (-(dim S : ℤ)) * size S ^ (T.n + e : ℤ) := by
  rw [← zpow_add₀ (size_pos hA S).ne']
  congr 1
  ring

/-- The norm of `H^*(O_S) / 𝒦` is the sum of the norms of the components. -/
theorem norm_eq_sum_pr (y : ∀ S, QH T A hA S) (S : (nerve A).S) :
    ‖y S‖ = ∑ i, size S ^ (T.n + T.e i : ℤ) * ‖pr T A hA i y S‖ := by
  refine Fintype.sum_of_injective (fun i : QI T (IsBottom S) => i.1) Subtype.val_injective
    (fun i => size S ^ (T.n + T.e i.1 : ℤ) * ‖y S i‖) _ (fun i hi => ?_) fun i => ?_
  · rw [pr_of_not (fun h => hi ⟨⟨i, h⟩, rfl⟩), norm_zero, mul_zero]
  · rw [pr_of_on i.2]

/-- A component is bounded by the norm. -/
theorem gn_pr_le {s : ℝ} (hs : 0 < s) (t : ℤ) (β : ℝ) (i : T.ι) (y : ∀ S, QH T A hA S) :
    gn (T.e i) s t β (pr T A hA i y) ≤ qn s t β y := by
  refine nb_le_of_le (fun S => (zpow_pos (size_pos hA S) _).le) (size_pos hA) hs t β fun S => ?_
  have h := size_pos hA S
  rw [size_dim hA, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (zpow_pos h _).le
  change _ ≤ ‖y S‖
  rw [norm_eq_sum_pr]
  exact Finset.single_le_sum (f := fun i => size S ^ (T.n + T.e i : ℤ) * ‖pr T A hA i y S‖)
    (fun j _ => by positivity) (Finset.mem_univ i)

/-- The norm is bounded by the sum of the norms of the components. -/
theorem qn_le_sum {s : ℝ} (hs : 0 < s) (t : ℤ) (β : ℝ) (y : ∀ S, QH T A hA S) :
    qn s t β y ≤ ∑ i, gn (T.e i) s t β (pr T A hA i y) := by
  let f (i : T.ι) (S : (nerve A).S) : ℝ := size S ^ (T.n + T.e i : ℤ) * ‖pr T A hA i y S‖
  have hf (i S) : 0 ≤ f i S := mul_nonneg (zpow_pos (size_pos hA S) _).le (norm_nonneg _)
  have h0 (S : (nerve A).S) : 0 ≤ size S ^ (-(dim S : ℤ)) := (zpow_pos (size_pos hA S) _).le
  have h1 := nb_sum (N := fun _ : (nerve A).S => normSeminorm ℝ ℝ) h0 (size_pos hA) hs t β
    Finset.univ f
  refine le_trans (nb_le_of_le h0 (size_pos hA) hs t β fun S => ?_) (h1.trans
    (Finset.sum_le_sum fun i _ => nb_le_of_le h0 (size_pos hA) hs t β fun S => ?_))
  · refine mul_le_mul_of_nonneg_left (le_of_eq ?_) (h0 S)
    change ‖y S‖ = ‖(∑ i, f i) S‖
    rw [Finset.sum_apply, Real.norm_of_nonneg (Finset.sum_nonneg fun i _ => hf i S), norm_eq_sum_pr]
  · change _ * ‖f i S‖ ≤ _ * ‖pr T A hA i y S‖
    rw [Real.norm_of_nonneg (hf i S), size_dim hA, mul_assoc]

theorem qn_toQ_le {s : ℝ} (hs : 0 < s) (t : ℤ) (β : ℝ) (z : ∀ S, CellH T A hA S) :
    qn s t β (toQ T A hA z) ≤ zNorm T A hA s t β z := by
  refine nb_le_of_le (fun S => (zpow_pos (size_pos hA S) _).le) (size_pos hA) hs t β fun S => ?_
  refine mul_le_mul_of_nonneg_left ?_ (zpow_pos (size_pos hA S) _).le
  let g : QI T (IsBottom S) ↪ T.Coord (IsBottom S) :=
    ⟨fun i => ⟨.inl i.1, i.2⟩, fun i j h => Subtype.ext (Sum.inl_injective (Subtype.ext_iff.1 h))⟩
  let F (b : T.Coord (IsBottom S)) : ℝ := size S ^ T.allExp b.1 * ‖z S b‖
  exact (Finset.sum_map Finset.univ g F).symm.trans_le (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ _) fun b _ _ => mul_nonneg (zpow_pos (size_pos hA S) _).le (norm_nonneg _))

theorem zNorm_ofQ {s : ℝ} (t : ℤ) (β : ℝ) (y : ∀ S, QH T A hA S) :
    zNorm T A hA s t β (ofQ T A hA y) = qn s t β y := by
  have h (S : (nerve A).S) : ‖ofQ T A hA y S‖ = ‖y S‖ := by
    symm
    refine Fintype.sum_of_injective (fun i : QI T (IsBottom S) =>
      (⟨.inl i.1, i.2⟩ : T.Coord (IsBottom S))) (fun i j h => ?_) _ _ (fun b hb => ?_) fun i => rfl
    · exact Subtype.ext (Sum.inl_injective (Subtype.ext_iff.1 h))
    · obtain ⟨i | i, hi⟩ := b
      · exact absurd ⟨⟨i, hi⟩, rfl⟩ hb
      · exact (congrArg _ norm_zero).trans (mul_zero _)
  rw [zNorm, qn, nb, nb]
  congr 1
  refine Finset.sum_congr rfl fun S _ => ?_
  change (_ * ‖ofQ T A hA y S‖) ^ 2 = (_ * ‖y S‖) ^ 2
  rw [h S]

/-! ### The support and the degrees -/

section Degrees

variable (T A hA) in
/-- The grading of the quotient: the total degree. -/
noncomputable def qGrad : ℤ → Submodule ℂ (∀ S, QH T A hA S) :=
  gradE (nerve A) fun S => RuleSpace.degree _ _ fun i : QI T (IsBottom S) => T.deg i.1

theorem mem_qGrad {l : ℤ} {y : ∀ S, QH T A hA S} : y ∈ qGrad T A hA l ↔
    ∀ i S, (T.deg i : ℤ) + dim S ≠ l → pr T A hA i y S = 0 := by
  refine mem_gradE.trans ⟨fun h i S hi => ?_, fun h S i hi => ?_⟩
  · by_cases h1 : IsBottom S → 1 ≤ T.e i
    · rw [pr_of_on h1]
      exact h S ⟨i, h1⟩ fun h2 => hi (by
        change (T.deg i : ℤ) = l - (dim S : ℕ) at h2
        omega)
    · exact pr_of_not h1 y
  · rw [← pr_of_on i.2 y]
    refine h i.1 S fun h2 => hi ?_
    change (T.deg i.1 : ℤ) = l - (dim S : ℕ)
    omega

theorem toQ_degree : LinearMap.HasDegree (cellGrad T A hA) (qGrad T A hA) 0 (toQ T A hA) := by
  intro l z hz
  rw [add_zero]
  exact mem_gradE.2 fun S i hi => mem_gradE.1 hz S ⟨.inl i.1, i.2⟩ hi

theorem ofQ_degree : LinearMap.HasDegree (qGrad T A hA) (cellGrad T A hA) 0 (ofQ T A hA) := by
  intro l y hy
  rw [add_zero]
  refine mem_gradE.2 fun S b hb => ?_
  obtain ⟨i | i, hi⟩ := b
  · exact mem_gradE.1 hy S ⟨i, hi⟩ hb
  · rfl

variable {k : T.ι → Module.End ℂ ((nerve A).S → ℂ)}

theorem qK_degree (hk : ∀ i, ∀ z ∈ cochains A ℂ (T.e i), k i z ∈ cochains A ℂ (T.e i))
    (hk' : ∀ i I J, dim J + 1 ≠ dim I → ∀ x, k i (Pi.single I x) J = 0) :
    LinearMap.HasDegree (qGrad T A hA) (qGrad T A hA) (-1) (qK T A hA k) := by
  intro l y hy
  rw [mem_qGrad] at hy ⊢
  intro i J hJ
  rw [pr_qK hk, ← Finset.univ_sum_single (pr T A hA i y), map_sum, Finset.sum_apply]
  refine Finset.sum_eq_zero fun I _ => ?_
  by_cases h : dim J + 1 = dim I
  · rw [hy i I (by omega), Pi.single_zero, map_zero, Pi.zero_apply]
  · exact hk' i I J h _

theorem pr_single (i : T.ι) (S : (nerve A).S) (x : QH T A hA S) :
    pr T A hA i (Pi.single S x) = Pi.single S (pr T A hA i (Pi.single S x) S) := by
  funext S'
  rcases eq_or_ne S' S with rfl | h
  · rw [Pi.single_eq_same]
  · rw [Pi.single_eq_of_ne h]
    by_cases h1 : IsBottom S' → 1 ≤ T.e i
    · rw [pr_of_on h1, Pi.single_eq_of_ne h]
      rfl
    · exact pr_of_not h1 _

theorem ofQ_single (S : (nerve A).S) (x : QH T A hA S) :
    ofQ T A hA (Pi.single S x) = Pi.single S (ofQ T A hA (Pi.single S x) S) := by
  funext S'
  rcases eq_or_ne S' S with rfl | h
  · rw [Pi.single_eq_same]
  · rw [Pi.single_eq_of_ne h]
    funext b
    obtain ⟨i | i, hi⟩ := b
    · change (Pi.single S x : ∀ S, QH T A hA S) S' ⟨i, hi⟩ = 0
      rw [Pi.single_eq_of_ne h]
      rfl
    · rfl

/-- The components of `qK k`. -/
theorem cmp_qK {S S' : (nerve A).S} (h : ∀ i x, k i (Pi.single S x) S' = 0) :
    cmp (qK T A hA k) S' S = 0 := LinearMap.ext fun x => funext fun i => by
  change k i.1 (pr T A hA i.1 (Pi.single S x)) S' = 0
  rw [pr_single, h]

theorem cmp_quot {μ : Module.End ℂ (∀ S, CellH T A hA S)} {S S' : (nerve A).S}
    (h : cmp μ S' S = 0) : cmp (toQ T A hA ∘ₗ μ ∘ₗ ofQ T A hA) S' S = 0 :=
  LinearMap.ext fun x => funext fun i => by
    change μ (ofQ T A hA (Pi.single S x)) S' ⟨.inl i.1, i.2⟩ = 0
    rw [ofQ_single, ← cmp_apply, h]
    rfl

end Degrees

end Quotient

/-! ### The theorem -/

/-- `δ ^ 2 = 0` follows from `(δ + μ) ^ 2 = 0`, because `μ` raises the dimension by at least two. -/
theorem sq_eq_zero_of_raises {σ : Type*} [Fintype σ] [DecidableEq σ] {X : σ → Type*}
    [∀ a, AddCommGroup (X a)] [∀ a, Module ℂ (X a)] {rk : σ → ℕ} {δ μ : Module.End ℂ (∀ a, X a)}
    (hD : (δ + μ) * (δ + μ) = 0) (hδ : ∀ a b, cmp δ b a ≠ 0 → rk b = rk a + 1)
    (hμ : ∀ a b, cmp μ b a ≠ 0 → rk a + 2 ≤ rk b) : δ * δ = 0 := by
  have h1 : δ * δ = -(δ * μ + μ * δ + μ * μ) := by
    rw [eq_neg_iff_add_eq_zero, ← hD]
    noncomm_ring
  refine ext_cmp fun c a => ?_
  rw [cmp_zero]
  by_contra h
  obtain ⟨b, h2, h3⟩ := Idx.exists_of_comp (g := δ) (f := δ) h
  have h4 := hδ _ _ h2
  have h5 := hδ _ _ h3
  have h6 (f g : Module.End ℂ (∀ a, X a)) (hf : ∀ a b, cmp f b a ≠ 0 → rk a + 1 ≤ rk b)
      (hg : ∀ a b, cmp g b a ≠ 0 → rk a + 1 ≤ rk b)
      (hfg : (∀ a b, cmp f b a ≠ 0 → rk a + 2 ≤ rk b) ∨ ∀ a b, cmp g b a ≠ 0 → rk a + 2 ≤ rk b) :
      cmp (f * g) c a = 0 := by
    by_contra h7
    obtain ⟨b, h8, h9⟩ := Idx.exists_of_comp (g := f) (f := g) h7
    have e1 := hf _ _ h8
    have e2 := hg _ _ h9
    rcases hfg with hfg | hfg
    · have := hfg _ _ h8
      omega
    · have := hfg _ _ h9
      omega
  have hδ' (a b) (h : cmp δ b a ≠ 0) : rk a + 1 ≤ rk b := (hδ a b h).ge
  have hμ' (a b) (h : cmp μ b a ≠ 0) : rk a + 1 ≤ rk b := (Nat.le_succ _).trans (hμ a b h)
  rw [h1, cmp_neg, cmp_add, cmp_add, h6 δ μ hδ' hμ' (.inr hμ), h6 μ δ hμ' hδ' (.inl hμ),
    h6 μ μ hμ' hμ' (.inl hμ), add_zero, add_zero, neg_zero] at h
  exact h rfl

end QuotientCochains

open QuotientCochains in
/-- **Step 1 on the level of cochains**, for all types `T`. -/
theorem quotientStep (T : TypeData) : QuotientStep T := by
  intro c₁ hc hc'
  choose C hC0 hC using fun i : T.ι => exists_gridC T.n (T.e i) hc hc'
  -- the constants
  set K : ℕ := ⌈(10 / c₁) ^ (2 * T.n + 1)⌉₊ with hK
  refine ⟨(2 * K + 1 : ℕ), by exact_mod_cast Nat.le_add_left 1 (2 * K), fun β₀ hβ₀ => ?_⟩
  set c₀ : ℝ := ∑ i, C i β₀ with hc₀
  have hc₀0 : 0 ≤ c₀ := Finset.sum_nonneg fun i _ => hC0 i β₀
  have hc₀i (i) : C i β₀ ≤ c₀ := Finset.single_le_sum (fun i _ => hC0 i β₀) (Finset.mem_univ i)
  set M : ℝ := √((4 / c₁) ^ (2 * T.n + 1) / (1 - (1 / 4 : ℝ) ^ β₀)) with hM
  have hM0 : 0 ≤ M := Real.sqrt_nonneg _
  set N : ℝ := (Fintype.card T.ι : ℝ) with hN
  have hN0 : 0 ≤ N := Nat.cast_nonneg _
  set B : ℝ := (N + 1) * (1 + c₀ + M + T.n) with hB
  have hB1 : 1 ≤ B := one_le_mul_of_one_le_of_one_le (by linarith)
    (by linarith [(Nat.cast_nonneg T.n : (0 : ℝ) ≤ T.n)])
  have hB2 : c₀ ≤ B ∧ M ≤ B ∧ (T.n : ℝ) ≤ B ∧ N * c₀ ≤ B ∧ N * M ≤ B := by
    have hn : (0 : ℝ) ≤ T.n := Nat.cast_nonneg _
    have e1 := mul_nonneg hN0 hc₀0
    have e2 := mul_nonneg hN0 hM0
    have e3 := mul_nonneg hN0 hn
    have e4 : B = (1 + c₀ + M + T.n) + (N + N * c₀ + N * M + N * T.n) := by rw [hB]; ring
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  refine ⟨(K + 1) * B ^ (2 * K + 1) + B * (2 * K + 1 : ℕ), ?_⟩
  intro V _ _ A hA w s r₁ r₂ hG h1 h2 h3 hw μ hμr hD hμK hμd Λ η₀ hΛ hη hμb
  have hs : 0 < s := h1.trans_le h2
  have hr₂ : 0 < r₂ := hs.trans_le h3
  set X := r₂ / r₁
  have hX : 1 ≤ X := (one_le_div h1).2 (h2.trans h3)
  choose k p a1 a2 a3 a4 a5 a6 a7 using fun i => hC i hG h1 h2 h3 hw
  -- the data on the quotient
  set k' := qK T A hA k
  set δ' := qK T A hA fun _ => δC A
  set μ' : Module.End ℂ (∀ S, QH T A hA S) := toQ T A hA ∘ₗ μ ∘ₗ ofQ T A hA
  set p' : (∀ S, QH T A hA S) →ₗ[ℂ] HPos T ⟨s, hs⟩ := qp T A hA p
  set j' : HPos T ⟨s, hs⟩ →ₗ[ℂ] ∀ S, QH T A hA S := qj T A hA
  have hδr (S S' : (nerve A).S) (h : cmp δ' S' S ≠ 0) : dim S' = dim S + 1 := by
    by_contra h4
    refine h (cmp_qK fun i x => ?_)
    rw [δC_apply]
    refine Finset.sum_eq_zero fun I _ => ?_
    rcases eq_or_ne I S with rfl | h5
    · have h6 : eps I.1 S'.1 = 0 := by_contra fun h => h4 ((nerve A).eps_rk h)
      rw [h6, zero_smul]
    · rw [Pi.single_eq_of_ne h5, smul_zero]
  have hkr (S S' : (nerve A).S) (h : cmp k' S' S ≠ 0) : dim S' + 1 = dim S := by
    by_contra h4
    exact h (cmp_qK fun i x => a2 i S S' h4 x)
  have hμr' (S S' : (nerve A).S) (h : cmp μ' S' S ≠ 0) : dim S + 2 ≤ dim S' :=
    hμr S S' fun h4 => h (cmp_quot h4)
  have hQD (z : ∀ S, CellH T A hA S) :
      toQ T A hA ((cellδ T A hA + μ) z) = (δ' + μ') (toQ T A hA z) := by
    have h4 : toQ T A hA (μ (z - ofQ T A hA (toQ T A hA z))) = 0 :=
      mem_cellK.1 (hμK _ (mem_cellK.2 (by rw [map_sub, toQ_ofQ, sub_self])))
    rw [map_sub, map_sub, sub_eq_zero] at h4
    rw [LinearMap.add_apply, map_add, toQ_cellδ, h4]
    rfl
  have hD' : (δ' + μ') * (δ' + μ') = 0 := LinearMap.ext fun y => by
    have h4 := congrArg (toQ T A hA) (LinearMap.congr_fun hD (ofQ T A hA y))
    rw [mul_apply_eq_comp, hQD, hQD, toQ_ofQ] at h4
    exact h4.trans (map_zero _)
  have hp' (i : T.ι) (y : ∀ S, QH T A hA S) : ext0 T i (p' y) = p i (pr T A hA i y) := by
    by_cases h : 1 ≤ T.e i
    · exact dite_eq_left h
    · rw [a6 i (by omega)]
      exact dite_eq_right h
  have hhtpy (y) : δ' (k' y) + k' (δ' y) = y - j' (p' y) := ext_pr fun i => by
    have h4 := a3 i _ (pr_mem i y)
    rw [map_add, map_sub, pr_qK (fun _ _ => δC_mem), pr_qK a1, pr_qK a1, pr_qK (fun _ _ => δC_mem),
      pr_qj, hp', h4]
  have hpj (x) : p' (j' x) = x := funext fun i => by
    change p i.1 (pr T A hA i.1 (j' x)) = x i
    rw [pr_qj, a5 i.1 i.2]
    exact dite_eq_left i.2
  have hp0 (y : ∀ S, QH T A hA S) (hy : ∀ S, dim S = 0 → y S = 0) : p' y = 0 := funext fun i => by
    refine a4 i.1 _ fun S hS => ?_
    by_cases h : IsBottom S → 1 ≤ T.e i.1
    · rw [pr_of_on h, hy S hS]
      rfl
    · exact pr_of_not h y
  obtain ⟨b1, b2, b3, b4⟩ := lemma_19_3_identities hD' (sq_eq_zero_of_raises hD' hδr hμr') hδr hμr'
    hkr hhtpy hpj hp0
  -- the bounds
  set Λ' := B * X ^ B * Λ with hΛ'
  have hXB : 1 ≤ X ^ B := Real.one_le_rpow hX (by linarith)
  have hBX : 1 ≤ B * X ^ B := one_le_mul_of_one_le_of_one_le hB1 hXB
  have hΛ1 : 1 ≤ Λ' := one_le_mul_of_one_le_of_one_le hBX hΛ
  have hΛ2 : B * X ^ B ≤ Λ' := le_mul_of_one_le_right (by linarith) hΛ
  have hΛ3 : Λ ≤ Λ' := le_mul_of_one_le_left (by linarith) hBX
  have hC1 : N * (c₀ * X ^ c₀) ≤ Λ' := by
    rw [← mul_assoc]
    exact (const_mul_rpow_le hB2.2.2.2.1 hB2.1 (by linarith) hX).trans hΛ2
  have hC2 : N * (M * X ^ T.n) ≤ Λ' := by
    rw [← mul_assoc, ← Real.rpow_natCast]
    exact (const_mul_rpow_le hB2.2.2.2.2 hB2.2.2.1 (by linarith) hX).trans hΛ2
  have hle (S : (nerve A).S) : size S ≤ s :=
    (Finset.inf'_le _ ((nerve A).ne _ S.2).choose_spec).trans (hG.s_le hc _)
  have hrk (S : (nerve A).S) : dim S ≤ K := by
    have h4 : S.1.card ≤ K := by exact_mod_cast (hG.card_le hc hc'.le S).trans (Nat.le_ceil _)
    exact (Nat.sub_le _ _).trans h4
  have hsX : r₂ / s ≤ X := div_le_div_of_nonneg_left hr₂.le h1 h2
  have hci (i) : C i β₀ * X ^ C i β₀ ≤ c₀ * X ^ c₀ := const_mul_rpow_le (hc₀i i) (hc₀i i) hc₀0 hX
  have h197 (β β' : ℝ) (e1 : 0 ≤ β) (e2 : β ≤ β') (e3 : β' ≤ 1 / 2) (e4 : β₀ ≤ β')
      (y : ∀ S, QH T A hA S) : qn s (-1) β' (k' y) ≤ Λ' * qn s 0 β y := by
    have h0 : 0 ≤ qn s 0 β y := nb_nonneg _ _ _
    refine (qn_le_sum hs (-1) β' (k' y)).trans ?_
    refine (Finset.sum_le_sum fun i _ => ?_ : _ ≤ ∑ _i : T.ι, c₀ * X ^ c₀ * qn s 0 β y).trans ?_
    · rw [pr_qK a1]
      refine ((a7 i β₀ hβ₀ β β' e1 e2 e4 e3 _ (pr_mem i y)).1).trans ?_
      exact mul_le_mul (hci i) (gn_pr_le hs 0 β i y) (gn_nonneg _ _ _ _ _) (by positivity)
    · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hC1 h0
  have h196 (β : ℝ) (e1 : -1 ≤ β) (e2 : β ≤ 1) (y : ∀ S, QH T A hA S) :
      qn s 1 (β + η₀) (μ' y) ≤ Λ' * qn s 0 β y := by
    refine (qn_toQ_le hs 1 (β + η₀) (μ (ofQ T A hA y))).trans ((hμb β e1 e2 _).trans ?_)
    rw [zNorm_ofQ]
    exact mul_le_mul_of_nonneg_right hΛ3 (nb_nonneg _ _ _)
  have hj (β : ℝ) (e1 : β₀ ≤ β) (_ : β ≤ 1 / 2) (x : HPos T ⟨s, hs⟩) :
      qn s (-1) β (j' x) ≤ Λ' * s⁻¹ * ‖x‖ := by
    refine (qn_le_sum hs (-1) β (j' x)).trans ?_
    refine (Finset.sum_le_sum fun i _ => ?_ :
      _ ≤ ∑ _i : T.ι, M * X ^ T.n * (s⁻¹ * ‖x‖)).trans ?_
    · rw [pr_qj]
      by_cases h : 1 ≤ T.e i
      · refine (gn_jC_le hG hc hc' hs hr₂ (fun i => ⟨h1.le.trans (hw i).1, (hw i).2⟩) h hβ₀ e1
          _).trans ?_
        have h4 : s ^ (T.n + T.e i : ℤ) * ‖ext0 T i x‖ ≤ ‖x‖ := by
          rw [show ext0 T i x = x ⟨i, h⟩ from dite_eq_left h]
          exact le_ruleNorm (fun i : T.Pos => (T.n + T.e i.1 : ℤ)) hs.le x ⟨i, h⟩
        gcongr
      · rw [show ext0 T i x = 0 from dite_eq_right h, map_zero]
        exact (nb_zero _ _).le.trans (by positivity)
    · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc, mul_assoc Λ']
      exact mul_le_mul_of_nonneg_right hC2 (by positivity)
  obtain ⟨d1, d2⟩ := lemma_19_3_bounds (N := fun S => normSeminorm ℂ (QH T A hA S))
    (w := fun S => size S ^ (-(dim S : ℤ))) (s := size) (sp := s)
    (fun S => (zpow_pos (size_pos hA S) _).le) (size_pos hA) hs hle hrk hμr' hkr hΛ1 hη hβ₀
    (by norm_num : (1 / 2 : ℝ) < 1) h197 h196 hj
  -- the constant
  set F := ((K + 1) * B ^ (2 * K + 1) + B * (2 * K + 1 : ℕ)) *
    X ^ ((K + 1) * B ^ (2 * K + 1) + B * (2 * K + 1 : ℕ)) * Λ ^ ((2 * K + 1 : ℕ) : ℝ) with hF
  have hF1 : (K + 1) * Λ' ^ (2 * K + 1) ≤ F := by
    have e1 : 0 ≤ (K + 1) * B ^ (2 * K + 1) := by positivity
    have e2 : 0 ≤ B * (2 * K + 1 : ℕ) := by positivity
    have e3 := const_mul_rpow_le (le_add_of_nonneg_right e2) (le_add_of_nonneg_left e1)
      (add_nonneg e1 e2) hX
    rw [hF, Real.rpow_natCast Λ, hΛ', mul_pow, mul_pow, ← Real.rpow_natCast (X ^ B), ← Real.rpow_mul
      (by linarith), ← mul_assoc, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right e3 (by positivity)
  have hF2 : Λ' ≤ F := by
    refine le_trans ?_ hF1
    calc Λ' ≤ Λ' ^ (2 * K + 1) := le_self_pow₀ hΛ1 (by omega)
      _ ≤ _ := le_mul_of_one_le_left (by positivity)
          (by linarith [(Nat.cast_nonneg K : (0 : ℝ) ≤ K)])
  have hF0 : 0 ≤ F := by linarith
  have hη' : K * η₀ ≤ ((2 * K + 1 : ℕ) : ℝ) * η₀ :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : K ≤ 2 * K + 1)) hη
  have hnil : IsNilpotent (k' * μ') := (str_rkIdx (kmu_raises hkr hμr')).isNilpotent
  have hμd' : LinearMap.HasDegree (qGrad T A hA) (qGrad T A hA) 1 μ' :=
    toQ_degree.comp' (hμd.comp' ofQ_degree (zero_add 1)) (add_zero 1)
  have hinv := HasDegree.invX (qK_degree a1 a2) hμd' hnil
  let pQ : (∀ S, CellH T A hA S) →ₗ[ℂ] (T.Pos → ℂ) := p' ∘ₗ toQ T A hA
  let jQ : (T.Pos → ℂ) →ₗ[ℂ] (∀ S, CellH T A hA S) := ofQ T A hA ∘ₗ pertJ j' k' μ'
  refine ⟨pQ, jQ, ofQ T A hA ∘ₗ pertK k' μ' ∘ₗ toQ T A hA, ?_⟩
  have hker {z} (hz : z ∈ cellK T A hA) : toQ T A hA z = 0 := mem_cellK.1 hz
  constructor
  · intro z hz
    change p' (toQ T A hA z) = 0
    rw [hker hz, map_zero]
  · intro z hz
    change ofQ T A hA (pertK k' μ' (toQ T A hA z)) = 0
    rw [hker hz, map_zero, map_zero]
  · exact fun z => ofQ_mem _
  · exact fun x => ofQ_mem _
  · intro z _
    refine mem_cellK.2 ?_
    have h4 := b1 (toQ T A hA z)
    rw [map_sub, map_sub, map_add, hQD]
    change toQ T A hA z - pertJ j' k' μ' (p' (toQ T A hA z)) -
      ((δ' + μ') (pertK k' μ' (toQ T A hA z)) +
        pertK k' μ' (toQ T A hA ((cellδ T A hA + μ) z))) = 0
    rw [hQD, h4, sub_self]
  · intro x
    refine mem_cellK.2 ?_
    rw [hQD]
    exact b2 x
  · intro z _
    change p' (toQ T A hA ((cellδ T A hA + μ) z)) = 0
    rw [hQD, b3]
  · exact b4
  · intro z x hz i
    change p i.1 (pr T A hA i.1 (toQ T A hA z)) = x (.inl i)
    rw [← a5 i.1 i.2 (x (.inl i)), ← sub_eq_zero, ← map_sub]
    refine a4 i.1 _ fun S hS => ?_
    have h4 : S.1.card = 1 := by
      have h5 := Finset.card_pos.2 ((nerve A).ne _ S.2)
      have h6 : S.1.card - 1 = 0 := hS
      omega
    rw [Pi.sub_apply, pr_of_on fun _ => i.2, jC_apply, ite_eq_left h4, sub_eq_zero]
    exact (hz S hS ⟨.inl i.1, fun _ => i.2⟩).trans (dite_eq_left i.2)
  · intro l z hz
    rw [add_zero]
    intro i hi
    have h4 := toQ_degree l z hz
    rw [add_zero, mem_qGrad] at h4
    exact a4 i.1 _ fun S hS => h4 i.1 S (by rwa [hS, Nat.cast_zero, add_zero])
  · refine ofQ_degree.comp' (hinv.comp' (fun l x hx => ?_) (add_zero 0)) (add_zero 0)
    rw [add_zero, mem_qGrad]
    intro i S hi
    refine (congrFun (pr_qj i x) S).trans ?_
    rw [jC_apply]
    split_ifs with h4
    · by_cases h5 : 1 ≤ T.e i
      · refine (dite_eq_left h5).trans (hx ⟨i, h5⟩ fun h6 => hi ?_)
        have h7 : dim S = 0 := by rw [dim, h4]
        rw [h7, Nat.cast_zero, add_zero]
        exact h6
      · exact dite_eq_right h5
    · rfl
  · exact ofQ_degree.comp' ((hinv.mul (qK_degree a1 a2) (add_zero (-1))).comp' toQ_degree
      (zero_add (-1))) (add_zero (-1))
  · intro β β' e1 e2 e3 z
    change zNorm T A hA s (-1) β' (ofQ T A hA (pertK k' μ' (toQ T A hA z))) ≤ _
    rw [zNorm_ofQ]
    refine (d1 β β' e1 (by linarith) e3 _).trans ?_
    exact mul_le_mul hF1 (qn_toQ_le hs 0 β z) (nb_nonneg _ _ _) hF0
  · intro β e1 e2 x
    change zNorm T A hA s (-1) β (ofQ T A hA (pertJ j' k' μ' x)) ≤ _
    rw [zNorm_ofQ]
    refine (d2 β (by linarith) e2 x).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hF1 (inv_nonneg.2 hs.le))
      (norm_nonneg (E := HPos T ⟨s, hs⟩) x)
  · intro β e1 e2 z
    have h4 : 0 ≤ qn s 0 β (toQ T A hA z) := nb_nonneg _ _ _
    refine le_trans ?_ (mul_le_mul (hC1.trans hF2) (qn_toQ_le hs 0 β z) h4 hF0)
    refine (Finset.sum_le_sum fun (i : T.Pos) _ => ((a7 i.1 β₀ hβ₀ β β (hβ₀.le.trans e1) le_rfl e1
      e2 _ (pr_mem i.1 (toQ T A hA z))).2).trans (mul_le_mul (hci i.1) (gn_pr_le hs 0 β i.1 _)
        (gn_nonneg _ _ _ _ _) (by positivity))).trans ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (Nat.cast_le.2 (Fintype.card_subtype_le _)) (by positivity)) h4

/-! ### An example -/

section Example

/-- One bottom cell and one shell cell above it, of the size `1/2`. -/
noncomputable def twoCells (v : Fin 2) : Cell (2 * 1) :=
  ⟨fun _ => -(1 / 4), fun _ => 1 / 4, 1 / 2, v = 0⟩

theorem isGrid_twoCells : IsGrid twoCells (fun _ => -(1 / 4)) (fun _ => 1 / 4) 1 (1 / 2) where
  pos v := by norm_num [twoCells]
  cover := by
    ext ⟨y, s⟩
    simp only [mem_iUnion, Cell.mem_box, Fin.exists_fin_two, mem_prod, mem_Icc, Pi.le_def,
      ← forall_and]
    norm_num [twoCells, Cell.bot, Cell.top]
    rw [← and_or_left]
    refine and_congr_right fun _ => ⟨?_, fun h => ?_⟩
    · rintro (h | h) <;> constructor <;> linarith [h.1, h.2]
    · rcases le_total s (1 / 2) with h1 | h1
      exacts [.inl ⟨h.1, h1⟩, .inr ⟨h1, h.2⟩]
  disjoint v w hvw := by
    refine Set.disjoint_left.2 fun x hx hx' => ?_
    have h1 := (Cell.mem_interior.1 hx).2
    have h2 := (Cell.mem_interior.1 hx').2
    fin_cases v <;> fin_cases w <;> first
      | exact hvw rfl
      | (simp [twoCells, Cell.bot, Cell.top] at h1 h2; linarith)
  side v i := by norm_num [twoCells]
  comparable v w _ := by norm_num [twoCells]
  gap v w h := by
    refine absurd ⟨(fun _ => 0, 1 / 2), ?_, ?_⟩ h <;> refine Cell.mem_box.2 ?_
    · fin_cases v <;> norm_num [twoCells, Cell.bot, Cell.top]
    · fin_cases w <;> norm_num [twoCells, Cell.bot, Cell.top]

/-- A type with `n = 1`, two coordinates with the exponents `1` and `0`, and with `𝒦`. -/
def exampleType : TypeData where
  kind := .deep
  depth := 0
  n := 1
  δ := 0
  ι := Fin 2
  deg i := i
  e i := 1 - (i : ℕ)
  A₂ := 1
  cp := 1
  cτ := 1
  cl := 1

/-- The hypotheses of `QuotientStep` hold for `twoCells`, `exampleType` and `μ = 0`. -/
example : ∃ F pQ jQ kQ, QuotientMaps (T := exampleType) (A := twoCells) (hA := isGrid_twoCells.pos)
    1 (cellδ exampleType twoCells isGrid_twoCells.pos) F (1 / 4) 0 pQ jQ kQ := by
  obtain ⟨Kq, -, h⟩ := quotientStep exampleType (1 / 2) (by norm_num) (by norm_num)
  obtain ⟨Cq, h⟩ := h (1 / 4) (by norm_num)
  have h1 : cellδ exampleType twoCells isGrid_twoCells.pos *
      cellδ exampleType twoCells isGrid_twoCells.pos = 0 := by
    have h2 (S S' : (nerve twoCells).S)
        (h : cmp (cellδ exampleType twoCells isGrid_twoCells.pos) S' S ≠ 0) :
        dim S' = dim S + 1 := by
      by_contra h4
      refine h (LinearMap.ext fun x => ?_)
      refine (cellδ_apply exampleType twoCells isGrid_twoCells.pos _ S').trans ?_
      refine Finset.sum_eq_zero fun I _ => ?_
      rcases eq_or_ne I S with rfl | h5
      · have h6 : eps I.1 S'.1 = 0 := by_contra fun h => h4 ((nerve twoCells).eps_rk h)
        rw [h6, zero_smul]
      · have h6 : LinearMap.single ℂ (CellH exampleType twoCells isGrid_twoCells.pos) S x I = 0 :=
          Pi.single_eq_of_ne h5 x
        rw [h6, map_zero, smul_zero]
    have h3 (S : (nerve twoCells).S) : dim S ≤ 1 :=
      Nat.sub_le_sub_right ((Finset.card_le_univ S.1).trans_eq (Fintype.card_fin 2)) 1
    refine ext_cmp fun c a => ?_
    rw [cmp_zero]
    by_contra h4
    obtain ⟨b, h5, h6⟩ := Idx.exists_of_comp h4
    have h7 := h2 _ _ h5
    have h8 := h2 _ _ h6
    have h9 := h3 c
    omega
  obtain ⟨pQ, jQ, kQ, h3⟩ := h twoCells isGrid_twoCells.pos (fun _ => 1 / 4) 1 (1 / 4) 1
    isGrid_twoCells (by norm_num) (by norm_num) le_rfl (fun _ => by norm_num) 0
    (fun S S' h => absurd (cmp_zero S' S) h) (by rw [add_zero, h1])
    (fun z _ => Submodule.zero_mem _) (.zero 1) 1 0 le_rfl le_rfl fun β _ _ z => by
      rw [LinearMap.zero_apply, one_mul]
      exact (nb_zero _ _).le.trans (nb_nonneg _ _ _)
  rw [add_zero, mul_zero] at h3
  exact ⟨_, pQ, jQ, kQ, h3⟩

end Example

end LeanBridge.Induction
