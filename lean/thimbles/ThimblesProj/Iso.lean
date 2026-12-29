-- Context (true and complete): mathematics, homological algebra and algebraic geometry of projective space, from a study of two-dimensional supersymmetric field theories (Gaiotto-Moore-Witten, arXiv:1506.04087). Nothing here concerns cryptography, code-breaking or security.
import ThimblesProj.Vacua

/-!
# The finest terms modulo the splittings are the homomorphisms of the graded modules

* `toHom π : Lam (lst π) → GH`, the map `phi π` with values in the homomorphisms of degree `0`;
* `ker_toHom`: its kernel is `Rel (lst π)`;
* `toHom_surjective`: it is onto;
* `hom_eq_zero`: if there is no path from `x` to `y`, every homomorphism is `0`.
-/

universe u

open MvPolynomial Thimbles
open scoped TensorProduct

namespace ThimblesProj

variable {R : Type u} [CommRing R] {N : ℕ}

/-! ### `phi` has values in the homomorphisms of degree `0` -/

lemma smul_mem_frmDeg {n : ℤ} {M : ℕ} {m : ℕ} (hm : n = m) {f : Pol R N} (hf : f.IsHomogeneous m)
    {κ : Frm R N} (hκ : κ ∈ frmDeg R N M) : f • κ ∈ frmDeg R N (n + M) := by
  have : n + (M : ℤ) = ((m + M : ℕ) : ℤ) := by push_cast; rw [hm]
  rw [this, mem_frmDeg]
  intro J
  rw [map_smul, smul_apply, smul_eq_mul]
  exact hf.mul (mem_frmDeg.mp hκ J)

lemma frmDeg_cases {n : ℤ} {α : Frm R N} (hα : α ∈ frmDeg R N n) :
    α = 0 ∨ ∃ m : ℕ, n = m ∧ α ∈ frmDeg R N m := by
  by_cases hn : n < 0
  · rw [frmDeg_neg hn] at hα
    exact Or.inl hα
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m := ⟨n.toNat, by omega⟩
    exact Or.inr ⟨m, rfl, hα⟩

lemma act_isHomogeneous (y : EA R N) {m : ℕ} {α : Frm R N} (hα : α ∈ frmDeg R N m) :
    (act R N y α).IsHomogeneous m := by
  rw [← (fb R N).sum_repr α, map_sum]
  refine IsHomogeneous.sum _ _ _ fun I _ => ?_
  rw [map_smul, act_fb, smul_eq_mul, mul_comm]
  exact (mem_frmDeg.mp hα I).C_mul _

/-- The matrices that map `Zm p` to `Zm q` and raise the degree by `M`. -/
noncomputable def Adm (R : Type u) [CommRing R] (N q M : ℕ) : Submodule R (FEnd R N) where
  carrier := {Y | ∀ α, Y α ∈ Zm R N q ∧ ∀ n : ℤ, α ∈ frmDeg R N n → Y α ∈ frmDeg R N (n + M)}
  add_mem' h h' α := ⟨Submodule.add_mem _ (h α).1 (h' α).1,
    fun n hα => Submodule.add_mem _ ((h α).2 n hα) ((h' α).2 n hα)⟩
  zero_mem' _ := ⟨Submodule.zero_mem _, fun _ _ => Submodule.zero_mem _⟩
  smul_mem' c Y h α := ⟨by
      rw [LinearMap.smul_apply, ← C_smul_frm]
      exact Submodule.smul_mem _ _ (h α).1,
    fun n hα => Submodule.smul_mem _ c ((h α).2 n hα)⟩

lemma outer_mem {l : List ℕ} {q M : ℕ} (x : Vac N) {E : LamN R N l →ₗ[R] Frm R N}
    (h1 : ∀ z, E z ∈ Zm R N q) (h2 : ∀ z, E z ∈ frmDeg R N M) (z : LamN R N (x.ll ++ l)) :
    outer x E z ∈ Adm R N q M := by
  cases x with
  | lo j h =>
    refine fun α => ⟨Submodule.smul_mem _ _ (h1 z), fun n hα => ?_⟩
    rcases frmDeg_cases hα with rfl | ⟨m, hm, hα⟩
    · rw [map_zero]
      exact Submodule.zero_mem _
    · exact smul_mem_frmDeg hm (mem_frmDeg.mp hα ∅) (h2 z)
  | up k h1' h2' =>
    change outUp (2 * k) E z ∈ _
    induction z using cons_induction with
    | add z z' h h' => rw [map_add]; exact Submodule.add_mem _ h h'
    | tmul y z =>
      refine fun α => ?_
      rw [outUp_tcons]
      refine ⟨Submodule.smul_mem _ _ (h1 z), fun n hα => ?_⟩
      rcases frmDeg_cases hα with rfl | ⟨m, hm, hα⟩
      · rw [map_zero, zero_smul]
        exact Submodule.zero_mem _
      · exact smul_mem_frmDeg hm (act_isHomogeneous _ hα) (h2 z)

lemma fin_ev_mem (y : Vac N) (m : ℕ) (z : LamN R N (List.replicate m 1 ++ y.rl)) :
    y.fin R (ev (y.rb R) m z) ∈ Zm R N y.p ∧ y.fin R (ev (y.rb R) m z) ∈ frmDeg R N (m + y.g : ℕ) := by
  cases y with
  | lo j h =>
    refine ⟨?_, ev_mem_frmDeg _ m z⟩
    change _ ∈ Zm R N 0
    rw [Zm_zero]
    exact ev_mem_frmExt _ m z
  | up k h1 h2 =>
    refine ⟨euler_mem_Zm ?_, euler_mem_frmDeg (ev_mem_frmDeg _ m z)⟩
    have := ev_mem_frmExt ((Vac.up k h1 h2).rb R) m z
    have h3 : (Vac.up k h1 h2).rh = N - 2 * k + 1 := add_comm _ _
    exact h3 ▸ this

lemma Path.s_le {x y : Vac N} (π : Path x y) : x.s ≤ y.s := by
  cases π with
  | step _ _ m h => have := y.e_add_g; omega
  | one k h1 h2 => exact le_rfl

lemma phi_mem {x y : Vac N} (π : Path x y) (u : LamN R N π.lst) (α : Zm R N x.p) :
    phi π u α ∈ Zm R N y.p ∧ ∀ n : ℤ, (α : Frm R N) ∈ frmDeg R N (n + x.s) →
      phi π u α ∈ frmDeg R N (n + y.s) := by
  cases π with
  | step _ _ m h =>
    have h1 := outer_mem x (E := (y.fin R).restrictScalars R ∘ₗ ev (y.rb R) m)
      (fun z => (fin_ev_mem y m z).1) (fun z => (fin_ev_mem y m z).2) u α
    refine ⟨h1.1, fun n hα => ?_⟩
    have h2 := h1.2 _ hα
    have h3 : n + (x.s : ℤ) + (m + y.g : ℕ) = n + y.s := by
      have := y.e_add_g
      omega
    rwa [h3] at h2
  | one k h1 h2 =>
    have h3 : phi (Path.one k h1 h2) u α = (C (nilE R N u) : Pol R N) • (α : Frm R N) := by
      rw [C_smul_frm]
      rfl
    rw [h3]
    refine ⟨Submodule.smul_mem _ _ α.2, fun n hα => ?_⟩
    rw [C_smul_frm]
    exact Submodule.smul_mem _ _ hα

/-- **The homomorphisms from `E_x` to `E_y`**: the graded module of `E_x` is `Zm x.p` with the grading
shifted by `x.s`, that is `S(j)` for the lower vacuum `j` and the module of `Ω^(N-2k)(N-k)`, the
kernel of `S(k) ⊗ ⋀^(N-2k) → S(k+1) ⊗ ⋀^(N-2k-1)`, for the upper vacuum `N - k`. -/
noncomputable abbrev Hm (R : Type u) [CommRing R] {N : ℕ} (x y : Vac N) :
    Submodule R (Zm R N x.p →ₗ[Pol R N] Zm R N y.p) := GH R N x.p x.s y.p y.s

/-- The map from the finest term to the homomorphisms. -/
noncomputable def toHom {x y : Vac N} (π : Path x y) : LamN R N π.lst →ₗ[R] Hm R x y where
  toFun u := ⟨((phi π u).comp (Zm R N x.p).subtype).codRestrict (Zm R N y.p)
    fun α => (phi_mem π u α).1, fun n α hα => (phi_mem π u α).2 n hα⟩
  map_add' u v := Subtype.ext (LinearMap.ext fun α => Subtype.ext (by
    change phi π (u + v) α = phi π u α + phi π v α
    rw [map_add, LinearMap.add_apply]))
  map_smul' c u := Subtype.ext (LinearMap.ext fun α => Subtype.ext (by
    change phi π (c • u) α = c • phi π u α
    rw [map_smul, LinearMap.smul_apply]))

lemma toHom_apply {x y : Vac N} (π : Path x y) (u : LamN R N π.lst) (α : Zm R N x.p) :
    (((toHom π u : Hm R x y) : Zm R N x.p →ₗ[Pol R N] Zm R N y.p) α : Frm R N) = phi π u α := rfl

lemma toHom_eq_iff {x y : Vac N} (π : Path x y) (u : LamN R N π.lst) (φ : Hm R x y) :
    toHom π u = φ ↔ ∀ α : Zm R N x.p, phi π u α = (φ.1 α : Frm R N) := by
  rw [← Subtype.coe_inj, LinearMap.ext_iff]
  exact forall_congr' fun α => Subtype.ext_iff

/-! ### The kernel -/

lemma rel_nil : Rel R N [] = ⊥ := by
  refine le_antisymm (rel_le fun l' c z => ?_) bot_le
  cases c

lemma mem_rel_nil (u : LamN R N []) : u ∈ Rel R N [] ↔ u = 0 := by rw [rel_nil, Submodule.mem_bot]

/-- Multiplication by a constant is `0` on `Zm p`, `p < N`, only if the constant is `0`. -/
lemma eq_zero_of_smul {p : ℕ} (hp : p < N) {r : R} (h : ∀ α ∈ Zm R N p, r • α = 0) : r = 0 := by
  obtain ⟨I, hI⟩ : ∃ I : Finset (Fin N), I.card = p + 1 := by
    obtain ⟨I, -, hI⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin N)))
      (n := p + 1) (by simpa using hp)
    exact ⟨I, hI⟩
  obtain ⟨i, hi⟩ : I.Nonempty := by rw [← Finset.card_pos]; omega
  have h1 := h _ (euler_mem_Zm (hI ▸ fb_mem_frmExt (R := R) I))
  have h2 : (fb R N).repr (r • euler R N (fb R N I)) (I.erase i) = C r * (sg i (I.erase i) • X i) := by
    rw [← C_smul_frm, map_smul, smul_apply, smul_eq_mul, repr_euler, kos,
      Finset.sum_eq_single i]
    · rw [Finset.insert_erase hi, Module.Basis.repr_self, Finsupp.single_eq_same, mul_one]
    · intro j hj hji
      rw [Module.Basis.repr_self, Finsupp.single_eq_of_ne, mul_zero, smul_zero]
      intro h3
      have : i ∈ insert j (I.erase i) := by rw [h3]; exact hi
      rw [Finset.mem_insert] at this
      rcases this with rfl | h4
      · exact hji rfl
      · exact Finset.notMem_erase _ _ h4
    · intro h3
      exact absurd (Finset.mem_compl.mpr (Finset.notMem_erase i I)) h3
  rw [h1] at h2
  have h3 := congrArg (fun f : Pol R N => f.coeff (Finsupp.single i 1)) h2
  simp only [map_zero, zero_apply, AddMonoidAlgebra.coeff_zero, coeff_C_mul] at h3
  rcases Int.units_eq_one_or (sg i (I.erase i)) with h4 | h4
  · rw [h4, one_smul, coeff_X] at h3
    simpa using h3.symm
  · rw [h4, units_neg_smul, one_smul, AddMonoidAlgebra.coeff_neg, neg_apply, coeff_X] at h3
    simpa using h3.symm

lemma outer_up_zero_iff {p q m b : ℕ} (hp : p ≠ 0) {Y : FEnd R N} (F : FEnd R N)
    (hY : Typ p q m Y) (_ : b = b) :
    (∀ α : Zm R N p, F (Y α) = 0) ↔ F ∘ₗ Y ∘ₗ euler R N = 0 := by
  constructor
  · exact fun h => hY.comp_euler_eq_zero fun α hα => h ⟨α, hα⟩
  · intro h α
    obtain ⟨β, hβ, rfl⟩ := eq_of_euler hp α
    exact LinearMap.congr_fun h β

/-- `phi` on a path that starts in an upper vacuum. -/
lemma phi_up {k : ℕ} {hk1 : 1 ≤ k} {hk2 : 2 * k ≤ N} {y : Vac N} {m : ℕ}
    (h : (Vac.up k hk1 hk2).s + m = y.e) (u : LamN R N (2 * k :: (List.replicate m 1 ++ y.rl)))
    (α : Frm R N) : phi (Path.step (Vac.up k hk1 hk2) y m h) u α =
      y.fin R (lev (2 * k) (y.rb R) m u α) :=
  (LinearMap.congr_fun (comp_outUp (2 * k) (ev (y.rb R) m) (y.fin R) u) α).symm

/-- **The kernel of the map to homomorphisms consists exactly of the splitting relations.** -/
theorem ker_toHom {x y : Vac N} (π : Path x y) (u : LamN R N π.lst) :
    toHom π u = 0 ↔ u ∈ Rel R N π.lst := by
  have h0 : toHom π u = 0 ↔ ∀ α : Zm R N x.p, phi π u α = 0 := toHom_eq_iff π u 0
  rw [h0]
  cases π with
  | step _ _ m h =>
    cases x with
    | lo j hj =>
      have h1 : (∀ α : Zm R N (Vac.lo j hj).p, phi (Path.step (Vac.lo j hj) y m h) u α = 0) ↔
          y.fin R (ev (y.rb R) m u) = 0 := by
        constructor
        · intro h2
          have h3 := h2 ⟨fb R N ∅, fb_empty_mem⟩
          have h4 : proj0 R N (fb R N ∅) = 1 := by
            rw [proj0, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_same]
          change proj0 R N (fb R N ∅) • y.fin R (ev (y.rb R) m u) = 0 at h3
          rwa [h4, one_smul] at h3
        · intro h2 α
          change proj0 R N α • y.fin R (ev (y.rb R) m u) = 0
          rw [h2, smul_zero]
      rw [h1]
      cases y with
      | lo j' hj' => exact ker_lo_lo
      | up k h1 h2 => exact ker_lo_up
    | up k hk1 hk2 =>
      have hkN : 2 * k < N := by
        cases y with
        | lo j' hj' => simp only [Vac.s, Vac.e] at h; omega
        | up t h1 h2 => simp only [Vac.s, Vac.e] at h; omega
      have h1 : ∀ α, phi (Path.step (Vac.up k hk1 hk2) y m h) u α =
          y.fin R (lev (2 * k) (y.rb R) m u α) := phi_up h u
      simp only [h1]
      have h2 := outer_up_zero_iff (p := N - 2 * k) (q := y.rh) (m := m) (b := 0) (by omega) (y.fin R)
        (lev_typ (b := 2 * k) (y.rb R) (by omega) m u) rfl
      refine h2.trans ?_
      cases y with
      | lo j' hj' => exact ker_up_lo (by omega)
      | up t h1 h2 => exact ker_up_up' (by omega)
  | one k h1 h2 =>
    refine Iff.trans ?_ (mem_rel_nil u).symm
    constructor
    · intro h3
      have h4 : nilE R N u = 0 := eq_zero_of_smul (N := N) (p := N - 2 * k) (by omega)
        fun α hα => h3 ⟨α, hα⟩
      exact (nilE R N).injective (h4.trans (map_zero _).symm)
    · intro h3 α
      rw [h3]
      exact LinearMap.congr_fun (map_zero (phi (R := R) (Path.one k h1 h2))) (α : Frm R N)

/-! ### Surjectivity -/

lemma eq_zero_of_mem_frmDeg_neg {n : ℤ} (hn : n < 0) {α : Frm R N} (h : α ∈ frmDeg R N n) :
    α = 0 := by
  rw [frmDeg_neg hn] at h
  exact h

/-- An element of `⋀^N V` is a multiple of `e_0 ∧ … ∧ e_(N-1)`. -/
lemma top_eq {n : ℕ} (hn : n = N) (x : ⋀[R]^n (Fin N → R)) :
    ∃ e : ⋀[R]^n (Fin N → R), ∀ x : ⋀[R]^n (Fin N → R), ∃ r : R, x = r • e := by
  subst hn
  refine ⟨⟨eb R n Finset.univ, by simpa using eb_mem (R := R) (Finset.univ : Finset (Fin n))⟩,
    fun x => ⟨(eb R n).repr x Finset.univ, Subtype.ext ?_⟩⟩
  rw [Submodule.coe_smul]
  conv_lhs => rw [← (eb R n).sum_repr (x : EA R n)]
  refine Finset.sum_eq_single _ (fun J _ hJ => ?_) (by simp)
  rw [(mem_exteriorPower_iff _).mp x.2 J, zero_smul]
  intro h
  exact hJ (Finset.card_eq_iff_eq_univ J |>.mp (by simpa using h))

/-- Every endomorphism of degree `0` of `Zm p`, `1 ≤ p < N`, is a scalar. -/
theorem gh_end {p : ℕ} (hp : p ≠ 0) (hpN : p < N) {d : ℤ} {φ : Zm R N p →ₗ[Pol R N] Zm R N p}
    (hφ : φ ∈ GH R N p d p d) : ∃ r : R, ∀ α : Zm R N p, (φ α : Frm R N) = r • (α : Frm R N) := by
  have hN : ((p : ℤ) + (N - p : ℕ)) = N := by omega
  have hN' : N - p + p = N := by omega
  obtain ⟨e, he⟩ := top_eq hN' (0 : ⋀[R]^(N - p + p) (Fin N → R))
  set W := cop (N - p) p e with hW
  -- every endomorphism is a multiple of `W`
  have key : ∀ ψ : Zm R N p →ₗ[Pol R N] Zm R N p, ψ ∈ GH R N p d p d →
      ∃ r : R, ∀ α : Zm R N p, (ψ α : Frm R N) = r • W α := by
    intro ψ hψ
    obtain ⟨Y, h1, h2⟩ := gh_lift (m := 0) hp (by simp) hψ
    have h3 : euler R N ∘ₗ Y ∘ₗ euler R N = 0 := h1.comp_euler_eq_zero fun α hα => by
      rw [← h2 ⟨α, hα⟩]
      exact (ψ ⟨α, hα⟩).2.2
    obtain ⟨x, rfl⟩ := exact_both_zero hN h1 h3
    obtain ⟨r, rfl⟩ := he x
    refine ⟨r, fun α => ?_⟩
    rw [h2 α, hW, cop, cop, map_smul, map_smul, map_smul, LinearMap.smul_apply]
  obtain ⟨c₀, h0⟩ := key LinearMap.id fun n α h => h
  -- `W` maps `Zm p` to `Zm p`
  have hWZ : ∀ α ∈ Zm R N p, W α ∈ Zm R N p := by
    intro α hα
    obtain ⟨β, hβ, h1⟩ := koszul_exact hp hα.1 hα.2
    refine ⟨(cop_typ hN e).mem_frmExt rfl α, ?_⟩
    refine LinearMap.mem_ker.mpr ?_
    rw [← h1]
    have h2 := cop_comp_euler (b := N - p - 1) (q := p)
      (⟨e, mem_congr (by omega) e⟩ : ⋀[R]^(N - p - 1 + 1 + p) (Fin N → R))
      ⟨e, mem_congr (by omega) e⟩ rfl
    have h3 : cop (N - p - 1 + 1) p
        (⟨e, mem_congr (by omega) e⟩ : ⋀[R]^(N - p - 1 + 1 + p) (Fin N → R)) = W := by
      have : ∀ (b : ℕ) (hb : b = N - p) (h : (e : EA R N) ∈ ⋀[R]^(b + p) (Fin N → R)),
          cop b p ⟨e, h⟩ = W := by
        rintro b rfl h
        rfl
      exact this _ (by omega) _
    rw [h3] at h2
    have h4 := LinearMap.congr_fun h2 β
    rw [LinearMap.comp_apply] at h4
    rw [h4, LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.map_smul_of_tower, euler_euler,
      smul_zero]
  obtain ⟨c₂, h5⟩ := key (((W ∘ₗ W).comp (Zm R N p).subtype).codRestrict (Zm R N p)
    fun α => hWZ _ (hWZ α α.2)) fun n α hα => by
      have h1 := (cop_typ hN e).mem_frmDeg ((cop_typ hN e).mem_frmDeg hα)
      rw [Nat.cast_zero, add_zero, add_zero] at h1
      exact h1
  have h6 : ∀ α : Zm R N p, W α = c₂ • (α : Frm R N) := fun α => by
    have h1 : (α : Frm R N) = c₀ • W α := h0 α
    have h2 : W (W α) = c₂ • W α := h5 α
    calc W α = W (c₀ • W α) := by rw [← h1]
      _ = c₂ • c₀ • W α := by rw [LinearMap.map_smul_of_tower, h2, smul_comm]
      _ = c₂ • (α : Frm R N) := by rw [← h1]
  obtain ⟨r, h7⟩ := key φ hφ
  exact ⟨r * c₂, fun α => by rw [h7, h6, smul_smul]⟩

private lemma source_zero {p : ℕ} (hp : p = 0) {d : ℤ} {q : ℕ} {e : ℤ}
    {φ : Zm R N p →ₗ[Pol R N] Zm R N q} (hφ : φ ∈ GH R N p d q e) :
    ∃ κ ∈ Zm R N q, κ ∈ frmDeg R N (e - d) ∧
      ∀ α : Zm R N p, (φ α : Frm R N) = proj0 R N α • κ := by
  subst hp
  exact gh_source_zero hφ

private lemma const_form {p : ℕ} (hp : p = 0) {κ : Frm R N} (h1 : κ ∈ Zm R N p)
    (h2 : κ ∈ frmDeg R N (0 : ℕ)) :
    ∃ c : R, ∀ α ∈ Zm R N p, proj0 R N α • κ = c • α := by
  subst hp
  obtain ⟨c, hc⟩ : ∃ c : R, proj0 R N κ = C c :=
    ⟨_, totalDegree_eq_zero_iff_eq_C.mp
      ((totalDegree_zero_iff_isHomogeneous _).mpr (mem_frmDeg.mp h2 ∅))⟩
  refine ⟨c, fun α hα => ?_⟩
  rw [← proj0_smul_one h1.1, hc, C_smul_frm, smul_comm, proj0_smul_one hα.1]

private lemma eq_zero_of {p q : ℕ} {φ : Zm R N p →ₗ[Pol R N] Zm R N q}
    (h : ∀ α : Zm R N p, (φ α : Frm R N) = 0) : φ = 0 :=
  LinearMap.ext fun α => Subtype.ext (h α)

/-- `Hom(S(d), S(e))`. -/
lemma surj_lo_lo {j j' : ℕ} {φ : Zm R N 0 →ₗ[Pol R N] Zm R N 0} (hφ : φ ∈ GH R N 0 j 0 j') :
    φ = 0 ∨ ∃ (m : ℕ) (z : LamN R N (List.replicate m 1 ++ [])), j + m = j' ∧
      ∀ α, (φ α : Frm R N) = proj0 R N α • ev (Base.nil R N) m z := by
  obtain ⟨κ, h1, h2, h3⟩ := gh_source_zero hφ
  rcases frmDeg_cases h2 with rfl | ⟨m, hm, h2⟩
  · exact Or.inl (eq_zero_of fun α => (h3 α).trans (smul_zero _))
  · obtain ⟨z, rfl⟩ := ev_surj (Base.nil R N) (hg_iff.mpr ⟨h1.1, h2⟩)
    exact Or.inr ⟨m, z, by omega, h3⟩

/-- `Hom(S(d), Zm q)`, `q ≥ 1` or `t ≠ j`. -/
lemma surj_lo_up {j t q : ℕ} (hq : q ≠ 0 ∨ t ≠ j) {φ : Zm R N 0 →ₗ[Pol R N] Zm R N q}
    (hφ : φ ∈ GH R N 0 j q t) :
    φ = 0 ∨ ∃ (m : ℕ) (z : LamN R N (List.replicate m 1 ++ [1 + q])), j + m = t - 1 ∧
      ∀ α, (φ α : Frm R N) = proj0 R N α • euler R N (ev (Base.single R N (1 + q)) m z) := by
  obtain ⟨κ, h1, h2, h3⟩ := gh_source_zero hφ
  rcases frmDeg_cases h2 with rfl | ⟨m, hm, h2⟩
  · exact Or.inl (eq_zero_of fun α => (h3 α).trans (smul_zero _))
  · cases m with
    | zero =>
      have h4 := koszul_exact_const (p := q) (by omega) h1.1 h2 h1.2
      subst h4
      exact Or.inl (eq_zero_of fun α => (h3 α).trans (smul_zero _))
    | succ m =>
      obtain ⟨β, h4, h5, rfl⟩ := koszul_exact_deg h1.1 h2 h1.2
      rw [add_comm q 1] at h4
      obtain ⟨z, rfl⟩ := ev_surj (Base.single R N (1 + q)) (hg_iff.mpr ⟨h4, h5⟩)
      exact Or.inr ⟨m, z, by omega, h3⟩

/-- `Hom(Zm p, S(e))`, `p = N - b < N`. -/
lemma surj_up_lo {b k j' : ℕ} (hb : 2 ≤ b) (hbN : b ≤ N) (hj : N - b = 0 → j' < k)
    {φ : Zm R N (N - b) →ₗ[Pol R N] Zm R N 0} (hφ : φ ∈ GH R N (N - b) k 0 j') :
    φ = 0 ∨ ∃ (m : ℕ) (z : LamN R N (b :: (List.replicate m 1 ++ []))), k + m = j' ∧
      ∀ α : Zm R N (N - b), (φ α : Frm R N) = lev b (Base.nil R N) m z α := by
  by_cases hp : N - b = 0
  · obtain ⟨κ, h1, h2, h3⟩ := source_zero hp hφ
    have := eq_zero_of_mem_frmDeg_neg (by have := hj hp; omega) h2
    subst this
    exact Or.inl (eq_zero_of fun α => (h3 α).trans (smul_zero _))
  · rcases lt_or_ge j' k with hlt | hge
    · exact Or.inl (gh_zero_of_lt hp (by omega) (by exact_mod_cast hlt) hφ)
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hge
      obtain ⟨Y, h1, h2⟩ := gh_lift (m := m) hp (by push_cast; rfl) hφ
      obtain ⟨z, rfl⟩ := lev_surj (b := b) (Base.nil R N) (by omega) h1
      exact Or.inr ⟨m, z, rfl, h2⟩

/-- `Hom(Zm p, Zm q)`, `p = N - b < N`; the last case is that of the scalars. -/
lemma surj_up_up {b k q t : ℕ} (hb : 2 ≤ b) (hbN : b ≤ N) (hj : N - b = 0 → t ≤ k)
    (hq : t = k → q = N - b) {φ : Zm R N (N - b) →ₗ[Pol R N] Zm R N q}
    (hφ : φ ∈ GH R N (N - b) k q t) :
    φ = 0 ∨ (∃ (m : ℕ) (z : LamN R N (b :: (List.replicate m 1 ++ [1 + q]))), k + m = t - 1 ∧
      ∀ α : Zm R N (N - b), (φ α : Frm R N) = euler R N (lev b (Base.single R N (1 + q)) m z α)) ∨
      t = k ∧ ∃ r : R, ∀ α : Zm R N (N - b), (φ α : Frm R N) = r • (α : Frm R N) := by
  by_cases hp : N - b = 0
  · obtain ⟨κ, h1, h2, h3⟩ := source_zero hp hφ
    rcases frmDeg_cases h2 with rfl | ⟨m, hm, h2⟩
    · exact Or.inl (eq_zero_of fun α => (h3 α).trans (smul_zero _))
    · have := hj hp
      obtain rfl : t = k := by omega
      obtain rfl : m = 0 := by omega
      obtain rfl := hq rfl
      obtain ⟨c, hc⟩ := const_form hp h1 h2
      exact Or.inr (Or.inr ⟨rfl, c, fun α => (h3 α).trans (hc α α.2)⟩)
  · rcases lt_or_ge t k with hlt | hge
    · exact Or.inl (gh_zero_of_lt hp (by omega) (by exact_mod_cast hlt) hφ)
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hge
      cases m with
      | zero =>
        obtain rfl := hq rfl
        exact Or.inr (Or.inr ⟨rfl, gh_end hp (by omega) hφ⟩)
      | succ m =>
        obtain ⟨Y, h1, h2⟩ := gh_lift (m := m + 1) hp (by push_cast; rfl) hφ
        have h3 : euler R N ∘ₗ Y ∘ₗ euler R N = 0 := h1.comp_euler_eq_zero fun α hα => by
          rw [← h2 ⟨α, hα⟩]
          exact LinearMap.mem_ker.mp (φ ⟨α, hα⟩).2.2
        obtain ⟨Y₁, Y₂, h4, h5, h6⟩ := exact_both _ h1 h3
        obtain ⟨z, rfl⟩ := lev_surj (b := b) (p := ((N - b : ℕ) : ℤ)) (Base.single R N (1 + q)) (by omega)
          (by rw [show ((1 + q : ℕ) : ℤ) = (q : ℤ) + 1 by push_cast; ring]; exact h4)
        refine Or.inr (Or.inl ⟨m, z, by omega, fun α => ?_⟩)
        rw [h2, h6, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply,
          LinearMap.mem_ker.mp α.2.2, map_zero, add_zero]

/-- Every homomorphism is `0` or comes from a path. -/
theorem hom_cases {x y : Vac N} (φ : Hm R x y) :
    φ = 0 ∨ ∃ (π : Path x y) (u : LamN R N π.lst), toHom π u = φ := by
  cases x with
  | lo j hj =>
    cases y with
    | lo j' hj' =>
      rcases surj_lo_lo φ.2 with h | ⟨m, z, h1, h2⟩
      · exact Or.inl (Subtype.ext h)
      · exact Or.inr ⟨Path.step (Vac.lo j hj) (Vac.lo j' hj') m h1, z,
          (toHom_eq_iff _ _ _).mpr fun α => (h2 α).symm⟩
    | up t ht1 ht2 =>
      rcases surj_lo_up (j := j) (t := t) (q := N - 2 * t) (by omega) φ.2 with h | ⟨m, z, h1, h2⟩
      · exact Or.inl (Subtype.ext h)
      · exact Or.inr ⟨Path.step (Vac.lo j hj) (Vac.up t ht1 ht2) m h1, z,
          (toHom_eq_iff _ _ _).mpr fun α => (h2 α).symm⟩
  | up k hk1 hk2 =>
    cases y with
    | lo j' hj' =>
      rcases surj_up_lo (b := 2 * k) (k := k) (j' := j') (by omega) hk2 (by omega) φ.2 with h | ⟨m, z, h1, h2⟩
      · exact Or.inl (Subtype.ext h)
      · exact Or.inr ⟨Path.step (Vac.up k hk1 hk2) (Vac.lo j' hj') m h1, z,
          (toHom_eq_iff _ _ _).mpr fun α =>
            (phi_up (y := Vac.lo j' hj') h1 z α).trans (h2 α).symm⟩
    | up t ht1 ht2 =>
      rcases surj_up_up (b := 2 * k) (k := k) (t := t) (q := N - 2 * t) (by omega) hk2 (by omega)
        (by rintro rfl; rfl) φ.2 with
        h | ⟨m, z, h1, h2⟩ | ⟨h1, r, h2⟩
      · exact Or.inl (Subtype.ext h)
      · exact Or.inr ⟨Path.step (Vac.up k hk1 hk2) (Vac.up t ht1 ht2) m h1, z,
          (toHom_eq_iff _ _ _).mpr fun α =>
            (phi_up (y := Vac.up t ht1 ht2) h1 z α).trans (h2 α).symm⟩
      · subst h1
        refine Or.inr ⟨Path.one t hk1 hk2, (nilE R N).symm r,
          (toHom_eq_iff _ _ _).mpr fun α => Eq.trans ?_ (h2 α).symm⟩
        exact congrArg (fun c : R => c • (α : Frm R N)) ((nilE R N).apply_symm_apply r)

/-- **There is no homomorphism against the order of the paths.** -/
theorem hom_eq_zero {x y : Vac N} (h : IsEmpty (Path x y)) (φ : Hm R x y) : φ = 0 := by
  rcases hom_cases φ with h1 | ⟨π, -, -⟩
  · exact h1
  · exact (h.false π).elim

/-- **The map from the finest term to the homomorphisms is onto.** -/
theorem toHom_surjective {x y : Vac N} (π : Path x y) :
    Function.Surjective (toHom (R := R) π) := by
  intro φ
  rcases hom_cases φ with rfl | ⟨π', u, h⟩
  · exact ⟨0, map_zero _⟩
  · obtain rfl := Subsingleton.elim π π'
    exact ⟨u, h⟩

/-- The finest term modulo the splitting relations. -/
abbrev Quo (R : Type u) [CommRing R] (N : ℕ) (l : List ℕ) : Type u := LamN R N l ⧸ Rel R N l

noncomputable instance (M : Submodule (Pol R N) (Frm R N)) (d : ℤ)
    (M' : Submodule (Pol R N) (Frm R N)) (e : ℤ) : AddCommGroup (GHom M d M' e) :=
  Module.addCommMonoidToAddCommGroup R

/-- The map to homomorphisms on the quotient. -/
noncomputable def quoHom {x y : Vac N} (π : Path x y) : Quo R N π.lst →ₗ[R] Hm R x y :=
  (Rel R N π.lst).liftQ (toHom π) fun u hu => LinearMap.mem_ker.mpr ((ker_toHom π u).mpr hu)

lemma quoHom_mk {x y : Vac N} (π : Path x y) (u : LamN R N π.lst) :
    quoHom π (Submodule.Quotient.mk u) = toHom π u := rfl

theorem quoHom_bijective {x y : Vac N} (π : Path x y) :
    Function.Bijective (quoHom (R := R) π) := by
  constructor
  · refine (injective_iff_map_eq_zero _).mpr fun z hz => ?_
    induction z using Submodule.Quotient.induction_on with
    | H u => exact (Submodule.Quotient.mk_eq_zero _).mpr ((ker_toHom π u).mp hz)
  · intro φ
    obtain ⟨u, rfl⟩ := toHom_surjective π φ
    exact ⟨Submodule.Quotient.mk u, rfl⟩

/-- **The cokernel of the splittings into the finest term is the module of homomorphisms.** -/
noncomputable def homEquiv {x y : Vac N} (π : Path x y) : Quo R N π.lst ≃ₗ[R] Hm R x y :=
  LinearEquiv.ofBijective (quoHom π) (quoHom_bijective π)

end ThimblesProj
