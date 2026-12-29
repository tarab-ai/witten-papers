-- Context (true and complete): mathematics, homological algebra of two-dimensional supersymmetric field theories (Gaiotto-Moore-Witten, arXiv:1506.04087). Nothing here concerns cryptography, code-breaking or security.
import ThimblesModel.Detectors

/-!
# `Hop(i, j)` is `K(c)` up to a shift

For `z_ij` in the half-plane, `T = allBars k i j` and `D = deg R_ij + |T|`, the degree of the finest
term, `Hop(i, j) ≅ K(T)[-D]` (`hopIso`).  If `i ≠ j` and `z_ij` is not in the half-plane, then
`Hop(i, j) = 0`.
-/

universe u

open CategoryTheory

namespace Thimbles.Model

variable {R : Type u} [CommRing R] {N : ℕ} {θ : ℝ} {i j : Fin N} {k : ℕ}

/-- Equal lists of exponents give equal spaces. -/
noncomputable def lamCast {V : Type u} [AddCommGroup V] [Module R V] {l l' : List ℕ} (h : l = l') :
    Lam R V l ≃ₗ[R] Lam R V l' := h ▸ LinearEquiv.refl R (Lam R V l)

lemma pairL_lamCast {V : Type u} [AddCommGroup V] [Module R V] {l l' : List ℕ} (h : l = l')
    (f : ℕ → Module.Dual R V) (x : Lam R V l) : pairL l' f (lamCast h x) = pairL l f x := by
  subst h; rfl

/-- An element of `K(c)` is determined by its pairings. -/
lemma term_ext {T : Finset (Fin k)} {p : ℤ} {x y : Term R N T p}
    (h : ∀ f, ∀ S : BarIdx T p, pr f x S.1 = pr f y S.1) : x = y := by
  refine (basisTerm R N T p).ext_elem fun j => ?_
  rw [basisTerm_repr, basisTerm_repr]
  exact h _ j.1

/-- The degree of the finest term. -/
def topDeg (k : ℕ) (i j : Fin N) : ℤ := cdeg i j + (allBars k i j).card

section
variable (hθ : SmallAngle θ N) (hij : Step i j) (hk : k + 1 = len i j)

lemma Step.ne (h : Step i j) : i ≠ j := by unfold Step at h; omega

section
variable {T : Theory R (Fin N)} (hdeg : T.deg = cdeg) (hz : T.z = vac θ N)
include hθ hij hk hdeg hz

lemma mem_idx_iff {t : List (Fin N)} {p : ℤ} :
    (IsFan T.z i t ∧ last i t = j ∧ T.pathDeg i t = p) ↔
      CFan i j t ∧ ((barSet k i t).card : ℤ) = (allBars k i j).card + (p - topDeg k i j) := by
  rw [← and_assoc, hz, ← cFan_iff hθ hij.ne]
  refine and_congr_right fun h => ?_
  have h1 := h.pathDeg hdeg
  have h2 := h.card_barSet hk
  rw [topDeg]
  omega

/-- The fan with the bars `S`, as an index of `Hop(i, j)`. -/
def fanOf {p r : ℤ} (hr : r + topDeg k i j = p) (S : BarIdx (allBars k i j) r) : T.FanIdx i j p :=
  ⟨pathOf i j S.1, (mem_idx_iff hθ hij hk hdeg hz).mpr ⟨pathOf_cFan hij _, by
    rw [barSet_pathOf S.2.1, S.2.2]; omega⟩⟩

/-- The bars of an index of `Hop(i, j)`. -/
def barsOf {p r : ℤ} (hr : r + topDeg k i j = p) (t : T.FanIdx i j p) : BarIdx (allBars k i j) r :=
  ⟨barSet k i t.1, ((mem_idx_iff hθ hij hk hdeg hz).mp t.2).1.barSet_subset, by
    rw [((mem_idx_iff hθ hij hk hdeg hz).mp t.2).2]; omega⟩

/-- The half-plane fans from `i` to `j` of degree `p` correspond to the sets `S` of bars with
`|S| - |T| = p - D`. -/
def fanEquiv {p r : ℤ} (hr : r + topDeg k i j = p) :
    BarIdx (allBars k i j) r ≃ T.FanIdx i j p where
  toFun := fanOf hθ hij hk hdeg hz hr
  invFun := barsOf hθ hij hk hdeg hz hr
  left_inv S := Subtype.ext (barSet_pathOf S.2.1)
  right_inv t := Subtype.ext (pathOf_barSet hk ((mem_idx_iff hθ hij hk hdeg hz).mp t.2).1)

end

/-- There are finitely many half-plane fans from `i` to `j`; so the product in `HopTerm` is the
direct sum. -/
theorem finite_fanIdx {T : Theory R (Fin N)} (hθ : SmallAngle θ N) (hz : T.z = vac θ N) (i j : Fin N)
    (p : ℤ) : Finite (T.FanIdx i j p) := by
  have h : ∀ t : T.FanIdx i j p, t.1.Nodup := fun t => by
    have h1 : IsFan (vac θ N) i t.1 := (congrArg (fun z => IsFan z i t.1) hz).mp t.2.1
    exact ((isFan_iff' hθ).mp h1).2.imp fun h => h.1.ne
  have h2 : Finite {t : List (Fin N) // t.Nodup} := inferInstance
  exact Finite.of_injective (fun t => (⟨t.1, h t⟩ : {t : List (Fin N) // t.Nodup}))
    fun t t' h => Subtype.ext (by have := congrArg Subtype.val h; exact this)

variable (R) (κ : ℤˣ)

/-- **The identification of the terms.** -/
noncomputable def termEquiv {p r : ℤ} (hr : r + topDeg k i j = p) :
    (tSU R θ N κ).HopTerm i j p ≃ₗ[R] Term R N (allBars k i j) r :=
  (LinearEquiv.piCongrRight fun t => pathLam κ i t.1).trans
    ((LinearEquiv.piCongrLeft R (fun t : (tSU R θ N κ).FanIdx i j p => Lam R (Fin N → R) (lens i t.1))
      (fanEquiv hθ hij hk rfl rfl hr)).symm.trans
      (LinearEquiv.piCongrRight fun S => lamCast (by
        have := (pathOf_cFan hij S.1).blocks_barSet hk
        rw [barSet_pathOf S.2.1] at this
        exact this.symm)))

/-- The pairings of the image are the values of the detector. -/
lemma pr_termEquiv {p r : ℤ} (hr : r + topDeg k i j = p) (f : ℕ → Module.Dual R (Fin N → R))
    (x : (tSU R θ N κ).HopTerm i j p) (S : BarIdx (allBars k i j) r) :
    pr f (termEquiv R hθ hij hk κ hr x) S.1 = (detSU hθ κ).val f x (pathOf i j S.1) := by
  have h1 := (detSU hθ κ).val_apply f x (fanOf hθ hij hk rfl rfl hr S)
  refine Eq.trans ?_ h1.symm
  rw [pr_apply]
  refine (pairL_lamCast _ f _).trans ?_
  exact (locSU_χ hθ κ f i _ _).symm

/-- The signs in `K(c)`.  Every edge `S \ q → S` of the cube carries the sign that the contraction
with the interior amplitude has at the vacuum that belongs to the bar `q`, times the sign of the
shift. -/
def signE (k : ℕ) (κ : ℤˣ) (i j : Fin N) (S : Finset (Fin k)) (q : Fin k) : ℤˣ :=
  (-topDeg k i j).negOnePow *
    sgn cdeg (signSU κ) i (pathOf i j S) ((pathOf i j S).findIdx fun m => len i m = q + 1)

lemma findIdx_bar {t : List (Fin N)} (h : t.Nodup) {n : ℕ} (hn : n < t.length) {q : Fin k}
    (hq : len i t[n] = q + 1) : (t.findIdx fun m => len i m = q + 1) = n := by
  rw [List.findIdx_eq hn]
  refine ⟨by simpa using hq, fun a ha => ?_⟩
  simp only [decide_eq_false_iff_not]
  intro h1
  have h2 := len_injective i (h1.trans hq.symm)
  have := (List.Nodup.getElem_inj_iff h).mp h2
  omega

lemma pr_units_smul {T : Finset (Fin k)} {p : ℤ} (f : ℕ → Module.Dual R (Fin N → R)) (u : ℤˣ)
    (x : Term R N T p) (S : Finset (Fin k)) : pr f (u • x) S = u • pr f x S := by
  unfold pr
  split_ifs with h
  · exact map_zsmul_unit _ _ _
  · rw [smul_zero]

omit [CommRing R] hθ hij κ in
include hk in
/-- A sum over the interior vacua of a fan is a sum over its bars. -/
lemma sum_bars {M : Type*} [AddCommMonoid M] {t : List (Fin N)} (hc : CFan i j t) (F : ℕ → M)
    (G : Fin k → M) (h : ∀ (n : ℕ) (hn : n + 1 < t.length) (q : Fin k), len i t[n] = q + 1 → F n = G q) :
    ∑ n ∈ Finset.range (t.length - 1), F n = ∑ q ∈ barSet k i t, G q := by
  have hbar : ∀ n (hn : n ∈ Finset.range (t.length - 1)), ∃ q : Fin k,
      len i (t[n]'(by rw [Finset.mem_range] at hn; omega)) = q + 1 := fun n hn =>
    hc.exists_bar hk (by rw [Finset.mem_range] at hn; omega)
  choose b hb using hbar
  refine Finset.sum_bij b ?_ ?_ ?_ ?_
  · intro n hn
    have hn' := Finset.mem_range.mp hn
    rw [mem_barSet]
    refine ⟨t[n], ?_, hb n hn⟩
    rw [List.mem_iff_getElem]
    exact ⟨n, by simp; omega, by simp⟩
  · intro n hn n' hn' h
    have h2 := hb n hn
    rw [h, ← hb n' hn'] at h2
    exact (List.Nodup.getElem_inj_iff hc.nodup).mp (len_injective i h2)
  · intro q hq
    rw [mem_barSet] at hq
    obtain ⟨m, hm, h2⟩ := hq
    obtain ⟨n, hn, h3⟩ := List.mem_iff_getElem.mp hm
    have hn' : n ∈ Finset.range (t.length - 1) := by simpa using hn
    refine ⟨n, hn', ?_⟩
    have h4 := hb n hn'
    rw [List.getElem_dropLast] at h3
    rw [h3, h2] at h4
    ext; omega
  · intro n hn
    exact h n (by have := Finset.mem_range.mp hn; omega) _ (hb n hn)

omit [CommRing R] hθ κ in
include hij hk in
/-- Removing an interior vacuum is removing its bar. -/
lemma pathOf_erase {S : Finset (Fin k)} (hS : S ⊆ allBars k i j) {n : ℕ}
    (hn : n + 1 < (pathOf i j S).length) {q : Fin k} (hq : len i (pathOf i j S)[n] = q + 1) :
    (pathOf i j S).eraseIdx n = pathOf i j (S.erase q) := by
  have hc := pathOf_cFan hij S
  refine barSet_injective hk (hc.eraseIdx hn) (pathOf_cFan hij _) ?_
  rw [barSet_pathOf ((Finset.erase_subset _ _).trans hS), hc.barSet_eraseIdx hn hq, barSet_pathOf hS]

/-- **The differential of `Hop(i, j)` is the differential of `K(c)`**, up to the sign of the
shift. -/
lemma termEquiv_hopD {p q r s : ℤ} (hr : r + topDeg k i j = p) (hs : s + topDeg k i j = q)
    (hpq : p + 1 = q) (hrs : r + 1 = s) (x : (tSU R θ N κ).HopTerm i j p) :
    diff R N (allBars k i j) (signE k κ i j) r s hrs (termEquiv R hθ hij hk κ hr x) =
      (-topDeg k i j).negOnePow •
        termEquiv R hθ hij hk κ hs ((tSU R θ N κ).hopD i j p q hpq x) := by
  refine term_ext fun f S => ?_
  have hc : CFan i j (pathOf i j S.1) := pathOf_cFan hij S.1
  rw [pr_diff, pr_units_smul, pr_termEquiv]
  have h1 := (detSU hθ κ).val_hopD hpq f x (fanOf hθ hij hk rfl rfl hs S)
  change (detSU hθ κ).val f _ (pathOf i j S.1) = ∑ n ∈ Finset.range _, _ at h1
  rw [h1, Finset.smul_sum]
  symm
  refine (sum_bars hk hc _ (fun q => ((signE k κ i j S.1 q : ℤ) : R) *
    pr f (termEquiv R hθ hij hk κ hr x) (S.1.erase q)) fun n hn q hq => ?_).trans
      (by rw [barSet_pathOf S.2.1])
  have hqS : q ∈ S.1 := by
    rw [← barSet_pathOf S.2.1, mem_barSet]
    refine ⟨_, ?_, hq⟩
    rw [List.mem_iff_getElem]
    exact ⟨n, by simp; omega, by simp⟩
  have h2 : signE k κ i j S.1 q =
      (-topDeg k i j).negOnePow * sgn cdeg (signSU κ) i (pathOf i j S.1) n := by
    rw [signE, findIdx_bar hc.nodup (by omega) hq]
  have h4 := pr_termEquiv R hθ hij hk κ hr f x (S.erase hrs q hqS)
  rw [h2]
  refine Eq.trans ?_ (congrArg _ h4.symm)
  change _ = _ * (detSU hθ κ).val f x (pathOf i j (S.1.erase q))
  rw [← pathOf_erase hij hk S.2.1 hn hq, Units.val_mul, Int.cast_mul, mul_assoc]
  refine (Units.smul_def _ _).trans ((zsmul_eq_mul _ _).trans (congrArg _ ?_))
  exact (Units.smul_def _ _).trans (zsmul_eq_mul _ _)

omit [CommRing R] in
lemma hopD_comp {R : Type u} [CommRing R] {𝕍 : Type} {T : Theory R 𝕍} (h : T.SquareZero) (i j : 𝕍)
    {p q r : ℤ} (hpq : p + 1 = q) (hqr : q + 1 = r) (x : T.HopTerm i j p) :
    T.hopD i j q r hqr (T.hopD i j p q hpq x) = 0 := by
  subst hpq hqr
  exact congr($(h i j p) x)

include hθ hij hk in
/-- With these signs `d ∘ d = 0` in `K(c)`. -/
theorem signE_isDifferential : IsDifferential R N (allBars k i j) (signE k κ i j) := by
  intro r
  refine LinearMap.ext fun y => ?_
  obtain ⟨x, rfl⟩ := (termEquiv R hθ hij hk κ (r := r) rfl).surjective y
  rw [LinearMap.comp_apply, termEquiv_hopD R hθ hij hk κ (s := r + 1) (q := r + topDeg k i j + 1) rfl
    (by omega) rfl rfl, map_zsmul_unit, termEquiv_hopD R hθ hij hk κ (s := r + 1 + 1)
    (q := r + topDeg k i j + 1 + 1) (by omega) (by omega) rfl rfl,
    hopD_comp (tSU_squareZero R hθ κ), map_zero, smul_zero, smul_zero]
  rfl

/-- **`Hop(i, j) ≅ K(T)[-D]`** for `z_ij` in the half-plane, `T` the set of all bars, `D` the degree
of the finest term. -/
noncomputable def hopIso : HopSU R hθ κ i j ≅
    (K R N (allBars k i j) (signE k κ i j) (signE_isDifferential R hθ hij hk κ))⟦-topDeg k i j⟧ :=
  HomologicalComplex.Hom.isoOfComponents
    (fun p => (termEquiv R hθ hij hk κ (p := p) (r := p + -topDeg k i j)
      (by omega)).toModuleIso) (by
    intro p q hpq
    obtain rfl : p + 1 = q := hpq
    ext x
    have h1 := termEquiv_hopD R hθ hij hk κ (r := p + -topDeg k i j)
      (s := p + 1 + -topDeg k i j) (by omega) (by omega) rfl (by omega) x
    have h2 : (HopSU R hθ κ i j).d p (p + 1) = ModuleCat.ofHom ((tSU R θ N κ).hopD i j p (p + 1) rfl) :=
      (tSU R θ N κ).Hop_d _ i j p
    have h3 : (K R N (allBars k i j) (signE k κ i j) (signE_isDifferential R hθ hij hk κ)).d
        (p + -topDeg k i j) (p + 1 + -topDeg k i j) =
        ModuleCat.ofHom (diff R N _ _ _ _ (by omega)) := dite_eq_left (by omega)
    rw [CochainComplex.shiftFunctor_obj_d', h2, h3]
    change (-topDeg k i j).negOnePow • diff R N _ _ _ _ _ (termEquiv R hθ hij hk κ _ x) = _
    rw [h1, smul_smul, ← Int.negOnePow_add, Int.negOnePow_even _ ⟨_, rfl⟩, one_smul]
    rfl)

end

/-- If `z_ij` does not lie in the half-plane, there is no half-plane fan from `i` to `j`. -/
theorem hopSU_isZero (R : Type u) [CommRing R] (hθ : SmallAngle θ N) (κ : ℤˣ) (hne : i ≠ j)
    (h : ¬ Step i j) : Limits.IsZero (HopSU R hθ κ i j) := by
  rw [Limits.IsZero.iff_id_eq_zero]
  ext p x
  have : IsEmpty ((tSU R θ N κ).FanIdx i j p) := ⟨fun t =>
    h ((cFan_iff hθ hne).mpr ⟨t.2.1, t.2.2.1⟩).step_last⟩
  exact funext fun t => isEmptyElim t

end Thimbles.Model
