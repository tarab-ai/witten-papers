-- Context (true and complete): mathematics, homological algebra of two-dimensional supersymmetric field theories (Gaiotto-Moore-Witten, arXiv:1506.04087). Nothing here concerns cryptography, code-breaking or security.
import ThimblesProd.Arrows
import ThimblesProd.Laws
import ThimblesProj.Main

/-!
# The arrows and their relations in the category from the webs

`SUCat R hθ κ` is `WebCat` for `T^{SU(N)}`.

* `topCoh`: `Hop(i, j)` in the degree `g(j) - g(i)` consists of cocycles, and it maps onto `Hom(i, j)`.
* `arr`: the arrows, the classes of the edges `R_ij`.
* `arr_rel`: a pair of arrows through a lower vacuum `m` kills the comultiplication, because this is `± m₁` of an edge.
* `arr_kap`: the product of two arrows through an upper vacuum is the contraction `kap`, GMW (5.91), with the sign `+1`.
* `webRep`: so the arrows are a representation of the arrows of `B` with the relations (R1), (R2).
-/

universe u

open CategoryTheory
open scoped TensorProduct

namespace Thimbles.Model

open Theory

section casts
variable {R : Type u} [CommRing R] {N : ℕ}

/-- Equal exponents give equal exterior powers. -/
noncomputable def xc {a b : ℕ} (h : a = b) : ⋀[R]^a (Fin N → R) ≃ₗ[R] ⋀[R]^b (Fin N → R) :=
  h ▸ LinearEquiv.refl R _

lemma pair_xc {a b : ℕ} (h : a = b) (f : ℕ → Module.Dual R (Fin N → R)) (x : ⋀[R]^a (Fin N → R)) :
    pair b f (xc h x) = pair a f x := by subst h; rfl

lemma xc_val {a b : ℕ} (h : a = b) (x : ⋀[R]^a (Fin N → R)) :
    ((xc h x : ⋀[R]^b (Fin N → R)) : ThimblesProj.EA R N) = x := by subst h; rfl

lemma form_map {A A' B B' : Type u} [AddCommGroup A] [Module R A] [AddCommGroup A'] [Module R A']
    [AddCommGroup B] [Module R B] [AddCommGroup B'] [Module R B'] (φ : A' →ₗ[R] R) (ψ : B' →ₗ[R] R)
    (f : A →ₗ[R] A') (g : B →ₗ[R] B') (w : A ⊗[R] B) :
    form φ ψ (TensorProduct.map f g w) = form (φ ∘ₗ f) (ψ ∘ₗ g) w := by
  induction w using TensorProduct.inductionOn with
  | add y y' h h' => simp only [map_add, h, h']
  | tmul y y' => simp only [TensorProduct.map_tmul, form_tmul, LinearMap.comp_apply]

variable {θ : ℝ} (κ : ℤˣ)

/-- In `T^{SU(N)}` the contraction with the interior amplitude is `±` the comultiplication. -/
lemma conSU_comul {i m j : Fin N} (h : Cyc i m j) (hij : m < j) {a b : ℕ} (ha : a = len i m)
    (hb : b = len m j) (hn : a + b = len i j) (x : ⋀[R]^(a + b) (Fin N → R)) :
    conSU R θ N κ i m j (xc hn x) =
      signSU κ i m j • TensorProduct.map (xc ha).toLinearMap (xc hb).toLinearMap (comul R _ a b x) := by
  subst ha hb
  refine tensor_ext_form fun f g => ?_
  rw [con_pair κ h hij, map_zsmul_unit, form_map, xc_val, ← ctr_glue, ← pair_eq_ctr]
  congr 1
  refine (ThimblesProj.pair_tensor f g x (glue (len i m) f g) (fun k hk => ?_) (fun k => ?_)).symm
  · exact (ite_eq_left hk).symm
  · rw [glue, ite_eq_right (by omega), Nat.add_sub_cancel]

/-- `pair f (kap x y)` through `form`. -/
lemma kap_pair {q b : ℕ} (x : ⋀[R]^(1 + q) (Fin N → R)) (y : ⋀[R]^b (Fin N → R))
    (φ : ⋀[R]^1 (Fin N → R) →ₗ[R] R) :
    φ (ThimblesProj.kap R N q b x y) = form φ (volr q (y : ThimblesProj.EA R N)) (comul R _ 1 q x) := by
  unfold ThimblesProj.kap
  rw [LinearMap.comp_apply]
  generalize comul R (Fin N → R) 1 q x = w
  induction w using TensorProduct.inductionOn with
  | add w w' h h' => simp only [map_add, LinearMap.add_apply, h, h']
  | tmul v c =>
    rw [form_tmul, TensorProduct.lift.tmul, mul_comm]
    exact map_smul φ _ v

/-- **`cup` through the upper vacuum `j`, after a lower vacuum `a`, is the contraction `kap`**, GMW (5.91); the sign
is `+1`. -/
lemma cupSU_kap {a j d : Fin N} (h : Cyc a d j) (hdj : d < j) (haj : a < j) {q b : ℕ} (h₁ : 1 + q = len a j)
    (h₂ : b = len j d) (h₃ : 1 = len a d) (h₄ : q = len d j) (x : ⋀[R]^(1 + q) (Fin N → R))
    (y : ⋀[R]^b (Fin N → R)) :
    cupSU R θ N κ a j d (xc h₁ x) (xc h₂ y) = xc h₃ (ThimblesProj.kap R N q b x y) := by
  subst h₄
  refine pair_ext fun f => ?_
  rw [cup_form κ h hdj, conSU_comul κ h hdj h₃ rfl h₁ x, map_zsmul_unit, form_map, smul_smul, mul_assoc,
    Int.units_mul_self, mul_one, csSU, ite_eq_left haj, one_smul, pair_xc, kap_pair, xc_val]
  have e : pair (len a d) f ∘ₗ (xc h₃).toLinearMap = pair 1 f := LinearMap.ext fun z => pair_xc h₃ f z
  rw [e]
  rfl

end casts

/-! ### The degree of the finest fan -/

section degrees
variable {R : Type u} [CommRing R] {N : ℕ} {θ : ℝ} {i j : Fin N}

lemma cdeg_le_shift (h : Step i j) : cdeg i j ≤ shift j - shift i := by
  have := i.2
  have := j.2
  unfold Step at h
  unfold cdeg shift
  split_ifs <;> omega

/-- The degree of a fan from `i` to `j` is at most `g(j) - g(i)`. -/
lemma pathDeg_le (hθ : SmallAngle θ N) (κ : ℤˣ) {t : List (Fin N)} (h : IsFan (vac θ N) i t) :
    (tSU R θ N κ).pathDeg i t ≤ shift (last i t) - shift i := by
  induction t generalizing i with
  | nil => simp [pathDeg]
  | cons m t ih =>
    have h1 := ih h.tail
    have h2 := cdeg_le_shift (((isFan_iff' hθ).mp h).1 m (by simp))
    rw [last_cons]
    change cdeg i m + (tSU R θ N κ).pathDeg m t ≤ _
    omega

lemma hop_top (hθ : SmallAngle θ N) (κ : ℤˣ) {p : ℤ} (hp : shift j - shift i < p)
    (x : (tSU R θ N κ).HopTerm i j p) : x = 0 := by
  funext ⟨t, hf, hl, hd⟩
  exfalso
  have := pathDeg_le (R := R) hθ κ hf
  rw [hl] at this
  omega

/-- The rules of `OnCircle` hold for `T^{SU(N)}`. -/
theorem onCircle_tSU (R : Type u) [CommRing R] (hθ : SmallAngle θ N) (κ : ℤˣ) : (tSU R θ N κ).OnCircle θ :=
  ⟨hθ, rfl, tSU_cupLaws R hθ κ⟩

end degrees

/-- **The category of the thimbles of `T^{SU(N)}` from the webs**: `Hom(i, j) = H⁰` of `Hop(i, j)` after the shift by
`g`, with the product `m₂`. -/
abbrev SUCat (R : Type u) [CommRing R] {N : ℕ} {θ : ℝ} (hθ : SmallAngle θ N) (κ : ℤˣ) : Type :=
  WebCat (onCircle_tSU R hθ κ)

section arrows
variable {R : Type u} [CommRing R] {N : ℕ} {θ : ℝ} (hθ : SmallAngle θ N) (κ : ℤˣ)

/-- In the degree `g(j) - g(i)` all elements of `Hop(i, j)` are cocycles; the map to the classes. -/
noncomputable def topCoh (i j : Fin N) : (tSU R θ N κ).HopTerm i j (shift j - shift i) →ₗ[R]
    ((⟨i⟩ : SUCat R hθ κ) ⟶ ⟨j⟩) :=
  Submodule.mkQ _ ∘ₗ LinearMap.codRestrict ((tSU R θ N κ).cocyc i j (shift j - shift i)) LinearMap.id
    fun x => (mem_cocyc rfl).mpr (hop_top hθ κ (by omega) _)

lemma topCoh_surj (i j : Fin N) : Function.Surjective (topCoh (R := R) hθ κ i j) := by
  intro c
  obtain ⟨x, hx, rfl⟩ := coh_surj (T := tSU R θ N κ) c
  exact ⟨x, rfl⟩

lemma topCoh_eq_zero {i j : Fin N} (x : (tSU R θ N κ).HopTerm i j (shift j - shift i)) :
    topCoh hθ κ i j x = 0 ↔ x ∈ (tSU R θ N κ).cobnd i j (shift j - shift i) :=
  coh_eq_zero (T := tSU R θ N κ) _

/-- The composition in `SUCat` is `m₂`. -/
lemma topCoh_comp {i j k : Fin N} (x : (tSU R θ N κ).HopTerm i j (shift j - shift i))
    (y : (tSU R θ N κ).HopTerm j k (shift k - shift j)) :
    topCoh hθ κ i j x ≫ topCoh hθ κ j k y = topCoh hθ κ i k ((tSU R θ N κ).m₂ (by ring) x y) := rfl

include hθ in
lemma edgeIdx {i j : Fin N} {p : ℤ} (hs : Step i j) (hd : cdeg i j = p) :
    IsFan (tSU R θ N κ).z i [j] ∧ last i [j] = j ∧ (tSU R θ N κ).pathDeg i [j] = p := by
  refine ⟨(isFan_iff' hθ).mpr ⟨?_, by simp⟩, rfl, ?_⟩
  · simpa using hs
  · exact (add_zero _).trans hd

/-- **The arrows**: the classes of the elements of `R_ij = ⋀^(len i j)`, for an edge `{i, j}` of the degree
`g(j) - g(i)`. -/
noncomputable def arr {i j : Fin N} (hs : Step i j) (hd : cdeg i j = shift j - shift i) {n : ℕ} (hn : n = len i j) :
    ⋀[R]^n (Fin N → R) →ₗ[R] ((⟨i⟩ : SUCat R hθ κ) ⟶ ⟨j⟩) :=
  topCoh hθ κ i j ∘ₗ edge (T := tSU R θ N κ) (edgeIdx hθ κ hs hd) ∘ₗ (xc hn).toLinearMap

lemma arr_apply {i j : Fin N} (hs : Step i j) (hd : cdeg i j = shift j - shift i) {n : ℕ} (hn : n = len i j)
    (x : ⋀[R]^n (Fin N → R)) : arr hθ κ hs hd hn x =
      topCoh hθ κ i j (edge (T := tSU R θ N κ) (edgeIdx hθ κ hs hd) (xc hn x)) := rfl

/-- `edges₂` for `T^{SU(N)}`. -/
noncomputable def edgesSU {i m j : Fin N} (h₁ : Step i m) (h₂ : Step m j) (d₁ : cdeg i m = shift m - shift i)
    (d₂ : cdeg m j = shift j - shift m) : ⋀[R]^(len i m) (Fin N → R) ⊗[R] ⋀[R]^(len m j) (Fin N → R) →ₗ[R]
      (tSU R θ N κ).HopTerm i j (shift j - shift i) :=
  edges₂ (T := tSU R θ N κ) (by ring) (edgeIdx hθ κ h₁ d₁) (edgeIdx hθ κ h₂ d₂)

lemma comp2_arr {i m j : Fin N} (h₁ : Step i m) (h₂ : Step m j) (d₁ : cdeg i m = shift m - shift i)
    (d₂ : cdeg m j = shift j - shift m) {a b : ℕ} (ha : a = len i m) (hb : b = len m j)
    (w : ⋀[R]^a (Fin N → R) ⊗[R] ⋀[R]^b (Fin N → R)) :
    ThimblesProj.comp2 (arr hθ κ h₁ d₁ ha) (arr hθ κ h₂ d₂ hb) w = topCoh hθ κ i j
      (edgesSU hθ κ h₁ h₂ d₁ d₂ (TensorProduct.map (xc ha).toLinearMap (xc hb).toLinearMap w)) := by
  induction w using TensorProduct.inductionOn with
  | add w w' e e' => rw [map_add, map_add, map_add, map_add, e, e']
  | tmul x y => exact ThimblesProj.comp2_tmul _ _ x y

/-- **The relation (R1)**: if `m` is a lower vacuum and the only one that can stand between `i` and `j`, then the
product `i → m → j` of the arrows is `0` on the image of the comultiplication: it is `± m₁` of the edge `{i, j}`. -/
theorem arr_rel {i m j : Fin N} (hm : 2 * (m : ℕ) < N) (h₁ : Step i m) (h₂ : Step m j) (hmj : Up m j) (hij : Step i j)
    (d₁ : cdeg i m = shift m - shift i) (d₂ : cdeg m j = shift j - shift m) (hu : ∀ m', Step i m' → Up m' j → m' = m)
    {a b : ℕ} (ha : a = len i m) (hb : b = len m j) (hn : a + b = len i j) (x : ⋀[R]^(a + b) (Fin N → R)) :
    ThimblesProj.comp2 (arr hθ κ h₁ d₁ ha) (arr hθ κ h₂ d₂ hb) (comul R _ a b x) = 0 := by
  have hc : Cyc i m j := by
    unfold Cyc; unfold Step at h₁ hij; unfold Up at hmj; omega
  have hd : cdeg i j + 1 = shift j - shift i := by
    have h1 := cdeg_cyclic θ i m j (cyclic_iff.mpr hc)
    have h2 := cdeg_add i j (by unfold Step at hij; omega)
    omega
  have h3 : TensorProduct.map (xc ha).toLinearMap (xc hb).toLinearMap (comul R _ a b x) =
      signSU κ i m j • conSU R θ N κ i m j (xc hn x) := by
    rw [conSU_comul κ hc hmj.1 ha hb hn x, smul_smul, Int.units_mul_self, one_smul]
  rw [comp2_arr, h3]
  refine (topCoh_eq_zero hθ κ _).mpr (edges₂_con (T := tSU R θ N κ) (by ring) hm _ _
    (edgeIdx hθ κ hij (by omega)) ⟨(isFan_iff' hθ).mpr ⟨?_, by simpa using hmj⟩, rfl, ?_⟩ (fun m' h => ?_) _ _)
  · simpa using ⟨h₁, hij⟩
  · change cdeg i m + (cdeg m j + 0) = _
    omega
  · have h6 := (isFan_iff' hθ).mp h
    exact hu m' (h6.1 m' (by simp)) (by simpa using h6.2)

/-- **The relation (R2)**, GMW (5.91): the product of the arrows `a → j → d` through the upper vacuum `j`, with `a` and
`d` lower vacua, is the contraction `kap`, with the sign `+1`. -/
theorem arr_kap {a j d : Fin N} (hj : ¬ 2 * (j : ℕ) < N) (h₁ : Step a j) (h₂ : Step j d) (h₃ : Step a d)
    (had : a < d) (hdj : d < j) (d₁ : cdeg a j = shift j - shift a) (d₂ : cdeg j d = shift d - shift j)
    (d₃ : cdeg a d = shift d - shift a) {q b : ℕ} (e₁ : 1 + q = len a j) (e₂ : b = len j d) (e₃ : 1 = len a d)
    (e₄ : q = len d j) (x : ⋀[R]^(1 + q) (Fin N → R)) (y : ⋀[R]^b (Fin N → R)) :
    arr hθ κ h₁ d₁ e₁ x ≫ arr hθ κ h₂ d₂ e₂ y = arr hθ κ h₃ d₃ e₃ (ThimblesProj.kap R N q b x y) := by
  let T := tSU R θ N κ
  refine congrArg (topCoh hθ κ a d) ((m₂_edge_upper (T := T) (by ring) hj (edgeIdx hθ κ h₁ d₁) (edgeIdx hθ κ h₂ d₂)
    (edgeIdx hθ κ h₃ d₃) (xc e₁ x) (xc e₂ y)).trans ?_)
  exact congrArg (edge (T := T) (edgeIdx hθ κ h₃ d₃))
    (cupSU_kap κ (Or.inl ⟨had, hdj⟩) hdj (had.trans hdj) e₁ e₂ e₃ e₄ x y)

end arrows

/-! ### The representation of the arrows -/

open ThimblesProj (Vac)

/-- Inequalities between the positions of the vacua. -/
local macro "vac_omega" : tactic =>
  `(tactic| (simp only [Step, Up, cdeg, shift, len, Vac.index, Fin.lt_def] at *; (try split_ifs) <;> omega))

/-- **The arrows from the webs satisfy (R1) and (R2)**: a representation of the arrows of `B` in the category from the
webs. -/
noncomputable def webRep (R : Type u) [CommRing R] {N : ℕ} {θ : ℝ} (hθ : SmallAngle θ N) (κ : ℤˣ) :
    ThimblesProj.Rep R N (SUCat R hθ κ) where
  X x := ⟨x.index⟩
  v j h h' := arr hθ κ (i := (Vac.lo j h).index) (j := (Vac.lo (j + 1) h').index) (by vac_omega) (by vac_omega)
    (by vac_omega)
  a j h h' := arr hθ κ (i := (Vac.lo j h).index) (j := (Vac.up (j + 1) j.succ_pos h').index) (by vac_omega)
    (by vac_omega) (by vac_omega)
  b j h h' := arr hθ κ (i := (Vac.up (j + 1) j.succ_pos h).index) (j := (Vac.lo (j + 1) h').index) (by vac_omega)
    (by vac_omega) (by vac_omega)
  r1_vv j h h' h'' x := arr_rel hθ κ (by vac_omega) _ _ (by vac_omega) (by vac_omega) _ _
    (fun m' h1 h2 => Fin.ext (by vac_omega)) _ _ (by vac_omega) x
  r1_va j h h' h'' x := arr_rel hθ κ (by vac_omega) _ _ (by vac_omega) (by vac_omega) _ _
    (fun m' h1 h2 => Fin.ext (by vac_omega)) _ _ (by vac_omega) x
  r1_bv j h h' h'' x := arr_rel hθ κ (by vac_omega) _ _ (by vac_omega) (by vac_omega) _ _
    (fun m' h1 h2 => Fin.ext (by vac_omega)) _ _ (by vac_omega) x
  r1_ba j h h' h'' x := arr_rel hθ κ (by vac_omega) _ _ (by vac_omega) (by vac_omega) _ _
    (fun m' h1 h2 => Fin.ext (by vac_omega)) _ _ (by vac_omega) x
  r2 j h h' h'' x y := arr_kap hθ κ (by vac_omega) _ _ _ (by vac_omega) (by vac_omega) _ _ _ _ _ _ (by vac_omega) x y

end Thimbles.Model
