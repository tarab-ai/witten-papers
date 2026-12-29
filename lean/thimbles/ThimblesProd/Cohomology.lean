-- Context (true and complete): mathematics, homological algebra of two-dimensional supersymmetric field theories (Gaiotto-Moore-Witten, arXiv:1506.04087). Nothing here concerns cryptography, code-breaking or security.
import ThimblesProd.Leibniz
import ThimblesModel.Cohomology
import Mathlib.CategoryTheory.Linear.Basic

/-!
# The cohomology of the morphism spaces with the product from the webs

* `Coh i j p`: the cohomology of `Hop(i, j)` in degree `p`, cocycles modulo coboundaries;
  `cohIso`: it is Mathlib's homology of the complex `Hop(i, j)`.
* `mulCoh`: the product that `m₂` induces, by the Leibniz rule.
* `OnCircle T θ`: the vacua of `T` are those of `T^{SU(N)}` (the circle) and the rules `CupLaws` hold.
* `WebCat hT`: the category with the vacua as objects, `Hom(i, j) = H^(g(j) - g(i))(Hop(i, j))`, that is `H⁰` after
  the shift of the thimble `T_i` by `g(i) = shift i`, and with the composition `m₂` (first `f ∈ Hop(i, j)`, then
  `g ∈ Hop(j, k)`).  In GMW's convention `Hop(T_i, T_j) = Hom(T_j, T_i)`, so this is the opposite of the category that
  they call the category of thimbles; the algebra `⨁ Hop(i, j)` with the product `m₂` is the same.
-/

universe u

open CategoryTheory

namespace Thimbles.Model.Theory

section coh
variable {R : Type u} [CommRing R] {𝕍 : Type} (T : Theory R 𝕍)

/-- The cocycles. -/
noncomputable def cocyc (i j : 𝕍) (p : ℤ) : Submodule R (T.HopTerm i j p) :=
  LinearMap.ker (T.hopD i j p (p + 1) rfl)

/-- The coboundaries. -/
noncomputable def cobnd (i j : 𝕍) (p : ℤ) : Submodule R (T.HopTerm i j p) :=
  LinearMap.range (T.hopD i j (p - 1) p (sub_add_cancel p 1))

/-- **The cohomology of `Hop(i, j)` in degree `p`.** -/
abbrev Coh (i j : 𝕍) (p : ℤ) : Type u := T.cocyc i j p ⧸ (T.cobnd i j p).comap (T.cocyc i j p).subtype

variable {T}

lemma mem_cocyc {i j : 𝕍} {p q : ℤ} (h : p + 1 = q) {x : T.HopTerm i j p} :
    x ∈ T.cocyc i j p ↔ T.hopD i j p q h x = 0 := by subst h; exact Iff.rfl

lemma mem_cobnd {i j : 𝕍} {p q : ℤ} (h : q + 1 = p) (y : T.HopTerm i j q) :
    T.hopD i j q p h y ∈ T.cobnd i j p := by
  obtain rfl : q = p - 1 := by omega
  exact ⟨y, rfl⟩

/-- The class of a cocycle. -/
noncomputable def coh {i j : 𝕍} {p : ℤ} (x : T.HopTerm i j p) (hx : x ∈ T.cocyc i j p) : T.Coh i j p :=
  Submodule.Quotient.mk ⟨x, hx⟩

lemma coh_eq_zero {i j : 𝕍} {p : ℤ} {x : T.HopTerm i j p} (hx : x ∈ T.cocyc i j p) :
    coh x hx = 0 ↔ x ∈ T.cobnd i j p := Submodule.Quotient.mk_eq_zero _

lemma coh_surj {i j : 𝕍} {p : ℤ} (c : T.Coh i j p) : ∃ x hx, c = coh x hx := by
  obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  exact ⟨x, hx, rfl⟩

lemma coh_congr {i j : 𝕍} {p : ℤ} {x y : T.HopTerm i j p} (h : x = y) (hx : x ∈ T.cocyc i j p) :
    coh x hx = coh y (h ▸ hx) := by subst h; rfl

/-- `Coh` is Mathlib's homology of the complex. -/
theorem cohIso (hT : T.SquareZero) (i j : 𝕍) (p : ℤ) : Nonempty ((T.Hop hT i j).homology p ≃ₗ[R] T.Coh i j p) := by
  let S := (T.Hop hT i j).sc' (p - 1) p (p + 1)
  have e₁ : (T.Hop hT i j).homology p ≅ S.homology :=
    (T.Hop hT i j).homologyIsoSc' (p - 1) p (p + 1) (by simp) (by simp)
  have hg : S.g = ModuleCat.ofHom (T.hopD i j p (p + 1) rfl) := T.Hop_d hT i j p
  have hf : S.f = ModuleCat.ofHom (T.hopD i j (p - 1) p (sub_add_cancel p 1)) := by
    have key : ∀ q r (h : q + 1 = r), (T.Hop hT i j).d q r = ModuleCat.ofHom (T.hopD i j q r h) := by
      rintro q r rfl; exact T.Hop_d hT i j q
    exact key _ _ _
  have hk : LinearMap.ker S.g.hom = T.cocyc i j p := by rw [hg]; rfl
  refine ⟨(e₁ ≪≫ S.moduleCatHomologyIso).toLinearEquiv.trans
    (Submodule.Quotient.equiv _ _ (LinearEquiv.ofEq _ _ hk) ?_)⟩
  ext ⟨x, hx⟩
  constructor
  · rintro ⟨_, ⟨y, rfl⟩, h⟩
    refine ⟨y, ?_⟩
    have h1 := congrArg Subtype.val h
    refine Eq.trans ?_ h1
    change _ = S.f.hom y
    rw [hf]; rfl
  · rintro ⟨y, h⟩
    refine ⟨S.moduleCatToCycles y, ⟨y, rfl⟩, Subtype.ext ?_⟩
    refine Eq.trans ?_ h
    change S.f.hom y = _
    rw [hf]; rfl

end coh

section product
variable {R : Type u} [CommRing R] {N : ℕ} {T : Theory R (Fin N)} {θ : ℝ} {i j k l : Fin N}

lemma m₂_cocyc (hθ : SmallAngle θ N) (hz : T.z = vac θ N) (hT : T.CupLaws) {p q r : ℤ} (h : p + q = r)
    {x : T.HopTerm i j p} {y : T.HopTerm j k q} (hx : x ∈ T.cocyc i j p) (hy : y ∈ T.cocyc j k q) :
    T.m₂ h x y ∈ T.cocyc i k r := by
  rw [mem_cocyc rfl] at *
  rw [leibniz hθ hz hT h (p' := p + 1) (q' := q + 1) (by omega) (by omega) rfl rfl rfl, hx, hy, map_zero,
    LinearMap.zero_apply, map_zero, smul_zero, add_zero]

lemma m₂_cobnd_left (hθ : SmallAngle θ N) (hz : T.z = vac θ N) (hT : T.CupLaws) {p q r : ℤ} (h : p + q = r)
    {x : T.HopTerm i j p} {y : T.HopTerm j k q} (hx : x ∈ T.cobnd i j p) (hy : y ∈ T.cocyc j k q) :
    T.m₂ h x y ∈ T.cobnd i k r := by
  obtain ⟨w, rfl⟩ := hx
  rw [mem_cocyc rfl] at hy
  have h1 := leibniz hθ hz hT (p := p - 1) (r := r - 1) (by omega) (by omega) (r' := r) (q' := q + 1) (by omega)
    (sub_add_cancel p 1) rfl (by omega) w y
  rw [hy, map_zero, smul_zero, add_zero] at h1
  rw [← h1]
  exact mem_cobnd _ _

lemma m₂_cobnd_right (hθ : SmallAngle θ N) (hz : T.z = vac θ N) (hT : T.CupLaws) {p q r : ℤ} (h : p + q = r)
    {x : T.HopTerm i j p} {y : T.HopTerm j k q} (hx : x ∈ T.cocyc i j p) (hy : y ∈ T.cobnd j k q) :
    T.m₂ h x y ∈ T.cobnd i k r := by
  obtain ⟨w, rfl⟩ := hy
  rw [mem_cocyc rfl] at hx
  have h1 := leibniz hθ hz hT (q := q - 1) (r := r - 1) (by omega) (by omega) (r' := r) (q' := q) (by omega)
    rfl (sub_add_cancel q 1) (by omega) x w
  rw [hx, map_zero, LinearMap.zero_apply, zero_add] at h1
  have h2 : T.m₂ h x (T.hopD j k (q - 1) q (sub_add_cancel q 1) w) =
      p.negOnePow • T.hopD i k (r - 1) r (by omega) (T.m₂ (by omega) x w) := by
    rw [h1, smul_smul, ← Int.negOnePow_add, Int.negOnePow_even _ ⟨_, rfl⟩, one_smul]
  rw [h2, Units.smul_def]
  exact zsmul_mem (mem_cobnd _ _) _

/-- The product of cocycles. -/
noncomputable def mulCocyc (hθ : SmallAngle θ N) (hz : T.z = vac θ N) (hT : T.CupLaws) (i j k : Fin N) {p q r : ℤ}
    (h : p + q = r) : T.cocyc i j p →ₗ[R] T.cocyc j k q →ₗ[R] T.cocyc i k r :=
  LinearMap.mk₂ R (fun x y => ⟨T.m₂ h x.1 y.1, m₂_cocyc hθ hz hT h x.2 y.2⟩)
    (fun x x' y => Subtype.ext (by simp)) (fun c x y => Subtype.ext (by simp))
    (fun x y y' => Subtype.ext (by simp)) (fun c x y => Subtype.ext (by simp))

/-- **The product on cohomology that `m₂` induces.** -/
noncomputable def mulCoh (hθ : SmallAngle θ N) (hz : T.z = vac θ N) (hT : T.CupLaws) (i j k : Fin N) {p q r : ℤ}
    (h : p + q = r) : T.Coh i j p →ₗ[R] T.Coh j k q →ₗ[R] T.Coh i k r :=
  Submodule.liftQ _ (LinearMap.flip (Submodule.liftQ _
      ((mulCocyc hθ hz hT i j k h).compr₂ (Submodule.mkQ _)).flip fun y hy => by
        rw [LinearMap.mem_ker]
        ext x
        exact (coh_eq_zero (m₂_cocyc hθ hz hT h x.2 y.2)).mpr (m₂_cobnd_right hθ hz hT h x.2 hy)))
    fun x hx => by
      rw [LinearMap.mem_ker]
      ext y
      exact (coh_eq_zero (m₂_cocyc hθ hz hT h x.2 y.2)).mpr (m₂_cobnd_left hθ hz hT h hx y.2)

lemma mulCoh_coh (hθ : SmallAngle θ N) (hz : T.z = vac θ N) (hT : T.CupLaws) {p q r : ℤ} (h : p + q = r)
    {x : T.HopTerm i j p} {y : T.HopTerm j k q} (hx : x ∈ T.cocyc i j p) (hy : y ∈ T.cocyc j k q) :
    mulCoh hθ hz hT i j k h (coh x hx) (coh y hy) = coh (T.m₂ h x y) (m₂_cocyc hθ hz hT h hx hy) := rfl

lemma one_cocyc (hθ : SmallAngle θ N) (hz : T.z = vac θ N) (i : Fin N) : T.one i ∈ T.cocyc i i 0 := by
  rw [mem_cocyc (zero_add 1)]
  rcases hop_self_cases hθ hz (T.hopD i i 0 1 (zero_add 1) (T.one i)) with h | ⟨h, -⟩
  · exact h
  · exact absurd h one_ne_zero

/-- The class of `1 ∈ Hop(i, i)`. -/
noncomputable def oneCoh (hθ : SmallAngle θ N) (hz : T.z = vac θ N) (i : Fin N) {p : ℤ} (h : p = 0) : T.Coh i i p :=
  h ▸ coh (T.one i) (one_cocyc hθ hz i)

lemma one_mulCoh (hθ : SmallAngle θ N) (hz : T.z = vac θ N) (hT : T.CupLaws) {p q : ℤ} (hp : p = 0) (h : p + q = q)
    (y : T.Coh i k q) : mulCoh hθ hz hT i i k h (oneCoh hθ hz i hp) y = y := by
  subst hp
  obtain ⟨y, hy, rfl⟩ := coh_surj y
  exact (mulCoh_coh hθ hz hT h (one_cocyc hθ hz i) hy).trans (coh_congr (one_m₂' hθ hz h y) _)

lemma mulCoh_one (hθ : SmallAngle θ N) (hz : T.z = vac θ N) (hT : T.CupLaws) {p q : ℤ} (hp : p = 0) (h : q + p = q)
    (x : T.Coh i j q) : mulCoh hθ hz hT i j j h x (oneCoh hθ hz j hp) = x := by
  subst hp
  obtain ⟨x, hx, rfl⟩ := coh_surj x
  exact (mulCoh_coh hθ hz hT h hx (one_cocyc hθ hz j)).trans (coh_congr (m₂_one' hθ hz h x) _)

lemma mulCoh_assoc (hθ : SmallAngle θ N) (hz : T.z = vac θ N) (hT : T.CupLaws) {p q s a b r : ℤ}
    (hpq : p + q = a) (hqs : q + s = b) (ha : a + s = r) (hb : p + b = r) (x : T.Coh i j p)
    (y : T.Coh j k q) (w : T.Coh k l s) :
    mulCoh hθ hz hT i k l ha (mulCoh hθ hz hT i j k hpq x y) w =
      mulCoh hθ hz hT i j l hb x (mulCoh hθ hz hT j k l hqs y w) := by
  obtain ⟨x, hx, rfl⟩ := coh_surj x
  obtain ⟨y, hy, rfl⟩ := coh_surj y
  obtain ⟨w, hw, rfl⟩ := coh_surj w
  exact coh_congr (m₂_assoc hθ hz hT hpq hqs ha hb x y w) _

end product

section category
variable {R : Type u} [CommRing R] {N : ℕ}

/-- The vacua of `T` are those of the circle, `θ` small, and the rules `CupLaws` hold. -/
structure OnCircle (T : Theory R (Fin N)) (θ : ℝ) : Prop where
  small : SmallAngle θ N
  z_eq : T.z = vac θ N
  cup : T.CupLaws

variable {T : Theory R (Fin N)} {θ : ℝ}

/-- The category of the thimbles from the webs: the objects are the vacua. -/
structure WebCat (hT : T.OnCircle θ) where
  /-- the vacuum -/
  vac : Fin N

variable {hT : T.OnCircle θ}

/-- **`Hom(i, j) = H^(g(j) - g(i))(Hop(i, j))`, with the composition from `m₂`.** -/
noncomputable instance : Category (WebCat hT) where
  Hom x y := T.Coh x.vac y.vac (shift y.vac - shift x.vac)
  id x := oneCoh hT.small hT.z_eq x.vac (sub_self _)
  comp {x y z} f g := mulCoh hT.small hT.z_eq hT.cup x.vac y.vac z.vac (by ring) f g
  id_comp f := one_mulCoh hT.small hT.z_eq hT.cup (sub_self _) _ f
  comp_id f := mulCoh_one hT.small hT.z_eq hT.cup (sub_self _) _ f
  assoc f g h := mulCoh_assoc hT.small hT.z_eq hT.cup _ _ _ _ f g h

noncomputable instance (x y : WebCat hT) : AddCommGroup (x ⟶ y) :=
  inferInstanceAs (AddCommGroup (T.Coh x.vac y.vac (shift y.vac - shift x.vac)))

noncomputable instance (x y : WebCat hT) : Module R (x ⟶ y) :=
  inferInstanceAs (Module R (T.Coh x.vac y.vac (shift y.vac - shift x.vac)))

noncomputable instance : Preadditive (WebCat hT) where
  add_comp _ _ _ f f' g := LinearMap.map_add₂ (mulCoh hT.small hT.z_eq hT.cup _ _ _ _) f f' g
  comp_add _ _ _ f g g' := map_add (mulCoh hT.small hT.z_eq hT.cup _ _ _ _ f) g g'

noncomputable instance : Linear R (WebCat hT) where
  smul_comp _ _ _ c f g := LinearMap.map_smul₂ (mulCoh hT.small hT.z_eq hT.cup _ _ _ _) c f g
  comp_smul _ _ _ f c g := map_smul (mulCoh hT.small hT.z_eq hT.cup _ _ _ _ f) c g

lemma comp_eq {x y z : WebCat hT} (f : x ⟶ y) (g : y ⟶ z) :
    f ≫ g = mulCoh hT.small hT.z_eq hT.cup x.vac y.vac z.vac (by ring) f g := rfl

end category

end Thimbles.Model.Theory
