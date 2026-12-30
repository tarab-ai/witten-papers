/-
Context (true and complete): pure mathematics (L² forms on Riemannian manifolds, Hodge theory, in Lean 4).
Nothing here concerns cryptography or security.

The star operator on the forms of all degrees on an oriented manifold of positive dimension, in an oriented
measurable frame: all fields of the structure `HodgeStar` of `lean-core`.
-/
import LeanBridge.Mixed
import LeanCore.HodgeTools
import Geomlib.Manifold.Star.OrientedFrame

open Set Filter MeasureTheory Module Bundle
open scoped Manifold Topology ENNReal ManifoldOrientation

local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace LeanBridge

/-! ### The fibre -/

section fibre

variable {d : ℕ} {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] (𝕜 : Type*) [RCLike 𝕜]
  [InnerProductSpace 𝕜 F] [IsScalarTower ℝ 𝕜 F]

variable (d F) in
/-- The part of degree `q` of the fibre. For `q > d` it is zero. -/
def degreePart (q : ℕ) : Submodule 𝕜 (MixedFibre d F) where
  carrier := {v | ∀ k : Fin (d + 1), (k : ℕ) ≠ q → v k = 0}
  zero_mem' _ _ := rfl
  add_mem' {v w} hv hw k hk := by
    change v k + w k = 0
    rw [hv k hk, hw k hk, add_zero]
  smul_mem' c v hv k hk := by
    change c • v k = 0
    rw [hv k hk, smul_zero]

theorem add_rev (k : Fin (d + 1)) : (k : ℕ) + (k.rev : ℕ) = d := by rw [Fin.val_rev]; omega

variable (F) in
/-- **The star operator** on the forms of all degrees of the Euclidean space. -/
noncomputable def starFibre (o : Orientation ℝ (EuclideanSpace ℝ (Fin d)) (Fin d)) :
    MixedFibre d F →ₗᵢ[𝕜] MixedFibre d F where
  toFun v := WithLp.toLp 2 fun k => hodgeStarₗᵢ o 𝕜 F (add_rev k) (v k.rev)
  map_add' v w := by
    refine PiLp.ext fun k => ?_
    exact map_add (hodgeStarₗᵢ o 𝕜 F (add_rev k)) (v k.rev) (w k.rev)
  map_smul' c v := by
    refine PiLp.ext fun k => ?_
    exact map_smul (hodgeStarₗᵢ o 𝕜 F (add_rev k)) c (v k.rev)
  norm_map' v := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    refine Fintype.sum_equiv Fin.revPerm _ _ fun k => ?_
    exact congrArg (· ^ 2) ((hodgeStarₗᵢ o 𝕜 F (add_rev k)).norm_map (v k.rev))

variable (o : Orientation ℝ (EuclideanSpace ℝ (Fin d)) (Fin d))

theorem starFibre_apply (v : MixedFibre d F) (k : Fin (d + 1)) :
    starFibre F 𝕜 o v k = hodgeStar (F := F) o (add_rev k) (v k.rev) := rfl

theorem starFibre_mem {p : ℕ} (hp : p ≤ d) {v : MixedFibre d F} (hv : v ∈ degreePart d F 𝕜 p) :
    starFibre F 𝕜 o v ∈ degreePart d F 𝕜 (d - p) := fun k hk => by
  rw [starFibre_apply, hv k.rev (by rw [Fin.val_rev]; omega)]
  exact hodgeStar_zero o _

theorem starFibre_starFibre {p : ℕ} {v : MixedFibre d F} (hv : v ∈ degreePart d F 𝕜 p) :
    starFibre F 𝕜 o (starFibre F 𝕜 o v) = ((-1 : 𝕜) ^ (p * (d - p))) • v := by
  refine PiLp.ext fun k => ?_
  have h1 : ∀ j : Fin (d + 1), j = k → ∀ (h : (k : ℕ) + (k.rev : ℕ) = d)
      (h' : (k.rev : ℕ) + (j : ℕ) = d), hodgeStar (F := F) o h (hodgeStar (F := F) o h' (v j)) =
        (-1 : ℝ) ^ ((k : ℕ) * (k.rev : ℕ)) • v k := by
    rintro j rfl h h'
    exact hodgeStar_hodgeStar o _ h' h _
  have h2 : starFibre F 𝕜 o (starFibre F 𝕜 o v) k =
      (-1 : ℝ) ^ ((k : ℕ) * (k.rev : ℕ)) • v k :=
    h1 k.rev.rev (Fin.rev_rev k) (add_rev k) (add_rev k.rev)
  refine h2.trans ?_
  change _ = ((-1 : 𝕜) ^ (p * (d - p))) • v k
  by_cases hk : (k : ℕ) = p
  · subst hk
    rw [show (k.rev : ℕ) = d - k by rw [Fin.val_rev]; omega,
      show ((-1 : 𝕜) ^ ((k : ℕ) * (d - k))) = algebraMap ℝ 𝕜 ((-1) ^ ((k : ℕ) * (d - k))) by simp,
      algebraMap_smul]
  · rw [hv k hk, smul_zero, smul_zero]

end fibre

/-! ### Forms -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [MeasurableSpace M] [BorelSpace M]
  [IsManifold I ∞ M] [BoundarylessManifold I M] [SecondCountableTopology M] [T2Space M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {n : ℕ}
  (𝕜 : Type*) [RCLike 𝕜] [InnerProductSpace 𝕜 F] [IsScalarTower ℝ 𝕜 F] (L : MeasurableFrame I M)

/-- `⟨u, v⟩` is the sum of the products of the parts of each degree. -/
theorem inner_eq_sum (u v : M → MixedFibre (finrank ℝ E) F) (x : M) :
    inner 𝕜 (u x) (v x) = ∑ k : Fin (finrank ℝ E + 1), formInner 𝕜 (part L u k x) (part L v k x) := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← L.inner_inFrame 𝕜, inFrame_part L u k.2, inFrame_part L v k.2]

/-- A function in `L²` whose parts of positive degree are weakly coclosed is coclosed in the sense of
`lean-core`. -/
theorem coclosed_of_forall_part [CompleteSpace F] {u : M → MixedFibre (finrank ℝ E) F}
    (hu : MemLp u 2 (riemannianVolume I M)) (h : ∀ n, MHasWeakCodiff I univ (riemannianVolume I M)
      (part L u (n + 1)) (0 : Form I M F n)) : LeanCore.Coclosed (mixedCalculus 𝕜 L) u := by
  intro β θ hβc hβ hθ hd
  simp only [inner_eq_sum 𝕜 L]
  have hint : ∀ k : Fin (finrank ℝ E + 1),
      Integrable (fun x => formInner 𝕜 (part L u k x) (part L θ k x)) (riemannianVolume I M) :=
    fun k => (memLpForm_part L hu k).integrable_formInner 𝕜 (memLpForm_part L hθ k)
  have key : ∀ m : ℕ, ∫ x, formInner 𝕜 (part L u m x) (part L θ m x) ∂riemannianVolume I M = 0 := by
    rintro (_ | m)
    · rw [integral_congr_ae (g := fun _ => (0 : 𝕜)) ?_, integral_zero]
      filter_upwards [hd.zero_part] with x hx
      rw [hx (mem_univ x)]
      exact formInner_zero_right _
    · have h1 := integral_formInner_eq_of_mhasWeakCodiff 𝕜 (h m) ((memLpForm_part L hu _).locMemLpFormOn
        univ) .zero (hd.deriv m) (memLpForm_part L hβ m) (memLpForm_part L hθ (m + 1)) hβc
        (Eventually.of_forall fun x hx => by
          rw [part_congr L (v := 0) (image_eq_zero_of_notMem_tsupport hx), part_zero]; rfl)
      have h2 : ∀ x, formInner 𝕜 (part L u (m + 1) x) (part L θ (m + 1) x) =
          starRingEnd 𝕜 (formInner 𝕜 (part L θ (m + 1) x) (part L u (m + 1) x)) :=
        fun x => (formInner_conj_symm _ _).symm
      simp only [h2]
      rw [integral_conj, h1]
      simp
  rw [integral_finsetSum _ fun k _ => hint k]
  exact Finset.sum_eq_zero fun k _ => key k

/-- The star operator in an oriented frame, degree by degree. -/
theorem part_starFibre {o : ∀ x : M, Orientation ℝ (TangentSpace I x) (Fin (finrank ℝ E))}
    {o₀ : Orientation ℝ (EuclideanSpace ℝ (Fin (finrank ℝ E))) (Fin (finrank ℝ E))}
    (hL : ∀ x, Orientation.map _ (L.iso x).toLinearEquiv o₀ = o x)
    (u : M → MixedFibre (finrank ℝ E) F) {l k : ℕ} (h : l + k = finrank ℝ E) :
    part L (fun x => starFibre F 𝕜 o₀ (u x)) l = formStar o h (part L u k) := by
  refine L.inFrame_injective (funext fun x => ?_)
  have hl : l < finrank ℝ E + 1 := by omega
  have hk : k < finrank ℝ E + 1 := by omega
  rw [inFrame_part L _ hl, L.inFrame_formStar (hL x) h, inFrame_part L u hk, starFibre_apply]
  have h1 : ∀ j : Fin (finrank ℝ E + 1), j = ⟨k, hk⟩ → ∀ h' : l + (j : ℕ) = finrank ℝ E,
      hodgeStar (F := F) o₀ h' (u x j) = hodgeStar (F := F) o₀ h (u x ⟨k, hk⟩) := by
    rintro j rfl h'; rfl
  exact h1 _ (Fin.ext (by rw [Fin.val_rev]; change _ - (l + 1) = k; omega)) _

/-- The star operator on a form of one degree. -/
theorem starFibre_single {o : ∀ x : M, Orientation ℝ (TangentSpace I x) (Fin (finrank ℝ E))}
    {o₀ : Orientation ℝ (EuclideanSpace ℝ (Fin (finrank ℝ E))) (Fin (finrank ℝ E))}
    (hL : ∀ x, Orientation.map _ (L.iso x).toLinearEquiv o₀ = o x) {l k : ℕ}
    (h : l + k = finrank ℝ E) (ω : Form I M F k) (x : M) :
    starFibre F 𝕜 o₀ (single L ω x) = single L (formStar o h ω) x := by
  refine ext_part L (u := fun x => starFibre F 𝕜 o₀ (single L ω x)) fun m => ?_
  by_cases hm : m = l
  · subst hm; rw [part_starFibre 𝕜 L hL _ h, part_single, part_single]
  rw [part_single_of_ne L _ hm]
  by_cases hm' : m ≤ finrank ℝ E
  · obtain ⟨j, hj⟩ : ∃ j, m + j = finrank ℝ E := ⟨finrank ℝ E - m, by omega⟩
    rw [part_starFibre 𝕜 L hL _ hj, part_single_of_ne L _ (by omega)]
    exact hodgeStar_zero (o x) hj
  · rw [part_of_not_lt L _ (by omega)]

/-- **The star operator**: all fields of the structure of `lean-core`, for an oriented frame. The number
`m` is the dimension. -/
noncomputable def hodgeStarMixed [CompleteSpace F] {m : ℕ} (hm : finrank ℝ E = m)
    {o : ∀ x : M, Orientation ℝ (TangentSpace I x) (Fin (finrank ℝ E))} (ho : IsOrientationOn I o univ)
    {o₀ : Orientation ℝ (EuclideanSpace ℝ (Fin (finrank ℝ E))) (Fin (finrank ℝ E))}
    (hL : ∀ x, Orientation.map _ (L.iso x).toLinearEquiv o₀ = o x) :
    LeanCore.HodgeStar (mixedCalculus (F := F) 𝕜 L) (degreePart (finrank ℝ E) F 𝕜) m where
  st := starFibre F 𝕜 o₀
  st_deg _ hp _ hv := by subst hm; exact starFibre_mem 𝕜 o₀ hp hv
  st_st _ _ _ hv := by subst hm; exact starFibre_starFibre 𝕜 o₀ hv
  closed v hv hd := by
    refine coclosed_of_forall_part 𝕜 L ?_ fun n => ?_
    · exact hv.of_le ((starFibre F 𝕜 o₀).continuous.comp_aestronglyMeasurable hv.aestronglyMeasurable)
        (Eventually.of_forall fun x => ((starFibre F 𝕜 o₀).norm_map _).le)
    by_cases hn : n + 1 ≤ finrank ℝ E
    · obtain ⟨k, hk⟩ : ∃ k, n + 1 + k = finrank ℝ E := ⟨finrank ℝ E - (n + 1), by omega⟩
      rw [part_starFibre 𝕜 L hL v hk]
      have hμ := isLocallyHaarOn_riemannianVolume (I := I) (M := M)
      have h1 : MHasWeakExtDeriv I univ (part L v k) (0 : Form I M F (k + 1)) := by
        have := hd.deriv k
        rwa [part_zero] at this
      have h2 := h1.codiff_formStar ho (h1.locMemLpFormOn_one hμ subset_rfl)
        (h1.weak_dd.locMemLpFormOn_one hμ subset_rfl) hk
      convert h2 using 2 with x
      exact ((congrArg _ (hodgeStar_zero (o x) _)).trans (smul_zero _)).symm
    · rw [part_of_not_lt L _ (by omega)]
      exact .zero isOpen_univ

end LeanBridge
