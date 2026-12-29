import E8Hom.Sixteen
import E8Hom.Serre
import E8Hom.RK
import E8Hom.K0
import E8Hom.K1
import E8Hom.K2
import E8Hom.K3
import E8Hom.K4
import E8Hom.K5
import E8Hom.K6
import E8Hom.K7
import E8Hom.K8
namespace E8Hom
theorem okAll : ∀ q < 9, (D9 q).OK := by
  intro q hq
  interval_cases q
  exacts [ok0, ok1, ok2, ok3, ok4, ok5, ok6, ok7, ok8]
/-- There are sixteen homomorphisms from SL(2,5) to the automorphism group of the 248-dimensional Lie algebra 𝔢₈ over ℂ,
each fixing exactly a 3-dimensional subalgebra spanned by an sl₂-triple, and no two of them are conjugate. -/
theorem at_least_sixteen :
    ∃ ρ : Fin 16 → (Matrix.SpecialLinearGroup (Fin 2) (ZMod 5) →* AutE8),
      (∀ i, Module.finrank ℂ (fixed (ρ i)) = 3 ∧ ∃ h e f : E8, h ∈ fixed (ρ i) ∧ e ∈ fixed (ρ i) ∧ f ∈ fixed (ρ i) ∧
        IsSl2Triple h e f) ∧
      ∀ i j, i ≠ j → ¬ ∃ φ : AutE8, ∀ x, φ * ρ i x * φ⁻¹ = ρ j x :=
  sixteen_of okAll okE1 okE6 okN1 okN6 kWg kWo
end E8Hom
#print axioms E8Hom.at_least_sixteen
#print axioms E8Hom.generate
#print axioms E8Hom.serreX
#print axioms E8Hom.serreY
#print axioms E8Hom.dim
