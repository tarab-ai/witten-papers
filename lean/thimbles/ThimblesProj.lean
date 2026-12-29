-- Context (true and complete): mathematics, homological algebra and algebraic geometry of projective space, from a study of two-dimensional supersymmetric field theories (Gaiotto-Moore-Witten, arXiv:1506.04087). Nothing here concerns cryptography, code-breaking or security.
import ThimblesProj.Main

/-!
# Theorem 2 of the paper: the algebra of the thimbles and projective space

See `README-proj.md`.  Without hypotheses: `theorem2_graded`, `Rep.presentation`, `hom_homology`,
`hom_finrank`.  With the hypothesis `SerreData`: `SerreData.theorem2`.
-/

-- P1: Koszul complex
#print axioms ThimblesProj.euler_euler
#print axioms ThimblesProj.koszul_exact
#print axioms ThimblesProj.koszul_exact_deg
-- P2: B by generators and relations
#print axioms ThimblesProj.stdRep
#print axioms ThimblesProj.Rep.presentation
#print axioms ThimblesProj.Rep.ofUnits
-- P3, P4: B and the graded modules
#print axioms ThimblesProj.homEquiv
#print axioms ThimblesProj.hom_eq_zero
#print axioms ThimblesProj.Phi_fullyFaithful
#print axioms ThimblesProj.algEquiv
#print axioms ThimblesProj.hom_homology
#print axioms ThimblesProj.hom_free
#print axioms ThimblesProj.hom_finrank
#print axioms ThimblesProj.theorem2_graded
-- P5: with the hypothesis `SerreData`
#print axioms ThimblesProj.SerreData.map_bijective
#print axioms ThimblesProj.SerreData.ext_eq_zero
#print axioms ThimblesProj.Sheafification.generates_iff
#print axioms ThimblesProj.Sheafification.triangEnvelope_eq
#print axioms ThimblesProj.SerreData.theorem2
