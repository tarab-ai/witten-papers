# Changes

## 1.1.0, 1 January 2027

Three papers are added, each version 1.0.0, with their programs and Lean proofs: hidden-dimensions, proton-decay, d0-black-hole. The fifteen papers do not change. `lean/geomlib` is version 1.1.1.

## 1.0.2, 1 January 2027

The cited sources of all fifteen papers were compared with what the papers say about them. Nineteen places are corrected. **No theorem changes.** One place is in a proof (walls-any-two, the constant in the monotonicity lemma); the proof does not change.

| Paper | Place | Correction |
|---|---|---|
| hausel | definition of the spaces; list of quoted results | The cited theorem of Beauville, Narasimhan and Ramanan covers integral spectral curves only; for all curves Hausel and Pauly are now cited. |
| hausel | independence of degree and weights | The sources prove that the Betti numbers agree, not the diffeomorphism type. The Betti numbers are what the lemma needs. |
| sen-groups | moduli spaces over a finite field | The sources prove a bijection with a space of rational maps, not more. It is enough for counting points. |
| sen-groups | fundamental group | That it is ℤ was called known in general; it is proved for large charges. Sources added. |
| hausel-all | Section 1, the metric at infinity | Three theorems on the decay of the metric are proved for degree 0; this was not said. |
| hausel-even | Section 1 | Hausel stated the conjecture for rank 2 and odd degree, not for all coprime rank and degree. |
| one-bound-state | Section 1, strategy | The comparison of low-energy sequences with the strata is not in the paper of Porrati and Rozenberg. |
| orientifold | reference [R] | Title and date added. |
| bound-states-groups | Section 1 | Lee and Yi do not mention the older bulk value for so(8); it is Fischbacher's. |
| bound-states-groups | comparison with bulk indices | The form of the boundary term is already in Kac and Smilga. |
| no-bound-states | Section 1 | The bulk values of Krauth and Staudacher for so(5), so(7), sp(6) and G₂ do not fit the free form of the boundary term; those of Lee and Yi do. For SU(2), Sethi and Stern derived this form. |
| no-bound-states | Section 1 | The states that Anous and Cogburn follow to mass 0 seem to have nonzero energy at finite mass; they were called ground states. |
| e8-wall | Section 1 | The twisted partition function of Hwang, Kim, Kim and Park also contains, for N_f ≤ 7 and k ≤ 4, the representations of Theorem 1.1 (b). Danielsson and Ferretti gave the model for even k, Kachru and Silverstein for odd k. |
| note-2I-E8 | computer checks | N_W(W_J)/W_J consists of the chains of moves that lead from J back to J; one move in general leads to another set. The programs use the chains. |
| note-2I-E8 | the theory in the wrong row | The mirror quiver needs also Section 5.6 of the cited paper. |
| domain-wall | Section 1 | The formal series for these equations is in Volovich's second paper, not in the first. |
| walls-any-two | monotonicity lemma | The constant c₀ depends on the bounds of the geometry. The proof uses only that it does not depend on the point or on the end. |
| walls-any-two | remark on the number of walls | The binomial number of Acharya and Vafa belongs to the theory compactified on T². |
| thimbles | remark on domain walls | The same. |

In all papers, sentences about how the work was done are removed or reworded, and references are completed.

Programs that the papers name and that were missing here are added: `papers/sen/code`, `papers/hausel-all/code`, `papers/sen-groups/code/referee/checks-analysis` and `checks-counting`, and `layer_cert.out` of the junction paper.

## 1.0.1, 31 December 2026

While the claims of the papers were proved in Lean, thirteen places were found to correct. They are in seven papers, which are now version 1.0.1. **One changes a statement: junction, Theorem 1.2 (b).** The others supply a missing reason, a reference or a more exact wording; no other result changes. The other eight papers remain version 1.0.0.

| Paper | Place | Correction |
|---|---|---|
| junction | **Theorem 1.2 (b)** and its proof | Version 1.0.0 said that the tangent cone is C_HL × ℝ at every point of the singular circle. That is wrong as written: at the point with Im s = aσ it is ρ_σ(C_HL) × ℝ, with ρ_σ(z, v, w) = (z, e^{iσ}v, e^{−iσ}w). The cones are congruent by the circle action, and nothing else depends on the old wording. |
| junction | Theorem 5.8, regularity | The immersion F is claimed to be C¹ in the coordinates (t, x), and its image to be smooth; version 1.0.0 called F itself smooth. |
| junction | Theorem 5.8, uniqueness | The inequality that gives uniqueness in the ball of radius 5.5·10⁻⁹ is added. |
| junction | Proposition 5.5 | The reason why the bound of the cubic term also bounds its trilinear form (Banach) is added. |
| junction | Lemma 4.4 | The reason why the integrals are finite at the cores is added. |
| junction | Lemma 5.7 | The bound c_T ≤ 2.68 for t ≤ 6, which was used, is now printed. |
| one-bound-state | Proposition 3.1 (1) | On the strings, rotations in su(2)_L act through their projection to the fields of the model. |
| one-bound-state | proof of Lemma 5.3 | The case κ = 0 is treated. |
| orientifold | proof of Lemma 4.2 | A reference to a formula of the companion paper is corrected. |
| e8-wall | proof of Theorem 3.1 | The reason why −1 ∈ O(k) acts with the sign that the proof uses is added. |
| sen | definition of K_∞ | The form is defined also for \|Z\| ≤ 1.6 t₀. |
| walls-any-two | set-up of Section 3 | L^p denotes the subspace of the data that have the symmetries. |
| hausel-all | Theorem 20.1 (i) | The form G is weakly closed and in L²; it can be taken smooth. |

New in `lean/`: the library `geomlib` and the projects `bridge`, `walls`, `counts`, `d0d4`.

## 1.0.0, 29 December 2026

The fifteen papers, their programs, and the first Lean proofs.
