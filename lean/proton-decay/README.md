# proton-decay

Lean proofs for the paper *The lifetime of the proton in M-theory on manifolds of G₂ holonomy* (`papers/proton-decay`). Library `LeanProton`, Lean 4.37.1, Mathlib v4.37.1, and `lean/geomlib`.

Section 13.1 of the paper names the theorem in Lean for each statement and its hypotheses.

`lean/check.sh further` builds the project and checks the axioms of every declaration. `AxiomCheck.lean` does the same check for this project alone: `lake env lean AxiomCheck.lean`.
