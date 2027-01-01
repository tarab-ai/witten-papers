# hidden-dimensions

Lean proofs for the paper *One limit for the hidden dimensions: the lowest mass times the size, and sphere packing* (`papers/hidden-dimensions`). Library `LeanHidden`, Lean 4.37.1, Mathlib v4.37.1, and `lean/geomlib`.

Section 12.1 of the paper names the theorem in Lean for each statement and its hypotheses.

`lean/check.sh further` builds the project and checks the axioms of every declaration. `AxiomCheck.lean` does the same check for this project alone: `lake env lean AxiomCheck.lean`.
