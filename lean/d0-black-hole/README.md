# d0-black-hole

Lean proofs for the paper *The energy of the black hole of D0-branes at order T^(29/5)* (`papers/d0-black-hole`). Library `LeanD0Hole`, Lean 4.37.1, Mathlib v4.37.1.

Section 10.1 of the paper names the theorem in Lean for each statement.

`lean/check.sh further` builds the project and checks the axioms of every declaration. `AxiomCheck.lean` does the same check for this project alone: `lake env lean AxiomCheck.lean`.
