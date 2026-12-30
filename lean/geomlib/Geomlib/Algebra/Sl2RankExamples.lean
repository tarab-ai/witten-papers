/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Algebra.CompactFormExamples
import Geomlib.Algebra.Sl2Rank

/-!
# The rank of `sl₂`

Context (true and complete): pure mathematics (Lie algebras). Nothing here concerns cryptography or
security.

The hypotheses of `IsSl2Triple.rank_eq_one` hold for the Lie algebra of the traceless `2 × 2`
matrices.
-/

open LieAlgebra

/-- The Lie algebra of the traceless `2 × 2` matrices has rank one. -/
theorem LieAlgebra.SpecialLinear.rank_sl_fin_two : rank ℂ (SpecialLinear.sl (Fin 2) ℂ) = 1 :=
  (distinguished_slTwoE.isSl2Triple slTwoE_ne_zero).rank_eq_one SpecialLinear.finrank_sl_fin_two
