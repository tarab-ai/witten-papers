/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
import Mathlib.Algebra.Homology.DerivedCategory.Linear
import Mathlib.Algebra.Homology.ShortComplex.Linear
import Mathlib.CategoryTheory.Localization.Linear

/-!
# Homology is linear

Let `A` be an `R`-linear abelian category. Mathlib knows that the derived category of `A` is
`R`-linear, and that the homology functors are additive. Here we show that they are `R`-linear, on
complexes and on the derived category.

## Main results

* `HomologicalComplex.homologyFunctor_linear`: the homology functors on complexes.
* `DerivedCategory.homologyFunctor_linear`: the homology functors on the derived category.
-/

open CategoryTheory

universe w v u u'

variable {R : Type u'} [Ring R] {A : Type u} [Category.{v} A]

/-- The homology of a multiple of a morphism of complexes is the multiple of the homology. -/
instance HomologicalComplex.homologyFunctor_linear [Preadditive A] [Linear R A]
    [CategoryWithHomology A] {ι : Type*} (c : ComplexShape ι) (n : ι) :
    (homologyFunctor A c n).Linear R where
  map_smul f r := ShortComplex.homologyMap_smul ((shortComplexFunctor A c n).map f) r

/-- The homology of a multiple of a morphism of the derived category is the multiple of the
homology. -/
instance DerivedCategory.homologyFunctor_linear [Abelian A] [Linear R A] [HasDerivedCategory.{w} A]
    (n : ℤ) : (homologyFunctor A n).Linear R := by
  have h : (Q ⋙ homologyFunctor A n).Linear R :=
    Functor.linear_of_iso R (homologyFunctorFactors A n).symm
  exact (Localization.functor_linear_iff Q (HomologicalComplex.quasiIso A (.up ℤ)) R
    (Q ⋙ homologyFunctor A n) (homologyFunctor A n)).1 h
