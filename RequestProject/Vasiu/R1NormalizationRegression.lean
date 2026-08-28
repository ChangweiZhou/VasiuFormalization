import RequestProject.Conditional.SchemeNormalization

/-!
# R1 normalization regression

This fixture checks the actual normalization edge used by the arithmetic model
path: affine number-field finiteness, the defining normalization property, and
the smooth-base-change comparison.  It does not replace the source-specific
normalization of a Shimura model with an arbitrary proposition.
-/

namespace VasiuICM

universe u

open AlgebraicGeometry CategoryTheory
open SchemeNormalization
open AffineNormalization

theorem affine_number_field_normalization_is_finite
    (K : Type) [Field K] [NumberField K] :
    FiniteNormalizationTheorem (affineData ℤ K) :=
  finiteNormalizationTheorem_numberField K

theorem affine_normalization_is_the_constructed_normalization
    (A L : Type u) [CommRing A] [CommRing L] [Algebra A L] :
    IsNormalizationOfIn
      (specGenericMorphism A L)
      (normalizationMorphism A L) :=
  isNormalizationOfIn_normalizationMorphism A L

theorem normalization_commutes_with_smooth_base_change
    {X Y Y' : Scheme.{u}} (g : X ⟶ Y)
    [QuasiCompact g] [QuasiSeparated g] (h : Y' ⟶ Y) [Smooth h] :
    IsIso (g.normalizationPullback h) :=
  normalization_smoothBaseChange g h

end VasiuICM
