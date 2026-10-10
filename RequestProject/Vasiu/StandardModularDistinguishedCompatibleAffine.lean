import RequestProject.Vasiu.StandardModularDistinguishedCompatibleLevel
import RequestProject.Vasiu.StandardModularDistinguishedCompatibleAux

/-! # Affineness of the actual prescribed-marking fibre -/

noncomputable section
open AlgebraicGeometry

namespace VasiuICM.StandardModularDistinguishedCompatible
open StandardModularIntegralLevelThree

variable (R : Type) [CommRing R]

instance fibre_affine (i : Level R) : IsAffine (fibre R i) :=
  Aux.affineSourceOfFinite
    (X := fibre R i) (S := Spec (CommRingCat.of (CoordinateRing R)))
    (struct R i) (struct_finite R i)

end VasiuICM.StandardModularDistinguishedCompatible

#check VasiuICM.StandardModularDistinguishedCompatible.fibre_affine
