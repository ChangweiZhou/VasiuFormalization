import RequestProject.Vasiu.WeierstrassCubicVariableChangeAffineSections
import RequestProject.Vasiu.WeierstrassCubicSecantAffineMapCore

/-! # The actual admissible variable change on the secant localization

The checked affine tensor/localization construction is specialized to the
original coordinate map and its proved unit-scaled X formula.
-/
noncomputable section
namespace VasiuICM.WeierstrassCubic
universe u
variable {A : Type u} [CommRing A]
variable (W : WeierstrassCurve A) (v : WeierstrassCurve.VariableChange A)

def secantVariableChangeMap : SecantRing W →+* SecantRing (v • W) :=
  secantAffineMap W (v • W) (affineVariableChangeAlgHom W v)
    ((v.u : A) ^ 2) v.r (v.u.isUnit.pow 2) (affineVariableChangeRingHom_X W v)

@[simp] theorem secantVariableChangeMap_left (c : AffineCoordinateRing W) :
    secantVariableChangeMap W v (secantLeft W c) =
      secantLeft (v • W) (affineVariableChangeRingHom W v c) :=
  secantAffineMap_left W (v • W) (affineVariableChangeAlgHom W v)
    ((v.u : A) ^ 2) v.r (v.u.isUnit.pow 2) (affineVariableChangeRingHom_X W v) c

@[simp] theorem secantVariableChangeMap_right (c : AffineCoordinateRing W) :
    secantVariableChangeMap W v (secantRight W c) =
      secantRight (v • W) (affineVariableChangeRingHom W v c) :=
  secantAffineMap_right W (v • W) (affineVariableChangeAlgHom W v)
    ((v.u : A) ^ 2) v.r (v.u.isUnit.pow 2) (affineVariableChangeRingHom_X W v) c

@[simp] theorem secantVariableChangeMap_base (a : A) :
    secantVariableChangeMap W v (secantBaseMap W a) = secantBaseMap (v • W) a :=
  secantAffineMap_base W (v • W) (affineVariableChangeAlgHom W v)
    ((v.u : A) ^ 2) v.r (v.u.isUnit.pow 2) (affineVariableChangeRingHom_X W v) a

end VasiuICM.WeierstrassCubic
