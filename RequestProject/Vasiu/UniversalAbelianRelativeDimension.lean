import RequestProject.Vasiu.StandardModularUniversalAbelianScheme
import RequestProject.Vasiu.StandardModularUniversalProjectiveRelativeDimension

/-! Relative dimension one for the actual native universal abelian scheme.
This supplies geometry only; no integral intrinsic marking is asserted here. -/
noncomputable section
open AlgebraicGeometry
namespace VasiuICM.StandardModularUniversalProjectiveCurve
variable (R : Type) [CommRing R]
instance universalAbelianScheme_smoothOfRelativeDimension :
    SmoothOfRelativeDimension 1 (universalAbelianScheme R).hom :=
  projectiveCurveToBase_smoothOfRelativeDimension R
end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.universalAbelianScheme_smoothOfRelativeDimension
