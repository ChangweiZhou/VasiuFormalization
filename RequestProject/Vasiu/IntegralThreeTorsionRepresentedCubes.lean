import RequestProject.Vasiu.IntegralThreeTorsionRepresentedSections
import RequestProject.Vasiu.IntegralThreeTorsionCoordinateKernel

/-! Actual represented-section cubes, derived from the produced intrinsic
tripling-kernel lifts, not from a supplied torsion condition. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace VasiuICM.StandardModularIntegralLevelThree.IntegralTorsionSections
open WeierstrassCubic
variable (R : Type) [CommRing R]
local instance : (universalCurve R).IsElliptic := universalCurve_isElliptic R
local notation "G" => projectiveCommGroupScheme (universalCurve R)
local notation "S" => Spec (CommRingCat.of (CoordinateRing R))

theorem representedSection_cube (k : Fin 4) (s : Bool) :
    representedSection R k s ^ 3 = 1 := by
  have hp : representedSection R k s ≫ (G).mulByNOver 3 = representedSection R k s ^ 3 := by
    rw [CommGroupSchemeOver.mulByNOver,MonObj.comp_pow,Category.comp_id]
  apply Over.OverMorphism.ext
  change (representedSection R k s ^ 3).left = (G).one
  rw [← hp]
  exact IntegralTorsionComponents.coordinateSection_multiplication_three R (k,s)

end VasiuICM.StandardModularIntegralLevelThree.IntegralTorsionSections
#print axioms VasiuICM.StandardModularIntegralLevelThree.IntegralTorsionSections.representedSection_cube
