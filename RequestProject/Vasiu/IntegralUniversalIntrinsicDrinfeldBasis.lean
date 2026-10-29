import RequestProject.Vasiu.IntrinsicDrinfeldBasisOfLabeledKernelIso
import RequestProject.Vasiu.IntegralTorsionNineCoproductIso
import RequestProject.Vasiu.IntegralThreeTorsionPrescribedSections

/-! The prescribed original integral universal P,Q form a full intrinsic
Drinfeld basis. This is equality of actual graph-product and kernel ideals,
not merely a coordinate predicate or an unlabeled split torsion statement. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NeronModelInfra GoodReductionJacobian
open scoped CategoryTheory.MonObj
namespace VasiuICM.StandardModularIntegralLevelThree
open WeierstrassCubic IntegralTorsionSections IntegralTorsionComponents
variable (R : Type) [CommRing R]
local instance : (universalCurve R).IsElliptic := universalCurve_isElliptic R
local notation "S" => Spec (CommRingCat.of (CoordinateRing R))
local notation "G" => projectiveCommGroupScheme (universalCurve R)

def universalIntrinsicFirst : SchemeHomOver (𝟙 S) (G).hom :=
  overHomToSchemeHomOver (representedSection R 0 false)

def universalIntrinsicSecond : SchemeHomOver (𝟙 S) (G).hom :=
  overHomToSchemeHomOver (representedSection R 1 false)

@[simp] theorem universalIntrinsicFirst_val : (universalIntrinsicFirst R).val =
    (universalMarkedPresentation R).firstSection := coordinateSection_first R

@[simp] theorem universalIntrinsicSecond_val : (universalIntrinsicSecond R).val =
    (universalMarkedPresentation R).secondSection := coordinateSection_second R

theorem universalIntrinsic_isDrinfeldBasis :
    (G).IsDrinfeldBasisOver 3 (𝟙 S) (universalIntrinsicFirst R) (universalIntrinsicSecond R) := by
  letI : IsSeparated (G).hom := by
    change IsSeparated (structureMorphism (universalCurve R))
    dsimp only [structureMorphism]
    infer_instance
  exact (G).isDrinfeldBasisOver_of_labeledKernelIso
    (universalIntrinsicFirst R) (universalIntrinsicSecond R)
    (intrinsicTorsionNineCoproductIso R)
    (intrinsicTorsionNineCoproductIso_basisTuple R)

end VasiuICM.StandardModularIntegralLevelThree
#print axioms VasiuICM.StandardModularIntegralLevelThree.universalIntrinsicFirst_val
#print axioms VasiuICM.StandardModularIntegralLevelThree.universalIntrinsicSecond_val
#print axioms VasiuICM.StandardModularIntegralLevelThree.universalIntrinsic_isDrinfeldBasis
