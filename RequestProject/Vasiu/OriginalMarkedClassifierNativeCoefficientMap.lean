import RequestProject.Vasiu.OriginalMarkedClassifierNativeSections
import RequestProject.Vasiu.NativeCubicBaseChangeCoefficientProjection

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Pin the domain of the literal coefficient projection before composing
native sections, avoiding expansion of a chosen classifier in type inference. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NeronModelInfra
namespace VasiuICM.OriginalMarkedFamily
open StandardModularIntegralLevelThree StandardModularUniversalProjectiveCurve WeierstrassCubic
variable (R : Type) [CommRing R] {T : Type} [CommRing T] [Algebra R T]
variable (M : OriginalMarkedFamily T)

def classifierNativeCoefficientMap :
    projectiveScheme (classifierNativeCurve R M) ⟶ projectiveScheme (StandardModularIntegralLevelThree.universalCurve R) :=
  projectiveCoefficientMap (StandardModularIntegralLevelThree.universalCurve R) (classifierAlgHom R M).toRingHom

theorem classifierNativeCoefficientMap_eq :
    classifierNativeCoefficientMap R M =
      projectiveCoefficientMap (StandardModularIntegralLevelThree.universalCurve R) (classifierAlgHom R M).toRingHom := rfl

@[reassoc] theorem classifierNativeIso_coefficientMap :
    (classifierNativeIso R M).hom ≫ classifierNativeCoefficientMap R M =
      (classifierPullbackIso R M).hom ≫
        pullback.fst (universalAbelianScheme R).hom
          (Spec.map (CommRingCat.ofHom (classifierAlgHom R M).toRingHom)) := by
  rw [classifierNativeIso,Iso.trans_hom,Category.assoc,classifierNativeCoefficientMap_eq]
  exact congrArg (fun a => (classifierPullbackIso R M).hom ≫ a)
    (nativeCubicBaseChange_hom_coefficientMap (StandardModularIntegralLevelThree.universalCurve R) (classifierAlgHom R M).toRingHom)

end VasiuICM.OriginalMarkedFamily
#print axioms VasiuICM.OriginalMarkedFamily.classifierNativeIso_coefficientMap
