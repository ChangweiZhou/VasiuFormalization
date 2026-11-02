import RequestProject.Vasiu.ActualInputGroupInverseCompatibility
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.TypedActualInputGlue
open StandardModularUniversalProjectiveCurve ActualStageAtlas
variable (R : Type) [CommRing R] [IsNoetherianRing R]
  (i : ThreeDivisibleUnitDrinfeldLevel R)
  (O : (originalPrescribedDrinfeldLimitScheme R).Opens) (A : AbelianSchemeCore O)
  (I : OriginalChosenControlledInputs R i O A)





def inputGlobalGroupInverse : inputCarrier R i O A I ⟶ inputCarrier R i O A I :=
  (inputGlue R i O A I).openCover.glueMorphisms
    (inputLocalGroupInverse R i O A I) (inputLocalGroupInverse_overlap R i O A I)

run_cmd Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env "inputGlobalGroupInverse_patch"
theorem inputGlobalGroupInverse_patch (a : (chosenOriginalSaturatedPrincipalCover R i O).Index) :
    inputInclusion R i O A I a ≫ inputGlobalGroupInverse R i O A I =
      inputLocalGroupInverse R i O A I a :=
  (inputGlue R i O A I).openCover.ι_glueMorphisms
    (inputLocalGroupInverse R i O A I) (inputLocalGroupInverse_overlap R i O A I) a
end VasiuICM.TypedActualInputGlue
