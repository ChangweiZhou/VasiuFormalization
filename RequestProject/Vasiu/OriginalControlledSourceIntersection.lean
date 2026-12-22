import RequestProject.Reuse.GenericSourceIntersection
import RequestProject.Vasiu.ControlledFullPairIntersection
import RequestProject.Vasiu.AbelianSchemeBaseChange

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/- Source-only intersection identification for the genuinely chosen saturated
   cover. No native model or relative structure used. -/
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.ActualStageAtlas.OriginalControlledSource
open StandardModularUniversalProjectiveCurve
variable (R : Type) [CommRing R] [IsNoetherianRing R]
  (i : ThreeDivisibleUnitDrinfeldLevel R)
  (O : (originalPrescribedDrinfeldLimitScheme R).Opens) (A : AbelianSchemeCore O)

abbrev cover := chosenOriginalSaturatedPrincipalCover R i O
abbrev nu := originalControlledFullInclusion R i O
abbrev originalRestriction := A.baseChange (nu R i O)
abbrev pairSource (a b : (cover R i O).Index) :=
  (A.baseChange ((cover R i O).originalPairMap a b)).carrier
abbrev fullPairLeft (a b : (cover R i O).Index) :=
  Spec.map (CommRingCat.ofHom (actualLocalizedFullProductLeft R i
    ((cover R i O).element a) ((cover R i O).element b)))
abbrev fullPairRight (a b : (cover R i O).Index) :=
  Spec.map (CommRingCat.ofHom (actualLocalizedFullProductRight R i
    ((cover R i O).element a) ((cover R i O).element b)))
abbrev pairFullMap (a b : (cover R i O).Index) :=
  fullPairLeft R i O a b ≫ (cover R i O).controlledFullPatchMap a

/- Automatic premise-suggestion exclusion only for this exact certificate. -/
run_cmd Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env "pairFullMap_original"

theorem pairFullMap_original (a b : (cover R i O).Index) :
    pairFullMap R i O a b ≫ nu R i O = (cover R i O).originalPairMap a b :=
  (Category.assoc _ _ _).trans
    ((congrArg (fun f => fullPairLeft R i O a b ≫ f)
      ((cover R i O).controlledFullPatchMap_original a)).trans
      ((cover R i O).originalPair_left a b))

def sourceIntersection (a b : (cover R i O).Index) : Scheme :=
  pullback
    (pullback.fst (originalRestriction R i O A).hom ((cover R i O).controlledFullPatchMap a))
    (pullback.fst (originalRestriction R i O A).hom ((cover R i O).controlledFullPatchMap b))

def psi (a b : (cover R i O).Index) :
    pairSource R i O A a b ≅ sourceIntersection R i O A a b :=
  originalSourceIntersectionIso A.hom (nu R i O)
    (fullPairLeft R i O a b) (fullPairRight R i O a b)
    ((cover R i O).controlledFullPatchMap a) ((cover R i O).controlledFullPatchMap b)
    ((cover R i O).controlledFullPair_isPullback a b)
    ((cover R i O).originalPairMap a b) (pairFullMap_original R i O a b)

/-- The normalization from the original pair restriction to the iterated restriction. -/
def pairNormalizationIso (a b : (cover R i O).Index) :
    pullback (originalRestriction R i O A).hom (pairFullMap R i O a b) ≅
      pairSource R i O A a b :=
  localizedRefinedModelFullIso A.hom (nu R i O) (pairFullMap R i O a b)
    ((cover R i O).originalPairMap a b) (pairFullMap_original R i O a b)

/- Automatic premise-suggestion exclusion only for this exact certificate. -/
run_cmd Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env "psi_fst"

theorem psi_fst (a b : (cover R i O).Index) :
    (psi R i O A a b).hom ≫ pullback.fst _ _ =
      (pairNormalizationIso R i O A a b).inv ≫
        literalModelIntersectionLeft (originalRestriction R i O A).hom
          (fullPairLeft R i O a b) ((cover R i O).controlledFullPatchMap a) :=
  originalSourceIntersectionIso_fst A.hom (nu R i O)
    (fullPairLeft R i O a b) (fullPairRight R i O a b)
    ((cover R i O).controlledFullPatchMap a) ((cover R i O).controlledFullPatchMap b)
    ((cover R i O).controlledFullPair_isPullback a b)
    ((cover R i O).originalPairMap a b) (pairFullMap_original R i O a b)

/- Automatic premise-suggestion exclusion only for this exact certificate. -/
run_cmd Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env "psi_snd"

theorem psi_snd (a b : (cover R i O).Index) :
    (psi R i O A a b).hom ≫ pullback.snd _ _ =
      (pairNormalizationIso R i O A a b).inv ≫
        literalModelIntersectionRight (originalRestriction R i O A).hom
          (fullPairLeft R i O a b) (fullPairRight R i O a b)
          ((cover R i O).controlledFullPatchMap a) ((cover R i O).controlledFullPatchMap b)
          ((cover R i O).controlledFullPair_isPullback a b) :=
  originalSourceIntersectionIso_snd A.hom (nu R i O)
    (fullPairLeft R i O a b) (fullPairRight R i O a b)
    ((cover R i O).controlledFullPatchMap a) ((cover R i O).controlledFullPatchMap b)
    ((cover R i O).controlledFullPair_isPullback a b)
    ((cover R i O).originalPairMap a b) (pairFullMap_original R i O a b)

end VasiuICM.ActualStageAtlas.OriginalControlledSource
