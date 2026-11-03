import RequestProject.Vasiu.FiniteStagePrimeLocalData
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra

run_cmd Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env "finiteStageCoefficientLocal_flat"
run_cmd Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env "finiteStageCoefficientLocal_essFiniteType"
run_cmd Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env "finiteStageCoefficientLocal_formallyUnramified"
run_cmd Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env "finiteStageCoefficientLocal_map_maximalIdeal"
run_cmd Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env "finiteStageCoefficientLocal_faithfullyFlat"

noncomputable section
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree
variable (R : Type) [CommRing R] (i : ThreeDivisibleUnitDrinfeldLevel R)
variable (Q : Ideal (originalPrescribedDrinfeldAlgebra R i.val i.property).carrier) [Q.IsPrime]

theorem finiteStageCoefficientLocal_flat :
    Module.Flat (FiniteStageCoefficientLocalRing R i Q) (Localization.AtPrime Q) := by
  letI := finiteStage_coefficientEtale R i
  letI : Module.Flat (CoordinateRing R) (Localization.AtPrime Q) := inferInstance
  exact (Module.flat_iff_of_isLocalization (FiniteStageCoefficientLocalRing R i Q)
    (finiteStageCoefficientPrime R i Q).primeCompl (Localization.AtPrime Q)).mpr inferInstance

theorem finiteStageCoefficientLocal_essFiniteType :
    Algebra.EssFiniteType (FiniteStageCoefficientLocalRing R i Q) (Localization.AtPrime Q) := by
  letI := finiteStage_coefficientEtale R i
  letI : Algebra.EssFiniteType (CoordinateRing R) (Localization.AtPrime Q) :=
    Algebra.EssFiniteType.comp (CoordinateRing R)
      (originalPrescribedDrinfeldAlgebra R i.val i.property).carrier (Localization.AtPrime Q)
  exact Algebra.EssFiniteType.of_comp (CoordinateRing R)
    (FiniteStageCoefficientLocalRing R i Q) (Localization.AtPrime Q)

theorem finiteStageCoefficientLocal_formallyUnramified :
    Algebra.FormallyUnramified (FiniteStageCoefficientLocalRing R i Q) (Localization.AtPrime Q) := by
  letI := finiteStage_coefficientEtale R i
  letI : Algebra.FormallyUnramified (CoordinateRing R) (Localization.AtPrime Q) :=
    Algebra.FormallyUnramified.comp (CoordinateRing R)
      (originalPrescribedDrinfeldAlgebra R i.val i.property).carrier (Localization.AtPrime Q)
  exact Algebra.FormallyUnramified.of_restrictScalars (CoordinateRing R)
    (FiniteStageCoefficientLocalRing R i Q) (Localization.AtPrime Q)

theorem finiteStageCoefficientLocal_map_maximalIdeal :
    (IsLocalRing.maximalIdeal (FiniteStageCoefficientLocalRing R i Q)).map
      (algebraMap (FiniteStageCoefficientLocalRing R i Q) (Localization.AtPrime Q)) =
        IsLocalRing.maximalIdeal (Localization.AtPrime Q) := by
  letI := finiteStageCoefficientLocal_essFiniteType R i Q
  letI := finiteStageCoefficientLocal_formallyUnramified R i Q
  letI : IsLocalHom (algebraMap (FiniteStageCoefficientLocalRing R i Q)
      (Localization.AtPrime Q)) := finiteStageCoefficientLocal_isLocalHom R i Q
  exact Algebra.FormallyUnramified.map_maximalIdeal

theorem finiteStageCoefficientLocal_faithfullyFlat :
    Module.FaithfullyFlat (FiniteStageCoefficientLocalRing R i Q) (Localization.AtPrime Q) := by
  letI := finiteStageCoefficientLocal_flat R i Q
  letI : IsLocalHom (algebraMap (FiniteStageCoefficientLocalRing R i Q)
      (Localization.AtPrime Q)) := finiteStageCoefficientLocal_isLocalHom R i Q
  exact Module.FaithfullyFlat.of_flat_of_isLocalHom
end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.finiteStageCoefficientLocal_flat
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.finiteStageCoefficientLocal_essFiniteType
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.finiteStageCoefficientLocal_formallyUnramified
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.finiteStageCoefficientLocal_map_maximalIdeal
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.finiteStageCoefficientLocal_faithfullyFlat
