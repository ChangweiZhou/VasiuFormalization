import RequestProject.Vasiu.FiniteStagePrimeLocalProperties
import RequestProject.Vasiu.StandardModularReflexPrimeBase

run_cmd Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env "actualFiniteStageCoefficientLocalMap_eq"
run_cmd Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env "actualFiniteStageCoefficientLocalMap_maximalIdeal"

noncomputable section
namespace VasiuICM.StandardModularIntegralComponentBase
open StandardModularUniversalProjectiveCurve ModularCurveLiteralSemantics
variable (p : ℕ) (hp : p.Prime)
variable (i : ThreeDivisibleUnitDrinfeldLevel (basePrime p hp).localRing)
variable (Q : Ideal (originalPrescribedDrinfeldAlgebra (basePrime p hp).localRing i.val i.property).carrier)
variable [Q.IsPrime]

abbrev actualFiniteStageCoefficientLocalMap :
    FiniteStageCoefficientLocalRing (basePrime p hp).localRing i Q →+* Localization.AtPrime Q :=
  finiteStageCoefficientLocalMap (basePrime p hp).localRing i Q

theorem actualFiniteStageCoefficientLocalMap_eq :
    actualFiniteStageCoefficientLocalMap p hp i Q =
      finiteStageCoefficientLocalMap (basePrime p hp).localRing i Q := rfl

theorem actualFiniteStageCoefficientLocalMap_maximalIdeal :
    Ideal.map (R := FiniteStageCoefficientLocalRing (basePrime p hp).localRing i Q)
      (S := Localization.AtPrime Q)
      (actualFiniteStageCoefficientLocalMap p hp i Q)
      (IsLocalRing.maximalIdeal (FiniteStageCoefficientLocalRing (basePrime p hp).localRing i Q)) =
        IsLocalRing.maximalIdeal (Localization.AtPrime Q) :=
  finiteStageCoefficientLocal_map_maximalIdeal (basePrime p hp).localRing i Q
end VasiuICM.StandardModularIntegralComponentBase
#print axioms VasiuICM.StandardModularIntegralComponentBase.actualFiniteStageCoefficientLocalMap_eq
#print axioms VasiuICM.StandardModularIntegralComponentBase.actualFiniteStageCoefficientLocalMap_maximalIdeal
