import RequestProject.Vasiu.FiniteStagePrimeLocalProperties
import RequestProject.Vasiu.ActualFiniteStagePrimeLocalMap

noncomputable section
namespace VasiuICM.StandardModularIntegralComponentBase
open StandardModularUniversalProjectiveCurve ModularCurveLiteralSemantics

theorem actualModularFiniteStagePrime_local_properties (p : ℕ) (hp : p.Prime)
    (i : ThreeDivisibleUnitDrinfeldLevel (basePrime p hp).localRing)
    (Q : Ideal (originalPrescribedDrinfeldAlgebra (basePrime p hp).localRing i.val i.property).carrier)
    [Q.IsPrime] :
    Module.Flat (FiniteStageCoefficientLocalRing (basePrime p hp).localRing i Q)
      (Localization.AtPrime Q) ∧
    Algebra.EssFiniteType (FiniteStageCoefficientLocalRing (basePrime p hp).localRing i Q)
      (Localization.AtPrime Q) ∧
    Algebra.FormallyUnramified (FiniteStageCoefficientLocalRing (basePrime p hp).localRing i Q)
      (Localization.AtPrime Q) ∧
    Module.FaithfullyFlat (FiniteStageCoefficientLocalRing (basePrime p hp).localRing i Q)
      (Localization.AtPrime Q) ∧
    (IsLocalRing.maximalIdeal (FiniteStageCoefficientLocalRing (basePrime p hp).localRing i Q)).map
      (finiteStageCoefficientLocalMap (basePrime p hp).localRing i Q) =
        IsLocalRing.maximalIdeal (Localization.AtPrime Q) :=
  ⟨finiteStageCoefficientLocal_flat _ i Q,
   finiteStageCoefficientLocal_essFiniteType _ i Q,
   finiteStageCoefficientLocal_formallyUnramified _ i Q,
   finiteStageCoefficientLocal_faithfullyFlat _ i Q,
   finiteStageCoefficientLocal_map_maximalIdeal _ i Q⟩
end VasiuICM.StandardModularIntegralComponentBase
#print axioms VasiuICM.StandardModularIntegralComponentBase.actualModularFiniteStagePrime_local_properties
