import RequestProject.Vasiu.ActualModularStageCompletionNoetherian
import RequestProject.Reuse.FlatLocalNumericalRegularityTransfer

noncomputable section
namespace VasiuICM.StandardModularIntegralComponentBase
open ModularCurveLiteralSemantics IsLocalRing StandardModularIntegralLevelThree
open StandardModularUniversalProjectiveCurve
variable (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p)
variable (i : ThreeDivisibleUnitDrinfeldLevel (basePrime p hp).localRing)
variable (Q : Ideal (originalPrescribedDrinfeldAlgebra (basePrime p hp).localRing i.val i.property).carrier)
variable [Q.IsPrime]
local notation "L" => Localization.AtPrime Q
local notation "m" => maximalIdeal L
local notation "C" => AdicCompletion m L
local notation "J" => Ideal.map (algebraMap L C) m

include h5 in
theorem actualModularStageCompletion_isLocalHom :
    letI := actualModularStageCompletion_localRing p hp h5 i Q
    IsLocalHom (algebraMap L C) := by
  letI := actualModularStageCompletion_localRing p hp h5 i Q
  have hm := (actualModularStageCompletion_maximalIdeal_readback p hp h5 i Q).symm
  exact ((IsLocalRing.local_hom_TFAE (algebraMap L C)).out 3 1).mp hm.le

include h5 in
theorem actualModularStageCompletion_generator_height_eq :
    letI := actualModularStageCompletion_localRing p hp h5 i Q
    ((maximalIdeal C).spanFinrank : ℕ∞) = (maximalIdeal C).height := by
  letI := actualModularStageCompletion_localRing p hp h5 i Q
  letI := actualModularFiniteStageLocal_noetherian p hp h5 i Q
  letI := actualModularStageCompletion_noetherian p hp h5 i Q
  letI := actualModularStageCompletion_flat p hp h5 i Q
  letI := actualModularStageCompletion_isLocalHom p hp h5 i Q
  exact flatLocal_generator_height_eq L C
    (actualModularStageCompletion_maximalIdeal_readback p hp h5 i Q).symm
    (actualModularFiniteStageLocal_generator_height_eq p hp h5 i Q)

include h5 in
theorem actualModularStageCompletion_maximalIdeal_height :
    letI := actualModularStageCompletion_localRing p hp h5 i Q
    (maximalIdeal C).height = (maximalIdeal L).height := by
  letI := actualModularStageCompletion_localRing p hp h5 i Q
  letI := actualModularFiniteStageLocal_noetherian p hp h5 i Q
  letI := actualModularStageCompletion_noetherian p hp h5 i Q
  letI := actualModularStageCompletion_flat p hp h5 i Q
  letI := actualModularStageCompletion_isLocalHom p hp h5 i Q
  exact flatLocal_maximalIdeal_height L C
    (actualModularStageCompletion_maximalIdeal_readback p hp h5 i Q).symm
end VasiuICM.StandardModularIntegralComponentBase
#print axioms VasiuICM.StandardModularIntegralComponentBase.actualModularStageCompletion_isLocalHom
#print axioms VasiuICM.StandardModularIntegralComponentBase.actualModularStageCompletion_generator_height_eq
#print axioms VasiuICM.StandardModularIntegralComponentBase.actualModularStageCompletion_maximalIdeal_height
