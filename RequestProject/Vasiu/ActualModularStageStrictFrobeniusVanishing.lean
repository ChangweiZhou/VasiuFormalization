import RequestProject.Vasiu.ActualModularStageNormalizedRamification
import RequestProject.Reuse.FinTwoStrictFrobeniusVanishing
import RequestProject.Vasiu.ActualModularStageFinTwoLinearQuotient
import RequestProject.Vasiu.ActualModularStageCompletionPrimeReadbacks
import RequestProject.Reuse.FinTwoQuotientRamification
import RequestProject.Reuse.FinTwoLinearQuotientComposition
import RequestProject.Vasiu.ActualModularStageWittPowerSeriesEquiv
import RequestProject.Reuse.FinTwoLinearQuotientReadbacks
import RequestProject.Vasiu.ActualModularStageCompletionMaximalComplete
import RequestProject.Vasiu.ActualModularStageWittCoefficientEmbedding
import RequestProject.Vasiu.ActualModularStageCompletionParameterGenerators
import RequestProject.Vasiu.ActualModularStageCompletedPolynomialSurjection
import RequestProject.Vasiu.ActualModularStagePowerSeriesEvaluation
import RequestProject.Reuse.AdicPowerSeriesSurjection
import RequestProject.Reuse.WittPowerSeriesMaximalComplete
import RequestProject.Vasiu.ActualModularStagePowerSeriesSurjection
import RequestProject.Vasiu.ActualModularStageCompletionDimension
import RequestProject.Reuse.WittPowerSeriesDimension
import RequestProject.Reuse.SurjectiveDimensionKernelZero
noncomputable section
universe u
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


-- Actual ring-side strict Frobenius vanishing; no group/module association asserted.
include h5 in
theorem actualModularStageCompletion_strictFrobeniusVanishing
    (hpQ : (p : (originalPrescribedDrinfeldAlgebra (basePrime p hp).localRing i.val i.property).carrier) ∈ Q)
    (hd : 2 ≤ ringKrullDim L) :
    letI := actualModularStageCompletion_localRing p hp h5 i Q
    letI := actualModularStageCompletion_residue_charP p hp h5 i Q hpQ
    letI : Fact p.Prime := ⟨hp⟩
    letI := actualModularStageCompletion_specialDimTwo_residue_perfect p hp h5 i Q hpQ hd
    FinTwoStrictFrobeniusVanishing.{u} p (ResidueField C) := by
  letI := actualModularStageCompletion_localRing p hp h5 i Q
  letI := actualModularStageCompletion_residue_charP p hp h5 i Q hpQ
  letI : Fact p.Prime := ⟨hp⟩
  letI := actualModularStageCompletion_specialDimTwo_residue_perfect p hp h5 i Q hpQ hd
  have hprod := actualModularStageCompletion_exists_normalizedRamification p hp h5 i Q hpQ hd
  obtain ⟨e, hX, hn⟩ := hprod
  exact finTwoStrictFrobeniusVanishing_of_ramification p (ResidueField C)
    ((maximalIdeal C).comap e.toRingHom) hX hn
end VasiuICM.StandardModularIntegralComponentBase
