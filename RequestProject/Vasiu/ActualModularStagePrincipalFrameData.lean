import RequestProject.Reuse.PrincipalFrobeniusFrameData
import RequestProject.Reuse.WittFrobeniusFlat
import RequestProject.Vasiu.ActualModularStageFinTwoLinearQuotient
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


include h5 in
theorem actualModularStageCompletion_exists_principalFrameData
    (hpQ : (p : (originalPrescribedDrinfeldAlgebra (basePrime p hp).localRing i.val i.property).carrier) ∈ Q)
    (hd : 2 ≤ ringKrullDim L) :
    letI := actualModularStageCompletion_localRing p hp h5 i Q
    letI := actualModularStageCompletion_residue_charP p hp h5 i Q hpQ
    letI : Fact p.Prime := ⟨hp⟩
    letI := actualModularStageCompletion_specialDimTwo_residue_perfect p hp h5 i Q hpQ hd
    ∃ ι : WittVector p (ResidueField C) →+* C,
      Function.Injective ι ∧ (residue C).comp ι = WittVector.constantCoeff ∧
      ∃ y : C, maximalIdeal C = Ideal.span {ι (p : WittVector p (ResidueField C)), y} ∧
      ∃ e : (MvPowerSeries (Fin 2) (WittVector p (ResidueField C)) ⧸
        Ideal.span {((p : MvPowerSeries (Fin 2) (WittVector p (ResidueField C))) - MvPowerSeries.X 0)}) ≃+* C,
        (∀ a, e (Ideal.Quotient.mk _ (MvPowerSeries.C a)) = ι a) ∧
        e (Ideal.Quotient.mk _ (MvPowerSeries.X (0 : Fin 2))) = (p : C) ∧
        e (Ideal.Quotient.mk _ (MvPowerSeries.X (1 : Fin 2))) = y ∧
        ∃ F : PrincipalFrobeniusFrameData p
          (MvPowerSeries (Fin 2) (WittVector p (ResidueField C)))
          ((p : MvPowerSeries (Fin 2) (WittVector p (ResidueField C))) - MvPowerSeries.X 0)
          (wittPowerSeriesFrobenius 2 p (ResidueField C)),
          F.divided = wittFinTwoDividedFrobenius p (ResidueField C) ∧
            (wittPowerSeriesFrobenius 2 p (ResidueField C)).Flat := by
  letI := actualModularStageCompletion_localRing p hp h5 i Q
  letI := actualModularStageCompletion_residue_charP p hp h5 i Q hpQ
  letI : Fact p.Prime := ⟨hp⟩
  letI := actualModularStageCompletion_maximalComplete p hp h5 i Q
  letI := actualModularStageCompletion_specialDimTwo_residue_perfect p hp h5 i Q hpQ hd
  have hprod := actualModularStageCompletion_exists_finTwoLinearQuotientEquiv p hp h5 i Q hpQ hd
  obtain ⟨ι, hi, hres, y, hm, e, hC, h0, h1⟩ := hprod
  exact ⟨ι, hi, hres, y, hm, e, hC, h0, h1,
    wittFinTwoFrameData p (ResidueField C), rfl,
    wittFrobenius_ringHom_flat 2 p (ResidueField C)⟩
end VasiuICM.StandardModularIntegralComponentBase
