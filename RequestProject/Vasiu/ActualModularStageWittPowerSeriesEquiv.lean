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
theorem actualModularStageCompletion_exists_wittPowerSeriesEquiv
    (hpQ : (p : (originalPrescribedDrinfeldAlgebra (basePrime p hp).localRing i.val i.property).carrier) ∈ Q)
    (hd : 2 ≤ ringKrullDim L) :
    letI := actualModularStageCompletion_localRing p hp h5 i Q
    letI := actualModularStageCompletion_residue_charP p hp h5 i Q hpQ
    letI : Fact p.Prime := ⟨hp⟩
    letI := actualModularStageCompletion_maximalComplete p hp h5 i Q
    ∃ ι : WittVector p (ResidueField C) →+* C,
      Function.Injective ι ∧ (residue C).comp ι = WittVector.constantCoeff ∧
      ∃ y : C, maximalIdeal C = Ideal.span {ι (p : WittVector p (ResidueField C)), y} ∧
      ∃ hf : Ideal.span {(p : WittVector p (ResidueField C))} ≤ (maximalIdeal C).comap ι,
      ∃ hy : y ∈ maximalIdeal C,
      ∃ e : PowerSeries (WittVector p (ResidueField C)) ≃+* C,
        e.toRingHom = adicPowerSeriesEval (Ideal.span {(p : WittVector p (ResidueField C))})
          (maximalIdeal C) ι hf y hy ∧
        (∀ a, e (PowerSeries.C a) = ι a) ∧ e PowerSeries.X = y ∧
        ∀ P : Polynomial (WittVector p (ResidueField C)), e (P : PowerSeries _) = P.eval₂ ι y := by
  letI := actualModularStageCompletion_localRing p hp h5 i Q
  letI := actualModularStageCompletion_residue_charP p hp h5 i Q hpQ
  letI : Fact p.Prime := ⟨hp⟩
  letI := actualModularStageCompletion_maximalComplete p hp h5 i Q
  have hprod := actualModularStageCompletion_exists_powerSeriesSurjection p hp h5 i Q hpQ hd
  obtain ⟨ι, hi, hres, y, hm, hf, hy, e, he, hs, hC, hX, hpoly⟩ := hprod
  letI := actualModularStageCompletion_specialDimTwo_residue_perfect p hp h5 i Q hpQ hd
  have hdim : 2 ≤ ringKrullDim C :=
    hd.trans_eq (actualModularStageCompletion_dimension_eq p hp h5 i Q).symm
  have hinj := surjective_dimension_two_injective (PowerSeries (WittVector p (ResidueField C))) C
    e hs (witt_powerSeries_dimension_le_two p (ResidueField C)) hdim
  exact ⟨ι, hi, hres, y, hm, hf, hy, RingEquiv.ofBijective e ⟨hinj, hs⟩,
    he, hC, hX, hpoly⟩
end VasiuICM.StandardModularIntegralComponentBase
