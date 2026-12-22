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
theorem actualModularStageCompletion_exists_normalizedRamification
    (hpQ : (p : (originalPrescribedDrinfeldAlgebra (basePrime p hp).localRing i.val i.property).carrier) ∈ Q)
    (hd : 2 ≤ ringKrullDim L) :
    letI := actualModularStageCompletion_localRing p hp h5 i Q
    letI := actualModularStageCompletion_residue_charP p hp h5 i Q hpQ
    letI : Fact p.Prime := ⟨hp⟩
    letI : MulAction (MvPowerSeries (Fin 2) (WittVector p (ResidueField C)) ⧸ Ideal.span {((p : MvPowerSeries (Fin 2) (WittVector p (ResidueField C))) - MvPowerSeries.X 0)}) (MvPowerSeries (Fin 2) (WittVector p (ResidueField C)) ⧸ Ideal.span {((p : MvPowerSeries (Fin 2) (WittVector p (ResidueField C))) - MvPowerSeries.X 0)}) := Monoid.toMulAction _
    ∃ e : (MvPowerSeries (Fin 2) (WittVector p (ResidueField C)) ⧸
        Ideal.span {((p : MvPowerSeries (Fin 2) (WittVector p (ResidueField C))) - MvPowerSeries.X 0)}) ≃+* C,
      let mq := (maximalIdeal C).comap e.toRingHom
      (∀ j : Fin 2, Ideal.Quotient.mk _ (MvPowerSeries.X j) ∈ mq) ∧
        (p : MvPowerSeries (Fin 2) (WittVector p (ResidueField C)) ⧸
          Ideal.span {((p : MvPowerSeries (Fin 2) (WittVector p (ResidueField C))) - MvPowerSeries.X 0)}) ∉ (mq ^ (p - 1) : Ideal (MvPowerSeries (Fin 2) (WittVector p (ResidueField C)) ⧸
          Ideal.span {((p : MvPowerSeries (Fin 2) (WittVector p (ResidueField C))) - MvPowerSeries.X 0)})) := by
  letI := actualModularStageCompletion_localRing p hp h5 i Q
  letI := actualModularStageCompletion_residue_charP p hp h5 i Q hpQ
  letI : Fact p.Prime := ⟨hp⟩
  letI : MulAction (MvPowerSeries (Fin 2) (WittVector p (ResidueField C)) ⧸ Ideal.span {((p : MvPowerSeries (Fin 2) (WittVector p (ResidueField C))) - MvPowerSeries.X 0)}) (MvPowerSeries (Fin 2) (WittVector p (ResidueField C)) ⧸ Ideal.span {((p : MvPowerSeries (Fin 2) (WittVector p (ResidueField C))) - MvPowerSeries.X 0)}) := Monoid.toMulAction _
  have hprod := actualModularStageCompletion_exists_finTwoLinearQuotientEquiv p hp h5 i Q hpQ hd
  obtain ⟨ι, hi, hres, y, hm, e, hC, h0, h1⟩ := hprod
  letI := actualModularStageCompletion_specialDimTwo_residue_perfect p hp h5 i Q hpQ hd
  have hpmem : ι (p : WittVector p (ResidueField C)) ∈ maximalIdeal C :=
    Eq.mpr (congrArg (fun I : Ideal C => ι (p : WittVector p (ResidueField C)) ∈ I) hm)
      (Ideal.subset_span (Set.mem_insert _ _))
  have hpmem' : (p : C) ∈ maximalIdeal C := by simpa only [map_natCast] using! hpmem
  have hymem : y ∈ maximalIdeal C :=
    Eq.mpr (congrArg (fun I : Ideal C => y ∈ I) hm)
      (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
  have hn := actualModularStageCompletion_prime_not_mem_maximal_pred_pow p hp h5 i Q
  have hread := finTwoQuotient_ramification p (ResidueField C) C e y h0 h1 hpmem' hymem hn
  exact ⟨e, hread⟩
end VasiuICM.StandardModularIntegralComponentBase
