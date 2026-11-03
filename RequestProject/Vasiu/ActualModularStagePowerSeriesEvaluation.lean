import RequestProject.Vasiu.ActualModularStageCompletionMaximalComplete
import RequestProject.Vasiu.ActualModularStageWittCoefficientEmbedding
import RequestProject.Vasiu.ActualModularStageCompletionParameterGenerators
import RequestProject.Vasiu.ActualModularStageCompletedPolynomialSurjection
import RequestProject.Reuse.AdicPowerSeriesEvaluation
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
theorem actualModularStageCompletion_exists_powerSeriesEvaluation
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
      ∃ e : PowerSeries (WittVector p (ResidueField C)) →+* C,
        e = adicPowerSeriesEval (Ideal.span {(p : WittVector p (ResidueField C))}) (maximalIdeal C) ι hf y hy ∧
        (∀ a, e (PowerSeries.C a) = ι a) ∧ e PowerSeries.X = y ∧
        ∀ P : Polynomial (WittVector p (ResidueField C)), e (P : PowerSeries _) = P.eval₂ ι y := by
  letI := actualModularStageCompletion_localRing p hp h5 i Q
  letI := actualModularStageCompletion_residue_charP p hp h5 i Q hpQ
  letI : Fact p.Prime := ⟨hp⟩
  letI := actualModularStageCompletion_maximalComplete p hp h5 i Q
  have hprod := actualModularStageCompletion_exists_completedPolynomialSurjection p hp h5 i Q hpQ hd
  obtain ⟨ι, hi, hres, y, hm, ep, hep, hsurj, hpoly⟩ := hprod
  have hpMem : ι (p : WittVector p (ResidueField C)) ∈ maximalIdeal C :=
    Eq.mpr (congrArg (fun I : Ideal C => ι (p : WittVector p (ResidueField C)) ∈ I) hm)
      (Ideal.subset_span (Set.mem_insert _ _))
  have hy : y ∈ maximalIdeal C :=
    Eq.mpr (congrArg (fun I : Ideal C => y ∈ I) hm)
      (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
  have hf : Ideal.span {(p : WittVector p (ResidueField C))} ≤ (maximalIdeal C).comap ι :=
    ((maximalIdeal C).comap ι).span_singleton_le_iff_mem.mpr hpMem
  exact ⟨ι, hi, hres, y, hm, hf, hy,
    adicPowerSeriesEval (Ideal.span {(p : WittVector p (ResidueField C))}) (maximalIdeal C) ι hf y hy, rfl,
    fun a => adicPowerSeriesEval_C _ _ _ _ _ _ a,
    adicPowerSeriesEval_X _ _ _ _ _ _, fun P => adicPowerSeriesEval_polynomial _ _ _ _ _ _ P⟩
end VasiuICM.StandardModularIntegralComponentBase
