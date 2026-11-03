import RequestProject.Vasiu.ActualModularStageCompletionMaximalComplete
import RequestProject.Vasiu.ActualModularStageWittCoefficientEmbedding
import RequestProject.Vasiu.ActualModularStageCompletionParameterGenerators
import RequestProject.Vasiu.ActualModularStageCompletedPolynomialSurjection
import RequestProject.Vasiu.ActualModularStagePowerSeriesEvaluation
import RequestProject.Reuse.AdicPowerSeriesSurjection
import RequestProject.Reuse.WittPowerSeriesMaximalComplete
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
theorem actualModularStageCompletion_exists_powerSeriesSurjection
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
        Function.Surjective e ∧ (∀ a, e (PowerSeries.C a) = ι a) ∧ e PowerSeries.X = y ∧
        ∀ P : Polynomial (WittVector p (ResidueField C)), e (P : PowerSeries _) = P.eval₂ ι y := by
  letI := actualModularStageCompletion_localRing p hp h5 i Q
  letI := actualModularStageCompletion_residue_charP p hp h5 i Q hpQ
  letI : Fact p.Prime := ⟨hp⟩
  letI := actualModularStageCompletion_maximalComplete p hp h5 i Q
  have hprod := actualModularStageCompletion_exists_powerSeriesEvaluation p hp h5 i Q hpQ hd
  obtain ⟨ι, hi, hres, y, hm, hf, hy, e, he, hC, hX, hpoly⟩ := hprod
  letI := actualModularStageCompletion_specialDimTwo_residue_perfect p hp h5 i Q hpQ hd
  letI := witt_maximalIdeal_complete p (ResidueField C)
  have hr : maximalIdeal (WittVector p (ResidueField C)) =
      Ideal.span {(p : WittVector p (ResidueField C))} :=
    (WittVector.irreducible (k := ResidueField C) p).maximalIdeal_eq
  have hs : Function.Surjective ((residue C).comp ι) :=
    Eq.mpr (congrArg (fun f : WittVector p (ResidueField C) →+* ResidueField C =>
      Function.Surjective f) hres) (WittVector.constantCoeff_surjective p)
  have hsurj := adicPowerSeriesEval_surjective (p : WittVector p (ResidueField C))
    hr ι y hm hf hy hs
  have hsurje : Function.Surjective e :=
    Eq.mpr (congrArg (fun f : PowerSeries (WittVector p (ResidueField C)) →+* C =>
      Function.Surjective f) he) hsurj
  exact ⟨ι, hi, hres, y, hm, hf, hy, e, he, hsurje, hC, hX, hpoly⟩
end VasiuICM.StandardModularIntegralComponentBase
