import RequestProject.Vasiu.ActualModularStageCompletionMaximalComplete
import RequestProject.Vasiu.ActualModularStageWittCoefficientEmbedding
import RequestProject.Vasiu.ActualModularStageCompletionParameterGenerators
import RequestProject.Reuse.CompletedPolynomialParameterSurjection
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
theorem actualModularStageCompletion_exists_completedPolynomialSurjection
    (hpQ : (p : (originalPrescribedDrinfeldAlgebra (basePrime p hp).localRing i.val i.property).carrier) ∈ Q)
    (hd : 2 ≤ ringKrullDim L) :
    letI := actualModularStageCompletion_localRing p hp h5 i Q
    letI := actualModularStageCompletion_residue_charP p hp h5 i Q hpQ
    letI : Fact p.Prime := ⟨hp⟩
    letI := actualModularStageCompletion_maximalComplete p hp h5 i Q
    ∃ ι : WittVector p (ResidueField C) →+* C,
      Function.Injective ι ∧ (residue C).comp ι = WittVector.constantCoeff ∧
      ∃ y : C, ∃ hm : maximalIdeal C = Ideal.span {ι (p : WittVector p (ResidueField C)), y},
      ∃ e : AdicCompletion (polynomialParameterIdeal (WittVector p (ResidueField C)) p)
          (Polynomial (WittVector p (ResidueField C))) →+* C,
        e = completedPolynomialParameterMap (WittVector p (ResidueField C)) C p ι y hm ∧
        Function.Surjective e ∧
        ∀ P : Polynomial (WittVector p (ResidueField C)),
          e (AdicCompletion.of _ _ P) = polynomialParameterEval (WittVector p (ResidueField C)) C ι y P := by
  letI := actualModularStageCompletion_localRing p hp h5 i Q
  letI := actualModularStageCompletion_residue_charP p hp h5 i Q hpQ
  letI : Fact p.Prime := ⟨hp⟩
  letI := actualModularStageCompletion_maximalComplete p hp h5 i Q
  have hcoef := actualModularStageCompletion_wittCoefficientEmbedding p hp h5 i Q hpQ hd
  obtain ⟨ι, hi, hres⟩ := hcoef
  have hpar := actualModularStageCompletion_exists_parameter_generators p hp h5 i Q hpQ hd
  obtain ⟨f, hf⟩ := hpar
  let yc := coefficientParameterLocalMap (basePrime p hp).localRing
    (finiteStageCoefficientPrime (basePrime p hp).localRing i Q)
    (algebraMap (Polynomial (basePrime p hp).localRing)
      (CoefficientParameterLocalRing (basePrime p hp).localRing
        (finiteStageCoefficientPrime (basePrime p hp).localRing i Q)) f)
  let y := algebraMap L C (finiteStageCoefficientLocalMap (basePrime p hp).localRing i Q yc)
  have hy : maximalIdeal C = Ideal.span {(p : C), y} := hf.2.1
  have hm : maximalIdeal C = Ideal.span {ι (p : WittVector p (ResidueField C)), y} := by
    simpa only [map_natCast] using! hy
  have hs : Function.Surjective ((residue C).comp ι) := by
    exact Eq.mpr (congrArg (fun f : WittVector p (ResidueField C) →+* ResidueField C =>
      Function.Surjective f) hres) (WittVector.constantCoeff_surjective p)
  exact ⟨ι, hi, hres, y, hm,
    completedPolynomialParameterMap (WittVector p (ResidueField C)) C p ι y hm,
    rfl, completedPolynomialParameterMap_surjective _ _ _ _ _ _ hs,
    fun P => completedPolynomialParameterMap_of _ _ _ _ _ _ P⟩
end VasiuICM.StandardModularIntegralComponentBase
#print axioms VasiuICM.StandardModularIntegralComponentBase.actualModularStageCompletion_exists_completedPolynomialSurjection
