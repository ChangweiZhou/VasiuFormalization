import RequestProject.Vasiu.ActualModularStageRegularPair
import RequestProject.Vasiu.ActualModularStageCompletionLocalRing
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
theorem actualModularStageCompletion_exists_parameter_generators
    (hpQ : (p : (originalPrescribedDrinfeldAlgebra (basePrime p hp).localRing i.val i.property).carrier) ∈ Q)
    (hd : 2 ≤ ringKrullDim L) :
    letI := actualModularStageCompletion_localRing p hp h5 i Q
    ∃ f : Polynomial (basePrime p hp).localRing,
      let yc := coefficientParameterLocalMap (basePrime p hp).localRing
        (finiteStageCoefficientPrime (basePrime p hp).localRing i Q)
        (algebraMap (Polynomial (basePrime p hp).localRing)
          (CoefficientParameterLocalRing (basePrime p hp).localRing
            (finiteStageCoefficientPrime (basePrime p hp).localRing i Q)) f)
      let yl := finiteStageCoefficientLocalMap (basePrime p hp).localRing i Q yc
      maximalIdeal L = Ideal.span {(p : L), yl} ∧
      maximalIdeal C = Ideal.span {(p : C), algebraMap L C yl} ∧
      algebraMap L C yl ∈ maximalIdeal C := by
  letI := actualModularStageCompletion_localRing p hp h5 i Q
  have hprod := actualModularStage_exists_regular_pair p hp h5 i Q hpQ hd
  obtain ⟨f, hf, hrest⟩ := hprod
  refine ⟨f, ?_⟩
  dsimp only
  let yc := coefficientParameterLocalMap (basePrime p hp).localRing
    (finiteStageCoefficientPrime (basePrime p hp).localRing i Q)
    (algebraMap (Polynomial (basePrime p hp).localRing)
      (CoefficientParameterLocalRing (basePrime p hp).localRing
        (finiteStageCoefficientPrime (basePrime p hp).localRing i Q)) f)
  let yl := finiteStageCoefficientLocalMap (basePrime p hp).localRing i Q yc
  have hmax : maximalIdeal L = Ideal.span {(p : L), yl} := hrest.2.2.2.1
  have hmap := congrArg (Ideal.map (algebraMap L C)) hmax
  have hj : (maximalIdeal L).map (algebraMap L C) =
      Ideal.span {(p : C), algebraMap L C yl} := by
    simpa only [Ideal.map_span, Set.image_pair, map_natCast] using! hmap
  have hcmax : maximalIdeal C = Ideal.span {(p : C), algebraMap L C yl} :=
    (actualModularStageCompletion_maximalIdeal_readback p hp h5 i Q).trans hj
  refine ⟨hmax, hcmax, ?_⟩
  exact Eq.mpr (congrArg (fun I : Ideal C => algebraMap L C yl ∈ I) hcmax)
    (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
end VasiuICM.StandardModularIntegralComponentBase
#print axioms VasiuICM.StandardModularIntegralComponentBase.actualModularStageCompletion_exists_parameter_generators
