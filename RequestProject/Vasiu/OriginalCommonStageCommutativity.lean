import RequestProject.Vasiu.OriginalSixLawsFixedModelEventually
import RequestProject.Vasiu.CoefficientPairTransitionComparison
import RequestProject.Vasiu.OperationPairSymmetryNaturality
import RequestProject.Vasiu.CartesianOperationPullback
import RequestProject.Vasiu.CoefficientStageLawReflection

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
namespace VasiuICM.AbelianSchemeCore.OriginalCoefficientOperationData
variable {R D : Type u} [CommRing R] [CommRing D] [Algebra D R]
  {A : AbelianSchemeCore (Spec (.of R))}
  {X0 : Scheme.{u}} {p0 : X0 ⟶ Spec (.of D)}
  {e : pullback p0 (Spec.map (CommRingCat.ofHom (algebraMap D R))) ≅ A.carrier}
  {he : e.inv ≫ pullback.snd _ _ = A.hom}
  {j k : (FiniteCoefficientIndex D R)ᵒᵖ}
  (O : A.OriginalCoefficientOperationData p0 e he j) (h : k ⟶ j)

theorem commutativity_at_common_stage
    (heq : finiteCoefficientBaseChangeTransition (pullback.fst p0 p0 ≫ p0) h ≫
        O.groupLawLeft (.inr false) ≫ pullback.fst p0 ((finiteCoefficientSpecStructure D R).app j) =
      finiteCoefficientBaseChangeTransition (pullback.fst p0 p0 ≫ p0) h ≫
        O.groupLawRight (.inr false) ≫ pullback.fst p0 ((finiteCoefficientSpecStructure D R).app j)) :
    let H := finiteCoefficientBaseChangeTransition_isPullback p0 h
    let m := cartesianOperationMul H O.mul O.mul_hom
    (pullbackSymmetry (pullback.snd p0 ((finiteCoefficientSpecStructure D R).app k))
      (pullback.snd p0 ((finiteCoefficientSpecStructure D R).app k))).hom ≫ m = m := by
  dsimp only
  let H := finiteCoefficientBaseChangeTransition_isPullback p0 h
  let pk := pullback.snd p0 ((finiteCoefficientSpecStructure D R).app k)
  let pj := pullback.snd p0 ((finiteCoefficientSpecStructure D R).app j)
  let m := cartesianOperationMul H O.mul O.mul_hom
  let E := relativeProductBaseChangeIso p0 ((finiteCoefficientSpecStructure D R).app k)
  have hm : m ≫ pk = pullback.fst pk pk ≫ pk := cartesianOperationMul_snd H O.mul O.mul_hom
  have hmap : coefficientPairTransition p0 h ≫ O.mul = m ≫ finiteCoefficientBaseChangeTransition p0 h :=
    (cartesianOperationMul_fst H O.mul O.mul_hom).symm
  have hw := operationPairMap_commutativity_word pk pj ((finiteCoefficientSpecDiagram D R).map h)
    (finiteCoefficientBaseChangeTransition p0 h) (finiteCoefficientBaseChangeTransition_snd p0 h)
    m O.mul hmap
  have hL : (E.hom ≫ (pullbackSymmetry pk pk).hom ≫ m) ≫
      finiteCoefficientBaseChangeTransition p0 h =
      finiteCoefficientBaseChangeTransition (pullback.fst p0 p0 ≫ p0) h ≫ O.groupLawLeft (.inr false) := by
    simp only [Category.assoc]
    rw [← hw]
    have hc := congrArg
      (fun z => z ≫ (pullbackSymmetry pj pj).hom ≫ O.mul)
      (coefficientPairTransition_comparison p0 h)
    simpa only [Category.assoc] using! hc
  have hR : (E.hom ≫ m) ≫ finiteCoefficientBaseChangeTransition p0 h =
      finiteCoefficientBaseChangeTransition (pullback.fst p0 p0 ≫ p0) h ≫ O.groupLawRight (.inr false) := by
    rw [Category.assoc,← hmap,← Category.assoc,coefficientPairTransition_comparison,Category.assoc]
    rfl
  have hbase : (E.hom ≫ (pullbackSymmetry pk pk).hom ≫ m) ≫ pk = (E.hom ≫ m) ≫ pk := by
    have hs := congrArg (fun z => E.hom ≫ z) (mulSymmetry_word_structure pk m hm)
    simpa only [Category.assoc,hm] using! hs
  have hh := coefficient_stage_law_of_fixedModel_equality p0 (pullback.fst p0 p0 ≫ p0) h
    (O.groupLawLeft (.inr false)) (O.groupLawRight (.inr false))
    (E.hom ≫ (pullbackSymmetry pk pk).hom ≫ m) (E.hom ≫ m) hL hR hbase heq
  exact (cancel_epi E.hom).mp hh

end VasiuICM.AbelianSchemeCore.OriginalCoefficientOperationData
#print axioms VasiuICM.AbelianSchemeCore.OriginalCoefficientOperationData.commutativity_at_common_stage
