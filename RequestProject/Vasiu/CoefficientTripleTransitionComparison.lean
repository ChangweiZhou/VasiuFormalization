import RequestProject.Vasiu.CoefficientPairTransitionComparison
import RequestProject.Vasiu.RelativeTripleBaseChangeIso
import RequestProject.Vasiu.OperationTripleMapNaturality

/-! The native triple comparison commutes with the SAME coefficient
transition. Both pair and third-coordinate projections are retained. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
namespace VasiuICM
variable {D R : Type u} [CommRing D] [CommRing R] [Algebra D R]
  {X : Scheme.{u}} (p : X ⟶ Spec (.of D))
  {k j : (FiniteCoefficientIndex D R)ᵒᵖ} (h : k ⟶ j)

theorem coefficientTripleTransition_comparison :
    (relativeTripleBaseChangeIso p ((finiteCoefficientSpecStructure D R).app k)).hom ≫
      operationTripleMap
        (pullback.snd p ((finiteCoefficientSpecStructure D R).app k))
        (pullback.snd p ((finiteCoefficientSpecStructure D R).app j))
        ((finiteCoefficientSpecDiagram D R).map h)
        (finiteCoefficientBaseChangeTransition p h)
        (finiteCoefficientBaseChangeTransition_snd p h) =
    finiteCoefficientBaseChangeTransition
      (pullback.fst (pullback.fst p p ≫ p) p ≫ (pullback.fst p p ≫ p)) h ≫
      (relativeTripleBaseChangeIso p ((finiteCoefficientSpecStructure D R).app j)).hom := by
  let βk := (finiteCoefficientSpecStructure D R).app k
  let βj := (finiteCoefficientSpecStructure D R).app j
  let p2 := pullback.fst p p ≫ p
  let p3 := pullback.fst p2 p ≫ p2
  have hL : relativeFiberProductBaseChangeLeft p2 p βk ≫
      finiteCoefficientBaseChangeTransition p2 h =
      finiteCoefficientBaseChangeTransition p3 h ≫
        relativeFiberProductBaseChangeLeft p2 p βj := by
    apply pullback.hom_ext <;>
      simp [relativeFiberProductBaseChangeLeft,finiteCoefficientBaseChangeTransition,
        p3,βk,βj,Category.assoc]
  have hR : relativeFiberProductBaseChangeRight p2 p βk ≫
      finiteCoefficientBaseChangeTransition p h =
      finiteCoefficientBaseChangeTransition p3 h ≫
        relativeFiberProductBaseChangeRight p2 p βj := by
    apply pullback.hom_ext <;>
      simp [relativeFiberProductBaseChangeRight,finiteCoefficientBaseChangeTransition,
        p3,βk,βj,Category.assoc]
  apply pullback.hom_ext
  · simp only [operationTripleMap,pullback.map,pullback.lift_fst,Category.assoc,
      relativeTripleBaseChangeIso_hom_fst_assoc,relativeTripleBaseChangeIso_hom_fst]
    change relativeFiberProductBaseChangeLeft p2 p βk ≫
      ((relativeProductBaseChangeIso p βk).hom ≫ coefficientPairTransition p h) =
      finiteCoefficientBaseChangeTransition p3 h ≫
        relativeFiberProductBaseChangeLeft p2 p βj ≫ (relativeProductBaseChangeIso p βj).hom
    rw [coefficientPairTransition_comparison]
    simpa only [Category.assoc] using! congrArg
      (fun z => z ≫ (relativeProductBaseChangeIso p βj).hom) hL
  · simp only [operationTripleMap,pullback.map,pullback.lift_snd,Category.assoc,
      relativeTripleBaseChangeIso_hom_snd_assoc,relativeTripleBaseChangeIso_hom_snd]
    exact hR

end VasiuICM
#print axioms VasiuICM.coefficientTripleTransition_comparison
