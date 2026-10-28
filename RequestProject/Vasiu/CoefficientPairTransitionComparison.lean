import RequestProject.Vasiu.FiniteCoefficientBaseChangeDiagram
import RequestProject.Vasiu.RelativeProductBaseChangeIso

/-! The native relative-product comparison commutes with the SAME actual
coefficient transition, as an equality of scheme morphisms. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
namespace VasiuICM
variable {D R : Type u} [CommRing D] [CommRing R] [Algebra D R]
  {X : Scheme.{u}} (p : X ⟶ Spec (.of D))
  {k j : (FiniteCoefficientIndex D R)ᵒᵖ} (h : k ⟶ j)

def coefficientPairTransition :
    pullback (pullback.snd p ((finiteCoefficientSpecStructure D R).app k))
      (pullback.snd p ((finiteCoefficientSpecStructure D R).app k)) ⟶
    pullback (pullback.snd p ((finiteCoefficientSpecStructure D R).app j))
      (pullback.snd p ((finiteCoefficientSpecStructure D R).app j)) :=
  pullback.map _ _ _ _ (finiteCoefficientBaseChangeTransition p h)
    (finiteCoefficientBaseChangeTransition p h) ((finiteCoefficientSpecDiagram D R).map h)
    (finiteCoefficientBaseChangeTransition_snd p h).symm
    (finiteCoefficientBaseChangeTransition_snd p h).symm

theorem coefficientPairTransition_comparison :
    (relativeProductBaseChangeIso p ((finiteCoefficientSpecStructure D R).app k)).hom ≫
      coefficientPairTransition p h =
    finiteCoefficientBaseChangeTransition (pullback.fst p p ≫ p) h ≫
      (relativeProductBaseChangeIso p ((finiteCoefficientSpecStructure D R).app j)).hom := by
  apply pullback.hom_ext <;> apply pullback.hom_ext <;>
    simp [coefficientPairTransition,pullback.map,relativeProductBaseChangeIso,
      relativeProductBaseChangeHom,relativeProductBaseChangeLeft,
      relativeProductBaseChangeRight,finiteCoefficientBaseChangeTransition,Category.assoc]

end VasiuICM
#print axioms VasiuICM.coefficientPairTransition_comparison
