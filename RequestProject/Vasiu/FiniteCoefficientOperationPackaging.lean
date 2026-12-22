import RequestProject.Vasiu.OriginalOperationsCommonCoefficientStage

/-! Canonical packaging of fixed-model operation maps into actual operations
over the coefficient stage. These are not claimed to satisfy group laws. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
namespace VasiuICM
open AbelianSchemeCore
variable {D R : Type u} [CommRing D] [CommRing R] [Algebra D R]
  {X0 : Scheme.{u}} (p0 : X0 ⟶ Spec (.of D))

def coefficientIdentitySourceSection (j : (FiniteCoefficientIndex D R)ᵒᵖ) :
    (finiteCoefficientSpecDiagram D R).obj j ⟶
      finiteCoefficientBaseChangeObj (originalOperationStructure p0 .one) j :=
  pullback.lift ((finiteCoefficientSpecStructure D R).app j) (𝟙 _) (by simp [originalOperationStructure])

theorem finite_coefficient_operations_of_fixed_maps
    (j : (FiniteCoefficientIndex D R)ᵒᵖ)
    (aE : ∀ i, finiteCoefficientBaseChangeObj (originalOperationStructure p0 i) j ⟶ X0)
    (haE : ∀ i, aE i ≫ p0 = pullback.fst _ _ ≫ originalOperationStructure p0 i) :
    ∃ oneE : (finiteCoefficientSpecDiagram D R).obj j ⟶ finiteCoefficientBaseChangeObj p0 j,
    ∃ invE : finiteCoefficientBaseChangeObj p0 j ⟶ finiteCoefficientBaseChangeObj p0 j,
    ∃ mulE : pullback
        (pullback.snd p0 ((finiteCoefficientSpecStructure D R).app j))
        (pullback.snd p0 ((finiteCoefficientSpecStructure D R).app j)) ⟶
      finiteCoefficientBaseChangeObj p0 j,
      oneE ≫ pullback.snd _ _ = 𝟙 _ ∧
      invE ≫ pullback.snd _ _ = pullback.snd _ _ ∧
      mulE ≫ pullback.snd _ _ = pullback.fst _ _ ≫ pullback.snd _ _ ∧
      oneE ≫ pullback.fst _ _ = coefficientIdentitySourceSection p0 j ≫ aE .one ∧
      invE ≫ pullback.fst _ _ = aE .inv ∧
      (relativeProductBaseChangeIso p0 ((finiteCoefficientSpecStructure D R).app j)).hom ≫
        mulE ≫ pullback.fst _ _ = aE .mul := by
  let β := (finiteCoefficientSpecStructure D R).app j
  let p2 := pullback.fst p0 p0 ≫ p0
  have h1 : (coefficientIdentitySourceSection p0 j ≫ aE .one) ≫ p0 = (𝟙 _) ≫ β := by
    rw [Category.assoc,haE .one]
    simp [coefficientIdentitySourceSection,originalOperationStructure,Category.assoc,β]
  let oneE := pullback.lift (coefficientIdentitySourceSection p0 j ≫ aE .one) (𝟙 _) h1
  have hi : aE .inv ≫ p0 = pullback.snd p0 β ≫ β :=
    (haE .inv).trans pullback.condition
  let invE := pullback.lift (aE .inv) (pullback.snd p0 β) hi
  have hm : aE .mul ≫ p0 = pullback.snd p2 β ≫ β :=
    (haE .mul).trans pullback.condition
  let mlift := pullback.lift (aE .mul) (pullback.snd p2 β) hm
  let ep := relativeProductBaseChangeIso p0 β
  let mulE := ep.inv ≫ mlift
  refine ⟨oneE,invE,mulE,pullback.lift_snd ..,pullback.lift_snd ..,?_,
    pullback.lift_fst ..,pullback.lift_fst ..,?_⟩
  · change ep.inv ≫ mlift ≫ pullback.snd p0 β = _
    rw [show mlift ≫ pullback.snd p0 β = pullback.snd p2 β from pullback.lift_snd ..]
    apply (cancel_epi ep.hom).mp
    simp only [← Category.assoc,ep.hom_inv_id,Category.id_comp]
    simpa only [Category.assoc] using! (relativeProductBaseChangeIso_hom_fst_snd p0 β).symm
  · change ep.hom ≫ (ep.inv ≫ mlift) ≫ pullback.fst p0 β = _
    simp only [← Category.assoc,ep.hom_inv_id,Category.id_comp]
    exact pullback.lift_fst ..

end VasiuICM
#print axioms VasiuICM.finite_coefficient_operations_of_fixed_maps
