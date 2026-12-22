import RequestProject.Vasiu.OriginalActualTailOperationsCommonStage

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Canonical packaging of fixed-model operation maps into actual operations
over the coefficient stage. These are not claimed to satisfy group laws. -/
/- Actual original-tail construction: original actual-tail operations, no group laws assumed. -/
set_option autoImplicit false
noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
namespace VasiuICM
open AbelianSchemeCore
open StandardModularUniversalProjectiveCurve
variable {O0 : Type} [CommRing O0] {b : ThreeDivisibleUnitDrinfeldLevel O0}
local instance originalActualTailOperationPackagingFullAlgebra :
    Algebra (actualStageRing O0 b) (originalPrescribedDrinfeldLimitRing O0) :=
  actualStageFullAlgebra O0 b
variable
  {X0 : Scheme} (p0 : X0 ⟶ Spec (.of (actualStageRing O0 b)))

def actualTailIdentitySourceSection (j : (Under b)ᵒᵖ) :
    (actualTailSpecDiagram O0 b).obj j ⟶
      actualTailBaseChangeObj (originalOperationStructure p0 .one) j :=
  pullback.lift ((actualTailSpecStructure O0 b).app j) (𝟙 _) (by simp [originalOperationStructure])

theorem actualTail_operations_of_fixed_maps
    (j : (Under b)ᵒᵖ)
    (aE : ∀ i, actualTailBaseChangeObj (originalOperationStructure p0 i) j ⟶ X0)
    (haE : ∀ i, aE i ≫ p0 = pullback.fst _ _ ≫ originalOperationStructure p0 i) :
    ∃ oneE : (actualTailSpecDiagram O0 b).obj j ⟶ actualTailBaseChangeObj p0 j,
    ∃ invE : actualTailBaseChangeObj p0 j ⟶ actualTailBaseChangeObj p0 j,
    ∃ mulE : pullback
        (pullback.snd p0 ((actualTailSpecStructure O0 b).app j))
        (pullback.snd p0 ((actualTailSpecStructure O0 b).app j)) ⟶
      actualTailBaseChangeObj p0 j,
      oneE ≫ pullback.snd _ _ = 𝟙 _ ∧
      invE ≫ pullback.snd _ _ = pullback.snd _ _ ∧
      mulE ≫ pullback.snd _ _ = pullback.fst _ _ ≫ pullback.snd _ _ ∧
      oneE ≫ pullback.fst _ _ = actualTailIdentitySourceSection p0 j ≫ aE .one ∧
      invE ≫ pullback.fst _ _ = aE .inv ∧
      (relativeProductBaseChangeIso p0 ((actualTailSpecStructure O0 b).app j)).hom ≫
        mulE ≫ pullback.fst _ _ = aE .mul := by
  let β := (actualTailSpecStructure O0 b).app j
  let p2 := pullback.fst p0 p0 ≫ p0
  have h1 : (actualTailIdentitySourceSection p0 j ≫ aE .one) ≫ p0 = (𝟙 _) ≫ β := by
    rw [Category.assoc,haE .one]
    simp [actualTailIdentitySourceSection,originalOperationStructure,Category.assoc,β]
  let oneE := pullback.lift (actualTailIdentitySourceSection p0 j ≫ aE .one) (𝟙 _) h1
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
#print axioms VasiuICM.actualTail_operations_of_fixed_maps
