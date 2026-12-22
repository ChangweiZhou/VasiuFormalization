import RequestProject.Vasiu.OriginalActualTailWordSourcesEpi
import RequestProject.Vasiu.OriginalOperationUnitInverseWords
import RequestProject.Vasiu.OriginalOperationAssociativityWord
import RequestProject.Vasiu.OriginalOperationCommutativityWord

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Six laws for the SAME genuine actual-tail operations. Only the generic
original group-word lemmas are reused from the old modules; no FG operation
record or FG stage is used. Each equality is reflected along the proved
original fpqc source map, without passing to another stage. -/
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
namespace VasiuICM.AbelianSchemeCore.OriginalActualTailOperationData
open StandardModularUniversalProjectiveCurve
variable {O0 : Type} [CommRing O0] {b : ThreeDivisibleUnitDrinfeldLevel O0}
variable {A : AbelianSchemeCore (Spec (.of (originalPrescribedDrinfeldLimitRing O0)))}
  {X0 : Scheme} {p0 : X0 ⟶ Spec (.of (actualStageRing O0 b))}
  {e : pullback p0 (Spec.map (CommRingCat.ofHom (originalPrescribedLevelToLimitRing O0 b))) ≅ A.carrier}
  {he : e.inv ≫ pullback.snd _ _ = A.hom} {j : (Under b)ᵒᵖ}
  (O : A.OriginalActualTailOperationData p0 e he j)

private theorem originalOne_readback :
    (actualTailSpecCone O0 b).π.app j ≫ O.one =
      A.one ≫ originalToActualTailStage A p0 e j := by
  simpa only [originalToActualTailStage,Category.assoc] using! O.one_full_readback

private theorem originalInv_readback :
    originalToActualTailStage A p0 e j ≫ O.inv =
      A.inv ≫ originalToActualTailStage A p0 e j := by
  have h := congrArg (fun f => e.inv ≫ f) O.inv_full_readback
  simpa only [originalToActualTailStage,Category.assoc,Iso.inv_hom_id_assoc] using! h

theorem one_mul :
    oneSectionLift (pullback.snd p0 ((actualTailSpecStructure O0 b).app j))
      O.one O.one_hom ≫ O.mul = 𝟙 _ := by
  letI := originalToActualTailStage_epi A p0 e j
  apply (cancel_epi (originalToActualTailStage A p0 e j)).mp
  simpa only [Category.comp_id,Category.assoc] using!
    A.originalToStage_leftUnit_word
      (p := pullback.snd p0 ((actualTailSpecStructure O0 b).app j))
      (b := (actualTailSpecCone O0 b).π.app j)
      (q := originalToActualTailStage A p0 e j)
      (hq := originalToActualTailStage_over A p0 e he j)
      (oneE := O.one) (mulE := O.mul) (h1 := O.one_hom)
      (hone := O.originalOne_readback)
      (hmul := mul_canonicalPair_readback A p0 e he j O)

theorem mul_one :
    sectionOneLift (pullback.snd p0 ((actualTailSpecStructure O0 b).app j))
      O.one O.one_hom ≫ O.mul = 𝟙 _ := by
  letI := originalToActualTailStage_epi A p0 e j
  apply (cancel_epi (originalToActualTailStage A p0 e j)).mp
  simpa only [Category.comp_id,Category.assoc] using!
    A.originalToStage_rightUnit_word
      (p := pullback.snd p0 ((actualTailSpecStructure O0 b).app j))
      (b := (actualTailSpecCone O0 b).π.app j)
      (q := originalToActualTailStage A p0 e j)
      (hq := originalToActualTailStage_over A p0 e he j)
      (oneE := O.one) (mulE := O.mul) (h1 := O.one_hom)
      (hone := O.originalOne_readback)
      (hmul := mul_canonicalPair_readback A p0 e he j O)

theorem inv_mul_cancel :
    invLeftLift (pullback.snd p0 ((actualTailSpecStructure O0 b).app j))
      O.inv O.inv_hom ≫ O.mul = pullback.snd _ _ ≫ O.one := by
  letI := originalToActualTailStage_epi A p0 e j
  apply (cancel_epi (originalToActualTailStage A p0 e j)).mp
  simpa only [Category.assoc] using!
    A.originalToStage_leftInverse_word
      (p := pullback.snd p0 ((actualTailSpecStructure O0 b).app j))
      (b := (actualTailSpecCone O0 b).π.app j)
      (q := originalToActualTailStage A p0 e j)
      (hq := originalToActualTailStage_over A p0 e he j)
      (oneE := O.one) (invE := O.inv) (mulE := O.mul) (hi := O.inv_hom)
      (hone := O.originalOne_readback) (hinv := O.originalInv_readback)
      (hmul := mul_canonicalPair_readback A p0 e he j O)

theorem mul_inv_cancel :
    invRightLift (pullback.snd p0 ((actualTailSpecStructure O0 b).app j))
      O.inv O.inv_hom ≫ O.mul = pullback.snd _ _ ≫ O.one := by
  letI := originalToActualTailStage_epi A p0 e j
  apply (cancel_epi (originalToActualTailStage A p0 e j)).mp
  simpa only [Category.assoc] using!
    A.originalToStage_rightInverse_word
      (p := pullback.snd p0 ((actualTailSpecStructure O0 b).app j))
      (b := (actualTailSpecCone O0 b).π.app j)
      (q := originalToActualTailStage A p0 e j)
      (hq := originalToActualTailStage_over A p0 e he j)
      (oneE := O.one) (invE := O.inv) (mulE := O.mul) (hi := O.inv_hom)
      (hone := O.originalOne_readback) (hinv := O.originalInv_readback)
      (hmul := mul_canonicalPair_readback A p0 e he j O)

theorem mul_assoc :
    mulFirstTwo (pullback.snd p0 ((actualTailSpecStructure O0 b).app j)) O.mul O.mul_hom ≫ O.mul =
      mulLastTwo (pullback.snd p0 ((actualTailSpecStructure O0 b).app j)) O.mul O.mul_hom ≫ O.mul := by
  letI := originalTripleToActualTailStage_epi A p0 e he j
  apply (cancel_epi (operationTripleMap A.hom
    (pullback.snd p0 ((actualTailSpecStructure O0 b).app j))
    ((actualTailSpecCone O0 b).π.app j) (originalToActualTailStage A p0 e j)
    (originalToActualTailStage_over A p0 e he j))).mp
  exact A.originalToStage_associativity_word
    (pullback.snd p0 ((actualTailSpecStructure O0 b).app j))
    ((actualTailSpecCone O0 b).π.app j) (originalToActualTailStage A p0 e j)
    (originalToActualTailStage_over A p0 e he j) O.mul O.mul_hom
    (mul_canonicalPair_readback A p0 e he j O)

theorem mul_comm :
    (pullbackSymmetry (pullback.snd p0 ((actualTailSpecStructure O0 b).app j))
      (pullback.snd p0 ((actualTailSpecStructure O0 b).app j))).hom ≫ O.mul = O.mul := by
  letI := originalPairToActualTailStage_epi A p0 e he j
  apply (cancel_epi (originalPairToActualTailStage A p0 e he j)).mp
  exact A.originalToStage_commutativity_word
    (pullback.snd p0 ((actualTailSpecStructure O0 b).app j))
    ((actualTailSpecCone O0 b).π.app j) (originalToActualTailStage A p0 e j)
    (originalToActualTailStage_over A p0 e he j) O.mul
    (mul_canonicalPair_readback A p0 e he j O)

end VasiuICM.AbelianSchemeCore.OriginalActualTailOperationData
#print axioms VasiuICM.AbelianSchemeCore.OriginalActualTailOperationData.one_mul
#print axioms VasiuICM.AbelianSchemeCore.OriginalActualTailOperationData.mul_one
#print axioms VasiuICM.AbelianSchemeCore.OriginalActualTailOperationData.inv_mul_cancel
#print axioms VasiuICM.AbelianSchemeCore.OriginalActualTailOperationData.mul_inv_cancel
#print axioms VasiuICM.AbelianSchemeCore.OriginalActualTailOperationData.mul_assoc
#print axioms VasiuICM.AbelianSchemeCore.OriginalActualTailOperationData.mul_comm
