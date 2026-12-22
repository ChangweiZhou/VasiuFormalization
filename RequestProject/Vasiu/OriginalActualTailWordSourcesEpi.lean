import RequestProject.Vasiu.OriginalActualTailProjectionEpi
import RequestProject.Vasiu.OriginalActualTailTripleReadback

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! The canonical original single, pair and triple source maps are actual
flat-cover epimorphisms, after their already proved comparison isomorphisms. -/
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
namespace VasiuICM.AbelianSchemeCore
open StandardModularUniversalProjectiveCurve
variable {O0 : Type} [CommRing O0] {b : ThreeDivisibleUnitDrinfeldLevel O0}
variable (A : AbelianSchemeCore (Spec (.of (originalPrescribedDrinfeldLimitRing O0))))
  {X0 : Scheme} (p0 : X0 ⟶ Spec (.of (actualStageRing O0 b)))
  (e : pullback p0 (Spec.map (CommRingCat.ofHom (originalPrescribedLevelToLimitRing O0 b))) ≅ A.carrier)
  (he : e.inv ≫ pullback.snd _ _ = A.hom) (j : (Under b)ᵒᵖ)

theorem originalToActualTailStage_epi : Epi (originalToActualTailStage A p0 e j) := by
  letI := actualTailBaseChangeProjection_epi p0 j
  change Epi (e.inv ≫ actualTailBaseChangeProjection p0 j)
  infer_instance

theorem originalPairToActualTailStage_epi : Epi (originalPairToActualTailStage A p0 e he j) := by
  letI := actualTailBaseChangeProjection_epi (pullback.fst p0 p0 ≫ p0) j
  let c := originalProductBaseChangeComparison p0
    (Spec.map (CommRingCat.ofHom (originalPrescribedLevelToLimitRing O0 b))) A.hom e he
  haveI : Epi (c.hom ≫ originalPairToActualTailStage A p0 e he j) := by
    dsimp only [c]
    rw [originalPairToActualTailStage_comparison]
    infer_instance
  exact epi_of_epi c.hom _

theorem originalTripleToActualTailStage_epi :
    Epi (operationTripleMap A.hom (pullback.snd p0 ((actualTailSpecStructure O0 b).app j))
      ((actualTailSpecCone O0 b).π.app j) (originalToActualTailStage A p0 e j)
      (originalToActualTailStage_over A p0 e he j)) := by
  letI := actualTailBaseChangeProjection_epi
    (pullback.fst (pullback.fst p0 p0 ≫ p0) p0 ≫ (pullback.fst p0 p0 ≫ p0)) j
  let c := originalTripleBaseChangeComparison p0
    (Spec.map (CommRingCat.ofHom (originalPrescribedLevelToLimitRing O0 b))) A.hom e he
  haveI : Epi (c.hom ≫
    operationTripleMap A.hom (pullback.snd p0 ((actualTailSpecStructure O0 b).app j))
      ((actualTailSpecCone O0 b).π.app j) (originalToActualTailStage A p0 e j)
      (originalToActualTailStage_over A p0 e he j)) := by
    dsimp only [c]
    rw [originalTripleToActualTailStage_comparison]
    infer_instance
  exact epi_of_epi c.hom _

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.originalToActualTailStage_epi
#print axioms VasiuICM.AbelianSchemeCore.originalPairToActualTailStage_epi
#print axioms VasiuICM.AbelianSchemeCore.originalTripleToActualTailStage_epi
