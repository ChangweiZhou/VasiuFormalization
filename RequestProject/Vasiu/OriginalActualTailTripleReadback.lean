import RequestProject.Vasiu.OriginalActualTailPairReadback
import RequestProject.Vasiu.OriginalTripleBaseChangeComparison
import RequestProject.Vasiu.OperationTripleMapNaturality

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/- Actual-tail canonical triple comparison; no FG stage or stage group law. -/
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
namespace VasiuICM.AbelianSchemeCore
open StandardModularUniversalProjectiveCurve
variable {O0 : Type} [CommRing O0] {b : ThreeDivisibleUnitDrinfeldLevel O0}
variable (A : AbelianSchemeCore (Spec (.of (originalPrescribedDrinfeldLimitRing O0))))
  {X0 : Scheme} (p0 : X0 ⟶ Spec (.of (actualStageRing O0 b)))
  (e : pullback p0 (Spec.map (CommRingCat.ofHom (originalPrescribedLevelToLimitRing O0 b))) ≅ A.carrier)
  (he : e.inv ≫ pullback.snd _ _ = A.hom)
  (j : (Under b)ᵒᵖ)

theorem originalTripleToActualTailStage_comparison :
    (originalTripleBaseChangeComparison p0
      (Spec.map (CommRingCat.ofHom (originalPrescribedLevelToLimitRing O0 b))) A.hom e he).hom ≫
      operationTripleMap A.hom (pullback.snd p0 ((actualTailSpecStructure O0 b).app j))
        ((actualTailSpecCone O0 b).π.app j) (originalToActualTailStage A p0 e j)
        (originalToActualTailStage_over A p0 e he j) =
    actualTailBaseChangeProjection
      (pullback.fst (pullback.fst p0 p0 ≫ p0) p0 ≫ (pullback.fst p0 p0 ≫ p0)) j ≫
      (relativeTripleBaseChangeIso p0 ((actualTailSpecStructure O0 b).app j)).hom := by
  let β := Spec.map (CommRingCat.ofHom (originalPrescribedLevelToLimitRing O0 b))
  let βj := (actualTailSpecStructure O0 b).app j
  let p2 := pullback.fst p0 p0 ≫ p0
  let p3 := pullback.fst p2 p0 ≫ p2
  have hL : relativeFiberProductBaseChangeLeft p2 p0 β ≫
      actualTailBaseChangeProjection p2 j =
      actualTailBaseChangeProjection p3 j ≫
        relativeFiberProductBaseChangeLeft p2 p0 βj := by
    apply pullback.hom_ext <;>
      simp [relativeFiberProductBaseChangeLeft,actualTailBaseChangeProjection,
        p3,β,βj,Category.assoc]
  have hR : relativeFiberProductBaseChangeRight p2 p0 β ≫
      actualTailBaseChangeProjection p0 j =
      actualTailBaseChangeProjection p3 j ≫
        relativeFiberProductBaseChangeRight p2 p0 βj := by
    apply pullback.hom_ext <;>
      simp [relativeFiberProductBaseChangeRight,actualTailBaseChangeProjection,
        p3,β,βj,Category.assoc]
  apply pullback.hom_ext
  · simp only [operationTripleMap,pullback.map,pullback.lift_fst,
      Category.assoc,originalTripleBaseChangeComparison_hom_fst_assoc,
      relativeTripleBaseChangeIso_hom_fst]
    change relativeFiberProductBaseChangeLeft p2 p0 β ≫
      ((originalProductBaseChangeComparison p0 β A.hom e he).hom ≫
        originalPairToActualTailStage A p0 e he j) =
      actualTailBaseChangeProjection p3 j ≫
        relativeFiberProductBaseChangeLeft p2 p0 βj ≫ (relativeProductBaseChangeIso p0 βj).hom
    rw [originalPairToActualTailStage_comparison]
    simpa only [Category.assoc] using!
      congrArg (fun z => z ≫ (relativeProductBaseChangeIso p0 βj).hom) hL
  · simp only [operationTripleMap,pullback.map,pullback.lift_snd,
      Category.assoc,originalTripleBaseChangeComparison_hom_snd_assoc,
      relativeTripleBaseChangeIso_hom_snd,originalToActualTailStage,Iso.hom_inv_id_assoc]
    exact hR

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.originalTripleToActualTailStage_comparison
