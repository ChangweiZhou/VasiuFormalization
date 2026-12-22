import RequestProject.Vasiu.OriginalCoefficientPairReadback
import RequestProject.Vasiu.OriginalTripleBaseChangeComparison
import RequestProject.Vasiu.OperationTripleMapNaturality

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
namespace VasiuICM.AbelianSchemeCore
variable {R D : Type u} [CommRing R] [CommRing D] [Algebra D R]
  (A : AbelianSchemeCore (Spec (.of R)))
  {X0 : Scheme.{u}} (p0 : X0 ⟶ Spec (.of D))
  (e : pullback p0 (Spec.map (CommRingCat.ofHom (algebraMap D R))) ≅ A.carrier)
  (he : e.inv ≫ pullback.snd _ _ = A.hom)
  (j : (FiniteCoefficientIndex D R)ᵒᵖ)

theorem originalTripleToCoefficientStage_comparison :
    (originalTripleBaseChangeComparison p0
      (Spec.map (CommRingCat.ofHom (algebraMap D R))) A.hom e he).hom ≫
      operationTripleMap A.hom (pullback.snd p0 ((finiteCoefficientSpecStructure D R).app j))
        ((finiteCoefficientSpecCone D R).π.app j) (originalToCoefficientStage A p0 e j)
        (originalToCoefficientStage_over A p0 e he j) =
    finiteCoefficientBaseChangeProjection
      (pullback.fst (pullback.fst p0 p0 ≫ p0) p0 ≫ (pullback.fst p0 p0 ≫ p0)) j ≫
      (relativeTripleBaseChangeIso p0 ((finiteCoefficientSpecStructure D R).app j)).hom := by
  let β := Spec.map (CommRingCat.ofHom (algebraMap D R))
  let βj := (finiteCoefficientSpecStructure D R).app j
  let p2 := pullback.fst p0 p0 ≫ p0
  let p3 := pullback.fst p2 p0 ≫ p2
  have hL : relativeFiberProductBaseChangeLeft p2 p0 β ≫
      finiteCoefficientBaseChangeProjection p2 j =
      finiteCoefficientBaseChangeProjection p3 j ≫
        relativeFiberProductBaseChangeLeft p2 p0 βj := by
    apply pullback.hom_ext <;>
      simp [relativeFiberProductBaseChangeLeft,finiteCoefficientBaseChangeProjection,
        p3,β,βj,Category.assoc]
  have hR : relativeFiberProductBaseChangeRight p2 p0 β ≫
      finiteCoefficientBaseChangeProjection p0 j =
      finiteCoefficientBaseChangeProjection p3 j ≫
        relativeFiberProductBaseChangeRight p2 p0 βj := by
    apply pullback.hom_ext <;>
      simp [relativeFiberProductBaseChangeRight,finiteCoefficientBaseChangeProjection,
        p3,β,βj,Category.assoc]
  apply pullback.hom_ext
  · simp only [operationTripleMap,pullback.map,pullback.lift_fst,
      Category.assoc,originalTripleBaseChangeComparison_hom_fst_assoc,
      relativeTripleBaseChangeIso_hom_fst]
    change relativeFiberProductBaseChangeLeft p2 p0 β ≫
      ((originalProductBaseChangeComparison p0 β A.hom e he).hom ≫
        originalPairToCoefficientStage A p0 e he j) =
      finiteCoefficientBaseChangeProjection p3 j ≫
        relativeFiberProductBaseChangeLeft p2 p0 βj ≫ (relativeProductBaseChangeIso p0 βj).hom
    rw [originalPairToCoefficientStage_comparison]
    simpa only [Category.assoc] using!
      congrArg (fun z => z ≫ (relativeProductBaseChangeIso p0 βj).hom) hL
  · simp only [operationTripleMap,pullback.map,pullback.lift_snd,
      Category.assoc,originalTripleBaseChangeComparison_hom_snd_assoc,
      relativeTripleBaseChangeIso_hom_snd,originalToCoefficientStage,Iso.hom_inv_id_assoc]
    exact hR

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.originalTripleToCoefficientStage_comparison
