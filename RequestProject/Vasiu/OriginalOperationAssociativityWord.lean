import RequestProject.Vasiu.OriginalCoefficientTripleReadback

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
namespace VasiuICM.AbelianSchemeCore
variable {S T : Scheme.{u}} (A : AbelianSchemeCore S)
  {Y : Scheme.{u}} (p : Y ⟶ T) (b : S ⟶ T) (q : A.carrier ⟶ Y)
  (hq : q ≫ p = A.hom ≫ b)
  (mulE : pullback p p ⟶ Y) (hmE : mulE ≫ p = pullback.fst p p ≫ p)
  (hmul : pullback.map A.hom A.hom p p q q b hq.symm hq.symm ≫ mulE = A.mul ≫ q)

include hmul in
theorem originalToStage_associativity_word :
    operationTripleMap A.hom p b q hq ≫ mulFirstTwo p mulE hmE ≫ mulE =
      operationTripleMap A.hom p b q hq ≫ mulLastTwo p mulE hmE ≫ mulE := by
  have hf := operationTripleMap_mulFirstTwo A.hom p b q hq A.mul mulE A.mul_hom hmE hmul
  have hl := operationTripleMap_mulLastTwo A.hom p b q hq A.mul mulE A.mul_hom hmE hmul
  calc
    operationTripleMap A.hom p b q hq ≫ mulFirstTwo p mulE hmE ≫ mulE =
        mulFirstTwo A.hom A.mul A.mul_hom ≫ A.mul ≫ q := by
      rw [← Category.assoc,hf,Category.assoc,hmul]
    _ = mulLastTwo A.hom A.mul A.mul_hom ≫ A.mul ≫ q := by
      rw [← Category.assoc,A.mul_assoc,Category.assoc]
    _ = operationTripleMap A.hom p b q hq ≫ mulLastTwo p mulE hmE ≫ mulE := by
      rw [← Category.assoc _ (mulLastTwo p mulE hmE),hl,Category.assoc,hmul]

namespace OriginalCoefficientOperationData
variable {R D : Type u} [CommRing R] [CommRing D] [Algebra D R]
  {A : AbelianSchemeCore (Spec (.of R))}
  {X0 : Scheme.{u}} {p0 : X0 ⟶ Spec (.of D)}
  {e : pullback p0 (Spec.map (CommRingCat.ofHom (algebraMap D R))) ≅ A.carrier}
  {he : e.inv ≫ pullback.snd _ _ = A.hom}
  {j : (FiniteCoefficientIndex D R)ᵒᵖ}
  (O : A.OriginalCoefficientOperationData p0 e he j)

theorem associativity_word_ambient :
    finiteCoefficientBaseChangeProjection
      (pullback.fst (pullback.fst p0 p0 ≫ p0) p0 ≫ (pullback.fst p0 p0 ≫ p0)) j ≫
      (relativeTripleBaseChangeIso p0 ((finiteCoefficientSpecStructure D R).app j)).hom ≫
      mulFirstTwo (pullback.snd p0 ((finiteCoefficientSpecStructure D R).app j)) O.mul O.mul_hom ≫ O.mul =
    finiteCoefficientBaseChangeProjection
      (pullback.fst (pullback.fst p0 p0 ≫ p0) p0 ≫ (pullback.fst p0 p0 ≫ p0)) j ≫
      (relativeTripleBaseChangeIso p0 ((finiteCoefficientSpecStructure D R).app j)).hom ≫
      mulLastTwo (pullback.snd p0 ((finiteCoefficientSpecStructure D R).app j)) O.mul O.mul_hom ≫ O.mul := by
  have hh := A.originalToStage_associativity_word
    (pullback.snd p0 ((finiteCoefficientSpecStructure D R).app j))
    ((finiteCoefficientSpecCone D R).π.app j)
    (originalToCoefficientStage A p0 e j)
    (originalToCoefficientStage_over A p0 e he j) O.mul O.mul_hom
    (mul_canonicalPair_readback A p0 e he j O)
  have hh' := congrArg (fun f =>
    (originalTripleBaseChangeComparison p0
      (Spec.map (CommRingCat.ofHom (algebraMap D R))) A.hom e he).hom ≫ f) hh
  simpa only [← Category.assoc,originalTripleToCoefficientStage_comparison] using! hh'

end OriginalCoefficientOperationData
end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.originalToStage_associativity_word
#print axioms VasiuICM.AbelianSchemeCore.OriginalCoefficientOperationData.associativity_word_ambient
