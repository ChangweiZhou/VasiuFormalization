import RequestProject.Vasiu.OriginalCoefficientPairReadback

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
  (mulE : pullback p p ⟶ Y)
  (hmul : pullback.map A.hom A.hom p p q q b hq.symm hq.symm ≫ mulE = A.mul ≫ q)

include hmul in
theorem originalToStage_commutativity_word :
    pullback.map A.hom A.hom p p q q b hq.symm hq.symm ≫
      (pullbackSymmetry p p).hom ≫ mulE =
    pullback.map A.hom A.hom p p q q b hq.symm hq.symm ≫ mulE := by
  have hh : pullback.map A.hom A.hom p p q q b hq.symm hq.symm ≫
      (pullbackSymmetry p p).hom = (pullbackSymmetry A.hom A.hom).hom ≫
      pullback.map A.hom A.hom p p q q b hq.symm hq.symm := by
    apply pullback.hom_ext <;> simp [pullback.map,Category.assoc]
  rw [← Category.assoc,hh,Category.assoc,hmul,← Category.assoc,A.mul_comm]

namespace OriginalCoefficientOperationData
variable {R D : Type u} [CommRing R] [CommRing D] [Algebra D R]
  {A : AbelianSchemeCore (Spec (.of R))}
  {X0 : Scheme.{u}} {p0 : X0 ⟶ Spec (.of D)}
  {e : pullback p0 (Spec.map (CommRingCat.ofHom (algebraMap D R))) ≅ A.carrier}
  {he : e.inv ≫ pullback.snd _ _ = A.hom}
  {j : (FiniteCoefficientIndex D R)ᵒᵖ}
  (O : A.OriginalCoefficientOperationData p0 e he j)

/-- The actual fixed-product ambient projection sees commutativity of the
SAME coefficient-stage multiplication; no coefficient-stage law is assumed. -/
theorem commutativity_word_ambient :
    finiteCoefficientBaseChangeProjection (pullback.fst p0 p0 ≫ p0) j ≫
      (relativeProductBaseChangeIso p0 ((finiteCoefficientSpecStructure D R).app j)).hom ≫
      (pullbackSymmetry (pullback.snd p0 ((finiteCoefficientSpecStructure D R).app j))
        (pullback.snd p0 ((finiteCoefficientSpecStructure D R).app j))).hom ≫ O.mul =
    finiteCoefficientBaseChangeProjection (pullback.fst p0 p0 ≫ p0) j ≫
      (relativeProductBaseChangeIso p0 ((finiteCoefficientSpecStructure D R).app j)).hom ≫ O.mul := by
  have hh := A.originalToStage_commutativity_word
    (pullback.snd p0 ((finiteCoefficientSpecStructure D R).app j))
    ((finiteCoefficientSpecCone D R).π.app j)
    (originalToCoefficientStage A p0 e j)
    (originalToCoefficientStage_over A p0 e he j) O.mul
    (mul_canonicalPair_readback A p0 e he j O)
  have hh' := congrArg (fun f =>
    (originalProductBaseChangeComparison p0
      (Spec.map (CommRingCat.ofHom (algebraMap D R))) A.hom e he).hom ≫ f) hh
  change _ ≫ (originalPairToCoefficientStage A p0 e he j ≫ _) =
    _ ≫ (originalPairToCoefficientStage A p0 e he j ≫ _) at hh'
  simpa only [← Category.assoc,originalPairToCoefficientStage_comparison] using! hh'

end OriginalCoefficientOperationData
end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.originalToStage_commutativity_word
#print axioms VasiuICM.AbelianSchemeCore.OriginalCoefficientOperationData.commutativity_word_ambient
