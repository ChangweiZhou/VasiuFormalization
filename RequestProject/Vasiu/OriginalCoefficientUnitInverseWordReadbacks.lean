import RequestProject.Vasiu.OriginalCoefficientPairReadback
import RequestProject.Vasiu.OriginalOperationUnitInverseWords

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! All four unit/inverse words agree after the ACTUAL ambient coefficient
projection. These are ready inputs for simultaneous finite equality descent,
not an assertion of any law before enlargement. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
namespace VasiuICM.AbelianSchemeCore.OriginalCoefficientOperationData
variable {R D : Type u} [CommRing R] [CommRing D] [Algebra D R]
  {A : AbelianSchemeCore (Spec (.of R))}
  {X0 : Scheme.{u}} {p0 : X0 ⟶ Spec (.of D)}
  {e : pullback p0 (Spec.map (CommRingCat.ofHom (algebraMap D R))) ≅ A.carrier}
  {he : e.inv ≫ pullback.snd _ _ = A.hom}
  {j : (FiniteCoefficientIndex D R)ᵒᵖ}
  (O : A.OriginalCoefficientOperationData p0 e he j)

theorem unit_inverse_words_ambient :
    ((finiteCoefficientBaseChangeProjection p0 j) ≫ oneSectionLift (pullback.snd p0 ((finiteCoefficientSpecStructure D R).app j)) O.one O.one_hom ≫ O.mul = (finiteCoefficientBaseChangeProjection p0 j)) ∧
    ((finiteCoefficientBaseChangeProjection p0 j) ≫ sectionOneLift (pullback.snd p0 ((finiteCoefficientSpecStructure D R).app j)) O.one O.one_hom ≫ O.mul = (finiteCoefficientBaseChangeProjection p0 j)) ∧
    ((finiteCoefficientBaseChangeProjection p0 j) ≫ invLeftLift (pullback.snd p0 ((finiteCoefficientSpecStructure D R).app j)) O.inv O.inv_hom ≫ O.mul = (finiteCoefficientBaseChangeProjection p0 j) ≫ (pullback.snd p0 ((finiteCoefficientSpecStructure D R).app j)) ≫ O.one) ∧
    ((finiteCoefficientBaseChangeProjection p0 j) ≫ invRightLift (pullback.snd p0 ((finiteCoefficientSpecStructure D R).app j)) O.inv O.inv_hom ≫ O.mul = (finiteCoefficientBaseChangeProjection p0 j) ≫ (pullback.snd p0 ((finiteCoefficientSpecStructure D R).app j)) ≫ O.one) := by
  let q := originalToCoefficientStage A p0 e j
  let b := (finiteCoefficientSpecCone D R).π.app j
  have hq : q ≫ (pullback.snd p0 ((finiteCoefficientSpecStructure D R).app j)) = A.hom ≫ b := originalToCoefficientStage_over A p0 e he j
  have hone : b ≫ O.one = A.one ≫ q := O.one_full_readback
  have hinv : q ≫ O.inv = A.inv ≫ q := by
    simpa only [q,originalToCoefficientStage,Category.assoc,Iso.inv_hom_id_assoc] using!
      congrArg (fun f => e.inv ≫ f) O.inv_full_readback
  have hmul : pullback.map A.hom A.hom (pullback.snd p0 ((finiteCoefficientSpecStructure D R).app j)) (pullback.snd p0 ((finiteCoefficientSpecStructure D R).app j)) q q b hq.symm hq.symm ≫ O.mul =
      A.mul ≫ q := mul_canonicalPair_readback A p0 e he j O
  refine ⟨?_,?_,?_,?_⟩
  · apply (cancel_epi e.inv).mp
    simpa only [q,originalToCoefficientStage,Category.assoc] using!
      A.originalToStage_leftUnit_word (p := (pullback.snd p0 ((finiteCoefficientSpecStructure D R).app j))) (b := b) (q := q) (hq := hq)
        (oneE := O.one) (mulE := O.mul) (h1 := O.one_hom) (hone := hone) (hmul := hmul)
  · apply (cancel_epi e.inv).mp
    simpa only [q,originalToCoefficientStage,Category.assoc] using!
      A.originalToStage_rightUnit_word (p := (pullback.snd p0 ((finiteCoefficientSpecStructure D R).app j))) (b := b) (q := q) (hq := hq)
        (oneE := O.one) (mulE := O.mul) (h1 := O.one_hom) (hone := hone) (hmul := hmul)
  · apply (cancel_epi e.inv).mp
    simpa only [q,originalToCoefficientStage,Category.assoc] using!
      A.originalToStage_leftInverse_word (p := (pullback.snd p0 ((finiteCoefficientSpecStructure D R).app j))) (b := b) (q := q) (hq := hq)
        (oneE := O.one) (invE := O.inv) (mulE := O.mul) (hi := O.inv_hom)
        (hone := hone) (hinv := hinv) (hmul := hmul)
  · apply (cancel_epi e.inv).mp
    simpa only [q,originalToCoefficientStage,Category.assoc] using!
      A.originalToStage_rightInverse_word (p := (pullback.snd p0 ((finiteCoefficientSpecStructure D R).app j))) (b := b) (q := q) (hq := hq)
        (oneE := O.one) (invE := O.inv) (mulE := O.mul) (hi := O.inv_hom)
        (hone := hone) (hinv := hinv) (hmul := hmul)

end VasiuICM.AbelianSchemeCore.OriginalCoefficientOperationData
#print axioms VasiuICM.AbelianSchemeCore.OriginalCoefficientOperationData.unit_inverse_words_ambient
