import RequestProject.Vasiu.OriginalSixLawMaps
import RequestProject.Vasiu.OperationWordsStructure

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
namespace VasiuICM

theorem relativeTripleBaseChangeIso_hom_structure
    {X S T : Scheme.{u}} (p : X ⟶ S) (f : T ⟶ S) :
    (relativeTripleBaseChangeIso p f).hom ≫
      pullback.fst (pullback.fst (pullback.snd p f) (pullback.snd p f) ≫ pullback.snd p f)
        (pullback.snd p f) ≫
      (pullback.fst (pullback.snd p f) (pullback.snd p f) ≫ pullback.snd p f) =
      pullback.snd _ _ := by
  rw [relativeTripleBaseChangeIso_hom_fst_assoc,
    relativeProductBaseChangeIso_hom_fst_snd]
  simp [relativeFiberProductBaseChangeLeft]

namespace AbelianSchemeCore.OriginalCoefficientOperationData
variable {R D : Type u} [CommRing R] [CommRing D] [Algebra D R]
  {A : AbelianSchemeCore (Spec (.of R))}
  {X0 : Scheme.{u}} {p0 : X0 ⟶ Spec (.of D)}
  {e : pullback p0 (Spec.map (CommRingCat.ofHom (algebraMap D R))) ≅ A.carrier}
  {he : e.inv ≫ pullback.snd _ _ = A.hom}
  {j : (FiniteCoefficientIndex D R)ᵒᵖ}
  (O : A.OriginalCoefficientOperationData p0 e he j)

theorem groupLawLeft_over (r : OriginalGroupLawIndex) :
    O.groupLawLeft r ≫ pullback.snd p0 ((finiteCoefficientSpecStructure D R).app j) =
      pullback.snd (originalGroupLawStructure p0 r) ((finiteCoefficientSpecStructure D R).app j) := by
  rcases r with r | (_ | _)
  · exact unitInverseWord_over _ _ _ _ _ _ O.mul_hom r
  · dsimp only [groupLawLeft,originalGroupLawStructure]
    have H := congrArg (fun z =>
      (relativeProductBaseChangeIso p0 ((finiteCoefficientSpecStructure D R).app j)).hom ≫ z)
      (mulSymmetry_word_structure _ O.mul O.mul_hom)
    simpa only [Category.assoc,relativeProductBaseChangeIso_hom_fst_snd] using! H
  · dsimp only [groupLawLeft,originalGroupLawStructure]
    have H := congrArg (fun z =>
      (relativeTripleBaseChangeIso p0 ((finiteCoefficientSpecStructure D R).app j)).hom ≫ z)
      (mulFirstTwo_word_structure _ O.mul O.mul_hom)
    simpa only [Category.assoc,relativeTripleBaseChangeIso_hom_structure] using! H

theorem groupLawRight_over (r : OriginalGroupLawIndex) :
    O.groupLawRight r ≫ pullback.snd p0 ((finiteCoefficientSpecStructure D R).app j) =
      pullback.snd (originalGroupLawStructure p0 r) ((finiteCoefficientSpecStructure D R).app j) := by
  rcases r with r | (_ | _)
  · exact unitInverseWordTarget_over _ _ O.one_hom r
  · dsimp only [groupLawRight,originalGroupLawStructure]
    rw [Category.assoc,O.mul_hom,relativeProductBaseChangeIso_hom_fst_snd]
  · dsimp only [groupLawRight,originalGroupLawStructure]
    have H := congrArg (fun z =>
      (relativeTripleBaseChangeIso p0 ((finiteCoefficientSpecStructure D R).app j)).hom ≫ z)
      (mulLastTwo_word_structure _ O.mul O.mul_hom)
    simpa only [Category.assoc,relativeTripleBaseChangeIso_hom_structure] using! H

end AbelianSchemeCore.OriginalCoefficientOperationData
end VasiuICM
#print axioms VasiuICM.AbelianSchemeCore.OriginalCoefficientOperationData.groupLawLeft_over
#print axioms VasiuICM.AbelianSchemeCore.OriginalCoefficientOperationData.groupLawRight_over
