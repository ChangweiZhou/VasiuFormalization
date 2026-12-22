import RequestProject.Vasiu.OriginalOperationAssociativityWord
import RequestProject.Vasiu.OriginalOperationCommutativityWord
import RequestProject.Vasiu.OriginalCoefficientUnitInverseWordReadbacks
import RequestProject.Vasiu.CartesianUnitInverseWords

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! The SIX genuine group equations of the SAME original operation payload,
indexed by their actual fixed source schemes. No stage equations assumed. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
namespace VasiuICM
abbrev OriginalGroupLawIndex := UnitInverseWordIndex ⊕ Bool
variable {D : Type u} [CommRing D] {X0 : Scheme.{u}} (p0 : X0 ⟶ Spec (.of D))

def originalGroupLawSource : OriginalGroupLawIndex → Scheme.{u}
  | .inl _ => X0
  | .inr false => pullback p0 p0
  | .inr true => cubeOver p0

def originalGroupLawStructure : ∀ r, originalGroupLawSource p0 r ⟶ Spec (.of D)
  | .inl _ => p0
  | .inr false => pullback.fst p0 p0 ≫ p0
  | .inr true => pullback.fst (pullback.fst p0 p0 ≫ p0) p0 ≫ (pullback.fst p0 p0 ≫ p0)

instance originalGroupLawStructure_qc [QuasiCompact p0] (r : OriginalGroupLawIndex) :
    QuasiCompact (originalGroupLawStructure p0 r) := by
  rcases r with r | (_ | _) <;> dsimp [originalGroupLawStructure] <;> infer_instance

namespace AbelianSchemeCore.OriginalCoefficientOperationData
variable {p0}
variable {R : Type u} [CommRing R] [Algebra D R]
  {A : AbelianSchemeCore (Spec (.of R))}
  {e : pullback p0 (Spec.map (CommRingCat.ofHom (algebraMap D R))) ≅ A.carrier}
  {he : e.inv ≫ pullback.snd _ _ = A.hom}
  {j : (FiniteCoefficientIndex D R)ᵒᵖ}
  (O : A.OriginalCoefficientOperationData p0 e he j)

def groupLawLeft : ∀ r : OriginalGroupLawIndex,
    finiteCoefficientBaseChangeObj (originalGroupLawStructure p0 r) j ⟶
      finiteCoefficientBaseChangeObj p0 j
  | .inl r => unitInverseWord (pullback.snd _ _) O.one O.inv O.one_hom O.inv_hom O.mul r
  | .inr false => (relativeProductBaseChangeIso p0 ((finiteCoefficientSpecStructure D R).app j)).hom ≫
      (pullbackSymmetry (pullback.snd p0 ((finiteCoefficientSpecStructure D R).app j))
        (pullback.snd p0 ((finiteCoefficientSpecStructure D R).app j))).hom ≫ O.mul
  | .inr true => (relativeTripleBaseChangeIso p0 ((finiteCoefficientSpecStructure D R).app j)).hom ≫
      mulFirstTwo (pullback.snd _ _) O.mul O.mul_hom ≫ O.mul

def groupLawRight : ∀ r : OriginalGroupLawIndex,
    finiteCoefficientBaseChangeObj (originalGroupLawStructure p0 r) j ⟶
      finiteCoefficientBaseChangeObj p0 j
  | .inl r => unitInverseWordTarget (pullback.snd _ _) O.one r
  | .inr false => (relativeProductBaseChangeIso p0 ((finiteCoefficientSpecStructure D R).app j)).hom ≫ O.mul
  | .inr true => (relativeTripleBaseChangeIso p0 ((finiteCoefficientSpecStructure D R).app j)).hom ≫
      mulLastTwo (pullback.snd _ _) O.mul O.mul_hom ≫ O.mul

theorem groupLaw_ambient (r : OriginalGroupLawIndex) :
    finiteCoefficientBaseChangeProjection (originalGroupLawStructure p0 r) j ≫ O.groupLawLeft r =
      finiteCoefficientBaseChangeProjection (originalGroupLawStructure p0 r) j ≫ O.groupLawRight r := by
  rcases r with r | (_ | _)
  · obtain ⟨h1,h2,h3,h4⟩ := O.unit_inverse_words_ambient
    cases r with
    | leftUnit => simpa only [groupLawLeft,groupLawRight,originalGroupLawStructure,
        unitInverseWord,unitInverseGraph,unitInverseWordTarget,Category.comp_id] using h1
    | rightUnit => simpa only [groupLawLeft,groupLawRight,originalGroupLawStructure,
        unitInverseWord,unitInverseGraph,unitInverseWordTarget,Category.comp_id] using h2
    | leftInverse => exact h3
    | rightInverse => exact h4
  · exact O.commutativity_word_ambient
  · exact O.associativity_word_ambient

end AbelianSchemeCore.OriginalCoefficientOperationData
end VasiuICM
#print axioms VasiuICM.AbelianSchemeCore.OriginalCoefficientOperationData.groupLaw_ambient
