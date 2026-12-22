import RequestProject.Vasiu.OriginalCommonStageUnitInverseLaws
import RequestProject.Vasiu.OriginalCommonStageCommutativity
import RequestProject.Vasiu.OriginalCommonStageAssociativity

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! A genuine commutative group scheme on the ACTUAL coefficient-stage
carrier, with the SAME canonical operations. All six laws are obtained from
one common-stage equality producer, not assumed group-model data. Properness
and geometric connectedness at the coefficient stage are separate questions. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
namespace VasiuICM.AbelianSchemeCore.OriginalCoefficientOperationData
variable {R D : Type u} [CommRing R] [CommRing D] [Algebra D R]
  {A : AbelianSchemeCore (Spec (.of R))}
  {X0 : Scheme.{u}} {p0 : X0 ⟶ Spec (.of D)}
  {e : pullback p0 (Spec.map (CommRingCat.ofHom (algebraMap D R))) ≅ A.carrier}
  {he : e.inv ≫ pullback.snd _ _ = A.hom}
  {j k : (FiniteCoefficientIndex D R)ᵒᵖ}
  (O : A.OriginalCoefficientOperationData p0 e he j) (h : k ⟶ j)

abbrev CoefficientSixLawEquations : Prop :=
  ∀ r : OriginalGroupLawIndex,
    finiteCoefficientBaseChangeTransition (originalGroupLawStructure p0 r) h ≫
      O.groupLawLeft r ≫ pullback.fst p0 ((finiteCoefficientSpecStructure D R).app j) =
    finiteCoefficientBaseChangeTransition (originalGroupLawStructure p0 r) h ≫
      O.groupLawRight r ≫ pullback.fst p0 ((finiteCoefficientSpecStructure D R).app j)

def coefficientCommGroupOfSixLaws (heq : O.CoefficientSixLawEquations h) :
    CommGroupSchemeOver ((finiteCoefficientSpecDiagram D R).obj k) := by
  let H := finiteCoefficientBaseChangeTransition_isPullback p0 h
  have hu := O.unit_inverse_laws_at_common_stage h (fun r => heq (.inl r))
  refine {
    carrier := finiteCoefficientBaseChangeObj p0 k
    hom := pullback.snd p0 ((finiteCoefficientSpecStructure D R).app k)
    one := cartesianOperationOne H O.one O.one_hom
    inv := cartesianOperationInv H O.inv O.inv_hom
    mul := cartesianOperationMul H O.mul O.mul_hom
    one_hom := cartesianOperationOne_snd H O.one O.one_hom
    inv_hom := cartesianOperationInv_snd H O.inv O.inv_hom
    mul_hom := cartesianOperationMul_snd H O.mul O.mul_hom
    one_mul := hu .leftUnit
    mul_one := hu .rightUnit
    inv_mul_cancel := hu .leftInverse
    mul_inv_cancel := hu .rightInverse
    mul_assoc := O.associativity_at_common_stage h (heq (.inr true))
    mul_comm := O.commutativity_at_common_stage h (heq (.inr false)) }

@[simp] theorem coefficientCommGroupOfSixLaws_carrier (heq : O.CoefficientSixLawEquations h) :
    (O.coefficientCommGroupOfSixLaws h heq).carrier = finiteCoefficientBaseChangeObj p0 k := rfl

@[simp] theorem coefficientCommGroupOfSixLaws_hom (heq : O.CoefficientSixLawEquations h) :
    (O.coefficientCommGroupOfSixLaws h heq).hom =
      pullback.snd p0 ((finiteCoefficientSpecStructure D R).app k) := rfl

@[simp] theorem coefficientCommGroupOfSixLaws_one (heq : O.CoefficientSixLawEquations h) :
    (O.coefficientCommGroupOfSixLaws h heq).one = cartesianOperationOne
      (finiteCoefficientBaseChangeTransition_isPullback p0 h) O.one O.one_hom := rfl

@[simp] theorem coefficientCommGroupOfSixLaws_inv (heq : O.CoefficientSixLawEquations h) :
    (O.coefficientCommGroupOfSixLaws h heq).inv = cartesianOperationInv
      (finiteCoefficientBaseChangeTransition_isPullback p0 h) O.inv O.inv_hom := rfl

@[simp] theorem coefficientCommGroupOfSixLaws_mul (heq : O.CoefficientSixLawEquations h) :
    (O.coefficientCommGroupOfSixLaws h heq).mul = cartesianOperationMul
      (finiteCoefficientBaseChangeTransition_isPullback p0 h) O.mul O.mul_hom := rfl

theorem exists_coefficient_commGroupOnActualCarrier
    [QuasiCompact p0] [LocallyOfFiniteType p0] :
    ∃ (k : (FiniteCoefficientIndex D R)ᵒᵖ) (h : k ⟶ j),
      ∃ heq : O.CoefficientSixLawEquations h,
        let G := O.coefficientCommGroupOfSixLaws h heq
        G.carrier = finiteCoefficientBaseChangeObj p0 k ∧
        G.hom = pullback.snd p0 ((finiteCoefficientSpecStructure D R).app k) ∧
        G.one = cartesianOperationOne (finiteCoefficientBaseChangeTransition_isPullback p0 h) O.one O.one_hom ∧
        G.inv = cartesianOperationInv (finiteCoefficientBaseChangeTransition_isPullback p0 h) O.inv O.inv_hom ∧
        G.mul = cartesianOperationMul (finiteCoefficientBaseChangeTransition_isPullback p0 h) O.mul O.mul_hom := by
  obtain ⟨k,h,heq⟩ := O.six_laws_fixedModel_eventually
  exact ⟨k,h,heq,rfl,rfl,rfl,rfl,rfl⟩

end VasiuICM.AbelianSchemeCore.OriginalCoefficientOperationData
#print axioms VasiuICM.AbelianSchemeCore.OriginalCoefficientOperationData.coefficientCommGroupOfSixLaws
#print axioms VasiuICM.AbelianSchemeCore.OriginalCoefficientOperationData.exists_coefficient_commGroupOnActualCarrier
