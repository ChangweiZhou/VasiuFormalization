import RequestProject.Vasiu.OriginalOperationUnitInverseWords
import RequestProject.Vasiu.OriginalOperationAssociativityWord
import RequestProject.Vasiu.OriginalOperationCommutativityWord

/-! Six laws for compatible operations on the SAME carrier.
Only canonical q/pair/triple epimorphisms are used for reflection. No laws are
fields of the input, and no original full-ring or coefficient-stage is fixed. -/
set_option autoImplicit false
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.GenericCompatibleOperations

structure CompatibleOperations {S T : Scheme.{u}} (A : AbelianSchemeCore S)
    {Y : Scheme.{u}} (p : Y ⟶ T) (b : S ⟶ T) (q : A.carrier ⟶ Y)
    (hq : q ≫ p = A.hom ≫ b) where
  one : T ⟶ Y
  inv : Y ⟶ Y
  mul : pullback p p ⟶ Y
  one_hom : one ≫ p = 𝟙 T
  inv_hom : inv ≫ p = p
  mul_hom : mul ≫ p = pullback.fst p p ≫ p
  one_readback : b ≫ one = A.one ≫ q
  inv_readback : q ≫ inv = A.inv ≫ q
  mul_readback : pullback.map A.hom A.hom p p q q b hq.symm hq.symm ≫ mul = A.mul ≫ q

namespace CompatibleOperations
variable {S T : Scheme.{u}} {A : AbelianSchemeCore S}
  {Y : Scheme.{u}} {p : Y ⟶ T} {b : S ⟶ T} {q : A.carrier ⟶ Y}
  {hq : q ≫ p = A.hom ≫ b}
  (O : CompatibleOperations A p b q hq)

 theorem one_mul [Epi q] : oneSectionLift p O.one O.one_hom ≫ O.mul = 𝟙 Y := by
  apply (cancel_epi q).mp
  simpa only [Category.comp_id,Category.assoc] using!
    A.originalToStage_leftUnit_word (p := p) (b := b) (q := q) (hq := hq)
      (oneE := O.one) (mulE := O.mul) (h1 := O.one_hom)
      (hone := O.one_readback) (hmul := O.mul_readback)

 theorem mul_one [Epi q] : sectionOneLift p O.one O.one_hom ≫ O.mul = 𝟙 Y := by
  apply (cancel_epi q).mp
  simpa only [Category.comp_id,Category.assoc] using!
    A.originalToStage_rightUnit_word (p := p) (b := b) (q := q) (hq := hq)
      (oneE := O.one) (mulE := O.mul) (h1 := O.one_hom)
      (hone := O.one_readback) (hmul := O.mul_readback)

 theorem inv_mul_cancel [Epi q] : invLeftLift p O.inv O.inv_hom ≫ O.mul = p ≫ O.one := by
  apply (cancel_epi q).mp
  simpa only [Category.assoc] using!
    A.originalToStage_leftInverse_word (p := p) (b := b) (q := q) (hq := hq)
      (oneE := O.one) (invE := O.inv) (mulE := O.mul) (hi := O.inv_hom)
      (hone := O.one_readback) (hinv := O.inv_readback) (hmul := O.mul_readback)

 theorem mul_inv_cancel [Epi q] : invRightLift p O.inv O.inv_hom ≫ O.mul = p ≫ O.one := by
  apply (cancel_epi q).mp
  simpa only [Category.assoc] using!
    A.originalToStage_rightInverse_word (p := p) (b := b) (q := q) (hq := hq)
      (oneE := O.one) (invE := O.inv) (mulE := O.mul) (hi := O.inv_hom)
      (hone := O.one_readback) (hinv := O.inv_readback) (hmul := O.mul_readback)

 theorem mul_assoc [Epi (operationTripleMap A.hom p b q hq)] :
    mulFirstTwo p O.mul O.mul_hom ≫ O.mul = mulLastTwo p O.mul O.mul_hom ≫ O.mul := by
  apply (cancel_epi (operationTripleMap A.hom p b q hq)).mp
  exact A.originalToStage_associativity_word p b q hq O.mul O.mul_hom O.mul_readback

 theorem mul_comm [Epi (pullback.map A.hom A.hom p p q q b hq.symm hq.symm)] :
    (pullbackSymmetry p p).hom ≫ O.mul = O.mul := by
  apply (cancel_epi (pullback.map A.hom A.hom p p q q b hq.symm hq.symm)).mp
  exact A.originalToStage_commutativity_word p b q hq O.mul O.mul_readback

variable [Epi q]
  [Epi (pullback.map A.hom A.hom p p q q b hq.symm hq.symm)]
  [Epi (operationTripleMap A.hom p b q hq)]

 def toCommGroup : CommGroupSchemeOver T where
  carrier := Y
  hom := p
  one := O.one
  inv := O.inv
  mul := O.mul
  one_hom := O.one_hom
  inv_hom := O.inv_hom
  mul_hom := O.mul_hom
  one_mul := O.one_mul
  mul_one := O.mul_one
  inv_mul_cancel := O.inv_mul_cancel
  mul_inv_cancel := O.mul_inv_cancel
  mul_assoc := O.mul_assoc
  mul_comm := O.mul_comm

@[simp] theorem toCommGroup_carrier : O.toCommGroup.carrier = Y := rfl
@[simp] theorem toCommGroup_hom : O.toCommGroup.hom = p := rfl
@[simp] theorem toCommGroup_one : O.toCommGroup.one = O.one := rfl
@[simp] theorem toCommGroup_inv : O.toCommGroup.inv = O.inv := rfl
@[simp] theorem toCommGroup_mul : O.toCommGroup.mul = O.mul := rfl

theorem toCommGroup_one_readback : b ≫ O.toCommGroup.one = A.one ≫ q := O.one_readback
theorem toCommGroup_inv_readback : q ≫ O.toCommGroup.inv = A.inv ≫ q := O.inv_readback
theorem toCommGroup_mul_readback :
    pullback.map A.hom A.hom p p q q b hq.symm hq.symm ≫ O.toCommGroup.mul =
      A.mul ≫ q := O.mul_readback

end CompatibleOperations
end VasiuICM.GenericCompatibleOperations
#print axioms VasiuICM.GenericCompatibleOperations.CompatibleOperations.one_mul
#print axioms VasiuICM.GenericCompatibleOperations.CompatibleOperations.mul_one
#print axioms VasiuICM.GenericCompatibleOperations.CompatibleOperations.inv_mul_cancel
#print axioms VasiuICM.GenericCompatibleOperations.CompatibleOperations.mul_inv_cancel
#print axioms VasiuICM.GenericCompatibleOperations.CompatibleOperations.mul_assoc
#print axioms VasiuICM.GenericCompatibleOperations.CompatibleOperations.mul_comm
#print axioms VasiuICM.GenericCompatibleOperations.CompatibleOperations.toCommGroup
