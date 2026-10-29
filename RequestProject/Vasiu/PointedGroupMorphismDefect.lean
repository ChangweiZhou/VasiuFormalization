import RequestProject.Crystalline.GroupSchemeOver

/-! The actual Hom(Over S) multiplication defect of a pointed morphism.
Both identity-axis equalities follow from the original group laws, not from
assuming the pointed morphism is a group homomorphism. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace VasiuICM.PointedGroupMorphismDefect
variable {S : Scheme.{u}} (G H : CommGroupSchemeOver S)
  (f : G.carrier ⟶ H.carrier) (hf : f ≫ H.hom = G.hom)

abbrev productOver : Over S := Over.mk (pullback.fst G.hom G.hom ≫ G.hom)
def first : productOver G ⟶ G.overObj := Over.homMk (pullback.fst G.hom G.hom)
def second : productOver G ⟶ G.overObj :=
  Over.homMk (pullback.snd G.hom G.hom) pullback.condition.symm
def multiply : productOver G ⟶ G.overObj := Over.homMk G.mul G.mul_hom
def morphismOver : G.overObj ⟶ H.overObj := Over.homMk f hf

def defectOver : productOver G ⟶ H.overObj :=
  (multiply G ≫ morphismOver G H f hf) *
    ((first G ≫ morphismOver G H f hf) * (second G ≫ morphismOver G H f hf))⁻¹

def defect : pullback G.hom G.hom ⟶ H.carrier := (defectOver G H f hf).left

theorem defect_over : defect G H f hf ≫ H.hom = pullback.fst G.hom G.hom ≫ G.hom :=
  (defectOver G H f hf).w

def leftAxisOver : G.overObj ⟶ productOver G :=
  Over.homMk (oneSectionLift G.hom G.one G.one_hom)
    (by simp [oneSectionLift,Category.assoc,G.one_hom])
def rightAxisOver : G.overObj ⟶ productOver G :=
  Over.homMk (sectionOneLift G.hom G.one G.one_hom)
    (by simp [sectionOneLift,Category.assoc])

theorem leftAxis_defect (hpoint : G.one ≫ f = H.one) :
    oneSectionLift G.hom G.one G.one_hom ≫ defect G H f hf = G.hom ≫ H.one := by
  let h := morphismOver G H f hf
  have hm : leftAxisOver G ≫ (multiply G ≫ h) = h := by
    apply Over.OverMorphism.ext
    change oneSectionLift G.hom G.one G.one_hom ≫ (G.mul ≫ f) = f
    rw [← Category.assoc,G.one_mul,Category.id_comp]
  have h1 : leftAxisOver G ≫ (first G ≫ h) = 1 := by
    apply Over.OverMorphism.ext
    change oneSectionLift G.hom G.one G.one_hom ≫ (pullback.fst G.hom G.hom ≫ f) = G.hom ≫ H.one
    simp only [oneSectionLift,← Category.assoc,pullback.lift_fst]
    rw [Category.assoc,hpoint]
  have h2 : leftAxisOver G ≫ (second G ≫ h) = h := by
    apply Over.OverMorphism.ext
    change oneSectionLift G.hom G.one G.one_hom ≫ (pullback.snd G.hom G.hom ≫ f) = f
    simp only [oneSectionLift,← Category.assoc,pullback.lift_snd,Category.id_comp]
  have hd : leftAxisOver G ≫ defectOver G H f hf = 1 := by
    change leftAxisOver G ≫ ((multiply G ≫ h) * ((first G ≫ h) * (second G ≫ h))⁻¹) = 1
    rw [MonObj.comp_mul,GrpObj.comp_inv,MonObj.comp_mul,hm,h1,h2,one_mul,mul_inv_cancel]
  exact congrArg (fun z : G.overObj ⟶ H.overObj => z.left) hd

theorem rightAxis_defect (hpoint : G.one ≫ f = H.one) :
    sectionOneLift G.hom G.one G.one_hom ≫ defect G H f hf = G.hom ≫ H.one := by
  let h := morphismOver G H f hf
  have hm : rightAxisOver G ≫ (multiply G ≫ h) = h := by
    apply Over.OverMorphism.ext
    change sectionOneLift G.hom G.one G.one_hom ≫ (G.mul ≫ f) = f
    rw [← Category.assoc,G.mul_one,Category.id_comp]
  have h1 : rightAxisOver G ≫ (first G ≫ h) = h := by
    apply Over.OverMorphism.ext
    change sectionOneLift G.hom G.one G.one_hom ≫ (pullback.fst G.hom G.hom ≫ f) = f
    simp only [sectionOneLift,← Category.assoc,pullback.lift_fst,Category.id_comp]
  have h2 : rightAxisOver G ≫ (second G ≫ h) = 1 := by
    apply Over.OverMorphism.ext
    change sectionOneLift G.hom G.one G.one_hom ≫ (pullback.snd G.hom G.hom ≫ f) = G.hom ≫ H.one
    simp only [sectionOneLift,← Category.assoc,pullback.lift_snd]
    rw [Category.assoc,hpoint]
  have hd : rightAxisOver G ≫ defectOver G H f hf = 1 := by
    change rightAxisOver G ≫ ((multiply G ≫ h) * ((first G ≫ h) * (second G ≫ h))⁻¹) = 1
    rw [MonObj.comp_mul,GrpObj.comp_inv,MonObj.comp_mul,hm,h1,h2,mul_one,mul_inv_cancel]
  exact congrArg (fun z : G.overObj ⟶ H.overObj => z.left) hd

end VasiuICM.PointedGroupMorphismDefect
#print axioms VasiuICM.PointedGroupMorphismDefect.defect_over
#print axioms VasiuICM.PointedGroupMorphismDefect.leftAxis_defect
#print axioms VasiuICM.PointedGroupMorphismDefect.rightAxis_defect
