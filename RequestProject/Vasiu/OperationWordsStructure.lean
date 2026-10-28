import RequestProject.Crystalline.GroupSchemeOver

noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM
variable {X S : Scheme.{u}} (p : X ⟶ S) (m : sqOver p ⟶ X)
  (hm : m ≫ p = pullback.fst p p ≫ p)

theorem mulFirstTwo_word_structure :
    (mulFirstTwo p m hm ≫ m) ≫ p =
      pullback.fst (pullback.fst p p ≫ p) p ≫ (pullback.fst p p ≫ p) := by
  simp only [Category.assoc,hm,mulFirstTwo,pullback.lift_fst_assoc]

theorem mulLastTwo_word_structure :
    (mulLastTwo p m hm ≫ m) ≫ p =
      pullback.fst (pullback.fst p p ≫ p) p ≫ (pullback.fst p p ≫ p) := by
  simp only [Category.assoc,hm,mulLastTwo,pullback.lift_fst_assoc]

include hm in
theorem mulSymmetry_word_structure :
    ((pullbackSymmetry p p).hom ≫ m) ≫ p = pullback.fst p p ≫ p := by
  rw [Category.assoc,hm,← Category.assoc,pullbackSymmetry_hom_comp_fst]
  exact (pullback.condition (f := p) (g := p)).symm

end VasiuICM
#print axioms VasiuICM.mulFirstTwo_word_structure
#print axioms VasiuICM.mulLastTwo_word_structure
#print axioms VasiuICM.mulSymmetry_word_structure
