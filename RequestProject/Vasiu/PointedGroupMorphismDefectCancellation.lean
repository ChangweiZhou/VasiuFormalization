import RequestProject.Vasiu.PointedGroupMorphismDefect

/-! Vanishing of the actual Hom(Over S) defect gives literal compatibility
with the independently supplied original target multiplication. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace VasiuICM.PointedGroupMorphismDefect
variable {S : Scheme.{u}} (G H : CommGroupSchemeOver S)
  (f : G.carrier ⟶ H.carrier) (hf : f ≫ H.hom = G.hom)

theorem multiplication_compatibility_of_defect_zero
    (hd : defect G H f hf = pullback.snd G.hom G.hom ≫ G.hom ≫ H.one) :
    G.mul ≫ f =
      pullback.lift (pullback.fst G.hom G.hom ≫ f) (pullback.snd G.hom G.hom ≫ f)
        (by simp only [Category.assoc,hf]; exact pullback.condition) ≫ H.mul := by
  have hzero : defectOver G H f hf = 1 := by
    apply Over.OverMorphism.ext
    change defect G H f hf = (pullback.fst G.hom G.hom ≫ G.hom) ≫ H.one
    rw [hd,← Category.assoc,pullback.condition]
  have hmul : multiply G ≫ morphismOver G H f hf =
      (first G ≫ morphismOver G H f hf) * (second G ≫ morphismOver G H f hf) :=
    mul_inv_eq_one.mp hzero
  exact congrArg (fun z : productOver G ⟶ H.overObj => z.left) hmul

end VasiuICM.PointedGroupMorphismDefect
#print axioms VasiuICM.PointedGroupMorphismDefect.multiplication_compatibility_of_defect_zero
