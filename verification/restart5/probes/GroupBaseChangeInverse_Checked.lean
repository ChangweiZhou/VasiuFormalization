import RequestProject.Crystalline.MultiplicationByN
set_option autoImplicit false
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped MonObj
namespace VasiuICM.CommGroupSchemeOver
variable {S T : Scheme.{u}} (G : CommGroupSchemeOver S) (g : T ⟶ S)
theorem baseChange_inv_eq : (G.baseChange g).inv =
    ((Over.pullback g).map (GroupSchemeOver.invHomMk G.inv_hom)).left := rfl
@[reassoc] theorem baseChange_inv_comp_fst :
    (G.baseChange g).inv ≫ pullback.fst G.hom g =
      pullback.fst G.hom g ≫ G.inv := by
  rw [baseChange_inv_eq]
  simp only [Over.pullback_map_left, Over.mk_hom, GroupSchemeOver.invHomMk, Over.homMk_left, pullback.lift_fst]
end VasiuICM.CommGroupSchemeOver
#print axioms VasiuICM.CommGroupSchemeOver.baseChange_inv_comp_fst
