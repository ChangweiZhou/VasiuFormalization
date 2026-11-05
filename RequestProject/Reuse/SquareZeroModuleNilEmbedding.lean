import RequestProject.Reuse.SquareZeroModuleAlgebra
import RequestProject.Reuse.AugmentationNilAlgebraCategory
import Mathlib.Algebra.Category.ModuleCat.Basic
noncomputable section
open CategoryTheory
namespace VasiuICM
universe uA uM
variable (A : Type uA) [CommRing A]
def squareZeroModuleNilObject (M : Type uM) [AddCommGroup M] [Module A M] : AugmentationNilAlgebra.{uA,uM} A := by
  exact AugmentationNilAlgebra.of A (VasiuSquareZeroModule.Carrier M)
    ⟨2, VasiuSquareZeroModule.augmentation_square_zero A M⟩

def squareZeroModuleNilFunctor : ModuleCat.{uM} A ⥤ AugmentationNilAlgebra.{uA,uM} A := by
  exact {
    obj := fun M => squareZeroModuleNilObject A M
    map := fun {M N} f => VasiuSquareZeroModule.map A M N f.hom
    map_id := by
      intro M
      exact VasiuSquareZeroModule.map_id A M
    map_comp := by
      intro M N P f g
      exact VasiuSquareZeroModule.map_comp A M N P f.hom g.hom }

theorem squareZeroModuleNilFunctor_obj (M : ModuleCat.{uM} A) : (squareZeroModuleNilFunctor A).obj M = squareZeroModuleNilObject A M := by
  rfl

theorem squareZeroModuleNilFunctor_map_apply (M N : ModuleCat.{uM} A) (f : M ⟶ N) (x : M) :
  ((squareZeroModuleNilFunctor A).map f) x = f.hom x := by
  rfl

end VasiuICM
set_option pp.universes true
#check @VasiuICM.squareZeroModuleNilObject
#print axioms VasiuICM.squareZeroModuleNilObject
#check @VasiuICM.squareZeroModuleNilFunctor
#print axioms VasiuICM.squareZeroModuleNilFunctor
#check @VasiuICM.squareZeroModuleNilFunctor_obj
#print axioms VasiuICM.squareZeroModuleNilFunctor_obj
#check @VasiuICM.squareZeroModuleNilFunctor_map_apply
#print axioms VasiuICM.squareZeroModuleNilFunctor_map_apply
