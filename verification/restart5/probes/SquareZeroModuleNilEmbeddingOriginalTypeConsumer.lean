import RequestProject.Reuse.SquareZeroModuleNilEmbedding
set_option pp.universes true
noncomputable section
open CategoryTheory
namespace VasiuICM
universe uA uM
variable (A : Type uA) [CommRing A]
def consume_squareZeroModuleNilObject (M : Type uM) [AddCommGroup M] [Module A M] : AugmentationNilAlgebra.{uA,uM} A := squareZeroModuleNilObject A M

def consume_squareZeroModuleNilFunctor : ModuleCat.{uM} A ⥤ AugmentationNilAlgebra.{uA,uM} A := squareZeroModuleNilFunctor A

theorem consume_squareZeroModuleNilFunctor_obj (M : ModuleCat.{uM} A) : (squareZeroModuleNilFunctor A).obj M = squareZeroModuleNilObject A M := squareZeroModuleNilFunctor_obj A M

theorem consume_squareZeroModuleNilFunctor_map_apply (M N : ModuleCat.{uM} A) (f : M ⟶ N) (x : M) :
  ((squareZeroModuleNilFunctor A).map f) x = f.hom x := squareZeroModuleNilFunctor_map_apply A M N f x

end VasiuICM
