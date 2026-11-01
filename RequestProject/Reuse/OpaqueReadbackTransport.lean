import Mathlib.CategoryTheory.EpiMono
set_option autoImplicit false
universe v u
namespace VasiuICM.OpaqueReadbackTransport
open CategoryTheory

theorem of_maps_eq {C : Type u} [Category.{v} C] {S X Y : C}
    (qX qX' : S ⟶ X) (qY qY' : S ⟶ Y) (f : X ⟶ Y)
    (hX : qX = qX') (hY : qY = qY') (h : qX ≫ f = qY) : qX' ≫ f = qY' :=
  (congrArg (fun t => t ≫ f) hX).symm.trans (h.trans hY)

theorem ground_of_epi {C : Type u} [Category.{v} C] {S X Y T : C}
    (qX : S ⟶ X) (qY : S ⟶ Y) (f : X ⟶ Y)
    (pX : X ⟶ T) (pY : Y ⟶ T) [Epi qX]
    (h : qX ≫ f = qY) (hg : qY ≫ pY = qX ≫ pX) : f ≫ pY = pX :=
  (cancel_epi qX).1 ((Category.assoc qX f pY).symm.trans
    ((congrArg (fun t => t ≫ pY) h).trans hg))

end VasiuICM.OpaqueReadbackTransport
#print axioms VasiuICM.OpaqueReadbackTransport.of_maps_eq
#print axioms VasiuICM.OpaqueReadbackTransport.ground_of_epi
