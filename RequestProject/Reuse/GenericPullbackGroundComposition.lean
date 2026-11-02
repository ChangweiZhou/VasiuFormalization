import Mathlib.AlgebraicGeometry.Pullbacks
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM
 theorem genericPullbackGroundComposition {X B K Y : Scheme}
    (p : X ⟶ B) (v : K ⟶ B) (e : pullback p v ≅ Y)
    (a : Y ⟶ K) (h : e.inv ≫ pullback.snd p v = a) :
    (e.inv ≫ pullback.fst p v) ≫ p = a ≫ v :=
  (Category.assoc _ _ _).trans
    ((congrArg (fun f => e.inv ≫ f) (pullback.condition (f := p) (g := v))).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (fun f => f ≫ v) h)))
end VasiuICM
