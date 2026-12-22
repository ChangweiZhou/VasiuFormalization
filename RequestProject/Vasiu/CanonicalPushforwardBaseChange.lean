-- The canonical actual sheaf base-change map
-- is an adjunction mate, not a gluing of arbitrarily chosen module isomorphisms.
import RequestProject.Vasiu.OpenPushforwardRestriction

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM
open Scheme.Modules
variable {X S Y T : Scheme.{u}}
  (p : X ⟶ S) (q : Y ⟶ T) (f : Y ⟶ X) (g : T ⟶ S)
  (h : f ≫ p = q ≫ g)

/-- The direct-image map of the actual pullback unit, with native composition
and commutative-square identifications retained literally. -/
def pushforwardBaseChangeAdjoint (M : X.Modules) :
    (Scheme.Modules.pushforward p).obj M ⟶
      (Scheme.Modules.pushforward g).obj
        ((Scheme.Modules.pushforward q).obj ((Scheme.Modules.pullback f).obj M)) :=
  (Scheme.Modules.pushforward p).map
      ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M) ≫
    (Scheme.Modules.pushforwardComp f p).hom.app ((Scheme.Modules.pullback f).obj M) ≫
    (Scheme.Modules.pushforwardCongr h).hom.app ((Scheme.Modules.pullback f).obj M) ≫
    (Scheme.Modules.pushforwardComp q g).inv.app ((Scheme.Modules.pullback f).obj M)

/-- Canonical sheaf-level base-change map for the original module sheaf. -/
def pushforwardBaseChangeHom (M : X.Modules) :
    (Scheme.Modules.pullback g).obj ((Scheme.Modules.pushforward p).obj M) ⟶
      (Scheme.Modules.pushforward q).obj ((Scheme.Modules.pullback f).obj M) :=
  ((Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv _ _).symm
    (pushforwardBaseChangeAdjoint p q f g h M)

/-- Exact mate readback; the local pure-tensor formula must be read from
this equality before claiming that a constructed H0 equivalence is THIS map. -/
theorem pushforwardBaseChangeHom_unit (M : X.Modules) :
    (Scheme.Modules.pullbackPushforwardAdjunction g).unit.app
        ((Scheme.Modules.pushforward p).obj M) ≫
      (Scheme.Modules.pushforward g).map (pushforwardBaseChangeHom p q f g h M) =
        pushforwardBaseChangeAdjoint p q f g h M := by
  simpa only [Adjunction.homEquiv_unit] using!
    ((Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv _ _).apply_symm_apply
      (pushforwardBaseChangeAdjoint p q f g h M)

end VasiuICM

#print axioms VasiuICM.pushforwardBaseChangeHom_unit
