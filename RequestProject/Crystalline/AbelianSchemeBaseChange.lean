import RequestProject.Crystalline.AbelianSchemeCore

/-! # Base change of the actual abelian-scheme core

Smoothness and properness are stable under base change. Geometric connectedness
is transported along the canonical iterated-pullback isomorphism.
-/

noncomputable section
universe u
namespace VasiuICM
open AlgebraicGeometry CategoryTheory Limits

namespace AbelianSchemeCore
variable {S T : Scheme.{u}} (A : AbelianSchemeCore S)

/-- The actual abelian scheme on the original group-scheme pullback carrier. -/
def baseChange (g : T ⟶ S) : AbelianSchemeCore T where
  toCommGroupSchemeOver := A.toCommGroupSchemeOver.baseChange g
  smooth_hom := by
    change Smooth (pullback.snd A.hom g)
    infer_instance
  isProper_hom := by
    change IsProper (pullback.snd A.hom g)
    infer_instance
  connected_fibres := by
    intro K _ _ s
    haveI : ConnectedSpace ((pullback A.hom (s ≫ g) : Scheme.{u}) : Type u) := A.connected_fibres K (s ≫ g)
    let e := (pullbackLeftPullbackSndIso A.hom g s).schemeIsoToHomeo.symm
    exact e.surjective.connectedSpace e.continuous

@[simp] theorem baseChange_toCommGroupSchemeOver (g : T ⟶ S) :
    (A.baseChange g).toCommGroupSchemeOver = A.toCommGroupSchemeOver.baseChange g := rfl

@[simp] theorem baseChange_hom (g : T ⟶ S) :
    (A.baseChange g).hom = pullback.snd A.hom g := rfl

end AbelianSchemeCore
end VasiuICM
