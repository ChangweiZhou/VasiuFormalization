import RequestProject.Vasiu.PushforwardDifferentialSectionMapLift

/-! Literal original-section evaluation of a pushforward module Hom, with its
actual base section action pinned before later function-field elaboration. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry Opposite
namespace VasiuICM

def pushforwardHomSectionMap {X Y : Scheme.{u}} (g : X ⟶ Y)
    (M : X.Modules) (N : Y.Modules)
    (φ : (Scheme.Modules.pushforward g).obj M ⟶ N) (U : Y.Opens) :
    letI : Module Γ(Y,U) Γ(M,g ⁻¹ᵁ U) := Module.compHom _ (g.app U).hom
    Γ(M,g ⁻¹ᵁ U) →ₗ[Γ(Y,U)] Γ(N,U) := by
  letI : Module Γ(Y,U) Γ(M,g ⁻¹ᵁ U) := Module.compHom _ (g.app U).hom
  exact (φ.val.app (op U)).hom.comp (pushforwardSectionsLinearEquiv g M U).symm.toLinearMap

theorem pushforwardHomSectionMap_apply {X Y : Scheme.{u}} (g : X ⟶ Y)
    (M : X.Modules) (N : Y.Modules)
    (φ : (Scheme.Modules.pushforward g).obj M ⟶ N) (U : Y.Opens)
    (s : Γ(M,g ⁻¹ᵁ U)) :
    pushforwardHomSectionMap g M N φ U s = Scheme.Modules.Hom.app φ U s := rfl

end VasiuICM
#print axioms VasiuICM.pushforwardHomSectionMap_apply
