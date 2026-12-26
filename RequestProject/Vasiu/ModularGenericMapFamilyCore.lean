import RequestProject.Vasiu.ModularGenericMapPackageCore
import RequestProject.Vasiu.StandardModularActualGenericBoundary

/-! Datum-family adapter for the map-package core. No non-isomorphism field
is needed. This algebraic dispatch alone is not an all-index canonical model. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
namespace VasiuICM.StandardModularGenericMapBoundary
open ModularCurveLiteralSemantics StandardModularGenericMapPackageCore
open StandardModularActualGenericBoundary
variable {p : ℕ} {hp : p.Prime}

def packageObj (P : ModularGenericMapPackage p hp) :
    boundary.Datum → GenericShimuraVariety (boundary.reflexField .adjoint) (basePrime p hp)
  | .cover => P.coverObject
  | .adjoint => P.adjointObject
  | .target => P.targetObject

def packageMap (P : ModularGenericMapPackage p hp) :
    (X Y : boundary.Datum) → DatumMapAllowed X Y →
      ((packageObj P X).carrier ⟶ (packageObj P Y).carrier)
  | .cover, .cover, _ => 𝟙 _
  | .cover, .adjoint, _ => P.coverToAdjoint
  | .adjoint, .adjoint, _ => 𝟙 _
  | .target, .cover, _ => P.targetToCover
  | .target, .adjoint, _ => P.targetToCover ≫ P.coverToAdjoint
  | .target, .target, _ => 𝟙 _
  | .adjoint, .cover, h => h.elim
  | .cover, .target, _ => haveI := P.targetToCover_isIso; inv P.targetToCover
  | .adjoint, .target, h => h.elim

def packageFamily (P : ModularGenericMapPackage p hp) :
    GSVMapFamily (boundary.reflexField .adjoint) (basePrime p hp) where
  obj := packageObj P
  testClass_eq X := by
    cases X
    · exact P.coverObject_testClass
    · exact P.adjointObject_testClass
    · exact P.targetObject_testClass
  map := packageMap P
  map_over X Y h := by
    cases X <;> cases Y
    · exact Category.id_comp _
    · exact P.coverToAdjoint_over
    · haveI := P.targetToCover_isIso
      change inv P.targetToCover ≫ P.targetObject.structureMorphism = _
      rw [← P.targetToCover_over, IsIso.inv_hom_id_assoc]
      rfl
    · exact h.elim
    · exact Category.id_comp _
    · exact h.elim
    · exact P.targetToCover_over
    · change (P.targetToCover ≫ P.coverToAdjoint) ≫ P.adjointObject.structureMorphism = _
      rw [Category.assoc, P.coverToAdjoint_over, P.targetToCover_over]
      rfl
    · exact Category.id_comp _
  map_integral X Y h := by
    haveI := P.targetToCover_isIso
    haveI := P.coverToAdjoint_integral
    cases X <;> cases Y
    · exact (inferInstance : IsIntegralHom (𝟙 P.coverObject.carrier))
    · exact P.coverToAdjoint_integral
    · haveI := P.targetToCover_isIso
      exact (inferInstance : IsIntegralHom (inv P.targetToCover))
    · exact h.elim
    · exact (inferInstance : IsIntegralHom (𝟙 P.adjointObject.carrier))
    · exact h.elim
    · exact (inferInstance : IsIntegralHom P.targetToCover)
    · exact (inferInstance : IsIntegralHom (P.targetToCover ≫ P.coverToAdjoint))
    · exact (inferInstance : IsIntegralHom (𝟙 P.targetObject.carrier))

@[simp] theorem packageFamily_obj_cover (P : ModularGenericMapPackage p hp) :
    (packageFamily P).obj .cover = P.coverObject := rfl
@[simp] theorem packageFamily_obj_adjoint (P : ModularGenericMapPackage p hp) :
    (packageFamily P).obj .adjoint = P.adjointObject := rfl
@[simp] theorem packageFamily_obj_target (P : ModularGenericMapPackage p hp) :
    (packageFamily P).obj .target = P.targetObject := rfl
@[simp] theorem packageFamily_map_coverToAdjoint (P : ModularGenericMapPackage p hp) (h) :
    (packageFamily P).map .cover .adjoint h = P.coverToAdjoint := rfl
@[simp] theorem packageFamily_map_targetToCover (P : ModularGenericMapPackage p hp) (h) :
    (packageFamily P).map .target .cover h = P.targetToCover := rfl

#print axioms packageFamily
#print axioms packageFamily_map_coverToAdjoint
end VasiuICM.StandardModularGenericMapBoundary
