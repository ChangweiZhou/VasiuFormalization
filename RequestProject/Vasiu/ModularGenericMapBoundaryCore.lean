import RequestProject.Vasiu.ModularGenericMapFamilyCore

/-! Algebraic boundary adapter, explicitly retaining the historical dispatch
limitation: objects and maps depend on datum and arithmetic base, NOT on group,
level, or the particular finite group morphism. It is not a global canonical
Shimura functor. Exact principal-three meaning requires the separate produced
full-Hom uniformizations and commuting comparison square. Smooth test class is
not identified with full healthy regularity. No historical module is replaced. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
namespace VasiuICM.StandardModularGenericMapBoundary
open ModularCurveLiteralSemantics StandardModularGenericMapPackageCore
open StandardModularActualGenericBoundary StandardModularFixedModelBoundary
variable {p : ℕ} {hp : p.Prime} (P : ModularGenericMapPackage p hp)

open Classical in
def familyAt (E : ReflexNumberField) (w : ReflexPrimeDatum E) : GSVMapFamily E w :=
  if h : E = boundary.reflexField .adjoint ∧ HEq w (basePrime p hp) then
    GSVMapFamily.transport h.1 h.2 (packageFamily P)
  else constantMapFamily (pointVariety E w) rfl

theorem familyAt_base :
    familyAt P (boundary.reflexField .adjoint) (basePrime p hp) = packageFamily P := by
  rw [familyAt, dif_pos ⟨rfl, HEq.rfl⟩]
  rfl

def mapPackageBoundary : ModelGeometryBoundary.{0} boundary where
  healthyRegularTestClass := fun _ w =>
    ICMGeometry.HealthyRegularTestClass.smoothTestClass w.localRing
  genericShimuraVariety := fun _ _ X E w => (familyAt P E w).obj X
  genericShimuraVariety_testClass := fun _ _ X E w => (familyAt P E w).testClass_eq X
  finiteMapFunctoriality := fun {_ _ X₁ X₂ _ _ _ _} f =>
    familyBaseChangeMap (fun u => familyAt P _ u) X₂ X₁
      (allowed_of_mapsDatum _ f.tripleMap.pairMap.mapsDatum)
      f.targetReflexField_le_source f.sourcePrime_liesOver_target

theorem mapPackageBoundary_cover
    (G : AffineGroupHopf.{0, 0} ℚ) (H : FiniteAdelicLevel G) :
    (mapPackageBoundary P).genericShimuraVariety G H .cover
      (boundary.reflexField .adjoint) (basePrime p hp) = P.coverObject := by
  change (familyAt P _ _).obj .cover = _
  rw [familyAt_base]
  rfl

theorem mapPackageBoundary_adjoint
    (G : AffineGroupHopf.{0, 0} ℚ) (H : FiniteAdelicLevel G) :
    (mapPackageBoundary P).genericShimuraVariety G H .adjoint
      (boundary.reflexField .adjoint) (basePrime p hp) = P.adjointObject := by
  change (familyAt P _ _).obj .adjoint = _
  rw [familyAt_base]
  rfl

theorem mapPackageBoundary_target
    (G : AffineGroupHopf.{0, 0} ℚ) (H : FiniteAdelicLevel G) :
    (mapPackageBoundary P).genericShimuraVariety G H .target
      (boundary.reflexField .adjoint) (basePrime p hp) = P.targetObject := by
  change (familyAt P _ _).obj .target = _
  rw [familyAt_base]
  rfl

#print axioms mapPackageBoundary
#print axioms mapPackageBoundary_cover
#print axioms mapPackageBoundary_adjoint
#print axioms mapPackageBoundary_target
end VasiuICM.StandardModularGenericMapBoundary
