import RequestProject.Vasiu.StandardModularExactGenericPackage

/-! Algebraic map-package core without the historic sigma-specific assertion
that cover→adjoint is not an isomorphism. This core alone is not a canonical
Shimura-model or all-level functoriality certificate. -/
noncomputable section
namespace VasiuICM.StandardModularGenericMapPackageCore
open CategoryTheory AlgebraicGeometry
open ModularCurveLiteralSemantics StandardModularExactGenericPackage
open StandardModularExactGenericObjects

structure ModularGenericMapPackage (p : ℕ) (hp : p.Prime) where
  coverObject : GenericShimuraVariety (boundary.reflexField .adjoint) (basePrime p hp)
  adjointObject : GenericShimuraVariety (boundary.reflexField .adjoint) (basePrime p hp)
  targetObject : GenericShimuraVariety (boundary.reflexField .adjoint) (basePrime p hp)
  coverObject_testClass : coverObject.testClass =
    ICMGeometry.HealthyRegularTestClass.smoothTestClass (basePrime p hp).localRing
  adjointObject_testClass : adjointObject.testClass =
    ICMGeometry.HealthyRegularTestClass.smoothTestClass (basePrime p hp).localRing
  targetObject_testClass : targetObject.testClass =
    ICMGeometry.HealthyRegularTestClass.smoothTestClass (basePrime p hp).localRing
  targetToCover : targetObject.carrier ⟶ coverObject.carrier
  targetToCover_over : targetToCover ≫ coverObject.structureMorphism = targetObject.structureMorphism
  targetToCover_isIso : IsIso targetToCover
  coverToAdjoint : coverObject.carrier ⟶ adjointObject.carrier
  coverToAdjoint_over : coverToAdjoint ≫ adjointObject.structureMorphism = coverObject.structureMorphism
  coverToAdjoint_integral : IsIntegralHom coverToAdjoint

/-- Forget only the historical sigma-specific non-isomorphism field. The
historical package and every theorem about its actual sigma quotient remain
unchanged in their original module. -/
def ModularGenericMapPackage.ofSigmaPackage {p : ℕ} {hp : p.Prime}
    (P : ModularGenericPackage p hp) : ModularGenericMapPackage p hp where
  coverObject := P.coverObject
  adjointObject := P.adjointObject
  targetObject := P.targetObject
  coverObject_testClass := P.coverObject_testClass
  adjointObject_testClass := P.adjointObject_testClass
  targetObject_testClass := P.targetObject_testClass
  targetToCover := P.targetToCover
  targetToCover_over := P.targetToCover_over
  targetToCover_isIso := P.targetToCover_isIso
  coverToAdjoint := P.coverToAdjoint
  coverToAdjoint_over := P.coverToAdjoint_over
  coverToAdjoint_integral := P.coverToAdjoint_integral

/-- Exact principal-three algebraic package. Its analytic meaning is certified
separately by the original-Hom quotient and commuting arithmetic square.
It does not assign objects or comparisons to other levels. -/
def principalThreeGenericMapPackage (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) :
    ModularGenericMapPackage p hp where
  coverObject := coverGenericObject p hp
  adjointObject := coverGenericObject p hp
  targetObject := targetGenericObject p hp
  coverObject_testClass := rfl
  adjointObject_testClass := rfl
  targetObject_testClass := rfl
  targetToCover := targetToCoverHom p hp
  targetToCover_over := targetToCoverHom_over p hp
  targetToCover_isIso := targetToCoverHom_isIso p hp hp5
  coverToAdjoint := 𝟙 _
  coverToAdjoint_over := Category.id_comp _
  coverToAdjoint_integral := inferInstance

theorem principalThreeGenericMapPackage_coverToAdjoint_isIso
    (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) :
    IsIso (principalThreeGenericMapPackage p hp hp5).coverToAdjoint := by
  change IsIso (𝟙 (coverGenericObject p hp).carrier)
  infer_instance

@[simp] theorem ofSigmaPackage_coverToAdjoint {p : ℕ} {hp : p.Prime}
    (P : ModularGenericPackage p hp) :
    (ModularGenericMapPackage.ofSigmaPackage P).coverToAdjoint = P.coverToAdjoint := rfl

#print axioms ModularGenericMapPackage.ofSigmaPackage
#print axioms principalThreeGenericMapPackage
#print axioms principalThreeGenericMapPackage_coverToAdjoint_isIso
end VasiuICM.StandardModularGenericMapPackageCore
