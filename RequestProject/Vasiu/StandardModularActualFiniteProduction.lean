import RequestProject.Vasiu.ModularGenericMapBoundaryCore
import RequestProject.Vasiu.PrincipalThreeGenericPresentation
import RequestProject.Vasiu.StandardModularFiniteCoverPresentation
import RequestProject.Vasiu.ModelGeometryBoundaryTestClass
import RequestProject.Vasiu.M1FiniteTransfer

/-! Corrected actual finite production. This is conditional on named finite
model geometry and genuine healthy-regular all-level EP data. It is not a
construction theorem for these remaining geometric leaves.
The exact principal-three generic branch uses the checked original Deligne-Hom
projection presentation, not the historical sigma quotient. The boundary
adapter still dispatches by datum/base only: no global or other-level canonical
semantics, reciprocity, or healthy-regular construction is claimed. -/
noncomputable section
namespace VasiuICM.StandardModularActualProduction
open CategoryTheory AlgebraicGeometry Limits
open ModularCurveLiteralSemantics StandardModularActualGenericBoundary
open StandardModularExactGenericPackage StandardModularFiniteCoverPresentation

variable {p : ℕ} {hp : p.Prime}

def actualHealthyModularBoundary (p : ℕ) (hp : p.Prime) (five_le_p : 5 ≤ p)
    (T : (E : ReflexNumberField) → (w : ReflexPrimeDatum E) →
      ICMGeometry.HealthyRegularTestClass w.localRing) : ModelGeometryBoundary boundary :=
  (StandardModularGenericMapBoundary.mapPackageBoundary
    (StandardModularGenericMapPackageCore.principalThreeGenericPresentation
      p hp five_le_p).toModularGenericMapPackage).withTestClasses T

abbrev finiteAdjointGeneric (B : ModelGeometryBoundary boundary) (five_le_p : 5 ≤ p) :=
  B.genericShimuraVariety ModularCurveShimura.adjointGroup
    (standardModularAdjointPrimeToPFiniteAdelicLevel p hp
      (ModularPrincipalLevelIndex.three p hp five_le_p))
    (.adjoint) (boundary.reflexField (.adjoint)) (basePrime p hp)

abbrev finiteCoverGeneric (B : ModelGeometryBoundary boundary) (five_le_p : 5 ≤ p) :=
  B.genericShimuraVariety ModularCurveShimura.rationalGroup
    (standardModularCoverPrimeToPFiniteAdelicLevel p hp
      (ModularPrincipalLevelIndex.three p hp five_le_p))
    (.cover) (boundary.reflexField (.adjoint)) (basePrime p hp)

/-- Exact finite adjoint carrier after retagging; no old sigma-model adapter. -/
theorem actualFiniteAdjoint_carrier (five_le_p : 5 ≤ p)
    (T : (E : ReflexNumberField) → (w : ReflexPrimeDatum E) →
      ICMGeometry.HealthyRegularTestClass w.localRing) :
    (finiteAdjointGeneric (hp := hp) (actualHealthyModularBoundary p hp five_le_p T) five_le_p).carrier =
      (StandardModularExactGenericObjects.coverGenericObject p hp).carrier := by
  simp only [finiteAdjointGeneric, actualHealthyModularBoundary,
    ModelGeometryBoundary.withTestClasses_carrier,
    StandardModularGenericMapBoundary.mapPackageBoundary_adjoint]
  rfl

/-- The original cover carrier is retained at the same exact finite level. -/
theorem actualFiniteCover_carrier (five_le_p : 5 ≤ p)
    (T : (E : ReflexNumberField) → (w : ReflexPrimeDatum E) →
      ICMGeometry.HealthyRegularTestClass w.localRing) :
    (finiteCoverGeneric (hp := hp) (actualHealthyModularBoundary p hp five_le_p T) five_le_p).carrier =
      (StandardModularExactGenericObjects.coverGenericObject p hp).carrier := by
  simp only [finiteCoverGeneric, actualHealthyModularBoundary,
    ModelGeometryBoundary.withTestClasses_carrier,
    StandardModularGenericMapBoundary.mapPackageBoundary_cover]
  rfl

structure ActualModularProductionInput (p : ℕ) (hp : p.Prime) (five_le_p : 5 ≤ p) where
  testClasses : (E : ReflexNumberField) → (w : ReflexPrimeDatum E) →
    ICMGeometry.HealthyRegularTestClass w.localRing
  baseModel : IntegralModelScheme (basePrime p hp).localRing
  baseGenericIso : ICMGeometry.genericFibre baseModel.structureMorphism ≅
    (finiteAdjointGeneric (actualHealthyModularBoundary p hp five_le_p testClasses) five_le_p).carrier
  baseFiniteGeometry : ICMGeometry.IsSmoothIntegralModel baseModel.structureMorphism
    (finiteAdjointGeneric (actualHealthyModularBoundary p hp five_le_p testClasses) five_le_p).structureMorphism baseGenericIso
  baseAllLevel : ICMGeometry.AllLevelCoverWithEP
    (finiteAdjointGeneric (actualHealthyModularBoundary p hp five_le_p testClasses) five_le_p).testClass baseModel.structureMorphism
  baseModel_quasiCompact : QuasiCompact baseModel.structureMorphism
  baseTower : FiniteLevelTower (basePrime p hp).localRing baseModel
  coverPresentation : CoverModelPresentation
    (actualHealthyModularBoundary p hp five_le_p testClasses) five_le_p baseModel baseGenericIso
  toBase_etale : Etale coverPresentation.toBase
  toBase_surjective : Surjective coverPresentation.toBase
  coverAllLevel : ICMGeometry.AllLevelCoverWithEP
    (finiteCoverGeneric (actualHealthyModularBoundary p hp five_le_p testClasses) five_le_p).testClass coverPresentation.model.structureMorphism
  coverAllLevel_healthy :
    (finiteCoverGeneric (actualHealthyModularBoundary p hp five_le_p testClasses) five_le_p).testClass.IsHealthyRegular coverAllLevel.structureMorphism
  coverAllLevel_integral : IsIntegralHom coverAllLevel.proj
  coverModel_connected : ConnectedSpace coverPresentation.model.carrier

namespace ActualModularProductionInput
variable {five_le_p : 5 ≤ p} (M : ActualModularProductionInput p hp five_le_p)

def modelBoundary : ModelGeometryBoundary boundary :=
  actualHealthyModularBoundary p hp five_le_p M.testClasses

/-- Finite cover geometry is produced from the finite presentation and its
surjective map to the finite base; it is not an additional caller premise. -/
def coverFiniteGeometry : ICMGeometry.IsSmoothIntegralModel
    M.coverPresentation.model.structureMorphism
    (finiteCoverGeneric M.modelBoundary five_le_p).structureMorphism
    M.coverPresentation.genericIso where
  smooth := M.coverPresentation.model_smooth
  surjective := by
    letI : Surjective M.baseModel.structureMorphism := M.baseFiniteGeometry.surjective
    letI : Surjective M.coverPresentation.toBase := M.toBase_surjective
    rw [M.coverPresentation.structureMorphism_eq]
    infer_instance
  genericIso_over := M.coverPresentation.genericIso_over

def transferData : CorrectedPreabelianTransferData p hp boundary
    StandardModularGoodEmbedding.rankTwoBoundary M.modelBoundary :=
  M1Production.modularFiniteTransferData M.modelBoundary five_le_p
    M.baseModel M.baseGenericIso M.baseFiniteGeometry M.baseAllLevel M.baseTower
    M.coverPresentation.model
    (ModularFiniteModelGeometry.coverGenericToBaseModel M.modelBoundary five_le_p M.baseModel M.baseGenericIso)
    M.coverPresentation.toBase M.coverPresentation.structureMorphism_eq.symm
    M.coverPresentation.toBase_isNormalization
    (ProEtale.isVasiuProEtaleCover_of_etale_surjective _ M.toBase_etale M.toBase_surjective)
    M.coverPresentation.genericIso M.coverFiniteGeometry M.coverAllLevel
    M.coverAllLevel_healthy M.coverAllLevel_integral

@[simp] theorem transferData_baseModel : M.transferData.baseModel = M.baseModel := rfl
@[simp] theorem transferData_coverModel :
    M.transferData.coverModel = M.coverPresentation.model := rfl
@[simp] theorem transferData_coverAllLevel :
    M.transferData.coverAllLevel = M.coverAllLevel := rfl

#print axioms coverFiniteGeometry
#print axioms transferData
end ActualModularProductionInput
end VasiuICM.StandardModularActualProduction

#print axioms VasiuICM.StandardModularActualProduction.actualFiniteAdjoint_carrier
#print axioms VasiuICM.StandardModularActualProduction.actualFiniteCover_carrier
