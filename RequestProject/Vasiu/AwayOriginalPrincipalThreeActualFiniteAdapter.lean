import RequestProject.Vasiu.AwayOriginalFullPrincipalThreeGenericProjection
import RequestProject.Vasiu.StandardModularActualFiniteProduction

/-! Exact finite TARGET adapter at principal three. Test classes are only
retagged here; no healthy extension property or full source conclusion is
constructed. The comparison retains the previously specified rational
coefficient projection, rather than defining it from an integral quotient. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM
open ModularCurveLiteralSemantics StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree StandardModularLevelThreeGenericScheme
open StandardModularActualProduction StandardModularExactGenericObjects
open FiniteLevel
variable (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p)
  (T : (E : ReflexNumberField) → (w : ReflexPrimeDatum E) →
    ICMGeometry.HealthyRegularTestClass w.localRing)
local instance originalPrincipalThreeActualFiniteAdapterTopology : TopologicalSpace
    (GeneralLinearTwoAwayFromPGroup.Points (RationalAwayFromPAdeleRing p hp)) :=
  generalLinearTwoAwayFromPPointTopology
/-- The actual corrected finite target has the same specified generic-ground
structure, not merely an equal unstructured carrier. -/
theorem actualFiniteAdjointOver_eq_fixedPrincipalThree :
    Over.mk (finiteAdjointGeneric (hp := hp)
      (actualHealthyModularBoundary p hp hp5 T) hp5).structureMorphism = Over.mk (fixedGenericStructureMorphism p hp) := by
  simp only [finiteAdjointGeneric, actualHealthyModularBoundary,
    ModelGeometryBoundary.withTestClasses_structureMorphism]
  have h := StandardModularGenericMapBoundary.mapPackageBoundary_adjoint
    (StandardModularGenericMapPackageCore.principalThreeGenericPresentation
      p hp hp5).toModularGenericMapPackage
    ModularCurveShimura.adjointGroup
    (standardModularAdjointPrimeToPFiniteAdelicLevel p hp
      (ModularPrincipalLevelIndex.three p hp hp5))
  exact congrArg
    (fun V : GenericShimuraVariety (boundary.reflexField .adjoint) (basePrime p hp) =>
      Over.mk V.structureMorphism) h

def actualFiniteAdjointPrincipalThreeTargetIso :
    StandardModularFineLevelThreeScheme.scheme.left ≅ (finiteAdjointGeneric (hp := hp)
      (actualHealthyModularBoundary p hp hp5 T) hp5).carrier :=
  (Over.forget (ICMGeometry.genericBase (basePrime p hp).localRing)).mapIso
    (eqToIso (actualFiniteAdjointOver_eq_fixedPrincipalThree p hp hp5 T).symm)

@[reassoc] theorem actualFiniteAdjointPrincipalThreeTargetIso_over :
    (actualFiniteAdjointPrincipalThreeTargetIso p hp hp5 T).hom ≫
      (finiteAdjointGeneric (hp := hp)
      (actualHealthyModularBoundary p hp hp5 T) hp5).structureMorphism = fixedGenericStructureMorphism p hp :=
  Over.w (eqToIso (actualFiniteAdjointOver_eq_fixedPrincipalThree p hp hp5 T).symm).hom

/-- The finite generic comparison consumed at the exact original K3 quotient. -/
def awayOriginalPrincipalThreeActualFiniteGenericIso :
    ICMGeometry.genericFibre (awayOriginalFullCompactOpenQuotient p hp hp5
      (awayOriginalPrincipalCompactLevel p hp
        (originalUnitDrinfeldLevelThree (basePrime p hp).localRing)).val).structMor ≅ (finiteAdjointGeneric (hp := hp)
      (actualHealthyModularBoundary p hp hp5 T) hp5).carrier :=
  awayOriginalFullPrincipalThreeICMGenericIso p hp hp5 ≪≫
    actualFiniteAdjointPrincipalThreeTargetIso p hp hp5 T

/-- Independently specified rational principal-three projection, only retagged
to the corrected target. It is not a transported original quotient map. -/
def awayIndependentRationalActualFiniteProjection :
    awayIndependentRationalLimitScheme p ⟶ (finiteAdjointGeneric (hp := hp)
      (actualHealthyModularBoundary p hp hp5 T) hp5).carrier :=
  awayIndependentRationalLimitBase p hp hp5 ≫
    (actualFiniteAdjointPrincipalThreeTargetIso p hp hp5 T).hom

@[reassoc] theorem awayOriginalPrincipalThreeActualFiniteGenericIso_over :
    (awayOriginalPrincipalThreeActualFiniteGenericIso p hp hp5 T).hom ≫
      (finiteAdjointGeneric (hp := hp)
      (actualHealthyModularBoundary p hp hp5 T) hp5).structureMorphism = ICMGeometry.genericFibreStruct (awayOriginalFullCompactOpenQuotient p hp hp5
      (awayOriginalPrincipalCompactLevel p hp
        (originalUnitDrinfeldLevelThree (basePrime p hp).localRing)).val).structMor := by
  rw [awayOriginalPrincipalThreeActualFiniteGenericIso, Iso.trans_hom, Category.assoc,
    actualFiniteAdjointPrincipalThreeTargetIso_over,
    awayOriginalFullPrincipalThreeICMGenericIso_over]

/-- Literal genericProjection_compat shape for the ACTUAL original full apex,
its actual K3 quotient, and the corrected finite-adjoint target. -/
@[reassoc] theorem awayOriginalPrincipalThreeActualFinite_genericProjection_compat :
    (awayOriginalFullIndependentGenericIso p hp hp5).hom ≫
      awayIndependentRationalActualFiniteProjection p hp hp5 T =
    ICMGeometry.genericFibreMap (awayOriginalFullCompactOpenQuotient p hp hp5
      (awayOriginalPrincipalCompactLevel p hp
        (originalUnitDrinfeldLevelThree (basePrime p hp).localRing)).val).proj (awayOriginalFullCompactOpenQuotient p hp hp5
      (awayOriginalPrincipalCompactLevel p hp
        (originalUnitDrinfeldLevelThree (basePrime p hp).localRing)).val).proj_structMor ≫
      (awayOriginalPrincipalThreeActualFiniteGenericIso p hp hp5 T).hom := by
  simp only [awayIndependentRationalActualFiniteProjection,
    awayOriginalPrincipalThreeActualFiniteGenericIso, Iso.trans_hom,
    ← Category.assoc, awayOriginalFullPrincipalThree_genericProjection_compat]

end VasiuICM
#print axioms VasiuICM.actualFiniteAdjointOver_eq_fixedPrincipalThree
#print axioms VasiuICM.awayOriginalPrincipalThreeActualFiniteGenericIso_over
#print axioms VasiuICM.awayOriginalPrincipalThreeActualFinite_genericProjection_compat
