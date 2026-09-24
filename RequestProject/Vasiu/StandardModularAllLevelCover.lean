import RequestProject.Vasiu.StandardModularHeckePrimeToPModel
import RequestProject.Vasiu.StandardModularVa3PrimeToPResidualClause
import RequestProject.Conditional.AllLevelCoverWithEP
import RequestProject.Conditional.ExtensiblePairExtension
import RequestProject.Conditional.FiniteLevelOfICM
import RequestProject.Conditional.LevelProjectionProEtale

/-!
# The modular carrier supplies the corrected predicate at its base level

Informal source references: `Va3_src/Va3_2003.tex`, 3.2.3 2), 3) and 3.2.3.2 a).

Audit items 2a/2b of `docs/HOSTILE_AUDIT_AND_SOURCE_CHECK_2026-09-22.md`: the live
production asks for the extension property of a *finite* quotient (`hep`), which is false
for real data.  The corrected predicate (`ICMGeometry.AllLevelCoverWithEP`,
`ModelGeometryBoundary.IsFiniteLevelOfICM`) instead asks for a pro-étale all-level object
over the finite quotient carrying the extension property.

This module shows that the source-faithful carrier `ModularPrimeToPICM` already supplies
that at its base level `H₀`, with **no input beyond the carrier**: the projection
`𝓜 ⟶ 𝓜/H₀` is its pro-étale clause, and the extension property of `𝓜` is the carrier
theorem `model_extensionProperty`.  Consequently `𝓜/H₀` has the finite-level extension
property of [Va3, 3.2.3.2 a)] given that source proposition.

The same holds at every finer level: `FiniteLevel.isVasiuProEtaleCover_proj_of_proEtale_base`
derives the pro-étale clause at every `H ≤ H₀` from the base-level clause, the limit
clause and the smooth tower.  So the production's finite member `𝓜/K(N)^p` has the
corrected predicate from the carrier alone (`fineLevelAllLevelCover`), and the corrected
ambient clause `IsFiniteLevelOfICM` of the production needs only the generic
identification `e`, `he` — **not** the finite-level extension property `hep`
(`ActualModularProductionInput.productionBaseModel_isFiniteLevelOfICM`).

The spine still consumes the old single-object clause (`baseModel_isICM` of
`CorrectedPreabelianTransferData`), so `hep` remains an input of the live endpoint until
that field is retyped.
-/

noncomputable section

namespace VasiuICM
namespace StandardModularHeckePrimeToPModel
namespace ModularPrimeToPICM

open CategoryTheory AlgebraicGeometry ModularCurveLiteralSemantics

variable {p : ℕ} {hp : p.Prime} (X : ModularPrimeToPICM p hp)

/-- **The all-level object over the base-level quotient `𝓜/H₀`**, built from the carrier
alone: the pro-étale projection `𝓜 ⟶ 𝓜/H₀` and the extension property of `𝓜`. -/
def baseLevelAllLevelCover :
    ICMGeometry.AllLevelCoverWithEP
      (ICMGeometry.HealthyRegularTestClass.smoothTestClass (basePrime p hp).localRing)
      (X.levels X.baseLevel).structMor where
  carrier := X.model.carrier
  proj := (X.levels X.baseLevel).proj
  proj_proEtale := X.isProEtaleAtBaseLevelData
  extensionProperty := by
    rw [(X.levels X.baseLevel).proj_structMor]
    exact X.model_extensionProperty

/-- **The base-level quotient `𝓜/H₀` has the finite-level extension property of
[Va3, 3.2.3.2 a)]**, given that source proposition for the smooth test class.  This is the
finite-level statement the source makes, in place of the extension property of `𝓜/H₀`
itself. -/
theorem baseLevel_hasExtensiblePairExtensionProperty
    (V : ICMGeometry.Va3ExtensiblePairDescent
      (ICMGeometry.HealthyRegularTestClass.smoothTestClass (basePrime p hp).localRing)) :
    ICMGeometry.HasExtensiblePairExtensionProperty
      (ICMGeometry.HealthyRegularTestClass.smoothTestClass (basePrime p hp).localRing)
      (X.levels X.baseLevel).structMor := by
  haveI : Smooth (X.levels X.baseLevel).structMor := X.isSmoothTower.smooth (le_refl _)
  exact X.baseLevelAllLevelCover.hasExtensiblePairExtensionProperty V

/-- **The pro-étale clause of [Va3, 3.2.3 2)] at every level below the base level**,
derived from the carrier's base-level clause, limit clause and smooth tower. -/
theorem isProEtale_proj_of_le {H : FiniteLevel.CompactOpenSubgroup (primeToPGroup p hp)}
    (hH : H.toSubgroup ≤ X.baseLevel.toSubgroup) :
    ProEtale.IsVasiuProEtaleCover (X.levels H).proj := by
  haveI := X.topGroup
  exact FiniteLevel.isVasiuProEtaleCover_proj_of_proEtale_base X.levels X.isSmoothTower
    (fun _ g hg => X.isLimitOfLevels g hg) X.isProEtaleAtBaseLevelData hH

/-- **The all-level object over any level `𝓜/H` below the base level**, from the carrier
alone. -/
def levelAllLevelCover {H : FiniteLevel.CompactOpenSubgroup (primeToPGroup p hp)}
    (hH : H.toSubgroup ≤ X.baseLevel.toSubgroup) :
    ICMGeometry.AllLevelCoverWithEP
      (ICMGeometry.HealthyRegularTestClass.smoothTestClass (basePrime p hp).localRing)
      (X.levels H).structMor where
  carrier := X.model.carrier
  proj := (X.levels H).proj
  proj_proEtale := X.isProEtale_proj_of_le hH
  extensionProperty := by
    rw [(X.levels H).proj_structMor]
    exact X.model_extensionProperty

end ModularPrimeToPICM
end StandardModularHeckePrimeToPModel

namespace StandardModularActualProduction

open CategoryTheory AlgebraicGeometry
open ModularCurveLiteralSemantics FiniteLevel
open StandardModularHeckePrimeToPModel StandardModularExactGenericObjects
open StandardModularExactGenericPackage StandardModularActualGenericBoundary
open ActualModularProductionInput

variable {p : ℕ} {hp : p.Prime} (X : ModularPrimeToPICM p hp)

/-- **The production's finite member `𝓜/K(N)^p` carries the corrected predicate from the
carrier alone**: the all-level object `𝓜` with its pro-étale projection and extension
property.  No finite-level extension property is used. -/
def fineLevelAllLevelCover :
    ICMGeometry.AllLevelCoverWithEP
      (ICMGeometry.HealthyRegularTestClass.smoothTestClass (basePrime p hp).localRing)
      (productionBaseModel X).structureMorphism :=
  X.levelAllLevelCover (fineLevel_le_baseLevel X)

/-- **The corrected ambient clause of the modular production, without `hep`.**

`𝓜/K(N)^p` is the finite level of an integral canonical model in the corrected sense
(`ModelGeometryBoundary.IsFiniteLevelOfICM`): smooth and surjective (carrier theorems),
generically identified by `e`, `he` ([Va3, 3.2.3 1)]), and covered pro-étale by `𝓜`, which
has the extension property (carrier theorems).  Compare
`ActualModularProductionInput.baseModel_isICM_of_genericIso_of_extensionProperty`, which
needs in addition the extension property `hep` of the finite level itself — false for real
data (audit item 2a). -/
theorem ActualModularProductionInput.productionBaseModel_isFiniteLevelOfICM
    {five_le_p : 5 ≤ p}
    (e : ICMGeometry.genericFibre (productionBaseModel X).structureMorphism ≅
      (adjointGenericObject p hp five_le_p).carrier)
    (he : e.hom ≫ (adjointGenericObject p hp five_le_p).structureMorphism =
      ICMGeometry.genericFibreStruct (productionBaseModel X).structureMorphism) :
    (actualModularBoundary (exactModularGenericPackage p hp five_le_p)).IsFiniteLevelOfICM
      ModularCurveShimura.adjointGroup
      (standardModularAdjointPrimeToPFiniteAdelicLevel p hp
        (ModularPrincipalLevelIndex.three p hp five_le_p))
      (.adjoint) (boundary.reflexField (.adjoint)) (basePrime p hp)
      (productionBaseModel X) := by
  have hT : (adjointGenericObject p hp five_le_p).testClass =
      ICMGeometry.HealthyRegularTestClass.smoothTestClass ((basePrime p hp).localRing) :=
    (actualModularBoundary
      (exactModularGenericPackage p hp five_le_p)).genericShimuraVariety_testClass _ _ _ _ _
  refine ⟨⟨e, ⟨productionBaseModel_smooth X, productionBaseModel_surjective X, he⟩⟩, ?_⟩
  change ICMGeometry.HasAllLevelCoverWithEP (adjointGenericObject p hp five_le_p).testClass
    (productionBaseModel X).structureMorphism
  rw [hT]
  exact ⟨fineLevelAllLevelCover X⟩

end StandardModularActualProduction
end VasiuICM
