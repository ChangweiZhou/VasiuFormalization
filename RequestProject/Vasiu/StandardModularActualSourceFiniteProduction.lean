import RequestProject.Vasiu.StandardModularActualFiniteProduction
import RequestProject.Conditional.SourceFaithfulFiniteLevelTransfer

/-! Actual finite production from the genuine all-level source conclusion.
At the migrated live boundary, the finite adjoint target is the corrected
exact principal-three presentation, not the legacy sigma-invariant scheme.
Every displayed target is obtained from actualHealthyModularBoundary; no
adapter or assumed isomorphism from the former sigma target is used.
The full generic object remains C.generic; its comparison with this exact
finite target is D.genericProjection_compat, not an identification.
Healthy-regular full-source construction and the finite Hodge-cover geometry
remain explicit. No finite EP or full Smooth is inferred. -/
noncomputable section
namespace VasiuICM.StandardModularActualProduction
open CategoryTheory AlgebraicGeometry
open ModularCurveLiteralSemantics ICMGeometry FiniteLevel
open StandardModularFiniteCoverPresentation

variable {p : ℕ} {hp : p.Prime} {five_le_p : 5 ≤ p}
variable {Γ : Type} [Group Γ] [TopologicalSpace Γ]
variable (T : (E : ReflexNumberField) → (w : ReflexPrimeDatum E) →
  HealthyRegularTestClass w.localRing)
variable (C : FullPrimeToPSourceConclusion Γ
  (T (boundary.reflexField (.adjoint)) (basePrime p hp)))
variable (H : CompactOpenSubgroup Γ)

def finiteSourceBaseModel : IntegralModelScheme (basePrime p hp).localRing where
  carrier := (C.levels H).Q
  structureMorphism := (C.levels H).structMor

namespace ActualModularProductionInput

def ofSourceFaithful
    (genericProjection : C.generic ⟶
      (finiteAdjointGeneric (actualHealthyModularBoundary p hp five_le_p T) five_le_p).carrier)
    {Y : Scheme.{0}} (ambientStruct : Y ⟶ baseScheme (basePrime p hp).localRing)
    (genericToAmbient :
      (finiteAdjointGeneric (actualHealthyModularBoundary p hp five_le_p T) five_le_p).carrier ⟶ Y)
    (D : SourceFaithfulFiniteLevelTransferData C H
      (finiteAdjointGeneric (actualHealthyModularBoundary p hp five_le_p T) five_le_p).structureMorphism
      genericProjection ambientStruct genericToAmbient)
    (baseTower : FiniteLevelTower (basePrime p hp).localRing (finiteSourceBaseModel T C H))
    (coverPresentation : CoverModelPresentation
      (actualHealthyModularBoundary p hp five_le_p T) five_le_p
      (finiteSourceBaseModel T C H) D.finiteGenericIso)
    (toBase_etale : Etale coverPresentation.toBase)
    (toBase_surjective : Surjective coverPresentation.toBase)
    (coverAllLevel : AllLevelCoverWithEP
      (T (boundary.reflexField (.adjoint)) (basePrime p hp)) coverPresentation.model.structureMorphism)
    (coverHealthy : (T (boundary.reflexField (.adjoint)) (basePrime p hp)).IsHealthyRegular
      coverAllLevel.structureMorphism)
    (coverIntegral : IsIntegralHom coverAllLevel.proj)
    (coverConnected : ConnectedSpace coverPresentation.model.carrier) :
    ActualModularProductionInput p hp five_le_p where
  testClasses := T
  baseModel := finiteSourceBaseModel T C H
  baseGenericIso := D.finiteGenericIso
  baseFiniteGeometry := D.finite_isSmoothIntegralModel
  baseAllLevel := D.allLevelCover
  baseModel_quasiCompact := D.finite_finiteType.2
  baseTower := baseTower
  coverPresentation := coverPresentation
  toBase_etale := toBase_etale
  toBase_surjective := toBase_surjective
  coverAllLevel := coverAllLevel
  coverAllLevel_healthy := coverHealthy
  coverAllLevel_integral := coverIntegral
  coverModel_connected := coverConnected

#print axioms ofSourceFaithful
end ActualModularProductionInput
end VasiuICM.StandardModularActualProduction
