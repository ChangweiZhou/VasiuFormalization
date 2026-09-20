import RequestProject.Vasiu.StandardModularVa3AmbientPair
import RequestProject.Vasiu.StandardModularVa3DeckQuotientDerived

/-!
# The two finite-type consumers of Va3 6.2.3, migrated to the finite member of the pair

Informal source references.

* `Va3_src/Va3_2003.tex`, 3.2.3 2): the compact-open quotients `𝓜/H^p` are
  **smooth schemes of finite type over `O`**; the full object `𝓜` is only their
  pro-étale projective limit.
* `Va3_src/Va3_2003.tex`, Lemma 6.2.3: `𝒞_p` is a pro-étale cover of the
  **smooth quasi-compact** scheme `𝒞_p/ℋ₀`; the component analysis over the
  common strict henselization is carried out on finite-type schemes.

## What this module records

The previous round identified exactly two consumers of the production's ambient
object which genuinely need finite-type geometry, and which the full prime-to-`p`
object cannot supply:

1. **strict henselization / component geometry** — local noetherianity and local
   connectedness of the ambient after base change to the common strict
   henselization (`Va3EffectiveGaloisComponentDescent.ambientModelOverStrict`),
   used to represent its connected components;
2. **Va3 6.2.3's compact-quotient smoothness** — the smoothness, local finite
   type and quasi-compactness of the order-two quotient `𝒞_p/𝒽₀`
   (`deckQuotientDerived_smooth` and friends), which the repository realises as
   the production's ambient model.

Over the pair-based production `ofAmbientPair` both are supplied by the **finite
member** `𝓜/H^p_fine` of the ambient pair, i.e. by [Va3, 3.2.3 2)], and **not**
by any smoothness assumption on the full object: the theorems below are proved
with no hypothesis beyond the ambient pair and the two residual source clauses
at the finite level.

The full member remains in the picture with the properties the source gives it
— `ModularAmbientPair.full_isFullPrimeToPCanonicalModel` (flat, surjective,
quasi-compact, generically identified, extension property) and its whole
prime-to-`p` action.
-/

noncomputable section

set_option synthInstance.maxHeartbeats 1600000
set_option maxHeartbeats 3200000

namespace VasiuICM

namespace StandardModularActualProduction

open CategoryTheory AlgebraicGeometry
open ModularCurveLiteralSemantics FiniteLevel
open StandardModularFixedModelBoundary
open StandardModularExactGenericObjects StandardModularExactGenericPackage
open StandardModularActualGenericBoundary StandardModularActualExactPresentation
open StandardModularActualCoverNormalization
open StandardModularHeckePrimeToPModel

namespace ActualModularProductionInput

variable {p : ℕ} {hp : p.Prime} [Fact p.Prime] {five_le_p : 5 ≤ p}
  (P : ModularAmbientPair p hp five_le_p)
  (e : ICMGeometry.genericFibre P.finiteModel.structureMorphism ≅
      (adjointGenericObject p hp five_le_p).carrier)
  (he : e.hom ≫ (adjointGenericObject p hp five_le_p).structureMorphism =
      ICMGeometry.genericFibreStruct P.finiteModel.structureMorphism)
  (hep : ICMGeometry.HasExtensionProperty
      (ICMGeometry.HealthyRegularTestClass.smoothTestClass ((basePrime p hp).localRing))
      P.finiteModel.structureMorphism)
  (coverPresentation :
      CoverModelPresentation (actualModularBoundary (exactModularGenericPackage p hp five_le_p))
        five_le_p P.finiteModel (ambientClause_ofAmbientPair P e he hep))
  (toBase_etale : Etale coverPresentation.toBase)
  (toBase_surjective : Surjective coverPresentation.toBase)
  (coverModel_isICM :
      (actualModularBoundary (exactModularGenericPackage p hp five_le_p)).IsIntegralCanonicalModel
        ModularCurveShimura.rationalGroup
        (standardModularCoverPrimeToPFiniteAdelicLevel p hp
          (ModularPrincipalLevelIndex.three p hp five_le_p))
        (.cover) (boundary.reflexField (.adjoint)) (basePrime p hp) coverPresentation.model)
  (coverModel_connected : ConnectedSpace coverPresentation.model.carrier)

/-! ## Consumer 1 — strict henselization and component geometry -/

omit [Fact p.Prime] in
/-- **Consumer 1, migrated.**  Over the pair-based production the ambient model
after base change to the common strict henselization of [Va3, 6.2.3] is locally
noetherian, because the ambient model is the **finite** member `𝓜/H^p_fine` of
the pair, which is of finite type over `O_(v)` by [Va3, 3.2.3 2)].

No smoothness of the full prime-to-`p` object is used: the smoothness that
enters is `ModularAmbientPair.finite_smooth`. -/
theorem ambientOverStrict_isLocallyNoetherian_ofAmbientPair
    (Sh : Va3CommonStrictHenselization
      (ofAmbientPair P e he hep coverPresentation toBase_etale toBase_surjective
        coverModel_isICM coverModel_connected).transferData) :
    IsLocallyNoetherian
      (Va3EffectiveGaloisComponentDescent.ambientModelOverStrict Sh).carrier :=
  Va3EffectiveGaloisComponentDescent.ambientModelOverStrict_isLocallyNoetherian Sh

omit [Fact p.Prime] in
/-- **Consumer 1, migrated (component form).**  The ambient model over the
common strict henselization is locally connected, so its connected components
are represented — again through the finite member of the pair. -/
theorem ambientOverStrict_locallyConnectedSpace_ofAmbientPair
    (Sh : Va3CommonStrictHenselization
      (ofAmbientPair P e he hep coverPresentation toBase_etale toBase_surjective
        coverModel_isICM coverModel_connected).transferData) :
    LocallyConnectedSpace
      (Va3EffectiveGaloisComponentDescent.ambientModelOverStrict Sh).carrier :=
  Va3EffectiveGaloisComponentDescent.ambientModelOverStrict_locallyConnectedSpace Sh

/-! ## Consumer 2 — Va3 6.2.3's compact-quotient smoothness -/

/-- **Consumer 2, migrated.**  Va3 6.2.3's smoothness clause for the compact
quotient `𝒞_p/𝒽₀` holds over the pair-based production, and the smoothness it
uses is that of the **finite** member `𝓜/H^p_fine` of the ambient pair
([Va3, 3.2.3 2)]) — the quotient scheme of the deck torsor is the production's
ambient model, which is now a finite compact-open quotient and not the
pro-object. -/
theorem deckQuotient_smooth_ofAmbientPair :
    Smooth (deckQuotientDerived
      (ofAmbientPair P e he hep coverPresentation toBase_etale toBase_surjective
        coverModel_isICM coverModel_connected)
      htopFullDerived hlcFullDerived htdFullDerived
      (va3PDerived (ofAmbientPair P e he hep coverPresentation toBase_etale
        toBase_surjective coverModel_isICM coverModel_connected))).structMor :=
  deckQuotientDerived_smooth _ _ _ _ _

/-- **Consumer 2, migrated (finite-type and quasi-compactness clauses).**  The
remaining two clauses of [Va3, 6.2.3] about `𝒞_p/𝒽₀` hold over the pair-based
production for the same reason. -/
theorem deckQuotient_finiteType_ofAmbientPair :
    LocallyOfFiniteType (deckQuotientDerived
        (ofAmbientPair P e he hep coverPresentation toBase_etale toBase_surjective
          coverModel_isICM coverModel_connected)
        htopFullDerived hlcFullDerived htdFullDerived
        (va3PDerived (ofAmbientPair P e he hep coverPresentation toBase_etale
          toBase_surjective coverModel_isICM coverModel_connected))).structMor ∧
      QuasiCompact (deckQuotientDerived
        (ofAmbientPair P e he hep coverPresentation toBase_etale toBase_surjective
          coverModel_isICM coverModel_connected)
        htopFullDerived hlcFullDerived htdFullDerived
        (va3PDerived (ofAmbientPair P e he hep coverPresentation toBase_etale
          toBase_surjective coverModel_isICM coverModel_connected))).structMor :=
  ⟨deckQuotientDerived_locallyOfFiniteType _ _ _ _ _,
    deckQuotientDerived_quasiCompact _ _ _ _ _⟩

/-- **The whole corrected Hecke package of Va3 6.2.3 over the ambient pair.**

Every clause of `Va3CorrectedHeckeInputs` — the order-two quotient datum, its
pro-étale realization, and its smoothness, local finite type and
quasi-compactness — is available over the pair-based production with no caller
input, and the three finite-type clauses come from the pair's finite member. -/
def correctedHeckeInputs_ofAmbientPair :
    Va3CorrectedHeckeInputs
      (ofAmbientPair P e he hep coverPresentation toBase_etale toBase_surjective
        coverModel_isICM coverModel_connected) :=
  correctedHeckeInputsDerived _

end ActualModularProductionInput

end StandardModularActualProduction

end VasiuICM

/-! ## Soundness check -/

#print axioms
  VasiuICM.StandardModularActualProduction.ActualModularProductionInput.ambientOverStrict_isLocallyNoetherian_ofAmbientPair
#print axioms
  VasiuICM.StandardModularActualProduction.ActualModularProductionInput.deckQuotient_smooth_ofAmbientPair
#print axioms
  VasiuICM.StandardModularActualProduction.ActualModularProductionInput.correctedHeckeInputs_ofAmbientPair
