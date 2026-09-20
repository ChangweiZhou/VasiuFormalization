import RequestProject.Vasiu.StandardModularBoundaryDeckCovering
import RequestProject.Vasiu.StandardModularVa3CorrectedGenericIdentification

/-!
# The generic fibre of the Mumford-descended cover morphism is a topological
deck torsor

Informal source references.

* `Va3_src/Va3_2003.tex`, §3.2.7(2): the adjoint replacement and its order-two
  deck symmetry.
* `Va3_src/Va3_2003.tex`, §3.4.5: quotient by a finite group and its torsor
  property.
* `Va3_src/Va3_2003.tex`, Lemma 6.2.3: the compact quotient of `𝒞_p`.

## What is proved here

This file mirrors, for the topological torsor property `TwoGraphsCover`, the
generic identification `isQuotientBy_genericFibreMap_descendedToAmbient` of
`StandardModularVa3CorrectedGenericIdentification`:

* `twoGraphsCover_deckAmbientActionAt` — the boundary's
  toric-target-to-adjoint functoriality morphism, with the deck action written
  through `deckAmbientActionAt`;
* `twoGraphsCover_genericFibreMap_descendedToAmbient` — the generic fibre of
  the Mumford-descended ambient morphism `𝒞_p ⟶ 𝓜_{O_(v₂)}` has its fibre
  square covered by the two graph sections of the order-two deck automorphism
  of `𝒞_p`.
-/

noncomputable section

set_option synthInstance.maxHeartbeats 1600000
set_option maxHeartbeats 3200000

namespace VasiuICM

namespace StandardModularActualProduction

open CategoryTheory AlgebraicGeometry Limits
open QuotientComparison
open ModularCurveLiteralSemantics StandardModularFixedModelBoundary
open StandardModularExactGenericObjects StandardModularExactGenericPackage
open StandardModularActualGenericBoundary StandardModularActualExactPresentation
open StandardModularVa3GenericBoundaryComponent
open StandardModularVa3ComponentAction
open StandardModularVa3FullHecke
open StandardModularDeckCharacter StandardModularDeckLift
open StandardModularDeckTargetAction
open Va3EffectiveGaloisComponentDescent
open VasiuICM.FiniteGroupQuotient
open StandardModularBoundaryDeckCovering

variable {p : ℕ} {hp : p.Prime} [Fact p.Prime]

section Ambient

variable (five_le_p : 5 ≤ p)

omit [Fact p.Prime] in
/-- **The boundary's toric-target-to-adjoint functoriality morphism is a
topological deck torsor**, at an arbitrary presentation of the modular reflex
prime: the mirror of `isQuotientBy_deckAmbientActionAt`. -/
theorem twoGraphsCover_deckAmbientActionAt
    {G₁ G₂ : AffineGroupHopf.{0, 0} ℚ}
    {H₁ : FiniteAdelicLevel G₁} {H₂ : FiniteAdelicLevel G₂}
    {w : ReflexPrimeDatum (boundary.reflexField (.adjoint))} (hw : w = basePrime p hp)
    {v₂ : ReflexPrimeDatum (boundary.reflexField (.adjoint))}
    (f : FiniteShimuraQuadrupleMap boundary G₁ G₂ (.target) (.adjoint) H₁ H₂ w v₂) :
    TwoGraphsCover
      ((actualModularBoundary (exactModularGenericPackage p hp five_le_p)).finiteMapFunctoriality
        f).hom
      (deckAmbientActionAt five_le_p G₁ H₁ w hw (Multiplicative.ofAdd (1 : ZMod 2))).toHom := by
  subst hw
  rw [deckAmbientActionAt_apply]
  exact twoGraphsCover_finiteMapFunctoriality_hom five_le_p f

end Ambient

namespace ActualModularProductionInput

variable {five_le_p : 5 ≤ p} (M : ActualModularProductionInput p hp five_le_p)

/-- **The generic fibre of the Mumford-descended ambient morphism is a
topological deck torsor.**

This is the topological counterpart of
`isQuotientBy_genericFibreMap_descendedToAmbient`: the two graph sections of
the order-two deck automorphism of the generic fibre of `𝒞_p` cover the fibre
square of the generic cover morphism.  The proof is the same chain of
identifications — the ambient generic identification, the descended target
generic comparison and the boundary bookkeeping — all of which are
isomorphisms. -/
theorem twoGraphsCover_genericFibreMap_descendedToAmbient
    (K : M.va3SourceIntegralComponentI.BaseChangeCompatibility) :
    TwoGraphsCover
      (ICMGeometry.genericFibreMap
        ((M.va3EffectiveGaloisComponentDescentQ K).descendedToAmbient
          M.va3SourceIntegralComponentI M.va3SourceExtensionDataA K)
        ((M.va3EffectiveGaloisComponentDescentQ K).descendedToAmbient_over
          M.va3SourceIntegralComponentI M.va3SourceExtensionDataA K))
      (ICMGeometry.genericFibreMap
        (M.descendedDeckAction K (Multiplicative.ofAdd (1 : ZMod 2))).toHom
        (FiniteLevel.AutOver.toHom_over
          (M.descendedDeckAction K (Multiplicative.ofAdd (1 : ZMod 2))))) := by
  have hfun : TwoGraphsCover
      M.transferData.targetGenericFunctoriality.hom
      (M.targetDeckAmbientAction (Multiplicative.ofAdd (1 : ZMod 2))).toHom :=
    twoGraphsCover_deckAmbientActionAt five_le_p
      (StandardModularVa3Arithmetic.targetPrime_eq M.transferData)
      M.transferData.targetToBaseFiniteMap
  have h2 := hfun.comp_iso
    (Va3EffectiveGaloisComponentDescent.ambientGenericIso (D := M.transferData)).symm
  have h3 := h2.iso_comp
    (((M.va3EffectiveGaloisComponentDescentQ K).descendedTargetGenericComparison
      M.va3SourceIntegralComponentI M.va3SourceExtensionDataA K).symm)
  have htau : ICMGeometry.genericFibreMap
        (M.descendedDeckAction K (Multiplicative.ofAdd (1 : ZMod 2))).toHom
        (FiniteLevel.AutOver.toHom_over
          (M.descendedDeckAction K (Multiplicative.ofAdd (1 : ZMod 2)))) =
      ((M.va3EffectiveGaloisComponentDescentQ K).descendedTargetGenericComparison
          M.va3SourceIntegralComponentI M.va3SourceExtensionDataA K).hom ≫
        (M.targetDeckAmbientAction (Multiplicative.ofAdd (1 : ZMod 2))).toHom ≫
        ((M.va3EffectiveGaloisComponentDescentQ K).descendedTargetGenericComparison
          M.va3SourceIntegralComponentI M.va3SourceExtensionDataA K).inv := by
    rw [descendedDeckAction, ICMGeometry.extendGenericAction_generic,
      descendedDeckGenericAction, Va3GenericComponentComparison.transportAction_toHom]
    rfl
  refine h3.congr ?_ htau.symm
  rw [Va3EffectiveGaloisComponentDescent.genericFibreMap_descendedToAmbient_eq,
    targetComponent_inclusion_eq_id]
  exact (Category.id_comp _).symm

end ActualModularProductionInput

end StandardModularActualProduction

end VasiuICM
