import RequestProject.Vasiu.AdjointComplexSchemePointFibres

/-! A concrete pair of distinct complex points with identical restriction to
the actual invariant subalgebra. The witness is the already constructed
valid evaluation B=-1/2+sqrt(3)i/6, C=1; no inference from non-isomorphism is used. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
namespace VasiuICM.StandardModularAdjointGenericObject
open StandardModularFineLevelThreeScheme StandardModularDeckInvolution
local instance nativeWitnessAffineSelfModule : Module AffineRing AffineRing := Semiring.toModule
local instance nativeWitnessAffineSelfDistribMulAction : DistribMulAction AffineRing AffineRing :=
  nativeWitnessAffineSelfModule.toDistribMulAction

def explicitCoverComplexEvaluation : CoordinateRing →ₐ[ℚ] ℂ :=
  coordinateEval.toRatAlgHom

theorem explicitCoverComplexEvaluation_c : explicitCoverComplexEvaluation c = 1 := by
  change IsLocalization.Away.lift denominatorBase affineEval_denominatorBase_isUnit
    (algebraMap AffineRing CoordinateRing cBase) = 1
  rw [IsLocalization.Away.lift_eq]
  exact affineEval_cBase

theorem explicitCoverComplexEvaluation_deck_c :
    (explicitCoverComplexEvaluation.comp sigmaAlg) c = -1 := by
  change explicitCoverComplexEvaluation (sigmaRingHom c) = -1
  rw [sigmaRingHom_c, map_neg, explicitCoverComplexEvaluation_c]

theorem explicitCoverComplexEvaluation_ne_deck :
    explicitCoverComplexEvaluation ≠ explicitCoverComplexEvaluation.comp sigmaAlg := by
  intro h
  have hc := congrArg (fun f : CoordinateRing →ₐ[ℚ] ℂ => f c) h
  change explicitCoverComplexEvaluation c = (explicitCoverComplexEvaluation.comp sigmaAlg) c at hc
  rw [explicitCoverComplexEvaluation_c, explicitCoverComplexEvaluation_deck_c] at hc
  norm_num at hc

def explicitCoverComplexPoint : Spec (CommRingCat.of ℂ) ⟶ Spec (CommRingCat.of CoordinateRing) :=
  rationalAffineComplexPointEquiv CoordinateRing explicitCoverComplexEvaluation

def explicitCoverComplexDeckPoint : Spec (CommRingCat.of ℂ) ⟶ Spec (CommRingCat.of CoordinateRing) :=
  rationalAffineComplexPointEquiv CoordinateRing (explicitCoverComplexEvaluation.comp sigmaAlg)

theorem explicitCoverComplexDeckPoint_eq :
    explicitCoverComplexDeckPoint = explicitCoverComplexPoint ≫ deckSchemeAut :=
  complexPointSpec_deck explicitCoverComplexEvaluation

theorem explicitCoverComplexPoint_ne_deck :
    explicitCoverComplexPoint ≠ explicitCoverComplexDeckPoint := by
  intro h
  exact explicitCoverComplexEvaluation_ne_deck
    ((rationalAffineComplexPointEquiv CoordinateRing).injective h)

theorem explicitCoverComplexPoint_same_invariants :
    adjointComplexSchemePointMap explicitCoverComplexPoint =
      adjointComplexSchemePointMap explicitCoverComplexDeckPoint := by
  rw [explicitCoverComplexPoint, explicitCoverComplexDeckPoint,
    adjointComplexSchemePointMap_spec, adjointComplexSchemePointMap_spec,
    complexPointRestriction_deck]

theorem adjointComplexSchemePointMap_not_injective :
    ¬Function.Injective adjointComplexSchemePointMap := by
  intro h
  exact explicitCoverComplexPoint_ne_deck (h explicitCoverComplexPoint_same_invariants)

#print axioms explicitCoverComplexEvaluation_c
#print axioms explicitCoverComplexPoint_ne_deck
#print axioms explicitCoverComplexPoint_same_invariants
#print axioms adjointComplexSchemePointMap_not_injective
end VasiuICM.StandardModularAdjointGenericObject
