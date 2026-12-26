import RequestProject.Va3.SelfInputs
import RequestProject.Va3.RestrictToBase
import RequestProject.Va3.InducedModularCheck
import RequestProject.Vasiu.StandardModularPrimeArithmetic
import RequestProject.Foundations.AwayAdeleTopology

/-!
# Non-vacuity of the closed-piece form of Va3 6.2.3, direction 1, for the GL2 tower

For the modular `GL₂(𝔸_f^p)` tower over `ℤ_(p)` (`p ≥ 5`, smooth test class), with the acting group cut
down to its base level `H₀` (so that every transition is finite) and `ϕ = id`, every hypothesis of
`closedPieceFullModel` holds: `modularClosedPieceFullModel` is the resulting full model. No
canonical-model input (in particular no `CMMainTheorem`) enters.
-/

noncomputable section

namespace VasiuICM

open AlgebraicGeometry CategoryTheory ICMGeometry FiniteLevel
open ICMGeometry.FullPrimeToPSourceConclusion
open ModularCurveLiteralSemantics StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree

variable (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p)

local instance modularClosedPieceTopology : TopologicalSpace
    (GeneralLinearTwoAwayFromPGroup.Points (RationalAwayFromPAdeleRing p hp)) :=
  generalLinearTwoAwayFromPPointTopology

local instance modularClosedPieceTopologicalGroup : IsTopologicalGroup
    (GeneralLinearTwoAwayFromPGroup.Points (RationalAwayFromPAdeleRing p hp)) :=
  awayRepresentedPoint_isTopologicalGroup p hp

local instance modularClosedPieceDVR : IsDiscreteValuationRing ((basePrime p hp).localRing) :=
  StandardModularIntegralComponentBase.modularBasePrime_discreteValuationRing p hp

local instance modularClosedPieceTotallyDisconnected : TotallyDisconnectedSpace
    (GeneralLinearTwoAwayFromPGroup.Points (RationalAwayFromPAdeleRing p hp)) := by
  haveI := totallyDisconnectedSpace_rationalAwayFromPAdeleRing p hp
  exact totallyDisconnectedSpace_of_continuous_injective
    (AffineGroupHopf.Points.coordinateFunction_continuous _ _) DFunLike.coe_injective

/-- **Va3 6.2.3, direction 1 (closed piece), applied to the GL2 tower**: every hypothesis proved. -/
def modularClosedPieceFullModel :=
  Va3.SelfInputs.selfFullModel (restrictToBase (modularSelfConclusion p hp hp5))
    (restrictToBase_finite (modularSelfConclusion p hp hp5))
    (fun fY hfY => denseRange_genericFibreProj_of_smooth fY hfY)

end VasiuICM
