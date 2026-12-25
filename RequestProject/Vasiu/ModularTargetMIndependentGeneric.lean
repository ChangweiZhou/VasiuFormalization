import RequestProject.Vasiu.ModularLevelwiseExtensionSmooth
import RequestProject.Vasiu.AwayIndependentRationalFullAction

/-! # The modular endpoint with every input supplied

`modular_targetMSpine_independentGeneric` is the endpoint `modular_targetMSpine_sourceFaithful` for
`GL₂`, `p ≥ 5` and smooth test schemes, **with no hypothesis left**:

* the level-wise extension clause is `modularLevelwiseExtension_smooth`;
* the generic scheme is `V = awayIndependentRationalLimitScheme p`, the limit over `N` prime to `p`
  of the rational moduli schemes of elliptic curves with full level `N`. It was constructed
  directly from rational moduli rings, not as the generic fibre of the integral model;
* the action of `GL₂(𝔸_f^p)` on `V` is `awayIndependentRationalFullRepresentedAction`, defined on `V`
  by its own integral and positive-degree generators, and the comparison is equivariant.

What this does **not** say. `V` is the moduli tower. That `V` with this action is the *canonical
model* of the modular Shimura variety, in the sense of `CanonicalShimuraModel.IsCanonicalModel`, is
not proved: the period map `originalShimuraTowerPeriodMap` is known to be equivariant, but the
holomorphy of the uniformization at every level and the reciprocity law at CM points are open. M1 is
complete only with that identification.
-/

noncomputable section
open AlgebraicGeometry CategoryTheory
namespace VasiuICM
open ModularCurveLiteralSemantics StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree ICMGeometry FiniteLevel FullHeckeICM

variable (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p)

local instance independentGenericTopology : TopologicalSpace
    (GeneralLinearTwoAwayFromPGroup.Points (RationalAwayFromPAdeleRing p hp)) :=
  generalLinearTwoAwayFromPPointTopology
local instance independentGenericTopologicalGroup : IsTopologicalGroup
    (GeneralLinearTwoAwayFromPGroup.Points (RationalAwayFromPAdeleRing p hp)) :=
  awayRepresentedPoint_isTopologicalGroup p hp

/-- **The modular endpoint without hypotheses**, for the independently constructed rational moduli
tower as generic scheme. -/
theorem modular_targetMSpine_independentGeneric :
    TargetMConclusionSourceFaithful
      ({ fullTower := modularFullPrimeToPICM p hp hp5 _ (modularLevelwiseExtension_smooth p hp hp5)
         genericIso := awayOriginalFullIndependentGenericIso p hp hp5
         genericIso_over := awayOriginalFullIndependentGenericIso_over p hp hp5
         genericAction := awayIndependentRationalFullRepresentedAction p hp hp5
         genericIso_equivariant := awayIndependentRationalFullRepresentedAction_equivariant p hp hp5 } :
        TargetMSourceFaithfulInput
          (GeneralLinearTwoAwayFromPGroup.Points (RationalAwayFromPAdeleRing p hp))
          ((basePrime p hp).localRing) _ (awayIndependentRationalLimitScheme p)
          (awayIndependentRationalGenericStructure p hp hp5)) :=
  modular_targetMSpine_sourceFaithful_smooth p hp hp5 _ _
    (awayOriginalFullIndependentGenericIso_over p hp hp5) _
    (awayIndependentRationalFullRepresentedAction_equivariant p hp hp5)

end VasiuICM
#print axioms VasiuICM.modular_targetMSpine_independentGeneric
