import RequestProject.Vasiu.StandardModularTargetHodgeOrbit
import RequestProject.Vasiu.StandardModularEnlargedPeriodQuotient

/-!
# Actual rational action on the represented target Hodge orbit

Rational target points are extended to the reals through the actual Hopf
base-change equivalence and the explicit target real-model comparison.
The proved projection square identifies their action on the represented
fixed-h orbit with the existing pulled-back cover action. This constructs a
concrete RationalHodgeDomain; it does not identify an arbitrary independent
CanonicalModelComplexIndex.hodgeDomain field or a canonical scheme.
-/

noncomputable section
namespace VasiuICM.StandardModularTargetHodgeOrbit
open AffineGroupHopf ModularCurveShimura StandardModularHodgePeriod
open ModularCurveToricTargetHodgeCompatibility
open StandardModularEnlargedPeriodQuotient

/-- The actual inverse represented map from the literal base change to the
explicit real target, using the checked coordinate bialgebra equivalence. -/
def targetRealInverse : AffineGroupHopf.Hom
    (ModularCurveToricTarget.group.baseChange ℝ) ModularCurveToricTarget.realGroup :=
  targetRealBaseChangeCoordEquiv.symm.toBialgHom

/-- Scalar extension of actual rational target points, then the exact
base-change and explicit-real-model identifications. -/
def rationalRealPoint : ModularCurveToricTarget.group.Points ℚ →*
    ModularCurveToricTarget.realGroup.Points ℝ :=
  (Hom.pointsMap targetRealInverse).comp
    ((pointsBaseChangeEquiv ModularCurveToricTarget.group ℝ ℝ).symm.toMonoidHom.comp
      (Points.mapAlg ModularCurveToricTarget.group (Algebra.ofId ℚ ℝ)))

theorem targetRealComparison_rationalRealPoint (q : ModularCurveToricTarget.group.Points ℚ) :
    Hom.pointsMap targetRealComparison (rationalRealPoint q) =
      (pointsBaseChangeEquiv ModularCurveToricTarget.group ℝ ℝ).symm
        (Points.mapAlg ModularCurveToricTarget.group (Algebra.ofId ℚ ℝ) q) := by
  apply Points.ext
  intro x
  change ((pointsBaseChangeEquiv ModularCurveToricTarget.group ℝ ℝ).symm
    (Points.mapAlg ModularCurveToricTarget.group (Algebra.ofId ℚ ℝ) q))
      (targetRealBaseChangeCoordEquiv.symm (targetRealBaseChangeCoordEquiv x)) = _
  rw [BialgEquiv.symm_apply_apply]

/-- The actual cover projection commutes with rational scalar extension. -/
theorem rationalRealPoint_cover (q : ModularCurveToricTarget.group.Points ℚ) :
    Hom.pointsMap (directProductFst realBaseChange (multiplicativeGroup ℝ))
      (rationalRealPoint q) =
      (pointsBaseChangeEquiv rationalGroup ℝ ℝ).symm
        (Points.mapAlg rationalGroup (Algebra.ofId ℚ ℝ)
          (Hom.pointsMap ModularCurveToricTarget.toCover q)) := by
  rw [← targetRealComparison_toCover, Hom.pointsMap_comp]
  have hh := congrArg (Hom.pointsMap (A := ℝ) (ModularCurveToricTarget.toCover.baseChange ℝ))
    (targetRealComparison_rationalRealPoint q)
  refine hh.trans ?_
  apply (pointsBaseChangeEquiv rationalGroup ℝ ℝ).injective
  rw [pointsBaseChangeEquiv_naturality]
  simp only [MulEquiv.apply_symm_apply]
  rfl

/-- The action uses precisely the matrix of the actual rational cover point. -/
@[simp] theorem targetCoverMatrix_rationalRealPoint
    (q : ModularCurveToricTarget.group.Points ℚ) :
    targetCoverMatrix (rationalRealPoint q) =
      rationalToRealGL2 (rationalCoverPointHom q) := by
  change coverMatrix (Hom.pointsMap
    (directProductFst realBaseChange (multiplicativeGroup ℝ)) (rationalRealPoint q)) = _
  rw [rationalRealPoint_cover]
  rfl

/-- Restriction of actual represented real conjugation along scalar extension. -/
instance rationalPointAction : MulAction (ModularCurveToricTarget.group.Points ℚ)
    TargetHodgeOrbit := MulAction.compHom TargetHodgeOrbit rationalRealPoint

/-- The concrete domain is the actual represented orbit, with conjugation
by the actual scalar-extended rational target points. -/
def representedHodgeDomain : RationalHodgeDomain ModularCurveToricTarget.group where
  carrier := TargetHodgeOrbit
  rationalPointAction := rationalPointAction

/-- Actual rational equivariance into the previous explicit cover-domain
model. This is derived from represented conjugation and the projection square. -/
theorem toHodgeDomain_rational (q : ModularCurveToricTarget.group.Points ℚ)
    (f : TargetHodgeOrbit) :
    toHodgeDomain (q • f) =
      rationalConjugateHodgePoint (rationalCoverPointHom q) (toHodgeDomain f) := by
  apply Subtype.ext
  change (toHodgeDomain (rationalRealPoint q • f)).val = _
  rw [toHodgeDomain_conjugate, targetCoverMatrix_rationalRealPoint]
  rfl

/-- The forward orbit equivalence is equivariant for the same actual action. -/
theorem ofHodgeDomain_rational (q : ModularCurveToricTarget.group.Points ℚ)
    (J : HodgeDomain) :
    ofHodgeDomain (rationalConjugateHodgePoint (rationalCoverPointHom q) J) =
      (q • ofHodgeDomain J) := by
  apply hodgeDomainEquiv.symm.injective
  change toHodgeDomain (ofHodgeDomain _) = toHodgeDomain (q • ofHodgeDomain J)
  rw [toHodgeDomain_rational, toHodgeDomain_ofHodgeDomain, toHodgeDomain_ofHodgeDomain]

end VasiuICM.StandardModularTargetHodgeOrbit

#print axioms VasiuICM.StandardModularTargetHodgeOrbit.rationalRealPoint_cover
#print axioms VasiuICM.StandardModularTargetHodgeOrbit.targetCoverMatrix_rationalRealPoint
#print axioms VasiuICM.StandardModularTargetHodgeOrbit.toHodgeDomain_rational
