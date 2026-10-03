import RequestProject.Vasiu.WeierstrassCubicTriplingAffineFormula

/-! # The actual tripling map of the integral universal projective curve

The explicit tripling tuple gives a scheme endomorphism of the already
constructed universal projective curve over its original coefficient ring.
The discriminant hypothesis is discharged by the existing inverted
denominator, and the map fixes the actual zero section.

This names the constructed morphism and its base equation. It does not
identify it with multiplication in an as-yet unconstructed group scheme.
Coefficient formulas commute with ring homomorphisms in the polynomial
leaves; a cartesian scheme base-change comparison is not asserted here.
-/

noncomputable section

attribute [local instance] MvPolynomial.algebraMvPolynomial

namespace VasiuICM.StandardModularUniversalProjectiveCurve

open AlgebraicGeometry CategoryTheory StandardModularIntegralLevelThree

variable (R : Type) [CommRing R]

local instance : DistribMulAction (AffineRing R) (AffineRing R) :=
  (Semiring.toModule : Module (AffineRing R) (AffineRing R)).toDistribMulAction

theorem triplingDiscriminant_isUnit :
    IsUnit (a3Coord R ^ 3 * (a1Coord R ^ 3 - 27 * a3Coord R)) :=
  ((a3Coord_isUnit R).pow 3).mul (smoothFactor_isUnit R)

/-- The morphism of the actual universal curve from the degree-nine tripling tuple. -/
def projectiveTripling : projectiveCurve R ⟶ projectiveCurve R :=
  WeierstrassCubic.Tripling.projectiveTripling
    (a1Coord R) (a3Coord R) (triplingDiscriminant_isUnit R)

/-- The constructed map retains the actual universal-family structure morphism. -/
@[reassoc] theorem projectiveTripling_over :
    projectiveTripling R ≫ projectiveCurveToBase R = projectiveCurveToBase R :=
  WeierstrassCubic.Tripling.projectiveTripling_over
    (a1Coord R) (a3Coord R) (triplingDiscriminant_isUnit R)

/-- The constructed map fixes the existing zero section `[0 : 1 : 0]`. -/
@[reassoc] theorem zeroSection_projectiveTripling :
    zeroSection R ≫ projectiveTripling R = zeroSection R :=
  WeierstrassCubic.Tripling.zeroSection_projectiveTripling
    (a1Coord R) (a3Coord R) (triplingDiscriminant_isUnit R)

/-- On the genuine affine source with the division polynomial inverted, the
global map is the checked pullback with coordinates `N/ψ²` and `Ω/ψ³`. -/
@[reassoc] theorem triplingAffineSourceι_projectiveTripling :
    WeierstrassCubic.Tripling.triplingAffineSourceι (a1Coord R) (a3Coord R) ≫
        projectiveTripling R =
      Spec.map (CommRingCat.ofHom
        (WeierstrassCubic.Tripling.triplingAffinePullback (a1Coord R) (a3Coord R))) ≫
          affineChartInclusion R :=
  WeierstrassCubic.Tripling.triplingAffineSourceι_projectiveTripling
    (a1Coord R) (a3Coord R) (triplingDiscriminant_isUnit R)

end VasiuICM.StandardModularUniversalProjectiveCurve

#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.projectiveTripling
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.projectiveTripling_over
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.zeroSection_projectiveTripling
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.triplingAffineSourceι_projectiveTripling
