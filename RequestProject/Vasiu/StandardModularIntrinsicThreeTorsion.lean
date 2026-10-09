import RequestProject.Vasiu.WeierstrassCubicIntrinsicTripling
import RequestProject.Vasiu.StandardModularProjectiveTriplingZeroFibre

/-! # The existing rational level-three algebra is the actual intrinsic kernel

The first comparison identifies multiplication by three in the constructed
projective group scheme with the explicit degree-nine map. The second is
the existing scheme-theoretic computation of that map's full zero fibre.
Both comparisons preserve the original moduli coefficient ring.
-/
noncomputable section
namespace VasiuICM.StandardModularIntrinsicThreeTorsion
open AlgebraicGeometry CategoryTheory Limits WeierstrassCubic
open StandardModularFineLevelThreeScheme
open StandardModularIntegralLevelThree (universalCurve universalCurve_isElliptic)

local instance : (universalCurve ℚ).IsElliptic := universalCurve_isElliptic ℚ
local instance : (Tripling.curve a1 a3).IsElliptic :=
  StandardModularFineLevelThreeScheme.universalCurve_isElliptic

/-- The existing rational presentation is the kernel of actual [3] on the
original universal projective elliptic curve. -/
def intrinsicThreeTorsionIso :
    (projectiveTorsionScheme (universalCurve ℚ) 3).carrier ≅ threeTorsionScheme :=
  intrinsicThreeTorsionZeroFibreIso a1 a3
      (StandardModularUniversalProjectiveCurve.triplingDiscriminant_isUnit ℚ) three_isUnit ≪≫
    StandardModularProjectiveTriplingZeroFibre.zeroFibreIso

@[reassoc] theorem intrinsicThreeTorsionIso_over :
    intrinsicThreeTorsionIso.hom ≫ threeTorsionOver =
      (projectiveTorsionScheme (universalCurve ℚ) 3).hom := by
  rw [intrinsicThreeTorsionIso, Iso.trans_hom, Category.assoc,
    StandardModularProjectiveTriplingZeroFibre.zeroFibreIso_over]
  exact intrinsicThreeTorsionZeroFibreIso_over a1 a3
    (StandardModularUniversalProjectiveCurve.triplingDiscriminant_isUnit ℚ) three_isUnit

def intrinsicThreeTorsionOverIso :
    Over.mk (projectiveTorsionScheme (universalCurve ℚ) 3).hom ≅ Over.mk threeTorsionOver :=
  Over.isoMk intrinsicThreeTorsionIso intrinsicThreeTorsionIso_over

end VasiuICM.StandardModularIntrinsicThreeTorsion
