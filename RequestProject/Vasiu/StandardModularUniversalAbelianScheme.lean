import RequestProject.Vasiu.WeierstrassCubicCommGroupScheme
import RequestProject.Vasiu.WeierstrassCubicIntrinsicTorsion
import RequestProject.Vasiu.StandardModularUniversalProjectiveSmooth
import RequestProject.Vasiu.WeierstrassCubicProper
import RequestProject.Vasiu.WeierstrassCubicGeometricFibres
import RequestProject.Crystalline.AbelianSchemeCore

/-! # The actual universal projective curve as an abelian scheme

The original curve and its constructed group operations are packaged with
the previously proved smoothness, properness and geometric connectedness.
These geometric properties are supplied by actual theorems, not hypotheses.
-/
noncomputable section
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open AlgebraicGeometry CategoryTheory Limits StandardModularIntegralLevelThree
variable (R : Type) [CommRing R]

local instance : (universalCurve R).IsElliptic := universalCurve_isElliptic R

def universalAbelianScheme : AbelianSchemeCore (Spec (CommRingCat.of (CoordinateRing R))) where
  toCommGroupSchemeOver := WeierstrassCubic.projectiveCommGroupScheme (universalCurve R)
  smooth_hom := projectiveCurveToBase_smooth R
  isProper_hom := projectiveCurveToBase_isProper R
  connected_fibres := by
    intro K _ _ s
    exact WeierstrassCubic.structureMorphism_geometricallyConnected (universalCurve R)
      s (pullback.fst _ _) (pullback.snd _ _) (IsPullback.of_hasPullback _ _)

@[simp] theorem universalAbelianScheme_carrier :
    (universalAbelianScheme R).carrier = projectiveCurve R := rfl

@[simp] theorem universalAbelianScheme_hom :
    (universalAbelianScheme R).hom = projectiveCurveToBase R := rfl

@[simp] theorem universalAbelianScheme_addition :
    (universalAbelianScheme R).mul =
      WeierstrassCubic.projectiveAddition (universalCurve R) := rfl

/-- The abelian scheme's torsion is the already constructed intrinsic kernel. -/
@[simp] theorem universalAbelianScheme_torsion (n : ℕ) :
    (universalAbelianScheme R).torsion n =
      WeierstrassCubic.projectiveTorsionScheme (universalCurve R) n := rfl

end VasiuICM.StandardModularUniversalProjectiveCurve
