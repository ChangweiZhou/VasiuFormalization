import RequestProject.Vasiu.NativeGoodReductionIntegralElliptic
import RequestProject.Vasiu.WeierstrassCubicProjectiveRelativeDimension
import RequestProject.Vasiu.WeierstrassCubicProper
import RequestProject.Vasiu.WeierstrassCubicGeometricFibres
import RequestProject.Crystalline.AbelianSchemeCore

/-! The actual projective elliptic model produced from native good reduction.
No torsion-to-good-reduction theorem or extension property is asserted. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Limits
namespace VasiuICM

universe u
variable {R : Type u} [CommRing R]

/-- Package the independently constructed group operations and proved geometry
of an original elliptic Weierstrass cubic. -/
def ellipticCubicAbelianScheme (W : WeierstrassCurve R) [W.IsElliptic] :
    AbelianSchemeCore (Spec (CommRingCat.of R)) where
  toCommGroupSchemeOver := WeierstrassCubic.projectiveCommGroupScheme W
  smooth_hom := by
    change Smooth (WeierstrassCubic.structureMorphism W)
    letI : SmoothOfRelativeDimension 1 (WeierstrassCubic.structureMorphism W) :=
      WeierstrassCubic.projectiveScheme_structure_smoothOfRelativeDimension W
    exact SmoothOfRelativeDimension.smooth (n := 1) _
  isProper_hom := WeierstrassCubic.structureMorphism_isProper W
  connected_fibres := by
    intro K _ _ s
    exact WeierstrassCubic.structureMorphism_geometricallyConnected W
      s (pullback.fst _ _) (pullback.snd _ _) (IsPullback.of_hasPullback _ _)

variable (R) [IsDomain R] [IsDiscreteValuationRing R]
  {K : Type u} [Field K] [Algebra R K] [IsFractionRing R K]
  (W : WeierstrassCurve K) [WeierstrassCurve.IsMinimal R W]
  [WeierstrassCurve.HasGoodReduction R W]

def nativeGoodReductionAbelianModel : AbelianSchemeCore (Spec (CommRingCat.of R)) :=
  letI := nativeGoodReduction_integralModel_isElliptic R W
  ellipticCubicAbelianScheme (WeierstrassCurve.integralModel R W)

@[simp] theorem nativeGoodReductionAbelianModel_carrier :
    (nativeGoodReductionAbelianModel R W).carrier =
      WeierstrassCubic.projectiveScheme (WeierstrassCurve.integralModel R W) := rfl
@[simp] theorem nativeGoodReductionAbelianModel_hom :
    (nativeGoodReductionAbelianModel R W).hom =
      WeierstrassCubic.structureMorphism (WeierstrassCurve.integralModel R W) := rfl

#print axioms ellipticCubicAbelianScheme
#print axioms nativeGoodReductionAbelianModel
#print axioms nativeGoodReductionAbelianModel_hom
end VasiuICM
