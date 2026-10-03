import RequestProject.Vasiu.WeierstrassCubicChartInverse
import RequestProject.Vasiu.StandardModularIntegralUniversalCurve

/-!+# The actual universal projective cubic and its affine Weierstrass chart

This specializes the constructed homogeneous quotient and explicit
dehomogenization isomorphism to the existing integral universal equation over
`StandardModularIntegralLevelThree.CoordinateRing R`. Both the projective and
affine structure maps target that same actual coefficient ring. No smoothness,
properness, group law, torsion interpretation or extension property is asserted.
-/

noncomputable section
namespace VasiuICM.StandardModularUniversalProjectiveCurve

open AlgebraicGeometry CategoryTheory
open StandardModularIntegralLevelThree

variable (R : Type) [CommRing R]

/-- Proj of the homogeneous cubic of the existing integral universal equation. -/
def projectiveCurve : Scheme :=
  WeierstrassCubic.projectiveScheme (universalCurve R)

/-- The original universal-family base, with no change of coefficient ring. -/
def projectiveCurveToBase : projectiveCurve R ⟶ Spec (CommRingCat.of (CoordinateRing R)) :=
  WeierstrassCubic.structureMorphism (universalCurve R)

/-- Spectrum of the quotient by the existing affine Weierstrass polynomial. -/
def affineCurve : Scheme :=
  Spec (CommRingCat.of (WeierstrassCubic.AffineCoordinateRing (universalCurve R)))

def affineCurveToBase : affineCurve R ⟶ Spec (CommRingCat.of (CoordinateRing R)) :=
  Spec.map (CommRingCat.ofHom
    (algebraMap (CoordinateRing R) (WeierstrassCubic.AffineCoordinateRing (universalCurve R))))

def zOpen : (projectiveCurve R).Opens :=
  Proj.basicOpen (WeierstrassCubic.degree (universalCurve R))
    (WeierstrassCubic.z (universalCurve R))

/-- The actual Z-chart is the actual affine universal Weierstrass equation. -/
def zChartIso : (zOpen R).toScheme ≅ affineCurve R :=
  WeierstrassCubic.zChartIso (universalCurve R) ≪≫
    (Scheme.Spec.mapIso
      (WeierstrassCubic.zChartRingEquiv (universalCurve R)).toCommRingCatIso.op).symm

/-- The explicit affine-chart morphism, using the checked dehomogenization map. -/
def affineChartInclusion : affineCurve R ⟶ projectiveCurve R :=
  Spec.map (CommRingCat.ofHom (WeierstrassCubic.chartToAffine (universalCurve R))) ≫
    WeierstrassCubic.zChartInclusion (universalCurve R)

theorem zChartIso_inv_ι :
    (zChartIso R).inv ≫ (zOpen R).ι = affineChartInclusion R := by
  simp only [zChartIso, Iso.trans_inv, Iso.symm_inv, affineChartInclusion,
    WeierstrassCubic.zChartInclusion, Category.assoc]
  rfl

/-- The actual chart inclusion is a morphism over the actual integral moduli base. -/
@[reassoc] theorem affineChartInclusion_over :
    affineChartInclusion R ≫ projectiveCurveToBase R = affineCurveToBase R := by
  rw [affineChartInclusion, projectiveCurveToBase, Category.assoc,
    WeierstrassCubic.zChartInclusion_over, ← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro a
  exact WeierstrassCubic.chartToAffine_base (universalCurve R) a

/-- The chart isomorphism retains both the actual open inclusion and base morphism. -/
@[reassoc] theorem zChartIso_over :
    (zChartIso R).inv ≫ (zOpen R).ι ≫ projectiveCurveToBase R = affineCurveToBase R := by
  rw [← Category.assoc, zChartIso_inv_ι, affineChartInclusion_over]

end VasiuICM.StandardModularUniversalProjectiveCurve

#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.zChartIso
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.zChartIso_over
