import RequestProject.Vasiu.WeierstrassCubicNegationScheme
import RequestProject.Vasiu.WeierstrassCubicZeroNegationChart

/-! # The actual pointed universal cubic and its negation involution

The homogeneous linear negation has been glued as a scheme isomorphism over
the actual coefficient ring. The proved invariant-chart augmentation shows
that it fixes the already constructed zero section. No multiplication, group
structure, or intrinsic torsion interpretation is asserted.
-/

noncomputable section
namespace VasiuICM.WeierstrassCubic

open AlgebraicGeometry CategoryTheory

universe u
variable {A : Type u} [CommRing A] (W : WeierstrassCurve A)

/-- The Z-chart restriction is the map induced by the actual homogeneous substitution. -/
@[reassoc] theorem zChartInclusion_projectiveNegation :
    zChartInclusion W ≫ projectiveNegation W =
      Spec.map (CommRingCat.ofHom (negAway W (z W) (negCoordinateEquiv_z W))) ≫
        zChartInclusion W :=
  negationChartι_projectiveNegation W 0

/-- The scheme involution fixes the actual section [0:1:0]. -/
@[reassoc] theorem zeroSection_projectiveNegation :
    zeroSection W ≫ projectiveNegation W = zeroSection W := by
  have hlocal :
      Proj.awayι (degree W) (negationDenom W) (negationDenom_mem_degree W) (by decide) ≫
          projectiveNegation W =
        Spec.map (CommRingCat.ofHom
          (negAway W (negationDenom W) (negCoordinateEquiv_negationDenom W))) ≫
          Proj.awayι (degree W) (negationDenom W) (negationDenom_mem_degree W) (by decide) :=
    negationChartι_projectiveNegation W 1
  have haug :
      CommRingCat.ofHom (negAway W (negationDenom W) (negCoordinateEquiv_negationDenom W)) ≫
        CommRingCat.ofHom (zeroNegationAugmentation W) =
      CommRingCat.ofHom (zeroNegationAugmentation W) := by
    apply CommRingCat.hom_ext
    exact zeroNegationAugmentation_comp_negAway W
  calc
    zeroSection W ≫ projectiveNegation W =
        (Spec.map (CommRingCat.ofHom (zeroNegationAugmentation W)) ≫
          Proj.awayι (degree W) (negationDenom W) (negationDenom_mem_degree W) (by decide)) ≫
            projectiveNegation W := by rw [zeroSection_eq_negationChart]
    _ = Spec.map (CommRingCat.ofHom (zeroNegationAugmentation W)) ≫
        Proj.awayι (degree W) (negationDenom W) (negationDenom_mem_degree W) (by decide) := by
      rw [Category.assoc, hlocal, ← Category.assoc, ← Spec.map_comp, haug]
    _ = zeroSection W := (zeroSection_eq_negationChart W).symm

end VasiuICM.WeierstrassCubic

namespace VasiuICM.StandardModularUniversalProjectiveCurve

open AlgebraicGeometry CategoryTheory StandardModularIntegralLevelThree

variable (R : Type) [CommRing R]

/-- The genuine projective negation of the existing integral universal curve. -/
def negationIso : projectiveCurve R ≅ projectiveCurve R :=
  WeierstrassCubic.projectiveNegationIso (universalCurve R)

@[reassoc] theorem negationIso_over :
    (negationIso R).hom ≫ projectiveCurveToBase R = projectiveCurveToBase R :=
  WeierstrassCubic.projectiveNegation_over (universalCurve R)

theorem negationIso_involutive :
    (negationIso R).hom ≫ (negationIso R).hom = 𝟙 (projectiveCurve R) :=
  WeierstrassCubic.projectiveNegation_involutive (universalCurve R)

@[reassoc] theorem zeroSection_negationIso :
    zeroSection R ≫ (negationIso R).hom = zeroSection R :=
  WeierstrassCubic.zeroSection_projectiveNegation (universalCurve R)

end VasiuICM.StandardModularUniversalProjectiveCurve

#print axioms VasiuICM.WeierstrassCubic.zChartInclusion_projectiveNegation
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.negationIso_over
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.negationIso_involutive
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.zeroSection_negationIso
