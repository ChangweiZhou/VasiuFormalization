import RequestProject.Vasiu.IntegralThreeTorsionData
import RequestProject.Vasiu.IntegralThreeTorsionSecantCertificates
import RequestProject.Vasiu.WeierstrassCubicAffinePointSections
import RequestProject.Vasiu.WeierstrassCubicCommGroupScheme

/-! The actual eight integral affine sections, with native projective
negation and the two secant addition identities P+Q and P-Q. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.StandardModularIntegralLevelThree.IntegralTorsionSections
open WeierstrassCubic
variable (R : Type) [CommRing R]
local notation "W" => universalCurve R
local notation "x" => xCoordinates R
local notation "y" => yCoordinates R
local instance : (universalCurve R).IsElliptic := universalCurve_isElliptic R

theorem coordinate_onCurve (k : Fin 4) (s : Bool) : (universalCurve R).toAffine.Equation (x k) (y k s) := by
  rw [WeierstrassCurve.Affine.equation_iff]
  simpa only [universalCurve,zero_mul,add_zero] using! sectionEquation R k s

def coordinateAlgHom (k : Fin 4) (s : Bool) : AffineCoordinateRing W →ₐ[CoordinateRing R] CoordinateRing R :=
  affineEquationAlgHom W (coordinate_onCurve R k s)

@[simp] theorem coordinateAlgHom_X (k : Fin 4) (s : Bool) :
    coordinateAlgHom R k s (affineX W) = x k := affineEquationAlgHom_X W _
@[simp] theorem coordinateAlgHom_Y (k : Fin 4) (s : Bool) :
    coordinateAlgHom R k s (affineY W) = y k s := affineEquationAlgHom_Y W _

def coordinateSection (k : Fin 4) (s : Bool) :
    Spec (.of (CoordinateRing R)) ⟶ projectiveScheme W :=
  affineAlgSection W (coordinateAlgHom R k s)

@[reassoc] theorem coordinateSection_over (k : Fin 4) (s : Bool) :
    coordinateSection R k s ≫ structureMorphism W = 𝟙 _ := affineAlgSection_over W _

theorem coordinateSection_negative (k : Fin 4) :
    coordinateSection R k false ≫ projectiveNegation W = coordinateSection R k true := by
  let f := coordinateAlgHom R k false
  let g := coordinateAlgHom R k true
  have he : f.toRingHom.comp (affineNegationRingHom W) = g.toRingHom := by
    apply AdjoinRoot.ringHom_ext
    · apply Polynomial.ringHom_ext
      · intro a
        change f (affineNegationRingHom W (algebraMap (CoordinateRing R) (AffineCoordinateRing W) a)) =
          g (algebraMap (CoordinateRing R) (AffineCoordinateRing W) a)
        rw [affineNegationRingHom_base,f.commutes,g.commutes]
      · change f (affineNegationRingHom W (affineX W)) = g (affineX W)
        simp only [affineNegationRingHom_X,f,g,coordinateAlgHom_X]
    · change f (affineNegationRingHom W (affineY W)) = g (affineY W)
      rw [affineNegationRingHom_Y,map_sub,map_sub,map_neg,map_mul,f.commutes,f.commutes]
      simp only [f,g,coordinateAlgHom_X,coordinateAlgHom_Y]
      change -y k false - a1Coord R * x k - a3Coord R = y k true
      linear_combination -(yc_add_yc R k)
  change affineAlgSection W f ≫ projectiveNegation W = affineAlgSection W g
  rw [affineAlgSection,Category.assoc,projectiveNegation_affine]
  simp only [affineNegation,affineAlgSection,← Category.assoc,← Spec.map_comp]
  congr 2
  exact CommRingCat.hom_ext he

theorem coordinateSection_plus :
    affineAlgSectionPair W (coordinateAlgHom R 0 false) (coordinateAlgHom R 1 false) ≫
      projectiveAddition W = coordinateSection R 2 false := by
  apply affineAlgSection_add_secant
  · simpa only [coordinateAlgHom_X] using! xc_sub_isUnit R (by decide : (0 : Fin 4) ≠ 1)
  · simp only [coordinateAlgHom_X,coordinateAlgHom_Y]
    simpa only [universalCurve,add_zero] using! plus_secant_x R
  · simp only [coordinateAlgHom_X,coordinateAlgHom_Y]
    simpa only [universalCurve,add_zero] using! plus_secant_y R

theorem coordinateSection_minus :
    affineAlgSectionPair W (coordinateAlgHom R 0 false) (coordinateAlgHom R 1 true) ≫
      projectiveAddition W = coordinateSection R 3 false := by
  apply affineAlgSection_add_secant
  · simpa only [coordinateAlgHom_X] using! xc_sub_isUnit R (by decide : (0 : Fin 4) ≠ 1)
  · simp only [coordinateAlgHom_X,coordinateAlgHom_Y]
    simpa only [universalCurve,add_zero] using! minus_secant_x R
  · simp only [coordinateAlgHom_X,coordinateAlgHom_Y]
    simpa only [universalCurve,add_zero] using! minus_secant_y R

end VasiuICM.StandardModularIntegralLevelThree.IntegralTorsionSections
#print axioms VasiuICM.StandardModularIntegralLevelThree.IntegralTorsionSections.coordinate_onCurve
#print axioms VasiuICM.StandardModularIntegralLevelThree.IntegralTorsionSections.coordinateSection_negative
#print axioms VasiuICM.StandardModularIntegralLevelThree.IntegralTorsionSections.coordinateSection_plus
#print axioms VasiuICM.StandardModularIntegralLevelThree.IntegralTorsionSections.coordinateSection_minus
