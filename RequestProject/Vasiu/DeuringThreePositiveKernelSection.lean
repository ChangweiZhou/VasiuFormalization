import RequestProject.Vasiu.DeuringThreeNegativeKernelSection
import RequestProject.Vasiu.DeuringThreeGlobalGroupHom

/-! The second literal affine kernel section follows by the independently
constructed native inverse law, not by transporting a target group law. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM.DeuringThreeCandidate
open WeierstrassCubic
variable {K : Type u} [Field K] (a b : K) [(sourceCurve a b).IsElliptic]

theorem positiveKernel_affineEquation : (sourceCurve a b).toAffine.Equation 0 0 := by
  rw [WeierstrassCurve.Affine.equation_iff]
  simp [sourceCurve]

def positiveKernelAffineMap : AffineCoordinateRing (sourceCurve a b) →ₐ[K] K :=
  affineEquationAlgHom (sourceCurve a b) (positiveKernel_affineEquation a b)

def positiveKernelSection : Spec (CommRingCat.of K) ⟶ projectiveScheme (sourceCurve a b) :=
  affineAlgSection (sourceCurve a b) (positiveKernelAffineMap a b)

@[simp] theorem positiveKernelAffineMap_X :
    positiveKernelAffineMap a b (affineX (sourceCurve a b)) = 0 :=
  affineEquationAlgHom_X _ _
@[simp] theorem positiveKernelAffineMap_Y :
    positiveKernelAffineMap a b (affineY (sourceCurve a b)) = 0 :=
  affineEquationAlgHom_Y _ _
@[simp] theorem negativeKernelAffineMap_X :
    negativeKernelAffineMap a b (affineX (sourceCurve a b)) = 0 :=
  affineEquationAlgHom_X _ _
@[simp] theorem negativeKernelAffineMap_Y :
    negativeKernelAffineMap a b (affineY (sourceCurve a b)) = -b :=
  affineEquationAlgHom_Y _ _

theorem positiveKernelAffineMap_negation :
    (positiveKernelAffineMap a b).toRingHom.comp (affineNegationRingHom (sourceCurve a b)) =
      (negativeKernelAffineMap a b).toRingHom := by
  apply AdjoinRoot.ringHom_ext
  · apply Polynomial.ringHom_ext
    · intro r
      change positiveKernelAffineMap a b (affineNegationRingHom (sourceCurve a b)
          (algebraMap K (AffineCoordinateRing (sourceCurve a b)) r)) =
        negativeKernelAffineMap a b (algebraMap K (AffineCoordinateRing (sourceCurve a b)) r)
      rw [affineNegationRingHom_base, (positiveKernelAffineMap a b).commutes,
        (negativeKernelAffineMap a b).commutes]
    · change positiveKernelAffineMap a b (affineNegationRingHom (sourceCurve a b)
          (affineX (sourceCurve a b))) = negativeKernelAffineMap a b (affineX (sourceCurve a b))
      rw [affineNegationRingHom_X, positiveKernelAffineMap_X, negativeKernelAffineMap_X]
  · change positiveKernelAffineMap a b (affineNegationRingHom (sourceCurve a b)
        (affineY (sourceCurve a b))) = negativeKernelAffineMap a b (affineY (sourceCurve a b))
    rw [affineNegationRingHom_Y, map_sub, map_sub, map_neg, map_mul,
      (positiveKernelAffineMap a b).commutes, (positiveKernelAffineMap a b).commutes,
      positiveKernelAffineMap_X, positiveKernelAffineMap_Y, negativeKernelAffineMap_Y]
    change -0 - a * 0 - b = -b
    ring

@[reassoc] theorem positiveKernelSection_negation :
    positiveKernelSection a b ≫ projectiveNegation (sourceCurve a b) =
      negativeKernelSection a b := by
  simp only [positiveKernelSection, negativeKernelSection, affineAlgSection]
  rw [Category.assoc, projectiveNegation_affine]
  simp only [affineNegation, ← Category.assoc,
    ← Spec.map_comp, ← CommRingCat.ofHom_comp, positiveKernelAffineMap_negation]

@[reassoc] theorem negativeKernelSection_negation :
    negativeKernelSection a b ≫ projectiveNegation (sourceCurve a b) =
      positiveKernelSection a b := by
  rw [← positiveKernelSection_negation, Category.assoc,
    projectiveNegation_involutive, Category.comp_id]

theorem positiveKernelSection_image_of_pointed_genericExtension
    (g : projectiveScheme (sourceCurve a b) ⟶ projectiveScheme (targetCurve a b))
    (hover : g ≫ structureMorphism (targetCurve a b) = structureMorphism (sourceCurve a b))
    (hpoint : yOriginSection (sourceCurve a b) ≫ g = yOriginSection (targetCurve a b))
    (hgeneric : letI := projectiveScheme_isIntegral (sourceCurve a b)
      (projectiveScheme (sourceCurve a b)).fromSpecStalk
        (_root_.genericPoint (projectiveScheme (sourceCurve a b))) ≫ g =
      nativeLocalizedAffineGenericMap (sourceCurve a b) (targetCurve a b)
        (canonicalLocalizedAffineMap a b)) :
    positiveKernelSection a b ≫ g = yOriginSection (targetCurve a b) := by
  letI := target_isElliptic a b
  letI : SmoothOfRelativeDimension 1 (ellipticCubicAbelianScheme (sourceCurve a b)).hom :=
    projectiveScheme_structure_smoothOfRelativeDimension (sourceCurve a b)
  letI : IsProper (structureMorphism (targetCurve a b)) := structureMorphism_isProper _
  letI : IsSeparated (projectiveCommGroupScheme (targetCurve a b)).hom := by
    change IsSeparated (structureMorphism (targetCurve a b)); infer_instance
  let f : (projectiveCommGroupScheme (sourceCurve a b)).overObj ⟶
      (projectiveCommGroupScheme (targetCurve a b)).overObj := Over.homMk g hover
  letI : IsMonHom f := AbelianSchemeCore.pointedMorphism_isMonHom
    (ellipticCubicAbelianScheme (sourceCurve a b))
    (projectiveCommGroupScheme (targetCurve a b)) g hover hpoint
  have hi := congrArg (fun z : (projectiveCommGroupScheme (sourceCurve a b)).overObj ⟶
      (projectiveCommGroupScheme (targetCurve a b)).overObj => z.left) (GrpObj.inv_hom f)
  change projectiveNegation (sourceCurve a b) ≫ g =
    g ≫ projectiveNegation (targetCurve a b) at hi
  rw [← negativeKernelSection_negation, Category.assoc, hi, ← Category.assoc,
    negativeKernelSection_image_of_genericExtension a b g hgeneric,
    projectiveNegation_origin]

end VasiuICM.DeuringThreeCandidate
#print axioms VasiuICM.DeuringThreeCandidate.positiveKernelAffineMap_negation
#print axioms VasiuICM.DeuringThreeCandidate.positiveKernelSection_negation
#print axioms VasiuICM.DeuringThreeCandidate.positiveKernelSection_image_of_pointed_genericExtension
