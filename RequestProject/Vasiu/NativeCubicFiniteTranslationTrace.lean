import RequestProject.Vasiu.NativeCubicGenericChartCoordinates
import RequestProject.Vasiu.NativeGroupSectionTranslation
import RequestProject.Vasiu.WeierstrassCubicFieldPointAddition
import RequestProject.Vasiu.DominantFunctionFieldNaturality

/-! Genuine finite trace coordinates in the original
projective cubic's function field. No target equation, algebraicity or generic
map is a premise. A finite family is enough to define sums; subgroup invariance
and analytic specialization are separate subsequent theorems. -/
noncomputable section
universe u v
open CategoryTheory AlgebraicGeometry NeronModelInfra
open scoped BigOperators
namespace VasiuICM.WeierstrassCubic
open RationalExtension
variable {K : Type u} [Field K] (W : WeierstrassCurve K) [W.IsElliptic]
local instance finiteTranslationTraceSourceIntegral : IsIntegral (projectiveScheme W) := projectiveScheme_isIntegral W

local instance finiteTranslationTraceAffineDomain : IsDomain (AffineCoordinateRing W) :=
  inferInstanceAs (IsDomain W.toAffine.CoordinateRing)

local instance finiteTranslationTraceAffineReduced : _root_.IsReduced (AffineCoordinateRing W) := by
  apply (affine_isReduced_iff (CommRingCat.of (AffineCoordinateRing W))).mp
  exact isReduced_of_isOpenImmersion (affineChartInclusion W)

/-- Native right translation by the actual projective section of P. -/
def affinePointTranslationIso (P : W.toAffine.Point) :
    projectiveScheme W ≅ projectiveScheme W :=
  (projectiveCommGroupScheme W).sectionTranslationIso (affinePointToSection W P)

@[reassoc] theorem affinePointTranslationIso_over (P : W.toAffine.Point) :
    (affinePointTranslationIso W P).hom ≫ structureMorphism W = structureMorphism W :=
  (projectiveCommGroupScheme W).sectionTranslationIso_over (affinePointToSection W P)

/-- Exact native translation on original field-valued points. -/
theorem affinePointTranslationIso_on_point [DecidableEq K]
    (P Q : W.toAffine.Point) :
    (affinePointToSection W Q).val ≫ (affinePointTranslationIso W P).hom =
      (affinePointToSection W (Q + P)).val := by
  let psec : SchemeHomOver (𝟙 (Spec (CommRingCat.of K)))
      (projectiveCommGroupScheme W).hom := affinePointToSection W P
  let qsec : SchemeHomOver (𝟙 (Spec (CommRingCat.of K)))
      (projectiveCommGroupScheme W).hom := affinePointToSection W Q
  have ht := (projectiveCommGroupScheme W).sectionTranslationIso_on_section psec qsec
  exact ht.trans (congrArg Subtype.val (affinePointToSection_add W Q P))

/-- Typed original generic-point map; this is only an elaboration boundary. -/
def nativeTraceGenericPointMap :
    Spec (projectiveScheme W).functionField ⟶ projectiveScheme W :=
  (projectiveScheme W).fromSpecStalk (_root_.genericPoint (projectiveScheme W))

/-- Actual contravariant generic-stalk map of native translation. -/
def affinePointTranslationPullback (P : W.toAffine.Point) :
    (projectiveScheme W).functionField →+* (projectiveScheme W).functionField :=
  (dominantFunctionFieldMap (affinePointTranslationIso W P).hom).hom

/-- These are rational functions, not assumed meromorphic functions/algebraic lifts. -/
def translatedAffineEvaluation (P : W.toAffine.Point) :
    AffineCoordinateRing W →+* (projectiveScheme W).functionField :=
  (affinePointTranslationPullback W P).comp (nativeGenericAffineEvaluation W)

def translatedAffineX (P : W.toAffine.Point) : (projectiveScheme W).functionField :=
  translatedAffineEvaluation W P (affineX W)
def translatedAffineY (P : W.toAffine.Point) : (projectiveScheme W).functionField :=
  translatedAffineEvaluation W P (affineY W)

/-- The exact generic-point square, fixing translation direction. -/
theorem translatedAffineEvaluation_spec (P : W.toAffine.Point) :
    Spec.map (CommRingCat.ofHom (translatedAffineEvaluation W P)) ≫
      affineChartInclusion W =
    nativeTraceGenericPointMap W ≫ (affinePointTranslationIso W P).hom := by
  change Spec.map (CommRingCat.ofHom
    ((dominantFunctionFieldMap (affinePointTranslationIso W P).hom).hom.comp
      (nativeGenericAffineEvaluation W))) ≫ _ = _
  rw [CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc]
  change Spec.map (dominantFunctionFieldMap (affinePointTranslationIso W P).hom) ≫
    (Spec.map (CommRingCat.ofHom
      (genericAffineOpenEvaluation (affineChartInclusion W))) ≫ affineChartInclusion W) = _
  rw [genericAffineOpenEvaluation_spec, genericPointLiftToNonemptyOpen_fac]
  exact dominantFunctionFieldMap_spec (affinePointTranslationIso W P).hom

/-- The scalar embedding is induced by the original structural morphism. -/
def nativeFunctionFieldConstant : K →+* (projectiveScheme W).functionField :=
  (Spec.preimage (nativeTraceGenericPointMap W ≫ structureMorphism W)).hom

theorem affinePointTranslationPullback_constant (P : W.toAffine.Point) (a : K) :
    affinePointTranslationPullback W P (nativeFunctionFieldConstant W a) =
      nativeFunctionFieldConstant W a := by
  exact congrArg (fun f : CommRingCat.of K ⟶ (projectiveScheme W).functionField => f.hom a)
    (dominantFunctionFieldMap_base_comp (affinePointTranslationIso W P).hom K
      (structureMorphism W) (structureMorphism W) (affinePointTranslationIso_over W P))

/-- Totalized point x, with zero at infinity only for normalization constants.
This is NOT an assertion that the rational x coordinate is regular at infinity. -/
def affinePointXOrZero : W.toAffine.Point → K
  | .zero => 0
  | @WeierstrassCurve.Affine.Point.some _ _ _ x _ _ => x

variable {ι : Type v} [Fintype ι] (P : ι → W.toAffine.Point)
def finiteTranslationTraceX : (projectiveScheme W).functionField :=
  ∑ i, translatedAffineX W (P i)
def finiteTranslationTraceY : (projectiveScheme W).functionField :=
  ∑ i, translatedAffineY W (P i)
/-- Velu/period-trace normalization. For a family enumerating a finite subgroup
including zero once this subtracts precisely the nonzero kernel x constants. -/
def finiteNormalizedTranslationTraceX : (projectiveScheme W).functionField :=
  finiteTranslationTraceX W P -
    nativeFunctionFieldConstant W (∑ i, affinePointXOrZero W (P i))

theorem finiteNormalizedTranslationTraceX_readback :
    finiteNormalizedTranslationTraceX W P =
      ∑ i, (translatedAffineX W (P i) -
        nativeFunctionFieldConstant W (affinePointXOrZero W (P i))) := by
  simp only [finiteNormalizedTranslationTraceX, finiteTranslationTraceX,
    map_sum, Finset.sum_sub_distrib]

end VasiuICM.WeierstrassCubic
#print axioms VasiuICM.WeierstrassCubic.translatedAffineEvaluation_spec
#print axioms VasiuICM.WeierstrassCubic.affinePointTranslationPullback_constant
#print axioms VasiuICM.WeierstrassCubic.finiteNormalizedTranslationTraceX_readback
