import RequestProject.Vasiu.NativeCubicFiniteTranslationTrace

/-! Restrict native translations to their genuine
regular affine locus. The range condition only says the chosen open avoids
poles; no coordinate/period comparison is assumed. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM.WeierstrassCubic
open RationalExtension
variable {K : Type u} [Field K] (W : WeierstrassCurve K) [W.IsElliptic]
local instance traceRegularOpenSourceIntegral : IsIntegral (projectiveScheme W) :=
  projectiveScheme_isIntegral W
variable {A : Type u} [CommRing A] [_root_.IsReduced A]
  (j : Spec (CommRingCat.of A) ⟶ projectiveScheme W) [IsOpenImmersion j]
  [Nonempty (Spec (CommRingCat.of A))]
  (P : W.toAffine.Point)
  (hregular : Set.range (j ≫ (affinePointTranslationIso W P).hom) ⊆
    Set.range (affineChartInclusion W))

/-- The actual affine chart lift of translation restricted to the chosen open. -/
def traceRegularOpenChartMap :
    Spec (CommRingCat.of A) ⟶ Spec (CommRingCat.of (AffineCoordinateRing W)) :=
  IsOpenImmersion.lift (affineChartInclusion W)
    (j ≫ (affinePointTranslationIso W P).hom) hregular

@[reassoc] theorem traceRegularOpenChartMap_fac :
    traceRegularOpenChartMap W j P hregular ≫ affineChartInclusion W =
      j ≫ (affinePointTranslationIso W P).hom :=
  IsOpenImmersion.lift_fac _ _ _

def traceRegularOpenCoordinateMap : AffineCoordinateRing W →+* A :=
  (Spec.preimage (traceRegularOpenChartMap W j P hregular)).hom

/-- These local functions map to the previously defined ORIGINAL rational functions. -/
theorem traceRegularOpenCoordinateMap_generic :
    (genericAffineOpenEvaluation j).comp (traceRegularOpenCoordinateMap W j P hregular) =
      translatedAffineEvaluation W P := by
  apply (congrArg CommRingCat.Hom.hom)
    (show CommRingCat.ofHom ((genericAffineOpenEvaluation j).comp
        (traceRegularOpenCoordinateMap W j P hregular)) =
      CommRingCat.ofHom (translatedAffineEvaluation W P) from ?_)
  apply Spec.map_injective
  apply (cancel_mono (affineChartInclusion W)).mp
  rw [CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc]
  change Spec.map (CommRingCat.ofHom (genericAffineOpenEvaluation j)) ≫
    (Spec.map (Spec.preimage (traceRegularOpenChartMap W j P hregular)) ≫
      affineChartInclusion W) = _
  rw [Spec.map_preimage, traceRegularOpenChartMap_fac, ← Category.assoc,
    genericAffineOpenEvaluation_spec, genericPointLiftToNonemptyOpen_fac,
    translatedAffineEvaluation_spec]
  rfl

/-- At any actual affine-valued point of the open, the two translated coordinates
are recovered from the literal translated point section. Its translation square
is proved elsewhere by affinePointTranslationIso_on_point and point classification. -/
theorem traceRegularOpenCoordinateMap_at_point
    (a : A →+* K) {x y : K} (h : W.toAffine.Nonsingular x y)
    (hpoint : Spec.map (CommRingCat.ofHom a) ≫ j ≫
      (affinePointTranslationIso W P).hom =
        (affinePointToSection W (.some _ _ h)).val) :
    a (traceRegularOpenCoordinateMap W j P hregular (affineX W)) = x ∧
    a (traceRegularOpenCoordinateMap W j P hregular (affineY W)) = y := by
  have he : a.comp (traceRegularOpenCoordinateMap W j P hregular) =
      (affineEquationAlgHom W h.1).toRingHom := by
    have hm : CommRingCat.ofHom (a.comp (traceRegularOpenCoordinateMap W j P hregular)) =
        CommRingCat.ofHom (affineEquationAlgHom W h.1).toRingHom := by
      apply Spec.map_injective
      apply (cancel_mono (affineChartInclusion W)).mp
      rw [CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc]
      change Spec.map (CommRingCat.ofHom a) ≫
        (Spec.map (Spec.preimage (traceRegularOpenChartMap W j P hregular)) ≫
          affineChartInclusion W) = _
      rw [Spec.map_preimage, traceRegularOpenChartMap_fac]
      exact hpoint
    exact congrArg CommRingCat.Hom.hom hm
  constructor
  · have hx := RingHom.congr_fun he (affineX W)
    change a (traceRegularOpenCoordinateMap W j P hregular (affineX W)) =
      affineEquationAlgHom W h.1 (affineX W) at hx
    exact hx.trans (affineEquationAlgHom_X W h.1)
  · have hy := RingHom.congr_fun he (affineY W)
    change a (traceRegularOpenCoordinateMap W j P hregular (affineY W)) =
      affineEquationAlgHom W h.1 (affineY W) at hy
    exact hy.trans (affineEquationAlgHom_Y W h.1)

include hregular in
/-- Actual points of this regular open cannot translate to infinity. This
supplies the analytic non-pole condition, rather than assuming a dense locus. -/
theorem traceRegularOpen_translatedPoint_ne_zero [DecidableEq K]
    (a : A →+* K) (Q : W.toAffine.Point)
    (hQ : Spec.map (CommRingCat.ofHom a) ≫ j = (affinePointToSection W Q).val) :
    Q + P ≠ 0 := by
  intro hzero
  have ht : (Spec.map (CommRingCat.ofHom a) ≫ traceRegularOpenChartMap W j P hregular) ≫
      affineChartInclusion W = yOriginSection W := by
    rw [Category.assoc, traceRegularOpenChartMap_fac, ← Category.assoc, hQ,
      affinePointTranslationIso_on_point, hzero, affinePointToSection_zero]
  letI := isEmpty_of_origin_eq_affine W (𝟙 _)
    (Spec.map (CommRingCat.ofHom a) ≫ traceRegularOpenChartMap W j P hregular)
    (by simpa only [Category.id_comp] using! ht.symm)
  exact isEmptyElim (Classical.choice
    (inferInstance : Nonempty (Spec (CommRingCat.of K))))

end VasiuICM.WeierstrassCubic
#print axioms VasiuICM.WeierstrassCubic.traceRegularOpenCoordinateMap_generic
#print axioms VasiuICM.WeierstrassCubic.traceRegularOpenCoordinateMap_at_point

#print axioms VasiuICM.WeierstrassCubic.traceRegularOpen_translatedPoint_ne_zero
