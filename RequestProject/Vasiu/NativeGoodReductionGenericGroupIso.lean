import RequestProject.Vasiu.NativeGoodReductionGenericFibreIso
import RequestProject.Vasiu.OriginalPointedGroupObjectIso

/-! Genuine native group comparison on the generic fibre of a good-reduction
model. Relative dimension is proved by base change, and the target retains
its independently constructed native cubic group operations. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM
open WeierstrassCubic
variable (R : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  {K : Type u} [Field K] [Algebra R K] [IsFractionRing R K]
  (W : WeierstrassCurve K) [WeierstrassCurve.IsMinimal R W]
  [WeierstrassCurve.HasGoodReduction R W]

include R in
theorem nativeGoodReduction_generic_isElliptic : W.IsElliptic := by
  letI := nativeGoodReduction_integralModel_isElliptic R W
  rw [← WeierstrassCurve.baseChange_integralModel_eq R W]
  -- Mathlib v4.31: `baseChange` is a plain definition; unfold to reach the `map` instance.
  first
    | infer_instance
    | (unfold WeierstrassCurve.baseChange; infer_instance)
    | exact (inferInstance :
        ((WeierstrassCurve.integralModel R W).map (algebraMap R K)).IsElliptic)

theorem nativeGoodReduction_generic_smoothOfRelativeDimension :
    SmoothOfRelativeDimension 1
      ((nativeGoodReductionAbelianModel R W).baseChange
        (Spec.map (CommRingCat.ofHom (algebraMap R K)))).hom := by
  letI := nativeGoodReduction_integralModel_isElliptic R W
  letI : MorphismProperty.IsStableUnderBaseChange (@SmoothOfRelativeDimension 1) :=
    smoothOfRelativeDimension_isStableUnderBaseChange 1
  change SmoothOfRelativeDimension 1
    (pullback.snd (structureMorphism (WeierstrassCurve.integralModel R W))
      (Spec.map (CommRingCat.ofHom (algebraMap R K))))
  exact MorphismProperty.pullback_snd (P := @SmoothOfRelativeDimension 1) _ _
    (projectiveScheme_structure_smoothOfRelativeDimension _)

def nativeGoodReductionGenericGroupIso :
    letI := nativeGoodReduction_generic_isElliptic R W
    Grp.mk (((nativeGoodReductionAbelianModel R W).baseChange
      (Spec.map (CommRingCat.ofHom (algebraMap R K)))).toCommGroupSchemeOver.overObj) ≅
      Grp.mk (projectiveCommGroupScheme W).overObj := by
  letI := nativeGoodReduction_generic_isElliptic R W
  letI := nativeGoodReduction_generic_smoothOfRelativeDimension R W
  letI : IsProper (structureMorphism W) := structureMorphism_isProper W
  letI : IsSeparated (projectiveCommGroupScheme W).hom := by
    change IsSeparated (structureMorphism W)
    infer_instance
  exact AbelianSchemeCore.pointedGroupObjectIso
    ((nativeGoodReductionAbelianModel R W).baseChange
      (Spec.map (CommRingCat.ofHom (algebraMap R K))))
    (projectiveCommGroupScheme W) (nativeGoodReductionGenericFibreIso R W)
    (nativeGoodReductionGenericFibreIso_over R W)
    (nativeGoodReductionGenericFibreIso_origin R W)

end VasiuICM
#print axioms VasiuICM.nativeGoodReduction_generic_isElliptic
#print axioms VasiuICM.nativeGoodReduction_generic_smoothOfRelativeDimension
#print axioms VasiuICM.nativeGoodReductionGenericGroupIso
