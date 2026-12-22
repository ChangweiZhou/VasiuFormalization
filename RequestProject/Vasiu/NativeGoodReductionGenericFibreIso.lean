import RequestProject.Vasiu.NativeGoodReductionAbelianModel
import RequestProject.Vasiu.NativeCubicBaseChangeOfCurveEq
import RequestProject.Vasiu.OriginalNativeCoefficientRestrictionSections

/-! Generic fibre of the actual native good-reduction model. The fraction
field K is explicit; the only curve identification is the native theorem
baseChange_integralModel_eq. No torsion-to-good-reduction claim is made. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM
open WeierstrassCubic
variable (R : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  {K : Type u} [Field K] [Algebra R K] [IsFractionRing R K]
  (W : WeierstrassCurve K) [WeierstrassCurve.IsMinimal R W]
  [WeierstrassCurve.HasGoodReduction R W]

def nativeGoodReductionGenericFibreIso :
    ((nativeGoodReductionAbelianModel R W).baseChange
      (Spec.map (CommRingCat.ofHom (algebraMap R K)))).carrier ≅
      projectiveScheme W :=
  nativeCubicBaseChangeOfCurveEq (WeierstrassCurve.integralModel R W)
    (algebraMap R K) W (WeierstrassCurve.baseChange_integralModel_eq R W)

@[reassoc] theorem nativeGoodReductionGenericFibreIso_over :
    (nativeGoodReductionGenericFibreIso R W).hom ≫ structureMorphism W =
      ((nativeGoodReductionAbelianModel R W).baseChange
        (Spec.map (CommRingCat.ofHom (algebraMap R K)))).hom :=
  nativeCubicBaseChangeOfCurveEq_over (WeierstrassCurve.integralModel R W)
    (algebraMap R K) W (WeierstrassCurve.baseChange_integralModel_eq R W)

theorem nativeGoodReductionGenericFibreIso_origin :
    ((nativeGoodReductionAbelianModel R W).baseChange
      (Spec.map (CommRingCat.ofHom (algebraMap R K)))).one ≫
      (nativeGoodReductionGenericFibreIso R W).hom = yOriginSection W := by
  rw [← AbelianSchemeCore.sectionBaseChangeLift_originalOne]
  exact nativeCubicBaseChangeOfCurveEq_origin (WeierstrassCurve.integralModel R W)
    (algebraMap R K) W (WeierstrassCurve.baseChange_integralModel_eq R W)

end VasiuICM
#print axioms VasiuICM.nativeGoodReductionGenericFibreIso
#print axioms VasiuICM.nativeGoodReductionGenericFibreIso_over
#print axioms VasiuICM.nativeGoodReductionGenericFibreIso_origin
