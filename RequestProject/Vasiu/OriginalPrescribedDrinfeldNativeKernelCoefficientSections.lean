import RequestProject.Vasiu.OriginalPrescribedDrinfeldNativeKernelCoefficientTriangle
import RequestProject.Vasiu.OriginalPrescribedDrinfeldNativeSectionProjection
import RequestProject.Vasiu.NativeCubicCyclicCoefficientBasis
import RequestProject.Vasiu.NativeCubicCurveIdentityBasisTransport

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Literal coefficient transport under the original SAME-stage kernel action.
Cartesian projection determines the actual pulled-back native section. -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NeronModelInfra GoodReductionJacobian
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree WeierstrassCubic
variable (R : Type) [CommRing R]
  {i j : UnitDrinfeldLevel R} (hij : i ≤ j) (hthree : 3 ∣ i.val)
  (E : OriginalPrescribedDrinfeldAlgebra R j) (C : drinfeldReductionKernel hij)

local notation "τ" => AlgHom.toRingHom (originalReductionKernelRingMap R hij hthree E C)
local notation "hcurve" => originalStageNativeCurve_kernelReindex R hij hthree E C

def originalStageNativeKernelCoefficientSection
    (P : SchemeHomOver E.baseMap (universalAbelianScheme R).hom) :
    SchemeHomOver (𝟙 (Spec (CommRingCat.of E.carrier)))
      (projectiveCommGroupScheme (originalStageNativeCurve R E)).hom :=
  nativeCurveIdentitySectionEquiv ((originalStageNativeCurve R E).map τ)
    (originalStageNativeCurve R E) hcurve
    (cyclicCoefficientSection (originalStageNativeCurve R E) τ
      (originalStageNativeSection R E P))

theorem originalStageNativeKernelCoefficientSection_projection
    (P : SchemeHomOver E.baseMap (universalAbelianScheme R).hom) :
    (originalStageNativeKernelCoefficientSection R hij hthree E C P).val ≫
      originalStageNativeProjection R E =
    originalReductionKernelMap R hij hthree E C ≫ P.val := by
  change (nativeCurveIdentitySectionEquiv _ _ hcurve
    (cyclicCoefficientSection (originalStageNativeCurve R E) τ
      (originalStageNativeSection R E P))).val ≫ _ = _
  rw [nativeCurveIdentitySectionEquiv_val, Category.assoc,
    ← originalStageNativeKernelCoefficient_triangle, ← Category.assoc,
    cyclicCoefficientSection_coefficientMap, Category.assoc,
    originalStageNativeSection_projection, originalReductionKernelRingMap_spec]

theorem originalStageNativeKernelCoefficientSection_eq
    (P : SchemeHomOver E.baseMap (universalAbelianScheme R).hom) :
    originalStageNativeKernelCoefficientSection R hij hthree E C P =
      originalStageNativeSection R E (schemeHomOverComp
        (originalReductionKernelMap R hij hthree E C)
        (originalReductionKernelMap_over R hij hthree E C) P) := by
  apply Subtype.ext
  apply (projectiveCoefficient_isPullback (universalCurve R)
    (algebraMap (CoordinateRing R) E.carrier)).hom_ext
  · exact (originalStageNativeKernelCoefficientSection_projection R hij hthree E C P).trans
      ((schemeHomOverComp_coe
        (originalReductionKernelMap R hij hthree E C)
        (originalReductionKernelMap_over R hij hthree E C) P).symm.trans
        (originalStageNativeSection_projection R E _).symm)
  · exact (originalStageNativeKernelCoefficientSection R hij hthree E C P).property.trans
      (originalStageNativeSection R E (schemeHomOverComp
        (originalReductionKernelMap R hij hthree E C)
        (originalReductionKernelMap_over R hij hthree E C) P)).property.symm

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalStageNativeKernelCoefficientSection_projection
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalStageNativeKernelCoefficientSection_eq
