import RequestProject.Vasiu.OriginalCompatibleKernelLimitMaps

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Actual base-preserving automorphisms of the literal affine limit from the
literal compatible residual kernel group. Inversion converts the proved right
marking action into the native Aut multiplication convention. This group is
NOT asserted to be the full prime-to-p adelic group. -/
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace VasiuICM.StandardModularUniversalProjectiveCurve
variable (R : Type) [CommRing R]

def originalCompatibleKernelLimitAut (c : OriginalCompatibleThreeKernelGroup R) :
    Aut (Over.mk (originalPrescribedDrinfeldLimitBase R)) :=
  Aut.of {
    hom := Over.homMk (originalCompatibleKernelLimitMap R c⁻¹)
      (originalCompatibleKernelLimitMap_over R c⁻¹)
    inv := Over.homMk (originalCompatibleKernelLimitMap R c)
      (originalCompatibleKernelLimitMap_over R c)
    hom_inv_id := by
      apply Over.OverMorphism.ext
      change originalCompatibleKernelLimitMap R c⁻¹ ≫ originalCompatibleKernelLimitMap R c = 𝟙 _
      rw [originalCompatibleKernelLimitMap_mul,inv_mul_cancel,originalCompatibleKernelLimitMap_one]
    inv_hom_id := by
      apply Over.OverMorphism.ext
      change originalCompatibleKernelLimitMap R c ≫ originalCompatibleKernelLimitMap R c⁻¹ = 𝟙 _
      rw [originalCompatibleKernelLimitMap_mul,mul_inv_cancel,originalCompatibleKernelLimitMap_one] }

def originalCompatibleKernelLimitAction :
    OriginalCompatibleThreeKernelGroup R →* Aut (Over.mk (originalPrescribedDrinfeldLimitBase R)) where
  toFun := originalCompatibleKernelLimitAut R
  map_one' := by
    apply Aut.ext
    apply Iso.ext
    apply Over.OverMorphism.ext
    change originalCompatibleKernelLimitMap R (1 : OriginalCompatibleThreeKernelGroup R)⁻¹ = 𝟙 _
    rw [inv_one,originalCompatibleKernelLimitMap_one]
  map_mul' c d := by
    apply Aut.ext
    apply Iso.ext
    apply Over.OverMorphism.ext
    change originalCompatibleKernelLimitMap R (c*d)⁻¹ =
      originalCompatibleKernelLimitMap R d⁻¹ ≫ originalCompatibleKernelLimitMap R c⁻¹
    rw [mul_inv_rev,originalCompatibleKernelLimitMap_mul]

@[reassoc] theorem originalCompatibleKernelLimitAction_projection
    (c : OriginalCompatibleThreeKernelGroup R) (i : ThreeDivisibleUnitDrinfeldLevel R) :
    (originalCompatibleKernelLimitAction R c).asIso.hom.left ≫
        originalPrescribedDrinfeldLimitProjection R i =
      originalPrescribedDrinfeldLimitProjection R i ≫ originalCompatibleKernelStageMap R c⁻¹ i :=
  originalCompatibleKernelLimitMap_projection R c⁻¹ i

@[reassoc] theorem originalCompatibleKernelLimitAction_over
    (c : OriginalCompatibleThreeKernelGroup R) :
    (originalCompatibleKernelLimitAction R c).asIso.hom.left ≫
        originalPrescribedDrinfeldLimitBase R = originalPrescribedDrinfeldLimitBase R :=
  originalCompatibleKernelLimitMap_over R c⁻¹

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalCompatibleKernelLimitAction
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalCompatibleKernelLimitAction_projection
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalCompatibleKernelLimitAction_over
