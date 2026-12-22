import RequestProject.Vasiu.OriginalPrescribedSwapLimitCone

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Actual endomorphism of the SAME original affine limit, preserving the
original ground. No old-coordinate linearity, inverse, or action law is claimed. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Limits Opposite
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree
variable (R : Type) [CommRing R]

def originalPrescribedSwapLimitMap :
    originalPrescribedDrinfeldLimitScheme R ⟶ originalPrescribedDrinfeldLimitScheme R :=
  (originalPrescribedDrinfeldLimitCone_isLimit R).lift (originalPrescribedSwapLimitCone R)

@[reassoc] theorem originalPrescribedSwapLimitMap_projection (i : ThreeDivisibleUnitDrinfeldLevel R) :
    originalPrescribedSwapLimitMap R ≫ originalPrescribedDrinfeldLimitProjection R i =
      originalPrescribedSwapLimitLeg R i :=
  (originalPrescribedDrinfeldLimitCone_isLimit R).fac (originalPrescribedSwapLimitCone R) (op i)

theorem originalPrescribedSwapLimitMap_unique
    (f : originalPrescribedDrinfeldLimitScheme R ⟶ originalPrescribedDrinfeldLimitScheme R)
    (hf : ∀ i, f ≫ originalPrescribedDrinfeldLimitProjection R i =
      originalPrescribedSwapLimitLeg R i) :
    f = originalPrescribedSwapLimitMap R := by
  apply (originalPrescribedDrinfeldLimitCone_isLimit R).hom_ext
  intro i
  change f ≫ originalPrescribedDrinfeldLimitProjection R i.unop =
    originalPrescribedSwapLimitMap R ≫ originalPrescribedDrinfeldLimitProjection R i.unop
  rw [hf,originalPrescribedSwapLimitMap_projection]

theorem originalPrescribedSwapLimitMap_ground :
    originalPrescribedSwapLimitMap R ≫ originalPrescribedDrinfeldLimitBase R ≫
      Spec.map (CommRingCat.ofHom (algebraMap R (CoordinateRing R))) =
    originalPrescribedDrinfeldLimitBase R ≫
      Spec.map (CommRingCat.ofHom (algebraMap R (CoordinateRing R))) := by
  let i := originalUnitDrinfeldLevelThree R
  let ground := Spec.map (CommRingCat.ofHom (algebraMap R (CoordinateRing R)))
  calc
    _ = (originalPrescribedSwapLimitMap R ≫ originalPrescribedDrinfeldLimitProjection R i) ≫
        (originalPrescribedDrinfeldAlgebra R i.val i.property).baseMap ≫ ground := by
      simp only [i,ground,originalPrescribedDrinfeldLimitBase,Category.assoc]
    _ = originalPrescribedSwapLimitLeg R i ≫
        (originalPrescribedDrinfeldAlgebra R i.val i.property).baseMap ≫ ground := by
      rw [originalPrescribedSwapLimitMap_projection]
    _ = originalPrescribedDrinfeldLimitProjection R i ≫
        ((originalPrescribedDrinfeldAlgebra R i.val i.property).baseMap ≫ ground) := by
      rw [originalPrescribedSwapLimitLeg,Category.assoc,originalStageSwapMap_ground]
    _ = _ := by rw [← Category.assoc,originalPrescribedDrinfeldLimitProjection_over]

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalPrescribedSwapLimitMap_projection
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalPrescribedSwapLimitMap_unique
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalPrescribedSwapLimitMap_ground
