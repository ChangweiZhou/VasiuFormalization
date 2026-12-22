import RequestProject.Vasiu.OriginalCyclicOutgoingLimitCone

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
variable (R : Type) [CommRing R] [IsNoetherianRing R]
variable (d : ℕ) (hd : 2 ≤ d) (hu : IsUnit (d : CoordinateRing R))

def originalCyclicOutgoingLimitMap :
    originalPrescribedDrinfeldLimitScheme R ⟶ originalPrescribedDrinfeldLimitScheme R :=
  (originalPrescribedDrinfeldLimitCone_isLimit R).lift (originalCyclicOutgoingLimitCone R d hd hu)

@[reassoc] theorem originalCyclicOutgoingLimitMap_projection (i : ThreeDivisibleUnitDrinfeldLevel R) :
    originalCyclicOutgoingLimitMap R d hd hu ≫ originalPrescribedDrinfeldLimitProjection R i =
      originalCyclicOutgoingLimitLeg R d hd hu i :=
  (originalPrescribedDrinfeldLimitCone_isLimit R).fac (originalCyclicOutgoingLimitCone R d hd hu) (op i)

theorem originalCyclicOutgoingLimitMap_unique
    (f : originalPrescribedDrinfeldLimitScheme R ⟶ originalPrescribedDrinfeldLimitScheme R)
    (hf : ∀ i, f ≫ originalPrescribedDrinfeldLimitProjection R i =
      originalCyclicOutgoingLimitLeg R d hd hu i) :
    f = originalCyclicOutgoingLimitMap R d hd hu := by
  apply (originalPrescribedDrinfeldLimitCone_isLimit R).hom_ext
  intro i
  change f ≫ originalPrescribedDrinfeldLimitProjection R i.unop =
    originalCyclicOutgoingLimitMap R d hd hu ≫ originalPrescribedDrinfeldLimitProjection R i.unop
  rw [hf,originalCyclicOutgoingLimitMap_projection]

theorem originalCyclicOutgoingLimitMap_ground :
    originalCyclicOutgoingLimitMap R d hd hu ≫ originalPrescribedDrinfeldLimitBase R ≫
      Spec.map (CommRingCat.ofHom (algebraMap R (CoordinateRing R))) =
    originalPrescribedDrinfeldLimitBase R ≫
      Spec.map (CommRingCat.ofHom (algebraMap R (CoordinateRing R))) := by
  let i := originalUnitDrinfeldLevelThree R
  let j := originalThreeLevelDegreeRaise R d hd hu i
  let ground := Spec.map (CommRingCat.ofHom (algebraMap R (CoordinateRing R)))
  calc
    _ = (originalCyclicOutgoingLimitMap R d hd hu ≫ originalPrescribedDrinfeldLimitProjection R i) ≫
        (originalPrescribedDrinfeldAlgebra R i.val i.property).baseMap ≫ ground := by
      simp only [i,ground,originalPrescribedDrinfeldLimitBase,Category.assoc]
    _ = originalCyclicOutgoingLimitLeg R d hd hu i ≫
        (originalPrescribedDrinfeldAlgebra R i.val i.property).baseMap ≫ ground := by
      rw [originalCyclicOutgoingLimitMap_projection]
    _ = originalPrescribedDrinfeldLimitProjection R j ≫
        ((originalPrescribedDrinfeldAlgebra R j.val j.property).baseMap ≫ ground) := by
      rw [originalCyclicOutgoingLimitLeg,Category.assoc,originalCyclicRaisedStageMap_ground]
    _ = _ := by rw [← Category.assoc,originalPrescribedDrinfeldLimitProjection_over]

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalCyclicOutgoingLimitMap_projection
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalCyclicOutgoingLimitMap_unique
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalCyclicOutgoingLimitMap_ground
