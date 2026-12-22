import RequestProject.Vasiu.OriginalCyclicSwapFiniteRelation

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! The actual cyclic outgoing map is an isomorphism of the SAME original
limit. Its inverse is the actual S-conjugate outgoing map, proved from the
complementary finite quotient square. No full adelic action is asserted. -/
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree
variable (R : Type) [CommRing R] [IsNoetherianRing R]
  (d : ℕ) (hd : 2 ≤ d) (hu : IsUnit (d : CoordinateRing R))

def originalCyclicOutgoingLimitIso :
    originalPrescribedDrinfeldLimitScheme R ≅ originalPrescribedDrinfeldLimitScheme R :=
  originalCyclicOutgoingLimitIsoOfFiniteRelation R d hd hu
    (originalCyclicSwapFiniteRelation_produced R d hd hu)

@[simp] theorem originalCyclicOutgoingLimitIso_hom :
    (originalCyclicOutgoingLimitIso R d hd hu).hom = originalCyclicOutgoingLimitMap R d hd hu := rfl

@[simp] theorem originalCyclicOutgoingLimitIso_inv :
    (originalCyclicOutgoingLimitIso R d hd hu).inv =
      originalPrescribedSwapLimitMap R ≫ originalCyclicOutgoingLimitMap R d hd hu ≫
        originalPrescribedSwapLimitMap R := rfl

def originalCyclicOutgoingLimitOverIso :
    Over.mk (originalPrescribedDrinfeldLimitBase R ≫
      Spec.map (CommRingCat.ofHom (algebraMap R (CoordinateRing R)))) ≅
    Over.mk (originalPrescribedDrinfeldLimitBase R ≫
      Spec.map (CommRingCat.ofHom (algebraMap R (CoordinateRing R)))) :=
  Over.isoMk (originalCyclicOutgoingLimitIso R d hd hu)
    (originalCyclicOutgoingLimitMap_ground R d hd hu)

theorem originalCyclicOutgoingLimitMap_inverse :
    originalCyclicOutgoingLimitMap R d hd hu ≫
      (originalPrescribedSwapLimitMap R ≫ originalCyclicOutgoingLimitMap R d hd hu ≫
        originalPrescribedSwapLimitMap R) = 𝟙 _ :=
  (originalCyclicOutgoingLimitIso R d hd hu).hom_inv_id

theorem originalCyclicOutgoingLimitMap_inverse_reverse :
    (originalPrescribedSwapLimitMap R ≫ originalCyclicOutgoingLimitMap R d hd hu ≫
      originalPrescribedSwapLimitMap R) ≫ originalCyclicOutgoingLimitMap R d hd hu = 𝟙 _ :=
  (originalCyclicOutgoingLimitIso R d hd hu).inv_hom_id

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalCyclicOutgoingLimitIso
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalCyclicOutgoingLimitOverIso
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalCyclicOutgoingLimitMap_inverse
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalCyclicOutgoingLimitMap_inverse_reverse
