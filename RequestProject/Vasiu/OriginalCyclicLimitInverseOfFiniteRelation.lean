import RequestProject.Vasiu.OriginalCyclicSwapLimitCompositeProjection
import RequestProject.Vasiu.InvolutiveConjugateInverse

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! SAME-limit inverse receiver. The exact finite four-map relation is an
explicit prerequisite here until produced by complementary quotient geometry.
Only the original finite ground is Noetherian, never the affine-limit ring. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Limits Opposite
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree
variable (R : Type) [CommRing R] [IsNoetherianRing R]
  (d : ℕ) (hd : 2 ≤ d) (hu : IsUnit (d : CoordinateRing R))

 def OriginalCyclicSwapFiniteRelation : Prop :=
  ∀ i : ThreeDivisibleUnitDrinfeldLevel R,
    originalCyclicRaisedStageMap R d hd hu (originalThreeLevelDegreeRaise R d hd hu i) ≫
    originalStageSwapMap R (originalPrescribedDrinfeldAlgebra R
      (originalThreeLevelDegreeRaise R d hd hu i).val (originalThreeLevelDegreeRaise R d hd hu i).property) ≫
    originalCyclicRaisedStageMap R d hd hu i ≫
    originalStageSwapMap R (originalPrescribedDrinfeldAlgebra R i.val i.property) =
    originalPrescribedDrinfeldTransitionMap R
      (show i.val ≤ (originalThreeLevelDegreeRaise R d hd hu
        (originalThreeLevelDegreeRaise R d hd hu i)).val from
        le_trans (originalThreeLevel_le_degreeRaise R d hd hu i)
          (originalThreeLevel_le_degreeRaise R d hd hu (originalThreeLevelDegreeRaise R d hd hu i)))
      i.property (originalPrescribedDrinfeldAlgebra R i.val i.property)
      (originalPrescribedDrinfeldAlgebra R
        (originalThreeLevelDegreeRaise R d hd hu (originalThreeLevelDegreeRaise R d hd hu i)).val
        (originalThreeLevelDegreeRaise R d hd hu (originalThreeLevelDegreeRaise R d hd hu i)).property)

theorem originalCyclicSwapLimitComposite_eq_id
    (hfinite : OriginalCyclicSwapFiniteRelation R d hd hu) :
    originalCyclicOutgoingLimitMap R d hd hu ≫ originalPrescribedSwapLimitMap R ≫
      originalCyclicOutgoingLimitMap R d hd hu ≫ originalPrescribedSwapLimitMap R = 𝟙 _ := by
  apply (originalPrescribedDrinfeldLimitCone_isLimit R).hom_ext
  intro i
  change _ ≫ originalPrescribedDrinfeldLimitProjection R i.unop =
    (𝟙 _) ≫ originalPrescribedDrinfeldLimitProjection R i.unop
  rw [originalCyclicSwapLimitComposite_projection,hfinite i.unop,
    originalPrescribedDrinfeldLimitProjection_compat R
      (le_trans (originalThreeLevel_le_degreeRaise R d hd hu i.unop)
        (originalThreeLevel_le_degreeRaise R d hd hu (originalThreeLevelDegreeRaise R d hd hu i.unop))),
    Category.id_comp]

def originalCyclicOutgoingLimitIsoOfFiniteRelation
    (hfinite : OriginalCyclicSwapFiniteRelation R d hd hu) :
    originalPrescribedDrinfeldLimitScheme R ≅ originalPrescribedDrinfeldLimitScheme R :=
  involutiveConjugateInverseIso (originalPrescribedSwapLimitMap R)
    (originalCyclicOutgoingLimitMap R d hd hu) (originalPrescribedSwapLimitMap_involution R)
    (originalCyclicSwapLimitComposite_eq_id R d hd hu hfinite)

theorem originalCyclicOutgoingLimitIsoOfFiniteRelation_hom
    (hfinite : OriginalCyclicSwapFiniteRelation R d hd hu) :
    (originalCyclicOutgoingLimitIsoOfFiniteRelation R d hd hu hfinite).hom =
      originalCyclicOutgoingLimitMap R d hd hu := rfl

theorem originalCyclicOutgoingLimitIsoOfFiniteRelation_inv
    (hfinite : OriginalCyclicSwapFiniteRelation R d hd hu) :
    (originalCyclicOutgoingLimitIsoOfFiniteRelation R d hd hu hfinite).inv =
      originalPrescribedSwapLimitMap R ≫ originalCyclicOutgoingLimitMap R d hd hu ≫
        originalPrescribedSwapLimitMap R := rfl

theorem originalCyclicOutgoingLimitInverse_ground :
    (originalPrescribedSwapLimitMap R ≫ originalCyclicOutgoingLimitMap R d hd hu ≫
      originalPrescribedSwapLimitMap R) ≫ originalPrescribedDrinfeldLimitBase R ≫
      Spec.map (CommRingCat.ofHom (algebraMap R (CoordinateRing R))) =
    originalPrescribedDrinfeldLimitBase R ≫
      Spec.map (CommRingCat.ofHom (algebraMap R (CoordinateRing R))) :=
  involutiveConjugateInverse_over
    (originalPrescribedDrinfeldLimitBase R ≫ Spec.map (CommRingCat.ofHom (algebraMap R (CoordinateRing R))))
    (originalPrescribedSwapLimitMap R) (originalCyclicOutgoingLimitMap R d hd hu)
    (originalPrescribedSwapLimitMap_ground R) (originalCyclicOutgoingLimitMap_ground R d hd hu)

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalCyclicSwapLimitComposite_eq_id
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalCyclicOutgoingLimitIsoOfFiniteRelation
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalCyclicOutgoingLimitInverse_ground
