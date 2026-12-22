import RequestProject.Vasiu.OriginalCyclicComplementaryStageData

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! The proved complementary comparison specialized to the SAME original
finite-stage native curve and actual upper marking. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open WeierstrassCubic
variable (R : Type) [CommRing R] [IsNoetherianRing R]
  {j : UnitDrinfeldLevel R} (D : OriginalPrescribedDrinfeldAlgebra R j)
local instance originalComplementaryNativeNoetherian : IsNoetherianRing D.carrier :=
  originalPrescribedDrinfeldAlgebra_isNoetherian R D
local instance originalComplementaryNativeGround : Algebra R D.carrier := outgoingSourceGroundAlgebra R D
variable (d N : ℕ) [NeZero d] [NeZero N] (hd : 2 ≤ d) (hj : j.val=d*(3*(d*N)))

def originalComplementaryStageNativeIso :=
  cyclicComplementaryComparisonIso R (originalStageNativeCurve R D) d N hd
    (originalStageNative_cyclicUpper_isUnit R D d (d*N) hj)
    (originalStageNativeFirst R D) (originalStageNativeSecond R D)
    (originalStageNative_cyclicUpper_basis R D d (d*N) hj)

theorem originalComplementaryStageNativeIso_pointed :
    (originalComplementaryStageNativeIso R D d N hd hj).hom ≫
        (projectiveCommGroupScheme (originalStageNativeCurve R D)).hom =
      (originalComplementaryStageFinalFamily R D d N hd hj).family.hom ∧
    (originalComplementaryStageFinalFamily R D d N hd hj).family.one ≫
        (originalComplementaryStageNativeIso R D d N hd hj).hom =
      (projectiveCommGroupScheme (originalStageNativeCurve R D)).one :=
  cyclicComplementaryComparisonIso_pointed R (originalStageNativeCurve R D) d N hd
    (originalStageNative_cyclicUpper_isUnit R D d (d*N) hj)
    (originalStageNativeFirst R D) (originalStageNativeSecond R D)
    (originalStageNative_cyclicUpper_basis R D d (d*N) hj)

theorem originalComplementaryStageNativeIso_higher_first :
    (originalComplementaryStageHigherFirst R D d N hd hj).val ≫
      (originalComplementaryStageNativeIso R D d N hd hj).hom =
    ((projectiveCommGroupScheme (originalStageNativeCurve R D)).toAnthropicRelativeGroupLaw.nsmul
      (𝟙 _) (d*d) (originalStageNativeFirst R D)).val :=
  cyclicComplementaryComparisonIso_higher_first R (originalStageNativeCurve R D) d N hd
    (originalStageNative_cyclicUpper_isUnit R D d (d*N) hj)
    (originalStageNativeFirst R D) (originalStageNativeSecond R D)
    (originalStageNative_cyclicUpper_basis R D d (d*N) hj)

theorem originalComplementaryStageNativeIso_higher_second :
    (originalComplementaryStageHigherSecond R D d N hd hj).val ≫
      (originalComplementaryStageNativeIso R D d N hd hj).hom =
    ((projectiveCommGroupScheme (originalStageNativeCurve R D)).toAnthropicRelativeGroupLaw.nsmul
      (𝟙 _) (d*d) (originalStageNativeSecond R D)).val :=
  cyclicComplementaryComparisonIso_higher_second R (originalStageNativeCurve R D) d N hd
    (originalStageNative_cyclicUpper_isUnit R D d (d*N) hj)
    (originalStageNativeFirst R D) (originalStageNativeSecond R D)
    (originalStageNative_cyclicUpper_basis R D d (d*N) hj)

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalComplementaryStageNativeIso_pointed
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalComplementaryStageNativeIso_higher_first
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalComplementaryStageNativeIso_higher_second
