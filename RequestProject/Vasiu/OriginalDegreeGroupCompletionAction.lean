import RequestProject.Vasiu.CommutingImageGroupCompletion
import RequestProject.Vasiu.OriginalPositiveDegreeLimitAction

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Action of the honest group completion of actual positive invertible
degrees on the SAME original limit over the original ground. This is not an
identification with rational units or a presentation of the full adelic group. -/
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree
variable (R : Type) [CommRing R] [IsNoetherianRing R]

abbrev OriginalDegreeGroup := Algebra.GrothendieckGroup (originalInvertiblePositiveDegrees R)

def originalDegreeGroupAction : OriginalDegreeGroup R →*
    Aut (Over.mk (originalPrescribedDrinfeldLimitBase R ≫
      Spec.map (CommRingCat.ofHom (algebraMap R (CoordinateRing R))))) :=
  commutingImageGroupCompletionLift (originalPositiveDegreeLimitAction R)

@[simp] theorem originalDegreeGroupAction_of (a : originalInvertiblePositiveDegrees R) :
    originalDegreeGroupAction R (Algebra.GrothendieckGroup.of a) =
      originalPositiveDegreeLimitAction R a :=
  commutingImageGroupCompletionLift_of (originalPositiveDegreeLimitAction R) a

theorem originalDegreeGroupAction_fraction (a b : originalInvertiblePositiveDegrees R) :
    originalDegreeGroupAction R (Algebra.GrothendieckGroup.of a / Algebra.GrothendieckGroup.of b) =
      originalPositiveDegreeLimitAction R a / originalPositiveDegreeLimitAction R b :=
  commutingImageGroupCompletionLift_fraction (originalPositiveDegreeLimitAction R) a b

theorem originalDegreeGroupAction_of_hom (a : originalInvertiblePositiveDegrees R) :
    (originalDegreeGroupAction R (Algebra.GrothendieckGroup.of a)).asIso.hom.left =
      originalPositiveDegreeLimitMap R a := by
  rw [originalDegreeGroupAction_of, originalPositiveDegreeLimitAction_hom]

theorem originalDegreeGroupAction_of_inverse (a : originalInvertiblePositiveDegrees R) :
    (originalDegreeGroupAction R ((Algebra.GrothendieckGroup.of a)⁻¹)).asIso.hom.left =
      originalPrescribedSwapLimitMap R ≫ originalPositiveDegreeLimitMap R a ≫
        originalPrescribedSwapLimitMap R := by
  rw [map_inv,originalDegreeGroupAction_of]
  exact originalPositiveDegreeLimitAction_inverse R a

theorem originalDegreeGroupAction_ground (g : OriginalDegreeGroup R) :
    (originalDegreeGroupAction R g).asIso.hom.left ≫
      (originalPrescribedDrinfeldLimitBase R ≫
        Spec.map (CommRingCat.ofHom (algebraMap R (CoordinateRing R)))) =
      originalPrescribedDrinfeldLimitBase R ≫
        Spec.map (CommRingCat.ofHom (algebraMap R (CoordinateRing R))) :=
  (originalDegreeGroupAction R g).asIso.hom.w

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalDegreeGroupAction
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalDegreeGroupAction_fraction
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalDegreeGroupAction_of_inverse
