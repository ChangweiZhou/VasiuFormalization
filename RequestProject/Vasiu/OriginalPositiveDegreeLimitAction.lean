import RequestProject.Vasiu.OriginalPositiveDegreeLimitMaps

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Actual multiplicative positive-degree automorphisms over the ORIGINAL
ground. Numeric commutativity accounts for native Aut multiplication order.
No identification with the full adelic group is asserted. -/
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree
variable (R : Type) [CommRing R] [IsNoetherianRing R]

def originalPositiveDegreeLimitIso (a : originalInvertiblePositiveDegrees R) :
    originalPrescribedDrinfeldLimitScheme R ≅ originalPrescribedDrinfeldLimitScheme R :=
  if h : a.val=1 then Iso.refl _ else
    originalCyclicOutgoingLimitIso R a.val (originalPositiveDegree_two_le R a h) a.property.2

@[simp] theorem originalPositiveDegreeLimitIso_hom (a : originalInvertiblePositiveDegrees R) :
    (originalPositiveDegreeLimitIso R a).hom = originalPositiveDegreeLimitMap R a := by
  by_cases h : a.val=1
  · simp only [originalPositiveDegreeLimitIso,originalPositiveDegreeLimitMap,h,dite_true,Iso.refl_hom]
  · simp only [originalPositiveDegreeLimitIso,originalPositiveDegreeLimitMap,h,dite_false,
      originalCyclicOutgoingLimitIso_hom]

theorem originalPositiveDegreeLimitIso_inv (a : originalInvertiblePositiveDegrees R) :
    (originalPositiveDegreeLimitIso R a).inv =
    originalPrescribedSwapLimitMap R ≫ originalPositiveDegreeLimitMap R a ≫
      originalPrescribedSwapLimitMap R := by
  by_cases h : a.val=1
  · simp only [originalPositiveDegreeLimitIso,originalPositiveDegreeLimitMap,h,dite_true,
      Iso.refl_inv,Category.id_comp,Category.comp_id,originalPrescribedSwapLimitMap_involution]
  · simp only [originalPositiveDegreeLimitIso,originalPositiveDegreeLimitMap,h,dite_false,
      originalCyclicOutgoingLimitIso_inv]

def originalPositiveDegreeLimitOverIso (a : originalInvertiblePositiveDegrees R) :
    Aut (Over.mk (originalPrescribedDrinfeldLimitBase R ≫
      Spec.map (CommRingCat.ofHom (algebraMap R (CoordinateRing R))))) :=
  Aut.of <| Over.isoMk
    (f := Over.mk (originalPrescribedDrinfeldLimitBase R ≫
      Spec.map (CommRingCat.ofHom (algebraMap R (CoordinateRing R)))))
    (g := Over.mk (originalPrescribedDrinfeldLimitBase R ≫
      Spec.map (CommRingCat.ofHom (algebraMap R (CoordinateRing R)))))
    (originalPositiveDegreeLimitIso R a) (by
    rw [originalPositiveDegreeLimitIso_hom]
    exact originalPositiveDegreeLimitMap_ground R a)

def originalPositiveDegreeLimitAction :
    originalInvertiblePositiveDegrees R →*
      Aut (Over.mk (originalPrescribedDrinfeldLimitBase R ≫
        Spec.map (CommRingCat.ofHom (algebraMap R (CoordinateRing R))))) where
  toFun := originalPositiveDegreeLimitOverIso R
  map_one' := by
    apply Aut.ext
    apply Iso.ext
    apply Over.OverMorphism.ext
    change (originalPositiveDegreeLimitIso R 1).hom = 𝟙 _
    rw [originalPositiveDegreeLimitIso_hom,originalPositiveDegreeLimitMap_one]
  map_mul' a b := by
    apply Aut.ext
    apply Iso.ext
    apply Over.OverMorphism.ext
    change (originalPositiveDegreeLimitIso R (a*b)).hom =
      (originalPositiveDegreeLimitIso R b).hom ≫ (originalPositiveDegreeLimitIso R a).hom
    simp only [originalPositiveDegreeLimitIso_hom]
    exact (congrArg (originalPositiveDegreeLimitMap R) (mul_comm a b)).trans
      (originalPositiveDegreeLimitMap_mul R b a)

@[simp] theorem originalPositiveDegreeLimitAction_hom (a : originalInvertiblePositiveDegrees R) :
    (originalPositiveDegreeLimitAction R a).asIso.hom.left = originalPositiveDegreeLimitMap R a :=
  originalPositiveDegreeLimitIso_hom R a

theorem originalPositiveDegreeLimitAction_inverse (a : originalInvertiblePositiveDegrees R) :
    ((originalPositiveDegreeLimitAction R a)⁻¹).asIso.hom.left =
    originalPrescribedSwapLimitMap R ≫ originalPositiveDegreeLimitMap R a ≫
      originalPrescribedSwapLimitMap R := originalPositiveDegreeLimitIso_inv R a

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalPositiveDegreeLimitAction
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalPositiveDegreeLimitAction_inverse
