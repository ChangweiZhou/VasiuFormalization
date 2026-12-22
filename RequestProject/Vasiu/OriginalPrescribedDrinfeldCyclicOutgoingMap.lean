import RequestProject.Vasiu.OriginalPrescribedDrinfeldCyclicOutgoingPoint

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! A chosen morphism from the actual outgoing-point producer, with its literal
new coefficient map, generator readbacks, and original-ground square. No old
coefficient-linearity or compatibility between different source stages is asserted. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree WeierstrassCubic
variable (R : Type) [CommRing R] [IsNoetherianRing R]
variable {i j : UnitDrinfeldLevel R}
variable (D : OriginalPrescribedDrinfeldAlgebra R j)
local instance outgoingSourceNoetherian : IsNoetherianRing D.carrier :=
  originalPrescribedDrinfeldAlgebra_isNoetherian R D
local instance outgoingSourceGroundAlgebra : Algebra R D.carrier :=
  ((algebraMap (CoordinateRing R) D.carrier).comp (algebraMap R (CoordinateRing R))).toAlgebra
variable (d N : ℕ) [NeZero d] [NeZero N] (hd : 2 ≤ d)
variable (hj : j.val = d*(3*N))

def originalCyclicOutgoingFamily : OriginalMarkedFamily D.carrier :=
  nativeCyclicHigherMarkedFamily (originalStageNativeCurve R D) d N hd
    (originalStageNative_cyclicUpper_isUnit R D d N hj)
    (originalStageNativeFirst R D) (originalStageNativeSecond R D)
    (originalStageNative_cyclicUpper_basis R D d N hj)

def originalCyclicOutgoingFirst :
    SchemeHomOver (𝟙 (Spec (.of D.carrier))) (originalCyclicOutgoingFamily R D d N hd hj).family.hom :=
  nativeCyclicHigherMarkedFirst (originalStageNativeCurve R D) d N hd
    (originalStageNative_cyclicUpper_isUnit R D d N hj)
    (originalStageNativeFirst R D) (originalStageNativeSecond R D)
    (originalStageNative_cyclicUpper_basis R D d N hj)

def originalCyclicOutgoingSecond :
    SchemeHomOver (𝟙 (Spec (.of D.carrier))) (originalCyclicOutgoingFamily R D d N hd hj).family.hom :=
  nativeCyclicHigherMarkedSecond (originalStageNativeCurve R D) d N hd
    (originalStageNative_cyclicUpper_isUnit R D d N hj)
    (originalStageNativeFirst R D) (originalStageNativeSecond R D)
    (originalStageNative_cyclicUpper_basis R D d N hj)

def originalCyclicOutgoingCoefficientMap : CoordinateRing R →ₐ[R] D.carrier :=
  OriginalMarkedFamily.classifierAlgHom R (originalCyclicOutgoingFamily R D d N hd hj)

variable (E : OriginalPrescribedDrinfeldAlgebra R i) (hi : i.val = 3*N)

def originalCyclicOutgoingMap : Spec (.of D.carrier) ⟶ Spec (.of E.carrier) :=
  (originalPrescribedDrinfeld_exists_cyclicOutgoingPoint R D E d N hd hj hi).choose

theorem originalCyclicOutgoingMap_spec :
    originalCyclicOutgoingMap R D d N hd hj E hi ≫ E.baseMap =
      Spec.map (CommRingCat.ofHom (originalCyclicOutgoingCoefficientMap R D d N hd hj).toRingHom) ∧
    originalCyclicOutgoingMap R D d N hd hj E hi ≫ E.first.val =
      (OriginalMarkedFamily.classifierProjectedSection R (originalCyclicOutgoingFamily R D d N hd hj)
        (originalCyclicOutgoingFirst R D d N hd hj)).val ∧
    originalCyclicOutgoingMap R D d N hd hj E hi ≫ E.second.val =
      (OriginalMarkedFamily.classifierProjectedSection R (originalCyclicOutgoingFamily R D d N hd hj)
        (originalCyclicOutgoingSecond R D d N hd hj)).val :=
  (originalPrescribedDrinfeld_exists_cyclicOutgoingPoint R D E d N hd hj hi).choose_spec

theorem originalCyclicOutgoingMap_ground :
    originalCyclicOutgoingMap R D d N hd hj E hi ≫ E.baseMap ≫
      Spec.map (CommRingCat.ofHom (algebraMap R (CoordinateRing R))) =
    D.baseMap ≫ Spec.map (CommRingCat.ofHom (algebraMap R (CoordinateRing R))) := by
  rw [← Category.assoc,(originalCyclicOutgoingMap_spec R D d N hd hj E hi).1,
    D.baseMap_eq_spec,← Spec.map_comp,← Spec.map_comp]
  congr 1
  ext r
  exact (originalCyclicOutgoingCoefficientMap R D d N hd hj).commutes r

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalCyclicOutgoingMap_spec
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalCyclicOutgoingMap_ground
