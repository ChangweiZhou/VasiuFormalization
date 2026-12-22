import RequestProject.Vasiu.AwayOriginalFullArithmeticTower
import RequestProject.Vasiu.OriginalPrescribedLimitDVRPointUnique
import RequestProject.Vasiu.ModularPrimeBaseResidueCharacteristic

/-! Actual DVR-point extension for the SAME original full represented-action
arithmetic model. Importing both tower and DVR proof is intentional integration.
Units two and three are produced from p≥5 and the actual arithmetic algebra.
This is not arbitrary healthy-regular EP or a generic Shimura identification. -/
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace VasiuICM
open ModularCurveLiteralSemantics StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree
variable (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p)
variable (R K : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Field K] [Algebra R K] [IsFractionRing R K]
  [hOR : Algebra ((basePrime p hp).localRing) R]
  [Algebra ((basePrime p hp).localRing) K]
  [IsScalarTower ((basePrime p hp).localRing) R K]

include hp hp5 hOR in
theorem awayOriginalDVR_two_three_units : IsUnit (2:R) ∧ IsUnit (3:R) := by
  constructor
  · have h := (modularBase_natCast_isUnit p hp 2 (by omega) (by omega)).map
      (algebraMap ((basePrime p hp).localRing) R).toMonoidHom
    change IsUnit ((algebraMap ((basePrime p hp).localRing) R) (2 : (basePrime p hp).localRing)) at h
    simpa only [map_ofNat] using! h
  · have h := (modularBase_natCast_isUnit p hp 3 (by omega) (by omega)).map
      (algebraMap ((basePrime p hp).localRing) R).toMonoidHom
    change IsUnit ((algebraMap ((basePrime p hp).localRing) R) (3 : (basePrime p hp).localRing)) at h
    simpa only [map_ofNat] using! h

include hp5 in
/-- The structure morphism displayed here is literally the one defining
`awayOriginalLimitGroundAut` and hence `awayOriginalRepresentedLimitAction`.
No compact quotient or new full model replaces the original source. -/
theorem awayOriginalFull_existsUnique_DVR_extension
    (h : Spec (.of K) ⟶
      originalPrescribedDrinfeldLimitScheme ((basePrime p hp).localRing))
    (hground : h ≫
      (originalPrescribedDrinfeldLimitBase ((basePrime p hp).localRing) ≫
        Spec.map (CommRingCat.ofHom (algebraMap ((basePrime p hp).localRing)
          (CoordinateRing ((basePrime p hp).localRing))))) =
      Spec.map (CommRingCat.ofHom (algebraMap ((basePrime p hp).localRing) K))) :
    ∃! s : Spec (.of R) ⟶
      originalPrescribedDrinfeldLimitScheme ((basePrime p hp).localRing),
      Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ s = h ∧
      s ≫ (originalPrescribedDrinfeldLimitBase ((basePrime p hp).localRing) ≫
        Spec.map (CommRingCat.ofHom (algebraMap ((basePrime p hp).localRing)
          (CoordinateRing ((basePrime p hp).localRing))))) =
        Spec.map (CommRingCat.ofHom (algebraMap ((basePrime p hp).localRing) R)) := by
  have hunit := awayOriginalDVR_two_three_units p hp hp5 R
  have hg : (h ≫ originalPrescribedDrinfeldLimitBase ((basePrime p hp).localRing)) ≫
      Spec.map (CommRingCat.ofHom (algebraMap ((basePrime p hp).localRing)
        (CoordinateRing ((basePrime p hp).localRing)))) =
      Spec.map (CommRingCat.ofHom (algebraMap ((basePrime p hp).localRing) K)) := by
    simpa only [Category.assoc] using! hground
  simpa only [Category.assoc] using!
    originalPrescribedLimitPoint_existsUnique_DVR_extension
      ((basePrime p hp).localRing) R K hunit.1 hunit.2 h hg

end VasiuICM
#print axioms VasiuICM.awayOriginalDVR_two_three_units
#print axioms VasiuICM.awayOriginalFull_existsUnique_DVR_extension
