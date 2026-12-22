import RequestProject.Vasiu.OriginalPrescribedDrinfeldGeometricPoint
import RequestProject.Vasiu.SurjectiveOfAlgebraicClosedAffineSpecializations

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Surjectivity of the actual original-package prescribed lower-three cut
at every invertible level divisible by three. Derived from produced geometric
bases and original-package classification, not a nonempty-fibre assumption. -/
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree
variable (R : Type) [CommRing R]

theorem originalPrescribedDrinfeld_baseMap_surjective
    {i : UnitDrinfeldLevel R} (hthree : 3 ∣ i.val)
    (D : OriginalPrescribedDrinfeldAlgebra R i) : Surjective D.baseMap := by
  apply surjective_of_algClosed_affineSpecializations
  intro K hK hclosed hscalar
  exact exists_originalPrescribedDrinfeld_geometricPoint R K hthree D

theorem originalPrescribedDrinfeld_coefficientSpec_surjective
    {i : UnitDrinfeldLevel R} (hthree : 3 ∣ i.val)
    (D : OriginalPrescribedDrinfeldAlgebra R i) :
    Surjective (Spec.map (CommRingCat.ofHom (algebraMap (CoordinateRing R) D.carrier))) := by
  rw [← D.baseMap_eq_spec]
  exact originalPrescribedDrinfeld_baseMap_surjective R hthree D

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalPrescribedDrinfeld_baseMap_surjective
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalPrescribedDrinfeld_coefficientSpec_surjective
