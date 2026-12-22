import RequestProject.Vasiu.OriginalPrescribedDrinfeldFiniteEtale
import RequestProject.Vasiu.OriginalPrescribedDrinfeldSurjective
import Mathlib.AlgebraicGeometry.Morphisms.Flat

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Native algebraic properties of the SAME produced prescribed coefficient
algebra. The scalar map is its existing `algebraMap`, not a chosen replacement.
This uses the produced finite étale and surjective scheme structure map. -/
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree
variable (R : Type) [CommRing R]
variable {i : UnitDrinfeldLevel R} (hthree : 3 ∣ i.val)
  (D : OriginalPrescribedDrinfeldAlgebra R i)

include hthree in
theorem originalPrescribedDrinfeldAlgebra_etale :
    Algebra.Etale (CoordinateRing R) D.carrier := by
  apply RingHom.etale_algebraMap.mp
  exact (HasRingHomProperty.Spec_iff (P := @Etale)).mp
    (D.coefficientSpec_finiteEtale hthree).2

include hthree in
theorem originalPrescribedDrinfeldAlgebra_finite :
    Module.Finite (CoordinateRing R) D.carrier := by
  apply RingHom.finite_algebraMap.mp
  exact (IsFinite.SpecMap_iff _).mp
    (D.coefficientSpec_finiteEtale hthree).1

include hthree in
theorem originalPrescribedDrinfeldAlgebra_faithfullyFlat :
    Module.FaithfullyFlat (CoordinateRing R) D.carrier := by
  let f := CommRingCat.ofHom
    (algebraMap (CoordinateRing R) D.carrier)
  letI : Etale (Spec.map f) :=
    (D.coefficientSpec_finiteEtale hthree).2
  have hff := (flat_and_surjective_SpecMap_iff f).mp
    ⟨inferInstance, originalPrescribedDrinfeld_coefficientSpec_surjective R hthree D⟩
  exact RingHom.faithfullyFlat_algebraMap_iff.mp hff

include hthree in
theorem originalPrescribedDrinfeldAlgebra_flat :
    Module.Flat (CoordinateRing R) D.carrier := by
  letI := originalPrescribedDrinfeldAlgebra_faithfullyFlat R hthree D
  infer_instance

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalPrescribedDrinfeldAlgebra_etale
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalPrescribedDrinfeldAlgebra_finite
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalPrescribedDrinfeldAlgebra_faithfullyFlat
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalPrescribedDrinfeldAlgebra_flat
