import RequestProject.Vasiu.UniversalPrescribedThreePowerFiniteEtale
import RequestProject.Vasiu.UniversalPrescribedThreePowerSurjective
import Mathlib.AlgebraicGeometry.Morphisms.Flat

/-! Native algebraic properties of the SAME produced prescribed coefficient
algebra. The scalar map is its existing `algebraMap`, not a chosen replacement.
This uses the produced finite étale and surjective scheme structure map. -/
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree
variable (R : Type) [CommRing R]

theorem prescribedThreePowerAlgebra_etale (r : ℕ) :
    Algebra.Etale (CoordinateRing R) (prescribedThreePowerAlgebra R r).carrier := by
  apply RingHom.etale_algebraMap.mp
  exact (HasRingHomProperty.Spec_iff (P := @Etale)).mp
    (prescribedThreePowerAlgebra R r).coefficientSpec_finiteEtale.2

theorem prescribedThreePowerAlgebra_finite (r : ℕ) :
    Module.Finite (CoordinateRing R) (prescribedThreePowerAlgebra R r).carrier := by
  apply RingHom.finite_algebraMap.mp
  exact (IsFinite.SpecMap_iff _).mp
    (prescribedThreePowerAlgebra R r).coefficientSpec_finiteEtale.1

theorem prescribedThreePowerAlgebra_faithfullyFlat (r : ℕ) :
    Module.FaithfullyFlat (CoordinateRing R) (prescribedThreePowerAlgebra R r).carrier := by
  let f := CommRingCat.ofHom
    (algebraMap (CoordinateRing R) (prescribedThreePowerAlgebra R r).carrier)
  letI : Etale (Spec.map f) :=
    (prescribedThreePowerAlgebra R r).coefficientSpec_finiteEtale.2
  have hff := (flat_and_surjective_SpecMap_iff f).mp
    ⟨inferInstance, prescribedThreePower_coefficientSpec_surjective R r⟩
  exact RingHom.faithfullyFlat_algebraMap_iff.mp hff

theorem prescribedThreePowerAlgebra_flat (r : ℕ) :
    Module.Flat (CoordinateRing R) (prescribedThreePowerAlgebra R r).carrier := by
  letI := prescribedThreePowerAlgebra_faithfullyFlat R r
  infer_instance

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.prescribedThreePowerAlgebra_etale
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.prescribedThreePowerAlgebra_finite
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.prescribedThreePowerAlgebra_faithfullyFlat
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.prescribedThreePowerAlgebra_flat
