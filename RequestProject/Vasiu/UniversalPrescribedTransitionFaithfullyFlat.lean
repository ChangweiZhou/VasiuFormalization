import RequestProject.Vasiu.UniversalPrescribedTransitionEtale
import Mathlib.AlgebraicGeometry.Morphisms.Flat

/-! Faithful flatness for the actual adjacent prescribed transition. All
module statements use exactly its `toRingHom.toAlgebra` scalar structure.
No surjectivity of the ring map itself is asserted or assumed. -/
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace VasiuICM.StandardModularUniversalProjectiveCurve
variable (R : Type) [CommRing R]

theorem prescribedThreePowerTransition_etale (r : ℕ) :
    (prescribedThreePowerTransition R r).toRingHom.Etale := by
  exact (HasRingHomProperty.Spec_iff (P := @Etale)).mp
    (prescribedThreePowerTransition_spec_etale R r)

theorem prescribedThreePowerTransition_faithfullyFlat (r : ℕ) :
    (prescribedThreePowerTransition R r).toRingHom.FaithfullyFlat := by
  let f := CommRingCat.ofHom (prescribedThreePowerTransition R r).toRingHom
  letI : Etale (Spec.map f) := prescribedThreePowerTransition_spec_etale R r
  apply (flat_and_surjective_SpecMap_iff f).mp
  refine ⟨inferInstance, ?_⟩
  change Surjective (Spec.map (CommRingCat.ofHom
    (prescribedThreePowerTransition R r).toRingHom))
  rw [prescribedThreePowerTransition_spec]
  exact prescribedThreePowerTransitionMap_surjective R r

theorem prescribedThreePowerTransition_nativeAlgebra (r : ℕ) :
    letI := (prescribedThreePowerTransition R r).toRingHom.toAlgebra
    Algebra.Etale (prescribedThreePowerAlgebra R r).carrier
        (prescribedThreePowerAlgebra R (r+1)).carrier ∧
      Module.Finite (prescribedThreePowerAlgebra R r).carrier
        (prescribedThreePowerAlgebra R (r+1)).carrier ∧
      Module.Flat (prescribedThreePowerAlgebra R r).carrier
        (prescribedThreePowerAlgebra R (r+1)).carrier ∧
      Module.FaithfullyFlat (prescribedThreePowerAlgebra R r).carrier
        (prescribedThreePowerAlgebra R (r+1)).carrier := by
  letI := (prescribedThreePowerTransition R r).toRingHom.toAlgebra
  have he : Algebra.Etale (prescribedThreePowerAlgebra R r).carrier
      (prescribedThreePowerAlgebra R (r+1)).carrier :=
    prescribedThreePowerTransition_etale R r
  have hf : Module.Finite (prescribedThreePowerAlgebra R r).carrier
      (prescribedThreePowerAlgebra R (r+1)).carrier :=
    prescribedThreePowerTransition_finite R r
  letI : Module.FaithfullyFlat (prescribedThreePowerAlgebra R r).carrier
      (prescribedThreePowerAlgebra R (r+1)).carrier :=
    prescribedThreePowerTransition_faithfullyFlat R r
  exact ⟨he, hf, inferInstance, inferInstance⟩

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.prescribedThreePowerTransition_etale
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.prescribedThreePowerTransition_faithfullyFlat
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.prescribedThreePowerTransition_nativeAlgebra
