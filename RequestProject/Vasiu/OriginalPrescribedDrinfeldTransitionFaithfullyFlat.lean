import RequestProject.Vasiu.OriginalPrescribedDrinfeldTransitionFiniteEtale
import RequestProject.Vasiu.OriginalPrescribedDrinfeldTransitionSurjective
import Mathlib.AlgebraicGeometry.Morphisms.Flat

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Faithful flatness for the actual original prescribed divisibility transition. All
module statements use exactly its `toRingHom.toAlgebra` scalar structure.
No surjectivity of the ring map itself is asserted or assumed. -/
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace VasiuICM.StandardModularUniversalProjectiveCurve
variable (R : Type) [CommRing R]
variable {i j : UnitDrinfeldLevel R} (hij : i ≤ j) (hthree : 3 ∣ i.val)
  (D : OriginalPrescribedDrinfeldAlgebra R i) (E : OriginalPrescribedDrinfeldAlgebra R j)

theorem originalPrescribedDrinfeldTransition_etale  :
    (originalPrescribedDrinfeldTransition R hij hthree D E).toRingHom.Etale := by
  exact (HasRingHomProperty.Spec_iff (P := @Etale)).mp
    (originalPrescribedDrinfeldTransition_spec_finiteEtale R hij hthree D E).2

theorem originalPrescribedDrinfeldTransition_finite :
    (originalPrescribedDrinfeldTransition R hij hthree D E).toRingHom.Finite :=
  (IsFinite.SpecMap_iff _).mp
    (originalPrescribedDrinfeldTransition_spec_finiteEtale R hij hthree D E).1

theorem originalPrescribedDrinfeldTransition_faithfullyFlat  :
    (originalPrescribedDrinfeldTransition R hij hthree D E).toRingHom.FaithfullyFlat := by
  let f := CommRingCat.ofHom (originalPrescribedDrinfeldTransition R hij hthree D E).toRingHom
  letI : Etale (Spec.map f) := (originalPrescribedDrinfeldTransition_spec_finiteEtale R hij hthree D E).2
  apply (flat_and_surjective_SpecMap_iff f).mp
  refine ⟨inferInstance, ?_⟩
  change Surjective (Spec.map (CommRingCat.ofHom
    (originalPrescribedDrinfeldTransition R hij hthree D E).toRingHom))
  rw [originalPrescribedDrinfeldTransition_spec]
  exact originalPrescribedDrinfeldTransitionMap_surjective R hij hthree D E

theorem originalPrescribedDrinfeldTransition_nativeAlgebra  :
    letI := (originalPrescribedDrinfeldTransition R hij hthree D E).toRingHom.toAlgebra
    Algebra.Etale D.carrier
        E.carrier ∧
      Module.Finite D.carrier
        E.carrier ∧
      Module.Flat D.carrier
        E.carrier ∧
      Module.FaithfullyFlat D.carrier
        E.carrier := by
  letI := (originalPrescribedDrinfeldTransition R hij hthree D E).toRingHom.toAlgebra
  have he : Algebra.Etale D.carrier
      E.carrier :=
    originalPrescribedDrinfeldTransition_etale R hij hthree D E
  have hf : Module.Finite D.carrier
      E.carrier :=
    originalPrescribedDrinfeldTransition_finite R hij hthree D E
  letI : Module.FaithfullyFlat D.carrier
      E.carrier :=
    originalPrescribedDrinfeldTransition_faithfullyFlat R hij hthree D E
  exact ⟨he, hf, inferInstance, inferInstance⟩

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalPrescribedDrinfeldTransition_etale
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalPrescribedDrinfeldTransition_faithfullyFlat
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalPrescribedDrinfeldTransition_nativeAlgebra
