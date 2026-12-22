import RequestProject.Vasiu.OriginalPrescribedLimitRingRepresentatives
import RequestProject.Vasiu.OriginalPrescribedDrinfeldFiniteEtale
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.AlgebraicGeometry.Morphisms.Integral

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Reconstructed original-ring integrality proof, not a byte-identical recovery.
The structural map is the original affine-limit base map. Its ring map is
integral because every actual colimit element is represented at an original
finite coefficient algebra. No replacement limit or supplied integrality
hypothesis is introduced. -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree
variable (R : Type) [CommRing R]

def originalPrescribedLimitCoefficientHom :
    CommRingCat.of (CoordinateRing R) ⟶ originalPrescribedDrinfeldLimitRing R :=
  Spec.preimage (originalPrescribedDrinfeldLimitBase R)

 theorem originalPrescribedLimitCoefficientHom_factor
    (i : ThreeDivisibleUnitDrinfeldLevel R) :
    CommRingCat.ofHom (algebraMap (CoordinateRing R)
      (originalPrescribedDrinfeldAlgebra R i.val i.property).carrier) ≫
      colimit.ι (originalPrescribedDrinfeldRingDiagram R) i =
        originalPrescribedLimitCoefficientHom R := by
  apply Spec.map_injective
  rw [Spec.map_comp, originalPrescribedLimitCoefficientHom, Spec.map_preimage]
  change originalPrescribedDrinfeldLimitProjection R i ≫ _ = _
  rw [← OriginalPrescribedDrinfeldAlgebra.baseMap_eq_spec]
  exact originalPrescribedDrinfeldLimitProjection_over R i

 theorem originalPrescribedLimitCoefficientHom_integral :
    (originalPrescribedLimitCoefficientHom R).hom.IsIntegral := by
  intro x
  obtain ⟨i, a, rfl⟩ := originalPrescribedLimitRing_exists_representative R x
  have ha : (algebraMap (CoordinateRing R)
      (originalPrescribedDrinfeldAlgebra R i.val i.property).carrier).IsIntegralElem a :=
    IsIntegral.of_finite (CoordinateRing R) a
  have hfactor : (originalPrescribedLevelToLimitRing R i).comp
      (algebraMap (CoordinateRing R)
        (originalPrescribedDrinfeldAlgebra R i.val i.property).carrier) =
      (originalPrescribedLimitCoefficientHom R).hom := by
    exact congrArg
      (fun f : CommRingCat.of (CoordinateRing R) ⟶
        originalPrescribedDrinfeldLimitRing R => f.hom)
      (originalPrescribedLimitCoefficientHom_factor R i)
  have hm := ha.map (originalPrescribedLevelToLimitRing R i)
  rw [hfactor] at hm
  exact hm

 theorem originalPrescribedDrinfeldLimitBase_integral :
    IsIntegralHom (originalPrescribedDrinfeldLimitBase R) := by
  have h : IsIntegralHom (Spec.map (originalPrescribedLimitCoefficientHom R)) :=
    IsIntegralHom.SpecMap_iff.mpr (originalPrescribedLimitCoefficientHom_integral R)
  rw [originalPrescribedLimitCoefficientHom, Spec.map_preimage] at h
  exact h

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalPrescribedLimitCoefficientHom_factor
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalPrescribedLimitCoefficientHom_integral
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalPrescribedDrinfeldLimitBase_integral
