import RequestProject.Vasiu.OriginalCoefficientFieldPoint
import RequestProject.Vasiu.OriginalCoefficientPointHom
import RequestProject.Vasiu.SurjectiveOfAlgebraicClosedAffineSpecializations

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

noncomputable section
open AlgebraicGeometry CategoryTheory
namespace VasiuICM.StandardModularIntegralLevelThree
variable (R : Type) [CommRing R]

theorem originalCoefficient_geometricPoint (h3 : IsUnit (3 : R))
    (K : Type) [Field K] [IsAlgClosed K] [Algebra R K] :
    ∃ f : CoordinateRing R →+* K,
      f.comp (algebraMap R (CoordinateRing R)) = algebraMap R K := by
  have hk : (3 : K) ≠ 0 := by
    have hu : IsUnit (3 : K) := by
      simpa only [map_ofNat] using! h3.map (algebraMap R K)
    exact hu.ne_zero
  obtain ⟨b,c,hr,hd⟩ := exists_levelThree_coefficient_fieldPoint K hk
  refine ⟨coefficientPointHom R (algebraMap R K) b c hr hd, ?_⟩
  ext r
  exact coefficientPointHom_ground R _ b c hr hd r

theorem originalCoefficient_arithmetic_surjective (h3 : IsUnit (3 : R)) :
    Surjective (Spec.map (CommRingCat.ofHom (algebraMap R (CoordinateRing R)))) := by
  apply surjective_of_algClosed_affineSpecializations
  intro K _ _ _
  obtain ⟨f,hf⟩ := originalCoefficient_geometricPoint R h3 K
  refine ⟨Spec.map (CommRingCat.ofHom f), ?_⟩
  rw [← Spec.map_comp]
  exact congrArg (fun g : R →+* K => Spec.map (CommRingCat.ofHom g)) hf

end VasiuICM.StandardModularIntegralLevelThree
#print axioms VasiuICM.StandardModularIntegralLevelThree.originalCoefficient_geometricPoint
#print axioms VasiuICM.StandardModularIntegralLevelThree.originalCoefficient_arithmetic_surjective
