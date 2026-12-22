import RequestProject.Vasiu.OriginalTestCorrectedOverlapEquality
import RequestProject.Vasiu.ActualOverlapHomAmitsurCorrection
import RequestProject.Vasiu.FaithfullyFlatAdjustedAlgHomReduction

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! A genuine local algebra lift over a faithfully flat test cover descends
after the PRODUCED Hom-Amitsur correction. No correction/cocycle is supplied. -/
noncomputable section
namespace VasiuICM.EtaleDeformation
universe u
variable (R B C S : Type u) [CommRing R] [CommRing B] [CommRing C] [CommRing S]
  [Algebra R B] [Algebra R C] [Algebra C S] [Algebra R S] [IsScalarTower R C S]
  [Module.FaithfullyFlat C S] [Algebra.FinitePresentation R B]
variable (I : Ideal C) (hI : I ^ 2 = ⊥) (φ : B →ₐ[R] C ⧸ I)

include hI in
theorem exists_globalLift_of_original_localLift (f : B →ₐ[R] S)
    (hr : (Ideal.Quotient.mkₐ R (I.map (algebraMap C S))).comp f =
      (faithfullyFlatReductionMap R C S I).comp φ) :
    ∃ F : B →ₐ[R] C, (Ideal.Quotient.mkₐ R I).comp F = φ := by
  letI : Algebra B (C ⧸ I) := φ.toRingHom.toAlgebra
  letI := squareZeroIdealQuotientModule I hI
  letI : Algebra (C ⧸ I) (S ⧸ I.map (algebraMap C S)) := idealReducedBaseAlgebra C S I
  obtain ⟨c,hc⟩ := actualOverlap_exists_hom_correction R B C S I hI φ f hr
  let f' := correctedOriginalTestLift R B C S I hI φ f hr c
  have hf' := correctedOriginalTestLift_reduction R B C S I hI φ f hr c
  have heq := correctedOriginalTestLift_tensor_cocycle R B C S I hI φ f hr c hc
  obtain ⟨F,hF,-⟩ := existsUnique_adjustedAlgHom_descent_reducing R B C S I φ f' heq hf'
  exact ⟨F,hF.2⟩

end VasiuICM.EtaleDeformation
#print axioms VasiuICM.EtaleDeformation.exists_globalLift_of_original_localLift
