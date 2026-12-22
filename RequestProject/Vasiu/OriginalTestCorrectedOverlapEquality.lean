import RequestProject.Vasiu.OriginalTestCoefficientLiftCorrection
import RequestProject.Vasiu.TensorOverlapMinusCorrection
import RequestProject.Vasiu.ActualOverlapDifferenceCotangent
import RequestProject.Vasiu.ReducedIdealCorrectionOverlapReadback

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! The actual Hom correction equation produces literal equality on the
original tensor overlap. The minus sign is checked against both ring readbacks. -/
noncomputable section
open TensorProduct
open VasiuICM.FaithfullyFlatAmitsurCoefficients
namespace VasiuICM.EtaleDeformation
universe u
variable (R B C S : Type u) [CommRing R] [CommRing B] [CommRing C] [CommRing S]
  [Algebra R B] [Algebra R C] [Algebra C S] [Algebra R S] [IsScalarTower R C S]
  [Module.Flat C S]
variable (I : Ideal C) (hI : I ^ 2 = ⊥) (φ : B →ₐ[R] C ⧸ I) (f : B →ₐ[R] S)
variable (hr : (Ideal.Quotient.mkₐ R (I.map (algebraMap C S))).comp f =
  (faithfullyFlatReductionMap R C S I).comp φ)
local instance correctedOverlapReducedAlgebra :
    Algebra (C ⧸ I) (S ⧸ I.map (algebraMap C S)) := idealReducedBaseAlgebra C S I

theorem correctedOriginalTestLift_tensor_cocycle :
    letI : Algebra B (C ⧸ I) := φ.toRingHom.toAlgebra
    letI := squareZeroIdealQuotientModule I hI
    ∀ (c : (C ⧸ I) ⊗[B] Ω[B⁄R] →ₗ[C ⧸ I]
      (S ⧸ I.map (algebraMap C S)) ⊗[C ⧸ I] I),
    (differentialZero (C ⧸ I) (S ⧸ I.map (algebraMap C S)) I).comp c =
      actualOverlapDifferenceCotangent R B C S I hI φ f hr →
    ∀ b, correctedOriginalTestLift R B C S I hI φ f hr c b ⊗ₜ[C] (1 : S) =
      1 ⊗ₜ[C] correctedOriginalTestLift R B C S I hI φ f hr c b := by
  letI : Algebra B (C ⧸ I) := φ.toRingHom.toAlgebra
  letI := squareZeroIdealQuotientModule I hI
  intro c hc
  apply tensorOverlap_minusCorrection (fun b => f b)
    (fun b => (reducedSquareZeroIdealTensorEquiv C S I hI
      (c (1 ⊗ₜ[B] KaehlerDifferential.D R B b)) : S))
    (fun b => correctedOriginalTestLift R B C S I hI φ f hr c b)
  · intro b
    exact correctedOriginalTestLift_apply R B C S I hI φ f hr c b
  · intro b
    have hv := LinearMap.congr_fun hc (1 ⊗ₜ[B] KaehlerDifferential.D R B b)
    simp only [LinearMap.comp_apply] at hv
    have he := congrArg (fun z => (reducedOverlapIdealEquiv C S I hI z : S ⊗[C] S)) hv
    exact (reducedIdeal_differentialZero_readback C S I hI
      (c (1 ⊗ₜ[B] KaehlerDifferential.D R B b))).symm.trans
        (he.trans (actualOverlapDifferenceCotangent_readback R B C S I hI φ f hr b))

end VasiuICM.EtaleDeformation
#print axioms VasiuICM.EtaleDeformation.correctedOriginalTestLift_tensor_cocycle
