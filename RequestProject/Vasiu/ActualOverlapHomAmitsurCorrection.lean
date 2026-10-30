import RequestProject.Vasiu.ActualOverlapDifferenceCotangent
import RequestProject.Vasiu.ReducedOverlapDifferenceCocycle
import RequestProject.Vasiu.CotangentBaseChangeGeneratorExt
import RequestProject.Vasiu.FaithfullyFlatHomAmitsurCorrection
import RequestProject.Vasiu.IdealReducedCoverFaithfullyFlat

/-! The actual local-lift difference is proved to be a Hom-valued cocycle and
corrected over the original C/I coefficients. Only finite presentation, not
projectivity, is used for the cotangent source. -/
noncomputable section
open TensorProduct
open VasiuICM.FaithfullyFlatAmitsurCoefficients
namespace VasiuICM.EtaleDeformation
universe u
variable (R B C S : Type u) [CommRing R] [CommRing B] [CommRing C] [CommRing S]
variable [Algebra R B] [Algebra R C] [Algebra C S] [Algebra R S] [IsScalarTower R C S]
variable [Module.FaithfullyFlat C S]
variable (I : Ideal C) (hI : I ^ 2 = ⊥) (φ : B →ₐ[R] C ⧸ I) (f : B →ₐ[R] S)
variable (hr : (Ideal.Quotient.mkₐ R (I.map (algebraMap C S))).comp f =
  (faithfullyFlatReductionMap R C S I).comp φ)
local instance actualCorrectionReducedBase :
    Algebra (C ⧸ I) (S ⧸ I.map (algebraMap C S)) := idealReducedBaseAlgebra C S I

theorem actualOverlapDifferenceCotangent_cocycle :
    letI : Algebra B (C ⧸ I) := φ.toRingHom.toAlgebra
    letI := squareZeroIdealQuotientModule I hI
    (differentialOne (C ⧸ I) (S ⧸ I.map (algebraMap C S)) I).comp
      (actualOverlapDifferenceCotangent R B C S I hI φ f hr) = 0 := by
  letI : Algebra B (C ⧸ I) := φ.toRingHom.toAlgebra
  letI := squareZeroIdealQuotientModule I hI
  apply cotangentBaseChange_ext R B (C ⧸ I)
  intro b
  change differentialOne (C ⧸ I) (S ⧸ I.map (algebraMap C S)) I
    (actualOverlapDifferenceCotangent R B C S I hI φ f hr
      (1 ⊗ₜ[B] KaehlerDifferential.D R B b)) = 0
  exact reducedOverlap_cocycle_of_ring_difference C S I hI _ (f b)
    (actualOverlapDifferenceCotangent_readback R B C S I hI φ f hr b)

theorem actualOverlap_exists_hom_correction [Algebra.FinitePresentation R B] :
    letI : Algebra B (C ⧸ I) := φ.toRingHom.toAlgebra
    letI := squareZeroIdealQuotientModule I hI
    ∃ c : (C ⧸ I) ⊗[B] Ω[B⁄R] →ₗ[C ⧸ I]
      (S ⧸ I.map (algebraMap C S)) ⊗[C ⧸ I] I,
      (differentialZero (C ⧸ I) (S ⧸ I.map (algebraMap C S)) I).comp c =
        actualOverlapDifferenceCotangent R B C S I hI φ f hr := by
  letI : Algebra B (C ⧸ I) := φ.toRingHom.toAlgebra
  letI := squareZeroIdealQuotientModule I hI
  letI : Module.FaithfullyFlat (C ⧸ I) (S ⧸ I.map (algebraMap C S)) :=
    idealReducedCover_faithfullyFlat C S I
  letI : Module.FinitePresentation (C ⧸ I) ((C ⧸ I) ⊗[B] Ω[B⁄R]) :=
    testCotangent_finitePresentation I φ
  exact VasiuICM.FlatHomBaseChange.exists_hom_correction (C ⧸ I)
    (S ⧸ I.map (algebraMap C S)) ((C ⧸ I) ⊗[B] Ω[B⁄R]) I
    (actualOverlapDifferenceCotangent R B C S I hI φ f hr)
    (actualOverlapDifferenceCotangent_cocycle R B C S I hI φ f hr)

end VasiuICM.EtaleDeformation
#print axioms VasiuICM.EtaleDeformation.actualOverlapDifferenceCotangent_cocycle
#print axioms VasiuICM.EtaleDeformation.actualOverlap_exists_hom_correction
