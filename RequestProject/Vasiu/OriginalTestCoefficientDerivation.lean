import RequestProject.Vasiu.OriginalTestCotangentDerivation
import RequestProject.Vasiu.ReducedOverlapIdealQuotientLinear

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! The actual Hom-Amitsur coefficient correction becomes a derivation into IS
by the produced ideal identification. No B→C lift or altered scalar is used. -/
noncomputable section
open TensorProduct
namespace VasiuICM.EtaleDeformation
universe u
variable (R B C S : Type u) [CommRing R] [CommRing B] [CommRing C] [CommRing S]
  [Algebra R B] [Algebra R C] [Algebra C S] [Algebra R S] [IsScalarTower R C S]
  [Module.Flat C S]
variable (I : Ideal C) (hI : I ^ 2 = ⊥) (φ : B →ₐ[R] C ⧸ I)
local instance coefficientDerivationReducedAlgebra :
    Algebra (C ⧸ I) (S ⧸ I.map (algebraMap C S)) := idealReducedBaseAlgebra C S I

def originalTestCoefficientDerivation :
    letI : Algebra B (C ⧸ I) := φ.toRingHom.toAlgebra
    letI := squareZeroIdealQuotientModule I hI
    ((C ⧸ I) ⊗[B] Ω[B⁄R] →ₗ[C ⧸ I]
      (S ⧸ I.map (algebraMap C S)) ⊗[C ⧸ I] I) →
    letI := squareZeroTestModule (I.map (algebraMap C S))
      (extendedIdeal_squareZero C S I hI) ((faithfullyFlatReductionMap R C S I).comp φ)
    Derivation R B (I.map (algebraMap C S)) := by
  letI : Algebra B (C ⧸ I) := φ.toRingHom.toAlgebra
  letI := squareZeroIdealQuotientModule I hI
  letI := extendedIdealOriginalQuotientModule C S I hI
  intro c
  exact originalTestCotangentDerivation R B C S I hI φ
    ((reducedIdealQuotientLinearEquiv C S I hI).toLinearMap.comp c)

@[simp] theorem originalTestCoefficientDerivation_apply :
    letI : Algebra B (C ⧸ I) := φ.toRingHom.toAlgebra
    letI := squareZeroIdealQuotientModule I hI
    ∀ (c : (C ⧸ I) ⊗[B] Ω[B⁄R] →ₗ[C ⧸ I]
      (S ⧸ I.map (algebraMap C S)) ⊗[C ⧸ I] I) (b : B),
    originalTestCoefficientDerivation R B C S I hI φ c b =
      reducedSquareZeroIdealTensorEquiv C S I hI
        (c (1 ⊗ₜ[B] KaehlerDifferential.D R B b)) := by
  intro c b
  rfl

end VasiuICM.EtaleDeformation
#print axioms VasiuICM.EtaleDeformation.originalTestCoefficientDerivation
#print axioms VasiuICM.EtaleDeformation.originalTestCoefficientDerivation_apply
