import RequestProject.Vasiu.OriginalTestCoefficientDerivation
import RequestProject.Vasiu.SquareZeroTestMapLiftCorrection

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Actual MINUS correction of the local lift by the Hom-Amitsur coefficient
map. Its reduction is the unchanged original φ transported to the local cover.
The sign matches d0 = right minus left; no overlap equality is yet assumed. -/
noncomputable section
open TensorProduct
namespace VasiuICM.EtaleDeformation
universe u
variable (R B C S : Type u) [CommRing R] [CommRing B] [CommRing C] [CommRing S]
  [Algebra R B] [Algebra R C] [Algebra C S] [Algebra R S] [IsScalarTower R C S]
  [Module.Flat C S]
variable (I : Ideal C) (hI : I ^ 2 = ⊥) (φ : B →ₐ[R] C ⧸ I)
variable (f : B →ₐ[R] S)
variable (hf : (Ideal.Quotient.mkₐ R (I.map (algebraMap C S))).comp f =
  (faithfullyFlatReductionMap R C S I).comp φ)
local instance coefficientLiftReducedAlgebra :
    Algebra (C ⧸ I) (S ⧸ I.map (algebraMap C S)) := idealReducedBaseAlgebra C S I

def correctedOriginalTestLift :
    letI : Algebra B (C ⧸ I) := φ.toRingHom.toAlgebra
    letI := squareZeroIdealQuotientModule I hI
    ((C ⧸ I) ⊗[B] Ω[B⁄R] →ₗ[C ⧸ I]
      (S ⧸ I.map (algebraMap C S)) ⊗[C ⧸ I] I) → (B →ₐ[R] S) := by
  letI : Algebra B (C ⧸ I) := φ.toRingHom.toAlgebra
  letI := squareZeroIdealQuotientModule I hI
  intro c
  let J := I.map (algebraMap C S)
  have hJ := extendedIdeal_squareZero C S I hI
  let ψ := (faithfullyFlatReductionMap R C S I).comp φ
  letI := squareZeroTestModule J hJ ψ
  exact addTestMapDerivation J hJ ψ f hf
    (-originalTestCoefficientDerivation R B C S I hI φ c)

@[simp] theorem correctedOriginalTestLift_apply :
    letI : Algebra B (C ⧸ I) := φ.toRingHom.toAlgebra
    letI := squareZeroIdealQuotientModule I hI
    ∀ (c : (C ⧸ I) ⊗[B] Ω[B⁄R] →ₗ[C ⧸ I]
      (S ⧸ I.map (algebraMap C S)) ⊗[C ⧸ I] I) (b : B),
    correctedOriginalTestLift R B C S I hI φ f hf c b = f b -
      (reducedSquareZeroIdealTensorEquiv C S I hI
        (c (1 ⊗ₜ[B] KaehlerDifferential.D R B b)) : S) := by
  letI : Algebra B (C ⧸ I) := φ.toRingHom.toAlgebra
  letI := squareZeroIdealQuotientModule I hI
  intro c b
  simp only [correctedOriginalTestLift, addTestMapDerivation_apply,
    Derivation.neg_apply, Submodule.coe_neg, originalTestCoefficientDerivation_apply,
    sub_eq_add_neg]

theorem correctedOriginalTestLift_reduction :
    letI : Algebra B (C ⧸ I) := φ.toRingHom.toAlgebra
    letI := squareZeroIdealQuotientModule I hI
    ∀ c : (C ⧸ I) ⊗[B] Ω[B⁄R] →ₗ[C ⧸ I]
      (S ⧸ I.map (algebraMap C S)) ⊗[C ⧸ I] I,
    (Ideal.Quotient.mkₐ R (I.map (algebraMap C S))).comp
      (correctedOriginalTestLift R B C S I hI φ f hf c) =
        (faithfullyFlatReductionMap R C S I).comp φ := by
  letI : Algebra B (C ⧸ I) := φ.toRingHom.toAlgebra
  letI := squareZeroIdealQuotientModule I hI
  intro c
  let J := I.map (algebraMap C S)
  have hJ := extendedIdeal_squareZero C S I hI
  let ψ := (faithfullyFlatReductionMap R C S I).comp φ
  letI := squareZeroTestModule J hJ ψ
  exact addTestMapDerivation_reduction J hJ ψ f hf
    (-originalTestCoefficientDerivation R B C S I hI φ c)

end VasiuICM.EtaleDeformation
#print axioms VasiuICM.EtaleDeformation.correctedOriginalTestLift
#print axioms VasiuICM.EtaleDeformation.correctedOriginalTestLift_apply
#print axioms VasiuICM.EtaleDeformation.correctedOriginalTestLift_reduction
