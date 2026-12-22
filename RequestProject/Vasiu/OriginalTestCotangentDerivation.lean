import RequestProject.Vasiu.OriginalTestExtendedIdealCotangent

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! The inverse universal-derivation construction over the ORIGINAL test
coefficient C/I. Only the original φ induces the B-action on the extended ideal. -/
noncomputable section
open TensorProduct
namespace VasiuICM.EtaleDeformation
universe u
variable (R B C T : Type u) [CommRing R] [CommRing B] [CommRing C] [CommRing T]
  [Algebra R B] [Algebra R C] [Algebra C T] [Algebra R T] [IsScalarTower R C T]
variable (I : Ideal C) (hI : I ^ 2 = ⊥) (φ : B →ₐ[R] C ⧸ I)

def originalTestCotangentDerivation :
    letI : Algebra B (C ⧸ I) := φ.toRingHom.toAlgebra
    letI := extendedIdealOriginalQuotientModule C T I hI
    ((C ⧸ I) ⊗[B] Ω[B⁄R] →ₗ[C ⧸ I] I.map (algebraMap C T)) →
    letI := squareZeroTestModule (I.map (algebraMap C T))
      (extendedIdeal_squareZero C T I hI) ((faithfullyFlatReductionMap R C T I).comp φ)
    Derivation R B (I.map (algebraMap C T)) := by
  letI : Algebra B (C ⧸ I) := φ.toRingHom.toAlgebra
  letI := extendedIdealOriginalQuotientModule C T I hI
  intro L
  let J := I.map (algebraMap C T)
  have hJ := extendedIdeal_squareZero C T I hI
  let ψ := (faithfullyFlatReductionMap R C T I).comp φ
  letI := squareZeroTestModule J hJ ψ
  letI : IsScalarTower R B J := testMapScalarTower J hJ ψ
  letI : IsScalarTower B (C ⧸ I) J := originalTestExtendedIdeal_scalarTower R B C T I hI φ
  exact ((L.restrictScalars B).comp
    (TensorProduct.mk B (C ⧸ I) Ω[B⁄R] 1)).compDer (KaehlerDifferential.D R B)

@[simp] theorem originalTestCotangentDerivation_apply :
    letI : Algebra B (C ⧸ I) := φ.toRingHom.toAlgebra
    letI := extendedIdealOriginalQuotientModule C T I hI
    ∀ (L : (C ⧸ I) ⊗[B] Ω[B⁄R] →ₗ[C ⧸ I] I.map (algebraMap C T)) (b : B),
    originalTestCotangentDerivation R B C T I hI φ L b =
      L (1 ⊗ₜ[B] KaehlerDifferential.D R B b) := by
  intro L b
  rfl

end VasiuICM.EtaleDeformation
#print axioms VasiuICM.EtaleDeformation.originalTestCotangentDerivation
#print axioms VasiuICM.EtaleDeformation.originalTestCotangentDerivation_apply
