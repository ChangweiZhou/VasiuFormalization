import RequestProject.Vasiu.ExtendedIdealOriginalQuotientModule
import RequestProject.Vasiu.SquareZeroTestCotangentCoefficient
import RequestProject.Vasiu.FaithfullyFlatAdjustedAlgHomReduction

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Differences of actual lifts into a C-algebra are linearized over the
ORIGINAL coefficient ring C/I, rather than replacing it by the overlap quotient. -/
noncomputable section
open TensorProduct
namespace VasiuICM.EtaleDeformation
universe u
variable (R B C T : Type u) [CommRing R] [CommRing B] [CommRing C] [CommRing T]
variable [Algebra R B] [Algebra R C] [Algebra C T] [Algebra R T] [IsScalarTower R C T]
variable (I : Ideal C) (hI : I ^ 2 = ⊥) (φ : B →ₐ[R] C ⧸ I)
local instance extendedCotangentReducedAlgebra :
    Algebra (C ⧸ I) (T ⧸ I.map (algebraMap C T)) := idealReducedBaseAlgebra C T I

theorem originalTestExtendedIdeal_scalarTower :
    letI : Algebra B (C ⧸ I) := φ.toRingHom.toAlgebra
    letI := extendedIdealOriginalQuotientModule C T I hI
    letI := squareZeroTestModule (I.map (algebraMap C T))
      (extendedIdeal_squareZero C T I hI) ((faithfullyFlatReductionMap R C T I).comp φ)
    IsScalarTower B (C ⧸ I) (I.map (algebraMap C T)) := by
  letI : Algebra B (C ⧸ I) := φ.toRingHom.toAlgebra
  letI := squareZeroIdealQuotientModule (I.map (algebraMap C T))
    (extendedIdeal_squareZero C T I hI)
  letI := extendedIdealOriginalQuotientModule C T I hI
  letI := squareZeroTestModule (I.map (algebraMap C T))
    (extendedIdeal_squareZero C T I hI) ((faithfullyFlatReductionMap R C T I).comp φ)
  constructor
  intro b q y
  change (algebraMap (C ⧸ I) (T ⧸ I.map (algebraMap C T)) (φ b * q)) • y =
    (algebraMap (C ⧸ I) (T ⧸ I.map (algebraMap C T)) (φ b)) •
      ((algebraMap (C ⧸ I) (T ⧸ I.map (algebraMap C T)) q) • y)
  rw [map_mul,mul_smul]

def originalTestDifferenceCotangent (f g : B →ₐ[R] T)
    (hf : (Ideal.Quotient.mkₐ R (I.map (algebraMap C T))).comp f =
      (faithfullyFlatReductionMap R C T I).comp φ)
    (hg : (Ideal.Quotient.mkₐ R (I.map (algebraMap C T))).comp g =
      (faithfullyFlatReductionMap R C T I).comp φ) :
    letI : Algebra B (C ⧸ I) := φ.toRingHom.toAlgebra
    letI := extendedIdealOriginalQuotientModule C T I hI
    (C ⧸ I) ⊗[B] Ω[B⁄R] →ₗ[C ⧸ I] I.map (algebraMap C T) := by
  letI : Algebra B (C ⧸ I) := φ.toRingHom.toAlgebra
  letI := extendedIdealOriginalQuotientModule C T I hI
  let J := I.map (algebraMap C T)
  have hJ := extendedIdeal_squareZero C T I hI
  let φT := (faithfullyFlatReductionMap R C T I).comp φ
  letI := squareZeroTestModule J hJ φT
  letI : IsScalarTower R B J := testMapScalarTower J hJ φT
  letI : IsScalarTower B (C ⧸ I) J := originalTestExtendedIdeal_scalarTower R B C T I hI φ
  exact (testMapDifferenceDerivation J hJ φT f g hf hg).liftKaehlerDifferential.liftBaseChange
    (C ⧸ I)

@[simp] theorem originalTestDifferenceCotangent_one_tmul_D (f g : B →ₐ[R] T)
    (hf : (Ideal.Quotient.mkₐ R (I.map (algebraMap C T))).comp f =
      (faithfullyFlatReductionMap R C T I).comp φ)
    (hg : (Ideal.Quotient.mkₐ R (I.map (algebraMap C T))).comp g =
      (faithfullyFlatReductionMap R C T I).comp φ) (b : B) :
    letI : Algebra B (C ⧸ I) := φ.toRingHom.toAlgebra
    letI := extendedIdealOriginalQuotientModule C T I hI
    (originalTestDifferenceCotangent R B C T I hI φ f g hf hg
      (1 ⊗ₜ[B] KaehlerDifferential.D R B b) : T) = f b - g b := by
  letI : Algebra B (C ⧸ I) := φ.toRingHom.toAlgebra
  letI := extendedIdealOriginalQuotientModule C T I hI
  let J := I.map (algebraMap C T)
  have hJ := extendedIdeal_squareZero C T I hI
  let φT := (faithfullyFlatReductionMap R C T I).comp φ
  letI := squareZeroTestModule J hJ φT
  letI : IsScalarTower R B J := testMapScalarTower J hJ φT
  letI : IsScalarTower B (C ⧸ I) J := originalTestExtendedIdeal_scalarTower R B C T I hI φ
  change (((testMapDifferenceDerivation J hJ φT f g hf hg).liftKaehlerDifferential.liftBaseChange
    (C ⧸ I)) (1 ⊗ₜ[B] KaehlerDifferential.D R B b) : T) = _
  rw [LinearMap.liftBaseChange_one_tmul,Derivation.liftKaehlerDifferential_comp_D]
  rfl

end VasiuICM.EtaleDeformation
#print axioms VasiuICM.EtaleDeformation.originalTestExtendedIdeal_scalarTower
#print axioms VasiuICM.EtaleDeformation.originalTestDifferenceCotangent_one_tmul_D
