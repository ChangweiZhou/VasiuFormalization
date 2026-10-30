import RequestProject.Vasiu.SquareZeroTestMapDifferenceDerivation
import Mathlib.RingTheory.Extension.Cotangent.Basic
import Mathlib.RingTheory.TensorProduct.Basic

/-! The actual cotangent coefficient module and local-lift difference map.
All scalars come from the original test map B→C/I; no global B→C lift is used. -/
noncomputable section
open TensorProduct
open KaehlerDifferential
namespace VasiuICM.EtaleDeformation
universe u
variable {R B C : Type u} [CommRing R] [CommRing B] [CommRing C]
variable [Algebra R B] [Algebra R C]
variable (I : Ideal C) (hI : I ^ 2 = ⊥) (φ : B →ₐ[R] C ⧸ I)

theorem testMapQuotientScalarTower :
    letI : Algebra B (C ⧸ I) := φ.toRingHom.toAlgebra
    letI := squareZeroIdealQuotientModule I hI
    letI := squareZeroTestModule I hI φ
    IsScalarTower B (C ⧸ I) I := by
  letI : Algebra B (C ⧸ I) := φ.toRingHom.toAlgebra
  letI := squareZeroIdealQuotientModule I hI
  letI := squareZeroTestModule I hI φ
  constructor
  intro b c y
  change (φ b * c) • y = φ b • (c • y)
  exact mul_smul (φ b) c y

theorem testCotangent_finitePresentation [Algebra.FinitePresentation R B] :
    letI : Algebra B (C ⧸ I) := φ.toRingHom.toAlgebra
    Module.FinitePresentation (C ⧸ I) ((C ⧸ I) ⊗[B] Ω[B⁄R]) := by
  letI : Algebra B (C ⧸ I) := φ.toRingHom.toAlgebra
  infer_instance

def testMapDifferenceCotangent (f g : B →ₐ[R] C)
    (hf : (Ideal.Quotient.mkₐ R I).comp f = φ)
    (hg : (Ideal.Quotient.mkₐ R I).comp g = φ) :
    letI : Algebra B (C ⧸ I) := φ.toRingHom.toAlgebra
    letI := squareZeroIdealQuotientModule I hI
    ((C ⧸ I) ⊗[B] Ω[B⁄R]) →ₗ[C ⧸ I] I := by
  letI : Algebra B (C ⧸ I) := φ.toRingHom.toAlgebra
  letI := squareZeroIdealQuotientModule I hI
  letI := squareZeroTestModule I hI φ
  letI : IsScalarTower R B I := testMapScalarTower I hI φ
  letI : IsScalarTower B (C ⧸ I) I := testMapQuotientScalarTower I hI φ
  exact (testMapDifferenceDerivation I hI φ f g hf hg).liftKaehlerDifferential.liftBaseChange
    (C ⧸ I)

@[simp] theorem testMapDifferenceCotangent_one_tmul_D (f g : B →ₐ[R] C)
    (hf : (Ideal.Quotient.mkₐ R I).comp f = φ)
    (hg : (Ideal.Quotient.mkₐ R I).comp g = φ) (x : B) :
    letI : Algebra B (C ⧸ I) := φ.toRingHom.toAlgebra
    letI := squareZeroIdealQuotientModule I hI
    (testMapDifferenceCotangent I hI φ f g hf hg
      (1 ⊗ₜ[B] KaehlerDifferential.D R B x) : C) = f x - g x := by
  letI : Algebra B (C ⧸ I) := φ.toRingHom.toAlgebra
  letI := squareZeroIdealQuotientModule I hI
  letI := squareZeroTestModule I hI φ
  letI : IsScalarTower R B I := testMapScalarTower I hI φ
  letI : IsScalarTower B (C ⧸ I) I := testMapQuotientScalarTower I hI φ
  change (((testMapDifferenceDerivation I hI φ f g hf hg).liftKaehlerDifferential.liftBaseChange
    (C ⧸ I)) (1 ⊗ₜ[B] KaehlerDifferential.D R B x) : C) = f x - g x
  rw [LinearMap.liftBaseChange_one_tmul,Derivation.liftKaehlerDifferential_comp_D]
  rfl

end VasiuICM.EtaleDeformation
#print axioms VasiuICM.EtaleDeformation.testMapQuotientScalarTower
#print axioms VasiuICM.EtaleDeformation.testCotangent_finitePresentation
#print axioms VasiuICM.EtaleDeformation.testMapDifferenceCotangent_one_tmul_D
