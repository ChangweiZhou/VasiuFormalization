import RequestProject.Vasiu.AdjustedAlgHomTensorOverlapReduction
import RequestProject.Vasiu.OriginalTestExtendedIdealCotangent
import RequestProject.Vasiu.ReducedOverlapIdealQuotientLinear

/-! The actual right-minus-left local-lift difference, valued in the ORIGINAL
reduced Amitsur coefficients. Its reduction and coefficient action are produced. -/
noncomputable section
open TensorProduct
namespace VasiuICM.EtaleDeformation
universe u
variable (R B C S : Type u) [CommRing R] [CommRing B] [CommRing C] [CommRing S]
variable [Algebra R B] [Algebra R C] [Algebra C S] [Algebra R S] [IsScalarTower R C S]
variable [Module.Flat C S]
variable (I : Ideal C) (hI : I ^ 2 = ⊥) (φ : B →ₐ[R] C ⧸ I) (f : B →ₐ[R] S)
variable (hr : (Ideal.Quotient.mkₐ R (I.map (algebraMap C S))).comp f =
  (faithfullyFlatReductionMap R C S I).comp φ)
local instance actualOverlapCoefficientBase :
    Algebra (C ⧸ I) (S ⧸ I.map (algebraMap C S)) := idealReducedBaseAlgebra C S I

def actualOverlapDifferenceCotangent :
    letI : Algebra B (C ⧸ I) := φ.toRingHom.toAlgebra
    letI := squareZeroIdealQuotientModule I hI
    (C ⧸ I) ⊗[B] Ω[B⁄R] →ₗ[C ⧸ I]
      (S ⧸ I.map (algebraMap C S)) ⊗[C ⧸ I]
        ((S ⧸ I.map (algebraMap C S)) ⊗[C ⧸ I] I) := by
  letI : Algebra B (C ⧸ I) := φ.toRingHom.toAlgebra
  letI := squareZeroIdealQuotientModule I hI
  letI := extendedIdealOriginalQuotientModule C (S ⊗[C] S) I hI
  let hd := adjustedAlgHom_tensorOverlap_reductions R B C S I φ f hr
  exact (reducedOverlapIdealQuotientLinearEquiv C S I hI).symm.toLinearMap.comp
    (originalTestDifferenceCotangent R B C (S ⊗[C] S) I hI φ
      (adjustedAlgHomOverlapRight R B C S f)
      (adjustedAlgHomOverlapLeft R B C S f) hd.2 hd.1)

@[simp] theorem actualOverlapDifferenceCotangent_readback (b : B) :
    letI : Algebra B (C ⧸ I) := φ.toRingHom.toAlgebra
    letI := squareZeroIdealQuotientModule I hI
    (reducedOverlapIdealEquiv C S I hI
      (actualOverlapDifferenceCotangent R B C S I hI φ f hr
        (1 ⊗ₜ[B] KaehlerDifferential.D R B b)) : S ⊗[C] S) =
      1 ⊗ₜ[C] f b - f b ⊗ₜ[C] 1 := by
  letI : Algebra B (C ⧸ I) := φ.toRingHom.toAlgebra
  letI := squareZeroIdealQuotientModule I hI
  letI := extendedIdealOriginalQuotientModule C (S ⊗[C] S) I hI
  have he : ∀ x, reducedOverlapIdealEquiv C S I hI x =
      reducedOverlapIdealQuotientLinearEquiv C S I hI x := fun _ => rfl
  rw [he]
  simp only [actualOverlapDifferenceCotangent,LinearMap.comp_apply,
    LinearEquiv.coe_coe,LinearEquiv.apply_symm_apply]
  rw [originalTestDifferenceCotangent_one_tmul_D]
  rfl

end VasiuICM.EtaleDeformation
#print axioms VasiuICM.EtaleDeformation.actualOverlapDifferenceCotangent
#print axioms VasiuICM.EtaleDeformation.actualOverlapDifferenceCotangent_readback
