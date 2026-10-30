import RequestProject.Vasiu.AdjustedAlgHomReductionFunctorial

/-! Both actual maps on the tensor overlap reduce to the same ORIGINAL test
map. No equality of the two maps before reduction is assumed or asserted. -/
noncomputable section
open scoped TensorProduct
namespace VasiuICM.EtaleDeformation
universe u
variable (R B C S : Type u) [CommRing R] [CommRing B] [CommRing C] [CommRing S]
  [Algebra R B] [Algebra R C] [Algebra R S] [Algebra C S] [IsScalarTower R C S]

def adjustedAlgHomOverlapLeft (f : B →ₐ[R] S) : B →ₐ[R] S ⊗[C] S :=
  ((Algebra.TensorProduct.includeLeft : S →ₐ[C] S ⊗[C] S).restrictScalars R).comp f

def adjustedAlgHomOverlapRight (f : B →ₐ[R] S) : B →ₐ[R] S ⊗[C] S :=
  ((Algebra.TensorProduct.includeRight : S →ₐ[C] S ⊗[C] S).restrictScalars R).comp f

theorem adjustedAlgHom_tensorOverlap_reductions (I : Ideal C)
    (φ : B →ₐ[R] C ⧸ I) (f : B →ₐ[R] S)
    (hr : (Ideal.Quotient.mkₐ R (I.map (algebraMap C S))).comp f =
      (faithfullyFlatReductionMap R C S I).comp φ) :
    (Ideal.Quotient.mkₐ R (I.map (algebraMap C (S ⊗[C] S)))).comp
        (adjustedAlgHomOverlapLeft R B C S f) =
      (faithfullyFlatReductionMap R C (S ⊗[C] S) I).comp φ ∧
    (Ideal.Quotient.mkₐ R (I.map (algebraMap C (S ⊗[C] S)))).comp
        (adjustedAlgHomOverlapRight R B C S f) =
      (faithfullyFlatReductionMap R C (S ⊗[C] S) I).comp φ := by
  exact ⟨adjustedAlgHom_reduction_map R B C S (S ⊗[C] S) I φ f
      (Algebra.TensorProduct.includeLeft : S →ₐ[C] S ⊗[C] S) hr,
    adjustedAlgHom_reduction_map R B C S (S ⊗[C] S) I φ f
      (Algebra.TensorProduct.includeRight : S →ₐ[C] S ⊗[C] S) hr⟩

end VasiuICM.EtaleDeformation
#print axioms VasiuICM.EtaleDeformation.adjustedAlgHom_tensorOverlap_reductions
