import RequestProject.Vasiu.ReducedOverlapIdealCoefficients
import RequestProject.Vasiu.ReducedSquareZeroIdealTensorIdentification
import RequestProject.Vasiu.AmitsurCoefficientDifferentials

/-! The correction coboundary is the literal right-minus-left ring difference
of the corresponding element of the actual extended ideal. -/
noncomputable section
open TensorProduct
open VasiuICM.FaithfullyFlatAmitsurCoefficients
namespace VasiuICM.EtaleDeformation
universe u
variable (C S : Type u) [CommRing C] [CommRing S] [Algebra C S] [Module.Flat C S]
variable (I : Ideal C) (hI : I ^ 2 = ⊥)
local instance correctionOverlapReadbackBase :
    Algebra (C ⧸ I) (S ⧸ I.map (algebraMap C S)) := idealReducedBaseAlgebra C S I

theorem reducedIdeal_differentialZero_readback :
    letI := squareZeroIdealQuotientModule I hI
    ∀ x : (S ⧸ I.map (algebraMap C S)) ⊗[C ⧸ I] I,
    (reducedOverlapIdealEquiv C S I hI
      (differentialZero (C ⧸ I) (S ⧸ I.map (algebraMap C S)) I x) : S ⊗[C] S) =
      1 ⊗ₜ[C] (reducedSquareZeroIdealTensorEquiv C S I hI x : S) -
        (reducedSquareZeroIdealTensorEquiv C S I hI x : S) ⊗ₜ[C] 1 := by
  letI := squareZeroIdealQuotientModule I hI
  intro x
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy =>
    simp only [map_add,Submodule.coe_add,tmul_add,add_tmul,hx,hy]
    abel
  | tmul s i =>
    obtain ⟨s,rfl⟩ := Ideal.Quotient.mk_surjective s
    have h1 := reducedOverlapIdealEquiv_tmul C S I hI 1 s i
    have h2 := reducedOverlapIdealEquiv_tmul C S I hI s 1 i
    simp only [map_one] at h1 h2
    rw [differentialZero_tmul,map_sub,Submodule.coe_sub,h1,h2,
      reducedSquareZeroIdealTensorEquiv_tmul]
    apply congrArg₂ (fun x y : S ⊗[C] S => x-y)
    · change (Algebra.TensorProduct.includeRight : S →ₐ[C] S ⊗[C] S) s *
        algebraMap C (S ⊗[C] S) i =
        (Algebra.TensorProduct.includeRight : S →ₐ[C] S ⊗[C] S)
          (s * algebraMap C S i)
      rw [map_mul,AlgHom.commutes]
    · change (Algebra.TensorProduct.includeLeft : S →ₐ[C] S ⊗[C] S) s *
        algebraMap C (S ⊗[C] S) i =
        (Algebra.TensorProduct.includeLeft : S →ₐ[C] S ⊗[C] S)
          (s * algebraMap C S i)
      rw [map_mul,AlgHom.commutes]

end VasiuICM.EtaleDeformation
#print axioms VasiuICM.EtaleDeformation.reducedIdeal_differentialZero_readback
