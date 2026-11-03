import RequestProject.Reuse.RegularPairIdealTensorInjection
import Mathlib.RingTheory.Ideal.Span
import Mathlib.LinearAlgebra.TensorProduct.Map

noncomputable section
namespace VasiuICM
open TensorProduct

example
    {A M : Type*} [CommRing A] [AddCommGroup M] [Module A M]
    (x y : A) (hx : IsSMulRegular M x) (hy : IsSMulRegular (QuotSMulTop x M) y)
    (I : Ideal A) (hI : I = Ideal.span ({x,y} : Set A)) :
    Function.Injective (I.subtype.rTensor M : I ⊗[A] M →ₗ[A] A ⊗[A] M) := regularPair_ideal_rTensor_injective x y hx hy I hI
end VasiuICM
#print axioms VasiuICM.regularPair_ideal_rTensor_injective
