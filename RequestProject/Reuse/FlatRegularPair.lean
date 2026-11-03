import RequestProject.Reuse.RegularPairSyzygy
noncomputable section
open scoped TensorProduct
namespace VasiuICM

theorem flat_regularPair (R S : Type*) [CommRing R] [CommRing S]
    [Algebra R S] [Module.Flat R S] (x y : R)
    (hx : IsSMulRegular R x) (hy : IsSMulRegular (QuotSMulTop x R) y) :
    IsSMulRegular S (algebraMap R S x) ∧
      IsSMulRegular (QuotSMulTop (algebraMap R S x) S) (algebraMap R S y) := by
  refine ⟨hx.of_flat, ?_⟩
  have ht : IsSMulRegular (S ⊗[R] QuotSMulTop x R) y := hy.lTensor S
  have ht' : IsSMulRegular (S ⊗[R] QuotSMulTop x R) (algebraMap R S y) :=
    (isSMulRegular_algebraMap_iff S).mpr ht
  let e := (QuotSMulTop.algebraMapTensorEquivTensorQuotSMulTop x R S).symm ≪≫ₗ
    QuotSMulTop.congr (algebraMap R S x) (TensorProduct.AlgebraTensorModule.rid R S S)
  exact (e.isSMulRegular_congr (algebraMap R S y)).mp ht'
end VasiuICM
#print axioms VasiuICM.flat_regularPair
