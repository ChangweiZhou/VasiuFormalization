import RequestProject.Vasiu.CoefficientTensorCompletionComparison
import RequestProject.Vasiu.OrderedLaurentCompletedMiddleContraction
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-! Additivity of the literal tensor and completion functors. This enables
canonical finite biproduct transport, not arbitrary module identifications. -/
noncomputable section
universe u
open CategoryTheory
open scoped TensorProduct
namespace VasiuICM
variable (R : Type u) [CommRing R] (I : Ideal R)

instance coefficientCompletionFunctor_additive : (coefficientCompletionFunctor R I).Additive where
  map_add {M N} {f g} := by
    apply ModuleCat.hom_ext
    exact adicCompletion_map_add_linear I f.hom g.hom

instance coefficientTensorCompletionFunctor_additive :
    (coefficientTensorCompletionFunctor R I).Additive where
  map_add {M N} {f g} := by
    apply ModuleCat.hom_ext
    change TensorProduct.AlgebraTensorModule.map
      (LinearMap.id : AdicCompletion I R →ₗ[AdicCompletion I R] AdicCompletion I R)
      (f.hom+g.hom) = _
    apply TensorProduct.AlgebraTensorModule.ext
    intro r m
    change r ⊗ₜ[R] (f.hom m + g.hom m) =
      r ⊗ₜ[R] f.hom m + r ⊗ₜ[R] g.hom m
    exact TensorProduct.tmul_add r (f.hom m) (g.hom m)

end VasiuICM
#print axioms VasiuICM.coefficientCompletionFunctor_additive
#print axioms VasiuICM.coefficientTensorCompletionFunctor_additive
