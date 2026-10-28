import RequestProject.Vasiu.CoefficientCompletionCochainFunctor
import Mathlib.RingTheory.AdicCompletion.AsTensorProduct

/-! The canonical tensor-by-completion to termwise-completion map, on
arbitrary modules and complexes. It is NOT asserted to be an isomorphism
on Laurent terms or their cohomology. -/
noncomputable section
universe u
open CategoryTheory
open scoped TensorProduct
namespace VasiuICM
variable (R : Type u) [CommRing R] (I : Ideal R)

def coefficientTensorCompletionFunctor :
    ModuleCat.{u} R ⥤ ModuleCat.{u} (AdicCompletion I R) where
  obj M := ModuleCat.of (AdicCompletion I R) (AdicCompletion I R ⊗[R] M)
  map f := ModuleCat.ofHom
    (TensorProduct.AlgebraTensorModule.map LinearMap.id f.hom)
  map_id M := by
    apply ModuleCat.hom_ext
    ext r m
    simp
  map_comp f g := by
    apply ModuleCat.hom_ext
    ext r m
    simp

instance coefficientTensorCompletionFunctor_preservesZero :
    (coefficientTensorCompletionFunctor R I).PreservesZeroMorphisms where
  map_zero M N := by
    apply ModuleCat.hom_ext
    change TensorProduct.AlgebraTensorModule.map
      (LinearMap.id : AdicCompletion I R →ₗ[AdicCompletion I R] AdicCompletion I R)
      (0 : M →ₗ[R] N) = 0
    apply TensorProduct.AlgebraTensorModule.ext
    intro r m
    simp

/-- The literal native `AdicCompletion.ofTensorProduct`, with its proved
naturality, not an arbitrarily selected equivalence. -/
def coefficientTensorToCompletion :
    coefficientTensorCompletionFunctor R I ⟶ coefficientCompletionFunctor R I where
  app M := ModuleCat.ofHom (AdicCompletion.ofTensorProduct I M)
  naturality {M N} f := by
    apply ModuleCat.hom_ext
    exact (AdicCompletion.ofTensorProduct_naturality I f.hom).symm

@[simp] theorem coefficientTensorToCompletion_tmul
    (M : ModuleCat.{u} R) (r : AdicCompletion I R) (m : M) :
    (coefficientTensorToCompletion R I).app M (r ⊗ₜ[R] m) =
      r • AdicCompletion.of I M m :=
  AdicCompletion.ofTensorProduct_tmul I M r m

/-- The ACTUAL canonical map of complexes; no exactness premise is needed
to define it. -/
def coefficientTensorToCompletedCochain
    (C : CochainComplex (ModuleCat.{u} R) ℕ) :
    ((coefficientTensorCompletionFunctor R I).mapHomologicalComplex
      (ComplexShape.up ℕ)).obj C ⟶ coefficientCompletedCochainComplex R I C :=
  ((coefficientTensorToCompletion R I).mapHomologicalComplex (ComplexShape.up ℕ)).app C

@[simp] theorem coefficientTensorToCompletedCochain_tmul
    (C : CochainComplex (ModuleCat.{u} R) ℕ) (q : ℕ)
    (r : AdicCompletion I R) (x : C.X q) :
    (coefficientTensorToCompletedCochain R I C).f q (r ⊗ₜ[R] x) =
      r • AdicCompletion.of I (C.X q) x :=
  AdicCompletion.ofTensorProduct_tmul I (C.X q) r x

end VasiuICM
#print axioms VasiuICM.coefficientTensorToCompletion
#print axioms VasiuICM.coefficientTensorToCompletedCochain
#print axioms VasiuICM.coefficientTensorToCompletedCochain_tmul
