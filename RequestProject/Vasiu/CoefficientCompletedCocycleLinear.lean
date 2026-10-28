import RequestProject.Vasiu.CoefficientCompletionCochainEvaluation

/-! Completing an actual linear cocycle map yields an actual completed
cocycle map, with the original R-action retained by scalar restriction. -/
noncomputable section
universe u
open CategoryTheory
namespace VasiuICM
variable (R : Type u) [CommRing R] (a : Ideal R)
variable (C : CochainComplex (ModuleCat.{u} R) ℕ)
variable (M : Type u) [AddCommGroup M] [Module R M]

def coefficientCompletedCocycleLinear (f : M →ₗ[R] C.X 0)
    (hf : ((C.d 0 1).hom).comp f = 0) :
    AdicCompletion a M →ₗ[R]
      LinearMap.ker ((coefficientCompletedUnderlyingCochainComplex R a C).d 0 1).hom where
  toFun x := ⟨AdicCompletion.map a f x, by
    change AdicCompletion.map a (C.d 0 1).hom (AdicCompletion.map a f x) = 0
    rw [AdicCompletion.map_comp_apply,hf,AdicCompletion.map_zero,LinearMap.zero_apply]⟩
  map_add' x y := Subtype.ext (map_add (AdicCompletion.map a f) x y)
  map_smul' r x := by
    apply Subtype.ext
    change AdicCompletion.map a f (r • x) =
      (algebraMap R (AdicCompletion a R) r) • AdicCompletion.map a f x
    rw [algebraMap_smul]
    exact map_smul ((AdicCompletion.map a f).restrictScalars R) r x

@[simp] theorem coefficientCompletedCocycleLinear_val (f : M →ₗ[R] C.X 0)
    (hf : ((C.d 0 1).hom).comp f = 0) (x : AdicCompletion a M) (n : ℕ) :
    (coefficientCompletedCocycleLinear R a C M f hf x).val.val n =
      f.reduceModIdeal (a^n) (x.val n) :=
  AdicCompletion.map_val_apply a f x

end VasiuICM
#print axioms VasiuICM.coefficientCompletedCocycleLinear
#print axioms VasiuICM.coefficientCompletedCocycleLinear_val
