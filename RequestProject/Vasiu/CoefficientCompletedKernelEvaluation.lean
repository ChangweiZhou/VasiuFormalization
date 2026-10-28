import RequestProject.Vasiu.CoefficientCompletedKernelFamilies
noncomputable section
universe u
open CategoryTheory
namespace VasiuICM
variable (R : Type u) [CommRing R] (a : Ideal R)
variable (C : CochainComplex (ModuleCat.{u} R) ℕ)

def coefficientCompletedKernelEvaluation (n : ℕ)
    (y : LinearMap.ker ((coefficientCompletedUnderlyingCochainComplex R a C).d 0 1).hom) :
    LinearMap.ker ((coefficientAdicCochainQuotient R a C (n+1)).d 0 1).hom :=
  ⟨y.val.val (n+1), by
    change ((coefficientAdicCochainQuotient R a C (n+1)).d 0 1).hom (y.val.val (n+1)) = 0
    rw [← coefficientCompleted_d_eval,y.property]
    rfl⟩

theorem coefficientCompletedKernelEvaluation_transition {m n : ℕ} (h : m ≤ n)
    (y : LinearMap.ker ((coefficientCompletedUnderlyingCochainComplex R a C).d 0 1).hom) :
    Submodule.factorPow a (C.X 0) (Nat.add_le_add_right h 1)
      (coefficientCompletedKernelEvaluation R a C n y).val =
        (coefficientCompletedKernelEvaluation R a C m y).val :=
  y.val.property (Nat.add_le_add_right h 1)

end VasiuICM
#print axioms VasiuICM.coefficientCompletedKernelEvaluation
#print axioms VasiuICM.coefficientCompletedKernelEvaluation_transition
