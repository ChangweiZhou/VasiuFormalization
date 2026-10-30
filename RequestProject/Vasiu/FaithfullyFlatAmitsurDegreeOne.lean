import RequestProject.Vasiu.AmitsurCoefficientContractingHomotopy

/-! Genuine degree-one Amitsur exactness with arbitrary module coefficients.
This corrects module-valued Čech cocycles; no derivation cocycle or lifted
étale cover is silently supplied or inferred. -/
noncomputable section
open TensorProduct
namespace VasiuICM.FaithfullyFlatAmitsurCoefficients
universe u
variable (R S : Type u) [CommRing R] [CommRing S] [Algebra R S]
variable (M : Type u) [AddCommGroup M] [Module R M]
variable [Module.FaithfullyFlat R S]

theorem exact_degreeOne :
    Function.Exact (differentialZero R S M) (differentialOne R S M) :=
  (Module.FaithfullyFlat.lTensor_exact_iff_exact R S _ _).mp
    (exact_degreeOne_after_tensor R S M)

theorem exists_correction_of_degreeOne_cocycle
    (x : S ⊗[R] (S ⊗[R] M)) (hx : differentialOne R S M x = 0) :
    ∃ y : S ⊗[R] M, differentialZero R S M y = x :=
  (exact_degreeOne R S M x).mp hx

end VasiuICM.FaithfullyFlatAmitsurCoefficients
#print axioms VasiuICM.FaithfullyFlatAmitsurCoefficients.exact_degreeOne
#print axioms VasiuICM.FaithfullyFlatAmitsurCoefficients.exists_correction_of_degreeOne_cocycle
