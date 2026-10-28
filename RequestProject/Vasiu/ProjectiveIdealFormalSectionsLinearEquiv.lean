import RequestProject.Vasiu.ProjectiveIdealOriginalSectionsNativeKernel
import RequestProject.Vasiu.CoefficientCompletedCocycleBijective
import RequestProject.Vasiu.ProjectiveIdealCohomologyCompletionEquiv
import RequestProject.Vasiu.ProjectiveIdealGlobalSectionsFinite

/-! Degree-zero formal functions for the ORIGINAL projective closed subscheme:
its completed structural Γ maps bijectively to compatible ACTUAL thickening
sections. All native H0 comparison and finite-Γ inputs are produced. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance] globalQuotientCommRing globalQuotientAlgebra
  globalQuotientModule globalQuotientTermModule projectiveIdealOriginalSectionsAlgebra
  projectiveIdealPowerSectionsAlgebra
variable (N : ℕ) (R : Type u) [CommRing R] [IsNoetherianRing R]
variable (I : (Proj (MvPolynomial.homogeneousSubmodule (Fin N) R)).IdealSheafData)
variable (a : Ideal R)

theorem projectiveIdealCompletedSectionsToKernel_bijective (hN : 0 < N) :
    Function.Bijective (projectiveIdealCompletedSectionsToKernel N R I a) := by
  letI : Module.Finite R Γ(I.subscheme,⊤) := projectiveIdealGlobalSections_finite N R I hN
  exact coefficientCompletedCocycleLinear_bijective_of_theta R a
    (projectiveIdealQuotientCechComplex N R I) Γ(I.subscheme,⊤)
    (projectiveIdealOriginalSectionsCocycleLinear N R I)
    (projectiveIdealOriginalSectionsCocycleLinear_d N R I)
    (projectiveIdealOriginalSectionsNativeKernelEquiv N R I)
    (projectiveIdealOriginalSectionsNativeKernelEquiv_inclusion N R I)
    (projectiveIdealQuotient_theta_isIso_of_noetherian N R I a hN 0)

theorem projectiveIdealCompletedSectionsToTower_bijective (hN : 0 < N) :
    Function.Bijective (projectiveIdealCompletedSectionsToTower N R I a) :=
  (projectiveIdealPowerCompatibleSectionsCompletedKernelLinearEquiv N R I a).symm.bijective.comp
    (projectiveIdealCompletedSectionsToKernel_bijective N R I a hN)

def projectiveIdealFormalSectionsLinearEquiv (hN : 0 < N) :
    AdicCompletion a Γ(I.subscheme,⊤) ≃ₗ[R]
      projectiveIdealPowerCompatibleSectionsSubmodule N R I a :=
  LinearEquiv.ofBijective (projectiveIdealCompletedSectionsToTower N R I a)
    (projectiveIdealCompletedSectionsToTower_bijective N R I a hN)

end VasiuICM
#print axioms VasiuICM.projectiveIdealCompletedSectionsToTower_bijective
#print axioms VasiuICM.projectiveIdealFormalSectionsLinearEquiv
