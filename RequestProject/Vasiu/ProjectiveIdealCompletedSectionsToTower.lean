import RequestProject.Vasiu.ProjectiveIdealPowerCompletedKernelLinearEquiv
import RequestProject.Vasiu.CoefficientCompletedCocycleLinear

/-! Canonical map from completion of ORIGINAL structural global sections
to compatible sections of the ACTUAL coefficient thickenings. This map is
constructed but NOT asserted bijective or algebraizing. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance] globalQuotientCommRing globalQuotientAlgebra
  globalQuotientModule globalQuotientTermModule projectiveIdealPowerSectionsAlgebra
variable (N : ℕ) (R : Type u) [CommRing R]
variable (I : (Proj (MvPolynomial.homogeneousSubmodule (Fin N) R)).IdealSheafData)
variable (a : Ideal R)

def projectiveIdealOriginalSectionsAlgebra : Algebra R Γ(I.subscheme,⊤) :=
  (I.subschemeι ≫ polynomialProjectiveStructure N R).sectionsAlgebra ⊤
attribute [local instance] projectiveIdealOriginalSectionsAlgebra

def projectiveIdealOriginalSectionsCocycleLinear :
    Γ(I.subscheme,⊤) →ₗ[R] (projectiveIdealQuotientCechComplex N R I).X 0 :=
  (LinearMap.ker (projectiveIdealQuotientCechDifferentialLinear N R I 0)).subtype.comp
    (projectiveIdealGlobalSectionsKernelEquiv N R I).toLinearMap

theorem projectiveIdealOriginalSectionsCocycleLinear_d :
    ((projectiveIdealQuotientCechComplex N R I).d 0 1).hom.comp
      (projectiveIdealOriginalSectionsCocycleLinear N R I) = 0 := by
  apply LinearMap.ext
  intro z
  change ((projectiveIdealQuotientCechComplex N R I).d 0 1).hom
    (projectiveIdealGlobalSectionsKernelEquiv N R I z).val = 0
  rw [projectiveIdealQuotientCechComplex_d]
  exact (projectiveIdealGlobalSectionsKernelEquiv N R I z).property

def projectiveIdealCompletedSectionsToKernel :
    AdicCompletion a Γ(I.subscheme,⊤) →ₗ[R]
      LinearMap.ker ((coefficientCompletedUnderlyingCochainComplex R a
        (projectiveIdealQuotientCechComplex N R I)).d 0 1).hom :=
  coefficientCompletedCocycleLinear R a (projectiveIdealQuotientCechComplex N R I)
    Γ(I.subscheme,⊤) (projectiveIdealOriginalSectionsCocycleLinear N R I)
      (projectiveIdealOriginalSectionsCocycleLinear_d N R I)

def projectiveIdealCompletedSectionsToTower :
    AdicCompletion a Γ(I.subscheme,⊤) →ₗ[R]
      projectiveIdealPowerCompatibleSectionsSubmodule N R I a :=
  (projectiveIdealPowerCompatibleSectionsCompletedKernelLinearEquiv N R I a).symm.toLinearMap.comp
    (projectiveIdealCompletedSectionsToKernel N R I a)

theorem projectiveIdealCompletedSectionsToKernel_coordinate
    (x : AdicCompletion a Γ(I.subscheme,⊤)) (n : ℕ) :
    (projectiveIdealCompletedSectionsToKernel N R I a x).val.val (n+1) =
      (projectiveIdealOriginalSectionsCocycleLinear N R I).reduceModIdeal (a^(n+1))
        (x.val (n+1)) :=
  coefficientCompletedCocycleLinear_val R a (projectiveIdealQuotientCechComplex N R I)
    Γ(I.subscheme,⊤) (projectiveIdealOriginalSectionsCocycleLinear N R I)
      (projectiveIdealOriginalSectionsCocycleLinear_d N R I) x (n+1)

end VasiuICM
#print axioms VasiuICM.projectiveIdealCompletedSectionsToTower
#print axioms VasiuICM.projectiveIdealCompletedSectionsToKernel_coordinate
