import RequestProject.Vasiu.ProjectiveIdealPowerCompatibleSectionsModule
import RequestProject.Vasiu.LinearMapOfSeparatingCoordinates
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

def projectiveIdealPowerSectionsTowerCoordinate (n : ℕ) :
    projectiveIdealPowerCompatibleSectionsSubmodule N R I a →ₗ[R]
      LinearMap.ker ((coefficientAdicCochainQuotient R a
        (projectiveIdealQuotientCechComplex N R I) (n+1)).d 0 1).hom :=
  (projectiveIdealPowerAdicGlobalSectionsKernelEquiv N R I a n).toLinearMap.comp
    ((LinearMap.proj n).comp (projectiveIdealPowerCompatibleSectionsSubmodule N R I a).subtype)

def projectiveIdealPowerCompletedKernelCoordinate (n : ℕ) :
    LinearMap.ker ((coefficientCompletedUnderlyingCochainComplex R a
      (projectiveIdealQuotientCechComplex N R I)).d 0 1).hom →ₗ[R]
        (coefficientAdicCochainQuotient R a (projectiveIdealQuotientCechComplex N R I) (n+1)).X 0 :=
  (((coefficientCompletedCochainEvaluation R a
    (projectiveIdealQuotientCechComplex N R I) (n+1)).f 0).hom).comp
    (LinearMap.ker ((coefficientCompletedUnderlyingCochainComplex R a
      (projectiveIdealQuotientCechComplex N R I)).d 0 1).hom).subtype

theorem projectiveIdealPowerCompletedKernelCoordinate_separates
    (x y : LinearMap.ker ((coefficientCompletedUnderlyingCochainComplex R a
      (projectiveIdealQuotientCechComplex N R I)).d 0 1).hom)
    (h : ∀ n, projectiveIdealPowerCompletedKernelCoordinate N R I a n x =
      projectiveIdealPowerCompletedKernelCoordinate N R I a n y) : x = y := by
  apply Subtype.ext
  apply coefficientCompletion_ext_successor R a
    ((projectiveIdealQuotientCechComplex N R I).X 0)
  exact h

def projectiveIdealPowerSectionsTowerToCompletedKernelLinear :
    projectiveIdealPowerCompatibleSectionsSubmodule N R I a →ₗ[R]
      LinearMap.ker ((coefficientCompletedUnderlyingCochainComplex R a
        (projectiveIdealQuotientCechComplex N R I)).d 0 1).hom :=
  linearMapOfSeparatingCoordinates
    (projectiveIdealPowerCompletedKernelCoordinate N R I a)
    (projectiveIdealPowerCompletedKernelCoordinate_separates N R I a)
    (fun z => projectiveIdealPowerSectionsTowerToCompletedKernel N R I a ⟨z.val,z.property⟩)
    (fun n => (LinearMap.ker ((coefficientAdicCochainQuotient R a
      (projectiveIdealQuotientCechComplex N R I) (n+1)).d 0 1).hom).subtype.comp
        (projectiveIdealPowerSectionsTowerCoordinate N R I a n))
    (fun n z => projectiveIdealPowerSectionsTowerToCompletedKernel_readback N R I a
      ⟨z.val,z.property⟩ n)

def projectiveIdealPowerCompatibleSectionsCompletedKernelLinearEquiv :
    projectiveIdealPowerCompatibleSectionsSubmodule N R I a ≃ₗ[R]
      LinearMap.ker ((coefficientCompletedUnderlyingCochainComplex R a
        (projectiveIdealQuotientCechComplex N R I)).d 0 1).hom :=
  LinearEquiv.ofBijective (projectiveIdealPowerSectionsTowerToCompletedKernelLinear N R I a)
    (projectiveIdealPowerCompatibleSectionsCompletedKernelEquiv N R I a).bijective

end VasiuICM
#print axioms VasiuICM.projectiveIdealPowerCompatibleSectionsCompletedKernelLinearEquiv
