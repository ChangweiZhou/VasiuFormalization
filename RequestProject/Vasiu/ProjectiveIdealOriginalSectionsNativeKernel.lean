import RequestProject.Vasiu.ProjectiveIdealCompletedSectionsToTower
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance] globalQuotientCommRing globalQuotientAlgebra
  globalQuotientModule globalQuotientTermModule projectiveIdealOriginalSectionsAlgebra
variable (N : ℕ) (R : Type u) [CommRing R]
variable (I : (Proj (MvPolynomial.homogeneousSubmodule (Fin N) R)).IdealSheafData)

def projectiveIdealOriginalSectionsNativeKernelEquiv :
    Γ(I.subscheme,⊤) ≃ₗ[R] LinearMap.ker ((projectiveIdealQuotientCechComplex N R I).d 0 1).hom :=
  (projectiveIdealGlobalSectionsKernelEquiv N R I).trans
    (LinearEquiv.ofEq _ _ (congrArg LinearMap.ker
      (projectiveIdealQuotientCechComplex_d N R I 0).symm))

theorem projectiveIdealOriginalSectionsNativeKernelEquiv_inclusion :
    (LinearMap.ker ((projectiveIdealQuotientCechComplex N R I).d 0 1).hom).subtype.comp
      (projectiveIdealOriginalSectionsNativeKernelEquiv N R I).toLinearMap =
        projectiveIdealOriginalSectionsCocycleLinear N R I := by
  apply LinearMap.ext
  intro z
  rfl

end VasiuICM
#print axioms VasiuICM.projectiveIdealOriginalSectionsNativeKernelEquiv_inclusion
