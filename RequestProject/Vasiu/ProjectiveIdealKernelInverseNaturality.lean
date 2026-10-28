import RequestProject.Vasiu.ProjectiveIdealKernelNaturality
import RequestProject.Vasiu.ProjectiveIdealGlobalSectionsKernelEquiv

/-! The produced gluing inverse respects the ORIGINAL subscheme restriction.
No completion comparison is assumed. The term-level maps are the actual
inclusion maps expressed in the checked quotient-Laurent chart coordinates. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance] globalQuotientCommRing globalQuotientAlgebra
  globalQuotientModule globalQuotientTermModule
variable (N : ℕ) (R : Type u) [CommRing R]
variable {I J : (Proj (MvPolynomial.homogeneousSubmodule (Fin N) R)).IdealSheafData}

theorem projectiveIdealKernelInclusion_cocycle (h : I ≤ J)
    (c : LinearMap.ker (projectiveIdealQuotientCechDifferentialLinear N R I 0)) :
    projectiveIdealQuotientCechInclusionMap N R h 0 c.val ∈
      LinearMap.ker (projectiveIdealQuotientCechDifferentialLinear N R J 0) := by
  let z := (projectiveIdealGlobalSectionsKernelEquiv N R I).symm c
  have hz : projectiveIdealGlobalToQuotient N R I z = c.val :=
    projectiveIdealGlobalSectionsKernelEquiv_symm_readback N R I c
  rw [← hz,projectiveIdealGlobalToQuotient_inclusion]
  exact (projectiveIdealGlobalToQuotientKernel N R J
    ((Scheme.IdealSheafData.inclusion h).appTop.hom z)).property

def projectiveIdealKernelInclusionMap (h : I ≤ J)
    (c : LinearMap.ker (projectiveIdealQuotientCechDifferentialLinear N R I 0)) :
    LinearMap.ker (projectiveIdealQuotientCechDifferentialLinear N R J 0) :=
  ⟨projectiveIdealQuotientCechInclusionMap N R h 0 c.val,
    projectiveIdealKernelInclusion_cocycle N R h c⟩

theorem projectiveIdealGlobalSectionsKernelEquiv_symm_inclusion (h : I ≤ J)
    (c : LinearMap.ker (projectiveIdealQuotientCechDifferentialLinear N R I 0)) :
    (projectiveIdealGlobalSectionsKernelEquiv N R J).symm
        (projectiveIdealKernelInclusionMap N R h c) =
      (Scheme.IdealSheafData.inclusion h).appTop.hom
        ((projectiveIdealGlobalSectionsKernelEquiv N R I).symm c) := by
  apply projectiveIdealGlobalToQuotient_injective N R J
  rw [projectiveIdealGlobalSectionsKernelEquiv_symm_readback]
  change projectiveIdealQuotientCechInclusionMap N R h 0 c.val = _
  rw [← projectiveIdealGlobalSectionsKernelEquiv_symm_readback N R I c,
    projectiveIdealGlobalToQuotient_inclusion]

end VasiuICM
#print axioms VasiuICM.projectiveIdealKernelInclusion_cocycle
#print axioms VasiuICM.projectiveIdealGlobalSectionsKernelEquiv_symm_inclusion
