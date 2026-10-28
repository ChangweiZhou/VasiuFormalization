import RequestProject.Vasiu.ProjectiveIdealGlobalSectionsKernelGluing
import RequestProject.Vasiu.ProjectiveIdealOrderedGlobalLinear

/-! The original structural global-section module is the literal kernel of
the actual ordered quotient-Laurent Cech differential. The inverse is produced
by native sheaf gluing; no noetherian hypothesis or comparison axiom is used. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance] globalQuotientCommRing globalQuotientAlgebra
  globalQuotientModule globalQuotientTermModule
private theorem projectiveKernelAddEquiv_zero {A B : Type*}
    [AddCommGroup A] [AddCommGroup B] (e : A ≃+ B) : e 0 = 0 := map_zero e

variable (N : ℕ) (R : Type u) [CommRing R]
variable (I : (Proj (MvPolynomial.homogeneousSubmodule (Fin N) R)).IdealSheafData)

local instance kernelWeightZeroSelfModule (S : Finset (Fin N)) :
    Module (partialLaurentWeightComponent N S R 0)
      (partialLaurentWeightComponent N S R 0) := Semiring.toModule

local instance kernelOrderedWeightZeroSelfModules (m : ℕ) :
    ∀ S : OrderedLaurentIndex N m,
      Module (partialLaurentWeightComponent N (orderedLaurentCoordinateSet S) R 0)
        (partialLaurentWeightComponent N (orderedLaurentCoordinateSet S) R 0) :=
  fun S => kernelWeightZeroSelfModule N R (orderedLaurentCoordinateSet S)

theorem projectiveIdealGlobalToQuotientKernel_surjective :
    Function.Surjective (projectiveIdealGlobalToQuotientKernel N R I) := by
  letI := (I.subschemeι ≫ polynomialProjectiveStructure N R).sectionsAlgebra ⊤
  intro c
  let s := (projectiveIdealCechQuotientEquiv N R I 0).symm c.val
  have hc : projectiveIdealQuotientCechDifferential N R I c.val = 0 := c.property
  have hs : projectiveIdealCechDifferential N R I s = 0 := by
    apply (projectiveIdealCechQuotientEquiv N R I 1).injective
    rw [projectiveKernelAddEquiv_zero
      (A := ProjectiveIdealCechTerm N R I 1)
      (B := ProjectiveIdealQuotientCechTerm N R I 1)
      (projectiveIdealCechQuotientEquiv N R I 1),
      projectiveIdealCechQuotientEquiv_differential]
    change projectiveIdealQuotientCechDifferential N R I
      ((projectiveIdealCechQuotientEquiv N R I 0)
        ((projectiveIdealCechQuotientEquiv N R I 0).symm c.val)) = 0
    rw [(projectiveIdealCechQuotientEquiv N R I 0).apply_symm_apply]
    exact hc
  obtain ⟨z,hz⟩ := projectiveIdealGlobalRestriction_surjective_cocycles N R I s hs
  refine ⟨z,?_⟩
  apply Subtype.ext
  change projectiveIdealCechQuotientEquiv N R I 0
    (projectiveIdealGlobalRestriction N R I z) = c.val
  rw [hz]
  exact (projectiveIdealCechQuotientEquiv N R I 0).apply_symm_apply c.val

def projectiveIdealGlobalSectionsKernelEquiv :
    letI := (I.subschemeι ≫ polynomialProjectiveStructure N R).sectionsAlgebra ⊤
    Γ(I.subscheme,⊤) ≃ₗ[R]
      LinearMap.ker (projectiveIdealQuotientCechDifferentialLinear N R I 0) := by
  letI := (I.subschemeι ≫ polynomialProjectiveStructure N R).sectionsAlgebra ⊤
  exact LinearEquiv.ofBijective (projectiveIdealGlobalToQuotientKernel N R I)
    ⟨projectiveIdealGlobalToQuotientKernel_injective N R I,
      projectiveIdealGlobalToQuotientKernel_surjective N R I⟩

@[simp] theorem projectiveIdealGlobalSectionsKernelEquiv_apply
    (z : Γ(I.subscheme,⊤)) :
    (projectiveIdealGlobalSectionsKernelEquiv N R I z).val =
      projectiveIdealGlobalToQuotient N R I z := rfl

@[simp] theorem projectiveIdealGlobalSectionsKernelEquiv_symm_readback
    (c : LinearMap.ker (projectiveIdealQuotientCechDifferentialLinear N R I 0)) :
    projectiveIdealGlobalToQuotient N R I
      ((projectiveIdealGlobalSectionsKernelEquiv N R I).symm c) = c.val :=
  congrArg Subtype.val ((projectiveIdealGlobalSectionsKernelEquiv N R I).apply_symm_apply c)

end VasiuICM
#print axioms VasiuICM.projectiveIdealGlobalToQuotientKernel_surjective
#print axioms VasiuICM.projectiveIdealGlobalSectionsKernelEquiv
