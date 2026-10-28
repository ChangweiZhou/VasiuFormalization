import RequestProject.Vasiu.ProjectiveIdealPowerQuotientCochainComparison
import RequestProject.Vasiu.ProjectiveIdealPowerGlobalSectionsKernel

/-! Actual finite-level global sections of the original coefficient thickenings
are the zero-kernels of the coefficient quotients of the original projective
quotient Cech complex. No inverse-limit or completion claim. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM

private def kernelEquivOfLinearEquivs {R : Type*} [CommRing R]
    {M M' L L' : Type*} [AddCommGroup M] [AddCommGroup M']
    [AddCommGroup L] [AddCommGroup L'] [Module R M] [Module R M']
    [Module R L] [Module R L']
    (d : M →ₗ[R] L) (d' : M' →ₗ[R] L')
    (e : M ≃ₗ[R] M') (f : L ≃ₗ[R] L')
    (h : ∀ x, d' (e x) = f (d x)) : LinearMap.ker d ≃ₗ[R] LinearMap.ker d' where
  toFun x := ⟨e x, by change d' (e x) = 0; rw [h,x.property,map_zero]⟩
  invFun y := ⟨e.symm y, by
    change d (e.symm y) = 0
    apply f.injective
    rw [map_zero,← h,e.apply_symm_apply]
    exact y.property⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x)
  right_inv y := Subtype.ext (e.apply_symm_apply y)
  map_add' x y := Subtype.ext (map_add e (x : M) (y : M))
  map_smul' r x := Subtype.ext (map_smul e r (x : M))

attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance] globalQuotientCommRing globalQuotientAlgebra
  globalQuotientModule globalQuotientTermModule
variable (N : ℕ) (R : Type u) [CommRing R]
variable (I : (Proj (MvPolynomial.homogeneousSubmodule (Fin N) R)).IdealSheafData)
variable (a : Ideal R)

def projectiveIdealPowerAdicKernelEquiv (n : ℕ) :
    LinearMap.ker ((coefficientAdicCochainQuotient R a
      (projectiveIdealQuotientCechComplex N R I) (n+1)).d 0 1).hom ≃ₗ[R]
    LinearMap.ker (projectiveIdealQuotientCechDifferentialLinear N R
      (projectiveIdealPowerKernel N R I a n) 0) :=
  kernelEquivOfLinearEquivs _ _
    (projectiveIdealPowerQuotientTermEquiv N R I a n 0)
    (projectiveIdealPowerQuotientTermEquiv N R I a n 1) (by
      intro x
      have hc := (projectiveIdealPowerQuotientCochainIso N R I a n).hom.comm 0 1
      have hx := ConcreteCategory.congr_hom hc x
      change ((projectiveIdealQuotientCechComplex N R
          (projectiveIdealPowerKernel N R I a n)).d 0 1).hom
          (projectiveIdealPowerQuotientTermEquiv N R I a n 0 x) =
        projectiveIdealPowerQuotientTermEquiv N R I a n 1
          (((coefficientAdicCochainQuotient R a
            (projectiveIdealQuotientCechComplex N R I) (n+1)).d 0 1).hom x) at hx
      rw [projectiveIdealQuotientCechComplex_d] at hx
      exact hx)

def projectiveIdealPowerAdicGlobalSectionsKernelEquiv (n : ℕ) :
    letI := (projectiveIdealPowerOriginalStructure N R I a n).sectionsAlgebra ⊤
    Γ(idealPowerFamily a (I.subschemeι ≫ polynomialProjectiveStructure N R) n,⊤) ≃ₗ[R]
      LinearMap.ker ((coefficientAdicCochainQuotient R a
        (projectiveIdealQuotientCechComplex N R I) (n+1)).d 0 1).hom := by
  letI := (projectiveIdealPowerOriginalStructure N R I a n).sectionsAlgebra ⊤
  exact (projectiveIdealPowerGlobalSectionsKernelEquiv N R I a n).trans
    (projectiveIdealPowerAdicKernelEquiv N R I a n).symm

theorem projectiveIdealPowerAdicGlobalSectionsKernelEquiv_readback (n : ℕ)
    (z : Γ(idealPowerFamily a (I.subschemeι ≫ polynomialProjectiveStructure N R) n,⊤)) :
    projectiveIdealPowerAdicKernelEquiv N R I a n
      (projectiveIdealPowerAdicGlobalSectionsKernelEquiv N R I a n z) =
        projectiveIdealPowerGlobalSectionsKernelEquiv N R I a n z :=
  (projectiveIdealPowerAdicKernelEquiv N R I a n).apply_symm_apply _

end VasiuICM
#print axioms VasiuICM.projectiveIdealPowerAdicGlobalSectionsKernelEquiv
#print axioms VasiuICM.projectiveIdealPowerAdicGlobalSectionsKernelEquiv_readback
