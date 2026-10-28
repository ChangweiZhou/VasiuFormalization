import RequestProject.Vasiu.ProjectiveIdealQuotientHomologyFinite
import RequestProject.Vasiu.ProjectiveIdealOrderedGlobalLinear

/-! Actual global structure sections of every original projective closed
subscheme are finite over the noetherian coefficient ring. The module action
is its original structural sectionsAlgebra; the finite quotient-kernel is
produced from finite homogeneous syzygies, not assumed. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance] quotientCommRing quotientAlgebra quotientModule quotientTermModule
variable (N : ℕ) (R : Type u) [CommRing R] [IsNoetherianRing R]
variable (I : (Proj (MvPolynomial.homogeneousSubmodule (Fin N) R)).IdealSheafData)

theorem projectiveIdealGlobalSections_finite (hN : 0 < N) :
    letI := (I.subschemeι ≫ polynomialProjectiveStructure N R).sectionsAlgebra ⊤
    Module.Finite R Γ(I.subscheme,⊤) := by
  letI := (I.subschemeι ≫ polynomialProjectiveStructure N R).sectionsAlgebra ⊤
  let K := LinearMap.ker ((projectiveIdealQuotientCechComplex N R I).d 0 1).hom
  letI : Module.Finite R K := projectiveIdealQuotientCechZeroKernel_finite N R I hN
  letI : IsNoetherian R K := isNoetherian_of_isNoetherianRing_of_finite R K
  have hd : ((projectiveIdealQuotientCechComplex N R I).d 0 1).hom =
      projectiveIdealQuotientCechDifferentialLinear N R I 0 := by
    exact projectiveIdealQuotientCechComplex_d N R I 0
  have hfinite : Module.Finite R (LinearMap.ker
      (projectiveIdealQuotientCechDifferentialLinear N R I 0)) := by
    rw [← hd]
    exact inferInstanceAs (Module.Finite R K)
  letI := hfinite
  letI : IsNoetherian R (LinearMap.ker (projectiveIdealQuotientCechDifferentialLinear N R I 0)) :=
    isNoetherian_of_isNoetherianRing_of_finite R
      (LinearMap.ker (projectiveIdealQuotientCechDifferentialLinear N R I 0))
  exact Module.Finite.of_injective (projectiveIdealGlobalToQuotientKernel N R I)
    (projectiveIdealGlobalToQuotientKernel_injective N R I)

end VasiuICM
#print axioms VasiuICM.projectiveIdealGlobalSections_finite
