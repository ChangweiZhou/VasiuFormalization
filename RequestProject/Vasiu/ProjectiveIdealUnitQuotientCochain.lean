import RequestProject.Vasiu.ProjectiveIdealUnitQuotientTerms
import RequestProject.Vasiu.ProjectiveIdealQuotientCechComplex

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM
attribute [local instance] MvPolynomial.gradedAlgebra
variable (N : ℕ) (R : Type u) [CommRing R]
variable (I : (Proj (MvPolynomial.homogeneousSubmodule (Fin N) R)).IdealSheafData)

attribute [local instance] quotientCommRing quotientAlgebra quotientModule quotientTermModule

/-- The actual rank-one free Laurent complex maps onto the SAME ordered
quotient-chart complex by the canonical pointwise quotient maps. -/
def projectiveIdealUnitQuotientCochainProjection :
    orderedLaurentShiftedCochainComplex R N (fun _ : Unit => 0) 0 ⟶
      projectiveIdealQuotientCechComplex N R I :=
  CochainComplex.ofHom
    (fun q => ModuleCat.of R (OrderedLaurentShiftedTerm R N (fun _ : Unit => 0) 0 (q+1)))
    (fun q => ModuleCat.ofHom (orderedLaurentShiftedDifferential R N (fun _ : Unit => 0) 0 (q+1)))
    (by intro q; apply ModuleCat.hom_ext; apply LinearMap.ext; intro s
        exact orderedLaurentShiftedDifferential_sq R N (fun _ : Unit => 0) 0 (q+1) s)
    (fun q => ModuleCat.of R (ProjectiveIdealQuotientCechTerm N R I q))
    (fun q => ModuleCat.ofHom (projectiveIdealQuotientCechDifferentialLinear N R I q))
    (by intro q; apply ModuleCat.hom_ext; apply LinearMap.ext; intro s
        exact (projectiveIdealQuotientCechDifferentialLinear_sq N R I q s).trans
          (LinearMap.map_zero (projectiveIdealOrderedQuotientMap N R I (q+2))))
    (fun q => ModuleCat.ofHom (projectiveIdealUnitQuotientTerm N R I q))
    (by intro q; apply ModuleCat.hom_ext; apply LinearMap.ext; intro s
        exact (projectiveIdealUnitQuotientTerm_differential N R I q s).symm)

end VasiuICM
#print axioms VasiuICM.projectiveIdealUnitQuotientCochainProjection
