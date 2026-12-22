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
    (fun q => ModuleCat.ofHom (projectiveIdealUnitQuotientTerm N R I q))
    (by intro q; simp only [orderedLaurentShiftedCochainComplex, projectiveIdealQuotientCechComplex, CochainComplex.of_d]; apply ModuleCat.hom_ext; apply LinearMap.ext; intro s
        exact (projectiveIdealUnitQuotientTerm_differential N R I q s).symm)

end VasiuICM
#print axioms VasiuICM.projectiveIdealUnitQuotientCochainProjection
