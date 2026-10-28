import RequestProject.Vasiu.LocalizedPointedCubicModelPayload

/-! Transport the actual cubic model across a pointed carrier isomorphism.
The coefficients and cubic target are unchanged. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM.AbelianSchemeCore
attribute [local instance] MvPolynomial.gradedAlgebra

theorem pointedCubicModel_of_pointed_carrier_iso
    {T : Scheme.{u}} [IsAffine T] (A B : AbelianSchemeCore T)
    (e : A.carrier ≅ B.carrier) (he : e.hom ≫ B.hom = A.hom)
    (hpoint : A.one ≫ e.hom = B.one)
    (hmodel : HasPointedHomogeneousFilteredCubicModel B) :
    HasPointedHomogeneousFilteredCubicModel A := by
  obtain ⟨a1,a2,a3,a4,a6,φ,hiso,hover,hφpoint⟩ := hmodel
  letI : IsIso φ := hiso
  refine ⟨a1,a2,a3,a4,a6,e.hom ≫ φ,inferInstance,?_,?_⟩
  · rw [Category.assoc,hover,he]
  · rw [← Category.assoc,hpoint,hφpoint]

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.pointedCubicModel_of_pointed_carrier_iso
