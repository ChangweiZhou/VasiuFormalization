import RequestProject.Vasiu.ProjectiveIdealPowerQuotientCochainComparison

/-! The actual projective coefficient-thickening cochain comparisons
commute with the ORIGINAL ideal-power transitions. No inverse-limit or
completion operation is introduced. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance] globalQuotientCommRing globalQuotientAlgebra
  globalQuotientModule globalQuotientTermModule
variable (N : ℕ) (R : Type u) [CommRing R]
variable (I : (Proj (MvPolynomial.homogeneousSubmodule (Fin N) R)).IdealSheafData)
variable (a : Ideal R)

theorem projectiveIdealPowerQuotientCochainIso_hom_f (n q : ℕ) :
    ((projectiveIdealPowerQuotientCochainIso N R I a n).hom.f q).hom =
      (projectiveIdealPowerQuotientTermEquiv N R I a n q).toLinearMap := rfl

theorem coefficientAdicCochainTransition_component
    (C : CochainComplex (ModuleCat.{u} R) ℕ) {m n : ℕ} (h : m ≤ n) (q : ℕ) :
    ((coefficientAdicCochainTransition R a C h).f q).hom =
      Submodule.factorPow a (C.X q) h := rfl


end VasiuICM
#print axioms VasiuICM.projectiveIdealPowerQuotientCochainIso_hom_f
#print axioms VasiuICM.coefficientAdicCochainTransition_component
