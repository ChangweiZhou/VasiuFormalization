import RequestProject.Vasiu.ProjectiveIdealQuotientCochainTransition
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance] globalQuotientCommRing globalQuotientAlgebra
  globalQuotientModule globalQuotientTermModule
variable (N : ℕ) (R : Type u) [CommRing R]
variable {I J K : (Proj (MvPolynomial.homogeneousSubmodule (Fin N) R)).IdealSheafData}

theorem projectiveIdealQuotientTransitionLinear_comp_apply (h : I ≤ J) (k : J ≤ K)
    (q : ℕ) (s : ProjectiveIdealQuotientCechTerm N R I q) :
    projectiveIdealQuotientTransitionLinear N R k q
      (projectiveIdealQuotientTransitionLinear N R h q s) =
        projectiveIdealQuotientTransitionLinear N R (h.trans k) q s := by
  funext S
  obtain ⟨b,hb⟩ := Ideal.Quotient.mk_surjective (s S)
  change projectiveIdealLaurentInclusionQuotient N R k _ _
    (projectiveIdealLaurentInclusionQuotient N R h _ _ (s S)) =
      projectiveIdealLaurentInclusionQuotient N R (h.trans k) _ _ (s S)
  rw [← hb]
  rfl
end VasiuICM
#print axioms VasiuICM.projectiveIdealQuotientTransitionLinear_comp_apply
