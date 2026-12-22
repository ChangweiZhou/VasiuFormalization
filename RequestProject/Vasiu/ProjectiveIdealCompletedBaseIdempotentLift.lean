import RequestProject.Vasiu.ProjectiveIdealCompletedBaseFormalRestriction
import RequestProject.Vasiu.ProjectiveIdealFormalIdempotentLift

/-! Actual lifting of a quotient-fibre idempotent to global sections of the
SAME original project's completed BASE CHANGE. This is not a lift over the
uncompleted base, and does not assume Γ/aΓ equals fibre Γ. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance] projectiveIdealOriginalSectionsAlgebra
variable (N : ℕ) (R : Type u) [CommRing R] [IsNoetherianRing R]
variable (I : (Proj (MvPolynomial.homogeneousSubmodule (Fin N) R)).IdealSheafData)
variable (a : Ideal R)

theorem projectiveIdealCompletedBase_existsUnique_idempotent (hN : 0 < N)
    (e : Γ(idealPowerFamily a (I.subschemeι ≫ polynomialProjectiveStructure N R) 0,⊤))
    (he : IsIdempotentElem e) :
    ∃! s : Γ(coefficientCompletedFamily a
        (I.subschemeι ≫ polynomialProjectiveStructure N R),⊤),
      IsIdempotentElem s ∧
        (coefficientCompletedFamilyPowerRestriction a
          (I.subschemeι ≫ polynomialProjectiveStructure N R) 0).appTop.hom s = e := by
  obtain ⟨E,hE⟩ := projectiveIdealCompletedBaseSections_formalRestriction N R I a hN
  have h := idempotent_unique_lift_of_ringEquiv E
    ((projectiveIdealPowerCompatibleSectionsRingEvaluation N R I a 0).comp
      (projectiveIdealCompletedRingSectionsHom N R I a)) e
    (projectiveIdeal_existsUnique_formal_idempotent N R I a hN e he)
  change ∃! s, IsIdempotentElem s ∧
    (projectiveIdealCompletedRingSectionsHom N R I a (E s)).val 0 = e at h
  simpa only [hE] using! h

end VasiuICM
#print axioms VasiuICM.projectiveIdealCompletedBase_existsUnique_idempotent
