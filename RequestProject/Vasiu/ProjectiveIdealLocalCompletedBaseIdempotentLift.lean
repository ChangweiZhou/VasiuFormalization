import RequestProject.Vasiu.LocalCompletionPointFamilyRestriction
import RequestProject.Vasiu.ProjectiveIdealCompletedBaseIdempotentLift

/-! An original closed-fibre idempotent lifts to the localization of the
completed base at the produced residue point. Existence only is asserted
here; no noetherianity of the completion or its localization is assumed. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM
attribute [local instance] MvPolynomial.gradedAlgebra
variable (N : ℕ) (B : Type u) [CommRing B] [IsLocalRing B] [IsNoetherianRing B]
variable (I : (Proj (MvPolynomial.homogeneousSubmodule (Fin N) B)).IdealSheafData)

theorem projectiveIdealLocalCompletedBase_exists_idempotent (hN : 0 < N)
    (e : Γ(idealPowerFamily (IsLocalRing.maximalIdeal B)
      (I.subschemeι ≫ polynomialProjectiveStructure N B) 0,⊤))
    (he : IsIdempotentElem e) :
    ∃ s : Γ(localCompletionPointFamily B
        (I.subschemeι ≫ polynomialProjectiveStructure N B),⊤),
      IsIdempotentElem s ∧
        (localCompletionPointFamilyPowerZeroRestriction B
          (I.subschemeι ≫ polynomialProjectiveStructure N B)).appTop.hom s = e := by
  obtain ⟨s,hs,hunique⟩ := projectiveIdealCompletedBase_existsUnique_idempotent
    N B I (IsLocalRing.maximalIdeal B) hN e he
  refine ⟨(localCompletionPointFamilyToCompleted B _).appTop.hom s,
    hs.1.map _, ?_⟩
  exact (localCompletionPointFamilyPowerZeroRestriction_section B _ s).trans hs.2

end VasiuICM
#print axioms VasiuICM.projectiveIdealLocalCompletedBase_exists_idempotent
