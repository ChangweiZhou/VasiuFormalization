import RequestProject.Reuse.BasisReductionLinearEquiv

noncomputable section
namespace VasiuICM
variable (A B : Type*) [CommRing A] [CommRing B] (f : A →+* B) (l t : Type*) [Fintype l] [Fintype t]

theorem finiteCoordinateReduction_basis (i : l ⊕ t) :
    finiteCoordinateReduction A B f l t (((Pi.basisFun A l).prod (Pi.basisFun A t)) i) =
      ((Pi.basisFun B l).prod (Pi.basisFun B t)) i := by
  classical
  cases i with
  | inl i =>
      apply Prod.ext <;> funext j
      · by_cases h : j=i
        · subst j; simp [finiteCoordinateReduction,Pi.basisFun_apply]
        · simp [finiteCoordinateReduction,Pi.basisFun_apply,h,Ne.symm h]
      · simp [finiteCoordinateReduction]
  | inr i =>
      apply Prod.ext <;> funext j
      · simp [finiteCoordinateReduction]
      · by_cases h : j=i
        · subst j; simp [finiteCoordinateReduction,Pi.basisFun_apply]
        · simp [finiteCoordinateReduction,Pi.basisFun_apply,h,Ne.symm h]

def finiteCoordinateAutomorphismReduction
    (U : ((l → A) × (t → A)) ≃ₗ[A] ((l → A) × (t → A))) :
    ((l → B) × (t → B)) ≃ₗ[B] ((l → B) × (t → B)) :=
  basisReductionLinearEquiv A B f _ _ ((Pi.basisFun A l).prod (Pi.basisFun A t))
    ((Pi.basisFun B l).prod (Pi.basisFun B t)) (finiteCoordinateReduction A B f l t)
    (finiteCoordinateReduction_basis A B f l t) U

theorem finiteCoordinateAutomorphismReduction_readback
    (U : ((l → A) × (t → A)) ≃ₗ[A] ((l → A) × (t → A))) (v : (l → A) × (t → A)) :
    finiteCoordinateReduction A B f l t (U v) =
      finiteCoordinateAutomorphismReduction A B f l t U (finiteCoordinateReduction A B f l t v) :=
  (basisReductionLinearEquiv_reduction A B f _ _ ((Pi.basisFun A l).prod (Pi.basisFun A t))
    ((Pi.basisFun B l).prod (Pi.basisFun B t)) (finiteCoordinateReduction A B f l t)
    (finiteCoordinateReduction_basis A B f l t) U v).symm

end VasiuICM
