import RequestProject.Reuse.FiniteCoordinateAutomorphismReduction

noncomputable section
namespace VasiuICM
variable (A B : Type*) [CommRing A] [CommRing B] (f : A →+* B) (l t : Type*) [Fintype l] [Fintype t]

theorem finiteCoordinateAutomorphismReduction_eq_of_readback
    (U : ((l → A) × (t → A)) ≃ₗ[A] ((l → A) × (t → A)))
    (V : ((l → B) × (t → B)) ≃ₗ[B] ((l → B) × (t → B)))
    (h : ∀ v, finiteCoordinateReduction A B f l t (U v) = V (finiteCoordinateReduction A B f l t v)) :
    finiteCoordinateAutomorphismReduction A B f l t U = V := by
  apply LinearEquiv.toLinearMap_injective
  apply ((Pi.basisFun B l).prod (Pi.basisFun B t)).ext
  intro i
  have hh := (finiteCoordinateAutomorphismReduction_readback A B f l t U
    (((Pi.basisFun A l).prod (Pi.basisFun A t)) i)).symm.trans
      (h (((Pi.basisFun A l).prod (Pi.basisFun A t)) i))
  simpa only [finiteCoordinateReduction_basis] using! hh

end VasiuICM
