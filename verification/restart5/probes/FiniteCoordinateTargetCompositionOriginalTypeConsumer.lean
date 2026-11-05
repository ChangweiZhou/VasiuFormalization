import RequestProject.Reuse.FiniteCoordinateTargetComposition
noncomputable section
namespace FiniteCoordinateTargetCompositionConsumer
open VasiuICM
universe uA uB uC uL uT
variable (A : Type uA) (B : Type uB) (C : Type uC)
  [CommRing A] [CommRing B] [CommRing C]
  (f : A →+* B) (g : B →+* C) (h : A →+* C)
  (l : Type uL) (t : Type uT)


theorem consume_finiteCoordinateReduction_comp_apply (hgf : ∀ a, g (f a) = h a)
    (v : (l → A) × (t → A)) :
    finiteCoordinateReduction B C g l t (finiteCoordinateReduction A B f l t v) =
      finiteCoordinateReduction A C h l t v := by
  exact VasiuICM.finiteCoordinateReduction_comp_apply A B C f g h l t hgf v

theorem consume_finiteCoordinateAutomorphismReduction_target_comp [Fintype l] [Fintype t]
    (hgf : ∀ a, g (f a) = h a)
    (U : ((l → A) × (t → A)) ≃ₗ[A] ((l → A) × (t → A))) :
    finiteCoordinateAutomorphismReduction A C h l t U =
      finiteCoordinateAutomorphismReduction B C g l t
        (finiteCoordinateAutomorphismReduction A B f l t U) := by
  exact VasiuICM.finiteCoordinateAutomorphismReduction_target_comp A B C f g h l t hgf U

end FiniteCoordinateTargetCompositionConsumer
