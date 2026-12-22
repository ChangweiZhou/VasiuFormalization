import RequestProject.Vasiu.FiniteCoefficientBaseChangeDiagram

/-! Upgrade a fixed-model equality to an actual later-stage law using both
pullback projections and explicit naturality of the SAME law maps. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
namespace VasiuICM
variable {D R : Type u} [CommRing D] [CommRing R] [Algebra D R]
  {X Y : Scheme.{u}} (p : X ⟶ Spec (.of D)) (q : Y ⟶ Spec (.of D))
  {k j : (FiniteCoefficientIndex D R)ᵒᵖ} (h : k ⟶ j)

theorem coefficient_stage_law_of_fixedModel_equality
    (oldL oldR : finiteCoefficientBaseChangeObj q j ⟶ finiteCoefficientBaseChangeObj p j)
    (newL newR : finiteCoefficientBaseChangeObj q k ⟶ finiteCoefficientBaseChangeObj p k)
    (hL : newL ≫ finiteCoefficientBaseChangeTransition p h =
      finiteCoefficientBaseChangeTransition q h ≫ oldL)
    (hR : newR ≫ finiteCoefficientBaseChangeTransition p h =
      finiteCoefficientBaseChangeTransition q h ≫ oldR)
    (hbase : newL ≫ pullback.snd _ _ = newR ≫ pullback.snd _ _)
    (heq : finiteCoefficientBaseChangeTransition q h ≫ oldL ≫ pullback.fst _ _ =
      finiteCoefficientBaseChangeTransition q h ≫ oldR ≫ pullback.fst _ _) :
    newL = newR := by
  apply pullback.hom_ext
  · have hf := finiteCoefficientBaseChangeTransition_fst p h
    calc
      newL ≫ pullback.fst _ _ =
          (newL ≫ finiteCoefficientBaseChangeTransition p h) ≫ pullback.fst _ _ := by
        rw [Category.assoc,hf]
      _ = (finiteCoefficientBaseChangeTransition q h ≫ oldL) ≫ pullback.fst _ _ := by rw [hL]
      _ = (finiteCoefficientBaseChangeTransition q h ≫ oldR) ≫ pullback.fst _ _ := by
        simpa only [Category.assoc] using! heq
      _ = newR ≫ pullback.fst _ _ := by rw [← hR,Category.assoc,hf]
  · exact hbase

end VasiuICM
#print axioms VasiuICM.coefficient_stage_law_of_fixedModel_equality
