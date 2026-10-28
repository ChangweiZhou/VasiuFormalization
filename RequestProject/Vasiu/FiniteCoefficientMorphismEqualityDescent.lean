import RequestProject.Vasiu.FiniteCoefficientBaseChangeQcqs

/-! Equality of the SAME stage morphisms descends along the actual coefficient
inverse system. Only quasi-compactness of the source and local finite type of
the target are used; no equality at the output stage is assumed. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
namespace VasiuICM
variable {D R : Type u} [CommRing D] [CommRing R] [Algebra D R]

theorem finite_coefficient_stage_morphisms_eventually_equal
    {X Y : Scheme.{u}} (p : X ⟶ Spec (.of D)) (q : Y ⟶ Spec (.of D))
    [QuasiCompact p] [LocallyOfFiniteType q]
    (i : (FiniteCoefficientIndex D R)ᵒᵖ)
    (a b : finiteCoefficientBaseChangeObj p i ⟶ Y)
    (ha : a ≫ q = pullback.fst _ _ ≫ p)
    (hb : b ≫ q = pullback.fst _ _ ≫ p)
    (hab : finiteCoefficientBaseChangeProjection p i ≫ a =
      finiteCoefficientBaseChangeProjection p i ≫ b) :
    ∃ (j : (FiniteCoefficientIndex D R)ᵒᵖ) (h : j ⟶ i),
      finiteCoefficientBaseChangeTransition p h ≫ a =
        finiteCoefficientBaseChangeTransition p h ≫ b := by
  exact Scheme.exists_hom_comp_eq_comp_of_locallyOfFiniteType
    (finiteCoefficientBaseChangeDiagram (R := R) p)
    (finiteCoefficientBaseChangeToFixedBase p) q
    (finiteCoefficientBaseChangeCone p) (finiteCoefficientBaseChangeConeIsLimit p)
    a b ha.symm hb.symm hab

end VasiuICM
#print axioms VasiuICM.finite_coefficient_stage_morphisms_eventually_equal
