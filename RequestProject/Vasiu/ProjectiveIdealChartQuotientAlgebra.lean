import RequestProject.Vasiu.PolynomialProjectiveChartScalar

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry HomogeneousLocalization
namespace VasiuICM
attribute [local instance] MvPolynomial.gradedAlgebra

/-- The quotient-to-actual-sections comparison preserves the ORIGINAL base
scalar action, not an action transported by the chosen equivalence. -/
theorem exists_projectiveIdealChart_quotient_sections_algEquiv
    {R σ : Type u} [CommRing R]
    (I : (Proj (MvPolynomial.homogeneousSubmodule σ R)).IdealSheafData) (i : σ) :
    letI := (generalHomogeneousCoordinateAwayConstants (R := R) i).toAlgebra
    letI := (I.subschemeι ≫ polynomialProjectiveSpaceToSpec σ R).sectionsAlgebra
      (I.subschemeι ⁻¹ᵁ Proj.basicOpen (MvPolynomial.homogeneousSubmodule σ R) (MvPolynomial.X i))
    ∃ E : (Away (MvPolynomial.homogeneousSubmodule σ R) (MvPolynomial.X i) ⧸
        projectiveIdealChart (MvPolynomial.homogeneousSubmodule σ R) I (MvPolynomial.X i)
          (MvPolynomial.isHomogeneous_X R i) one_pos) ≃ₐ[R]
        Γ(I.subscheme,I.subschemeι ⁻¹ᵁ Proj.basicOpen
          (MvPolynomial.homogeneousSubmodule σ R) (MvPolynomial.X i)),
      ∀ z, E (Ideal.Quotient.mk _ z) =
        projectiveIdealChartSectionMap (MvPolynomial.homogeneousSubmodule σ R) I
          (MvPolynomial.X i) (MvPolynomial.isHomogeneous_X R i) one_pos z := by
  letI := (generalHomogeneousCoordinateAwayConstants (R := R) i).toAlgebra
  letI := (I.subschemeι ≫ polynomialProjectiveSpaceToSpec σ R).sectionsAlgebra
    (I.subschemeι ⁻¹ᵁ Proj.basicOpen (MvPolynomial.homogeneousSubmodule σ R) (MvPolynomial.X i))
  obtain ⟨E,hE⟩ := exists_projectiveIdealChart_quotient_sections_equiv
    (MvPolynomial.homogeneousSubmodule σ R) I (MvPolynomial.X i)
    (MvPolynomial.isHomogeneous_X R i) one_pos
  let Ealg : _ ≃ₐ[R] _ :=
    { E with
      commutes' := by
        intro r
        change E (Ideal.Quotient.mk _ (generalHomogeneousCoordinateAwayConstants (R := R) i r)) = _
        rw [hE]
        exact projectiveIdealChartSectionMap_constant_structure σ R I i r }
  exact ⟨Ealg,hE⟩

end VasiuICM
#print axioms VasiuICM.exists_projectiveIdealChart_quotient_sections_algEquiv
