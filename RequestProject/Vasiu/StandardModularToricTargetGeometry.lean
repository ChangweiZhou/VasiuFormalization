import RequestProject.Vasiu.StandardModularZariskiClosure

/-!
# Smoothness of the represented modular toric target

This file records the first geometric property of the exact standard model
needed on the `GL₂ × Gₘ` target path.  The proof is on the represented
coordinate algebra: the Laurent coordinate is a localization of a polynomial
algebra, and the direct-product coordinate is its tensor product with the
`GL₂` coordinate.  No reductivity conclusion is drawn here.
-/

namespace VasiuICM

open scoped TensorProduct

/- Smoothness is stable for the actual direct-product carrier used by the
   modular models.  The local scalar-tower instance is needed because the
   pinned Laurent-polynomial API does not register this tower automatically. -/
theorem directProduct_isSmooth
    {R : Type} [CommRing R]
    {G H : AffineGroupHopf R}
    (hG : G.IsSmooth) (hH : H.IsSmooth) :
    (AffineGroupHopf.directProduct G H).IsSmooth := by
  letI : Algebra.Smooth R G.Coord := hG
  letI : Algebra.Smooth R H.Coord := hH
  change Algebra.Smooth R (G.Coord ⊗[R] H.Coord)
  exact Algebra.Smooth.comp R G.Coord (G.Coord ⊗[R] H.Coord)

/- The represented multiplicative group is smooth by the polynomial
   presentation and the actual localization instance for Laurent polynomials. -/
theorem multiplicativeGroup_isSmooth
    (R : Type) [CommRing R] :
    (AffineGroupHopf.multiplicativeGroup R).IsSmooth := by
  letI : Algebra.Smooth R (Polynomial R) := by
    exact ⟨inferInstance, inferInstance⟩
  letI : Algebra.Smooth (Polynomial R) (LaurentPolynomial R) :=
    Algebra.Smooth.of_isLocalization_Away Polynomial.X
  letI : IsScalarTower R (Polynomial R) (LaurentPolynomial R) :=
    ⟨by
      intro r f z
      simp only [Algebra.smul_def]
      rw [map_mul, ← mul_assoc]
      congr 1
      simp⟩
  change Algebra.Smooth R (LaurentPolynomial R)
  exact Algebra.Smooth.comp R (Polynomial R) (LaurentPolynomial R)

/- The exact fixed `GL₂ × Gₘ` integral model has smooth coordinate algebra. -/
theorem standardToricTargetModel_isSmooth
    (p : ℕ) (hp : p.Prime) :
    (FixedStandardIntegralModelAtP.generalLinearTwoTimesMultiplicative p hp).model.IsSmooth := by
  change (AffineGroupHopf.directProduct
    (GeneralLinearCoordinate.affineGroup (Fin 2) (IntLocalizedAt p hp))
    (AffineGroupHopf.multiplicativeGroup (IntLocalizedAt p hp))).IsSmooth
  exact directProduct_isSmooth
    (StandardModularZariskiClosure.generalLinearTwo_isSmooth
      (IntLocalizedAt p hp))
    (multiplicativeGroup_isSmooth (IntLocalizedAt p hp))

end VasiuICM
