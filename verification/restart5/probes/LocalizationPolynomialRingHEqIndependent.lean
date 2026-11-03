import RequestProject.Reuse.LocalizationPolynomialRingHEq
example (A : Type*) [CommRing A]
    (S : Submonoid A) [OreLocalization.OreSet S] :
    HEq
      (show CommRing (@Polynomial (OreLocalization S A)
          (OreLocalization.instCommRing (R := A) (S := S)).toCommSemiring.toSemiring) from
        @Polynomial.commRing (OreLocalization S A) (OreLocalization.instCommRing (R := A) (S := S)))
      (show CommRing (@Polynomial (OreLocalization S A)
          (OreLocalization.instSemiring (R := A) (S := S))) from
        @Polynomial.commRing (OreLocalization S A) (OreLocalization.instCommRing (R := A) (S := S))) := VasiuICM.localization_polynomial_commRing_heq A S
#print axioms VasiuICM.localization_polynomial_commRing_heq
