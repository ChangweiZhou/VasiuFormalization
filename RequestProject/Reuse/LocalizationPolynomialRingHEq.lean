import RequestProject.Reuse.PolynomialSemiringCoherence
noncomputable section
namespace VasiuICM

theorem localization_polynomial_commRing_heq (A : Type*) [CommRing A]
    (S : Submonoid A) [OreLocalization.OreSet S] :
    HEq
      (show CommRing (@Polynomial (OreLocalization S A)
          (OreLocalization.instCommRing (R := A) (S := S)).toCommSemiring.toSemiring) from
        @AddMonoidAlgebra.commRing (OreLocalization S A) ℕ (OreLocalization.instCommRing (R := A) (S := S)) _)
      (show CommRing (@Polynomial (OreLocalization S A)
          (OreLocalization.instSemiring (R := A) (S := S))) from
        @AddMonoidAlgebra.commRing (OreLocalization S A) ℕ (OreLocalization.instCommRing (R := A) (S := S)) _) := by
  rfl
end VasiuICM
#print axioms VasiuICM.localization_polynomial_commRing_heq
