import RequestProject.Vasiu.AdjointCommutingComparisonObstruction
import RequestProject.Vasiu.AdjointComplexPointNoninjectivity

/-! The actual principal-three projection for the produced descended Hodge
domain cannot commute with the existing geometric invariant-quotient map under
any adjoint complex-point equivalence. This says nothing about an unconstructed
identification with a different adjoint Hodge datum or a corrected level. -/
open CategoryTheory AlgebraicGeometry
namespace VasiuICM
open GL2Adjoint StandardModularAdjointGenericObject

theorem no_commuting_descended_adjoint_comparison
    (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) :
    ¬ ∃ E : AdelicDoubleQuotient pgl2 adjointRationalHodgeDomain
        (standardModularAdjointPrimeToPFiniteAdelicLevel p hp
          (ModularPrincipalLevelIndex.three p hp hp5)) ≃
        (Spec (CommRingCat.of ℂ) ⟶ Spec (CommRingCat.of adjointSubalgebra)),
      ∀ q, E (adjointPrincipalThreeQuotientProjection p hp hp5 q) =
        adjointComplexSchemePointMap (actualCoverQuotientComplexPointEquiv p hp hp5 q) := by
  rintro ⟨E, hcomm⟩
  exact adjointComplexSchemePointMap_not_injective
    (adjointComplexSchemePointMap_injective_of_commuting_comparison p hp hp5 E hcomm)

#print axioms no_commuting_descended_adjoint_comparison
end VasiuICM
