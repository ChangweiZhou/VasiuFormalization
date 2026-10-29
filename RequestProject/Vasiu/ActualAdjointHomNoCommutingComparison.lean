import RequestProject.Vasiu.ActualAdjointHomQuotientProjection
import RequestProject.Vasiu.AdjointNoCommutingDescendedComparison

/-! The obstruction for the full actual algebraic adjoint Deligne-Hom orbit.
The rational action is literal conjugation, and the projection on adelic
representatives is the original adjoint quotient. Only the chosen geometric
invariant model at the exact principal-three level is ruled out in a commuting
comparison; no claim about corrected models or levels is made. -/
open CategoryTheory AlgebraicGeometry
namespace VasiuICM
open GL2Adjoint StandardModularAdjointGenericObject

theorem no_commuting_actualAdjointHom_comparison
    (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) :
    ¬ ∃ E : AdelicDoubleQuotient pgl2 actualAdjointHomRationalHodgeDomain
        (standardModularAdjointPrimeToPFiniteAdelicLevel p hp
          (ModularPrincipalLevelIndex.three p hp hp5)) ≃
        (Spec (CommRingCat.of ℂ) ⟶ Spec (CommRingCat.of adjointSubalgebra)),
      ∀ q, E (actualCoverToAdjointHomQuotient p hp hp5 q) =
        adjointComplexSchemePointMap (actualCoverQuotientComplexPointEquiv p hp hp5 q) := by
  rintro ⟨E, hcomm⟩
  apply no_commuting_descended_adjoint_comparison p hp hp5
  refine ⟨(actualAdjointHomQuotientEquiv p hp hp5).trans E, ?_⟩
  exact hcomm

#print axioms no_commuting_actualAdjointHom_comparison
end VasiuICM
