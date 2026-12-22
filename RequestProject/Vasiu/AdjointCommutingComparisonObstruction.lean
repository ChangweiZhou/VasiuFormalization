import RequestProject.Vasiu.AdjointPrincipalThreeQuotientProjection
import RequestProject.Vasiu.AdjointComplexSchemePointFibres

/-! Conditional obstruction, not an adjoint comparison. A supplied comparison
for the produced descended Hodge quotient, commuting with the actual cover
projection, would force injectivity of the actual geometric deck quotient. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
namespace VasiuICM
open GL2Adjoint ModularCurveShimura CanonicalShimuraModel
open StandardModularLevelThreeGenericScheme StandardModularAdjointGenericObject
open StandardModularFineLevelThreeScheme

variable (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p)
local notation "HC" => standardModularCoverPrimeToPFiniteAdelicLevel p hp
  (ModularPrincipalLevelIndex.three p hp hp5)
local notation "HA" => standardModularAdjointPrimeToPFiniteAdelicLevel p hp
  (ModularPrincipalLevelIndex.three p hp hp5)

/-- The existing cover uniformization, with its actual underlying Spec map. -/
def actualCoverQuotientComplexPointEquiv :
    AdelicDoubleQuotient gl2 modularRationalHodgeDomain HC ≃
      (Spec (CommRingCat.of ℂ) ⟶ Spec (CommRingCat.of CoordinateRing)) :=
  let U := (modularAdelicDoubleQuotientEquiv HC).trans
    (fineLevelThreeComplexUniformization p hp hp5).equiv
  { toFun := fun q => (U q).val
    invFun := fun x => U.symm ⟨x, complexToRationalBase_unique _⟩
    left_inv := fun q => by
      apply U.injective
      exact (U.apply_symm_apply _).trans (Subtype.ext rfl)
    right_inv := fun x => congrArg Subtype.val (U.apply_symm_apply _) }

/-- An explicitly supplied commuting adjoint comparison for the produced
Hodge quotient forces the actual scheme-point projection to be injective. -/
theorem adjointComplexSchemePointMap_injective_of_commuting_comparison
    (E : AdelicDoubleQuotient pgl2 adjointRationalHodgeDomain HA ≃
      (Spec (CommRingCat.of ℂ) ⟶ Spec (CommRingCat.of adjointSubalgebra)))
    (hcomm : ∀ q,
      E (adjointPrincipalThreeQuotientProjection p hp hp5 q) =
        adjointComplexSchemePointMap (actualCoverQuotientComplexPointEquiv p hp hp5 q)) :
    Function.Injective adjointComplexSchemePointMap := by
  intro x y hxy
  let U := actualCoverQuotientComplexPointEquiv p hp hp5
  have h : E (adjointPrincipalThreeQuotientProjection p hp hp5 (U.symm x)) =
      E (adjointPrincipalThreeQuotientProjection p hp hp5 (U.symm y)) := by
    rw [hcomm, hcomm]
    simpa only [U, Equiv.apply_symm_apply] using! hxy
  have hq := adjointPrincipalThreeQuotientProjection_injective p hp hp5 (E.injective h)
  exact U.symm.injective hq

#print axioms actualCoverQuotientComplexPointEquiv
#print axioms adjointComplexSchemePointMap_injective_of_commuting_comparison
end VasiuICM
