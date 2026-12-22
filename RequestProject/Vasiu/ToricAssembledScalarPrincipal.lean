import RequestProject.Vasiu.ScalarFiniteAdelePrincipalMatrix
import RequestProject.Vasiu.StandardModularToricClassSet
import RequestProject.Vasiu.AdjointPointKernelScalarUnits

namespace VasiuICM
open StandardModularMultiplicativePoints

/-- Recover full scalar congruence from the actual assembled toric level;
the missing p-component is reconstructed using p coprime to three. -/
theorem toricAssembled_unit_sub_one_multiple_three
    (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p)
    (g : MultiplicativeFiniteAdeleGroup.Points RationalFiniteAdeleRing)
    (hg : g ∈ multiplicativePrimeToPAssembledPrincipalSubgroup p hp 3) :
    finiteAdeleIntegralMultiple 3 ((unitOfPoint g : RationalFiniteAdeleRing) - 1) := by
  have hint : (unitOfPoint g : RationalFiniteAdeleRing) ∈
      rationalFiniteAdeleIntegralSet := hg.1.1
  have hx : (unitOfPoint g : RationalFiniteAdeleRing) - 1 ∈
      rationalFiniteAdeleIntegralSet := by
    rw [sub_eq_add_neg]
    exact RationalFiniteAdeleIntegralSet.add_mem hint
      (RationalFiniteAdeleIntegralSet.neg_mem RationalFiniteAdeleIntegralSet.one_mem)
  apply (finiteAdeleIntegralMultiple_iff_away p 3 hp
    (three_coprime_of_prime_five_le p hp hp5).symm (by decide) _ hx).mpr
  have haw := hg.2.2.1
  change awayFromPIntegralMultiple p hp 3
    (rationalFiniteAdeleAwayRestriction p hp (g (LaurentPolynomial.T 1)) - 1) at haw
  simpa only [map_sub, map_one, unitOfPoint_val] using! haw

/-- Actual scalar points of the toric production level lie in the actual
full GL₂ principal-three subgroup. -/
theorem toricAssembled_scalarPoint_mem_principal
    (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p)
    (g : MultiplicativeFiniteAdeleGroup.Points RationalFiniteAdeleRing)
    (hg : g ∈ multiplicativePrimeToPAssembledPrincipalSubgroup p hp 3) :
    GL2Adjoint.scalarPointHom RationalFiniteAdeleRing (unitOfPoint g) ∈
      generalLinearTwoFiniteAdelePrincipalLevel 3 := by
  change GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 2) ℚ
    (GL2Adjoint.scalarPointHom RationalFiniteAdeleRing (unitOfPoint g)) ∈
      generalLinearTwoMatrixPrincipalLevel 3
  rw [GL2Adjoint.scalarPointHom_matrix]
  exact scalarFiniteAdeleMatrix_mem_principal 3 (unitOfPoint g) hg.1.1 hg.1.2
    (toricAssembled_unit_sub_one_multiple_three p hp hp5 g hg)

#print axioms toricAssembled_unit_sub_one_multiple_three
#print axioms toricAssembled_scalarPoint_mem_principal
end VasiuICM
