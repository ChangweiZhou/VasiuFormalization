import RequestProject.Vasiu.ToricAssembledScalarPrincipal

namespace VasiuICM
open StandardModularMultiplicativePoints

/-- The scalar toric level is contained in the exact production cover level,
using the proved assembled/full principal-level equality. -/
theorem toricAssembled_scalarPoint_mem_coverLevel
    (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p)
    (g : MultiplicativeFiniteAdeleGroup.Points RationalFiniteAdeleRing)
    (hg : g ∈ multiplicativePrimeToPAssembledPrincipalSubgroup p hp 3) :
    GL2Adjoint.scalarPointHom RationalFiniteAdeleRing (unitOfPoint g) ∈
      (standardModularCoverPrimeToPFiniteAdelicLevel p hp
        (ModularPrincipalLevelIndex.three p hp hp5)).subgroup := by
  rw [standardModularCoverPrimeToPFiniteAdelicLevel_subgroup_eq_principal]
  exact toricAssembled_scalarPoint_mem_principal p hp hp5 g hg

#print axioms toricAssembled_scalarPoint_mem_coverLevel
end VasiuICM
