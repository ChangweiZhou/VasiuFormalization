import RequestProject.Vasiu.StandardModularGL2PrincipalLevel

-- Mathlib v4.31: instance search on adic completions of Q is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: unfolding adic completions of Q is slower.
set_option maxHeartbeats 1000000

namespace VasiuICM

/-- Integral scalar units give actual integral GL₂ matrices, including inverse
integrality. No finite-adele field structure is assumed. -/
theorem scalarFiniteAdeleMatrix_integral (u : RationalFiniteAdeleRingˣ)
    (hu : (u : RationalFiniteAdeleRing) ∈ rationalFiniteAdeleIntegralSet)
    (hui : ((u⁻¹ : RationalFiniteAdeleRingˣ) : RationalFiniteAdeleRing) ∈
      rationalFiniteAdeleIntegralSet) :
    generalLinearTwoMatrixIntegral (Matrix.GeneralLinearGroup.scalar (Fin 2) u) := by
  constructor
  · intro i j
    change (if i = j then (u : RationalFiniteAdeleRing) else 0) ∈
      rationalFiniteAdeleIntegralSet
    split_ifs
    · exact hu
    · exact RationalFiniteAdeleIntegralSet.zero_mem
  · intro i j
    change (if i = j then ((u⁻¹ : RationalFiniteAdeleRingˣ) : RationalFiniteAdeleRing)
      else 0) ∈ rationalFiniteAdeleIntegralSet
    split_ifs
    · exact hui
    · exact RationalFiniteAdeleIntegralSet.zero_mem

/-- Scalar congruence to one gives actual matrix principal-level membership. -/
theorem scalarFiniteAdeleMatrix_mem_principal (N : ℕ) (u : RationalFiniteAdeleRingˣ)
    (hu : (u : RationalFiniteAdeleRing) ∈ rationalFiniteAdeleIntegralSet)
    (hui : ((u⁻¹ : RationalFiniteAdeleRingˣ) : RationalFiniteAdeleRing) ∈
      rationalFiniteAdeleIntegralSet)
    (hc : finiteAdeleIntegralMultiple N ((u : RationalFiniteAdeleRing) - 1)) :
    Matrix.GeneralLinearGroup.scalar (Fin 2) u ∈ generalLinearTwoMatrixPrincipalLevel N := by
  refine ⟨scalarFiniteAdeleMatrix_integral u hu hui, ?_⟩
  intro i j
  change finiteAdeleIntegralMultiple N
    ((if i = j then (u : RationalFiniteAdeleRing) else 0) - if i = j then 1 else 0)
  split_ifs
  · exact hc
  · simpa using! FiniteAdeleIntegralMultiple.zero N

#print axioms scalarFiniteAdeleMatrix_integral
#print axioms scalarFiniteAdeleMatrix_mem_principal
end VasiuICM
