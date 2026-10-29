import RequestProject.Vasiu.ActualModularCoverAlgebraicUniformization
import RequestProject.Vasiu.StandardModularAdelicPeriodSwap

/-! Exact principal-level normalization by actual integral finite-adelic
points. This identifies the genuine conjugate level, not its chosen model. -/
noncomputable section
namespace VasiuICM
open ModularCurveShimura StandardModularPeriodUniformization

 theorem principalThree_integral_conjugate_mem
    (t : generalLinearTwoFiniteAdeleIntegralLevel) (u : FiniteAdelicGL2)
    (hu : u ∈ generalLinearTwoFiniteAdelePrincipalLevel 3) :
    t.val * u * t.val⁻¹ ∈ generalLinearTwoFiniteAdelePrincipalLevel 3 := by
  let v : generalLinearTwoFiniteAdeleIntegralLevel := ⟨u,hu.1⟩
  have hv : v ∈ integralPointModThree.ker := by
    rw [integralPointModThree_ker]
    exact hu
  have hc : t * v * t⁻¹ ∈ integralPointModThree.ker := by
    change integralPointModThree (t * v * t⁻¹) = 1
    have hv' : integralPointModThree v = 1 := hv
    simp only [map_mul,map_inv,hv',mul_one,mul_inv_cancel]
  rw [integralPointModThree_ker] at hc
  exact hc

 theorem principalThree_integral_conjugate_iff
    (t : generalLinearTwoFiniteAdeleIntegralLevel) (u : FiniteAdelicGL2) :
    t.val * u * t.val⁻¹ ∈ generalLinearTwoFiniteAdelePrincipalLevel 3 ↔
      u ∈ generalLinearTwoFiniteAdelePrincipalLevel 3 := by
  constructor
  · intro h
    have hh := principalThree_integral_conjugate_mem t⁻¹ _ h
    simpa only [Subgroup.coe_inv,inv_inv,mul_assoc,inv_mul_cancel_left,
      mul_inv_cancel, inv_mul_cancel, mul_one] using hh
  · exact principalThree_integral_conjugate_mem t u

 theorem principalThree_level_conjugate_eq
    (H : FiniteAdelicLevel rationalGroup)
    (hH : H.subgroup = generalLinearTwoFiniteAdelePrincipalLevel 3)
    (t : generalLinearTwoFiniteAdeleIntegralLevel) : H.conjugate t.val = H := by
  cases H with
  | mk H =>
    cases hH
    apply congrArg FiniteAdelicLevel.mk
    apply Subgroup.ext
    intro u
    exact principalThree_integral_conjugate_iff t u

 theorem actualModularCoverLevel_conjugate_swap
    (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) :
    ((StandardModularActualGenericBoundary.actualModularCoverComplexIndex p hp hp5).level.conjugate
      adelicSwapPoint.val) =
      (StandardModularActualGenericBoundary.actualModularCoverComplexIndex p hp hp5).level := by
  apply principalThree_level_conjugate_eq
  exact standardModularCoverPrimeToPFiniteAdelicLevel_subgroup_eq_principal p hp
    (ModularPrincipalLevelIndex.three p hp hp5)

end VasiuICM
#print axioms VasiuICM.actualModularCoverLevel_conjugate_swap
