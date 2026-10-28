import RequestProject.Vasiu.PolynomialProjectiveGlobalOrderedLinear
import RequestProject.Vasiu.OrderedLaurentH0KernelFinite
import Mathlib.RingTheory.Noetherian.Basic

/-! Actual polynomial projective global sections are finite over a noetherian
base: the original structural R-action injects into the produced finite
ordered weight-zero H0 kernel. No finiteness of Gamma is assumed. This does
not assert coherent cohomology finiteness for projective closed subschemes. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM
attribute [local instance] MvPolynomial.gradedAlgebra
variable (N : ℕ) (R : Type u) [CommRing R]

local instance : Algebra R Γ(PolynomialProjectiveScheme N R,⊤) := polynomialProjectiveGlobalAlgebra N R

theorem polynomialProjectiveGlobalToOrderedWeightZero_cocycle
    (z : Γ(PolynomialProjectiveScheme N R,⊤)) :
    orderedLaurentWeightDifferential R N 1 0
      (polynomialProjectiveGlobalToOrderedWeightZero N R z) = 0 := by
  funext S
  apply Subtype.ext
  have h := polynomialProjectiveCechToLaurent_differential N R
    (polynomialProjectiveGlobalRestriction N R z) S
  rw [polynomialProjectiveGlobalRestriction_cocycle] at h
  simp only [polynomialProjectiveCechToLaurent,Pi.zero_apply,map_zero] at h
  exact h.symm

def polynomialProjectiveGlobalToOrderedKernel :
    Γ(PolynomialProjectiveScheme N R,⊤) →ₗ[R]
      LinearMap.ker (orderedLaurentWeightDifferential R N 1 0) :=
  (polynomialProjectiveGlobalToOrderedWeightZero N R).codRestrict _
    (polynomialProjectiveGlobalToOrderedWeightZero_cocycle N R)

theorem polynomialProjectiveGlobalToOrderedKernel_injective :
    Function.Injective (polynomialProjectiveGlobalToOrderedKernel N R) := by
  intro z w h
  apply polynomialProjectiveGlobalRestriction_injective N R
  funext S
  apply (polynomialProjectiveOverlapLaurentEquiv N (orderedLaurentCoordinateSet S) R
    (orderedLaurentCoordinateSet_nonempty S)).injective
  exact congrFun (congrArg Subtype.val h) S

theorem polynomialProjectiveGlobalSections_finite [IsNoetherianRing R] (hN : 0 < N) :
    Module.Finite R Γ(PolynomialProjectiveScheme N R,⊤) := by
  letI : Module.Finite R (LinearMap.ker (orderedLaurentWeightDifferential R N 1 0)) :=
    orderedLaurentH0Kernel_finite R hN 0
  letI : IsNoetherian R (LinearMap.ker (orderedLaurentWeightDifferential R N 1 0)) :=
    isNoetherian_of_isNoetherianRing_of_finite R (LinearMap.ker (orderedLaurentWeightDifferential R N 1 0))
  exact Module.Finite.of_injective (polynomialProjectiveGlobalToOrderedKernel N R)
    (polynomialProjectiveGlobalToOrderedKernel_injective N R)

end VasiuICM
#print axioms VasiuICM.polynomialProjectiveGlobalToOrderedKernel_injective
#print axioms VasiuICM.polynomialProjectiveGlobalSections_finite
