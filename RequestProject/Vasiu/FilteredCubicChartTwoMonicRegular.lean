import RequestProject.Vasiu.FilteredWeierstrassCubic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Algebra.Polynomial.Degree.SmallDegree

/-! The monic chart-two presentation has regular coefficient v over EVERY
commutative base. The identification with the literal homogeneous chart is
not asserted here; it must retain the actual ratio readbacks. -/
noncomputable section
universe u v w
open Polynomial
namespace VasiuICM

/-- A scalar regular on the coefficient ring remains regular on an algebra
with an actual module basis; no integral-domain assumption is used. -/
theorem algebraMap_mem_nonZeroDivisors_of_basis
    {R : Type u} {B : Type v} {ι : Type w}
    [CommRing R] [CommRing B] [Algebra R B]
    (b : Module.Basis ι R B) (r : R) (hr : r ∈ nonZeroDivisors R) :
    algebraMap R B r ∈ nonZeroDivisors B := by
  apply mem_nonZeroDivisors_iff_right.mpr
  intro z hz
  have hs : r • z = 0 := by simpa only [Algebra.smul_def,mul_comm] using! hz
  apply b.repr.injective
  ext i
  have hc : r * b.repr z i = 0 := by
    simpa only [map_smul,map_zero,Finsupp.smul_apply,smul_eq_mul,Finsupp.zero_apply]
      using congrArg (fun x : B => b.repr x i) hs
  simpa only [map_zero,Finsupp.zero_apply] using!
    (mem_nonZeroDivisors_iff.mp hr).1 (b.repr z i) hc

/-- The literal nested polynomial: outer variable u, inner coefficient
variable v. It is the negative of F(v,u,1). -/
def filteredCubicChartTwoMonicPolynomial {R : Type u} [CommRing R]
    (a1 a2 a3 a4 a6 : R) : (Polynomial R)[X] :=
  X^3 +
    (C (C a2 * X) * X^2 +
      C (C a1 * X + C a4 * X^2) * X +
      C (C a3 * X^2 + C a6 * X^3 - X))

theorem filteredCubicChartTwoMonicPolynomial_monic
    {R : Type u} [CommRing R] (a1 a2 a3 a4 a6 : R) :
    (filteredCubicChartTwoMonicPolynomial a1 a2 a3 a4 a6).Monic := by
  apply monic_X_pow_add
  exact degree_quadratic_lt

/-- The image of the actual coefficient variable is regular in the monic
cubic quotient. The basis is produced by native monic polynomial division. -/
theorem filteredCubicChartTwoMonicQuotient_v_regular
    {R : Type u} [CommRing R] (a1 a2 a3 a4 a6 : R) :
    let P := filteredCubicChartTwoMonicPolynomial a1 a2 a3 a4 a6
    algebraMap (Polynomial R) (AdjoinRoot P) X ∈ nonZeroDivisors (AdjoinRoot P) := by
  dsimp only
  exact algebraMap_mem_nonZeroDivisors_of_basis
    (AdjoinRoot.powerBasis' (filteredCubicChartTwoMonicPolynomial_monic a1 a2 a3 a4 a6)).basis
    X Polynomial.monic_X.mem_nonZeroDivisors

end VasiuICM
#print axioms VasiuICM.algebraMap_mem_nonZeroDivisors_of_basis
#print axioms VasiuICM.filteredCubicChartTwoMonicPolynomial_monic
#print axioms VasiuICM.filteredCubicChartTwoMonicQuotient_v_regular
