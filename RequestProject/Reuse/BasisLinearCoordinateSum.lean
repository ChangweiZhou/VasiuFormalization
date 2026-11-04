import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

noncomputable section
namespace VasiuICM
open scoped BigOperators
variable (A : Type*) [CommRing A] (N : Type*) [AddCommGroup N] [Module A N]
  {ι : Type*} [Fintype ι] (b : Module.Basis ι A N)

theorem basisLinearCoordinate_sum (f : N →ₗ[A] N) (v : N) (i : ι) :
    b.repr (f v) i = ∑ r, b.repr v r * b.repr (f (b r)) i := by
  have hv := congrArg (fun w => b.repr (f w) i) (b.sum_repr v)
  simp only [map_sum, map_smul, Finset.sum_apply', Finsupp.smul_apply, smul_eq_mul] at hv
  exact hv.symm

end VasiuICM
