import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! Algebraic detection step for the common regular
open of the original translated coordinate functions. Not a supplied analytic
embedding of the whole function field into functions. -/
noncomputable section
namespace VasiuICM

/-- Original finite-type domain elements are determined by K-valued algebra
points when K is algebraically closed. The closed-point residue fields are
produced from maximal ideals, not supplied as geometric-comparison premises. -/
theorem finiteTypeDomain_eq_zero_of_all_algHom
    (K A : Type*) [Field K] [IsAlgClosed K]
    [CommRing A] [IsDomain A] [Algebra K A] [Algebra.FiniteType K A]
    (a : A) (ha : ∀ f : A →ₐ[K] K, f a = 0) : a = 0 := by
  letI : IsJacobsonRing A := isJacobsonRing_of_finiteType (A := K) (B := A)
  have hj : a ∈ (⊥ : Ideal A).jacobson := by
    apply Ideal.mem_sInf.mpr
    intro m hm
    letI : m.IsMaximal := hm.2
    letI : Field (A ⧸ m) := Ideal.Quotient.field m
    letI : Module.Finite K (A ⧸ m) := finite_of_finite_type_of_isJacobsonRing K (A ⧸ m)
    let f : (A ⧸ m) →ₐ[K] K := IsAlgClosed.lift
    have hz : f (Ideal.Quotient.mk m a) = 0 := ha (f.comp (Ideal.Quotient.mkₐ K m))
    have hq : Ideal.Quotient.mk m a = 0 := f.injective (by simpa using! hz)
    exact Ideal.Quotient.eq_zero_iff_mem.mp hq
  rw [← Ideal.radical_eq_jacobson, Ideal.radical_bot_of_noZeroDivisors] at hj
  exact hj

end VasiuICM

#print axioms VasiuICM.finiteTypeDomain_eq_zero_of_all_algHom
