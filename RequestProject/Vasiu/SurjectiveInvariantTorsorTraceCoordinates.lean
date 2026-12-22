import RequestProject.Concrete.FiniteGroupQuotientTorsor
import Mathlib.LinearAlgebra.TensorProduct.Finiteness

/-! CONDITIONAL algebraic leaf: surjectivity of the ACTUAL canonical tensor
map over the ACTUAL invariant ring produces finite delta coordinates and a
trace reconstruction identity. Surjectivity is explicit here, not asserted
from an abstract free-action label or from geometric points. -/
noncomputable section
open TensorProduct
namespace VasiuICM.FiniteGroupQuotient
variable (O A Γ : Type*) [CommRing O] [CommRing A] [Algebra O A]
  [Group Γ] [Fintype Γ] [MulSemiringAction Γ A] [SMulCommClass Γ O A]

local instance traceCoordinatesDecidableEq : DecidableEq Γ := Classical.decEq _

theorem surjective_invariant_torsorMap_exists_delta
    (hs : Function.Surjective (torsorMap (invariantSubalgebra O A Γ) A Γ)) :
    ∃ (n : ℕ) (x y : Fin n → A), ∀ γ : Γ,
      ∑ k, x k * (γ • y k) = if γ = 1 then 1 else 0 := by
  classical
  obtain ⟨z,hz⟩ := hs (fun γ => if γ = 1 then 1 else 0)
  obtain ⟨n,x,y,hzsum⟩ := TensorProduct.exists_sum_tmul_eq z
  refine ⟨n,x,y,?_⟩
  intro γ
  have hh := congrArg (fun f : Γ → A => f γ) hz
  rw [hzsum] at hh
  simpa only [map_sum,Finset.sum_apply,torsorMap_tmul] using! hh

theorem invariant_delta_trace_reconstruction
    (n : ℕ) (x y : Fin n → A)
    (hd : ∀ γ : Γ, ∑ k, x k * (γ • y k) = if γ = 1 then 1 else 0)
    (a : A) :
    ∑ k, x k * (∑ γ : Γ, γ • (y k * a)) = a := by
  classical
  simp_rw [smul_mul',Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [← mul_assoc,← Finset.sum_mul,hd]
  simp

end VasiuICM.FiniteGroupQuotient
#print axioms VasiuICM.FiniteGroupQuotient.surjective_invariant_torsorMap_exists_delta
#print axioms VasiuICM.FiniteGroupQuotient.invariant_delta_trace_reconstruction
