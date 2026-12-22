import RequestProject.Reuse.WittGhostLeftWeighted

noncomputable section
namespace VasiuICM
open MvPolynomial
variable (p : ℕ) [Fact p.Prime]
local notation "P" => MvPolynomial (Fin 2 × ℕ) ℤ

theorem wittMultiplication_remainder_leftWeighted (n : ℕ) :
    IsWeightedHomogeneous (fun v : Fin 2 × ℕ => if v.1=0 then p^v.2 else 0)
      (WittVector.polyOfInterest p n) (p^(n+1)) := by
  classical
  let wt : Fin 2 × ℕ → ℕ := fun v => if v.1=0 then p^v.2 else 0
  have hx : IsWeightedHomogeneous wt (X (0,n+1) : P) (p^(n+1)) := by
    simpa [wt] using! isWeightedHomogeneous_X (R := ℤ) wt (0,n+1)
  have hy : IsWeightedHomogeneous wt (X (1,n+1) : P) 0 := by
    simpa [wt] using! isWeightedHomogeneous_X (R := ℤ) wt (1,n+1)
  have ht : IsWeightedHomogeneous wt
      ((p:P)^(n+1)*X (0,n+1)*X (1,n+1)) (p^(n+1)) := by
    have hc := hx.C_mul ((p:ℤ)^(n+1))
    simpa using! hc.mul hy
  have hfirst : IsWeightedHomogeneous wt
      (X (0,n+1) * rename (Prod.mk (1:Fin 2)) (wittPolynomial p ℤ (n+1)))
      (p^(n+1)) := by
    simpa [wt] using! hx.mul (wittGhost_leftWeightedHomogeneous p (n+1) 1)
  have hsecond : IsWeightedHomogeneous wt
      (X (1,n+1) * rename (Prod.mk (0:Fin 2)) (wittPolynomial p ℤ (n+1)))
      (p^(n+1)) := by
    simpa [wt] using! hy.mul (wittGhost_leftWeightedHomogeneous p (n+1) 0)
  exact (weightedHomogeneousSubmodule ℤ wt (p^(n+1))).sub_mem
    ((weightedHomogeneousSubmodule ℤ wt (p^(n+1))).sub_mem
      ((wittMultiplication_leftWeightedHomogeneous p (n+1)).add ht) hfirst) hsecond
end VasiuICM
