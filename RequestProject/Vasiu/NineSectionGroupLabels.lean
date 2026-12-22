import Mathlib.Algebra.Group.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! Exact row-major Fin(3*3) labels for four signed pairs. This is finite
group arithmetic only: actual geometric section readbacks remain inputs. -/
namespace VasiuICM

def nineSectionIndex : Fin 9 → Unit ⊕ (Fin 4 × Bool)
  | 0 => .inl ()
  | 1 => .inr (1, false)
  | 2 => .inr (1, true)
  | 3 => .inr (0, false)
  | 4 => .inr (2, false)
  | 5 => .inr (3, false)
  | 6 => .inr (0, true)
  | 7 => .inr (3, true)
  | 8 => .inr (2, true)

def nineSectionIndexInv : Unit ⊕ (Fin 4 × Bool) → Fin 9
  | .inl _ => 0
  | .inr (0, false) => 3
  | .inr (0, true) => 6
  | .inr (1, false) => 1
  | .inr (1, true) => 2
  | .inr (2, false) => 4
  | .inr (2, true) => 8
  | .inr (3, false) => 5
  | .inr (3, true) => 7

def nineSectionIndexEquiv : Fin 9 ≃ Unit ⊕ (Fin 4 × Bool) where
  toFun := nineSectionIndex
  invFun := nineSectionIndexInv
  left_inv := by decide
  right_inv := by decide

theorem nineSectionGroupLabels {M : Type*} [CommGroup M]
    (P Q : M) (hP : P^3=1) (hQ : Q^3=1)
    (s : Unit ⊕ (Fin 4 × Bool) → M)
    (h0 : s (.inl ()) = 1)
    (hp : s (.inr (0,false)) = P)
    (hq : s (.inr (1,false)) = Q)
    (hplus : s (.inr (2,false)) = P*Q)
    (hminus : s (.inr (3,false)) = P*Q⁻¹)
    (hneg : ∀ k, s (.inr (k,true)) = (s (.inr (k,false)))⁻¹)
    (i : Fin 9) : s (nineSectionIndex i) = P^(i.val/3) * Q^(i.val%3) := by
  have hp2 : P^2=P⁻¹ := (eq_inv_iff_mul_eq_one).2 (by simpa [pow_succ] using! hP)
  have hq2 : Q^2=Q⁻¹ := (eq_inv_iff_mul_eq_one).2 (by simpa [pow_succ] using! hQ)
  fin_cases i <;>
    simp [nineSectionIndex, h0, hp, hq, hplus, hminus, hneg,
      hp2, hq2, mul_comm]

end VasiuICM
#print axioms VasiuICM.nineSectionIndexEquiv
#print axioms VasiuICM.nineSectionGroupLabels
