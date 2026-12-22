import Mathlib.Data.Nat.Basic
import Mathlib.Tactic.Positivity

/-! Exact index arithmetic for original stages d*(3*N) and d*(3*M). -/
namespace VasiuICM

theorem cyclicOriginalStage_quotient_mul (i j d N M : ℕ) (hd : 0 < d)
    (hij : i ∣ j) (hi : i = d*(3*N)) (hj : j = d*(3*M)) : (j/i)*N = M := by
  apply Nat.eq_of_mul_eq_mul_right (by positivity : 0 < d*3)
  have h := Nat.div_mul_cancel hij
  simpa only [hi,hj,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using! h

theorem cyclicOriginalStage_quotient_mul_three (i j d N M : ℕ) (hd : 0 < d)
    (hij : i ∣ j) (hi : i = d*(3*N)) (hj : j = d*(3*M)) : (j/i)*(3*N) = 3*M := by
  have h := cyclicOriginalStage_quotient_mul i j d N M hd hij hi hj
  calc
    (j/i)*(3*N) = 3*((j/i)*N) := by simp only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]
    _ = 3*M := congrArg (fun x => 3*x) h

end VasiuICM
#print axioms VasiuICM.cyclicOriginalStage_quotient_mul
#print axioms VasiuICM.cyclicOriginalStage_quotient_mul_three
