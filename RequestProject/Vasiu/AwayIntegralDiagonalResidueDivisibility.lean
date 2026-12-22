import RequestProject.Vasiu.AwayIntegralMatrixResidue
import RequestProject.Vasiu.RationalAwayIntegralResidueKernel
import RequestProject.Vasiu.GeneralLinearDiagonalUnit

-- Mathlib v4.31: instance search on adic completions of Q is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: unfolding adic completions of Q is slower.
set_option maxHeartbeats 1000000

/-! Exact original integral-product divisibility from a diagonal high residue.
Both off-diagonal entries of the matrix and its inverse are divisible by the
HIGH level; this supplies the needed denominator cancellation for D^-1 h D. -/
noncomputable section
namespace VasiuICM
open GeneralLinearTwoAwayFromPCompactness IntegralMatrixReduction
variable (p : ℕ) (hp : p.Prime) (N : ℕ) (hN : N ≠ 0) (hNp : Nat.Coprime N p)
variable (g : generalLinearTwoAwayFromPMatrixIntegralSubgroup (q:=p) (hq:=hp))
variable (u : (ZMod N)ˣ)
variable (h : awayIntegralMatrixResidue p hp N hN hNp g = diagonalUnit u)
include h

 theorem awayIntegralDiagonalResidue_offDiagonal (i j : Fin 2) (hij : i ≠ j) :
    (N : RationalAwayFromPIntegralProduct p) ∣ (awayIntegralMatrixLift p hp g) i j := by
  apply (rationalAwayIntegralResidue_eq_zero_iff_dvd p hp N hN hNp _).mp
  have he := congrArg (fun B : Matrix.GeneralLinearGroup (Fin 2) (ZMod N) => B i j) h
  change rationalAwayIntegralResidue p hp N hN hNp ((awayIntegralMatrixLift p hp g) i j) =
    (diagonalUnit u) i j at he
  rw [he]
  fin_cases i <;> fin_cases j <;> simp_all [diagonalUnit]

 theorem awayIntegralDiagonalResidue_inverse_offDiagonal (i j : Fin 2) (hij : i ≠ j) :
    (N : RationalAwayFromPIntegralProduct p) ∣ (awayIntegralMatrixLift p hp g⁻¹) i j := by
  have hu : (diagonalUnit u)⁻¹ = diagonalUnit u⁻¹ := by
    apply Units.ext
    rfl
  have hi : awayIntegralMatrixResidue p hp N hN hNp g⁻¹ = diagonalUnit u⁻¹ := by
    rw [map_inv,h,hu]
  exact awayIntegralDiagonalResidue_offDiagonal p hp N hN hNp g⁻¹ u⁻¹ hi i j hij

 theorem awayIntegralDiagonalResidue_lowerLeft_factor (d m : ℕ) (hlevel : N=d*m) :
    ∃ b c : RationalAwayFromPIntegralProduct p,
      (awayIntegralMatrixLift p hp g) 1 0 = (d: RationalAwayFromPIntegralProduct p)*((m: RationalAwayFromPIntegralProduct p)*b) ∧
      (awayIntegralMatrixLift p hp g⁻¹) 1 0 = (d: RationalAwayFromPIntegralProduct p)*((m: RationalAwayFromPIntegralProduct p)*c) := by
  obtain ⟨b,hb⟩ := awayIntegralDiagonalResidue_offDiagonal p hp N hN hNp g u h 1 0 (by decide)
  obtain ⟨c,hc⟩ := awayIntegralDiagonalResidue_inverse_offDiagonal p hp N hN hNp g u h 1 0 (by decide)
  refine ⟨b,c,?_,?_⟩
  · simpa only [hlevel,Nat.cast_mul,mul_assoc] using! hb
  · simpa only [hlevel,Nat.cast_mul,mul_assoc] using! hc

end VasiuICM
#print axioms VasiuICM.awayIntegralDiagonalResidue_offDiagonal
#print axioms VasiuICM.awayIntegralDiagonalResidue_lowerLeft_factor
