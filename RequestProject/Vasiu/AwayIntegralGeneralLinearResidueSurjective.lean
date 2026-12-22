import RequestProject.Vasiu.RationalAwayIntegralResidueUnitsSurjective
import RequestProject.Vasiu.GeneralLinearDiagonalUnit
import RequestProject.External.FLT.IntegerMatrixLifting

/-! Genuine finite GL2 residue surjectivity on the actual away integral product:
lift determinant as an actual product unit, then lift the SL2 part over integers.
No GL2(Z) surjectivity or coherent-evaluation surjectivity is assumed. -/
set_option maxHeartbeats 200000
-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace VasiuICM
open IntegralMatrixReduction

theorem awayIntegralGeneralLinearResidue_surjective (p : ℕ) (hp : p.Prime)
    (N : ℕ) (hN : N ≠ 0) (hNp : Nat.Coprime N p) :
    Function.Surjective (Matrix.GeneralLinearGroup.map (n := Fin 2)
      (rationalAwayIntegralResidue p hp N hN hNp)) := by
  letI : NeZero N := ⟨hN⟩
  intro A
  obtain ⟨u,hu⟩ := rationalAwayIntegralResidue_units_surjective p hp N hN hNp
    (Matrix.GeneralLinearGroup.det A)
  let B := (diagonalUnit (Matrix.GeneralLinearGroup.det A))⁻¹ * A
  have hB : Matrix.GeneralLinearGroup.det B = 1 := by
    dsimp only [B]
    rw [map_mul,map_inv,diagonalUnit_det,inv_mul_cancel]
  let S : Matrix.SpecialLinearGroup (Fin 2) (ZMod N) :=
    ⟨B.val,congrArg Units.val hB⟩
  obtain ⟨E,hE⟩ := IntegerMatrixLifting.specialLinear_mod_surjective N S
  have hmap : Matrix.GeneralLinearGroup.map (rationalAwayIntegralResidue p hp N hN hNp)
      (Matrix.GeneralLinearGroup.map (Int.castRingHom (RationalAwayFromPIntegralProduct p))
        (Matrix.SpecialLinearGroup.toGL E)) =
      Matrix.SpecialLinearGroup.toGL
        (Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod N)) E) := by
    ext i j
    change rationalAwayIntegralResidue p hp N hN hNp (E i j : RationalAwayFromPIntegralProduct p) =
      (E i j : ZMod N)
    exact map_intCast _ _
  have hE' : Matrix.GeneralLinearGroup.map (rationalAwayIntegralResidue p hp N hN hNp)
      (Matrix.GeneralLinearGroup.map (Int.castRingHom (RationalAwayFromPIntegralProduct p))
        (Matrix.SpecialLinearGroup.toGL E)) = B := by
    rw [hmap,hE]
    apply Units.ext
    rfl
  refine ⟨diagonalUnit u * Matrix.GeneralLinearGroup.map
    (Int.castRingHom (RationalAwayFromPIntegralProduct p)) (Matrix.SpecialLinearGroup.toGL E),?_⟩
  rw [map_mul,diagonalUnit_map,hE']
  calc
    _ = diagonalUnit (Matrix.GeneralLinearGroup.det A) * B := by
      apply congrArg (fun D : Matrix.GeneralLinearGroup (Fin 2) (ZMod N) => D * B)
      apply congrArg diagonalUnit
      apply Units.ext
      exact congrArg Units.val hu
    _ = A := by
      dsimp only [B]
      exact mul_inv_cancel_left _ _

end VasiuICM
#print axioms VasiuICM.awayIntegralGeneralLinearResidue_surjective
