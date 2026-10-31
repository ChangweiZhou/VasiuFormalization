import RequestProject.Vasiu.GeneralLinearDiagonalUnit
import RequestProject.External.FLT.IntegerMatrixLifting

/-! Finite lift appropriate to arbitrary marked cyclic quotients: every
residual GL2 matrix is an actual integral SL2 matrix times a RIGHT diagonal
unit. There is no false GL2(Z)-surjectivity assertion. The right diagonal
factor preserves the first cyclic subgroup and commutes with diag(1,d). -/
noncomputable section
namespace VasiuICM.IntegralMatrixReduction

 theorem exists_integralSpecialLinear_rightDiagonal (N : ℕ) [NeZero N]
    (A : Matrix.GeneralLinearGroup (Fin 2) (ZMod N)) :
    ∃ E : Matrix.SpecialLinearGroup (Fin 2) ℤ,
      Matrix.GeneralLinearGroup.map (Int.castRingHom (ZMod N))
        (Matrix.SpecialLinearGroup.toGL E) * diagonalUnit (Matrix.GeneralLinearGroup.det A) = A := by
  let B := A * (diagonalUnit (Matrix.GeneralLinearGroup.det A))⁻¹
  have hB : Matrix.GeneralLinearGroup.det B = 1 := by
    dsimp only [B]
    rw [map_mul,map_inv,diagonalUnit_det,mul_inv_cancel]
  let S : Matrix.SpecialLinearGroup (Fin 2) (ZMod N) := ⟨B.val,congrArg Units.val hB⟩
  obtain ⟨E,hE⟩ := IntegerMatrixLifting.specialLinear_mod_surjective N S
  have hE' : Matrix.GeneralLinearGroup.map (Int.castRingHom (ZMod N))
      (Matrix.SpecialLinearGroup.toGL E) = B := by
    have hh : Matrix.GeneralLinearGroup.map (Int.castRingHom (ZMod N))
        (Matrix.SpecialLinearGroup.toGL E) =
      Matrix.SpecialLinearGroup.toGL (Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod N)) E) := by
      apply Units.ext
      rfl
    rw [hh,hE]
    apply Units.ext
    rfl
  refine ⟨E,?_⟩
  rw [hE']
  dsimp only [B]
  group

 theorem exists_integralSpecialLinear_inverse_mul (N : ℕ) [NeZero N]
    (A : Matrix.GeneralLinearGroup (Fin 2) (ZMod N)) :
    ∃ E : Matrix.SpecialLinearGroup (Fin 2) ℤ,
      (Matrix.GeneralLinearGroup.map (Int.castRingHom (ZMod N))
        (Matrix.SpecialLinearGroup.toGL E))⁻¹ * A = diagonalUnit (Matrix.GeneralLinearGroup.det A) := by
  obtain ⟨E,hE⟩ := exists_integralSpecialLinear_rightDiagonal N A
  refine ⟨E,?_⟩
  let F := Matrix.GeneralLinearGroup.map (Int.castRingHom (ZMod N))
    (Matrix.SpecialLinearGroup.toGL E)
  change F⁻¹ * A = diagonalUnit (Matrix.GeneralLinearGroup.det A)
  calc
    F⁻¹ * A = F⁻¹ * (F * diagonalUnit (Matrix.GeneralLinearGroup.det A)) :=
      congrArg (fun B => F⁻¹ * B) hE.symm
    _ = diagonalUnit (Matrix.GeneralLinearGroup.det A) := by group

end VasiuICM.IntegralMatrixReduction
#print axioms VasiuICM.IntegralMatrixReduction.exists_integralSpecialLinear_rightDiagonal
#print axioms VasiuICM.IntegralMatrixReduction.exists_integralSpecialLinear_inverse_mul
