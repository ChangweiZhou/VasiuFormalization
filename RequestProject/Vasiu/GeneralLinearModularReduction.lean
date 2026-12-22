import RequestProject.Vasiu.GeneralLinearDiagonalUnit
import RequestProject.External.FLT.IntegerMatrixLifting
import Mathlib.Data.ZMod.Units

/-! General GL2 reduction is surjective: lift its determinant as a UNIT,
then lift the determinant-one part using the checked integral SL2 producer.
This never asserts GL2(Z) surjects onto GL2(Z/n). -/
set_option maxHeartbeats 200000
-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace VasiuICM.IntegralMatrixReduction

theorem reduce_integral_specialLinear {n m : ℕ} (h : n ∣ m)
    (A : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    Matrix.GeneralLinearGroup.map (ZMod.castHom h (ZMod n))
      (Matrix.GeneralLinearGroup.map (Int.castRingHom (ZMod m))
        (Matrix.SpecialLinearGroup.toGL A)) =
      Matrix.SpecialLinearGroup.toGL
        (Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod n)) A) := by
  ext i j
  change (ZMod.castHom h (ZMod n)) ((A i j : ℤ) : ZMod m) = ((A i j : ℤ) : ZMod n)
  exact map_intCast (ZMod.castHom h (ZMod n)) (A i j)

theorem generalLinear_modular_reduction_surjective {n m : ℕ} [NeZero n] [NeZero m]
    (h : n ∣ m) :
    Function.Surjective (Matrix.GeneralLinearGroup.map (n := Fin 2)
      (ZMod.castHom h (ZMod n))) := by
  intro A
  obtain ⟨u,hu⟩ := ZMod.unitsMap_surjective h (Matrix.GeneralLinearGroup.det A)
  let B := (diagonalUnit (Matrix.GeneralLinearGroup.det A))⁻¹ * A
  have hB : Matrix.GeneralLinearGroup.det B = 1 := by
    dsimp only [B]
    rw [map_mul,map_inv,diagonalUnit_det,inv_mul_cancel]
  let S : Matrix.SpecialLinearGroup (Fin 2) (ZMod n) :=
    ⟨B.val, congrArg Units.val hB⟩
  obtain ⟨E,hE⟩ := IntegerMatrixLifting.specialLinear_mod_surjective n S
  have hE' : Matrix.GeneralLinearGroup.map (ZMod.castHom h (ZMod n))
      (Matrix.GeneralLinearGroup.map (Int.castRingHom (ZMod m))
        (Matrix.SpecialLinearGroup.toGL E)) = B := by
    rw [reduce_integral_specialLinear,hE]
    apply Units.ext
    rfl
  refine ⟨diagonalUnit u * Matrix.GeneralLinearGroup.map (Int.castRingHom (ZMod m))
    (Matrix.SpecialLinearGroup.toGL E), ?_⟩
  rw [map_mul,diagonalUnit_map,hE']
  have hu' : Units.map (ZMod.castHom h (ZMod n)) u = Matrix.GeneralLinearGroup.det A := hu
  rw [hu']
  dsimp only [B]
  exact mul_inv_cancel_left _ _

end VasiuICM.IntegralMatrixReduction
#print axioms VasiuICM.IntegralMatrixReduction.reduce_integral_specialLinear
#print axioms VasiuICM.IntegralMatrixReduction.generalLinear_modular_reduction_surjective
