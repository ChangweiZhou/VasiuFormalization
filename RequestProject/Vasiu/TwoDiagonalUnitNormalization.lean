import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import RequestProject.Vasiu.TwoByTwoIntegralPivotElimination

/-! Two literal diagonal units and their elementary scalar/degree
normalization, to correct actual local factors before global assembly. -/
noncomputable section
namespace VasiuICM

def twoDiagonalUnit {R : Type*} [CommRing R] (u v : Rˣ) :
    Matrix.GeneralLinearGroup (Fin 2) R where
  val := !![u,0;0,v]
  inv := !![↑u⁻¹,0;0,↑v⁻¹]
  val_inv := by ext a b; fin_cases a <;> fin_cases b <;>
    simp [Matrix.mul_apply,Fin.sum_univ_two]
  inv_val := by ext a b; fin_cases a <;> fin_cases b <;>
    simp [Matrix.mul_apply,Fin.sum_univ_two]

theorem twoDiagonalUnit_map {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (u v : Rˣ) :
    Matrix.GeneralLinearGroup.map f (twoDiagonalUnit u v) =
      twoDiagonalUnit (Units.map f.toMonoidHom u) (Units.map f.toMonoidHom v) := by
  apply Units.ext
  ext a b
  fin_cases a <;> fin_cases b <;> simp [twoDiagonalUnit, Matrix.GeneralLinearGroup.map_apply]

theorem twoDiagonalUnit_normalize {K : Type*} [CommRing K]
    (u w : Kˣ) (r d : K) :
    (twoDiagonalUnit u⁻¹ (u*w)⁻¹).val *
      Matrix.diagonal ![(u : K)*r, (w : K)*d*((u : K)*r)] =
        Matrix.diagonal ![r,d*r] := by
  have hh : ((u*w)⁻¹ : Kˣ) * ((w : K)*d*((u : K)*r)) = d*r := by
    calc
      _ = (((u*w)⁻¹ : Kˣ) : K)*((u : K)*(w : K))*(d*r) := by ring
      _ = _ := by rw [← Units.val_mul, Units.inv_mul, one_mul]
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [twoDiagonalUnit, Matrix.mul_apply,Fin.sum_univ_two, mul_assoc]
  simpa [mul_assoc] using! hh

end VasiuICM
#print axioms VasiuICM.twoDiagonalUnit_normalize
