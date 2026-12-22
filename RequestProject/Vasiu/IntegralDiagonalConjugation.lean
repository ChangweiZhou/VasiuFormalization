import RequestProject.Vasiu.GeneralLinearDiagonalUnit

/-! Integral diagonal conjugation with explicit lower-left divisibility of
BOTH an actual matrix unit and its inverse. No diagonal normalization of the
whole integral group is assumed. -/
noncomputable section
namespace VasiuICM.IntegralMatrixReduction
variable {R : Type*} [CommRing R]

def secondDiagonalMatrix (d : R) : Matrix (Fin 2) (Fin 2) R := !![1,0;0,d]
def dividedLowerLeftMatrix (d : R) (H : Matrix (Fin 2) (Fin 2) R) (c : R) :
    Matrix (Fin 2) (Fin 2) R := !![H 0 0,d*H 0 1;c,H 1 1]

theorem secondDiagonalMatrix_map {S : Type*} [CommRing S] (f : R →+* S) (d : R) :
    (secondDiagonalMatrix d).map f = secondDiagonalMatrix (f d) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [secondDiagonalMatrix]

theorem secondDiagonalMatrix_mul (d : R) (H : Matrix (Fin 2) (Fin 2) R) (c : R)
    (h : H 1 0=d*c) :
    secondDiagonalMatrix d * dividedLowerLeftMatrix d H c = H*secondDiagonalMatrix d := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [secondDiagonalMatrix,dividedLowerLeftMatrix,Matrix.mul_apply,Fin.sum_univ_two,h,mul_comm]

theorem secondDiagonalMatrix_left_injective (d : R)
    (hd : Function.Injective (fun x : R => d*x)) :
    Function.Injective (fun H : Matrix (Fin 2) (Fin 2) R => secondDiagonalMatrix d*H) := by
  intro A B h
  ext i j
  fin_cases i
  · have hi := congrArg (fun H : Matrix (Fin 2) (Fin 2) R => H 0 j) h
    simpa [secondDiagonalMatrix,Matrix.mul_apply,Fin.sum_univ_two] using! hi
  · apply hd
    have hi := congrArg (fun H : Matrix (Fin 2) (Fin 2) R => H 1 j) h
    simpa [secondDiagonalMatrix,Matrix.mul_apply,Fin.sum_univ_two] using! hi

def integralDiagonalConjugate (d : R) (hd : Function.Injective (fun x : R => d*x))
    (H : Matrix.GeneralLinearGroup (Fin 2) R) (c c' : R)
    (hc : H 1 0=d*c) (hc' : (H⁻¹) 1 0=d*c') : Matrix.GeneralLinearGroup (Fin 2) R where
  val := dividedLowerLeftMatrix d H.val c
  inv := dividedLowerLeftMatrix d (H⁻¹).val c'
  val_inv := by
    apply secondDiagonalMatrix_left_injective d hd
    change secondDiagonalMatrix d *
      (dividedLowerLeftMatrix d H.val c * dividedLowerLeftMatrix d (H⁻¹).val c') =
      secondDiagonalMatrix d * 1
    have hH : H.val*(H⁻¹).val=1 := congrArg Units.val (mul_inv_cancel H)
    calc
      _ = H.val*(secondDiagonalMatrix d*dividedLowerLeftMatrix d (H⁻¹).val c') := by
        rw [← Matrix.mul_assoc,secondDiagonalMatrix_mul d H.val c hc,Matrix.mul_assoc]
      _ = H.val*((H⁻¹).val*secondDiagonalMatrix d) := by rw [secondDiagonalMatrix_mul d (H⁻¹).val c' hc']
      _ = secondDiagonalMatrix d := by rw [← Matrix.mul_assoc,hH,one_mul]
      _ = _ := by rw [mul_one]
  inv_val := by
    apply secondDiagonalMatrix_left_injective d hd
    change secondDiagonalMatrix d *
      (dividedLowerLeftMatrix d (H⁻¹).val c' * dividedLowerLeftMatrix d H.val c) =
      secondDiagonalMatrix d * 1
    have hH : (H⁻¹).val*H.val=1 := congrArg Units.val (inv_mul_cancel H)
    calc
      _ = (H⁻¹).val*(secondDiagonalMatrix d*dividedLowerLeftMatrix d H.val c) := by
        rw [← Matrix.mul_assoc,secondDiagonalMatrix_mul d (H⁻¹).val c' hc',Matrix.mul_assoc]
      _ = (H⁻¹).val*(H.val*secondDiagonalMatrix d) := by rw [secondDiagonalMatrix_mul d H.val c hc]
      _ = secondDiagonalMatrix d := by rw [← Matrix.mul_assoc,hH,one_mul]
      _ = _ := by rw [mul_one]

theorem integralDiagonalConjugate_relation (d : R) (hd : Function.Injective (fun x : R => d*x))
    (H : Matrix.GeneralLinearGroup (Fin 2) R) (c c' : R)
    (hc : H 1 0=d*c) (hc' : (H⁻¹) 1 0=d*c') :
    secondDiagonalMatrix d*(integralDiagonalConjugate d hd H c c' hc hc').val =
      H.val*secondDiagonalMatrix d := secondDiagonalMatrix_mul d H.val c hc

theorem integralDiagonalConjugate_residue {S : Type*} [CommRing S]
    (ρ : R →+* S) (d : R) (hd : Function.Injective (fun x : R => d*x))
    (H : Matrix.GeneralLinearGroup (Fin 2) R) (c c' : R)
    (hc : H 1 0=d*c) (hc' : (H⁻¹) 1 0=d*c')
    (u : Sˣ) (hρ : Matrix.GeneralLinearGroup.map ρ H=diagonalUnit u) (hz : ρ c=0) :
    Matrix.GeneralLinearGroup.map ρ (integralDiagonalConjugate d hd H c c' hc hc') = diagonalUnit u := by
  have h00 := congrArg (fun A : Matrix.GeneralLinearGroup (Fin 2) S => A 0 0) hρ
  have h01 := congrArg (fun A : Matrix.GeneralLinearGroup (Fin 2) S => A 0 1) hρ
  have h11 := congrArg (fun A : Matrix.GeneralLinearGroup (Fin 2) S => A 1 1) hρ
  change ρ (H 0 0)=u.val at h00
  change ρ (H 0 1)=0 at h01
  change ρ (H 1 1)=1 at h11
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.GeneralLinearGroup.map,integralDiagonalConjugate,dividedLowerLeftMatrix,
      diagonalUnit,h00,h01,h11,hz]

end VasiuICM.IntegralMatrixReduction
#print axioms VasiuICM.IntegralMatrixReduction.integralDiagonalConjugate
#print axioms VasiuICM.IntegralMatrixReduction.integralDiagonalConjugate_relation

#print axioms VasiuICM.IntegralMatrixReduction.integralDiagonalConjugate_residue
