import RequestProject.Vasiu.StandardModularPGL2Smoothness
import RequestProject.Vasiu.StandardModularPGL2ConnectedFibres
import RequestProject.Vasiu.StandardModularGL2GeometricReductivity
import RequestProject.Concrete.AffineGroupFppfAlgClosedPoints
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.RingTheory.Polynomial.Nilpotent

namespace VasiuICM
namespace StandardModularPGL2GeometricReductivity

open Matrix

set_option maxHeartbeats 200000
-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
abbrev GL3Point (A : Type) [CommRing A] :=
  Matrix.GeneralLinearGroup (Fin 3) A

/-- Unipotence in the faithful three-dimensional adjoint representation. -/
def AdjointMatrixIsUnipotent {A : Type} [CommRing A]
    (g : GL3Point A) : Prop :=
  (((g : Matrix (Fin 3) (Fin 3) A) - 1) ^ 3) = 0

/-- A unipotent three-by-three matrix over a reduced ring has trace three. -/
theorem trace_eq_three_of_adjointMatrixIsUnipotent
    {A : Type} [CommRing A] [IsReduced A] {g : GL3Point A}
    (hg : AdjointMatrixIsUnipotent g) :
    Matrix.trace (g : Matrix (Fin 3) (Fin 3) A) = 3 := by
  let N : Matrix (Fin 3) (Fin 3) A :=
    (g : Matrix (Fin 3) (Fin 3) A) - 1
  have hN : IsNilpotent N := ⟨3, hg⟩
  have htrace : Matrix.trace N = 0 :=
    (Matrix.isNilpotent_trace_of_isNilpotent hN).eq_zero
  have htrace' :
      Matrix.trace (g : Matrix (Fin 3) (Fin 3) A) - 3 = 0 := by
    simpa [N, Matrix.trace, Fin.sum_univ_succ] using! htrace
  exact sub_eq_zero.mp htrace'

/-- Trace of the represented adjoint action in terms of the defining
two-dimensional matrix. -/
theorem trace_representation
    {A : Type} [CommRing A]
    (g : Matrix.GeneralLinearGroup (Fin 2) A) :
    Matrix.trace
        (GL2Adjoint.representation A g : Matrix (Fin 3) (Fin 3) A) =
      Matrix.trace (g : Matrix (Fin 2) (Fin 2) A) ^ 2 *
          Ring.inverse (Matrix.det (g : Matrix (Fin 2) (Fin 2) A)) - 1 := by
  have hginv :
      ((g⁻¹ : Matrix.GeneralLinearGroup (Fin 2) A) :
          Matrix (Fin 2) (Fin 2) A) =
        Ring.inverse (g 0 0 * g 1 1 - g 0 1 * g 1 0) •
          !![g 1 1, -g 0 1; -g 1 0, g 0 0] := by
    rw [Matrix.GeneralLinearGroup.coe_inv, Matrix.inv_def,
      Matrix.adjugate_fin_two, Matrix.det_fin_two]
  have hdetInvEntries :
      Ring.inverse (g 0 0 * g 1 1 - g 0 1 * g 1 0) *
          (g 0 0 * g 1 1 - g 0 1 * g 1 0) = 1 := by
    have hdetInv :
        Ring.inverse (Matrix.det (g : Matrix (Fin 2) (Fin 2) A)) *
            Matrix.det (g : Matrix (Fin 2) (Fin 2) A) = 1 := by
      change Ring.inverse (Matrix.GeneralLinearGroup.det g : A) *
          (Matrix.GeneralLinearGroup.det g : A) = 1
      rw [Ring.inverse_unit]
      exact Units.inv_mul (Matrix.GeneralLinearGroup.det g)
    simpa [Matrix.det_fin_two] using! hdetInv
  rw [Matrix.trace_fin_three, Matrix.trace_fin_two]
  rw [Matrix.det_fin_two]
  change GL2Adjoint.representation A g 0 0 +
      GL2Adjoint.representation A g 1 1 +
      GL2Adjoint.representation A g 2 2 =
    (g 0 0 + g 1 1) ^ 2 *
      Ring.inverse (g 0 0 * g 1 1 - g 0 1 * g 1 0) - 1
  rw [GL2Adjoint.representation_apply_eq_coord,
    GL2Adjoint.representation_apply_eq_coord,
    GL2Adjoint.representation_apply_eq_coord]
  simp [GL2Adjoint.conjugate, GL2Adjoint.sl2CoordLinearEquiv,
    Matrix.mul_apply, Fin.sum_univ_two, hginv, Matrix.det_fin_two]
  have hone :
      g 0 0 * g 1 1 *
            Ring.inverse (g 0 0 * g 1 1 - g 0 1 * g 1 0) -
          g 0 1 * g 1 0 *
            Ring.inverse (g 0 0 * g 1 1 - g 0 1 * g 1 0) = 1 := by
    calc
      _ = Ring.inverse (g 0 0 * g 1 1 - g 0 1 * g 1 0) *
          (g 0 0 * g 1 1 - g 0 1 * g 1 0) := by ring
      _ = 1 := hdetInvEntries
  apply eq_of_sub_eq_zero
  calc
    _ = -(g 0 0 * g 1 1 *
            Ring.inverse (g 0 0 * g 1 1 - g 0 1 * g 1 0) -
          g 0 1 * g 1 0 *
            Ring.inverse (g 0 0 * g 1 1 - g 0 1 * g 1 0) - 1) := by
      ring
    _ = 0 := by rw [hone]; ring

noncomputable def upperParam
    (A : Type) [CommRing A] (t : A) :
    Matrix.GeneralLinearGroup (Fin 2) A :=
  StandardModularIntegralA1.upperPointMatrix t

noncomputable def lowerParam
    (A : Type) [CommRing A] (t : A) :
    Matrix.GeneralLinearGroup (Fin 2) A :=
  StandardModularIntegralA1.lowerPointMatrix t

/-- The variable upper-root commutator detects the square of the lower-left
entry. -/
theorem upperParam_commutator_trace_sub_two_mul_det
    {A : Type} [CommRing A]
    (t : A) (g : Matrix.GeneralLinearGroup (Fin 2) A) :
    (Matrix.trace
        (((upperParam A t * g * (upperParam A t)⁻¹ * g⁻¹ :
          Matrix.GeneralLinearGroup (Fin 2) A) :
          Matrix (Fin 2) (Fin 2) A)) - 2) *
        Matrix.det (g : Matrix (Fin 2) (Fin 2) A) =
      t ^ 2 * (g 1 0) ^ 2 := by
  have hginv : ((g⁻¹ : Matrix.GeneralLinearGroup (Fin 2) A) :
      Matrix (Fin 2) (Fin 2) A) =
      Ring.inverse (Matrix.det (g : Matrix (Fin 2) (Fin 2) A)) •
        !![g 1 1, -g 0 1; -g 1 0, g 0 0] := by
    rw [Matrix.GeneralLinearGroup.coe_inv, Matrix.inv_def,
      Matrix.adjugate_fin_two]
  have hdetInv :
      Ring.inverse (Matrix.det (g : Matrix (Fin 2) (Fin 2) A)) *
          Matrix.det (g : Matrix (Fin 2) (Fin 2) A) = 1 := by
    change Ring.inverse (Matrix.GeneralLinearGroup.det g : A) *
        (Matrix.GeneralLinearGroup.det g : A) = 1
    rw [Ring.inverse_unit]
    exact Units.inv_mul (Matrix.GeneralLinearGroup.det g)
  have hdetInvEntries :
      Ring.inverse (Matrix.det (g : Matrix (Fin 2) (Fin 2) A)) *
          (g 0 0 * g 1 1 - g 0 1 * g 1 0) = 1 := by
    simpa [Matrix.det_fin_two] using! hdetInv
  have huinv :
      (((upperParam A t)⁻¹ : Matrix.GeneralLinearGroup (Fin 2) A) :
          Matrix (Fin 2) (Fin 2) A) =
        !![1, -t; 0, 1] := by
    rw [Matrix.GeneralLinearGroup.coe_inv]
    simp [upperParam, StandardModularIntegralA1.upperPointMatrix,
      Matrix.inv_def, Matrix.adjugate_fin_two, Matrix.det_fin_two]
  have htrace :
      Matrix.trace
          (((upperParam A t * g * (upperParam A t)⁻¹ * g⁻¹ :
            Matrix.GeneralLinearGroup (Fin 2) A) :
            Matrix (Fin 2) (Fin 2) A)) - 2 =
        Ring.inverse (Matrix.det (g : Matrix (Fin 2) (Fin 2) A)) *
          (t ^ 2 * (g 1 0) ^ 2) := by
    simp only [Matrix.GeneralLinearGroup.coe_mul]
    rw [hginv, huinv]
    simp [upperParam, StandardModularIntegralA1.upperPointMatrix,
      Matrix.trace, Matrix.mul_apply, Matrix.vecMul, dotProduct,
      Fin.sum_univ_two]
    linear_combination 2 * hdetInvEntries
  rw [htrace]
  calc
    (Ring.inverse (Matrix.det (g : Matrix (Fin 2) (Fin 2) A)) *
        (t ^ 2 * (g 1 0) ^ 2)) *
        Matrix.det (g : Matrix (Fin 2) (Fin 2) A) =
      (t ^ 2 * (g 1 0) ^ 2) *
        (Ring.inverse (Matrix.det (g : Matrix (Fin 2) (Fin 2) A)) *
          Matrix.det (g : Matrix (Fin 2) (Fin 2) A)) := by ring
    _ = t ^ 2 * (g 1 0) ^ 2 := by rw [hdetInv, mul_one]

/-- The variable lower-root commutator detects the square of the upper-right
entry. -/
theorem lowerParam_commutator_trace_sub_two_mul_det
    {A : Type} [CommRing A]
    (t : A) (g : Matrix.GeneralLinearGroup (Fin 2) A) :
    (Matrix.trace
        (((lowerParam A t * g * (lowerParam A t)⁻¹ * g⁻¹ :
          Matrix.GeneralLinearGroup (Fin 2) A) :
          Matrix (Fin 2) (Fin 2) A)) - 2) *
        Matrix.det (g : Matrix (Fin 2) (Fin 2) A) =
      t ^ 2 * (g 0 1) ^ 2 := by
  have hginv : ((g⁻¹ : Matrix.GeneralLinearGroup (Fin 2) A) :
      Matrix (Fin 2) (Fin 2) A) =
      Ring.inverse (Matrix.det (g : Matrix (Fin 2) (Fin 2) A)) •
        !![g 1 1, -g 0 1; -g 1 0, g 0 0] := by
    rw [Matrix.GeneralLinearGroup.coe_inv, Matrix.inv_def,
      Matrix.adjugate_fin_two]
  have hdetInv :
      Ring.inverse (Matrix.det (g : Matrix (Fin 2) (Fin 2) A)) *
          Matrix.det (g : Matrix (Fin 2) (Fin 2) A) = 1 := by
    change Ring.inverse (Matrix.GeneralLinearGroup.det g : A) *
        (Matrix.GeneralLinearGroup.det g : A) = 1
    rw [Ring.inverse_unit]
    exact Units.inv_mul (Matrix.GeneralLinearGroup.det g)
  have hdetInvEntries :
      Ring.inverse (Matrix.det (g : Matrix (Fin 2) (Fin 2) A)) *
          (g 0 0 * g 1 1 - g 0 1 * g 1 0) = 1 := by
    simpa [Matrix.det_fin_two] using! hdetInv
  have hlinv :
      (((lowerParam A t)⁻¹ : Matrix.GeneralLinearGroup (Fin 2) A) :
          Matrix (Fin 2) (Fin 2) A) =
        !![1, 0; -t, 1] := by
    rw [Matrix.GeneralLinearGroup.coe_inv]
    simp [lowerParam, StandardModularIntegralA1.lowerPointMatrix,
      Matrix.inv_def, Matrix.adjugate_fin_two, Matrix.det_fin_two]
  have htrace :
      Matrix.trace
          (((lowerParam A t * g * (lowerParam A t)⁻¹ * g⁻¹ :
            Matrix.GeneralLinearGroup (Fin 2) A) :
            Matrix (Fin 2) (Fin 2) A)) - 2 =
        Ring.inverse (Matrix.det (g : Matrix (Fin 2) (Fin 2) A)) *
          (t ^ 2 * (g 0 1) ^ 2) := by
    simp only [Matrix.GeneralLinearGroup.coe_mul]
    rw [hginv, hlinv]
    simp [lowerParam, StandardModularIntegralA1.lowerPointMatrix,
      Matrix.trace, Matrix.mul_apply, Matrix.vecMul, dotProduct,
      Fin.sum_univ_two]
    linear_combination 2 * hdetInvEntries
  rw [htrace]
  calc
    (Ring.inverse (Matrix.det (g : Matrix (Fin 2) (Fin 2) A)) *
        (t ^ 2 * (g 0 1) ^ 2)) *
        Matrix.det (g : Matrix (Fin 2) (Fin 2) A) =
      (t ^ 2 * (g 0 1) ^ 2) *
        (Ring.inverse (Matrix.det (g : Matrix (Fin 2) (Fin 2) A)) *
          Matrix.det (g : Matrix (Fin 2) (Fin 2) A)) := by ring
    _ = t ^ 2 * (g 0 1) ^ 2 := by rw [hdetInv, mul_one]

theorem upperParam_commutator_trace
    {A : Type} [CommRing A]
    (t : A) (g : Matrix.GeneralLinearGroup (Fin 2) A) :
    Matrix.trace
        (((upperParam A t * g * (upperParam A t)⁻¹ * g⁻¹ :
          Matrix.GeneralLinearGroup (Fin 2) A) :
          Matrix (Fin 2) (Fin 2) A)) =
      2 + t ^ 2 * (g 1 0) ^ 2 *
        Ring.inverse (Matrix.det (g : Matrix (Fin 2) (Fin 2) A)) := by
  let tr := Matrix.trace
        (((upperParam A t * g * (upperParam A t)⁻¹ * g⁻¹ :
          Matrix.GeneralLinearGroup (Fin 2) A) :
          Matrix (Fin 2) (Fin 2) A))
  let d := Matrix.det (g : Matrix (Fin 2) (Fin 2) A)
  have hd : d * Ring.inverse d = 1 := by
    change (Matrix.GeneralLinearGroup.det g : A) *
        Ring.inverse (Matrix.GeneralLinearGroup.det g : A) = 1
    rw [Ring.inverse_unit]
    exact Units.mul_inv (Matrix.GeneralLinearGroup.det g)
  have hdetect := upperParam_commutator_trace_sub_two_mul_det t g
  change (tr - 2) * d = t ^ 2 * (g 1 0) ^ 2 at hdetect
  apply sub_eq_zero.mp
  calc
    tr - (2 + t ^ 2 * (g 1 0) ^ 2 * Ring.inverse d) =
        (tr - 2) * (d * Ring.inverse d) -
          t ^ 2 * (g 1 0) ^ 2 * Ring.inverse d := by rw [hd]; ring
    _ = ((tr - 2) * d - t ^ 2 * (g 1 0) ^ 2) *
          Ring.inverse d := by ring
    _ = 0 := by rw [hdetect, sub_self, zero_mul]

theorem lowerParam_commutator_trace
    {A : Type} [CommRing A]
    (t : A) (g : Matrix.GeneralLinearGroup (Fin 2) A) :
    Matrix.trace
        (((lowerParam A t * g * (lowerParam A t)⁻¹ * g⁻¹ :
          Matrix.GeneralLinearGroup (Fin 2) A) :
          Matrix (Fin 2) (Fin 2) A)) =
      2 + t ^ 2 * (g 0 1) ^ 2 *
        Ring.inverse (Matrix.det (g : Matrix (Fin 2) (Fin 2) A)) := by
  let tr := Matrix.trace
        (((lowerParam A t * g * (lowerParam A t)⁻¹ * g⁻¹ :
          Matrix.GeneralLinearGroup (Fin 2) A) :
          Matrix (Fin 2) (Fin 2) A))
  let d := Matrix.det (g : Matrix (Fin 2) (Fin 2) A)
  have hd : d * Ring.inverse d = 1 := by
    change (Matrix.GeneralLinearGroup.det g : A) *
        Ring.inverse (Matrix.GeneralLinearGroup.det g : A) = 1
    rw [Ring.inverse_unit]
    exact Units.mul_inv (Matrix.GeneralLinearGroup.det g)
  have hdetect := lowerParam_commutator_trace_sub_two_mul_det t g
  change (tr - 2) * d = t ^ 2 * (g 0 1) ^ 2 at hdetect
  apply sub_eq_zero.mp
  calc
    tr - (2 + t ^ 2 * (g 0 1) ^ 2 * Ring.inverse d) =
        (tr - 2) * (d * Ring.inverse d) -
          t ^ 2 * (g 0 1) ^ 2 * Ring.inverse d := by rw [hd]; ring
    _ = ((tr - 2) * d - t ^ 2 * (g 0 1) ^ 2) *
          Ring.inverse d := by ring
    _ = 0 := by rw [hdetect, sub_self, zero_mul]

noncomputable def polynomialMap
    {A : Type} [CommRing A]
    (g : Matrix.GeneralLinearGroup (Fin 2) A) :
    Matrix.GeneralLinearGroup (Fin 2) (Polynomial A) :=
  Matrix.GeneralLinearGroup.map (Polynomial.C : A →+* Polynomial A) g

noncomputable def upperPolynomialCommutator
    {A : Type} [CommRing A]
    (g : Matrix.GeneralLinearGroup (Fin 2) A) :
    Matrix.GeneralLinearGroup (Fin 2) (Polynomial A) :=
  upperParam (Polynomial A) (Polynomial.X : Polynomial A) * polynomialMap g *
    (upperParam (Polynomial A) (Polynomial.X : Polynomial A))⁻¹ *
      (polynomialMap g)⁻¹

noncomputable def lowerPolynomialCommutator
    {A : Type} [CommRing A]
    (g : Matrix.GeneralLinearGroup (Fin 2) A) :
    Matrix.GeneralLinearGroup (Fin 2) (Polynomial A) :=
  lowerParam (Polynomial A) (Polynomial.X : Polynomial A) * polynomialMap g *
    (lowerParam (Polynomial A) (Polynomial.X : Polynomial A))⁻¹ *
      (polynomialMap g)⁻¹

/-- Polynomial upper-root conjugation forces the projective lower-left square
coordinate to vanish. -/
theorem lowerLeftSquare_mul_invDet_eq_zero
    {A : Type} [CommRing A] [IsReduced A]
    (h2 : IsUnit (2 : A))
    (g : Matrix.GeneralLinearGroup (Fin 2) A)
    (hu : AdjointMatrixIsUnipotent
      (GL2Adjoint.representation (Polynomial A)
        (upperPolynomialCommutator g))) :
    (g 1 0) ^ 2 *
        Ring.inverse (Matrix.det (g : Matrix (Fin 2) (Fin 2) A)) = 0 := by
  letI : IsReduced (Polynomial A) :=
    ⟨fun P hP ↦ Polynomial.ext fun n ↦
      (Polynomial.isNilpotent_iff.mp hP n).eq_zero⟩
  let gX := polynomialMap g
  let cU := upperPolynomialCommutator g
  have htraceAd :
      Matrix.trace
          (GL2Adjoint.representation (Polynomial A) cU :
            Matrix (Fin 3) (Fin 3) (Polynomial A)) = 3 :=
    trace_eq_three_of_adjointMatrixIsUnipotent hu
  have hsq :
      Matrix.trace (cU : Matrix (Fin 2) (Fin 2) (Polynomial A)) ^ 2 = 4 := by
    rw [trace_representation] at htraceAd
    have hdet : Matrix.det (cU : Matrix (Fin 2) (Fin 2) (Polynomial A)) = 1 := by
      change (Matrix.GeneralLinearGroup.det cU : Polynomial A) = 1
      simp [cU, upperPolynomialCommutator]
    rw [hdet] at htraceAd
    norm_num at htraceAd ⊢
    linear_combination htraceAd
  change
    Matrix.trace
      (((upperParam (Polynomial A) (Polynomial.X : Polynomial A) *
        polynomialMap g *
        (upperParam (Polynomial A) (Polynomial.X : Polynomial A))⁻¹ *
        (polynomialMap g)⁻¹ :
          Matrix.GeneralLinearGroup (Fin 2) (Polynomial A)) :
        Matrix (Fin 2) (Fin 2) (Polynomial A))) ^ 2 = 4 at hsq
  rw [upperParam_commutator_trace] at hsq
  change
    (2 + Polynomial.X ^ 2 * (Polynomial.C (g 1 0)) ^ 2 *
        Ring.inverse
          (Matrix.det
            (Matrix.GeneralLinearGroup.map Polynomial.C g :
              Matrix (Fin 2) (Fin 2) (Polynomial A)))) ^ 2 = 4 at hsq
  have hdetMap :
      Matrix.det
          (Matrix.GeneralLinearGroup.map Polynomial.C g :
            Matrix (Fin 2) (Fin 2) (Polynomial A)) =
        Polynomial.C (Matrix.det (g : Matrix (Fin 2) (Fin 2) A)) := by
    exact
      ((Polynomial.C : A →+* Polynomial A).map_det
        (g : Matrix (Fin 2) (Fin 2) A)).symm
  rw [hdetMap] at hsq
  have hinvMap :
      Ring.inverse (Polynomial.C (Matrix.det (g : Matrix (Fin 2) (Fin 2) A))) =
        Polynomial.C
          (Ring.inverse (Matrix.det (g : Matrix (Fin 2) (Fin 2) A))) := by
    let d := Matrix.det (g : Matrix (Fin 2) (Fin 2) A)
    have hd : IsUnit d := by
      dsimp [d]
      simpa only [Matrix.GeneralLinearGroup.val_det_apply] using!
        (Matrix.GeneralLinearGroup.det g).isUnit
    apply (hd.map Polynomial.C).mul_left_cancel
    rw [Ring.mul_inverse_cancel _ (hd.map Polynomial.C)]
    rw [← map_mul, Ring.mul_inverse_cancel _ hd, map_one]
  rw [hinvMap] at hsq
  let x := (g 1 0) ^ 2 *
    Ring.inverse (Matrix.det (g : Matrix (Fin 2) (Fin 2) A))
  have hpoly :
      Polynomial.X ^ 2 * Polynomial.C (4 * x) +
          Polynomial.X ^ 4 * Polynomial.C (x ^ 2) = 0 := by
    dsimp [x]
    simp only [map_mul, map_pow, map_ofNat]
    linear_combination hsq
  have hcoeff := congrArg (fun f : Polynomial A ↦ f.coeff 2) hpoly
  simp [Polynomial.coeff_add, Polynomial.coeff_X_pow_mul'] at hcoeff
  have h4 : IsUnit (4 : A) := by
    convert h2.pow 2 using 1 <;> norm_num
  apply h4.mul_left_cancel
  simpa using! hcoeff

/-- Polynomial lower-root conjugation forces the projective upper-right square
coordinate to vanish. -/
theorem upperRightSquare_mul_invDet_eq_zero
    {A : Type} [CommRing A] [IsReduced A]
    (h2 : IsUnit (2 : A))
    (g : Matrix.GeneralLinearGroup (Fin 2) A)
    (hl : AdjointMatrixIsUnipotent
      (GL2Adjoint.representation (Polynomial A)
        (lowerPolynomialCommutator g))) :
    (g 0 1) ^ 2 *
        Ring.inverse (Matrix.det (g : Matrix (Fin 2) (Fin 2) A)) = 0 := by
  letI : IsReduced (Polynomial A) :=
    ⟨fun P hP ↦ Polynomial.ext fun n ↦
      (Polynomial.isNilpotent_iff.mp hP n).eq_zero⟩
  let cL := lowerPolynomialCommutator g
  have htraceAd :
      Matrix.trace
          (GL2Adjoint.representation (Polynomial A) cL :
            Matrix (Fin 3) (Fin 3) (Polynomial A)) = 3 :=
    trace_eq_three_of_adjointMatrixIsUnipotent hl
  have hsq :
      Matrix.trace (cL : Matrix (Fin 2) (Fin 2) (Polynomial A)) ^ 2 = 4 := by
    rw [trace_representation] at htraceAd
    have hdet : Matrix.det (cL : Matrix (Fin 2) (Fin 2) (Polynomial A)) = 1 := by
      change (Matrix.GeneralLinearGroup.det cL : Polynomial A) = 1
      simp [cL, lowerPolynomialCommutator]
    rw [hdet] at htraceAd
    norm_num at htraceAd ⊢
    linear_combination htraceAd
  change
    Matrix.trace
      (((lowerParam (Polynomial A) (Polynomial.X : Polynomial A) *
        polynomialMap g *
        (lowerParam (Polynomial A) (Polynomial.X : Polynomial A))⁻¹ *
        (polynomialMap g)⁻¹ :
          Matrix.GeneralLinearGroup (Fin 2) (Polynomial A)) :
        Matrix (Fin 2) (Fin 2) (Polynomial A))) ^ 2 = 4 at hsq
  rw [lowerParam_commutator_trace] at hsq
  change
    (2 + Polynomial.X ^ 2 * (Polynomial.C (g 0 1)) ^ 2 *
        Ring.inverse
          (Matrix.det
            (Matrix.GeneralLinearGroup.map Polynomial.C g :
              Matrix (Fin 2) (Fin 2) (Polynomial A)))) ^ 2 = 4 at hsq
  have hdetMap :
      Matrix.det
          (Matrix.GeneralLinearGroup.map Polynomial.C g :
            Matrix (Fin 2) (Fin 2) (Polynomial A)) =
        Polynomial.C (Matrix.det (g : Matrix (Fin 2) (Fin 2) A)) := by
    exact
      ((Polynomial.C : A →+* Polynomial A).map_det
        (g : Matrix (Fin 2) (Fin 2) A)).symm
  rw [hdetMap] at hsq
  have hinvMap :
      Ring.inverse (Polynomial.C (Matrix.det (g : Matrix (Fin 2) (Fin 2) A))) =
        Polynomial.C
          (Ring.inverse (Matrix.det (g : Matrix (Fin 2) (Fin 2) A))) := by
    let d := Matrix.det (g : Matrix (Fin 2) (Fin 2) A)
    have hd : IsUnit d := by
      dsimp [d]
      simpa only [Matrix.GeneralLinearGroup.val_det_apply] using!
        (Matrix.GeneralLinearGroup.det g).isUnit
    apply (hd.map Polynomial.C).mul_left_cancel
    rw [Ring.mul_inverse_cancel _ (hd.map Polynomial.C)]
    rw [← map_mul, Ring.mul_inverse_cancel _ hd, map_one]
  rw [hinvMap] at hsq
  let x := (g 0 1) ^ 2 *
    Ring.inverse (Matrix.det (g : Matrix (Fin 2) (Fin 2) A))
  have hpoly :
      Polynomial.X ^ 2 * Polynomial.C (4 * x) +
          Polynomial.X ^ 4 * Polynomial.C (x ^ 2) = 0 := by
    dsimp [x]
    simp only [map_mul, map_pow, map_ofNat]
    linear_combination hsq
  have hcoeff := congrArg (fun f : Polynomial A ↦ f.coeff 2) hpoly
  simp [Polynomial.coeff_add, Polynomial.coeff_X_pow_mul'] at hcoeff
  have h4 : IsUnit (4 : A) := by
    convert h2.pow 2 using 1 <;> norm_num
  apply h4.mul_left_cancel
  simpa using! hcoeff

/-- Two root parameters distinguish the zero trace defect over any field in
which `2` and `3` are units. -/
theorem rootRatio_eq_zero
    {K : Type} [Field K]
    (h2 : IsUnit (2 : K)) (h3 : IsUnit (3 : K))
    {x : K}
    (hone : (2 + x) ^ 2 = 4)
    (htwo : (2 + 4 * x) ^ 2 = 4) :
    x = 0 := by
  have hx4 : x * (x + 4) = 0 := by
    linear_combination hone
  have h16x : 16 * (x * (x + 1)) = 0 := by
    linear_combination htwo
  have h16 : IsUnit (16 : K) := by
    convert h2.pow 4 using 1 <;> norm_num
  have hx1 : x * (x + 1) = 0 := by
    apply h16.mul_left_cancel
    simpa using! h16x
  rcases mul_eq_zero.mp hx4 with hx | hx4
  · exact hx
  rcases mul_eq_zero.mp hx1 with hx | hx1
  · exact hx
  exfalso
  have hthree : (3 : K) = 0 := by
    linear_combination hx4 - hx1
  exact h3.ne_zero hthree

/-- If the represented adjoint matrix is unipotent and the defining
two-dimensional matrix has determinant one, its trace has square four. -/
theorem trace_sq_eq_four_of_adjointMatrixIsUnipotent_of_det_eq_one
    {K : Type} [Field K]
    (g : Matrix.GeneralLinearGroup (Fin 2) K)
    (hg : AdjointMatrixIsUnipotent (GL2Adjoint.representation K g))
    (hdet : Matrix.det (g : Matrix (Fin 2) (Fin 2) K) = 1) :
    Matrix.trace (g : Matrix (Fin 2) (Fin 2) K) ^ 2 = 4 := by
  have htrace := trace_eq_three_of_adjointMatrixIsUnipotent hg
  rw [trace_representation, hdet] at htrace
  norm_num at htrace ⊢
  linear_combination htrace

/-- The adjoint image of a lift is the identity once it and its four root
commutators are unipotent.  This is the field-valued group-theoretic core of
the PGL2 unipotent-radical argument. -/
theorem representation_eq_one_of_root_commutators_unipotent
    {K : Type} [Field K]
    (h2 : IsUnit (2 : K)) (h3 : IsUnit (3 : K))
    (g : Matrix.GeneralLinearGroup (Fin 2) K)
    (hg : AdjointMatrixIsUnipotent (GL2Adjoint.representation K g))
    (hu1 : AdjointMatrixIsUnipotent
      (GL2Adjoint.representation K
        (upperParam K 1 * g * (upperParam K 1)⁻¹ * g⁻¹)))
    (hu2 : AdjointMatrixIsUnipotent
      (GL2Adjoint.representation K
        (upperParam K 2 * g * (upperParam K 2)⁻¹ * g⁻¹)))
    (hl1 : AdjointMatrixIsUnipotent
      (GL2Adjoint.representation K
        (lowerParam K 1 * g * (lowerParam K 1)⁻¹ * g⁻¹)))
    (hl2 : AdjointMatrixIsUnipotent
      (GL2Adjoint.representation K
        (lowerParam K 2 * g * (lowerParam K 2)⁻¹ * g⁻¹))) :
    GL2Adjoint.representation K g = 1 := by
  let d := Matrix.det (g : Matrix (Fin 2) (Fin 2) K)
  let zc := (g 1 0) ^ 2 * Ring.inverse d
  let zb := (g 0 1) ^ 2 * Ring.inverse d
  have hdetCommUpper (t : K) :
      Matrix.det
          ((upperParam K t * g * (upperParam K t)⁻¹ * g⁻¹ :
            Matrix.GeneralLinearGroup (Fin 2) K) :
            Matrix (Fin 2) (Fin 2) K) = 1 := by
    change (Matrix.GeneralLinearGroup.det
      (upperParam K t * g * (upperParam K t)⁻¹ * g⁻¹) : K) = 1
    simp
  have hdetCommLower (t : K) :
      Matrix.det
          ((lowerParam K t * g * (lowerParam K t)⁻¹ * g⁻¹ :
            Matrix.GeneralLinearGroup (Fin 2) K) :
            Matrix (Fin 2) (Fin 2) K) = 1 := by
    change (Matrix.GeneralLinearGroup.det
      (lowerParam K t * g * (lowerParam K t)⁻¹ * g⁻¹) : K) = 1
    simp
  have hcu1 :=
    trace_sq_eq_four_of_adjointMatrixIsUnipotent_of_det_eq_one
      (upperParam K 1 * g * (upperParam K 1)⁻¹ * g⁻¹) hu1
      (hdetCommUpper 1)
  have hcu2 :=
    trace_sq_eq_four_of_adjointMatrixIsUnipotent_of_det_eq_one
      (upperParam K 2 * g * (upperParam K 2)⁻¹ * g⁻¹) hu2
      (hdetCommUpper 2)
  have hcl1 :=
    trace_sq_eq_four_of_adjointMatrixIsUnipotent_of_det_eq_one
      (lowerParam K 1 * g * (lowerParam K 1)⁻¹ * g⁻¹) hl1
      (hdetCommLower 1)
  have hcl2 :=
    trace_sq_eq_four_of_adjointMatrixIsUnipotent_of_det_eq_one
      (lowerParam K 2 * g * (lowerParam K 2)⁻¹ * g⁻¹) hl2
      (hdetCommLower 2)
  rw [upperParam_commutator_trace] at hcu1 hcu2
  rw [lowerParam_commutator_trace] at hcl1 hcl2
  have hcu1' : (2 + zc) ^ 2 = 4 := by simpa [zc, d] using! hcu1
  have hcu2' : (2 + 4 * zc) ^ 2 = 4 := by
    dsimp [zc, d]
    convert hcu2 using 1 <;> ring
  have hcl1' : (2 + zb) ^ 2 = 4 := by simpa [zb, d] using! hcl1
  have hcl2' : (2 + 4 * zb) ^ 2 = 4 := by
    dsimp [zb, d]
    convert hcl2 using 1 <;> ring
  have hzc : zc = 0 := rootRatio_eq_zero h2 h3 hcu1' hcu2'
  have hzb : zb = 0 := rootRatio_eq_zero h2 h3 hcl1' hcl2'
  have hdUnit : IsUnit d := by
    dsimp [d]
    simpa only [Matrix.GeneralLinearGroup.val_det_apply] using!
      (Matrix.GeneralLinearGroup.det g).isUnit
  have hinvUnit : IsUnit (Ring.inverse d) := hdUnit.ringInverse
  have hcSq : (g 1 0) ^ 2 = 0 := by
    apply hinvUnit.mul_right_cancel
    simpa [zc] using! hzc
  have hbSq : (g 0 1) ^ 2 = 0 := by
    apply hinvUnit.mul_right_cancel
    simpa [zb] using! hzb
  have hc : g 1 0 = 0 := eq_zero_of_pow_eq_zero hcSq
  have hb : g 0 1 = 0 := eq_zero_of_pow_eq_zero hbSq
  have htraceAd := trace_eq_three_of_adjointMatrixIsUnipotent hg
  rw [trace_representation] at htraceAd
  have htraceG :
      Matrix.trace (g : Matrix (Fin 2) (Fin 2) K) ^ 2 *
          Ring.inverse d = 4 := by
    linear_combination htraceAd
  have hdetInv : d * Ring.inverse d = 1 :=
    Ring.mul_inverse_cancel d hdUnit
  have hdetEntries : d = g 0 0 * g 1 1 := by
    dsimp [d]
    rw [Matrix.det_fin_two, hb, hc]
    ring
  have hdetInvEntries :
      g 0 0 * g 1 1 * Ring.inverse d = 1 := by
    rw [← hdetEntries]
    exact hdetInv
  have hadSqInv : (g 0 0 - g 1 1) ^ 2 * Ring.inverse d = 0 := by
    rw [Matrix.trace_fin_two] at htraceG
    linear_combination htraceG - 4 * hdetInvEntries
  have hadSq : (g 0 0 - g 1 1) ^ 2 = 0 := by
    apply hinvUnit.mul_right_cancel
    simpa using! hadSqInv
  have had : g 0 0 = g 1 1 :=
    sub_eq_zero.mp (eq_zero_of_pow_eq_zero hadSq)
  have hdiagInv : g 1 1 ^ 2 * Ring.inverse d = 1 := by
    rw [had] at hdetInvEntries
    simpa only [pow_two] using! hdetInvEntries
  rw [Ring.inverse_eq_inv] at hdiagInv
  have hginv :
      ((g⁻¹ : Matrix.GeneralLinearGroup (Fin 2) K) :
          Matrix (Fin 2) (Fin 2) K) =
        Ring.inverse d • !![g 1 1, -g 0 1; -g 1 0, g 0 0] := by
    rw [Matrix.GeneralLinearGroup.coe_inv, Matrix.inv_def,
      Matrix.adjugate_fin_two]
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  rw [GL2Adjoint.representation_apply_eq_coord]
  fin_cases i <;> fin_cases j <;>
    simp [GL2Adjoint.conjugate, GL2Adjoint.sl2CoordLinearEquiv,
      Matrix.mul_apply, Fin.sum_univ_two, hginv, hb, hc, had] <;>
    linear_combination hdiagInv

/-- Reduced finite-type algebras over an algebraically closed field are
separated by their rational points. -/
theorem algHom_ext_of_forall_comp_eq
    {K : Type} [Field K] [IsAlgClosed K]
    {A B : Type} [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B]
    [Algebra.FiniteType K B] [IsReduced B]
    (f g : A →ₐ[K] B)
    (h : ∀ x : B →ₐ[K] K, x.comp f = x.comp g) :
    f = g := by
  letI : IsJacobsonRing B :=
    isJacobsonRing_of_finiteType (A := K) (B := B)
  apply AlgHom.ext
  intro a
  apply sub_eq_zero.mp
  have hmemJac : f a - g a ∈ (⊥ : Ideal B).jacobson := by
    rw [Ideal.jacobson, Ideal.mem_sInf]
    intro M hM
    rcases hM with ⟨_, hM⟩
    letI : M.IsMaximal := hM
    let L := B ⧸ M
    letI : Field L := Ideal.Quotient.field M
    letI : Algebra.FiniteType K L := by infer_instance
    letI : Module.Finite K L :=
      finite_of_finite_type_of_isJacobsonRing K L
    letI : Algebra.IsAlgebraic K L := Algebra.IsIntegral.isAlgebraic
    let ell : L →ₐ[K] K := IsAlgClosed.lift
    let q : B →ₐ[K] L := Ideal.Quotient.mkₐ K M
    let x : B →ₐ[K] K := ell.comp q
    have heq := congrArg (fun z : A →ₐ[K] K ↦ z a) (h x)
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    apply ell.injective
    simpa [x, q] using! sub_eq_zero.mpr heq
  have hJac : (⊥ : Ideal B).jacobson = ⊥ := by
    rw [← Ideal.radical_eq_jacobson]
    change nilradical B = ⊥
    exact nilradical_eq_zero B
  rw [hJac] at hmemJac
  exact hmemJac

open GL2AdjointBase

/-- Integral analogue of the rational adjoint factorization through its
scheme-theoretic image. -/
theorem integralAdjoint_factorization
    (p : ℕ) (hp : p.Prime) :
    AffineGroupHopf.Hom.comp
        (GL2AdjointIntegralModel.integralAdjointClosedSubgroup p hp).inclusion
        (GL2AdjointIntegralModel.integralAdjointQuotient p hp) =
      (GL2AdjointBase.adjointBialgHom (IntLocalizedAt p hp) :
        AffineGroupHopf.Hom
          (gl2 (IntLocalizedAt p hp))
          (gl3 (IntLocalizedAt p hp))) := by
  apply AffineGroupHopf.Hom.ext
  intro x
  rfl

/-- The adjoint coordinate morphism acts on points by the explicit adjoint
matrix over an arbitrary base ring. -/
theorem pointsMap_adjointBialgHom_matrix_base
    {R A : Type} [CommRing R] [CommRing A] [Algebra R A]
    (x : (gl2 R).Points A) :
    GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 3) R
        (AffineGroupHopf.Hom.pointsMap (A := A)
          (GL2AdjointBase.adjointBialgHom R :
            AffineGroupHopf.Hom (gl2 R) (gl3 R)) x) =
      GL2Adjoint.representation A
        (GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 2) R x) := by
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  change x (GL2AdjointBase.adjointBialgHom R
      (GeneralLinearCoordinate.entry (Fin 3) R i j)) = _
  rw [show GL2AdjointBase.adjointBialgHom R
      (GeneralLinearCoordinate.entry (Fin 3) R i j) =
        GL2AdjointBase.universalAdjointMatrix R i j from
      GL2AdjointBase.coordinatePullback_entry R i j]
  calc
    x (GL2AdjointBase.universalAdjointMatrix R i j) =
        Matrix.GeneralLinearGroup.map
          (AffineGroupHopf.Points.toAlgHom x).toRingHom
          (GL2AdjointBase.universalAdjointMatrix R) i j := by
      rw [Matrix.GeneralLinearGroup.map_apply]
      exact (AffineGroupHopf.Points.toAlgHom_apply x _).symm
    _ = GL2Adjoint.representation A
        (Matrix.GeneralLinearGroup.map
          (AffineGroupHopf.Points.toAlgHom x).toRingHom
          (GeneralLinearCoordinate.universalMatrixUnit (Fin 2) R)) i j := by
      exact congrArg
        (fun M : Matrix.GeneralLinearGroup (Fin 3) A ↦ M i j)
        (GL2Adjoint.representation_map
          (AffineGroupHopf.Points.toAlgHom x).toRingHom
          (GeneralLinearCoordinate.universalMatrixUnit (Fin 2) R)).symm
    _ = _ := by
      apply congrArg
        (fun m : Matrix.GeneralLinearGroup (Fin 2) A ↦
          GL2Adjoint.representation A m i j)
      apply Matrix.GeneralLinearGroup.ext
      intro a b
      rw [Matrix.GeneralLinearGroup.map_apply,
        GeneralLinearCoordinate.universalMatrixUnit_apply]
      rfl

noncomputable def integralGL2FibrePointsEquiv
    (p : ℕ) (hp : p.Prime)
    (K : Type) [Field K] [Algebra (IntLocalizedAt p hp) K] :
    ((gl2 (IntLocalizedAt p hp)).baseChange K).Points K ≃*
      Matrix.GeneralLinearGroup (Fin 2) K :=
  (AffineGroupHopf.pointsBaseChangeEquiv
    (gl2 (IntLocalizedAt p hp)) K K).trans
      (GeneralLinearCoordinate.affineGroupPointsMulEquiv
        (Fin 2) (IntLocalizedAt p hp))

noncomputable def integralGL3FibrePointsEquiv
    (p : ℕ) (hp : p.Prime)
    (K : Type) [Field K] [Algebra (IntLocalizedAt p hp) K] :
    ((gl3 (IntLocalizedAt p hp)).baseChange K).Points K ≃*
      Matrix.GeneralLinearGroup (Fin 3) K :=
  (AffineGroupHopf.pointsBaseChangeEquiv
    (gl3 (IntLocalizedAt p hp)) K K).trans
      (GeneralLinearCoordinate.affineGroupPointsMulEquiv
        (Fin 3) (IntLocalizedAt p hp))

/-- On a field-valued fibre, the base-changed image inclusion after the
quotient map is exactly the explicit adjoint matrix. -/
theorem integralAdjointQuotient_inclusion_matrix
    (p : ℕ) (hp : p.Prime)
    (K : Type) [Field K] [Algebra (IntLocalizedAt p hp) K]
    (x : ((gl2 (IntLocalizedAt p hp)).baseChange K).Points K) :
    integralGL3FibrePointsEquiv p hp K
        (AffineGroupHopf.Hom.pointsMap (A := K)
          ((GL2AdjointIntegralModel.integralAdjointClosedSubgroup p hp).inclusion.baseChange K)
          (AffineGroupHopf.Hom.pointsMap (A := K)
            ((GL2AdjointIntegralModel.integralAdjointQuotient p hp).baseChange K) x)) =
      GL2Adjoint.representation K (integralGL2FibrePointsEquiv p hp K x) := by
  letI : HopfAlgebra (IntLocalizedAt p hp)
      (GeneralLinearCoordinate.Coordinate (Fin 2) (IntLocalizedAt p hp)) :=
    GeneralLinearCoordinate.hopfAlgebra (Fin 2) (IntLocalizedAt p hp)
  letI : HopfAlgebra (IntLocalizedAt p hp)
      (GeneralLinearCoordinate.Coordinate (Fin 3) (IntLocalizedAt p hp)) :=
    GeneralLinearCoordinate.hopfAlgebra (Fin 3) (IntLocalizedAt p hp)
  have hfac := congrArg (fun f ↦ AffineGroupHopf.Hom.baseChange K f)
    (integralAdjoint_factorization p hp)
  change
    (AffineGroupHopf.Hom.comp
      (GL2AdjointIntegralModel.integralAdjointClosedSubgroup p hp).inclusion
      (GL2AdjointIntegralModel.integralAdjointQuotient p hp)).baseChange K =
        AffineGroupHopf.Hom.baseChange K
          (GL2AdjointBase.adjointBialgHom (IntLocalizedAt p hp) :
          AffineGroupHopf.Hom
            (gl2 (IntLocalizedAt p hp))
            (gl3 (IntLocalizedAt p hp))) at hfac
  rw [AffineGroupHopf.Hom.comp_baseChange] at hfac
  have hpoints := congrArg
    (fun f ↦ AffineGroupHopf.Hom.pointsMap (A := K) f x) hfac
  change AffineGroupHopf.Hom.pointsMap (A := K)
      (AffineGroupHopf.Hom.comp
        (AffineGroupHopf.Hom.baseChange K
          (GL2AdjointIntegralModel.integralAdjointClosedSubgroup p hp).inclusion)
        (AffineGroupHopf.Hom.baseChange K
          (GL2AdjointIntegralModel.integralAdjointQuotient p hp))) x =
    AffineGroupHopf.Hom.pointsMap (A := K)
      (AffineGroupHopf.Hom.baseChange K
        (GL2AdjointBase.adjointBialgHom (IntLocalizedAt p hp) :
          AffineGroupHopf.Hom
            (gl2 (IntLocalizedAt p hp))
            (gl3 (IntLocalizedAt p hp)))) x at hpoints
  rw [AffineGroupHopf.Hom.pointsMap_comp] at hpoints
  calc
    _ = integralGL3FibrePointsEquiv p hp K
        (AffineGroupHopf.Hom.pointsMap (A := K)
          (AffineGroupHopf.Hom.baseChange K
            (GL2AdjointBase.adjointBialgHom (IntLocalizedAt p hp) :
              AffineGroupHopf.Hom
                (gl2 (IntLocalizedAt p hp))
                (gl3 (IntLocalizedAt p hp)))) x) :=
      congrArg (integralGL3FibrePointsEquiv p hp K) hpoints
    _ = _ := by
      change GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 3)
          (IntLocalizedAt p hp)
          (AffineGroupHopf.pointsBaseChangeEquiv
            (gl3 (IntLocalizedAt p hp)) K K
            (AffineGroupHopf.Hom.pointsMap (A := K)
              (AffineGroupHopf.Hom.baseChange K
                (GL2AdjointBase.adjointBialgHom (IntLocalizedAt p hp) :
                  AffineGroupHopf.Hom
                    (gl2 (IntLocalizedAt p hp))
                    (gl3 (IntLocalizedAt p hp)))) x)) = _
      rw [AffineGroupHopf.pointsBaseChangeEquiv_naturality]
      exact pointsMap_adjointBialgHom_matrix_base
        (AffineGroupHopf.pointsBaseChangeEquiv
          (gl2 (IntLocalizedAt p hp)) K K x)

/-- Unipotence of a closed subgroup of the exact PGL2 fibre, tested in its
faithful adjoint embedding into the base-changed GL3. -/
def IsAdjointUnipotentOnGeometricPoints
    (p : ℕ) (hp : p.Prime)
    (K : Type) [Field K] [Algebra (IntLocalizedAt p hp) K]
    (H : ((GL2AdjointIntegralModel.integralPGL2 p hp).baseChange K).ClosedSubgroup) :
    Prop :=
  ∀ h ∈ H.points K,
    AdjointMatrixIsUnipotent
      (integralGL3FibrePointsEquiv p hp K
        (AffineGroupHopf.Hom.pointsMap (A := K)
          ((GL2AdjointIntegralModel.integralAdjointClosedSubgroup p hp).inclusion.baseChange K)
          h))

theorem three_mem_intPrimeCompl
    (p : ℕ) (hp : p.Prime) (five_le_p : 5 ≤ p) :
    (3 : ℤ) ∈ intPrimeCompl p hp := by
  rw [mem_intPrimeCompl_iff hp]
  intro hdiv
  have hp_dvd_three : p ∣ 3 := by exact_mod_cast hdiv
  have hp_le_three : p ≤ 3 := Nat.le_of_dvd (by decide) hp_dvd_three
  omega

theorem three_isUnit
    (p : ℕ) (hp : p.Prime) (five_le_p : 5 ≤ p) :
    IsUnit (3 : IntLocalizedAt p hp) := by
  have h := IsLocalization.map_units (IntLocalizedAt p hp)
    (⟨(3 : ℤ), three_mem_intPrimeCompl p hp five_le_p⟩ : intPrimeCompl p hp)
  simpa using! h

/-- A smooth normal adjoint-unipotent closed subgroup of the exact PGL2
fibre is the trivial closed subgroup. -/
theorem smooth_normal_adjointUnipotent_closedSubgroup_eq_trivial
    (p : ℕ) (hp : p.Prime) (five_le_p : 5 ≤ p)
    (K : Type) [Field K] [Algebra (IntLocalizedAt p hp) K] [IsAlgClosed K]
    (H : ((GL2AdjointIntegralModel.integralPGL2 p hp).baseChange K).ClosedSubgroup)
    (hsmooth : H.toAffineGroup.IsSmooth)
    (hnormal :
      StandardModularGL2GeometricReductivity.IsFunctoriallyNormal H)
    (hunipotent : IsAdjointUnipotentOnGeometricPoints p hp K H) :
    H = AffineGroupHopf.ClosedSubgroup.trivialSubgroup
      ((GL2AdjointIntegralModel.integralPGL2 p hp).baseChange K) := by
  let O := IntLocalizedAt p hp
  let G := (GL2AdjointIntegralModel.integralPGL2 p hp).baseChange K
  let G2 := (gl2 O).baseChange K
  let qK : AffineGroupHopf.Hom G2 G :=
    (GL2AdjointIntegralModel.integralAdjointQuotient p hp).baseChange K
  let M2 : G2.Points K ≃* Matrix.GeneralLinearGroup (Fin 2) K :=
    integralGL2FibrePointsEquiv p hp K
  have hqFppf : qK.IsFppfSurjective :=
    (GL2AdjointIntegralModel.integralAdjointQuotient_isFppfSurjective
      p hp five_le_p).baseChange K
  have hqSurj : Function.Surjective
      (AffineGroupHopf.Hom.pointsMap (A := K) qK) :=
    hqFppf.pointsMap_surjective_of_isAlgClosed qK
  have htwoK : IsUnit (2 : K) :=
    by
      have ht :=
        (GL2AdjointIntegralModel.two_isUnit p hp five_le_p).map (algebraMap O K)
      convert ht using 1
      exact (map_ofNat (algebraMap O K) 2).symm
  have hthreeK : IsUnit (3 : K) :=
    by
      have ht := (three_isUnit p hp five_le_p).map (algebraMap O K)
      convert ht using 1
      exact (map_ofNat (algebraMap O K) 3).symm
  have hpoints : ∀ h : G.Points K, h ∈ H.points K → h = 1 := by
    intro h hh
    obtain ⟨x, hx⟩ := hqSurj h
    let upperLift (t : K) : G2.Points K := M2.symm (upperParam K t)
    let lowerLift (t : K) : G2.Points K := M2.symm (lowerParam K t)
    let cU (t : K) : G2.Points K :=
      upperLift t * x * (upperLift t)⁻¹ * x⁻¹
    let cL (t : K) : G2.Points K :=
      lowerLift t * x * (lowerLift t)⁻¹ * x⁻¹
    have hcUMem (t : K) :
        AffineGroupHopf.Hom.pointsMap (A := K) qK (cU t) ∈ H.points K := by
      change AffineGroupHopf.Hom.pointsMap (A := K) qK
          (upperLift t * x * (upperLift t)⁻¹ * x⁻¹) ∈ H.points K
      rw [map_mul, map_mul, map_mul, map_inv, map_inv, hx]
      exact (H.points K).mul_mem
        ((hnormal K).conj_mem h hh
          (AffineGroupHopf.Hom.pointsMap (A := K) qK (upperLift t)))
        ((H.points K).inv_mem hh)
    have hcLMem (t : K) :
        AffineGroupHopf.Hom.pointsMap (A := K) qK (cL t) ∈ H.points K := by
      change AffineGroupHopf.Hom.pointsMap (A := K) qK
          (lowerLift t * x * (lowerLift t)⁻¹ * x⁻¹) ∈ H.points K
      rw [map_mul, map_mul, map_mul, map_inv, map_inv, hx]
      exact (H.points K).mul_mem
        ((hnormal K).conj_mem h hh
          (AffineGroupHopf.Hom.pointsMap (A := K) qK (lowerLift t)))
        ((H.points K).inv_mem hh)
    have hg : AdjointMatrixIsUnipotent
        (GL2Adjoint.representation K (M2 x)) := by
      rw [← integralAdjointQuotient_inclusion_matrix p hp K x]
      rw [hx]
      exact hunipotent h hh
    have hcu (t : K) : AdjointMatrixIsUnipotent
        (GL2Adjoint.representation K
          (upperParam K t * M2 x * (upperParam K t)⁻¹ * (M2 x)⁻¹)) := by
      have ht := hunipotent
        (AffineGroupHopf.Hom.pointsMap (A := K) qK (cU t)) (hcUMem t)
      rw [integralAdjointQuotient_inclusion_matrix p hp K (cU t)] at ht
      have hM2cU : M2 (cU t) =
          upperParam K t * M2 x * (upperParam K t)⁻¹ * (M2 x)⁻¹ := by
        dsimp [cU, upperLift]
        simp only [map_mul, map_inv, MulEquiv.apply_symm_apply]
      rw [hM2cU] at ht
      exact ht
    have hcl (t : K) : AdjointMatrixIsUnipotent
        (GL2Adjoint.representation K
          (lowerParam K t * M2 x * (lowerParam K t)⁻¹ * (M2 x)⁻¹)) := by
      have ht := hunipotent
        (AffineGroupHopf.Hom.pointsMap (A := K) qK (cL t)) (hcLMem t)
      rw [integralAdjointQuotient_inclusion_matrix p hp K (cL t)] at ht
      have hM2cL : M2 (cL t) =
          lowerParam K t * M2 x * (lowerParam K t)⁻¹ * (M2 x)⁻¹ := by
        dsimp [cL, lowerLift]
        simp only [map_mul, map_inv, MulEquiv.apply_symm_apply]
      rw [hM2cL] at ht
      exact ht
    have hrep : GL2Adjoint.representation K (M2 x) = 1 :=
      representation_eq_one_of_root_commutators_unipotent
        htwoK hthreeK (M2 x) hg (hcu 1) (hcu 2) (hcl 1) (hcl 2)
    let rho :=
      (GL2AdjointIntegralModel.integralAdjointClosedSubgroup p hp).inclusion.baseChange K
    have hrhoMatrix :
        integralGL3FibrePointsEquiv p hp K
          (AffineGroupHopf.Hom.pointsMap (A := K) rho h) = 1 := by
      rw [← hx, integralAdjointQuotient_inclusion_matrix]
      exact hrep
    have hrho : AffineGroupHopf.Hom.pointsMap (A := K) rho h = 1 := by
      apply (integralGL3FibrePointsEquiv p hp K).injective
      simpa using! hrhoMatrix
    apply ((GL2AdjointIntegralModel.integralAdjointClosedSubgroup p hp
      ).inclusion_isClosedImmersion.baseChange K).pointsMap_injective K
    simpa [rho] using! hrho

  let B := H.toAffineGroup.Coord
  letI : Algebra.Smooth K B := hsmooth
  letI : IsReduced B := SmoothReduced.isReduced_of_smooth K B
  let f : G.Coord →ₐ[K] B := H.ideal.mkAlgHom
  let e : G.Coord →ₐ[K] B :=
    AffineGroupHopf.Points.toAlgHom (1 : G.Points B)
  have hfe : f = e := by
    apply algHom_ext_of_forall_comp_eq f e
    intro z
    let hz : H.toAffineGroup.Points K :=
      AffineGroupHopf.Points.ofAlgHom z
    let iz : G.Points K :=
      AffineGroupHopf.Hom.pointsMap (A := K) H.inclusion hz
    have hizMem : iz ∈ H.points K := ⟨hz, rfl⟩
    have hiz : iz = 1 := hpoints iz hizMem
    apply AlgHom.ext
    intro a
    have ha := congrArg (fun y : G.Points K ↦ y a) hiz
    simpa [f, e, iz, hz, AffineGroupHopf.Hom.pointsMap_apply,
      AffineGroupHopf.Points.one_apply] using! ha
  have hIdeal : H.ideal.toIdeal =
      HopfIdeal.augmentationIdeal K G.Coord := by
    apply le_antisymm
    · intro a ha
      exact HopfIdeal.mem_augmentationIdeal.mpr
        (H.ideal.counit_zero a ha)
    · intro a ha
      have hzero : H.ideal.mkAlgHom a = 0 := by
        change f a = 0
        rw [hfe]
        change algebraMap K B (Coalgebra.counit (R := K) a) = 0
        rw [HopfIdeal.mem_augmentationIdeal.mp ha, map_zero]
      exact Ideal.Quotient.eq_zero_iff_mem.mp hzero
  apply AffineGroupHopf.ClosedSubgroup.ext
  apply HopfIdeal.ext
  change H.ideal.toIdeal = Ideal.map (AffineGroupHopf.Hom.id G)
    (HopfIdeal.augmentationIdeal K G.Coord)
  rw [hIdeal]
  change HopfIdeal.augmentationIdeal K G.Coord =
    Ideal.map (RingHom.id G.Coord)
      (HopfIdeal.augmentationIdeal K G.Coord)
  rw [Ideal.map_id]

/-- Honest reductive geometric fibres for the exact represented integral
PGL2 model. -/
def ExactPGL2HasReductiveGeometricFibres
    (p : ℕ) (hp : p.Prime) : Prop :=
  ∀ (K : Type) [Field K] [Algebra (IntLocalizedAt p hp) K] [IsAlgClosed K],
    let G := (GL2AdjointIntegralModel.integralPGL2 p hp).baseChange K
    G.IsSmooth ∧ G.IsConnected ∧
      ∀ H : G.ClosedSubgroup,
        H.toAffineGroup.IsSmooth →
        H.toAffineGroup.IsConnected →
        StandardModularGL2GeometricReductivity.IsFunctoriallyNormal H →
        IsAdjointUnipotentOnGeometricPoints p hp K H →
        H = AffineGroupHopf.ClosedSubgroup.trivialSubgroup G

/-- The exact represented integral PGL2 has smooth, connected, reductive
geometric fibres. -/
theorem integralPGL2_hasReductiveGeometricFibres
    (p : ℕ) (hp : p.Prime) (five_le_p : 5 ≤ p) :
    ExactPGL2HasReductiveGeometricFibres p hp := by
  intro K _ _ _
  let G := (GL2AdjointIntegralModel.integralPGL2 p hp).baseChange K
  refine ⟨(GL2AdjointIntegralModel.integralPGL2_isSmooth
      p hp five_le_p).baseChange K, ?_, ?_⟩
  · exact GL2AdjointIntegralModel.integralPGL2_baseChange_isConnected
      p hp five_le_p K
  · intro H hsmooth _ hnormal hunipotent
    exact smooth_normal_adjointUnipotent_closedSubgroup_eq_trivial
      p hp five_le_p K H hsmooth hnormal hunipotent

end StandardModularPGL2GeometricReductivity
end VasiuICM
