import RequestProject.Vasiu.ModularAdelicDoubleQuotientComparison
import RequestProject.Vasiu.ModularCurveSpecialPoints
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic

namespace VasiuICM
open ModularCurveShimura StandardModularHodgePeriod

/-- The actual rational scalar point in the represented GL₂. -/
noncomputable def modularRationalScalarPoint (r : ℚˣ) : RationalGL2 :=
  (GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 2) ℚ).symm
    (Matrix.GeneralLinearGroup.scalar (Fin 2) r)

theorem modularRationalScalarPoint_real_central (r : ℚˣ) :
    rationalToRealGL2 (modularRationalScalarPoint r) ∈ Subgroup.center RealGL2 := by
  apply Matrix.GeneralLinearGroup.mem_center_iff_val_mem_range_scalar.mpr
  refine ⟨algebraMap ℚ ℝ (r : ℚ), ?_⟩
  rw [rationalToRealGL2_eq_map]
  simp only [modularRationalScalarPoint, MulEquiv.apply_symm_apply]
  ext i j
  change (if i = j then algebraMap ℚ ℝ (r : ℚ) else 0) =
    algebraMap ℚ ℝ (if i = j then (r : ℚ) else 0)
  split_ifs <;> simp

/-- Rational scalars fix every point of the actual modular Hodge domain. -/
theorem modularRationalScalarPoint_conjugate (r : ℚˣ) (J : HodgeDomain) :
    rationalConjugateHodgePoint (modularRationalScalarPoint r) J = J := by
  apply Subtype.ext
  change rationalToRealGL2 (modularRationalScalarPoint r) * J.val *
    (rationalToRealGL2 (modularRationalScalarPoint r))⁻¹ = J.val
  have hc := Subgroup.mem_center_iff.mp (modularRationalScalarPoint_real_central r) J.val
  rw [← hc, mul_inv_cancel_right]

/-- The same statement for the recorded rationalPointAction, not a replacement
trivial action on an abstract Hodge carrier. -/
theorem modularRationalScalarPoint_smul (r : ℚˣ) (J : modularRationalHodgeDomain.carrier) :
    @SMul.smul _ _ modularRationalHodgeDomain.rationalPointAction.toSMul
      (modularRationalScalarPoint r) J = J :=
  modularRationalScalarPoint_conjugate r J

#print axioms modularRationalScalarPoint_real_central
#print axioms modularRationalScalarPoint_conjugate
#print axioms modularRationalScalarPoint_smul
end VasiuICM
