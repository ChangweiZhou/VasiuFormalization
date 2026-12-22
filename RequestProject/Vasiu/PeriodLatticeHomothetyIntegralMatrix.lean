import RequestProject.Vasiu.PeriodLatticeRigidity
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-! The integer matrix of the actual lattice scaling, with its actual inverse.
Columns express s times K's periods in L's native integer lattice basis.
No Hodge action, determinant sign, or residual marking relation is asserted.
-/
noncomputable section
set_option maxHeartbeats 200000
-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
namespace VasiuICM.PeriodLatticeHomothetyIntegralMatrix

variable {L K : PeriodPair} {s : ℂ}

def scalingEquiv (hs : s ≠ 0)
    (hmem : ∀ w : ℂ, w ∈ K.lattice ↔ s * w ∈ L.lattice) :
    K.lattice ≃ₗ[ℤ] L.lattice where
  toFun w := ⟨s * w, (hmem w).mp w.2⟩
  invFun w := ⟨s⁻¹ * w, (hmem _).mpr (by
    rw [← mul_assoc, mul_inv_cancel₀ hs, one_mul]
    exact w.2)⟩
  left_inv w := Subtype.ext (by simp [← mul_assoc, hs])
  right_inv w := Subtype.ext (by simp [← mul_assoc, hs])
  map_add' w v := Subtype.ext (by simp [mul_add])
  map_smul' r w := by
    apply Subtype.ext
    change s * (r • (w : ℂ)) = r • (s * (w : ℂ))
    simp only [zsmul_eq_mul]
    ring

def integralMatrix (hs : s ≠ 0)
    (hmem : ∀ w : ℂ, w ∈ K.lattice ↔ s * w ∈ L.lattice) :
    Matrix.GeneralLinearGroup (Fin 2) ℤ where
  val := LinearMap.toMatrix K.latticeBasis L.latticeBasis
    (scalingEquiv hs hmem).toLinearMap
  inv := LinearMap.toMatrix L.latticeBasis K.latticeBasis
    (scalingEquiv hs hmem).symm.toLinearMap
  val_inv := by
    rw [← LinearMap.toMatrix_comp, LinearEquiv.comp_symm, LinearMap.toMatrix_id]
  inv_val := by
    rw [← LinearMap.toMatrix_comp, LinearEquiv.symm_comp, LinearMap.toMatrix_id]

theorem integralMatrix_column (hs : s ≠ 0)
    (hmem : ∀ w : ℂ, w ∈ K.lattice ↔ s * w ∈ L.lattice) (j : Fin 2) :
    ((integralMatrix hs hmem) 0 j : ℂ) * L.ω₁ +
      ((integralMatrix hs hmem) 1 j : ℂ) * L.ω₂ =
        s * (K.latticeBasis j : ℂ) := by
  have h := L.latticeBasis.sum_repr (scalingEquiv hs hmem (K.latticeBasis j))
  have hc := congrArg (fun w : L.lattice => (w : ℂ)) h
  simpa only [Fin.sum_univ_two, Submodule.coe_add, Submodule.coe_smul_of_tower,
    PeriodPair.latticeBasis_zero, PeriodPair.latticeBasis_one, zsmul_eq_mul,
    integralMatrix, LinearMap.toMatrix_apply, scalingEquiv] using! hc

theorem integralMatrix_periods (hs : s ≠ 0)
    (hmem : ∀ w : ℂ, w ∈ K.lattice ↔ s * w ∈ L.lattice) :
    ((integralMatrix hs hmem) 0 0 : ℂ) * L.ω₁ +
      ((integralMatrix hs hmem) 1 0 : ℂ) * L.ω₂ = s * K.ω₁ ∧
    ((integralMatrix hs hmem) 0 1 : ℂ) * L.ω₁ +
      ((integralMatrix hs hmem) 1 1 : ℂ) * L.ω₂ = s * K.ω₂ := by
  constructor
  · simpa only [PeriodPair.latticeBasis_zero] using! integralMatrix_column hs hmem 0
  · simpa only [PeriodPair.latticeBasis_one] using! integralMatrix_column hs hmem 1

#print axioms integralMatrix
#print axioms integralMatrix_periods
end VasiuICM.PeriodLatticeHomothetyIntegralMatrix
