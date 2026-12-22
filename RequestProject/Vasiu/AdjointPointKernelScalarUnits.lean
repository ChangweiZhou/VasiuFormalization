import RequestProject.Vasiu.GL2AdjointFppfCharts
import RequestProject.Vasiu.GL2AdjointIntegralLevel
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic

/-! The kernel of the actual represented adjoint point map consists exactly
of scalar units, over every commutative rational algebra. This is a statement
about the native point map, not a substituted abstract central quotient. -/
noncomputable section
set_option maxHeartbeats 200000
-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
namespace VasiuICM.GL2Adjoint
open AffineGroupHopf GeneralLinearCoordinate
variable (R : Type) [CommRing R] [Algebra ℚ R]

/-- Actual scalar matrices interpreted as represented GL2 points. -/
def scalarPointHom : Rˣ →* gl2.Points R :=
  (affineGroupPointsMulEquiv (Fin 2) ℚ).symm.toMonoidHom.comp
    (Matrix.GeneralLinearGroup.scalar (Fin 2))

@[simp] theorem scalarPointHom_matrix (u : Rˣ) :
    affineGroupPointsMulEquiv (Fin 2) ℚ (scalarPointHom R u) =
      Matrix.GeneralLinearGroup.scalar (Fin 2) u :=
  (affineGroupPointsMulEquiv (Fin 2) ℚ).apply_symm_apply _

/-- Scalar units are killed by the actual quotient map. -/
theorem scalarPointHom_adjoint (u : Rˣ) :
    Hom.pointsMap (A := R) adjointQuotient (scalarPointHom R u) = 1 := by
  apply GL2AdjointIntegralLevel.adjointImageInclusion_isClosedImmersion.pointsMap_injective R
  apply (affineGroupPointsMulEquiv (Fin 3) ℚ).injective
  rw [map_one, map_one, ← Hom.pointsMap_comp, adjoint_factorization,
    pointsMap_adjointBialgHom_matrix, scalarPointHom_matrix, representation_scalar]

/-- Conversely, the native adjoint representation detects only scalar units
in its kernel. The scalar is a unit, not merely a ring element. -/
theorem adjointPoint_eq_one_iff_scalar (g : gl2.Points R) :
    Hom.pointsMap (A := R) adjointQuotient g = 1 ↔
      ∃ u : Rˣ, g = scalarPointHom R u := by
  constructor
  · intro h
    have hrep : representation R (affineGroupPointsMulEquiv (Fin 2) ℚ g) = 1 := by
      have hi := congrArg (Hom.pointsMap (A := R) adjointImageInclusion) h
      have hm := congrArg (affineGroupPointsMulEquiv (Fin 3) ℚ) hi
      rw [map_one, map_one, ← Hom.pointsMap_comp, adjoint_factorization,
        pointsMap_adjointBialgHom_matrix] at hm
      exact hm
    have hc := representation_eq_one_mem_center
      (affineGroupPointsMulEquiv (Fin 2) ℚ g) hrep
    rw [Matrix.GeneralLinearGroup.center_eq_range_scalar] at hc
    obtain ⟨u, hu⟩ := hc
    refine ⟨u, ?_⟩
    apply (affineGroupPointsMulEquiv (Fin 2) ℚ).injective
    rw [scalarPointHom_matrix]
    exact hu.symm
  · rintro ⟨u, rfl⟩
    exact scalarPointHom_adjoint R u

/-- Kernel equality at the actual group-homomorphism level. -/
theorem adjointPoint_kernel_eq_scalarRange :
    (Hom.pointsMap (A := R) adjointQuotient).ker = (scalarPointHom R).range := by
  ext g
  change (Hom.pointsMap (A := R) adjointQuotient g = 1) ↔
    ∃ u : Rˣ, scalarPointHom R u = g
  rw [adjointPoint_eq_one_iff_scalar]
  constructor <;> rintro ⟨u, h⟩ <;> exact ⟨u, h.symm⟩

#print axioms scalarPointHom_adjoint
#print axioms adjointPoint_eq_one_iff_scalar
#print axioms adjointPoint_kernel_eq_scalarRange
end VasiuICM.GL2Adjoint
