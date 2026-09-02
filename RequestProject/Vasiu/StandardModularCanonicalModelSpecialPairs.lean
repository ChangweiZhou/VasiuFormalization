import RequestProject.Vasiu.StandardModularCanonicalModelIndex
import RequestProject.Vasiu.ModularCurveSpecialPointTorus

/-!
# Special pairs at the exact modular canonical-model index

Every represented modular special Hodge point determines its actual rational
centralizer torus inside `GL₂/ℚ`.  This module packages that construction at
the prime-to-`p` principal-level canonical-model index and proves that all
rational points of the torus fix the selected Hodge point.

The fixed-point statement is not an extra source field.  After scalar
extension to `ℝ`, both the rational torus point and the Hodge complex
structure lie in the same rank-two commutative centralizer, so they commute;
conjugation therefore fixes the Hodge point.
-/

namespace VasiuICM
namespace StandardModularCanonicalModel

open ModularCurveShimura

/-- The exact canonical-model special pair attached to an arbitrary
represented modular special Hodge point. -/
noncomputable def specialPair
    (p : ℕ) (hp : p.Prime) (c : ModularPrincipalLevelIndex p)
    (J : HodgeDomain) (hJ : IsSpecialHodgePoint J) :
    CanonicalModelSpecialPair (principalComplexIndex p hp c) where
  torus := ModularCurveSpecialCentralizer.rationalTorus J hJ
  embedding := ModularCurveSpecialCentralizer.rationalInclusion J hJ
  embedding_points_injective := by
    intro A _ _
    exact AffineGroupHopf.ClosedSubgroup.inclusion_pointsMap_injective
      (ModularCurveSpecialCentralizer.closedSubgroup J hJ) A
  hodgePoint := J
  hodgePoint_fixed := by
    intro t
    let q : RationalMatrixCentralizer.ambientGroup.Points ℚ :=
      AffineGroupHopf.Hom.pointsMap
        (ModularCurveSpecialCentralizer.rationalInclusion J hJ) t
    let tR : (ModularCurveSpecialCentralizer.rationalTorus J hJ).Points ℝ :=
      AffineGroupHopf.Points.mapAlg
        (ModularCurveSpecialCentralizer.rationalTorus J hJ)
        (IsScalarTower.toAlgHom ℚ ℚ ℝ) t
    let qR : RationalMatrixCentralizer.ambientGroup.Points ℝ :=
      AffineGroupHopf.Hom.pointsMap
        (ModularCurveSpecialCentralizer.rationalInclusion J hJ) tR
    have hqR_mem :
        qR ∈ (ModularCurveSpecialCentralizer.closedSubgroup J hJ).points ℝ := by
      exact ⟨tR, rfl⟩
    have hcommPoints :
        qR * ModularCurveSpecialCentralizer.hodgeRealPoint J =
          ModularCurveSpecialCentralizer.hodgeRealPoint J * qR :=
      ModularCurveSpecialCentralizer.points_mul_comm J hJ hqR_mem
        (ModularCurveSpecialCentralizer.hodgeRealPoint_mem_centralizer J hJ)
    have hqR_matrix :
        (GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 2) ℚ qR :
            Matrix (Fin 2) (Fin 2) ℝ) =
          (rationalToRealGL2 q : Matrix (Fin 2) (Fin 2) ℝ) := by
      rw [ModularCurveSpecialCentralizer.rationalToRealGL2_eq_matrixMap]
      ext i j
      rfl
    have hqR_group :
        GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 2) ℚ qR =
          rationalToRealGL2 q := by
      apply Matrix.GeneralLinearGroup.ext
      intro i j
      exact congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M i j) hqR_matrix
    have hcommGroup :
        rationalToRealGL2 q * J.1 = J.1 * rationalToRealGL2 q := by
      have h := congrArg
        (GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 2) ℚ)
        hcommPoints
      simp only [map_mul] at h
      rw [hqR_group] at h
      simpa only [ModularCurveSpecialCentralizer.hodgeRealPoint,
        MulEquiv.apply_symm_apply] using h
    apply Subtype.ext
    change rationalToRealGL2 q * J.1 * (rationalToRealGL2 q)⁻¹ = J.1
    rw [hcommGroup, mul_assoc]
    simp

end StandardModularCanonicalModel
end VasiuICM
