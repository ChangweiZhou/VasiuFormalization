import RequestProject.Vasiu.AwayPrincipalThreeCompatibleKernelHom
import RequestProject.Vasiu.OriginalArithmeticMatrixResidueSeparation

/-! Injectivity of the actual represented principal-three map into coherent
finite kernels. This is not surjectivity or faithfulness of the scheme action. -/
set_option maxHeartbeats 200000
-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace VasiuICM
open ModularCurveLiteralSemantics StandardModularUniversalProjectiveCurve
open GeneralLinearCoordinate
variable (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p)
local instance : Group (OriginalCompatibleThreeKernelGroup ((basePrime p hp).localRing)) :=
  originalCompatibleThreeKernelGroupStructure ((basePrime p hp).localRing)
local instance : MulOne (OriginalCompatibleThreeKernelGroup ((basePrime p hp).localRing)) :=
  (originalCompatibleThreeKernelGroupStructure ((basePrime p hp).localRing)).toDivInvMonoid.toMonoid.toMulOneClass.toMulOne

theorem awayPrincipalThreeCompatibleKernelHom_injective :
    Function.Injective (awayPrincipalThreeCompatibleKernelHom p hp hp5) := by
  intro g h he
  have hm : awayPrincipalThreeIntegralMatrixHom p hp g =
      awayPrincipalThreeIntegralMatrixHom p hp h := by
    apply originalArithmetic_matrix_residues_separate p hp hp5
    intro i
    have hi := congrArg (fun c : OriginalCompatibleThreeKernelGroup ((basePrime p hp).localRing) =>
      (c.val i).val) he
    exact hi
  apply Subtype.ext
  apply (affineGroupPointsMulEquiv (Fin 2) ℚ).injective
  exact congrArg Subtype.val hm

end VasiuICM
#print axioms VasiuICM.awayPrincipalThreeCompatibleKernelHom_injective
