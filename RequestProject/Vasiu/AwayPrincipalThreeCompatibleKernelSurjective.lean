import RequestProject.Vasiu.OriginalCompatiblePrincipalThreePreimage

set_option maxHeartbeats 200000
-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace VasiuICM
open ModularCurveLiteralSemantics StandardModularUniversalProjectiveCurve
variable (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p)
local instance surjectiveArithmeticCompatibleKernelGroup : Group (OriginalCompatibleThreeKernelGroup ((basePrime p hp).localRing)) :=
  originalCompatibleThreeKernelGroupStructure ((basePrime p hp).localRing)
local instance surjectiveArithmeticCompatibleKernelMulOne : MulOne (OriginalCompatibleThreeKernelGroup ((basePrime p hp).localRing)) :=
  (originalCompatibleThreeKernelGroupStructure ((basePrime p hp).localRing)).toDivInvMonoid.toMonoid.toMulOneClass.toMulOne

theorem awayPrincipalThreeCompatibleKernelHom_surjective :
    Function.Surjective (awayPrincipalThreeCompatibleKernelHom p hp hp5) := by
  intro c
  obtain ⟨g,hg⟩ := originalCompatible_exists_principalThree_preimage p hp hp5 c
  refine ⟨g,?_⟩
  apply Subtype.ext
  funext i
  exact hg i

end VasiuICM
#print axioms VasiuICM.awayPrincipalThreeCompatibleKernelHom_surjective
