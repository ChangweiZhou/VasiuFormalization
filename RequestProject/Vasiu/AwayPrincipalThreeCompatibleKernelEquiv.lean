import RequestProject.Vasiu.AwayPrincipalThreeCompatibleKernelInjective
import RequestProject.Vasiu.AwayPrincipalThreeCompatibleKernelSurjective

/-! Algebraic group equivalence for the ORIGINAL represented principal-three
away-integral subgroup and the literal original-index coherent finite kernels.
The forward map is exactly the checked residue connector. No topological group
isomorphism, full adelic action, or faithfulness of the scheme action is asserted. -/
set_option maxHeartbeats 200000
-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace VasiuICM
open ModularCurveLiteralSemantics StandardModularUniversalProjectiveCurve
variable (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p)
local instance equivalenceArithmeticCompatibleKernelGroup : Group (OriginalCompatibleThreeKernelGroup ((basePrime p hp).localRing)) :=
  originalCompatibleThreeKernelGroupStructure ((basePrime p hp).localRing)
local instance equivalenceArithmeticCompatibleKernelMulOne : MulOne (OriginalCompatibleThreeKernelGroup ((basePrime p hp).localRing)) :=
  (originalCompatibleThreeKernelGroupStructure ((basePrime p hp).localRing)).toDivInvMonoid.toMonoid.toMulOneClass.toMulOne

def awayPrincipalThreeCompatibleKernelEquiv :
    generalLinearTwoAwayFromPPrincipalLevel p hp 3 ≃*
      OriginalCompatibleThreeKernelGroup ((basePrime p hp).localRing) :=
  MulEquiv.ofBijective (awayPrincipalThreeCompatibleKernelHom p hp hp5)
    ⟨awayPrincipalThreeCompatibleKernelHom_injective p hp hp5,
      awayPrincipalThreeCompatibleKernelHom_surjective p hp hp5⟩

@[simp] theorem awayPrincipalThreeCompatibleKernelEquiv_apply
    (g : generalLinearTwoAwayFromPPrincipalLevel p hp 3) :
    awayPrincipalThreeCompatibleKernelEquiv p hp hp5 g =
      awayPrincipalThreeCompatibleKernelHom p hp hp5 g := rfl

theorem awayPrincipalThreeCompatibleKernelEquiv_symm_residue
    (c : OriginalCompatibleThreeKernelGroup ((basePrime p hp).localRing))
    (i : ThreeDivisibleUnitDrinfeldLevel ((basePrime p hp).localRing)) :
    awayPrincipalThreeOriginalIndexResidue p hp hp5 i
      ((awayPrincipalThreeCompatibleKernelEquiv p hp hp5).symm c) = c.val i := by
  have h := congrArg
    (fun d : OriginalCompatibleThreeKernelGroup ((basePrime p hp).localRing) => d.val i)
    ((awayPrincipalThreeCompatibleKernelEquiv p hp hp5).apply_symm_apply c)
  exact h

end VasiuICM
#print axioms VasiuICM.awayPrincipalThreeCompatibleKernelEquiv
#print axioms VasiuICM.awayPrincipalThreeCompatibleKernelEquiv_apply
#print axioms VasiuICM.awayPrincipalThreeCompatibleKernelEquiv_symm_residue
