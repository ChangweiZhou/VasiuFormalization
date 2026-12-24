import RequestProject.Vasiu.AwayPrincipalThreeCompatibleKernelEquiv
import RequestProject.Vasiu.AwayPrincipalLevelOriginalProjectionInvariance

/-! A coherent residual element trivial at i is lifted to an ACTUAL element
of the ORIGINAL K(i), using the proved original principal-three group
equivalence. The inverse convention is explicit in the action readback. -/
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace VasiuICM
open ModularCurveLiteralSemantics StandardModularUniversalProjectiveCurve
variable (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p)
local instance coherentOrbitLiftGroup :
    Group (OriginalCompatibleThreeKernelGroup ((basePrime p hp).localRing)) :=
  originalCompatibleThreeKernelGroupStructure ((basePrime p hp).localRing)
local instance coherentOrbitLiftMulOne :
    MulOne (OriginalCompatibleThreeKernelGroup ((basePrime p hp).localRing)) :=
  (coherentOrbitLiftGroup p hp).toDivInvMonoid.toMonoid.toMulOneClass.toMulOne
local instance coherentOrbitLiftDivisionMonoid :
    DivisionMonoid (OriginalCompatibleThreeKernelGroup ((basePrime p hp).localRing)) :=
  @Group.toDivisionMonoid _ (coherentOrbitLiftGroup p hp)

theorem awayPrincipalLevel_exists_coherent_orbit_lift
    (i : ThreeDivisibleUnitDrinfeldLevel ((basePrime p hp).localRing))
    (c : OriginalCompatibleThreeKernelGroup ((basePrime p hp).localRing))
    (hc : originalCompatibleThreeKernelEval ((basePrime p hp).localRing) i c = 1) :
    ∃ g : generalLinearTwoAwayFromPPrincipalLevel p hp i.val.val,
      (awayPrincipalThreeOriginalLimitAction p hp hp5
        (awayPrincipalLevelToThree p hp i.val.val i.property g)).asIso.hom.left =
      originalCompatibleKernelLimitMap ((basePrime p hp).localRing) c := by
  let g3 := (awayPrincipalThreeCompatibleKernelEquiv p hp hp5).symm c⁻¹
  have hres : awayPrincipalThreeOriginalIndexResidue p hp hp5 i g3 = 1 := by
    rw [awayPrincipalThreeCompatibleKernelEquiv_symm_residue]
    change (originalCompatibleThreeKernelEval ((basePrime p hp).localRing) i c)⁻¹ = 1
    rw [hc,inv_one]
  have hmem : g3.val ∈ generalLinearTwoAwayFromPPrincipalLevel p hp i.val.val := by
    refine ⟨g3.property.1,?_⟩
    apply (awayIntegralMatrixResidue_eq_one_iff p hp i.val.val
      (by have := i.val.two_le; omega)
      (originalArithmeticUnitDrinfeldLevel_coprime p hp hp5 i.val)
      (awayPrincipalThreeIntegralMatrixHom p hp g3)).mp
    exact congrArg Subtype.val hres
  let g : generalLinearTwoAwayFromPPrincipalLevel p hp i.val.val := ⟨g3.val,hmem⟩
  have hg : awayPrincipalLevelToThree p hp i.val.val i.property g = g3 := Subtype.ext rfl
  refine ⟨g,?_⟩
  rw [hg]
  have he : awayPrincipalThreeCompatibleKernelHom p hp hp5 g3 = c⁻¹ :=
    (awayPrincipalThreeCompatibleKernelEquiv p hp hp5).apply_symm_apply c⁻¹
  change originalCompatibleKernelLimitMap ((basePrime p hp).localRing)
    (awayPrincipalThreeCompatibleKernelHom p hp hp5 g3)⁻¹ = _
  rw [he,inv_inv]

end VasiuICM
#print axioms VasiuICM.awayPrincipalLevel_exists_coherent_orbit_lift
