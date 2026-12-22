import RequestProject.Vasiu.OriginalCompatibleIntegralMatrixResidue
import RequestProject.Vasiu.AwayIntegralMatrixImage
import RequestProject.Vasiu.AwayPrincipalThreeCompatibleKernelHom

/-! Every coherent family has an ACTUAL represented principal-three preimage,
with literal original-index residues. No topological equivalence is claimed. -/
set_option maxHeartbeats 200000
-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace VasiuICM
open ModularCurveLiteralSemantics StandardModularUniversalProjectiveCurve

theorem originalCompatibleThreeKernel_three_value (R : Type) [CommRing R]
    (c : OriginalCompatibleThreeKernelGroup R) :
    (c.val (originalUnitDrinfeldLevelThree R)).val = 1 := by
  have h := (c.val (originalUnitDrinfeldLevelThree R)).property
  change Matrix.GeneralLinearGroup.map (ZMod.castHom (dvd_refl 3) (ZMod 3))
    (c.val (originalUnitDrinfeldLevelThree R)).val = 1 at h
  rw [ZMod.castHom_self,Matrix.GeneralLinearGroup.map_id] at h
  exact h

theorem originalCompatible_exists_principalThree_preimage (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p)
    (c : OriginalCompatibleThreeKernelGroup ((basePrime p hp).localRing)) :
    ∃ g : generalLinearTwoAwayFromPPrincipalLevel p hp 3,
      ∀ i : ThreeDivisibleUnitDrinfeldLevel ((basePrime p hp).localRing),
        awayPrincipalThreeOriginalIndexResidue p hp hp5 i g = c.val i := by
  let M := originalCompatibleIntegralMatrix p hp hp5 c
  let gI := awayIntegralMatrixImage p hp M
  have hres : awayIntegralMatrixResidue p hp 3 (by decide)
      (three_coprime_of_prime_five_le p hp hp5) gI = 1 := by
    rw [awayIntegralMatrixResidue_image]
    exact (originalCompatibleIntegralMatrix_residue p hp hp5 c
      (originalUnitDrinfeldLevelThree ((basePrime p hp).localRing))).trans
        (originalCompatibleThreeKernel_three_value ((basePrime p hp).localRing) c)
  have hg : generalLinearTwoAwayFromPMatrixPrincipalCongruent p hp 3 gI.val :=
    (awayIntegralMatrixResidue_eq_one_iff p hp 3 (by decide)
      (three_coprime_of_prime_five_le p hp hp5) gI).mp hres
  let g := awayIntegralMatrixPrincipalPoint p hp gI hg
  refine ⟨g,fun i => ?_⟩
  apply Subtype.ext
  change awayIntegralMatrixResidue p hp i.val.val _ _
    (awayPrincipalThreeIntegralMatrixHom p hp g) = (c.val i).val
  rw [awayIntegralMatrixPrincipalPoint_matrix,awayIntegralMatrixResidue_image]
  exact originalCompatibleIntegralMatrix_residue p hp hp5 c i

end VasiuICM
#print axioms VasiuICM.originalCompatibleThreeKernel_three_value
#print axioms VasiuICM.originalCompatible_exists_principalThree_preimage
