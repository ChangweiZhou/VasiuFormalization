import RequestProject.Vasiu.OriginalPrescribedKernelSwapFiniteSquare
import RequestProject.Vasiu.OriginalPrincipalThreeUnsignedSwapConjugation

/-! Actual unsigned-swap conjugation at every ORIGINAL principal-three stage.
The represented conjugate and its inverse-residue matrix are produced, not
assumed; the swap itself is not claimed to belong to principal level three. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra
namespace VasiuICM
open ModularCurveLiteralSemantics StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree
variable (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p)
variable (g : generalLinearTwoAwayFromPPrincipalLevel p hp 3)
variable (i : ThreeDivisibleUnitDrinfeldLevel ((basePrime p hp).localRing))
variable (D : OriginalPrescribedDrinfeldAlgebra ((basePrime p hp).localRing) i.val)

theorem awayPrincipalThreeSwap_finiteIntertwining :
    originalReductionKernelMap ((basePrime p hp).localRing)
      (i := (originalUnitDrinfeldLevelThree ((basePrime p hp).localRing)).val)
      i.property (dvd_refl 3) D (awayPrincipalThreeOriginalIndexResidue p hp hp5 i g⁻¹) ≫
      originalStageSwapMap ((basePrime p hp).localRing) D =
    originalStageSwapMap ((basePrime p hp).localRing) D ≫
      originalReductionKernelMap ((basePrime p hp).localRing)
        (i := (originalUnitDrinfeldLevelThree ((basePrime p hp).localRing)).val)
        i.property (dvd_refl 3) D (awayPrincipalThreeOriginalIndexResidue p hp hp5 i
          (originalPrincipalThreeUnsignedSwapConjugate p hp hp5 g)⁻¹) := by
  apply originalKernelSwap_finite_square ((basePrime p hp).localRing) i.property (dvd_refl 3) D
  have h := congrArg Units.val (originalPrincipalThreeUnsignedSwapConjugate_index_inverse p hp hp5 i g)
  exact h.trans (by
    ext a b
    exact unsignedSwapConjugate_val_apply (ZMod i.val.val)
      (awayPrincipalThreeOriginalIndexResidue p hp hp5 i g⁻¹).val a b)

end VasiuICM
#print axioms VasiuICM.awayPrincipalThreeSwap_finiteIntertwining
