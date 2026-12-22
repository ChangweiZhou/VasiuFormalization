import RequestProject.Vasiu.OriginalPrescribedDrinfeldFiniteEtaleTorsor
import RequestProject.Verified.FpqcMorphismDescentGeneral

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! The original lower prescribed level is the categorical quotient of the
original upper prescribed level by its PRODUCED reduction-kernel action.
Descent and uniqueness hold against arbitrary scheme targets, including
nonseparated and nonreduced targets. No action, cover, or descent is assumed. -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace VasiuICM.StandardModularUniversalProjectiveCurve
variable (R : Type) [CommRing R] {i j : UnitDrinfeldLevel R}
  (hij : i ≤ j) (hthree : 3 ∣ i.val)
  (D : OriginalPrescribedDrinfeldAlgebra R i) (E : OriginalPrescribedDrinfeldAlgebra R j)

theorem originalPrescribedDrinfeld_quotient_descent {Z : Scheme}
    (g : Spec (CommRingCat.of E.carrier) ⟶ Z)
    (hg : ∀ C : drinfeldReductionKernel hij,
      originalReductionKernelMap R hij hthree E C ≫ g = g) :
    ∃! f : Spec (CommRingCat.of D.carrier) ⟶ Z,
      originalPrescribedDrinfeldTransitionMap R hij hthree D E ≫ f = g := by
  let q := originalPrescribedDrinfeldTransitionMap R hij hthree D E
  letI : IsFinite q := (originalPrescribedDrinfeldTransitionMap_finiteEtale R hij hthree D E).1
  letI : Etale q := (originalPrescribedDrinfeldTransitionMap_finiteEtale R hij hthree D E).2
  letI : Surjective q := originalPrescribedDrinfeldTransitionMap_surjective R hij hthree D E
  apply FpqcDescent.descendsMorphismsAlong_of_isAffineHom_of_general_target q g
  apply (cancel_epi (originalReductionKernelGraphsIso R hij hthree D E).hom).mp
  apply Sigma.hom_ext
  intro C
  dsimp only [q]
  simp only [← Category.assoc,originalReductionKernelGraphsIso_component,
    originalReductionKernelGraph_fst,originalReductionKernelGraph_snd,Category.id_comp,hg]


end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalPrescribedDrinfeld_quotient_descent
