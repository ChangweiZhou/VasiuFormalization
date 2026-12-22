import RequestProject.Vasiu.OriginalPrescribedDrinfeldKernelMapOverTransition
import RequestProject.Vasiu.OriginalPrescribedDrinfeldTransitionFiniteEtale
import RequestProject.Vasiu.EtaleFibreGraphOpenImmersion

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Actual reduction-kernel graphs in the ORIGINAL transition fibre product.
Only their literal projections and open immersion property are asserted here;
coverage, disjointness, and the torsor isomorphism are separate obligations. -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace VasiuICM.StandardModularUniversalProjectiveCurve
variable (R : Type) [CommRing R] {i j : UnitDrinfeldLevel R}
  (hij : i ≤ j) (hthree : 3 ∣ i.val)
  (D : OriginalPrescribedDrinfeldAlgebra R i) (E : OriginalPrescribedDrinfeldAlgebra R j)

def originalReductionKernelGraph (C : drinfeldReductionKernel hij) :
    Spec (CommRingCat.of E.carrier) ⟶
      pullback (originalPrescribedDrinfeldTransitionMap R hij hthree D E)
        (originalPrescribedDrinfeldTransitionMap R hij hthree D E) :=
  pullback.lift (𝟙 _) (originalReductionKernelMap R hij hthree E C)
    (by simpa only [Category.id_comp] using!
      (originalReductionKernelMap_transition R hij hthree D E C).symm)

@[reassoc] theorem originalReductionKernelGraph_fst (C : drinfeldReductionKernel hij) :
    originalReductionKernelGraph R hij hthree D E C ≫ pullback.fst _ _ = 𝟙 _ :=
  pullback.lift_fst _ _ _

@[reassoc] theorem originalReductionKernelGraph_snd (C : drinfeldReductionKernel hij) :
    originalReductionKernelGraph R hij hthree D E C ≫ pullback.snd _ _ =
      originalReductionKernelMap R hij hthree E C := pullback.lift_snd _ _ _

theorem originalReductionKernelGraph_isOpenImmersion (C : drinfeldReductionKernel hij) :
    IsOpenImmersion (originalReductionKernelGraph R hij hthree D E C) := by
  letI : Etale (originalPrescribedDrinfeldTransitionMap R hij hthree D E) :=
    (originalPrescribedDrinfeldTransitionMap_finiteEtale R hij hthree D E).2
  exact etaleFibreGraph_isOpenImmersion _ _
    (originalReductionKernelMap_transition R hij hthree D E C)

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalReductionKernelGraph_fst
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalReductionKernelGraph_snd
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalReductionKernelGraph_isOpenImmersion
