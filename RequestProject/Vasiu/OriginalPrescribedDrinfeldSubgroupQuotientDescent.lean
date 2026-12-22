import RequestProject.Vasiu.OriginalPrescribedDrinfeldSubgroupGraphsIso
import RequestProject.Verified.FpqcMorphismDescentGeneral

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! The literal original-stage invariant quotient is the categorical quotient
by the actual subgroup action, for arbitrary scheme targets. No quotient,
freeness, cover, or descent hypothesis is supplied. -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace VasiuICM.StandardModularUniversalProjectiveCurve
variable (R : Type) [CommRing R] {i j : UnitDrinfeldLevel R}
  (hij : i ≤ j) (hthree : 3 ∣ i.val)
  (D : OriginalPrescribedDrinfeldAlgebra R i) (E : OriginalPrescribedDrinfeldAlgebra R j)
  (H : Subgroup (drinfeldReductionKernel hij))

theorem originalPrescribedDrinfeld_subgroup_quotient_descent {Z : Scheme}
    (g : Spec (CommRingCat.of E.carrier) ⟶ Z)
    (hg : ∀ C : H, originalReductionKernelMap R hij hthree E C.val ≫ g = g) :
    ∃! f : Spec (CommRingCat.of
      (originalKernelSubgroupInvariantAlgebra R hij hthree D E H)) ⟶ Z,
      originalKernelSubgroupQuotientProj R hij hthree D E H ≫ f = g := by
  let q := originalKernelSubgroupQuotientProj R hij hthree D E H
  have hq := originalKernelSubgroupQuotientProj_finiteEtale_surjective R hij hthree D E H
  letI : IsFinite q := hq.1
  letI : Etale q := hq.2.1
  letI : Surjective q := hq.2.2
  apply FpqcDescent.descendsMorphismsAlong_of_isAffineHom_of_general_target q g
  apply (cancel_epi (originalKernelSubgroupGraphsIso R hij hthree D E H).hom).mp
  apply Sigma.hom_ext
  intro C
  dsimp only [q]
  simp only [← Category.assoc,originalKernelSubgroupGraphsIso_component,
    originalKernelSubgroupGraph_fst,originalKernelSubgroupGraph_snd,Category.id_comp,hg]

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalPrescribedDrinfeld_subgroup_quotient_descent
