import RequestProject.Vasiu.DrinfeldReductionKernelSectionReadback
import RequestProject.Vasiu.OriginalPrescribedDrinfeldSelfClassifier
import RequestProject.Vasiu.IntrinsicDrinfeldBasisMatrix
import RequestProject.Crystalline.IntrinsicDrinfeldLevelForget

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Constant reduction-kernel matrices produce actual endomorphisms of the
SAME original prescribed level scheme, with literal matrix-column markings. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra GoodReductionJacobian
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree
variable (R : Type) [CommRing R] {i j : UnitDrinfeldLevel R}
  (hij : i ≤ j) (hthree : 3 ∣ i.val) (E : OriginalPrescribedDrinfeldAlgebra R j)
-- Lean 4.31: a tactic proof here would pull the unrelated section hypotheses into these
-- local instances, so give the proofs as terms.
local instance : NeZero i.val := ⟨Nat.pos_iff_ne_zero.mp (Nat.lt_of_lt_of_le (by decide) i.two_le)⟩
local instance : NeZero j.val := ⟨Nat.pos_iff_ne_zero.mp (Nat.lt_of_lt_of_le (by decide) j.two_le)⟩

include hthree in
theorem originalReductionKernel_exists_selfMap (C : drinfeldReductionKernel hij) :
    ∃ f : Spec (CommRingCat.of E.carrier) ⟶ Spec (CommRingCat.of E.carrier),
      f ≫ E.baseMap = E.baseMap ∧
      f ≫ E.first.val = ((universalAbelianScheme R).toCommGroupSchemeOver.matrixFirstSection
        E.baseMap E.first E.second C.val.val).val ∧
      f ≫ E.second.val = ((universalAbelianScheme R).toCommGroupSchemeOver.matrixSecondSection
        E.baseMap E.first E.second C.val.val).val := by
  letI : NeZero i.val := ⟨by have := i.two_le; omega⟩
  letI : NeZero j.val := ⟨by have := j.two_le; omega⟩
  let G := (universalAbelianScheme R).toCommGroupSchemeOver
  letI : SmoothOfRelativeDimension 1 G.hom := projectiveCurveToBase_smoothOfRelativeDimension R
  letI : Etale (G.torsion i.val).hom := universalAbelianScheme_torsion_etale R i.val i.isUnit
  letI : Etale (G.torsion j.val).hom := universalAbelianScheme_torsion_etale R j.val j.isUnit
  have hlow := E.basis.lower_schemeTest G E.baseMap i.two_le j.two_le hij
  have ht := hlow.generators_pow_eq_one G E.baseMap i.two_le
  have hP := G.reductionKernel_lower_first E.baseMap i.two_le hij E.first E.second
    (j.val/i.val) ht.1 ht.2 C
  have hQ := G.reductionKernel_lower_second E.baseMap i.two_le hij E.first E.second
    (j.val/i.val) ht.1 ht.2 C
  have hdiv : j.val/3 = (j.val/i.val)*(i.val/3) :=
    CommGroupSchemeOver.drinfeld_quotient_comp (by decide) hthree hij
  apply exists_originalPrescribedDrinfeld_selfMap_of_basis R E
    (G.matrixFirstSection E.baseMap E.first E.second C.val.val)
    (G.matrixSecondSection E.baseMap E.first E.second C.val.val)
    (E.basis.matrix G j.two_le C.val)
  · have hh := congrArg (G.toAnthropicRelativeGroupLaw.nsmul E.baseMap (i.val/3)) hP
    rw [G.drinfeld_nsmul_nsmul,G.drinfeld_nsmul_nsmul,← hdiv] at hh
    exact (congrArg Subtype.val hh).trans E.first_lower
  · have hh := congrArg (G.toAnthropicRelativeGroupLaw.nsmul E.baseMap (i.val/3)) hQ
    rw [G.drinfeld_nsmul_nsmul,G.drinfeld_nsmul_nsmul,← hdiv] at hh
    exact (congrArg Subtype.val hh).trans E.second_lower

def originalReductionKernelMap (C : drinfeldReductionKernel hij) :
    Spec (CommRingCat.of E.carrier) ⟶ Spec (CommRingCat.of E.carrier) :=
  Classical.choose (originalReductionKernel_exists_selfMap R hij hthree E C)

theorem originalReductionKernelMap_over (C : drinfeldReductionKernel hij) :
    originalReductionKernelMap R hij hthree E C ≫ E.baseMap = E.baseMap :=
  (Classical.choose_spec (originalReductionKernel_exists_selfMap R hij hthree E C)).1

theorem originalReductionKernelMap_first (C : drinfeldReductionKernel hij) :
    originalReductionKernelMap R hij hthree E C ≫ E.first.val =
      ((universalAbelianScheme R).toCommGroupSchemeOver.matrixFirstSection
        E.baseMap E.first E.second C.val.val).val :=
  (Classical.choose_spec (originalReductionKernel_exists_selfMap R hij hthree E C)).2.1

theorem originalReductionKernelMap_second (C : drinfeldReductionKernel hij) :
    originalReductionKernelMap R hij hthree E C ≫ E.second.val =
      ((universalAbelianScheme R).toCommGroupSchemeOver.matrixSecondSection
        E.baseMap E.first E.second C.val.val).val :=
  (Classical.choose_spec (originalReductionKernel_exists_selfMap R hij hthree E C)).2.2

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalReductionKernelMap_over
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalReductionKernelMap_first
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalReductionKernelMap_second
