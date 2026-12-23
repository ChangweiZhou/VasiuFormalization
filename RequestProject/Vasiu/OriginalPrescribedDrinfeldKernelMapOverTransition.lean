import RequestProject.Vasiu.OriginalPrescribedDrinfeldKernelActionMap
import RequestProject.Vasiu.OriginalPrescribedDrinfeldTransition
import RequestProject.Vasiu.OriginalPrescribedDrinfeldPointsExt

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! The constructed reduction-kernel maps lie over the ORIGINAL divisibility
transition, by actual marking uniqueness on the prescribed cut. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra GoodReductionJacobian
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree
variable (R : Type) [CommRing R] {i j : UnitDrinfeldLevel R}
  (hij : i ≤ j) (hthree : 3 ∣ i.val)
  (D : OriginalPrescribedDrinfeldAlgebra R i) (E : OriginalPrescribedDrinfeldAlgebra R j)
local instance : NeZero i.val := ⟨Nat.pos_iff_ne_zero.mp (Nat.lt_of_lt_of_le (by decide) i.two_le)⟩
local instance : NeZero j.val := ⟨Nat.pos_iff_ne_zero.mp (Nat.lt_of_lt_of_le (by decide) j.two_le)⟩

theorem originalReductionKernelMap_transition (C : drinfeldReductionKernel hij) :
    originalReductionKernelMap R hij hthree E C ≫
      originalPrescribedDrinfeldTransitionMap R hij hthree D E =
        originalPrescribedDrinfeldTransitionMap R hij hthree D E := by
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
  apply D.points_ext
  · rw [Category.assoc,originalPrescribedDrinfeldTransitionMap_over,
      originalReductionKernelMap_over,E.baseMap_eq_spec]
  · rw [originalPrescribedDrinfeldTransitionMap_over,E.baseMap_eq_spec]
  · rw [Category.assoc,originalPrescribedDrinfeldTransitionMap_first,
      G.native_nsmul_val,← Category.assoc,originalReductionKernelMap_first,
      ← G.native_nsmul_val,hP,G.native_nsmul_val]
  · rw [Category.assoc,originalPrescribedDrinfeldTransitionMap_second,
      G.native_nsmul_val,← Category.assoc,originalReductionKernelMap_second,
      ← G.native_nsmul_val,hQ,G.native_nsmul_val]

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalReductionKernelMap_transition
