import RequestProject.Vasiu.OriginalPrescribedDrinfeldKernelActionMap
import RequestProject.Vasiu.OriginalPrescribedDrinfeldPointsExt
import RequestProject.Vasiu.DrinfeldMatrixSectionComposition

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Identity and multiplication laws for the PRODUCED reduction-kernel maps.
The original marking row acts on the right: a_C followed by a_D is a_(C*D). -/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra GoodReductionJacobian
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree
variable (R : Type) [CommRing R] {i j : UnitDrinfeldLevel R}
  (hij : i ≤ j) (hthree : 3 ∣ i.val) (E : OriginalPrescribedDrinfeldAlgebra R j)

theorem originalReductionKernelMap_one :
    originalReductionKernelMap R hij hthree E 1 = 𝟙 _ := by
  letI : NeZero j.val := ⟨by have := j.two_le; omega⟩
  let G := (universalAbelianScheme R).toCommGroupSchemeOver
  apply E.points_ext
  · rw [originalReductionKernelMap_over,E.baseMap_eq_spec]
  · simpa only [Category.id_comp] using! E.baseMap_eq_spec
  · rw [originalReductionKernelMap_first,Category.id_comp]
    exact congrArg Subtype.val (G.matrixFirstSection_one E.baseMap E.first E.second j.two_le)
  · rw [originalReductionKernelMap_second,Category.id_comp]
    exact congrArg Subtype.val (G.matrixSecondSection_one E.baseMap E.first E.second j.two_le)

theorem originalReductionKernelMap_mul (C B : drinfeldReductionKernel hij) :
    originalReductionKernelMap R hij hthree E C ≫ originalReductionKernelMap R hij hthree E B =
      originalReductionKernelMap R hij hthree E (C*B) := by
  letI : NeZero j.val := ⟨by have := j.two_le; omega⟩
  let G := (universalAbelianScheme R).toCommGroupSchemeOver
  let f := originalReductionKernelMap R hij hthree E C
  have hf : f ≫ E.baseMap = E.baseMap := originalReductionKernelMap_over R hij hthree E C
  have hP : schemeHomOverComp f hf E.first =
      G.matrixFirstSection E.baseMap E.first E.second C.val.val :=
    Subtype.ext (originalReductionKernelMap_first R hij hthree E C)
  have hQ : schemeHomOverComp f hf E.second =
      G.matrixSecondSection E.baseMap E.first E.second C.val.val :=
    Subtype.ext (originalReductionKernelMap_second R hij hthree E C)
  have hcomb (a b : ℕ) : f ≫
      (G.toAnthropicRelativeGroupLaw.linCombOver E.baseMap E.first E.second a b).val =
      (G.toAnthropicRelativeGroupLaw.linCombOver E.baseMap
        (G.matrixFirstSection E.baseMap E.first E.second C.val.val)
        (G.matrixSecondSection E.baseMap E.first E.second C.val.val) a b).val := by
    have hh : schemeHomOverComp f hf
        (G.toAnthropicRelativeGroupLaw.linCombOver E.baseMap E.first E.second a b) =
        G.toAnthropicRelativeGroupLaw.linCombOver E.baseMap
          (G.matrixFirstSection E.baseMap E.first E.second C.val.val)
          (G.matrixSecondSection E.baseMap E.first E.second C.val.val) a b := by
      simp only [RelativeGroupLaw.linCombOver,RelativeGroupLaw.mul_natural,
        RelativeGroupLaw.nsmul_natural,hP,hQ]
    exact congrArg Subtype.val hh
  have ht := E.basis.generators_pow_eq_one G E.baseMap j.two_le
  apply E.points_ext
  · rw [Category.assoc,originalReductionKernelMap_over,originalReductionKernelMap_over,E.baseMap_eq_spec]
  · rw [originalReductionKernelMap_over,E.baseMap_eq_spec]
  · rw [Category.assoc,originalReductionKernelMap_first,originalReductionKernelMap_first]
    change f ≫ (G.toAnthropicRelativeGroupLaw.linCombOver E.baseMap E.first E.second
      (B.val.val 0 0).val (B.val.val 1 0).val).val = _
    rw [hcomb]
    exact congrArg Subtype.val
      (G.matrixFirstSection_comp E.baseMap E.first E.second ht.1 ht.2 C.val.val B.val.val)
  · rw [Category.assoc,originalReductionKernelMap_second,originalReductionKernelMap_second]
    change f ≫ (G.toAnthropicRelativeGroupLaw.linCombOver E.baseMap E.first E.second
      (B.val.val 0 1).val (B.val.val 1 1).val).val = _
    rw [hcomb]
    exact congrArg Subtype.val
      (G.matrixSecondSection_comp E.baseMap E.first E.second ht.1 ht.2 C.val.val B.val.val)

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalReductionKernelMap_one
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalReductionKernelMap_mul
