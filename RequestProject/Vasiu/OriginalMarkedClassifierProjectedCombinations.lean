import RequestProject.Vasiu.OriginalMarkedClassifierTransportCombinations
import RequestProject.Vasiu.OriginalMarkedClassifierProjectedBasis
import RequestProject.Vasiu.DrinfeldMatrixSectionArithmetic

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! The produced classifier projection preserves ordered matrix columns.
No compatibility of a separately chosen classifier is an input. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra GoodReductionJacobian
namespace VasiuICM.OriginalMarkedFamily
open AbelianSchemeCore StandardModularIntegralLevelThree StandardModularUniversalProjectiveCurve
variable (R0 : Type) [CommRing R0] {T : Type} [CommRing T] [Algebra R0 T]
variable (M : OriginalMarkedFamily T)

theorem classifierProjected_linComb (a b : ℕ)
    (U V : SchemeHomOver (𝟙 (Spec (.of T))) M.family.hom) :
    classifierProjectedSection R0 M
      (M.family.toCommGroupSchemeOver.toAnthropicRelativeGroupLaw.linCombOver (𝟙 _) U V a b) =
    (universalAbelianScheme R0).toCommGroupSchemeOver.toAnthropicRelativeGroupLaw.linCombOver
      _ (classifierProjectedSection R0 M U) (classifierProjectedSection R0 M V) a b := by
  unfold classifierProjectedSection
  rw [classifierTransport_linComb]
  let G := (universalAbelianScheme R0).toCommGroupSchemeOver
  let g := Spec.map (CommRingCat.ofHom (classifierAlgHom R0 M).toRingHom)
  change G.baseChangeProjectSection g
    ((G.baseChange g).toAnthropicRelativeGroupLaw.linCombOver (𝟙 _)
      (classifierTransportSection R0 M U) (classifierTransportSection R0 M V) a b) =
    G.toAnthropicRelativeGroupLaw.linCombOver g
      (G.baseChangeProjectSection g (classifierTransportSection R0 M U))
      (G.baseChangeProjectSection g (classifierTransportSection R0 M V)) a b
  simp only [RelativeGroupLaw.linCombOver, G.baseChangeProjectSection_mul,
    G.baseChangeProjectSection_nsmul]

theorem classifierProjected_matrixFirst {n : ℕ} [NeZero n]
    (U V : SchemeHomOver (𝟙 (Spec (.of T))) M.family.hom)
    (A : Matrix (Fin 2) (Fin 2) (ZMod n)) :
    classifierProjectedSection R0 M
      (M.family.toCommGroupSchemeOver.matrixFirstSection (𝟙 _) U V A) =
    (universalAbelianScheme R0).toCommGroupSchemeOver.matrixFirstSection _
      (classifierProjectedSection R0 M U) (classifierProjectedSection R0 M V) A :=
  classifierProjected_linComb R0 M (A 0 0).val (A 1 0).val U V

theorem classifierProjected_matrixSecond {n : ℕ} [NeZero n]
    (U V : SchemeHomOver (𝟙 (Spec (.of T))) M.family.hom)
    (A : Matrix (Fin 2) (Fin 2) (ZMod n)) :
    classifierProjectedSection R0 M
      (M.family.toCommGroupSchemeOver.matrixSecondSection (𝟙 _) U V A) =
    (universalAbelianScheme R0).toCommGroupSchemeOver.matrixSecondSection _
      (classifierProjectedSection R0 M U) (classifierProjectedSection R0 M V) A :=
  classifierProjected_linComb R0 M (A 0 1).val (A 1 1).val U V

end VasiuICM.OriginalMarkedFamily
#print axioms VasiuICM.OriginalMarkedFamily.classifierProjected_linComb
#print axioms VasiuICM.OriginalMarkedFamily.classifierProjected_matrixFirst
#print axioms VasiuICM.OriginalMarkedFamily.classifierProjected_matrixSecond
