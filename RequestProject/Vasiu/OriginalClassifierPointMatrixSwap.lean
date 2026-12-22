import RequestProject.Vasiu.DrinfeldMatrixUnsignedSwap
import RequestProject.Vasiu.OriginalClassifierPointSwapReadbacks

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! The actual classifier-point swap reads the exchanged matrix-labelled
higher columns through the SAME chosen classifier. No action relation is
assumed and no signed swap is substituted. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree OriginalMarkedFamily
variable (R : Type) [CommRing R] {i : UnitDrinfeldLevel R}
  (D : OriginalPrescribedDrinfeldAlgebra R i)
local instance matrixSwapClassifierGround : Algebra R D.carrier := outgoingSourceGroundAlgebra R D
variable {T : Type} [CommRing T] [Algebra R T]
  (M : OriginalMarkedFamily T) (φ : D.carrier →ₐ[R] T)
  (hc : Spec.map (CommRingCat.ofHom (classifierAlgHom R M).toRingHom) =
    Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ originalStageCoefficientMap R D)
  {n : ℕ} [NeZero n]
  (U V : SchemeHomOver (𝟙 (Spec (.of T))) M.family.hom)
  (C : Matrix (Fin 2) (Fin 2) (ZMod n))

include hc in
theorem classifierPoint_swap_matrixFirst
    (hV : (classifierProjectedSection R M
      (M.family.toCommGroupSchemeOver.matrixSecondSection (𝟙 _) U V C)).val =
      Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ D.second.val) :
    (Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ originalStageSwapMap R D) ≫ D.first.val =
      (classifierProjectedSection R M.swap
        (M.family.toCommGroupSchemeOver.matrixFirstSection (𝟙 _) V U (unsignedSwapConjugateMatrix C))).val := by
  rw [CommGroupSchemeOver.matrixFirst_unsignedSwap]
  exact classifierPoint_swap_first R D M φ hc _ hV

include hc in
theorem classifierPoint_swap_matrixSecond
    (hU : (classifierProjectedSection R M
      (M.family.toCommGroupSchemeOver.matrixFirstSection (𝟙 _) U V C)).val =
      Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ D.first.val) :
    (Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ originalStageSwapMap R D) ≫ D.second.val =
      (classifierProjectedSection R M.swap
        (M.family.toCommGroupSchemeOver.matrixSecondSection (𝟙 _) V U (unsignedSwapConjugateMatrix C))).val := by
  rw [CommGroupSchemeOver.matrixSecond_unsignedSwap]
  exact classifierPoint_swap_second R D M φ hc _ hU

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.classifierPoint_swap_matrixFirst
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.classifierPoint_swap_matrixSecond
