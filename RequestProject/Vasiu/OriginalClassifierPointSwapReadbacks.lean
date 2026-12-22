import RequestProject.Vasiu.OriginalClassifierPointStagePullback
import RequestProject.Vasiu.OriginalMarkedComparisonSwapBaseChange
import RequestProject.Vasiu.OriginalMarkedClassifierProjectionBaseChange

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Exchanging an actual classifier point changes its coefficient and higher
labels to the classifier of the exchanged family. No equivariance is assumed. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NeronModelInfra
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree AbelianSchemeCore OriginalMarkedFamily
variable (R : Type) [CommRing R] {i : UnitDrinfeldLevel R}
  (D : OriginalPrescribedDrinfeldAlgebra R i)
local instance classifierPointSwapGround : Algebra R D.carrier := outgoingSourceGroundAlgebra R D
variable {T : Type} [CommRing T] [Algebra R T]
variable (M : OriginalMarkedFamily T) (φ : D.carrier →ₐ[R] T)
variable (hc : Spec.map (CommRingCat.ofHom (classifierAlgHom R M).toRingHom) =
  Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ originalStageCoefficientMap R D)

include hc

theorem classifierPoint_swap_coefficient :
    (Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ originalStageSwapMap R D) ≫ D.baseMap =
      Spec.map (CommRingCat.ofHom (classifierAlgHom R M.swap).toRingHom) := by
  have he := markedComparison_swapBaseChange (originalStageMarkedFamily R D) M φ.toRingHom
    (classifierPointStagePullbackIso R D M φ hc)
    (classifierPointStagePullbackIso_marked R D M φ hc)
  have heq := (classifierAlgHom_eq_iff R M.swap
    ((originalStageMarkedFamily R D).swap.baseChange φ.toRingHom)).2 ⟨_,he⟩
  rw [heq,classifierAlgHom_baseChange,nativeAlgHomSpec_comp,Category.assoc,
    (originalStageSwapMap_spec R D).1]

theorem classifierPoint_swap_projectedSection
    (U : SchemeHomOver (𝟙 (Spec (.of T))) M.family.hom)
    (P : SchemeHomOver D.baseMap (universalAbelianScheme R).hom)
    (hU : (classifierProjectedSection R M U).val =
      Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ P.val) :
    (classifierProjectedSection R M.swap U).val =
      Spec.map (CommRingCat.ofHom φ.toRingHom) ≫
        (classifierProjectedSection R (originalStageMarkedFamily R D).swap
          (originalStageIntrinsicSection R D P)).val := by
  have he := markedComparison_swapBaseChange (originalStageMarkedFamily R D) M φ.toRingHom
    (classifierPointStagePullbackIso R D M φ hc)
    (classifierPointStagePullbackIso_marked R D M φ hc)
  calc
    _ = (classifierProjectedSection R ((originalStageMarkedFamily R D).swap.baseChange φ.toRingHom)
        ((originalStageMarkedFamily R D).family.localMarkedLiftSection
          (Spec.map (CommRingCat.ofHom φ.toRingHom)) (originalStageIntrinsicSection R D P))).val :=
      classifierProjectedSection_markedIso R _ _ _ he U _
        (classifierPointStagePullbackIso_section R D M φ hc U P hU)
    _ = _ := classifierProjectedSection_baseChange R (originalStageMarkedFamily R D).swap
      φ (originalStageIntrinsicSection R D P)

theorem classifierPoint_swap_first
    (V : SchemeHomOver (𝟙 (Spec (.of T))) M.family.hom)
    (hV : (classifierProjectedSection R M V).val =
      Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ D.second.val) :
    (Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ originalStageSwapMap R D) ≫ D.first.val =
      (classifierProjectedSection R M.swap V).val := by
  rw [Category.assoc,(originalStageSwapMap_spec R D).2.1]
  exact (classifierPoint_swap_projectedSection R D M φ hc V D.second hV).symm

theorem classifierPoint_swap_second
    (U : SchemeHomOver (𝟙 (Spec (.of T))) M.family.hom)
    (hU : (classifierProjectedSection R M U).val =
      Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ D.first.val) :
    (Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ originalStageSwapMap R D) ≫ D.second.val =
      (classifierProjectedSection R M.swap U).val := by
  rw [Category.assoc,(originalStageSwapMap_spec R D).2.2]
  exact (classifierPoint_swap_projectedSection R D M φ hc U D.first hU).symm

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.classifierPoint_swap_coefficient
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.classifierPoint_swap_first
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.classifierPoint_swap_second
