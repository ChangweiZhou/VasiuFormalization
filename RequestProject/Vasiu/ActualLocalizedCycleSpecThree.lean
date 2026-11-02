import RequestProject.Vasiu.ActualLocalizedCycleSpec

set_option autoImplicit false
noncomputable section
attribute [local instance 2000] Algebra.toSMul
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.StandardModularUniversalProjectiveCurve
variable (R : Type) [CommRing R]
local instance ActualLocalizedCycleSpecThree_fullAlgebra (i : ThreeDivisibleUnitDrinfeldLevel R) :
    Algebra (actualStageRing R i) (originalPrescribedDrinfeldLimitRing R) := actualStageFullAlgebra R i
local instance ActualLocalizedCycleSpecThree_tailAlgebra (i : ThreeDivisibleUnitDrinfeldLevel R) (j : Under i) :
    Algebra (actualStageRing R i) (actualStageRing R j.right) := actualStageTailAlgebra R i j
variable (i : ThreeDivisibleUnitDrinfeldLevel R) (s t u : actualStageRing R i)

theorem actualLocalizedStageCycle_three (j : Under i) :
    (actualLocalizedStageCycleEquiv R i s t u j).toRingHom.comp
      ((actualLocalizedStageCycleEquiv R i t u s j).toRingHom.comp
        (actualLocalizedStageCycleEquiv R i u s t j).toRingHom) =
      RingHom.id (actualLocalizedStageRing R i ((s*t)*u) j) := by
  apply IsLocalization.ringHom_ext (Submonoid.powers
    (algebraMap (actualStageRing R i) (actualStageRing R j.right) ((s*t)*u)))
  apply RingHom.ext
  intro x
  change actualLocalizedStageCycleEquiv R i s t u j
    (actualLocalizedStageCycleEquiv R i t u s j
      (actualLocalizedStageCycleEquiv R i u s t j (algebraMap _ _ x))) = algebraMap _ _ x
  simp only [actualLocalizedStageCycleEquiv_numerator]

theorem actualLocalizedStageCycleSpec_three (j : Under i) :
    (actualLocalizedStageCycleSpecIso R i s t u j).hom ≫
      (actualLocalizedStageCycleSpecIso R i t u s j).hom ≫
      (actualLocalizedStageCycleSpecIso R i u s t j).hom = 𝟙 _ := by
  change Spec.map (CommRingCat.ofHom (actualLocalizedStageCycleEquiv R i s t u j).toRingHom) ≫
    Spec.map (CommRingCat.ofHom (actualLocalizedStageCycleEquiv R i t u s j).toRingHom) ≫
    Spec.map (CommRingCat.ofHom (actualLocalizedStageCycleEquiv R i u s t j).toRingHom) = _
  simp only [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  rw [actualLocalizedStageCycle_three R i s t u j]
  exact Scheme.Spec.map_id _

theorem actualLocalizedFullCycle_three :
    (actualLocalizedFullCycleEquiv R i s t u).toRingHom.comp
      ((actualLocalizedFullCycleEquiv R i t u s).toRingHom.comp
        (actualLocalizedFullCycleEquiv R i u s t).toRingHom) =
      RingHom.id (actualLocalizedFullRing R i ((s*t)*u)) := by
  apply IsLocalization.ringHom_ext (Submonoid.powers
    (algebraMap (actualStageRing R i) (originalPrescribedDrinfeldLimitRing R) ((s*t)*u)))
  apply RingHom.ext
  intro x
  change actualLocalizedFullCycleEquiv R i s t u
    (actualLocalizedFullCycleEquiv R i t u s
      (actualLocalizedFullCycleEquiv R i u s t (algebraMap _ _ x))) = algebraMap _ _ x
  simp only [actualLocalizedFullCycleEquiv_numerator]

theorem actualLocalizedFullCycleSpec_three :
    (actualLocalizedFullCycleSpecIso R i s t u).hom ≫
      (actualLocalizedFullCycleSpecIso R i t u s).hom ≫
      (actualLocalizedFullCycleSpecIso R i u s t).hom = 𝟙 _ := by
  change Spec.map (CommRingCat.ofHom (actualLocalizedFullCycleEquiv R i s t u).toRingHom) ≫
    Spec.map (CommRingCat.ofHom (actualLocalizedFullCycleEquiv R i t u s).toRingHom) ≫
    Spec.map (CommRingCat.ofHom (actualLocalizedFullCycleEquiv R i u s t).toRingHom) = _
  simp only [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  rw [actualLocalizedFullCycle_three R i s t u]
  exact Scheme.Spec.map_id _

end VasiuICM.StandardModularUniversalProjectiveCurve
