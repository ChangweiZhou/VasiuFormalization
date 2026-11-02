import RequestProject.Vasiu.ActualLocalizedCycleSpec

set_option autoImplicit false
noncomputable section
attribute [local instance 2000] Algebra.toSMul
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.StandardModularUniversalProjectiveCurve
variable (R : Type) [CommRing R]
local instance ActualLocalizedCycleSpecNaturality_fullAlgebra (i : ThreeDivisibleUnitDrinfeldLevel R) :
    Algebra (actualStageRing R i) (originalPrescribedDrinfeldLimitRing R) := actualStageFullAlgebra R i
local instance ActualLocalizedCycleSpecNaturality_tailAlgebra (i : ThreeDivisibleUnitDrinfeldLevel R) (j : Under i) :
    Algebra (actualStageRing R i) (actualStageRing R j.right) := actualStageTailAlgebra R i j
variable (i : ThreeDivisibleUnitDrinfeldLevel R) (s t u : actualStageRing R i)

theorem actualLocalizedCycle_full (j : Under i) :
    (actualLocalizedStageToFull R i ((s*t)*u) j).comp
      (actualLocalizedStageCycleEquiv R i s t u j).toRingHom =
    (actualLocalizedFullCycleEquiv R i s t u).toRingHom.comp
      (actualLocalizedStageToFull R i ((t*u)*s) j) := by
  apply IsLocalization.ringHom_ext (Submonoid.powers
    (algebraMap (actualStageRing R i) (actualStageRing R j.right) ((t*u)*s)))
  apply RingHom.ext
  intro x
  change actualLocalizedStageToFull R i ((s*t)*u) j
      (actualLocalizedStageCycleEquiv R i s t u j (algebraMap _ _ x)) =
    actualLocalizedFullCycleEquiv R i s t u
      (actualLocalizedStageToFull R i ((t*u)*s) j (algebraMap _ _ x))
  simp only [actualLocalizedStageCycleEquiv_numerator,actualLocalizedFullCycleEquiv_numerator,
    actualLocalizedStageToFull_numerator]

theorem actualLocalizedCycleSpec_full (j : Under i) :
    Spec.map (CommRingCat.ofHom (actualLocalizedStageToFull R i ((s*t)*u) j)) ≫
      (actualLocalizedStageCycleSpecIso R i s t u j).hom =
    (actualLocalizedFullCycleSpecIso R i s t u).hom ≫
      Spec.map (CommRingCat.ofHom (actualLocalizedStageToFull R i ((t*u)*s) j)) := by
  change Spec.map (CommRingCat.ofHom (actualLocalizedStageToFull R i ((s*t)*u) j)) ≫
      Spec.map (CommRingCat.ofHom (actualLocalizedStageCycleEquiv R i s t u j).toRingHom) =
    Spec.map (CommRingCat.ofHom (actualLocalizedFullCycleEquiv R i s t u).toRingHom) ≫
      Spec.map (CommRingCat.ofHom (actualLocalizedStageToFull R i ((t*u)*s) j))
  rw [← Spec.map_comp, ← Spec.map_comp]
  exact congrArg (fun f => Spec.map (CommRingCat.ofHom f)) (actualLocalizedCycle_full R i s t u j)

end VasiuICM.StandardModularUniversalProjectiveCurve
