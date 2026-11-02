import RequestProject.Vasiu.ActualLocalizedCycleRingLegs
import RequestProject.Vasiu.ActualLocalizedCycleSpec
import RequestProject.Vasiu.ActualLocalizedSwapSpec

set_option autoImplicit false
noncomputable section
attribute [local instance 2000] Algebra.toSMul
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.StandardModularUniversalProjectiveCurve
variable (R : Type) [CommRing R]
local instance ActualLocalizedCycleSpecPairLegs_fullAlgebra (i : ThreeDivisibleUnitDrinfeldLevel R) :
    Algebra (actualStageRing R i) (originalPrescribedDrinfeldLimitRing R) := actualStageFullAlgebra R i
local instance ActualLocalizedCycleSpecPairLegs_tailAlgebra (i : ThreeDivisibleUnitDrinfeldLevel R) (j : Under i) :
    Algebra (actualStageRing R i) (actualStageRing R j.right) := actualStageTailAlgebra R i j
variable (i : ThreeDivisibleUnitDrinfeldLevel R) (s t u : actualStageRing R i)

theorem actualLocalizedStageCycleSpec_pair12 (j : Under i) :
    (actualLocalizedStageCycleSpecIso R i s t u j).hom ≫
      Spec.map (CommRingCat.ofHom (actualLocalizedStagePair12ToTriple R i t u s j)) =
      Spec.map (CommRingCat.ofHom (actualLocalizedStagePair23ToTriple R i s t u j)) := by
  change Spec.map (CommRingCat.ofHom (actualLocalizedStageCycleEquiv R i s t u j).toRingHom) ≫ _ = _
  rw [← Spec.map_comp]
  exact congrArg (fun f => Spec.map (CommRingCat.ofHom f))
    (actualLocalizedStageCycle_pair12 R i s t u j)

theorem actualLocalizedStageCycleSpec_pair13 (j : Under i) :
    (actualLocalizedStageCycleSpecIso R i s t u j).hom ≫
      Spec.map (CommRingCat.ofHom (actualLocalizedStagePair13ToTriple R i t u s j)) =
      Spec.map (CommRingCat.ofHom (actualLocalizedStagePair12ToTriple R i s t u j)) ≫ (actualLocalizedStageSwapSpecIso R i t s j).hom := by
  change Spec.map (CommRingCat.ofHom (actualLocalizedStageCycleEquiv R i s t u j).toRingHom) ≫ _ = _
  change _ = Spec.map (CommRingCat.ofHom (actualLocalizedStagePair12ToTriple R i s t u j)) ≫
    Spec.map (CommRingCat.ofHom (actualLocalizedStageSwapEquiv R i t s j).toRingHom)
  rw [← Spec.map_comp, ← Spec.map_comp]
  exact congrArg (fun f => Spec.map (CommRingCat.ofHom f))
    (actualLocalizedStageCycle_pair13 R i s t u j)

theorem actualLocalizedStageCycleSpec_pair23 (j : Under i) :
    (actualLocalizedStageCycleSpecIso R i s t u j).hom ≫
      Spec.map (CommRingCat.ofHom (actualLocalizedStagePair23ToTriple R i t u s j)) =
      Spec.map (CommRingCat.ofHom (actualLocalizedStagePair13ToTriple R i s t u j)) ≫ (actualLocalizedStageSwapSpecIso R i u s j).hom := by
  change Spec.map (CommRingCat.ofHom (actualLocalizedStageCycleEquiv R i s t u j).toRingHom) ≫ _ = _
  change _ = Spec.map (CommRingCat.ofHom (actualLocalizedStagePair13ToTriple R i s t u j)) ≫
    Spec.map (CommRingCat.ofHom (actualLocalizedStageSwapEquiv R i u s j).toRingHom)
  rw [← Spec.map_comp, ← Spec.map_comp]
  exact congrArg (fun f => Spec.map (CommRingCat.ofHom f))
    (actualLocalizedStageCycle_pair23 R i s t u j)

theorem actualLocalizedFullCycleSpec_pair12 :
    (actualLocalizedFullCycleSpecIso R i s t u).hom ≫
      Spec.map (CommRingCat.ofHom (actualLocalizedFullPair12ToTriple R i t u s)) =
      Spec.map (CommRingCat.ofHom (actualLocalizedFullPair23ToTriple R i s t u)) := by
  change Spec.map (CommRingCat.ofHom (actualLocalizedFullCycleEquiv R i s t u).toRingHom) ≫ _ = _
  rw [← Spec.map_comp]
  exact congrArg (fun f => Spec.map (CommRingCat.ofHom f))
    (actualLocalizedFullCycle_pair12 R i s t u)

theorem actualLocalizedFullCycleSpec_pair13 :
    (actualLocalizedFullCycleSpecIso R i s t u).hom ≫
      Spec.map (CommRingCat.ofHom (actualLocalizedFullPair13ToTriple R i t u s)) =
      Spec.map (CommRingCat.ofHom (actualLocalizedFullPair12ToTriple R i s t u)) ≫ (actualLocalizedFullSwapSpecIso R i t s).hom := by
  change Spec.map (CommRingCat.ofHom (actualLocalizedFullCycleEquiv R i s t u).toRingHom) ≫ _ = _
  change _ = Spec.map (CommRingCat.ofHom (actualLocalizedFullPair12ToTriple R i s t u)) ≫
    Spec.map (CommRingCat.ofHom (actualLocalizedFullSwapEquiv R i t s).toRingHom)
  rw [← Spec.map_comp, ← Spec.map_comp]
  exact congrArg (fun f => Spec.map (CommRingCat.ofHom f))
    (actualLocalizedFullCycle_pair13 R i s t u)

theorem actualLocalizedFullCycleSpec_pair23 :
    (actualLocalizedFullCycleSpecIso R i s t u).hom ≫
      Spec.map (CommRingCat.ofHom (actualLocalizedFullPair23ToTriple R i t u s)) =
      Spec.map (CommRingCat.ofHom (actualLocalizedFullPair13ToTriple R i s t u)) ≫ (actualLocalizedFullSwapSpecIso R i u s).hom := by
  change Spec.map (CommRingCat.ofHom (actualLocalizedFullCycleEquiv R i s t u).toRingHom) ≫ _ = _
  change _ = Spec.map (CommRingCat.ofHom (actualLocalizedFullPair13ToTriple R i s t u)) ≫
    Spec.map (CommRingCat.ofHom (actualLocalizedFullSwapEquiv R i u s).toRingHom)
  rw [← Spec.map_comp, ← Spec.map_comp]
  exact congrArg (fun f => Spec.map (CommRingCat.ofHom f))
    (actualLocalizedFullCycle_pair23 R i s t u)

end VasiuICM.StandardModularUniversalProjectiveCurve
