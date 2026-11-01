import RequestProject.Vasiu.ActualLocalizedSwapSpec
import RequestProject.Vasiu.ActualLocalizedSwapNaturality

set_option autoImplicit false
noncomputable section
attribute [local instance 2000] Algebra.toSMul
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.StandardModularUniversalProjectiveCurve
variable (R : Type) [CommRing R]
local instance ActualLocalizedSwapSpecNaturality_fullAlgebra (i : ThreeDivisibleUnitDrinfeldLevel R) :
    Algebra (actualStageRing R i) (originalPrescribedDrinfeldLimitRing R) := actualStageFullAlgebra R i
local instance ActualLocalizedSwapSpecNaturality_tailAlgebra (i : ThreeDivisibleUnitDrinfeldLevel R) (j : Under i) :
    Algebra (actualStageRing R i) (actualStageRing R j.right) := actualStageTailAlgebra R i j
variable (i : ThreeDivisibleUnitDrinfeldLevel R) (s t : actualStageRing R i)

theorem actualLocalizedSwapSpec_full (j : Under i) :
    Spec.map (CommRingCat.ofHom (actualLocalizedStageToFull R i (t*s) j)) ≫ (actualLocalizedStageSwapSpecIso R i s t j).hom =
      (actualLocalizedFullSwapSpecIso R i s t).hom ≫ Spec.map (CommRingCat.ofHom (actualLocalizedStageToFull R i (s*t) j)) := by
  change Spec.map (CommRingCat.ofHom (actualLocalizedStageToFull R i (t*s) j)) ≫
      Spec.map (CommRingCat.ofHom (actualLocalizedStageSwapEquiv R i s t j).toRingHom) =
    Spec.map (CommRingCat.ofHom (actualLocalizedFullSwapEquiv R i s t).toRingHom) ≫
      Spec.map (CommRingCat.ofHom (actualLocalizedStageToFull R i (s*t) j))
  rw [← Spec.map_comp, ← Spec.map_comp]
  exact congrArg (fun f => Spec.map (CommRingCat.ofHom f))
    (actualLocalizedSwap_full R i s t j)

theorem actualLocalizedSwapSpec_transition {j k : Under i} (h : j ⟶ k) :
    Spec.map (CommRingCat.ofHom (actualLocalizedStageTransition R i (t*s) h)) ≫ (actualLocalizedStageSwapSpecIso R i s t j).hom =
      (actualLocalizedStageSwapSpecIso R i s t k).hom ≫ Spec.map (CommRingCat.ofHom (actualLocalizedStageTransition R i (s*t) h)) := by
  change Spec.map (CommRingCat.ofHom (actualLocalizedStageTransition R i (t*s) h)) ≫
      Spec.map (CommRingCat.ofHom (actualLocalizedStageSwapEquiv R i s t j).toRingHom) =
    Spec.map (CommRingCat.ofHom (actualLocalizedStageSwapEquiv R i s t k).toRingHom) ≫
      Spec.map (CommRingCat.ofHom (actualLocalizedStageTransition R i (s*t) h))
  rw [← Spec.map_comp, ← Spec.map_comp]
  exact congrArg (fun f => Spec.map (CommRingCat.ofHom f))
    (actualLocalizedSwap_transition R i s t h)

end VasiuICM.StandardModularUniversalProjectiveCurve
