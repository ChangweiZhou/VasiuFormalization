import RequestProject.Vasiu.ActualLocalizedSquareSpec
import RequestProject.Vasiu.ActualLocalizedSquareNaturality

set_option autoImplicit false
noncomputable section
attribute [local instance 2000] Algebra.toSMul
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.StandardModularUniversalProjectiveCurve
variable (R : Type) [CommRing R]
local instance ActualLocalizedSquareSpecNaturality_fullAlgebra (i : ThreeDivisibleUnitDrinfeldLevel R) :
    Algebra (actualStageRing R i) (originalPrescribedDrinfeldLimitRing R) := actualStageFullAlgebra R i
local instance ActualLocalizedSquareSpecNaturality_tailAlgebra (i : ThreeDivisibleUnitDrinfeldLevel R) (j : Under i) :
    Algebra (actualStageRing R i) (actualStageRing R j.right) := actualStageTailAlgebra R i j
variable (i : ThreeDivisibleUnitDrinfeldLevel R) (s t : actualStageRing R i)

theorem actualLocalizedSquareSpec_full (j : Under i) :
    Spec.map (CommRingCat.ofHom (actualLocalizedStageToFull R i s j)) ≫ (actualLocalizedStageSquareSpecIso R i s j).hom =
      (actualLocalizedFullSquareSpecIso R i s).hom ≫ Spec.map (CommRingCat.ofHom (actualLocalizedStageToFull R i (s*s) j)) := by
  change Spec.map (CommRingCat.ofHom (actualLocalizedStageToFull R i s j)) ≫
      Spec.map (CommRingCat.ofHom (actualLocalizedStageSquareEquiv R i s j).toRingHom) =
    Spec.map (CommRingCat.ofHom (actualLocalizedFullSquareEquiv R i s).toRingHom) ≫
      Spec.map (CommRingCat.ofHom (actualLocalizedStageToFull R i (s*s) j))
  rw [← Spec.map_comp, ← Spec.map_comp]
  exact congrArg (fun f => Spec.map (CommRingCat.ofHom f))
    (actualLocalizedSquare_full R i s j)

theorem actualLocalizedSquareSpec_transition {j k : Under i} (h : j ⟶ k) :
    Spec.map (CommRingCat.ofHom (actualLocalizedStageTransition R i s h)) ≫ (actualLocalizedStageSquareSpecIso R i s j).hom =
      (actualLocalizedStageSquareSpecIso R i s k).hom ≫ Spec.map (CommRingCat.ofHom (actualLocalizedStageTransition R i (s*s) h)) := by
  change Spec.map (CommRingCat.ofHom (actualLocalizedStageTransition R i s h)) ≫
      Spec.map (CommRingCat.ofHom (actualLocalizedStageSquareEquiv R i s j).toRingHom) =
    Spec.map (CommRingCat.ofHom (actualLocalizedStageSquareEquiv R i s k).toRingHom) ≫
      Spec.map (CommRingCat.ofHom (actualLocalizedStageTransition R i (s*s) h))
  rw [← Spec.map_comp, ← Spec.map_comp]
  exact congrArg (fun f => Spec.map (CommRingCat.ofHom f))
    (actualLocalizedSquare_transition R i s h)

end VasiuICM.StandardModularUniversalProjectiveCurve
