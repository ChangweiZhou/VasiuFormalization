import RequestProject.Vasiu.ActualLocalizedSwapSpec

set_option autoImplicit false
noncomputable section
attribute [local instance 2000] Algebra.toSMul
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.StandardModularUniversalProjectiveCurve
variable (R : Type) [CommRing R]
local instance ActualLocalizedDiagonalSwap_tailAlgebra (i : ThreeDivisibleUnitDrinfeldLevel R) (j : Under i) :
    Algebra (actualStageRing R i) (actualStageRing R j.right) := actualStageTailAlgebra R i j
local instance ActualLocalizedDiagonalSwap_fullAlgebra (i : ThreeDivisibleUnitDrinfeldLevel R) :
    Algebra (actualStageRing R i) (originalPrescribedDrinfeldLimitRing R) := actualStageFullAlgebra R i
variable (i : ThreeDivisibleUnitDrinfeldLevel R) (s : actualStageRing R i)

/-- The diagonal swap is the identity on the literal chosen square localization. -/
theorem actualLocalizedStageSwap_self (j : Under i) :
    (actualLocalizedStageSwapEquiv R i s s j).toRingHom =
      RingHom.id (actualLocalizedStageRing R i (s*s) j) := by
  apply IsLocalization.ringHom_ext (Submonoid.powers
    (algebraMap (actualStageRing R i) (actualStageRing R j.right) (s*s)))
  apply RingHom.ext
  intro x
  change actualLocalizedStageSwapEquiv R i s s j (algebraMap _ _ x) = algebraMap _ _ x
  exact actualLocalizedStageSwapEquiv_numerator R i s s j x

theorem actualLocalizedStageSwapSpec_self (j : Under i) :
    (actualLocalizedStageSwapSpecIso R i s s j).hom =
      𝟙 (Spec (.of (actualLocalizedStageRing R i (s*s) j))) := by
  change Spec.map (CommRingCat.ofHom (actualLocalizedStageSwapEquiv R i s s j).toRingHom) = _
  rw [actualLocalizedStageSwap_self R i s j]
  exact Scheme.Spec.map_id _

/-- The diagonal swap is the identity on the literal chosen square localization. -/
theorem actualLocalizedFullSwap_self :
    (actualLocalizedFullSwapEquiv R i s s).toRingHom =
      RingHom.id (actualLocalizedFullRing R i (s*s)) := by
  apply IsLocalization.ringHom_ext (Submonoid.powers
    (algebraMap (actualStageRing R i) (originalPrescribedDrinfeldLimitRing R) (s*s)))
  apply RingHom.ext
  intro x
  change actualLocalizedFullSwapEquiv R i s s (algebraMap _ _ x) = algebraMap _ _ x
  exact actualLocalizedFullSwapEquiv_numerator R i s s x

theorem actualLocalizedFullSwapSpec_self :
    (actualLocalizedFullSwapSpecIso R i s s).hom =
      𝟙 (Spec (.of (actualLocalizedFullRing R i (s*s)))) := by
  change Spec.map (CommRingCat.ofHom (actualLocalizedFullSwapEquiv R i s s).toRingHom) = _
  rw [actualLocalizedFullSwap_self R i s]
  exact Scheme.Spec.map_id _

end VasiuICM.StandardModularUniversalProjectiveCurve
