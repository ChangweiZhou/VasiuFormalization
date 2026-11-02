import RequestProject.Vasiu.ActualLocalizedCycleEquiv

set_option autoImplicit false
noncomputable section
attribute [local instance 2000] Algebra.toSMul
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.StandardModularUniversalProjectiveCurve
variable (R : Type) [CommRing R]
local instance ActualLocalizedCycleSpec_fullAlgebra (i : ThreeDivisibleUnitDrinfeldLevel R) :
    Algebra (actualStageRing R i) (originalPrescribedDrinfeldLimitRing R) := actualStageFullAlgebra R i
local instance ActualLocalizedCycleSpec_tailAlgebra (i : ThreeDivisibleUnitDrinfeldLevel R) (j : Under i) :
    Algebra (actualStageRing R i) (actualStageRing R j.right) := actualStageTailAlgebra R i j
variable (i : ThreeDivisibleUnitDrinfeldLevel R) (s t u : actualStageRing R i)

def actualLocalizedStageCycleSpecIso (j : Under i) :
    Spec (.of (actualLocalizedStageRing R i ((s*t)*u) j)) ≅
      Spec (.of (actualLocalizedStageRing R i ((t*u)*s) j)) :=
  Scheme.Spec.mapIso (actualLocalizedStageCycleEquiv R i s t u j).toRingEquiv.toCommRingCatIso.op

def actualLocalizedFullCycleSpecIso :
    Spec (.of (actualLocalizedFullRing R i ((s*t)*u))) ≅
      Spec (.of (actualLocalizedFullRing R i ((t*u)*s))) :=
  Scheme.Spec.mapIso (actualLocalizedFullCycleEquiv R i s t u).toRingEquiv.toCommRingCatIso.op

end VasiuICM.StandardModularUniversalProjectiveCurve
