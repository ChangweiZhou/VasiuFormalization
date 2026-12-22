import RequestProject.Vasiu.OriginalCyclicOutgoingKernelData
import RequestProject.Vasiu.OriginalPrescribedDrinfeldNativeNestedKernelTransition
import RequestProject.Vasiu.NativeCubicCyclicQuotientCoefficientCurveEq

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! The SAME original outgoing families at two original source stages are
compared by the produced coefficient quotient iso and actual nested-kernel
marking equalities. No quotient/marked-family comparison is assumed. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NeronModelInfra
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree WeierstrassCubic
variable (R : Type) [CommRing R] [IsNoetherianRing R]
  {i j : UnitDrinfeldLevel R} (hij : i ≤ j) (hthree : 3 ∣ i.val)
  (D : OriginalPrescribedDrinfeldAlgebra R i) (E : OriginalPrescribedDrinfeldAlgebra R j)
  (d N M : ℕ) [NeZero d] [NeZero N] [NeZero M]
  (hd : 2 ≤ d) (hi : i.val = d*(3*N)) (hj : j.val = d*(3*M))
local instance originalCyclicCoefficientNoetherianD : IsNoetherianRing D.carrier :=
  originalPrescribedDrinfeldAlgebra_isNoetherian R D
local instance originalCyclicCoefficientNoetherianE : IsNoetherianRing E.carrier :=
  originalPrescribedDrinfeldAlgebra_isNoetherian R E
local notation "τ" => AlgHom.toRingHom (originalPrescribedDrinfeldTransition R hij hthree D E)
local notation "b" => Spec.map (CommRingCat.ofHom τ)
local notation "WD" => originalStageNativeCurve R D
local notation "WE" => originalStageNativeCurve R E
local notation "KD" => originalCyclicKernelFirst R D N
local notation "LD" => originalCyclicKernelSecond R D N
local notation "KE" => originalCyclicKernelFirst R E M
local notation "LE" => originalCyclicKernelSecond R E M
local notation "huD" => originalCyclicKernelUnit R D d N hi
local notation "hbD" => originalCyclicKernelBasis R D d N hd hi
local notation "hbE" => originalCyclicKernelBasis R E d M hd hj
local notation "hcurve" => originalStageNativeCurve_transition R hij hthree D E
local notation "hK" => originalStageCyclicCoefficient_nestedKernelFirst R hij hthree D E d N M (lt_of_lt_of_le (by decide : 0 < 2) hd) hi hj
local notation "hL" => originalStageCyclicCoefficient_nestedKernelSecond R hij hthree D E d N M (lt_of_lt_of_le (by decide : 0 < 2) hd) hi hj
local notation "HD" => OriginalMarkedFamily.family (originalCyclicOutgoingFamily R D d N hd hi)
local notation "HE" => OriginalMarkedFamily.family (originalCyclicOutgoingFamily R E d M hd hj)

def originalCyclicOutgoingCoefficientGroupIso :
    Grp.mk (HE).toCommGroupSchemeOver.overObj ≅
      Grp.mk ((HD).toCommGroupSchemeOver.baseChange b).overObj :=
  nativeCyclicQuotientCoefficientCurveEqGroupIso WD τ WE hcurve d huD
    KD LD KE LE hK hL hd hbD hbE

local notation "ec" => originalCyclicOutgoingCoefficientGroupIso R hij hthree D E d N M hd hi hj

@[reassoc] theorem originalCyclicOutgoingCoefficientGroupIso_over :
    ((HE).toCommGroupSchemeOver.groupObjectIsoCarrier
      ((HD).toCommGroupSchemeOver.baseChange b) ec).hom ≫
      ((HD).toCommGroupSchemeOver.baseChange b).hom = (HE).hom :=
  (HE).toCommGroupSchemeOver.groupObjectIsoCarrier_over
    ((HD).toCommGroupSchemeOver.baseChange b) ec

theorem originalCyclicOutgoingCoefficientGroupIso_origin :
    (HE).one ≫ ((HE).toCommGroupSchemeOver.groupObjectIsoCarrier
      ((HD).toCommGroupSchemeOver.baseChange b) ec).hom =
      ((HD).toCommGroupSchemeOver.baseChange b).one :=
  (HE).toCommGroupSchemeOver.groupObjectIsoCarrier_origin
    ((HD).toCommGroupSchemeOver.baseChange b) ec

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalCyclicOutgoingCoefficientGroupIso
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalCyclicOutgoingCoefficientGroupIso_over
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalCyclicOutgoingCoefficientGroupIso_origin
