import RequestProject.Vasiu.OriginalNativeSectionCrossGround
import RequestProject.Vasiu.NativeCyclicHigherCoefficientHigherComparison
import RequestProject.Vasiu.OriginalPrescribedDrinfeldCyclicOutgoingMap

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Genuine coefficient comparison of the original outgoing quotients,
using the actual native cyclic receiver, not an arbitrary transported quotient. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree WeierstrassCubic AbelianSchemeCore
variable (R S : Type) [CommRing R] [CommRing S] [Algebra R S]
  [IsNoetherianRing R] [IsNoetherianRing S]
variable {i : UnitDrinfeldLevel R} {j : UnitDrinfeldLevel S}
  (D : OriginalPrescribedDrinfeldAlgebra R i) (E : OriginalPrescribedDrinfeldAlgebra S j)
  (hn : i.val = j.val) (d N : ℕ) [NeZero d] [NeZero N]
  (hd : 2 ≤ d) (hi : i.val = d*(3*N)) (hj : j.val = d*(3*N))
local instance originalCyclicOutgoingCrossGroundComparisonInstance1 : IsNoetherianRing D.carrier := originalPrescribedDrinfeldAlgebra_isNoetherian R D
local instance originalCyclicOutgoingCrossGroundComparisonInstance2 : IsNoetherianRing E.carrier := originalPrescribedDrinfeldAlgebra_isNoetherian S E
local notation "W" => originalStageNativeCurve R D
local notation "V" => originalStageNativeCurve S E
local notation "phi" => originalPrescribedCoefficientStageRingHom R S D E hn
local notation "hc" => originalStageNativeCurve_crossGround R S D E hn
local notation "hu" => originalStageNative_cyclicUpper_isUnit R D d N hi
local notation "A" => originalStageNativeFirst R D
local notation "B" => originalStageNativeSecond R D
local notation "A'" => originalStageNativeFirst S E
local notation "B'" => originalStageNativeSecond S E
local notation "hA" => originalStageNativeCrossGround_first R S D E hn
local notation "hB" => originalStageNativeCrossGround_second R S D E hn
local notation "hb" => originalStageNative_cyclicUpper_basis R D d N hi
local notation "hb'" => originalStageNative_cyclicUpper_basis S E d N hj
local notation "FR" => originalCyclicOutgoingFamily R D d N hd hi
local notation "FS" => originalCyclicOutgoingFamily S E d N hd hj

def originalCyclicOutgoingCrossGroundCarrierIso :
    (FS).family.carrier ≅ ((FR).baseChange phi).family.carrier :=
  nativeCyclicHigherCoefficientCarrierIso W phi V hc d N hd hu A B A' B' hA hB hb hb'

theorem originalCyclicOutgoingCrossGroundCarrierIso_marked :
    OriginalMarkedCarrierComparison (FS).family ((FR).baseChange phi).family
      (FS).first (FS).second ((FR).baseChange phi).first ((FR).baseChange phi).second
      (originalCyclicOutgoingCrossGroundCarrierIso R S D E hn d N hd hi hj) :=
  nativeCyclicHigherCoefficientCarrierIso_spec W phi V hc d N hd hu A B A' B' hA hB hb hb'

theorem originalCyclicOutgoingCrossGround_higherFirst :
    (originalCyclicOutgoingFirst S E d N hd hj).val ≫
      (originalCyclicOutgoingCrossGroundCarrierIso R S D E hn d N hd hi hj).hom =
    ((FR).family.localMarkedLiftSection (Spec.map (CommRingCat.ofHom phi))
      (originalCyclicOutgoingFirst R D d N hd hi)).val := by
  have h := nativeCyclicHigherCoefficient_higherFirst W phi V hc d N hd hu A B A' B' hA hB hb hb'
  have hv := congrArg Subtype.val h
  simpa only [CommGroupSchemeOver.groupObjectIsoSection_val] using! hv

theorem originalCyclicOutgoingCrossGround_higherSecond :
    (originalCyclicOutgoingSecond S E d N hd hj).val ≫
      (originalCyclicOutgoingCrossGroundCarrierIso R S D E hn d N hd hi hj).hom =
    ((FR).family.localMarkedLiftSection (Spec.map (CommRingCat.ofHom phi))
      (originalCyclicOutgoingSecond R D d N hd hi)).val := by
  have h := nativeCyclicHigherCoefficient_higherSecond W phi V hc d N hd hu A B A' B' hA hB hb hb'
  have hv := congrArg Subtype.val h
  simpa only [CommGroupSchemeOver.groupObjectIsoSection_val] using! hv

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalCyclicOutgoingCrossGroundCarrierIso
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalCyclicOutgoingCrossGroundCarrierIso_marked
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalCyclicOutgoingCrossGround_higherFirst
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalCyclicOutgoingCrossGround_higherSecond
